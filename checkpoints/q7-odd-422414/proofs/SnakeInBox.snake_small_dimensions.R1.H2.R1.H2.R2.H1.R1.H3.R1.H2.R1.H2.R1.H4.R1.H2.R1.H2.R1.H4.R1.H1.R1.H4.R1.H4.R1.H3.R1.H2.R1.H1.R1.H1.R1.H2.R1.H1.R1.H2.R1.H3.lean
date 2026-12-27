import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2382082 : Store4 := (node (node (node (node (node (lf 90119) (lf 7315267629) (lf 118761685926086) (lf 15369175064)) (node (lf 86871083442310) (lf 100617327796375) (lf 1908965) (lf 14362001454)) (node (lf 7896026205551422750854) (lf 4362592311) (lf 8121147447) (lf 15369683030)) (node (lf 2214846481) (lf 58829174300683) (lf 3350935) (lf 2214846481))) (node (node (lf 4765048839) (lf 35737416622121) (lf 136903762043093) (lf 10469851164)) (node (lf 7674638256168252850312) (lf 94300641405253634983526424) (lf 13282196222757233557544) (lf 12214730806)) (node (lf 7969822190145161576596) (lf 869298094524989600) (lf 136905574121688) (lf 16241279082)) (node (lf 106113677893785) (lf 14832738445) (lf 3342661) (lf 106113677893785))) (node (node (lf 900812294115631238) (lf 63225878454323) (lf 14094516378) (lf 133051511095326)) (node (lf 86321931657363) (lf 136901614182553) (lf 576522881959002192) (lf 13087801408)) (node (lf 1286173) (lf 1679561) (lf 4722929499900524331068) (lf 1286173)) (node (lf 1417385) (lf 7583965201) (lf 3252619) (lf 1417385))) (node (node (lf 95118293082253) (lf 12685058227) (lf 778327) (lf 868387)) (node (lf 87421443301511) (lf 68723570860077) (lf 68727597867123) (lf 1597546)) (node (lf 8117414157133615890572) (lf 5973352521) (lf 974911) (lf 8117414157133615890572)) (node (lf 3825606697) (lf 5973385237) (lf 15369109520) (lf 3825606697)))) (node (node (node (lf 1138823) (lf 15906250925) (lf 118211594469526) (lf 136349643374616)) (node (lf 97316511015053) (lf 828762948696850582) (lf 15638225095) (lf 917550)) (node (lf 101715094462613) (lf 4228341807) (lf 13798705064518622036022) (lf 136353804124246)) (node (lf 4362346525) (lf 1679437) (lf 3309861) (lf 4362346525))) (node (node (lf 10134610055) (lf 62126769446959) (lf 136903762043033) (lf 138548935098396)) (node (lf 10134659219) (lf 106115288719529) (lf 1117020815994978472) (lf 12885426234)) (node (lf 1269787) (lf 106115221553312) (lf 136904768684216) (lf 16643981424)) (node (lf 864779649745649816) (lf 423382350740144142) (lf 3244363) (lf 864779649745649816))) (node (node (lf 10403029131) (lf 92487031301390908245950482) (lf 8389369933) (lf 1335342)) (node (lf 954862087519248530) (lf 67624059232299) (lf 1990771) (lf 15369502784)) (node (lf 103914386186389) (lf 1876173) (lf 139104597409980) (lf 103914386186389)) (node (lf 1876141) (lf 1728595) (lf 3219847) (lf 1876141))) (node (node (lf 918828891648401546) (lf 12416622741) (lf 6375989279) (lf 16241279011)) (node (lf 118207768879239) (lf 68723839311901) (lf 136905641320661) (lf 16241942642)) (node (lf 88521357582479) (lf 14564270279) (lf 8658067569) (lf 88521357582479)) (node (lf 12416524455) (lf 14832836821) (lf 136349106503696) (lf 12416524455)))) (node (node (node (lf 1204363) (lf 8707709976289488486540) (lf 8120901719) (lf 10469359644)) (node (lf 114910844559503) (lf 35737953558553) (lf 15637995687) (lf 12214288438)) (node (lf 119307280507017) (lf 4228243487) (lf 66527500640313) (lf 917605)) (node (lf 4362346513) (lf 14027432139) (lf 3162419) (lf 4362346513))) (node (node (lf 13355901063) (lf 62126769446929) (lf 977398781112287384) (lf 10603675678)) (node (lf 12013723795) (lf 136901614297257) (lf 549498535348355114) (lf 14362001466)) (node (lf 87421711769747) (lf 1630403) (lf 8255332459) (lf 138555109113976)) (node (lf 1368227) (lf 5436465229) (lf 3318163) (lf 1368227))) (node (node (lf 13624270987) (lf 819754100241744018) (lf 16980353237) (lf 1335354)) (node (lf 47830836387863) (lf 4501284809600976371738) (lf 134706483585203) (lf 136352327729216)) (node (lf 121506572181645) (lf 12027628456416746422278) (lf 1056891) (lf 121506572181645)) (node (lf 30239724216359) (lf 16309199059) (lf 10939924496) (lf 30239724216359))) (node (node (lf 43433863553039) (lf 9002857885867424759956) (lf 576512435524665376) (lf 16912449571)) (node (lf 118209782145171) (lf 139101174472877) (lf 139104933028053) (lf 14362001486)) (node (lf 87971601793174) (lf 15638077641) (lf 8658034753) (lf 87971601793174)) (node (lf 15637815465) (lf 14832803989) (lf 10939990040) (lf 15637815465)))) (node (node (node (lf 1597587) (lf 279249018239107086) (lf 8120901705) (lf 13087506460)) (node (lf 6493974569610265067656) (lf 66524816023605) (lf 1630375) (lf 117659958689846)) (node (lf 119309428072601) (lf 4722659250934311682080) (lf 136905641238745) (lf 16643981413)) (node (lf 88521357598865) (lf 14832771277) (lf 3195205) (lf 88521357598865))) (node (node (lf 92919001325703) (lf 105564995944616) (lf 14765670602) (lf 117658348077086)) (node (lf 14161436819) (lf 136901614280857) (lf 62129722712109) (lf 917562)) (node (lf 10537361547) (lf 11953940565911115726914) (lf 68726792364093) (lf 10537361547)) (node (lf 10773348927599370633250) (lf 62127843434513) (lf 3342697) (lf 10773348927599370633250))) (node (node (lf 95117487743115) (lf 4094107701) (lf 16980353181) (lf 1335374)) (node (lf 47832446984199) (lf 35738222026781) (lf 134156727763122) (lf 14362001475)) (node (lf 8117288054694580748428) (lf 14430036103) (lf 1007735) (lf 8117288054694580748428)) (node (lf 12282290311) (lf 16309182611) (lf 105562780467216) (lf 12282290311))) (node (node (lf 87420906365067) (lf 65424633258023) (lf 1089996469384528034) (lf 12885426222)) (node (lf 118209782145159) (lf 864795044384964764) (lf 9298262528114529304756) (lf 16241279054)) (node (lf 1318945) (lf 15638012041) (lf 3162371) (lf 1318945)) (node (lf 11544125602) (lf 4353854988144777674774) (lf 105563317338136) (lf 11544125602))))) (node (node (node (node (lf 155655) (lf 7315365933) (lf 972895731106496662) (lf 10201415704)) (node (lf 86871016292486) (lf 828762948696850582) (lf 1941733) (lf 827438)) (node (lf 1253401) (lf 4362592303) (lf 7986896983) (lf 14362165334)) (node (lf 4362346527) (lf 12175328511995280900106) (lf 3178789) (lf 4362346527))) (node (node (lf 9597689991) (lf 26941189333009) (lf 119311441764505) (lf 10469900316)) (node (lf 7674638256168252833928) (lf 106115288719541) (lf 16712016073) (lf 133053121708086)) (node (lf 7969822186296669536392) (lf 106115490054320) (lf 136905574121656) (lf 16643981418)) (node (lf 106113677893777) (lf 15906480269) (lf 3162439) (lf 106113677893777))) (node (node (lf 900812294652502150) (lf 32439284424723) (lf 1810525) (lf 136350046027806)) (node (lf 99516339658901) (lf 9150449853405433594024) (lf 576522881959002160) (lf 12885540928)) (node (lf 3394471143134332141588) (lf 1745097) (lf 139104664527037) (lf 3394471143134332141588)) (node (lf 1482921) (lf 14027423944) (lf 3277175) (lf 1482921))) (node (node (lf 112710479126669) (lf 12148170901) (lf 778319) (lf 1335402)) (node (lf 100615985504407) (lf 68723570860061) (lf 68727329415221) (lf 917571)) (node (lf 1302559) (lf 7047094345) (lf 778303) (lf 1302559)) (node (lf 7046832169) (lf 14564368595) (lf 9664544784) (lf 7046832169)))) (node (node (node (lf 1204359) (lf 12684992653) (lf 1777753) (lf 138548666662936)) (node (lf 114908697059469) (lf 101167352037526) (lf 15638225063) (lf 16241279022)) (node (lf 119307280507029) (lf 4228341791) (lf 2039929) (lf 138552827412566)) (node (lf 35736342700049) (lf 6241755211) (lf 3326245) (lf 35736342700049))) (node (node (lf 11208351879) (lf 62125695688721) (lf 136903762026649) (lf 10940039198)) (node (lf 10403094675) (lf 106115288719513) (lf 59930565173323) (lf 548922)) (node (lf 32437673631771) (lf 581699) (lf 8389615731) (lf 16912449648)) (node (lf 864779649611399312) (lf 423382350740111374) (lf 3162451) (lf 864779649611399312))) (node (node (lf 13624254603) (lf 100617462112403) (lf 6241755165) (lf 12214255651)) (node (lf 1237015) (lf 4501284810151336230954) (lf 4501537042520552914994) (lf 12885770304)) (node (lf 121506572230805) (lf 1876181) (lf 139104597278908) (lf 121506572230805)) (node (lf 1876149) (lf 12470512450370236071954) (lf 83572547584016) (lf 1876149))) (node (node (lf 1171471) (lf 16443187381) (lf 6241853473) (lf 16241680498)) (node (lf 118209782161559) (lf 106115557138589) (lf 136905641320629) (lf 16643981379)) (node (lf 87421577519247) (lf 15638012103) (lf 1056893) (lf 87421577519247)) (node (lf 11342766217) (lf 16443449557) (lf 138548129792016) (lf 11342766217)))) (node (node (node (lf 1335435) (lf 279249568330498086) (lf 5973401625) (lf 100066027552796)) (node (lf 97316510998665) (lf 66524816023607) (lf 1859783) (lf 105565330604086)) (node (lf 119309428007063) (lf 1581121) (lf 4722911483303528562776) (lf 1876080)) (node (lf 88521357631641) (lf 14832738507) (lf 3211577) (lf 88521357631641))) (node (node (lf 13356032135) (lf 91882494649641645356941328) (lf 1117012018828214424) (lf 105563719991326)) (node (lf 14161207443) (lf 136901614297241) (lf 549497984988561450) (lf 827450)) (node (lf 87421711769739) (lf 1663171) (lf 8255332411) (lf 87421711769739)) (node (lf 1400995) (lf 5436465225) (lf 3178857) (lf 1400995))) (node (node (lf 13624369291) (lf 1089971177462849698) (lf 14832803997) (lf 12885426211)) (node (lf 47832447000599) (lf 1548349) (lf 133605898215603) (lf 138551351017536)) (node (lf 121508719730837) (lf 12027664485213765386246) (lf 1056887) (lf 121508719730837)) (node (lf 30239724199943) (lf 16309215443) (lf 9664053264) (lf 30239724199943))) (node (node (lf 43432789794827) (lf 1499191) (lf 576512435524599840) (lf 16912769148)) (node (lf 100615985488007) (lf 139101174472861) (lf 139104933028021) (lf 1876046)) (node (lf 87971601793166) (lf 14027399305) (lf 1056881) (lf 87971601793166)) (node (lf 15637881001) (lf 1761367) (lf 10200924184) (lf 15637881001)))) (node (node (node (lf 873787397950750854) (lf 1450033) (lf 5973286937) (lf 10469621788)) (node (lf 7674566190327676371080) (lf 35737953443865) (lf 127558517047462) (lf 12214640694)) (node (lf 119309428007049) (lf 4722659250934043246624) (lf 136905641238713) (lf 16644874360)) (node (lf 106113677910169) (lf 15906513101) (lf 3227973) (lf 106113677910169))) (node (node (lf 110511187370119) (lf 97318323159184) (lf 120960373571738) (lf 15369224222)) (node (lf 7748434236364146507923) (lf 106115288604825) (lf 110016824868412175078228012) (lf 16241279034)) (node (lf 10671579283) (lf 1646787) (lf 4722929499901061333084) (lf 10671579283)) (node (lf 1384611) (lf 7583965261) (lf 3309933) (lf 1384611))) (node (node (lf 112709673787531) (lf 3825639445) (lf 139103053717661) (lf 14362001443)) (node (lf 87421443301523) (lf 68723839311931) (lf 1099011914909499570) (lf 14362894422)) (node (lf 8117414157133615939732) (lf 963880284776317062) (lf 1007711) (lf 8117414157133615939732)) (node (lf 819747502366670982) (lf 8929188018558074372242) (lf 13087408144) (lf 819747502366670982))) (node (node (lf 87420906365063) (lf 4353710855362368126998) (lf 860261) (lf 548910)) (node (lf 6715326495144419672198) (lf 1135012671898681516) (lf 9298276040562678857908) (lf 16643981390)) (node (lf 2214846493) (lf 8560262142083443769480) (lf 3187075) (lf 2214846493)) (node (lf 1417261) (lf 119311441748119) (lf 13087473688) (lf 1417261))))) (node (node (node (node (lf 548871) (lf 12685025453) (lf 118761685926038) (lf 10201464856)) (node (lf 1187857) (lf 101167352135846) (lf 2007269) (lf 1876014)) (node (lf 3246879176145877762056) (lf 4362592287) (lf 7986896951) (lf 14362214486)) (node (lf 2214830105) (lf 13758980235) (lf 3195173) (lf 2214830105))) (node (node (lf 11208302727) (lf 62125695688745) (lf 136903762043081) (lf 133051376877596)) (node (lf 1204243) (lf 101717107974297) (lf 16712016041) (lf 136351656640566)) (node (lf 7969822190145161576584) (lf 106115490054304) (lf 136905573990584) (lf 16912449642)) (node (lf 106113677861009) (lf 8707854109071898132620) (lf 3211591) (lf 106113677861009))) (node (node (lf 1138699) (lf 63225878470707) (lf 8389369941) (lf 138549069316126)) (node (lf 117108525703317) (lf 9150418326558640242840) (lf 576522881958805552) (lf 117660629778496)) (node (lf 3394471143134332141580) (lf 1876169) (lf 139104664395965) (lf 3394471143134332141580)) (node (lf 1876137) (lf 14027423888) (lf 3309943) (lf 1876137))) (node (node (lf 112711552868493) (lf 16443154611) (lf 778271) (lf 917539)) (node (lf 118208171548823) (lf 35738221977629) (lf 64329148440629) (lf 1597552)) (node (lf 88521357615255) (lf 7047159881) (lf 576527830432333886) (lf 88521357615255)) (node (lf 7046897705) (lf 16443416787) (lf 9664593936) (lf 7046897705)))) (node (node (node (lf 1335431) (lf 15906349229) (lf 5973401685) (lf 86871887822876)) (node (lf 97316511015049) (lf 100617260679318) (lf 1908935) (lf 16643981358)) (node (lf 119307817394327) (lf 4228309039) (lf 66528440393817) (lf 868453)) (node (lf 2214797329) (lf 5436448781) (lf 3162407) (lf 2214797329))) (node (node (lf 13355835527) (lf 62126769446957) (lf 136903761928345) (lf 10603577374)) (node (lf 12013707411) (lf 136902151184567) (lf 59930564976683) (lf 1597498)) (node (lf 32437673615379) (lf 614467) (lf 8389615723) (lf 136355683172466)) (node (lf 319523) (lf 423381800648753166) (lf 3211609) (lf 319523))) (node (node (lf 10403045515) (lf 133602945179827) (lf 8389369885) (lf 12215148598)) (node (lf 30238247673875) (lf 4501284810151336230938) (lf 4501528034770401509426) (lf 12885819456)) (node (lf 103914386186381) (lf 1026937276964864194) (lf 139104060407996) (lf 103914386186381)) (node (lf 1026919682631073954) (lf 14430150867) (lf 85771570872336) (lf 1026919682631073954))) (node (node (lf 25840603766799) (lf 12685058197) (lf 6241787937) (lf 16643981347)) (node (lf 100615985488019) (lf 139101174472885) (lf 139104664576213) (lf 16644595832)) (node (lf 720663361889681550) (lf 13490512009) (lf 8658067521) (lf 720663361889681550)) (node (lf 12416589993) (lf 14564368533) (lf 85772107743256) (lf 12416589993)))) (node (node (node (lf 1597579) (lf 279249568330498062) (lf 66526426882073) (lf 10469457948)) (node (lf 114910844559501) (lf 66524279136281) (lf 1859751) (lf 13087719478)) (node (lf 101715094446217) (lf 4722659250934311747632) (lf 4722911483303528431672) (lf 16241279077)) (node (lf 88521357631633) (lf 15906480331) (lf 3350935) (lf 88521357631633))) (node (node (lf 40133852274697) (lf 106114751766673) (lf 14832787659) (lf 13087522846)) (node (lf 12013756563) (lf 106115288703129) (lf 1941613) (lf 1876026)) (node (lf 10671595675) (lf 1728707) (lf 8255266875) (lf 10671595675)) (node (lf 1466531) (lf 7583965263) (lf 3211625) (lf 1466531))) (node (node (lf 7453250302387237781643) (lf 1089970077883973778) (lf 16980353229) (lf 12886237248)) (node (lf 47832446984211) (lf 35738222026805) (lf 134156727894226) (lf 639043)) (node (lf 121508719730829) (lf 14430052551) (lf 1056863) (lf 121508719730829)) (node (lf 10846928731713944436742) (lf 14430134419) (lf 100065222246416) (lf 10846928731713944436742))) (node (node (lf 43432789794823) (lf 65424767508531) (lf 576512435256164384) (lf 12214255662)) (node (lf 118208171532423) (lf 139100905971869) (lf 136905641074869) (lf 868430)) (node (lf 87971601760398) (lf 15638143177) (lf 8657969217) (lf 87971601760398)) (node (lf 15637749897) (lf 65426915254343) (lf 100065759117336) (lf 15637749897)))) (node (node (node (lf 1105927) (lf 35737416622125) (lf 8120901657) (lf 117658213859356)) (node (lf 7674638247921714299016) (lf 66524816023593) (lf 1908841) (lf 15369420854)) (node (lf 6789122479188201341064) (lf 106115557171361) (lf 136905641107641) (lf 16913309820)) (node (lf 106113677910161) (lf 14027432077) (lf 3260741) (lf 106113677910161))) (node (node (lf 92919001391241) (lf 1466419) (lf 14765670554) (lf 10604068894)) (node (lf 1220629) (lf 136902151184553) (lf 139104127393965) (lf 16643981370)) (node (lf 10671579275) (lf 1679555) (lf 4722929499901061333052) (lf 10671579275)) (node (lf 1417379) (lf 5436448785) (lf 3285391) (lf 1417379))) (node (node (lf 95118293049483) (lf 4279914871868140961812) (lf 139103053652125) (lf 14362632278)) (node (lf 100615582834835) (lf 33539064504349) (lf 133605831098546) (lf 1876163)) (node (lf 8117414157133615939724) (lf 5973286983) (lf 1007679) (lf 8117414157133615939724)) (node (lf 3825541159) (lf 6241820755) (lf 9664315408) (lf 3825541159))) (node (node (lf 79174434898054) (lf 101717107957911) (lf 893029) (lf 1597486)) (node (lf 7895918115861830975622) (lf 1135011022027194524) (lf 8121147507) (lf 16912449614)) (node (lf 35736342749209) (lf 1663051) (lf 3293443) (lf 35736342749209)) (node (lf 4094042157) (lf 119311441649815) (lf 10201186328) (lf 4094042157))))) (node (node (node (node (lf 9518817198302440800262) (lf 11879686285) (lf 118761685827734) (lf 133051108442136)) (node (lf 79724190736521) (lf 101167352135830) (lf 1908963) (lf 868398)) (node (lf 84122774184073) (lf 4228341815) (lf 7986667575) (lf 133055269191766)) (node (lf 2214830097) (lf 112163810721930) (lf 3227941) (lf 2214830097))) (node (node (lf 13355786375) (lf 35737416622097) (lf 119311441666201) (lf 136349911810076)) (node (lf 3422773267) (lf 136901614297269) (lf 15638012073) (lf 138550679928886)) (node (lf 7969822190145161560200) (lf 106115489988768) (lf 1121530463204868280) (lf 16241279088)) (node (lf 725166411895472272) (lf 423382350740144198) (lf 3293511) (lf 725166411895472272))) (node (node (lf 9597722763) (lf 63225878437907) (lf 6241820701) (lf 376867)) (node (lf 954862087250813074) (lf 9150449853405299277976) (lf 576522881690370096) (lf 12885729344)) (node (lf 86322065875085) (lf 1745101) (lf 139104597410012) (lf 86322065875085)) (node (lf 1482925) (lf 14027391120) (lf 3187075) (lf 1482925))) (node (node (lf 112711552966797) (lf 12685090997) (lf 6376054815) (lf 1335408)) (node (lf 100615582834823) (lf 68723839311925) (lf 139104933028083) (lf 16241279043)) (node (lf 88521357615247) (lf 14027399367) (lf 8658067577) (lf 88521357615247)) (node (lf 11879653543) (lf 14295916693) (lf 133050571571216) (lf 11879653543)))) (node (node (node (lf 1597575) (lf 15906218125) (lf 5973401673) (lf 10940022812)) (node (lf 114908697059465) (lf 1515577) (lf 1908903) (lf 16912449582)) (node (lf 101715094462601) (lf 4228309023) (lf 66528305946681) (lf 1876074)) (node (lf 4362346521) (lf 7315628109) (lf 3244337) (lf 4362346521))) (node (node (lf 11208417415) (lf 62126769446953) (lf 1117012018962530504) (lf 100066161770526)) (node (lf 10403111059) (lf 101717107875993) (lf 549498535348551722) (lf 639034)) (node (lf 32437673615371) (lf 680003) (lf 8389615675) (lf 138554706460786)) (node (lf 417827) (lf 1712209) (lf 3244381) (lf 417827))) (node (node (lf 11476787339) (lf 133602945163411) (lf 12839492372788570325020) (lf 475171)) (node (lf 30238650343447) (lf 4501284810151336165402) (lf 134706483716275) (lf 133053792796736)) (node (lf 103914386137229) (lf 1630279) (lf 1139544861982818492) (lf 103914386137229)) (node (lf 1368103) (lf 133605092925651) (lf 86871082516496) (lf 1368103))) (node (node (lf 43432789811215) (lf 16443220149) (lf 576512435524665424) (lf 16644333688)) (node (lf 118208171532435) (lf 106115557073053) (lf 139104664576181) (lf 16913031292)) (node (lf 720663361889681550) (lf 14564335817) (lf 1056889) (lf 720663361889681550)) (node (lf 11879653513) (lf 16443482325) (lf 86871619387416) (lf 11879653513)))) (node (node (node (lf 1335443) (lf 279249568330465294) (lf 5973385241) (lf 105563585773596)) (node (lf 114910844690577) (lf 35737953542169) (lf 15235342503) (lf 12214452278)) (node (lf 119309428007061) (lf 4722659250934311747616) (lf 4722911483302723125304) (lf 16242221170)) (node (lf 106113677910173) (lf 13758980237) (lf 3178821) (lf 106113677910173))) (node (node (lf 84122371432583) (lf 106114751733905) (lf 14832787611) (lf 10603839518)) (node (lf 14161240211) (lf 136902151184565) (lf 68727060930667) (lf 868410)) (node (lf 10537361555) (lf 1859779) (lf 2072701) (lf 10537361555)) (node (lf 1859747) (lf 5436465169) (lf 3309929) (lf 1859747))) (node (node (lf 86321394720907) (lf 3825639475) (lf 14832738461) (lf 1597603)) (node (lf 47832447049751) (lf 35738222026797) (lf 134156727894194) (lf 1597518)) (node (lf 6936696433977169445004) (lf 118210990497927) (lf 1056831) (lf 6936696433977169445004)) (node (lf 12282306727) (lf 133605092909203) (lf 9664151568) (lf 12282306727))) (node (node (lf 43433863667727) (lf 65424767508519) (lf 1859683) (lf 475182)) (node (lf 118209782210711) (lf 139100905906333) (lf 9150688575524852891828) (lf 917582)) (node (lf 87421510402190) (lf 14564270217) (lf 1056833) (lf 87421510402190)) (node (lf 58827831894059) (lf 4353854988144777773078) (lf 10201022488) (lf 58827831894059)))) (node (node (node (lf 4764852231) (lf 62125695688749) (lf 103972048106303450790821912) (lf 15369207836)) (node (lf 7674638256168252850316) (lf 66524816023577) (lf 13282160193960214593576) (lf 12214681654)) (node (lf 7969714099905612644488) (lf 106115288670369) (lf 136904835801273) (lf 917610)) (node (lf 88521223381137) (lf 15906611405) (lf 3293509) (lf 88521223381137))) (node (node (lf 110511187435657) (lf 32439284441139) (lf 14765605018) (lf 10604118046)) (node (lf 29139004497941) (lf 136902151184537) (lf 130307430383788) (lf 16912449594)) (node (lf 711654513434574986) (lf 1745091) (lf 4722929499901061201980) (lf 711654513434574986)) (node (lf 1482915) (lf 5436416017) (lf 3162487) (lf 1482915))) (node (node (lf 112710479093899) (lf 12416622771) (lf 1135028616360984732) (lf 1876131)) (node (lf 118207768879251) (lf 68723570860085) (lf 2007157) (lf 868419)) (node (lf 8117414155484147122316) (lf 7047028807) (lf 974943) (lf 8117414155484147122316)) (node (lf 7046766631) (lf 6241853525) (lf 117657408552976) (lf 7046766631))) (node (node (lf 86871083442314) (lf 101717107859607) (lf 1876195) (lf 639022)) (node (lf 7896026202252887867526) (lf 4362592315) (lf 8121147479) (lf 14362124374)) (node (lf 2214846489) (lf 58829174317131) (lf 3326211) (lf 2214846489)) (node (lf 3288702989) (lf 118211661586583) (lf 117657945423896) (lf 3288702989))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12ea399c3d30801 0x8c433c44bb88fa 0x8a42ec47358456 0xe9a39ac7350ba6) (w 0xd3239bc3b508c6 0x1b410a473986de 0x1ca420e86048e77 0x1cfe213834c8e7b)) (q (w 0x11d23a0c2930a29 0x1d160c1874388ca 0xc6a3a3c3910e71 0xb6431147498452) (w 0x1d3614785148e97 0x11d23a7c0cb050d 0x101a3a8c3c1031a 0x13fc340475381d2))) (q (q (w 0x141c35247558d1a 0x140434c475789fe 0x8523abc7570e12 0xbfc33b475983ee) (w 0x104423a475b8606 0x1d7e35886bd0ebb 0x11d43b0c511098d 0x171c2c847638636)) (q (w 0x9260dc82490b06 0xc522c8c0f702ed 0x9ac27d476585b6 0x1da624c84068ecf) (w 0xc5a3b5c25f04a1 0x1db62b5818305b6 0x14a23b7c2f302b9 0x139c26c47718852)))) (q (q (q (w 0x1dd607281748ee7 0x18b434080e502e1 0x38c07286988eef 0x197400d477982e2) (w 0xbfc18c477b8db6 0x1dfe23284728efb 0x194409b81390035 0x1bbc00d47818d5a)) (q (w 0x195400d46ef8ce6 0x194400d46558d82 0x81417e46518d5a 0x1e1610483268f07) (w 0x1cfa3c3c2f10a9a 0x1184378473f8846 0x6409f478988c6 0x197c00d478b802a))) (q (q (w 0x10e23c6c34d0cbf 0x151a3c7c333066a 0x1a5a3c8c483090a 0x1a4a3c9c6fb0a02) (w 0x18e23cac6c50a0e 0x6a3cbc62f0a0e 0x472326c6950c9a 0xd323ccc2ab01c6)) (q (w 0x1044352479b88aa 0x10a4292479d8d32 0x164c2e485848f3f 0x14ac29f45858372) (w 0x1c0432e81cc8b27 0x1e862cb83388cbb 0x1e8e24184850a91 0x19ce38e86730399))))) (q (q (q (q (w 0x1e9635884ff0d79 0x1e9e31c84ff0c85 0x1ea631785010c85 0x16060dc85810b15) (w 0x96e19c825b0b42 0x14922c5c0db02e1 0x1da414647ab89ce 0x11fc24284d68f5b)) (q (w 0x1e660cd87988f5f 0xa323d8c4610d61 0x10223d9c1b1036a 0x1b3a3dac331066a) (w 0x1b423dbc6d109fa 0x1b3a3dcc6930a02 0x135a3ddc6c50a06 0x4ec0b847bd89ce))) (q (q (w 0x1f0627385208f7f 0x9b41f881530191 0xc2c33b41538152 0xc24318430b8c5a) (w 0xc2e18587c38622 0x1f1638d84ff0e01 0x1f1e16d82d90c51 0x6a150c5850541)) (q (w 0x6a2c2c6490cfa 0x3223d9c7b50f66 0x52e05583f10296 0x196636b86590035) (w 0x5623e4c2630191 0x121426a47cb88ae 0xc4410b47cd88fe 0x15cc2b787288f9f)))) (q (q (q (w 0x120424285228fa3 0x1a04208868c8fa7 0x1f5e27085148fab 0x1f6617181f7059d) (w 0x12ba3edc4150a29 0x64c0b847dd896e 0x1f861e684028fbf 0x1f8e0e081c70585)) (q (w 0x6a3f2c1f306f5 0x8623f3c0f501de 0x171c2bc47e983ee 0x6e400385830fd7) (w 0x1fbe1f680c88fdb 0x17f23f8c3770081 0x1a3f9c6c30336 0x15022bcc57b0af2))) (q (q (w 0xbf4191457b896e 0x1fde23186f88feb 0x1bea3fcc4630d2d 0x118c37e47fb88c6) (w 0x1ffe14a85148ffb 0x158c2ad824505a1 0x200e149831a9003 0x119623184650c6d)) (q (w 0x1e6a402c22b0429 0x201e21c879b88a2 0x13da404c4630dad 0x33c13d480b87d6) (w 0x2036132854a819f 0x151a400c1f71001 0x1962407c54d04de 0x118c357481188c6)))))) (q (q (q (q (q (w 0xccc19a84409027 0xa5423187f2902b 0x16aa3f9c7fb0526 0x137c28a45ab8b8e) (w 0x205e10d84c48ff7 0x206634482270bc9 0x1cd440c481b8452 0x20760fb82129033)) (q (w 0x110240fc4630d85 0x12dc262482187a6 0x209617186169047 0x5da413c3e90699) (w 0xda420248298276 0xfac1bb834c9057 0x20be10282f8905b 0x10f2418c23d0519))) (q (q (w 0x7dc35443938726 0x14a413584f89067 0x8f416848358a42 0x1494147827a906f) (w 0xa3c24e85289073 0x20f60f885289077 0x6a41fc4b70981 0x13622f8c5fb0be2)) (q (w 0x99c19345fb8ff6 0x10c04d48418652 0x210e03c809f046e 0xce400387eb0b2d) (w 0x94413083248b2f 0x90c3f647eb8ed6 0xbbc0ab4243847e 0x6ec00d484580ba)))) (q (q (q (w 0xc940f682c48377 0x1e40b942c5864e 0xca41028324908f 0x212e169854c9093) (w 0x1bd2426c4e70a8d 0x118c33f484f88c6 0xd6e1b4835a90a3 0x1012429c3c108e9)) (q (w 0x1cfc3a9485587a6 0x10f41f784d48ea7 0x104c238485787a2 0x149242cc55b0aa2) (w 0x102242dc52103e6 0x15641fb482b9056 0x110c238485d8ab6 0x1102430c43910bf))) (q (q (w 0x92c14343938726 0x218e27e85648497 0x10f421c8053070d 0x219e2b8831690cb) (w 0x10a434c5750ac9 0xc92435c02706da 0xedc23a486d8342 0x27c011804290df)) (q (w 0x4d40b948718146 0x21d61da84c090e7 0x21de03c819902d9 0x11d243cc3b70751) (w 0x8dc194487b8766 0x21fe179832490fb 0x11c2440c17f0be5 0x168419c4883889a))))) (q (q (q (q (w 0x221629785648b43 0x19d2443c0370239 0xc3c0674889861e 0x222e0c78316819f) (w 0x5ca446c67705b6 0xc4202488f82f2 0x10543ff48918802 0x14ee26f853a8fff)) (q (w 0x1302449c3b50989 0xe5421c4895893a 0x15cc43a4897873e 0x22661da846e90eb) (w 0xacc33c888d0be5 0xce2446c28f055a 0x63c23a459b8b36 0x18b244ec6791137))) (q (q (w 0x1f9c06f88819102 0x192633e86490036 0x19da3f3c3070ced 0x213244fc5650a5e) (w 0x167c19c48a18f36 0x137413284fa8b3f 0x15b42b248a389aa 0x229e2158524914b)) (q (w 0x11ca444c8890c59 0x1340ba48a98886 0x19e2456c1711157 0x1f9c33a82ad0eb6) (w 0x22c61a783aa915f 0x1492459c2910635 0x2b43e448b5855a 0x9560da8254815b)))) (q (q (q (w 0x13da0edc1b103b5 0x121427c44f7890a 0x11e60db847889f3 0xf6a0d9c1b303f1) (w 0x6d412941f9866a 0x9460da825084a7 0x13ea1edc4850ecd 0x120c25f44fb890a)) (q (w 0xe1e19983868907 0x12a225fc3330e8d 0x6d43b544a98902 0x1d9e242882c8e8f) (w 0xd6a3b5c4851015 0x11ec24f435b8662 0x1d162bb8744893f 0xe0a1a9c32b06a5))) (q (q (w 0x11ec2504383865a 0xcbe19783ca8943 0xd420d6c1ad03a9 0xaac34841d58656) (w 0xf2e189881886a3 0x1d923a8c5730ea1 0x1fcc232476585fe 0x1fae0da87ea8f93)) (q (w 0x9223f9c57310a5 0x14bc3ec4249835e 0x1db6182876c8fb3 0x11c21fcc46107f1) (w 0x11a4437480b8aee 0x20b62b984c09033 0x1d8a429c5070ac9 0x15f400347638ae2))))))) (q (q (q (q (q (q (w 0x1e2bf80068afb 0x6e22bfc5830371 0x16240dc45838b0e 0x161e2cc83388373) (w 0x142219cc59d0671 0x171428445898b86 0x14262df85088b33 0x16322cec5c70b45)) (q (w 0x171c284458d8b8e 0x161e2e485868a13 0x166a2c1c5c10b05 0x16f419c459b8b82) (w 0x168e2d885a68673 0x167a2bec5b10af9 0x1654003459f8b62 0x6c60d8801a800f))) (q (q (w 0x6a0dfc1bf0035 0x6d400d41b7836e 0x6f60de801a836b 0x6a2cac62b0035) (w 0x199c00d45a78cd6 0x16f6307801a8b63 0x6a2dfc66f0035 0x174400d45c18cc6)) (q (w 0x3600681cc8037 0x732009c0130399 0x195c0e64017802e 0x170e36e865e839b) (w 0x6da23cc47f08f1 0x1b740e641b7866e 0x17161cd8482839b 0x169a2cac6350b29)))) (q (q (q (w 0x1b942d845a78dd2 0x16f630c85bc8b63 0x17022dfc6ed0b7d 0x176c00d45c18dc2) (w 0x171e2b687648037 0x20622e4c3090fb1 0x1ec43af45d18302 0x183e13e87468bb7)) (q (w 0x1866009800d0369 0x10fa315c2db0ef9 0x34c1fb4657870a 0x135c1f284dc8cbf) (w 0x199e14f83168cc7 0x19ae2a5820d0905 0x562337c7550ac9 0x1bb60998173008e))) (q (q (w 0xa2a3aac2ef064d 0x205c194475f83b2 0x1ec616d83188ecb 0x4c00b800d0b09) (w 0x93c07682868fb3 0x20662458284902f 0x1592437c37d0751 0xb4c43348b78a6a)) (q (w 0xd6420448678a9a 0xadc15e87d89173 0x12d426048bb8d0a 0x16da45fc547117b) (w 0x1ec0ba48c18b3e 0x224405785849187 0x10f402988c5880a 0x23261e688c78872))))) (q (q (q (q (w 0x8ea465c5330ac9 0x23361948325040a 0x233e09e813b0b09 0x151a468c5030ac9) (w 0x234e278866b8cd6 0x1ec633c87350f61 0x21b246ac26f09ed 0x58c18548d78556)) (q (w 0x236e016840891b3 0x23562a388d50a99 0x1a223ecc6850fb1 0x7c1a948999132) (w 0x165e03a8596803f 0xd3246ec0e50809 0x49222dc45b08ba 0xad43ec48df83ea))) (q (q (w 0xea400f83a691c3 0x13b41e784d4803f 0x238e27784d6874f 0x113e2cd85af089d) (w 0x10fc1ea81390b09 0xbac00945af8872 0x239e1cb809a91cb 0x192407a80e91101)) (q (w 0x220607c88b88c93 0xe5c08c811b0135 0x12fc43284330512 0xfac1b484970ba6) (w 0x136426e84090ba2 0x2d4078862d0106 0x23144408585119e 0xf4c21c843d00a6)))) (q (q (q (w 0x140427e86750d16 0x1a34342867d0aca 0xd4a08cc66f0886 0xf4c46340018002) (w 0x46c431868a8237 0x110c33781190816 0x16042dc41198d1a 0x46608c8898872f)) (q (w 0x21522dcc0450af1 0x13f433a868b01d6 0x10742f985650a02 0x1a3408c840b0faa) (w 0x19be29986768233 0x1d0a463c0ad0245 0x21ba474c3b502fe 0x21be0bb843f00d6))) (q (q (w 0x19da475c3b508e9 0x46608c86870a6a 0x7e2476c359080d 0xa1a477c43f016e) (w 0x143c29f48f1816a 0x4940a981268a1f 0xe1c21f4153864a 0x21940fc8011016e)) (q (w 0x49c05480c883f3 0x13fc2b240a9824a 0x23ce22684728193 0xd3247ac3431069) (w 0x23b247bc45708a6 0x220446748f981ea 0xed423948fb886e 0x1e40c685d291fb)))))) (q (q (q (q (q (w 0x1ddc0b986490be6 0x5e4340862d02e2 0x1dde46084a08c93 0x1ec2460c2ad0645) (w 0x1a223d8c197032a 0x97c12a48ff876a 0x764480c28d0516 0x233c09d890381e6)) (q (w 0x1a0433a80f710de 0x1a2c2b285030a0a 0x1922437c62d11fe 0x1a0433a88a911f6) (w 0x23fc2b285030a0a 0x109420346498c5a 0x192443748a986aa 0x1926345866f0d16))) (q (q (w 0x21be21284210699 0xd32467c0f911d9 0xca2215c42d0856 0x1cc2cb48fb857e) (w 0xfa41cc873880e7 0x23dc25188348733 0x19f40bd861108a6 0x165e22184730d0a)) (q (w 0x1f6239cc8ef0871 0xafc29448ef84ce 0xd940f18776920b 0x111422484c1098a) (w 0x19ec341847308ea 0x46434783b50a16 0x101c248828a83c7 0xacc248c0eb0a52)))) (q (q (q (w 0x78c0bf85f30eef 0x140c34085050cea 0x1a2c08c86890aca 0x241e09b843c83c7) (w 0x16bc1c2858507aa 0x1a2425b81e28b5f 0xafc3b241e38d1e 0x5fc0c185f30cf2)) (q (w 0x1d961da811902f2 0x1a241da84b708ea 0x1a3c34381e30816 0x9fc0ed41e38c92) (w 0x101c24d802f03d2 0x10f41c288c483b7 0x91c3f648c58872 0x12ac03a84cd0482))) (q (q (w 0x12e41da87370756 0x6a402180988483 0x9041a7840701d6 0x19e439a8677045e) (w 0x13cc3ec82f10416 0x86c2a3854d09be 0x1a0c26084c7096a 0x4640b186470cf6)) (q (w 0xe1421f804d076a 0xf241ea8585008a 0x12941a685af118a 0x1a1433e849d0946) (w 0x11608c88cf1192 0xf541ff82550519 0xd5424c834d118a 0x14a4290826b03b6))))) (q (q (q (q (w 0x19d44648689008a 0x159428185050d02 0x1a1c324868b0d0a 0x78c08c867d08f2) (w 0x12d4179854c808b 0x5ec3b286790c22 0xed420584750e8a 0x127428c88be8483)) (q (w 0x13cc1538522848f 0x11412086888957 0x165a022c64903c6 0x22620f1c11911fe) (w 0x78e0f1840b0886 0xd54120c1db0a51 0x1a0443784a30973 0x1e6c22a85650a06))) (q (q (w 0x19f423c804503c6 0x192434581190d0a 0x20d2022c68b0cde 0x14920f1c34306e2) (w 0x9bc27c44c1854e 0x165e15887d8899b 0x20fa2d7c2b10a51 0x1f62323c689076a)) (q (w 0x1002324c2f505ee 0x13ac260466f86d6 0xed425b882c8983 0x1a0e106854a8cf7) (w 0x184417881890cf1 0x192613386490fb2 0x11cc32488bd0a91 0x102c44c4649876a)))) (q (q (q (w 0x1fb622a884c8ecb 0x102c34483b50e85 0x17cc09a862d02fe 0x20b61e98429087a) (w 0x1a1c25b83b51129 0x4644468522907f 0x39e073875e911b 0x4e409b84310b0a)) (q (w 0x19f4432843d0682 0x19d4446851d09d2 0x184441686810a0e 0x1143b28443089a) (w 0x17ca3afc83f0232 0x102c15982ad113a 0x20b434085070cea 0x1d94221844d0c22))) (q (q (w 0x22361da8119008a 0x3f40ac81790f61 0xd342168677018e 0x4e402e843f070a) (w 0x75c0ec87d90b0a 0x13ac2688287050a 0xf8c1ec888d0a46 0x19d4342867d0ebe)) (q (w 0x184441686810a0e 0x1143b28443089a 0x1a3c344883f0232 0xf4c44b886e80bb) (w 0x1a241da824681fb 0x12ac2cb8522848f 0x1a042838675048e 0x21342a5820d01fa)))))))) (q (q (q (q (q (q (q (w 0x1d94221805d09ce 0x11408c86850cfa 0x165e24e864680bb 0x1482323c68f0d0e) (w 0x12dc08d84430a76 0x156432386890d1e 0x104c44d453b8d0e 0xacc15685f30cf2)) (q (w 0x165c1da85290232 0x14ec34085070cea 0x1a1c3478119008a 0x19bc3cd453b8d12) (w 0x1a1433e811b07a6 0x1e6c341884c8237 0x19d426084a30fb2 0x216c08d86810a0e))) (q (q (w 0x17429d84e70a42 0x46402286850cfa 0x1fb202ec68f113e 0x17ca07ec86f01fa) (w 0x1f6433c82c11116 0x148c14782671176 0x152c169820d048e 0x139c3b28443109a)) (q (w 0x46e08c804500ba 0x1274292885b0c91 0x11408d84e70a42 0x91e344811900ba) (w 0x21342a5820d11dd 0x216c29282470886 0x11408d805d09ce 0x65c31640458232)))) (q (q (q (w 0x6342f9405d8c22 0x46e27a85248233 0xd32123c4130cbd 0x11433f44f591a6) (w 0xca40f78040808b 0x165e47b843e8a77 0x1f622c9c4e10b25 0x1602323c2f105da)) (q (w 0x922116c22d045e 0x68c192422f84ae 0x192615683248493 0x101232fc0b50879) (w 0x1012337c3d701e2 0xd1c217467d87ae 0x98412846858682 0x1d960cb83268ebf))) (q (q (w 0x1023d8c23511c1 0xf6448347ed811a 0x20fe1ca854c905b 0xb0625282c10a51) (w 0x148a445c0d710b9 0x120a446c4a50562 0x1fcc2e94895868e 0x1ec63d885f2912f)) (q (w 0x5c244cc13102dd 0x13cc292489b81da 0x227e15e8528913b 0x11602285730d11) (w 0xc8a45dc2090a91 0x65c18548bd8436 0x23164418610917f 0x13e2464c179117e))))) (q (q (q (q (w 0x148a27cc52307d6 0x68c44b48d384de 0x2314470c179112f 0xc940bc80450aae) (w 0x38c0ba48ef8816 0x38c08c87f291ff 0x19d414585d30233 0x1f6418381e7046e)) (q (w 0x11417586770616 0x11342a04907840a 0x1a1c25b89070c22 0x1142ae85570652) (w 0x23bc46482d30816 0x150620580450aae 0x1a22343c57b0d0d 0x236402245418a82))) (q (q (w 0x110c08b81609193 0xf043a8846f0be6 0x1f6411a82070ba6 0x15842ab87d691b3) (w 0x23be3f386748faf 0x102c2ab88d90546 0x2366022832703da 0x61c0c287b10ba5)) (q (w 0x2364308844d08e2 0x1142ab832703da 0xaa433a47b18816 0xbbc33b87d9060e) (w 0x113434348d984ce 0x1ec416988d90c22 0x1a1e022855d0aae 0x1a1c0bc840b112d)))) (q (q (q (w 0x155c3438179118a 0x1a242a0840b008a 0xed433f45418d1e 0x1a1e022855708de) (w 0x14406383e70875 0x38c01485850dda 0x4d433a81711136 0x19dc185830710e6)) (q (w 0x110c226861105d6 0x174c1e084728b0b 0x1ec618580448ddb 0x1494137883d0fb1) (w 0x225e1928329040a 0x5d40f7808d1199 0x17cc07288c5824a 0x225c34687d5083a))) (q (q (w 0xc942c286870f62 0x1f5634480450652 0x5e4022855708e1 0x1bb60ce86ec912f) (w 0x5e402285570f62 0x1a3c2a087d50d12 0x113445f86108f63 0x1a3c02287d50f62)) (q (w 0x22411d45418a82 0x4d4439815d040e 0xc9c0f688c90c5a 0x110c22685850c22) (w 0x161634480450d0e 0x10742f982ab11dd 0x1142c288af0d1a 0xc3c376862c8b0b)))))) (q (q (q (q (q (w 0x1142ab82ad0cea 0xaac444462d82f2 0x225c2c246878336 0x1842376c68f0a82) (w 0x1a24376844d11c2 0x184634785410b0a 0x19d4226830f00b9 0x107434682ad0c5a)) (q (w 0x161434385f30c22 0x1a3c34480450a82 0xc3e42f843e80bb 0x7fc1c683e104b5) (w 0x5160a2814303c2 0x11d20f0c1310c99 0x202a0ffc3ab07ea 0xed43b1425b889a))) (q (q (w 0xf861148762871b 0x184a2a0c0e50be9 0x107423a4585830e 0x1e7420e85408c23) (w 0x4cc0f045418d4a 0x104c230847483c3 0x1a1e29786908c5b 0xc622bdc52d0af5)) (q (w 0x4bc00346ed8452 0xb9c18b47b1825a 0x4c32642e78532 0x1f56006869d002e) (w 0xf8e1f583e309a9 0x10e2444c2610a95 0x152a44bc43f016e 0x1a743ea48bf85ea)))) (q (q (q (w 0x232615d83288fab 0xad419248d9846e 0x1d52477c2eb11c3 0xc242b24755846a) (w 0xbac19249078ae6 0xbbc17587d49213 0x7d41bc88709217 0x674194490d8146)) (q (w 0x24461da8696921f 0x244e15a82bb0fa9 0x12ba48ac1870c19 0x1e6c21e491783ee) (w 0x246e0e782169233 0x10f2259c4770965 0x20a248ec34d07d2 0x2c40da482981de))) (q (q (w 0x13541328250923f 0x4f4408492189ba 0x20a40ba817301ea 0x1efa491c78908ca) (w 0xf4c26e47bf81de 0x135413284dc924b 0x94426e492787a6 0x1ff2493c3d3124e)) (q (w 0x4ec40849299046 0x2472495c465027a 0x8c4315491d8726 0x24be1ff8440925b) (w 0x952498c2d30595 0x24ce146828b0546 0x158c0fb88050ded 0x1abc42784630cfe))))) (q (q (q (q (w 0x2cc32c80790bba 0xa403584630882 0x2042402c46502e2 0x201402886f101de) (w 0x118423281710052 0x2004427480588c6 0x24cc3fb87f91003 0xac016840907a6)) (q (w 0x1bc433f892b0d5e 0x4ec094846308c2 0x5ae232880502d6 0xc6233fc0ef02e1) (w 0x1ec0c482d90796 0x4d449586af0c36 0x15540b5881f100a 0x5ae23184650ac6))) (q (q (w 0x5721e5c13d02e5 0xd541a6480588b2 0x5ae0b58922903f 0x175a491c2290ef9) (w 0x127426149338456 0x1c6a49bc529126b 0x8a445949398fa6 0x24ee23186f29167)) (q (w 0x24f61ba836b080d 0x76448083d31101 0x24fe23281771256 0x11940bb88b91255) (w 0x1fdc40088509173 0x24fc3fc88b907a6 0x5dc09484630d5e 0x2006232882908ca)))) (q (q (q (w 0x3dc2ad84b3124d 0x213c42881f706fa 0x3bc0b581650882 0x1492259c4651002) (w 0xfbc41c4829851e 0x157c2b18355069a 0x1fe43fb82450196 0x1004232880101ee)) (q (w 0x2026404893b10de 0x20243e4c7c904f5 0x158c25987f7048a 0x3dc3fc80cb0abe) (w 0x5ac0b28393087a 0x12ce40984651002 0x1f22404c1f70595 0x32c0b5855f0ac6))) (q (q (w 0xf4c3fb8813048a 0x119440080f70ff2 0x137c41447c98966 0x157c2b1827b0996) (w 0x204c12287c90ab6 0xf241fd83d30fee 0x3dc3fc80cb0966 0x1bda259c4651002)) (q (w 0x118c2ee44cb88c6 0x10141aa891c8ab7 0x126a2afc7b50812 0x1e6c49e83551236) (w 0x8ac49d806b0ac6 0x132c03c855b10a2 0x1444108479087e 0x12cc0b487b502ce))))))) (q (q (q (q (q (q (w 0x213c494816b08ca 0xf04428822b0aaa 0x12cc26580790ab6 0x24d424d47c988ca) (w 0x1ff44278479096e 0xac1e987b50aaa 0x1ec2ad822b005a 0x24ec2af83d51022)) (q (w 0x1f240b5816702d2 0x214426584b308ca 0x235428c85468997 0xd343cd843f072a) (w 0x1ed423c849b127a 0x132c476802d0056 0xf4c1e683d51022 0x59c49d87c90abe))) (q (q (w 0x5ac23284b302d2 0x4d422c843e82cf 0x3cc076877a82d3 0x2400880fe82d7) (w 0x59e0b3878888cb 0x120a259c1cf0425 0x132e19185490412 0xa2c14280f3123d)) (q (w 0xd341e889188aab 0x1e2611e82ca8ab7 0x173a3e4c1cf1061 0x17723fbc07100ee) (w 0x1fde3fb863700da 0x1123fcc3b9098d 0x15cc47547fd82ce 0x35c28383f69003)))) (q (q (q (w 0x18cc0c085d89023 0x91e28382469027 0x1ae431f812b0c45 0x1bf4441861a9053) (w 0x20e61e984d49063 0x213e36180770c65 0x1c5c009800d0b4d 0x4c006865090a3)) (q (w 0x4ec2c548b98d6a 0x1f9e18687e691ab 0xd44476c3090ce9 0x16521a8c2ab0fce) (w 0x5c31d800d0026 0xfbc27b47e78c76 0x19521f7c54d0a92 0x1b240068013002e))) (q (q (w 0x135c33183da9237 0x19e418486a8923b 0x24ae1db84729253 0x230a1a8c3511251) (w 0xec08f49358332 0x1a0e34185469277 0x1bda1a8c75b06a1 0x5a49ec3b70782)) (q (w 0x1eca45cc8b90d6a 0x17b249fc0f70276 0x24a24a0c627083a 0x4f449f475b8eb6) (w 0x19fe098867e927f 0x250e2208393070d 0x1eca4a2c0f70f65 0x251e07b807900f6))))) (q (q (q (q (w 0x247c4a4c07d02ed 0x1f5e20e87d69297 0x17524a6c4e70a91 0x1fbc08e494f80e2) (w 0x1fbe0708039024a 0x4724a8c39f0905 0x2cc4a1495383de 0xca24aac01102e2)) (q (w 0x11dc2574957857a 0x15244a8854a92b3 0x256e09c843e92a3 0xf161e28341078d) (w 0x1d721e3c03f023d 0x14c09f475d8ade 0x257e15e852292bb 0x147c0f983750951))) (q (q (w 0x12a6221854c83e7 0x147e318852f0c89 0x153a4b0c5290c85 0xa124b1c45b05ee) (w 0xd440904965855a 0x1af420a85f692cf 0x23b618388ec92d3 0x226a4b5c2ad0a51)) (q (w 0x104c304496d8276 0x10742ff496f8822 0x25ce154832892e3 0x99426880b904a9) (w 0x4ec09e81b089a3 0x25bc4b8870892eb 0x17f420986f092df 0x25de132828492e3)))) (q (q (q (w 0x25e620284d1050d 0x180a4bdc7b30ef5 0x104c303497d8826 0xa14058825492ff) (w 0x120c2a749818516 0x22d407b89789307 0x104c3468681115e 0x1d6c18585f3083a)) (q (w 0x1a36184840b11da 0x81413681ef0fb1 0x259c09283250652 0x1d6c33a819b01c6) (w 0xc1c18483510816 0x1f9a183c30b0d1a 0x1a2346c2ef05d6 0x5842a680490746))) (q (q (w 0xadc3f3406982b6 0x14a44b748af857a 0x10c429049678816 0xd14242834b0902) (w 0x2616221843c92f3 0x16342c380050359 0x77c25085b30b6a 0xdb4020400588f6)) (q (w 0xce20381250066 0x6b60c181910b9d 0x131a2c6c9110d41 0x13f446545b38ae6) (w 0x8d411b87d48b6b 0x244609585c89197 0x261e29787570ac9 0x2626171812b0599)))))) (q (q (q (q (q (w 0x9c24c5c0770d2d 0x14fc05e823d09be 0x14bc1718143059a 0x50e095844d017b) (w 0x1932138c1351009 0x1532402c0db01c2 0xe8e1d1806305f2 0x26361a083470861)) (q (w 0x171223cc33708f1 0x3dc0b5498f8412 0x244e155891282d7 0x23ba0d6c1ad1025) (w 0x69446c48138342 0x2016071880491df 0x208a315c56d0c55 0x5c30c49918ad2))) (q (q (w 0x164e2b385928c33 0x20422bdc5690af5 0x38449a446788ce 0x1760b3805c9023) (w 0x23f2173c56705cd 0x14d448b48fd8ae6 0x1d4e0078752922f 0x228a432c78f10c9)) (q (w 0x2c48148a38f9a 0x24b62ba892c9207 0x96a459c3011165 0x7244b1425b8312) (w 0x1ffe28387fe926b 0x25523f7c1c30fdd 0x2442149558276 0x159e2b388629087)))) (q (q (q (w 0x14fa4b1c5730ac9 0x15bc333453f8ada 0x264e18182148ccf 0x7e24cac56f08e9) (w 0xc0c3a441f98f1e 0x19603283a2932f 0x24da1d1c7d10bb5 0x2404045db8ad2)) (q (w 0x73430c407f80fe 0x91e23082468103 0x2002230c46311f9 0x15d4459461988c6) (w 0x1fbe00587ee9003 0x159a421c19d1085 0x118c4b145678a56 0x22ce2b588f288c7))) (q (q (w 0x265a333c18f0ccd 0xe8403248f38aea 0xe860bd862880cb 0x198e33184fb09ad) (w 0x17aa46dc02911b5 0x186a47ec6fd076e 0xc8a4b1c5cd076e 0x3b412549978546)) (q (w 0x158c2ab846e8497 0x1874459870a9333 0xaa415187d89337 0x2676014828a8fb3) (w 0x13724cfc1311135 0x7340d849a1816e 0x1d442e949a38026 0x61430b49a58be6))))) (q (q (q (q (w 0x92e1258016934f 0x23c607688f11135 0x195a4d4c20b064d 0x195e00a855b0f36) (w 0x4d44d5c0e302e1 0x14dc02e875a935b 0xbc43ec49af8612 0x26924d8c329064e)) (q (w 0x1a3c4d8819b033a 0x23b41838563135e 0xc24344830b0eb6 0x26960cb887e8d1f) (w 0x26621cbc3970941 0x1f641924999860e 0x67411b82350c8e 0xf042e9864780ba))) (q (q (w 0x79c08c828a935f 0xc1c2b187d90476 0x1a3c18582ff0cf2 0x46618485d311da) (w 0x81410484a900b9 0x26bc4cc86470232 0x19e4185868f11da 0x135a02ec30905fe)) (q (w 0x79c4c04119892a 0xc1e0cb890885ff 0x176184805d0d11 0xc262918265050d) (w 0x16fa185c68d0649 0x12a60068013002e 0x5ac3da45d38e36 0x1c2a0b5c00f0ef6)))) (q (q (q (w 0x152a323c70709c2 0x1e6c2a5468988b2 0x1f6607582868d1f 0x1c72476c3b91321) (w 0x1c7638d871709c2 0x16fc37784e110a1 0x1c740068013002e 0x4c00b81b68e3b)) (q (w 0x6c24ccc47f001a 0xee437c49af802e 0xf4c44849b18bce 0x26d622684609367) (w 0x18fa4dbc2370fcd 0x68c19349b988c2 0x26f60d1823a9377 0x10243da8369104d))) (q (q (w 0xf4c46d49bf880a 0xfbc44a84f691b7 0x1d7431c489592a2 0xae015899c8ebb) (w 0xfba3fcc22b0ff1 0x173a1f7c8950412 0x3c414348958456 0x13e627c896a933b)) (q (w 0x12dc2b484e10a79 0x257c15b89989383 0xac44cc495f8a46 0x1742fb49c3854e) (w 0x4c00b85f0938b 0x1806300800d0c02 0x5c009800d0b81 0x266433149c78e1e))))))))) (q (q (q (q (q (q (q (q (w 0x19624e4c2ad0552 0x1bcc00b8013001a 0x273602e82ce9397 0x116022805d0ced) (w 0x148a33bc05d0eb1 0x14d416749cf89ce 0x174186869093a3 0x275603886f893a7)) (q (w 0x275e29985310d6d 0x172a4ecc56f0ac9 0x6a4edc187030a 0xbb419249dd8026) (w 0x214600b885093bf 0x15924f0c06d0eb1 0xf4c2af49e382ce 0xdac1ba873293cb))) (q (q (w 0xd9c1b7873286d7 0xeb623483ac93cf 0xb324f4c19d064d 0xa40b842cd80ba) (w 0xa440be831693d7 0x227e252889e93db 0x18724f7c0770f9d 0x1c1a344c70b0d12)) (q (w 0x14824f8c5050a0e 0x1b32240c4850902 0x8e2290c81b0e6a 0xcfc451481b83da) (w 0xc9a4f9c337066a 0x15ec38249f5846a 0x5cc099877a93ef 0x27ee236857a93f3)))) (q (q (q (w 0x27f622484450b41 0x260243dc41910f5 0x215c1a649ff8992 0x11d41b1851290af) (w 0x4c42c543638832 0x2806408877a8833 0x27f4287c50f08e1 0xb9c18b887b0b02)) (q (w 0x211e099884685cf 0x15e2287c50f062d 0x174442412f825e 0x15b402e831690f7) (w 0x1742b2456d85b6 0x2816095861c9407 0x2262503c05d13c5 0xbbc32e489981b6))) (q (q (w 0x282e13782fc9413 0x1492504c2eb1411 0xb32506c4eb056e 0x14bc4524a0f85c6) (w 0x14bc02e8988914b 0x2c405a81709313 0x284e10381569423 0x48408e80250fe1)) (q (w 0x1c0a012c26704da 0x139c2a547f18a6a 0x285e135854a942b 0x232250cc5351405) (w 0x41c148c98336 0xe0e25289ce8003 0x18aa50dc2f10cb9 0x9e41654a1d8452))))) (q (q (q (q (w 0x288623b8916943f 0x229602e88a50e15 0x84a48bc4b5122d 0x288e02e85c704ee) (w 0x288c512c2290e09 0x59c452870303ee 0x1c2c34086990d62 0x17416548a58d8a)) (q (w 0x1c2c2b58986944f 0x261e358805d02ce 0x1c2c2b5887b0d61 0x17450f821890f7) (w 0x1bc250fc70b0a5e 0x1a0450f8a2980ee 0x287e34c887b0d62 0x4ba515c1a30bbd))) (q (q (w 0x7442bf82d1025a 0x86402e81d304f2 0x17432d86ff0db2 0xb8434c852f0d02) (w 0x21ec50f8a2905be 0x4b6358870b0d02 0x4b4097c1f70e05 0x4b60b386810d62)) (q (w 0x18e2170c9f10ac9 0x14bc4e6412d825a 0x287e4c8870290f7 0x1c0a514c2b70649) (w 0x1874171844d13ee 0x86c47d49f7832e 0x25541da899101fe 0x5c438280290de2)))) (q (q (q (w 0x27dc094870302e6 0x1c2c452812d0d62 0x172438140ff930e 0x21ea4fbc1970c3a) (w 0x287a097c681025e 0x8d438285df0782 0x86c15b82bd0cba 0x4bc1698327064a)) (q (w 0x1a0435880ff13ee 0x261c452812d0e16 0x59c50186b081ff 0x1d5c3f88577025b) (w 0xc52097c6b10d8a 0x9d613a8a2500ba 0x280c13a88090e05 0x59c2bb869900ba))) (q (q (w 0x1ac43f886b10d02 0x116450a42758d8a 0x15dc0b3805d05c2 0xb8616c861d05a6) (w 0x14cc34484e70e0d 0xb4c16c812f05c2 0x1a6435886c504ea 0x286a097c0ff0a6e)) (q (w 0x1d5c096427585da 0x1fc4170c7090ade 0x12944af43158d62 0x202617882750d13) (w 0x11dc40489171299 0x1c0c27387bd1013 0x2026273880890f7 0x1c0c0fb805d0f11)))))) (q (q (q (q (q (w 0x4bc43d86810d62 0xc54358868101fe 0xc544f88906862b 0x1a040b386990d62) (w 0xc5635887f10e0a 0x71c3c4c0b904a1 0x202424187bd09aa 0x253450a8703073e)) (q (w 0xb4c34086b109ce 0xb8409780ff062a 0x1c142b9812c81ff 0x4b407f89f0825b) (w 0x3fe35887f10d32 0x1ac2096c4790935 0x25ea097c70b0eda 0x1de430e81330262))) (q (q (w 0x5e40c4881101c6 0x199c18b85df0bfe 0x9cc02e85c7044e 0x3fc35882db0aee) (w 0x4bc31c86810e12 0x874173412f8e16 0x14bc2bb805d0c56 0x1bfc36c86f105b6)) (q (w 0x59c340829d0cb6 0x1ac438486390306 0x1de2113c70b025e 0x113430e81350326) (w 0x1ec026897a85c3 0x6443bc81750bbe 0x174170850f02f2 0x14bc2bb816704e6)))) (q (q (q (w 0x3fc07186b105b6 0x1c2c07f8227102e 0x4bc14f85ff051e 0xd8c4fe42278e12) (w 0x18ac29e82010b02 0xb6c29785770b26 0x1bfc36c818309fa 0x1c2435881670cb6)) (q (w 0xb842c942018e0e 0x1c1c32382010c72 0xa7414c85ff044e 0x9cc384812f053e) (w 0x1ac438582db01fe 0x80619c8588825f 0x89e2c385ad083d 0x8ba14cc9230e09))) (q (q (w 0x17416782cb014e 0x1c2c50e8680814f 0x8be36287050d62 0x38c45688f11401) (w 0x18e42ff85df0566 0x5e40c1818f0322 0x1b1407f812f045e 0x8be27e8706825f)) (q (w 0x273c50a837508b5 0x9844a8429d8f56 0x152a165c1c709e6 0x12d451042e18886) (w 0xc56279895085cf 0x1dea19cc4b31301 0x1de40ba8811009a 0xd8e0718273133e))))) (q (q (q (q (w 0xacc251842d0a51 0x1bc4114838c883f 0x17438486810e0a 0x11821c6c1670d62) (w 0xb4c14c445b8886 0x1b1435886810aee 0x152c27983388533 0x187414e845b0452)) (q (w 0xc643a482d9051e 0xa6438286f10452 0x1c0c1c6868103ee 0x1ac402e86db0e02) (w 0x4bc362857701fe 0x17fc1b185de825f 0x63c0c886390c3a 0x4bc0bc81830312))) (q (q (w 0xa12097c6c501fe 0x260214cc26104ce 0x73c4c0433989e6 0x4d40b84363842e) (w 0x70c0128282871b 0x27d432e402584c2 0x4bc15182a91412 0x8dc50444b381fe)) (q (w 0x4bc25983250652 0x197413a89f48967 0x3fc09782a30552 0xca411b82748a1f) (w 0x143e097850f064a 0x162627f85030e59 0x17921bcc3790081 0x16b649e85dd076a)))) (q (q (q (w 0x148c1f483750861 0x186435045c78a4a 0x18ba32dc6970c8f 0xae429246679316) (w 0x1f3438b468189e6 0x1b6638b88508d33 0x224a37fc8eb0c7d 0x16b423a47018452)) (q (w 0x1db60d882848e93 0x213a3bcc00d0026 0x234432048098452 0x21ee281862490a3) (w 0x189a449c1d71301 0x572452c6130a02 0x5c4ee48d180c2 0x11343124907801a))) (q (q (w 0x234617b88d0922f 0x24f622980c502b1 0x56a3bcc0810ef1 0x1db24c3c0c305ea) (w 0x7ac145476d836a 0x9de13b89ee83d7 0x1be2182c3050636 0x9343ec498b89fa)) (q (w 0x15d449149dd854a 0x14fe26f853e9247 0x27de0c481910b99 0x8be2c4822f0e11) (w 0x1492500c1d9036d 0x5b215cc2b909d6 0x1bda0b6c0e100f6 0x56250dc6f5096e))))))) (q (q (q (q (q (q (w 0x5c2de4a1f8732 0x1872510c013001a 0xc0c18c487b90f6 0x21de0998876944b) (w 0x16c2516c4590a99 0x28be009800d002e 0x28c617d820b02b1 0x444215805b0131)) (q (w 0x7ae0f581248223 0x148a519c4eb0a45 0x5ec30b4a35899e 0x28e629986a8946f) (w 0x4c00b85050b4d 0x18ba51dc7d5001a 0x185251ec6410a0a 0x14d44e34a3f82f6))) (q (q (w 0x14d43904a419172 0x1594521c9d70d76 0x1abc29a86f4948b 0xbc41768998948f) (w 0xbc41768a409493 0x1af429a87229497 0x18f429a8630949b 0x5ec0c085cc949f)) (q (w 0xbc417685d294a3 0x71c176895094a7 0x225644a863e94ab 0x22e252bc1a5064d) (w 0x24443214a599406 0x296e35e87310c4e 0x258a52ec52f0d6d 0x23f623a88fd1106)))) (q (q (q (w 0x258e29a852d0d7d 0x297e2b9856b0e55 0x1a7a1d0c3a10c89 0x1c7a530c6910a6a) (w 0x1792531c6b903ee 0x29962f185eb1322 0x299e35385010e61 0xa2a470c2ed11c1)) (q (w 0x5c3bc4a6981c6 0x231c3ec4779839a 0x71c11d48c781d6 0x24542e74a6b8386) (w 0xed44c8491594a2 0x1abc03b863094db 0x24ce49986b894df 0x29c637b822b0bb9))) (q (q (w 0xb4c539c8bd0eb1 0x274e4e9804494eb 0x29de45c852f0ce5 0x29e6299852f0e5d) (w 0x29e435f852b0d75 0x29ee27f86fa94f3 0x29f637e89890c35 0x1aba502ca050d61)) (q (w 0x13bc4a84a7f94fa 0x21ec2b24a81838e 0x18140c786cc90f7 0x60c0bf85f89507) (w 0x60c0c785ee950b 0x172c11a8600950f 0x17b2544c18102fe 0x1832545c17f02f6))))) (q (q (q (q (w 0x2a3654585ef030a 0x1aba517c713145d 0x23ac37a48b7916e 0x181447585fc951f) (w 0x1bc447587049523 0x2a3c27f88b69527 0x22de3e186f70df6 0x2a3e2fe841d0df5)) (q (w 0x2a564b788eb0e51 0x1af254bc1a30b59 0x10742e94a99883a 0x17a420e85ca9537) (w 0x11c42398a8f076e 0x18463088642953b 0x177a54fc23513d1 0x241a550c5ff031a))) (q (q (w 0x6342e64aa38bc2 0x2a7a4edc9db0bda 0x10743984a9f85e2 0x2a642fb4aa58c16) (w 0x2a9e22686269533 0x2aa630d844d0df9 0x188a001c003065d 0x23ac197c72b089a)) (q (w 0x1c2a555c4711552 0x1cc2556c60b0826 0x25c44184aa7954e 0x197627f865c9063) (w 0x2abe11b81a312ad 0x1cf2558c1a30651 0x11c42398a8f076a 0x6040c685ee9567)))) (q (q (q (w 0x173c0bf85ca956b 0x29ec3784ab7956a 0x2ae650d86fc94f7 0x1ca255dc5670db1) (w 0x2f255ec70509fe 0xfc406340bd8256 0x272a063c15702ba 0x68c192884905d6)) (q (w 0x24221f8c8310b5a 0x2aac2d68a2f0346 0x2a5c555483188ea 0xfc41da88311092) (w 0x16b21f8c47507e6 0x29dc2b24831846a 0x1f0c2b24a778f86 0x1f0c44285d6952f))) (q (q (w 0x1f0c44286149557 0xfc608183f0957f 0x1f0c3578a7b1109 0x13fc54a488587e6) (w 0xbbc4dd4ac187e6 0x2afc53b8aab1062 0xab444283b71582 0x40c23a83f10546)) (q (w 0x8d419043f1889a 0x258c52e48318346 0xab43d38564910b 0x18c429783f30616) (w 0xfc40bc8a8d02fe 0xfc623881030f86 0x1e9c31f84630c6d 0x1a34318852f0c92)))))) (q (q (q (q (q (w 0xfc40bc8a8d02fe 0xfc608183f30f86 0x5fc39588eb0df9 0xfc61f886450f4f) (w 0x26ee1f98ac114f5 0x1d2411b8aaf0fe9 0xaa40e081c31376 0x14dc1f8817f0206)) (q (w 0xbcc12447f58826 0x297604087bc8493 0x285434182ed1492 0x23ac3934a7789ce) (w 0x2aae209817f0df2 0x2aac27385c714ed 0x40c4dd82ad0fa6 0xfc428183f302fe))) (q (q (w 0x2a5453d49bb8826 0x2afe20987a6952b 0x2a5428183831555 0x13fc1f9817f0206) (w 0x1fd44dd8abf0552 0xfc620983f08feb 0x28542188a4907c5 0x273c3d585c706ea)) (q (w 0x23ac35c49bb89ce 0x2a5c2998a498d5e 0x40c1f889bb1556 0x1fd420983f302fe) (w 0x14d435c43f1855a 0x2a5c4758a958e3e 0x1fd4209817f116e 0x29221f8c3f1116f)))) (q (q (q (w 0x5fc3d385650a5e 0x221439247a78826 0x1f0c3d3488592c6 0xe0c45b47a78fea) (w 0x29143d383f10552 0x2aca1f8c7f50f86 0x1fd621c87a78886 0x266c10d8a090645)) (q (w 0x1c0c38283b51322 0x137245bc70b0de2 0x2aae4b28a49892a 0x1cca51ac4871469) (w 0x102255fc96b091a 0x126a560c28b0932 0x2afc28c828107fa 0xf4c5558a351072))) (q (q (w 0x28d652482848a33 0x1d240d183e908bd 0x124c42b4a498816 0x2194524873306aa) (w 0x21243fa838500a6 0x28d41268081123e 0x1f34560851913e6 0x215e45b83d31102)) (q (w 0x2926081817f07e2 0x8ac5048a2b064d 0x1c0c4c8899b0436 0x1c2c3788705076a) (w 0xf6c1f587329413 0xf4c48e84d90926 0x124c1f1843287b7 0x9f4204840506aa))))) (q (q (q (q (w 0xab450483d307b6 0xfc40bf81031492 0x1c144b788ea87b7 0x28ac19443e38de2) (w 0x26444cd821b0456 0x1bc438283b50e06 0xf6c154817f0e16 0x1e9c21e499b87e2)) (q (w 0x1fd44f9891f00a6 0x22045608a350a32 0xf6c4cd83d30552 0x26421edc17f0206) (w 0x8ac4c847a78782 0x68c259499b8782 0xc8c11b81a68967 0x7040e182fd064a))) (q (q (w 0xc8c103815e9413 0x82c191415f85de 0x69a515c235013a 0x26f4192415f82be) (w 0x135c0e3826f132e 0x198e14284950cc6 0xc7e177831f1425 0x26f615180811391)) (q (w 0x22f2418c2ef1061 0x1fdc0d387cf05de 0xfac26d48bd919a 0x284e268852289b7) (w 0x282611b8ab11411 0x1cf4391899b0bd1 0x268a524caa5083a 0x20c40d1832505d6)))) (q (q (q (w 0x1d560d187549347 0x6da4e4c2a31391 0x265a555c0f101f2 0x233411d81a705d6) (w 0x2f430d4ab1838e 0x27bc35786fd1552 0x9bc4d188c10436 0x13e4291899d1562)) (q (w 0x1f4c3e1848f116e 0x2f64b281cf055a 0x1c7c4cec9b50c41 0x16f2561c7250dea) (w 0x194437785c11222 0x259401780bc958b 0xf6c1f8817f0206 0x18740d18ab0817b))) (q (q (w 0xab438586b11312 0x21861c28860958f 0x68c562801510de 0x192415687d31562) (w 0x3e41fd88b50816 0x99432488b5158e 0x8f4058825504c2 0xfc40bf8103017a)) (q (w 0x2aec2e940bd87b6 0xbbc4724abb8ce6 0x2b1652d872291cb 0x2ac43a488bd1535) (w 0x1c9a45ec17f0206 0x13f45548a9b876a 0x2a5c5628ab308ea 0x218c38b4ac59486)))))))) (q (q (q (q (q (q (q (w 0x107452d4ac79272 0x268c52dcac3158a 0x22dc07888bd158e 0xfc40bf81030f86) (w 0x73c1ed8a43017a 0x2922017c285005e 0x5fc45bc7490206 0x2b143aa8aba917b)) (q (w 0x1d545534a498f86 0x1cf438d84a908c2 0x40c524841d151e 0xbc15188bd02fe) (w 0x296a017c0bd07b6 0x2ac40d1817f0206 0xa0412a8299064a 0x2f401780b104fa))) (q (q (w 0x13e2017c3db0206 0xa2c24782ad0612 0xf0c51540bd855a 0x10cc1a583470102) (w 0x1024202886b06aa 0x95400880b90106 0x159c3934083850e 0xed455442818e56)) (q (w 0x29ba184c47108ea 0x1f0c10b807714fa 0xc9419181a30436 0x2ac4143823d04c2) (w 0xa0455344a98546 0x157a140c4710612 0x21ae480828d0172 0xf6c01780bd116d)))) (q (q (q (w 0x12a404148b782fe 0xf8c14581cf03b2 0xfc41ed802f017a 0x21aa1f1c10302fe) (w 0x12a6480828d016a 0x2acc140841d154d 0xf8c1518abb0eaa 0x5fc01780bd0f86)) (q (w 0xbe45b83db0206 0x17a4391899b0e51 0x5fc30c40bd8e62 0x24040ec897a8503) (w 0x1ca414086fa87c7 0x21ae0e188928503 0xf6c01788938552 0xf6e0f9849a805f))) (q (q (w 0x1c9c45bc4fd0e51 0x25ee4c586fa917b 0x26ba3f8c7f10d61 0x262e00981cd001a) (w 0xa2a406c2ed1019 0x129424789bb0a32 0x14c48f4519939e 0xf4c51a87f5087a)) (q (w 0x11c422180f90f1e 0x2b024d7c5191526 0x186437849bb87a6 0xbc404046f18e0a) (w 0x10cc1a083450996 0x101c56083a709a2 0x75c24c84950de2 0x26bc143828b049a))))) (q (q (q (q (w 0x279c04e44cb8a32 0x14c028855b0ece 0x100426c823500b2 0x2aac4cc87f510c2) (w 0xf4c19b847f0926 0x9f45498749124a 0x132c15482ad0546 0x2760bf8a9280b3)) (q (w 0xda424983a70865 0xf4c1d3c4050812 0x132c1568059013a 0xbc1f8817f0206) (w 0x156e45d895080b3 0x101420483690865 0x168c1bf801e86d3 0x159428485990f42))) (q (q (w 0x14263b4828a803f 0x1c8c54783b5003d 0x1cf43758719149a 0x13241398519003f) (w 0x1664156801e8b33 0x105c264810304e6 0x1f0c02c841d0836 0xce200fc02f07e2)) (q (w 0x1664b58525091e 0x21bc48c8861027d 0x1e3c02c842507f6 0x25ea19cc7d301e2) (w 0x290c54b88bd076a 0x11c423a84430672 0xb8219cc7490492 0x25ec36c846105e2)))) (q (q (q (w 0x127428b88bd09fa 0xffc1fd84f703b6 0xf6a0edc28f079a 0x22f42b242e187fa) (w 0x1964029891887b7 0xd541ed86190de6 0x1fd419982e10802 0xa0423c8a4303b6)) (q (w 0x9fc0bf8a930206 0xce415182ad0552 0x1f0c54980f901e2 0x7c01783f102fe) (w 0x2b042478a1283b7 0xa2c14383f1013a 0xbb44c1427f83b6 0x57c4664281838e))) (q (q (w 0x9540408083016a 0xfac1f683e90502 0x10141b4834b068e 0xa2c0ec828710d6) (w 0xbb42ad89968107 0x20c05c84d104aa 0x7c081828704fe 0xfc4017809d03b6)) (q (w 0xbc442f854a8107 0x1da421983450026 0xf3448083e309ee 0xd2c254415f87aa) (w 0x57c20483690932 0x20c15182ad0552 0xfc40bf8103013a 0x20e0ed802f003e)))))) (q (q (q (q (q (w 0x29ca02cc40b00b1 0x2a3c529872300ee 0x1f0c43580591532 0x219204ec41d0206) (w 0x153427b84bd07ca 0x2a3c529845b0a96 0xab415485d30e7a 0x5fc081809d0546)) (q (w 0x7c0178083083a 0xbe4068254803f 0x20e00f86ff0c6d 0x2763248aaf0d19) (w 0x1a320afc52f08c5 0x7c08183251412 0xaa43aa87e683b7 0x173c00f81db0546))) (q (q (w 0x20c0bc8a8d156a 0x18da041c01f0206 0x2720edc01f1372 0x2254263409d8346) (w 0x76c226860d013a 0x18fc1da849d0c8a 0x102c20e864312d6 0x76e00f86370106)) (q (w 0x2a3455a809d0b9d 0x107432181db013b 0x20e00f81030106 0x18da0edc2ad0a31) (w 0x40c31f809d11d6 0x40c0ed8059003e 0xed430882ad0106 0x16600f863f0c6e)))) (q (q (q (w 0x1640bc887f1519 0x173a041c0830206 0x1645468ab50eaa 0x20c15182a90fce) (w 0x190200fc01f0206 0x50c2f6405990c6 0x192411a81a30c02 0xbac30040839182)) (q (w 0x20c48885ed1062 0x180c302899b0b96 0x7c3e185f70c16 0x1c7c4f085e48107) (w 0x178a04ec7c30d72 0x24442e641438fe6 0x17aa13fc7f30bae 0x50c13f82818fe6))) (q (q (w 0x192410d81a5013a 0x28ba0a1c86d1182 0x188a170c81305de 0x1c7c17088290b92) (w 0x271a19cc72b0d72 0x18821edc81305de 0xf9639283db1106 0x3400b81b112c9)) (q (w 0xbbc00981cd0102 0x123c29143e99026 0xfc6275829907db 0x17ac036822b0eb1) (w 0x69413fc27f0d7e 0xfc417e820511f6 0x50c19c83e507d2 0x20e3e187d30106))))) (q (q (q (q (w 0xc601883fd06b5 0x259429184cf0936 0x75c44f84a50516 0x18041758a8c86b7) (w 0xfa41f882fc87fb 0x1924194820507fa 0xfc61ad87d302f2 0x20e00f835b0106)) (q (w 0x24442e581a30bd9 0x180c19286051336 0xed40ff815e8867 0x18142fe885700ee) (w 0x7c3e185f70c16 0x86c184809c82bf 0x21b41928323034a 0x121441c87c488c7))) (q (q (w 0x266404088b91406 0x258c409866305de 0x118c1f283390612 0x10ca0afc08302be) (w 0x180c0fb852f1262 0x8f43e185f70c16 0x1d22184c1d7050a 0x684219c329046e)) (q (w 0x704184846305fa 0x57e00f815f0386 0x8142e58a0907f9 0x7060bc83250652) (w 0x29442f08813120d 0x27ec4c843098302 0x204c1ed82e10ce6 0xca4102821b05a6)))) (q (q (q (w 0x1872170c179064a 0x185429789dd0192 0x1f0c1d082fd0c4e 0x177c27f8a028193) (w 0x178c2eb80eb12c6 0x75c11b828b017a 0x8140e080c905c2 0x5ec0c083250652)) (q (w 0x20c00f815f02f2 0x32611e89888107 0x8ea0afc3b50bf9 0x244431341c18412) (w 0x218c30442e18e46 0x1b6443185d287b7 0xff6409886d05de 0x1f6435d80c90c49))) (q (q (w 0x3262b2822f09fa 0x20c40d189090c01 0x266c48885cb0bda 0x17dc30586050c06) (w 0x1f4c1f4886c88c7 0x9fe3e1827e890b 0xbf414c826f07d9 0x6941f6c329046a)) (q (w 0x50c1f2833904fe 0x21ac00f8463090a 0x10a443d41438106 0x188425b821b0bb6) (w 0x5ec1d083290c46 0x29e4242814302f2 0x7c041886b08c6 0x32414041438f86))))))) (q (q (q (q (q (q (w 0x2f453c821b013a 0x9fc19c409d8f86 0xff404e832307ca 0x1f0c53c801f08c6) (w 0x1f641178a96813b 0xca411a82fd04c2 0xff404e81a5064a 0x21ac00f84630286)) (q (w 0x2763e1808314f2 0x86c2c9846d1045 0x189c310862505a6 0xe8419283290c46) (w 0xff404e817902f6 0x7c3e184630286 0x20e041886b14f2 0x29fa019c0eb0065))) (q (q (w 0x1724358409d847a 0x1c0c30e870b140a 0x9bc46040c98822 0x814505414394d6) (w 0x9fe0d288fb0c92 0x95402082630245 0x4841f380ac8247 0x2b607587d9080a)) (q (w 0x2a5c4b281ff0139 0x221424787f70b5a 0x227c231848512d6 0x7c1f880830816) (w 0x177c4cd870a813b 0x1422140c7050e06 0x274140433981d6 0x7c44f84630672)))) (q (q (q (w 0xbf204ec0830816 0x69447d8649046a 0x118c24284c1013a 0x7c041840b113e) (w 0x50c2478980813b 0x102c4b583398a4a 0x121413f809d0106 0x7c44f852508c6)) (q (w 0x172a04ec0830816 0x182c30286031336 0x68402088c684ff 0xf3c0eb803306aa) (w 0x233c202828b080e 0x104413f828101d6 0x118a019c40b017a 0x20c04e80331412))) (q (q (w 0x143429e43e5803e 0x28bc2e984b70aca 0xb4c11b89c70ce6 0x2214409886d0652) (w 0x1af21f3c831034a 0x2b4064873105c2 0xf940d283e7015b 0x102c00f87c30066)) (q (w 0x48a019c09d0106 0x101c20283550172 0xa0407587d9119e 0x102c05e827f0822) (w 0x218c30340bd90d6 0x32644287c30c12 0x694056886b07f9 0x27401980bd0192))))) (q (q (q (q (w 0x1f0c041840b110a 0x7c447d4033803e 0x11ca041c1a1090a 0x20c27c409d930a) (w 0x1e9c2e740839026 0x1a3410d82370c7e 0x2b60d0886d0652 0x277414581d70101)) (q (w 0x17ba05ec0eb0fb2 0x18f4322801f015a 0x15ec31f40ad8066 0x1834064c44d05c6) (w 0x18c4322863d015a 0x10a424840338066 0x18043aa827e815b 0xcc15582a90546))) (q (q (w 0x17243014123803e 0x182c09185ed0256 0xcc15585ef0bee 0x1d643014033803e) (w 0x86c2fb87c30247 0x172c2f7806d0646 0xbcc46b801f0492 0x14d4301427f8066)) (q (w 0x48a170c5650503 0xa042fb406d80da 0x172c115806c8247 0xa8c15486010eaa) (w 0x17bc2fb860504fe 0x7c3e182f311ae 0x76c019406d8066 0xa06458873284ff)))) (q (q (q (w 0x102c2fe8077076a 0x2a2c27f85ff0996 0xcc30285ef00da 0xb8400f827f0c12) (w 0x9fe00f85f70f86 0x13cc45a840b1521 0xc8c0d382350c02 0x17bc5458033064a)) (q (w 0x9fc00f886b00da 0xbc4176860087cb 0x9fc019886b07ca 0x181c29983db003e) (w 0x7c2fb87c304fe 0xed4205828084ff 0x17fc2fe8a9100ee 0x17bc0368a8b09fe))) (q (q (w 0x9fc15686090c0a 0x17dc3e182e1003e 0x16d43034281803e 0x9fc15686090502) (w 0x7e00f87c30bee 0x135419a879b14ed 0x139c25284a3090e 0x26ea13fc2ab139e)) (q (w 0x7fc384828181d6 0xaac37d8077076a 0xaac49c827f0e52 0x24e413f862702f6) (w 0x29342b242e18556 0x1f0c49c82e104fe 0xcc00f82ab00da 0x7dc53a82ce85c3)))))) (q (q (q (q (q (w 0x29ec3818a0500ee 0xaac14042cf8ab2 0xa0416787a48503 0x7c03687c30556) (w 0xb3e17084ff0a16 0x1bd41edc41111d5 0x2a5c29a87f10e3e 0x1abc1ed86b087cb)) (q (w 0x7c14083e50d72 0x2882140c2cf05c2 0x212430f82ed046e 0x5ec52883250652) (w 0xcc14082cf82f2 0xa0600f82ab00da 0x1be403b83b503fd 0x7020ffc5030e4e))) (q (q (w 0xc94191854d034a 0x1b6c13a841f0f36 0x9d6155886b045e 0x1344170c55b0645) (w 0x1f640568ac114a6 0x21ac0ff827501d6 0x29120ffc2ab1272 0xa040ff87c30502)) (q (w 0x20da0ffc033003e 0x18943ec81f70256 0x13f411786bb0e42 0x1f0c5228a430a16) (w 0xa0400f82ab00da 0x1b401982cf03fe 0x2142095c01f0556 0x1f0c056863904fe)))) (q (q (q (w 0x293c31d801f0556 0xb820ffc12b0066 0x2f456084d105e2 0x1d7415580eb0fb2) (w 0x18ec31f8637076a 0x7fc32180590c86 0x7c01987c3149e 0xbb44db40598256)) (q (w 0x694192832905e2 0x2f448a8058817b 0x1b400f82ab0256 0x69443e401f8066) (w 0x16630f8a208067 0x2a74552844d1281 0x4ae4ed806d91fa 0x182c30189910c09))) (q (q (w 0x86c5328749031a 0x16b414580f712de 0x23340eb835b0652 0x1c120ffc01f032e) (w 0x27213ac6050826 0xa1414584d102ca 0x2afc00f8967091e 0x16b43a4840b0a4a)) (q (w 0xd6c46681ff13b6 0x5964be8702813b 0x102c4b780f70a11 0x276c00f809d0e92) (w 0x104c358409d83fe 0x102c42a41ff8bee 0xca417f88cc8503 0x27400f8197060e))))) (q (q (q (q (w 0x13e40a18522859f 0x23f420583388287 0x27416789db0286 0x1b616789db00da) (w 0x5d4099802b0ed9 0x276c47e409d82e2 0x3dc3da809c8287 0x3cc3b642cf933e)) (q (w 0x73204ec817013a 0x2741948307046e 0x2760ce8831108e 0x93414c826f0231) (w 0xc94194823505fa 0x7c036809d033a 0xb8603c83ca8533 0xbf63b681d90aa9))) (q (q (w 0x73217fc0f31185 0xce64188aaf060e 0x127443589a30935 0xce42df84e10a26) (w 0x12cc19885030826 0x6dc2d382cf0eda 0x267c17f88470b86 0x211c37785f1033a)) (q (w 0x1b40ce82ff133e 0x192219cc299003e 0x164a1adc19d07da 0x1bbc2de85bf089a) (w 0xb4c17083cb8b4e 0x67447882ff064a 0x1b414c833906b6 0xb8c1e5406d803e)))) (q (q (q (w 0xa6632886ef0b7a 0xce64a380f702e9 0xd6e24281e711f5 0x10609281eb0081) (w 0x192447d835b0f05 0xcec19f8041085e 0xac3b6824d0f66 0x13440b82870516)) (q (w 0x66c071817102ea 0xcfc21781208083 0xb3c12a82630676 0x134143802b0eda) (w 0x267c071817102ea 0x1e0a041c19b0106 0x20c1928329004a 0x96071819b0082))) (q (q (w 0xccc19e845f0871 0x2743b68335067e 0x8f45074041902e 0xa1c32886ef0b7a) (w 0x5d4026812911e2 0x1040418a7902e2 0x5d402680251022 0x1b40cd80e302e2)) (w 0x25803e 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,817138957293746668692014956615),(1,1522279351851835399),(2,36271648783038509220282407),(3,15089733908562725388294),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(15,7121267458053705023535),(18,76169447907697035234230319),(21,101167351849095),(23,9335142493366089310354),(24,14564253847),(25,869295894494912657),(34,770094),(44,810742502202245148),(46,516155),(50,9334975844785841119373),(52,626464157735231702525732356240),(57,16617053865335653605904364094353457167),(63,10604380303),(64,1026919683100868776),(83,20273039378020927273554197639621591080),(84,534854176828936409132123234440),(86,1121514517064769689),(94,76471679362586950310699038),(99,465519862336850895076083253388),(100,5829734136073471377437),(103,4353683833214512390169),(115,101167351931015),(126,76473745663674070997852354),(127,14362787926),(136,338959124852897837638193787327510108815499),(140,134156727500967),(141,1121515068766748853),(145,10201554968),(149,76171476923427312362324062),(150,133056477839526),(151,14362869846),(161,76168082704498952174813272),(162,9135411188751258165245873797788206449078548275226),(165,121508115734677),(169,66801121396443998319747208),(175,83570467676184),(178,117657945587801),(179,95),(180,139101778206877),(181,7195054434899507363926),(182,5903674260600472608903),(214,105563720646689),(216,873790146729820294),(217,1409195),(218,873796743799586950),(219,124804368777350),(220,14905419600110310195234),(221,873791246241448070),(222,873793445264703622),(223,873797843311214726),(224,130304007536784),(230,107214464712872),(234,1468216364308684806),(237,9335174031207864656024),(240,6715331001493094449206),(241,76171514204266814009647305),(249,15638143161),(252,1089992070465749196),(255,117657945448506),(256,19940833825797127918112948866492416054),(275,2434136767347830231678982132613144),(278,123616834470152191827386402),(279,136355683942519),(288,9187523508080217874630),(289,16616688732438838669006218255830958086),(291,47834259185689),(292,1139516820946133137),(293,68915560944106289157628051),(296,100067639189650),(297,133053122248883),(298,133052988022930),(301,563001636373930013),(312,9334899265998580588684),(314,117657945636953),(315,35968457975834282608156703),(319,76473745663674069386977433),(320,133605092409433),(332,76171477310739079473741958),(334,626472924476817976968210743453),(336,2434136757675242939008448914014232),(348,1121529912375025817),(352,136903694557337),(354,74960522106096258303393944),(357,139104932503731),(358,549472143847866394),(368,87971601719435),(371,1067477913437691951),(382,7158165463546727645322),(383,824246703410520199),(386,2596443082875446996613553537155103),(387,869295895300268189),(388,58337017233056073467043871),(389,58337459954917691727519774),(391,7453178230496327041056),(394,1139547607540342956),(399,58337496888945382551404692),(407,138548935000157),(412,7932924198398517723281),(424,12416393279),(425,1468220762355195910),(433,599218596354145338991917260814),(436,9150553451042148909206),(437,133606300901577),(444,1049431081818857606),(449,1139547611231355049),(451,13691871370),(454,87971601817750),(457,14094540954),(459,297137347420929252496962289698),(460,1026942225639678146),(464,1134993977985957921),(465,1117010360701239328),(467,76473708770178776282890390),(470,355825057190371342),(482,1712272),(483,65289410570967669760229521),(496,299615645129814349365647892512),(497,8929048372880402890838),(500,616563055457131904160771580057),(503,9335169527058145902769),(508,531473140380385302),(524,720663362091032723),(527,136902688039065),(533,9187505488733100589209),(537,477900471987579202282359291936),(551,307039356319737415769300418588),(557,121503618818080),(560,62128581632032),(562,963870386017198219),(563,396364601467789343),(572,1982691),(576,16711983320),(577,15906472108),(591,1621357445551554600),(592,1621361843598065704),(597,1139547610493149365),(604,9187523508080217874633),(605,13429788191944845393964),(607,1026940026280878283),(614,1135041812513849533),(621,8966135552649935339698),(634,76473745596115677668245698),(635,1117027414004367540),(637,1135043461982617780),(647,1139528364207513686),(652,76473745663654827329511576),(655,138549069307934),(656,105562780344367),(669,60453412252694212653424774),(671,9039467613147485446204),(672,9150404803113427607606),(685,139104597016753),(687,1026938926634582166),(691,563016481593081918),(694,562985691509096480),(700,14351864145614343323654),(701,563012083009683516),(702,14942159955973048975366),(703,14315123789751604543522),(704,15089887040847405711394),(705,14647165183078376472610),(706,819740897712545809),(707,14499591248083033849922),(708,136355683164247),(709,720663361889706131),(710,12214476854),(712,968374535870169230),(713,563016481593065532),(714,711649014735487006),(715,8412625134700467560602),(717,14647165200672710262850),(718,3187015),(719,14942313105852063088706),(720,15052993570294320398402),(723,1089951383434608754),(725,3187027),(726,1179729),(727,1121523865061089449),(728,80273610948720),(729,62129386946608),(732,14352192925980401221638),(734,702641815480746012),(735,1116972981198831736),(736,80273610948714),(737,125903880405126),(738,15906513068),(739,9187577548526832779416),(740,4612167936026263920666),(744,576509136116899857),(745,1116991675178483832),(760,684627416971264024),(765,601702334265841999153923293240),(768,810742502202212376),(775,101716839293074),(780,62128313196576),(789,562985691509030944),(790,576508586428203033),(803,819703515995095072),(804,1121502422705299616),(806,819735405792378934),(808,80273610948666),(810,864771402066083904),(811,9335147001364232749195),(813,100061464150048),(814,7896017206049890050167),(815,120960373383315),(819,819741997224288271),(821,139104597278924),(823,1094493471136735379),(825,1135006073687965820),(827,481917598943272974),(829,563012083009781839),(830,1094493471136465043),(831,968361891486474387),(832,1139547609419391129),(833,139104597278893),(834,136354006221005),(835,100063947743286),(836,9187577551823958278313),(838,7121294485151041167390),(839,9335151504963860447420),(844,15369650290),(886,38689795484596856615723040),(887,1134987379708313724),(896,4722875449006468112431),(910,76171477310752275358351477),(921,133605160050886),(922,105562780868657),(923,62127709175878),(924,1089992070465749194),(925,2287612463763440263185),(927,8412692696941886718105),(928,38690090871222504912330807),(929,576509136184016927),(930,48383880863775),(931,101717040849042),(932,648588721394483232),(933,702623118883528763),(934,6825871834553210798168),(935,101167352135703),(936,508958440845156369),(937,8412683683694915035271),(938,106114483200145),(939,136353804632183),(941,1572927),(943,103916064104594),(944,38690090848689662831566896),(945,299615645129814349365647900704),(946,869298093987979421),(949,1117027414004408500),(950,7158165463545855164550),(951,76472675527300427052957836),(952,1121523864993988761),(953,1139547611231568050),(954,968361891486441614),(955,1121515068900958361),(956,8412544060560386654376),(957,963850593868234838),(958,4722659249834732945440),(959,576511335207272479),(960,86322065752122),(962,1067459227176771744),(963,1139531664957218976),(964,116010692018355),(965,107212988186779),(966,64080595611984007657504902),(967,1802435),(968,16980418780),(969,136351656632398),(970,963875885588340800),(971,963870386419589150),(972,7121267458605139001480),(973,1139536064882999490),(974,1117010367546597430),(975,1121530462063755417),(976,14315123807345938333762),(977,16980418748),(980,1116992773750186014),(981,1139547611231617208),(982,972895729294393494),(983,16309330098),(984,123615100291544634567647238),(985,7932924192900087103622),(986,14430003350),(987,1117025761380720704),(988,1116998272918937664),(989,1089988770453708864),(990,1139547611231699122),(991,118208238706835),(992,1139547611231748312),(995,1134992872366907451),(996,100615380688935),(997,7563885732483294199948),(998,16309330130),(999,216198623187427342),(1000,2031745),(1001,16711983288),(1002,819754099772031030),(1003,4612231017208446648345),(1005,38690090871222504845148185),(1006,4612235519711515525162),(1007,716158662750707862),(1008,972895731307823254),(1009,1116998273120780461),(1010,65289669010057027776749704),(1011,810742502202261534),(1012,3947882487389488463886),(1013,869294795654430866),(1014,7379494858986439647366),(1015,55616823422433217888854151),(1016,14362304598),(1017,508958440845213713),(1019,86871082655759),(1020,4722875446807444709393),(1021,9039481123398356762680),(1022,507950),(1023,4722911482202070376473),(1024,4169256924873861890073),(1025,38690090632502035633012768),(1026,716156463526002742),(1027,9335079437474352136386),(1028,7084261355171288047631),(1029,423388948413816864),(1031,139104060407989),(1032,87421443252359),(1033,106115020071065),(1034,1597594),(1036,1049463520096608434),(1037,105565532856492),(1038,3947882487389555646502),(1039,8412683688093364576450),(1040,133605092835482),(1042,7084252354570109820987),(1043,8412710712439907877058),(1044,86871888494619),(1045,118211594494102),(1046,133605428011155),(1047,864795044385005724),(1048,869295894763380881),(1049,864749956622573611),(1050,76171514204269013838266580),(1052,134156727894231),(1053,136903694032953),(1054,1121515066820534441),(1055,1139531665762771132),(1056,106115020226720),(1057,515043509754858294182025461899),(1058,58337054090517623562469515),(1059,720663362090967179),(1060,106115221528736),(1061,139104060407869),(1062,1139547611231781084),(1063,864777994169081871),(1065,4722915973707069898807),(1066,133605160050838),(1068,553993337540182041),(1069,136905573990569),(1070,553991138517336086),(1074,14765670604),(1075,626468994618872045945668173856),(1076,4501537040869876047934),(1077,133053256491177),(1078,869298094524833945),(1079,9187505488733838868674),(1080,515043509127709532471063355532),(1081,87971601817742),(1082,62129655578703),(1083,5866771764703841624203),(1084,423381800648318990),(1086,869295894494970001),(1088,118211594346631),(1090,2064507),(1091,55616491349509745386070151),(1092,1139544860908757171),(1093,4538295406734017486879),(1094,136905573720233),(1095,87421510336545),(1096,118761685926023),(1097,133053860470953),(1099,14765605011),(1100,5903674262249740066958),(1101,824246703410593939),(1102,1139547609419415733),(1103,136903694753961),(1104,76473745663678469782438082),(1105,9298276039463033012434),(1106,1116992773615968284),(1107,1121530461929537689),(1108,136903627710614),(1109,720663361956790411),(1110,87971601760395),(1111,9187347845151808798750),(1113,563001635836788765),(1115,136347428741232),(1116,98967590600762),(1119,1139544860908757149),(1121,720663361621205127),(1122,534848434431279728844862595222),(1124,869291496448450713),(1125,7121262966551994310710),(1126,869295894427861136),(1127,118761685704839),(1128,76472675437228434505547921),(1129,1121523863249158325),(1130,87971601784979),(1131,869298094457725081),(1132,869287647553724561),(1133,133605092352135),(1134,972895731106177177),(1135,70427898814747242860322966),(1136,1139516820744831129),(1137,1139544311555596466),(1138,8412584596254762442891),(1139,62871706699349633019265160),(1140,4722875438011351556121),(1142,4612194984014454849553),(1143,106114214731921),(1144,828762947488833683),(1145,508942495779250208),(1146,76171514204269013838266569),(1147,1026942224498704541),(1148,118761685508231),(1149,1121502421899804825),(1150,76168082668461356781076512),(1151,824246703410585742),(1152,1089971726278901906),(1153,133053189185671),(1154,1121523865061171353),(1157,7121294492848293650486),(1158,70427603630808318149271692),(1159,869295894964723857),(1161,869296444452053046),(1162,86871888756769),(1163,1089956880120168541),(1164,9335079437474217869466),(1165,864790096045736000),(1166,9298276039463032791218),(1167,873796744135131270),(1168,1094498968359321746),(1169,4169256927623446388768),(1170,133605831139506),(1171,1094498968694866066),(1172,12885426239),(1173,4722789871817454780433),(1174,4612194960923368357905),(1175,968384983914987671),(1177,79168729915439),(1178,76473561164692741804105885),(1179,75263602093183216416292912),(1180,15369437304),(1181,65289410570967669760229511),(1182,7859033637662647066764),(1183,968374535870177414),(1185,14094123146),(1186,7932924197847889428614),(1187,7932924197847889485967),(1188,5866758252255289360518),(1189,58639506901844915804782726),(1190,1139547611231781052),(1191,6715263404610951700495),(1193,55617118610871343442477204),(1194,10738720915),(1195,1121502421899878560),(1196,1022384192871030826),(1197,120959836332171),(1198,914317596245057682),(1199,9187577554575019221164),(1200,8560262128886417915934),(1201,16912441451),(1204,1116976276444995642),(1206,100616052662419),(1207,136353804386393),(1208,117657945448526),(1209,869295345208991904),(1210,873790147602374790),(1211,1103483076057931942),(1212,136904567341208),(1213,136355683164238),(1215,1089954680358510679),(1216,1089972277175812262),(1219,76472675473257231524511897),(1221,1026919682631073959),(1222,119311374590104),(1223,15906513073),(1224,563012083009585200),(1225,292760367212609550),(1226,544987237864570912),(1227,869298094457921712),(1228,124806650757288),(1230,5755947163080322572320),(1231,824246703410618515),(1232,1094498966211616915),(1234,1139516820946149533),(1235,864776894657339417),(1236,869291496716894349),(1237,824246703410593945),(1238,824246703410618521),(1240,1089950282312196177),(1241,133605160050823),(1242,563012081130143773),(1246,623995230455957841328267952296),(1247,8412710711340798935190),(1248,37783433413509931254767676),(1249,1121521114201645228),(1250,10201063448),(1251,98967590600810),(1252,76171292622637906039029932),(1253,98967590600782),(1254,549472143847800858),(1255,1139547611231748280),(1256,3947882487940049616922),(1257,12214583359),(1258,1089933785140699151),(1259,1007731),(1260,549505682912297022),(1261,85772108693537),(1263,1139516820946329760),(1265,70376932425790),(1266,1094500068206264470),(1267,133605092892873),(1268,869298093987979409),(1269,720663361889624199),(1270,38688024583653881769353241),(1271,355810761995763743),(1272,133055269232695),(1273,138555110088899),(1274,869298093786661009),(1275,85771571175457),(1276,529886699713699103678827380822),(1278,15053106169082238533698),(1279,828762948831068275),(1280,1022417731935420554),(1281,576527830432333883),(1283,70376932425787),(1286,1121529912375124149),(1288,98417029406867),(1290,1139547611231649980),(1291,1139531664621772981),(1292,576525630670880827),(1293,8389501006),(1294,4612194960923368480800),(1295,4624926718783162843926515575586956),(1297,309520977762821076142776508458),(1298,4722659249833994739744),(1299,549472143847866410),(1300,1121502422705283232),(1302,139104060145821),(1303,98967590600816),(1304,5111711971772919535653629929406612),(1305,1121529913448792245),(1307,864776894657339423),(1308,105561371598912),(1309,73148424621736776397291639),(1310,1089971175985963038),(1311,85765799551007),(1312,98967590600827),(1313,1982587),(1315,1007694),(1317,1139516821281767547),(1318,16644006008),(1319,10604208158),(1322,139104597057717),(1323,869298093987930257),(1324,54408008319294783278202974),(1326,626472924476817994559859818664),(1327,2064513),(1328,12214820918),(1329,7516577835),(1331,1135043457754038391),(1332,828762947891486873),(1333,12148154512),(1334,563012083009577008),(1335,86865311293455),(1336,79170072092719),(1339,76473745663674071198998696),(1340,16913416315),(1341,136353804116046),(1344,139104529907893),(1345,105563317731361),(1346,105563317084191),(1347,86871619674145),(1348,58337312421501896340283423),(1350,86871888822305),(1354,1007728),(1356,136349643120698),(1357,133048558035023),(1359,1139516820207952017),(1360,963853892805378081),(1361,810742502202146832),(1366,1135024764043100249),(1367,1121502421430018193),(1369,9150269678078351081504),(1371,86871620321313),(1372,16912326734),(1373,623996742129682639735615111230),(1374,136353804116080)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2382082,get4 s2382082 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2382082 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe340db827d1239 0x65c4cf8025055a 0xbbc4e44041803e 0x5cc13e8047018e) (w 0xaac151813302e2 0xe32036c197133e 0x1b4020819701e6 0x50c020c01f004a)) (q (w 0x9415682ab12de 0x3dc4b788fc80db 0x1044ed82ad003e 0x136a020c0250556) (w 0xa342048369092e 0x1ecc12783d70cde 0x9415682ab00da 0x1f344f240838082))) (q (q (w 0x1b404ec3d3027a 0x1060418041003e 0x22040f984d30935 0xa3403688cf06b2) (w 0x104079802503b2 0x13403e4041803e 0x13446d87b280db 0x20e07b817102ea)) (q (w 0xab44f981bd1379 0xb844b685c30552 0x10a0f5c19d05fe 0x10e04c809f06e6) (w 0x9400f81eb0081 0x1bbc02e85668083 0x27e2d385bf0ca2 0x1afc35d87d70d79)))) (q (q (q (w 0x1f20f5c05d0bee 0x65c09541f380a2 0x7c01282ab055a 0x5c403681748257) (w 0x17455d424d81ee 0x11c06382ef1172 0x267c04f813302e6 0x9344b78143013f)) (q (w 0xaac151801f1206 0x10401282a9055a 0xbfc04f40c78256 0x6744b6409f833a) (w 0x2aea095c01f018e 0x5cc0248043046a 0xbfc095829900f2 0x31c04f81eb033a))) (q (q (w 0x10400f82a30552 0x9414782ab055a 0x1064ea85e6804b 0x5aa04fc05d05a1) (w 0x1744e840c7802a 0x50e0c988988257 0x1f6a0b5c195108d 0xc044f641eb89fe)) (q (w 0x93e5448a84849b 0xe5a0f1c34503c5 0x20542cb426388f6 0xa662b7851484fb) (w 0x90a167c3011005 0x11a42b24243835e 0x44600a811085a3 0x21ca180c19b0ee9))))) (q (q (q (q (w 0x158c4e9433b832e 0x31e00c80c6867b 0x1c020f1c36f03c5 0x15c4167435b8aea) (w 0xb4618882d0859f 0x4421c6c52d1381 0x4c17e410d821a 0xe5e53583ee8223)) (q (w 0xf2e0ce81790e91 0xf6e00f819b12de 0x290c1178a590866 0xf6c19282f105da) (w 0x38c46243e5804a 0xf9e194840b12de 0xa0c055814b005d 0x276c3cc80e302e2))) (q (q (w 0x269411b81e703de 0x296419282ed0652 0xbb417883e707ca 0x8bc012801f064a) (w 0x6a017ca4307b6 0x5c009800d0782 0x110c3c38791145e 0x29620a5c47108ea)) (q (w 0x8bc0a58283953e 0xc9a0a5c96f1486 0xa0c4ed82f3072e 0xaa415182ab0296) (w 0x9400f8a43005e 0x21aa017c3db045e 0x92c088414b855a 0x6743a44111839a)))) (q (q (q (w 0x20740b2424b803e 0x86c12581ff00ba 0x73c08882f10646 0x66c15687d31302) (w 0x7c012802f0296 0xbb453589968297 0x7c0ce814b03ff 0x79c088414b804a)) (q (w 0xca417682f11302 0x44615687d30c92 0xbc08881790295 0x174a017c025003e) (w 0x8ac33b41118cba 0x66c0ed83da8297 0x76e012802f003e 0x92e4b782ab07cd))) (q (q (w 0x277a141c23712e5 0x79c53442a38546 0x269419488cd13b6 0x8ec1038270872f) (w 0xaac4ed82f3064e 0x92c3a483970552 0x81e00f802503b6 0x22e40888a411405)) (q (w 0x7c1038a9f0506 0x44601281db0546 0xab43e9827f0a31 0xbe012802f0222) (w 0x95400880b51295 0x76e1e5801e8223 0x102c48181110f59 0xfcc06380f703b6)))))) (q (q (q (q (q (w 0x94017819d03fe 0xa040ed4111803e 0x7c01780f70222 0xda41a580168223) (w 0x2dc54f82830556 0x240c1f1806d11e2 0x5d402682a307e6 0x1eca036c0f702e2)) (q (w 0x5d402688f10056 0xe9a015c0f702e2 0x3dc036808307ae 0xac156802b0556) (w 0x7c012802f0222 0x9611588ec803f 0x1352015c5330bed 0x8ac2f1402f866a))) (q (q (w 0xbf2036c1f714c6 0x25a4358408391e2 0x1c0c20a86028223 0x7fe00f804483b7) (w 0x1ae2103c3d30871 0x14cc35e423b8a66 0x293429a81da8497 0xbc44fa41118222)) (q (w 0x2a14543863283b7 0x9fe0c685d884ab 0x84e10988090431 0xa06354818f0bed) (w 0x2402154c1951135 0x5da17ec28d0172 0x9fc2fc436980f2 0x3040cf811c84ff)))) (q (q (q (w 0xe9e51b8632872f 0x55a1e5c3cf09b1 0x14cc35743db833e 0x6240c1860c87c7) (w 0x116421e43a7874e 0x19540c1859487cb 0xfb609c813707cf 0x16fa1f7c3b50efd)) (q (w 0x64c4d543f182d6 0x996132888887fb 0x194220ac0b51341 0x172a219c5c10a6a) (w 0x16f2231c191031e 0x195409a84698312 0x185c0c385d888db 0x60c364448593ee))) (q (q (w 0xdf41d644918c76 0xf2e27683ca875b 0x100224bc3850871 0x1ce2198c3350662) (w 0xb1a254c347072a 0x6d43b6828d01c6 0x6c60df81bb0362 0x10fa24bc49710c9)) (q (w 0x24b434841f383e6 0x230a259c6a70baa 0xf4443244c181ea 0x3bc33e44cb868e) (w 0x1ccc198881e899f 0x184c2e4869089a3 0x136e09e85a689a7 0xcdc19a80191241))))) (q (q (q (q (w 0x1386280869e866b 0x101a167c2cf0d79 0x1b2a016c02d0052 0x6442f144f98306) (w 0x11ce0b384728a13 0x180a27cc4f90c79 0x11c2286c6cb031e 0xadc183447182ce)) (q (w 0x138627087228a2f 0x183a28cc1671255 0x20f44ab45238162 0x204c339452d857a) (w 0x1d4a2aac75511de 0x59c559456386ae 0x30406f811e8acb 0x18dc1da863e8adf))) (q (q (w 0x15cc2bb86cc8ae3 0x9fe231827e8aef 0x2a0a2cbc74b0d99 0xc0c3764599876a) (w 0x16d60b585f08b47 0x1bf437a8a1b095d 0x170e14788f2895f 0x190a2e4c16713b1)) (q (w 0x60c31745cb8306 0x17864cc8a5c8bb7 0x17fe28085050e59 0x17fc35184fd0d49) (w 0x11d60b384748c1f 0x11ba308c1670ea1 0x59c1fb446f82ce 0x189e0b3876287ef)))) (q (q (q (w 0xeaa1d4c1670751 0x59c40543ab82ce 0x19260b387f28c77 0x214a2b3c1670acd) (w 0x59c459465982ce 0x96e0b3825a8cbb 0x2862331c1671329 0x59c022467d82ce)) (q (w 0x1ac60b38868808b 0x21e200fc167003d 0x59c0ff46c982ce 0xf860b383e083ff) (w 0x1c9a0b3c167061d 0xadc08d430f8ae6 0x1b6633b86ba8237 0xfda017c337005d))) (q (q (w 0x1e2c40a46db8792 0x1bb61be83a88dd7 0x98a378c5570429 0x1bce26384c50406) (w 0x67451e83ef0df1 0xfbe0bc82730aa6 0x85426284ad0e41 0x8a447d86ce8dff)) (q (w 0x9bc51d47018436 0xafc19285251092 0x27c421482730582 0x60c18247098bfe) (w 0x123420380e5147a 0x10a437c85530a52 0x1c9c345870113e2 0x1c2436785ff04e6))))))) (q (q (q (q (q (q (w 0x60c47943058e2e 0x1c24367868b0e4e 0xc16182828f0e2e 0x5c405b88f90b4d) (w 0x190407288dd115a 0x17fc4f88429060a 0x1041a783aa860b 0x3940cc84071362)) (q (w 0x17fc4f884290df2 0x1236182868b0e4e 0x241429485c30d9d 0x1c9c2ff89f10852) (w 0x170e345830502f2 0x9de114827711e5 0x1b3c0d287f90bcd 0x28f42e1849d04ee))) (q (q (w 0x1a2c1828179091a 0x1be413985530e4e 0x12362a984c6860b 0x169a2e1c44308e5) (w 0x5d40b880b7009a 0x1be413b87268e03 0x1ff4182860702fa 0x5f61398561147a)) (q (w 0x9de20b841b0b41 0x78c41a83470785 0x16a42d280008e13 0x111420d859b0b0e) (w 0xeac1d4846108ea 0x60bf85530cf6 0xfbe0d1891707dd 0x4222c0770ff9)))) (q (q (q (w 0x1c2424e83c30712 0x1c5438b83af03c6 0x1be428385610dce 0x28f439383050c0e) (w 0x639782730bfe 0x78e438890d11e9 0x46c29284cd0641 0x78c4d48a3b056e)) (q (w 0x17fc44f83050e2e 0x1274246411b84e6 0x28ec15b81e38a52 0x1c5c08d821b046a) (w 0xed413985ff113e 0x1b3c2f386f90e4e 0x1c9c397800107de 0x62f3817d0d9e))) (q (q (w 0x128443a84ad0975 0x27bc10c8225043e 0xd4c01087fd0ac2 0x161c2db85bb0b4a) (w 0xe2c20b841b0b3e 0xeac1d4846108ea 0x14dc1da844502fe 0x154c37387150002)) (q (w 0x1be428385010ac2 0x28f439383050c0e 0x102c474400184e6 0x181c37c85530002) (w 0x9cc51e8727060a 0x1a2c11586fe8003 0x403783b90752 0x1be42b085530e4e))))) (q (q (q (q (w 0x136a000c273147a 0x5d40b980f501de 0x67440086ce8043 0x8400083050c0e) (w 0x46e00089f10d16 0x158408d80410ff9 0x4f40f9411b80d6 0x843df84430b4e)) (q (w 0xb4205864882fb 0x4010808502fa 0x1ec2d3417d93e2 0x840be85e705c2) (w 0x8600089f10f7e 0x8601084610df1 0x1c84345822b0db1 0x4010819d0bce))) (q (q (w 0x12402140218236 0x20043fe411b8436 0x181c01086cf0ac2 0x1d5451d4021860a) (w 0x179c3128517155e 0x63c367818d030a 0x9cc2ff87170042 0x1c9c00083050c0e)) (q (w 0x8611587fc8003 0xa820bec5a30ff9 0xc6c10181dd04b2 0x8a426182170632) (w 0xa9c4bb852483bb 0xc6c0c5860683e7 0x15842a9828f0566 0x62e11880010d46)))) (q (q (q (w 0x73c3458041042d 0x1584118818b0516 0x1062f380010d46 0x154c00f82290d9d) (w 0x78a0c5c0010d46 0x1c9c1e085610042 0x179c00086a30566 0x158422286f88043)) (q (w 0x21b414183e883c7 0x60c0bd86cf0c4a 0x1a8c159871702f2 0x7c3fe42318002) (w 0x9641dd86f28507 0x77447981df000a 0x5f4345818b0f9e 0x8c439386690e2a))) (q (q (w 0x435182830d9e 0x840f185530ac2 0x103c27f86410816 0x16244bf840d0826) (w 0x11cc1c784c4800b 0x80c49b40218776 0xa3c14b829b0372 0x8447985a30b3e)) (q (w 0x1b3c33486e70e2a 0x43518553003e 0x861da86f8803f 0x1dc1d541dd87c2) (w 0x154c14186ce83bf 0x78e00086a30ac2 0x63c32080e30c0d 0x78c00086a30306)))))) (q (q (q (q (q (w 0x8601084748407 0x25fc10182318aa6 0x190407180f70e0e 0xa6e39380010d46) (w 0xa6c0b180050041 0x1c1c39385530406 0x1a2c03b86f88043 0x105c100429b8536)) (q (w 0x11cc1c5841d0836 0x2a6c2a983a908ea 0xfcc37387150df2 0x1a8c01080eb0c0e) (w 0x86101829b0002 0x84203834f03bd 0x1a2c00287070816 0x15841f040058c82))) (q (q (w 0x1cb401080408403 0x1c9c2f383c10402 0x98a020c1e30d16 0x8c4393420183ca) (w 0x78c2b081dc8407 0x7a0eec7270d16 0x664303841b082e 0x8447c84050e02)) (q (w 0x774396840b0082 0x80c345818b000a 0x26aa00fc727076a 0xacc0cc80831156) (w 0x1400f870712fe 0x435186e9076a 0x80c02087270042 0x1637c81dd0e5a)))) (q (q (q (w 0xff409888110b4d 0x181c31285e710ee 0x63c0c481910c82 0x78c01080050306) (w 0x278c000c0010d46 0x5641cc8126800b 0x47c1cc80a2803f 0x10604a81608043)) (q (w 0x62e02b813302b1 0x10e20eec3030d61 0x15d423a41e3875a 0x66c0b84203876a) (w 0x98e26f81ea8463 0x28a14dc2670a95 0x278a105c2050416 0x104c0b342a18aee))) (q (q (w 0xc163b0831a854f 0x143c385856903fd 0x4bc382817901fe 0x5e40a189f88713) (w 0x61c30e81810c72 0x50e1c48aa10bbe 0x1dec02683fd01fd 0x60431c84190286)) (q (w 0x2a842ef81870c3a 0x235a0a1c1790712 0x8c07f87990292 0x50c070823102ea) (w 0x604362861d0c72 0x5e40c881871542 0x18ea0a1c3890bbe 0x9ac16141498886))))) (q (q (q (q (w 0x22c50f43898a3a 0xee60608158875b 0xeee38185070d3d 0x28ca1e0c26711a5) (w 0x137c14c43c3856e 0xfa621587aa87c3 0xa6218ac1c70629 0x17434843ef852a)) (q (w 0x8640368932882f 0x103c2d0406d842e 0xc4c1504217881a 0x10360f081708543) (w 0xef61de83bf0f41 0x10f21dfc8490aed 0x7fa207c43912ba 0x3e42d844198fa2))) (q (q (w 0x6ec11c40f181e2 0x1414503441b837a 0x12362ac87dc883b 0x1df2250c41108e1) (w 0x154403b82150592 0x239a164c05d0452 0x67c1e344ad8722 0xf1e1a08562833f)) (q (w 0x209a253c4a706f5 0x12ee08e812106ee 0x1862020c0970081 0x69405140978816) (w 0x136e2b9863e899b 0x181a287c2291321 0x228bc60b0a56 0x14a64f1851d8a06)))) (q (q (q (w 0x278c181c3031251 0x63c0af452b8aee 0x158644289e282bf 0x1de22b1c3f50755) (w 0x15a628582ad1272 0x156a2c4c05d0d5d 0x1624141455b89ce 0x1bda141c6f70ae6)) (q (w 0x13cc52a45898ae6 0x168620884748b37 0x13c61a184f10d1d 0x1ef22d3c4110531) (w 0x16a64428a43092a 0x16ee35485350d95 0x3dc09782630231 0x15440ff85bb053e))) (q (q (w 0x293414380e30246 0x46652182850b52 0x7a4163849511c5 0x1544521888503fe) (w 0x98e081850b0232 0x15641fb83c90bf5 0x3dc0978119051e 0x290c0ff8263051a)) (q (w 0x5a40d542638aa2 0x5dc0b8805100f2 0xf640ec8a0112ea 0x13bc471802f09b2) (w 0x7fc14681e9058e 0x4642a88a43110a 0x3dc088826283d3 0x142c08181e90196)))))))) (q (q (q (q (q (q (q (w 0x98e208812e83d3 0xf4c33788910f65 0x290c2058263013a 0x1fec26b428781c6) (w 0x38c146828f092a 0x15640f48123050e 0x4642a88a4303fe 0x4bc20583f68233)) (q (w 0xf241e980cb0f82 0x16a426c828d090e 0x46452687bd09ce 0x290c2ac855103fe) (w 0x34442e4119910a 0x139c28a8a4c81a3 0xf240f4c4d909be 0x290c2ac855101a2))) (q (q (w 0x34608c8a4f110a 0x34409783d303d1 0x221452185590aa2 0x125a0f4c28f0246) (w 0x11fc0db83550f36 0x19bc4d987330662 0x2214521892507a6 0x1a0c251879a850f)) (q (w 0x1f042408337051b 0x4443de84e71386 0x7fc0f4840b050e 0x7a64428a430aa2) (w 0xb1e4e788190f79 0x7a60f488851486 0x2a02068c29f01a1 0x15440ff45a985da)))) (q (q (q (w 0x1fc408880d08bbf 0x177c2dd8a4d0246 0x102c3fd40d183d2 0x3441e9828709b2) (w 0x29342ef85bb053e 0x290c2ac855103d2 0xacc16340d18246 0x7a606888851486)) (q (w 0xa7e27683d109b1 0xa12163c3e5074d 0x60c2dd43d1892a 0x175c29a85e2892b) (w 0xd3425e886689db 0x177e23f83370f36 0xaac205828704c5 0x3440f48a4d07a2))) (q (q (w 0x10dc21a8166850f 0x137c26c866b02cf 0x177c1a082870aa2 0xa945208a4f092a) (w 0x34415585bb055e 0x293414f83d1051e 0x290c442811903d2 0x15642a885150aba)) (q (w 0xa1c0f48a4d051e 0x154428a40d187a2 0x137c3a7828f0ab2 0x249452684d704c6) (w 0x7a40ff8a4301a2 0x98c1fb41198aa2 0x13741e48a4d0ab2 0x290c06889250fe2))))) (q (q (q (q (w 0x4642a881e903fe 0x221414f8a4281a3 0x7a63f781ba8233 0xa3c14985bb1496) (w 0x1712143c515110a 0x290c273884d0d06 0x19ac442429f910a 0x2a409142a58736)) (q (w 0x1e1c2dd87e3031e 0x9c6442817904e2 0x293c24a874d0641 0x150c241820f04e2) (w 0x104415284df09de 0xdbc1b989e701fe 0x15441cd898f069a 0x29340bc8a430ab2))) (q (q (w 0x2a2138c8850f22 0xbcc09180a98576 0x5e424a817f1496 0x1ffc09142a5910a) (w 0x292c17980a90aa2 0xdcc1b7888502f2 0x1d042dd40a9869a 0x279c07f84110152)) (q (w 0x290c2ac8551069a 0x1534407879114c2 0x2a6442854709be 0x15640b4813d050d) (w 0x15443ff8123110a 0x292a143ca4d14c2 0x293c24a82a5007a 0x10444428179050e)))) (q (q (q (w 0x29842a887ff0246 0x4f40f44287949a 0x293c52582f30576 0x13b40c881810b76) (w 0x10bc3ff8123050e 0x81c44b843f01fe 0x137c05483410722 0x9c4407854d0a8e)) (q (w 0x22140bc8a430aa2 0x10ca054ca4d14c2 0x9c640881e985c2 0x34414f81190151) (w 0x185429a86208153 0x9c646a82708233 0x61c27681850246 0xa1e0bc817b149e))) (q (q (w 0x46422c878f0151 0xc82054c885050e 0x58214fc2370576 0x83c41884cd022a) (w 0x13bc14f8a41046a 0x290c179854d0a96 0xe1a107c88508b2 0x106a152c06300ae)) (q (w 0x28c04d807b00f2 0x261c520803d054a 0x293c09a816911a2 0x20b40bc820f092a) (w 0x46422c878f1486 0x5c2107c885050e 0x1e1c09a80690212 0x16ec52782f3134a)))))) (q (q (q (q (q (w 0x83c27681910302 0xa1c08c845902f2 0x9ac1624069910a 0xbcc4d2854b142a) (w 0x63c0bf85bb149e 0x46422c80690246 0x22140bc8a43050e 0x1702034c0d10152)) (q (w 0x235440880a985c2 0xa9627384d4841f 0xaa214fc1a5053d 0x15d42d142a98262) (w 0x62e0ca818a8557 0x1fa2157c34b09e1 0xe7c254436f80ba 0x856188821486e7))) (q (q (w 0x1cea1c3c3110431 0x13fc2e443118622 0x84e18182128723 0xc620bec57502f9) (w 0x16ba18cc3130aee 0xac4145849b0062 0xaba018c4a503ae 0xd141e341d7867e)) (q (w 0x127c30c81d4855f 0x167c3d085b70b3a 0xd7c238844b07ba 0xaec15a800c83ab) (w 0xd7e09a87de867f 0x157454a88f30ff9 0x344530829300d2 0x291a1e8ca4d078f)))) (q (q (q (w 0xf7654a80690406 0x1f04160828d1331 0x1ebc1ee840b0d02 0x290c1e887bd09ce) (w 0x48a146c00f110a 0xf2453082c1848e 0x221452184e709b2 0x7aa1e8c0d1051a)) (q (w 0x13620f5c2910aa2 0x4440f584df0db6 0x48c06983d1149a 0xfcc5218559051a) (w 0x15fa088c0d114c2 0x193c32881eb8b72 0x19840f585c0851b 0x1ff20f5c28d0a6a))) (q (q (w 0x5ba146c55d0442 0x4e40c9816900a2 0xb5417286510232 0x1c3429a86b282d3) (w 0xb56208885c8523 0xb9636f85350d55 0xc6c0fe828d03d5 0xa442ae8551062e)) (q (w 0x5a418b41eb85ca 0x35406c812303d6 0xf6416a80cb01a6 0x290c2ae85510792) (w 0xf8426c40d58526 0x290c2ac841101aa 0xa4c088888500d2 0x3560688a61149a))))) (q (q (q (q (w 0x128c3e0842b0581 0x6dc09e86570682 0x1ebc26c83c907b2 0x3543de84e7066a) (w 0x29844428a430222 0x1a0c34440d581a2 0x290c3de84e714ee 0x298206cc8850f22)) (q (w 0xf82088c0d1048e 0x156452684d9052a 0x104c0688a611486 0xf243b981698792) (w 0x4464428a430222 0xcd43d7845507d1 0x34452182bf01b2 0x1e142a441eb910a))) (q (q (w 0xa645258a4109be 0x2a520fec2bb056a 0x293420882478c92 0x66c13884ed03d6) (w 0x16ec03481110246 0x91c27640d581aa 0xc941948a4b046e 0x29840b484668223)) (q (w 0x142c06a8a4f01a2 0x5a40fe812282d3 0x7f614788850ab2 0xaf4525855b064d) (w 0x10440fe42479486 0x7f64428247149a 0x154426c81670a95 0x104444280691486)))) (q (q (q (w 0x3640f585c682cf 0x7ae4428a4309ce 0x7ac52684110221 0xfcc442806903fa) (w 0x169c26f81668223 0xc741478559149a 0x10d415341678222 0xafc26c8123086e)) (q (w 0x290c2a8816709ce 0x29320b3c88500d2 0x110c0b381eb0942 0x59e1f980690aa2) (w 0x14540f2800303a9 0x11d422383bd0b56 0x144c23383f908e2 0x6940d084ed0232))) (q (q (w 0x290c26485590aa2 0x104406b82e50522 0x293420881688007 0xa0b4c16701b2) (w 0x222c1e484d909be 0x290c20881690246 0x344530811100d2 0x36452680d5149e)) (q (w 0xf2416a400382ce 0x298406a8a4f01ae 0xc131406981a2 0x136426f851507e6) (w 0x15642a8829300d2 0x298400185bb1486 0x834520400381a2 0x128c34788a104ce))))))) (q (q (q (q (q (q (w 0x102c3d587c110b6 0x1ebc26c83c91116 0xc52684e7066a 0x3445218a61149e) (w 0x6da001c0d5110a 0x2bc0db406986b2 0x134448c8807070a 0x1ccc198840506aa)) (q (w 0xf2c1e989251366 0xc07f87af110a 0x1a206aca4301a2 0x2744f284090276) (w 0x3d40db406987a6 0x125c21e80af027e 0x219206cc2f30a8a 0x4461e98207107e))) (q (q (w 0x115439f83ef0245 0x124c20480d90222 0x102c26f8a610b76 0x249406a84d9066e) (w 0x22142ac83c707a6 0x34400180ff0f5e 0x1dcc52640d59486 0xc07f888507a6)) (q (w 0x34606a8a4301a2 0x3562c1858f0465 0xab425289cf1125 0x15a420c40d98832) (w 0x44615180d981b2 0x8243fe894d06c5 0x155c20c82ad038e 0x1c43fe41678436)))) (q (q (q (w 0x111431f41698506 0xa0c0b485e5033a 0x59c19141698aae 0x106415680d905e2) (w 0x1a3a06cc57302d2 0x12ac44e82ed06ea 0x142c49c80d909e6 0x15cc3728419055a)) (q (w 0x44452f40d994be 0x106415680d9077e 0x6742f540d983fe 0x44603b80710c8a) (w 0x2020b3c52309b1 0x28c40ad416984ca 0x79628089e283ab 0x175c2ec862b0bd5))) (q (q (w 0x14843fb821483d7 0x7fe2e586d083fb 0x2132104c3eb09f5 0xe5a119ca15041a) (w 0x1cfc2b7424781be 0x9c625a835a84c7 0x1afa05dc0df0175 0xa0e3e3861505d2)) (q (w 0xbfa146c4ef117d 0xed455c4291832a 0x2452151c4c70986 0x4ec32a42a79026) (w 0x14cc35142ad827a 0x1a1c35342c18d22 0x4bc06c80fe85ab 0x1e6c23f8838825f))))) (q (q (q (q (w 0x24e415f82f885cb 0x72c0e489790f46 0x142c22c879b05ca 0xbe52184e7005e) (w 0xb96238859908dd 0x216409783d3137d 0x3441a284430a46 0x464143802f0682)) (q (w 0xdac2e341199486 0x48c08c84e7139e 0x1f0208cca43005e 0xbc08c842d0946) (w 0xbe2017c4591486 0x14bc2fb411988b2 0x64c4d641238c16 0x1b341da86c28327))) (q (q (w 0xbe0178884850f 0x5d2174c3b50d71 0x8e0bc80e10046 0x3862eb852f0bd5) (w 0xc7630a852f0c51 0xd8e01b8199023d 0x34413283830101 0x221401787910466)) (q (w 0x20b417c436b9486 0xdac15e82b10e8e 0x8cc06882650102 0xbc3c88a43142a) (w 0xecc4fe402f910a 0x512040c47108ea 0x13f44f1414586c2 0x9a408f42b19486)))) (q (q (q (w 0x139c42d42f9824a 0x186c16c86c286c3 0x36417982c486d7 0x39e15980e68707) (w 0x11c214dc26b0535 0x1df418b8473028a 0x131a0a2c2d900ba 0x99c2f042d986ca)) (q (w 0x28543d583610902 0x7dc511867c86c3 0x17b40c485f8872f 0xefe0288654877b) (w 0xde21b0c23306c1 0x168436841f583ea 0x27ac43943798aee 0x16ec50343c7826a))) (q (q (w 0x198a1e5c6a90aee 0x1e440b443d18822 0xf760c1863e82d3 0x572105c20b05f5) (w 0x8460338211073e 0xbee0e281c91481 0x16ca1cfc3af0b65 0xb842de43e18452)) (q (w 0xc0c182866287d7 0x16fa181c2290626 0x249a182c0f501de 0x1a64f280690276) (w 0x154c0b981790ac9 0x14421e844301ca 0xc1409e83d30882 0x4280871b00d2)))))) (q (q (q (q (q (w 0x9cc28380ff0a0a 0x4cc03c816e860b 0x8c6072823087df 0xfe628083050c85) (w 0x13a420281670a49 0x6da1e7c3cf0827 0xe4c07a80ef027a 0x106623f83d300d2)) (q (w 0x21ba1f7c19507dd 0xfe419b847f0832 0x3fc282800102c6 0x195219bc2730a0e) (w 0x106e37785b1143a 0x4ec3e680ef0abd 0xcdc077c3d3124e 0x141c07f85050002))) (q (q (w 0x59c293400184e6 0x249c20c840e82cf 0xbbc00b433787a6 0x104c1a6442d85d6) (w 0x65c33f441390de 0x27c3e48218885f 0x1402e86ba8433 0x10ce0f78328800b)) (q (w 0x47409083770a75 0x290c1878004886b 0xc3e3768440800b 0xea41be85c30871) (w 0xc4c2bb824c86fb 0x10e606c8678849b 0x12222c4ff0a55 0x14144f142b18562)))) (q (q (q (w 0x115641080048897 0x17c2233c12313c5 0x11fe0b584c10cfe 0x16d21f7c46507dd) (w 0x180a232c2ff133e 0x17cc0af82291322 0x17c405983e50c16 0x118c23283ef078e)) (q (w 0x2a1c09a817902e2 0x11fc3028313077a 0xc4c2318a87077a 0x11643b740b382f2) (w 0x182c2b5846682bf 0x114c43784d0877b 0x249400243e588ae 0x118e2b9860487df))) (q (q (w 0x152c1358237049d 0x11641798249064e 0x14041de424982f2 0x3644e285f50c12) (w 0x5e423f85ef0492 0x5e451480b30bf2 0xc9a135c0b30bf2 0xb140bc8aaf049e)) (q (w 0x11fc2f780d904d6 0x93e05985f902f2 0x182428089c513c5 0xbac1778601155e) (w 0x93c09180d90bea 0x17bc124860b0ad6 0x2cc2fc817908fe 0x145c2b5844a8247))))) (q (q (q (q (w 0x57c410860b000a 0x4d42f8804700a2 0x2adc1e387bf0676 0x3644e285f50246) (w 0x11e0bc80b30bf2 0xb8426087bf0be1 0x5e40238a8d13b6 0x48e2b986a0808f)) (q (w 0x57e32181810bd1 0x92630280d30d41 0x93e022857314c5 0x93c18885730bc9) (w 0x15cc38f426b808a 0xc4610d86f0858b 0x1f442ad831504a5 0xef652f857701b2))) (q (q (w 0x1d1c05c89590549 0xb142a8894d096a 0x94c2bb87d101b2 0xc8c12f824f01b2) (w 0x97e52f83bd0aee 0x139c15286891331 0xbc43af82530172 0x15dc06c87d114be)) (q (w 0x12c2129c25f04c2 0x93c188425f8aa2 0xc8c15e87d08623 0x8fc06a43bd8aee) (w 0x1c4451786b903f6 0x8540e88573035e 0x21426d80cf070e 0x93c1898553034e)))) (q (q (q (w 0x118c2bb80d90246 0x35612786f0810b 0x97401a84e50f41 0x1416e80bf020a) (w 0x1c03481b904ee 0xe041bf857d0af2 0x3fc364857701b2 0x9ec0658249019a)) (q (w 0x36409185570aa6 0x1c4433284630aee 0x12d412f40078dc6 0x90c0028381129a) (w 0x74c5388007048a 0x5e414787a3049e 0x36409182c5064e 0x1b8c3888323057e))) (q (q (w 0xc541de8a2f03f6 0x27a42f282230fa2 0x1ae406a806d0aee 0x2144f485730c46) (w 0xef414783270aae 0xc8c3e882bf062a 0xb9c4a640078aee 0x24cc12280050f7a)) (q (w 0x68c26d80cf04d6 0x94c2a98007032e 0x48c1628327051e 0x1f4415f846301b2) (w 0x1ae2003c5770646 0xc4400340358ae6 0x1b62ad8004800f 0x273a003c00714bd))))))))) (q (q (q (q (q (q (q (q (w 0x91400287bd090e 0x15cc5174085944e 0x2fc15e8084817f 0x3642a88123006a) (w 0xbc41698253049e 0x15dc0038a5f05da 0x8dc05f40078fa2 0x162201ac577046a)) (q (w 0x21600384db00ee 0x2a7c01a8957017d 0xd652f8577033a 0x2fe2f280710ded) (w 0x166c04280350ae6 0x15dc00387d114be 0x139c34485e0800f 0xd600287af0f7a))) (q (q (w 0x1ff2042c20709ed 0x253a003c557000e 0x33606c86971196 0x17e2067c00713c5) (w 0x1c32c40b38166 0x41600382d081ab 0x1072091c0070a31 0x9e404f41a7800e)) (q (w 0x1c427689e2813f 0x71c066830d046a 0x291c4f141af800e 0x3340d78007061a) (w 0x16b44c841af838e 0x86c37a86fd0373 0x1414002855b017e 0x71c06681af060a)))) (q (q (q (w 0x74610282350fee 0x1c42f181b90bd5 0x1414002855b03a2 0x81410d81af060a) (w 0x2fc3fb81c7019a 0x18442fe41af846a 0x102c21480bf0bba 0xa8a0dcc89f046e)) (q (w 0xf0c24e86f70b52 0x141c07f81b91396 0x86c06c86970f26 0xa8a0dcc007035e) (w 0x74600383c3093a 0x74431f80010d41 0x6e403b821b01b2 0x299a0e8c5a9141a))) (q (q (w 0x16a427081e109a6 0x6740b984c10252 0x1d5c1fc87a90baa 0x1c403580d903a2) (w 0x1f9a0e8c1b900ee 0x3be11b899901de 0x2fc2f189910bd5 0x7c40f689cf0b5a)) (q (w 0x1c40d7821b1546 0x3340dc807707f2 0x141c07f80ef03a2 0x6e403b81d1019a) (w 0x210a077c1af01b2 0x149424e8375073e 0x193413783c10092 0x13040ba8325015e))))) (q (q (q (q (w 0x67418086a102e6 0x1dc15b85d5147a 0x3fc34b80cd00e2 0x14307851d0a0a) (w 0x1ac10d80d901de 0x3be00381e4819b 0x120d7c3d30009 0x136400241b989d6)) (q (w 0x74e264847883a3 0x11d20f2c0070635 0x1c23841fb800e 0x8de27380048447) (w 0x1211fc3d90009 0x1c262424387ae 0x92600384c2848b 0x11ca127c0070a79))) (q (q (w 0x1c2374253800e 0x97e274800484bb 0x1df2135c007062d 0x1c3bf4279800e) (w 0xb1626487ba856f 0x1daa168c4c90f6d 0x228c00242dd8992 0xc0600385d085cf)) (q (w 0x281a182c0070e85 0x1ccc002430d800e 0x7e626481f88623 0x12189c4c91205) (w 0x20b400240fd81fa 0xc6e4938004862f 0x12191c4c91201 0x26cc00243758f7a)))) (q (q (q (w 0xe06264871c86ff 0x121c3c94d0009 0x273c002439f93e6 0xf064508004877b) (w 0x121e1c9e70009 0x285400243d393ca 0xf663d5800487af 0x159214ec29d0009)) (q (w 0x1324117441d800e 0x112e0038a24845f 0x29e2231c4c912f5 0x27400244658992) (w 0xdce2648372813b 0x1217ec4c905f9 0x13243074415882a 0x11be265800488cf))) (q (q (w 0x12103c2070009 0xcd4002447189a2 0x11ce2678004866b 0x12096c4c90259) (w 0x1f0400242a5854a 0xfa61f4800488eb 0x14a223cc0070c59 0x158223fc4c9000e)) (q (w 0x1ebc0024481800e 0x8ce11980048907 0x12172c00705c9 0xa3400244958bc2) (w 0xb0626482c0851b 0xa8a040c0070101 0x1c16c42a3800e 0x516003814485b3)))))) (q (q (q (q (q (w 0x1219bc3370009 0x104c002406980d2 0xc0e00383028827 0x120b3c1670009) (w 0xf3c002436186c2 0x127e42a8004879f 0x121cbc007072d 0x236c00244198832)) (q (w 0xdf6003837c8943 0x1e26480070561 0x12158c3e50009 0xae400243e58b52) (w 0xae62cb86b8800b 0x33a056c2b30159 0x251432644a58a0a 0x12c623380ce8953))) (q (q (w 0x24d225ac4430445 0x5ec31e44c3897a 0x105c06744c58c42 0x1036402840c898f) (w 0x105c23382c1019d 0x12d620584b48993 0x1932265c40b0cb5 0xb8640888d505c2)) (q (w 0x61c31785f50baa 0x133e0bc817b030a 0xc92268c6130996 0x60c2fa8693057e) (w 0xf426644d382fe 0x554175890b1196 0x134c2fa86930baa 0x12d40bf81830302)))) (q (q (q (w 0x1a541cc862f09a2 0x275c20b84b10d3a 0x2abc48589e882ab 0x5fc0c7862f0d26) (w 0x12d60bc88fa8963 0xc94266c7551225 0x184c2fa85d505e6 0x5ec0bf81810d26)) (q (w 0x13460bc862f0bb6 0x1932269c1850c25 0x1356260842f02d6 0x61426bc4590c25) (w 0xbb446544d98bea 0x2a7c489890f064a 0x136c0c385d489b7 0x5ec31784d902f2))) (q (q (w 0x135e26b81890d26 0x201226cc16b1009 0x13760b7809b00ae 0x1ec0f083b90c99) (w 0x22e0b9808b00f2 0x22c1dcc81103c1 0x152c0f683888117 0x5344028363023a)) (q (w 0x137402b81e1028e 0x22c26d80a10136 0x1e403d840c8117 0x261c3ea408b8116) (w 0xdc01e81e111a2 0x135c0bc84d10116 0x1a4c26d862e8117 0x22c309818902f6))))) (q (q (q (q (w 0x134c2fa408b82f2 0x285c465414d8116 0xd8e17989a513d2 0x135c1b1818f0d25) (w 0x5360a6808b0bea 0x17d40a6817f0c5d 0x1e1c489408b8116 0x135c0bc818d0bea)) (q (w 0x13444d2808b0baa 0x5340c88692829b 0x17542c2808b0baa 0x5e4170408b8116) (w 0xb862678612829b 0x176c34988131195 0xb840bc811d100a 0xe262ed869286c7))) (q (q (w 0x30c0a388cb09ba 0x26c050805706c6 0x176a1b1c2e102f2 0xc84326869302da) (w 0x5e40a781470182 0x1a4a206c2e100ae 0x47440285db0652 0xb8402b8179081a)) (q (w 0xbac4654095812a 0x176c0c58804899f 0xe6402084cf0d26 0x1a5434e8127023a) (w 0x223a0c5c2e102f2 0x232c34985db0772 0x25404c818b0186 0x62e170817906c6)))) (q (q (q (w 0xd8e03c807b0c99 0x1a4c19088ef1215 0x24406083630bb6 0x2460bc82e10316) (w 0x13405780290c99 0x24400f811d0773 0x5e434a869d012a 0xf6a00fc18b05c2)) (q (w 0xb840bc80a3099e 0xc84477842c8123 0x176c34980910112 0x1a74402864d015e) (w 0x474014801f05c2 0x1152048c18b02f2 0x134080815902aa 0x4403c805700a2))) (q (q (w 0x49c08e80290122 0xa60c582e102f2 0x28a048c8cb0711 0xa400f8179081a) (w 0xb840618090803f 0xa40608363003e 0x58200fc2e10316 0xaec465890b0042)) (q (w 0x5e434a869d056a 0x8608b811305c2 0xd8a014c81b0131 0x1f8c2ed80290cfe) (w 0x1cfc03180210d26 0x5e434a869d0852 0x82a048c01f05c2 0x5bc1ed83ad04ce))))))) (q (q (q (q (q (q (w 0x176c08b81130262 0x22c0bc86950d3a 0x256349801f05c2 0xa41cc82050081) (w 0x176c1b180990136 0x5e434a869d012a 0x1a4c00f811705c2 0x1d5c16a80ce8053)) (q (w 0x1a7401480630856 0xb8404584170d2a 0x18401040298122 0x7c17080291226) (w 0x51c0b6864c8043 0x5e4402811f0182 0x176c17080570042 0xb8403089130d26))) (q (q (w 0x13642ed4029803e 0xee40ab404185c2 0xaec465890b0132 0x4241708179056a) (w 0x24402086928123 0x176a014c029003e 0x1060bc802902ea 0x30402083630bb5)) (q (w 0x840bc8029023e 0x133400f402185c2 0x7e17080210d26 0xd3432683850749) (w 0x57406280c1041a 0x1a5434e844302b2 0xf4a010c2e102f2 0x164c34985db01ca)))) (q (q (q (w 0x1a9c34e82d31216 0x842014c2e10116 0x3041a6864d009e 0x1a5434e8157018a) (w 0x1a12020c2e102f2 0x564014c4bb0052 0xd8c06d80c10242 0x242c34982c30bb6)) (q (w 0x1a740e380210082 0x1a9417081790d2a 0x36c01481208043 0x110c34985db06c6) (w 0xf6c0ac826705d6 0x1a7401087d50186 0x1a9417081790d2a 0x242c26683208043))) (q (q (w 0x840f085db0d26 0xdc01f82e102f2 0x21c046808f007a 0x7842c54021803e) (w 0x12d434985db06c6 0xdc17081790042 0x5ca010c01f011a 0x242c34985db03c2)) (q (w 0xf401b82e102f2 0xb82010c021003e 0x7c01f869d11ee 0x232c19040298d2a) (w 0xb840bc80c3022a 0x24c4898320807b 0xf4014816100c2 0x840a685db0d26))))) (q (q (q (q (w 0x7e1708179003e 0x19d435080250d3d 0x175434b808b0d4e 0x1d5c263401f803e) (w 0x232c25882d509aa 0x5fc317818d0baa 0x17d40c7869302f2 0x8604582e1003e)) (q (w 0x1a4c31782eb0ec9 0x17d4170818f02fe 0x55a014c021003e 0x9a409a833b0112) (w 0x175431782eb060e 0x6340bf80290d26 0x17d41708179031e 0x185200fc021003e))) (q (q (w 0x7ea010c6a90312 0x541f340298816 0x64131403d801e 0xad415d80128083) (w 0x6e0c0801a809f 0x21e059818f134d 0x14cc067408988b2 0x22c282861500ba)) (q (w 0x22422c818501b2 0xac4e280ce811b 0x3640458505011a 0x14cc0d3402b8112) (w 0x2a8c0c380588113 0x102c2d6825c811b 0xbb404681ef02a6 0x5e4192832905e2)))) (q (q (q (w 0x236242802b0886 0x2341a889d70949 0xac24280d90116 0x1cd440886548117) (w 0x2c41e9408d8452 0x23e18d83ef082a 0x132c1bf40918d3a 0x124c2044093803e)) (q (w 0x14c049864d015e 0x2440d78207087a 0x1a5c23086a08123 0x24600f80910886) (w 0x1a5c205801f0c8d 0x25600f865a8127 0x11a432a40a38f3a 0xe601c811c8163))) (q (q (w 0x44e14188250da5 0x1ad208ac16b0f19 0x45e067805d80ba 0x1e420a3c1cb05f5) (w 0x7240e587a30232 0x45e0a381168233 0x72c24187890d31 0x267c17f8114828f)) (q (w 0x124434e861f1546 0xe5c0bc81890322 0x1c3c3fe8229143a 0xd1435a81190ce6) (w 0x246c36e834b0692 0x1740e481cb038a 0xacc3b8405d8e26 0x45c2828146822b)))))) (q (q (q (q (q (w 0x17602e80d90d3a 0x45e025805302b1 0x1aa208cc0d1019d 0x1652089c1130506) (w 0x5fc2fb41478036 0x45c1d3414d8c62 0x424436411782f2 0x1974369415382ae)) (q (w 0x99412841558c2e 0x54a0acc0d1110a 0x6843e541538342 0x17400a873f00be) (w 0x3ec080810b0272 0x10ca02fc0d90012 0x2407d810f0342 0x174472410b81b2))) (q (q (w 0x43c085886d02db 0x42e06c800901f6 0x42c0938845009d 0x36400480fb0342) (w 0x2122085c05d00be 0x12c0a9410f8342 0x49e0a8843e8097 0x23dc1e2892f06f5)) (q (w 0x54025812702ba 0x4c0f8829f020e 0x68408483210186 0x17c080810f00ba) (w 0x2407d810b0212 0xd54253404b81b2 0x152087c3c502da 0x43c1a683850366)))) (q (q (q (w 0x174177801500fe 0x314083805f0202 0x53c06c800901f6 0x5b4019810b0096) (w 0x3ec08581090096 0x2609c80d90012 0x6f2019c9d7019d 0xd32025c0e90662)) (q (w 0x17425f405580ba 0x1fe02e873e80bf 0x5a080c05d0f35 0x174009401780ba) (w 0x3602e800c8027 0x3f2083c05d09e9 0x1741cc40fd80ba 0x42e02e88f68213))) (q (q (w 0x2462087c05d100d 0x1742af412780ba 0x54602e89be829f 0xf4a0a9c05d0781) (w 0x17414e415d80ba 0x43602e810c82db 0x11c20b9c05d04f9 0x1741f4418780ba)) (q (w 0x64602e84ba8317 0xcfa0d3c05d1315 0x17424a41b380ba 0x1a602e8068838b) (w 0xac20e3c05d0825 0x17402041c980ba 0x13e02e804e8083 0x56a02ec05d011d))))) (q (q (q (q (w 0x1cda047c10b026e 0x72e36a832d0656 0x1b8a0f0c451020d 0x69447d41cb8396) (w 0x7c622f886483df 0xaa4148816b0ca9 0x21c410282388417 0x8461e68054841b)) (q (w 0x4fa0bbc07b02ed 0xfc209fc43f112e 0x97621781970982 0x98e0ca867f0671) (w 0x7ea132c0190079 0xaa44a44267850e 0x3b409880110016 0x9ec11e80d08017))) (q (q (w 0x43c44240ed8a02 0x2d41ac81b500a6 0x6bc0ae882b0812 0xcf2029c7b501a2) (w 0x33c087c75b01b2 0x35608780d484d3 0x179213ec02f04d1 0x158c0fd42838602)) (q (w 0x9ea14ec10f019e 0x1cc0f1427b821e 0xec41118443088e 0x102c37b83050766) (w 0x2942048405069e 0x2dc05787110cca 0x18fc09b862302f6 0x4aa039c1cb0276)))) (q (q (q (w 0x1ae4094871f14c6 0x43c3fe81370572 0x1ce0398704814b 0x33e087823b019d) (w 0x4ae311817b0c7d 0x46608780b50231 0x1a8408c850700e5 0x53a039c0a501b2)) (q (w 0x1a8438283d501e2 0x1cc00885050a06 0x4411f8942814b 0x296052807380e6) (w 0xb9208cc10f08fd 0x294067413b84ea 0x16b423c407380e6 0xdd424583bc814b))) (q (q (w 0x53e08781e4819f 0x9aa0f1c10f0631 0x43c31341e5821e 0x9ae0878566847f) (w 0x161a158c1cb089d 0x72c3d842b98396 0x5f6087817c8587 0x9da16ac10f0721)) (q (w 0x43c15042778396 0x89e0e582268543 0x120210bc1cb042d 0x43c07742e1821e) (w 0x2060e5808081df 0x8620a2c1cb0289 0x43c00341cb821e 0xce0878032800f)))))))) (q (q (q (q (q (q (q (w 0x3b210cc10f0949 0x1cc2d840ed821e 0xb9611e827a821f 0x22176c0d91215) (w 0x36410540098022 0x82e06c87ea8023 0x7f20d8c0d90361 0x76419141fd82c6)) (q (w 0xc06168826885f7 0x1a4a183c119025d 0x7a18cc6a10966 0xc134431b8432) (w 0x3840c0851e8007 0x18c4527830c81c3 0xc860d7843c861b 0x1b4a195c0370959))) (q (q (w 0x182c1d081830aaa 0x19140c085eb02fe 0xc3e0d7830e865b 0x1b32198ca3904d1) (w 0x20cc365433d87ba 0x1aa40c18630867f 0x19140c186d2868b 0xd2e1da837c8693)) (q (w 0xd363c784590dd5 0xa3c205849d12c1 0x53c30c85b3047e 0x9641b28200847f) (w 0x53e0f1814f0c32 0x806074803705f1 0x190a12cca3f0c61 0x3ba17cc60902fe)))) (q (q (q (w 0xd4606c801f13ae 0x5e422c828d0705 0xd4617c8351151a 0xbe41a8851f01dd) (w 0xbe606c801f02fe 0x110402e8051036d 0x36409a833b078e 0xfaa19dc7bf035e)) (q (w 0x1efc19d89db0982 0xd4617c818502f2 0xd6626087bf07d5 0xa6c1c1436393b6) (w 0xae0bc802b134a 0x97214dc0ef0bd1 0xac232829b01de 0xbe40c680d9003e))) (q (q (w 0x5e417c836306a2 0x1d54457402b830a 0x97621083ce831b 0xc2a0c6c18d156d) (w 0x2a340c6829b955e 0x1414019418d956e 0x36400f833b05f3 0x6140bc835902f2)) (q (w 0x9f4282833a830b 0x7c0bc818513b6 0xa6a0c2c02b01b2 0x93a14dc755115e) (w 0x6140c6430b89be 0xae0bc817f0056 0x61606c8089003d 0x172015c02b008d))))) (q (q (q (q (w 0xfe413440478112 0x1d5447781cc831b 0x240dd41cd9026 0x236401541bb81d2) (w 0xbbc339435182f2 0x295c015435985d6 0x174c1c0829886c7 0x1414194828f057e)) (q (w 0xbbc4cc805d08d6 0x5e41b182f305d6 0xd4401580d9003e 0x7bc2c985d28533) (w 0xbbc1ac899900ba 0xac16982f305d6 0x295c14c835101b2 0x3a444341ef8056))) (q (q (w 0x91c01f808e8533 0x4e40ab408f8186 0xa6404781bf00ae 0x7a047c2b50186) (w 0x266445c80d9008e 0xac0e6808f008f 0x7bc11a835102f2 0x23c1758046811f)) (q (w 0x11e1a881ef046a 0x16602c817b0fcd 0x1134171857b0c79 0x37c080840e811f) (w 0x6bc188849f06aa 0x1640bc89f482af 0x6fe023802b053e 0x183412c808f0c7d)))) (q (q (q (w 0xaec02c81db0742 0x736023802b02f2 0x7340bc82350651 0x5e443e87e683df) (w 0xc6a0e6c1cd03de 0x1620f7c46501b2 0xc2c3cf405991de 0x9a406c88a5057e)) (q (w 0xe8418e84c5096e 0x188c169802b05e2 0x11c015805902f6 0x9a202cc1cd037e) (w 0x3643cf81bf914a 0xac02c82b502f6 0x5ec0df41cd808e 0x6fc0c281b8837f))) (q (q (w 0x11c12c80d9039a 0x2f41d0418580b2 0x6143068631011e 0x4ac0158059056a) (w 0x5ec28f408f808e 0x5e404789df063a 0xac02c82b5008e 0x16601582a7008f)) (q (w 0x5400c801b0c69 0xe4006401b801e 0x51a01cc0e90366 0x245401580df0012) (w 0xc24346408f808e 0x2f648a82ef0576 0x245409c8137028d 0x23c05e84348257)))))) (q (q (q (q (q (w 0xac0bc82ef0072 0x5ee02c8047122a 0xec01387e100a9 0xe4033807f023e) (w 0x56c0b0812b01d2 0x2454015817902f6 0xe602c80470036 0xee21380e91275)) (q (w 0xc9c0a3831f009d 0x2f41b6840307aa 0x23c0958191023e 0x42c22b84270076) (w 0x6c48a802b02f2 0x51a01cc039008e 0x7a01dc00d0026 0x604322404f81de))) (q (q (w 0x6ec46f40678bd6 0x23e2148905057e 0x494203802703e9 0x9c004804a804f) (w 0xafc482808f0076 0x16400d81790852 0x245401580390182 0xe140b9401b808e)) (q (w 0x38406c804e804f 0x11c00d815f0a6e 0xaec0e08a2c8037 0xbcc0bc8325064e) (w 0x11c00d8067122a 0x128403e401b8056 0x8c40bc8775009a 0x254a01cc01b0056)))) (q (q (q (w 0x2ac00b88c90576 0x344d287ee802f 0x1dd4026807d0366 0x54201dc7870462) (w 0xec21b808b08ba 0x6c47080e50462 0xe601c81790056 0x1944128808907dd)) (q (w 0x130454f8017036e 0x36400f88e10072 0x5e43ba804d01ca 0xe6015801b0462) (w 0xee0db81b507dd 0x1dd200bc04d002e 0x5c3ba40478942 0x11c07287b50462))) (q (q (w 0x5e0bc802b0036 0x11cc214820903a1 0x5c0de8243016a 0x5e43ba804d008e) (w 0x3943da80390462 0x1fb200bc02b0036 0x48408e84270046 0x1dd4420832504da)) (q (w 0x70c00d80e502f2 0x7bc00b802b056a 0x3d41af40178072 0x6e00b807b090a) (w 0x8e050839d0131 0x3d40bc801b02e9 0xae0bc81748037 0x5c015807b04fd))))) (q (q (q (q (w 0x1fa00dc0f50036 0x81c12a81ad0656 0x6c007801702f2 0x952015c4a106fe) (w 0xdfc015810b084e 0x6c0078017074e 0x10a400381fe8057 0x6c00b82550056)) (q (w 0x341ab87e48057 0x3c031806100aa 0xe4016809a8073 0x80408f8125018a) (w 0x6b407480370056 0x5c0bc8255074e 0x5c0d6402b8036 0xdc12a40398036))) (q (q (w 0xde00d80170072 0x1534196899109f1 0x81410d839b075e 0x80409281ed001a) (w 0xb415780550046 0x3a408f80c5067a 0x3c1d38255006e 0x5e400b81ad0056)) (q (w 0xabc02a84570036 0x5e4074811f018a 0x6c1d38255006e 0x13e2006c00f002e) (w 0x151c1968207071a 0x17c21481ff0212 0x108c19e807f0736 0xac0078255001a)))) (q (q (q (w 0x8e169801b002e 0x424011826f0109 0x34211805f0852 0x6c015800f04aa) (w 0x9ac1964023802e 0x30c10382dd0a9e 0xe741cd802302c2 0x108c03f81ff00be)) (q (w 0xe9c00681090852 0x3c00d802b04aa 0x10ea006c01702f2 0xf9a00dc3d5026e) (w 0xe9c006801b12b6 0x3ac454401b802e 0x13f428281ff003e 0x42c09c845504d2))) (q (q (w 0x954006803d07ce 0x8e00d8017074e 0x304085807f033d 0x115c011801901be) (w 0x6b41d382550036 0xb1c196401b802e 0x5c1d383d5026e 0xd9c0f3812c8047)) (q (w 0xfc04d809906e2 0x31446880550026 0x1441c283210186 0x116402b81170272) (w 0x5e4011834907ce 0x6b41d38255001a 0x4e00d8333002e 0xebc10d89910679))))))) (q (q (q (q (w 0x15401f809b0132 0x1441c2893d09f2 0xe9c12a817900ae 0x8e1998017035a) (w 0x115c085803f0081 0x56c13081d48057 0x3041ea80bb0056 0x340bc802307ce)) (q (w 0x5c0d683a704aa 0x4c1f685370666 0x3400b83a70036 0x251418d805c8027) (w 0x5e43df800d036e 0xc6c0ae401b8026 0x26a011c0e507fa 0x42c1e1818706ee))) (q (q (w 0xbe4190845308ae 0xce403c8057003e 0x6c00a802304fe 0x4c0bc87bf002e) (w 0x5bc03c80b08037 0x6c043848501ca 0x5e43df800d002e 0x4f4236401b8026)) (q (w 0x5e400987bf0036 0x952009c00d002e 0x1164442401b802e 0x21c09a89d70642) (w 0x6e00980170036 0x1efc0ae809d08d9 0x394006801702f2 0x3600989d70036)))) (q (q (q (w 0x341a2853509f1 0x172006c0170026 0x172009c1b713ae 0x9a40db864d0a0a) (w 0x130433f816b0026 0x82a009c263032a 0x5e06881791422 0x1d5440988ef138d)) (q (w 0x6040bf85e30c06 0x5e00b863d098a 0x6e46a83c703d1 0x1882011c3c70151) (w 0x143428481890036 0x5e400b86cb09f2 0x5c406d8022802f 0x4cc09885c08037))) (q (q (w 0x62431083c70036 0x1b2c27c850d0a12 0x5c134401b82f2 0x6c00680d90776) (w 0x6e0cd820e802f 0x5c0fd83b70de9 0x271a00dc01b0bc6 0xc94292852d04de)) (w 0x13405b85c08047 0xc9410280228057 0x8e0cd82bf11f6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,119307682897975),(1,11946344535),(2,1121515066619011186),(3,991347),(4,869281600038428811),(5,100615985537171),(6,1761313),(8,824246153520488512),(9,118208171581585),(11,868385),(13,869282149525438552),(15,12214255649),(16,105563585724449),(17,9187451432340412375146),(18,4612194984014454841361),(19,923347885311082635),(20,14563278880),(21,950344743123992682),(22,118761685377159),(23,2039931),(24,136904365760681),(25,966771),(26,76473745438467698732662898),(29,7932973730296428019826),(33,435805674616520401644369838214),(34,46),(41,118207567323250),(42,116561924391106),(46,124259243835506),(50,9334975844785841119373),(52,968373986114322546),(54,1139547607540310130),(57,1204336),(64,15053106169081903046688),(65,7158165463546794860682),(67,105563586494497),(70,475417035532276995045563179055),(72,118209714733110),(73,14564114486),(74,12214534198),(75,119304595562528),(79,36876628089078350105337882),(81,136353804632118),(82,79170675933209),(83,20273039378020927273554197639621591080),(86,136903627563161),(89,105563317084184),(95,79172353777679),(99,107214665932886),(100,5829734136073471377437),(102,869292042847903759),(103,9335173998771264872562),(104,1458299),(106,8187994167),(108,1581239),(115,136901479833735),(118,554009278378598422),(120,968374535333167216),(126,9335174016915689980018),(127,14362787926),(128,139103053611202),(130,549504031027224607),(131,9335174018564219273410),(133,121509458231453),(134,616559730283776518244101374091),(135,9262121072),(136,76169447804081804922970127),(137,138551351279677),(138,1121523864993980569),(140,8188223575),(141,3407841001077535926276414782881841),(145,50582836740113),(147,1139526167869014170),(151,1753174),(157,7896071238246543884367),(159,990902979300393098),(161,14362001441),(162,247615815549269652104945049626),(164,121501940981792),(165,4169446078257234583566),(166,86871619616801),(167,2434168958624296590023826312806432),(169,9335174027360043810930),(170,9298023790045345349664),(171,626462949805635345969096892530),(172,120958494064763),(174,118207835979890),(178,117657945587801),(179,75264635327072511286501490),(180,1139531664017686696),(181,87421711687819),(182,76473745442975696809074802),(187,716157013214765191),(190,62126769537056),(195,972895731240763506),(197,76473745488014991617630322),(198,136347629576222),(201,100615985537177),(211,98967590600871),(215,14430134386),(216,74960558977053760920043654),(218,873796743799586950),(219,124804368777350),(226,9335173996571838972018),(227,75263565316830446589853810),(228,9187473962435525976178),(229,453131393597956021411618439182),(233,1859699),(235,139104932765884),(237,1139516820207960209),(238,549504033309073455),(239,360331405596942367),(240,9335174014715928576194),(241,35738154827808),(242,35738154893344),(245,9298023783446127837200),(248,1135023668424442012),(249,1121515066753458342),(252,990909579994431603),(253,5906235424),(254,864770296446795807),(255,1116998271308333089),(257,508955141706620960),(261,106114885877906),(262,4219236431610674567745759043788940),(264,968389932053233858),(265,7084261355171153788966),(266,216198623455862798),(267,1837523629521952844),(268,8188223543),(273,6174736416),(275,297135835857889432578000748568),(278,123616834470152191827386402),(279,136353804116083),(280,968380033428308121),(281,1139547609687761010),(283,139104933027954),(285,8255332464),(287,391223207520419152043748622366),(288,9187523508080217874630),(290,62129655382064),(292,62129655578672),(293,136347697217651),(294,292766964819157017),(295,563017031416119356),(296,100067639189650),(297,6174670880),(298,105563720712225),(300,86871888052257),(301,68725382848541),(302,136903627808882),(303,136905641074802),(305,968374535870193809),(306,107215269904417),(307,105559022370848),(308,999542),(312,1067415239395909679),(314,117657945636953),(315,1837523629521862681),(316,292766965087731744),(317,531455546046693398),(318,2039926),(319,105563317993505),(320,105563317288993),(321,648579924898734111),(323,12885565504),(326,1139531664151781490),(328,824246153520488583),(333,75262753434885930347536414),(334,4501397411138478800910),(336,8188248129),(337,138546049253424),(338,1139547610090717298),(340,824246153520504977),(341,508942496047685664),(342,864778550032515136),(344,37480390175749196260900892),(347,50582903848991),(348,1769969634775760968),(352,100063813460022),(353,15089702383366206349318),(354,963875881360449600),(356,304567404733485990960005644319),(357,139104932503731),(358,549472143847866394),(359,9149877826425245270048),(360,1116998268691046464),(362,8188272727),(364,508955691529609264),(368,2064502),(370,806209208243904534),(371,9298276030116244635762),(372,5436465210),(374,869298643206905910),(380,942135),(381,824241204979884147),(382,950360137830416499),(383,824246703410520199),(384,1116998268892373056),(385,4464621016580431929376),(386,48383880593439),(387,14362296435),(389,1103450636370673724),(390,10604167198),(391,7932793568715254390798),(392,118761685827698),(393,100615985356915),(394,139104932561077),(395,120956816351346),(396,9298023804343291396128),(401,824250001341431923),(407,138548935000157),(408,105561036054592),(410,13087719538),(411,66498853102094289355292786),(413,7932969234394791518322),(414,105563720384545),(415,105557411618859),(418,105563719942177),(421,945818049456635918),(422,16980140190),(425,1468220762355195910),(429,508966136822898735),(432,1139547609688113266),(436,716157013214765195),(437,864776895597092923),(439,481917598876090382),(441,130306490867827),(442,1139547610090455154),(444,9150449799522517778464),(446,945799907514777614),(447,118761685311602),(451,1139547610761625714),(457,14094540954),(463,138555109695602),(465,1117010360701239328),(467,105563720744993),(468,43985767317518),(469,43985767284750),(477,117659958960234),(479,7490242865328479584320),(485,12885868608),(488,66526292607008),(491,1139547609687883890),(492,1139547609419415666),(496,508963937866752047),(497,8255332430),(498,139101174407282),(507,531473140380483606),(508,136347428249630),(510,824246153520562329),(519,990907377346904210),(524,8375790196096178053234),(525,623979813626244000692549574688),(526,136349643145248),(527,136902688039065),(540,12281446446),(546,864758206785314863),(549,292766964349526048),(557,121503618818080),(560,62128581632032),(561,136347428741198),(563,136351656632435),(567,14765695090),(569,972895727683526770),(570,1139547610493419634),(578,105563586428961),(582,4612222008912633413674),(587,14765670539),(591,118761685434482),(596,7932816104309470052406),(597,1139547610493149365),(599,1134974182883967018),(604,9187523508080217874633),(609,76473561025081153355620509),(612,136351656599606),(624,136351656632426),(636,105563720335393),(647,4612194984014522097711),(656,105562780344367),(661,105561304514607),(671,9039467613147485446204),(672,9150404803113427607606),(694,562985691509096480),(696,10603864094),(704,15089887040847405711394),(710,12214476854),(712,968374535870169230),(715,864776897878794299),(717,139104932602037),(726,1179729),(728,80273610948720),(729,62129386946608),(733,12885909568),(780,62128313196576),(789,562985691509030944),(804,62128312811537),(810,864771402066083904),(814,68724845707293),(815,120960373383315),(819,819741997224288271),(821,139104597278924),(827,481917598943272974),(833,139104597278893),(887,1134987379708313724),(930,48383880863775),(938,106114483200145),(939,136353804632183),(950,7158165463545855164550),(954,968361891486441614),(955,1121515068900958361),(960,86322065752122),(964,116010692018355),(969,136351656632398),(970,963875885588340800),(971,963870386419589150),(988,1116998272918937664),(1002,819754099772031030),(1033,106115020071065),(1044,86871888494619),(1045,118211594494102),(1047,864795044385005724),(1053,136903694032953),(1060,106115221528736),(1061,139104060407869),(1063,864777994169081871),(1088,118211594346631),(1090,2064507),(1094,136905573720233),(1103,136903694753961),(1107,1121530461929537689),(1108,136903627710614),(1115,136347428741232),(1116,98967590600762),(1134,972895731106177177),(1143,106114214731921),(1144,828762947488833683),(1145,508942495779250208),(1148,118761685508231),(1151,824246703410585742),(1158,70427603630808318149271692),(1167,873796744135131270),(1169,4169256927623446388768),(1183,968374535870177414),(1187,7932924197847889485967),(1194,10738720915),(1199,9187577554575019221164),(1201,16912441451),(1206,100616052662419),(1208,117657945448526),(1219,76472675473257231524511897),(1222,119311374590104),(1224,563012083009585200),(1225,292760367212609550),(1230,5755947163080322572320),(1237,824246703410593945),(1242,563012081130143773),(1251,98967590600810),(1253,98967590600782),(1254,549472143847800858),(1259,1007731),(1279,828762948831068275),(1293,8389501006),(1294,4612194960923368480800),(1303,98967590600816),(1315,1007694),(1318,16644006008),(1319,10604208158),(1328,12214820918),(1329,7516577835),(1334,563012083009577008),(1335,86865311293455),(1341,136353804116046),(1354,1007728),(1356,136349643120698),(1366,1135024764043100249),(1374,136353804116080)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2382082 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2374118802d0055 0x1c8c20887030eea 0x6c205819b0046 0x21240d0899c8037) (w 0x271c39286f50e3e 0xafc44f800507b2 0x14141dd84e10852 0x8e06c869f002e)) (q (w 0x6bc2f1806f06f9 0x1c7c1da8849034a 0x5c44f89c70dea 0xafc002801b0c7a) (w 0x1601180330852 0x1600280070e45 0xdf2015c02304d1 0x109c0ab402d80ee))) (q (q (w 0x247c0ac80090202 0x14c44280e901be 0x364370802b01a2 0xaa002c0050036) (w 0x5c111400993ae 0xe6442802a806f 0x197c0ac403d8a6e 0xfdc01583c901a2)) (q (w 0x1c0c06b84430046 0x18f406c869f000a 0xd84391401b8036 0x1c9400d840b0822) (w 0x143818443007a 0xe200dc0370012 0x104439182bf07b2 0x102c00480050e06)))) (q (q (q (w 0xb9406840058036 0x6e22184968013 0x5c0b286190e3d 0x61a011c6f5000a) (w 0xae28280010832 0xed4015802d0c79 0x1740d7871f04ba 0x5c011827d0a0a)) (q (w 0x11437a80d90d3e 0x8c27082688047 0x275c029402d81b2 0x32c0698703005a) (w 0x1430180d90d3e 0x9a414a8008805b 0x8c39184e1005a 0x36434f80050c06))) (q (q (w 0x11d42518100800b 0x35400f400986c2 0xde16b8278805b 0x5f201cca6104d1) (w 0x106c022403d85b6 0xbc40368326807f 0x11e169817c8083 0x1a5c30989b50d41)) (q (w 0x13e06a812e8097 0x16ca02bc0d50285 0x92202cc3b5029e 0x94a02fc47b08fa) (w 0x202030c3b10892 0x18414b858104ee 0x19e16d844a80c7 0x84a01bc03700b1))))) (q (q (q (q (w 0xde40974059839e 0xa4c07682a080db 0x10f4013821080df 0xffc17e40798272) (w 0x18e031856c80f7 0x1ca403ec229006d 0x11433686fb0d7a 0xca003c00700ff)) (q (w 0xc04003800d045e 0x7fc03f400793ae 0x29bc022403382c6 0x1abc0b181af06fa) (w 0x1abc35c83b50746 0x6dc173407f800e 0x2062378317092e 0x512042ca4704d1))) (q (q (w 0x188c414840f0886 0xed4332871100e6 0x2260b1807706fa 0x2241b589230ded) (w 0xc5c24b803a8113 0x220404481af08b2 0xee0b1834d035e 0xb5452382c91529)) (q (w 0xee022803b025e 0x42c41580eb0839 0x220404480810886 0x11416a812f035e) (w 0x1c01d8885073e 0xee0c1807f0066 0x9ea03fc5010541 0x344029823d0196)))) (q (q (q (w 0x35c037405380fe 0x1404149805280df 0x1bc05140538122 0x1c029812f0eae) (w 0x242019c03b0066 0x4ba01dc7570a02 0xa1c1bc837d035e 0x58c42786c3000e)) (q (w 0x50a003c0330872 0x1b44003800d088a 0x1e01984390b76 0xcc00387b90795) (w 0xce04b849e800f 0x1a42029c34b0e51 0x1bf2037c02f0432 0xba4357403d807a))) (q (q (w 0x20616982aa80ff 0x17f2044c2f50389 0x1274120408b849a 0x1d142d9834f0816) (w 0x1abc022822903be 0x2662878044811f 0x1ae400381d3011d 0x1c017830700fe)) (q (w 0x26e04b8008811f 0x1afa04ec6af0d5a 0x23c35b809d0132 0x23e00386b900fe) (w 0x16c10d81a91219 0xc8c078821500f2 0xed40398a63091e 0x1dc05683af0b5a)))))) (q (q (q (q (q (w 0x128c0808107008a 0x16e0038163069a 0x134024804303f9 0xe1403c843f0352) (w 0x10e0b18a630b62 0x146c4798683145d 0xfec0f989ff051e 0xdf41ea848f0646)) (q (w 0xd34251810100b6 0xc4022807702c6 0x188a024c00703a6 0x266414805b828a) (w 0x19940b1844308b2 0x6a4106409d8e22 0x19425e854d05ee 0x109425c4065820e))) (q (q (w 0xed40328a2e8143 0x72a032c3af0b5a 0x20bc414804301f2 0x28bc25e854d05ee) (w 0xc4022802f14c6 0x28408081070956 0x10e0038163069a 0x212a03dc49900f5)) (q (w 0x126c0d3844b097a 0xf54021822900f6 0x404083806506fa 0xc402484ab0142) (w 0x114056807703a6 0x23c0038163069a 0x110c08580988087 0x126388866502c6)))) (q (q (q (w 0x58c414832f00b5 0xbea02dc7110cca 0x1e4039810f01e2 0x1c251804900b6) (w 0xf82024c08f0086 0x12740228049076a 0x88410e80628093 0x298c39586051326)) (q (w 0x18e03b86650e22 0x18641a7840b0481 0x45403183b503be 0xfa031c1d3008a) (w 0x3c032c0150032 0x1c02180630092 0x1c0178307011e 0x153425e89ca8087))) (q (q (w 0x4040838047062a 0x74c01886d70dee 0x12625180a0808f 0x1bdc01e81d3008e) (w 0x15341b981f8808f 0xdac37e845903ae 0x11c0be82d305b6 0x23c00380430dee)) (q (w 0xd3407e80088087 0x72422d805a808f 0x16e0b18007008e 0xd041a18425030d) (w 0xd2c03b804480c7 0x220402d8497021e 0x22040238065035e 0x16e0038163035e))))) (q (q (q (q (w 0xa0c144804d0219 0xa34067843f027e 0x8e40b483950566 0x41c1018431038a) (w 0x54c080846f0466 0x102c11b888d02c6 0x272032c0070012 0xd04335844308c2)) (q (w 0x196003823700ca 0xa72013c139004d 0x29c0f2407b876a 0xb6c4c98221043a) (w 0x1dc388872b14c6 0x194022807700f6 0x4bc1398007005e 0x16e047804300b6))) (q (q (w 0x5400c834d007d 0x2041eb400f801e 0x2420580450292 0x3c02d86f7007a) (w 0x1c0b1808f0086 0xf603e8044801f 0x1d4161821703f5 0x8b412b82cc807f)) (q (w 0xfc18281e5042e 0xfe23081e30892 0x10e003800f00dd 0x1a5c325803d0d41) (w 0x9a4003850b0a0a 0x3c0218007005e 0x10e282827c807b 0x2bc15b8443066d)))) (q (q (q (w 0x97c0c383930f02 0xdfc188848902ce 0x16e02e81af093e 0x16c032c40b0609) (w 0x110c29f405b80fe 0x6dc244849702ce 0xbc24f837f0622 0x1cac16d8073035e)) (q (w 0x934302406f808e 0x1cac16d806f0852 0x6da037c163008e 0xe4c05782b70036) (w 0x12240b3825f030e 0xdfc0d7849f0622 0x1bc1da80970037 0x1224185816680df))) (q (q (w 0x6bc017849f0622 0x10a4045407585b6 0x1bf416d8a1b00ea 0x174023805b00de) (w 0xf400781630122 0x1a6c01f406f800e 0x26c35382db0c96 0xa7434883350d42)) (q (w 0xbc34b858d025e 0xbc037812f01aa 0xfe003803d001e 0x1be352803b0071) (w 0x163203ac1df0089 0x6bc029407b81b2 0x41403b803b0eae 0xee17c80d9008a))))))) (q (q (q (q (q (q (w 0x1ae2029c5350009 0xf42040c1af0696 0x1af4040812f00fe 0xec022807700a6) (w 0x1e4c042403b85f2 0x10c01dc0d90076 0x298c04f836e8087 0x8c094834b00b6)) (q (w 0x6bc03181c70726 0x1dc1348507025e 0x11406c8335005e 0x12ba02dc0430076) (w 0x11c23b802303ee 0x364017816300ba 0x16c02786af008a 0x8e01d802f0086))) (q (q (w 0x1d201dc0d90992 0x36434b8407069e 0x7407d404380f6 0xf542d2810306a6) (w 0xe2c20082b9044e 0x77c1d4834f06ba 0x199c12981fb07be 0x58c1f98043008a)) (q (w 0x142c049869b0d2e 0x8c06c803b00f6 0x36401182c1060e 0x364011806f003b) (w 0x114333829c8077 0x4bc01d802f00f6 0x8c34b801d0122 0x229a00ec16301b2)))) (q (q (q (w 0x3402b402384be 0x50c06c802c8077 0xb600e8053001a 0x1d5440988ef1171) (w 0x9640a681810bae 0x76016801d02c6 0xdd415280b90415 0x10e527818c805b)) (q (w 0x293c0218047009d 0x740c64047803a 0x255410580d1009f 0x14c020803480a7) (w 0xf9402389550416 0x1044af403585f2 0xb60168237090e 0x10601a8885009d))) (q (q (w 0x173c027c0250089 0x191432e860d0536 0x7431b863f0ae2 0x6bc20c81f080a7) (w 0x36412e833b00ba 0x4bc28382e080af 0xbe4020805300ae 0x123201ac035000a)) (q (w 0x9a43cb805d08ee 0x293c06c80470c8a 0x7431f863103ee 0x36401c4041800a) (w 0x8ac06686768073 0xbc42ea8327008a 0x166c44f87d503b6 0x1a44350803908ce))))) (q (q (q (q (w 0xd406c8093000a 0x5c415e85408073 0xca4193813505da 0x1a5c53680950436) (w 0x12c06c86a1008f 0x1a9c002801d0c5e 0xe606c80350072 0x1a941e88091025d)) (q (w 0xb606c858d005a 0x1a9c02580d9008d 0x7431786a1005a 0xd401c800501b2) (w 0x175c54c8648805b 0x7402140358d72 0x9a429a80348073 0xb401c819b033a))) (q (q (w 0xd600e83f9000a 0xe61ba87890549 0x16b4243802908e9 0xe40228041033a) (w 0xd401680d907ca 0x13c31b402985f2 0x68c2e786450c7e 0x18c432280c90c1a)) (q (w 0x9430d4041803a 0x10e31485cd008a 0x1bbc088813d061d 0x1142d6865d0dfa) (w 0x10c00088f908e6 0x65c1348507025e 0xa40168041033a 0xbe40028035005e)))) (q (q (q (w 0xcbc09186f6806b 0x6740cb80350bca 0x1401680290082 0xd600681428053) (w 0xc32020c96304d1 0xa401a8507003a 0x141c29882688087 0x11e0148005006a)) (q (w 0x5e44aa82510005 0x36401480350a0e 0x104023804307ca 0xa400280350a0e) (w 0x1c40a586a08007 0x1a5c0028691008a 0x7c016819d0baa 0x364001801d0c5e))) (q (q (w 0x14aa002c3310007 0x4c2ec401d8006 0x1aa401e86308053 0xd6c357402d8006) (w 0x10e1a181e08083 0x9cc1ba82cb0071 0x8a4167403985f2 0xc35486b9008a)) (q (w 0xb4c1388386808f 0x11c357804f8556 0x1ae400186a905f2 0x12dc0204047808a) (w 0x1aa435b80470d7e 0x10602286b90006 0x4d418b898704a1 0x9cc068896308b2)))))) (q (q (q (q (q (w 0xa04010826902f2 0x141c35b82f9068a 0x860018041006a 0x10600180070319) (w 0xa4c00b88f30089 0x16ec5268a950a6a 0x10600180210082 0x99c023c003007d)) (q (w 0xc24384750816 0xe617c80410072 0x18cc31f804f0c6d 0x9a4000800880a7) (w 0x14c1398335005e 0xbe402080450072 0x104017803b0006 0x174032801a8073))) (q (q (w 0x9a200dc28704e6 0x1e52006c00d0f2a 0x221402082690036 0xc13982f90072) (w 0x9401481548037 0x6c31986c3050e 0x221413982690f2a 0xe436986cb0d9a)) (q (w 0xc00680450006 0x3601c888504e6 0x8433880370df9 0x8a4020850b0072) (w 0x8a43158045001a 0x6e022800d0042 0xac244825f02cd 0x1740d780690622)))) (q (q (q (w 0x3fc023863f0002 0xc00d852b0a0e 0xe444282f904e6 0x6022800d0082) (w 0x401c88850075 0x361a380428003 0x6e00080030631 0xd2010c003067d)) (q (w 0x130c04440298232 0x5b40c5841f111a 0x18ba015c2b3046e 0x40018693007a) (w 0x1a4c01f862e8073 0x8fa01dc0010006 0x6bc1a5403d8452 0x46a01fc29d025e))) (q (q (w 0x10fc10a81fd009a 0x195403c83850352 0x1b341a583d50042 0x15408086c3109e) (w 0x1b043198007001a 0x3e4191400d8006 0xd2c1ea800d03b2 0x2b4018884f0d86)) (q (w 0x1b3413482c50092 0x1c01c843913ae 0x360e980030c66 0x160427182df049d) (w 0x8403082768043 0x186420587770bf2 0x12dc4c88225043e 0x9a4162800d0da6))))) (q (q (q (q (w 0x1b2c14380070872 0x1b1c36686330d86 0xe44eb80030ca6 0xf4022400d805a) (w 0x3c31b863f076a 0x360018039001a 0x1b0c143884f007d 0x1c007802f0d9a)) (q (w 0x114006803b0006 0x19140298642801f 0x18fc1da8a1d0606 0x3c31886330c6e) (w 0x36001800d008a 0x1a9c00d80130095 0x16ca007c00d0002 0x24c11488f31076))) (q (q (w 0x1142c683030d4a 0x435080030d26 0x1140ee80048027 0x186428885b28037) (w 0x14cc1f1807f11e6 0x14114801b0496 0x19b403e4005808a 0x118c27e82d10d7a)) (q (w 0x160228003000a 0x49c21f83d5077d 0x31c15681010b22 0x3dc454800307e6) (w 0x9400885d88037 0x1b4c365802182aa 0x1b0c14383130036 0x4c00680450006)))) (q (q (q (w 0x144254401b800a 0x404093843f07aa 0xe3c29c82b0804b 0x91416c814107be) (w 0x6ac22581fb04a6 0x5c400189470b5a 0xa8c24e811500be 0x22a449f8591004a)) (q (w 0xfcc063831301ee 0x6c1148001001a 0xb600280450026 0xb400581130895) (w 0xc49f8591004a 0x8a41f980c70002 0x11400d88a90626 0x4c00680f7000a))) (q (q (w 0x1abc1b582788017 0xbc295401b8006 0x2c0978503000a 0x9a2002c0450006) (w 0x2e002823b116e 0x9429080670e55 0x449f8591128e 0x1ae400186cd0dca)) (q (w 0x3dc18988a900e6 0x2c002800d008a 0x140c00e400b8026 0x114005823b025e) (w 0x13c3534005800a 0x3dc019400b8c56 0x574440893e8027 0x4c349401d835e)))))))) (q (q (q (q (q (w 0x4e00080030d86 0x42c683030d49 0x16b4131801a804b 0x9411486fb0606) (w 0x1400680450026 0xb63368036804b 0x941da83030d7a 0x1400680130452)) (q (w 0x3dc00e4013808a 0x40018693003b 0x1a5c027800e804b 0x11401280130002) (w 0x712007c00d000a 0x8dc119828d111a 0x1abc00d8a1d0dfa 0x7400740138452))) (q (q (w 0x1b4007c005001a 0x26a012c003050e 0x8436940318d82 0x1400686cb0062) (w 0x434986c3008a 0x860128003050e 0xe8a012ca7b0109 0xc60078025076a)) (q (w 0xed411483d10059 0x3c0108025025e 0x1a5a012c031008a 0x1400086910016) (w 0x9402280210452 0x110c4b882228017 0x1bf400d80130056 0x1435786d7143a)))) (q (q (q (w 0x1140108229001e 0x1ada009c00b004a 0x13c1da86bf0a1e 0xae50e8aac8037) (w 0x6c02780e30c32 0x940058013001a 0x14022800f0042 0x5d40cc81ea8017)) (q (w 0xac1d5806b00e2 0xed4114800307ea 0x9a4006801b009e 0x840128013005e) (w 0x14022800f025e 0x2e00986190016 0x1a82007ca9504d1 0x3a009c001003a))) (q (q (w 0x340028013157a 0x4f41b4400f8016 0x16b405f829c8037 0x4bc007802f0dee) (w 0x1400580450026 0x165c4e6401d801a 0x16c40bb82910252 0x1ae40018a630036)) (q (w 0x400586a100e6 0x3c0178045001a 0x110c09d401b803a 0x8dc004898d0cd6) (w 0x4c07186f70006 0x6c00286e5001e 0x2c00680010d42 0x2412d872a8013))))) (q (q (q (q (w 0x9d400186cd0c46 0x34009801b01c6 0x2c00280010d42 0x16c430280a502d6) (w 0x4bc00d80f301c6 0x2c35080730026 0x16002800d0002 0x1c3218a4f05a9)) (q (w 0x1e00280350006 0x26154816b0361 0x23fc026896d0361 0x2400180871356) (w 0x7c003817905fe 0x9fa004c001000a 0x7c00184850326 0x240038001000a))) (q (q (w 0x1c0178028800f 0x9c02a4009800a 0x3740da841f0046 0x39c159828b050a) (w 0x7c12a83a70012 0x1400180070002 0xd1427c81f700b2 0x14001833d008a)) (q (w 0x23c4026876c8013 0x2e15989ab11fe 0x2cc043818f0021 0x2e0bc82ff0016) (w 0xff409982b30105 0xc005848504fe 0x24000801f02f2 0x992003c005000e)))) (q (q (w 0x2600380050006 0x2340358677002d 0x63c059804511fe 0x1b0400c801502f2) (w 0x1c35680090dca 0xc0028001003e 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h48 h93 h95 h109 h111 h112 h115 h123 h125 h128 h143
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u51 := (R u115 Z2594 115)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u55 := (R u119 Z2806 119)
  have u120 := (R u127 (R u119 (R u115 Z2837 115) 119) 127)
  have u117 := (R u127 (R u119 (R u115 Z2843 115) 119) 127)
  have u103 := (R u127 (R u119 (R u115 Z2849 115) 119) 127)
  have u87 := (R u127 (R u119 (R u115 Z2850 115) 119) 127)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2382082 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u18 Z1089 18),(R (R Z2217 u111 111) u123 123),Z3933⟩,⟨(R (R Z351 u87 87) u103 103),Z1381,(R u98 (R u82 Z2583 82) 98),(R Z4023 u87 87)⟩,⟨Z564,(R u63 Z1560 63),(R u63 Z3025 63),Z4117⟩,⟨(R u48 Z786 48),Z1868,Z3328,(R u48 Z786 48)⟩⟩,⟨⟨(R u1 Z104 1),Z1187,Z2252,(R Z3956 u117 117)⟩,⟨Z404,Z1418,(R Z2671 u51 51),(R Z4046 u120 120)⟩,⟨Z614,(R Z1653 u95 95),(R (R Z3118 u123 123) u128 128),(R Z4159 u117 117)⟩,⟨Z815,(R u98 Z1949 98),Z3641,Z815⟩⟩,⟨⟨(R Z190 u66 66),Z1242,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3978⟩,⟨Z486,Z1440,(R (R Z2880 u55 55) u184 184),Z4066⟩,⟨Z671,(R u98 Z1735 98),(R Z3201 u190 190),Z671⟩,⟨(R u82 Z906 82),(R u48 Z2031 48),Z3854,(R u82 Z906 82)⟩⟩,⟨⟨Z287,(R u82 Z1319 82),(R u63 (R u48 Z2388 48) 63),(R Z4007 u117 117)⟩,⟨Z543,Z1509,Z2966,(R Z4094 u117 117)⟩,⟨Z723,(R u34 Z1810 34),(R u63 Z3243 63),Z723⟩,⟨(R u18 Z981 18),(R u34 Z2132 34),Z3911,(R u18 Z981 18)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u82 Z1115 82),(R (R Z2222 u111 111) u123 123),Z3938⟩,⟨Z382,(R Z1391 u123 123),(R u115 Z2623 115),(R (R Z4030 u87 87) u120 120)⟩,⟨Z594,(R u63 Z1568 63),(R Z3042 u51 51),Z4122⟩,⟨(R u48 Z793 48),Z1905,Z3495,(R u48 Z793 48)⟩⟩,⟨⟨(R u65 Z125 65),Z1191,Z2259,Z3960⟩,⟨(R u65 Z434 65),Z1425,(R Z2699 u120 120),(R Z4050 u93 93)⟩,⟨Z618,(R (R Z1657 u95 95) u128 128),(R (R Z3122 u123 123) u128 128),(R Z4163 u120 120)⟩,⟨(R Z826 u112 112),(R (R Z1982 u55 55) u167 167),Z3665,(R Z826 u112 112)⟩⟩,⟨⟨(R u65 Z225 65),Z1259,(R u48 Z2343 48),(R Z3982 u87 87)⟩,⟨(R Z510 u66 66),Z1456,Z2912,Z4072⟩,⟨Z703,(R u98 Z1740 98),(R (R Z3225 u125 125) u128 128),Z703⟩,⟨(R u82 Z912 82),Z2064,Z3868,(R u82 Z912 82)⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1328 82),(R u63 Z2402 63),Z4011⟩,⟨Z547,Z1516,Z2994,Z4098⟩,⟨Z755,(R u98 Z1827 98),(R u63 Z3266 63),Z755⟩,⟨(R u82 Z998 82),(R u98 Z2154 98),Z3916,(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1126,(R u48 Z2229 48),(R Z3943 u87 87)⟩,⟨Z389,Z1400,(R u115 Z2630 115),(R Z4034 u93 93)⟩,⟨Z600,(R u63 Z1573 63),Z3091,(R Z4145 u120 120)⟩,⟨(R u48 Z797 48),(R u98 Z1932 98),Z3553,(R u48 Z797 48)⟩⟩,⟨⟨(R u65 Z129 65),Z1202,(R Z2271 u112 112),(R Z3965 u93 93)⟩,⟨(R u65 Z446 65),Z1429,(R (R Z2724 u55 55) u181 181),(R Z4054 u93 93)⟩,⟨Z645,(R u98 (R u65 Z1689 65) 98),(R u63 Z3135 63),Z4167⟩,⟨(R u82 (R u65 Z859 65) 82),(R u48 Z2013 48),Z3756,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1282 u93 93),(R u109 Z2361 109),(R Z3986 u93 93)⟩,⟨Z519,(R Z1473 u157 157),Z2948,Z4077⟩,⟨Z715,(R Z1769 u51 51),(R u63 Z3232 63),Z715⟩,⟨Z922,(R u109 Z2096 109),Z3899,Z922⟩⟩,⟨⟨Z310,Z1337,(R (R u48 Z2458 48) u176 176),Z4015⟩,⟨Z554,Z1541,Z3003,(R Z4103 u103 103)⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1837 98),(R u63 Z3271 63),(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1009 82),(R u98 Z2161 98),Z3921,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1155 u55 55) u151 151),(R u48 Z2240 48),Z3948⟩,⟨Z400,Z1407,(R u119 (R u115 Z2639 115) 119),Z4039⟩,⟨Z610,(R Z1630 u160 160),Z3111,Z4149⟩,⟨Z808,(R u98 Z1942 98),Z3633,Z808⟩⟩,⟨⟨Z175,(R (R Z1230 u87 87) u120 120),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3970⟩,⟨(R u65 Z452 65),Z1436,Z2757,(R (R Z4061 u93 93) u120 120)⟩,⟨(R u109 Z653 109),(R u34 (R Z1729 u2 2) 34),Z3197,(R u109 Z653 109)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2021,Z3800,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨Z276,(R u18 Z1299 18),(R u109 Z2365 109),(R Z3994 u103 103)⟩,⟨Z532,Z1503,(R (R Z2961 u123 123) u125 125),Z4081⟩,⟨Z719,(R u115 Z1792 115),(R u63 Z3237 63),Z719⟩,⟨(R u115 Z963 115),(R u109 Z2109 109),Z3903,(R u115 Z963 115)⟩⟩,⟨⟨Z328,Z1356,(R Z2539 u117 117),(R Z4019 u87 87)⟩,⟨Z558,(R Z1547 u93 93),Z3016,(R Z4111 u103 103)⟩,⟨Z777,(R u98 Z1841 98),Z3317,Z777⟩,⟨(R (R (R Z1071 u87 87) u93 93) u117 117),(R Z2195 u171 171),Z3925,(R (R (R Z1071 u87 87) u93 93) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u18 Z1094 18),(R Z2218 u111 111),(R Z3935 u117 117)⟩,⟨(R (R Z352 u87 87) u103 103),(R Z1388 u95 95),(R u98 (R u82 Z2586 82) 98),(R Z4026 u87 87)⟩,⟨Z565,(R u63 Z1562 63),(R u63 Z3030 63),(R Z4119 u117 117)⟩,⟨(R u48 Z787 48),(R Z1877 u45 45),Z3488,(R u48 Z787 48)⟩⟩,⟨⟨(R u65 Z115 65),Z1188,Z2253,(R Z3957 u120 120)⟩,⟨Z405,Z1421,(R u115 Z2681 115),Z4047⟩,⟨Z615,(R (R Z1654 u95 95) u128 128),(R (R Z3119 u123 123) u128 128),(R Z4160 u117 117)⟩,⟨Z817,(R u98 Z1950 98),Z3642,Z817⟩⟩,⟨⟨(R Z191 u66 66),Z1247,Z2329,Z3979⟩,⟨Z497,Z1442,(R (R Z2881 u55 55) u184 184),(R Z4067 u103 103)⟩,⟨(R Z694 u142 142),(R u98 Z1736 98),Z3221,(R Z694 u142 142)⟩,⟨(R u82 Z907 82),(R (R (R Z2058 u103 103) u112 112) u120 120),Z3855,(R u82 Z907 82)⟩⟩,⟨⟨Z288,(R u82 Z1322 82),(R u63 (R u48 Z2390 48) 63),(R Z4008 u117 117)⟩,⟨Z544,Z1510,Z2972,(R Z4095 u120 120)⟩,⟨Z724,(R u34 Z1811 34),(R u63 Z3246 63),Z724⟩,⟨(R u18 Z983 18),(R u98 Z2145 98),(R Z3913 u117 117),(R u18 Z983 18)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u82 Z1119 82),Z2223,Z3939⟩,⟨Z383,(R (R Z1392 u95 95) u123 123),(R u115 Z2624 115),(R Z4031 u87 87)⟩,⟨Z595,(R u63 Z1569 63),Z3071,Z4123⟩,⟨Z794,(R u34 Z1910 34),Z3496,Z794⟩⟩,⟨⟨(R u65 Z126 65),Z1192,Z2265,Z3962⟩,⟨(R u65 Z437 65),Z1426,Z2706,(R Z4051 u93 93)⟩,⟨Z621,(R u34 (R u1 Z1663 1) 34),(R u63 Z3125 63),(R Z4164 u120 120)⟩,⟨(R Z829 u112 112),(R (R Z1983 u55 55) u167 167),Z3697,(R Z829 u112 112)⟩⟩,⟨⟨(R u65 Z227 65),Z1264,(R u48 Z2344 48),Z3983⟩,⟨Z512,(R Z1469 u157 157),(R Z2935 u185 185),(R Z4074 u117 117)⟩,⟨Z704,(R u98 Z1742 98),(R (R Z3226 u125 125) u128 128),Z704⟩,⟨(R u82 Z914 82),(R Z2089 u45 45),Z3895,(R u82 Z914 82)⟩⟩,⟨⟨Z300,(R u82 Z1329 82),(R u48 Z2448 48),Z4012⟩,⟨Z548,Z1538,Z2995,Z4099⟩,⟨Z761,(R u98 Z1828 98),(R u63 (R u48 Z3267 48) 63),Z761⟩,⟨(R u82 Z999 82),(R u98 Z2157 98),Z3917,(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1151 u55 55) u151 151),(R u48 Z2230 48),Z3944⟩,⟨Z391,Z1401,(R u119 (R u115 Z2632 115) 119),Z4035⟩,⟨Z601,Z1606,(R Z3092 u188 188),(R Z4146 u120 120)⟩,⟨Z804,(R u98 Z1936 98),Z3582,Z804⟩⟩,⟨⟨(R u65 Z130 65),Z1208,(R Z2275 u112 112),Z3966⟩,⟨(R u65 Z447 65),Z1430,(R (R Z2726 u55 55) u181 181),(R Z4057 u93 93)⟩,⟨Z646,(R u98 (R u65 Z1692 65) 98),(R u63 Z3137 63),Z646⟩,⟨(R u82 (R u65 Z862 65) 82),(R u48 Z2016 48),Z3793,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1283 u93 93),(R u109 Z2362 109),Z3987⟩,⟨Z522,Z1500,Z2958,Z4078⟩,⟨Z716,(R Z1770 u51 51),(R u63 Z3233 63),Z716⟩,⟨Z934,(R u109 Z2102 109),(R Z3900 u87 87),Z934⟩⟩,⟨⟨Z315,Z1341,(R (R u48 Z2459 48) u176 176),Z4016⟩,⟨Z555,Z1542,Z3004,(R Z4107 u103 103)⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1838 98),(R u63 (R u48 Z3272 48) 63),(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z1011 82),Z2170,(R Z3922 u87 87),(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1182,(R u48 Z2241 48),(R Z3949 u103 103)⟩,⟨Z401,Z1411,(R (R u115 Z2644 115) u123 123),Z4042⟩,⟨Z611,(R Z1631 u160 160),Z3112,Z4150⟩,⟨Z809,(R u98 Z1943 98),Z3635,Z809⟩⟩,⟨⟨Z176,(R (R Z1231 u87 87) u120 120),(R (R u109 Z2324 109) u111 111),Z3974⟩,⟨Z455,Z1437,Z2778,(R Z4062 u93 93)⟩,⟨(R u109 Z657 109),(R u98 Z1730 98),(R Z3198 u190 190),(R u109 Z657 109)⟩,⟨(R u82 Z901 82),(R u48 Z2025 48),Z3816,(R u82 Z901 82)⟩⟩,⟨⟨Z277,(R u18 Z1302 18),Z2374,Z3995⟩,⟨Z539,Z1504,(R Z2962 u123 123),Z4082⟩,⟨Z720,(R Z1794 u103 103),(R u63 Z3239 63),Z720⟩,⟨(R Z964 u87 87),Z2114,Z3905,(R Z964 u87 87)⟩⟩,⟨⟨Z331,(R Z1364 u155 155),(R u34 (R u18 Z2557 18) 34),(R Z4020 u87 87)⟩,⟨Z559,(R Z1548 u93 93),Z3017,(R Z4112 u103 103)⟩,⟨(R u48 Z781 48),Z1850,Z3318,(R u48 Z781 48)⟩,⟨Z1076,Z2200,Z3927,Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u82 Z1113 82),(R (R Z2219 u111 111) u123 123),(R Z3936 u120 120)⟩,⟨Z353,(R (R Z1389 u95 95) u123 123),(R u98 (R u82 Z2587 82) 98),(R Z4027 u87 87)⟩,⟨(R Z591 u140 140),(R u63 Z1563 63),(R u63 Z3031 63),(R Z4120 u120 120)⟩,⟨(R u48 Z790 48),(R u109 Z1887 109),Z3489,(R u48 Z790 48)⟩⟩,⟨⟨(R u65 Z117 65),Z1189,Z2257,Z3958⟩,⟨Z406,Z1423,(R u115 Z2682 115),Z4048⟩,⟨Z616,(R (R Z1655 u95 95) u128 128),(R (R Z3120 u123 123) u128 128),(R Z4161 u117 117)⟩,⟨Z820,Z1955,Z3644,Z820⟩⟩,⟨⟨Z194,Z1248,(R u48 Z2341 48),Z3980⟩,⟨Z498,Z1444,(R (R Z2883 u55 55) u184 184),Z4068⟩,⟨(R Z695 u142 142),(R u98 Z1737 98),Z3222,(R Z695 u142 142)⟩,⟨(R u82 Z909 82),(R (R (R Z2061 u103 103) u112 112) u120 120),Z3856,(R u82 Z909 82)⟩⟩,⟨⟨Z289,(R u82 Z1323 82),(R u63 (R u48 Z2392 48) 63),(R Z4009 u120 120)⟩,⟨Z545,Z1512,Z2975,(R Z4096 u120 120)⟩,⟨Z751,(R u34 Z1813 34),(R (R u63 (R Z3247 u55 55) 63) u191 191),Z751⟩,⟨(R u18 Z985 18),(R u98 Z2151 98),(R Z3914 u120 120),(R u18 Z985 18)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z1120 82),(R u48 Z2224 48),Z3940⟩,⟨Z385,(R (R Z1393 u95 95) u123 123),(R u119 (R u115 Z2626 115) 119),(R Z4032 u87 87)⟩,⟨Z598,(R u63 Z1571 63),Z3074,(R Z4143 u117 117)⟩,⟨(R u48 Z795 48),(R u34 Z1918 34),Z3498,(R u48 Z795 48)⟩⟩,⟨⟨(R u65 Z127 65),Z1197,Z2269,(R Z3963 u87 87)⟩,⟨(R u65 Z440 65),Z1427,Z2710,(R Z4052 u93 93)⟩,⟨Z630,(R u34 (R u1 Z1666 1) 34),(R u63 Z3126 63),Z4165⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1984 u55 55) u167 167),Z3726,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1265,(R u48 Z2345 48),Z3984⟩,⟨Z515,(R Z1470 u157 157),(R Z2937 u185 185),(R Z4075 u120 120)⟩,⟨Z705,(R u98 (R Z1745 u66 66) 98),(R (R Z3227 u125 125) u128 128),Z705⟩,⟨(R u82 (R Z916 u66 66) 82),(R u109 Z2091 109),Z3896,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨Z308,(R u82 Z1331 82),(R u48 Z2450 48),Z4013⟩,⟨Z550,Z1539,Z2997,Z4100⟩,⟨(R Z771 u95 95),(R u98 Z1829 98),(R u63 Z3268 63),(R Z771 u95 95)⟩,⟨(R u82 Z1007 82),(R u98 Z2158 98),Z3918,(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1153 u55 55) u151 151),Z2233,(R Z3945 u93 93)⟩,⟨Z395,Z1404,(R u119 (R u115 Z2633 115) 119),Z4037⟩,⟨Z605,(R Z1628 u160 160),(R Z3094 u188 188),Z4147⟩,⟨Z805,(R u98 Z1937 98),Z3613,Z805⟩⟩,⟨⟨Z159,Z1222,(R u109 Z2307 109),Z3968⟩,⟨(R u65 Z449 65),Z1432,Z2753,(R Z4058 u93 93)⟩,⟨(R u109 Z648 109),(R u98 (R u65 Z1694 65) 98),(R u63 Z3139 63),(R u109 Z648 109)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u48 Z2019 48),Z3794,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨Z244,(R Z1286 u93 93),(R u109 Z2363 109),Z3988⟩,⟨Z528,Z1501,(R (R Z2959 u123 123) u125 125),(R Z4079 u103 103)⟩,⟨Z717,(R u115 Z1780 115),(R u63 Z3235 63),Z717⟩,⟨(R Z941 u51 51),(R u109 Z2103 109),Z3901,(R Z941 u51 51)⟩⟩,⟨⟨Z318,Z1345,(R (R u48 Z2460 48) u176 176),(R Z4017 u87 87)⟩,⟨Z556,Z1545,Z3007,(R (R Z4109 u103 103) u117 117)⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1839 98),(R u63 Z3273 63),(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z1012 82),Z2178,Z3923,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨Z88,Z1184,(R u48 Z2242 48),Z3950⟩,⟨Z402,Z1412,Z2647,Z4043⟩,⟨Z612,Z1644,Z3113,Z4152⟩,⟨Z811,(R u98 Z1944 98),Z3637,Z811⟩⟩,⟨⟨Z184,Z1235,(R (R (R u109 Z2325 109) u111 111) u125 125),(R Z3976 u117 117)⟩,⟨Z459,Z1438,Z2799,(R Z4063 u93 93)⟩,⟨(R u109 Z659 109),(R u98 Z1731 98),(R Z3199 u190 190),(R u109 Z659 109)⟩,⟨(R u82 Z902 82),(R u48 Z2026 48),Z3823,(R u82 Z902 82)⟩⟩,⟨⟨Z281,(R Z1311 u154 154),Z2375,Z3996⟩,⟨Z541,Z1506,(R (R Z2964 u123 123) u125 125),Z4090⟩,⟨Z721,(R u34 Z1801 34),(R u63 Z3240 63),Z721⟩,⟨(R u18 Z972 18),(R u34 Z2122 34),(R Z3906 u103 103),(R u18 Z972 18)⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),Z1370,(R u34 (R u18 Z2560 18) 34),(R Z4021 u87 87)⟩,⟨Z560,(R Z1551 u93 93),(R u63 Z3019 63),(R Z4113 u103 103)⟩,⟨Z783,Z1852,Z3325,Z783⟩,⟨(R u18 Z1087 18),Z2205,(R Z3928 u103 103),(R u18 Z1087 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1114 82),(R (R Z2221 u111 111) u123 123),Z3937⟩,⟨Z380,(R (R Z1390 u95 95) u123 123),(R u119 (R u115 Z2621 115) 119),(R (R Z4029 u87 87) u117 117)⟩,⟨Z593,(R u63 Z1566 63),(R u63 Z3037 63),Z4121⟩,⟨(R u48 Z792 48),(R (R Z1901 u103 103) u117 117),Z3491,(R u48 Z792 48)⟩⟩,⟨⟨(R u65 Z118 65),Z1190,Z2258,Z3959⟩,⟨(R u1 Z423 1),Z1424,(R u115 Z2683 115),Z4049⟩,⟨Z617,(R (R Z1656 u95 95) u128 128),(R Z3121 u123 123),(R Z4162 u120 120)⟩,⟨(R Z825 u112 112),(R (R Z1979 u55 55) u167 167),Z3649,(R Z825 u112 112)⟩⟩,⟨⟨(R u65 Z221 65),Z1254,(R u48 Z2342 48),(R Z3981 u87 87)⟩,⟨(R Z509 u66 66),Z1446,(R (R Z2884 u55 55) u184 184),Z4071⟩,⟨Z702,(R u98 Z1739 98),(R (R Z3224 u125 125) u128 128),Z702⟩,⟨(R u82 Z910 82),(R (R (R Z2062 u103 103) u112 112) u120 120),Z3866,(R u82 Z910 82)⟩⟩,⟨⟨Z293,(R u82 Z1325 82),(R u63 Z2401 63),(R Z4010 u120 120)⟩,⟨Z546,Z1513,Z2992,Z4097⟩,⟨Z752,(R u98 Z1826 98),(R u63 Z3265 63),Z752⟩,⟨(R u82 Z997 82),(R u98 Z2152 98),Z3915,(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u82 Z1121 82),(R u48 Z2228 48),Z3942⟩,⟨Z386,Z1394,(R u119 (R u115 Z2627 115) 119),(R Z4033 u87 87)⟩,⟨Z599,(R u63 Z1572 63),Z3087,(R Z4144 u117 117)⟩,⟨(R u48 Z796 48),(R u34 Z1922 34),Z3547,(R u48 Z796 48)⟩⟩,⟨⟨(R u65 Z128 65),Z1200,(R Z2270 u112 112),Z3964⟩,⟨(R u65 Z443 65),Z1428,(R (R Z2722 u55 55) u181 181),(R (R Z4053 u93 93) u103 103)⟩,⟨Z632,(R u34 (R u1 Z1668 1) 34),(R u63 Z3128 63),Z4166⟩,⟨(R u18 (R u1 Z838 1) 18),Z2011,Z3745,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1277,(R Z2354 u45 45),(R Z3985 u93 93)⟩,⟨Z518,(R Z1471 u157 157),Z2947,Z4076⟩,⟨Z714,Z1746,(R Z3229 u128 128),Z714⟩,⟨Z917,Z2093,Z3897,Z917⟩⟩,⟨⟨Z309,(R u82 Z1332 82),(R (R u48 Z2456 48) u176 176),Z4014⟩,⟨Z551,Z1540,Z2998,Z4102⟩,⟨(R Z772 u111 111),(R u98 Z1836 98),(R u63 (R u48 Z3270 48) 63),(R Z772 u111 111)⟩,⟨(R u82 Z1008 82),(R u98 Z2160 98),Z3919,(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1154 u55 55) u151 151),(R u48 Z2236 48),Z3946⟩,⟨Z399,Z1406,(R u115 Z2636 115),(R Z4038 u103 103)⟩,⟨Z607,(R Z1629 u160 160),(R Z3096 u188 188),Z4148⟩,⟨Z806,(R u98 Z1938 98),Z3632,Z806⟩⟩,⟨⟨Z172,Z1225,(R u109 Z2309 109),(R Z3969 u103 103)⟩,⟨(R u65 Z450 65),Z1433,Z2755,(R (R Z4060 u93 93) u117 117)⟩,⟨(R u109 Z651 109),(R u98 (R u65 Z1695 65) 98),Z3177,(R u109 Z651 109)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u48 Z2020 48),Z3799,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨Z275,(R u18 Z1290 18),(R u109 Z2364 109),Z3992⟩,⟨Z531,Z1502,(R (R Z2960 u123 123) u125 125),(R Z4080 u103 103)⟩,⟨Z718,Z1781,(R u63 Z3236 63),Z718⟩,⟨(R u115 Z952 115),Z2106,(R Z3902 u93 93),(R u115 Z952 115)⟩⟩,⟨⟨Z320,Z1350,Z2488,(R (R Z4018 u87 87) u93 93)⟩,⟨Z557,Z1546,Z3015,(R (R Z4110 u103 103) u120 120)⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1840 98),(R u63 (R u48 Z3274 48) 63),(R (R Z776 u95 95) u111 111)⟩,⟨Z1038,(R Z2193 u171 171),(R Z3924 u93 93),Z1038⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1186,Z2247,Z3954⟩,⟨Z403,Z1413,(R Z2670 u51 51),(R Z4045 u117 117)⟩,⟨Z613,Z1649,Z3117,(R (R Z4158 u117 117) u120 120)⟩,⟨Z814,(R u98 Z1948 98),Z3639,Z814⟩⟩,⟨⟨Z185,Z1236,(R (R (R u109 Z2326 109) u111 111) u125 125),(R Z3977 u120 120)⟩,⟨Z471,Z1439,(R (R Z2802 u117 117) u120 120),(R Z4064 u93 93)⟩,⟨(R Z665 u93 93),(R u98 Z1732 98),(R Z3200 u190 190),(R Z665 u93 93)⟩,⟨(R u82 Z903 82),(R u48 Z2029 48),Z3850,(R u82 Z903 82)⟩⟩,⟨⟨Z282,(R u82 Z1316 82),(R Z2381 u112 112),Z4004⟩,⟨Z542,Z1507,Z2965,(R Z4093 u117 117)⟩,⟨Z722,(R u34 Z1802 34),(R u63 Z3242 63),Z722⟩,⟨(R u18 Z974 18),(R u34 Z2128 34),Z3907,(R u18 Z974 18)⟩⟩,⟨⟨(R (R Z350 u87 87) u103 103),Z1375,(R u98 (R u82 Z2577 82) 98),(R (R Z4022 u87 87) u103 103)⟩,⟨Z562,(R u63 Z1557 63),(R u63 Z3024 63),Z4116⟩,⟨(R u48 Z784 48),Z1855,Z3327,(R u48 Z784 48)⟩,⟨(R u18 Z1088 18),Z2211,Z3929,(R u18 Z1088 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

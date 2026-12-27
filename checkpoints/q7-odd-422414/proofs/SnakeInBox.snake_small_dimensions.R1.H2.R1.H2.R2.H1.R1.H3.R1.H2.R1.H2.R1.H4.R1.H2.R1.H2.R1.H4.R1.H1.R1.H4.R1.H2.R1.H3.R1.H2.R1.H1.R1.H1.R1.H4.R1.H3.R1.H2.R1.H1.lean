import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2546734 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 14362214486) (lf 90119) (lf 90119)) (lf 56628540153895) (lf 183623811153990) (lf 3309863)) (node (lf 2080497675) (lf 62125695688721) (lf 66526426882133) (lf 3514795)) (node (lf 118208171532423) (lf 66524816023577) (lf 108807751456828358694338600) (lf 12214255640)) (node (lf 87971601793174) (lf 1441187618913452064) (lf 1693419988130267224) (lf 16241279011))) (node (node (node (lf 9597689991) (lf 16242221170) (lf 9597689991) (lf 9597689991)) (lf 7046766601) (lf 123709085556881) (lf 3424567)) (node (lf 82209907429036952849055752) (lf 102816485367955) (lf 136903762043081) (lf 3285391)) (node (lf 17044376608779) (lf 4094124075) (lf 68727060930605) (lf 100066027552796)) (node (lf 35736342732825) (lf 11953940565911115726914) (lf 8389566573) (lf 16241279022))) (node (node (lf 110512261111943) (lf 12550774955) (lf 133605092909203) (lf 3227973)) (node (lf 5570224147) (lf 12685058227) (lf 53332555702301) (lf 3539321)) (node (lf 102815008776331) (lf 35738222026781) (lf 64329148424243) (lf 100066161770526)) (node (lf 123705863938193) (lf 7047159881) (lf 3227907) (lf 12482797626))) (node (node (lf 13624369291) (lf 12684992653) (lf 1761367) (lf 3277139)) (node (lf 116560313360530) (lf 100617327796375) (lf 860261) (lf 100065222246416)) (node (lf 846764701413228684) (lf 139100906021037) (lf 68727597867093) (lf 12215148598)) (node (lf 1859747) (lf 1663115) (lf 3244315) (lf 12885819456)))) (node (node (node (node (lf 1204359) (lf 15033213024) (lf 1204359) (lf 1204359)) (lf 56628540137479) (lf 1712209) (lf 3244331)) (node (lf 3154239495) (lf 106114751766673) (lf 53332287348761) (lf 3260771)) (node (lf 963857191810515078) (lf 106115288719541) (lf 1941731) (lf 14362001432)) (node (lf 1318945) (lf 106115557171361) (lf 136905641238713) (lf 16912449571))) (node (node (node (lf 10134610055) (lf 16913309820) (lf 10134610055) (lf 10134610055)) (lf 15637749927) (lf 1728595) (lf 3211577)) (node (lf 114910844559501) (lf 133602945163411) (lf 1117012018962530504) (lf 3482023)) (node (lf 10404224881745549475850) (lf 3959775259) (lf 15906480301) (lf 117658213859356)) (node (lf 53330676293661) (lf 1876181) (lf 8389500989) (lf 105565330604086))) (node (node (lf 2885804043) (lf 3288703019) (lf 5973385299) (lf 3162439)) (node (lf 10134659219) (lf 12416622741) (lf 1585320401323098192) (lf 3244411)) (node (lf 12550627467) (lf 68723839311925) (lf 63228563054643) (lf 117658348077086)) (node (lf 1008894837821505680) (lf 15638012103) (lf 3350935) (lf 15369453626))) (node (node (lf 42333143965709) (lf 26941189316623) (lf 1540279456911376406) (lf 3359063)) (node (lf 30238650343447) (lf 101167352037526) (lf 1908965) (lf 117657408552976)) (node (lf 18144022454287) (lf 106115557073053) (lf 136905641320661) (lf 12886237248)) (node (lf 1417379) (lf 7315497035) (lf 3440927) (lf 14362001475)))) (node (node (node (node (lf 1335443) (lf 133055940280416) (lf 1335443) (lf 1335443)) (lf 100616656707719) (lf 7583965257) (lf 3457327)) (node (lf 79174434898054) (lf 1466419) (lf 53332287332377) (lf 3424615)) (node (lf 31337759301641) (lf 136901614297257) (lf 15906463915) (lf 835608)) (node (lf 53328528793629) (lf 106115490054304) (lf 136905574121656) (lf 12885426222))) (node (node (node (lf 13355901063) (lf 16912449638) (lf 13355901063) (lf 13355901063)) (lf 15637881001) (lf 12470512450370236071954) (lf 3375425)) (node (lf 7674638256168252850316) (lf 8929061900174174208146) (lf 14094516378) (lf 3309941)) (node (lf 10671595675) (lf 103916399583387) (lf 1657386792527921232) (lf 10469818396)) (node (lf 53330676293649) (lf 6912925767) (lf 139104664527037) (lf 12214640694))) (node (node (lf 5033517067) (lf 7315365933) (lf 7852433429) (lf 3293515)) (node (lf 12013723795) (lf 16443154581) (lf 15101264080) (lf 3416479)) (node (lf 85835946946058649289785356) (lf 95509714816837451367415836) (lf 133605898215603) (lf 10604036126)) (node (lf 1335331) (lf 15638143177) (lf 3547567) (lf 136351925076026))) (node (node (lf 918828892453707914) (lf 1360112928808026126) (lf 118761685926086) (lf 3539287)) (node (lf 47830836371475) (lf 35737953558553) (lf 1612345848116297766) (lf 133050571571216)) (node (lf 1288047087694594062) (lf 139100905906333) (lf 139104933028053) (lf 14362632278)) (node (lf 1876137) (lf 7315496973) (lf 3178789) (lf 917571)))) (node (node (node (node (lf 1543626759) (lf 1876070) (lf 1543626759) (lf 1543626759)) (lf 3825541159) (lf 62128917192781) (lf 3309875)) (node (lf 1187857) (lf 63225610002451) (lf 123709622509781) (lf 3211625)) (node (lf 84628054252200188107210772) (lf 1116994424628740264) (lf 15235375275) (lf 16912449560)) (node (lf 35736342749201) (lf 614467) (lf 1024059) (lf 827438))) (node (node (node (lf 9740205152083120300038) (lf 136355683172466) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 32438747504683) (lf 16309199059) (lf 3506497)) (node (lf 3422724115) (lf 4094107701) (lf 14094516378) (lf 3424633)) (node (lf 10537361547) (lf 103366643761306) (lf 1990771) (lf 138548935098396)) (node (lf 106113677910161) (lf 14362935495) (lf 16980476092) (lf 133053121708086))) (node (node (lf 10403045515) (lf 15906218155) (lf 14295916693) (lf 3457359)) (node (lf 14161436819) (lf 1396146674501730326) (lf 1859683) (lf 86871082516496)) (node (lf 103914386186381) (lf 139101174472891) (lf 1099011914909499570) (lf 138549069316126)) (node (lf 811043) (lf 1663051) (lf 3490065) (lf 123158187999296))) (node (node (lf 25840603766799) (lf 35737416622121) (lf 118761685827734) (lf 3408225)) (node (lf 100615985488019) (lf 35737953542169) (lf 66528037642343) (lf 10603446296)) (node (lf 88521357615247) (lf 1581121) (lf 9298262528114529304756) (lf 835619)) (node (lf 1026919682631073954) (lf 15906513101) (lf 3309861) (lf 123159664394326))))) (node (node (node (node (node (lf 155659) (lf 133055269191766) (lf 155659) (lf 155659)) (lf 30239724199943) (lf 183623811153934) (lf 3326247)) (node (lf 3154239499) (lf 62126769446957) (lf 48934106603545) (lf 3539297)) (node (lf 118209782210711) (lf 66524279021593) (lf 108807751488355205353373736) (lf 12482723864)) (node (lf 87971601793166) (lf 1441187618913386528) (lf 1693419988130267192) (lf 16241680498))) (node (node (node (lf 10134560903) (lf 16643981413) (lf 10134560903) (lf 10134560903)) (lf 11879653543) (lf 123709085524113) (lf 3473719)) (node (lf 97316511015053) (lf 133603213615283) (lf 136904298930389) (lf 3375473)) (node (lf 32437673631771) (lf 4094124059) (lf 13429788191944442740780) (lf 102265050841116)) (node (lf 53328528777241) (lf 1679561) (lf 8389566557) (lf 16643981358))) (node (node (lf 110512261177481) (lf 12550758539) (lf 16309182611) (lf 3260741)) (node (lf 3422773267) (lf 12148170901) (lf 68725987057693) (lf 3162491)) (node (lf 10671579275) (lf 68723839311931) (lf 7718330451) (lf 102265185058846)) (node (lf 123708011454621) (lf 7047028745) (lf 3285391) (lf 117660227125306))) (node (node (lf 13624500363) (lf 15906349229) (lf 48934106488855) (lf 3293523)) (node (lf 1237015) (lf 828762948696850582) (lf 893029) (lf 102264245534736)) (node (lf 846763051944411276) (lf 139100906021021) (lf 68727597867061) (lf 12482723875)) (node (lf 434221) (lf 1679437) (lf 3391773) (lf 133053792796736)))) (node (node (node (node (lf 1335431) (lf 15369764960) (lf 1335431) (lf 1335431)) (lf 88858040197222780681601030) (lf 6510223437) (lf 3309867)) (node (lf 3154370575) (lf 106114751733905) (lf 66526426882121) (lf 3309923)) (node (lf 963870386419851410) (lf 136901614297269) (lf 1941707) (lf 15033171992)) (node (lf 18144022470681) (lf 106115557105825) (lf 136905641107641) (lf 16912769148))) (node (node (node (lf 11208351879) (lf 917606) (lf 11208351879) (lf 11208351879)) (lf 12416589993) (lf 63227757764691) (lf 3522875)) (node (lf 6493974569610265067656) (lf 133603213598867) (lf 1117015867454554312) (lf 3506545)) (node (lf 87421711769747) (lf 11584825526706189451290) (lf 1135037413527748780) (lf 123155772080156)) (node (lf 35736342700049) (lf 125358554317000) (lf 8389369917) (lf 12214362166))) (node (node (lf 5033287691) (lf 4094009387) (lf 6241820755) (lf 3162443)) (node (lf 12013707411) (lf 16443187381) (lf 1585320401323098144) (lf 3277179)) (node (lf 6862900449933387776138) (lf 35738221912093) (lf 134706483716307) (lf 123155906297886)) (node (lf 1008911880453079196) (lf 14564335817) (lf 3449251) (lf 12483084346))) (node (node (lf 86321394720907) (lf 1360113478899417126) (lf 1540278906820018198) (lf 3424599)) (node (lf 47830836387863) (lf 100617260679318) (lf 1941733) (lf 123154966773776)) (node (lf 17044242358287) (lf 139101174472877) (lf 136905641320629) (lf 548899)) (node (lf 1482915) (lf 6241787981) (lf 3473695) (lf 15033172035)))) (node (node (node (node (lf 89070240874630) (lf 136354475212896) (lf 89070240874630) (lf 89070240874630)) (lf 100066833784994) (lf 7584096337) (lf 3506479)) (node (lf 86871083442314) (lf 32439284441139) (lf 66526963769417) (lf 3457383)) (node (lf 48929945346057) (lf 136902151184565) (lf 1859787) (lf 917528)) (node (lf 18144022437905) (lf 106115489988768) (lf 136905573990584) (lf 548910))) (node (node (node (lf 13356032135) (lf 16241279088) (lf 13356032135) (lf 13356032135)) (lf 15637749897) (lf 12470512451469747699730) (lf 3408193)) (node (lf 7674638256168252850312) (lf 3825639475) (lf 1720474) (lf 3342709)) (node (lf 102814874558611) (lf 102816351084699) (lf 1657386792527921200) (lf 10469900316)) (node (lf 88521357631633) (lf 5839052807) (lf 16980541676) (lf 15369420854))) (node (node (lf 9597722763) (lf 7315234829) (lf 102762974726248130400632852) (lf 3342667)) (node (lf 14161207443) (lf 1499191) (lf 15101264032) (lf 3383707)) (node (lf 85837127663781805736280084) (lf 106115557187765) (lf 134156727894226) (lf 10604118046)) (node (lf 319523) (lf 14564270217) (lf 3383707) (lf 138550948364346))) (node (node (lf 1171471) (lf 1450033) (lf 972895731106496662) (lf 3244381)) (node (lf 47832446984211) (lf 66524816023607) (lf 1612345848116068390) (lf 136349106503696)) (node (lf 1288047087694561294) (lf 7084401006900703232156) (lf 139104933028021) (lf 15033172003)) (node (lf 1482925) (lf 14027432139) (lf 3195173) (lf 16241279043)))) (node (node (node (node (lf 4764852231) (lf 917605) (lf 4764852231) (lf 4764852231)) (lf 7046766631) (lf 62128917192777) (lf 3326259)) (node (lf 26940249612303) (lf 92487031319405306755432466) (lf 136903762043093) (lf 3309929)) (node (lf 84628054252200188107210760) (lf 1116998273120764072) (lf 129757540335786) (lf 86871887822876)) (node (lf 53328528793617) (lf 680003) (lf 942139) (lf 1876014))) (node (node (node (lf 9740205152083657170950) (lf 138554706460786) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 32438747488267) (lf 14295916691) (lf 3522881)) (node (lf 5570207763) (lf 7852204085) (lf 68725987057749) (lf 3449251)) (node (lf 12550643867) (lf 846779546229620890) (lf 7852679267) (lf 10603487262)) (node (lf 123705863954577) (lf 13423403142) (lf 139104597409980) (lf 136351656640566))) (node (node (lf 11476787339) (lf 12685025453) (lf 16443449557) (lf 3490127)) (node (lf 29139004497941) (lf 1396146124410372118) (lf 13060808269526108487714) (lf 9663963152)) (node (lf 6936696433977169445004) (lf 103916399665309) (lf 133605831098546) (lf 376867)) (node (lf 1368227) (lf 1486229663507824650) (lf 3522833) (lf 12885729344))) (node (node (lf 2080514063) (lf 62125695688745) (lf 118211594469526) (lf 3440993)) (node (lf 118208171532435) (lf 66524816023605) (lf 62129454243913) (lf 286744)) (node (lf 88521357582479) (lf 35738222010417) (lf 9298276040562678857908) (lf 1335398)) (node (lf 1368103) (lf 14027432077) (lf 3326245) (lf 14362124374))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 136353804124246) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 56628540203047) (lf 183623811121166) (lf 3162411)) (node (lf 25840603750407) (lf 62126769446953) (lf 53332287348809) (lf 3162467)) (node (lf 118209782145159) (lf 94298575369917379513745432) (lf 136904835670185) (lf 12885426200)) (node (lf 87971601760398) (lf 1441187618644951072) (lf 1693419988130136120) (lf 16643981347))) (node (node (node (lf 11208302727) (lf 16644874360) (lf 11208302727) (lf 11208302727)) (lf 12416524455) (lf 123159329734856) (lf 3506487)) (node (lf 114908697059469) (lf 102816619585683) (lf 136904298930377) (lf 3441009)) (node (lf 32437673615379) (lf 3959840811) (lf 16980484301) (lf 105563585773596)) (node (lf 35736342732817) (lf 1745097) (lf 8389566525) (lf 16912449582))) (node (node (lf 109962438189190) (lf 837764100167843978) (lf 1089988771796639890) (lf 3293509)) (node (lf 5570256915) (lf 16443154611) (lf 12839492372788570325020) (lf 3187075)) (node (lf 12550660251) (lf 68723570860061) (lf 7718330419) (lf 105563719991326)) (node (lf 123708011454609) (lf 14027399367) (lf 3293443) (lf 123157785346106))) (node (node (lf 15944059559947) (lf 15906218125) (lf 1540279456911474758) (lf 3342675)) (node (lf 17044108140563) (lf 101167352135846) (lf 958565) (lf 105562780467216)) (node (lf 846764701413179532) (lf 106115557138589) (lf 112434676543674628493180980) (lf 12483584058)) (node (lf 10773348927599370633250) (lf 5436448843) (lf 3522845) (lf 136352327729216)))) (node (node (node (node (lf 1204363) (lf 15033221216) (lf 1204363) (lf 1204363)) (lf 88859811084653856798556166) (lf 7583965261) (lf 3359023)) (node (lf 87420906365067) (lf 105564995944616) (lf 66526426882073) (lf 3342691)) (node (lf 963870385950048390) (lf 106115288719529) (lf 1941675) (lf 827416)) (node (lf 18144022470673) (lf 106115288670369) (lf 136904835801273) (lf 12214255662))) (node (node (node (lf 13355835527) (lf 16241279078) (lf 13355835527) (lf 13355835527)) (lf 15637815465) (lf 47834460741651) (lf 3277117)) (node (lf 7674566190327676371080) (lf 6863008549520194945170) (lf 14161633435) (lf 3539313)) (node (lf 87421711769739) (lf 103916399648939) (lf 62129722695729) (lf 10469810204)) (node (lf 53328528744465) (lf 1630279) (lf 68727329366077) (lf 117659958689846))) (node (node (lf 2885902347) (lf 7315234859) (lf 7852433491) (lf 3195211)) (node (lf 14161191059) (lf 12685058197) (lf 1585320401323032608) (lf 3342715)) (node (lf 1286173) (lf 68723839311917) (lf 134706483716275) (lf 10604027934)) (node (lf 8265006124671624773776) (lf 15638077641) (lf 3482023) (lf 12483166266))) (node (node (lf 112711552868493) (lf 1360113478899417102) (lf 119311441748167) (lf 3473751)) (node (lf 47830433718279) (lf 1515577) (lf 2007269) (lf 9664512016)) (node (lf 10551681742394114621454) (lf 139101174472861) (lf 139104664576213) (lf 1335363)) (node (lf 1417385) (lf 7315529805) (lf 3490079) (lf 827459)))) (node (node (node (node (lf 1105927) (lf 138553498501216) (lf 1105927) (lf 1105927)) (lf 92370185240710) (lf 6510223377) (lf 3522863)) (node (lf 86871083442310) (lf 30240126951443) (lf 53332287234073) (lf 3506535)) (node (lf 48929945329673) (lf 136902151184553) (lf 1859755) (lf 16241279000)) (node (lf 35736342749209) (lf 106115221553312) (lf 136904768684216) (lf 14362001454))) (node (node (node (lf 7305658333200028598407) (lf 16643981424) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8560118009301034123400) (lf 14430150867) (lf 3440961)) (node (lf 7674638256168252833928) (lf 4094074931) (lf 1654938) (lf 3252619)) (node (lf 10537361555) (lf 103366643826858) (lf 1657386792527724592) (lf 133051376877596)) (node (lf 106113677910173) (lf 98531217821732469624815622) (lf 139104597409980) (lf 12214648886))) (node (node (lf 10403029131) (lf 11879686315) (lf 14564368595) (lf 3359055)) (node (lf 12013756563) (lf 1396146674501828646) (lf 15101198496) (lf 9663873040)) (node (lf 103914654638235) (lf 106115557187757) (lf 134156727894194) (lf 133051511095326)) (node (lf 352291) (lf 15638012041) (lf 3326217) (lf 12885450816))) (node (node (lf 25839664226315) (lf 35737416622125) (lf 118761685926038) (lf 3318163)) (node (lf 47832447049751) (lf 31339772715033) (lf 1612345298024710182) (lf 138548129792016)) (node (lf 1288046537603203086) (lf 9298010295745849426076) (lf 9298276040563618513076) (lf 15033720928)) (node (lf 1876141) (lf 15906480331) (lf 3227941) (lf 16643981379)))) (node (node (node (node (lf 2617434119) (lf 1876080) (lf 2617434119) (lf 2617434119)) (lf 3825606697) (lf 62127843385361) (lf 3424565)) (node (lf 82209907429036952849072140) (lf 102816619602099) (lf 123709622509769) (lf 3342697)) (node (lf 1269787) (lf 1531963) (lf 1941613) (lf 10940022812)) (node (lf 53330676293663) (lf 811075) (lf 207816020082746) (lf 835630))) (node (node (node (lf 92918464454791) (lf 138555109113976) (lf 92918464454791) (lf 92918464454791)) (lf 10994520700901422022666) (lf 16309215443) (lf 3547567)) (node (lf 1812127763) (lf 93091568025198314593337364) (lf 53332555767837) (lf 3473785)) (node (lf 102815008776339) (lf 102816283967642) (lf 7852679251) (lf 10940039198)) (node (lf 123708011454623) (lf 1646665) (lf 3162371) (lf 138550679928886))) (node (node (lf 13624270987) (lf 11879686285) (lf 14564368533) (lf 3539279)) (node (lf 46731190542357) (lf 101717107957927) (lf 133056209641634) (lf 10939924496)) (node (lf 720662262378037388) (lf 139100906021045) (lf 2007157) (lf 1335342)) (node (lf 1400995) (lf 1679563) (lf 3424537) (lf 15369502784))) (node (node (lf 3154255887) (lf 35737416622097) (lf 1777753) (lf 3473761)) (node (lf 118209782145171) (lf 35737953443865) (lf 62129454243881) (lf 1335320)) (node (lf 87421577519247) (lf 35737953509409) (lf 2039929) (lf 917539)) (node (lf 30239724216359) (lf 15906480269) (lf 3162407) (lf 15369683030))))) (node (node (node (node (node (lf 1138823) (lf 138552827412566) (lf 1138823) (lf 1138823)) (lf 56628003266567) (lf 183623408467982) (lf 3195179)) (node (lf 2080497671) (lf 62126769446929) (lf 66526963769431) (lf 3228003)) (node (lf 819742003734659206) (lf 94300641405253634983526424) (lf 128108407095464) (lf 548888)) (node (lf 87421510402190) (lf 106115557171377) (lf 1693419987324829752) (lf 16644333688))) (node (node (node (lf 13355786375) (lf 16912449637) (lf 13355786375) (lf 13355786375)) (lf 11342766217) (lf 114912656949392) (lf 3522871)) (node (lf 97317584773263) (lf 133603213631667) (lf 1008925627905638600) (lf 3457393)) (node (lf 32437673615371) (lf 3959840795) (lf 16980484269) (lf 10469531676)) (node (lf 53328528777233) (lf 1745101) (lf 8389501021) (lf 102266795671606))) (node (node (lf 1812062219) (lf 1417261) (lf 1744981) (lf 3342661)) (node (lf 5570453523) (lf 12685090997) (lf 1843297) (lf 3219847)) (node (lf 12550627475) (lf 35738221977629) (lf 7718199347) (lf 10603749406)) (node (lf 864779649745649808) (lf 14564270279) (lf 3326211) (lf 12483076154))) (node (node (lf 24740957921293) (lf 26941189349415) (lf 1540279456911474710) (lf 3391829)) (node (lf 47830433718291) (lf 101167352135830) (lf 1876195) (lf 9664225296)) (node (lf 1302559) (lf 139101174472885) (lf 139104933028083) (lf 12885426211)) (node (lf 1384611) (lf 6241755211) (lf 3359007) (lf 138551351017536)))) (node (node (node (node (lf 1335435) (lf 15033303136) (lf 1335435) (lf 1335435)) (lf 88859811120682653817520134) (lf 6510223433) (lf 3440943)) (node (lf 87420906365063) (lf 97318323159184) (lf 66526963769429) (lf 3359079)) (node (lf 48930482233367) (lf 136902151184567) (lf 15906660555) (lf 1875992)) (node (lf 35736342749213) (lf 106115490054320) (lf 136905574121688) (lf 12482723886))) (node (node (node (lf 11208417415) (lf 16643981414) (lf 11208417415) (lf 11208417415)) (lf 12416524425) (lf 63227757748243) (lf 3350935)) (node (lf 7674638247921714299016) (lf 8929043885775664726162) (lf 1720522) (lf 3277173)) (node (lf 102815008792731) (lf 103916399648923) (lf 62129454063665) (lf 15369207836)) (node (lf 53330676293657) (lf 5839069255) (lf 14020088509751603462204) (lf 123157516910646))) (node (node (lf 5033385995) (lf 7315267629) (lf 6241853525) (lf 3244363)) (node (lf 10403111059) (lf 16443220149) (lf 1585320401054597152) (lf 3391869)) (node (lf 51131384569877) (lf 68723839311901) (lf 134706483585203) (lf 15369224222)) (node (lf 1008911880453062800) (lf 14027399305) (lf 3514795) (lf 133053390143546))) (node (node (lf 918828891648401546) (lf 1360113478899384334) (lf 119311441748119) (lf 3490135)) (node (lf 47832447000599) (lf 31339772813337) (lf 1612345848116297798) (lf 9664593936)) (node (lf 1288047087694594070) (lf 139100905971869) (lf 139104664576181) (lf 14362001443)) (node (lf 1482921) (lf 7315628109) (lf 3522847) (lf 835651)))) (node (node (node (node (lf 1543577607) (lf 835685) (lf 1543577607) (lf 1543577607)) (lf 1384489) (lf 7583965201) (lf 3277107)) (node (lf 86871016292486) (lf 32439284424723) (lf 66526963769369) (lf 3539303)) (node (lf 48932092846089) (lf 864792845495992488) (lf 1663147) (lf 16643981336)) (node (lf 53328528793625) (lf 581699) (lf 1024115) (lf 15033172014))) (node (node (node (lf 1122313) (lf 16912449648) (lf 1122313) (lf 1122313)) (lf 1400875) (lf 133605092925651) (lf 3473729)) (node (lf 1204243) (lf 7852171315) (lf 14094516378) (lf 3375481)) (node (lf 102814874558603) (lf 103366643826842) (lf 1657386792259289136) (lf 136349911810076)) (node (lf 123705863954589) (lf 118210990497927) (lf 16980541628) (lf 12214730806))) (node (node (lf 13624254603) (lf 12684992683) (lf 16443416787) (lf 3440975)) (node (lf 14161240211) (lf 1396146674501828630) (lf 123709555343520) (lf 85771570872336)) (node (lf 103914386186389) (lf 106115557187741) (lf 134156727763122) (lf 136350046027806)) (node (lf 417827) (lf 8560262142083443769480) (lf 3457297) (lf 117660629778496))) (node (node (lf 1140973579) (lf 62125695688749) (lf 972895731106496662) (lf 3375457)) (node (lf 47832446984199) (lf 66524279136281) (lf 1908841) (lf 10469212184)) (node (lf 88521357615255) (lf 9298023808193998979228) (lf 9150688575524852891828) (lf 1876131)) (node (lf 1876149) (lf 13758980237) (lf 3260709) (lf 16912449603)))) (node (node (node (node (lf 4765048839) (lf 16241279077) (lf 4765048839) (lf 4765048839)) (lf 7046897705) (lf 62128917192721) (lf 3359031)) (node (lf 82209907429036952849072136) (lf 133602945179827) (lf 136904298930391) (lf 3244397)) (node (lf 17044376608787) (lf 4094124083) (lf 68727060930637) (lf 10469359644)) (node (lf 18143888220177) (lf 696397) (lf 2072701) (lf 917550))) (node (node (lf 110510650499207) (lf 102815948431499) (lf 14430134419) (lf 3178821)) (node (lf 3422740499) (lf 12416622771) (lf 68725987057741) (lf 3506553)) (node (lf 10671579283) (lf 1548349) (lf 7852679219) (lf 10603577374)) (node (lf 106113677893777) (lf 7047028807) (lf 3187075) (lf 105565599039546))) (node (node (lf 11476885643) (lf 15906250925) (lf 1098997070630109332) (lf 3162451)) (node (lf 99516339626131) (lf 101717107957911) (lf 827491) (lf 9664053264)) (node (lf 846764701413228692) (lf 103916399599773) (lf 66528306159701) (lf 12214255651)) (node (lf 1466531) (lf 13758980235) (lf 3522841) (lf 12885737536))) (node (node (lf 25840603750411) (lf 62126769446959) (lf 53332287348821) (lf 3490145)) (node (lf 100615985488007) (lf 66524816023593) (lf 66528037642281) (lf 376856)) (node (lf 720663361889681550) (lf 1441187618913452080) (lf 66527500640313) (lf 1335408)) (node (lf 56628003282983) (lf 1062963875027697804) (lf 3211559) (lf 14362132566))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e5a41fc43d08e1 0x148a420c6eb0502 0xa1c3c8484389c6 0x9fc37248458502) (w 0x1002422c8450dbe 0xf2c1d548478826 0x212e03c826c9093 0x179a426c6d30d1d)) (q (w 0x213e31885e78da6 0x1aec307485182de 0x204a42ac69110a7 0x1c4242bc80d09f2) (w 0x216e27c8859892e 0x1c4a42ec6d30c61 0x217e41a880f092e 0x203231dc5d10c75))) (q (q (w 0x18e242cc82f10b2 0x21862f683850b9e 0x1ae2431c11d066d 0x219e31a88658d76) (w 0x1aec35248698b06 0x21b629b886b8d72 0x1832437c3cb0955 0x1aec33d48718da6)) (q (w 0x21d626788738d72 0x67426748778b0a 0x21ee27c858090f3 0x5cc43ec5e70ced) (w 0x220636986b690ff 0x1ae62e586b90b09 0x1ada441c6d30ced 0x107c3764885909a)))) (q (q (q (w 0x173434948879056 0xbac11282e69113 0x223642e860c9117 0x1c22447c8810c3d) (w 0xbb41734891892e 0x21261f988489127 0x17ba44ac6d30d45 0x1ad434f45ef8ba2)) (q (w 0x79429185f5112f 0x148c44b86409133 0x1a042ec45238742 0x225e102826a8bb3) (w 0x1c2a44dc8710d45 0x9fc1c2489d891a 0x184435485ea913f 0x228e1a087329143))) (q (q (w 0x22960ce81990dd5 0x229e267857f0a6d 0x18c433b86a3070a 0x77c15580129153) (w 0x22b608181869157 0x15ea457c2f305a9 0xf2c23c48b18596 0x225434748b3878a)) (q (w 0x22840b8468f8a62 0x5c419f8862916b 0x173431885eb0702 0x174e30686110ba6) (w 0x18360cb80e902e5 0x612431c2bf0559 0xdb40b048b7837a 0x135422a88489173))))) (q (q (q (q (w 0x22ee25a84b309a6 0xe0c45ec84f02e5 0x1f9c1ab87d2917f 0xdb41b187be9183) (w 0x1dc400948c19182 0x1d141b687589187 0x231e340867e918b 0x1aa432c48c98c72)) (q (w 0x196e340865a9197 0x172c31048cd8c26 0x234643e84cc919f 0x234e09a81390025) (w 0x234a46ac36d02c9 0x4a469c13b0eca 0x1da400948d78f16 0x1dd63ba80128ed3))) (q (q (w 0x23523b2c7650025 0x96c1ba48d58386 0xe842e4864691b3 0x97c1c948db8bf6) (w 0x184246ec36b0b72 0x18dc13786118b9a 0x1dde3bb801291bf 0x1612470c6d30c3d)) (q (w 0x238431848e390ce 0x1892473c2d911cb 0x17b416c88e98b9e 0x13ac27685b291d7) (w 0x1354257884911db 0x23c635d866a91df 0x23d623488f38bd2 0x1adc47bc6d30cd1)))) (q (q (q (w 0x17a247dc46911f3 0x174435648fd919e 0x23a416d48ff8a6e 0x174433849018bda) (w 0x1d863b080129207 0x195a482c5d10c29 0x2426234890791e2 0x1f5c3d682f31009)) (q (w 0x1eb424387ba9217 0x23dc33b490d8f5e 0x1b3e36886ce921f 0x19a2488c5cf0bd9) (w 0xbcc409485d90ba 0x17ca489c7af0fb2 0x24560f286290d8e 0x17b413785cf0c25))) (q (q (w 0xa6c2e186168b9f 0x1dc40fc45c38bee 0x18fc1d045ed8ffa 0x13ac27685b48c2f) (w 0x20a43c581f88ee3 0x7942e485fa8f17 0x17ee2b385928b93 0x139c48bc4ed0aa9)) (q (w 0x246e1ac83369233 0x5040c1805b0679 0x9bc4388676923b 0x24860a28186923f) (w 0xbaa491c43f08e9 0x1552492c1db03be 0x237c1c149278ace 0x24ae09f81809253)))))) (q (q (q (q (q (w 0x4fc009492d81f2 0x24c63698654925f 0x24d620289338cee 0x13ca0b6c8fd02d9) (w 0x232c2f549378d22 0x24da49dc4051273 0x240c23445cb8b96 0x222433649038c4e)) (q (w 0x18864298620926f 0x214e39f893b02e5 0x1e5449dc8f502e5 0xa9c3a1493d8e7e) (w 0x1d642cb85990eaa 0xd0c1a08738927f 0x1f2c1a087308687 0x1c7c1a787a49283))) (q (q (w 0x251627c84f29287 0xc1a4a3c86102e5 0x1d740094307922a 0x24964928012922b) (w 0x252627384ed0aa5 0x252e13788a102e5 0x1cc210ac1db0429 0x25363e587510246)) (q (w 0x253e27484ed0b21 0x14dc4a8c5cd0d4d 0x1e5424387a292a7 0x255e435858692ab) (w 0x25660f681f30631 0x12e24adc27d0709 0x226c299495d8852 0x257e11282129137)))) (q (q (q (w 0xcd24b0c4350755 0xdd24b1c2370522 0x3ec0094965858e 0xb1c19b49678202) (w 0x6bc3844969857e 0x25b6310827092d7 0x17c44b7c6c50b79 0x16124b8c1e5000a)) (q (w 0x125c2c2455f8abe 0x25d6318838292e7 0xe0a4bbc2f10e11 0x124bcc26d111a) (w 0x161a2dec5bf0b7a 0x1c222dfc2d9111e 0xbcc38b488f8602 0x76c109497b85e2))) (q (q (w 0x25f61ba838e8427 0x12e24bfc1450965 0x1744315498180c6 0x18ae17b85848ba3) (w 0x61a4b9c2f712e5 0x81427a498381c6 0x78427384dc930b 0x261e2e6862289bb)) (q (w 0x26261c288e5115d 0x161a4b9c55d12e5 0x225432a498b89f2 0x17362e68636912b) (w 0x1a9a4c6c55d0b65 0x14d41c285cd8b9a 0x157419f85b68d4f 0x264617b8708931f))))) (q (q (q (q (w 0x60a4c9c2f30e89 0x1c2a4cac05f00b6 0x226c136499785e2 0x51c21f84b89137) (w 0x266e22d85769333 0xe044cec8e505ad 0x3a40b682d6933f 0xb142db416d85ee)) (q (w 0x263628e898c9343 0x16ca4d1c1470965 0x1a4a4d2c5b9059e 0x115c2224987930e) (w 0x26a614580aa934f 0xcfc4d5c51d0b71 0x26be0a2833c935b 0x197a4d8c20505a9))) (q (q (w 0x1b14325465f8d8a 0x26ce0de81808c97 0x16da4dac3d30169 0x9f437749b786b2) (w 0x26ee13f89b98f3e 0x1f924dcc8451371 0xf1c1dd49bd85ee 0x270623d8475137f)) (q (w 0xdda4e1c43d0971 0x1aec34849c583da 0xd161a287248d23 0x271e017803308f5) (w 0xeaa32ac8810ca9 0x12741d5488188b6 0x272e23a89c98932 0xbb417b82e90f51)))) (q (q (q (w 0x273e0db84d4939b 0xc6a4e8c4a50755 0x137428d49d383da 0x275e4e4847893ab) (w 0x163c2ca82cb0af1 0x276e246858493b3 0x1a8a4eec2910679 0x261c16c49df91c2)) (q (w 0x8c4283498789e6 0x16524f0c58f0b26 0x23fc30a49e3845a 0xb9c11282148c2b) (w 0x3544f2c2eb11ff 0x4a4f3c0f90302 0x233c16b46fd8dfa 0xe54163839293d3))) (q (q (w 0x7bc0f9828f13d7 0x144b7863e93db 0xb041c8496f8742 0x25c24f7c863055a) (w 0x4a4f8c293052e 0x8ac18c41e783ce 0x27ce1c983910633 0x15524fac08d0305)) (q (w 0xa9c17549f789b2 0xe9c25484d293f3 0x13dc2c849fb8746 0x135442484d293fb) (w 0x2806153833c93ff 0xce2501c30d0721 0x236c0f24a0586aa 0xe5412d839091b7))))))) (q (q (q (q (q (q (w 0x13541e584d2940f 0x282e22d85b29413 0x163a506c2050e21 0x6ec0c14a0f8a0a) (w 0x10c1d54a11811a 0x107c267404383e2 0x285634086aa9427 0x12d250bc43d08e9)) (q (w 0x10e42594a1987ba 0x287624484ca9437 0x287e28284a10b1d 0x8c62c782310b25) (w 0x288623d83c708e9 0x288e3c680790dc1 0x14fc2e1c5c303c9 0x10f44194a25856e))) (q (q (w 0x23cc2334a278b36 0x94c46d4a2982de 0x16cc28785529457 0x354197814a945b) (w 0x28c6075816e945f 0x1352519c2a70ab5 0x5ca51ac1c50842 0xe0251bc2d711fa)) (q (w 0x153c2bb4a39869e 0x238c1c04a3b858a 0x134c0e0842691c7 0x28f61d383a509a2) (w 0xcf251fc145066d 0x29060a284b90a32 0x11a4521c90f099d 0x274625189d0948b)))) (q (q (q (w 0x291e16282cf0669 0x5c443ec87d099d 0x292e03d84151493 0x161a526c12302dd) (w 0x21d627c849710ea 0x293e36a818d0ded 0x2d405880210089 0x11642283848043)) (q (w 0x155250aca150cfd 0x106c2984a51854e 0x4c40c1441b89f6 0x165c21e87a094a7) (w 0x295e0cb86fe94ab 0x296626789330801 0xb5c474c8e90cdd 0x23f647e82d694b7))) (q (q (w 0x297634185ef1461 0x297e23388f302e5 0x14c2530c87d02dd 0x23d40b74a638826) (w 0x2802532c0f511eb 0x103c2674a678486 0x29ae145839494d3 0xe42536c5990f49)) (q (w 0x3ac37f4a6f86da 0x29ce52b873e94e3 0xe8253ac4970dfd 0x29c423446478c8e) (w 0x29e624686fe94ef 0x161a53dc3010f21 0x1e7c27c84ef110a 0x220c30f4a7d8f3a))))) (q (q (q (q (w 0x1a3e34784ee8c3f 0x220e07781af1489 0x19ba53fc4890dfd 0x6ec213466f8d02) (w 0x14c2540c4d309a2 0x1e7c27c887b10d6 0x18f43134a838f3a 0x11c401884748c4f)) (q (w 0x1e7c2098a82950b 0x2a1e28584ae9507 0x242624680ef1211 0x2a262988a150991) (w 0x2a2e54283bb08e1 0x62413980b10dbd 0xba204dc0730136 0x1652058c0330062))) (q (q (w 0x104c29a4a8d8622 0x2a4624f89e0951f 0x852549c49f09a1 0x2a5617282e7005e) (w 0x278254bc3f5095d 0x26c2024a9988ae 0x1a8c32b84cf0a6a 0x19ac36986bb0cee)) (q (w 0x29fc20984650cd2 0x2a1c214851d0762 0x5ba04dc79f0f3a 0xff404d4a9b81ea) (w 0x10e41d5879707f2 0x2a1c21e87950f36 0xeac1fc84d08137 0x1cfa54ec437093e)))) (q (q (q (w 0x1664518878f028a 0x1aec2f484b5023a 0x11f423286ff0cd6 0x1e9426a84d10312) (w 0x1e54214852507f2 0x274454c4a9f8a16 0xec454f4a998756 0x26c54e8a990f2a)) (q (w 0x2a663ce879b150e 0x13442548a550f49 0xfe429283a7150e 0x2a7618086fe94ab) (w 0xe8434286c50c7d 0x2a6452a809a8c7f 0x26c21c83aa8137 0x119204dca870f36))) (q (q (w 0x13e42774a5594f2 0x2a7e11582e89533 0xb9a550c30d05c9 0xa7c2aa4aa381a6) (w 0x19041d04aa58ad6 0x2a9e4a183808c83 0x29ca554c5670b65 0x12ba4b3c75d12ce)) (q (w 0x1e6c1d58a7387ba 0x2ab628a855a9557 0x155a557c2290a0d 0x29da558c56b053e) (w 0x243c2644a7788fa 0x19141d0490f88d2 0x156c162857a8c8b 0x271c1744ab38aa6)))))) (q (q (q (q (q (w 0xc040d08380956b 0x93e1278522956f 0x140a55cc8730b01 0x86e27784f50436) (w 0x196435485eb02e1 0x2aee03d84050cb3 0x12ba49ac935099d 0x2afe2a98abd8a26)) (q (w 0x2b0e5558ac18ad2 0x2b1607581971489 0x195443d4ac78dfe 0xec43cf8655908e) (w 0xf64545879512aa 0x1e7456187a3095e 0x2b26555845b0aba 0x123407588fb0b01))) (q (q (w 0x1bfc39f83b109f2 0x2a2c3ca8a810f3e 0x1e8c1d38ac90f2e 0x116c2ae879d1586) (w 0x1e7a47dcabf1556 0x16ca540c79d1532 0xd5c19b4aab8ada 0x21ea561c12f157f)) (q (w 0x19fc34086bf0b42 0x211a33fca890992 0xf741d546818762 0x60402c81849513) (w 0x1aa43368a549593 0x1e541d88a810d26 0x13643ce8429087a 0x62c0b7469391f6)))) (q (q (q (w 0x4ec39f871f01d6 0x29562cc878f028a 0x1aec2f484b5023a 0x1bfc1d884650cd6) (w 0x2784548847d0f2a 0x16cc3d286930f46 0x26c3cd854b0a26 0x1a4e3ce88fb0852)) (q (w 0x5c2548c8f908c9 0xeb42024acb80f6 0x2b3e1788384959b 0xccc2d98a6d0f1d) (w 0x16e43d24a6d8a9e 0x1e3c122859904ae 0x1b7c55d873f028a 0x134c20484210312))) (q (q (w 0x1e741d8875d09a2 0x1bfa3aec05f023a 0x1e8c2b387a514aa 0x1aec35b85e910f6) (w 0x1194334866b0da6 0x15542ae875d08fa 0x146c25a811d14da 0x1e541d583b107ba)) (q (w 0x26c3cd843d0872 0x1e7c3ce88fb0852 0xc3c2c946698d26 0xac60ef82b08cd7) (w 0x15e22bbc4ed0aed 0x77c157457989da 0x9160ee8244855f 0xab22bac4ed0ae9))))) (q (q (q (q (w 0x13b445842ad83be 0x15ee276857a8d27 0x14aa283c4e90a0d 0x77c431452b89d6) (w 0x1d761bc89b88da7 0x266a431c1db12bd 0x13b451d48b189da 0x1596272856492bf)) (q (w 0xf6a1dac3970769 0x75411e43db8732 0x14062708500847b 0xa6a281c4e10a05) (w 0x74c105429b83ae 0x10ce1cd84328417 0x83a218c39b0861 0x74c106420f83a6))) (q (q (w 0x136e0ec84da841b 0x24ba4cdc9911009 0x77c4f7492f8f0e 0x273618089cc9373) (w 0x220a272c4e51449 0x171400248838912 0x171e2e380048b8b 0x792002c5c10009)) (q (w 0x17cc0f245c18be2 0x17ce2fa81e48be3 0x7922fac5f703c9 0x187415e41e58bf2) (w 0xe8632183a0857b 0x1672229c66708a5 0x1b2c2ce45f78d92 0x1876366859c8bf3)))) (q (q (q (w 0x178a2cec6c30b39 0x1b4422945e38da2 0x177635d85dc88a7 0x175a15ec6bb0579) (w 0x18f42ed45d78d52 0x177e31e85de8bb7 0x1a122f2c63d0bc9 0x1b14324463d8d8a)) (q (w 0x17f636285fc8c87 0x1672302c6c50c09 0x1b1c303459d8d8a 0x1926363864c8c0f) (w 0x1a1a2f8c6c70be1 0x1ad4002464d8d6a 0x17ce35a85f2800b 0x1a22320c6b50c81))) (q (q (w 0x1a842fa46678d42 0xe8635083a08beb 0x198a328c6750ca1 0x19d42e246638cea) (w 0x191633a86448b8b 0x180a2eac62f0ba9 0x18bc30d46038c5e 0x171e31785c68c37)) (q (w 0x4a0edc1db0025 0x78400941eb83d6 0x7460e8801283c3 0x4a0eec1dd0025) (w 0x7a400941df83be 0x18be3b6801283d3 0x4a33ac73d0025 0x1e0c00946858ef6)))))))) (q (q (q (q (q (q (q (w 0x1a263bf80128d0f 0x4a350c71d0025 0x1b7400946a98f0e 0x2e00581f88027) (w 0x7e2007c00f03f1 0xe7426d40118022 0x115c4af41f989be 0x137e0eb84e489b7)) (q (w 0x13ba272c19b1495 0x120432246b5926e 0x2a4443d46bb8916 0x1b1616f86d28d87) (w 0x1b1e007800b03bd 0x432364c3410701 0x34c4f246cb8052 0x173429a46cd8012))) (q (q (w 0x171430c46d18706 0x155422b855a8dbb 0x1cf632c84068e3b 0xe0a1a6c34d0b91) (w 0x5723b6c8451286 0x1dee096818300a6 0x1dfe07f80f903c1 0x3823c1c3690725)) (q (w 0x5740b080c9059a 0x70426a42cd8302 0x219c2c347878842 0x24524f7c38512bf) (w 0x289600780110016 0x100a51dc5ef02e5 0x1ec20b86598cb2 0x27de14889f69497)))) (q (q (q (w 0x295615480f905cd 0x1cfa536c3590b71 0x6840ca871f0262 0x2b4611182e49523) (w 0x474569c4290965 0x3ac5144ad588ce 0x6360c68aba95af 0x2892553c63b154d)) (q (w 0x2b663cd8313062a 0x100256dc84f0701 0xe4a56ec531112a 0x2b7e1ab81610152) (w 0x16da54eca9d0709 0x38c23c4ae188ae 0x2b96077846695c7 0x1a6a573c51d0a61))) (q (q (w 0x64c52f469b8c8a 0x1612574c48d01d6 0x18ec35b8381131e 0x612575c67111ee) (w 0x33c48a4aed811e 0x12cc0308475150a 0x2bc621a8aef895e 0x1ae2579c79b0756)) (q (w 0x28c456b85e90a7a 0x19c45758aa68d73 0x474259842908ce 0x1bfc07583010d72) (w 0x6ec0e2873f0f22 0x1e6c1d58427147a 0x29e40c486690f42 0x134c2688af30f2a))))) (q (q (q (q (w 0x15042c24a798f46 0x1ec5744aa785ae 0x2bce0de86ff0e7e 0x51457ac59b0f1d) (w 0xd6457a4af78e7e 0x2bd62cb87a50b6e 0xc0454886b915ed 0x2bd43c84a91823a)) (q (w 0x2a4623e84b31522 0x1bfa57ac5970f49 0x115422d87951522 0x1e6c1d58a790932) (w 0x29e633487a10f46 0x236a548c28f071d 0xa3a46dc5210a3e 0x2bde1ca839104b6))) (q (q (w 0x16dc29382c71449 0x15c411885930b66 0x4742594af98f36 0x2be457a4afb9462) (w 0x1e6c1d58a790946 0x12d253cc6690f42 0x2bf61ec8af5823a 0x12ba57fc5710b65)) (q (w 0x2c0e2148b0187b2 0x2c161c285cd0a6d 0x1b32583c30d051d 0x211454e46cd81b2) (w 0x2c260c481c30f22 0x2c22585c2cf0aed 0xb423d4b098382 0x16cc58585b8961b)))) (q (q (q (w 0x28963cd8a249617 0x2c2a00dc01b0769 0x6bc1c04b0f9416 0x2c4e1b683929623) (w 0x100258ac6630d15 0x155200dc4030036 0xf9c2004b178ade 0x642e34b1987d6)) (q (w 0x2c6e20284010096 0x119423480c10861 0x10c458d8664963b 0x2c7e23284690182) (w 0x198447d83bd0741 0x1e642328b1d0852 0x1bfa1d0c7a10f26 0x19cc26246618346))) (q (q (w 0x12c1ed4b1d8c82 0x12aa590c4050802 0x11ec22d8b23878e 0x93a592c0fd0aae) (w 0x13e4298853707de 0x2bbe21e8aee849f 0x2c9e1c088c90995 0x1c7a594c2570489)) (q (w 0x4e44e146618cc2 0x5c404085c69657 0x3c41d785ef0c8e 0x133c5308a590d06) (w 0x12f42608191002a 0x51c38f873f122a 0xf8408e813b028a 0x1e6425784b307b2)))))) (q (q (q (q (q (w 0x602596c75b0f26 0xf8425a4b2f828a 0x21ea599c1491663 0x21942328b358a7a) (w 0x2cde33b867b11ee 0x19b429d88891501 0x2cb421484650d86 0x1e7c2098b370992)) (q (w 0x1e543d1879d0762 0x1e842cd878f12aa 0x2c6e58d8652965b 0xce259bc53d08cd) (w 0x157432a4b3986b2 0x19561ec879f145a 0x19542574a2d8f3a 0x1e3c2cc87a50f3a))) (q (q (w 0x15ea32ac79d0762 0x291c47d8a2d074a 0xa9c51985570a32 0x29943c645198f46) (w 0x1c7c39f81910a32 0x12bc08e813b028a 0x19543ce83b10966 0x1e8c3ca8955165a)) (q (w 0x1194226887a8a33 0x24c447b8865163e 0x104c26486770cf6 0x4ec19b46558762) (w 0x2cee167857a945b 0x2c6434586511641 0x2a04209865503f2 0x14e43ad87930f3e)))) (q (q (q (w 0x119433688891196 0x1e8c3ce83b10852 0x1e544aa8519165a 0xeb4071847a8a33) (w 0x64452c8a610cab 0x5141ec871f0e7e 0x12cc257811d0276 0xd8c33084ce92ab)) (q (w 0x157435585b7118e 0x2c2c28e8a830a62 0x1e7c3ce84f90826 0x104c4aa84350f46) (w 0x1e942cd878f0f3e 0x198628c87a10b2e 0xce4355c2c1055d 0x1982541c33d12ab))) (q (q (w 0x1cfa330c7a314ea 0x2454209810114c2 0x38c06789670f3e 0x11f447d83c708f6) (w 0x104c3cf4967823a 0x12bc030896694eb 0x198421e8aef0966 0x23440b745198a32)) (q (w 0x90c09b83388cc3 0x12d406b844491a3 0xe9c1ee8a7312cf 0x2cf606a82e6965b) (w 0x1e4259fc3b108c9 0x250c55b476d8eda 0x6943b649438e3e 0x1db636f871f0f22))))) (q (q (q (q (w 0x2c243c889430dfd 0x2ade50486689287 0x1e5c3d285970f42 0x63439f4b098a32) (w 0xce20c6c11d028a 0x14c25a0c3550482 0x21ea5a1c40d0a3e 0x2d0c35d83a10ac2)) (q (w 0x13e454081f90d16 0x21944a8879d0762 0x18d431b88f7109a 0x1e4c3cc89430c62) (w 0x1e942cb87950f46 0x2c243cf85190f2e 0x2d161d8879c8d77 0x3ac03d841710a6))) (q (q (w 0x71439f86ff0dbe 0x2c240c486bb037a 0x14643cb87950f3e 0x1e942cb87a08d77) (w 0x13641d68a80968f 0x1e6c21e8ab308e2 0x2134540c3a50f46 0x2c243cf89430c62)) (q (w 0x1e8c5a38669093a 0x250e28c87970d76 0x5cc2f486911501 0x1ec21e847501c6) (w 0x6f40e2873f0dbe 0x19a424e8b090312 0x1e5c35d8943168e 0xe9c58546bb8a32)))) (q (q (q (w 0x282426a8a7907f2 0x250e28c87970d76 0x1aec540c5251615 0x14643cb8a79074e) (w 0x1ab431d8a9c9613 0x1e8c3c888450a6a 0x14445234a9d8312 0x10a42db84af0aee)) (q (w 0x1e3c54e8af306b2 0x102421186df0b36 0x1e8c3d084d10f3e 0x1aec585851d1286) (w 0x2c241d285190f2e 0x3ac56a86b8968f 0x1b7c20b8a9c8d73 0x2bac35c873f0376))) (q (q (w 0x14740c487910602 0x1bfc1d286bb1616 0x11f428c87971612 0x1e843d18943168e) (w 0x291c28884ae8d73 0x16dc57985770852 0x1ae40e283590dbe 0x2c2c3cf859b0f1e)) (q (w 0x1e8428c87970d76 0x2c241d289430f46 0xb2c54846b98f2a 0x149c2db857703de) (w 0x2a742cd878f06b2 0x250c3d08b0b0a3a 0x108c3cf8409074a 0x1aec35c849d09a2))))))) (q (q (q (q (q (q (w 0x1ae628c87971612 0x250e28c8797156e 0x82a548c2a705c9 0x180c14280ef01da) (w 0x1a341c2846909e6 0x7e431d88f7109a 0x161c53e86c10d6e 0x1e7427c81a10602)) (q (w 0x1e4437f848d0f3e 0x263c1c040ed8e3e 0x6dc0de80ec8417 0x1ec538885281db) (w 0x1e741d880ed0e7e 0x250c0c485390f46 0x19a421186df0812 0x134428c87970d72))) (q (q (w 0x1e52076c5190f2e 0x3b635c80ed15de 0x25442c2898d0a69 0xe1431a863710ca) (w 0x1e4442284170602 0x6240dd81bd0dbe 0x161c0e28a7a8c07 0x23dc03d86b70dbe)) (q (w 0x13e41d88a77127a 0x180c39f80eb0312 0x1aec4a1879f08fa 0x1bfc24e87950f46) (w 0x1e5c35c866901da 0x133a076c79d0a32 0x40423c451994fe 0xf844b08915076e)))) (q (q (q (w 0x1ae632586168c07 0xedc23c46bb9642 0x286421f860290a7 0x180e3cd84b3096a) (w 0xe3a49ec69b0a01 0xafc1584943861e 0x214a4c7c2eb05d2 0xabc1d581030942)) (q (w 0x3642b88915088a 0xce419e85b30582 0x12d43cd85170a16 0x51450c8b330966) (w 0x1cc566491581da 0x1e3a538c18708f2 0x165c2cd87a5122a 0x11aa48ac7a10e7e))) (q (q (w 0xeaa53bc42f01e2 0x91224dc4a10936 0x11fc2644a7b80be 0x194c1ed4a7d8976) (w 0x2ade2bc8592953b 0x28924b3c967095d 0x44c0b94acd858e 0x4d42594ad5813e)) (q (w 0x2c261b685b895e7 0x2d1e2b9830b0b21 0x16e2300c5c50c01 0x16da5a4c52706c2) (w 0x14625a5c57306ba 0x104c34088cb0cfa 0x1bfc441878c8a33 0x220e56c83110f22))))) (q (q (q (q (w 0x14645a6c3d912cd 0x1e743cf879515f2 0x1e5c52b80ed0f2e 0xcc428d45198f4a) (w 0xf7450c85250b72 0xce406a82ae94af 0x14342d88af9866a 0x1ec05586de969f)) (q (w 0x22f41c04b5180e6 0x1c40e58b51033a 0x2d3c2dc833f06c6 0x1e4437f878d01d2) (w 0x2b64188822b045e 0xeac282859505da 0x2bc41188b3314ae 0x2d245a58a250a32))) (q (q (w 0x137407681670f36 0x165c3d2859b0f1e 0x289228cc7970f42 0x146448a48839106) (w 0x1e7c2098ac68a33 0x11f43ca879d0762 0x2b1e26e8a56917b 0x3b43cd88bd0936)) (q (w 0x166c3d2878f0a32 0x1e843cb89150b2e 0x10041d28b4c8a33 0x1e5459683b114f2) (w 0x24562e38652917b 0x1802301c1770c05 0x7c106829900ee 0xb5c45e84010806)))) (q (q (q (w 0x18c4470893105b2 0x1e3437f838501de 0x2b641888791108a 0x6243ad879305da) (w 0x85c204879f09a6 0x1e3c5a58b49144a 0x108c36f87950b36 0x259c1ec80ed09a2)) (q (w 0x1e945968a79074a 0x165428c87a10b2e 0x13445968a79079a 0x251a00fc51901da) (w 0x1e44422807780f6 0x180c1768ad90e7e 0x22cc2ca86df01c6 0x2b1c53c83cd0846))) (q (q (w 0x13440c4879f003e 0x1e943c78b4909a6 0x3b43d085970b36 0x127c596401f8a32) (w 0x146400f89d1041b 0xbaa00fc0ed0f36 0xdc42dc4519854a 0x7bc2bc46018a4e)) (q (w 0x1143c846038a0e 0x1e6e221855a808b 0x16da45ec09b1551 0x3a40b74a2584c6) (w 0x10f454b849a94f3 0x2bc61538336952f 0x3b421e84a111f5 0x25fc39f48fb803e)))))) (q (q (q (q (q (w 0x2d3623e86ff158a 0x169c590841b0d71 0x1a042648a7d07ce 0x23c446589510cf6) (w 0x2d3421484650cda 0x1e6420985990f1e 0xec423e87970f26 0x1e7c47d87950f3a)) (q (w 0x128445e46b98f4a 0x23ee00f86b901da 0x16dc29382c71105 0x16443ce83b11552) (w 0x1e5445e83d114ea 0x3b42b3879711f6 0x2aa235cc01f0d72 0x51419c4883952e))) (q (q (w 0x18fe31f81f8917b 0xe7c216891507b5 0x2c7c232804b0032 0x24c447b8847080a) (w 0x104c264890f0cee 0x1d6c3c98a7f11f7 0x2bbc3ca8b450a72 0x1e7c00f87970d72)) (q (w 0x1aec20d879c8eb7 0x1e4c3cc88cb12a2 0x29fc1d0441b8826 0x169c29c841b0cda) (w 0x1e545a284bf0976 0x1ae43d2875b15de 0xe863cf801f0f2e 0x2aa42db82631599)))) (q (q (q (w 0xe842b382310b26 0xe86076801f0d72 0xe3a20dc95115cd 0xa9c54a46b986aa) (w 0x1e5e1e684d08eb7 0xe8400f8669094a 0x1294577479981da 0xa5415e479d8cd2)) (q (w 0x19a425284d0852b 0xaf600f80ed0742 0x1cfc487c1450969 0xaf421186df00f6) (w 0x24c4200840507b2 0x1e3c3ce8795168a 0x3b41d086690b32 0x2b6215ec01f0f4a))) (q (q (w 0x1c7c3b6818d1682 0x70c022418d8dbe 0x108c0c684d30312 0x2d1415e863109a2) (w 0x1654176879d0f2a 0x7c33484a50f32 0x1e942cc878f01da 0x102426840458742)) (q (w 0x19a42528045031b 0x1e7c07683a1003e 0x7e431e85c0808b 0x159c3cb858e857b) (w 0x3b400f8669094a 0x141a00fc0450742 0x15c44f04045845a 0x149c2da40ed874a))))) (q (q (q (q (w 0x18f62448ae48743 0x14d236fcaff0755 0x2a041d5471f942a 0x1e3e43984ca8edb) (w 0xa0e14182850b91 0xb5a142c3590669 0x3d40b945418a82 0x1e660df83908f2f)) (q (w 0x154a3cec30f0721 0x524533479f887a 0x110407e847490e7 0x15a62b48552922b) (w 0xcf253ac1b50725 0x28542674a7f8556 0x133a54bc5311503 0x10ec2594acd890e))) (q (q (w 0x2b962218af295b3 0x14da55ccab9099d 0x2bbe20f8a13142a 0x602579c4f90a6d) (w 0x15cc2c94aff81f2 0x2d360748a36968b 0x11125a8c56f0b6d 0x116c2bc4b5381b2)) (q (w 0x284a5abc59116ab 0x1ba38fc41f0e3e 0x34c0ed43f787ee 0x4040c34b59805e) (w 0x2d760d986e096b7 0x2d7e2cc81450f4d 0x1c025b0c1ab0e01 0x1eea5b1c7bb091a)))) (q (q (q (w 0x24c42024b658602 0x2da602f81dc96cf 0x1c025b5c1a30e01 0x90c19e4b6d8342) (w 0x2dc62cc87a696df 0x2c9e24b8301164d 0x171a5b9c88d04d9 0x792092c125024e)) (q (w 0x12e2093c27504f2 0xb0419e4b75828a 0x3c3b04b778672 0xce25bcc7b30022) (w 0x2c5bc4b7b8276 0x116c22a855296f3 0x2dfe1b185b896fb 0x1c025c0c3630671))) (q (q (w 0xb042db4b8381d6 0x12d406b84ae970b 0x24ee075893a970f 0x4bc5c4c1b70305) (w 0x2e3615183349717 0x100a5c7c45b0951 0x1ecc5bc49339266 0x1e0e144878296f3)) (q (w 0x2de25c8c3650721 0x27ba5c9c36906ca 0x13ca4f7c27f09f2 0x21ea442c587110a) (w 0x13e433f4b9590ca 0x2e5e006810c8cff 0x5740af826100dd 0xa6c2cc85649733))))))))) (q (q (q (q (q (q (q (q (w 0x1ac615b86190d62 0x103420083e90a61 0x213435186950cb6 0x1f1415388109737) (w 0x27825cec5990b2e 0xaba301c9d90c06 0x2d6423c49d9858a 0xa40ef4b9f88e2)) (q (w 0x18541374ba181a2 0xb86170833c8c2b 0x1dd2473c8e70709 0x3440ef4ba38202) (w 0x154c16282ac974b 0x3ec4954ba78ab6 0x2ea621f89c09257 0x156a5d5c43d0ab5))) (q (q (w 0x2eb621e8553058a 0x156a5d7c24b12e1 0x2ec621e8bad055a 0x1eba473c2f111cd) (w 0xd4c1574997932e 0x6025d9c339067a 0x3ec37e4bb581f6 0x50c0c14bb78e12)) (q (w 0x89415882e69773 0x2eee4c7821503de 0x27725dec2810dc5 0x277613582db046e) (w 0x2b3a5dfc94f1049 0x22341354acf84fe 0xf441e48478911b 0x18c447082d49783)))) (q (q (q (w 0x2f16256847a9787 0x8c41638389062d 0xb44df4bc78b26 0x14aa4dfc47b08ea) (w 0xac4c74bc984c6 0x102404f4bcb9776 0x4fc0698186979b 0x2f4609884b4979f)) (q (w 0x2f4e07f80f91185 0x14d25cbc007172d 0x2f5e28e8bd58812 0xba417280ff1749) (w 0x2f6e102880c97b3 0x25f2570cae10965 0x8540f781ed0446 0x25f617382e501fe))) (q (q (w 0x60a5eec073030d 0x19c4b84bdf825a 0x14942d9406580ca 0x16dc19784b480cf) (w 0x164436985b30a16 0x36403383ab07a2 0x2df42b385550aa6 0x16d41ac831692e3)) (q (w 0x7c42758bbf055a 0x3642be897103ee 0x25c62b385550aa6 0x1b1c29383610b69) (w 0x163c36982bf09d2 0x3644b885930462 0x25c62b385550aa6 0x226a55dc4171575))))) (q (q (q (q (w 0x22c36c489b84fe 0xec42024be180fa 0x2f96209853697c7 0x127c08583b90069) (w 0x2f9e20b85368773 0x2df41d583331431 0x141c0f782ad09d2 0x15542a980d907a2)) (q (w 0x2a5e2098a9697d3 0x133a5edcbdb0f5d 0x2fae20989339266 0xf445f6ca190755) (w 0x22fa5f7c4e916fa 0x1fe41a7827f01ea 0x1ebc40a872b0fb2 0x28a25f8c80f0e96))) (q (q (w 0x1edc3a9880101ea 0x2bc0398bf1152e 0xec449d41cd839a 0x20ac389880117e7) (w 0x3d42334bf58ea6 0x1f5c567870897ef 0x179c478863117ee 0x239a5fbc1710bd2)) (q (w 0x1be4077827f040a 0x2fdc3a487450ea2 0x1ed45f9870097ef 0x2fd45fb87ad0e82) (w 0x7341dcc3b900e6 0x77c28e83fd0136 0x2ccc0a2813b0a36 0x10a44b883dd087a)))) (q (q (q (w 0x3640f782ad08fa 0x26e08e85550aa6 0x26c0e6c4d5094d 0x7bc156832f071e) (w 0x2fbc2c6855501b2 0x2abc119822d17d2 0x154c5be83ab0a0e 0x10f427b83d109d2)) (q (w 0x66c372409b8aa6 0x732119c7d90e8a 0xf4404d8189087a 0xb6a04dc55316fa) (w 0x8141d880ef1206 0x1ecc40c870f0ffa 0xc5411783b8839b 0x77c28d85290016))) (q (q (w 0x47419981450312 0xf7450c84d51666 0x218c33481cd13a2 0x11f42148291094a) (w 0x26c2c886d3057e 0x154c21e855501b2 0xddc03e8b5c8773 0xc5c0f6801f05ae)) (q (w 0x38c08581830712 0x232c2038073006a 0x1194338866d0c4e 0x42e176847d0762) (w 0x22c0c481830e91 0x231c20184cf00e6 0xb5431186251196 0x20043fc82050826)))))) (q (q (q (q (q (w 0x11f408587ad0f2a 0x296c31e410b85da 0x20343da871101de 0x23a431e458d8ffe) (w 0xce4085858c9207 0xf840ef851710c6 0x10a414883d9095a 0xafc06c86d305da)) (q (w 0x218e4d8801e8217 0x23ec53e84bf0d75 0x1edc3d787bd0826 0x218c3af87ab0f62) (w 0x23dc31388cb0cee 0xec423286710cda 0x5143a449b188fa 0x231c2678197096a))) (q (q (w 0x1fe443184130c4a 0x26c438487ad1002 0xf1c1e9810b0b1a 0x10f41dc84a7077a) (w 0x10a414889710a72 0x1b4c1768b7d08fa 0x154c06c809b0b22 0xc54363409b8aaa)) (q (w 0x1cca085c2bf1682 0xee63e687530246 0x129a431c4c30995 0x7cc12249b18796) (w 0x146c02f8333055a 0x274442483f9096a 0x10f44d88669039a 0x15542a980d90522)))) (q (q (q (w 0x26c1e58b7d08fa 0x73607489468137 0x62405a88a50465 0x1edc3cb88008467) (w 0x18dc2f389510a66 0x28da334c3850c62 0x12b419c48a581ea 0x90413282610a36)) (q (w 0x296e20984029363 0x29f641583b1080d 0xafc256810b062d 0x42e06c86d309d2) (w 0x2d763db88a50ea5 0x1d643a28a390e35 0x1ab431d85ef02e2 0x1c6a5f4cb5d14c6))) (q (q (w 0x2fbe11987450352 0x1f5c3a4827f0cd1 0x19a65f78be91002 0x19a43a5823317e1) (w 0x1fe4452874a8467 0x2d7440046698f5e 0x10141d88748914b 0x1a8c2f7893102e2)) (q (w 0x22942098a630d5a 0xe4c2c681890cd2 0x8ce00f82ed0466 0x8cc03980af17c1) (w 0x51409d84d1003e 0x98c12f8339023a 0x26c4085851b0a3a 0x27841ea83cd0f3e))))) (q (q (q (q (w 0x13dc27486c70482 0x8c42c786d3057e 0xa444b8809b0b26 0x15542a980d90852) (w 0x42e5e483388137 0x1a04119c5cb0cad 0x22c3a243d58762 0x11942a184ee8b1b)) (q (w 0x150e1d888f7109a 0x2084007800b0d0d 0x3c00587648b97 0x19d2334c0110f92) (w 0x443a7800b001e 0x443b448a58e9e 0x1f763ee800b001e 0x1a4e2aa871d0d25))) (q (q (w 0x1da23c7c78f0b09 0x1f5a4d8c13d0282 0xcd24f0c7df0762 0x21342784b5d858e) (w 0x2fbe1b08af897d3 0xbaa512ca250b65 0xafc5ae4bf181aa 0x2fd62dc857496bb)) (q (w 0x21d25fbc1a30e45 0x4ac5da4bf9883e 0x13541fd816497f7 0x2ffe22089c097fb) (w 0x24925dac13d1769 0xc540054c018206 0x23c4924c038626 0x61a602c103011a)))) (q (q (q (w 0xabc19b4c07805a 0x2e9404881869813 0x301e0808c069817 0xce2604c9691811) (w 0x30360a0818300b6 0x2e860c18ba1066d 0x1ed2607c5670b69 0xfec0384c118762)) (q (w 0x146a609c0ab0166 0x2e8260aca190a56 0x67c3704ba1981a 0x305e1a98390981b) (w 0x1c7a60cc3150729 0x41a60dc497035a 0xdfa60ec475150a 0x108c1d54c1f9786))) (q (q (w 0x9043a14c218842 0xf445574c238b32 0x1652612c5910b26 0x15e422d83a5155e) (w 0x4e425a4c27984a 0x125c37c4c2987c2 0x30b620984cc9857 0x9fc617c4f90a65)) (q (w 0x119448384009863 0x30ce1b18b7a920f 0x1d5261ac359071d 0xbc437c4c378b36) (w 0x52a61dc7411873 0xd742da4c3d80c2 0x6bc37c4c3f8ae6 0x310e09d84b29883))))))) (q (q (q (q (q (q (w 0x1be2622c36f0b6d 0x9ba623c71b0346 0x16643ac4c49919a 0x1ae2626c7431897) (w 0xc3c1724c4f861e 0x1f44246870298a3 0x3156187859498a7 0x227262bc1db17b1)) (q (w 0x1224409489d890e 0x1fe262cc89d0e2e 0xc341ca48919122 0x3e45f88afe98b7) (w 0x317606c82b097e3 0x2f9a62fc2c50a9e 0xe9c2134c6192a2 0x22444024c63874a))) (q (q (w 0xf7c2584c6598b2 0x11c41e48a8a87bf 0x1c5424488108963 0xb9406882b098cf) (w 0xd944524c6985d2 0xc4c4524c6b86d2 0x3bc37c4c6d862a 0x50409e892498df)) (q (w 0x29e2638c103115a 0xa8419b4a798316 0x31d649b84f498e7 0x13841cb83af1279) (w 0x31de20987b6927b 0x31e6144828b16f1 0x135a63dc1930e01 0x30841474c7d9392)))) (q (q (q (w 0x2e0e5c187ac98ff 0x1d02640c413099d 0x15c1fb4c7b98f6 0xfde2748aae80af) (w 0x2242557c10317a5 0x443634891913a 0x1ac629f86b08d8f 0x3b244ec9491565)) (q (w 0x122456240ed8752 0x2ace4a78c248753 0x236a49ec3b11279 0x1c04a48db89c6) (w 0x6fc56f40938126 0x2b160d78b26812b 0xec420a807d0809 0x20540c8873895bf))) (q (q (w 0x19a63e48668964f 0x2f4e38e857b0aa9 0x52a586c0291619 0x1c0a0a5c0070012) (w 0x4ac0af4c2581d2 0x260a06fc36501be 0xd9c1c7498380e6 0xc241c74c838612)) (q (w 0x19ae4e8866a990b 0x201a643c3b109e5 0x2410a4c898b32 0xec44184c8b8562) (w 0x323e01482e8991b 0x1c92648c12b15fd 0x106c35e4c938346 0x1d2c0e286d88837))))) (q (q (q (q (w 0x325e2098417192b 0x326641884f91079 0x2cf607c8b3d15fd 0xe9c64dc42709a1) (w 0x6d45374c9d874a 0x2e460da8b90993f 0x164262bc0ff18ad 0x105c3754ca1859e)) (q (w 0x32960d686f89947 0x1d5a653cc6b0721 0x32a627b84f90b22 0x32ae41684f91071) (w 0x2c00780110d51 0x115c23a4cad904a 0x41e0678106995f 0xcda658c3fd00e1))) (q (q (w 0xa9c3494cb3819e 0x32de24686f8996b 0x236a60ac3e11829 0x88c548441d883a) (w 0x440f04cb98eb6 0x32ee273800b001e 0x76a65ec29d0d8d 0x115c2bc4cbf8022)) (q (w 0x330e20b86f09983 0x1eb22fac5f50c59 0x13e42c1462d96c6 0x331e21e8a84998b) (w 0x47e090811f0b8d 0x32f2664c13b0969 0x332e19e833906be 0x3336144828b1979)))) (q (q (q (w 0xb9a667c2a70669 0x33461538a91005e 0xbc1088cbd05cd 0x334e24f8108805f) (w 0x16da66acbf50b69 0xcfc19a4cd789b6 0xac6474cd98522 0xf341e58594991f)) (q (w 0xa9c14e857899b7 0x337e14086d899bb 0x2ab2670c0fd05cd 0x165c3aa4aad96b2) (w 0x1d641218aad16b3 0x2294186835905ce 0x13c2556c35506a6 0x52433a4ce389f2))) (q (q (w 0xb9c556833d019e 0xd4c4528211061a 0x2a445ac4aad86aa 0xc341ac8759155a) (w 0x2ab61aa8353114a 0x2ab65568359127d 0xba25abcb5718a9 0xd5c6234ce5820a)) (q (w 0x2c7e1d88b1e99cf 0xeb41d8883f0e91 0x33a62ca84f709e6 0x136446d84fb09e1) (w 0xcbc0a98bab01b6 0x10f437c84b3023a 0x1cec3a38b1f0e92 0x36e23e8755067e)))))) (q (q (q (q (q (w 0x1406e82ef0529 0x8f430486f90be6 0x9bc13580490112 0xc743a6873b0e8e) (w 0x54c0628432852b 0x1a2c06e866308a6 0x13cc0fc83b10df2 0x36c14a852d09e2)) (q (w 0x104c10b85a10a42 0x1794482867b0cf2 0x11f447b89310d06 0xd4c452831519d2) (w 0x30b433b884d06aa 0x165c3aa873f040a 0x1c6c261875319ce 0x1d6419f874b06ae))) (q (q (w 0x316556874106b2 0x2a5c2d7855d1951 0xc54674847d018a 0x1d541aa8353114a) (w 0x213439f82050b2e 0x30b433c86cf0cee 0x339c19f8aad0e82 0xd643ac84c30ea6)) (q (w 0x3163a583570e36 0x13c4249848f0c7d 0x1d5c27c867f1686 0x19f44268951018a) (w 0x8142098c2d0cee 0x1d1c67385970e7e 0x1d643a584c30e9a 0x1d4c1ab871b06b2)))) (q (q (q (w 0x3163a88aad0e82 0x36e2c88b550b29 0xbdc24680ef0b7d 0xc2c1888cba81bb) (w 0xa561ae833682a7 0x10ce2308101176d 0x114e07c80ff0df9 0x1bf2296c8df06fd)) (q (w 0x2c387800f0022 0x2c0ee45af8e1e 0x32ec5e945bf8022 0x9ba2f2c30f061a) (w 0x166c334463f90aa 0x1b3e2b385908cf3 0x16d2281c69b0a05 0x166c416469b86b2))) (q (q (w 0x166c3dc473f8f96 0x3a438448558f4e 0x8144c348db81ea 0x440058774930f) (w 0x67c3854aad801e 0x1b525a1c6eb0e56 0x1f0a0d3c1a70346 0x2d56381874301d6)) (q (w 0x1c425c1c8db1705 0x1baa5dbc20501d2 0x2ab2673c193032e 0x2c3424aad9016) (w 0x33a640c800f0022 0x1c42675c3670721 0x442e54ced85ee 0x33be102894a8b97))))) (q (q (q (q (w 0x33c613688cd0805 0x33ce3dd8205105d 0x20fa67ac43d0965 0x21fa67bc3c50796) (w 0x101a67ccc2d0116 0x33f61d88cfb8116 0x29e267fc0f505b1 0x6e41c94d018246)) (q (w 0x160c29d84f09a07 0x13c42ae89f68a77 0x233c3488583115e 0x90466749f790ca) (w 0x341e01481809a0b 0x1c2a684c27f0705 0x6541c04d0b832a 0xa5c16d4d0d85e2))) (q (q (w 0x3446045894a9a1f 0x2052689cd0b0fb1 0x165c4084d158b32 0x186c3594d17902a) (w 0x1ace2db88068c37 0x13a627684e90b1d 0x34664dd88450fc1 0x1d42146c22b0519)) (q (w 0x29ea68dc711032a 0x2b3a53dc51b14ae 0xe4a4cec2f1133a 0x7cc4e94d1d8512) (w 0x347e03c817093a7 0x1d22690c1bd0305 0x158c15e4d2380f2 0x349631d8b10857b)))) (q (q (q (w 0xd32693c3011621 0x2e840c043498692 0x161a5d0c12f069b 0x12411e4d2998ca) (w 0x12fc25d86469a57 0x9ac695826e8977 0x124e2498a689a57 0x1d22534c88f0709)) (q (w 0x4cc4614d2d9706 0x4bc0db834c9a5f 0x160c2d685329a63 0x34ce0ca87088b5b) (w 0x148a69ac96b0ff1 0x4b44fa452387de 0x4bc0da834c93eb 0x110c2ab4d3786ae))) (q (q (w 0x34ee09187289a73 0x1c2269ec28717cd 0x35063748d3f8356 0x17b26a1c1a10e11) (w 0x70c45d4d4586d2 0x1ff408e81230e52 0x35161b28d449a8f 0x164a6a4c1930e11)) (q (w 0x2e426a5c56b0626 0x2e0c16b4d4d8626 0x1ca40c587089a9f 0x1ba40d687089aa3) (w 0x25444d585349aa7 0x13e43ff4d558c6e 0x160c4c685329aaf 0xc7c4f44d5989f2)))))))) (q (q (q (q (q (q (q (w 0x34324f4c16f0bd2 0x200a6adc5e70c62 0x11740b24d5d8b36 0x35862b385b69abf) (w 0x21d26b1c2cb0b6d 0x10245734d658826 0x11f42ae84d10b66 0x359e1b585ec95cf)) (q (w 0x166c4018527181d 0x14ac4ea4d698bda 0x35b630882709ad7 0x8ec10181fd13e1) (w 0x264416c42038472 0xe4211cc18501c6 0x25644b24d6f8626 0x322664487c292cb))) (q (q (w 0x9ac6b8c27f1001 0x35ce102863110e2 0x22ba6bacd7106fd 0x18c46b988e1064a) (w 0x1f5c402890b1aea 0x1b3a485c7ad040a 0x13c46ba84f705da 0x183c43886910c62)) (q (w 0x8141928d7104d6 0x200c4b884d90f5a 0x32243eb890b0b36 0x307a485c7c30f2a) (w 0x8144858d7112ee 0x1ffc3eb87950f5a 0x30c44ef88ae9217 0x147440087ff040a)))) (q (q (q (w 0x1eb4402831f0b72 0x242c19f8c890f2a 0x200a18fc7d70f86 0xc7c2cd86b30ace) (w 0x167c3e1890b067e 0x13e4400431f9912 0x22be1b38d668d67 0x8e2485c2771001)) (q (w 0x1d43a486e90372 0x200203ac07300fe 0x242c03a89f104f6 0x1fa4138826b0032) (w 0x814402876f0ff6 0x199c357856480eb 0x160c2c381f9091e 0x2194348823989e2))) (q (q (w 0x81403a82d88d5f 0x222435b823880eb 0x183c03a862311c2 0x814402859f0d5e) (w 0x1acc19289910526 0x32243fc831f0b36 0x1eb440287c30f2a 0x1abe68186e88473)) (q (w 0xb5447086b71a51 0x1acc3ca87ad040a 0x9ba11cc239100a 0x266c11c490b84e6) (w 0x171211cc7ff0f5a 0x35a24c8c08500fe 0x266e1898315115e 0x213428e86a314c5))))) (q (q (q (q (w 0x1b3c27b84f11552 0x13643ff82051336 0x20042cd880312e2 0x1e543d687c30472) (w 0x8e618f87f91912 0x1ffa4efc56d0b6d 0x1e543d689f1840a 0x34a62848aa8983f)) (q (w 0x34046b3c8a104d9 0x1c2439480790502 0x34060e281c30dd2 0x1ffa6abcd570b0d) (w 0x1b04482862700ea 0x3404269847d1aae 0x20043ca87ad064a 0x1f0c11c831f100a))) (q (q (w 0x1c2403c816c80eb 0x5b60c481c50dd2 0x353a680cd571001 0x11f468086c10c4e) (w 0x1eb403a816d09a6 0xc7c6a388050f2a 0x2aaa03ac7c30472 0x10243598d010836)) (q (w 0x13543ff847d0952 0x1d240de84d31412 0x1eb440282f700ea 0x1c242cd88031002) (w 0x1f0c6448239063e 0x17ec29289d080eb 0x1d44cd816d9552 0x8e42cd8803063e)))) (q (q (q (w 0x1d63e187fd1912 0x8e618583110bd9 0x309a18fc29f1529 0x11220dcab3058a) (w 0x1162fd86cf07a2 0x15cc28383d10b25 0xa7c58b46b3968e 0x2c5e28e8aa89337)) (q (w 0x200c36784f70a66 0xe0c31b859b12a2 0x34066b08d5c968f 0x22c2858bd10e91) (w 0xc84394826d0b72 0x18ec1c1833f0682 0x22a429b88710d5a 0x9fc3ff880509f2))) (q (q (w 0x351e40084130f2a 0x166c2938aa91005 0x1d43e18b470472 0x2d1c19f8d00968f) (w 0x1e54400827f1a8e 0x32243eb87f90f86 0x25ae3eb87f912d6 0x2d1e16082c705c9)) (q (w 0x29a23cdc2a90f35 0x27442fd4a699ae2 0x134a11cc5250472 0x13542108d0193a2) (w 0x25444478d589a8f 0x1ffc31a863710ca 0x20043ca880514d2 0x1e52447c7d71912)))))) (q (q (q (q (q (w 0x223e3eb888f1ae2 0x15c4534c50b12cd 0x2aa451282389a9f 0x1ff42cd88030ace) (w 0x322444780750f86 0x34cc3a4423992d6 0x1ff46a38d40911f 0x34fc3eb4d418312)) (q (w 0x351e2cb88029a7f 0x32445578aed1185 0x117437487290ef6 0x1c2425481ab0342) (w 0x1d450484d31a82 0x34cc3a4818912d6 0x17b211cc2390fae 0xc241868d451a3a))) (q (q (w 0x35124b5c0750472 0x25ac1c883950516 0x22bc68e496b8472 0x8e4184830d0bda) (w 0xa2c4574d3380ea 0x8e46998391072a 0x1b7636e829a915f 0xdda43fc87f099d)) (q (w 0x34ce19b833d04ae 0x4a600285e10251 0x5cc2f0c8a104e1 0x75c06186dc9143) (w 0x3d447e8a9a8187 0xd462fa83508dbb 0x4a22fac3b11309 0x26a6a0c081010e)))) (q (q (q (w 0x29122a8c54f0aa2 0x355e1d78485081e 0x356620a84130ddd 0x35a635c82551409) (w 0x267a30fc61f05ad 0x26726b8c2f101de 0x22c3a04d7381de 0x25ec5b287009aeb)) (q (w 0x25ec4de870496cb 0x11845c18c6e92f7 0x31be2cb8718937b 0x5ca6bbc5970e29) (w 0x35ee0758d798116 0x1e2a6becd770e31 0x3c2df4d7f8b2e 0x360627585b48b7f))) (q (q (w 0x20825f4cbe90ced 0x20842e54d839292 0x136c28884b68b97 0x4ec2db83370b72) (w 0x9fc54744b786c6 0x361e0ed82e49b0b 0x30b26c4c07d0dc9 0x163250acd85142a)) (q (w 0xd3c41b4d8b84fe 0x19140934d8d8e66 0x92c10c83509b1f 0x12f43234d918572) (w 0x18fc2794d938982 0x8146248be28c7f 0xd2c10c83069893 0xe0c1c2826f068e))))) (q (q (q (q (w 0xba2183c6130c72 0xe146cac1fb05da 0x168c4714d9784de 0x32f454a4d998b56) (w 0x34be09b8d2e9b37 0x36361c0889f1b19 0x36760078cbd0529 0x367e37a85970de1)) (q (w 0x20dc6d0c5990f99 0x361e0ef8d869b47 0x4ce09b81330ee9 0x164a4b6c96d05b5) (w 0x2b7c4174cdd99ba 0x24c447b8b1e9b4b 0x321e1028c869b4f 0xcda6d4c3b109e9))) (q (q (w 0xbcc6564dab8546 0x443504dad96f2 0x19a26d7c00f0016 0x1a221b7c37106de) (w 0x36c6007800b0022 0x23dc6d3844b08c9 0x13e447d85370d46 0x23ee1d884870826)) (q (w 0x25ba6d9c56b0b21 0x644392496f8856 0x36de2cd87be9b6b 0x16fa6dcc5990f7d) (w 0x2f8c3a84dbb84aa 0x36fe09181709b7b 0x37063e58adf0dc5 0x1f2c3e68cc50fa1)))) (q (q (q (w 0xdac1b38cba9b87 0xdac1b38cac9b8b 0x5c46de87489b8f 0x1a0c33b85ef1262) (w 0x337e66f87529b93 0x24142f7826f02e2 0x37362cc883c9b97 0x2c9c3ac4dcf8fa2)) (q (w 0x7bc0f9828e9ba3 0x375604587429ba7 0x29325decbbd0f99 0x8146b64a4d8322) (w 0x16643c54d6d8bd6 0x166441d4dd78cd2 0x165c3e74dd98b36 0x292a6eccdd90fa6))) (q (q (w 0x1bd439c87590246 0x1b5a6edc599106e 0x1f0a6eec6e30246 0x34543e24d3b9a76) (w 0x377e1f081e69a2b 0x1d243a888fb0ead 0x378639d87470ea6 0x1f8268ec3551a39)) (q (w 0x1c126f1c713035e 0x31026f2c19d032e 0xa242d74c41833a 0x379e0cd81970daa) (w 0x6460cb81910ded 0x20746d84c47988e 0x35ec209887c9b63 0x104c0918a4890fb))))))) (q (q (q (q (q (q (w 0x1bdc38987030116 0x1f342cd88329bd3 0x37b66ae87c29bd7 0x24ec6f7c3b11055) (w 0x229243ec08b10fa 0x37c618683091692 0x13ca6f9cc370e85 0xec427c84f384d2)) (q (w 0x21343a88dbd1bc2 0x133c33b859b1262 0x1d5c3a187530826 0x125c3e84dbd8e92) (w 0x37d627c8aee9bc3 0x2b562f785db15a9 0xa126fbc2891a05 0x37ee65e8df98b7e))) (q (q (w 0x6e45354dfd8ee2 0x1bdc0d686d694d7 0x68c6d741a7834e 0xdac6fb4dff8b5e) (w 0x380e27c87de9c03 0x381638c84971079 0x1d626f0cde10e05 0x1c0a703c7191af6)) (q (w 0x381c2cc87431af6 0x1b8a703c6830bde 0x166c38a4e098b32 0x201a706c7031c17) (w 0x1d22707c7190912 0x1d6268fc6e91a3e 0x308c6674b5996b2 0x2082611c5970eaa)))) (q (q (q (w 0x165c2e54e118b2e 0x1e2c65d8cb51c27 0x6fc60c4e1586aa 0x2a445ab4e178516) (w 0xc340f78223045a 0x1334209885e9c33 0x329242fc4c70996 0x65c36a419b8336)) (q (w 0xce2652c19b0db2 0x68c3974e1b825e 0x31a26ffcdff0b5e 0x36944024e1d968e) (w 0x36e43f34da58de6 0x387e5df86c69b73 0x38865f08d5910fd 0x249a3ccc36d0f31))) (q (q (w 0x14142534e238d8e 0x389636785fb16fa 0x33c53f85151465 0xb9c0848a7f8d9a) (w 0x2df2713c2a719a2 0xf446b084a71b8a 0x21f2367c6cf0bf6 0x16e243ec489032e)) (q (w 0x38ae1c78e2984be 0x2fca716c3551a09 0x333454a4e2f8116 0x2a54666828e9c63) (w 0x1dc418789431c56 0x38ac6cd4e3386b2 0x12e26cdc3590ee2 0x2b845a94e35819e))))) (q (q (q (q (w 0x72409d8c43066e 0x7a40828ab496a7 0x252436384af07c2 0xcc4e04ab5887a) (w 0x227271bc2e908f6 0x2af43494e3996fa 0x38f655e8b7c9c77 0x11d44e083b70956)) (q (w 0x38ec16f8e3f88f6 0x2ad46444e41887a 0x21f454a829f0552 0xc3c2638e40956b) (w 0x2ad643e8ab51912 0x12ba720c87d1911 0x38dc08280fd1bbe 0x39161868e43887a))) (q (q (w 0x25aa55acab51c82 0x1b1c2f2496b837e 0x6fc3c14e418612 0x179618485e48f07) (w 0x17943ad8e451c4d 0x2ad4722c2a71c5a 0x391e08e8a60956b 0x3812724c59911ad)) (q (w 0x1e2a725cde10b32 0x10543784e139c26 0x351e6a388069c9b 0x393e41b85971065) (w 0x2eea728c08b17d5 0x11e4366898f0066 0x37624c7c47d08ea 0x165c41c4e53956a)))) (q (q (q (w 0x21fa72bc83d1cab 0x200443fc08b0826 0x32f466686b89cb3 0x384670888289cb7) (w 0xd5c482890b071d 0x2bdc26781c90d06 0x242e2638be11ab2 0x384654a8e111cb5)) (q (w 0xd542098e47066d 0xc2416f8e131c9e 0x388407181971c22 0x2ad4729819701c6) (w 0x242c14486b89c23 0xba414e81fb1c26 0x4745a046b9952a 0x133c34185ef02e2))) (q (q (w 0x384c727808b0826 0x2ad40cb86b90612 0x2ada35cce111ca6 0x2d5c28383a507a2) (w 0x2ade1878a95053a 0x393a708c29d1c25 0x377c6b54e478826 0x39640828d6b9432)) (q (w 0x90c0a480e303da 0x396408280fd03ce 0xcbc6b54e5b81c6 0x88c152838f065a) (w 0x396c17482e70422 0x394c35c830d03da 0x1ae655a819710fa 0x38126b5c597100d)))))) (q (q (q (q (q (w 0x2ad455b8e559caa 0x396e35c84971ca6 0x314419784570965 0x164c613838f0af2) (w 0x7c40f7847d1c32 0x125c72d8e55061a 0x15e655a8e530d72 0x1ae6363800b13c9)) (q (w 0x32fa55ac43d1c6d 0x2e9265fc00f0016 0x2a5425784b300c2 0x390e0828e43087a) (w 0x38aa729c0e31cb2 0x2af45d54e5586d6 0x14242dc4bab887a 0x2eac72c4e5b9b8a))) (q (q (w 0x394c16f80e3032e 0x34ea5d5c87d032e 0x133c1c78dc906da 0x17b404584130446) (w 0xba472a8ab51002 0xe826e4c2e7053e 0x289c3e643a186d6 0x21f40cb8dc89ca7)) (q (w 0x11ea6e4cbab0af2 0x2aca591c4751646 0x35944024e598ace 0x52a72ec7ff1002) (w 0x270467a86b90c02 0x2eac4a4c43d1292 0x39742bc830d0612 0x21f46e482ed061e)))) (q (q (q (w 0x390c6324bab832e 0x372623e84c70bf6 0x32b472ec5270b71 0xc24187830d1b8e) (w 0x88c1c74dc79b92 0x31926e4c2e5152a 0x11f426385fb156a 0xc344a48c649cbf)) (q (w 0x131c72f8309061e 0x15e45d584971b8e 0xac41b389a09293 0x16402a80ae9343) (w 0x88c0ed8ddf096a 0x26841728a95044e 0x179c33b84cf0812 0x41407e8e211af2))) (q (q (w 0x1b344d0405581c6 0x15602a82e71c6e 0xdac2938bf50741 0x19e633c85ca844f) (w 0xc24187830d044e 0xac202acded00aa 0x8a410a8a950012 0x31542c9857318d2)) (q (w 0x37842cd88389343 0x2eac18789a09757 0x65c02a847d092e 0x1564a4857910fa) (w 0x25264588caf0aed 0x7725d5c1bf02bd 0x16fc366830d19a2 0x38b428a899b1466))))) (q (q (q (q (w 0xa9c19b805f0ee2 0x242a4cdc359199e 0xba466681fb0446 0xa2c718490b85ce) (w 0x242c0718e2117eb 0x242e1ac8771186a 0x242c184830d1bf5 0x32be1ac87711692)) (q (w 0x8b454a8b491979 0x1dc4187894318aa 0x2ccc3544dc786b2 0x131c632810501fa) (w 0xba41118cbc9bf7 0xd643b88c3505ce 0x38c618686b89c43 0x2d246fd8e210612))) (q (q (w 0x32bc23e84971b8e 0x1541ac8771032e 0x385c63540558af2 0x15462645798f3a) (w 0x1b640df857898d7 0x22922bccc470336 0x2a5a657ca95053e 0x17ec654847d162e)) (q (w 0xc3c3a985790ace 0x1543a18c370ea2 0x29bc623457998d6 0x1e0c36c4a6f8312) (w 0xcaa0cdcc470336 0x14dc08e84f104ce 0x12e426c833f0522 0x155c2e8884d12a2)))) (q (q (q (w 0x19f46ef85530b6a 0x4142ae86830cee 0x2ae4267851d01fa 0x10f42098a971c6e) (w 0x1d0c72a8dbd195e 0x31ac3a984f9092e 0x1542bc87570ea2 0x1d4a133cc6b14de)) (q (w 0xc34452819b1aca 0x1d5c13382ed0612 0x30dc02a87510af2 0x2da20cdc0550e86) (w 0xcdc19a82e7019e 0x3161538cd1018a 0x1540cd84c716b2 0x22941aa8c2284cf))) (q (q (w 0x1d641338309061a 0x2d4a133c19b00aa 0x295c6e3828b0936 0xe4461a874f1b36) (w 0x131c06284dd06b2 0x133c2a18676818b 0x2fd436c432b8826 0x3143ab84f915de)) (q (w 0x62461a82730e9e 0x99c3a983590722 0x31602a87510336 0x11f424b8dc70ead) (w 0x99c0cd8055018a 0x1540cd82671be2 0x1c0c2cc871880ab 0xa3a0cdc055018b)))))))))) (q (q (q (q (q (w 0x34ec68f426784be 0x374c16789428af3 0x107c14085368ba3 0xc7c1ba474f89f2) (w 0xe441ca8a070516 0x2a546458c68863f 0x9cc42586d494df 0x2a5e1b6838f0f32)) (q (w 0x2a842858c5f095d 0xa3c2db85b90446 0xdb43cc838f1caa 0x18042d74aa18336) (w 0x1545508309061a 0x11f46f44aa18336 0x1be40c8819b0bf6 0x397a58bcaa100aa))) (q (q (w 0x131c6f48c651c86 0x2a8437c81910336 0x1c0c7058b1700aa 0xdac72e419180aa) (w 0x644184830d0b5e 0x2bba0c8c19b00aa 0x39146bb419b8502 0x2a860c880550e32)) (q (w 0x36ba45ac8b504d9 0x99c536472f8e5e 0x11f44854aef986a 0xd641c8818918aa) (w 0x4a2485c1911542 0x5cc103804d017a 0x17bc1378a9702e2 0x1c5c3a786ad120a)))) (q (q (q (w 0x8b438987111216 0x1b540a6807915de 0x131c37d87070392 0x30d4139831d00aa) (w 0x2a841ac83910312 0x22c45a41298322 0xa1419b8237023a 0x9cc0c48129199a)) (q (w 0xd643b88c350722 0x16ba094caa10322 0x4a4184830d1692 0x1be40c880551542) (w 0x40c55a405580aa 0x64602e84b48253 0x88c5ec812d0306 0x1540da8af7072a))) (q (q (w 0x2a5e6e087c29217 0x1bd44038adf1061 0x19dc4988a970b32 0x242c0d38d59099e) (w 0x1c0c24487c29217 0x4a44858e0f0b32 0x2654122490b80aa 0x2d5c2e88590932b)) (q (w 0x1bd40cd88368ba3 0x242e4858dd89543 0x6140968c8f1b0d 0x130c33f4ab58302) (w 0x1f343e887cb083e 0x2bbe2cc86e30e46 0x2a8641b8c991541 0x315c55a4aef95de))))) (q (w 0x2ad60dc89f514aa 0xa241ba829f12f9 0x2ad40dc8391072a 0x2ee2485c0551216) (w 0x3fc576497d811a 0x1a1c2cb88d6956b 0x242e4858dd8962f 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(13,100957333674372041076719688),(15,46),(16,62871522110316105037914252),(23,68915671629080378624761991),(33,954875282531164297),(34,1139547611231355057),(42,869295344000442415),(43,111611974123661),(50,16616688715103144019930474951534026758),(51,16980541645),(58,117660227911766),(59,19647110820264355939139601),(73,10604380303),(74,7711608320353549631633),(77,1121530463943147702),(88,109413756493959),(97,282270278373146871828672757766),(98,16912957464),(109,9298280542513306992820),(110,4464580488031405129753),(111,7121258451956042801299),(118,139104932790485),(131,819742004003135622),(133,9298226478424037605530),(143,123615100178952994481725446),(146,123615100291544634567647238),(147,122105197422654854925770786),(148,1094492919300546719),(153,8264983604474263158880),(165,837756402579759239),(169,1121521114201645228),(182,9335174031210213810360),(198,15101263953),(200,10335936651),(205,34155991763778151293124625),(211,85771571437601),(230,160949132097932079029763121166),(232,80273610948643),(237,91819019944070),(238,94018043199622),(239,98416089710726),(240,124804368777350),(242,14905419600110310195234),(243,92918531571846),(244,95117554827398),(245,99515601338502),(252,23757471843),(257,2028404386284037923464322595741730),(261,11807055682205630529568),(262,1121529363223486669),(263,10847144912192706764806),(265,12215189671),(266,11275657350),(269,7302553858654636807934968194465862),(275,9335169527058481447085),(280,136905573990569),(281,1508763056686546982),(284,117660630597718),(286,1342104577746755594),(290,102266125508746),(295,500916249596007452038377671161135122415682),(307,130304007536784),(321,123616834470152191827386402),(322,1139516821147631786),(326,105565532856492),(330,1139513522210095258),(333,11289920815357093109778),(342,837769598330101906),(343,1089971177462849682),(344,1089973376486105234),(350,2535600817311252396811032652480546),(358,7822140150614940926092),(368,6899906535768877908119),(387,4772522824638343840398824986836989585221943310),(396,1116994424628740273),(399,5111768917316847455612533420032145),(405,284760365027428267926410158112),(417,1134992872366907451),(418,7084252354570109820987),(420,123617277192009961460531234),(422,846779545021571226),(424,2515266397298923014271456770277404),(439,9334903783892463099962),(464,139104597057709),(468,3579060207452397232153),(474,12027736550504451858438),(476,837756402579406875),(490,34155991790804699544371238),(493,181424519471114),(495,115462479495307),(507,15638003879),(525,76171514204266811861917863),(526,20771479616320842147974504603294384145),(536,1522279351851835410),(537,968361341193633816),(553,824246153117777944),(585,1585333595798052896),(589,1121521666105204940),(600,128107601912018),(603,1139547057717338269),(605,123315045737123898500644930),(621,136355885244595),(622,1982691),(623,4316799350066922192914),(626,436897544447148049),(628,16711983320),(633,108202698242185890537791503),(640,13282196222757367775272),(641,2434166482744992868098160277864488),(643,15638003880),(652,842273746773524627),(657,307042076661126502511570075692),(661,138554371571884),(662,19647258430254539801411598),(669,931039112868091513011654033446),(672,93696068076206599713513494),(673,15237528576022754820183),(680,1121529912039489715),(687,13872496542212319518776),(690,13724936101522781667380),(692,1121529913046376658),(698,1135043461982863540),(699,1117027414004367540),(700,47524241745527376853850783857548460063),(701,1135043461982617780),(710,864777994169081871),(718,213863334035514),(726,7627097172625338603273428251639856),(727,98967590600728),(734,14351864145614343323654),(735,1026919682631098536),(736,14315123789751604543522),(737,2312442300355490579888528234397714),(738,14942159955973048975366),(739,15089733908562725388294),(740,15089887040847405711394),(741,1089970077414260850),(742,3023169),(743,1292559484488826894),(744,623997044361371742119478616208),(745,750248187656341085507639566350),(746,3350793),(747,3481873),(748,3514641),(749,3547409),(750,3449113),(751,3547417),(752,1292558934397468686),(753,3416349),(754,76171292622637906039029932),(755,3383583),(758,963869287847886934),(759,3547423),(760,14499591230488700059682),(761,14647165183078376472610),(762,13208332681419566800943),(763,217711624732730),(764,219910647988282),(765,1139547611231617208),(766,3186983),(768,16979959965),(769,76171514204266814009671880),(770,3186987),(771,3219755),(774,10551974489564368805902),(776,3481903),(778,34155991687194967395319822),(779,14315123807345938333762),(781,3055923),(782,224308694499386),(783,1589801458478759958),(784,2548015),(787,3547447),(789,13872496542762075086873),(790,1117010367546597430),(791,80273610948675),(797,3547457),(798,12618009843415447429145),(799,31435871654537908059422734),(800,14647165200672710262850),(801,3187015),(802,14942313105852063088706),(803,15052993570294320398402),(804,3219787),(805,3187019),(806,3252579),(808,3318091),(810,118211593429015),(812,2951812335760220307470),(813,3514703),(815,3187027),(816,29319845686869884500394006),(817,3318099),(819,3285347),(820,837768498281513018),(821,75264635309063060177035447),(823,3514711),(826,711649014735487006),(828,1089973376486047912),(831,309521583996816496009782427728),(832,12322934004627232448586),(834,80273610948710),(835,1089951383434608754),(836,80273610948720),(839,34156139369264188121284678),(840,3449191),(841,9298276039463032791218),(845,1139544861982597307),(848,702641815480746012),(851,34156139261156903524630560),(852,1116972981198831736),(853,1089975025887764626),(855,64684652639368610373615632),(856,1819518576525467666),(857,9335173998771600531624),(858,1544791853705740358),(860,8412539555310954938518),(861,826974172487537723501651214402),(865,299616552525258930575983132742),(866,837771247530205330),(867,1026919683100868776),(868,11806208973589243494429),(869,963870385950048399),(870,14161469587),(871,626472924476799973565153083560),(872,34156139261156903793066016),(873,837771247731761298),(878,26296202859679909463449626),(879,9335174027361922941128),(894,80273610948632),(910,133605831123122),(911,34156139337730741036646417),(919,810742502202245148),(926,2730433392477196206094),(927,16241868902),(935,111225640025575111036100625),(941,1094477526137757864),(942,9664208945),(944,819735405792378934),(946,837749804301860922),(948,864771402066083904),(950,9335169527060830519496),(952,16980418748),(954,1008886590141939808),(955,125903880405126),(957,720663362090991755),(959,1022417731398590602),(961,106114483200145),(963,123708816728209),(965,1135006073687965820),(967,36574286124867380446691360),(971,10551929453568162258958),(972,1139516820946133137),(973,133605830877331),(974,1121502422705299616),(975,134156727894231),(1006,864790096045736000),(1055,133605160050886),(1056,1008885488952279089),(1057,1639378441399271468),(1058,105562780868657),(1059,1504264404458881094),(1060,1026940026280878283),(1061,11142049619144025038865),(1062,3383655),(1063,2629919),(1064,1445673074652561430),(1065,972895730502123655),(1066,133053390700598),(1067,1117015860474355808),(1068,136354475065433),(1069,544997684366024793),(1070,2810177),(1071,1585403414786572320),(1072,1292568830941724704),(1073,12987070831177165439005),(1074,3449209),(1075,3088705),(1076,1445722008624889912),(1077,3088753),(1078,1697919188905623600),(1079,1117015867454554321),(1080,3383599),(1081,133603213631627),(1082,299615645461932312132019552281),(1083,36574286124865180886564896),(1084,12986944725439260139551),(1085,13872496542763753201752),(1086,436896995765116953),(1087,34155733468806181718056982),(1088,1103507267595632840),(1089,9335174031210213744855),(1090,36573843430029008950460454),(1091,79171683098705),(1092,3481959),(1093,100617260703894),(1094,1445681871819456550),(1095,963857187447775265),(1096,123159664599129),(1097,100617260548153),(1098,3023183),(1099,11142297321521979711530),(1100,307042076661049923723839471650),(1101,34156139369243293977493518),(1102,9298276039463033012434),(1103,11806425149669892284448),(1104,14206428078128464511811598),(1105,702623118883528763),(1106,810742502202261534),(1107,7464798280505647068122456495882272),(1108,1020099166546597742856454406176),(1109,1094477525801844870),(1110,968374535870169230),(1111,9335016373882610393174),(1112,1117027414004408500),(1113,118211527385238),(1114,14508844018487257410519054),(1115,1013416029701980302),(1116,9334921783996583198860),(1117,125359426371738),(1118,103366643761311),(1119,19647258394216945615552526),(1120,851266649557827642),(1121,963850593868234838),(1122,6973580914923319853086),(1123,3514721),(1124,2892097),(1125,3481935),(1126,2744623),(1127,3449143),(1128,103366643654795),(1129,86322065752122),(1130,9335065917326600863884),(1131,1134987379708313724),(1132,9298010295745849467036),(1133,117651435413527),(1134,139101174341792),(1135,1445681871819423758),(1136,3383607),(1137,36574286084320138514333728),(1138,2629943),(1139,19647073926779507122053142),(1140,2810167),(1141,1292563883072208918),(1142,2072805),(1143,9335065930524431892640),(1144,3449175),(1145,2810143),(1146,26599578080260235488083990),(1147,3383639),(1148,3088727),(1149,2454453846526764058289749799338018),(1150,1292563883072307222),(1151,824256599552082054),(1152,1292563332980850710),(1153,11474311710845455228953),(1154,3547439),(1155,3247018815225808371782),(1156,12359863512773765292057),(1157,76169447916704787935797295),(1158,9150593984536427307062),(1159,13557522591),(1160,3514655),(1161,9150593972441799458873),(1162,1094493471136735379),(1163,133606032556210),(1164,16309330098),(1165,1139516821147631770),(1166,842270997591875723),(1167,1589797059895279630),(1168,102815008735374),(1169,118761685434515),(1170,824241204979908742),(1171,1139547611231699122),(1172,19647258394225192422604814),(1173,118208238706835),(1174,100616052662419),(1175,9150301218122102784120),(1176,3383631),(1177,3579064711052293046286),(1178,3579064711052024610830),(1179,2941271),(1180,2744607),(1181,26599578080260235488075790),(1182,36271648796553706417479720),(1183,1135007723425087518),(1184,837755299443515453),(1185,1121502422705299632),(1186,13208413754460270542886),(1187,19647110820264355939139598),(1188,9150688575523980214422),(1189,14508844000472858901004302),(1190,837756402579324955),(1191,16711983288),(1192,3481969),(1193,1914091971019407408),(1194,73146911988722182323912850),(1195,1661894789933236280),(1196,136351858475181),(1197,11806208971939372072977),(1198,13557252179),(1199,1445722007819452472),(1200,1026938926702100680),(1201,103366642786347),(1202,76171477072064794515128476),(1203,133055269994698),(1204,102816753819802),(1205,7896075760540889260118),(1206,16624574905800796888285198),(1207,156546505898354161178027518096747805097990),(1208,1139547611231699126),(1209,13873054991865252077593),(1210,1855518784631472160),(1211,963817603619823671),(1212,19647258394225192691040270),(1213,136352327213111),(1214,87971601719435),(1215,14094393503),(1216,115460197793931),(1217,87421509361679),(1218,13208332681418425950255),(1219,31435871654542306642878486),(1220,299601136617913825975664427040),(1221,13872496541113814548536),(1222,16979501165),(1223,8929192507862171172953),(1224,122406174417886809864421391),(1225,7084261359569871495198),(1226,837764100167827615),(1227,1008906378532102201),(1228,118211057508499),(1229,1139544309341053111),(1230,279794095952431733781381193750),(1231,19647258430258388293386262),(1232,626472924439870445075373162679),(1233,14094393491),(1234,16980476085),(1235,1103514963975757970),(1236,58336906516558436010918024),(1237,16980082797),(1238,16979435581),(1239,102816283967647),(1240,7084391984856363483200),(1241,1013416029702013078),(1242,65591900464948588764602508),(1243,139104597057723),(1244,7121280982050149761170),(1245,79169199677487),(1246,819741999438946327),(1247,118211594076303),(1248,118211594076294),(1249,133605092835482),(1250,9298023808193998954652),(1251,118211594215559),(1252,1026944424662982860),(1253,8412728725739308417174),(1254,7084297404314104045593),(1255,123709018071197),(1256,1121521666642092236),(1257,136352328261805),(1258,133056746307754),(1259,8412728725738905714838),(1260,1103514961828012178),(1261,13872496542762007986201),(1262,6288294749438710112992674367979542),(1263,139104530112700),(1264,117660629655616),(1265,1121515066820534441),(1266,100617260548230),(1267,824246703410536582),(1268,151046518514938761147261861910),(1269,106115020226720),(1270,106115020095632),(1271,299615645461891771489036132384),(1272,963817602948653095),(1273,9150454358654328406176),(1274,720663362090967179),(1275,8539496118570289373311757392994342),(1276,1094477526070509718),(1277,1117016417008984224),(1278,136905573728361),(1279,1026944424327340192),(1280,1094477526070542490),(1281,869298094457823392),(1282,869297544030929050),(1283,106115221528736),(1284,15101141152),(1285,139104060383445),(1286,30239724199960),(1287,1121530462131003561),(1288,1013397337668722827),(1289,12987016787981636993041),(1290,34156139337732941200875552),(1291,133605160050838),(1292,1679514),(1293,16309199002),(1294,12986944727638752886809),(1295,1121530462063894697),(1296,118211594494102),(1297,819734300642762767),(1298,16980541613),(1299,118211660873787),(1300,26599578134303431016529942),(1301,18112759891526742782501742838389424141),(1302,103366643826845),(1303,6973675491067398676618),(1304,10551929440923711389721),(1305,1094498968359362743),(1306,123708817023121),(1307,16926990841650492131688462),(1308,11806479192865420607517),(1309,1950076232918024206),(1310,123709555384477),(1311,103366643826847),(1312,1022432576684834975),(1313,1544788004408262688),(1314,29319698144468883111936022),(1315,134702725243050),(1316,29319698112917294823981070),(1317,4169297444625050714129),(1318,10551974491763392094230),(1319,702640708921843736),(1320,1099011914909311159),(1321,87971601817742),(1322,1094475876803010707),(1323,139103389196475),(1324,3579064711052293357600),(1325,1504264404458881038),(1326,13023793146800791306265),(1327,26599578134303431016497166),(1328,29319698112917294823981078),(1329,1657386792527921249),(1330,26599578080272879938953242),(1331,1094477526070411403),(1332,133056813514964),(1333,869295894494961809),(1334,139104060186811),(1335,8929061902373466046632),(1336,100953275899622720009322576),(1337,1720525),(1338,869298093987979421),(1339,12618090908207934595091),(1340,10551785325185745502233),(1341,76473265971754315493507227),(1342,1504263854031978510),(1343,1094477526070386835),(1344,1661881594719895584),(1345,8929066404872709161106),(1346,118761685926023),(1347,1941714),(1348,125358554308808),(1349,118761685926088),(1350,1121523865061089449),(1351,1657386792527863856),(1352,1094477526137757862),(1353,136904298914000),(1354,101167352135848),(1355,100953201982033785814204463),(1356,13208413754460270772294),(1357,10551929453568162258970),(1358,224305472954378),(1359,824256049930616982),(1360,623996738513868558472355110944),(1361,950360688727310483),(1362,1121529913046130869),(1363,7626953570371634206016490371997718),(1364,139104933011692),(1365,139104530301141),(1366,1008905284121591904),(1367,824246153117778006),(1368,1121529911972389045),(1369,136905573728423),(1370,824246703410520199),(1371,76171514204247570609791144),(1372,36574286156395326617550880),(1373,4169279430226541232145),(1374,1859794),(1375,869297544366366874),(1376,136905506857170),(1377,869297544366383261),(1378,4464548965583463874585),(1379,139104462938299),(1380,87971601760395),(1381,1288047087694594065),(1382,12987052816778589241376),(1383,96718234826095207838384153),(1384,828762948696940713),(1385,1261651),(1386,8782503735888453515113983645982734),(1387,26599578134303431016529945),(1388,14295449747),(1389,1292568831210225696),(1390,4169450606598088638534),(1391,12322888965331752443921),(1392,139102516641946),(1393,118761685827607),(1394,16308740243),(1395,111230510470421426278826073),(1396,36573216146123571549315086),(1397,103674723629439686550159392),(1398,720663361621205127),(1399,5111781294600513140253989854896160),(1400,1094478076094898330),(1401,13577348635934461657136),(1402,1654811),(1403,869295894427861136),(1404,8929070911221921120426),(1405,10552483413914514874393),(1406,614427),(1407,824246703410593939),(1408,1720395),(1409,680011),(1410,34155991687204313848217632),(1411,7121276479000144085136),(1412,139104060186781),(1413,1139547061408858324),(1414,118211594018951),(1415,1139547061408858329),(1416,11806353092076122865689),(1417,1139516820409286813),(1418,2908499),(1419,1135040156803350662),(1420,183624683593798),(1421,827043987806001474250431717394),(1422,307039356319737415769300418588),(1423,56831271426894235268499945912483201058),(1424,1504383700329660486),(1425,9150593985088197378198),(1426,5030639288272559713689123910205587),(1427,9298167905236373741599),(1428,103916332474506),(1429,1094492920508293259),(1430,16242098381),(1431,102815075917974),(1432,1261707),(1433,1532043),(1434,113643491673817066601381971),(1435,12618099930801560543254),(1436,1139516821147566234),(1437,1135043461982617789),(1438,828762947488833683),(1439,1540287703315832914),(1440,106115422855322),(1441,1008892088102420513),(1442,1139547609419415733),(1443,103916131229862),(1444,16980074669),(1445,139104932552885),(1446,16926990841650492131713038),(1447,76473598085222827482857652),(1448,139104529907893),(1450,963872585442344983),(1451,623997044361371742119478616244),(1453,968361341394993287),(1454,102816753819818),(1455,819742553758736438),(1456,819690869933482001),(1457,1116992769119412278),(1458,136351656190009),(1459,227054520418318),(1461,819708462119526429),(1462,819690869933482013),(1463,102816283836555),(1464,102266796220470),(1465,1445681871819456526),(1466,115462278439071),(1467,102816485294234),(1468,819754099772031030),(1469,103366643761309),(1470,133605831155925),(1471,139104060137629),(1472,1139513521471725722),(1473,117659958239255),(1474,139104596959411),(1475,1654931),(1476,1013397337870123150),(1477,1013412731167154318),(1478,1094478076094881962),(1479,1117027412326662344),(1480,869295895300268189),(1481,7121294492848293650486),(1482,15532703509397612847192),(1483,117659959222411),(1484,61661120465599488792330378),(1485,1616854395612930118),(1486,1008906933858443360),(1487,972895730300936330),(1488,846779545021571229),(1489,67707778714526292569571424),(1490,98416425255046),(1491,8966135548799832473746),(1492,118207567519878),(1493,7121289975503831335057),(1494,133605831139509),(1495,16616688737389691836617105506075492358),(1496,8966135551548611543186),(1497,73147133372170714242826386),(1498,968376734960574611),(1499,247723820646129687),(1501,8929061901821495361670),(1502,837748699420827695),(1503,15369437304),(1504,128107534688406),(1505,1445686270402904102),(1506,968385533603700886),(1507,9187577545776375972001),(1508,138554371571901),(1509,8929061901821495361679),(1510,82214666689007969913389064),(1511,116009148244110),(1512,13557293213),(1513,9298276039463032750258),(1514,1657439569421631536),(1515,1657454969026912304),(1516,828762947891486858),(1517,1008906378531954727),(1518,87421510402063),(1519,720663362090942603),(1520,86871082655759),(1521,1504258906229702670),(1522,1657386792259428400),(1523,1657386792259026961),(1524,1589827849979445286),(1525,4169401058205691543566),(1526,125358554284186),(1527,76473487157030168680571050),(1528,824250002012627091),(1529,31133086873864435977625614),(1530,68915893003520612515586193),(1531,6862891410292029530137),(1532,299615645461932298936269348881),(1533,968361891486474387),(1534,8301958174457740894356),(1535,1094492917018550406),(1536,7932924197847889428614),(1537,9187505475537685807239),(1538,7932924197847889485967),(1539,968383331963191431),(1540,73146948904731627220058258),(1541,6604650535400831533190),(1542,6715263390865646919705),(1543,1139547611231781052),(1544,100061397180470),(1545,435806883542358030672054009992),(1546,9298176921234809503883),(1547,869297544769216672),(1548,1121502421899878560),(1549,36574175493945280184918033),(1550,7969961829223346978962),(1551,117659958689831),(1552,1026944424327389329),(1554,837701420219359255),(1555,76171514204266811861926055),(1556,1286283),(1557,711635268088307742),(1558,1585329197751697440),(1559,13577348635934797389872),(1560,111225640025577860217970735),(1561,139100771664029),(1562,1139516821147680944),(1564,711604479078096926),(1565,819741997962567710),(1566,7490215850328657715346),(1567,1139547610761617589),(1568,86867928686625),(1569,14094393501),(1570,139104596959389),(1571,86871888371745),(1572,31133049948863736691679246),(1573,138549068783646),(1574,138550948642846),(1575,9187347846252058771629),(1576,1121502422369714342),(1577,1116994968142667834),(1578,1121523865061171383),(1580,136354474958935),(1581,869295345208991904),(1582,1089987120784113843),(1583,134704335896755),(1584,1914091971019145233),(1585,14295900304),(1586,136354475982937),(1587,1089994262777110615),(1588,8929061902373466046630),(1590,9187347845151808798750),(1591,16912375832),(1592,7932942225441410891910),(1593,846779546430816403),(1594,1544791303614152742),(1595,100062068351030),(1596,7121262966551994310710),(1597,819741997224173585),(1598,8412728725739174199456),(1599,68917073707745064103805096),(1600,1585329197751664672),(1601,1139516820879220912),(1602,869298094457921712),(1603,13208337187767973240879),(1604,138552827920470),(1606,138546787311687),(1607,101167351849095),(1608,824246703410618515),(1609,7084252339176946802713),(1610,7121168378859754864656),(1611,7121168378860896133150),(1612,1135043453861634153),(1613,1013428677106008208),(1614,123709555384464),(1615,1139516820946149533),(1616,1121523863249158325),(1617,1008885488952279121),(1618,86871083065377),(1619,58337459954917691727519774),(1621,1117025756146180201),(1622,1116991675178483832),(1624,1067447680156934282),(1625,846779546229465235),(1626,76171477315281164759933111),(1627,711635267551420446),(1628,1094477526137757873),(1629,124806650757288),(1630,8412557571359201657000),(1631,1026919682631073959),(1632,1135041812513841332),(1633,1089950282312196177),(1634,13872496542763753201720),(1635,133605160050823),(1636,13557522589),(1637,68915671624569631903293594),(1638,68915893003520062491336849),(1639,1094478076094898346),(1640,1094477526137757831),(1641,75263934283211826116313222),(1642,9335169527061367193780),(1643,1139547059328090291),(1644,102815746203699),(1645,136903225057464),(1646,623997043402050974995499638963),(1647,711647909250457630),(1648,968375087236792467),(1649,13208413754460270772262),(1650,968375087236694151),(1651,1008885483583037465),(1652,98967590600806),(1653,1139516820946329760),(1654,66527299051575),(1655,255032272593907155633241767950),(1656,2951812344557387202574),(1657,1116992771199459367),(1658,16309215386),(1659,133605092892873),(1660,34155733486820580227538966),(1661,1504242962169978911),(1662,12322888959833321889823),(1663,11437373169657520111647),(1664,1121521666641985696),(1665,869298093987979409),(1666,1094478076094898349),(1667,720663361889624199),(1668,11806425149670160719904),(1669,1008859097451470879),(1670,11806208974138932191257),(1671,11437247068317056942099),(1672,1771099121151472033814),(1673,1008911876089978911),(1674,138553499009120),(1675,138554707279968),(1676,105562780344367),(1677,86868264230945),(1678,869297544030847121),(1680,1013416029702013070),(1681,7895918079570966880271),(1682,15975317252734481530905),(1683,11806461196059701379097),(1684,139104933011683),(1685,91284893901607603404111910),(1686,963870386419318807),(1687,7896048723000072126550),(1688,1013413282802032797),(1689,76169411027718040785748122),(1690,1008923970047057953),(1691,106115422740637),(1692,134156727500947),(1694,1657386792259166225),(1695,963875879145185297),(1696,163425615864572832405390508047),(1697,963817603619627037),(1698,7896075762190894997590),(1699,138554707198038),(1700,963817601472126993),(1701,1121529912375124149),(1702,1121502422235340957),(1703,9335174032310665060566),(1704,963856087935885343),(1705,963849491604750369),(1706,11843949209388933840944),(1707,436896997509955606),(1708,9664471121),(1709,10588723865274101784601),(1710,133055268962363),(1711,8006846298075407032460),(1712,139104933011644),(1713,139100838895797),(1714,36574175471427282584993817),(1715,1292559484488859662),(1716,869297544769151130),(1717,138552827338838),(1718,10588894999310626013198),(1719,1121502422705283232),(1720,26296534923593984359268377),(1721,279800745413397015364444094489),(1722,819741997224288271),(1723,16241369112),(1724,1288055334098952214),(1725,10551929449170115747865),(1726,16913416216),(1727,1135006073687965811),(1728,139104597352636),(1729,15369650290),(1730,13577312604388260847663),(1731,828762946549137542),(1732,864770297587687439),(1733,7084261355171288047631),(1734,96723363430780763346690080),(1735,16617053857906804223007045228454862882),(1736,2515266397298923036788905084207132),(1737,123314123386407213708361757),(1738,100615380738087),(1739,6491118844266153468700924303376398),(1740,37783396393906147640672288),(1742,626466575550026989830371754123),(1743,138554706624528),(1744,12483272816),(1745,16912957552),(1746,100954456486731589173911599),(1747,8376917447770183825685918350065698),(1748,1612345298024849446),(1749,1094478076094881946),(1750,74960116241692341310070841),(1752,98967590600816),(1753,1121529913448792245),(1754,7084252339176946802719),(1755,105565599457344),(1756,138551351525440),(1757,1026919682966642856),(1758,5030567476263308628001669507186718),(1759,10551803340134145040398),(1761,13873068538399537184824),(1762,1139535513248047272),(1764,869298094525046962),(1765,1072103831903888079218748375054),(1766,138555109081147),(1767,138555109621880),(1768,9298167906338033598497),(1769,12148154512),(1770,837756396002205711),(1771,1135009372759752872),(1772,16913416378),(1773,76168156509489641898336288),(1774,6862891436128740794384),(1775,111611772813446),(1776,1116994968679555130),(1777,105560633253921),(1778,105559626096671),(1779,58337312421501892649295903),(1780,460560846300191125707820359704),(1781,16241868912),(1782,133055269781590),(1783,7516905543),(1785,133053390503966),(1786,299615645461932316529529192465),(1787,869298093786652817),(1788,626466575771405937512113602728),(1790,626455997486016870419141066920),(1791,6641602578040792817697),(1792,1139516820207952017),(1793,864757656492777536),(1794,1135043453861503065),(1795,106697001577760572230197280),(1796,102264246083600),(1798,16241868824),(1799,1135024762163830873),(1800,76171255702127061075591336),(1801,1135040159085330600),(1802,5111781296717351003391624606023848),(1803,1121502421430018193),(1804,76171513983567890065268905),(1805,846779545692659869),(1806,8929075414271926919334),(1807,6789212565475876470904),(1808,76471679376112044857458838),(1809,626472924476817994559859818664),(1810,626472924476808986263375249577),(1811,8966081492959786098846),(1812,139100838830253),(1813,1139516821214789805),(1814,1094480824873967789),(1815,31133086873872682381991961),(1816,68915892994512863303663766),(1817,9335174003719671308456),(1818,115462278144147),(1819,968389380955103382),(1820,9298276039463033053394),(1821,9298276039461959049394),(1822,133605227143378),(1823,9150679558429121069206),(1824,623995230455957841328267952296),(1827,138554706239569),(1828,1134987379708313659),(1829,1135043458022252633),(1830,1089950282312065105),(1831,16913416304),(1832,34155733468821026131673119),(1833,118211661480048),(1835,138555110080632),(1836,1139547611231355047),(1837,139103456207016)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546734,get4 s2546734 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546734 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a4e0f082df0d25 0x1a4c5a9c1310301 0x6d4648890b061e 0xda42f2469380aa) (w 0x60c16f805302c2 0x2d660da812d0302 0x2d6434980ff16a5 0x1a4e02a81b51216)) (q (w 0x40c577cc6515dd 0x69c1878055098e 0x2bba5a9c90b0d26 0xaa44f24aef898e) (w 0x33d25a9cb53124a 0x69c5774b598286 0x1545a98b5915df 0x2d4e4858693061e))) (q (q (w 0x10f46638e3d1645 0x2d4c57780ff098e 0x1a4c485830f00aa 0x2410a8bf08d27) (w 0xc340f48e4095df 0x2ad44be892d0eee 0x242c02a86930372 0x2bbc5e581848d27)) (q (w 0x1a4c6ec47778206 0x242e1448e128d27 0x1bc25a9c07d0de5 0x9946584b5980fa) (w 0x26f616989bc84cb 0x8e21b7c36306dd 0x7cc113496b92d6 0x27d60d989f4844f)))) (q (q (q (w 0x37925b4c0d11965 0x115464e4bb99bce 0x148e271852297e3 0x2d5a101c1d70405) (w 0x253c6134b57861e 0x106e4a7841a9847 0x294a56ac19315a9 0x6d406f4c27836a)) (q (w 0x6d65998dd881bf 0x2c5a53dc52514f5 0x299c6c34b17836a 0xb9c52a817719a2) (w 0xe246824c37854e 0x30de1538c370bca 0x30dc07f80f9162d 0x24258bc0550d26))) (q (q (w 0x2c5c0c38c8f036a 0x1a4c02a8c370372 0x3fc07c81dc962f 0x1a4c0a28b1698af) (w 0x2d047084b1780aa 0xe241868145066e 0x1543498c37162e 0x315c0ef833c962f)) (q (w 0x60457f80290322 0x2c5c5a0c1450306 0x299a349c0550d26 0x68c37e4b178282) (w 0x306c3444c6b8d42 0x306e37e80130d52 0xcdc14e850d19a9 0x51434983591672))))) (q (q (q (q (w 0x26045ec4c8b80aa 0x88c1168591134e 0xcdc6b485bf054a 0x30d41ac87711672) (w 0x30d46458dd3028a 0x260602a81b90d26 0x22f4645c2590b7d 0xc34184830f19aa)) (q (w 0xd643b880551302 0x1b1c6fc49818d26 0xc341848b491953 0xd643b889810722) (w 0xa046fa49818d26 0x1f343e587d10dc6 0x32c622b85b2995f 0x20cc41c874f1059))) (q (q (w 0x19f42cd89510de2 0x32ce6578d59099e 0x31940dc81891302 0x31a268fc4c700aa) (w 0x260411386790446 0x347c1c88367072a 0xc2433c4d1f8d26 0x1a4c1138d1f061a)) (q (w 0x374c6424d1f9302 0x2b7c4164d3b86ce 0x2a5c6f6859b0de2 0x11f426786771262) (w 0x1540dc89a11ab2 0x1a4c68f830f1302 0x31a41118a6e952f 0x1e741ca83671b37)))) (q (q (q (w 0x62454b4daf861e 0x1a4c4c08d1f1b5e 0xec427988fa9303 0x1b6c37684f917c6) (w 0x356437486ef0dce 0x1b6e4d5871e89e7 0x1b6c54bcadf1055 0x1b6e26786771262)) (q (w 0x347e400874f0ffd 0xdc28d82351b89 0x27c1ec81fb046e 0x1f4201826f04da) (w 0xa0438f84f70a3a 0x1a0c2ed89050336 0xe2c26786771262 0x2a5c14086db0712))) (q (q (w 0x25446d284f31a3e 0x19dc33e8931109a 0x131c6328d59099e 0x26040dc81890a72) (w 0x389201bc0550d26 0xc3c11ac6cf1a52 0x1a4c4c084c7006e 0xf6c32485fe806f)) (q (w 0xfa41d9820f0476 0x100c202826f04da 0xa2c62d423b80fa 0x17fe1848cea8767) (w 0x8ea324cc9f034d 0x1d3c0cd871f09fe 0x13cc68f8a970502 0x24c442689511b4a)))))) (q (q (q (q (q (w 0x1a0c33b867d120a 0x8ee6ac8caf099e 0xdb41c98601051d 0x8ec324830d034e) (w 0x31944cd853905a6 0x15434980371302 0xbb44c5423b898e 0x21944be8d870d0a)) (q (w 0x2c4a279c4cf0cf6 0x18bc47d8dff04e6 0x13cc4be868503a2 0x32b46d88aef0826) (w 0x2ad44578e010766 0x131c4cd8c650476 0x17fc4c0853900aa 0xe520e8c693006e))) (q (q (w 0xdc0e8830f008a 0x388201bc6931302 0xd643b88b491c62 0x7440c48cb283a3) (w 0x15408181b91a76 0x7444c78693006e 0x15408181b91a76 0x38fa0e8c693006e)) (q (w 0x131c0e8823b887a 0x74602a80370206 0x13ce1738c5d1c6d 0xc341c48d810d71) (w 0x35a2279c94909e6 0x40c71084ff828a 0x3406a8c0a8c93 0xb9c32482b10012)))) (q (q (q (w 0x6e469d8103061e 0x74418782e91cb2 0x15401b81030d26 0x97c6028b0683a3) (w 0x33545da83910726 0x2cf2158c5ff06b2 0x6143bb8bcb061a 0x40c0c282b10206)) (q (w 0x2cf464789248563 0x40c0c0818500b2 0x1b3e21e8b0c8d73 0x6040c28059124a) (w 0xac436dcaef0206 0x1ae418786b9061a 0x154349803703a2 0x1584181841c806f))) (q (q (w 0x161c29985370ac6 0x16643e240558b02 0xac60de8d1683a3 0x2f8a181c59b0f89) (w 0x158e29b841d912a 0x203442b869380fa 0x1dde37588411946 0x6f40dc87f9101e)) (q (w 0xdc68b48af806e 0x32345f0893a9303 0x263e2cb87590e32 0x21944a88cab00a9) (w 0x3ac0b985e90bd6 0x1c5441980790502 0x1fcc41d86f10f02 0x395c6a3898f0eaa))))) (q (q (q (q (w 0x351c2468d7c80ab 0x71402ace5700aa 0x263e45781891302 0x1f1454bc13b157d) (w 0x389a55fc599173a 0x1f14577ce2d0bca 0x22bc40a8599173a 0x1d42583c037131e)) (q (w 0x2bbc3a14b138762 0x2f2e3ac8599127e 0x2bba62dc48d0da9 0xec43e54aef854e) (w 0x32342cc8aef18bb 0x5cc2f488f108d2 0x2bbc5aa4caf97c2 0x32ce07587190b32))) (q (q (w 0x166441e848d0e31 0x32cc6578aef18a6 0x263c58381c51796 0x1f0a583c189115e) (w 0x2c1c403859915de 0x1d0a4c7c98f115e 0x10745f34aef8b36 0x2f8427c8c97083b)) (q (w 0x1b643a88cdf0ea6 0x1d243a58757038a 0x24ea583c8af006e 0x38bc3854bcb8116) (w 0x2c1c0c4880d18ca 0x15da657c0370ff2 0x32762db88b1193a 0x7144c783591a76)))) (q (q (q (w 0x166c3714cdf995e 0x2cd42334ceb8de2 0x314c3e887cd0f96 0xa045f34b358b36) (w 0x254459a88331956 0x17a42f5886511e2 0x1c0a59ac0eb02e6 0x1e459a4d1f8b36)) (q (w 0x337c6f68ceb1c1a 0x2c1c0c48caf038a 0x2ba46ee8ad6966b 0x12bc1548c3c95d3) (w 0x377266fc55b0966 0x123456b8ae900f2 0x12bc2898cde95d3 0xec44174d698852))) (q (q (w 0x23c46b48ae908d6 0x2ba60758d790bd2 0x1c4c09183b11575 0x1bdc36a87110e06) (w 0xa046304ae995d2 0x1ffc2f584f918c3 0x201437485791002 0x70c0e2899b15d2)) (q (w 0x6245838b35195e 0x11922bcc98f115e 0x1a7c23e86410856 0xfc427b88430b2a) (w 0x2f9c29a83c304a6 0x23c4351809f013a 0x197432b89310bb6 0x328c03e83b117c6))))))) (q (q (q (q (q (q (w 0x6243758841101a 0x1fe440487eb061e 0x2604407859f1022 0x38ca129c0370af2) (w 0x166c3e28c350516 0xc3c408898104a6 0x389a129c0370af2 0x20540e8830f186e)) (q (w 0x8d401b857904a6 0x7462bc830f04a6 0x141459689d11935 0xc3c4a785d1156e) (w 0x37640e88579038a 0x16dc6a78a6c846b 0x94e2bc823506b2 0x250c2d88b2d0dbd))) (q (q (w 0x29bc55984a50446 0x253c1298c691342 0x7142bc8d3b061e 0x389a11ac23503a2) (w 0x105c3714253861e 0xf6453e8ddb0a6e 0x31542a784f70972 0x52c50c89d10cd6)) (q (w 0x314417482a90212 0xc3c4a7894b03f6 0x232c4a882530386 0x62465981730bd6) (w 0x6f40e2857917c2 0xa0441b43f183a2 0x10ae5de85990dea 0x313421583f11911)))) (q (q (q (w 0x6f411a8253038a 0x8d40b6857903a2 0x7442bc830f129e 0x7464fa877482db) (w 0x2d0211ac309182d 0x1024436425382da 0x109c26a43f18b0e 0x314c3e1442b93f6)) (q (w 0x94e1298dd88af3 0x37da2e8c3531c25 0x164048469f86aa 0x21b66af84d29087) (w 0x1be2457c1930dad 0x62c39c498f949e 0x263c2cb89a18eb2 0x281409d8a4f80aa))) (q (q (w 0xe4c186828f04aa 0x2ade129816d0722 0x2ba63a9818b0e65 0x94c55b8357149d) (w 0xe4c184890a949f 0x1742485c3b30722 0x293c1d9890b06aa 0x64c02a45d182da)) (q (w 0x1563aa87150de2 0x293e1aa83530b95 0x174402a83b31216 0x259a02ac25302da) (w 0x2dea129c4d51092 0x1546ec45d186ae 0x263c0c588ae80ab 0x440ed8c50915f))))) (q (q (q (q (w 0x386470f800b001e 0xc3c4a7857d06a6 0x8b45ab401184b6 0x446ec490b83de) (w 0xc3c0b683950f3a 0xc0c408405580aa 0x26ca583c037156f 0x10aa421c8b71086)) (q (w 0xecc583842b9412 0x1540b6839106b2 0x2cd658784d2960f 0xd641b58b070cf1) (w 0x5b402a85ff0722 0x322c65e8284960f 0x2d5e3b88cd50a4e 0x2adc26988b10b6d))) (q (q (w 0xdc583830d16ae 0x2dee0b680550bfe 0x2dec1ac836b0cf1 0x1542ff8b07061a) (w 0x88c65f4b0782da 0xe541ac836b18d2 0x2c1c187894f0f3a 0x1560b680550bfe)) (q (w 0x1792501c16d1405 0x2c1e1538ccf04aa 0x2f9a5bdc3091bad 0x1f2c27c895792ae) (w 0x1f443e68c530dc6 0x105c5f14c378f86 0x3264246895698ab 0x201c41e87190dea)))) (q (q (q (w 0x166441b49578b32 0xa2461b89571913 0xbb4583827316f6 0x280c0b683930722) (w 0x105c20e4a0380aa 0x1f2c27c841d80fa 0x1f0c3e887cd0dc6 0x326420e8830960f)) (q (w 0x2c1c2cc88070dea 0xe1c65c816d0766 0x322413980551406 0x9cc0b683b3160e) (w 0x15450183871972 0x2a5414f8dd6883b 0xe1c12d8cb9083a 0x179220eca0300aa))) (q (q (w 0x135a583c2a706aa 0x1364204889d16fa 0x119454c85370852 0x1af447b884d12a2) (w 0x13e41d885870d6e 0x1f143e88c530f96 0x26d401046bd8f86 0x12341f8402189ae)) (q (w 0x201c38c8c990042 0x255c6e68599102a 0xdc5bd82610d7a 0xe54583830d05da) (w 0x154501816d083a 0x1adc1348b6687e3 0x842c388850812 0x2ef413084f90762)))))) (q (q (q (q (q (w 0x1f443348c530f96 0x369a134c7c30f8a 0x102461086b7088e 0x98424680210b0e) (w 0x1bd438c8c991062 0x20543c488070f16 0x14e42cc87f71052 0xe5418682ed13d6)) (q (w 0xfc414082691b9a 0xc3417689eb006e 0x5b420e8395160e 0x2c1c6d180551406) (w 0x1540b6841d072a 0xa243bb40219406 0x9a63fc880f155a 0x215c65186930dd5))) (q (q (w 0x10ac3fc880f101a 0xc341d9839504e6 0x31521f8c16d006e 0xa3a20ec6f316a6) (w 0x31fc26a428f91ba 0xa242db84ed0ada 0xdc1c98269051e 0x8402a816d0bfe)) (q (w 0x27fc28d426987e2 0x1b1c38e85550b62 0x371455688ed0b7e 0xdc1f8826906d6) (w 0x5b401085ff00aa 0x30bc435887a8043 0x5b615281de80ab 0x9a63e184870f89)))) (q (q (q (w 0x24ea147c021003d 0x121c5ca43f180f6 0x1cc40c587508857 0x205424388068d27) (w 0x1c7657487128d7b 0x6e40de8841101d 0x88c27f86c68eef 0x374c40582e905ce)) (q (w 0x13fe0dc81bd0206 0x5cc04f81110b0d 0x17bc2ed8ad510ca 0x105c5f386ad0d4a) (w 0x1d543788cab0223 0x44437a48418e2a 0x165c38c8c990eb2 0x165c41b41119082))) (q (q (w 0x21ae2cb883c9083 0x393c088c1111cad 0x345c4abc1c517c2 0xdc147818909fe) (w 0x62c39544ff84e6 0x30540c98012936b 0xa9449f8105131e 0xba4088832d065e)) (q (w 0xecc1118be105ca 0xd4c1ab8e4f1c26 0x13fc35c8391140e 0xece14784dd04e6) (w 0x13fe0c489571301 0x393c4abc2811b3d 0xac427f8d17038a 0xac601b83b3072a))))) (q (q (q (q (w 0x146c1ee89c909a5 0x384c0fa825504be 0xa3c26e838d1a2e 0xac41868309006e) (w 0x97e0a289b284ab 0xece14781031a2e 0x2f8472789570221 0xdc68b8189038a)) (q (w 0x44470a83928223 0xc2418682550766 0x1602088c0370562 0x219404f8583022e) (w 0x2f9c35686a50bb6 0x44400f4255882e 0x20ac14086ec8223 0x338443981da8563))) (q (q (w 0x38b42f28cd11522 0x4461478111054e 0x37621d9cdd31b35 0x38c6bc44ff8222) (w 0x10f43568e370bde 0x7143718bbd17ce 0x1f143a187cd0312 0xdd22f2c01f006e)) (q (w 0xe4418f8a0713da 0x1f2c27c85e4863f 0x4a418f85990f9a 0x1796088828f09fe) (w 0x255e37a8c610bd5 0x205409181c502e2 0x62401b87590116 0x376418f801f0252)))) (q (q (q (w 0x20dc64c87d30e72 0xc7e088828f0bca 0x1d6437a81231595 0x17960c481bd038a) (w 0x38ec53982df1395 0x26063e487c5087a 0x272e24e8cf709ad 0x10f453989c91515)) (q (w 0x26062cc898093ff 0x7c01b828f063e 0x179218fc11109fe 0x27fa2f2c1c512ae) (w 0x1ce440a85e51396 0x20a441b8c990fa6 0x13fc00f8037063e 0x2afa18fc111051e))) (q (q (w 0x1ab22f2c0370386 0x38c5f381931476 0xa2c17486e312af 0x1d0c6ea84f90446) (w 0x9cc3e587030cd2 0x2ab41458ca29407 0x7c2cc8a029477 0xe541c883650d72)) (q (w 0x7c2f28a071b42 0xb45fe89d68bcb 0x324445b884301c2 0x2602421c1c30206) (w 0x1794147801f006e 0x44427f828f063e 0xba44ab86f48bcb 0x1e2c111828b0e32)))))))) (q (q (q (q (q (q (q (w 0x1d641b282730116 0x1ae41c88395140e 0x22de01b88150386 0x21943ac8ad50b0d) (w 0x21b435686a51086 0x97420b807d17ce 0x1e0c1c986f504e6 0xc34720871906d2)) (q (w 0x70c45b82ed0612 0x20a441b8c99102a 0x13fc00f80370bca 0x4446e7828f063e) (w 0xc7e21e84ae8223 0x13fe38a818b0e69 0x7244688c1b0ee9 0x34ec66a851d193a))) (q (q (w 0x388408280fd17ea 0x1dc4139838d0c92 0x444147822706b2 0x32141868dfc851f) (w 0xd64113828f186a 0xc345ab428f8222 0xd6414782350722 0x8d6088899b0222)) (q (w 0xe341d981c5156d 0x19e2147c01f006e 0xe3c642838d861a 0x44411a8227051e) (w 0x17fc1c68390851f 0x4441138235051e 0x13443568bd6851f 0x11bc6e58b0b0502)))) (q (q (q (w 0x12bc08e8bf11ca6 0x2f846758ddf096a 0x3f40fd8ab7038a 0x38745378103020a) (w 0xdc0c4838909e6 0x8d400f8021044e 0xece088828f06ce 0xecc1c68d9b0729)) (q (w 0x444113828f06ce 0x2b4454a4227846a 0xe3621e8cde851f 0x38ac2f58a3b12a5) (w 0x10f471b80e302e6 0x203c3a588570116 0xece1398021006e 0x70c2db854d0719))) (q (q (w 0xa3c14f81290766 0x840c48111071e 0x4a61138235003e 0xe8403e855d04a9) (w 0x1c2c55686eb10ae 0x6e43bb880f1026 0x8ea12ac189037a 0x1b042f7817301c6)) (q (w 0x22c1d0855d0b06 0x204c3a58aad10ae 0x1b1c2aa428f901e 0xe842da8cbb09d6) (w 0x70c72d838c8743 0xc241868255051e 0x8401b812905da 0x4441138235003e))))) (q (q (q (q (w 0x6f411d41298312 0xe3211dc0210206 0x8ec12ac43d157a 0x7c010812906da) (w 0x4a60888227046a 0xe4411dc36d04a9 0x44409482270d72 0x95611a801f0042)) (q (w 0x263c38d819f0db1 0xa24673438d915e 0x1d2c556828f0e16 0x13546108266851f) (w 0x62c45243b38b72 0xe3414485af0e5e 0x15b41d9828e88df 0xdc1c983a109da))) (q (q (w 0xc3436d82ed0bfe 0x84113812904aa 0x1b6c11d8111003e 0x89c0948255061a) (w 0x8d4088801f0042 0x32b42438aac8043 0x166c3e541118bda 0x89e2cd87cc8253)) (q (w 0x20d44008487101d 0x8ee2cd87d0846b 0x357413442559072 0xa3e55b8255090e) (w 0x33821d0c4131489 0xf8425743b3854a 0x270a279c43d09d7 0xaa4592454d87c2)))) (q (q (q (w 0x248a2f2c441122a 0x104c5f145ff81fa 0x1ae618089ee8c93 0x1a143b486890dfa) (w 0x1d12397c1b50db7 0x7a3bbcde51882 0x842638c650e5e 0x20a60d686e48e5f)) (q (w 0x210e0c48b410eed 0x200a397c0210e5e 0x1e043f9882d11f6 0x2a8468c8e4f0b2e) (w 0x7bc4e248af803e 0xb8c0d98215066e 0xa9407c813d15fe 0x234606989a2916f))) (q (q (w 0x23ee1358d8b04e1 0x23ec30988c71901 0x8dc46882e303f6 0x22dc7278147067a) (w 0x7c1528021115e 0x22be2638c650e5e 0x6243bb813d15fd 0x1cbe010872f115e)) (q (w 0x219444f8e030b0d 0x133c341867b0c76 0x393c7238843115f 0x376439782ed003e) (w 0x1cbe2638c650042 0x210e3df81af0e05 0x22de15388ff13f1 0x29fc36d8b170211)))))) (q (q (q (q (q (w 0x3194010801f116e 0x37a247dc72f098e 0x4e46de8c8114ba 0x8e42638c650286) (w 0x368c598811d003e 0x12ca48ac02111f6 0x381c64049238886 0x245436d8923027e)) (q (w 0x8411c801f1b46 0x131c632872f11f6 0x24560d98afe91f7 0x2c5c22981af0ed1) (w 0x114e3bb88b701f2 0x39224a9c1431661 0x1ddc0c4895313ce 0x23ec39784531086))) (q (q (w 0x2864085472f8042 0x5241f0824313aa 0xa9407e89e48217 0x7c08586da91f7) (w 0x125c6bb8e048217 0x1cbc01088fb0216 0x40c56489248217 0x42c0c4877712af)) (q (w 0x42e397802111f6 0x1bf24c0c8730db5 0x7c4c0849710e6 0x131c08584530bca) (w 0x1b6a085c72f0042 0x131c21e85e509d6 0x7c3978dd90042 0x279c4ab44538216)))) (q (q (q (w 0x8422981890eee 0x42e0858e4b0e5e 0x1462229c9f50d11 0x1c1228cc2a511fe) (w 0xd846ce45e5892e 0x2cc43b4472f8672 0x1da247fc9b101f2 0x21f43eb49579666)) (q (w 0x23fc3a2895701fa 0x1f5a43ec01f0e0a 0x1f8c4ab88fb0656 0x1f7c27c887d116e) (w 0xd32195c705092e 0x1ddc39289b106c6 0x1c1419581890346 0x1cbc11f8d9c8657))) (q (q (w 0x42c010832a847f 0x66c18086d48657 0x22ba397c4f913de 0x1cbc38888870602) (w 0x22a42f381728e5f 0x1be413f84130116 0x221e28e85ba90fb 0xa3418d822f0165)) (q (w 0x23440c382e30396 0x9ac26781fb0812 0x18e40398871118e 0x1cbc1c189790c62) (w 0x90411b833f06c6 0xa9419e8295066e 0x131c0108b330db6 0x7c195827f0216))))) (q (q (q (q (w 0x5240a386da85c7 0xb8e00f802105c6 0x131c632810310f9 0x25d236dc0e3092e) (w 0x2e040e7472f867e 0x61c0c0808d00b6 0x101449888a890fb 0x21f437c84130116)) (q (w 0x11e41d6849704fe 0x52423e84c718ca 0x319447d86fd0db6 0x131c01082e3092e) (w 0xb8e195801f0216 0x1ddc37b83631741 0xb8c0c481a9035e 0xb8e195810b0042))) (q (q (w 0xcae11b833f12f1 0x77236dc33d066e 0x21f619c8337054a 0x4de0a081370e35) (w 0x22a625a85110b65 0x23fe18088e30aba 0x1c4a446c88d0705 0xcf411a833f11fe)) (q (w 0x1a2415288fb10fa 0x1f8408584c71666 0x1a22085c2e30042 0x42c47fc149028e) (w 0x841718de305c6 0xb8e54085368217 0xb8a4abc59b0fc5 0x25d627c827f0826)))) (q (q (q (w 0x1c124c0c3d91ca1 0x29543f148299052 0x1c1443a82ed0b36 0x843b487bf0826) (w 0x12e422187e2931f 0x16345f583d90b36 0x1efc00f898f0bca 0x1dda4c7c0210ed2)) (q (w 0x1da44c7818915fe 0x2cc408580210fbe 0x266e4ba801e931f 0x125c11c85ff0df9) (w 0x844cd847d090e 0x166c491882c9337 0x42c4cd87cb0d0a 0x37ca4cdc98f1662))) (q (q (w 0x2bfc38d8aff15ca 0x6a40ce81af0dfa 0x2cc44c7899b0312 0x394182498f8216) (w 0x17c40b889910c52 0x9ec13b85ef03ca 0xb8c53086830576 0x104c2678ab9115e)) (q (w 0x13e43b387db0faa 0x50c3a285e50fbe 0x39608e801f05a6 0x11f424384750471) (w 0x15742098ab883cb 0x7942cd87e30aae 0x1da406a80cf01ae 0x1f7c27c87bf01ca))))))) (q (q (q (q (q (q (w 0x1c940d1870481cb 0xaee0728777025a 0x4fc09a8db50e89 0x39607282bb0ed2) (w 0x8400f810b12ea 0x22c0b842bb931e 0xe0c182c6310bce 0xaec3a889410bcb)) (q (w 0x4e40a1827f023a 0x8400f810b01ca 0x13cc70642bb931e 0x121c24b823909e7) (w 0xaee010810b0576 0x1d422f8c0cf0df9 0x1a1409f8b871302 0x1a1a314c01f12ea))) (q (q (w 0x35c21e87650b36 0x125c11c85f103ca 0x39415d8629090e 0xaee010810b131e) (w 0x1c6a2f8c12d0ded 0x1a822f8c5f10272 0x1c6a314c131027e 0x17c43148675026a)) (q (w 0xaec0d4819d035e 0x42c010898f01ca 0x19dc47b8b3e81cb 0x102c25e8d8e8577) (w 0x1df42f288790996 0x19dc1a0881b0fe2 0x17c604581710bce 0xbec2f884f30469)))) (q (q (q (w 0x19dc1c08d270926 0x22c0b885e70c62 0x4e43a987330682 0x131c598811d0286) (w 0x1f3401087e1003e 0x20ca279c10b01ca 0x1a243e6859b1246 0x18a628785b88be3)) (q (w 0x15741a0889311c5 0x20cc09a85570e66 0x33c06b81e50b36 0x13cc34485f101aa) (w 0x42c3e680210fc2 0x3244229410b81ca 0x67439986ef0ea6 0x42c0c481a90362))) (q (q (w 0x39601080e50fc2 0x1c42085c4370aad 0x7ac18d41e581d6 0x2a72229cd8703ce) (w 0x30b434085c71632 0x24c446380830762 0xe0c10386310c72 0x1e8c13f86db111a)) (q (w 0x201441787f50f0a 0xcf411b86a9016e 0x1aa443e82a5067e 0x20d401087e51662) (w 0x248c12a420781ca 0x39459886a9040e 0x2ccc2a68254840f 0x23ec67a825489e7))))) (q (q (q (q (w 0x39410384f30d52 0x51c0a486a8840f 0xc1a279c20701ca 0x9fc0458be30cb6) (w 0x104c1d883a90f46 0x208c3c282d3100a 0x1d5c39b831f105e 0x20d403081430272)) (q (w 0x179209cc0210fca 0x843f287a304fe 0x4d43ab87370682 0x95409c86a9125e) (w 0x81c08e84f30fa2 0x8407287e5106a 0x32444fa86a88273 0x67439b86f30eae))) (q (q (w 0x4e40c481a90362 0x39601080e50fca 0x12d209cc0730159 0x18e45e887d00c6) (w 0x2eea103c0d91545 0x5341b943078d9a 0x17961628b8489e7 0x17c6646859918b9)) (q (w 0x1a163f384c30e49 0x1b3606a80d70ab5 0x31323d1c429095d 0x6bc36a487d8116) (w 0x10bc4b741b18362 0x28941b985b6885f 0x2f644e983729127 0x1d4c35c86f8915f)))) (q (q (q (w 0x42e2b6810a91f7 0x1a8c35b85ad06fd 0x16b634b884d0c76 0x259a497c13f15b1) (w 0x2ea21fac3a707ea 0xf241dd496f81fa 0x227c13f88de8793 0x260621f89a292eb)) (q (w 0x2c3a4c7c27f0a65 0x264624f89c907f2 0xb644cdc9bd1a59 0x5141a649b1840a) (w 0x27160d286d4937b 0x29ca4ebc10115d9 0x1db44f3c9c9087a 0x1b5a501c49911da))) (q (q (w 0x1bda503c1a10356 0x6ac38949c5938a 0x18ec3644a3b8dde 0x2cc12e807094bb) (w 0x6ac00940ad815a 0xc5c4a740138dfa 0x358212ec1f703e2 0x134a540c567178e)) (q (w 0xf142384a9d837a 0xe544b283929543 0x33606680e092cb 0x2752551c1411421) (w 0x146a55fca7b04ae 0x281c4e24ac984ae 0x1c0c0d08722938b 0x2b464bd87a89597)))))) (q (q (q (q (q (w 0x16343ef8cef0f51 0xa423c4ad58e8a 0x16643f3402d805a 0x2ba6074871895b3) (w 0x2bb60cc818f0dad 0x1da583c07b0de9 0x1b8c14380e905e2 0x70c0e087bf0e06)) (q (w 0x339c3a540778312 0x1d1258bcca50e16 0x2c9639287050316 0x2e92598c1950ded) (w 0x3a44284b418202 0x6ac3754b539a1a 0x1dd20d8c1b10e16 0x65436a4b57835e))) (q (q (w 0x2dee21184d696cf 0x33e2362c0d10d89 0x30625c0c19701d2 0x2cc24f1c31513c6) (w 0x342c3a54b31831e 0x1d4a3bbc7770fb2 0x4144294b858826 0x2e5613f837e90a7)) (q (w 0x20a60d888290fb1 0x1d425bdc1c516f5 0x228c3f04ba99532 0x2f1e5b283849147) (w 0x1b525ebc28b1831 0x6840d286fd1546 0x4dc5088a069547 0x59c55186f70d42)))) (q (q (q (w 0x1be40d0871a826f 0x61404789c4940f 0x4de5da81370202 0x281e5928b31140d) (w 0x1b82551c4171609 0x2aa592c6ed040a 0x210c3e24b31845e 0x14b65b2852c97eb)) (q (w 0x35e260ac9f50df9 0x231c6164c1b81d2 0x27de17989f6986f 0xe4c1c889ed0631) (w 0x20ac10287b68633 0x1c0a629c27f13db 0x23ac6bc4c61832e 0x108c0dd84d691d7))) (q (q (w 0x31fe1438aa289af 0x346420b807d0c29 0x23aa642c7e10dca 0x62409b4c8981d2) (w 0x2fa626c8be8826f 0x322e07482f711d5 0x388a64dc22b0089 0x17c6674c9d9976)) (q (w 0x213c6844ca595e2 0x2b6e1808ada9957 0x3412656c33f117d 0x266c3a04caf86c2) (w 0x1ad4232499b9706 0x32ce102896c8d6b 0x5ca479c8f308d5 0x8144754cb99272))))) (q (q (q (q (w 0x1eb467787fe99ab 0x348c3744cdf8e92 0x1ec65c8be299c3 0x200c419882d1986) (w 0x5ca65cc7550de2 0x33be2f78ce780f6 0x33e624884950c8d 0x133a18bc2cb062d)) (q (w 0x10341ed4d0b9192 0x34b60718ce69a47 0xba269dc3590021 0x1ab40fd85ef1a5a) (w 0x34b60458be70c2a 0x14d2427c84f02e1 0x19dc35184cd07de 0x72c05544198832))) (q (q (w 0x357e04584049abb 0x296a6b4c41f013d 0x2f042834d779272 0x35566aa83849b03) (w 0x5ca665c13b1995 0x362e03c8d679ace 0x2eba6c7c1af0e29 0x2f4026801d0432)) (q (w 0x5cc0b8826f04da 0x2ebe15c85ef120a 0x2f400e804d0b8d 0x35e40b8826f04da) (w 0x7604585e710e2 0x60205ecd0b12b5 0xe0a6cdc12f0366 0x2ebe31d8385175e)))) (q (q (q (w 0x365a6cacd9504dd 0x1a1a6cbc63b120a 0x172a6cec08f011a 0xda41b281591352) (w 0x6246ce8a529353 0x367e38a81ad0de2 0x36860ad80a31a05 0xd5c6d2c36d1bb1)) (q (w 0x32406781831b42 0x1c540d686f11b3e 0x3266c787e30312 0x32439a81a30e29) (w 0x1d540cb87148193 0x36740c240c98192 0x1bc439a81810256 0x65c0d681a30eaa))) (q (q (w 0x3260c480c90e2a 0x5926cfc3571bb1 0x11741c984d50152 0x204426984d51842) (w 0x2a641081890192 0xd944d4822f0b95 0x2eaa054c1890152 0x308404a845d1b4a)) (q (w 0x20840c484d309aa 0x256405480c91022 0x62426989d10042 0x208406488110f0e) (w 0x20440c484d4812b 0x367c43640a98192 0x3084052845d11aa 0x208426980950152))))))))) (q (q (q (q (q (q (q (q (w 0x2560c480c91022 0x1e640b2cc431bb1 0x6242698c2108aa 0x135441080c91022) (w 0x3244088189012a 0xfec09882cc812b 0x20440c489c90932 0x1c540c987550192)) (q (w 0x25437888210152 0x1dec0988b9890db 0x6244fd84a908ba 0x64c3aa80c91022) (w 0x1bc405483cb0e2a 0x27523bdc86d012a 0x3845fe8369132a 0xfec166812b025e))) (q (q (w 0x274425183f307f2 0x32440881891a9a 0x2a438a81930eaa 0x1dec04a86f11042) (w 0x324408818909a6 0x3860c484d2812b 0x37623bdc0c91022 0x30843bd845512fe)) (q (w 0x1d5406488111042 0x1cd40cf86f109fe 0x2a42cf8715012a 0x1c46ce8b308153) (w 0xa2c4be892f072a 0x16dc1b383590cf2 0x308421084d308b6 0x32440881891042)))) (q (q (q (w 0x1cd40cf86f11c02 0x25427f87550e2a 0x624054883b09aa 0x2dba04ac0c91022) (w 0xfe44ea40a98282 0x10860698d9c87f3 0x308422a81310965 0x1bc439a84d309aa)) (q (w 0x6540d581a10eaa 0x204404a87e30e2a 0x25641081890192 0xdb45188adb0fc5) (w 0x1c5441c8803067e 0x116c25184990b6e 0x28c423d88028193 0x17bc38a80e3012a))) (q (q (w 0x298452c8683075a 0x3244088413099e 0x47409887551066 0x25425784b307b2) (w 0x32622a816508fa 0x33c2037c1b300dd 0x12d41ec8b591c9a 0x8dc37887a104fa)) (q (w 0x2e8419c88110366 0x34dc3f1812f1a62 0x366c210818289ff 0x7a210c12f0366) (w 0x1a0c31d838304fa 0x1dee3788e4d099e 0x1dec40881b70599 0x59425a842100ae))))) (q (q (q (q (w 0x25427f833f06c6 0x34dc3f1812f08fa 0xd7c27f40578192 0x1bc0af405780ae) (w 0x142c2dc406f82c6 0x5962098d0a82c7 0x1c5440888391a4e 0x11f441089c90936)) (q (w 0x20445ee8bea89ff 0x13fc22280d3139e 0x58c19f836d0fc6 0xf7442484b31066) (w 0x37645e8813107b2 0x11f404a882100ae 0x394400f40578192 0xf6423e80951066))) (q (q (w 0x204402b81638eaa 0x1dee28b833c89ff 0x24ec436c3b11059 0x2356378847d00f6) (w 0x2194318820b13b5 0x82e18085e90bce 0x13540e088d50e29 0x1d5404a880309fe)) (q (w 0x324410884900ae 0x23566bc801e89ff 0x2042497c3dd0935 0x13fc1ee89c902c6) (w 0x37620b1c0571042 0x1ae441644ff9992 0x11f438a883312b3 0x26a629285b8932b)))) (q (q (q (w 0x9bc1c28d910705 0x17ac2f386110c62 0x9fc0458171116a 0x2cc60b18cc895b7) (w 0x1ee45b7c0e910fd 0x20cc38a88110042 0x1e8429289c90936 0x254410836d0b72)) (q (w 0x13fc02b875508fa 0x15e064816312ce 0x208424d89951071 0x265429289d4932b) (w 0x1f8c30087a1048a 0x13fc598896700ae 0x30a404a80c902c6 0x149455f85b880af))) (q (q (w 0x12bc25a84350756 0x134440840c99042 0x1cba0b1c4090826 0xfa432385bb003a) (w 0x14dc29a83bf0a3a 0x115c0b18d5f0806 0x1ab432e844708aa 0x9fc04a808b175e)) (q (w 0xefe40f87f30f02 0x275411b8af51169 0x13fe28e83d9012a 0x9b40b883290c39) (w 0x1a8c48285ef003a 0x1fcc27f85350d5a 0x13fe20180950f02 0x221a397c4131269)))))) (q (q (q (q (q (w 0x25441c18d85067e 0x133c341867d0c76 0x363c443c41304fe 0x159430d829a926b) (w 0x11f422d89348acb 0x35ec0dd87548c37 0x1024661809509aa 0x18dc2f389510a6a)) (q (w 0xcfc180837f0c62 0x200c41c87150a3a 0x27242518b0f0b6e 0x208413f861b1022) (w 0xdfe419845b074e 0x185a30dc34f1a11 0x2174588459d8b3a 0x17a44678cfe90bb))) (q (q (w 0x212e140884a926b 0x1c124cac93918a9 0x22542014abf81d6 0x2c4618882e695eb) (w 0x5d2598c8830bf5 0x2eae55f8ba191e6 0x1c625eec2c70b6d 0x2f3c2224bfd832a)) (q (w 0x9e01380ae9a63 0xce26c7cb5d15f1 0x3443554d9186c2 0x233646682709b3f) (w 0x368638280ef0f51 0x1352568cb6515a1 0x35ea6d2c1bb1842 0x22c00f4daf832a)))) (q (q (q (w 0x36f60e084d29b6b 0x19726e0c1bb09a5 0x6dc2694cef99de 0xf6408e86589b8f) (w 0x101a6e5c4af0966 0x23c4465846b1606 0x1e5c07a85e90bd6 0x134420484029b9b)) (q (w 0x6544734ddb9196 0x2d742c94ddd81d2 0x6545a94ddf8ae6 0x1234075846696a7) (w 0x37a60ca8a309bcf 0xd2c10c80691131 0x9bc04e85350572 0x1a8c30d889f0706))) (q (q (w 0x24c431d89050bb6 0x1c22034c1a50cba 0x25f446141a5833e 0x8455a830f167a) (w 0x1d44b58d510e92 0xd4c4de434b8312 0x35460c4834b12d7 0x62c394813b12d1)) (q (w 0xe443848d510e92 0x35460c4834b06a6 0x284404788d11185 0x62c3a48d211366) (w 0xd5c39481a30ff2 0x17b414587090726 0x6241a58d1d1aa2 0x230c04780aa91a3))))) (q (q (q (q (w 0x23440a0813d00e2 0x62c3fc874913f6 0x8bc39487090346 0x30641c9839506ae) (w 0x34746a885ed0516 0x1f5a09ec1890696 0x14b21a5c13d1a86 0x1eb43ca833f13e2)) (q (w 0x274413f88c316d2 0x1e54039808f155e 0x28446cd878709a6 0x20040c487fd1716) (w 0x1ca409e87d70472 0x4f43eb888f0696 0x14b4097888e8a5b 0x1ca409e87d70472))) (q (q (w 0x4f43eb8d350696 0xd2e1ab8338827b 0x14b609e8d530ff1 0x223e0978d071715) (w 0x223c03a879d0041 0x1f5c29681930e92 0x67c39481890356 0x234609e86e90e12)) (q (w 0x23446a2830d191d 0x223c03a8aaf030a 0x64c3eb87290e92 0x1c38481ab033e) (w 0x14b409e86e90312 0x135463182cc911f 0x230c5ef805900a6 0x1c240cf87291922)))) (q (q (q (w 0x223c296813d0dd2 0x35243a4452d8312 0x14b609e86e90a5a 0x1d22461c1a50e51) (w 0x67c0c987291c36 0x1ff418987091b76 0x14b403a813d0dd2 0x6241c983910456)) (q (w 0x62429689f291a3 0x37c08648d191a2 0x64c69787490302 0x23440d287090e52) (w 0x223c09e86e90312 0x230a06fc52d00ea 0x14b403a80df06ae 0x1ba469f813d0dd2))) (q (q (w 0x21840b840df827a 0x296052815c827b 0x36ca0aec2c71941 0xd542f641a58626) (w 0xc5c2ca452d86a6 0x23f453c43178b1e 0x1c243d687491336 0x227c0458b7290c3)) (q (w 0x9fc6ee488f84fe 0x234629683909187 0x1c2447380e31241 0x9fc0398b7381be) (w 0x1d43ca87ad040a 0x241431389dc97bf 0x1474536880693bb 0x1ab426685350986))))))) (q (q (q (q (q (q (w 0xa0420f89dd0d06 0x1ca407181b90dd2 0x51461381870306 0xa2c46849dd81be) (w 0x2f7c4ee87d691a3 0x1e543d6820500ea 0x78c14d49dd80e6 0x21c44708d2b05aa)) (q (w 0x78e13f889f0c62 0xe5214dc8c30e11 0x22c3a448d191a2 0x23424eec79513ba) (w 0x5146904bdf838a 0x1cc3ca8bdf19c2 0x38c47387089943 0x182c30c81e29a57))) (q (q (w 0x2dcc67041e38b8a 0x182e3eb827f00e6 0x37c0dd8d2b0309 0x186414d87488c33) (w 0x32843eb827f0c16 0x1d403989dd0ff2 0xa6e3ca87ad040a 0x37c3eb897712e9)) (q (w 0x182e3ca87ad040a 0x30d440384c31701 0x1c244cd8cdf04e6 0x6e40df87490e52) (w 0x182c5ef88d10ff2 0x1e543d680df00ea 0xf0c01d460b8536 0x107c6b486150442)))) (q (q (q (w 0xa0413786130bb2 0x37c4cd8cde8077 0x1e5430586e90502 0x97c3eb46198536) (w 0x1e5406f8709159e 0x175432348d181c6 0xf0c089844f0076 0x284c30a84cd002e)) (q (w 0x1fe420f84191ad2 0x37c3f487fb11a2 0x18c430988c70bb2 0x1ba4140826f10e2) (w 0x28aa00bc795040a 0x27411083c3089e 0x284c30a8535099a 0x176420f84191ad2))) (q (q (w 0x21c43518613118e 0x274201dc28104de 0x20140a285951432 0x1ff430a84f709f2) (w 0xec3fc8281040a 0x1dbc3f480df040a 0xb6c15984170ff6 0x233c30c801705b2)) (q (w 0x1ba4140826f0c1e 0x1d4102829b0c16 0x22ea00bc7950f5a 0x5c3ff403b828a) (w 0x27606c82ae802f 0x26ba110c41f0999 0x9ac16a82370522 0x9fc3d687ff040a))))) (q (q (q (q (w 0x227c31888e110e2 0x37c3ca801705da 0x26c43d6429b80ea 0xbb444f863111c2) (w 0xa6c06f8795002e 0x266c475429b8ffe 0x37c3ff82050787 0x5c17687950f5a)) (q (w 0x2fe4374441982ce 0x37c0de81b90ff2 0x27cc16589b68bb3 0xbb43ff85d90c17) (w 0x2014384807506b2 0x9cc14086ae8bb3 0x1d242ec80168c27 0x176614d87d70832))) (q (q (w 0xd6460782411b1d 0xc5418985ed00ea 0x186412c88bc8c33 0x176418a83130bda) (w 0x1f5c1ac84190e92 0x96600b80750536 0x51409d88610e51 0x281419a811d0522)) (q (w 0xa6e03a801705da 0x1eb406f83c30e91 0xa4451f899a8787 0x183c46782d505b2) (w 0xbb43ca87ad04d6 0x106660f8075002e 0x13e461785a10b05 0x238440289510d6e)))) (q (q (q (w 0x1ffc16a83150c46 0x2d7414d82910bda 0x5c17687ad066a 0x307c03a8259100e) (w 0xf0a14dc419046e 0x1e5460f829b0c26 0x160a14dc01705da 0x222435b84f1057a)) (q (w 0x266a15ec62311c2 0xaf416c80e3165e 0x1fec2cb87ff09f2 0x201c17687ad0ede) (w 0x3064402821704b2 0xe1c03a852d0712 0x266a15ec0170536 0xb6403980e3030a))) (q (q (w 0x1ab4482862704de 0x9dc29087ff185e 0xbb43ca87ad057a 0x30644028259100e) (w 0xe1c03a852d0712 0x1eb44f880170536 0x640f1429b8f2a 0xb5416c8049017e)) (q (w 0x238460f897504d6 0x227c318859710e2 0x201c14d87d704fe 0x1e5400b82ed04b2) (w 0x1eb406f87e90ede 0x1a6a00bc075063a 0x291c2da40758a3a 0x4ec57041e386ba)))))) (q (q (q (q (q (w 0x5c400425986c6 0x1eec4c587b4802f 0x10fc21e82ae8537 0xb562cb87bc857b) (w 0xe4c1c8822b1b75 0xf0e24484ce8713 0x2c8220cc59b0f4d 0x11941cf842d1636)) (q (w 0x19dc49888f71b4e 0x280a1cfc3b1099e 0x30f4259442d893a 0x3ac5d04521895e) (w 0x16d6246893a8a5b 0x1c4a2ecc8510701 0x414344460f832a 0xbcc3df461381fa))) (q (q (w 0x37943ec46198fa2 0x2a412189548c8f 0x9ae13f826a8d5f 0xc3c3ce80110729) (w 0x11ac22484308023 0x17346c2472988d2 0xe0c19088968b9b 0x25e23b7c63b120a)) (q (w 0xe0a191c8b50646 0xc8c1908329109e 0x14c03847958116 0x1e52059c0b3016a) (w 0xc8465547ad84fe 0x1fe613f832302e2 0x296a3fecaf50a69 0x2c741f387a10116)))) (q (q (q (w 0x1fcc53086610922 0x17ac465859f103e 0x104c330c09502de 0xef41db871515c6) (w 0x53441084350756 0x204408e88330a4a 0x2fb2427c05709a6 0x104c41948519042)) (q (w 0x3ac521846690c3 0x131c214871518ce 0x100c4c1846691a3 0x133c33b893111ee) (w 0x2184468875518ce 0xf644018095098e 0x376462184b50852 0x6dc2108b9890c3))) (q (q (w 0x339c6ed85ea8843 0x1bc403d871501d6 0x22ea468c057012a 0x10843aa88d10382) (w 0xeac22c88611022 0x12d462183d907ba 0x200c4108dd9036a 0x1f8c3d687a08843)) (q (w 0x16dc12c836d0f9e 0x214422b8833012a 0x26a41d542598842 0x11662e68d088843) (w 0x2f442e6c50b0b65 0x214422b82590eaa 0x70c3f142598966 0x58c33087ad1022))))) (q (q (q (q (w 0x1e8423c871501c6 0xeac42783bd076e 0x20840a68457134e 0x2e1c02b87cf012a) (w 0x4745e88755095e 0x27544198525096a 0x20cc1df87a082c7 0x5543f1884f088a)) (q (w 0x27540b185b706da 0x1a1c25a8bd10eaa 0x9120b1c4af170e 0x2a120b1c1630c02) (w 0x1f8a1dfc057095a 0x142c3d685b906da 0x20cc3e780950f42 0x404427c7550cc3))) (q (q (w 0x12cc4b083b708f2 0xf7402b8821077e 0x10fc259405782c6 0x15e02b8687026a) (w 0x34c40c081b30121 0x240b186610eaa 0x9641d2844501a6 0x213a02bc4b300ae)) (q (w 0x15e0b180570262 0x58e0ca820b1bd1 0x21da12cca3d0849 0xefe7068de10602) (w 0xf642098db50ff9 0x1f3428e8273095e 0x10863e484208cc3 0x16e42db8457150d)))) (q (q (q (w 0x108602b859b0842 0x2d222bc50b0969 0x13942128ceb007a 0x19861d384c70cc2) (w 0x37b412a81631c19 0x198455b89c913a2 0x1f24256845f08fa 0x37cc469811d074e)) (q (w 0x38320b1c4570262 0xa3c55b819d15ae 0x10d426982311bda 0x58c257842908aa) (w 0x55c0aa81591be6 0x16c422b811d0262 0x55e1b7859f1182 0x1f34212813917d5))) (q (q (w 0xe9c2728ceb007a 0xa3a09cc19d098e 0x131c09c847d150a 0x2ada09cc4af07b2) (w 0x37cc6588139166a 0x234c098815502b2 0xdbc2cf88c1023a 0xe9c3e481570dbe)) (q (w 0x4e465884b28273 0x15c2cd842102ae 0xf7412289d48273 0xdc409c83ab0a4a) (w 0x15c2cd87c90842 0x167c56d87cc8273 0x55e00f87630f8e 0x37cc5048ab7033a)))))))) (q (q (q (q (q (q (w 0x5340988155023a 0x166c2cf88c10272 0x5340ab415580ae 0x4e45048ab7033a) (w 0x15c2cd859f1182 0x5640c4815682b3 0x166c2cf88c1029a 0x35040b9415780ae)) (q (w 0x18c44cf85e70532 0x166c68680e905e2 0x35045f54159832a 0x2adc22287cd016e) (w 0x2a3423e84a50942 0x38340ca81590f4e 0x1d8c3e08b0b0a0a 0x21e20acc3a50b36))) (q (q (w 0x38346f08d271192 0x5640ab416384aa 0x230419f8139029a 0xf64259836f0b3e) (w 0x15c2cd8155096a 0xb4080803482af 0x1041db849b173e 0xe8c3e48765088a)) (q (w 0x217431e4041874a 0x165455b87a705da 0x34220accdc7151a 0x1f3442184131a16) (w 0x56423e84a5156e 0x37b42828e0d003e 0xe945858041087e 0x167c460836d067e)))) (q (q (q (w 0x12cc0ab8df30852 0x166c09c836f02aa 0x4c4037404180ae 0x95420983be80df) (w 0x10602085b882ab 0x843d38b6f003d 0x5543df4157832e 0x38340cb8de102ae)) (q (w 0x157402b859b0f9a 0x15dc168806f1be6 0xe9430080410b62 0x370a0aac1390746) (w 0xe1431a815790ca 0x33ac3df82870602 0x28240e081890386 0x9547068155156e))) (q (q (w 0x15c2cd87cd0272 0x1dc3d341558aba 0x27440db8a8d1be6 0x14141d187c91412) (w 0x56613f801e80ef 0xbb418a87bf1aaa 0x166c0cb87cd0b2a 0x2adc2098e0d0a0a)) (q (w 0x18042b9867900ee 0x1f3409c85b102aa 0x1de02b859b0082 0xe9403b84a114d1) (w 0x1de09c804102aa 0x4c403780cd0965 0x18041d180771be6 0x1042d88139074a))))) (q (q (q (q (w 0x2c72037c1550ae6 0x2b140b1855f07d6 0x166c3e087c71bc2 0xc041c0863510ca) (w 0x1de706819504aa 0x33ac268828717a9 0x2adc50481c1093a 0xe0431b895100ee)) (q (w 0x53450f82550602 0x29a47068195077a 0x167c19f88c106de 0x1f3428e8139074a) (w 0x1bc02b859b0082 0x282202bc06f0b6e 0x142c5e8406f836e 0x10602080571be6))) (q (q (w 0x13fa02bc2f10399 0x1e040458baf0cba 0x1de04a881f0fe6 0x14d2066c2f31311) (w 0xe2209cc383135a 0x2d320aac391057e 0x22d20b1c2f1032a 0x1b6c19a811d046e)) (q (w 0xcfc6558170839b 0x9fc36d81cd023a 0x104c13f8d54839b 0x95627c8986848b) (w 0x223c329805107b5 0xb4600e8cfb081a 0x252a19acd2319f5 0x237c4ad436f80f2)))) (q (q (q (w 0x357a1b8c27d00f2 0xe14318893105a2 0xcb42dd42d184fe 0x1a5c360853a865b) (w 0x3d44798796877f 0x1c41ee89d487d7 0x68c38c426584ca 0x3372206c8150e72)) (q (w 0x36c28383a507a2 0x2f2a210c29d054e 0x1c4222bc3b1032e 0x1d4422fc80d032e) (w 0x1ddc666839489cb 0x164a27fc189162e 0x14ee660844508aa 0x25440558d1917c9))) (q (q (w 0x5bc72785eb04ca 0x7b411681cb127e 0x323c07180370842 0x3fc4a784ff0046) (w 0x47462180db09ee 0xa7429d84b30666 0x5b408282a7054a 0x269c2e6426585be)) (q (w 0x16da199c4b3096a 0xccc19785b91a9e 0xa9415382650667 0x345a132c16d020a) (w 0xa941998265054e 0x7c0b68105054e 0xcce54385b884cb 0xe3c29d832f0965)))))) (q (q (q (q (q (w 0xa7416f8105186a 0x13fe153816d054a 0x157e153890b0841 0xcca2e6c4ff05be) (w 0xa942e685b7134e 0x34ec0b68105054e 0x704680433389fe 0x336c26844ff8f0e)) (q (w 0x253c4e880ed0756 0xfcc1fc45cd965a 0x5b40828b2c87f3 0x163432c463d854e) (w 0x12bc13f811d07b2 0x14ec00f8e4f0966 0xeac51e8a07054a 0x108428284d10812))) (q (q (w 0x41419985cd01b6 0x2744153829d01fe 0xb7c132894f0c7a 0x9fc3a2466182da) (w 0x7c33086c18ea6 0x19860b680ff0666 0x5b408285cd1c9d 0x1b6e16f8265054e)) (q (w 0x24fc6a38afb1af9 0x1b6c29b86ad0bde 0x281c26884090cc2 0x18f44e883ab147a) (w 0x14ec21084f70a0a 0xa9415385cd01b6 0x9944a78105053a 0x5b407f833305be)))) (q (q (q (w 0x20dc13f87e681b7 0x36e59980da84cb 0xb7e6bc893919f5 0xcce6ac8ca3101d) (w 0xba2210c363140d 0xa9c36383110836 0x20c229dc0db053a 0x18f63e585cd8b32)) (q (w 0x19861118c9b18d1 0x16fa36dc4170809 0x11a23e4c22512d2 0x213e244884381de) (w 0x463ce83590021 0xdba428c9d10b29 0xdbe371874316aa 0x21761ca822315ed))) (q (q (w 0x19aa1b7cbbd06dd 0x250a335c56700ce 0x334a430c36b0512 0x70c1ba4879837a) (w 0x7bc111885d071e 0xfda186c30d03da 0x352c0d28c5107a2 0x2d1c1c8485d853e)) (q (w 0x157c6e443098612 0xba22afc30f1286 0xc3c62888c181b6 0xcc01889f89193) (w 0x1f2465d891691a3 0x8941538a0104ae 0x2da40ee47c9858e 0x379468948d3999e))))) (q (w 0xbac3e48af091bf 0x22da3e4c2a705ce 0x146a479c00914fe 0x2b5c3eb45b18b62) (w 0x485c7450e0a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073927),(7,1026919682631073931),(8,1121502422638190752),(9,5387097863744825860129),(11,14362787926),(13,100957333674372041076719688),(14,1022662087549966119252370128927),(15,46),(16,16644579511),(19,62871485216815312027091079),(22,118761685377159),(23,68915671629080378624761991),(27,106115153797167),(29,1026944422649266335),(32,1139543759115231370),(33,954875282531164297),(34,1139547611231355057),(42,36574286196933771584536624),(43,19647073926776208520060942),(49,6936818045461095202950),(50,16616688715103144019930474951534026758),(51,16980541645),(52,455997149047937053395895111328681188007950),(55,123708548309149),(58,1139544859096866925),(59,4908650167672002200404707170967583),(73,10604380303),(74,16241279009),(77,1121530463943147702),(78,1089987120515678387),(82,63172277740117775260721295),(84,102816283877515),(86,515044717463179285298995609736),(88,109413756493959),(89,515044718053547161499015979144),(94,240186966941167111731060932625),(97,282270278373146871828672757766),(98,16912957464),(100,76473487332688697566494834),(102,36572404367797585294180384),(109,1121499123834839191),(110,4464580488031405129753),(111,14362001441),(112,15101263905),(114,136351723864161),(118,139104932790485),(131,819742004003135622),(133,1139544310817661106),(136,74961665921321318558793817),(143,123615100178952994481725446),(146,123615100291544634567647238),(147,122105197422654854925770786),(148,12483190886),(153,8264983604474263158880),(155,68010010295535138146623521),(156,911220592314170504699485487136),(158,19647110820264355939172366),(165,837756402579759239),(169,1121521114201645228),(170,8412584595705744941216),(171,15533275505033396830264),(172,7583834161),(174,136904768463029),(177,2398324455051618361358),(178,1445717609303179296),(182,842273747645841542),(198,15101263953),(200,10335936651),(205,34155991763778151293124625),(210,1121529913448865973),(211,85771571437601),(216,123154966519841),(218,16913416331),(230,463043376060961994285355622414),(232,67705712670180088998838368),(237,91819019944070),(238,94018043199622),(239,98416089710726),(240,124804368777350),(241,1139540460647653546),(242,56080931741719),(243,92918531571846),(244,95117554827398),(245,99515601338502),(252,23757471843),(257,247607957310063223079140941863),(259,116010826260627),(261,86749762154834328348262425),(262,1121529363223486669),(263,10847144912192706764806),(265,12215189671),(266,11275657350),(269,7302553858654636807934968194465862),(272,12987016787981905428497),(275,12483190896),(280,136905573990569),(281,1508763056686546982),(282,1117015867252408409),(284,117660630597718),(285,136351925076083),(286,1342104577746755594),(287,76472970648196653763477643),(290,626454483561325352230268035104),(295,500916249596007452038377671161135122415682),(297,73148424815411904158269600),(298,299615645461810701747874029590),(300,7969952821475813163165),(302,136904567161014),(303,1013416031581102230),(306,1135012667535532079),(307,130304007536784),(308,8265105217604838694970),(309,11142342363015744405542),(321,123616834470152191827386402),(322,1139516821147631786),(326,105565532856492),(327,9150675054829426393177),(330,1139513522210095258),(333,113648177448552962854420534),(342,837769598330101906),(343,1089971177462849682),(344,79171682705455),(349,1589827299216908370),(350,968389930576674995),(358,7822140150614940926092),(360,2292085616767813063742908835037215),(362,138550679855158),(367,2730433400723600564246),(368,6899906535768877908119),(369,34155991763778153507848224),(385,123157785501792),(386,1445681321056919578),(387,8929174493463661691014),(388,869295345544511648),(390,623989788998465964039470375056),(395,9187523502581048852648),(396,9150454358654328242320),(399,16309215434),(401,160950038534037874867708354574),(405,57128054056024804384047118),(406,9335151509361034420395),(409,15033565265),(410,827043686792081221253765259274),(417,1134992872366907451),(418,7084252354570109820987),(420,123617277192009961460531234),(421,869297543829495962),(422,846779545021571226),(424,2515266397298923014271456770277404),(439,529894557694574515441000300576),(440,19647110815764054913835025),(447,76473487292155195501846575),(452,8412584595705812050080),(454,86871888756769),(463,18943588268311194510422005429968306199),(464,34155733468828174500757526),(468,3579060207452397232153),(473,968376736571383955),(474,12027736550504451858438),(476,837756402579406875),(479,130568453148416927244681254),(481,12986944724889504055321),(484,15637995654),(490,34155991790804699544371238),(493,181424519471114),(495,115462479495307),(501,26297162157928485549760526),(504,26599578080260235488075793),(506,133056813514957),(507,15638003879),(508,133054934393002),(518,1135030261869674529),(524,102266796138550),(525,9298280542510085726375),(526,827018904956652917954401984559),(528,9334917296341887729697),(533,127243907148985244444270679),(534,1139547060267851991),(535,19109680895795185690677187267669344262),(536,1522279351851835410),(537,968361341193633816),(553,9150449852303505703046),(555,31133418919791600020480025),(556,34156139337718097458356256),(559,123152147685407),(567,58337312421501896743944225),(585,1585333595798052896),(589,1121521666105204940),(600,128107601912018),(603,1139547057717338269),(605,123315045737123898500644930),(619,1013428676904345745),(621,136355885244595),(622,1982691),(623,4316799350066922192914),(626,123155906347041),(628,16711983320),(629,1720459),(633,7084401006900703232029),(639,1121521666641600657),(640,13282196222757367775272),(641,2434166482744992868098160277864488),(643,15638003880),(652,842273745699758214),(656,945858186933665938),(657,37480722217142522764345388),(661,138554371571884),(662,26297162157915291007524878),(669,76171514141193877023252652),(672,93696068076206599713513494),(673,15237528576022754820183),(678,133605092442251),(680,1121529912039489715),(687,9298280515572319346871),(689,34155991790799201516257294),(690,307044495029234019142147137554),(692,1121529913046376658),(698,1135043461982863540),(699,1117027414004367540),(700,1117010367815032890),(701,1135043461982617780),(710,864777994169081871),(718,307043587818360484003345612858),(726,888878731603387024313852297264),(727,98967590600728),(728,9335156007464110366890),(730,36573216092080926179401742),(734,14351864145614343323654),(735,1026919682631098536),(736,14315123789751604543522),(737,2312442300355490579888528234397714),(738,14942159955973048975366),(739,15089733908562725388294),(740,15089887040847405711394),(741,1089970077414260850),(742,16912269371),(743,1292559484488826894),(744,106115422830749),(745,750248187656341085507639566350),(746,3350793),(747,3481873),(748,19647258430245742634549270),(749,3547409),(750,3449113),(751,3547417),(752,1292558934397468686),(753,3416349),(754,16980025523),(755,3383583),(758,963869287847886934),(759,3547423),(760,138550948061255),(761,14647165183078376472610),(762,13208332681419566800943),(763,217711624732730),(764,219910647988282),(765,1139547611231617208),(766,3186983),(767,118761685704851),(768,16979959965),(769,76171514204266814009671880),(770,3186987),(771,3219755),(773,626472620400508518106375045280),(774,10551974489564368805902),(775,61577013501983),(776,3481903),(777,968374535333167216),(778,34155991687194967395319822),(779,14315123807345938333762),(780,9150449853946866901047),(781,96718677764131256539545629),(782,224308694499386),(783,1589801458478759958),(784,2548015),(787,3547447),(788,139103456288956),(789,13872496542762075086873),(790,1117010367546597430),(791,80273610948675),(797,3547457),(798,16912957542),(799,31435871654537908059422734),(800,14647165200672710262850),(801,3187015),(802,14942313105852063088706),(803,1008911873942495263),(804,12322934004627232448526),(805,3187019),(806,3252579),(808,3318091),(810,118211593429015),(812,2951812335760220307470),(813,3514703),(815,3187027),(816,626472922373690988133866676393),(817,3318099),(819,3285347),(820,837768498281513018),(821,76473745663674071534543031),(823,3514711),(826,711649014735487006),(828,1089973376486047912),(831,309521583996816496009782427728),(832,12322934004627232448586),(834,9298023790046486437952),(835,1089951383434608754),(836,80273610948720),(839,34156139369264188121284678),(840,3449191),(841,711654509876879385),(845,1139544861982597307),(847,869297544030838929),(848,702641815480746012),(851,34156139261156903524630560),(852,1116972981198831736),(853,1089975025887764626),(855,73146911988711186133827723),(856,1819518576525467666),(857,9335173998771600531624),(858,31435871780660690543067206),(860,299615645461891771488432029721),(861,826974172487537723501651214402),(862,9298167937122211668057),(864,864777993162448926),(865,299616552525258930575983132742),(866,102266997989527),(867,1026919683100868776),(868,11806208973589243494429),(869,963870385950048399),(870,133605830647955),(871,133605092352135),(872,34156139261156903793066016),(873,837771247731761298),(877,1504264402646474766),(878,26296202859679909463449626),(879,9335174027361922941128),(894,80273610948632),(910,86871888494625),(911,34156139337730741036646417),(916,103375628089502813068115986),(919,4169401058205423108110),(926,2730433392477196206094),(927,16241868902),(935,111225640025575111036100625),(941,1094477526137757864),(942,9664208945),(944,819735405792378934),(946,837749804301860922),(948,864771402066083904),(950,9335169527060830519496),(951,1072087206259336866963938205728),(952,16980418748),(954,1008886590141939808),(955,123158188507169),(957,111612981035162),(959,1022417731398590602),(961,106114483200145),(963,123708816728209),(965,1135006073687965820),(967,36574286124867380446691360),(970,2398342468351690014751),(971,10551929453568162258958),(972,1139516820946133137),(973,133605830877331),(974,1121502422705299616),(975,134156727894231),(977,1654867),(982,4169256927072885145631),(996,1094477526070411414),(1006,864790096045736000),(1020,279794096099992167325771186190),(1022,4169450593403546238990),(1044,123158188392481),(1055,133605160050886),(1056,16912375920),(1057,12617969311017995788313),(1058,105562780868657),(1059,1504264404458881094),(1060,1026940026280878283),(1061,11142342353119804121105),(1062,3383655),(1063,12618009843414642122777),(1064,9187523509180333392056),(1065,972895730502393991),(1066,133053390700598),(1067,1117015860474355808),(1068,136354475065433),(1069,544997684366024793),(1070,1121529910831538357),(1071,1585403414786572320),(1072,9335174003719402791057),(1073,12987070831177165439005),(1074,3449209),(1075,3088705),(1076,1445722008624889912),(1077,138555109081203),(1078,133048558084167),(1079,1117015867454554321),(1080,3383599),(1081,133603213631627),(1082,299615645461932312132019552281),(1083,36574286124865180886564896),(1084,616562149648228911029689663622),(1085,13872496542763753201752),(1086,1135009371282333711),(1087,34155733468806181718056982),(1088,1103507267595632840),(1089,9335174031210213744855),(1090,36573843430029008950460454),(1091,626471408522799969683701620768),(1092,3481959),(1093,100617260703894),(1094,19647258394225192691089440),(1095,34154552733070276901994527),(1096,123159664599129),(1097,9335151485171711508636),(1098,3023183),(1099,11142297321521979711530),(1100,307042076661049923723839471650),(1101,34156139369243293977493518),(1102,9298276039463033012434),(1103,11806425149669892284448),(1104,14206428078128464511811598),(1105,864776897878794299),(1106,810742502202261534),(1107,7464798280505647068122456495882272),(1108,139104596877466),(1109,1094477525801844870),(1110,968374535870169230),(1111,41209962559973849833544311090189664394),(1112,1117027414004408500),(1113,118211527385238),(1114,14508844018487257410519054),(1115,1094477526070378630),(1116,9334921783996583198860),(1117,125359426371738),(1118,103366643761311),(1119,19647258394216945615552526),(1120,9187320823005027131558),(1121,34154552728566677006180377),(1122,6973580914923319853086),(1123,3514721),(1124,1121502422638190758),(1125,3481935),(1126,1508731716511252494),(1127,3449143),(1128,1094484123408851079),(1129,73449180359634182921601158),(1130,157232310509590),(1131,1134987379708313724),(1132,9298010295745849467036),(1133,117651435413527),(1134,139101174341792),(1135,123158187483167),(1136,3383607),(1137,36574286084320138514333728),(1138,2629943),(1139,19647073926779507122053142),(1140,2810167),(1141,16926990828142991851642902),(1142,2072805),(1143,9335065930524431892640),(1144,3449175),(1145,133603213631635),(1146,26599578080260235488083990),(1147,3383639),(1148,3088727),(1149,391225626220649141089316634654),(1150,1292563883072307222),(1151,102814740168816),(1152,1292563332980850710),(1153,11474311710845455228953),(1154,3547439),(1155,3247018815225808371782),(1156,12359863512773765292057),(1157,529896371083051749000909946906),(1158,9150593984536427307062),(1159,13557522591),(1160,3514655),(1161,9150593972441799458873),(1162,6752224489640446550161),(1164,16309330098),(1165,1139516821147631770),(1166,842270997591875723),(1167,1589797059895279630),(1168,102815008735374),(1169,16308715667),(1170,824241204979908742),(1171,1139547611231699122),(1172,19647258394225192422604814),(1173,118208238706835),(1174,100616052662419),(1175,1121521666105204939),(1176,3383631),(1177,3579064711052293046286),(1178,10588822942266880737311),(1179,2941271),(1181,26599578080260235488075790),(1182,36271648796553706417479720),(1184,837755299443515453),(1185,1121502422705299632),(1186,13208413754460270542886),(1187,19647110820264355939139598),(1188,9150688575523980214422),(1189,14508844000472858901004302),(1190,837756402579324955),(1191,16711983288),(1192,3481969),(1193,1302667),(1195,133053792387131),(1196,4908642740031766524151854727954457),(1197,11806208971939372072977),(1198,13557252179),(1199,1445722007819452472),(1201,103366642786347),(1202,623996740321928747607938826396),(1203,133055269994698),(1204,102816753819802),(1205,869297544567718047),(1206,16624574905800796888285198),(1207,118209782112390),(1208,1139547611231699126),(1209,13873054991865252077593),(1210,34154552733070276633559054),(1212,19647258394225192691040270),(1213,136352327213111),(1214,87971601719435),(1215,14094393503),(1216,14429937811),(1218,13208332681418425950255),(1219,31435871654542306642878486),(1222,16979501165),(1223,13577312604388730609711),(1224,76473487341701395386130641),(1225,7084261359569871495198),(1226,10588940061697862934542),(1227,1008906378532102201),(1228,118211057508499),(1229,117659959279639),(1230,279794095952431733781381193750),(1232,9297870667660967288857),(1233,14094393491),(1234,16980476085),(1235,1103514963975757970),(1237,16980082797),(1238,16979435581),(1239,102816283967647),(1241,1013416029702013078),(1242,8264843959342521901081),(1243,139104597057723),(1244,7121280982050149761170),(1245,79169199677487),(1246,103366643679391),(1247,118211594076303),(1248,118211594076294),(1249,133605092835482),(1250,85771571175457),(1251,118211594215559),(1252,1026944424662982860),(1253,1094498418939207840),(1254,7084297404314104045593),(1255,123709018071197),(1256,1121521666642092236),(1257,136352328261805),(1258,133056746307754),(1259,968361891486376071),(1260,1103514961828012178),(1261,13872496542762007986201),(1263,139104530112700),(1264,117660629655616),(1265,1121515067424448672),(1266,100617260548230),(1267,1094500068877869271),(1268,151046518514938761147261861910),(1269,106115020226720),(1270,100063074705447),(1271,299615645461891771489036132384),(1273,9150454358654328406176),(1274,87421711687819),(1275,1042418959786412277015595376678),(1276,1094477526070509718),(1277,1117016417008984224),(1278,136905573728361),(1279,1094500068877852872),(1280,1094477526070542490),(1283,105563720744993),(1284,15101141152),(1285,139104060383445),(1286,30239724199960),(1287,1121530462131003561),(1288,1013397337668722827),(1290,34156139337732941200875552),(1291,133605160050838),(1292,1679514),(1293,16309199002),(1294,12986944727638752886809),(1296,118211594494102),(1297,819734300642762767),(1298,16980541613),(1299,118211660873787),(1300,26599578134303431016529942),(1302,103366643826845),(1303,6973675491067398676618),(1304,10551929440923711389721),(1305,1094498968359362743),(1306,123708817023121),(1307,16926990841650492131688462),(1308,11806479192865420607517),(1309,79172353925153),(1311,103366643826847),(1312,1022432576684834975),(1313,1544788004408262688),(1314,29319698144468883111936022),(1315,134702725243050),(1316,29319698112917294823981070),(1317,4169297444625050714129),(1318,10551974491763392094230),(1319,8929093430319905046642),(1320,1099011914909311159),(1321,87971601817742),(1322,1094475876803010707),(1323,139103389196475),(1324,3579064711052293357600),(1325,1504264404458881038),(1326,15975173134247602159645),(1327,26599578134303431016497166),(1328,29319698112917294823981078),(1329,1657386792527921249),(1330,26599578080272879938953242),(1331,1094477526070411403),(1333,869295894494961809),(1334,139104060186811),(1335,8929061902373466046632),(1336,100953275899622720009322576),(1337,1720525),(1338,869298093987979421),(1339,12618090908207934595091),(1340,10551785325185745502233),(1341,9335070427526318096539),(1342,1504263854031978510),(1344,9335174031209408151713),(1345,8929066404872709161106),(1346,118761685926023),(1347,1941714),(1348,125358554308808),(1349,118761685926088),(1350,1121523865061089449),(1351,1657386792527863856),(1352,1094477526137757862),(1353,136904298914000),(1354,101167352135848),(1355,106115422896285),(1356,13208413754460270772294),(1357,10551929453568162258970),(1358,123709555220639),(1359,824256049930616982),(1360,972895731106586825),(1361,34155991619645371098333201),(1362,1121529913046130869),(1363,7626953570371634206016490371997718),(1364,139104933011692),(1365,139104530301141),(1366,1008905284121591904),(1367,824246153117778006),(1368,1121529911972389045),(1369,136905573728423),(1370,824246703410520199),(1371,133055940870240),(1372,36574286156395326617550880),(1373,4169279430226541232145),(1374,1859794),(1375,864738961506164759),(1376,136905506857170),(1377,869297544366383261),(1378,4464548965583463874585),(1379,139104462938299),(1380,1062973770430914733),(1381,837755296960430113),(1382,12987052816778589241376),(1383,96718234826095207838384153),(1384,136352328237113),(1385,1261651),(1386,475423987039837875248516300822),(1387,26599578134303431016529945),(1388,138551350526011),(1390,4169450606598088638534),(1391,12322888965331752443921),(1392,139102516641946),(1393,118761685827607),(1394,16308740243),(1395,111230510470421426278826073),(1396,1134975279509528599),(1397,103674723629439686550159392),(1398,702640711069343775),(1399,102265185525790),(1400,1094478076094898330),(1401,13577348635934461657136),(1404,8929070911221921120426),(1406,614427),(1407,824246703410593939),(1408,1720395),(1409,680011),(1410,34155991687204313848217632),(1411,1134986279256317967),(1412,139104060186781),(1413,1139547061408858324),(1414,118211594018951),(1415,1139547061408858329),(1416,1121496924475957398),(1417,86867257647134),(1418,2908499),(1419,123155906691105),(1420,183624683593798),(1423,56831271426894235268499945912483201058),(1424,1504383700329660486),(1425,9150593985088197378198),(1426,819734300173066256),(1427,9298167905236373741599),(1428,103916332474506),(1429,1094492920508293259),(1430,16242098381),(1431,102815075917974),(1432,9335174031210213728440),(1433,1532043),(1435,12618099930801560543254),(1436,1139516821147566234),(1437,1135043461982617789),(1438,828762947488833683),(1439,1540287703315832914),(1440,968372336846889098),(1441,1008892088102420513),(1442,1139547609419415733),(1444,16980074669),(1445,139104932552885),(1447,76473598085222827482857652),(1448,139104529907893),(1449,2398346975798534291481),(1450,963872585442344983),(1451,67705232969259177191153689),(1452,1089950282311655439),(1453,968361341394993287),(1454,102816753819818),(1455,819742553758736438),(1456,819690869933482001),(1457,1116992769119412278),(1458,136351656190009),(1459,648554082684100624),(1461,819708462119526429),(1462,819690869933482013),(1464,102266796220470),(1466,115462278439071),(1467,102816485294234),(1468,819754099772031030),(1469,1013428676904624273),(1470,133605831155925),(1471,139104060137629),(1472,34155733486824979280683033),(1473,117659958239255),(1474,86867928817694),(1475,1654931),(1476,1013397337870123150),(1477,1013412731167154318),(1478,1094478076094881962),(1479,1117027412326662344),(1480,869295895300268189),(1481,7121294492848293650486),(1482,11806425149670160793647),(1483,117659959222411),(1484,61661120465599488792330378),(1485,1616854395612930118),(1486,1008906933858443360),(1489,67707778714526292569571424),(1490,98416425255046),(1491,8966135548799832473746),(1492,108204690571634287250554910),(1493,475395272247743958994548637710),(1494,133605831139509),(1495,71946493676246668789299004826024402958),(1496,8966135551548611543186),(1497,73147133372170714242826386),(1498,968376734960574611),(1499,247723820646129687),(1500,6641625096034969722911),(1501,8929061901821495361670),(1503,15369437304),(1504,128107534688406),(1505,1445686270402904102),(1506,968385533603700886),(1507,11807033199941621514272),(1508,138554371571901),(1510,82214666689007969913389064),(1511,116009148244110),(1512,13557293213),(1513,9298276039463032750258),(1515,1121502421430042769),(1516,828762947891486858),(1517,1008906378531954727),(1518,139104596992181),(1520,86871082655759),(1521,1504258906229702670),(1523,1657386792259026961),(1524,1589895470011703334),(1525,4169401058205691543566),(1527,76473487157030168680571050),(1528,123709354041488),(1529,31133086873864435977625614),(1530,1008911882129981473),(1531,6862891410292029530137),(1533,968361891486474387),(1534,1134975280180633631),(1535,1094492917018550406),(1536,7932924197847889428614),(1537,9187505475537685807239),(1538,7932924197847889485967),(1539,968383331963191431),(1540,73146948904731627220058258),(1541,6604650535400831533190),(1542,6715263390865646919705),(1543,1139547611231781052),(1544,100061397180470),(1545,435806883542358030672054009992),(1546,5866771760855215292440),(1547,869297544769216672),(1548,1121502421899878560),(1549,10551785333982039891993),(1550,7969961829223346978962),(1552,1026944424327389329),(1553,9298280542510085734567),(1554,837701420219359255),(1555,106113543676046),(1556,1286283),(1557,711635268088307742),(1558,1585329197751697440),(1559,13577348635934797389872),(1560,111225640025577860217970735),(1561,139100771664029),(1562,1139516821147680944),(1563,1932106369059225632),(1564,711604479078096926),(1565,819741997962567710),(1567,1139547610761617589),(1568,86867928686625),(1569,14094393501),(1570,139104596959389),(1571,86871888371745),(1572,31133049948863736691679246),(1573,138549068783646),(1574,138550948642846),(1575,9187347846252058771629),(1576,1121502422369714342),(1577,819690869598052391),(1578,12322934004626560786446),(1579,824252750724522122),(1580,136354474958935),(1581,648584872768233488),(1582,102260420436026),(1583,134704335896755),(1584,837722860897443871),(1585,14295900304),(1586,136354475982937),(1588,8929061902373466046630),(1589,5756041752418271895585),(1590,9187347845151808798750),(1591,16912375832),(1592,7932942225441410891910),(1593,846779546430816403),(1594,1544791303614152742),(1595,100062068351030),(1596,7121262966551994310710),(1597,819741997224173585),(1598,8412728725739174199456),(1599,4169432570757491458065),(1600,1585329197751664672),(1601,1139516820879220912),(1602,7084198299829709168678),(1603,13208337187767973240879),(1604,16926990828142991851642905),(1605,36572035396880715940618265),(1606,138546787311687),(1608,824246703410618515),(1609,7084252339176946802713),(1610,7121168378859754864656),(1611,7121168378860896133150),(1612,1135043453861634153),(1613,1139547611231297705),(1614,76473745663674068514472104),(1615,1139516820946149533),(1617,1008885488952279121),(1618,1094478076094898315),(1619,58337459954917691727519774),(1620,76472970675220451356410024),(1622,57124143269711187126960142),(1623,1139544308938367149),(1625,31131869222130632009891854),(1626,76171477315281164759933111),(1627,711635267551420446),(1628,73147908004796526370226198),(1629,124806650757288),(1630,8412557571359201657000),(1631,1026919682631073959),(1633,1089950282312196177),(1634,13872496542763753201720),(1635,133605160050823),(1636,13557522589),(1637,8412557571358597644445),(1640,1094477526137757831),(1641,75263934283211826116313222),(1642,31131906138136776894832662),(1643,1139547059328090291),(1644,102815746203699),(1645,136903225057464),(1649,13208413754460270772262),(1650,968375087236694151),(1651,1288047087694561297),(1652,98967590600806),(1653,133053390389264),(1654,66527299051575),(1655,1508723469435715601),(1656,2951812344557387202574),(1657,1116992771199459367),(1658,16309215386),(1659,133605092892873),(1660,123314123386405014953541657),(1661,1504242962169978911),(1662,12322888959833321889823),(1663,11437373169657520111647),(1665,869298093987979409),(1666,1094478076094898349),(1667,720663361889624199),(1668,11806425149670160719904),(1671,11437247068317056942099),(1672,1771099121151472033814),(1674,138553499009120),(1676,105562780344367),(1677,86868264230945),(1678,869297544030847121),(1679,12483190808),(1680,1013416029702013070),(1682,15975317252734481530905),(1683,11806461196059701379097),(1684,139104933011683),(1686,30575955863816417233976317635490734097),(1689,76169411027718040785748122),(1691,106115422740637),(1692,134156727500947),(1694,1657386792259166225),(1702,1121502422235340957),(1707,436896997509955606),(1708,9664471121),(1709,10588723865274101784601),(1710,4543735173391625697801987450568840),(1712,139104933011644),(1713,139100838895797),(1714,36574175471427282584993817),(1715,14508844018487257410486286),(1717,138552827338838),(1718,10588894999310626013198),(1719,1121502422705283232),(1720,26296534923593984359268377),(1721,279800745413397015364444094489),(1722,819741997224288271),(1723,1292595221972467726),(1724,1288055334098952214),(1725,10551929449170115747865),(1726,16913416216),(1727,1135006073687965811),(1728,128107534418070),(1729,15369650290),(1730,13577312604388260847663),(1731,828762946549137542),(1732,864770297587687439),(1733,14508844018487257410486289),(1734,96723363430780763346690080),(1736,1139513521673158810),(1737,123314123386407213708361757),(1738,91280651564806763794784270),(1739,1072111387911702669827462397966),(1740,37783396393906147640672288),(1742,8928940284290255675506),(1743,1089975025887764631),(1744,864791189852258327),(1745,16912957552),(1746,1026944424326979729),(1747,8376917447770183825685918350065698),(1748,1612345298024849446),(1749,1094478076094881946),(1750,74960116241692341310070841),(1751,10551929459066727030809),(1752,98967590600816),(1754,253967),(1755,105565599457344),(1756,138551351525440),(1758,123709554925713),(1759,10551803340134145040398),(1760,123709554942097),(1762,1139535513248047272),(1765,945799904360652814),(1766,3210048751038095417358),(1767,138555109621880),(1768,9298167906338033598497),(1769,12148154512),(1770,837756396002205711),(1771,1135009372759752872),(1772,16913416378),(1775,9335174016364055011498),(1777,105560633253921),(1779,12618117929806504124441),(1781,16241868912),(1782,133055269781590),(1783,7516905543),(1785,133053390503966),(1791,6641602578040792817697),(1792,1139516820207952017),(1796,102264246083600),(1798,16241868824),(1799,1135024762163830873),(1801,1135040159085330600),(1803,1121502421430018193),(1807,6789212565475876470904),(1810,626472924476808986263375249577),(1812,139100838830253),(1815,31133086873872682381991961),(1818,115462278144147),(1819,968389380955103382),(1820,9298276039463033053394),(1833,118211661480048),(1836,1139547611231355047)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546734 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fba434c869113d 0x72c05a491783e6 0x21ee243887a9273 0x227a49fc08b0399) (w 0x15c42db49559786 0x25de24384ca92c3 0xb924c1c08b175d 0x23dc59b48c19182)) (q (w 0x262e21a84b29313 0x214a4cfc3b11b99 0x23024d4c3ab0936 0x94a4d8c2110622) (w 0x134c26a845b1322 0xeac01f8d5c84a7 0x27760168a85086a 0x2282469cca511a5))) (q (q (w 0x2b5c36a49f18116 0x24a2374c6d90dd2 0x280e00f8aed0eba 0x28b2502cafd080d) (w 0x68438c4a1386c6 0x154e2b38552943f 0x25ba095c12b1229 0x2428c49158012)) (q (w 0x11be2378a068a33 0xdc202bc19500ad 0xf7453d43718332 0x18e0a2806292df) (w 0x962217c39b085d 0x343574259874a 0x180e27486028d5f 0x1aca515c57d01c9)))) (q (q (q (w 0x5240c846b38616 0x10b624f842c945b 0x159212cc3a704b1 0xb5c15b84510172) (w 0x3bc17b862b0232 0x19c431385df091a 0x119a15bc8f70d6e 0x13e406e445195d6)) (q (w 0x1e3a51ec2050acb 0x35dc0b94a69890e 0x264e4c9874094f7 0x345253fc1c309a5) (w 0x22ea56bc01f006e 0x2d4256dc145037a 0x173c0ba4aed86ce 0xd643b88ca88b9f))) (q (q (w 0x58602981608ee3 0x7bc010830f0cc1 0x328c0de8c968cc3 0x387c65f82e495eb) (w 0x84187857d177e 0x2efc3358c6885cb 0x84641830f0afa 0x2bde58387588cd7)) (q (w 0x389257dc07d0ddd 0x2efc6348d291662 0x2bf6010830f0afa 0x31a41c78267181d) (w 0x7cc0f6836b10c2 0x99e01088c9061e 0x23241338afd05c9 0xb3c55942678042))))) (q (q (q (q (w 0xe5412d82e50612 0xb3e010879d061e 0x2efc184ca7313a1 0x8b42c88c5f0afa) (w 0xc3c1ca822318a2 0x8400882cf13c6 0x164462f83088023 0x31441c7822d059f)) (q (w 0x7bc0f6830d06ea 0x714187857d177e 0xc2600880210386 0xc2428382cf1529) (w 0x1294187857d177e 0xdd44a142cf8042 0x141c42e81ed045a 0x165463183cd0c06))) (q (q (w 0x34b2116c021061e 0x7c37a8281082e 0x3134010830f0b32 0x13dc0e281bd0312) (w 0x44010830f0b2a 0x8b454942cf859e 0x70c0e28021093e 0x2654673422d8022)) (q (w 0x1ec1168b550f86 0xb3c37187cb0e86 0x440e281bd0312 0xd4c172422d9b46) (w 0xb3e0108c4f1286 0xc26116855f0041 0x2a3417388f310f1 0xbc29d8c230452)))) (q (q (q (w 0xe2c1aa8353059e 0x4411688c10612 0x84187857d177e 0x38c2cd8cb88023) (w 0x7c0de81c506de 0x396424f818903f6 0xdac1728229151a 0xe543358c831286)) (q (w 0x841878011186a 0xc1c06a84b28453 0x84411482e71776 0xdac33582e51cb2) (w 0xc3c4a18c83186a 0x29ba114c0210022 0xc3c02286610d66 0x38a417240458042))) (q (q (w 0xd6455982230ae6 0x8a4022c0451182 0x460108011061e 0x99c01b8e59156d) (w 0x30d46418011003e 0xc3c0228021061e 0x144c71a40458042 0xaa4103879b05ce)) (q (w 0x7bc1088c230eea 0x44010830f008a 0x81c5ce8a94840f 0xdc40a8021061e) (w 0x81e0088045003e 0x841038b9d18a1 0x4400f8037102a 0x21cc6114037808a)))))) (q (q (q (q (q (w 0x1c022821503de 0x8418788c1006e 0x46022801115ae 0x8604581230b9d) (w 0xde1d8823317c5 0x2962022c3b105bd 0x3f40f442078912 0x26d43854229820a)) (q (w 0xc043e8422d988e 0xaac2ad42338e06 0x88c54f42678882 0xaa64c987568447) (w 0x20d2167c6190f4d 0xb963db87e105e6 0x1f82183c30110e9 0x1f7c3f287051aca))) (q (q (w 0x23ec3ab43098fb2 0x116c2bd430d8ea2 0x35841318aa8861f 0x1d4c14386d884c7) (w 0xdd6045874a86df 0x35921c5c08b0ea5 0xd3c3e9444185ee 0x31121a1c3430e46)) (q (w 0xaac69c453b8ade 0x15ee0d98ab48abf 0x173e0a1813f0ed1 0xdca301c0ef0e21) (w 0x18661638679062a 0x7dc0f881f50cf1 0x3bc04a8a448cc3 0x274455b8e0d0826)))) (q (q (q (w 0x1184596847d0cc2 0xf74064466b90da 0x32624d84a109ba 0x1cfc1d8839f1489) (w 0x2adc7068413035e 0x443f18b2d13a2 0x37b4419866b0f72 0x37643f987810192)) (q (w 0x10ba064c47d0cc2 0x22404183e909f6 0x1a0459f85431b0a 0x11f439f801f17c6) (w 0x3242cd87c70ec6 0x19dc47b89310826 0x443df867d12a2 0xdca1f4c0c90b36))) (q (q (w 0x269402f82570082 0x149450c89d50b72 0x3202217cdd907ba 0x11f426383e917ea) (w 0x44217849b1bda 0x1f3433080c90b36 0x4421789d1156e 0xfa6064859b0cc2)) (q (w 0x1f342098c5d1489 0x37646148040885f 0x2754292849a8083 0x12d422a805f12ce) (w 0x275227dc3e1095e 0xf7429285b91652 0x3bc0d1842e8a87 0x198424d8ded1c1a))))) (q (q (q (q (w 0x1c8c1f4885508fa 0x326064859b0082 0x2ada1f4c4fb0a85 0x37641f489d10192) (w 0x17c2a140c98cc2 0x376429289d51432 0x2f745a2405f87ba 0xfa66ec85730192)) (q (w 0x258429386190b25 0x10be1d586df0ae2 0x19846ec84d1079a 0x13ee020805f0192) (w 0x324330842f1bb1 0x3762217c04100be 0x2f845014543944a 0x4044ee8c851be6))) (q (q (w 0xcfc12d836b04c2 0x360421f85b903d2 0x8141ea80170962 0xf641f08a6f10aa) (w 0x37ac020866113aa 0x149c39f8ab709ee 0x96e6ec8679003e 0x96c12bc2570b71)) (q (w 0x19e429385430b12 0x376427d842f0a0a 0x96e1f4805f0192 0xfa433c852704ad) (w 0x32418b42579bb2 0xdac2dc426184b6 0xfa433c852704c2 0x63455b42619bb2)))) (q (q (q (w 0xec41ec86810802 0xc5e4ab87be831b 0x37642dc833f1729 0x214c0f4436b862e) (w 0x1cfc0c68ded0bfe 0x7c1b586311262 0x37ac06482610022 0xf84330805f0dbe)) (q (w 0x19e4293825713aa 0x16541768dd907d2 0x7a0c6c25b0192 0x1a9a122cdd9048a) (w 0x108c2048ceb050e 0x9161228ab709a2 0x10404a859b1595 0x16e428e824484af))) (q (q (w 0xeac17680c91bd6 0x1040f6861912c2 0x95c330805f1bb2 0x16540c68315062e) (w 0x165202fc0c904b6 0x2dc43de40c985da 0x91603e801e831b 0x95e31e85f10d69)) (q (w 0x8e611c8011002d 0x96e0f7850702b9 0x1ed2130c93708d5 0xc5e59f84670c06) (w 0x17ea1b5c5f5003d 0x382437a43d187a2 0x108e4ae846a87d3 0x10be41385990f8d))))))) (q (q (q (q (q (q (w 0x13be26c84ef0c79 0x3145fa81af15b1 0x141e20987e089f7 0x17c411c84a1107d) (w 0x2caa250c05f075a 0x104c6d1454387c2 0x17c441f82388b13 0x21f400f4593875a)) (q (w 0x186620987cc8c07 0x7dc0f881f51bad 0x19ae4fe82568cc3 0x19e62b58aa50135) (w 0x54c444836b0319 0x13dc59f85910cda 0x19e426c82570c7a 0x15ac23e8a730852))) (q (q (w 0x1a7212bc05f03e6 0x105401c821b0baa 0x3204267811b1aae 0x16440d282ed09f6) (w 0x13d427b82010412 0x177c444867709de 0x213c338866d11ee 0x11f4217857d01de)) (q (w 0x17c431e856b018a 0x198412b89d11a2a 0xe602f867909b2 0x2ac40a984290cd5) (w 0x19e426c8039031a 0x17c0f9856b08fa 0x6841a18d088073 0x36940988d890dae)))) (q (q (q (w 0x46e330824510fa 0x346437281771b2d 0xffc0c4806d0dd2 0x101462a840909aa) (w 0x128c06280110236 0x17c450c811d07ba 0x368c29486710c76 0x2cfc33688cb003e)) (q (w 0x18f423e8a730852 0x1b6330846113a2 0x13f434682b30b91 0x7640fc82db05b2) (w 0x3bc2fa8205190e 0x368c00f806d031a 0x3142178539048e 0x19b444486710c4e))) (q (q (w 0x29cc214863d167e 0x17c330847d13a2 0x46c0dc8af480db 0x9bc26a887d0116) (w 0x172459082770812 0x1a341598da30ca2 0x7e416d82d90d16 0x14e42fa820503b2)) (q (w 0x2864263842f00be 0x31400f80ef07c6 0x189c482863b0946 0x19b444488cb0ce2) (w 0x27445398429167e 0x375c10b866108fa 0x21f4296411b8072 0x8446c34153989a))))) (q (q (q (q (w 0x7c0a9814317b2 0x375c08d818d0622 0x31431e85f100da 0x286406b811d0072) (w 0x19844e88a730852 0x129c21c8ac08073 0xe602f84610072 0x4427d858914b1)) (q (w 0x12842528d1508fa 0x136463a406d8072 0x6345d3884f040a 0x12cc1ec813f00da) (w 0x115c62684a1095e 0xe42528d150c7a 0x1b623e80c500be 0x19b446586811b45))) (q (q (w 0x1cc05640d7967e 0x104c6408be30312 0x4c40a183e91b46 0x2b7c06b83d9096a) (w 0x19b447b88cb0cee 0x31340368429167e 0xe8c062847d08ae 0x129468a83cb07a6)) (q (w 0xe600f80390c7a 0xe411c892f063d 0x156a01cc66100be 0x12cc5d280cf03c2) (w 0x10f454283e108ea 0x13ec103406d863e 0x162468a40d7818a 0xe4200840909a2)))) (q (q (q (w 0xf6406b411b87b2 0x8e468a85891a2a 0x35e02f803900da 0x28c401a81791899) (w 0x336c0c486c505ba 0x134426983cf078a 0x46c32e85ef01ae 0x17c01c806d0472)) (q (w 0x35e0628011023a 0x54e02f80390b25 0x2e9c1d581df01ae 0x198428985690ab6) (w 0x12cc1f083dd00be 0x35c28986cc81af 0x2f3206bc05f0966 0x7c68c83e900e6))) (q (q (w 0x4426b818709a2 0x44c0c68c4d1a2a 0x3bc075810f0912 0x23c4235846501c6) (w 0x46c32e86570bb6 0x10a401c806d0472 0x10e41d58153095a 0x19841ee805f01ae)) (q (w 0x166439c40d7818a 0x68c521410f8e46 0x4c4214810f08ca 0xea462684b5095e) (w 0x8e468a85890912 0x35c02f803900da 0x44c235411b818a 0x23c4422809f08ca)))))) (q (q (q (q (q (w 0x197432b81bd0bb6 0x91455d86db189a 0x10e46108da307d2 0x10240c4811d0852) (w 0x134426984b5095e 0x1b411c86610236 0x31406b805f0072 0xe602f80390b26)) (q (w 0x10041f383990d75 0x1be4692874a81af 0x119c514890b0ce2 0x1ddc4cd811d0852) (w 0x143c5e884b5095e 0xc54188837312e2 0x358419f826305da 0x8e44e8847d03de))) (q (q (w 0x2aa429282310936 0xe4476805f0ace 0x44c2848e248227 0x23b4118849b13a2) (w 0xe455485250ace 0xf4412d411380be 0x44c64e82c702ba 0xe41318d6111da)) (q (w 0xaec640403980be 0x133c20784ba80bf 0xc043ab41138996 0x334445b411b8df2) (w 0x121c663823882a7 0xd64210415d88fa 0x5e609d88ba82ef 0x22020d2c2591841)))) (q (q (q (w 0x692103cdbd1412 0x6963c38c7d1392 0x312210dc4f90ac5 0x1f92122c07d0502) (w 0x91e3f087df15e6 0x1edc370807d18a9 0x10c05942578f6a 0x159c11840438516)) (q (w 0x8c62468e2e8167 0x4412cc36d13e5 0xaee3488a9884b7 0x1c121b5c2cb04b5) (w 0x2c4c5d443739af6 0x1cca1d4c7530eae 0x14d21e2c753031e 0x32dc3ab43cf84fe))) (q (q (w 0xf8e1658bdc87a3 0x231c29a85a70999 0xe1431b863912a2 0x10860048bfe87ff) (w 0xcdc19c82a30711 0x10be1898c168547 0x119a250c0f31a1d 0x129647b88e10a82)) (q (w 0x2cc27482c71939 0x1c12059cd610bf6 0x129e37b870b0352 0x2dfa25dc1a10e55) (w 0x1f2401c44d78a3a 0x91410d87a90fca 0x1b943f08d19082e 0x7c014808f0fbe))))) (q (q (q (q (w 0x33d2274c7d700e6 0x13be21e8b0d0b9e 0x13a40c889230ed1 0x86c3ef419189de) (w 0x1f943f08d19082e 0x23c01c801f0dca 0x1f5c0c885cf028a 0x8f20c8c07309de)) (q (w 0x17042e186050006 0x474580873c8437 0x1d1403984290966 0x13a60c886cf13c2) (w 0x1f92277cbab0e89 0x101c01c86570576 0x12d434683d903f2 0x1f84277811d024a))) (q (q (w 0x1f7c00a87670faa 0x27e43df87d70e8a 0x278427483eb0f52 0x1d14014853900e6) (w 0xac36787d70322 0x232c5028174824b 0x11a4338866d0bde 0x2784269847d157e)) (q (w 0x1ddc0c487d70e8a 0x1cc0c886cf024a 0x16409a8768824b 0x13a609280968577) (w 0xaec0c884b900ba 0x30a43b442bb824a 0xaee09282bb0886 0x1c943a281231755)))) (q (q (q (w 0x1ea450383ea89df 0x278427787bf1402 0x16c02e84b90852 0x11840c8874500e6) (w 0xfae0c884e90576 0x281c39e83d9170d 0x11843a2807313c2 0xfac08e80590ed2)) (q (w 0xaee0c881250576 0x1643b480cf137d 0xaec3eb843d024a 0x270c02e809680b3) (w 0x64415d87d700b2 0x98c0594059824a 0x2ce1a98daa812f 0x26da0c8c3531719))) (q (q (w 0x341c52942638ace 0x1e45d742bb8262 0x72c05643eb84fa 0x1bbc03c875289d3) (w 0x20bc566880c89df 0x1ae438544fb8ffe 0x1c5c0ca87568a53 0x150613f82e28a5b)) (q (w 0xc04246895f113d 0x15a60088a068ac7 0xd0a2b5c97d0d41 0x2a122c4c33f0672) (w 0x59444f45919c72 0x4b4046817e82cb 0x4b65508a8a811b 0x2f9a046c1b30119)))))))) (q (q (q (q (q (q (q (w 0x374409417f912a 0x6922c9c7af0e16 0x14b43f241a58382 0x1ac433184308a5b) (w 0x1a1a063c0c70bab 0x6140c181010282 0xa435786868bf7 0x2ed42fd825f02fa)) (q (w 0x12d20bec011037a 0xa0412fccf107b2 0x20cc3788cc316b2 0x6022fdc1450f42) (w 0x514008834d1b3e 0x2411b8bb2869b 0x5143578c0b0bf6 0xd361a681b90022))) (q (q (w 0xb6c2fdc2051059 0x35e2328c5e9119e 0x3a432880e9012a 0x443dc87a10e2a) (w 0xd361a687550522 0x29e2331c48710c5 0x443dc80e90ca2 0x29e417b88fc8ca3)) (q (w 0x247c110466b81d2 0xacc10d42218502 0xb6c16c827704f6 0x207c3c0894b1142) (w 0x17ec0b985e9119e 0xc7400887b901d2 0x208456d421b8e2a 0x17ee3d0821b0eaa)))) (q (q (q (w 0xb5c13b80b909bd 0x177c313826d0232 0x130c341878f120a 0x20ec11b821710c6) (w 0x1cd448d833d149e 0x125c5618145147e 0x20e417b85fb1022 0xd3418e80110f72)) (q (w 0x1e8410d87550e2a 0x88453586f08173 0x20b418a84c3040a 0x1cd448d8a4f1076) (w 0x1ee45618145147e 0x85e10d87550022 0x8862698a3513a1 0x5f454e8b2d13a1))) (q (q (w 0x208405c82171022 0x20cc10d8755069a 0x1a6c41d40b98f42 0x21dc28e855d0b42) (w 0x1bc4140841f0e3e 0xbdc24b8b2f0372 0x5f440882171072 0x2e407180ef1006)) (q (w 0x443dc821b0eaa 0x1e844198715069a 0x5f66b783888173 0x2d6205cc0950171) (w 0x1cc0a281830372 0x1d5210bc0b90f42 0x1e8405c82170116 0x31e2b080c68173))))) (q (q (q (q (w 0x1d5414080e90041 0x1ee40e281bd0de2 0x110441640218022 0x20e438a8833012a) (w 0x2e400887b90072 0x16cc22a8a86842f 0x94c504876d09a6 0x20444108dd90072)) (q (w 0x194210dc0b9042e 0x1fcc010884b0406 0x1bc400887b9103e 0x36fc2f586110246) (w 0x1cd404a81bd0eaa 0x20cc0e28b590386 0x85c40887150436 0x8605c87cf0f42))) (q (q (w 0x1f8c0d789590f41 0x1c5441984970042 0x85e2e4861c8173 0xbe450a85a904a2) (w 0x1e0444f8d0905fa 0x1f8c0d787a1103e 0xc7431d88330042 0x30b4419421b8072)) (q (w 0x1c540d7821b0d06 0x2e441c80210fc6 0x1d5401780628437 0x16ac41d80771692) (w 0x1f8c13f8821067e 0xe446087a10042 0x169c126821680c7 0x7ec031888d08b2)))) (q (q (q (w 0xbb417e82f91182 0xc740d7881f0f02 0x843f1827f0072 0x2a32031c4130f42) (w 0x2d2464085cb08fa 0x20ec27b88c71696 0x227c1ff8b050c72 0x1e8401087e304fe)) (q (w 0x1f8c0d780630826 0x18e41980390042 0xfbc24884950b39 0x104c6c28c8107fe) (w 0x9fc0d7881f0fe6 0x231c3d080210fc6 0x2b3c31b863912a2 0x18c3dc82f11066))) (q (q (w 0x20e410d8039063a 0x1c540d787a10172 0x2f2031c0210fc6 0x1de0d78301092e) (w 0x275428e83cf1065 0x9b4201823707b2 0x18dc438893112a2 0x1f8c13e895b0c62)) (q (w 0x214205cc7a10042 0x185427b8595041a 0xe4460883303f6 0x20e405ec7a11042) (w 0xbb417883010f72 0x18c4088b590172 0x1bc40d587a104fa 0x2e601087e30e2a)))))) (q (q (q (q (q (w 0x2e605c8cc31065 0x4745718a191391 0xb440b88803075a 0x1e040458daf1af2) (w 0x18c42f388210fe6 0x2543d08833113e 0x1f8c38a80631022 0x275c343420d8042)) (q (w 0x12ca10bc97d1256 0x4fc0c0821b81a6 0x30841bf8dc085a3 0x8c0a280ad1bb2) (w 0x1a1c52981850306 0x85c59682d11b3a 0x8343aa81bb12fa 0x1f8c3d080b91042))) (q (q (w 0x83603188110042 0x10240758a931005 0x7ec13f80bd1a22 0xe446088330116) (w 0x204417680950f42 0x1ee4180883900c6 0x1f8c38a820d05e2 0x25f434340958042)) (q (w 0x1d540dd8b3d156a 0xbb417887b9012a 0x18c40880b9041a 0x8601087e30e2a) (w 0x18e1d8848708d1 0x87c1e0857f0a05 0x2e61f68898812b 0xb6205ec5110b71)))) (q (q (q (w 0x1234421420d85ee 0xb4618e8038842f 0xf6a17ec4630809 0x192c1da801b0002) (w 0x93c30b86bb0c86 0x1334249848f0982 0x24c44a888c7099e 0x104c31886370c72)) (q (w 0x93e33287288037 0x1da20bfc17f0db5 0xc56008810501fa 0x279a0b0c1610305) (w 0x1db46be434d8e1e 0x126424e834d0e1e 0x10d46e5434d893e 0xe26016809086ff))) (q (q (w 0x5140c380090121 0x1bf21dac4330132 0x5140c383b5005a 0x1bf21dac433069a) (w 0x1b540dd89d7176a 0x270c54143b5876a 0x17402d810307db 0x50400681830302)) (q (w 0x197453843ef876a 0x16c20b83ed1b2e 0x9fc039805d02f6 0x6240a0800d0e0a) (w 0xffe00683ec82f7 0x105c03e80690805 0x1c3437d83ff07b2 0x1bdc389870504fe))))) (q (q (q (q (w 0x6dc0bd8c710486 0x50450886d507de 0xd3437f83b5000e 0x1534706417b8e26) (w 0x38321dac14302f6 0x5ec1da8433142e 0xdf429b417b869a 0xd34036437d8b06)) (q (w 0x36d41bf43b59c1a 0x38437c870f1842 0x5ec1a684d10812 0x1ab41f5801e86ff) (w 0x102426b82870a6a 0x134426986d5038e 0x1c1c37d837f01c2 0x5ec37c87050e1a))) (q (q (w 0x5ee1a68713076a 0x5ec1bfc06d1af9 0xa0430a417b869a 0x81427c807b082e) (w 0x4438087110dfe 0xfbe38b871302f6 0xd341ffc1c509a5 0x2a7437c441f82f6)) (q (w 0xd3420f86d507de 0x377c3b843ef82f6 0xd640be89e311ba 0x2a045a58b4e82fb) (w 0x5f40088a6d136e 0xfbc0bd834d0e1e 0xed40bec34d06fe 0x275c5fd86fc869b)))) (q (q (q (w 0x2e5c046437f93ea 0x2ad46488c14811b 0xfbe4b88020876b 0x23415d821b0df9) (w 0x6240c081b1076a 0x129c3858c410262 0x3104253837f06f2 0x1c2c0c483790362)) (q (w 0xb2c1458bb8811b 0x1e641c985b70363 0xe4a10dc18906da 0x1be40c483910362) (w 0x234382818906fe 0x2b9460e41b18e16 0x2cec2ba843708b6 0xda41b285af1c2e))) (q (q (w 0x1be410d80110362 0x234382818906fe 0x86c6be41b18e16 0x86e385808d0e0a) (w 0x2b942ab8c431371 0x1be4008821b087a 0x1c140c481b106fe 0x270c6be41b1811a)) (q (w 0x1bf4029805d1172 0xaec4958c270262 0x23438281b1162e 0x24ac37e40538312) (w 0x311c0d3897d13ae 0x14e385818900a6 0x10120d8c07b0de5 0x14444b3421b8cba))))))) (q (q (q (q (q (q (w 0x2be44db857114da 0x2d2c1ac82630022 0x2d3c2868a4684c7 0xda600889b714da) (w 0x28da18cc0110631 0x1bb21bfcd6712c6 0x1b543798b250aca 0x33b203cc4ef00f2)) (q (w 0x252c1bf8cf3040a 0x28f43a8437f80f2 0x1d041dac7530eae 0xbb467f441f8df2) (w 0x17a41c78205119e 0xdfc0b982730562 0x1e6008841f00f2 0x14cc03ac55d00e9))) (q (q (w 0x17ac43289510b02 0x5cc27c82810bd2 0x1eec37087b70f6a 0x107c03c8b631446) (w 0x6240de801f1336 0x98c1ac80170632 0x182c1c840798022 0x4403c81c506ff)) (q (w 0xdfa03cc26306b2 0xdfe13183590022 0x203440784f90b25 0x2a1a219c81317b6) (w 0x98c4db8a6d09b6 0x118e43f8dee886f 0x10dc19b811d11ea 0x31941ac899b083e)))) (q (q (q (w 0x7c219837f0312 0x4400b826300f2 0x1c4c07787b6883f 0x1b543a78710886f) (w 0x1d3c370448f8e2e 0x123c07787bb0f6a 0x1d45474491886e 0x1ed441782b10c56)) (q (w 0x29146f783b1091e 0x19ec4a888650922 0x6e419984cf0cfa 0x5c00f8433083e) (w 0xdfc0c48c650022 0x291203ac07904c6 0x19da03cc3b1082a 0x98e43b84cf094a))) (q (q (w 0x7f467f821d04dd 0x17ac30885e9119e 0x876014809083fb 0x444d98d21172e) (w 0x266c074817c86ff 0x107e4df818682fb 0x26ca247c0e90699 0x4436286d301aa)) (q (w 0x125600889f28923 0x2592253c1c50dad 0x156c01044d78022 0x10a426c854909b7) (w 0xa040c98d8a89bf 0x140e0e2822089df 0x9861d88261190d 0x236a2a4c2bf071d))))) (q (q (q (q (w 0x126c5a2448f891e 0x158603d8c548a9b 0x384a1c3c3871379 0x4345d280d30ab6) (w 0x2844145808f1976 0x5141bf81810306 0x105c122437f8022 0xe441aa837e848b)) (q (w 0x5e21bfc96b070e 0x108401043878386 0x156e04687048843 0x1be22b2cb670db1) (w 0x6ae2b281ab0332 0x7540eb81d312d9 0x1f3454c87ca83af 0x1f40dc86e28acb))) (q (q (w 0xd4c6ec45719baa 0xc4c0dc839106ce 0x15d6217803886cf 0x30fc03a85250a99) (w 0x1d62189c31303ee 0x15c418985818b2e 0xc4c01c45838b36 0x15d404585828627)) (q (w 0xd9e6e9802106ce 0x1d5c37c84410ea1 0x446ba808b0ea6 0x30ac3ab457586ea) (w 0x6e40e285748b07 0xd9e6e983670312 0x8221ec43d0041 0x15bc010429f853e)))) (q (q (q (w 0x15562aa80208adf 0x822abc5570041 0x14e42bb45598ab2 0x15de45580208aeb) (w 0xaba2a5c54b0041 0x159c01042af8a72 0x15b62b680208acf 0x111221cc4390041)) (q (w 0x110c01044458a72 0x153e2a780208887 0x82153c2a70041 0x270c01042ab8556) (w 0x167629c89a68b27 0x22c226ec53909b9 0x28cc01045a18a72 0x16ae50d80208b53))) (q (q (w 0x822e5c89d0041 0x2aa401045fb94ce 0x190e4fc80208c17 0x2c2a328caab0041) (w 0x295401046658a72 0x1a0644180208cf3 0x2b1a343c53912cd 0x1d6c010468b8a72)) (q (w 0x1a9e29c8b2c8d3b 0x2c3a358c5390ed9 0x2df401046b58a72 0x1b165d880208d77) (w 0x82369cbad0041 0x14e45d9409b8136 0x1bc629c8c088dd3 0x8237ec9270041)))))) (q (q (q (q (q (w 0x2f4c01046ff996a 0x1c5666380208e1f 0x8238fc79f0041 0x2944010473599a2) (w 0x1d3e54880208e7f 0x823aacc0f0041 0x33dc010475b9a0a 0x1e0667a80208edb)) (q (w 0x823cdc53913a9 0x14e420d479d9ac2 0x1e7e29c8af88837 0x37623d0c5391291) (w 0x27fc01047b98a72 0x1f3e4e580208f87 0x820dac5390369 0x42c01047e3916e))) (q (q (w 0xfd629c83f48217 0xa3a3f9c5391321 0x1b34010428f8a72 0xc7e18f80208d9b) (w 0x82401cca50041 0x14e43554811995e 0x207e4fb80208d57 0x822a8c5510041)) (q (w 0x280401048219936 0x154e2a98020905b 0x82419c53913b1 0x14e4357483995e2) (w 0x1f263e480208d5f 0xfe241dc8d30041 0x14e454143f98a72 0x94e29c8252907f)))) (q (q (q (w 0x82421c8f30041 0x234401048459232 0x215629c891690a3 0x82036c06d0041) (w 0x14ec010485d95da 0xa8e15180208a77 0x82020c5390081 0x150c010415d82ba)) (q (w 0x99e13380208a87 0x822afc55f0041 0x277c010415382a6 0x2ce059802090c3) (w 0x820c8c1910041 0x25c010405980b2 0x21b64398020812f 0x272439ca170041))) (q (q (w 0x1644010409d8a72 0x49609280208b23 0xda2010c6cf0041 0x14e41b343698a72) (w 0x14e6126889686cf 0x1eda367c8a30f99 0xf4c01a405580aa 0x11b659184ab08da)) (q (w 0x5d2255c1dd107d 0x7bc35948759202 0x7464eb81d08d67 0x126a43cc41314b1) (w 0x220616a87b30d16 0x127424c86b105a9 0x152441c8810f66 0x14741658c3504e6))))) (q (q (q (q (w 0x26dc536855d0b42 0x1eec23e85970f7a 0x1c0435c87b680ab 0x6a43d487bb08fa) (w 0x220c3d780550f52 0x1c8400f88810f6a 0xe8c24f86b080ab 0x15420c43a3874e)) (q (w 0x11f464087b680ab 0x104c0ac81388b43 0x1e9c03a87a90f6e 0x19f431d859b12a2) (w 0x2dac02a85a10d06 0x303438041398e42 0x1ac65b687a882b3 0x1a1e25784550d0d))) (q (q (w 0x111406c8511135d 0x27444bf86b508aa 0x1ecc20c86a71336 0x15409c87af0d0e) (w 0x4740b787408d73 0x114421484b312fe 0x1ea456881a10416 0x1eec00b841900ea)) (q (w 0x154390847d0e02 0x1a9c4e844518d72 0x1ecc09c87af08a2 0x6f4568405580aa) (w 0x114602a82d48273 0x274402083f516fd 0x1ef422887b3093e 0x36419d43f58b2e)))) (q (q (q (w 0x310c2888ae1088a 0xd8c09d8cc9085a 0x11441fa80410d6a 0xb321fac5970f7a) (w 0x2e62166c3ab07f6 0x126422e8b97014a 0x2e240c082cd074e 0x6dc098806f09aa)) (q (w 0x385c5c98d02814b 0x65c0d787410f52 0x1b424c8424874f 0xc7c3b683f30756) (w 0x124426c855887f7 0xec427c83950d1e 0x147442e87b518f2 0x1154328801700ea))) (q (q (w 0x102402a89c908b6 0x28d46d287b70f76 0x1ebc28184d51b82 0x62c0d187a90e82) (w 0x6243d987210342 0x358c63c40558e02 0x11761b68c9f1a06 0x6bc3d780a51b79)) (q (w 0x1c043d9845d0f52 0x81c2db445d80aa 0x1ebc3d4878706da 0x11743a08197032a) (w 0x6243d9870100aa 0x15463d86e080ab 0x16dc2c5836a840f 0x6b43d7836d14fe))))))))) (q (q (q (q (q (q (q (q (w 0x15437081890e02 0x1ea2103c207193e 0x154370820716c2 0x1c840cf8700840f) (w 0x15602a86e1040e 0x81e3a0818b0e01 0x115402a897f12c9 0x1ecc11084d31b4a)) (q (w 0x1c040d187af0312 0xdfc0c6436b8e42 0x3694269849906d6 0x1ecc38081a30f5e) (w 0x56439080550312 0x1ac439082070e42 0x2943a041598e42 0x1c043d48195040f))) (q (q (w 0x6321b5c1590f66 0x1543d9836b070e 0xdfe070836b82b2 0xe9c4f983570319) (w 0x6240d686e118f2 0xdfc3d781af0f52 0x15602a81590e02 0x1ea43a0836514e9)) (q (w 0x1c040ac81af032e 0x28c0ad437f80aa 0x2e441648131184e 0x1ea4370874106ca) (w 0x6bc0d6819706fe 0x1c040ac81890f5e 0x4c445d405580aa 0x1541b584d28147)))) (q (q (q (w 0x115462140558312 0x5663d98dbd1842 0x2b441c088670535 0x218419f836d0f52) (w 0x30843db8159031a 0x69427f862d00aa 0x13543d98dbd07ea 0x24ec3a041598382)) (q (w 0x5c608801700aa 0xf7418f41ad88fa 0x1ecc0d689c90537 0x1ecc052870107ea) (w 0x6b403d8206835b 0x6b60ac86e10f66 0x1ecc051c1b70145 0xf6451187fc840f))) (q (q (w 0xd8c2dc8cc90a3a 0x1ea420482870832 0x36f453f84d10dc2 0x81c3a087b705aa) (w 0x70c12c42d587ea 0x266c1058ce684b3 0x1eec02a84610e02 0x81c3a081590dc2)) (q (w 0xb5429d82590f52 0xdae01c8b710f7a 0xb540d683fb09a1 0x6b61b580170f66) (w 0x10f4201899b19dd 0x1546648c4307b2 0x1d0451181ad05aa 0x56437087b7082e))))) (q (q (q (q (w 0xf746644159840e 0x13f40ff8614835b 0xd5c15141ff84f6 0x6a43e241bf837e) (w 0x156a103c7bf0e46 0x311c3a5427b835e 0xb24007422d845a 0x8ae1c983910456)) (q (w 0x2fec4fa89d70ed1 0xb2607d8ba28547 0x1f6216ac1af0975 0xb562ad82d51926) (w 0x275c4be892b0ee9 0xdfe0d38b4286d7 0xd843ee89b1048d 0x8dc49888bd0d46))) (q (q (w 0x12d41ec8cf10806 0x165c0a287e712d2 0xac01480730c86 0x1b9420b87911a32) (w 0x8dc12f4247811e 0x1cc0928145107e 0x1b9420b87911a32 0x91c1744125811e)) (q (w 0x496014802b024a 0x4960928a2d0ed1 0x104c6d3844d167d 0x1b343c0424791ee) (w 0x29621d3c6c504bf 0x1eda1fdc7af18ee 0x154071878d10fe 0x10f44bf874108fa)))) (q (q (q (w 0x1ecc14d89c90f5e 0x35d439e429b8e2a 0xa6c23d83ad0f1a 0xf6402a897f0e82) (w 0x10f4259811d063e 0xedc3e183fa8537 0x1ecc02a847b075a 0x11f418f83d9087a)) (q (w 0x168438a43fb8e2a 0x2429081590f5e 0x1d040b785e70cee 0x38c02a829b0202) (w 0x10f4259811d07f6 0xf1c22d8a888537 0x35423d88730aae 0x18414d8761019e))) (q (q (w 0x10f43d9831f0966 0xa6e6ba878c80c3 0xd421e3c0611705 0x1504128821f0572) (w 0x104c6c2889f1a12 0x19f44a886830c76 0x2604419421f9902 0x1ea403a8a97136e)) (q (w 0x1ef43db878d043e 0x11f420c859b0b2e 0x53402a875f0f62 0x87e1fa87af08a2) (w 0x57c16180cb055d 0xbb41c240cb866e 0xae6179838082bf 0xb0e09f81430ec9)))))) (q (q (q (q (q (w 0xd161a183450fcd 0x8f21a8c27f1039 0x253c6d6424d849a 0x7d40f881f705da) (w 0x13e42d68c8687eb 0x7c1a8881d19d2 0x1ecc1fa825d104a 0x198438f873f0bda)) (q (w 0x139c476878b1afe 0x7dc0f887dd09da 0x168c33f425d83ea 0x33a41d884130d86) (w 0xaf441285ed0222 0x21146c184290aa2 0x131c12e80111afe 0x7d40f888ed0f16))) (q (q (w 0x982088c81d03ee 0x17b44d984f901c6 0x1c7c0a288250852 0x35fc330809b1b06) (w 0x7c427381f711da 0x202c00f81f509da 0x97400887b30222 0x982088c819103a)) (q (w 0x3d440e8ce909f2 0x10a42a885ed104a 0x35fc2aa8d830e3e 0x1ecc27684e711da) (w 0x229412e8011003e 0x7dc0fa81f10222 0x7c61ab83928223 0xe0a0fac8f90b0d)))) (q (q (q (w 0x1af441e41f78eba 0xd141a187be84bb 0x20dc27786f484c3 0x31843a142bd8e32) (w 0x69608881a48687 0x21221a2c1110755 0x44445d43518222 0xeae08889c88727)) (q (w 0x3a1fac11113a1 0x444005400f8222 0xfee08886de8017 0x1a02228c1110935) (w 0x444363445d8222 0x126e0888c208923 0x32f225dc1111805 0x44401744e78222))) (q (q (w 0x13b608885be805f 0x8fa277c1110f85 0x4443f9423f8222 0x140e0888da489fb) (w 0xea2aac1111995 0x444129403b8222 0x162e0888ada84a7 0x5e22d0c1111351)) (q (w 0x44427f41798222 0x556088815489ff 0xe1a110c1110441 0x4442a643878222) (w 0xe8e08883a28a9b 0x292166c1110599 0x44405140a58222 0x6fe08881be8147))))) (q (q (q (q (w 0x832088c1110455 0xbc460420d81de 0x1c1a115c1f30616 0xe5c4c245a38912) (w 0x13fc3f545ad873a 0x281c0cc819d0dce 0x13522dfc7d50e8e 0x102437387eb0376)) (q (w 0x211c200874700fa 0xe5c2f6ccfb080e 0x196c2f646158732 0xe5c3f785ad0d2a) (w 0x16b63f887930732 0x2ad44be892d0c5d 0x33ec37387470376 0x196c3518537082e))) (q (q (w 0x2a6427c8695109a 0x1fbc1ce8399072e 0x1eac00887d504fe 0x18522f6c7930b5a) (w 0x19863c986950cb6 0x227c01c82ed0e9d 0x1eac00887d50c6e 0x232c30a467f8b5a)) (q (w 0x28c39381a10cfe 0x1fd43c980110faa 0x1a062d687ab0bda 0x16fc67d88cb0cfd) (w 0x441cc86810e8e 0x198438384f503f6 0xe743f783970f26 0x16b43d585ed0fea)))) (q (q (q (w 0x168c483439d8fe2 0xe6c1cc83970826 0x1fc41ce87eb0fd2 0x1f0452687268b7f) (w 0x40c43685430e8e 0x1fac4e0862f01c6 0x1eac48a843d073a 0x6bc43c46618b5a)) (q (w 0xe5c38a847d0e0e 0x1eac00887d50732 0x16fc1ce87eb0b5a 0x19842df467f8fe2) (w 0x1fac423865d0bde 0xe5c3f88399073a 0x5143e4439d8cfe 0x27c08b83848b7f))) (q (q (w 0x1eac00887d5050e 0x19742ed863b0b5a 0x1fc41cc8397080e 0x6cc373841514b2) (w 0x60403987070312 0x40c1cc8397115a 0x27e09885ad0f56 0x6cc203807314a5)) (q (w 0x105433686e71196 0xe641cb890708ca 0x168c04f87e90736 0x27e3f5809f0fd2) (w 0xe641cb88790fe1 0x1eac00887d50352 0x1b9a08bc5a30b5a 0x26ec423841300d2))))))) (q (q (q (q (q (q (w 0x1e4c3f88073180a 0x1f040a282a5115a 0x1fb41cc83970b36 0xe7400887d50ed6) (w 0x45c3f485ad0f56 0x1a63f5809f0e4e 0x26bc14a836109d9 0x1f043fb8145147e)) (q (w 0x8941ce859b0b2e 0x40c03482e705d6 0x27c39381170fd2 0x1a63f585ad0f56) (w 0xe5c07182df0f25 0x1a43a3819d0732 0x16b43d580110faa 0x9fc3f8409f8fd6))) (q (q (w 0x22c67d865d1b2e 0x6741cc83970f26 0x443ea80690e8e 0x27c3f585ad0f56) (w 0x3b42d0862e80d3 0x17b43fa8b33085a 0x1fdc034868b122a 0x1f042d687ab0b2e)) (q (w 0x27e3f8839d0b36 0xd1431d815f19b5 0x185407681890cba 0x1fd41fa84d109a6) (w 0x165c3fb85ed0d4e 0x9fc04f8069073a 0x1eac00887d50fe2 0x2ae2034c7930b5a)))) (q (q (q (w 0x104c27c805f0a7a 0x205403a87d880bf 0x45e2e3824e813f 0x1da20afc35b18e5) (w 0x6a6095857b13ea 0x2a127c45b0b75 0x90c41f42959362 0xc41dd42df8292)) (q (w 0xe5e50c834486b7 0xd6c2388399886a 0x65c40a435b88fa 0x8dc15e88a116f6) (w 0x22c46187e70dd2 0x235c080875918de 0x21042cb87bd0f72 0x11f41ad898101c6))) (q (q (w 0x20c43dc801f040a 0x11d215ec5970f7a 0xedc1cb435b88fa 0xd6c21a847d08f2) (w 0xaf41ad843f11ae 0x29e438c42bd8b2e 0xb4013435b8e72 0xfe437a83fd08f2)) (q (w 0x8dc13982810a36 0x17ac308827104de 0x81426e847d06b6 0xd12013c5971062) (w 0x11d423c8435076e 0x22c420847d004e 0x134c5934027803e 0x11cc1d6873d0312))))) (q (q (q (q (w 0x11f401383d9095a 0x7c045813b023a 0x165c3dc81450eb2 0x13dc0648c98804f) (w 0x268434884f111d6 0x21d463785e90a8a 0x22c01380e302ea 0x51c0a288d70eb2)) (q (w 0x81415e811d0276 0x11f43dc8841003e 0x9e2cb87bd1062 0x23aa064c47d08f1) (w 0x20fa140c19505e2 0x3416f42bd8292 0x146a006c7b9004e 0xf8450c83391792))) (q (q (w 0xe6454240278486 0x165c01388d710a6 0x342ff87b909ba 0x99409e42df88fa) (w 0x7c058808b05da 0x1d640c7810508f2 0x5240a2873911ae 0x1f9c16f811d0276)) (q (w 0x11f400680110bfe 0x3632006c5970f72 0x443f382651b2a 0x17ac2f386110c62) (w 0x41400f808b02e2 0x1ce446b8759031e 0x4ec0a38149028a 0x443f387b9023a)))) (q (q (q (w 0x36c43542df8b2e 0x31bc1218301067a 0x443f3810511ae 0xbb41d982df0b2e) (w 0xbc0ee43398f72 0x24a21cbc2430482 0x443f3858904ca 0xce4174839703f6)) (q (w 0xb7c2cb82ed0766 0x137401343998f72 0xe642aa821111ae 0xecc19c82e9072e) (w 0xb7c3dc859705da 0x21ac4f78840804f 0x443f383dd0b42 0x2ccc48a88d71062))) (q (q (w 0x1ee42cb800d004e 0x9e16f898b096a 0x443f38bfd0116 0x62401343398b2e) (w 0x40c456818100e6 0xb7c2cb83390eb2 0x356c60d4027803e 0x260441f42df832a)) (q (w 0x210219cc0270f72 0x20546e8808b17d6 0x3454283ab003e 0x165c3ac83dd07b2) (w 0x51c0a284ad11ae 0xf843dc83390276 0x219431543398b2e 0xaf21ccc5e90a7e)))))) (q (q (q (q (q (w 0x1ee419c8999004e 0xb7c66c8162857b 0xd543cf41638116 0x58c3f3852b03e6) (w 0x31bc080801f0eb2 0x10d41a283b708f2 0x1ef415e88d7150a 0x26643cd8597004e)) (q (w 0x19aa0b1c7b90672 0x1ce43ac8a790732 0x165c08e813b028a 0x21ac41f82bd8f72) (w 0x340b1845118de 0x26642cb80270f7a 0x29220b1c7b90672 0x20546e884131b6a))) (q (q (w 0x1c621aac759023a 0xd54549886b057a 0x21040d684b5121e 0x9c3de800d07f2) (w 0x58c3dc83390b2e 0x132c29f861e801b 0xbdc07481970f1e 0xd6c6b6883082c7)) (q (w 0x8dc01387bd0116 0x165c3ac800d003e 0x243c3dc811d0276 0x2d6a013c7b9096a) (w 0x23c0c341ad828a 0x51419cc101057b 0x26841c387e686ab 0x321adc167032a)))) (q (q (q (w 0x227a006c0270a2e 0x165c18182070036 0x1c8c3e380390476 0x8cc0348db70b36) (w 0x1f46db86e30376 0x118400f8571044e 0x166c49080410072 0x347a013c073030a)) (q (w 0x110438143878882 0xe6e6ea801e8733 0xece013839d8b36 0xedc1ddc08b0ce9) (w 0x1e8422883fb08f2 0x142c4c081e30b66 0x9c006801f0a2e 0x1dc21f0c3dd0766))) (q (q (w 0x2bc0e5828b06ce 0x1c40398be1015a 0x2be045830c815b 0x12ba186c86f09d1) (w 0x2b21b3c345086a 0xfc1eb83ab1692 0x2f844598bc1076e 0x7c013868b06ce)) (q (w 0x341d983e11992 0xf844cc801f0776 0x160a013c0270766 0x12aa057c0af0116) (w 0x125c0b14367828a 0x10fc06784b282c7 0x1dea1d9c59b0eca 0xeee0a3899901a2))))) (q (q (q (q (w 0xeec33a8c0106cd 0x9c1d9801f0116 0xece28b84b486cf 0xd9c0828009107e) (w 0xcc42dc43bb804e 0xcc61dd800d0a1a 0xf2c1468595015d 0x72c21280ab079a)) (q (w 0x2f840398375015a 0x2ae503858d00e2 0x11c426884350935 0x21541b480ab085a) (w 0x1a2c1dd813b0662 0x2f840118105001a 0xd9c0188101003e 0x17941574031804e))) (q (q (w 0x14941ee879a8157 0x2be24d84d0815b 0x47c2e382990cd5 0x364c0b1411f80d2) (w 0x10b4057416380d2 0xef408f81630f8a 0x1ec04083450dc6 0x347c391898b1432)) (q (w 0x1040a584190e86 0xe411d87630f8e 0x5408281010062 0x342cd802706ce) (w 0x9c4a9839c804f 0x1e6a013c0271666 0x149c11480b1178a 0x9040a4800d10aa)))) (q (q (q (w 0x1b940c987448063 0xeaa057c1ab0e0a 0x4c41c940b1946a 0x65439c88150eb2) (w 0x47e0c481a1035e 0xf646468909080d 0x20f408680d30972 0x1cc01c82bb0302)) (q (w 0xb4c6138d370262 0x32642c3410d900e 0x20c46d388370d6e 0x11f420482f7088e) (w 0x134c26a883d068a 0x13fc51a87b91412 0x64c40a86f506b6 0x1e240868759032e))) (q (q (w 0x47c3f388070312 0x95441b410d80d2 0xbdc4188c8d0f4a 0x162c0778039107a) (w 0x1ce44d081a3102a 0x201c08f87e7021a 0x20540d286f4821b 0x1d644d081970326)) (q (w 0x25fc28986c4823f 0x10f40c4892b063e 0xb4c086800d023e 0x1b453983aa821b) (w 0x20c2de411f887a 0x1e320b1c0690112 0x13e424b84410336 0x66e11582948327)))))))) (q (q (q (q (q (q (w 0x1de20d5c5110cc9 0x8a60e981d91b52 0x26c41158b490015 0x956288832c8457) (w 0x89c0a4824305c1 0x394c2a18520852b 0x3f4309829510da 0xee42ec40fd8206)) (q (w 0x20d42a183010d9e 0x1f843a981950072 0xbb408e85d8852b 0x200c3a785fb067e) (w 0x65430980e3052a 0x443f081030ea6 0x2ccc11342958e26 0xa6407e82948533))) (q (q (w 0x10f44e340fd8c26 0x3f4153864313ca 0x274c27984c4852b 0x19041748ac50ce6) (w 0x16ec207840b067e 0x378c287829f14b2 0x1aec22d810b0e26 0xf641ee8345088e)) (q (w 0x12bc1d68033101e 0x11ec4e0847d09de 0x20d42cc88731442 0xe43e68da31ca6) (w 0x443f0881b052a 0x1cf2085c06901fa 0x310c08e83d90ad2 0x12cc25783ad0ea6)))) (q (q (q (w 0xa564df847b1242 0x356403883551271 0xa340d789331866 0xf4c389880f04aa) (w 0x12743d089d308fa 0xd142d088b310a6 0x443f083d907ba 0x5b4013884101fa)) (q (w 0x42c113829d0532 0x28bc1158cd684ab 0x954664890f096a 0xa5421a829902da) (w 0x3f44208227004e 0x8ae07e82e90216 0x12441cb80311b21 0xa74115821105ba))) (q (q (w 0xa6442082a502da 0xc32018c10b044e 0x1bbc11b80ad0b42 0xf142e9837104e2) (w 0x11e4490842d0ea6 0x271c019802b086a 0x9c00887e1004a 0x2104509801f0532)) (q (w 0xb9c17682eb03f6 0x3f408582270062 0x9448a81da804b 0x42c14c803105d6) (w 0x3a4140402581fa 0x244f2402b8e26 0x89a018c0d5019e 0x33c2104033828e))))) (q (q (q (q (w 0x2040438116815b 0x2a6c2f488f11bde 0x2dc056880101ea 0x4fc3a9811d0efa) (w 0x1a401980310f6e 0x267c21088008103 0x4fc3a980cf0102 0xcc01887b71056)) (q (w 0xc609a813f0e3a 0x89c019c4430966 0x20406c89a28103 0xc43bd84b88103) (w 0xcf401888a8810f 0xcc42080310102 0xc40408336815b 0x1c4c16f87b68063))) (q (q (w 0x29f205bc01f1116 0x8dc1ec89ed119a 0x26bc4878b1100e6 0x10fc40080d3179e) (w 0x21c21d80ad0aea 0xd841ae8db1003e 0x2b601880331082 0x36c405680b70ea5)) (q (w 0xd641b0835d0fc2 0xc419f80331082 0x89c040808701a6 0x81410640318066) (w 0x20630787528067 0x1712002c0690009 0x1a42e3408780d2 0x2de0348644815b)))) (q (q (q (w 0x16f2067c0690c2d 0x1a403240d580d2 0x3f60348b1e80cb 0x80a085c0690a45) (w 0x1a4061411780d2 0x4d60348da68187 0x33e20edc069175d 0x1a400e420380d2)) (q (w 0x8ae034839e803b 0x44a12ac0691305 0x1a404a411380d2 0xa0603483ea812b) (w 0x91a00dc0690035 0x4ec416406980d2 0xa360188688848f 0x2c8a14ac8ff0f01))) (q (q (w 0xd6422e85b70ada 0x10f42638863106e 0xa6614a871508fa 0x19dc14c84ef101d) (w 0x28843898a790bce 0xa6621e80110f6e 0x1c5414ec49d09dd 0x25cc41a429f852a)) (q (w 0x20dc1ac845d0b6e 0x19dc14f880f10c6 0x1c4c2f485e710ca 0x11f414c80e302de) (w 0x1edc39987150e3a 0x59c08e82950022 0x5143a942998276 0x4044d942998532)))))) (q (q (q (q (q (w 0xa6614c878085bb 0x19dc08c814f0995 0x29e42f485e70bba 0x67417880e916a6) (w 0xa9c08282ea829f 0x1ccc0a7871285bf 0x1f843c0811d0276 0x1c5423e880f0532)) (q (w 0x10f44e382df0f6e 0x53c0d68752829f 0x8614f82950042 0x26e20a7c29d10e5) (w 0x138404a41ad8022 0x6a600881a8812b 0x5f214ac0110dd1 0x44229417d82ce))) (q (q (w 0xa7624484568533 0x33a021c1ed0085 0x99c1d340d581aa 0x9f403e826c84cf) (w 0xa7e188878a84fb 0xb7e0088bfd0fcd 0x1f4c37f851516b9 0x190c11280110636)) (q (w 0x24fc41b42258fa6 0x1f4c00887e7054e 0x1dfc11242e1803e 0x1bfc17087590152) (w 0xe02112c7d3054e 0x1f9c34e82ed060a 0x34cc08e801f0022 0xa9c0f981ed06be)))) (q (q (q (w 0xa7a0f9c33f0022 0x223214fc225058e 0x91c11b82c784ca 0x7ec10a81ef06ee) (w 0x7cc14f874f0e6a 0x7c00887e7067e 0x20ec17341f3863a 0x1e2a10ac2a70e6a)) (q (w 0x89418583110eb6 0x7ce0f98215063a 0x235c1af81411a65 0x4407c80ff1076) (w 0xc443c585bf054e 0x1d6418e82250616 0xb1c00f40f983e6 0xcfc0a0833d046e))) (q (q (w 0x1cd410a81fb11ae 0x1d6407c86790e9e 0x443f382a703e6 0x1cd448e88d681f3) (w 0x1d640c482a70cf2 0x20520f9c0f905be 0x34cc38c8b8b035e 0x1f244b48c5700b6)) (q (w 0x443f382a7067a 0x7cc07c82df0eb2 0x4bc50f873883e7 0x3e416f875903e6) (w 0x1e207cc0110fce 0x3bc03cc8071c1e 0x9720f9c8070e32 0x24c433b84cf0072))))) (q (q (w 0xa0400f4225898e 0x1d6457b8be30cba 0x105404c8789104e 0x1ef400887e7100e) (w 0xf0c38c409983e6 0x7ce40389310cee 0x7cc5f180731241 0x26604c8807082a)) (q (w 0x2641128adf003d 0x1e4403841501c6 0x2661798aa680f3 0x1f820f9cbf10889) (w 0x2b4c23340818102 0x1f9a112c63111ee 0x372a0cec759033a 0x2818826)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1787947744971800582),(5,98967590600839),(6,16913195123),(7,98967590600843),(8,1581239),(9,5387097863744825860129),(11,14362787926),(13,6510960528476104438311728361766941),(14,124836680528061379620634655),(15,46),(16,118210050277488),(18,14429905008),(19,14429347855),(21,4132363436726442835999),(22,118761685377159),(23,6899911046515666509959),(24,1204336),(25,93696215596118192817561625),(27,3837386685927330725902),(28,2039994),(29,123707608793247),(32,12483534963),(33,524949448326762066995364200593),(34,31133049921837739807072278),(41,123159730987032),(42,12214255649),(43,2398324453952106733582),(44,105562713768000),(47,299616250293804031866558930976),(48,118209714733110),(49,12618117938603604238358),(50,2028369718219765427300904573444102),(51,16980541645),(52,8376924878735887951176224853385250),(54,14497276018),(55,123708548309149),(58,139102583791803),(59,36573585072016539659739153),(60,76170222400688170847174673),(64,105563720384545),(67,1823976541990764550),(70,123149664657432),(73,10604380303),(74,4132543599405718667321),(75,139104932790386),(76,7626953570371634206016490975977494),(77,1121530462801936498),(78,950359589014364275),(79,8265105218154795892800),(81,15100797085),(82,1013429225385091229),(84,102816283877515),(85,1139510773296545907),(86,1841990940500246534),(87,105563720646689),(88,1013429227599962257),(89,869297544567668850),(91,1824012830304206920),(92,307042076661072441721976324130),(94,139101845553323),(97,34456525915544701768908806),(98,16912957464),(99,4612231018311381049395),(100,118210788769881),(101,56826413423914242232500339),(102,36572404367797585294180384),(103,1747451636638908488),(106,247613398103517339262421909510),(107,100948995705517228201410630),(109,1121499123834839191),(110,4464580488031405129753),(111,14362001441),(112,15101263905),(114,136351723864161),(118,139104932790485),(124,1135009922716500082),(126,6937411062853300203674309803769890),(131,819742004003135622),(133,4575283473772280610860),(134,1134975279509544985),(135,138550948626460),(136,7121289983750571204747),(137,123323420671525002857349152),(139,30225322453892447301099559),(141,1116979573369020446),(143,15101255794),(146,58035339139938382456430656),(147,122105197422654854925770786),(148,12483190886),(149,824246153520504977),(150,118761685926097),(153,8264983604474263158880),(154,1022572930636008767783925579810),(155,68010010295535138146623521),(156,9150598470542459920441),(158,19647110820264355939172366),(165,837756402579759239),(167,123709487759474),(169,842274297670189170),(170,869298094189404320),(171,15533275505033396830264),(172,123707273224246),(174,6862796847897752903769),(175,842272646657949843),(176,6936696435076882448523),(177,1751926095852224527),(178,34155733468816078933450784),(182,842273747645841542),(187,1139514622124212257),(188,123707608793245),(189,123709488103448),(190,8301877106358865879063),(191,4169432573505733533710),(198,138550948839478),(200,869297544567799922),(201,450646748475349847344255541265),(205,1121499123834781831),(206,9298023791147810037793),(210,123709487816849),(211,85771571437601),(212,824246153520488512),(213,9335169510566478045299),(214,869296994677686418),(216,1116971880478400527),(218,16912572531),(223,7121285471904203939954),(230,463043376060961994285355622414),(232,554662123266328911722218397792),(235,247723820377620494),(237,8782530966035846037480816169443342),(238,94018043199622),(239,98416089710726),(240,124804368777350),(241,1139540460647653546),(242,56080931741719),(243,92918531571846),(244,95117554827398),(245,99515601338502),(248,869297544232173725),(249,8301998719497831317619),(250,1544801199621603384),(251,1441231049958326304),(252,23757471843),(254,86743637538542289527496718),(255,4169428075403597389838),(257,15052993577442018426905),(259,8265006138415385100321),(261,86749762154834328348262425),(262,11437526309087280939033),(263,10847144912192706764806),(265,12215189671),(266,846779546632380530),(267,12618117929805699014681),(269,237499880882190),(270,83022792745098),(271,119309226369078),(272,1121520015226699921),(273,100617193595030),(274,1445740148687560726),(275,12483190896),(276,24025686051),(277,2312449739784081361135496562212887),(278,123155906789409),(280,36573806464460724954718233),(281,1116994966531817529),(282,1117015867252408409),(284,14362820694),(285,136351925076083),(286,1342104577746755594),(287,9334894775043940892811),(290,4169428079252425007121),(291,842273747042017394),(294,1342132616232787978),(295,1139540462661181628),(297,1139545410999943283),(298,1072086299564922611997169942559),(299,12323244775540838023215),(300,76473708689101886483497117),(301,9335169500119573987485),(302,9298276029016866521177),(303,124259243548786),(304,1135012671697158205),(305,20106906153538239719257918478580187158),(306,1135012667535532079),(307,1017931725500735602),(308,8265105217604838694970),(309,11142342363015744405542),(317,1008911876157349921),(318,1360122824748253201),(320,7748141471044366229518),(321,123616834470152191827386402),(322,1139516821147631786),(326,9262121072),(327,9150593984536695955545),(330,7121285479051029528691),(332,1116993322700849286),(333,100066161770511),(334,3800466176179932749849),(337,64986847074673984699244608),(339,102816619585650),(340,9150449851754554531870),(341,102816350888050),(342,837769598330101906),(343,819754100241612915),(344,79171682705455),(347,6957173539756478022558477596229657),(348,11806461178467179749408),(349,87971601817735),(350,716157013214765191),(353,837756952268292154),(356,8265109706363072757856),(358,64080780079406053927919770),(359,9150449853955188408377),(360,2039867),(362,123158188490785),(366,8302003213202726535303),(369,34155991763778153507848224),(370,1116998272918880313),(382,12322825909438941159438),(385,123157785501792),(387,299615645461932312132623532057),(388,9150593972433880285216),(391,1135043461982658740),(393,139104932602037),(394,968374535333167168),(395,1540331134025130066),(396,1116998823077740688),(399,14430060658),(401,160950038534037874867708354574),(405,57128054056024804384047118),(409,15033565265),(410,827043686792081221253765259274),(412,968361341395017863),(417,837756398619541537),(418,14228750536),(420,123617277192009961460531234),(421,869297543829495962),(422,15101255704),(424,119311240405195),(426,968376734893351047),(437,8265109706913365500000),(439,711647910324215838),(441,86445280044018645567012895),(442,1008893184392421391),(446,7627097171416228316218063256559649),(447,123155772473377),(451,460550268863464905137457651744),(452,972895726676861066),(453,86868935172111),(454,86871888756769),(457,15100805274),(460,460550268789632889545193611296),(461,102265185058831),(464,34155733468828174500757526),(465,9335065930524633178227),(467,1017931725769457778),(468,13208985736351622815774),(469,123709622509772),(473,1400986),(474,74959230379077708355452953),(479,130568453148416927244681254),(483,819717807968346135),(484,15637995654),(487,13577312604387119996975),(488,1116979574979878942),(490,34155991790804699544371238),(493,181424519471114),(495,115462479495307),(497,16980058293),(500,138550948528144),(502,64987216131165294085488786),(503,1139547610090487922),(504,26599578080260235488075793),(506,136904298930380),(507,15638003879),(509,1139547610761756872),(511,123709555220625),(518,1135030261869674529),(524,102266796138550),(525,9298280510623912878195),(526,827018904956652917954401984559),(527,968389379277144214),(529,12618482758210296528918),(533,127243907148985244444270679),(534,139103322185943),(535,1121502422638174368),(536,1522279351851835410),(537,9150593966938469883951),(539,100063075033111),(540,14295916658),(542,14430134386),(544,36574175471427282517884953),(545,14161174642),(546,963886882650996851),(552,136903762043084),(556,34156139337718097458356256),(558,1139547609486778482),(559,123152147685407),(561,240186967199448545411949912086),(566,5030592244435372884401791496732807),(567,6641625096039064371233),(583,123698749366295),(585,1585333595798052896),(586,1116998823077904544),(589,123709286916241),(592,11437373171306787553299),(594,1022573837773095336522956595222),(595,8301904116418535981072),(600,128107601912018),(603,1139547057717338269),(605,1121502422503882887),(619,76171477090079192420450460),(621,124258908258418),(622,1859699),(623,97863179329587),(626,123155906347041),(627,842273747646120104),(629,1720459),(630,98967590625448),(631,123709488169074),(637,106394622720071898432667680),(638,9335065930524633210995),(639,136904298438801),(640,13282196222757367775272),(641,123709286506641),(643,105559626489920),(652,102816619348115),(656,945858186933665938),(660,4543559366863436102777115330863136),(662,1116998271308333089),(668,91277921235013572783104045),(669,139100368904306),(672,279805884528870633537433624608),(676,869298094323687600),(677,134705409843314),(678,9335174015815440072885),(679,134704335839346),(680,1121512317907263602),(681,1139547610090717298),(683,134154512908402),(684,1099002567986659442),(685,123158187483160),(687,134152969150578),(688,12322934004626560901137),(689,299615645498780756036223762457),(690,13208706492833760591930),(691,139104933027954),(693,48362899551842422576168988),(694,139104664330354),(695,139104664068210),(699,842271545871089778),(700,1117010367815032890),(701,824246153520488583),(704,138549069242398),(705,1116979575516766238),(709,123708011667615),(710,864777994169081871),(712,76171477238713925323776114),(713,118211057238130),(718,1103499570611110003),(720,9187446939189165613191),(724,1017928977057505394),(725,14295449714),(727,98967590600728),(728,9335156007464110366890),(730,36573216092080926179401742),(736,14315123789751604543522),(737,2312442300355490579888528234397714),(740,15089887040847405711394),(741,9298276030116244635762),(742,16912269371),(743,864778550032515136),(744,106115422830749),(746,4317051569790614134802),(747,3481873),(748,19647258430245742634549270),(751,3547417),(752,1292558934397468686),(753,3416349),(754,16980025523),(755,3383583),(759,3547423),(760,138550948061255),(761,14647165183078376472610),(762,13208332681419566800943),(763,217711624732730),(764,219910647988282),(766,3186983),(768,16979959965),(769,138550948642831),(770,3186987),(771,3219755),(773,139104932954226),(774,10551974489564368805902),(776,3481903),(780,102261091606586),(781,96718677764131256539545629),(782,224308694499386),(784,2548015),(787,3547447),(788,139103456288956),(789,13872496542762075086873),(790,1117010367546597430),(797,3547457),(798,16912957542),(799,31435871654537908059422734),(801,842273746773524594),(803,1008911873942495263),(804,12322934004627232448526),(805,3187019),(806,3252579),(808,139104060350578),(810,118211593429015),(812,2951812335760220307470),(813,3514703),(815,3187027),(817,106390084357094681826557981),(819,3285347),(820,837768498281513018),(821,36572035410387666330664985),(823,3514711),(826,711649014735487006),(834,9298023790046486437952),(835,119311374565491),(836,80273610948720),(837,139101979762803),(840,3449191),(841,711654509876879385),(845,1139544861982597307),(846,842274297670336626),(847,869297544030838929),(848,702641815480746012),(851,14362976371),(852,1116972981198831736),(853,851280397144834163),(855,6899902026121064046707),(857,139104932520117),(858,1139547061006049395),(864,864777993162448926),(868,11806208973589243494429),(869,963870385950048399),(871,864793393506418749),(872,34156139261156903793066016),(873,124259243827314),(877,1504264402646474766),(878,26296202859679909463449626),(888,56826413437437135541125235),(894,1139547610090455154),(903,9298276030114096889970),(906,118761685311602),(911,134155586953330),(916,103375628089502813068115986),(919,4169401058205423108110),(922,842274297670066290),(926,2730433392477196206094),(935,842274297670320242),(938,1139547610761625714),(944,819735405792378934),(946,837749804301860922),(948,864771402066083904),(951,1072087206259336866963938205728),(952,9334921798841533825192),(954,1008886590141939808),(955,123158188507169),(960,14429667442),(961,106114483200145),(970,2398342468351690014751),(971,10551929453568162258958),(972,1139516820946133137),(974,139104932561010),(975,6936818044912748806259),(977,1654867),(982,4169256927072885145631),(988,16912957555),(996,842273745968218226),(999,1013428127148540018),(1006,864790096045736000),(1009,842273745699651698),(1020,279794096099992167325771186190),(1032,1139513522344271986),(1039,1042382087290659613793833115686),(1040,1139547606802047090),(1044,123158188392481),(1046,842273747041992818),(1052,846779546565034098),(1055,6899902032168378056819),(1056,16912375920),(1057,102816619323506),(1061,11142342353119804121105),(1062,3383655),(1063,12618009843414642122777),(1064,896319142465953906),(1065,972895730502393991),(1066,9334894774494520754291),(1067,1117015860474355808),(1068,136354475065433),(1069,544997684366024793),(1070,139101174407282),(1071,1585403414786572320),(1072,139102516641906),(1074,3449209),(1076,299616552525263421529146122272),(1077,138555109081203),(1078,102816619257970),(1079,1117015867454554321),(1080,3383599),(1081,118761685434482),(1082,16624574865262352122691598),(1083,36574286124865180886564896),(1085,113643491678320666228826199),(1086,1135009371282333711),(1087,34155733468806181718056982),(1090,36573843430029008950460454),(1091,626471408522799969683701620768),(1092,3481959),(1094,19647258394225192691089440),(1095,34154552733070276901994527),(1096,123159664599129),(1097,9335151485171711508636),(1099,11142297321521979711530),(1101,34156139369243293977493518),(1103,11806425149669892284448),(1104,14206428078128464511811598),(1105,864776897878794299),(1107,7464798280505647068122456495882272),(1111,41209962559973849833544311090189664394),(1114,14508844018487257410519054),(1118,103366643761311),(1119,19647258394216945615552526),(1120,1121499123901980838),(1122,6973580914923319853086),(1123,3514721),(1125,3481935),(1127,3449143),(1130,157232310509590),(1132,9298010295745849467036),(1134,139101174341792),(1135,123158187483167),(1136,3383607),(1137,36574286084320138514333728),(1138,2629943),(1139,19647073926779507122053142),(1140,2810167),(1141,16926990828142991851642902),(1143,9335065930524431892640),(1144,3449175),(1146,26599578080260235488083990),(1147,3383639),(1153,11474311710845455228953),(1154,3547439),(1158,9150593984536427307062),(1159,13557522591),(1160,3514655),(1161,9150593972441799458873),(1162,14429905043),(1165,1139516821147631770),(1168,102815008735374),(1170,824241204979908742),(1172,19647258394225192422604814),(1173,118208238706835),(1174,100616052662419),(1176,3383631),(1178,10588822942266880737311),(1181,26599578080260235488075790),(1182,36271648796553706417479720),(1183,56523849616816649693036575),(1184,837755299443515453),(1186,13208413754460270542886),(1187,19647110820264355939139598),(1189,14508844000472858901004302),(1190,837756402579324955),(1192,3481969),(1193,1302667),(1194,279794095989347741577211330592),(1197,11806208971939372072977),(1204,102816753819802),(1207,1139534964297400475),(1210,34154552733070276633559054),(1211,12987052816778924843040),(1212,19647258394225192691040270),(1213,136352327213111),(1214,87971601719435),(1215,14094393503),(1218,13208332681418425950255),(1219,31435871654542306642878486),(1220,15237537589268316872726),(1221,14430150810),(1222,16979501165),(1223,13577312604388730609711),(1227,1008906378532102201),(1229,117659959279639),(1230,279794095952431733781381193750),(1231,3800421122590466367502),(1233,14094393491),(1234,16980476085),(1237,16980082797),(1238,16979435581),(1239,102816283967647),(1241,1013416029702013078),(1245,79169199677487),(1248,118211594076294),(1250,85771571175457),(1254,7084297404314104045593),(1255,123709018071197),(1259,968361891486376071),(1261,13872496542762007986201),(1264,117660629655616),(1268,151046518514938761147261861910),(1269,106115020226720),(1270,100063074705447),(1271,299615645461891771489036132384),(1272,1734183115005916078102),(1274,87421711687819),(1277,1117016417008984224),(1283,105563720744993),(1284,15101141152),(1285,139104060383445),(1286,30239724199960),(1287,1121530462131003561),(1292,1679514),(1294,12986944727638752886809),(1296,118211594494102),(1299,118211660873787),(1301,100614307520609),(1302,12550529163),(1303,6973675491067398676618),(1306,123708817023121),(1308,11806479192865420607517),(1309,79172353925153),(1311,103366643826847),(1312,1022432576684834975),(1314,29319698144468883111936022),(1317,4169297444625050714129),(1321,87971601817742),(1323,139103389196475),(1324,3579064711052293357600),(1325,1504264404458881038),(1326,15975173134247602159645),(1327,26599578134303431016497166),(1328,29319698112917294823981078),(1329,1657386792527921249),(1330,26599578080272879938953242),(1332,36574286124867380379582496),(1337,1720525),(1339,12618090908207934595091),(1341,34155733405747540530479118),(1342,1504263854031978510),(1343,123709555220637),(1346,118761685926023),(1350,1121523865061089449),(1351,1657386792527863856),(1355,106115422896285),(1357,10551929453568162258970),(1358,123709555220639),(1361,34155991619645371098333201),(1366,1008905284121591904),(1367,824246153117778006),(1370,824246703410520199),(1373,4169279430226541232145),(1374,1859794),(1378,4464548965583463874585),(1380,1062973770430914733),(1381,837755296960430113),(1382,12987052816778589241376),(1383,96718234826095207838384153),(1384,136352328237113),(1386,475423987039837875248516300822),(1390,4169450606598088638534),(1391,12322888965331752443921),(1395,111230510470421426278826073),(1396,1134975279509528599),(1397,103674723629439686550159392),(1399,102265185525790),(1405,79172353777679),(1407,824246703410593939),(1409,680011),(1410,34155991687204313848217632),(1412,139104060186781),(1417,86867257647134),(1418,2908499),(1419,123155906691105),(1420,183624683593798),(1424,1504383700329660486),(1426,819734300173066256),(1433,1532043),(1436,1139516821147566234),(1439,1540287703315832914),(1440,968372336846889098),(1444,16980074669),(1445,139104932552885),(1450,963872585442344983),(1451,67705232969259177191153689),(1455,819742553758736438),(1457,1116992769119412278),(1458,136351656190009),(1466,115462278439071),(1467,102816485294234),(1468,819754099772031030),(1472,34155733486824979280683033),(1474,86867928817694),(1479,1117027412326662344),(1483,117659959222411),(1485,1616854395612930118),(1490,98416425255046),(1498,968376734960574611),(1499,247723820646129687),(1507,11807033199941621514272),(1511,116009148244110),(1515,1121502421430042769),(1516,828762947891486858),(1517,1008906378531954727),(1520,86871082655759),(1521,1504258906229702670),(1524,1589895470011703334),(1525,4169401058205691543566),(1529,31133086873864435977625614),(1531,6862891410292029530137),(1533,968361891486474387),(1539,968383331963191431),(1544,100061397180470),(1545,435806883542358030672054009992),(1548,1121502421899878560),(1549,10551785333982039891993),(1550,7969961829223346978962),(1554,837701420219359255),(1555,106113543676046),(1558,1585329197751697440),(1559,13577348635934797389872),(1560,111225640025577860217970735),(1561,139100771664029),(1562,1139516821147680944),(1563,1932106369059225632),(1564,711604479078096926),(1565,819741997962567710),(1571,86871888371745),(1573,138549068783646),(1574,138550948642846),(1577,819690869598052391),(1578,12322934004626560786446),(1579,824252750724522122),(1580,136354474958935),(1581,648584872768233488),(1585,14295900304),(1586,136354475982937),(1589,5756041752418271895585),(1590,9187347845151808798750),(1591,16912375832),(1595,100062068351030),(1599,4169432570757491458065),(1600,1585329197751664672),(1603,13208337187767973240879),(1604,16926990828142991851642905),(1605,36572035396880715940618265),(1606,138546787311687),(1610,7121168378859754864656),(1611,7121168378860896133150),(1612,1135043453861634153),(1615,1139516820946149533),(1619,58337459954917691727519774),(1622,57124143269711187126960142),(1625,31131869222130632009891854),(1629,124806650757288),(1634,13872496542763753201720),(1636,13557522589),(1641,75263934283211826116313222),(1642,31131906138136776894832662),(1649,13208413754460270772262),(1650,968375087236694151),(1657,1116992771199459367),(1662,12322888959833321889823),(1668,11806425149670160719904),(1672,1771099121151472033814),(1674,138553499009120),(1676,105562780344367),(1677,86868264230945),(1678,869297544030847121),(1679,12483190808),(1683,11806461196059701379097),(1689,76169411027718040785748122),(1691,106115422740637),(1694,1657386792259166225),(1702,1121502422235340957),(1707,436896997509955606),(1714,36574175471427282584993817),(1715,14508844018487257410486286),(1717,138552827338838),(1720,26296534923593984359268377),(1721,279800745413397015364444094489),(1722,819741997224288271),(1724,1288055334098952214),(1725,10551929449170115747865),(1728,128107534418070),(1732,864770297587687439),(1734,96723363430780763346690080),(1736,1139513521673158810),(1739,1072111387911702669827462397966),(1740,37783396393906147640672288),(1744,864791189852258327),(1745,16912957552),(1754,253967),(1755,105565599457344),(1756,138551351525440),(1758,123709554925713),(1760,123709554942097),(1762,1139535513248047272),(1765,945799904360652814),(1767,138555109621880),(1769,12148154512),(1779,12618117929806504124441),(1783,7516905543),(1791,6641602578040792817697),(1792,1139516820207952017),(1799,1135024762163830873),(1803,1121502421430018193),(1815,31133086873872682381991961),(1819,968389380955103382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546734 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa7e1d884891275 0x85a163c6a30a61 0x32b216fc7131bde 0x4ec06542e181c6) (w 0x6242cb88c50082 0x44623819706f2 0x62429d825a8197 0x6fa173c0cb188e)) (q (w 0xb9c62681bf8276 0x32c62384c7162e 0x1740f040cb832e 0xaec69b84b9074e) (w 0x10f40088131184e 0x275c2b542e79256 0x62449582e7034e 0x15aa174c0cb0346))) (q (q (w 0xbae0d389d71256 0x96e64f83e304b5 0xba4065800d0312 0x68c0c480cb05d6) (w 0x2c5c3c18c6c8197 0xba470b8ca685d3 0x37fa174cb17188e 0x2f5c391869f085e)) (q (w 0x4bc1a542eb8312 0x35343c184ed0cd2 0x32c5eb81a305d6 0xc7402041a38312) (w 0x32c16881a285d7 0xabc54b80388347 0x69c6a68bfb05ce 0x32c00881890346)))) (q (q (q (w 0x6240cb80cb05d2 0xafc2ab40cb898e 0x32c02941a38596 0xd343854053898e) (w 0x69e5fd81d08197 0xdb40c081610591 0x14c0c481311a2a 0x60c164805b0696)) (q (w 0x14c0c481310302 0x67c1b586ea82c3 0x32c0c481610e56 0x166c1d3416180a6) (w 0x24ac16181e103a3 0x6244eb80110312 0x7840e88764857f 0x4415f89b301f6))) (q (q (w 0x7460c489d702c2 0x5144d78b411365 0x275c5da82bf83ba 0x25f40b0818903a2) (w 0xe8c18f41d18312 0x135c6e988d88593 0xd4416442cb8632 0x127c1d582cb09aa)) (q (w 0x5840c48a9d0932 0x4405241d183a2 0x7460b081d114fe 0xafe0a282dd057d) (w 0x16c02e82950b25 0x2ed40a28183057e 0x5860c4816103a2 0xdb418f8629074d))))) (q (q (q (q (w 0x4418e82eb1a2a 0x7440f887c483a3 0x7c60d280530312 0xd94035811102b5) (w 0x1ac0af877480d7 0xa241458aad0266 0x1bc43cc800c80d7 0x44600480110276)) (q (w 0x225c099c62105b1 0x8dc4068bdb02b7 0xbdc03581110322 0x9cc008842f1026) (w 0x2ab41b2874b01d2 0xa2c065801f034a 0x7443e2406b8512 0x6240f881a500d6))) (q (q (w 0x584029801100aa 0x62405884d280a7 0x14e0b08053045a 0x4412c84fd10b9) (w 0x34277406b893e 0x1ac006831e8163 0x134c26a83ab07e6 0x584029838d162e)) (q (w 0x77c38740538312 0x10b4269406b83c2 0x20a40c4800d0223 0x1c920afc08f00a6) (w 0x5864e286e5033e 0x4040c4815f0309 0x7460c489d682bf 0x57c0e8814f1051)))) (q (q (q (w 0x2ba0afc0530202 0x14c0e8ca07034a 0x57c029877702be 0x14c0e8877682bf) (w 0x6760ce881483a3 0x1da2052c0a509a5 0xeac28183df138a 0x24ac0af80e10932)) (q (w 0x6240c08103014a 0x6840bd40a580a6 0x50c09885cf0d42 0x24ac0af8053014a) (w 0x166c16140a58312 0x50e052843d02be 0x7a40f381a10b5d 0x24ac0af86a103d6))) (q (q (w 0x25f44e2417b8312 0x1b920bdc18902f6 0x1da41a6819f12fa 0x57c029817b0e4a) (w 0x273a0bdc1891256 0x50c0bd806f059a 0x1be0c480a5086a 0xd12052c05305a9)) (q (w 0x63c3a141439442 0x1bc0e8417b8e46 0x4c4020878080df 0x14c0e8806f05aa) (w 0x166c0bd8db680df 0x2ed41f6417b8082 0x62403781810206 0x60c02e805b03a2)))))) (q (q (q (q (q (w 0x1bc0e881890282 0x2ed4009876880b7 0x14c0c4806f03a2 0x69409b401382be) (w 0x1bc0e88bb50ed2 0x4c0af80530312 0x16e052801380b6 0x20a40d381af0545)) (q (w 0x744009805b0ab6 0xf6a009c18900a6 0x11d2029c0050c9e 0x8fa02dc43f01f6) (w 0xa4426f406f8292 0x29610285f505b6 0x287453489890ced 0x5061158a44826f))) (q (q (w 0x366456285a514d1 0x264233415f8602 0x26643288cf11e2 0x63e0ea81d304e1) (w 0x1e5a0cfc0f5078d 0x2b434641a7926a 0x138c29940ad83f2 0x85c38241d189c2)) (q (w 0x102c25f84cc83bf 0x44e101811283cf 0x7a60f382f90b92 0x18e400d88c71599) (w 0x9fc389401b8826 0x25dc616883483d7 0x13842718a6283e3 0xa563c08238847f)))) (q (q (q (w 0xa8e0e9826b0ef9 0x1c0a15fc1eb003d 0x1f343e58413060e 0xb0e181859b0476) (w 0x2e203cc0790de9 0xdec617853704a2 0x1c4427c82fb05fe 0xc04389870d0df6)) (q (w 0x8cc434801e8173 0x4a411384f90b36 0xcfc3dc85b70aba 0x3314573858684a3) (w 0x18d431b886512a2 0x8cc164c4f90702 0x4a43dc822704a2 0x946161823b0b36))) (q (q (w 0x126c26a42c39b6e 0x95432e42cb8382 0x1f1c00f827f19fa 0x1eb400f42cd8ec6) (w 0xb760828a2a85a3 0x2912173c11d0f01 0x121c209872f02d6 0x12d41ec82cc82d7)) (q (w 0x8e43e5811d0f9a 0x20aa166c2c305ce 0x3ac15f42e785a2 0xb9c00f8795008a) (w 0x10f425a823907b2 0xb34161811d0966 0xa5607a829485cf 0x50a174c9e90bb1))))) (q (q (q (q (w 0xcfc1ee850f049e 0xe9c43982b9095e 0x14820a1c43d00c2 0x1b8c14087c5034a) (w 0x5c42f589511a7a 0x1f3427c839b02ce 0x1f440b3843d122a 0x199c2fc41a58f96)) (q (w 0x17a4348856503f2 0x8e41d8839b02e2 0x59c3e887cb034a 0xc8c1908382834b) (w 0xb461688024849f 0xbae41a87f9003d 0x12bc2148de7057d 0x1eb41278a7d07b2))) (q (q (w 0xb4411c82eb003e 0x17ac46585e911e2 0x36d40b885e70c62 0x69616182e7034a) (w 0xeb418f83d90e79 0x93e21e82dd08f6 0x28ac0ae87a3167d 0x20d41408812857f)) (q (w 0x1f1414087cc85a3 0xbcc0a180e305d2 0x5c42f3863105a2 0x1b20a1c061087a) (w 0x50a168cc8108fa 0xba20a1c11f1b6a 0x6943e887bb12f6 0x320441542eb85ce)))) (q (q (q (w 0xa0a17cc48700c6 0x1f1c3e6861d056a 0xae417486dd070a 0xbac105870105e6) (w 0x179c34886310452 0x8e40cf816f0bd2 0xb0c0d282e70286 0xbcc57482e88287)) (q (w 0x50c3e9883d0f7a 0x108a0a1c2e7034a 0x1142f483d911e2 0x17c43e5801f1af2) (w 0x167c08e87810472 0xf940278052834b 0x692027cbe3080e 0x59c08e878116aa))) (q (q (w 0x59c1cd824e80a7 0x47c68a41a58fa2 0x50c029859f034a 0xc39441a58586) (w 0x33c325865f07b6 0x23c439e8be307ca 0x5bc2f588cb0bd2 0x122c24086030417)) (q (w 0x1f2c3e3816711ea 0x8e45aa859f0be2 0x50c3e88053034a 0x50c2cc81670586) (w 0x17a42d2815680a7 0xb3c0a1816f0bb2 0x1e9c6128053059a 0x14e0a1859900a6))))))) (q (q (q (q (q (q (w 0x1e0411c89e102d5 0x163400f4143823a 0xb0c0b3843d0502 0x29820abc0530fc2) (w 0x8e20b5c4870456 0x141c0a1816b02ae 0x1f943b382c30fc2 0x50e02987d90fbe)) (q (w 0x1c14372848d07e1 0x48c1c987250382 0x123447a4157823a 0x27840ab870501d6) (w 0xb0c3df811f0472 0x14e02981430fca 0x6241c9414391be 0x16cc2ae837c82af))) (q (q (w 0x24c428e88650d46 0x5ae2008add0cae 0x696033854b12dd 0x1804631834511de) (w 0x1354504815709a6 0x5ec503818907d2 0x12bc1ec816a8383 0x14b421c84f90762)) (q (w 0x135416580810812 0x281c00980df0312 0x5ec0e080c50103 0x6540b381430e22) (w 0x10aa0b5c0530332 0x121c35186a500d2 0x6960d28a728333 0x194409a851d058d)))) (q (q (q (w 0x11f40d28345088e 0x55c26986010812 0x16643f384d51412 0x6243f084f902f6) (w 0x1efc3b3801301be 0x5ac50387df0fca 0x14e0a1816700a6 0x63c0ed41358072)) (q (w 0x26b444d4143920a 0x163a0abc27f12f2 0x10f42b3845d0962 0x7060e1839282d7) (w 0x6c60d8807b18b5 0x104391818b1a3d 0x5d419285e083b7 0x764056422b90ea))) (q (q (w 0x766030899a815b 0xb42127c11d0529 0x179c41582838cee 0xad604581731966) (w 0x20bc478867705f1 0x1e5c65985e90bce 0xe415a82390116 0x166c194824f064e)) (q (w 0x20341ba8cb2856b 0xc9c194824f056a 0x1c62127c59b02ce 0xad618f850f1612) (w 0x10f415a814b1381 0x59c0088295074e 0x3d411c80e301d2 0x27b20a5c5990b36))))) (q (q (q (q (w 0x22c115429585a2 0x19dc2cd8295056b 0x33ca14ac16f0bce 0x17a447882b505f2) (w 0x8e40b785e70cee 0xa5601c801f052a 0x21403f82970159 0x215c11582db09e2)) (q (w 0x166c406880f17b6 0x17a44678691052a 0x44127814b02de 0x21fa03fc039003e) (w 0x18411c890d033e 0xe403f87af0f6e 0x1fe008801f0b36 0x59c00f8cb309c9))) (q (q (w 0x15400980df01ea 0xc9c03f81690022 0x81415a414b8652 0x4c06f80f508be) (w 0x7c0a5801100aa 0x814115407f80fe 0x52e0b3863d10fa 0xb6c16c82b30185)) (q (w 0x11e0238205010a 0xe43e883990f99 0x1fc3d387c50f96 0x11c0b940858022) (w 0x11e2f7862702de 0x59c3e283430109 0x216247807f80fe 0xbdc061c1f5042d)))) (q (q (q (w 0x1f44381857902d3 0x322c381419f8472 0xe43e8801f040a 0x7d600887cb0f4e) (w 0x59c008808503b1 0x7d42cd811e810b 0x217412c41d980fe 0x11f453285f10457)) (q (w 0x70c0e084d3023a 0x70e03f80390022 0x267c1c9807b094d 0x1fc08e8123129a) (w 0x1ee2cd81c302ce 0x28bc127c50f0ab1 0x16cc21c84eb095e 0x28245c784a90b6e))) (q (q (w 0x292a12cc39309a6 0x1c443768de71606 0x23d214ac82b105e 0xa541d8899f0362) (w 0x23c40b38259038a 0x3120d8c16f0bd2 0x6c46e785f1042e 0x1ec0b785e911e2)) (q (w 0xe40ec82390386 0x1fc0fa859b010a 0x5be1ff86e080f7 0xec447a8abb08fa) (w 0x18439082390246 0x1ec3da87b702b2 0x166c042807f0022 0x44115407b83ea)))))) (q (q (q (q (q (w 0x1ec2cd81da810b 0x52c27c819e8247 0x18f46d18dcf0be2 0x3d40e08085023a) (w 0xe4008805501be 0x48c03f807b0026 0x43c0c580c4810b 0x1fc0b3808504b2)) (q (w 0xe403d80130312 0x6b203dc01f0246 0x1fe37e855301b2 0x35a042c07b15dd) (w 0x104c61683b1047e 0x8ea06bc48508fe 0xe40948227070e 0x2fa41d340d98606))) (q (q (w 0x144c18f412385a2 0x59e008814b874e 0x1a6243806910f5 0x46416b80bb0ba9) (w 0x3bc31582f7089a 0x8a40348711062e 0x189c47b884d10ca 0x1a0c33b867b0bbe)) (q (w 0x1a624380111902 0x2ee33886270065 0x1a441582df0e26 0x3640b38239003e) (w 0xec4632814080d3 0x20d420981670472 0x364034882f0f0a 0x1c2c448816880d3)))) (q (q (q (w 0x215c0b382390762 0x1a4407880d1026 0x208460c406981b2 0x1fc28487551b8a) (w 0x1a601c806880ff 0x36603480110831 0xec40a0807f1219 0x1ebc3af80610472)) (q (w 0x3640c680110f6a 0x4403487af18ee 0x36617785c880ff 0x30a08cc3b10281) (w 0x47c11c848d1626 0x13e437c82f715de 0x1ec3ab87530ea2 0x30c0de81108187))) (q (q (w 0x16cc28586868223 0x6f408884d304a6 0x93c25741418186 0xd145c78a0b08aa) (w 0x237409f81a5055a 0x21742698a090726 0x4440b4c1bd0022 0xe403481410186)) (q (w 0x62e3e784ee8223 0x3120cfc07b1899 0x13e400f820501ba 0x18f40d6cdcf1b46) (w 0x6f40c582390363 0x1a408887b9033e 0xcc27c87128223 0x44601c81108317))))) (q (q (q (q (w 0x8b206fc01301bd 0x664531851d1612 0x1d4c27c80df0e76 0x1d2c04287510eae) (w 0x1ec626806900f6 0x96c1bf40858072 0x4fc25941998312 0x2174005413f8886)) (q (w 0x6140118c130516 0x96c09f8c6b011e 0x8e700818912fa 0x166c0208bf71a3d) (w 0x37c00884330046 0x1a40cc808500d2 0x37a011c01f010a 0x18f40118069035a))) (q (q (w 0x147c49e40238046 0x8e01c802280d3 0x6240c086cb0305 0x64c3da40858026) (w 0x1b8438087b700aa 0x1d0402a807f0372 0x4401187af00f6 0x1fc01c87ba80ff)) (q (w 0x30c011c0230022 0x5040b4407f8072 0x444009807f0046 0xe408880df0362) (w 0x1d040b3816880ff 0x8c008807b00fe 0x1fc00887a70b36 0xe4008807f031a)))) (q (q (q (w 0x3f42258b3e8047 0x231c64084c901be 0x1adc35f893111ee 0x1d2203dc4f90b0e) (w 0x1ec23e848700da 0x1cec3a98aef170a 0xaa43a887570e96 0x1b6169802300a6)) (q (w 0xe1a03fc0231b6d 0x1f2c3e68041040e 0x8ec2cd80230f8a 0x227c40f86348187) (w 0x8c16982cf0f7e 0x3f610287d109f2 0x23206ec0dd0e09 0x294c16a408d835e))) (q (q (w 0x35c00b405980b2 0x121c08c40d785a2 0x81409187d70223 0x1f643f0850709f2) (w 0xb4c01187670fbe 0x225c19289548247 0x21c413f820501fa 0x13ea07ec89f0c62)) (q (w 0x231c07e841305a2 0x7c061889f0c72 0x1ccc52e8696827f 0x12cc1d68131130a) (w 0xe9c080847b09b2 0x1a243e682d3144e 0x23a416f41418062 0xec4442882b0316)))))))) (q (q (q (q (q (q (q (w 0x1a240ae8141002e 0x27b4415803105e6 0x1b409f895305a6 0x7c061812305e6) (w 0x203407e880e80db 0x30c09182f300da 0x14327406d803e 0x189c32d8b210942)) (q (w 0x22434b86951736 0xf5401b89450096 0x141c4f084f9040a 0x1d9c3ef87d90fc2) (w 0x234002c0230f7e 0x7c036801301be 0x120424580d4806f 0x3cc07b80831736))) (q (q (w 0x261c31f8c87110a 0x2f6c42b827f0762 0x1dcc404880d101e 0x37c00282f3006e) (w 0x7c169806d0026 0x1ab406b8c80800b 0xb4c3b7865d0d06 0x20d413f882f0fa2)) (q (w 0x204c04680230fca 0x8c00f80050fca 0x8c6dc40058186 0xb6432a8984806f) (w 0x12e10288e1109a 0x3cc2268b150861 0x11a4232858503f2 0x222433786b70bea)))) (q (q (q (w 0x1b6311862511c2 0xb2c36c836f1545 0xd042db871b0ada 0x1d4c27c82c9067e) (w 0x146268aef0113 0xaa43a287510e86 0x236169802300a6 0x282404081a5084d)) (q (w 0x281c26a83930c02 0x2340c4817b189a 0x14c3a28751000a 0x27840ef408d8046) (w 0x1b8c27c8c7e8187 0x5a06ac7cb0f9a 0x81427c811f01ba 0x8c3ef87e11b6e))) (q (q (w 0x2b467140d785a6 0x6402480bf0f9a 0x33413782d9064a 0x23844388205112e) (w 0xbcc1c28631109a 0x227c31d83be8033 0x5a024c22709f2 0x47c23e8aeb05be)) (q (w 0x6413f89bb1b82 0xbcc16982050092 0x26341e7401981ae 0x135423e840911c6) (w 0x227c31b895109a6 0x35c408b827c8093 0x6ec38886ed041a 0x250443888e10092))))) (q (q (q (q (w 0x47c0518631002e 0x205c4158129113e 0x35c17980190f96 0x1404682d3003e) (w 0x5c071814e8033 0x18c4470820d05b2 0x28c06282610572 0xdc179801f040a)) (q (w 0x8c00c87b90c7a 0x66046800505a6 0x1262cd80411595 0x6942dc854b1591) (w 0x19c2928a7307ba 0x12bc160824e80cf 0x115432885b71126 0x28240338345171e))) (q (q (w 0x8c051839309a6 0x124009818900cf 0x23400c801f01ae 0x6840874049800a) (w 0x12401b80a3018a 0x66002808d0032 0x105c23481150141 0x80403281510762)) (q (w 0x23dc2f185d70412 0xa5c149832711ce 0xa1c31886330c6e 0xd0436480ef1ae2) (w 0x4e439b87170de6 0x28c00b81890376 0x8ec6e7811f00ce 0x1f4400282d3106a)))) (q (q (q (w 0x8c02987570fca 0x6441788230f0a 0x3bc04c40058072 0x8c09a87428033) (w 0x12669e86d4806f 0x19622c851d0c15 0x1d4c032833f0f39 0x1062032c7450e96)) (q (w 0x4d43a0408d800a 0x203463285288143 0x27d439540bf901e 0x632062c8290eea) (w 0x8c05040cd800a 0x166c01b40a1800a 0x8c09a8744806f 0x13e40ae82e281af))) (q (q (w 0x1d4c209875701ca 0x231c16840dd8ea2 0x3740328c4a81e7 0x1d0c3a9874b04fe) (w 0xdc05080d7026a 0x227a032c023003e 0x6c34186ad114e 0x1f1c30c87231b2e)) (q (w 0x166c0208597004e 0x7c03f827f0476 0xe404680650206 0x1066cb821a8037) (w 0x166c147823302c9 0xe403f801b003e 0x228c69387128037 0x89a03fc7e10af6)))))) (q (q (q (q (q (w 0x38da00dc3030036 0x57421e807b05da 0x1f9401187df0ece 0x39408180230a0e) (w 0x11f4176816480f7 0x40c21e88731c6e 0x19400d814b00f6 0x1f9203dc039003e)) (q (w 0x1d9c28387df0222 0x13e42a0408d8046 0x35e3e882690f96 0x4642a084f90f09) (w 0x2e206ec41318ca 0x18ec4a88d090b32 0x121c341867d02ca 0x35c06e882f09f6))) (q (q (w 0x7c00d808d0826 0x1ee01c807b0472 0x1fc68c8afb1b2d 0x1f3401187e10c76) (w 0x1fe00287b701fe 0x112c2038163019d 0x11941ec8b190182 0x37bc15f806303e2)) (q (w 0x124c0128239046a 0x1fc32e86710d06 0x1df4032882b01ca 0x6c00287b71036) (w 0xe403d8835003e 0x11f417689ee80f7 0x2fc21e88731c6e 0x1ebc40780230fb2)))) (q (q (q (w 0x7c406801b000a 0x2fa00dc07b1026 0x194409801b0206 0x1ec3ec80050f5e) (w 0x6e01c801f0046 0x1963e8823301a9 0x19c3dd81390591 0x28403080cd0072)) (q (w 0x1c841a087b50b36 0x8c3d487a702b2 0x19e00d80050f6e 0x1d14625811b0111) (w 0x14c3ab87510e86 0xe401b801b0046 0x25f455a876880f7 0x278203fc1bb125a))) (q (q (w 0x36240bf859b023e 0x13e403f8d190dca 0x1efc3f087df0fca 0x1ec128807f8046) (w 0x22600d801f00ce 0x24b44be8ab50531 0x40c0a7408d8376 0x12d402e80908143)) (q (w 0x6dc0988a530576 0x13e42b1804880bb 0x18dc4988951083a 0x1f40ab40498c62) (w 0x98439b86d709f2 0x12468483210682 0x16e2024c023003e 0x14740fd89a5115e))))) (q (q (q (q (w 0x1f4368892912a6 0x17344a086ed082e 0x1940118d190092 0x174050823900fe) (w 0x1ec0338089011a 0x276a024c01b003e 0xf8c38988930aba 0x254c4328bd905da)) (q (w 0x7dc494863503f6 0x20d43678afb106e 0x28411c805d0092 0x23468c80650b32) (w 0x6c011807f0112 0xe4033807b003e 0x1260bf86d88037 0x1966e084a30a05))) (q (q (w 0x19e01187770035 0x1d443a280810035 0xdc033802300a6 0xde0118053189a) (w 0x9fc01b8be10091 0x2c4c3a884f9003e 0x1d143ab801b01be 0xb5201bc02300a6)) (q (w 0x2ad4496829913ea 0x15401b81890046 0x20a2024c0050036 0x126024801b0046) (w 0x6c002807f00a9 0x6c046805480cf 0x1ee01b8049000a 0x1ec00d805d1389)))) (q (q (q (w 0xdc024801f00ce 0x2ad44be8688806f 0x14c3a980310312 0x1400d80550046) (w 0x6c01187e11476 0x6bc0624005806e 0xb540a6812b0352 0x20a40c48ab50ab6)) (q (w 0x1601c80048037 0x8e4e281610e09 0x1dd201bc1e70225 0x2dc09340399456) (w 0x2ad44fa8b568093 0x14e0c488290ab6 0x1202ec0791061 0x12dc0024067863a))) (q (q (w 0x1ee2e8800480f3 0x1203fc2a10009 0xd74002408186a6 0x23612080048113) (w 0x12050c2430009 0x52400240b78aee 0x3060a380048173 0x12062c13b0009)) (q (w 0xcbc00240cd828a 0x3560978004819f 0x1206bc3570009 0xcdc00240dd8676) (w 0x3f61b1800481ef 0x8f2081c33d0009 0xa9c002410f80ce 0x44e1ac80048223))))))) (q (q (q (q (q (q (w 0x1208ac2ab0009 0x16a40024117854a 0x48e52080048233 0x12094c6430009) (w 0x19c2fb412b9666 0x4c603385f8825f 0x1209ac0670c39 0x295c00241398d3a)) (q (w 0x4fe5a480048277 0x120a0cb4b0009 0x2ce400241459346 0x52645e8004828f) (w 0x120a5cc350009 0x30cc002414d8de2 0x55e4b4800482a3 0x120aec4e70009))) (q (q (w 0x1d3c002402f805e 0x58e34d800482c3 0x120b3c2850009 0x28b400241699a3a) (w 0x5fe3f1800482f7 0x120c2c5190009 0x34dc002418b9a66 0x64e6648004831b)) (q (w 0x120ccc82d0009 0x2a4002419f8f3e 0x6864bf80048153 0x120d2c90f0009) (w 0xec00241a983c6 0x6b641c80048077 0x120d7c6af0009 0x230400241b196ea)))) (q (q (q (w 0x36e06d8004836f 0x120dec7c90009 0x19c2e141c1907e 0x71651f80048387) (w 0x120ecc58b0009 0x19c15b41cd839a 0x77e49f800483b7 0x120f1c7710009)) (q (w 0x215400241e790a2 0x5e60bc800483e3 0x120bbc1770009 0x54c00241f58abe) (w 0x2ce059800482a7 0x120c8c1910009 0x21b400241f79236 0x81e54b80048403))) (q (q (w 0x1203ac0750009 0x2ddc002417d82fa 0x83640880048413 0x1210dc9af0009) (w 0x19c12642278e6a 0x8ae34580048453 0x12092c1250009 0x27c002416d82da)) (q (w 0x66e0cd8004813f 0x12119c2470009 0x2484002423986aa 0x8f66c880048477) (w 0x1211fc8430009 0x8400240f981f2 0x85610a80048043 0x12037c06f0009))))) (q (q (q (q (w 0x19c0234005837e 0x3f405e8192808f 0x1b4c2c8806a80cf 0x1c62035c43d04ce) (w 0x106c0db40bd821a 0x165c02e881481fb 0xe601c86a880bb 0xb520dfc1db042d)) (q (w 0x19c0a8405380a6 0x76e62b818680cf 0xaba0d5c1ab0969 0xe0a10bc6ab0a92) (w 0x56439087bd069e 0x127c43942418f52 0xe32121c0e31336 0x3841fa8a07146a))) (q (q (w 0x1f92070c18902f2 0x315437240c38186 0x5e450342478fbe 0x93617981a682f3) (w 0x704081809d0289 0x3224382424f8766 0x94600f87a9040a 0x146028804d0cb1)) (q (w 0x15c1798a0d12e9 0x1f82129c01f04fe 0x15c38842598056 0xeb419a840480af) (w 0x13400e84790ca6 0x251c09e863101c6 0x1be2026c27f113e 0x30e44ba425b959e)))) (q (q (q (w 0x1514426898484c3 0x81444f89550c62 0x5c5898c3904cf 0x4346374269804e) (w 0x38c6c0410d8b2e 0x1144176858f05b2 0x9f62b981ef0a9a 0x15e18980570fbd)) (q (w 0xfc07180a70069 0x7746b38dd3076e 0x8dc050838f068a 0x55c4c5807f02aa) (w 0x7c03a81f7028e 0x1f7a01aca190112 0x15c417803504a6 0x36d441581ef0426))) (q (q (w 0x55c0a5403f8ea2 0x20ac13f87df0143 0x7c418803f04e6 0x35ac07a8d10807f) (w 0x1c5a053c01f001a 0xe1417682f30a9a 0x3d431880170e0a 0x252c01a887101d2)) (q (w 0x8140538a1904de 0x7bc109808b003e 0x14740b140a7803e 0x7dc3ab82c5185e) (w 0x1d120a3c7530626 0x18c4351814704b6 0x7c102826f10e2 0x50415441478ea6)))))) (q (q (q (q (q (w 0x1d4589874504ce 0x1d640a38027002e 0xfc00f80a70ea6 0x27c2053c24f0b2e) (w 0x35ac10480f5046e 0x25ec1284147801a 0x9cc050814102af 0x82413f802a8413)) (q (w 0x51c00f803f040a 0x93c2cb803f040a 0x1b02015c0a7003e 0x9cc01587590142) (w 0x165c127801f014e 0x1d401380348057 0x1eec4d58c30806b 0x1ab43db80890282))) (q (q (w 0x1ea401fc7b10286 0x165c3de801f006a 0x9fc05087a8806b 0x1edc14d803504e6) (w 0xac3da87410f7a 0x93c0f782130b2e 0x43402a402b803e 0x144406e402b8056)) (q (w 0x12d404485e5134a 0x11aa015c24f0056 0x32342354035814a 0x233c47882db0a8e) (w 0x3d41028a9b0bd2 0x35ac41887590f7a 0x47400f8597001a 0xffc42c40898056)))) (q (q (q (w 0x19ac29f862b08fa 0x85c0b340a18e22 0x9bc1388273046e 0x67c28685b8814b) (w 0x6a2053c1130626 0x8dc29a819f0a3a 0xac437688b5082e 0x1cc40538cf30142)) (q (w 0x184405289ed040a 0x17a42f5886512a2 0x1d4089802702e2 0x304062811d003e) (w 0xabc02b882e8143 0x1f7c0ef827f04a6 0x284060801f1056 0x17d202bc02b0112))) (q (q (w 0x15c10288750a8a 0x17a434880f5003e 0x22c015811d1536 0x96400f40dd803e) (w 0x12b42d88a0e81eb 0x2a141a2819f0016 0x4ec22880ed04fa 0x1da40ab81f109ba)) (q (w 0x9c411b80f504fe 0x184402b820504de 0x5c42f485eb119e 0x28406e8017004e) (w 0x47400f80c10172 0x14da005c0890056 0x52c1c88273192e 0x44c27c83bf05da))))) (q (q (q (q (w 0x15c053875680af 0x1d4c43889050d46 0x1d401380c1014a 0x1d4410280890056) (w 0x98202bc01f0016 0x9a400f8745040a 0x1d4402b87450ea6 0x59a005c01f0016)) (q (w 0x1eea02bc0c10156 0x12ec38087af1aca 0x1b840a583ff05da 0x234136884b04e6) (w 0x17ac3088057046e 0x47403a802702e2 0x3043b0801f043e 0xabc0e640578172))) (q (q (w 0x1edc13f87b5007e 0x15c3d48d75003e 0x1ed43a087b70182 0xac00f80890016) (w 0x75415187668017 0x29ec1f382028057 0x43a01fcb8110fe 0x17f4302820f0002)) (q (w 0x86417d824b0b82 0x34444a388bf1ace 0xf640c987208003 0x197452d8c2d0986) (w 0x1e40a840578d06 0x226095876880f3 0x8ac6e584350b42 0x442c687d90a0e)))) (q (q (q (w 0x286005801f122a 0xf244928a8d00dd 0x36c07684790b42 0x9411581cd08a2) (w 0x1be00f8915004e 0x286006800b0142 0x1c14176802f1399 0x1f6451582dd0612)) (q (w 0x24a017c0110fca 0x262c437846d016a 0x223c08e81d3009a 0xbb4117813d12ea) (w 0x88c67281cb0cba 0x1c408282111b2e 0x1e448a80110072 0x7340ae801f04fe))) (q (q (w 0x9c09f822b005e 0x2c050801f0256 0xe6046823c805f 0x34005802f0049) (w 0x440378088804b 0x14141fb402f922a 0x1361888a8d036e 0x3409f819b005d)) (q (w 0x10d424d81c6805f 0x10b426884d3025a 0xbc037c01100f2 0x96006800b004a) (w 0x1f643eb829f0e09 0xbe00887df0b1a 0x66c0b681df003d 0x4fc0cd828d0016))))))))) (q (q (q (q (q (q (q (q (w 0x9400f812b005e 0x1974324402f8016 0x2054403808b04aa 0x209c41b87e704ca) (w 0x165c01788310f12 0x940058011003e 0x226243805e805f 0x1f843f287d90fae)) (q (w 0x2fc409408d8fbe 0xa042ce88868127 0x45c0458c650126 0x44046801f03be) (w 0x33f45818b3e8127 0xe02050c65d0ce2 0x952052c2fb068e 0x48404380a5024e))) (q (q (w 0x17bc6bc817101e2 0xa3400a80a10c76 0x200411a882b0e66 0x206c3be838b106a) (w 0x1e4095808d0126 0x940058011003e 0x17c40a4087805e 0x21ac6b5883104ba)) (q (w 0xbc04385971082 0x77c3ee402f804a 0xfd4146816d009a 0x4400f86a70256) (w 0x2c09f819b0d66 0x4f202fc02f004a 0x541768a77009e 0x5b407e865d0ce2)))) (q (q (q (w 0x323404581df04aa 0x1e2441387e704ca 0x21046b581b51062 0x17c00f80110b2e) (w 0x1342027c0250016 0x2f8c1ec84090d0e 0x17bc1b9405f99fa 0x16343eb805f0cba)) (q (w 0x2c008801f0fbe 0x102435a84d0810f 0x1ab44c785370a3a 0x1ffc3fd84f90286) (w 0x2046c27f100a 0x1de440b882f03ca 0x600f808b04fe 0x24c40a186a303a1))) (q (q (w 0x234000805f0cba 0x7c13f82d30116 0x2c0278025010e 0x35ec0f54001805e) (w 0x17c32e85ef0286 0xe2c3f088011056 0x2c00880011036 0x60178025003e)) (q (w 0x1f9c64c856318dd 0x165c420886b1ad6 0x940278001003e 0x3202000c00b0022) (w 0x10434183ad0192 0x9c33a81051b2e 0x443a2827f122a 0x6140698144804b))))) (q (q (q (q (w 0x4ac09f819b0cea 0x9c0448756804f 0x2c09580250e92 0x2e143a98751003e) (w 0x9600085810002 0x13e43a485630df1 0x1d44013875700de 0x2c00887450ea6)) (q (w 0x4012874b003e 0xe02000c0010b02 0x9d413c81e90692 0x18c433b800b806e) (w 0x9e23e8dbc804b 0xbe00880e50fb1 0x1c6400980750c8d 0x4009809f032e))) (q (q (w 0x1d40bc40418b2e 0x13e00080130312 0x1542cb8041017a 0x35c0aa40418002) (w 0x1dda02fc20700f6 0x31bc027c001009e 0x4020819506f2 0x442cb819c8083)) (q (w 0x40c4804f02f2 0x1d62020c0410022 0x13e0208597009e 0x10402780750b01) (w 0x702000c0010026 0x114402d804183ba 0x406680170472 0xaf40c28924809f)))) (q (q (q (w 0x4066804f155e 0x60c10e8180809f 0x2864095804f039e 0x13e00080cd00ce) (w 0x141c02dc4891489 0x1f644f087051b42 0x30dc5ed406788c2 0x34c0d0406f8c72)) (q (w 0x86c19580f680f7 0x21c04e81a0810f 0x1cc043807f04fe 0x19c13f807b030e) (w 0x13c00f80410062 0x223203dc001035e 0x1be13f8d0900de 0xfec1d284450341))) (q (q (w 0x240e084b50a22 0x11840008a1900f6 0x13e00080cd009e 0x12d40b685170205) (w 0xe40cd407b8256 0x402780cd00f6 0x10407d81868073 0x13e00081af0122)) (q (w 0x1ef470780ef0741 0x165c6378815191a 0x1f8203dc841002e 0x383c52c407f824a) (w 0x12d420983b107b2 0x3440a8831100e 0x33401c85971082 0x186c37b40398002)))))) (q (q (q (q (q (w 0x363417887190e26 0x40d780408113 0x86c28b81b0811b 0x5ec0208ba501a6) (w 0x1060c081830052 0x24e01c80010312 0x24a04ec0d505a9 0xe4000809d0036)) (q (w 0x3ec21f841e8037 0x129443b40398002 0x121c33b8da115a2 0x1ea428387e5159a) (w 0x592049c01b0fb2 0x1c2a04fcc5915a2 0x18d440987af0032 0x9fc62c8bc7013e))) (q (q (w 0x7c018801b0126 0x6401c80168033 0x2b441314019811a 0x38c080801718ca) (w 0x141c3f28125030e 0x243f087d90f52 0x60403c81ce8073 0x40808339001a)) (q (w 0x27e04f80388127 0x61c0718c590131 0x18d4438826d00e6 0x244c3d7889f0c62) (w 0x24c00b809f1026 0x6c01c801f04fe 0x6400481c1046e 0x24c00c40998002)))) (q (q (q (w 0x29402440938036 0x89426084bd178e 0x10dc3898d57026e 0x1ccc41a877d1036) (w 0x5c11a884100f2 0x26440782e50126 0x6c00c8039003e 0x6600080cd0002)) (q (w 0xe600c801b005d 0x21c10d807303b5 0x400f895302da 0xc409586888093) (w 0x6400f804904fe 0x197420140398072 0xcfc11b81488093 0x18ec4828d0904da))) (q (q (w 0x12d41ec80490127 0x346407f818700e6 0x61c03f82bd0666 0x1c4a024c00901fe) (w 0x203c41a86ef00ee 0xaf4199807f0092 0xe400480ff030e 0x6400d8001003e)) (q (w 0x10200cc001019a 0x400c8189013a 0x2bfc029807e8037 0x27400d81890306) (w 0xd200cc0190002 0x6e4495401b8762 0x440468001009e 0x4403a807a806b))))) (q (q (q (q (w 0xd600c80350032 0x5341c78dd3055d 0x34008811303ee 0x401a80090672) (w 0x23c0c140398032 0x172024c1b90083 0xd4024803900ea 0x406680010032)) (q (w 0x6342cb840c806b 0x64000801300ea 0x6ec0c04019806a 0x2f3c06980358122) (w 0x254c00c808d0966 0xd40c340398002 0xe40b6810318ae 0xd600c800112a6))) (q (q (w 0xe668c80890481 0x32016c49f0059 0xeac23b84350356 0x240e08c071432) (w 0x40808187005a 0x102006c0350032 0x7cc259402d8376 0xb4004800d0083)) (q (w 0x360008019006a 0x641c48a190755 0x1c0208001030e 0x3407f802d0012) (w 0x1e0008019006a 0x1f7c37282450fc1 0x91c3eb40098f52 0x334003400d9b12)))) (q (q (q (w 0x142430540018002 0x5fa003c00107de 0x8fc0b5819b0212 0x1e0038001041a) (w 0x7e4025801d0ea1 0x18409781350c9a 0xac000801f087a 0x9fc44f863110e2)) (q (w 0x167c00080210612 0x7c3bb800715a2 0x1edc4f681a68033 0x10cc0b287530716) (w 0x31943bb8ad10612 0x1c00f8019002e 0x1f7c0748cd48033 0x47a00ec7450f52))) (q (q (w 0x1c12015c0190002 0x314c4a3401d803a 0xf445b1808b11d6 0x9fc0458946805b) (w 0x1edc4f6824c806b 0x10601a838b106a 0x1d4c3a889ef0ead 0x2b4400e802d0082)) (q (w 0x5dc43082ca805b 0x1060008a07015e 0xac00b899b005a 0x66003801f0032) (w 0xbc18482ed044d 0x1d2c2c181648057 0x8dc08e8198805b 0xb4045888f027a))))))) (q (q (q (q (q (q (w 0xb600f827f0002 0x54c10a808b05c1 0x9fc01682ed0236 0x20aa016c001003e) (w 0x203c3898801053e 0xb401087530716 0x400f87770056 0x38c08e81bc8057)) (q (w 0x400f8d7902e2 0xaa016c01f0116 0x1c00c8001023e 0x16342da87d6805f) (w 0x1d1438289e10fca 0x2004118882a8093 0x22c0e688350e26 0x13e00f80010222))) (q (q (w 0xf443ab811b13dd 0x13c3a987510e92 0xac020802f0092 0x1e00f80070032) (w 0x2edc5ed80570f79 0x227c31d808b12ea 0xb443a54019806a 0x227c31c88c70032)) (q (w 0x1ddc00f8007003a 0x1e0200cc0010042 0x1c145c08685018a 0x7c3a287d90f52) (w 0x2f6a015c0010042 0x35e468885e70506 0x265a017c001003e 0x22c000843d0502)))) (q (q (q (w 0x30ec0008021003e 0x1ddc00380190056 0x9242e480368033 0x179c56a88a10cee) (w 0xbd417780e9040a 0x16343ef801d0c1a 0x1f643d487050fce 0x1ddc3a287670fb6)) (q (w 0x205c00588308057 0x23ac5ed82050e22 0x19dc318808b128e 0x1ef201bcd790bce) (w 0x1ec43d787010016 0x18c433b818f006e 0x35e42f585e70c22 0x92005c08b128e))) (q (q (w 0xde47382d911c2 0xda005c00b003d 0x1d043a88759040a 0x1cec3a686f90e96) (w 0x1c42005c01f0016 0x233c00f82f10036 0x1ed2020c69111e2 0x1043d78701053a)) (q (w 0x30ec00f8d790bd2 0x6400b899b0016 0x1c00f87770056 0x70c001810e8017) (w 0x233c2f982db0c12 0x2b542f488a10492 0x5f41778c1b040a 0x16343ef801d05ea))))) (q (q (q (q (w 0x1d9c3ed87a90e0a 0xe00f80010e8a 0x1ef40ac8a390e41 0x644f688ea8033) (w 0x35e401a85e70c62 0x640be83c68033 0xc0038001003e 0x9fc3a940198016)) (q (w 0x266a00ec01f11ce 0x81400e80e3029e 0x6437c87410ea2 0x2c001801f0002) (w 0x1041a687088033 0x9fc3db401d85e2 0x179c318801d0482 0x90c00f8d790bd2))) (q (q (w 0x640038b650002 0x6461d800b0006 0x30a001c00b0006 0x6638287df0176) (w 0x1894337802708d1 0x346c10283b105b2 0x13fc568852d0032 0x281c02a80af1336)) (q (w 0x2c001801301be 0x79c23d4003803e 0x80421e83150ed2 0x414f87d7122a) (w 0x1f64382858d0fbe 0x1ddc001801f0e8a 0x1bdc39680248017 0xcfc0d680c50e56)))) (q (q (q (w 0x18c451c8381070a 0x17ac308818f0bce 0x7c000808b005a 0x9c411b8232804b) (w 0x7bc0f681fb06ee 0x409c8161042a 0xbb40124027803e 0xb42f58611004e)) (q (w 0x7c00080f90116 0x227c0798638804b 0x1d2c3a98001003e 0x12240b287528057) (w 0xac3a44035803e 0xae3a586f9006a 0x9fc11982371119 0x7ec19f875306ee))) (q (q (w 0x58410a81ef03da 0x9401582ed0272 0x7c00087770016 0x53a005c0070006) (w 0x960008201062a 0x11240c5811d0415 0x38bc18584ff0822 0x340758be308d6)) (q (w 0x943eb804913c2 0x1f7c38287db0222 0x23c4000800b0fc2 0x184401388cb0bd2) (w 0x16343a2802d0bd6 0x360038003003e 0x8437784ff009d 0xbb444f895b1b1a)))))) (q (q (q (q (q (w 0x179c3088631004e 0x7c045802d0bd6 0x127442940258002 0x9e48a80b10cea) (w 0x11ac2148abd0231 0x41d8863111ee 0x13d404180ac8057 0x39c09481fb12ea)) (q (w 0x19d400a802b01c6 0x227c318884d047e 0xec4100801f0ea6 0x80401387490002) (w 0x5600087510df2 0x89c026823f19a5 0xbb408d813902a6 0x1c0068025002a))) (q (q (w 0xe00080030016 0xc005818902f1 0x1e06687808007 0x36001800b8002) (w 0x560068067002d 0x400a818900b1 0x19400440158006 0xc00f800b002e)) (q (w 0x6400b4009802a 0x1ea4001801f0016 0x6f2004c0090fca 0x444066821b18ae) (w 0x44400180a90002 0x2600080090017 0x3dc08180730655 0x86a00ac01f030e)))) (q (q (q (w 0x145406684b90aa2 0x383a00cc3ef0a26 0x342422c82250b4e 0x9ec00b801f00de) (w 0x86c11b80cd0012 0x9600181c5067e 0x2f6c178813304d5 0x8dc012870b0f5e)) (q (w 0x24001801f0436 0x26746088a44804b 0x222013c4130912 0x25540d980410c6a) (w 0x1c4412282050daa 0x5c00f80270e02 0x1c2c4ce87ae804f 0x2140148183004e))) (q (q (w 0x9414880d1016e 0x33400f80090002 0x965cb80e30006 0x214014c2f1006d) (w 0x206c3be89ed106e 0xc43db880f0e26 0x2400f80e3004a 0x3202012c003019a)) (q (w 0x5c209802705fa 0x9fc04986830cba 0x1eba013c01f0312 0xa44013870b1ae6) (w 0x5c00f827f002a 0x6040c4823b00e6 0xa441b4015819a 0x206c3be843713da))))) (q (q (q (q (w 0x543db880f0e26 0x7c01281810312 0xc06680170012 0x4001800d0032) (w 0x42c29c87ba802b 0x216422783c110b6 0x104c0b28a8f160a 0x18c4438827f10be)) (q (w 0x18e4463863712a2 0x6fc41a4019913e 0x643db87131bde 0x6600f84330002) (w 0x594389815f1069 0x3194219827b0032 0x54568800d002e 0x1b2006c01f0012))) (q (q (w 0x204c40680330762 0x56000801f0e16 0xa44592807d010d 0x33400f82d705b2) (w 0x1c4412286d48033 0x62012c43701de 0x19400f8025003a 0x18d4470893104ae)) (q (w 0x5c04b80390c62 0x1c0118d1907ea 0x3340328a190146 0x40068009003e) (w 0x239400c401d8006 0x2468c8025178e 0x6600f800315a2 0x5c00c81bb0075)))) (q (q (q (w 0x3400e8001000e 0x62401d40198006 0x3600680030032 0x1c31689ef0f6d) (w 0x1ed43dd8055003e 0x74568800d0002 0x400580090006 0x12540d183908007)) (q (w 0x22c14040098226 0x7c3a8880d0017 0x666448756801b 0x1d40b185090e3d) (w 0x331400c8716803b 0x66102804b0d6e 0xe3c145828903c5 0x15742b7801905da))) (q (q (w 0x240e4800d003a 0x10f4098866703f2 0x44c2cf801f00f2 0x403a816b0042) (w 0x1d400880610006 0x1d2004c0010006 0x240008003023e 0x164c289825e8013)) (q (w 0x21cc38a8c1d020e 0x421e80030022 0x2e00580ca8033 0x10f400c8a7308a1) (w 0x9dc06c401d8002 0x322401f81d703fe 0x7c209808b005e 0x13c4270885701d2)))))))) (q (q (q (q (q (w 0x407480470d2e 0x1364005801f040a 0x10f4275800d00d6 0x8400f80090022) (w 0x2e00e80010006 0x1d443ab84410e95 0x4010800b0df2 0x440008061003a)) (q (w 0x118c427400b8006 0x35ec2f488f10912 0x3400d880c801b 0x17a446788f10d22) (w 0x4400b801f1af6 0x22c4cf400d8006 0x5c00f800d0e22 0x16a006c0030022))) (q (q (w 0x1be4589874b170a 0x1ed414f87ae803b 0x740068d750e02 0x2c4cd8017003e) (w 0x62005c0030022 0x2c00084ef093a 0x14dc0348534801b 0x1bb415884170db6)) (q (w 0x7c23e848307fe 0x181c34c40199056 0x14d402885010452 0xac420b884b0a6e) (w 0x29cc1fa83ff0dda 0x297c49d8429075e 0x15f4418882b0032 0x232c30889510116)))) (q (q (q (w 0x6600f8d7b0bd6 0x6400dc01b003d 0x7f446788f10d22 0x7c6bd808b0bd2) (w 0x23c4348801a8033 0x642f48711119e 0x5c005800911aa 0xc008800d1336)) (q (w 0x1b6464a82208033 0x643a88753048a 0x5c00584c7003e 0x660018011001a) (w 0x232c23e856102dd 0x1edc0b985eb1c5e 0x1d046ba87010f6a 0x5c005801f0032))) (q (q (w 0xc008800d1336 0x379c06382d68017 0x20bc24682f70c56 0x23c446788651062) (w 0x14bc1f280948033 0x2f8c68888eb0906 0x8140228e2f190e 0x17ac34888cb0032)) (q (w 0x7c04588d50bd2 0x2c00b80090002 0xc008800d1336 0x11a42bf8c868013) (w 0x11c0d386710d2e 0x1c4404582050762 0x400f80090e2e 0x44006899b002e))))) (q (q (q (q (w 0x1be2004c00b0006 0x5c00f8009076a 0x2c0018011001a 0x1ed43168bf28013) (w 0x243a08d750e02 0x7c00680170016 0x1c004c0030022 0x153c0d040078002)) (q (w 0x144c28b809b0436 0x440008009034a 0x6e4376400b8006 0x2fac039807d0306) (w 0x240c16d400d9056 0x1c3c2e582910852 0x2cc28980ef0b56 0x341028001019a))) (q (q (w 0x12d41ec8003003e 0x5c03a8009019a 0x1c63280030022 0x6e40c0400d8016) (w 0x11a436a801981c6 0x19dc49888f715be 0x1c4437b83b10cc6 0x7c00687190e2e)) (q (w 0x4400b8075031a 0x2c0038c650006 0x52006c009019a 0x34385881305ee) (w 0x31940018011002e 0xa005c00b000e 0x24005800d83b2 0x5a45eb8b788017)))) (q (q (q (w 0x1b8200ac0110372 0x4400f801515be 0x18c00c86e0802b 0x543dd801115be) (w 0x23dc3da8b5f0166 0x130c26586771262 0x1d400b87bd0912 0x1c0400f87af000e)) (q (w 0x240c6800b0e42 0x1e00180110002 0x1e003800d0011 0x8b458b80010009) (w 0x1a002c003000e 0x2d2004c00501c2 0xf4c007846f00e2 0x27ec24d83450086))) (q (q (w 0x5a41ff80130012 0x1c0c4805f071a 0xea2005c003000a 0x1894444891102ea) (w 0x1a4c388400d8c46 0xbb400682d8801f 0xa2c609839500e6 0x13640f08cbb007a)) (q (w 0x13ac08e80cf0ab2 0x2c0fa84390b56 0x266c06f8495061e 0xffc00980750012) (w 0x3c102838d02d2 0x14000818900be 0xc008800700aa 0x5803e))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,115),(1,192),(2,1474718),(3,32),(7,86871888412705),(8,1581239),(9,1761313),(15,46),(42,12214255649),(47,12953321629),(64,12953559221),(66,819742553691799585),(102,1302683),(138,12013690994),(145,124808664072351),(173,255032575083620988169172074518),(200,106115020177522),(621,124258908258418),(1229,117659959279639),(1269,106115020226720)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2546734 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (w 0x9cc11b82ed02b5 0x2044f581910722 0x4c4cd81890002 0x440038055040a) (w 0x3c002801f0006 0xc003818900be 0x34c09184da800b 0x3340428181022a)) (q (w 0x4400380050312 0x10006 0x0 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2090 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h39 h59 h61 h76 h95 h97 h109 h110 h111 h117 h123 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u120 := (R u127 (R u119 (R u117 Z2834 117) 119) 127)
  have u115 := (R u127 (R u119 (R u117 Z2843 117) 119) 127)
  have u87 := (R u127 (R u119 (R u117 Z2847 117) 119) 127)
  have good : Claims4 f s2546734 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4120 u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,Z926,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3505⟩,⟨(R u39 Z315 39),Z1192,Z2226,Z3763⟩,⟨Z556,Z1413,Z2671,(R Z3923 u76 76)⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1629 u31 31) u64 64),(R (R Z3092 u59 59) u64 64),Z4011⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4148,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z986 18),Z2052,Z3575⟩,⟨Z379,Z1267,Z2257,Z3823⟩,⟨Z620,(R u61 Z1456 61),Z2768,Z3944⟩,⟨Z789,(R u34 (R Z1729 u2 2) 34),(R u61 Z3182 61),(R Z4031 u87 87)⟩⟩,⟨⟨Z177,(R u117 Z1058 117),Z2106,Z3635⟩,⟨(R u1 Z421 1),(R u82 Z1319 82),Z2344,Z3864⟩,⟨Z658,Z1503,Z2922,Z3964⟩,⟨Z818,(R u34 Z1813 34),Z3321,Z4051⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1119 82),Z2170,Z3703⟩,⟨(R (R Z509 u66 66) u76 76),Z1381,(R u34 (R u18 Z2557 18) 34),Z3901⟩,⟨(R Z721 u110 110),Z1535,Z2977,Z3984⟩,⟨(R u82 (R u65 Z866 65) 82),(R u117 (R u109 Z1898 109) 117),Z3445,(R Z4075 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4133,(R u65 Z25 65),(R u65 Z25 65)⟩,Z937,Z2011,Z3521⟩,⟨(R u39 Z319 39),Z1222,Z2230,Z3771⟩,⟨(R Z560 u76 76),Z1421,(R u119 (R u117 Z2727 117) 119),(R Z3929 u76 76)⟩,⟨Z777,Z1644,Z3112,Z4015⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4152,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1000 82),Z2064,Z3582⟩,⟨Z395,Z1277,(R Z2273 u76 76),Z3830⟩,⟨(R Z643 u45 45),(R u61 Z1467 61),(R u117 Z2789 117),Z3950⟩,⟨Z793,(R u98 Z1742 98),(R u61 Z3186 61),Z4035⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1077 18),(R u34 Z2119 34),Z3642⟩,⟨(R u65 Z434 65),(R u82 Z1328 82),(R (R Z2456 u47 47) u64 64),Z3869⟩,⟨(R u109 Z664 109),Z1513,Z2932,Z3970⟩,⟨(R Z825 u76 76),(R u98 Z1828 98),Z3328,Z4058⟩⟩,⟨⟨Z262,Z1135,(R (R Z2195 u47 47) u59 59),Z3716⟩,⟨Z518,(R (R Z1392 u95 95) u123 123),(R u98 (R u82 Z2583 82) 98),Z3907⟩,⟨Z726,Z1540,Z2994,Z3988⟩,⟨(R u82 Z902 82),(R u34 Z1911 34),Z3463,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4138,(R u65 Z31 65),(R u65 Z31 65)⟩,Z951,(R u39 Z2017 39),Z3540⟩,⟨(R (R Z349 u87 87) u103 103),Z1235,Z2236,Z3787⟩,⟨Z573,Z1429,(R u117 Z2736 117),(R (R Z3934 u76 76) u115 115)⟩,⟨Z781,(R (R Z1655 u95 95) u128 128),(R (R Z3119 u123 123) u128 128),(R Z4019 u87 87)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4157 u115 115),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1011 82),(R Z2089 u45 45),Z3614⟩,⟨Z403,Z1286,(R (R (R u109 Z2324 109) u110 110) u111 111),Z3848⟩,⟨(R u109 Z648 109),Z1481,(R (R Z2880 u55 55) u64 64),(R Z3955 u115 115)⟩,⟨Z797,(R u39 Z1763 39),Z3221,Z4042⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1094 18),(R u34 Z2137 34),Z3668⟩,⟨(R u65 Z446 65),(R u82 Z1334 82),(R (R (R Z2482 u110 110) u111 111) u128 128),Z3875⟩,⟨Z692,Z1525,Z2958,(R Z3975 u115 115)⟩,⟨Z830,(R u98 Z1839 98),Z3339,Z4063⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1155 u31 31) u55 55),(R (R Z2217 u111 111) u123 123),Z3724⟩,⟨Z525,Z1400,(R (R Z2616 u55 55) u59 59),Z3915⟩,⟨(R (R Z748 u31 31) u47 47),Z1546,Z3003,Z3996⟩,⟨(R u82 Z909 82),(R u34 Z1924 34),Z3488,(R Z4095 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4142 u115 115),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z972 18),Z2025,Z3560⟩,⟨Z353,Z1251,Z2250,Z3794⟩,⟨Z588,(R Z1444 u76 76),(R u117 Z2745 117),(R Z3939 u76 76)⟩,⟨Z785,(R u34 (R u1 Z1666 1) 34),(R u63 (R u61 Z3128 61) 63),(R Z4026 u87 87)⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4165,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1025,(R u109 Z2096 109),Z3618⟩,⟨(R u1 Z414 1),(R u18 Z1299 18),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3860⟩,⟨(R u109 Z653 109),(R (R Z1497 u95 95) u125 125),Z2912,Z3960⟩,⟨Z811,(R (R (R Z1793 u97 97) u103 103) u115 115),(R (R (R Z3227 u110 110) u125 125) u128 128),Z4047⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1109 82),(R u98 Z2152 98),Z3684⟩,⟨(R u65 Z452 65),(R (R Z1366 u31 31) u59 59),Z2488,Z3897⟩,⟨Z705,Z1530,(R Z2963 u125 125),Z3980⟩,⟨(R u18 (R u1 Z840 1) 18),Z1852,Z3397,Z4070⟩⟩,⟨⟨Z308,Z1187,(R (R Z2221 u111 111) u123 123),Z3759⟩,⟨Z550,Z1406,Z2652,(R Z3919 u76 76)⟩,⟨Z752,Z1606,Z3016,(R Z4005 u115 115)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1943 98),Z3495,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4121,(R u1 Z12 1),(R u1 Z12 1)⟩,Z934,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3506⟩,⟨(R u39 Z316 39),Z1197,Z2227,Z3764⟩,⟨Z557,Z1414,Z2673,(R Z3924 u76 76)⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z1630 u31 31) u64 64),(R (R Z3093 u59 59) u64 64),Z4012⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4149,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z997 82),Z2055,Z3577⟩,⟨Z382,Z1268,Z2261,Z3826⟩,⟨Z621,(R u61 Z1457 61),(R Z2778 u53 53),Z3945⟩,⟨Z790,(R u98 Z1735 98),(R u61 Z3183 61),(R Z4032 u87 87)⟩⟩,⟨⟨Z186,(R u117 Z1069 117),(R u109 Z2109 109),Z3637⟩,⟨(R u1 Z423 1),(R u82 Z1322 82),Z2345,Z3865⟩,⟨(R u109 Z659 109),Z1504,(R u61 Z2929 61),Z3965⟩,⟨Z819,(R u34 Z1815 34),Z3324,Z4054⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1120 82),Z2179,Z3704⟩,⟨Z512,(R Z1388 u95 95),(R u34 (R u18 Z2560 18) 34),Z3902⟩,⟨(R Z722 u110 110),Z1536,Z2978,Z3985⟩,⟨(R u18 Z894 18),Z1905,Z3452,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4134,(R u65 Z26 65),(R u65 Z26 65)⟩,Z938,(R u39 Z2013 39),Z3524⟩,⟨(R u39 Z320 39),Z1225,Z2231,Z3773⟩,⟨(R Z561 u76 76),Z1424,(R u119 (R u117 Z2729 117) 119),(R Z3931 u76 76)⟩,⟨Z778,Z1646,Z3113,Z4016⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4154 u115 115) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1007 82),Z2067,Z3596⟩,⟨Z400,Z1280,(R Z2275 u76 76),Z3831⟩,⟨Z645,(R Z1468 u31 31),(R Z2805 u120 120),Z3952⟩,⟨Z794,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u61 Z3187 61),Z4036⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1081 18),(R u34 Z2122 34),Z3661⟩,⟨(R u65 Z440 65),(R u82 Z1329 82),(R (R Z2458 u47 47) u64 64),Z3870⟩,⟨Z665,Z1514,Z2946,Z3972⟩,⟨(R Z826 u76 76),(R u98 Z1836 98),Z3333,(R Z4059 u115 115)⟩⟩,⟨⟨Z275,(R (R Z1151 u31 31) u55 55),(R (R Z2196 u47 47) u59 59),Z3719⟩,⟨Z519,(R (R Z1393 u95 95) u123 123),(R u98 (R u82 Z2586 82) 98),Z3909⟩,⟨Z735,Z1541,Z2995,Z3989⟩,⟨(R u82 Z903 82),(R u34 Z1916 34),Z3464,Z4085⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4139,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R (R Z965 u87 87) u115 115),(R u39 Z2019 39),Z3542⟩,⟨(R (R Z350 u87 87) u103 103),Z1236,Z2240,Z3789⟩,⟨Z574,Z1433,(R u119 (R u117 Z2738 117) 119),(R (R Z3936 u76 76) u120 120)⟩,⟨Z782,(R (R Z1656 u95 95) u128 128),(R (R Z3120 u123 123) u128 128),(R Z4020 u87 87)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4162 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1012 82),(R Z2090 u45 45),Z3615⟩,⟨Z404,(R u18 Z1290 18),(R (R (R (R u109 Z2325 109) u110 110) u111 111) u125 125),Z3849⟩,⟨Z650,Z1490,(R (R Z2881 u55 55) u64 64),(R Z3957 u120 120)⟩,⟨Z805,(R u39 Z1764 39),(R (R (R Z3224 u110 110) u125 125) u128 128),Z4043⟩⟩,⟨⟨(R u65 Z221 65),(R u18 Z1095 18),Z2140,Z3670⟩,⟨(R u65 Z447 65),Z1341,(R (R (R Z2484 u110 110) u111 111) u128 128),Z3881⟩,⟨Z694,Z1527,(R (R Z2959 u123 123) u125 125),(R Z3977 u120 120)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1840 98),Z3341,Z4064⟩⟩,⟨⟨Z300,Z1182,(R Z2218 u111 111),Z3745⟩,⟨Z528,Z1401,(R (R Z2619 u55 55) u59 59),Z3916⟩,⟨(R (R Z749 u31 31) u47 47),Z1547,Z3004,Z3999⟩,⟨(R u82 Z910 82),(R u98 Z1932 98),Z3489,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4145 u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z974 18),Z2028,Z3561⟩,⟨Z361,Z1260,Z2252,Z3799⟩,⟨Z590,(R Z1446 u76 76),(R (R u117 Z2751 117) u125 125),Z3940⟩,⟨Z786,(R u34 (R u1 Z1668 1) 34),(R u63 (R u61 Z3137 61) 63),(R Z4027 u87 87)⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4166,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1037,(R u109 Z2097 109),Z3619⟩,⟨(R u1 Z415 1),(R u18 Z1303 18),Z2341,Z3861⟩,⟨(R u109 Z654 109),(R Z1498 u125 125),(R u61 Z2917 61),Z3961⟩,⟨Z812,(R (R (R Z1795 u97 97) u103 103) u115 115),(R (R Z3228 u110 110) u125 125),Z4048⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1113 82),(R u98 Z2157 98),Z3686⟩,⟨Z471,(R (R Z1367 u31 31) u59 59),(R Z2513 u53 53),Z3898⟩,⟨Z718,Z1532,(R (R Z2964 u123 123) u125 125),(R Z3981 u87 87)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1877 u45 45) u53 53),Z3399,Z4071⟩⟩,⟨⟨(R u39 Z309 39),Z1189,(R (R Z2222 u111 111) u123 123),Z3760⟩,⟨Z551,Z1407,Z2653,(R Z3920 u76 76)⟩,⟨Z755,Z1617,Z3017,(R Z4006 u115 115)⟩,⟨Z917,(R u98 Z1944 98),Z3496,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4122,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z935,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3517⟩,⟨Z317,Z1200,Z2228,Z3765⟩,⟨Z558,Z1415,Z2693,(R Z3925 u76 76)⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z1631 u31 31) u64 64),(R (R Z3094 u59 59) u64 64),Z4013⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4150,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z998 82),(R (R Z2058 u103 103) u120 120),Z3578⟩,⟨Z383,Z1273,Z2266,Z3828⟩,⟨Z630,(R u61 Z1465 61),(R u117 Z2787 117),Z3946⟩,⟨Z791,(R u98 Z1736 98),(R u61 Z3184 61),(R Z4033 u87 87)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R Z1070 u87 87),(R Z2114 u97 97),Z3639⟩,⟨(R u1 Z424 1),(R u82 Z1323 82),(R Z2354 u45 45),Z3866⟩,⟨(R u109 Z660 109),Z1510,(R u61 Z2930 61),Z3966⟩,⟨Z823,(R u98 Z1826 98),Z3325,Z4056⟩⟩,⟨⟨Z249,(R u82 Z1121 82),(R (R Z2191 u47 47) u59 59),Z3706⟩,⟨Z513,(R (R Z1389 u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),Z3903⟩,⟨(R Z723 u110 110),Z1538,Z2990,Z3986⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1906 34),Z3458,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4135 u115 115),(R u65 Z28 65),(R u65 Z28 65)⟩,Z940,(R u39 Z2014 39),Z3536⟩,⟨Z328,(R (R Z1230 u87 87) u120 120),Z2233,Z3774⟩,⟨(R Z562 u76 76),Z1425,(R u119 (R u117 Z2730 117) 119),(R Z3932 u76 76)⟩,⟨Z779,Z1649,Z3117,(R Z4017 u87 87)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4155 u115 115),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1009 82),Z2068,Z3602⟩,⟨Z401,Z1282,(R u109 Z2320 109),Z3832⟩,⟨Z646,Z1478,Z2872,Z3953⟩,⟨Z795,Z1746,Z3195,Z4039⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1083 18),(R u34 Z2125 34),Z3663⟩,⟨(R u65 Z441 65),(R u82 Z1331 82),(R (R Z2459 u47 47) u64 64),Z3872⟩,⟨Z671,Z1515,Z2947,Z3973⟩,⟨Z827,(R u98 Z1837 98),Z3335,(R Z4061 u120 120)⟩⟩,⟨⟨Z289,(R (R Z1153 u31 31) u55 55),Z2198,Z3721⟩,⟨Z521,Z1394,(R u98 (R u82 Z2587 82) 98),(R Z3912 u115 115)⟩,⟨(R Z745 u31 31),Z1542,Z2997,Z3991⟩,⟨(R u82 Z906 82),(R u34 Z1917 34),Z3465,Z4087⟩⟩⟩,⟨⟨⟨⟨Z88,Z4140,Z88,Z88⟩,(R (R Z966 u87 87) u115 115),(R u39 Z2020 39),Z3543⟩,⟨(R (R Z351 u87 87) u103 103),Z1238,Z2241,Z3791⟩,⟨Z580,Z1438,(R u119 (R u117 Z2739 117) 119),(R Z3937 u76 76)⟩,⟨Z783,(R (R Z1657 u95 95) u128 128),(R (R Z3122 u123 123) u128 128),(R Z4023 u87 87)⟩⟩,⟨⟨⟨Z139,(R Z4163 u120 120),Z139,Z139⟩,Z1021,(R u109 Z2091 109),Z3616⟩,⟨Z405,(R u18 Z1293 18),(R (R (R (R u109 Z2326 109) u110 110) u111 111) u125 125),Z3854⟩,⟨(R u109 Z651 109),(R (R Z1495 u95 95) u125 125),(R (R Z2883 u55 55) u64 64),Z3958⟩,⟨Z806,Z1770,(R (R Z3225 u125 125) u128 128),(R Z4044 u115 115)⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1103 82),(R u98 Z2145 98),Z3680⟩,⟨(R u65 Z449 65),(R (R Z1363 u31 31) u59 59),(R (R (R Z2485 u110 110) u111 111) u128 128),(R Z3895 u76 76)⟩,⟨Z700,Z1528,(R (R Z2960 u123 123) u125 125),Z3978⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1841 98),Z3359,Z4065⟩⟩,⟨⟨Z303,Z1184,(R (R Z2219 u111 111) u123 123),Z3756⟩,⟨Z531,Z1402,(R (R Z2620 u55 55) u59 59),Z3917⟩,⟨(R (R Z750 u31 31) u47 47),Z1551,Z3013,Z4000⟩,⟨(R u82 Z912 82),(R u98 Z1937 98),Z3491,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4146 u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z981 18),Z2030,Z3566⟩,⟨Z377,Z1262,Z2254,Z3800⟩,⟨Z618,Z1447,Z2753,Z3942⟩,⟨Z787,(R u34 (R u1 Z1669 1) 34),(R u61 (R (R Z3149 u45 45) u53 53) 61),(R (R Z4028 u87 87) u115 115)⟩⟩,⟨⟨⟨Z173,Z4167,Z173,Z173⟩,(R Z1048 u53 53),(R u109 Z2102 109),Z3620⟩,⟨(R u1 Z417 1),Z1311,Z2342,Z3862⟩,⟨Z656,(R (R Z1499 u95 95) u125 125),(R u61 Z2918 61),Z3962⟩,⟨Z813,Z1799,Z3317,Z4049⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1114 82),(R u98 Z2158 98),Z3688⟩,⟨Z472,Z1369,(R (R Z2538 u97 97) u115 115),Z3899⟩,⟨(R Z719 u110 110),Z1533,Z2965,(R Z3982 u87 87)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u117 (R u109 Z1886 109) 117),Z3434,Z4072⟩⟩,⟨⟨(R u39 Z310 39),Z1190,Z2223,Z3761⟩,⟨Z554,Z1411,Z2654,(R Z3921 u76 76)⟩,⟨Z761,Z1623,Z3071,(R Z4009 u120 120)⟩,⟨Z922,(R u98 Z1950 98),Z3498,Z4117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4123,(R u65 Z24 65),(R u65 Z24 65)⟩,Z936,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3519⟩,⟨(R u39 Z318 39),Z1202,Z2229,Z3769⟩,⟨(R Z559 u76 76),Z1418,(R (R Z2696 u115 115) u120 120),(R Z3926 u76 76)⟩,⟨(R (R Z776 u95 95) u111 111),Z1643,(R (R Z3096 u59 59) u64 64),Z4014⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4151,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z999 82),(R (R Z2060 u103 103) u120 120),Z3579⟩,⟨Z387,Z1274,(R Z2271 u76 76),Z3829⟩,⟨Z632,(R u61 Z1466 61),(R u117 Z2788 117),Z3947⟩,⟨Z792,(R u98 Z1739 98),(R u61 Z3185 61),Z4034⟩⟩,⟨⟨(R u1 Z205 1),Z1076,Z2117,Z3641⟩,⟨(R u1 Z426 1),(R u82 Z1325 82),Z2435,Z3868⟩,⟨(R u109 Z663 109),Z1512,(R u61 Z2931 61),Z3967⟩,⟨(R Z824 u76 76),(R u98 Z1827 98),Z3327,Z4057⟩⟩,⟨⟨Z261,Z1130,(R (R Z2193 u47 47) u59 59),Z3708⟩,⟨Z516,(R (R Z1390 u95 95) u123 123),(R u98 (R u82 Z2577 82) 98),Z3904⟩,⟨Z724,Z1539,Z2992,Z3987⟩,⟨(R u82 Z901 82),(R u34 Z1910 34),Z3460,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4137 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,Z941,(R u39 Z2016 39),Z3539⟩,⟨Z331,(R (R Z1231 u87 87) u120 120),Z2235,Z3784⟩,⟨Z572,Z1427,(R u117 Z2732 117),(R Z3933 u76 76)⟩,⟨Z780,(R (R Z1654 u95 95) u128 128),(R (R Z3118 u123 123) u128 128),(R Z4018 u87 87)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4156 u115 115),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1010 82),Z2080,Z3613⟩,⟨Z402,Z1285,(R (R (R (R u109 Z2323 109) u110 110) u111 111) u125 125),Z3847⟩,⟨Z647,Z1479,Z2878,Z3954⟩,⟨Z796,(R u39 Z1751 39),(R Z3203 u64 64),Z4041⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1089 18),(R u34 Z2128 34),Z3665⟩,⟨(R u65 Z443 65),(R u82 Z1332 82),(R (R Z2460 u47 47) u64 64),Z3874⟩,⟨Z690,Z1516,Z2948,Z3974⟩,⟨(R Z829 u76 76),(R u98 Z1838 98),Z3337,Z4062⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1154 u31 31) u55 55),Z2200,Z3722⟩,⟨Z522,Z1397,(R (R Z2615 u55 55) u59 59),(R Z3914 u120 120)⟩,⟨(R (R Z747 u31 31) u47 47),Z1545,Z2998,Z3995⟩,⟨(R u82 Z907 82),(R u34 Z1922 34),Z3467,(R Z4091 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z4141 u115 115),(R u1 Z90 1),(R u1 Z90 1)⟩,Z970,(R u39 Z2021 39),Z3559⟩,⟨(R (R Z352 u87 87) u103 103),Z1247,Z2242,Z3792⟩,⟨Z585,(R Z1441 u76 76),(R u119 (R u117 Z2742 117) 119),(R Z3938 u76 76)⟩,⟨Z784,(R u34 (R u1 Z1663 1) 34),(R u63 (R u61 Z3125 61) 63),(R Z4025 u87 87)⟩⟩,⟨⟨⟨Z141,(R Z4164 u120 120),Z141,Z141⟩,Z1023,Z2093,Z3617⟩,⟨Z406,(R u18 Z1297 18),(R (R (R u109 Z2327 109) u110 110) u125 125),Z3858⟩,⟨Z652,(R (R Z1496 u95 95) u125 125),(R (R Z2884 u55 55) u64 64),Z3959⟩,⟨Z807,Z1781,(R (R (R Z3226 u110 110) u125 125) u128 128),(R Z4046 u120 120)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1107 82),(R u98 Z2151 98),Z3683⟩,⟨(R u65 Z450 65),(R (R Z1364 u31 31) u59 59),(R (R Z2486 u111 111) u128 128),Z3896⟩,⟨Z703,Z1529,(R (R Z2961 u123 123) u125 125),Z3979⟩,⟨(R u18 (R u1 Z838 1) 18),Z1850,Z3395,Z4068⟩⟩,⟨⟨(R u39 Z304 39),Z1186,(R Z2220 u123 123),Z3758⟩,⟨Z532,Z1404,Z2647,(R Z3918 u76 76)⟩,⟨Z751,Z1552,Z3015,Z4004⟩,⟨(R u82 Z914 82),(R u98 Z1938 98),Z3493,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4147,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z985 18),Z2031,Z3572⟩,⟨Z378,Z1265,Z2255,Z3813⟩,⟨Z619,(R u61 Z1454 61),Z2767,(R Z3943 u87 87)⟩,⟨Z788,(R u34 Z1723 34),Z3177,(R (R Z4030 u87 87) u120 120)⟩⟩,⟨⟨Z174,Z1057,(R u109 Z2103 109),Z3632⟩,⟨(R u1 Z420 1),(R u82 Z1316 82),Z2343,Z3863⟩,⟨(R u109 Z657 109),Z1500,(R u61 Z2919 61),(R Z3963 u87 87)⟩,⟨Z817,(R u34 Z1802 34),Z3318,Z4050⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1115 82),(R Z2166 u110 110),Z3697⟩,⟨Z491,Z1370,(R u34 (R u18 Z2551 18) 34),(R Z3900 u87 87)⟩,⟨(R Z720 u110 110),Z1534,Z2968,Z3983⟩,⟨(R u82 (R u65 Z864 65) 82),(R u109 Z1887 109),Z3439,(R Z4073 u115 115)⟩⟩,⟨⟨Z314,Z1191,Z2224,Z3762⟩,⟨Z555,Z1412,Z2665,(R (R Z3922 u76 76) u87 87)⟩,⟨(R Z772 u111 111),(R (R Z1628 u31 31) u64 64),Z3091,(R Z4010 u120 120)⟩,⟨Z924,(R Z1955 u110 110),Z3500,(R Z4118 u115 115)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

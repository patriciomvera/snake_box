import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s2549005 : Store4 := (node (node (node (node (node (lf 155659) (lf 62126769446929) (lf 1827027) (lf 3539297)) (node (lf 5570453523) (lf 136901614280857) (lf 127008761233574) (lf 131951596797976)) (node (lf 1302559) (lf 15638143177) (lf 112434528969722038816768052) (lf 102266795671606)) (node (lf 1035923583082487970) (lf 16309215443) (lf 3473695) (lf 126458870415456))) (node (node (lf 2885804043) (lf 133602810945683) (lf 123709890863261) (lf 3375473)) (node (lf 47830836387863) (lf 68723839311925) (lf 9150634525732254580904) (lf 133051376877596)) (node (lf 35736342749201) (lf 6241755149) (lf 136905641238745) (lf 117660227125306)) (node (lf 15637749897) (lf 9003002018649834406036) (lf 3277107) (lf 133057014022256))) (node (node (lf 17043571204103) (lf 12685058227) (lf 1585320401323032608) (lf 3391869)) (node (lf 118209782210711) (lf 680003) (lf 1974385) (lf 131951999451166)) (node (lf 123705863938201) (lf 122609573945543) (lf 8389500989) (lf 16107044928)) (node (lf 3288702989) (lf 66526426882133) (lf 3522881) (lf 3288702989))) (node (node (lf 927828394321764490) (lf 100617260679318) (lf 893029) (lf 126453501706256)) (node (lf 12550643851) (lf 127008023060679) (lf 7852679251) (lf 14362632278)) (node (lf 1482921) (lf 123709085573321) (lf 3350935) (lf 15369617486)) (node (lf 96768768688294) (lf 119311441666201) (lf 3539279) (lf 96768768688294)))) (node (node (node (lf 1204363) (lf 132503030849705) (lf 1810525) (lf 3359079)) (node (lf 12013723795) (lf 1531963) (lf 66528037642281) (lf 10469269532)) (node (lf 1288047087694561294) (lf 13893214411) (lf 134706483601589) (lf 117659958689846)) (node (lf 7046766631) (lf 1744981) (lf 3195173) (lf 15033401440))) (node (node (lf 1171595) (lf 133603213598867) (lf 15101321423) (lf 3506545)) (node (lf 47832446984211) (lf 95509714816837451367415836) (lf 15839543466) (lf 10940039198)) (node (lf 53328528777241) (lf 15906513101) (lf 1153058410180968664) (lf 126456320278586)) (node (lf 102816082665643) (lf 1540279456911474710) (lf 3424567) (lf 16241361010))) (node (node (lf 25840603750411) (lf 16443220149) (lf 9445746397716005191888) (lf 85771570872336)) (node (lf 48930482233367) (lf 1679561) (lf 1657386792527921200) (lf 11678277678)) (node (lf 352291) (lf 999912930287337614) (lf 14020088509751603462204) (lf 13825065027)) (node (lf 12684992683) (lf 66526426882121) (lf 3227973) (lf 12684992683))) (node (node (lf 82209907429036952849072140) (lf 35737953558553) (lf 1941733) (lf 85772107743256)) (node (lf 1302675) (lf 126458200129735) (lf 134706483716307) (lf 15436374118)) (node (lf 1876149) (lf 123709085556881) (lf 3547567) (lf 136353267253326)) (node (lf 96218677297294) (lf 136903762026649) (lf 3359063) (lf 96218677297294)))) (node (node (node (lf 1543626759) (lf 1080961229026328744) (lf 53332555702301) (lf 3506535)) (node (lf 14161436819) (lf 103366643826858) (lf 132506789404873) (lf 10469507100)) (node (lf 1318945) (lf 13893197963) (lf 2039929) (lf 126456051843126)) (node (lf 11879653543) (lf 7852499029) (lf 3326245) (lf 16242221170))) (node (node (lf 1663115) (lf 1482805) (lf 1826975) (lf 3252619)) (node (lf 47832446984199) (lf 103915929829532) (lf 68727060930637) (lf 10603724830)) (node (lf 53328528744465) (lf 8707854109071898132620) (lf 1153058409375531192) (lf 12483264570)) (node (lf 11611234443) (lf 118211661586583) (lf 3211577) (lf 11611234443))) (node (node (lf 43433863667727) (lf 1396146674501828630) (lf 9445746397715736690848) (lf 100065222246416)) (node (lf 119307817394327) (lf 1876173) (lf 141303419347153) (lf 12483584058)) (node (lf 1400995) (lf 53331750412361) (lf 17249018081) (lf 15435874371)) (node (lf 15906349229) (lf 66526963769369) (lf 3162443) (lf 15906349229))) (node (node (lf 7674638247921714299016) (lf 66524816023593) (lf 1612345848116297798) (lf 102264782405656)) (node (lf 1532043) (lf 7047094345) (lf 134156727894226) (lf 16643981347)) (node (lf 56628540153895) (lf 132505178546321) (lf 3457297) (lf 15369683030)) (node (lf 62125695688745) (lf 136903761928345) (lf 3539287) (lf 62125695688745)))) (node (node (node (lf 109962438312073) (lf 102816619602099) (lf 15101304989) (lf 3342697)) (node (lf 954862087519248530) (lf 35738222026781) (lf 136905372803273) (lf 123155772080156)) (node (lf 53328528793629) (lf 7315497035) (lf 1693419987324829752) (lf 12214829110)) (node (lf 12416589993) (lf 16443416787) (lf 3457327) (lf 1876092))) (node (node (lf 112710479126669) (lf 4094107701) (lf 1843297) (lf 3506553)) (node (lf 118208171548823) (lf 1441187618913386528) (lf 16175177901) (lf 123155906297886)) (node (lf 88521357598865) (lf 12322785372643846045710) (lf 8389566573) (lf 15033172032)) (node (lf 12550758539) (lf 999917878962077846) (lf 3408193) (lf 12550758539))) (node (node (lf 113811198713999) (lf 101167352135846) (lf 16309346531) (lf 113259361976336)) (node (lf 7969822190145161560200) (lf 47834058006599) (lf 1085497268139327664) (lf 1335363)) (node (lf 1384611) (lf 62128917192781) (lf 3187075) (lf 1015875)) (node (lf 1360113478899417126) (lf 119311441764505) (lf 3359055) (lf 1360113478899417126))) (node (node (lf 1543675923) (lf 136901614297269) (lf 127008828350631) (lf 117657945423896)) (node (lf 10478164998020239958028) (lf 15638012103) (lf 2007157) (lf 102266258800686)) (node (lf 127005338443943) (lf 12470512450370236071954) (lf 3522845) (lf 136353804124246)) (node (lf 35737416605713) (lf 1827037) (lf 3440993) (lf 35737416605713))))) (node (node (node (node (lf 548875) (lf 97318524526737) (lf 1827019) (lf 3162467)) (node (lf 10134659219) (lf 136901614182553) (lf 1908841) (lf 136349643374616)) (node (lf 1288047087694561294) (lf 15638012041) (lf 112434676543674628493180980) (lf 12214337590)) (node (lf 1035927981128999074) (lf 14430134419) (lf 3490079) (lf 131956428636256))) (node (node (lf 5033287691) (lf 102816619585683) (lf 1008927826794610844) (lf 3441009)) (node (lf 47832447000599) (lf 35738221912093) (lf 9150666052578913616040) (lf 136349911810076)) (node (lf 53328528793617) (lf 14832738507) (lf 136905641107641) (lf 123157785346106)) (node (lf 8560118009301034123400) (lf 1761367) (lf 3309875) (lf 136355548954736))) (node (node (lf 25840603766799) (lf 16443154611) (lf 1585320401054597152) (lf 3416479)) (node (lf 963857191877664914) (lf 811075) (lf 62129722499121) (lf 133051511095326)) (node (lf 123705863938193) (lf 999913480378728646) (lf 8389369917) (lf 16241279040)) (node (lf 7315267629) (lf 53332287348809) (lf 3547567) (lf 7315267629))) (node (node (lf 927837191354310794) (lf 1515577) (lf 958565) (lf 131951059927056)) (node (lf 1286283) (lf 127008023109831) (lf 7852679219) (lf 15033172003)) (node (lf 1876137) (lf 132505178595529) (lf 3449251) (lf 126457662455886)) (node (lf 792729753094504590) (lf 136903762043033) (lf 3162451) (lf 792729753094504590)))) (node (node (node (lf 1335435) (lf 132503030849681) (lf 68725987057749) (lf 3408231)) (node (lf 14161207443) (lf 4094124083) (lf 108807456308923179341512744) (lf 10940022812)) (node (lf 157232243326990) (lf 1679563) (lf 136905641074869) (lf 123157516910646)) (node (lf 7046832169) (lf 6241820755) (lf 3227941) (lf 15436914790))) (node (node (lf 11476787339) (lf 6863008549520194945170) (lf 15101321375) (lf 3277173)) (node (lf 30238650327047) (lf 103916399665309) (lf 15839346858) (lf 95668115193886)) (node (lf 35736342732817) (lf 14027432077) (lf 1153058410180968632) (lf 131953878499386)) (node (lf 96218878664843) (lf 1540279456911376406) (lf 3473719) (lf 16644014200))) (node (node (lf 43432789794827) (lf 1499191) (lf 8302034753247350751392) (lf 86871082516496)) (node (lf 84628054252200188107210772) (lf 1745097) (lf 1657386792527724592) (lf 12214255651)) (node (lf 417827) (lf 1712209) (lf 2105567) (lf 14362001475)) (node (lf 15906218155) (lf 66526426882073) (lf 3260741) (lf 15906218155))) (node (node (lf 82209907429036952849072136) (lf 66524816023607) (lf 2007269) (lf 86871619387416)) (node (lf 1302667) (lf 1646665) (lf 134706483716275) (lf 16107462768)) (node (lf 1026919682631073954) (lf 132505178579089) (lf 3383707) (lf 13825441870)) (node (lf 1450033) (lf 136904298930377) (lf 3424599) (lf 1450033)))) (node (node (node (lf 9740205152083120300038) (lf 1080961228892078224) (lf 68725987057693) (lf 3539303)) (node (lf 10182981059645284720658) (lf 1548349) (lf 132506789404841) (lf 10469531676)) (node (lf 18144022470681) (lf 1663115) (lf 1693419988130267224) (lf 131953610063926)) (node (lf 12416524455) (lf 7852433429) (lf 3162411) (lf 16643981413))) (node (node (lf 13624500363) (lf 4094074931) (lf 14967038159) (lf 3375481)) (node (lf 100615582834835) (lf 35738222010417) (lf 68727060930605) (lf 10603749406)) (node (lf 53330676293657) (lf 1695823) (lf 1024115) (lf 548928)) (node (lf 102816082649227) (lf 122609976533143) (lf 3277117) (lf 102816082649227))) (node (node (lf 96216999387275) (lf 1396146674501730326) (lf 9445746396616225063072) (lf 102264245534736)) (node (lf 7969822190145161576596) (lf 1876181) (lf 141303419347121) (lf 524323)) (node (lf 1466531) (lf 62128917192783) (lf 17248952545) (lf 16107044931)) (node (lf 15906218125) (lf 103972048106303450790821912) (lf 3244363) (lf 15906218125))) (node (node (lf 7674638256168252850316) (lf 66524816023577) (lf 1612345848116068390) (lf 10201071640)) (node (lf 837756402579685514) (lf 5973286921) (lf 134156727894194) (lf 16644333688)) (node (lf 56628540203047) (lf 132506252353681) (lf 3277077) (lf 126458199326806)) (node (lf 35737416622097) (lf 8265118743802991411352) (lf 3211609) (lf 35737416622097)))) (node (node (node (lf 1138699) (lf 100617462112403) (lf 14832803997) (lf 3244397)) (node (lf 1237015) (lf 68723839311931) (lf 136905372803241) (lf 10469810204)) (node (lf 18144022437905) (lf 6241787981) (lf 141303956283625) (lf 12482773050)) (node (lf 11879653513) (lf 14832836821) (lf 3506479) (lf 131956831289446))) (node (node (lf 112711552966797) (lf 3825639445) (lf 53332555800657) (lf 3539321)) (node (lf 118209782161559) (lf 1441187618644951072) (lf 15906480301) (lf 10604027934)) (node (lf 123705863954585) (lf 1504246261309063182) (lf 8389566557) (lf 827456)) (node (lf 6862972516324592599178) (lf 999917328870719638) (lf 3440961) (lf 6862972516324592599178))) (node (node (lf 96217938911371) (lf 101167352135830) (lf 1089997568963535010) (lf 117657408552976)) (node (lf 10671595659) (lf 56630687948871) (lf 1153054011597390000) (lf 13825064995)) (node (lf 1417379) (lf 62128917192721) (lf 3285391) (lf 117661569302606)) (node (lf 1360113478899417102) (lf 123709622509769) (lf 3440975) (lf 1360113478899417102))) (node (node (lf 3422724115) (lf 101717107875993) (lf 127558852821190) (lf 123155503644696)) (node (lf 10537312397) (lf 13490512009) (lf 68727597867123) (lf 11677466670)) (node (lf 127005875314855) (lf 133605092925651) (lf 3359007) (lf 14362312790)) (node (lf 62126769446957) (lf 14832787659) (lf 3473761) (lf 62126769446957))))) (node (node (node (node (lf 548883) (lf 132503030849709) (lf 1728715) (lf 3228003)) (node (lf 12013707411) (lf 833265998702641304) (lf 66528037642343) (lf 10201563160)) (node (lf 157232310509590) (lf 1663051) (lf 136905641320661) (lf 12214362166)) (node (lf 1384489) (lf 133605092909203) (lf 3522847) (lf 133055940280416))) (node (node (lf 5033517067) (lf 133603213631667) (lf 1843423) (lf 3457393)) (node (lf 30238650327059) (lf 68723839311917) (lf 15235375275) (lf 10469998620)) (node (lf 53330676293663) (lf 15906480331) (lf 141303956185305) (lf 12483076154)) (node (lf 1400875) (lf 48934106488855) (lf 3326259) (lf 16107143280))) (node (node (lf 43432789811215) (lf 12685090997) (lf 141302345474257) (lf 3383707)) (node (lf 963870386419851410) (lf 696397) (lf 62129454063665) (lf 136350046027806)) (node (lf 123705863905425) (lf 999913480378728590) (lf 68727329366077) (lf 16643981376)) (node (lf 4094009357) (lf 66526963769431) (lf 3178821) (lf 4094009357))) (node (node (lf 1187857) (lf 35737953558581) (lf 1876195) (lf 136349106503696)) (node (lf 1532061) (lf 117661570236615) (lf 64329148424243) (lf 15033720928)) (node (lf 1482925) (lf 132505178595473) (lf 3482023) (lf 131955220676686)) (node (lf 96768768688270) (lf 136904298930389) (lf 3277139) (lf 96768768688270)))) (node (node (node (lf 1335443) (lf 132503030833297) (lf 53332555767837) (lf 3424615)) (node (lf 1466515) (lf 4094124075) (lf 108807751488355205353373736) (lf 100066027552796)) (node (lf 14966595743) (lf 1695947) (lf 1103514964915290292) (lf 12214640694)) (node (lf 3825541129) (lf 7852433491) (lf 3260709) (lf 16108003440))) (node (node (lf 13624270987) (lf 8929043885775664726162) (lf 1827031) (lf 3309941)) (node (lf 47830836371463) (lf 103916399599773) (lf 15168258218) (lf 100066161770526)) (node (lf 53328528777233) (lf 15906611405) (lf 1153058410180837560) (lf 133053390143546)) (node (lf 11745468587) (lf 1540278906820018198) (lf 3506487) (lf 11745468587))) (node (node (lf 25840603750407) (lf 31339772698647) (lf 9445746397716005191840) (lf 9663963152)) (node (lf 84628054252200188107210760) (lf 1876169) (lf 1657386792259289136) (lf 12215148598)) (node (lf 811043) (lf 53331750412365) (lf 2097374) (lf 15033172035)) (node (lf 12685025453) (lf 66526963769429) (lf 3293509) (lf 12685025453))) (node (node (lf 6493974569610265067656) (lf 66524279136281) (lf 1892455) (lf 10939990040)) (node (lf 1532063) (lf 5436416071) (lf 134706483585203) (lf 16241279011)) (node (lf 1368103) (lf 132506252353737) (lf 3326217) (lf 123159664394326)) (node (lf 35737416622125) (lf 123709622395033) (lf 3473751) (lf 35737416622125)))) (node (node (node (lf 92919001391241) (lf 1466419) (lf 15101305045) (lf 3211625)) (node (lf 99516339658901) (lf 35738222026805) (lf 136904835915977) (lf 113260167282716)) (node (lf 18144022470673) (lf 1679437) (lf 1693419988130267192) (lf 133053121708086)) (node (lf 11342766217) (lf 14564368595) (lf 3359023) (lf 16644874360))) (node (node (lf 9887797121270329483274) (lf 3557187605) (lf 14967038111) (lf 3424633)) (node (lf 118207768879251) (lf 1441187618913452080) (lf 13429734148748914294828) (lf 113260301500446)) (node (lf 53330676293649) (lf 44535523106831) (lf 1024059) (lf 13825065024)) (node (lf 12550791339) (lf 999917878962176198) (lf 3350935) (lf 12550791339))) (node (node (lf 113809185431691) (lf 1396146124410372118) (lf 1859683) (lf 9664200720)) (node (lf 7969822186296669536392) (lf 125358554317000) (lf 1153054011597586640) (lf 1335360)) (node (lf 1859747) (lf 53331750412305) (lf 141303889133792) (lf 16241279043)) (node (lf 1433647) (lf 123709622509781) (lf 3293515) (lf 1433647))) (node (node (lf 7674638256168252850312) (lf 94300641405253634983526424) (lf 1612345298024710182) (lf 10201096216)) (node (lf 1286173) (lf 14027399367) (lf 134156727763122) (lf 1015843)) (node (lf 56628540137479) (lf 1728595) (lf 3522841) (lf 131955757547606)) (node (lf 62126769446959) (lf 14967087315) (lf 3318163) (lf 62126769446959)))) (node (node (node (lf 1006739467) (lf 133602945179827) (lf 14832738461) (lf 3309933)) (node (lf 17044108140563) (lf 68723570860061) (lf 136904835670185) (lf 15369207836)) (node (lf 35736342749209) (lf 7315529805) (lf 141303956283609) (lf 12482797626)) (node (lf 15637815465) (lf 16443449557) (lf 3522863) (lf 136354877866086))) (node (node (lf 1171471) (lf 7852236853) (lf 1585320401323098192) (lf 3187075)) (node (lf 100615985488019) (lf 581699) (lf 132507057627309) (lf 15369224222)) (node (lf 123705863954577) (lf 1504246261309030414) (lf 8389566525) (lf 1876032)) (node (lf 1417261) (lf 1777753) (lf 3473729) (lf 1417261))) (node (node (lf 113810124955787) (lf 828762948696850582) (lf 827491) (lf 123154966773776)) (node (lf 1302685) (lf 118211393167559) (lf 1153054011328954544) (lf 13825761358)) (node (lf 1482915) (lf 132505178595533) (lf 3293443) (lf 123159127523406)) (node (lf 1360113478899384334) (lf 123709622509721) (lf 3457359) (lf 1360113478899384334))) (node (node (lf 3422740499) (lf 136901614297257) (lf 127558852821158) (lf 15369175064)) (node (lf 14832345237) (lf 14564335817) (lf 68727597867093) (lf 11677491246)) (node (lf 127005875364007) (lf 16309199059) (lf 3408159) (lf 15033213024)) (node (lf 35737416572945) (lf 1810643) (lf 3490145) (lf 35737416572945))))) (node (node (node (node (lf 9518817198302440800262) (lf 97318524493969) (lf 122060556353738) (lf 3309923)) (node (lf 1237139) (lf 1116994424494424216) (lf 62129454243913) (lf 86871887822876)) (node (lf 157232310509582) (lf 1486229663507824650) (lf 136905641320629) (lf 113261912113206)) (node (lf 3825541159) (lf 16309182611) (lf 3178789) (lf 136354475212896))) (node (node (lf 11476770955) (lf 133602945163411) (lf 15101321431) (lf 3482023)) (node (lf 47830836371475) (lf 68723839311901) (lf 15839543498) (lf 10603487262)) (node (lf 35736342732825) (lf 14832771277) (lf 141303956054201) (lf 15369453626)) (node (lf 10994520700901422022666) (lf 1540279456911474758) (lf 3359031) (lf 136355683172466))) (node (node (lf 43433863553039) (lf 16443187381) (lf 141302345474209) (lf 83572547584016)) (node (lf 1253401) (lf 11953940565911115726914) (lf 1657386792527921232) (lf 10604216350)) (node (lf 1008894837821505680) (lf 999913480378695822) (lf 68727329235005) (lf 1015872)) (node (lf 11879686315) (lf 53332287348761) (lf 3195205) (lf 11879686315))) (node (node (lf 44532435656719) (lf 35737953558569) (lf 1908965) (lf 9664692240)) (node (lf 12550660243) (lf 126457663258823) (lf 7718199347) (lf 1876131)) (node (lf 1876141) (lf 132506252353741) (lf 3514795) (lf 133054732320846)) (node (lf 96768768655502) (lf 123709622493337) (lf 3342675) (lf 96768768655502)))) (node (node (node (lf 10872832138) (lf 132503030800529) (lf 68725987057741) (lf 3457383)) (node (lf 1728659) (lf 12550824107) (lf 136905372803303) (lf 102265050841116)) (node (lf 999887088878010510) (lf 13893197963) (lf 1117027413064843444) (lf 15369420854)) (node (lf 7046897705) (lf 5973385237) (lf 3309861) (lf 16241279077))) (node (node (lf 1400971) (lf 8929061900174174208146) (lf 1827023) (lf 3342709)) (node (lf 47832447049751) (lf 103916332548268) (lf 1941613) (lf 102265185058846)) (node (lf 53330676293661) (lf 15906480269) (lf 1121530463204868280) (lf 136351925076026)) (node (lf 12550774955) (lf 119311441748167) (lf 3522871) (lf 12550774955))) (node (node (lf 43432789794823) (lf 1396146674501828646) (lf 9445746397716005126304) (lf 10939924496)) (node (lf 101715631349911) (lf 1745101) (lf 132507057856689) (lf 12482723875)) (node (lf 1368227) (lf 62127843434573) (lf 17249018097) (lf 827459)) (node (lf 15906250925) (lf 66526963769417) (lf 3342661) (lf 15906250925))) (node (node (lf 7674566190327676371080) (lf 66524816023605) (lf 57731273252903) (lf 100065759117336)) (node (lf 1532051) (lf 5973286983) (lf 133605898215603) (lf 16241680498)) (node (lf 30239724216359) (lf 123709085524113) (lf 3244301) (lf 14362124374)) (node (lf 35737416622121) (lf 136904298930329) (lf 3490135) (lf 35737416622121)))) (node (node (node (lf 110511187435657) (lf 92487031319405306755432466) (lf 15101305037) (lf 3309929)) (node (lf 117108525703317) (lf 35738222026797) (lf 136904835915945) (lf 117658213859356)) (node (lf 35736342749213) (lf 6241755211) (lf 1693419988130136120) (lf 136351656640566)) (node (lf 15637749927) (lf 14832804051) (lf 3440943) (lf 1015909))) (node (node (lf 112711552835723) (lf 7852171315) (lf 14966972575) (lf 3449251)) (node (lf 100615985504407) (lf 1441187618913452064) (lf 16175177933) (lf 117658348077086)) (node (lf 88521357631641) (lf 1504246261309063238) (lf 942139) (lf 14362001472)) (node (lf 11745452171) (lf 999917878962176150) (lf 3375425) (lf 11745452171))) (node (node (lf 96217938927759) (lf 101717107957911) (lf 13060808269526108487714) (lf 9664225296)) (node (lf 7969822190145161576584) (lf 1630279) (lf 1153054011597586608) (lf 548899)) (node (lf 10773348927599370633250) (lf 62127843434513) (lf 3162371) (lf 16643981379)) (node (lf 26941189316623) (lf 136903762043093) (lf 3342667) (lf 26941189316623))) (node (node (lf 1204243) (lf 101717107974297) (lf 128108608643239) (lf 113259898847256)) (node (lf 10478164998020239958036) (lf 14564270279) (lf 133605831098546) (lf 1335420)) (node (lf 100617059377319) (lf 47834460741651) (lf 3391773) (lf 133055269191766)) (node (lf 62125695688721) (lf 14967087307) (lf 3375457) (lf 62125695688721)))) (node (node (node (lf 5033271307) (lf 133603213615283) (lf 123709890928797) (lf 3285391)) (node (lf 30238650343447) (lf 35738221977629) (lf 8855486620552901755048) (lf 131951865233436)) (node (lf 53328528793625) (lf 5436448781) (lf 141303956283577) (lf 113262180548666)) (node (lf 15637881001) (lf 16443482325) (lf 3162419) (lf 15436054630))) (node (node (lf 17043571204107) (lf 12416622771) (lf 1585320401323098144) (lf 3219847)) (node (lf 118209782145171) (lf 614467) (lf 1080994217999302828) (lf 126454441230366)) (node (lf 88521223381137) (lf 1504245711217672206) (lf 8389501021) (lf 15435874368)) (node (lf 4094009387) (lf 53332287348821) (lf 3506497) (lf 4094009387))) (node (node (lf 113811198697611) (lf 101167352037526) (lf 860261) (lf 15369109520)) (node (lf 1286291) (lf 127007486189767) (lf 1990771) (lf 14362001443)) (node (lf 1417385) (lf 114912858316945) (lf 3326211) (lf 13825253454)) (node (lf 1360112928808026126) (lf 136903762043081) (lf 3490127) (lf 1360112928808026126))) (node (node (lf 5570224147) (lf 136901614297241) (lf 127558852591782) (lf 126454038577176)) (node (lf 8117414157133615890572) (lf 15638077641) (lf 68727597867061) (lf 11677958190)) (node (lf 819750800968704162) (lf 133604958691475) (lf 3440927) (lf 15369764960)) (node (lf 62126769446953) (lf 14967005387) (lf 3514795) (lf 62126769446953))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcda3d6c3810769 0xbf416a47af86a6 0xd2417a83448f63 0x1ed632286088f67) (w 0x16dc3dbc6450af5 0x1eee31b85968f73 0xd123dec6450b6d 0x17021afc05906be)) (q (w 0x159c2df45c18ad2 0x18d23dfc5830576 0x1f0e2dd87c18c6e 0x1f1631a86370c45) (w 0xb523e3c45908f5 0x19142ca43e187c2 0x18d431b85f88f93 0x1f2e28b84430c6b))) (q (q (w 0x144a3e6c1250885 0x1edc2fb47cf890a 0x18ca3e9c1090fa3 0x19142fb47d58c8a) (w 0x1f663da86328faf 0x1f6e24287cf08e2 0x55c2e685f50b1d 0x159430747dd858e)) (q (w 0x16563de85948fbf 0x101a3dec7d50b4d 0x65c25147d5861a 0x1f8e1c084068fc3) (w 0x96a3f2c6450c41 0x110a3f3c0b3044e 0x15a42c247e98bee 0x7a23f5c1070b0b)))) (q (q (q (w 0x5cc0ec47ed836a 0x15ac2bd81068fdf 0x15ee3e486208ad7 0x16023f8c1f50575) (w 0x1aba3f9c5990c4e 0x96a3fac6ab036a 0x5b413047f78166 0x4c422147f988ea)) (q (w 0x48432e413186b6 0x8a400747fb824a 0x4f408747fd82a6 0x167e31e859e827b) (w 0x143a3ffc26b049d 0x12242644801848e 0xbf41dc41f183e2 0x1f94304448985ea))) (q (q (w 0x1f142644803898e 0x79401684aa8f8b 0x20160d682050972 0x41a403c7f3020d) (w 0x422404c5650b02 0x8aa405c11f013e 0x5f423e480d847e 0x422408c48f101f)) (q (w 0x3a409c2b90f72 0x17fc2fe48158dc2 0x110440cc5bf102f 0x207631385dc9037) (w 0x177a40fc36d08a1 0x20862cd85df8bfe 0x11022b1c5630b51 0x206c15c48238fa2))))) (q (q (q (q (w 0x209637b800e9037 0x3a36ac6d5001d 0x1b4400746e58dca 0x105c1b082d48da3) (w 0xf661ec83e086c3 0x7741f0c5650b31 0x1b9c00745998b7a 0x19142d346e785aa)) (q (w 0x209e3e185168b4f 0x16b2414c5a70b6d 0x160c129882b8ace 0x17ae31b85ea905b) (w 0x20c61d5882f8afe 0x15fa2f4c6450bd1 0x20ac12a48338ac6 0x21c06248358b06))) (q (q (w 0x1b36366800e906f 0x176a2b4c5690b39 0x9ac3bc459d8bd6 0x98241cc7370e12) (w 0xf1438b483b82fa 0x17da41ec70b0e12 0x190c320483f8bd2 0x159e2b385828c83)) (q (w 0x1e1a2c1c19702d5 0x2106385873904d6 0x55c2d8863f0b11 0x85c2ad85a08b63) (w 0x1b840b5455b8b1a 0x171416345a18ee2 0x1e6437b816a8dc3 0x55c2b085908def)))) (q (q (q (w 0x11ac28385828ac3 0x160e0a7852d0a62 0x1646232846b09e5 0xae23b8c02f0521) (w 0xe0c1db48439032 0x53c0a98260908b 0x21260da81e0908f 0x12a2425c1b50955)) (q (w 0x19142ec484d88b2 0xcf4427c5f70c8b 0x214e22c84f690a3 0x1e92081c8330205) (w 0x160242ac79f091e 0x1f7c2f64857903a 0x16a63dd85a890b3 0xcf23ddc8310211))) (q (q (w 0xc3c203485b8b3a 0x217e0be847e90bb 0x1aba430c17d03d1 0x14cc29a86c3044a) (w 0xa6435248638d8e 0x1efc08448658536 0x9d62d882748f7f 0x3a2d8c847001d)) (q (w 0x11ac27846dd8dba 0x6cc0f2484788ca 0x7743f9810890cf 0x6060a7818090d3) (w 0x136c26b82ff0941 0x119c235852a90d7 0x2cc111825a90db 0xbf418084dc90df)))))) (q (q (q (q (q (w 0x21ce2b2862490e3 0x7260e481d10955 0x21d62348329097d 0x132243bc1f30575) (w 0x85414848798af6 0x21f60d481e490f7 0x77a43fc5b7056d 0x18f42ab45a98b52)) (q (w 0x55c00385871103 0x221624185149107 0x11d2443c4fb0d89 0x9ac3a3488982da) (w 0x221e44386c69117 0x22360ed85950571 0x155e2ac8557000d 0x146217ac2f505d1))) (q (q (w 0xd122acc2530f7a 0x1a0a17ac34905ea 0xb523dec26904d6 0x9b428b436386c6) (w 0x22460b98474911f 0x116e0aa846508b5 0xbc449c0310959 0x225e1868348912b)) (q (w 0x2266015802d0959 0x1cd244dc2990e69 0x1f942ec489d8402 0x18942b285bc8bb3) (w 0x189613586b08acb 0x1f9615b882904a1 0x27c081c10304a1 0x227e0c881e49053)))) (q (q (q (w 0x178a2bdc57b03b5 0x17422f1c5c50c7a 0x10541b045d18c7a 0x2286241851886c3) (w 0x1d12451c5e90c41 0xbdc17348a584da 0x1832453c3bb076e 0x21e40ee460d8c6e)) (q (w 0x21e617183488c6f 0x1a42454c41705a9 0xbc0f2429d853a 0x22b61cd82d49157) (w 0x12261938489076e 0xf561ea83db05a9 0xb52457c3eb05a9 0x105445448b185ee))) (q (q (w 0x22d61e585169167 0x132a45bc4830a61 0xf840ed457b8af6 0x96c0c981809173) (w 0x22f604682611177 0x942336c66d001d 0x22042e248bf8ac6 0x1d9a2e2c2c7000e)) (q (w 0x564007488189ea 0xdb61b682d482b3 0x14aa460c22504c1 0xbdc17248c38906) (w 0x210e421843e918b 0x18a2463c35b0885 0xe041db46298bfe 0x232e1cf84f09193))))) (q (q (q (q (w 0x10fa466c30d0685 0x156c0ab48cf878e 0x234611b84e30ab7 0x234e082882f0751) (w 0x41246ac7d1087d 0x89427b48d78142 0x86e10d825a91b3 0xada46dc45909e1)) (q (w 0x209c15b48dd854e 0x6617d8018904f 0x152c17dc48f09b9 0x238641f844291bf) (w 0xf9c16a48e38756 0x120c26e48e587da 0x9cc15d851903d6 0xf961f288ae91cf))) (q (q (w 0xa421b3c36706d9 0x110a1b6c2430492 0x23a608388af8fa2 0x20c2475c04506aa) (w 0x23b646b80a1078e 0xd1244fc89f03d1 0x43a477c0310052 0x18a42fe48f18272)) (q (w 0x18a611284f28bfb 0x213e221884f066d 0x942415c82b0bdd 0x23ce08288339066) (w 0x23d6300858511ad 0x23de1d4882f0211 0x131a47cc8af0209 0x20c408248fb86a6)))) (q (q (q (w 0x110a47fc0af11fb 0x173c163490186a2 0x240e07282b08b9f 0x11c2482c4550959) (w 0x4cc47148039006 0x17fc2f749078146 0x17fe0dc87fc8bdf 0x2372484c7d10209)) (q (w 0x16ba485c6010b82 0x242c21f45af8b86 0xeac31385ec9217 0x1ebc2ec84c6921b) (w 0xb9c1da45d986a6 0xba6174834285cf 0x9623e8c7d1020d 0x2434307490f8302))) (q (q (w 0x24360b081808c1f 0xe9a401c4831005 0xd4c16d84c71146 0x244605781049147) (w 0x97a489c48508e1 0x64c29849158332 0x11f248bc49708fa 0x13ca48cc49702f6)) (q (w 0xb1a48dc507043a 0xf0c1df85c98b92 0xb9423d491d8c62 0x11ec3f08480923f) (w 0x123c2a785288fc3 0x248e18482e89243 0x105e1858417080d 0x3a492c197093d))))))) (q (q (q (q (q (q (w 0x14d437c80f101de 0x87427a46c98d92 0x1b2437f46f98a0e 0xeac41f843c8d93) (w 0x17362e682c6924f 0x13c427b82430a1d 0x24ae31a85129253 0x1232496c36b09b5)) (q (w 0x62623884750312 0xb1a246c8090bb9 0x214422145dd8bc6 0x28408f88e28bc7) (w 0x24be05782509013 0x1f52304c7d70c11 0xb6c3d747d7882a 0x24ce18582d49263))) (q (q (w 0x153249ac2e30769 0x123c26a49378a9e 0x28408981049273 0x24f602281069277) (w 0x5fa117c153045d 0x11ac286417f829e 0x8b60a9822c8a1b 0x60a0ddc1510375)) (q (w 0x54c1154183829e 0x200623588008457 0x127a287c46b0a1d 0x119c251449f88ce) (w 0x12fe23484be8947 0x2032250c4670941 0x117c245480d82a6 0x140e23185028917)))) (q (q (q (w 0x69a183c2bf060d 0x118c28041a78292 0x85e0a582168a03 0xde225ac4610969) (w 0x53422b43798582 0x115e217885c829b 0x23423eac42f0fa9 0xf1c483485d88c6)) (q (w 0x15762ae800691a3 0x55a003c55f000d 0x16240ab455f8b0e 0x16262c581568b0f) (w 0x55a2c5c58d02ad 0x171c16341578b1e 0xb1e2e582c68b1b 0x15c22bbc6430aed))) (q (q (w 0x170c2ba45718c4e 0x15e62e185788aeb 0x164a2c7c63d0c05 0x18fc2c345938c7a) (w 0x163631f858c8b0f 0x16222e1c6310c09 0x18c42e445898c62 0x162e30f858a8b8f)) (q (w 0x1752163c61f058d 0x17d42ae45c98bea 0x172e2fa85cc8abb 0x16922b6c5b50ad9) (w 0x16d400345a58b6a 0x53e0a7800e800f 0x3a0aec15d001d 0x544007415582aa))))) (q (q (q (q (w 0x54e0a9800e82a3 0x3a0adc15b001d 0x1aa400745b58db2 0x1756374800e8b9b) (w 0x3a2fac6ef001d 0x1a2c00746038dd6 0x187e379800e8c0b 0x5aa007c64f001d)) (q (w 0x340b5400b8016 0x1174161814c801b 0x52e0a5885c829b 0x23b20b5c12311d5) (w 0x2164238445d823e 0xf241e085ca8c4f 0xf26303814c8783 0x2032318c30b094d))) (q (q (w 0x2c0a9425784ae 0x18fe14c82b68c7b 0x132a321c32d09b5 0x14622b2c2b90aca) (w 0x232a327c57f0f82 0xe6427b468b872e 0x123419f46a989e6 0x1b662828920891b)) (q (w 0x10841b48143089d 0x14ac23b82588dd3 0x1bbe25784a68dd7 0x12b4379c1cb097d) (w 0x187242ec4a710b3 0x122a30ec4b50b96 0x239a465c5870c2a 0x15fc3db87c10b6e)))) (q (q (q (w 0x23b62ef833691d7 0x1f72483c09b021d 0x2372259c4b30962 0xc14203493f84c6) (w 0xc3442e494186ea 0x250e25c84d690bb 0xe9a4a2c12f1085 0x63c2454947907e)) (q (w 0x12d630d84b4831f 0x1164170849108f5 0x136c17f84d68c37 0x252e22c89289293) (w 0xcda4a6c459094d 0x1a18bc31b062e 0xcf419b80230022 0xeac03f8378929f))) (q (q (w 0x253c2f34951874e 0xe9c1d5807f06f2 0x144c0c7851680ff 0x18c625b8630831f) (w 0xcf419b8023060d 0xadc40c843e92a7 0x254c4a785d69033 0x120417c847c92ab)) (q (w 0x251614c894492af 0x172630385c912a5 0x1532303c8230209 0xd9c2274959885a) (w 0xb6c1d343678aa6 0x2576212854c92b7 0x12c4263495f8aa6 0x154c40f44b1869e)))))) (q (q (q (q (q (w 0x25861128258903f 0x35c06c80830131 0x107420d82d48107 0x12b419686f28837) (w 0x174437046f3894e 0x5fc23e45d192a6 0x258e1de852c8dc3 0xb524b2c4b7094d)) (q (w 0xf5c16a49678932 0xbc0dd43d787be 0x129c25684bb12d3 0x11ec17b891e92d7) (w 0xfc41f482d492db 0xe6c19387b092df 0x25c600385d68f63 0x14b24b9c0450f7d))) (q (q (w 0x9f4298497584f2 0x25e61a584dc92ef 0x1b824bac50712e9 0xe1c27b497b922e) (w 0xcb4192840692fb 0x26061a988f892ff 0x260e283821f09e9 0x175e2eb82c512a5)) (q (w 0xb141bb8971060d 0x1fc1d380230022 0x19142f487af067a 0xd4c21e89270bee) (w 0x8e112890e8023 0x412183c55112b9 0x12dc16a495d8136 0xd0c17b82e892e3)))) (q (q (q (w 0x261e1ca87d4930b 0x14b24c4c1cb0375 0x123c0c0498b8a16 0x83426d41818936) (w 0xe643ea498d8972 0x9fc4bd4399873e 0xac1a2498f8a62 0x264e18884ad1323)) (q (w 0xd0a4c3c39b130d 0x26c084434385be 0x25961848964932b 0x220e0e0801d1105) (w 0x158231ac635087d 0x9424cbc1fb03fe 0x2bc08444e589ca 0x266e1bf82d49333))) (q (q (w 0x26762e5862d0a01 0x22b24cfc38109e1 0xc441a249a18646 0xe1405f83b69347) (w 0x269e28284f0934b 0x248a1aec35d06c5 0xdf427843638592 0xba618682e89247)) (q (w 0x26a626385fd0885 0x110a4d5c3c50885 0xa0c298492b9256 0x10bc2a649ad892e) (w 0x26c619482d4935f 0x231c2fec5fd0999 0xb741da49b386b6 0xcb426a42dd8702))))) (q (q (q (q (w 0x1f8622c87e0876b 0x69a4dac08b029d 0x7924dbc55f0b26 0x12aa4dcc4ab09a6) (w 0x104c48549bb836e 0xa9c20988429217 0x26f613987169087 0x12b24dfc6010881)) (q (w 0xc341a249c188b2 0x271629a87009387 0x271e1e882731031 0x27260f681ef0abd) (w 0x272e210841f05a9 0x27360f681ef02ad 0x1c3c006800b0d99 0xe741ca84f0939f))) (q (q (w 0x8140f2439588b2 0x274e02f834893a3 0x227e44f818303d1 0x101a454c39b1151) (w 0x153c49c49d5811e 0x1eee05087ba9273 0x624ebc17908f9 0x6603780730336)) (q (w 0x1f6628c87d908e5 0x21624ecc1970305 0xb5242cc94d08b2 0x11641ca896d0602) (w 0x1b343fe897c93b7 0x87c28384f293bb 0x2786046829093bf 0x140a4f1c5f7087d)))) (q (q (q (w 0x168c31682170a6a 0xc6426345a3846e 0x18442ef834f066e 0x1e121a7c7b50c42) (w 0x14d42998723044a 0x4b60968686898f 0x15a4316c16d03b9 0x279e25784ca93cb)) (q (w 0x1204241816d0ab1 0x814435455988f6 0x2240a949e982be 0x13c4121822a93d7) (w 0xe0c45349ed89ee 0x27be1c084f68707 0xe04278824309ed 0x27c411584f693e3))) (q (q (w 0x5f412f49f18702 0x5440a781e893e7 0xe7428e850e93eb 0x12040cb817e8a3b) (w 0x2624253417f88f6 0xc34256447b895a 0x1346268854c9313 0xee22cac59503b1)) (q (w 0x2f440a42e185c2 0x27e64f5825893ef 0x5cc3c049fb84be 0x27fe247847c93fb) (w 0x25ec0c9839d0a55 0x25c2500c47d0dc2 0xc94256497190e2 0x14d43d243258952)))))))) (q (q (q (q (q (q (q (w 0x14d43b54a038e56 0x281e29a8746940b 0x264c0bf83af05c9 0x14d433343af836e) (w 0x11c028864a9413 0x1ad402186589417 0xb6c19e4a0d9416 0x28461ab84cc941f)) (q (w 0x1c2a4d4c3531351 0x2bc1d449fd93fa 0x1ac409186549427 0x14d43c44a158e72) (w 0x10fa50cc723142f 0x10042a64a1b8826 0x27c3df4a1d89e2 0x288625c84a8943f))) (q (q (w 0xcea511c0af0205 0x4bc3434a2586a6 0x1cd402886b0944f 0x1e4400585f49453) (w 0x1c9c00586d09457 0x5440a781e0945b 0xa40a74a2f8016 0x28b2518c1e503c2)) (q (w 0x27845184a2d801a 0x28be0068a2e9467 0x28bc51ac1a91465 0x2c2e64a378d7a) (w 0x28e635e800d0d7a 0x1cf4005800d0da9 0x13cc35488009477 0x28fe02d86d4947b)))) (q (q (q (w 0xb9231ac6350a2d 0x11642404a4192ae 0x1cfc16d87369487 0x291e22c847c948b) (w 0x782122c2450521 0x912524c1990326 0xd6c3b24245847e 0x4ec0874a4b86aa)) (q (w 0x148c27a413b8856 0x6d42564a4d876e 0xb34233891e949f 0x294e0da8a4894a3) (w 0xda61b4836f05a9 0x28e252ac1cb1471 0x1aba52bc209040a 0x28da52cc535035e))) (q (q (w 0x7440e7815f02ca 0x296e0d68a20946f 0x29762548033094d 0x110252fc02f06d9) (w 0x12142644a6186a6 0x83c51c4a6383ea 0x167419b4a65841a 0x1aa416a459d874e)) (q (w 0x1b0c3578631043e 0x1b1c35e85330a6a 0x29a624784d694cf 0x3ca535c5370d85) (w 0xdc416a4a6d8062 0x29c629a86ae94df 0x29ce18082f70f8d 0x5e4115800908f5))))) (q (q (q (q (w 0x17fc51c847b82f6 0x116427884f70a0e 0x24401785cc94eb 0x173421783ae94ef) (w 0x141c51c817b070e 0xc9453a8a7709e6 0x253425d832908b2 0x1af41ca82d50612)) (q (w 0x13c453b84f2875f 0x14841d7847c94ef 0xebe16f845914ee 0xca44c9808f0b99) (w 0xc2448b894d0a96 0x141428382d51472 0x264a53bc4590d7a 0x11641948993885e))) (q (q (w 0xc4442c8311129a 0x13cc49080910b9a 0xb7c22c83af14ee 0x1734184899a875f) (w 0xebc0e581b1129a 0x17321d7c2df0d7a 0xc9418882d506fe 0x116435e83af095a)) (q (w 0x125c23e437f85be 0x12ec53a8a39075f 0xb541928309129a 0xdfc27885050a0e) (w 0xdfe16f84590d7a 0x24a41c389930b99 0xb3c184894d0652 0x11f2490c4590d7a)))) (q (q (q (w 0x17fc51c849308f6 0x253425688590396 0xdf43ea447b88b2 0xdfc49082d50d16) (w 0xb7e22c86bd05be 0xcc1bfc08d0b99 0x24861c285cc8d17 0x1a2c27b83870b99)) (q (w 0x1732345c4590066 0x7724c9c3870626 0x264c494499b9042 0x29d622c86bd0596) (w 0xb54354831306fd 0x1af4345832514ea 0x142423d437f88b2 0xb3c354837b09e2))) (q (q (w 0x1af4490892908b2 0xb9223dc37f08b2 0xbc23d468b85be 0x11641bf84ad0d16) (w 0x28340f5807088f7 0x1372345c1df03b2 0xd5436086b90aa6 0x192c505833d06ae)) (q (w 0x14d43634a0b80e2 0x6e453bc6af14eb 0xdfe22c837f095a 0xdfc2e683871251) (w 0x116435e847b0596 0x153c48b8a3886ff 0x253425688590396 0x116416482f71326)))))) (q (q (q (q (q (w 0x295223dc37f0a0e 0x247c192894d092e 0x248423d82d51266 0x141416f84590d7a) (w 0x29c223dc37f0a0e 0x116423d84f70ffa 0x2442e6447b8d8e 0x11ec48fc4f109e6)) (q (w 0x6c4449447b88b2 0x28e4490c45908f6 0x11641bf821d1232 0x8ac2ff88929267) (w 0x11ec00484590a0e 0x29c2499c93306fe 0x297425f83250bfe 0x24cc4908a1d0a9e))) (q (q (w 0xdfc23d86c708b2 0x282c410868a8bff 0x21d43558191032a 0x72c0db80271472) (w 0x1a2e0b686b5034a 0x17fc27b89930959 0xb5c345482188b2 0xcc4a6889905be)) (q (w 0x6c451c849708fa 0x13cc283847b1042 0xb7e22c837f0bfe 0x153c16a8871122d) (w 0x11f40c882df096e 0x6c44a68a39092e 0x1aa428388210066 0xdfc23d85ff09e6)))) (q (q (q (w 0xb5216fc4590d7a 0x21621bfc4b70922 0x141c1bf84a30592 0x28e410e84f30d52) (w 0x6dc0d8894d02fe 0x12040cb86bd0066 0x6c616f87c708b2 0x76223dc507123d)) (q (w 0x1f410b859f1392 0x15a42d78253049e 0x1ac413585150c76 0x6ec14486bb0d4e) (w 0x1f1c24184df0d56 0x13e411881a502da 0x26d412d86ad0d8a 0x91c35e85091252))) (q (q (w 0x59423d891f0486 0x116416f84810362 0x75429a87f48363 0x28e20d8c6c70362) (w 0x12040cb81b114b2 0x6c616f87c708b2 0x11ee2e6822702fd 0x8aa0d8c1b10d8d)) (q (w 0x167e0b2817d146e 0x192c50681f70c6d 0x11ec44c831100e2 0x12040b687c70906) (w 0x12a425784ad05be 0x167c35584590362 0xbfc181850f09e6 0x12040cb84a30596))))) (q (q (q (q (w 0x59436082df0f8e 0xc9425f81d3039e 0x1c622c81b10952 0x125416a85051245) (w 0x6c419282df0f8e 0x1c603886bd08b2 0x12445108a671471 0x1f1c240819700e2)) (q (w 0x1c622c81b105be 0xdfc51c82210d51 0x12040cb86bd1442 0x6c425482df0f8e) (w 0x1f820fbc07108b2 0xb52110c2cb0a0a 0x13c41108929092a 0xb7c3e386bd0122))) (q (q (w 0x1c422c81b1064a 0x59425f407183ee 0x1aa416a84950a1e 0xc940fb807109e6) (w 0xb7c3e381b10952 0x19c2038c6bd08b2 0x19ea0d8c72f0796 0x1e1a0fbc3c50796)) (q (w 0x7de0fb8683078e 0x1de43b683d10cf1 0xac0f041f783ee 0x964044822e8057) (w 0xac0f3422184be 0xb24472881e8057 0xb7e03886c2845f 0xe744b8437f8d7e)))) (q (q (q (w 0x79a1cec5310a56 0x1ae223dc19d032e 0x167e3fd864b026a 0xb522ffc1b506d9) (w 0x25406c46378a16 0x1a2e1a98442812b 0x1aae14c812f1035 0x2564b782810129)) (q (w 0xfca1edc3db1151 0x24923f0c2c9059e 0x10b43d647fb88ce 0x206e06089f68f5b) (w 0x285240fc43310f1 0x10cc49a459f8b3e 0x18f6006863c9043 0xb72271c4e30b45))) (q (q (w 0x118c4ce42dd8866 0x20261e388088b47 0x252421c12f1085 0x1184259409582d2) (w 0x105e21284168967 0x1f5a43cc42f1199 0x59c4f447d78852 0x233609989c69153)) (q (w 0x247e3c481190d49 0x13ca490c7271459 0x1f1a491c6a90a1e 0xd54333492585ca) (w 0xd5434a49298ed6 0xb6c23949338c92 0xf40b681e6926b 0x119c23484d692e3))))))) (q (q (q (q (q (q (w 0x1dac16d879e9327 0x28ec0d5815a933b 0x128a0d5c21d044e 0x217a4e3c47d12ae) (w 0x12143d549e985ae 0x10c42a649f78f3e 0x28560a789fa9417 0x28b632e83570eb9)) (q (w 0x12fa02bc0570279 0x27d209ec4a9064a 0x3430f49f5801a 0x120251bc7950016) (w 0xc4417a4a419482 0x29760da8a3294ab 0x28f2533c1ad03c1 0x340aa4a71844a))) (q (q (w 0x18f253cc4650016 0x340a74a7b8432 0x16ce2c585b294fb 0x173253fc4850a29) (w 0x82c0f24a8190de 0x2a1611282909507 0xedc1dd82f71159 0x85414982908777)) (q (w 0xbfc17e8530915b 0x89410c850c950f 0x4f40e784a88433 0x2a2605f825a8a1b) (w 0x1ae2545c17d04b1 0xcf2546c413084a 0x3bc5184a8f8696 0x2a4e16d86b49523)))) (q (q (q (w 0xba203fc2db00fd 0x1eb435b42e9885e 0x120c23982d705b6 0x10cc2a64a958a62) (w 0x2a6629982de952f 0x2a6e1228a4914f1 0x2a7613c827d14f1 0x2a7e216842f05c9)) (q (w 0x123c4bd8a011161 0x16662cc82b49163 0x19f4005800d0cd9 0x7140c687dc8cfb) (w 0xae415d84410642 0x16dc2fb806900d6 0x1edc1e183bf0ae2 0xd5449e816b0b02))) (q (q (w 0xefc3ee497b808a 0xc840e2818d05e6 0xae415d87cd0882 0x16dc2fb806900d6) (w 0x1a62c087b70ae2 0x1ae13d817704bd 0x248a0c6c00d02a1 0x2c36e41c594f2)) (q (w 0x1c1a179c761001a 0x1b82190c76302e6 0x27c33c4571891e 0x343724a01815e) (w 0x2843904aa18016 0x1c22551c6710d5e 0x2806500866f0142 0x2a82007c00b001d))))) (q (q (q (q (w 0x158c2ed4aa18efe 0x2c00685d4954b 0x34515478b8f16 0x2aa61b284dc954f) (w 0x2aae17c83010f59 0x2ab653080510fa5 0x19742cf81f30571 0x14419f4aaf8e72)) (q (w 0x94a559c2db1563 0x3c43914ab5815e 0x165415a4ab7942e 0x29c428f86288b2b) (w 0x2ae60d78a848a3f 0x237455dc7b91221 0x11d41828904957b 0xae2482c2db1566))) (q (q (w 0x3bc3724abf83ea 0x285e50b8723156e 0x2ade134811d056d 0x2b0625484d30a19) (w 0x29a2197c32f097d 0x21c0a74a698a9e 0x91c12c825b14be 0x14dc3c24a5f8486)) (q (w 0x7cc02187be9587 0x1ae4057876c958b 0x18ba563c431085a 0x119c29445a58b4a) (w 0x66c1084ac988d6 0x13d2037c07300de 0x10bc4e14073844a 0x270e29a87208337)))) (q (q (q (w 0xc1422a81a50959 0x2b3620585ca9597 0xad2567c0e50d2d 0x14523e1c5190f86) (w 0x102c2e747c58f8a 0xf3c4804ad1881e 0x103e2078acc879f 0x275a480c0f11029)) (q (w 0x27e44f949d78926 0x6740cf89f98056 0x203e407817d138e 0x151628a85450991) (w 0x2b3607780f102a9 0x21cc265853f0881 0x2b4e2df88170b7a 0x1dea56ac08702a9))) (q (q (w 0x226445549c39386 0x1dde29b87769133 0x2752433c05310cd 0x1c5684ad7861a) (w 0x2056077881495b3 0x152256dc051020d 0x173c30e856109fe 0x110421f834d079a)) (q (w 0x205c1e785b90c82 0x20544e143cd8b7e 0x268a40ac9c301e2 0xe1c27a49a380aa) (w 0x2b7e247852a95bb 0xeba570c3ef0a59 0x12d21d7c45902f2 0xbc07944b58b12)))))) (q (q (q (q (q (w 0x12dc18484aa8b13 0x12dc18584aa8613 0x113420f836895c7 0x107e37488e508a2) (w 0x79a472c2011421 0x5b43ff4a11807a 0x2b9e055855695cb 0xdc44b786d905a9)) (q (w 0x221236cc8df06d6 0x1edc082488589f2 0x15fc14588be91bf 0x16dc55b48bf820a) (w 0x25bc2984ab78f6e 0x1f1c4b288b095d3 0xcb416a48b188b2 0x422575c4db10e2))) (q (q (w 0x2945734aed849a 0x2bbe0a6847495cf 0x113c228842107c9 0x2bc61c885028843) (w 0x2bce02680490ab9 0x2baa57aca010d6d 0x1fcc0ed4aeb8736 0x2bde01784ac8fe7)) (q (w 0xf4a57cc1ad0955 0x12aa1e9c58d0be6 0x259a2c6c1c7039e 0x12f626d84dd097a) (w 0x12f625e836b14dd 0x26c3e4862d04bd 0x17ce15c88130b6e 0x243a316c21d04b5)))) (q (q (q (w 0x5f44fc4967843a 0x29be01589fa93f3 0x11ca45bc3bd116d 0xdc426e4afb82da) (w 0xfc429844918922 0x25f257ec27f092a 0xf942264aff844e 0x5b404d825e9603)) (q (w 0xe761ce84d69607 0x1dac0f9804703b5 0x9ac15b44d78e8e 0x2c1e3a38719160b) (w 0x51a584c26b0d19 0x14ec4134b0b8862 0xadc2a38516961b 0xd543f44b0f8c66))) (q (q (w 0x2c460da81e48fd3 0x1da2589c0e51615 0x7e40ab4b15885e 0xadc15c826504ce) (w 0x15840fe8068962f 0x103c58b82a50542 0x17dc2db844115a2 0x1d0a58bc9990f6e)) (q (w 0x151c21f4b198a66 0x16dc2fb8517056e 0x151e2bf87b70f82 0x25c64cc89711569) (w 0x34005814f04c1 0x15ac2db4b1b94f6 0x1da258fc2bb163b 0x10fc22083c506aa))))) (q (q (q (q (w 0x2c8e02986cc9643 0x81c0da81e513c2 0x2444485868693c3 0xf144f0826b0a8e) (w 0x16b42b3891093c3 0x1f0445081a28b5b 0x25c455a857f02da 0x1c64363826b0b5a)) (q (w 0x81c00a82b113c2 0x68e1e2816102be 0x9ac450c5471221 0xf1451c89cf13c3) (w 0x9ac07786cc964b 0x3bc08385cc964f 0xf40298b270a8e 0x2c9e10181a903ca))) (q (q (w 0x3e405680a71105 0x16142bc8107020a 0xa9c421843f0c02 0x1c1434686ad0826) (w 0x9ac138870d0d96 0x1a32441c231078a 0x151c48586871222 0xf145938b251106)) (q (w 0x7ac26e87a49107 0x146415d8483098a 0x1edc1a587c10b6e 0x131608288f90afe) (w 0x1b1c1358b25815e 0x68c4418b278e32 0x2c420d1c54b078a 0x1614441c999007a)))) (q (q (q (w 0x210c21f81eb0c02 0x2ca63d584130e2e 0x110429983590b45 0x12cc32088170a92) (w 0xae43d185b90b7e 0x1bc43ab81eb0416 0x70418f87dc86b3 0x17dc15c844101f2)) (q (w 0x15f43db85770b6e 0x99c13283591106 0x1c5c37887930eae 0xf0c3d582a70826) (w 0x1a8c3628b29077e 0x2c4c09c813f0346 0x29843b441c18222 0x25c410587a3085e))) (q (q (w 0x16fc3db85a7102e 0x104c0e088dd0b6e 0x1eac35187170d8a 0x4e409f81110346) (w 0x161448841a39626 0x10fc1acc6010383 0x1c0c1e284b38826 0x1ac43a387450d22)) (q (w 0x10bc56d87068f47 0x104c21f86010b0a 0xf144f083c50d1a 0x1a1c135890a8fbb) (w 0x2c9c1e287dd0d5a 0x2c523eec54b078a 0x1402441c99900a2 0x18bc18e85490a66))))))))) (q (q (q (q (q (q (q (q (w 0x9944e685610b96 0x2374133c1ed04ce 0x16dc2fb82b90882 0x220c2be87b70c82) (w 0xa9c25983c3077e 0x1a8c38b86c50826 0x1d5c3c986f10f56 0x1e8c0d186c90fba)) (q (w 0x2c4c09c813f0222 0x140607886048347 0xf412d828f03c9 0x18be08281070136) (w 0x161431780f11501 0x210c21f81eb0c02 0x18be43785010826 0x18bc441c0f11049))) (q (q (w 0x2572317c86f078a 0x29ec2db825b0f6e 0x5dc0f582030572 0x6cc02981e903ca) (w 0x1a8c362861f054e 0x21bc31787950f56 0x25c629986a08c5f 0x2732280c86f0a01)) (q (w 0x1bb43c787550aba 0x26c053825b044a 0x41c0828049009a 0x2a0607885cc93c3) (w 0x18042c2853313c2 0x210c485843f04de 0x1b2443785010826 0x1ca280c3c50c5e)))) (q (q (q (w 0xd44428462f86ea 0x220a428c2d9079e 0x1e9a280c86f0a02 0x3c40a749e18a66) (w 0x1eac4f0896115b7 0x4e409f81110a02 0x89458c49e190de 0x2c544ae825a962b)) (q (w 0xf1421f86010b0a 0x1d143a386910826 0x4440d189e10d62 0x68e5898139027e) (w 0x1f0415b853d0a2d 0x98c30085f90b82 0x12c1a88ad892bb 0x10fc221842f0d2a))) (q (q (w 0x41c05680a712ba 0x1a6c3448687020a 0x98c48585470d26 0x10040394689878a) (w 0x145c27c84fb0e86 0x104c21f85f90f82 0x98c34486910f46 0x152c5924073878a)) (q (w 0x13ee3a383c504c6 0x55c579887d0dfd 0xa7c0f5818b007a 0xadc15d81070a32) (w 0x17e42e085850f82 0x1bd43cb87590c02 0x193c0834689837a 0x83426e804b0906))))) (q (q (q (q (w 0xd4c2e787a5000e 0xd2c217876b06a2 0x10fc221840d0822 0x131405680a70d12) (w 0x1c6413d82771636 0x1bd435286c709f6 0x1d643cb87470f32 0x98c2a583c500e6)) (q (w 0xc7c00e85c480e7 0x41c07c80ad014e 0x15dc40b8441020a 0x16fc1e183bf0f6e) (w 0xa9c48585b70b72 0x1a8c36288dd0826 0x1e4c37887450f56 0x98c06780730eae))) (q (q (w 0x2c4c09f81390346 0x210455e40738222 0x1ce434c86b90e16 0x3c437240cf8f12) (w 0xa42262c86f0347 0x131c0d784030392 0x131413d82771542 0x2c4c09f8139019e)) (q (w 0x1ce08880730f12 0x131e15e82c10759 0x1b2227dcad30571 0xf40b681d703ce) (w 0xc7430e41d783d6 0x152422081c30986 0x1edc1de89e28387 0x130e4198910863b)))) (q (q (q (w 0x16cc15445c5815e 0x16ce02188128553 0x8b230ec4bb0955 0x1e82116c08d0ffa) (w 0x12ac25784b71352 0x120c4b785330ece 0x193e296852b077a 0x100c116821f0486)) (q (w 0xa3c2a5886d085e 0x1cc08880f1045b 0x1a6e20181c88d13 0x70a372c2910562) (w 0x2242230c54908c2 0x55427b46ff85b6 0x83c24d839c8f47 0x28ac1a987a11067))) (q (q (w 0x104c05781af0c0e 0x14cc35087150ece 0x10bc20080ef0f46 0x152c43686e5005e) (w 0x21b41b6864e8dcb 0xefc133464f8a96 0x16dc25988dd0572 0x1edc36483510c82)) (q (w 0x24440da86070afa 0x1d9c20982a7015e 0x1c543aa86ed0f1e 0x260c32785330d42) (w 0x1b9421784030802 0x1cc28881110d12 0x12ce08680e5028e 0x193e0d481f50d91)))))) (q (q (q (q (q (w 0x1a2614881c90561 0x1bb607880ef1049 0x193c34f44b38966 0x7ac14984bd0522) (w 0xaec15b8a790a0a 0x16dc27b84f511ba 0x24442e287b7042a 0x3bc36688470a96)) (q (w 0x25c2327c0f10802 0x24443db85b711ba 0x193c07880ef0d9a 0x1e94534879e8c9f) (w 0x72c36481f502e6 0x7ac14982910352 0x16dc55a82bb056e 0x15fc3db82150ac6))) (q (q (w 0x1c6437b89110b8a 0x98c14082830c9e 0x51c03981110966 0x1b020d4c10d01ca) (w 0xef44b78011096e 0x12b425584eb0a5a 0x1a9c35e854b051e 0x12d2008c4df0d66)) (q (w 0x152413281ed063e 0xae407c844114c2 0x15e440b864111ba 0x184c308860b0b82) (w 0x28e40b9818508ea 0x13e434481af0fea 0x4427b84f508aa 0x260c54c86bf05b6)))) (q (q (q (w 0x2a3435d86a70512 0x1ad43638687054e 0x61629986c28023 0x10bc20184010022) (w 0xcfc35a40118d8e 0x8d43f2842f074a 0x400e801f0126 0xb1c2b78573006a)) (q (w 0x3e4220831f0b8e 0x19142bb881701ee 0x16dc2dc85bf037a 0x237451c83c3077e) (w 0x98c14082831216 0x2a3435682a70022 0x1acc35d86c70d0e 0x4340a380650352))) (q (q (w 0x39403980c70222 0x160415988b88003 0x762d181c28023 0x10fc1a8834d077e) (w 0x16dc2fb82b90882 0x7e2be87b70c82 0xf0c1df85a308c1 0x131c15c843f063e)) (q (w 0x17ac2db85f701f2 0x15fc3db85770c82 0x2bc48886070afa 0x13e42304035854e) (w 0xef41e183bf0a5a 0x17dc26382b9087e 0x1edc32085eb0b6e 0x1962a5857d0afe))))) (q (q (q (q (w 0x24e27684ef1439 0x29a20d4c4310d59 0x26620dec1d1039a 0x2bc02881030022) (w 0xf0c1a888e28023 0x21bc0a9410385b2 0x104c03241c384fe 0x96c04d85cd020a)) (q (w 0x3c430282a70386 0x9fc4378111021a 0x9fc43788828387 0x6bc30e41c38386) (w 0x70c00042358616 0x28ea000c07301ca 0x27044d689df0396 0xc141de8459129a))) (q (q (w 0x283c19d84430e7e 0x16043db881d0bee 0x1cd41aa80451332 0x19542998743085e) (w 0x44409b813f0d62 0x70e38187470a96 0x258c1d542d99616 0x98c52284eb0bd6)) (q (w 0x17144e084ad0afe 0xe8c1478403020a 0x10bc39a80af0a96 0x1b221d2c6b1042a) (w 0x6d439f8a451122 0x1a2422a84590c1a 0x4144c184f70afe 0x10bc39a84030802)))) (q (q (q (w 0x2bc2998743074a 0x70c16c81390d62 0x1cc08883a30e06 0x1b520e1c0010e8e) (w 0x9fc16cc86f01e2 0x603980010386 0x2bba0e1c1f30b65 0x27240b982db0b1e)) (q (w 0x237436c82650f02 0x7d430685b70f06 0x204c2bf87b703d6 0x1b8c3be80511332) (w 0x1e1405782a70efe 0x1e1407887fc874b 0x1a22230c7890a66 0x118420184011306))) (q (q (w 0x1d741d286c9036a 0x1ae42998785085e 0x2c4c09f81390d32 0x1ce403981110e16) (w 0x68a230c0010f12 0x1cc13f886f0002 0xf1421f400188c2 0x10fc1e2866480e7)) (q (w 0x24cc4d541a39642 0x24a44d544618d46 0x68c23084130f56 0x19641a986628347) (w 0x14cc2fa44619496 0x77c56584748967 0x12d60b982db1566 0xfca276c1d71331))))))) (q (q (q (q (q (q (w 0x14b4295839b0602 0x15be24e82d48a93 0x126c107c20f09b9 0x7922c7c3650ae7) (w 0x26f433745a38406 0x229433945b38f7a 0x28c33545b98f7a 0x1a122e3c3a31402)) (q (w 0x144084460b8a66 0x79a35dc0a10d13 0x79a366c20702ee 0x1bda371c177122a) (w 0x123c45847558a66 0x636005818c8ecf 0x1df6148877102a1 0x17042c284ed0575))) (q (q (w 0x9ec13b8b1a89db 0x211c3c8478584b6 0x1e46423896e8f1f 0x1e860f980471119) (w 0xdd427384f91101 0x17c431d8a130a2e 0x94c12884ed042a 0x2bc13583c50b5a)) (q (w 0x13b635a87070ed2 0x110a2d6c48312f1 0x21cc40b84cd116e 0xd4c15c85bd0b7e) (w 0x53c12c47bd83ea 0x17f453047e58016 0xd4400e45fd86a6 0x10fc1c7823b063e)))) (q (q (q (w 0x3e415c82b70882 0x16dc2fb853301ee 0x15f43db85770c82 0xa9c2098051020e) (w 0x1d6c3bd86b70d2e 0x1d2c3b7876d0e6e 0x434589813f085a 0x1b24000842f0222)) (q (w 0x7d42fe401d8a22 0x14458e88dc81f3 0x1dec35b810d8d2e 0x1e9218fc7370eb6) (w 0x7722fec69f054e 0x15a42c2887715da 0xf4a34fc1f30b82 0x1f4421f42ef85de))) (q (q (w 0x1a423c3bd07a7 0x150c56887a1004a 0x2ac19d83cf0882 0x2b142f08601014a) (w 0x20e4506869f06aa 0x1dec35b865b0ef2 0x1db439b875b0e12 0x10c43a5876f0dbe)) (q (w 0x432012c111085a 0x1d6c3bd86b71072 0x4e421680a58e6e 0x44400e8025027e) (w 0x963648001085e 0x2ae1aa869f137d 0x9c413781bf0551 0x15a443b82b903b6))))) (q (q (q (q (w 0x10342e7410d8b82 0x279412f42a98822 0x2c7415c47a18c02 0xa9c36480511073) (w 0x2206437890090fb 0x7bc1e688dd04c6 0x104c43e81f503da 0x1dbc3a5877b054e)) (q (w 0xf3636487790dbe 0x172c3db85f7079d 0x14414f89cd020e 0x1ada43ec40d0822) (w 0x4fc09c8697079a 0x1db439b875b1626 0x4012842f0222 0x7cc0864001803a))) (q (q (w 0x962998788803b 0x70a000c42d0001 0x1c8c086c29b015e 0x1d6e3c4870b0cba) (w 0x220e2c0828d1171 0x1c7c32c810d0ed5 0x40c58b410d8e0e 0x194c39880af06aa)) (q (w 0x1c04367871d0e4a 0x135c14681c2911b 0x160429a83e10cce 0x40450680af1332) (w 0x135e29a87188387 0x2834086888d0386 0x4364e181010eb6 0x29d20e1c4310d5d)))) (q (q (q (w 0x4340e1875b8862 0x4364842f0222 0x229621886b8911b 0x22c60b9899b141d) (w 0x1edc03285b7127d 0x14420982a70212 0x1abc398868f015e 0x249245bc7010e3e)) (q (w 0x12d442a879f0922 0x18341f0881d0f4a 0x16040f581f50f52 0x204c29a85370afe) (w 0x152c05780511332 0x21945028a751173 0x4245bc8b709ae 0x22da008c28d0516))) (q (q (w 0x4e409f86c90222 0x1a6414c88b88517 0x1d7438586b90e46 0x4fc36481110516) (w 0x270c217888d0272 0x9ac40c428b8002 0x2040a54819878a 0x17ac28b8a130297)) (q (w 0x15fc0f681ef0f82 0x9ac4cc87bf1446 0x1c7c3978051078a 0x16dc5834901815e) (w 0x266429a87b70f56 0x240443284ed00a2 0x21fe46f887e89db 0x210439188bf917e)))))) (q (q (q (q (q (w 0xaa2276c0af09da 0x9bc0f688df8ac2 0xadc15c843f04e2 0x41c3db85b70bee) (w 0x1a34028829910a2 0x1c1c3808717107a 0x1c3436587050e16 0x1b1a276c9c309da)) (q (w 0x1ab41e2826b1216 0x13b434386c50d72 0x223409f8139085e 0x270c36481110516) (w 0x281c38d428b8002 0xa2e000828b09db 0x3e63de854301f1 0x243c275863105a9))) (q (q (w 0x1cac24d848f0932 0x14b4241850501f2 0x152c43686c90a62 0x1f3207cc5330e5a) (w 0x3461de80d10f42 0x44406880f90e61 0x11c1aa81f304fe 0x194c145842f0e3e)) (q (w 0x10c435780010d92 0x211c07c40d18002 0x14413f81110826 0x159c08340f98d92) (w 0x1a3c07c87308acf 0x1c7c09c86af027e 0xa2c00080d1085e 0x1dac4bd866681a3)))) (q (q (q (w 0xa543ac87970dea 0x9fc08885f30536 0x282207cc101141a 0x3e607c86cb83e6) (w 0x17cc3d0c0511409 0x259c37b483d90ca 0x137425c88478936 0x11b4507834b09b6)) (q (w 0x2bf4492488d8a96 0x2074446879f10aa 0x1e943d481070b02 0x281402885350a6e) (w 0x4fc41e81eb03ea 0x9fc088854b01f2 0x44e1842f0d92 0x3443ad80d10516))) (q (q (w 0x2542068c0011432 0x1c2f382a905da 0x4241318b0281f3 0x15a42c2887703ba) (w 0xd543e686010b82 0x210c347813f0ca6 0xf4a176c0510222 0x194c09f868f0826)) (q (w 0xf1408882ed03e6 0x7430042ed80a2 0x51c1aa80f50f9a 0x1b3c08081110ca6) (w 0x10fa00ec0510e4a 0x97c154809b0fa6 0x98c138816d0ac2 0xaec0ee829f0546))))) (q (q (q (q (w 0x191454740f58572 0x122c2fb84dd05b6 0x146421f86150906 0xa7c159887d0b0e) (w 0x159c31c88510a96 0x7d40f583c500a2 0xf4a138c1ef03da 0xadc13785610552)) (q (w 0x7b40f7872b04e2 0x16fc2cd80f503ea 0x7409f868f0ace 0xf14028885105da) (w 0x1b3c38e87250e3e 0x764e181110e5e 0x283407ac883020d 0x283408888390202))) (q (q (w 0x10bc00e86cb0202 0x4364828b01a2 0x1a5402880f484e3 0x14dc07c42998532) (w 0x4143e6840d014e 0x1d7c34a83c5128a 0x1243b487490db6 0x205c41c804d00a2)) (q (w 0x16dc2df87b70bd2 0x1eaa024c2990572 0x237c21f404d8a6a 0x1edc15b85f704de) (w 0x21442b381070b7e 0x1e5c37a876b0d4a 0x144a07cc3c50eb2 0x3e214cc46308be)))) (q (q (q (w 0x21943d0804d0a6a 0x4fc02481ed03de 0x1b24088801d04e2 0x34414580011386) (w 0x760008a19085e 0x29d2024c4310d69 0x740e18b0b026e 0x4e453a40d18002)) (q (w 0x400e81c301a2 0x97a000c00109da 0x77415d816d04c6 0x62168000803b) (w 0x17ca068c70d04e9 0x10c0f980f9824a 0x9c601c896e826f 0x15ba13ac5431619))) (q (q (w 0x141403a806d0656 0x152c298852d033a 0x3c407786dc8517 0xbbc3e6429f885e) (w 0x49441c42a3867a 0x150c29e86348553 0x103c1e942ed8566 0xbbe0288125139a)) (q (w 0xcae13784ff104d 0x2734299840f003d 0x9943c986f10f56 0x16dc26382b704d6) (w 0x204c2bf87b70bd6 0x49405789990206 0x12cc412401f80a2 0x3e602880f888c7)))))))) (q (q (q (q (q (q (q (w 0x61c06880ab0c91 0x5240df82a70a86 0x76c15c81dd0472 0x3460288125163e) (w 0x2bc20982a700c9 0x19609286510c92 0x144403281f301a1 0x1edc2db858107c2)) (q (w 0x1a411c82b880cb 0x1bd43cb81f310ee 0x49433389290eb2 0x1edc2db80510666) (w 0x144083806500d3 0x340074065824a 0x31c03286c8801f 0x1924153806880cb))) (q (q (w 0x1edc2db82b710ee 0x98c0288125020e 0xa8a032c6c900ca 0x17843008411081a) (w 0x1a5c1aa869f0156 0x1d2c3b7865b0e12 0x14409280c700ca 0x1444072829f0d92)) (q (w 0x1c54209803480cb 0x8c44c185330d42 0x1444092822d0dca 0x39420080f10dda) (w 0x72c534403580ca 0x8540b982910f3e 0x1c6437b8a23156a 0xa4c0f5864f0bfa)))) (q (q (q (w 0x16dc15b82bb0fe2 0x41c2bf87b70ac6 0x98c1408283024a 0xa7c3648051006a) (w 0x99a01ac06501ca 0x10fc220838f06a2 0x16dc2fb80f70572 0x15f43db85770c82)) (q (w 0xa9c0288125020e 0x1a5c3bd831f0826 0x1d2c3b786df0e12 0x4940808511006a) (w 0x394364829f0666 0x196121863c806b 0x7c35182a70f55 0x1b2409281010fba))) (q (q (w 0x7c3ee8716803f 0x40414f86c9024a 0xd4052803501ca 0xa7c19981250202) (w 0x4da00fc0e50d92 0x23642314035854e 0x21bc20080f102aa 0x29600f827f00d3)) (q (w 0x2ae35188dd0f55 0x2ac1e285471049 0x3bc078806904c6 0x49408387b70b6e) (w 0x7c05286c900a2 0x2202034c29f01ca 0x1a434b83cd04fe 0x49414f80e5003e))))) (q (q (q (q (w 0x1a6502871e803f 0x1752052c01f085e 0x3453c800b0ae2 0x5c31b852c8157) (w 0x5e2a5809512de 0x2562a5820d1285 0x1ba063c29b1171 0x18e199810100c6)) (q (w 0x3ec4b7883701a5 0x21d425540398072 0x100c086800100c6 0x7c0dd81250d92) (w 0x18e052833301c6 0x25bc16a84990a61 0x12dc198406f8a96 0xabc07f809700de))) (q (q (w 0x126c298406f82ba 0x5c4b780ab012f 0x1bc1a5836b141e 0x20742a5803900c6) (w 0x144083858102b6 0x38c06f83f90806 0x494199810d0202 0x1b2400f89c3014a)) (q (w 0xa6c49040178002 0xa0414182b70dee 0x16dc0ad801704c6 0x37c02881070f6e) (w 0x7c052812501c6 0x31c3cc40178d92 0xccc092870f0e4e 0x1b24092810d002e)))) (q (q (q (w 0x7c4e180a50666 0xe604687f6802f 0x194a031c63d0fc9 0x37c50a406f9412) (w 0x5c13f80a581c6 0x10bc45b810c802f 0x270c09286c90202 0x1a3a055c017003e)) (q (w 0xd63988653006a 0xd443281371411 0x141411040358d92 0xfa4298852d0302) (w 0x9fc4368165097a 0x14cc39640c78a96 0x2484487821d01a3 0x31c1ce849b091e))) (q (q (w 0x1ef407c872b03d6 0x494398868f054e 0x9fc364854b10da 0xe7436c884681a7) (w 0x14d43d280c70f52 0x20f43de81eb0a6e 0xd403480d310ca 0x21b409286c9085e)) (q (w 0x5c055854b04fe 0x24043804017803e 0x445834035824a 0x14d42db87ab0ed6) (w 0x4943d089990f6e 0x1b24217803509ae 0x265400e40119386 0x18042e085690b0a)))))) (q (q (q (q (q (w 0x4941548543087e 0x494176401d80a2 0xcac1774035878a 0x21441e2801d006a) (w 0x1c94398812500a2 0x144a00ec6cf0e3a 0x13742e584830722 0x10fc3e6834b069a)) (q (w 0x27343f586010c76 0x21441e2854b04de 0xd60f5812500a2 0x205c28c85ad0f99) (w 0xadc2dd85bf0f82 0x743974035806a 0x49407a401d8e3e 0x1b24026801c8157))) (q (q (w 0x1440558838818f 0x2ae09286c9140a 0x17dc28b8af1087d 0x41c2bf87b70f82) (w 0x1e5c2c5862b0a6e 0xa6c15983c50dea 0x7bc0f68125052a 0xd43d240d380a2)) (q (w 0x152c37a87970eb2 0x7d40f583c5024a 0x2ac50280d30a6a 0x44217801d018e) (w 0x1b2400f89c3002e 0x152c4c64011885a 0xa9c1d28aae802f 0x16dc06787890a66)))) (q (q (q (w 0x40438589990f6e 0x4434c86c900a2 0x1a641538788803b 0x98c58e82b6803f) (w 0x4400e801f098a 0x1d7407286c900a2 0x76008876d085e 0x1a6200fc5a904a9)) (q (w 0x4400e811701ca 0x4621680111432 0x13ea00ec42f0091 0x1a1a01ac12f054e) (w 0xd4c01a804981ca 0x2ae21886c7003a 0x28e2063c2830739 0x115414082831442))) (q (q (w 0x76423a8a95034a 0xae42db87c90f6a 0x4bc42182a7077a 0x2ac36080e50d0e) (w 0x1b0c35f817305b6 0x1ab436385331532 0x152c21886b70d5e 0x210c02440ab803a)) (q (w 0x12636386c5078a 0x2ac21886b70d5e 0x1922055c0110d92 0x1df2067c12f026a) (w 0x10c413f886f10c6 0x12602486b681a7 0x1732069c43101a6 0x8940dc87850166))))) (q (q (q (q (w 0x34a07aca851572 0x4405581c30022 0x25bc4c540ab885a 0x28e425b82d50502) (w 0x163c00b84db0932 0x1af42a583651552 0x2540638a3881a7 0x11cc22a848313be)) (q (w 0x1afc0b982db08ea 0x1ad435e854b00e2 0x100c255409581a6 0x25a063ca590972) (w 0x14b204bc54b0506 0x28e407cc2810a0e 0x24b207dc54b012e 0x1b0a07fc54b096e))) (q (q (w 0x25bc29980c701f6 0x4436380ff0d7a 0x19142f4807e818f 0x10f429d851680ff) (w 0xe2403f85f70c66 0x13741a5837105aa 0xb6c0b987d90906 0x14cc54c801d0d7e)) (q (w 0x436362826b078a 0x1a9c2a586c7018e 0x1ab435b86bd0d66 0x1b040f9864b01fe) (w 0x7ac00886c903ea 0x5cc49a40ab8156 0x9ac1e28518818f 0x6e628282d4826f)))) (q (q (q (w 0x2aa0ddc12f1215 0x3d40c240ab8862 0x10c435786bd0d8e 0x2ae21680ab0022) (w 0x5403682710515 0x28e401e8a0d0506 0x1afc15682ab1162 0x14cc54c86870d86)) (q (w 0x10bc00e8353006a 0xdfa00ac6c70d7a 0xf143e18533090a 0x584481403584d6) (w 0x1b1400a81cd0422 0xa4c36486c1006a 0xd5445840158d8e 0xae201ac64b141a))) (q (q (w 0x3ec2e082ad144e 0x3fc04a896f0c26 0x2a6436186bf006a 0xa4c217801d0a66) (w 0x1b635b86c70d7a 0x299442182ab0d0d 0x1afc07d8035077a 0x742998a990d86)) (q (w 0x1b2403681cd085e 0x1adc35680150d8e 0x1572000c0010022 0x1f427180b10042) (w 0x1ffc12985950b32 0x1b0c03886bf02e6 0x1f0428b888709fa 0xad42db85bb0b4e))))))) (q (q (q (q (q (q (w 0x4362826b078a 0x1acc35382930d92 0x4435b86ad0d8e 0xc141a588ec8003) (w 0xb6c0e480170c22 0x1b0c35f80fb012a 0x25bc35a85331532 0x1ab436386bd01a6)) (q (w 0x7cc32580ff0d6e 0x4436481f50d82 0x3fc086800103d6 0x7d40f986c10c96) (w 0x1ab4363800103d6 0x1abc35386b30d7a 0x44364854b0d6e 0x2c2435140018156))) (q (q (w 0x1c1c1358768802b 0x273c1358a368043 0x10b42188000806b 0x218c54c890e8003) (w 0x962036c6c702be 0x14ac1f481910432 0x21b424d8097073a 0x258a03ec54b04fe)) (q (w 0x1a1c158884314be 0x1b4363854b01ca 0x44055800104fe 0x29ec0c08258812b) (w 0x7d4360807d073a 0x1b24036809503d6 0x413f886d0022 0x1402036c4310a96)))) (q (q (q (w 0x1a1c097890b04c6 0x39436283c50d8e 0x1adc02481f30c96 0x44364806d0862) (w 0x10b400881c30002 0x152c43688328003 0x4453a80008093 0x4445240018862)) (q (w 0x65406b40018002 0x1cd451484b48023 0x15a440e87df0d62 0x2412036c5f10bda) (w 0x16ac0d2881d0fbe 0x2bc0b98255003e 0xd342ef8a0e803f 0x179437f82c70c22))) (q (q (w 0x20427b837908aa 0xefc1ba801f042a 0x29141d583ad0786 0x1cd4514806d015e) (w 0x1d0c216842f0e6e 0x1ccc39d87470a66 0x1bec21886b10e72 0x7e00087030e7e)) (q (w 0x1b619f82d702fd 0x1f62a5896d131d 0x1c6a040c5330e8d 0x14d416a8a3b046a) (w 0x28743a385050a0e 0x125c24a80810e86 0x1cf42a5842d00fa 0x1d0a03ec001003e))))) (q (q (q (q (w 0x1f422c80958102 0x12b203ec001003e 0xdd418284f7051e 0x17ac40e83a900da) (w 0x1cdc22c857f0b02 0x2bc1e2810b085a 0x1d0c38d842d0e6e 0x1d143a385330a6a)) (q (w 0x1ce439a8a2900fa 0x10c435887030df6 0x7e217801f0002 0x43a180010101) (w 0x14d416c871a80db 0x1a6c55c407d8e8e 0x9dc51d8a070e36 0x7c036807d04f6))) (q (q (w 0x46434840018002 0x1b637788fa803f 0x63203ec5350e35 0x29fc3974081838e) (w 0x1922055c7290e56 0x1b1a058c1190246 0x18f40e240d3923e 0x18e006806281eb)) (q (w 0x2c6058812d0c95 0x3ee38f80510d5d 0x1bda086c1190209 0x1ea2096c9210a6a) (w 0x1cc20bfc5370a6a 0x15ea068c17f01a2 0x1a620c0c1a5095e 0x2cc0a741c3822a)))) (q (q (q (w 0x3520e2c25b04b2 0x4cc3a040d5818a 0x47c33941c78d02 0x4cc3354211824a) (w 0x4643344219824a 0x4a43434221823e 0x22ba110c2210cd6 0xb6c3cd422d86a6)) (q (w 0x3e32f800e8463 0x8d64e081cb1299 0x1e92121c4130d45 0xf1c3bd4255802e) (w 0x90c3d542678d0a 0x9c61e3867e8487 0x1a4207ac0f5154d 0x1aea145c41301ca))) (q (q (w 0x1cdc39a83c711aa 0x844339842d085e 0x10e40ea80010d62 0x10c427687470516) (w 0xa3e1cc88008517 0xee214fc3990a1d 0x2c53e42a385c6 0x86e059821a8553)) (q (w 0x76a155c1510959 0xf1c3ba42ad900e 0xf1c39042af8d02 0xf1c34b42b38ce2) (w 0x74c19742c78cd2 0xb662128ac683a7 0x171a171c54f15bd 0x10bc44b42ed8496)))))) (q (q (q (q (q (w 0xc7e2a88ae085df 0x1082195c99310d5 0x4fc20f432f8aa2 0xdfe0b384bc86d7) (w 0x8ba02bc42b00ad 0x3c4068422f859a 0xe3e4c98aea8713 0x1d9a106c20d06fd)) (q (w 0xd54507437f8a9e 0x72e0e5818c8733 0x1afa1cec4851365 0xb6c38f43a59526) (w 0x14dc32943b98e52 0xf3640e8a0e8787 0xd9e22683e706cd 0x1d2a1f0c357141d))) (q (q (w 0x53c52043f9898e 0x2122208c00b001a 0x88c0a9441f82ee 0x1c841e287228843) (w 0x19740e186b888e7 0x17c52a40b18162 0x1e241e2877a8387 0x12ce0d681e48917)) (q (w 0x168451b83c51541 0x12f63668920896b 0x1c8a262ca6b0d5d 0xe7432544d79586) (w 0x1cba1cec6c50d72 0x11ca271c7a70a6e 0x135c27183c50eee 0x11ce239872e89af)))) (q (q (q (w 0x2a2227dc08702a1 0x14c45544fd844e 0x14060a8813c89ff 0x143e10882190d61) (w 0x150e38d81330ce1 0x151e11288bb1181 0x158621c85550a99 0xa3c14f890d04b9)) (q (w 0x5545388a1484bb 0x29522b3c0f1053f 0x3bc301405580aa 0x14dc3a1456f81e2) (w 0xf141db89c28ae3 0x4a43394577877a 0x36c0878691016e 0x1ac22bdc0290222))) (q (q (w 0x206c2d8401f803e 0x2dc334457d81d2 0x6dc44940db81b6 0x163e29b871e8b17) (w 0x7c09781250d0d 0x1b5409285cc803f 0x187a2cac0e301be 0xcc4c8459981e2)) (q (w 0x6dc56088988067 0x5740a989228b37 0x5dc0f045a982aa 0x12e445445ad8412) (w 0x171e52287348b63 0xee64ce85350771 0x17563a384130d21 0x116c44a80ef08c5))))) (q (q (w 0xa417a446381a2 0x3ac2be45e58062 0x2344be457d8746 0xdd420484068be7) (w 0x17ac2fb83a7087e 0x17f6083857f0f6e 0xac40b082450045 0xbc07087710392)) (q (w 0x8e112829f0062 0xc4014802f1371 0x29dc3d080fa81c3 0xee453b85fd053f) (w 0xac64e18a55078a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,123160269013145),(3,15089733908562725388294),(5,1026919682631073931),(6,1026919682631073939),(7,810742502202146832),(8,65288783422209257534333078),(10,9150404801458388541468),(11,1085490119702847633),(12,62871485144761566481203340),(14,14965915678),(15,86871888371745),(16,9150512902143969075257),(17,74962366969657562588627090),(18,15033327712),(21,96768768655499),(25,999913480378474635),(26,74960116241692341310070841),(28,101167351931027),(36,9187564038825448906897),(38,16643981371),(42,8486502190685306888331),(43,1013406134097330321),(49,8412544060560386654376),(50,1103507265045233832),(52,13825949774),(53,824254950418882710),(54,111229514242656454906224719),(55,12483428368),(56,133606166216734),(57,12987052816778924843040),(62,12483272768),(63,68623707732133345900019043124610875426),(64,1026919682966642856),(65,534854176828936409132123234440),(73,140753797537971),(74,1982528),(75,9187564038827596390553),(82,12349530269),(85,931005871798895159290219675704),(88,1008893188419747873),(99,108202698242195238399959087),(103,702640713217089569),(104,1982650),(105,1008893188419584033),(106,4381530368342877983098899113590920),(109,6752224486340904058904),(112,141303418839179),(122,9150611980242568675442),(124,9445854495651665453209),(125,7600896314764337471503),(127,1085490119501545617),(129,3579060206902842753046),(134,1288082821822521366),(150,102266662387880),(152,12987016787981636935697),(155,113643491624268673533354039),(157,1013397337601654926),(158,131956563345578),(165,4316911943906366947368),(166,23757471843),(167,11208376458),(168,11476811914),(169,12013682826),(170,15234908298),(171,14905419600110310195234),(172,11342594186),(173,11611029642),(174,12147900554),(181,436897547668414481),(191,1982523),(192,71635164107590728847581198),(193,126456052383911),(194,133051511185438),(196,7302553858654636807934968194465862),(198,1026919682631098536),(199,931039717331005828323848421448),(205,13960339598),(209,871584748658485019619367772192),(211,1342104577746755594),(212,122607760752670),(213,73448995856160252103032896),(216,9150422813659485626426),(220,9187582064222027743432),(221,4612122915974116999197),(222,1121528813870096557),(224,1950106471098482719),(225,8486502190685307134091),(226,828762948696744074),(227,1080947480969617441),(228,13557538989),(229,1067478468093370536),(233,16108069005),(235,3288653839),(248,13577348635934796931113),(251,1117015867252736089),(262,9445854494551885324433),(263,9445818460806795567249),(264,83569393541151),(267,11289920815357093109778),(268,711652310518341665),(269,828762948898070675),(272,711654513232846881),(277,837769598330101906),(278,10588940058399395668000),(279,8892344075503443116185),(280,8855473044873370263623),(282,133606166577325),(289,1116978477548707933),(290,102816753819818),(298,8228184700714440687728),(299,837771247530205330),(302,614092314678434632033436549270),(307,963853891463290969),(312,8486186877131357364311),(314,37783396393906147640672288),(325,122602056581167),(327,136355885211833),(332,206716307021912),(334,702630265642000443),(335,927843788423290895),(337,8523395679932774998166),(340,1026919682631073959),(341,124258371125386),(342,1771099123350495289358),(343,8855401009271242760281),(344,2564887904133793849180052739146061114174201888),(345,7896044216647773003834),(355,7895909108658951888924),(364,122601989398551),(366,1094493471136932041),(367,127004197142558),(368,8523395679932774949014),(369,1121530463808970936),(371,69521425955105635693084872),(372,1035945575999725768),(374,711652309847171095),(375,13893157006),(377,927840490828922958),(378,8486502190685307355278),(381,9445854494553160679600),(387,2040033),(388,132505044361386),(395,1504253408134668358),(398,1292652396577259552),(399,1121530462734844057),(400,8486430115490425069607),(402,15168282794),(405,77380403125894095123644584),(407,75264044999740253589995677),(417,8523395675534191575241),(423,13245271208861257801798),(428,1589818500908843039),(430,1085492868750647503),(431,8191286726563405881489),(432,1026944424931369167),(433,8486502190685374505165),(435,633898146307475211744397492377),(436,1026944424327389329),(437,77379665184065851223122065),(438,134702725243050),(444,1522279351851835410),(447,616567590700032066022272319662),(449,8486502191234995634323),(452,1982603),(455,9445818454760085913776),(458,133606166700245),(460,100949106403997718168084494),(462,41210611520316187947307356373102362654),(466,8486430102296889712670),(471,1121529913381609641),(474,9445818460807668302029),(476,1035941176475836487),(477,68916963067816319242567830),(480,122408203798455938494070850),(481,102264246001680),(484,27112915043),(486,15680196381248863199246),(487,12987052816778052313120),(489,3579082729846030458894),(490,1026944424662982860),(491,1121521666105204940),(492,1026940026482163865),(493,1026944424931434711),(496,100949475365900790123339790),(498,1121521666642092236),(508,188030850195478),(519,122408351372412926619615298),(520,571997215260455925765106925736),(523,15101214925),(525,125359158263965),(527,842273747444818089),(528,102816619585674),(555,120960373612683),(557,16242229475),(558,436896997308620825),(560,1080977169931051089),(561,1982694),(569,9150593984536695742522),(573,128104850071694),(580,68916963067816319242608790),(581,1008923972597653593),(582,2914918868503589281806),(584,9445818460256570048657),(591,1080992019110232232),(592,1117020816129196200),(593,1117024664621220008),(600,13577366650333038239821),(601,96768768712846),(602,74961665921321318558793817),(606,460569009612024922585177374778),(607,131957301805228),(609,26296202859679909463449622),(610,133053390503966),(611,188022327369750),(616,132507057766609),(619,9150675054829426393177),(625,136355683713144),(626,93696068076206599713513494),(630,1523776),(637,11476852874),(638,1094492919300546707),(639,96768768483467),(640,1080988166926778506),(641,13724936101522781667380),(646,131956563386538),(647,86871619936289),(654,141303687618740),(655,9482720952853525373111),(673,837753100084658209),(674,7627097172625338603273428251639856),(675,8966153550553756844182),(676,633900564749405747211666915480),(683,14351864145614343323654),(684,571996609764109550677930729494),(685,2312442300355490579888528234397714),(686,14942159955973048975366),(687,14315123789751604543522),(688,136355549790305),(689,3449143),(690,34156139261156903793066016),(691,1117026310801514642),(692,3547439),(693,227051298873358),(694,3350793),(695,16107659376),(696,16240869435),(697,9445854494551616856209),(698,3547417),(699,67103131458874879391834201),(700,3547421),(701,67102135213091660212207649),(702,14429905055),(705,77380440028378443594170535),(706,3547423),(707,14499591230488700059682),(708,837763549539565714),(709,15168037003),(710,13557440685),(711,113262180851790),(712,16309330098),(713,3186987),(714,86871955480609),(716,136351992397944),(717,141302412206219),(718,26599578134329822517215302),(719,123155906691105),(720,963869287847886934),(721,788225053955334286),(722,3055923),(723,3383607),(724,136355750494346),(726,1085468127255675049),(727,3547447),(728,9445849990953465929901),(729,1116992773347090489),(730,9799024707),(732,136349642858551),(736,3547457),(737,3252579),(738,3209985700644520198175),(739,1035945575864393792),(740,13098692538595090726982),(741,14942313105852063088706),(742,86871217618974),(743,15052993570294320398402),(744,6774572421017909044438524787998786),(746,85768417288256),(747,15054047413157149401158),(748,34156139369260888311283782),(750,12507342888122402275394),(751,3514703),(753,29319698112943135964528654),(754,1035949974448889995),(756,3383639),(757,3449175),(759,3514711),(761,16309305491),(762,133050705985650),(767,134702725243055),(770,85771705991196),(771,3579082725447983947798),(772,2941281),(773,10201489432),(774,3449191),(775,1616840650576674838),(781,1094507216106086601),(782,112713499254954),(786,711635265403674654),(787,1544791853705740358),(788,1099011914909311159),(790,1094475876803190934),(791,1099011912292032595),(792,16175087821),(794,36574286124867380446691360),(798,1026919683100868776),(799,11806208973589243494429),(801,9445818454759481909424),(802,3383631),(822,83572682735640),(830,810742502202212376),(836,10551893420373096783894),(837,12987016787981637378080),(852,133605831123122),(853,29319845686888028321480733),(861,86441406191725022686732313),(868,1425454),(870,824254950418817166),(872,102264380407866),(874,9799024704),(878,113259496685646),(880,8560329705972183711912),(881,824254950418858126),(883,954875284611547274),(884,9445746397714998075537),(885,633900564749437275705580118194),(889,131956563747018),(891,98967590600828),(892,1121529911972389045),(938,98967590600819),(965,1035926881885814886),(967,15369650290),(968,9187573042727913881753),(977,1094490170118520970),(982,133605160050886),(983,12322934001327489499206),(984,125359158403281),(985,999912930287362190),(986,3383655),(987,3383583),(988,2629919),(989,26599578080260235488075790),(991,19647110820264355939139598),(992,3449209),(994,36574286196933771651383344),(995,133606233923782),(996,3383599),(997,36574286124865180886564896),(998,12986944725439260139551),(999,13872496542763753201752),(1000,194065950040078),(1002,14765670607),(1003,123709354033359),(1005,36574286196931022469922886),(1007,3481959),(1008,1008925627905581208),(1009,1094496770007425226),(1011,1094475876802961555),(1012,15200554014284338954257),(1013,238046415151118),(1014,102816082608270),(1015,11142297321521979711530),(1016,11806425149669892284448),(1017,1292559484488859662),(1018,770202401591640094),(1020,108205613165563492789141574),(1021,1080992019110232231),(1022,133603213598858),(1023,11437526296992653131814),(1024,136355885252793),(1025,70424098443158198967468102),(1026,132502896615563),(1028,3579060207452397232153),(1029,10551974489564368805902),(1030,837771247731761298),(1031,9150666051479267631279),(1032,9187564043226314105007),(1033,19647258394216945615552526),(1034,1753174),(1035,3514721),(1036,299610809352780439751368302624),(1038,3481935),(1039,1040449725315760270),(1040,1040450275608510671),(1041,1292586425543950368),(1042,9799024764),(1044,16926990841650492131713038),(1045,2810167),(1046,1292563883072208918),(1047,2810143),(1048,1292581477405999126),(1050,1292563332980850710),(1052,2398346971950310744078),(1053,1040432131183337622),(1055,2892119),(1056,1117015865104793657),(1057,4612122915974116933661),(1058,999917878961684627),(1060,102816149790886),(1061,129755929600175),(1062,133606502359210),(1063,29319698112943136233275424),(1065,133606166642866),(1066,1121524408642306150),(1067,2744607),(1068,1094506666350182602),(1069,1544778657955364878),(1070,131956563632332),(1071,1044962120432017583),(1072,1040432130981970062),(1074,85766269542459),(1075,842269899086766219),(1076,14508844000472858901004302),(1078,140754200338616),(1079,842274297670213779),(1080,1153054010322264240),(1081,3481969),(1082,131957301846188),(1084,13960339654),(1085,103366643761203),(1087,2398346976348357255190),(1090,1693488165703065656),(1092,1612380482732572742),(1093,68177841561655),(1095,13872496542762075086873),(1096,13208332681418425950255),(1098,1851531),(1101,927784408285929501),(1102,927803650880184337),(1103,1035927981598785678),(1104,20771641845888319565664811697817518111),(1105,2292179711696996176202508521848911),(1107,8486502191235264528534),(1108,77380403125894095123636397),(1110,102815746203699),(1111,1292586425275514912),(1112,255041945181199821217651351566),(1113,125359426871496),(1114,13872496542762007986201),(1118,1035928531287326867),(1119,19647221536770239666315286),(1121,1153058410180575337),(1122,119311374598343),(1123,12987016787981636993041),(1124,1094496769738989718),(1125,2271889873848535090615370251567138),(1126,4464548965583463874585),(1127,12986944727638752886809),(1128,29319661219450040407744537),(1129,3247018815222586794006),(1131,1288077324331507737),(1132,1094498968359362743),(1133,134156727935186),(1134,11806479192865420607517),(1136,1544788004408262688),(1137,29319698144468883111936022),(1138,13577312602188029632529),(1139,62480206806862360130151595710674632729),(1140,3579064711049474465806),(1141,5821685454393598548673618205999129),(1143,122059751022731),(1144,8191070525190499868814),(1145,2066283061724913590294),(1146,1589818499365330969),(1147,26599578134303431016497166),(1148,3579064711049474465814),(1150,3247018808625517027350),(1151,3247018808627060539423),(1155,999887088877944855),(1156,194065950040086),(1160,1288077325875019807),(1161,13208413754460270772294),(1163,9445854489055267061929),(1164,1121523315976364201),(1165,1121529913046130869),(1166,119989577382464785461379138),(1169,1117026313418735794),(1170,8966162581944348033224),(1171,29319845722928921377816598),(1172,927820696397815889),(1173,36574286156395326617550880),(1175,11437373169657520209951),(1176,100949475365906288218857546),(1179,16712081630),(1180,1121528814205984976),(1181,1288077324264382489),(1182,1288072926284996625),(1184,122060555313227),(1187,1589819052812550214),(1188,1153054011597332656),(1189,9150679562278284198098),(1190,133606502359242),(1191,8296332496021207130562548075782162),(1192,103375628089503363965288518),(1193,12323911273100780077126),(1194,6774522901905032740218755923238930),(1195,127008761258150),(1196,2097367),(1197,12618036865563303231567),(1199,1974497),(1200,1094477526137757862),(1202,132506319446221),(1204,102266259734699),(1205,1017926229285093550),(1206,8560329705974532849870),(1207,1121521666105114777),(1209,195614173317910347790000766993),(1210,9445854495651665469621),(1211,9445854489604351516841),(1212,1153054011328692305),(1215,130307027779789),(1216,34155733468823773904101398),(1217,1121529911972421813),(1218,69521425959608685430431946),(1219,14564368591),(1220,15168299178),(1225,140753663467696),(1227,123616834470152191827386402),(1228,10551929453568162258958),(1230,1035941172315086919),(1231,134156727894231),(1232,1026942225639629000),(1233,999913480378261643),(1234,8966117537701804040339),(1235,1121529913046376658),(1237,12987052816778589241376),(1238,9445854489054595588249),(1239,2097359),(1240,1067478470241165512),(1241,34155991763778151360233489),(1242,116009685147786),(1243,247605539200120032794440384522),(1245,129755929501835),(1248,133606166577322),(1249,14362820694),(1250,102266796220470),(1251,9150666051479267508390),(1253,1026944424931295389),(1254,122105197422654854925770786),(1256,1085463729074946190),(1257,8191286724913870004363),(1258,122060556288147),(1259,1085494518957334697),(1260,128108541165735),(1261,73450766964290802591318220),(1262,8966135536155179958326),(1265,1855536378965327904),(1267,1657454962584191024),(1268,1044962119425318983),(1269,12013723786),(1270,8966135548799832473746),(1271,133605831139506),(1272,8966135551548611543186),(1273,1040432681274695830),(1274,68915413334124902462111882),(1275,1117019159747502185),(1276,1040432681274704047),(1277,101167352037514),(1278,8486511180284925698087),(1279,1121528813870399654),(1280,963870386016215063),(1281,16107651184),(1283,524347),(1285,2097311),(1286,927828394320977935),(1287,12322888959833724805134),(1288,96768768655375),(1289,12617969311018801094687),(1290,101167351873674),(1291,1835104),(1292,15033909344),(1293,12987070831177165439005),(1294,140753864909026),(1295,160949132097932079029763121166),(1297,26296202859679909463449614),(1298,12322934001327489499150),(1302,8265069165717538734161),(1303,8412526042313250930856),(1304,96768768688274),(1305,846779546095444138),(1306,846779546095444141),(1307,1116991675178483832),(1308,810742502202261534),(1309,98967590600768),(1310,1117026313418776754),(1311,788217355763310656),(1312,1040455773099507878),(1313,133606166544550),(1315,133606233923750),(1316,101716571013289),(1318,616567589998983723730190352534),(1319,124258371461295),(1320,1040457423172321486),(1321,102816753770665),(1322,8486502190685306863755),(1323,8892141388779454971934),(1325,132506319184045),(1326,103366643810479),(1327,134702725259445),(1328,12987016787981905813536),(1329,111225640025577860217970735),(1331,96768768712870),(1334,914332989542072466),(1335,828762948562706598),(1337,133606166700233),(1339,12483543070),(1340,124806650757288),(1341,8412557571359201657000),(1343,13872496542763753201720),(1344,102814941593630),(1345,1085463728873414798),(1346,1094478076094898346),(1347,1153058407831904440),(1349,1040432681274720431),(1352,102816149790890),(1355,17181630671),(1357,8375664084311025746090),(1358,1121521114201645228),(1359,14966915271),(1360,1008905284121591904),(1361,7896044219949998620695),(1362,2744631),(1365,133606300901577),(1366,279803768724178316658479456278),(1368,12322780866295170981919),(1370,11437373169657520111647),(1371,10588723865274101784601),(1372,1094478076094898349),(1373,1445703312832987167),(1375,11806425149670160719904),(1380,140754200338648),(1382,1859771),(1383,117660294234140),(1386,15234949258),(1387,122060556329107),(1389,12550725778),(1390,134156727500947),(1393,16174915754),(1394,11437733493362508881970),(1395,117570471175457090184601610),(1396,77380439978845446105137305),(1402,7896026205551489368087),(1403,15168258187),(1404,129755929501869),(1405,1612380482799722566),(1407,133605830877331),(1408,633900564159114441002747265184),(1410,11806461178467179749408),(1415,8357145076113027251948350610014240),(1416,102816149790862),(1422,176473763995662),(1425,6715403053039147409462)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2549005,get4 s2549005 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2549005 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe6c17384d10335 0xe0420384230596 0x38c25584b70562 0xc4014802f01d6) (w 0x10e401186c90b52 0x1772011c4630ac2 0xb041c583790636 0xe9c21f844305e2)) (q (w 0x17ac2fb82990a26 0x41c2bf87b70f82 0x9741dc8a77053e 0x229c4e184f90d92) (w 0x3a427a857704ba 0x234043808f01de 0x118c26f802300ee 0x1f2c1a584d88047))) (q (q (w 0x29e425082050972 0x91c40081770596 0x9842bb84f904c6 0x3bc2f984f504b6) (w 0x16a40468087011e 0x118c011854d01c2 0x4cc06d40238ac2 0xa42bd810f025e)) (q (w 0xd944d140318222 0x374097860481b7 0xc607480310daa 0x7a070c5710e35) (w 0x8e01180310b2a 0xad2018c5350e5d 0x170431086330a8a 0xa1a087c6130f6a)))) (q (q (q (w 0x54c50a8261016e 0x2de0ae8159029e 0x2bd205fc0bf0705 0x56c280424785da) (w 0x9862e0863e84bb 0x21b212ec15504b9 0xa1e0b48163050a 0x12aa0d9c1b3113d)) (q (w 0x11a425341d383a6 0x16e4381429988ca 0x48408b86488563 0xbb6022866685cf) (w 0x80404f826912e5 0x50c38d86710ca6 0x1ac2178c1110282 0x44e34886730226))) (q (q (w 0x28e218dc11d0cd1 0x137426d849b0972 0xd54411893c86f3 0x163419386428707) (w 0x22412b43238646 0x95e08b831a8113 0xc6e1b7814508a1 0x1ae2228c32709a9)) (q (w 0x7c39c8699022e 0x79e10581e688c7 0x1242250c82d0209 0xd4c36044918416) (w 0x9bc2af44d18d6a 0x144e0fa82b48a03 0x1a1a0e3c353038d 0x44c12b866b024e))))) (q (q (q (q (w 0x49e42b880a8227 0x78212bc09f0d11 0xa4c5194561833a 0x1a222b8c2b703d6) (w 0x8043df4577905a 0x27c2bb457b808a 0x1a1c095864a8aef 0x2e605c88f08b2b)) (q (w 0x13522b8c5710575 0xb9c2ca45b98936 0x16560f286c885cf 0x91e50082470d59) (w 0x1eea2eec627074d 0x163426d45fd80a2 0x20bc1d644db8972 0x187e4ec81e08c07))) (q (q (w 0x21a2313c0450211 0x27e4364462b82da 0x18e61018a668c6f 0x2fa320c8571449) (w 0x1fcc08440bf885a 0x30a324c0430c87 0x8b4344464f8012 0xbee2a782fa845b)) (q (w 0xa8a32dc939039e 0xd4c2f142a38866 0x140c2d282168bc7 0x140e1538abe842f) (w 0x21e22d2c3fb0de5 0x17d2340c2fd05ee 0x46c33945f581e2 0x88c043825a8237)))) (q (q (q (w 0x1a1e41f83aa8447 0x1202317c4f90c5d 0xa2c39c448182fa 0x1a5e13b825a8517) (w 0x25a34cc6030215 0x2c4fa469b92de 0x1a7c0d689d08d3f 0xa0c140818c8d43)) (q (w 0xac62d982b08d6b 0x22f235bc0870da9 0x81451a40bd817a 0x1b660bb8a6e8d97) (w 0x8439a46df84fa 0xf2c05083a88043 0x168e0d685a28dcb 0x1bb62c2811d11ad))) (q (q (w 0xd9a377c8c50a61 0x1372378c22f1396 0x29cc49244938926 0x1c2600083f28dff) (w 0x21320dec1bd0d95 0x100427b470d839e 0x73c52e4715843e 0x60c0f041cf83a2)) (q (w 0x1cee201858c8e43 0x11023a1c42b0001 0xfb418d435b86b6 0x8ce119855a8637) (w 0x23921f6c1b50ae1 0x205c1ad45718906 0x62e0c588ca8eb7 0x1bc23b3c21515c9)))))) (q (q (q (q (q (w 0x161408241418282 0x1136459844c8de3 0x1dbe2db863311cd 0xe9c1c684e112a1) (w 0xf1c22145e78bce 0x1dd629b87008ee3 0x2552130c2610c01 0x1fc1d382c506ee)) (q (w 0x110c2fb86450bd2 0x7f428042c585b6 0x7e615c82b703f2 0xd141a382f71341) (w 0xbde536840683fb 0xd1e397826b0e35 0x7621bbc2110e71 0xa3441c450183ea))) (q (q (w 0x562156c051055a 0x1dde18688ef13aa 0xab23bec04b15cd 0xc3457b478583ea) (w 0x1e86092871a8f27 0x1e9e02887d114c1 0xfb23d4c269143d 0x47441447bd8f72)) (q (w 0x10a400047c384d2 0x6fc11c89b68fa7 0x21a440987bf030e 0x180c4cc41878c86) (w 0x1ec41c74239815e 0x18f6102863c871f 0x190e16d811f0bf9 0x19ec35c811d06ed)))) (q (q (q (w 0x26742fe43778a1e 0x1b1c133877b0d0a 0x2c02287c3330f12 0x15444e586e90286) (w 0xabe15787828287 0x1d1a210c0f10841 0x2ac22fec7a503ea 0x1e0a374c68910ae)) (q (w 0x12a2230c461145a 0xfd427847bf836a 0x1a5e10e86968fb3 0x1e7a3eec1070d8d) (w 0xcf23f2c7290a6a 0x28c1d547f386ae 0x542400c3c70fef 0x154c2a64807811a))) (q (q (w 0x206e07286949027 0x3bc0aa48278376 0x96c566851e9053 0x26d44b0482d844a) (w 0x20b456a88d90a3e 0x56a28fc54d01e2 0xf143e7482d81e2 0x20be1a986068f9f)) (q (w 0x13722fac0ef0be9 0x1443f548338416 0x10862108258906f 0x72a41ec49b09b9) (w 0x45432a41cb88d2 0x45617386910d62 0x1f8a06dc42f01b5 0x9dc10d42e7885a))))) (q (q (q (q (w 0x2e621a80b88437 0x83221ac54f0b71 0x10bc477420d8a9e 0x1a460b1869a8b73) (w 0x1ea20a0c5530281 0x73c3df469b823a 0xe3e4c9838e839f 0xde21c1c1230705)) (q (w 0x117c0c543798a9e 0x117e09287a68317 0x15ea011c5110045 0x7cc41c457b8242) (w 0x15442a647a78086 0xea40a585168f53 0x1f8e02886c88297 0x85a324c1f30c91))) (q (q (w 0x94411b839300f6 0x28c136888f0196 0x17c42d785750796 0x18d203dc5e90c66) (w 0x190408440cb878a 0x1440f5862a842f 0xe4e31286ac846f 0x2842312c1d71569)) (q (w 0x26c41a2462b83d6 0x12cc36446418f66 0x1b1a259c03d00a2 0x286c30242ed85da) (w 0xee42384839904a 0xf1c42748478f6a 0x150e2a18722909f 0x1cba0f2c50d03c9)))) (q (q (q (w 0x1c82286c67104e6 0xe4c3624851835a 0xd1e1a387008727 0x215e35f8a7f0d89) (w 0x218e19d8a251459 0x192a434c20309fd 0x1d6a435c6c10402 0xae42b285bf0a7e)) (q (w 0x6644b0453f8402 0x1cc220fc177083e 0x1596432868f054e 0x2b7231ec2090c79) (w 0x152c22942298452 0x129c0e584ac88a7 0x9dc10d8a148397 0x8c611887648437))) (q (q (w 0x1c623adc12f0e35 0x83c0964865938a 0xb2c2a7820d06e2 0xed4211420f8932) (w 0x22cc20d87b10736 0x5a4283852906e3 0x26842c643b58a9e 0xe3c0cc812d02ce)) (q (w 0x3441da854f0a56 0xe3c2358370871f 0xcb422843718a9e 0x22cc20d85050846) (w 0x3441b88ac90a52 0xc8c09643718a9e 0x344282850705aa 0xdc424d84670a9e))))))) (q (q (q (q (q (q (w 0x1f941dc85dc8647 0x10fc0e3843c86e3 0xe3e1c083ba838f 0xaca1dac5a509e1) (w 0x118409f86850a6a 0x44422088cf087e 0x14d4338413f9386 0x3f406c44518d0a)) (q (w 0xf1c0e3873481b3 0x36422888cf0266 0x115442385f7027e 0x154450b8423076a) (w 0xb2449b84090a5a 0xc0c18084830596 0xbe417f88790fca 0x12540688aab1386))) (q (q (w 0x3f606e8a7681b3 0x153209fc0eb13f5 0x110206cc0d90a36 0x14d439241c78fa2) (w 0x11c43f243b58f2e 0x281a28dc45508b2 0x4ce22885430266 0x150e3a083530e69)) (q (w 0xee44e183df0f59 0x169606882d70f8e 0xf414f889f0d91 0x1f4609280fc8bbb) (w 0x75c15c85410995 0xc14379845508ea 0x19143da88730f5e 0x18042fb85fb0b82)))) (q (q (q (w 0x1c6c1a987d114c2 0x75e20487310e56 0x21de1f285510a61 0x37c43ec0e304b9) (w 0xb3406c88770846 0x36649b82c90596 0x12fc09f85890955 0x2340b0815f0456)) (q (w 0x14bc27a849f0ff6 0x116416a837d073e 0xc3437984650836 0xe0427d83b6827f) (w 0xc9c1b184ab0066 0x1bcc22c813f065a 0x8841e94033861a 0x23bc12e80e914ee))) (q (q (w 0x7f44c2803d07c6 0x106c01983bd0f62 0xc34379846508b2 0x36449b840901a2) (w 0x251c21e40339432 0x1d1c2fe86aa827f 0x155c11d855e83fb 0x12c02780f700f2)) (q (w 0xed453b87dd020a 0x14d435286f50eb2 0x3de074825c80f3 0x15e427f82b700f2) (w 0x180433385c10b0a 0x7ac10081ff03f6 0x159435586c914c2 0x1a943a381fd025e))))) (q (q (q (q (w 0x102429a87990836 0x24dc501835301b2 0x1e601980691432 0x1b2432984ff01ed) (w 0xae4281853f03d6 0xd4c3988a030e36 0x298430085c10d1e 0x237438d41fd9406)) (q (w 0x8ee2b2871a8443 0x1df408341fd83fa 0x996132855f0c0e 0xacc55183b911c5) (w 0x97427e87e71386 0x13fc132886513f2 0x7fc0fd86c90ca6 0x117c15b853f03d6))) (q (q (w 0x29dc38d85650572 0x18042e0858503fa 0xd4c1da80d114c2 0x1b3c0348a191406) (w 0x1a3c3ad87310e3a 0xcc03c87270836 0x36449b84091432 0x1dac1a582e88067)) (q (w 0x16fc40b8a610882 0x1d1c0978565056e 0x236c27a80890776 0x344211837d073e) (w 0x1a9449b8a030812 0xcc1318a190836 0x293203cc7991166 0xbc12e8087011a)))) (q (q (q (w 0x253417484ab0702 0x170431f874683f7 0x98c29a8a610c02 0x7f4097874683fb) (w 0xcb419381fb00d2 0x286401980790616 0x34420d88b30d4a 0x1e6449b8a030812)) (q (w 0x1f443a340798a6a 0x9fc22841fb9432 0x2b9c2ae8865013a 0x41c303804b009e) (w 0x7fc0ab855f01fa 0xadc15d8295052e 0x14d437a8759076a 0x16142e0835304c6))) (q (q (w 0x7ec3a38a610c02 0x108c50c85351406 0xb2c16489370812 0xc1c034807901b2) (w 0xee43d689c2809f 0x15444d7409d85ae 0x1643334157809e 0x1fc415d86c90402)) (q (w 0x98c29a8b1d0e8e 0x108c0fd80fd007a 0x13c18687b302ae 0x1e416482cb01b2) (w 0x13e49b8a030a6a 0x1e630085c10441 0x366398806914c2 0x280c06c805d01ed)))))) (q (q (q (q (q (w 0xd2c03c844081ef 0x13c39884090336 0x36401982631432 0x102406e868f01ee) (w 0x286402789371406 0x1a3a06cc03304c6 0x13c06c875b01ba 0x26c41740d99432)) (q (w 0xe0416e83bb00d2 0x280c20480d107be 0x36453b87a1126e 0x1c9c20d841d1432) (w 0x23d446740f7809e 0x1e8422880f71386 0x102406c8a1914ee 0xd2c0cd40fd809e))) (q (q (w 0x55e53084410e3e 0x3dc4e180af1212 0x286453b87a1007a 0x102449b8a0301b2) (w 0x3f413f8865009e 0x26c1c740f78066 0x7ee4cc81091386 0x1b2438f80590ca5)) (q (w 0x1fc4530835b02ae 0x7ec3db85b70bee 0x3f413f886501ee 0x1024068841d0e36) (w 0x98c39389371406 0xcc06c8a770f42 0x88207bc04f1432 0x1e8413187310b6e)))) (q (q (q (w 0x286401980d914ee 0x3f602780f70d1e 0x36453b87a1020d 0x3f43db804f1432) (w 0xf403c815681fb 0x1e8407b868f01fa 0xcc13180d914ee 0x24dc50184091432)) (q (w 0xce3d4804f0e62 0x126410785070a51 0x4940e3404f81a2 0x1f9404e871b03ae) (w 0x13c395885906a6 0xe0c32983f70a96 0x286416482cb0846 0x1a42188a77084a))) (q (q (w 0x10240688033085e 0x36634388ce80f3 0x114455183b9023e 0x1e41de83f114e6) (w 0x34421689c30812 0x28642188a77085e 0x219203cc033084a 0x5b404d80af04be)) (q (w 0xee435a84750756 0x25340d684550fca 0x17a43da84ab094e 0x10fc16a85f7065a) (w 0xef41cd83f30e12 0x34421689c30812 0x1a3c08c83f7085e 0x286439380790836))))) (q (q (q (q (w 0xcc2188a77084a 0x3f627581ca81ef 0x1be412d806b0a5a 0x2a8c432800104fe) (w 0x270c2a5809b015e 0x29dc21280d1085a 0x182453041578862 0x120c39586f30a36)) (q (w 0x34429685310646 0x1a41fb854b0812 0x106c3478119085e 0x109450c872700f2) (w 0x3dc019843114ee 0x6b42c68720838f 0xa0c13f8281025a 0x3620ebc4250002))) (q (q (w 0x3664e184510566 0xa040eb84590395 0x10240e380d90506 0x1a3c08c80d1085a) (w 0x286439380790836 0x55c2188a77084a 0xcc1fa83f701ee 0x116424786f281b3)) (q (w 0x1e406c83b9124a 0x10b44e1842f07ee 0x1e9203cc0d10066 0x8fc4948353041e) (w 0x11442a483f31012 0x1a403c85350a96 0x109450c843114ee 0xfd446d83b909ea)))) (q (q (q (w 0x10bc068842d1386 0x278a06cc39b0066 0x107424180d3108e 0x3640eb896f0a56) (w 0x270c2a58409077a 0x1e429a8799085a 0x28641fb8431085e 0x1f943ec8455084a)) (q (w 0xcc1fa80d111b6 0x211c08f89e281b3 0x75c241845104ce 0x1f9406c852d0a52) (w 0x10243ec88db08aa 0x34421689c30a96 0xfd421780790a6a 0x28642188a7707ee))) (q (q (w 0x1f1a06cc033084a 0xb5c1dc841b092a 0x17a408683ab0d4a 0x10fc30085f70b0a) (w 0x114413380a1023e 0x34421689c30812 0x10bc03c85350f32 0x109450c843114ee)) (q (w 0x245c0e540f78066 0x1264191415788b2 0x24742e941c781b2 0x17dc2ef8953087a) (w 0x146c4238611069e 0x280c379835308aa 0x75c2988483038e 0x10240ab87e50772)))))))) (q (q (q (q (q (q (q (w 0xed421689c30a96 0xfdc03c85350eb2 0x109450c842f00d2 0x34406c85070066) (w 0xb1430341c781ee 0x34c50187e506a6 0x148420e8323124a 0x71c4b783f1077a)) (q (w 0x29dc50c80d901ee 0x10bc218842500d2 0x14d43ac86f50f32 0xcc21689c300f2) (w 0xce06884df0812 0x1ac18280fd0a55 0x1ebc13f86f904b6 0x26c057864510ca))) (q (q (w 0x4fc49385f706ea 0x1144000854b087a 0x10bc03483531012 0x2864068842d1386) (w 0x1e6212843114ee 0x219412d806b01f9 0x10b44e1809b015e 0x1094000843114ee)) (q (w 0x1d1a069c0d10a0e 0x11c424385d10816 0xafc2e985c3029a 0x20743ef87af12a6) (w 0x238c1d581250bda 0x25bc18a830b01a6 0xed426f846b0a46 0xd4c4048451077a)))) (q (q (q (w 0x10b44e1842f00d2 0x10c453b8a1901a2 0xffc3c840d3884a 0x34c29581d70616) (w 0xd4c404845100f2 0x1a41dc8a771432 0x10bc21884251386 0xef4068854b085a)) (q (w 0x59c09640798fca 0x281a069c16902c6 0x36650c87a1024a 0xe9c16b82ef0771) (w 0x110c01e85f70bd2 0xdc07940f791d2 0x3dc1a583310076 0x8d450c810101b2))) (q (q (w 0xdd44ea84bb01a2 0xde1858033080e 0xdc53b80eb02b5 0x270c1de803313aa) (w 0x25bc18583ef07c6 0x6b430e403781a6 0xfc41f180370e12 0x25bc18583ef07d2)) (q (w 0x7c47f403781a6 0xa0c06f803910ca 0xebc1dc843114ee 0xee217812d01a2) (w 0x280c03c83531005 0x11542558ae3095e 0xec0ac858b036e 0x1a41d787e50772))))) (q (q (q (q (w 0xef4068842f0e12 0xf8c4e183e907e2 0x25bc18583ef1432 0xee01b812d01a6) (w 0x280c00f835301ed 0x3ac0348ae314ee 0x270c07181c3036e 0xc2c019840706ea)) (q (w 0x7e09680d1075e 0x153c06cc2091079 0x286400f815881e7 0xcc18589d5025a) (w 0x3de25b8434803f 0xa7c4ad835310b5 0x66c3f280690772 0x3ac01780291382))) (q (q (w 0x34407b8a0302b2 0x101c1ba89d51386 0x3de36480330616 0x12aa07ec8c306e1) (w 0x3dc19481c792d2 0xdc096803b003e 0xfbc50c83e3077a 0x7e069896f0616)) (q (w 0x129c01989d502a9 0xca40e384ab036e 0x146a01bc30b02ca 0x120c057803b8c1e) (w 0x14ac1dc8a7710ca 0x152c21784310436 0x129c25581b7006e 0xc2c194894d038e)))) (q (q (q (w 0xa04068850702ca 0x11641dc803a806f 0x3444328a1d015e 0x115422c83708077) (w 0xec37c891b06ea 0x10c42958a770906 0x344283854b085e 0x127c28d86308077)) (q (w 0x1f4435240f78906 0x1744206840b0e8e 0x170c0a68371090e 0x4fc4a982bf0ba6) (w 0x280c1a989310d16 0x17dc07b852b0a9e 0x17b42f4881d0fbe 0x137c3f283b912b6))) (q (q (w 0x141c0b08315076a 0xec203837501a2 0x3de03480330616 0x249427985250125) (w 0x28641f880f708b2 0x101c068850707de 0x270c00f82810076 0x25bc18583bd07c6)) (q (w 0x572049c03301a6 0xec4ea80930b72 0xc2c00f8281006e 0xcc1f1896f1386) (w 0xfca00fc3bd01a6 0x10bc34089870f52 0xee2838a1c806f 0xb24167830707e5)))))) (q (q (q (q (q (w 0x1862049c01f0746 0xd5400981890ada 0x1a2c22180cd0206 0x5d429582630266) (w 0x146c23a848302e2 0x17a42ba87df0bee 0x28c40085f10bda 0x11441de83b50a22)) (q (w 0xee43f280690a0e 0x7c1d1803713b6 0x34c04983e51432 0x4e068803b08aa) (w 0x1be454e837501f9 0xec22a801310ca 0x24c4ed8507077a 0x34400f8165006e))) (q (q (w 0x2192009c3a301a6 0x238c04d80a30c5a 0x149c501813306a6 0xee450c80130a9e) (w 0x1a404989db07ca 0xef406980d1006e 0x4e1d1801f08a2 0x24e498894112b5)) (q (w 0x17a404986ff0fc9 0x1a434585f70c8a 0xe8c1de803301a2 0x153c50185250a96) (w 0x7c2a88a190266 0x1a044c383f28127 0xe8c00f85510126 0x1094066c54d0127)))) (q (q (q (w 0x11745058a7681ef 0xee450c809308a2 0xdc07b83f3072a 0x3de068801f0746) (w 0x190c53b84310199 0xfac50c8a730fca 0xe8c01b806901ee 0xef400f845101a2)) (q (w 0x24c03c854c803f 0x3dc068830114e6 0x1374102812c806f 0x1b2401b8a0301b2) (w 0x3dc18082fd003e 0xf5a009c0130126 0x4c4e182e70616 0x4e069803301a2))) (q (q (w 0xedc4f580870f45 0x10b417383810626 0xde1898154803f 0xc142288133109d) (w 0x1e650c830d00d2 0xd4c037804f1405 0x270c50c807906aa 0x3440198013003e)) (q (w 0x1692027c30d00d2 0x7c4e183b9092a 0x1e606880330026 0x34401b815309ed) (w 0xda403740378626 0x286402285510892 0x1144089845d091a 0xc1400f89c301a6))))) (q (q (q (q (w 0x3a453b80df00d2 0x27404684f50a0a 0xcc01b85f308b2 0x24e0688013061a) (w 0xdc049827f0fcd 0x118c10b409381a2 0x15442ee8a031432 0xc3403483050a9e)) (q (w 0x270c53b8865015e 0x3440198013003e 0x116425280930a9a 0xdc06f80e90be6) (w 0x2bea01bc40501a2 0x47c22840938906 0x29dc36480010dd2 0x3362128a190862))) (q (q (w 0xc3403c8425009d 0x85a07bc0370a96 0x1bc2cf8a03008a 0x286453b8203040a) (w 0xcfc5528ab481fb 0x3f40f084b302da 0x3dc141812d035a 0x7c4e180af019a)) (q (w 0x109403483050066 0xc3403c843114ee 0x14c413185290a0e 0xdc2a5801301a2) (w 0x219413f804e819b 0x152c0098531019a 0xc3403c8037084a 0x12a40d6812c809f)))) (q (q (q (w 0x114428d80010076 0x176c40484af0c1a 0x280c3d783530bb2 0x13c2418499093a) (w 0x4c00f89c300f2 0x1a418280d10066 0x10c453b854b061a 0x13e01b84251432)) (q (w 0x17bc05083c70755 0x11c413f861108a2 0x1f9404e8483101a 0x13d42968529010a) (w 0x14141d0845508b2 0x286402782d5134e 0x10c421283ff14ee 0xc2c18680370a96))) (q (q (w 0x4c00f89c301a6 0x29da01bc0d10066 0x7c4e1843108ba 0x13e06880330026) (w 0xdf416a803712d5 0x1a2a03cc0d301a2 0x1e41af80690266 0x18c4501813100de)) (q (w 0x17a43ef85f70a36 0xdf41d382d50bda 0x34c027840706ea 0x270c50c83c7006e) (w 0x3440198013003e 0x1722027c48308a2 0x17b40a68319103a 0xe9c1b888a30b3a))))))) (q (q (q (q (q (q (w 0x29dc218840706ea 0x21e403483531012 0xbe417f87e51406 0x120c02784950932) (w 0x28641e3803709be 0xcc009801f1386 0x1a92027c45101a2 0x21634780798a6a)) (q (w 0x17dc04281291071 0x29dc2f480dd01d6 0x27541ba845d074e 0x270c1e38037080e) (w 0x3440198013003e 0x280c107806e819b 0x141c404835306aa 0x10c4294806914ee))) (q (q (w 0x270c066854b085e 0x3440198013003e 0x14a425b81b8819b 0xd4c501854f09aa) (w 0x4c06980d10696 0xe9c09488e081ef 0x101c06e8375010a 0xf1c4048a770862)) (q (w 0x27540a889c081fb 0x1a421782e90b72 0x33407e834b01ee 0x7c4e18a19009e) (w 0xdc06880330026 0x55a027c30708a2 0x3361dc84590076 0x11644e0889502a1)))) (q (q (q (w 0x21e41ae825c81ef 0xdf407b809d0bca 0x34c04ec40713aa 0x7c02782d7006e) (w 0x3f606880330026 0x3362a5842f0199 0x7c4e1804f01fa 0xdc06880330026)) (q (w 0x7c06689c2809f 0xdc06880330026 0x7c06982d7013a 0xdc06880330026) (w 0x7c2f2825c813b 0xdc01989d50026 0x57409640cd81a2 0xd7426d877701fb))) (q (q (w 0x34c2f280cd0a9e 0xdf44ea8013003e 0x3440198037080e 0xdc4ea80d101ee) (w 0x3dc06840cd8066 0x3de019803713aa 0x29dc14f80af0d31 0x174415f87ae8207)) (q (w 0x18441a783bf0bbe 0xd4c28d837105d6 0x2864241849f1406 0x14b418f852f0a9e) (w 0x4c00f89c3076a 0x1a41ba809d009e 0x13a422a80f7019a 0x3440198037080e))))) (q (q (q (q (w 0x5640ad80fc8253 0x3f6019803713aa 0x13c14081290959 0x4c601b80fd005e) (w 0x4ce01b8af701f9 0x40c364858d03c5 0x4a413f88650306 0x34c098800b0266)) (q (w 0x344009801f1386 0x101c1ba809d009e 0xbc07580f7019a 0xdc01980fd0052) (w 0x68412c80d4819b 0x13a4277852f032e 0x58404c84ad0506 0x38c075802f019a))) (q (q (w 0x101c4ea837d01fa 0x3440198013003e 0x1b2019c04f006e 0x191430686210a36) (w 0xd4c01e833d0bb6 0x14c4501848308f6 0x4c0688283012e 0x42a5809d006e)) (q (w 0x28642178069009e 0x72a036c033084a 0xe439040998076 0x4b40d6858d1462) (w 0x11640eb852d0a0e 0x1094000806d0132 0xdc02780330a96 0x256a009c0d10026)))) (q (q (q (w 0x1b62019c68b107e 0x81c51c40378412 0x1fd454840398406 0x13e144803903aa) (w 0x1b6197836f0285 0x28c404784f50309 0x1b1c14481d50fea 0x297402782410492)) (q (w 0xc6c459844e809f 0x87c0c2409d884a 0x75436387f50522 0x2a02066c0390512) (w 0x14cc36184f5011e 0x33412082490d8e 0xde201cc04f0072 0x45c39e404f94ae))) (q (q (w 0x1a52066c6bd0d3a 0x1442ca40d59136 0xf2c3b740f7807a 0x40e0bc8a4081fb) (w 0x5600a81170725 0x138c2d18697146d 0x24ec49e86830cca 0x10b421787790ed2)) (q (w 0xf4082809b0dc6 0x270a094c6a3020e 0x4a438b8911085a 0x449d86828253) (w 0x1da421984290ef2 0x41c09486c900a2 0x13941d441298d46 0x17ca098c5e90b4e)))))) (q (q (q (q (q (w 0x4bc339413388b2 0x2097c6690cf6 0xf342c0413f8e42 0x50e3138355008a) (w 0x5364c3868105a9 0xa436a80ef09d9 0x129c0c084ac82b7 0x19540a0811a82bb)) (q (w 0x197c0a0411b8e7a 0x46c08e81210c8e 0xe5453982d48237 0x5d61e288e882c3) (w 0x1e9a0c0c3c5074d 0xc3414c4183851a 0x62641484ac830b 0x3c40c480ef02a1))) (q (q (w 0x6e60688189861a 0xe1c27a828f04b5 0x89c0c481c78026 0x26220ebc1510372) (w 0x89c0e341e382aa 0x3440c481d703c6 0x270452a41c78312 0x10bc173802f0052)) (q (w 0xff424441d7861e 0x1164014834514aa 0xc3c21781d70f26 0xc3c14c81b9038e) (w 0xc444dd41b9838e 0x78e0a881e2838f 0x61a0fdc1b9010e 0x48432481490306)))) (q (q (q (w 0x1740ad81f314ee 0x2954364806f007a 0x6c21781c300aa 0x6e1da879308b2) (w 0xd8402ac6071431 0x29dc08988ef0696 0x6c06080bb01c6 0x26c0c481d70812)) (q (w 0xc3414c842f0372 0x6e0c480d103f6 0x181202ec05f0365 0x159a0a4c6d5022e) (w 0x44c13180150fce 0x113200ac4630aa2 0x1a3a0c1c4250636 0x1e6302807901de))) (q (q (w 0x1e603c80f10109 0x271a0c3c1eb1091 0x128a0c4c47d033e 0x26620d0c3030342) (w 0x16142d782bb0c4a 0x17c450941b38b82 0x17a42e08b0e8373 0x73c09e41c38be2)) (q (w 0xaa453c89fe83af 0x7f6138878083f7 0x20ebc1b503ad 0x22cc1b341ff884a) (w 0xeaa100c425045e 0x94a107c2db078a 0x5fc396422184da 0xa04574417f8bea))))) (q (q (q (q (w 0xdb4295422f8a96 0x8d62a581b5048a 0x96a120c3cb0fed 0xa24009424584fe) (w 0x7360e68a9a8493 0xa4212cc4cf0c3d 0x5f40f08a8b039a 0x2561128094839b)) (q (w 0x73404388950da9 0x2560da80951076 0x217c2a683b30c9d 0x28ec26784d304ee) (w 0x20ec255858d0426 0x2a2c524817d03c2 0x1b54430802d00a6 0x20ec0438861147e))) (q (q (w 0xb40db86b6805b 0x67c0d5402d9076 0x6ae0be89f903c2 0x674040870d1475) (w 0x1cf4523821d0356 0x254070802d02fa 0x87431e402d8df6 0x13d2040ca8b13f2)) (q (w 0x5fa04ac39f072e 0x37410c40e19486 0x5fa06ec12f0cf6 0x58400f412f93de) (w 0x73606e86728357 0x84e32880450e0d 0x86633280450ed1 0x97e16d835511c5)))) (q (q (q (w 0x5fa032c46b00c9 0x1141f0426589ee 0xa06077859884e3 0x3342a883ef0305) (w 0x44423181150226 0x44c0c18462851b 0x60e08880cd022a 0x33408883690139)) (q (w 0x118c0c183e7022a 0x3bc0a4409d8226 0x45c503871b01e2 0x14e4531414980f2) (w 0x16f43e0887310ae 0x1b240fa82b50b76 0x1afc53b8039002a 0x1b14360811500e2))) (q (q (w 0x1b1c35882a7051a 0x5604e80790292 0x44c06681110401 0x5623180150aa6) (w 0x1a5c35085430589 0x26c05086e30ce6 0x1cf439986d309be 0x23f439a842d0e6e)) (q (w 0x1cdc00d85c702b6 0x54358842d0e72 0xa2c016873f0d92 0x20c2d181468073) (w 0x1274181815b1476 0x14b4298850505aa 0x1d14339897504fe 0xe41de83c5078e))))))))) (q (q (q (q (q (q (q (q (w 0x1cf42a5828b0d92 0x109421687390e6e 0x73c0fd81d680e3 0x1cfc0098459135a) (w 0x1c0c057873d0286 0x152c07c842d0e6e 0xa0c23d85308107 0x20c32a85a31476)) (q (w 0x3e4217815b0e6a 0x19cc00080838a96 0xef41e283c70e8a 0x1c400a84250e72) (w 0x276358842d0e6e 0x23f416b87c70b8d 0x336216873708f6 0x1cf4350854311f1))) (q (q (w 0x142416a4113885e 0x150c1ba849111b6 0x23e446986550b8e 0x334089816b11fa) (w 0x1cd40ad873d0a96 0x3362168737085e 0x1edc2fb85d5087d 0x1cd406686c90d12)) (q (w 0x1c0c057809d085e 0x54212873900e2 0x1c621687370d62 0x190c25b894d0e7d) (w 0x411686730e82 0x1ce439b86b10d92 0x3fa04ec735085a 0x23e432a85430416)))) (q (q (q (w 0xc2c39a809d02d6 0xe438180af085e 0x10b439c80710e6e 0x127a01cc0150d62) (w 0x9fc298847b0d42 0x56c185808302ae 0x152c07c82c90e7a 0xf1c3a286730002)) (q (w 0x1ce401c83bd078a 0x10b439b86b1002a 0x1a7a01cc42500e2 0x22d2038c2070406) (w 0x17c431d86e50c5e 0x1ca2041c17f0dda 0x236a04ec72b1226 0x299a066c94b0a12))) (q (q (w 0x9ec01b4113840a 0xd544118626828f 0x60e426817e8293 0x5fa01dc4590075) (w 0x8740bf41fb8702 0x87e10f817e843b 0x5fa13dc50702fd 0x13c40bf428389e6)) (q (w 0xa3e27a817e8517 0x5fa14ac45902fd 0xdec0bf42978ffa 0xa9e1be817e8533) (w 0x5fa159c38702fd 0x8940bf42c9870a 0xb2e282817e844b 0x5fa113c22702fd))))) (q (q (q (q (w 0x137c22d42cf8b06 0xba646c817e85bb 0x5fa175c6f902fd 0x186c0bf42f99296) (w 0xbfe3e3817e85fb 0x5fa181c6a902fd 0x26940bf43118f5a 0xc664ba817e862b)) (q (w 0x5fa18dc9f102fd 0x28f40bf432393ba 0xcb6491817e864f 0x5fa197c92502fd) (w 0x18a40bf4331933e 0xd6e542817e869f 0x5fa1aec98302fd 0x2ae40bf435f93da))) (q (q (w 0xd9e48d817e86c7 0x5fa1b7c37f02fd 0x236c0bf43719382 0x34626f80d086f3) (w 0x5fa1bdc4df0711 0x2bfc0bf437d8a8e 0xe062d4817e86ff 0x135a1c2c4df0989)) (q (w 0x17cc0bf438789be 0xb9e173817e8713 0x5fa1c7c71502fd 0x147c0bf4395948e) (w 0xe6e2c8817e872f 0x5fa00fc01f02fd 0x8a40bf415782ae 0xe8620f817e8453)))) (q (q (q (w 0x5fa04cc09902fd 0x5840bf41338266 0xe8e464817e82c3 0x5fa040c08102fd) (w 0x2540bf43a990a6 0x6ae0d5817e812b 0x5fa07cc0f902fd 0x540bf43af8d2e)) (q (w 0xe601c817e802b 0x5fa066c0cd02fd 0x114c225403b8076 0xece0db889e82ff) (w 0x20d4085405b80b6 0xefe1f686c88217 0xf2e35d83c7115d 0x256a1e6c29503ad))) (q (q (w 0x17a41a9807f071a 0xc6e1c4831a871b 0xc8e18d80f10645 0xc8e1918acd10c9) (w 0x1e921c4c617031d 0xd2c49488551066 0xf5e2328a5087a7 0x9f413c8a9d0821)) (q (w 0xa743a343d787ae 0x14f440c429d8aca 0x13641b9800e87bf 0x58c0b481eb03e6) (w 0x1e34234846702ce 0x1544436400f83ea 0x58c0b48263006a 0xfbc564403582ce)))))) (q (q (q (q (q (w 0x31a0f9c551050e 0xcbc3c58485021e 0x204c3c6885d0ec2 0x1efc3ca86c9001e) (w 0x1684387803503e6 0x1d540698331069e 0xb3423284250dee 0x11a423382d108d6)) (q (w 0x59c0b481631476 0x14407686bc801f 0xd4c3c581f51162 0xcbc2d0870f0d92) (w 0xcc41a787bf0ec2 0x11943aa80d310ba 0x119c168846b059a 0x5a40b18a3b08d2))) (q (q (w 0x1e34007877f02ce 0xd3c2c586e0806b 0x1e3c04886e701a6 0x11ac0b182cd0736) (w 0x119423382d305a2 0x59c0b181690eaa 0x58c0b487548123 0x20ac1d340c782ce)) (q (w 0xb6c3ca84b50ffe 0x1b243b0893702e6 0x1efc0c285a107fe 0xd3c38783310396) (w 0x1e3c10a837501a6 0x2443c580c70736 0x11a42358465006a 0x59c0b481631476)))) (q (q (q (w 0x26c02b400f801e 0x15e24587aa806b 0x312048c29d0475 0xbba062c01b0116) (w 0x55425640c78052 0x22c18680c702a2 0x972062c0c50762 0xeb440a40c78aa6)) (q (w 0xdd404d82d70762 0x22c07581e281a7 0x9c0e9408b818a 0x31625c832a804f) (w 0xf62087c00f05a9 0x3c2444163801e 0x5a600783d482cf 0x320c2c00f05f1))) (q (q (w 0x3c005400d801e 0x74e007896e8017 0xd820f1c00f06d1 0x3c51741f3801e) (w 0xa1e0078a7a8477 0xdba14ec00f0775 0x3c1b542cd801e 0x636007818c85a3)) (q (w 0x18a07ac00f01e9 0x3c4594063801e 0xb5600786a085a7 0x1a7a177c00f0d69) (w 0x3c0a042f9801e 0xaa600782a88283 0x1b2197c00f0c81 0x3c31e406d801e))))) (q (q (q (q (w 0x5860078160869f 0x8ba100c00f0401 0x3c0a6422f801e 0x6ae00781aa829b) (w 0x332038c00f00e1 0x3c04040cd801e 0x3e00783da8103 0x15da110c0a30441)) (q (w 0x1ce435c89fd04d2 0xddc385867b0eba 0x1d2c05783f886c3 0x208404582a286d3) (w 0xa8e09287328117 0x1141aa86450671 0x82c15c86570b6e 0xce615f82bd03d6))) (q (q (w 0x8e41b5c42d0e95 0x16d21b7c2c1057a 0xdbc07b81b701be 0x10bc3a4829b0672) (w 0x3de3ac87330546 0x1d3407b80e50e39 0xce637885f081ef 0xdac1b7c0af098e)) (q (w 0x1d3407b86930232 0x2ac4093867481ef 0x3dc37e800100a2 0xaf43a6842f0e92) (w 0x3de4098425057e 0xea452d89d700c9 0x14cc0fd829506f2 0x14d438e41198eb2)))) (q (q (q (w 0x7060e085f0824f 0xa8c08c836f0e95 0x1d6207bc0f70e9a 0xe7c0d541198a6a) (w 0xbf43188331021e 0x14cc3ac41ab852a 0x43a17ec1ab0547 0x8540b6830312ae)) (q (w 0x1d5c135892f156a 0xa54166873312ca 0x207455887490546 0xfe42f885ed0b5e) (w 0x1bf417e874b015e 0x92c15f82bd01ee 0xe543b3828281ef 0x4dc28b848309f2))) (q (q (w 0x17c42f485af0c66 0x1d3413583c5074e 0x24dc2a987330eae 0xa5416082bd0a9a) (w 0x3dc359874b0862 0x49a07bc2a30356 0xe8c05a85b501e2 0x152c1de83d10cea)) (q (w 0x154c3a6854f0eae 0x39409340b58eb2 0x2d43ac81bb0d26 0x2d62a9874d0e66) (w 0x1c7415a81870df9 0x14d429e816d02e6 0x145c16182bd08ea 0x17a42e087df0c66))))))) (q (q (q (q (q (q (w 0xf141d385f10bda 0x9ac29980b50e96 0x1ccc3ab874d0eb2 0xb0415e854f0aa6) (w 0x153205ac0f70ea2 0xbd20c3c0b5086e 0x1cca166c42f061a 0xb3402c86570242)) (q (w 0xfe42f885851222 0x3dc0c386b3015e 0x20cc32b41878e96 0x11c4022834b0906) (w 0x20743ef833f066e 0xaf405783f90bda 0x1d2c05a82c3057e 0x1c72166c0f70ea2))) (q (q (w 0xf43f681198232 0x94c19f82fd82da 0x17c42f685af103a 0xc0e15f82bd07f2) (w 0x1f7c19f82fd08e9 0xafc15e85ed103a 0x36416a42fd8586 0x1d341e2875701f2)) (q (w 0x8a206cc3bd0276 0x14d4006871d0bfe 0x44c26e87590412 0x11d4238816d0906) (w 0xcfc2da85db0c1a 0xb0c15f80d9007a 0xaf416082fd074e 0x1d64424812681b3)))) (q (q (q (w 0x1d342158140824f 0xaec09581350d26 0x7ac10587330cae 0x183423a816d024e) (w 0xcdc2f085db0b82 0x28c33a80d90696 0x1acc02d83030136 0x1d2c0c38749059a)) (q (w 0x92c16182bf057a 0x28e05a80f70ea2 0x3660b3809b0c0d 0x28a093c0130ead) (w 0x28e15180b512b2 0x1aca095c5370e39 0xd9432b80ed0086 0xaf41a583370e92))) (q (q (w 0x3b43594135857e 0x66c3a48ab10277 0xafc15e803d026a 0x1d2c057813a82cf) (w 0x12b40a682dd0746 0x694217830d0612 0x59c19f81df0e92 0x26c30885df057e)) (q (w 0x15a42d7811904a6 0xaf416184750c26 0x1d4405186fd02e6 0x4d40cd40a381ee) (w 0x15a42ef81df007a 0x5cc23a86130c22 0x3dc3a882c3057a 0x74c05a8530826b))))) (q (q (q (q (w 0x14b209dc1b50612 0x1efc08782dd0596 0x4ec0da82590932 0x9a43ab867503a6) (w 0x4ee184873304d6 0x92c09a86fd036a 0x28c13180b501ee 0x19d40e98530826b)) (q (w 0x1ccc13582690eae 0x98c05a84d5096e 0xd543a641678146 0xcdc3ab8675063e) (w 0x177c135826906da 0x1844399865714f2 0x814104820b0f7e 0x120c30f825908e2))) (q (q (w 0x92c16182bf057a 0x6d407b875104c6 0x9344ac83f8830f 0xcdc2ed860d08ea) (w 0xbf40c381670696 0x2d416182bf057a 0x59e07b87510146 0x177c5588a0b0d65)) (q (w 0x1bf40b984750c22 0xaf409a874902ce 0x3dc3a882c3057e 0x9ac3994135816a) (w 0x1d0c48383f8830f 0x1cca05cc0b90272 0x195c05c867504d2 0x2ac401e80470d66)))) (q (q (q (w 0x17bc2ef82bf067e 0x1bf40b984750c22 0x3dc3a882bd0586 0x2e60c38756808f) (w 0xfe209cc0b50a99 0x10dc21687d3048e 0x17bc02387490272 0x1bf40b984750c22)) (q (w 0x1d4412582c3057a 0x1d22023c0a301ee 0x69402381670276 0x2d407b824b026a) (w 0x2e400980a304c6 0xaf444840478146 0x21ec3ff40a38586 0x195c036874c816b))) (q (q (w 0x1acc1468121024a 0x1d22036c1110e66 0xaf455883690116 0x1d442f48645057e) (w 0xef42db87b50146 0x39434988430a06 0x1d4c0fa87a90e9a 0x1ccc0368759008e)) (q (w 0x8e2045c6fd0d66 0x1d2c3a4837700a2 0x10b421781ff084a 0x1acc16082bd0116) (w 0x2d2045c6fd01da 0x144c3f78293034a 0x184c2e085690b5e 0xb0c15e81731226)))))) (q (q (q (q (q (w 0x9ac023875303ea 0x120c11e87c48147 0x5b40b783950abe 0x11c3a986d70e9e) (w 0x6440ca80748173 0x120c32b83950dc2 0x132c264834b00ce 0x7742d5803d10e6)) (q (w 0x1d4c0fa824b016a 0x12bc0888295008e 0x1bf405187510306 0x93c0f88232816b) (w 0x165c3e485630c42 0x12bc2c980b9016a 0x6940df8183034e 0x1400186d70e9e))) (q (q (w 0x11c3a981f50512 0x1bf4051875104d6 0x64c00840038526 0x3241ca86e10cea) (w 0x145428b8483077a 0x26c10a828309f2 0xa541258253049e 0x162b187c10222)) (q (w 0xe5424185450eb1 0x1f04310800502da 0x11c3a985970f92 0x94406486748023) (w 0xa0c069821501ae 0x146427c83bd06f2 0x1f042b185eb0a2a 0x195a05ac111052a)))) (q (q (q (w 0x13341a5806700ea 0x6840ce80b50c46 0xe544e381890906 0x76c0b6803d01c2) (w 0x7d4001801103b2 0xa5413580470ea6 0x1bf43ab80a30ea2 0x68405a40038222)) (q (w 0x3841ca81890906 0xad42dd800502da 0x11c3a981f50006 0x28c3a8829504d6) (w 0x1d62001c6fd0eae 0x1d4c28a84c90a72 0x4f2002c757008e 0x5b40af8501034a))) (q (q (w 0x1424183950dc2 0x16f43e487c110e6 0xc15d85b70b76 0x9ac0518751052a) (w 0x7d4125808b0eae 0x1bf402387530e66 0x602001c1190546 0x2112002c2c1057a)) (q (w 0x46402e85b5010e 0x4621980030496 0x23c147836d0a39 0x2a5c0da85b5052e) (w 0x176001824b00ba 0xa3c27c87db024d 0x1d4416182bd011a 0x1741de80470ea6))))) (q (q (q (q (w 0x16d202ec2c90022 0x1740fd897f038e 0x10cc0018011029a 0x17607681188023) (w 0x19e359806d1221 0x1fb409180590cad 0x19c214874d1222 0x11d43ab816d0026)) (q (w 0x17b42c287df1226 0x17435983690be2 0xb0c15e80110e96 0x11c3a987510006) (w 0xc1868a4e8023 0x4600882dd0256 0xda41fc80350d65 0x541f640358006))) (q (q (w 0x244c30980e50b82 0x1ea4399875704d6 0x11c3a982c3057a 0x1d44213800301da) (w 0x16416e81d680b3 0xfb202cc003008e 0x1ccc0368217049a 0x1acc00187ed007a)) (q (w 0xafc3d785e10b82 0x5b415e80470ea6 0x183448984750eae 0x10b43a687af0bb6) (w 0xafc15e80ed00b2 0x11c3a987510586 0x16608c80110e92 0x1d341ab80350cad)))) (q (q (q (w 0x177c2f787af066e 0x11c3a982bf057a 0xd602c80110e92 0x1acc02d80e70b69) (w 0xcfc2ed85eb06d2 0x92c15f87ed007a 0x46400887490006 0x184423a816d00b2)) (q (w 0x1d4415e82c3006a 0x11c1e681188023 0xe00882a30006 0x4614a83cd0635) (w 0x1c1414a837f0b69 0xd614a88950006 0xae2023c295101d 0x3b414981eb002a))) (q (q (w 0x3bc1ad8a3101ca 0x170429a871d036a 0x1d5c3ac89130c26 0xaf440987530f52) (w 0xc38287330586 0x16601a8751084a 0x1acc07580bd0b69 0x177c00d87491562)) (q (w 0xafc15e89130c22 0xc38287510586 0xc1c3ab405b8dfa 0xd601a805900b6) (w 0x109401a88130ea5 0x1d5c04d8244806b 0xf1c1e283f90cea 0xd4c2ed859d0bd6)))))))) (q (q (q (q (q (q (w 0xb0415f82bd0f5e 0x1663a580030e0a 0x1643a4842f072d 0x1d340018705044a) (w 0xf140934059806a 0xafc15e83530b3a 0x6c3a4405b8582 0xc382805900b6)) (q (w 0x1d4c3a580350e9a 0x16d418981ca80b3 0xbac14a837f1232 0x16e001870503f6) (w 0x38c359810d0d25 0x229c2da809b0182 0x7ec21680350e9a 0x1640018705017e))) (q (q (w 0x1ebc2f085850666 0x1d4c15f80350e9a 0x16e02c805b057a 0x16d4017831306e1) (w 0x244c3a8829506fe 0x176c306805b0eae 0xb0c15f82bd0f5e 0xd43a680030e0a)) (q (w 0xd2c06c405b8ea6 0xc7418a405d8812 0x23bc01e85b5020e 0x1acc092805d0336) (w 0x1ccc3ea84090afa 0xd43a680030e0a 0x1d2402c81fb085a 0x174359405980b6)))) (q (q (q (w 0x38c067857d11de 0x1c1439980db08ae 0x16401a874d0006 0x1bf202dc1fb085a) (w 0x195c24680511506 0xafc15e80290706 0x1ccc359812500b2 0x1d2401780350e9a)) (q (w 0x3c417b405b80b6 0x3ac02d840901c6 0x16d40fd842d0012 0xa5400d80be80b7) (w 0xc382805b06fe 0x3a407580b680b7 0xc3828431126e 0x20fc039406780b2))) (q (q (w 0x24dc02c406d800a 0x22e25c8af880eb 0x22c25685ad14f1 0x63410486de811b) (w 0xc382808b011a 0x19d405086e8811b 0xafc15e86fd03fe 0x256a047c42f0e92)) (q (w 0xec1de875105fa 0xc38282c10632 0x1642a7805b0e96 0x28e14a88108077) (w 0x19d412282270b69 0xe9c1fc83c70136 0x2343a8831305fa 0xb0415e803b0146))))) (q (q (q (q (w 0x1d4047842f0e92 0xc3828733024a 0x1acc02c80350e9a 0xee02d874b00ce) (w 0xf1439981c30eb1 0x8a03ac00500da 0x1c1417e8749085e 0x98c04087510006)) (q (w 0x14092805900ea 0x19c359805b0e96 0x1c1439980350e9a 0x16e42da40038006) (w 0x23c558874915ae 0x1f341a580030dfa 0x17b42f4881d0bee 0xf1403680050812))) (q (q (w 0x16c3a582bf057a 0x1ccc03386b3024a 0x1d5a001c0350e9a 0xe15180030076) (w 0x161415d862b0211 0x138449540058b82 0xce1a984850066 0x43a01ac56f0e55)) (q (w 0x14cc412403b8a16 0x34407780d101e2 0x16e092874680b3 0x19e08e8ab704ad) (w 0x14403388ad0f85 0x1b743f687e280cf 0x1b601e85cd029e 0x124a03ac15f10a1)))) (q (q (q (w 0x64448b896d0682 0x152c1ca829505fe 0x11fa046c49b085a 0x152c13e817b0dde) (w 0xa5448b408f892e 0xb3c2b085308147 0x57c2a58a53036a 0x2de14a832c816b)) (q (w 0x7ec00f841702d1 0xe544428282803f 0x94c10a816d052a 0x2e62b187c104a2) (w 0x10b4087816105c1 0x2f414c83b6817b 0x4ba05ec42d02c2 0x2f4192802f100e))) (q (q (w 0x1cec03a40bd852a 0x32621c80010183 0x2c09e820b00c1 0x6d417c8a790476) (w 0x324009800b816a 0x42a580f9085e 0x3261de84310872 0xa3a067c1fd0ee5)) (q (w 0xb74113810f0596 0x5f40a7832b1292 0x44c102830b07fe 0x152c402808b14b6) (w 0x2862045c4b902be 0x6b40f240d3884a 0xacc145826500ca 0x162c4e38061029e)))))) (q (q (q (q (w 0x186218842f052a 0x4a2032c1750f39 0x19142c285f71356 0x283c03240d78bc2) (w 0xb6c16288fc80cb 0x864330864d078a 0x3660018065008a 0xf14242889d1365)) (q (w 0x1d8c32c87690eca 0x10b44e180d701b2 0x109423084310162 0xb1412f40d9885e) (w 0x1a9c32583c501cf 0x36435f801d0d8a 0x10c4058842d1386 0xc212842f08c2))) (q (q (w 0xa54081806081b3 0x4216842f01b2 0xf0a030c0d3084a 0xe142c78065008a) (w 0x3b60b5866281b3 0x1dd442f85710059 0x1143f9899905ae 0x161443980ed0786)) (q (w 0x75422186010bf6 0x118406c8385070e 0x7e2076c9c30162 0x155c383802d01aa) (w 0xfc05780a70b82 0x23a447c86010082 0x1da43b283c5118e 0x1d7c36d871f0cb2)))) (q (w 0xe1406b80d901da 0x10c4058842d1386 0x1184069800103aa 0x1840018425085e) (w 0x5b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123160269013145),(1,67),(2,1072108970650359255324858507286),(3,15089733908562725388294),(5,41376744880999484417522994866291982450),(6,98967590600851),(7,123709890961623),(8,8855477605104222593138),(9,2039994),(10,86871888511009),(11,1085490119702847633),(12,62871485144761566481203340),(13,1695927),(14,14965915678),(15,123709823836274),(16,1117005969499996217),(17,1035949972367810657),(18,15033327712),(19,131954952478859),(21,96768768655499),(22,74962256257667371371798672),(24,136351925117048),(25,2454456322406842629050850762940448),(26,16107044922),(27,1085468677548400809),(28,1004389588792131648),(29,1121531011081502901),(35,9150666051476381884530),(36,9187564038825448906897),(38,16643981371),(39,75264524538501884414246942),(42,67706708501589802067681302),(43,1117015867252506713),(44,115),(45,68176230752287),(46,549712178527288372839443595295),(49,828762948831117480),(50,55500299431083681040493465124615741454),(51,463040956954944172413809844249),(52,13825949774),(53,824254950418882710),(54,7600900818369871167503),(55,12483428368),(56,810745251450986638),(57,12987052816778924843040),(58,1035927981665935533),(60,1277980),(61,6957173539756478022558477596229657),(62,12483272768),(63,68623707732133345900019043124610875426),(64,8892371076209278574706),(65,3793263718511453111298992850067481),(66,12483526684),(68,102266997989527),(69,1085490118025142445),(70,9187564043226112663666),(71,75264155671193098412023977),(72,12483526717),(73,1612416770911297606),(74,121510330515570),(75,9187564038827596390553),(76,9445854486304876986482),(78,886437612163849164542370693178),(81,9445854489054595588210),(82,12349530269),(85,931005871798895159290219675704),(88,1008893188419747873),(90,75263860491747876180140146),(91,1117019713261944946),(92,127247965455200005283831830),(94,127008022642802),(95,1035946125621125267),(96,1035950522056958125),(98,77380403125890792964858024),(99,141302344859786),(100,616563661026814814204241649753),(101,36574286124867380379582496),(102,1117019715275235442),(103,8486511197880870289497),(104,1523827),(105,14966800480),(109,132505043869835),(110,1008889883777048600),(112,127006881923186),(115,155185875094005305429377127046687840534545),(121,1121528812326477993),(122,1116991675178483826),(124,9445854480805909438578),(125,7600896314764337471503),(126,8356986654850057351666474860937241),(127,1085490119501545617),(133,2029367048982220685326),(135,14228750536),(137,132502896615590),(138,86871888756769),(141,72846082666500015677251615),(150,102266662387880),(152,1022573837773095336522956595222),(153,15503351922),(155,113643491624268673533354039),(159,569520126145240954462455267481),(160,1085491220153868441),(161,255044967754003262176997064721),(163,1085468127255666841),(164,29319845682366284872990737),(165,511841506800300719987525046715560516452374),(168,11476811914),(169,12013682826),(170,15234908298),(171,77380439974335249273749618),(172,11342594186),(173,1171520),(174,68311761801783068609339406),(177,119311441690777),(191,1013430876934635680),(194,1117019715409690738),(197,277330306866150144393750085666),(199,931039717331005828323848421448),(205,13960339598),(209,871584748658485019619367772192),(212,122607760752670),(213,132506655055986),(216,9150422813659485626426),(217,130869429999517199419834399),(220,15938383244286520385567),(221,4612122915974116999197),(222,9187564043223696793773),(224,1544782504635138079),(226,828762948696744074),(228,13557538989),(229,124258371403944),(230,123155503128600),(231,124257364730029),(233,136903761952921),(235,131956563468463),(241,123709286916241),(243,1085463728604979342),(249,123709890896079),(251,1117015867252736089),(253,14430134386),(255,14966702233),(256,1153054010858799257),(262,1121528812594897041),(263,103367622153040725921095702),(264,83569393541151),(265,7600878292668978028559),(269,100617461899402),(270,100617462112370),(271,102816485367922),(272,11437526309087280939033),(273,102816686727315),(274,102816619585650),(275,100617327632498),(276,134152969150578),(277,837769598330101906),(278,279803768576604364068803043350),(279,9187523506430144848025),(280,8855473096552094556231),(282,9187523506429003997359),(283,53501129086278171204247574),(285,810744701695393960),(288,12618117929805699014681),(289,1116978477548707933),(291,963870386419859479),(292,2039867),(298,8228184700714440687728),(302,16107323530),(303,255044967790932804960025493521),(304,13023694082454073901085),(307,963853891463290969),(312,100949475365900790123454481),(314,37783396393906147640672288),(317,136905640812658),(320,16644530296),(323,842273747646120104),(327,134154512908402),(330,15504007282),(331,102816350814322),(334,8191349782456284315798),(335,927843788423290895),(339,14295916658),(340,98967590600871),(341,124258371125386),(342,23878683279857277890461727),(343,8855446079355061403737),(344,136351656902713),(354,155185875094005305429377127046687840534551),(355,7895909108658951888924),(357,136905641074802),(360,9445746397711776817297),(361,15101305032),(364,122601989398551),(366,15436898419),(367,127004197142558),(369,1121530463808970936),(371,120960709116018),(372,1017928977057505394),(373,1121511768218574962),(374,711647914283884559),(375,1121498023584948377),(376,4564002723181297032928555589623839),(377,927840490828922958),(378,8486502190685307355278),(381,1121528813870252208),(392,118761685827698),(395,1504253408134668358),(396,9445854480806043885682),(397,1017931725769457778),(400,8486430115490425069607),(401,118209714733110),(403,1117016964818419826),(406,1117016964482875506),(407,8744756606617729450126),(412,188568391901206),(417,8523395675534191575241),(419,1116994974383554617),(423,1085466478256726191),(428,1589818500908843039),(430,1121511768487010418),(431,8338874179505261527154),(432,569520125518051646059517313071),(433,846779546565189746),(435,1121520564311597170),(438,134702725243050),(440,127007150391410),(443,123155906756641),(445,1138803),(446,8486344547653704138866),(447,124257096065138),(448,136349240868978),(449,436899746691670033),(450,102265185525790),(452,1000369195234265582234898202696),(454,562165912425303196434723913719253702295586),(455,1017936123883069554),(457,1116992773749678110),(459,122058341539954),(460,100949106403997718168084494),(462,41210611520316187947307356373102362654),(464,842273747377660018),(465,999917878961684594),(466,8486430102296889712670),(471,824258247879999602),(473,1035927981598556299),(474,1523813),(476,1035941176475836487),(479,11806758416042317692960),(480,122408203798455938494070850),(484,27112915043),(485,240186664709775253519741476889),(486,1080990916712718450),(487,12987052816778052313120),(489,5192913414940528376994530224513105),(491,75264155630656302309892268),(495,2535600817310625171477133848404000),(502,11806758476516061282336),(519,122408351372412926619615298),(523,15101214925),(528,102816686727334),(552,12483493912),(558,436896997308620825),(560,1080987069696835665),(569,9150593984536695742522),(576,1040455772025577647),(581,1008923972597653593),(582,2914918868503589281806),(584,9445818460256570040465),(592,2066283055127843823638),(600,13577366650333038239821),(606,460569009612024922585177374778),(609,26296202859679909463449622),(616,8855364983771751915550),(630,1523776),(639,96768768483467),(646,9150422813657874776121),(647,4665508870660845252996294051749920),(684,571996609764109550677930729494),(685,2312442300355490579888528234397714),(689,3449143),(693,227051298873358),(697,9445854494551616856209),(701,34155069282441684479819793),(706,3547423),(707,14499591230488700059682),(709,15168037003),(711,113262180851790),(717,141302412206219),(719,123155906691105),(721,96218878451854),(727,3547447),(728,9445849990953465929901),(729,1116992773347090489),(736,3547457),(738,3209985700644520198175),(741,14942313105852063088706),(743,15052993570294320398402),(747,15054047413157149401158),(753,34155733468823776454246414),(755,15054083459546891345990),(756,3383639),(757,3449175),(767,134702725243055),(769,1292580927314640918),(773,10201489432),(774,3449191),(787,10551893412126692392977),(794,36574286124867380446691360),(795,1040432681274703918),(796,96218878623889),(802,3383631),(813,1121528813870252205),(822,83572682735640),(830,810742502202212376),(836,10551893420373096783894),(837,12987016787981637378080),(840,9187564038826791084185),(845,2398324453952106733582),(868,1425454),(869,1085470876840091821),(870,824254950418817166),(872,102264380407866),(885,633900564749437275705580118194),(889,131956563747018),(891,98967590600828),(912,8486322025807343861928),(938,98967590600819),(952,12986944724889504055321),(954,102266796138550),(962,34155069282443334821085215),(965,1035926881885814886),(969,15168299147),(979,2398346971400554930193),(987,3383583),(988,2629919),(989,26599578080260235488075790),(990,10589273367651230875680),(992,3449209),(997,36574286124865180886564896),(999,113643491678320666228826199),(1002,14765670607),(1003,123709354033359),(1007,3481959),(1008,1008925627905581208),(1010,15436562534),(1012,15200554014284338954257),(1013,238046415151118),(1020,108205613165563492789141574),(1024,12618009843414642122777),(1028,3579060207452397232153),(1029,10551974489564368805902),(1033,16175079646),(1034,1753174),(1035,3514721),(1037,113262247657500),(1038,3481935),(1039,1040449725315760270),(1042,9799024764),(1043,510087818079766573147346182200),(1046,12550774930),(1048,1292581477405999126),(1051,1950102072515100703),(1053,1040432131183337622),(1055,2892119),(1056,1117015865104793657),(1061,129755929600175),(1066,1121524408642306150),(1073,827011653689239581708784320526),(1074,12483739702),(1075,842269899086766219),(1076,96218878451851),(1077,8855148803290908991518),(1079,842274297670213779),(1080,1153054010322264240),(1081,3481969),(1082,131957301846188),(1086,16107413650),(1087,2398346976348357255190),(1092,1612380482732572742),(1093,68177841561655),(1095,13872496542762075086873),(1098,1851531),(1104,20771641845888319565664811697817518111),(1107,8486502191235264528534),(1108,77380403125894095123636397),(1111,1292586425275514912),(1119,19647221536770239666315286),(1126,4464548965583463874585),(1128,29319661219450040407744537),(1131,1288077324331507737),(1137,29319698144468883111936022),(1138,13577312602188029632529),(1140,3579064711049474465806),(1141,5821685454393598548673618205999129),(1145,2066283061724913590294),(1147,26599578134303431016497166),(1148,3579064711049474465814),(1150,3247018808625517027350),(1151,3247018808627060539423),(1160,1288077325875019807),(1161,13208413754460270772294),(1172,927820696397815889),(1179,16712081630),(1182,1288072926284996625),(1191,8296332496021207130562548075782162),(1195,127008761258150),(1197,12618036865563303231567),(1199,1974497),(1206,8560329705974532849870),(1211,9445854489604351516841),(1212,1153054011328692305),(1216,34155733468823773904101398),(1227,123616834470152191827386402),(1228,10551929453568162258958),(1230,1035941172315086919),(1237,12987052816778589241376),(1238,9445854489054595588249),(1249,14362820694),(1254,122105197422654854925770786),(1257,8191286724913870004363),(1258,122060556288147),(1267,1657454962584191024),(1268,1044962119425318983),(1273,1040432681274695830),(1275,1117019159747502185),(1278,8486511180284925698087),(1281,16107651184),(1286,927828394320977935),(1287,12322888959833724805134),(1290,101167351873674),(1292,15033909344),(1293,12987070831177165439005),(1297,26296202859679909463449614),(1298,12322934001327489499150),(1304,96768768688274),(1308,810742502202261534),(1312,1040455773099507878),(1321,102816753770665),(1322,8486502190685306863755),(1327,134702725259445),(1329,111225640025577860217970735),(1339,12483543070),(1340,124806650757288),(1347,1153058407831904440),(1359,14966915271),(1360,1008905284121591904),(1361,7896044219949998620695),(1366,279803768724178316658479456278),(1373,1445703312832987167),(1375,11806425149670160719904),(1383,117660294234140),(1387,122060556329107),(1389,12550725778),(1393,16174915754),(1410,11806461178467179749408),(1416,102816149790862),(1425,6715403053039147409462)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2549005 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1b1433282430705 0x38201fc0d30862 0x34416b886502fa 0x16144cc8065067a) (w 0x110c2fb86450c02 0x1140374041878a 0x39c35f40418082 0xe14353864b05be)) (q (w 0x2c400183c50082 0x34c21280010862 0xfe21689c3007e 0x34c01f835500dd) (w 0x22c1d782f2807f 0x2bc383806b0b1e 0x421689c30136 0x106217801d084a))) (q (q (w 0x4143db85f70345 0xb421280b10082 0x10bc01f8431003a 0xb621689c301a6) (w 0x65c210403f8026 0x62a020c27d12ee 0x1ee44cc4061847a 0xc1e04065960a)) (q (w 0x1e00180068117 0x173a069c0030b95 0xc4a740d58006 0x366001840e81af) (w 0xb1203fc00300fd 0xc1c640e18006 0x39e21683a28007 0x522076c5530401)))) (q (q (q (w 0x47c1e540f78246 0x43619988628207 0x4562cf811b0229 0xc3c40f801b0765) (w 0x11e43c9411980be 0x17c17a89d303d2 0x464017842f061e 0x2bc301891080bf)) (q (w 0x27f4021810a8233 0x2c453b805d0cba 0x26c0b2887501b6 0x25414e82150456) (w 0xc8c17381fb0fae 0x295416e832f0652 0x10bc3c984ab0336 0x1b2400d830f0012))) (q (q (w 0xa4071802f00be 0x52004c0eb01e2 0x10e1bd80eb01c6 0xdc407880eb0709) (w 0x1761878009005e 0xc3c004802f06e1 0x1f5c204805480bf 0x2bc08c83750faa)) (q (w 0xd2c1a482d701e2 0x205402e8043068a 0xbc255832f103e 0x10bc0048029061e) (w 0x6c078805f0eea 0x10bc56b82aa8013 0x275400481550012 0x9540964029885e))))) (q (q (q (q (w 0xebc035834b06a6 0x23f4017c09b01c2 0x1b1c37a802d0a6e 0x270c21287890862) (w 0xb60ff8289085a 0xa2429b86f5005d 0x38c10d80f4805f 0xd4c5018255006e)) (q (w 0x1e2401788e30696 0x7fc21689c3084a 0x97a017c2890a6e 0xbc333892901c2) (w 0x270c3b586f50a6e 0x10943c48289085a 0x9cc2458685005a 0x1dac13187470a22))) (q (q (w 0xeaa016c42d084a 0x3f408485e9066a 0xd2c05087ab11d6 0xd4c3d28013005f) (w 0x1d1c092854b0ed6 0x23e44e1868504ce 0x270c34282670142 0xde3a381250512)) (q (w 0x9fc210886f15b5 0x10c12487308087 0xbec11b847e8087 0xb5c16d87a510aa) (w 0x1eec116850f0696 0x1a14133811f0206 0x1e24364800100a2 0x1dec3638719015e)))) (q (q (q (w 0xf4c1ac877080ab 0x176236805b0a96 0x1dac02e83590d15 0x267422e405d80b6) (w 0x1a14133805d00bf 0xeaa02ec6c70ef6 0x25c39040958382 0xb740eb81b50416)) (q (w 0x199c47f83bd0192 0x16c3cf899d0286 0x2c638c80af0ed6 0x11dc1b686390ea9) (w 0xfb413185310a5a 0x36e0da89ad0e8e 0x28c442581eb13cd 0xbb4086830501de))) (q (q (w 0x21cc40e85b701b6 0xf340da85810f6e 0x1742a581d71222 0x1b1c38c805500b6) (w 0x1e243d283530ef6 0x8d437b40db8ed6 0x26b406d848f037a 0x1dac02a805d0a96)) (q (w 0x1e9206dc7890e32 0x2b8c2fb80e18d16 0x1dec48881b50f6e 0x1dac21886c7085a) (w 0x74c2128789085e 0x17405880db077a 0x1c64009805500b6 0x10c4363842d0ef6)))))) (q (q (q (q (q (w 0x10943c4842f0ed6 0x6f430080e080ab 0x108413183d7000a 0x17c3a3876b02fa) (w 0xb8a02ec77b0142 0x196c1eb86f714be 0xd2c3d2850f011e 0x1743648103045a)) (q (w 0x99c01b80a10e62 0x15402182110d0a 0x10c4363842d0ef6 0x10943c4842f0ed6) (w 0x8b401787a48087 0x434280a10206 0x15c3bd854b0d92 0x1202ac789024a))) (q (q (w 0x1dc44ce860102fa 0x2843a381251012 0xd4c017803480bb 0x1a1401b827300ba) (w 0x1eac3b5877b0a96 0x179a017c747024a 0x265c24189f713d2 0xadc15d8519047a)) (q (w 0x1eac37a87970f96 0x26c47c40358e8e 0x1f0401a826313e6 0x17042fb85e90bf2) (w 0x4941a9868b0c02 0x1dac3a380550ef6 0x10943c4804300ae 0x10b421784310d8e)))) (q (q (q (w 0x1f3c0198002806b 0x17e43e080350f3e 0x1dec37a868b0bee 0x15c3d5842f0ed6) (w 0x1d1c092842d0086 0x10943c484310d8e 0x4b41a780c48007 0x1384147821d044a)) (q (w 0x1b2a019c37509f2 0x1cc414388a903a2 0x152c131802d04b6 0xc3d281250f56) (w 0x1ac3bd899d0f3e 0x1543c48057005e 0x10bc3b580430e8e 0x10b421284310d8e))) (q (q (w 0x41c0258006806b 0xc5c1c5835101aa 0xcc01a80cb0f96 0x26c05680a700d6) (w 0x19142f4820f12b6 0x152c37a87970f6e 0x15401781250f56 0x10c02b876b0e8e)) (q (w 0x10c436384250f12 0x26743cf80030f4a 0x1e216877b085e 0x1cc405988671429) (w 0x1464131802d006a 0x24a410584dd0906 0x17dc31984430696 0xbc09287ab0a96))))) (q (q (q (q (w 0x15c3b5874700aa 0x1b1c21287890086 0x1e7c00187a50862 0x10b43bd842f133a) (w 0x82c0154007800e 0x2cc31388250cce 0x44c37b402d8136 0x20ec4f9806b047e)) (q (w 0x24a4221403382fa 0x1edc01585f70416 0x1dac059802d104a 0x5f40198747024a) (w 0xbc00187a5000e 0x10c4363874700aa 0x15c3c4842f0ed6 0xe212842d0086))) (q (q (w 0x4dc23b80050c75 0x137454f84830ab2 0xd2c494820b0922 0x2bc02b842f0a96) (w 0x1b1c092842d0ef6 0x9ac21287890862 0x10c3d580030e32 0x17e409880b8800f)) (q (w 0xae22187cb0bee 0x1e24092826b000e 0x109402180570f56 0x1b1c0018719015e) (w 0x1e216877b0862 0x1dec38c80af0055 0x1e00387468057 0x23dc51184e70171)))) (q (q (q (w 0x202c08f826d0afe 0x1b2400080510d0a 0x1b1a016c0af0f12 0xaa017c78900b6) (w 0x1c3d283531116 0x1dac363877b005a 0x15c3d58789085e 0xc38c842d0086)) (q (w 0x1e2188425005e 0x82c0f3809309b9 0x1a244cc86c9007a 0xd4c2c287df0f4a) (w 0x17c42f686670696 0x2674107814311c6 0x2bc01780070f3e 0x1eac02b80030e32))) (q (q (w 0x1b1c3b587890086 0x10c421784250ef6 0x1cc2001c54b085a 0x52003c54b072e) (w 0xc2a6402b81ca 0x1fe2003c289000e 0xb61bf822708aa 0x166c22a888903d1)) (q (w 0x27c261402f836e 0xa618680288067 0xd62128553089d 0xd7a01bc295064d) (w 0x4943574043852a 0xf1c3dd404b8e36 0xf14457405585b6 0x16e2a5857280af))))))) (q (q (q (q (q (q (w 0x1760f589cd0c6d 0x17e0aa81530659 0x223a025c04b0e45 0x17dc50d40938a76) (w 0x10b400981f6814f 0x2c62168266815b 0x7241b140c58cf6 0x10433e40d58806)) (q (w 0xef42a5831901aa 0x2b4305842d03ee 0x386200835c81b7 0x2ab436483cd0181) (w 0x3dc323820d055e 0x19ac21786770cf6 0x2b430581f7039a 0x10b406d8431048e))) (q (q (w 0x152c142852d0596 0x19f407282c70826 0x2b406d83bd01c2 0x31421681f70c16) (w 0xd2c02d40c18cf6 0x2ab42208647055e 0x1edc2fb867b01ee 0x57c00586c90d12)) (q (w 0x182c05680e10182 0x91c2178677077a 0x10c40e6866b01b6 0x55a062c42d03ee) (w 0x283c19d80cf060a 0x160440e80c50876 0x2c364868900a2 0x91c07080c102be)))) (q (q (q (w 0xef42a580ad01b6 0x10bc33b867b0cf2 0x7dc21881cd0cd6 0x20b2060c60b085a) (w 0x14cc05840c581de 0x33e29980028163 0xdda012c0b10049 0xf1c40a40b18862)) (q (w 0x2a82060c0c1085a 0x2b407080c1018a 0x31621681f7004a 0xd84051c54b0145) (w 0x31402080b50d92 0x152c2178431015a 0x30401281f7077a 0x20c2012c425085a))) (q (q (w 0x1b143ce88d705b6 0x85401940418ed2 0x20e13980828067 0x2b639785350005) (w 0x17dc21f80e50485 0x10c436288d70f6e 0x94056842d0ef2 0xc0dd8ace816b)) (q (w 0x1cdc13989c3004a 0x32a060c0b5085a 0x9cc13a88cd0a7a 0x94001807d018b) (w 0x1a065c0c1016a 0x39401c4007818a 0x94065800701b7 0x30405a8431019e))))) (q (q (q (q (w 0x1ae40418a18800f 0x10b43b680cf0862 0x2c400387390f0e 0x20e05c85f8800f) (w 0xfb205ac2950ab1 0x1c43240c19576 0x31606280028197 0x10b440a8025015a)) (q (w 0x2d416b88fe815b 0xee447f40b584da 0x2b43a28a77016a 0x91c2178815004a) (w 0x1c067842d0862 0x9406240ad8196 0x1c0c38b842d102a 0x1c458840b5800e))) (q (q (w 0xe3c01980b680e3 0x3140204033852a 0x33c01285b30066 0x10c4123842f102a) (w 0x2d40568007085a 0x10621880da8067 0x10205bc68b0461 0xce05680cf0066)) (q (w 0x17dc3198093087d 0xe9440085e900f6 0x9401986c505be 0x10c42178815019e) (w 0x2d40568289085a 0x90423787808067 0x17ac05c85190442 0x1ee13687c10ac6)))) (q (q (q (w 0x15fc21889110d71 0xcc385878700f6 0x33c0128431048e 0x2c42168007102a) (w 0xce3058007884a 0x1c12d80870cd9 0x83a03dc0f1044a 0x9d433f843f107e)) (q (w 0x89403d8263006e 0x1a0c012800308a2 0x10bc33b842d0cf2 0x1c21280dd0cf6) (w 0x228400140378066 0x9401b866f0562 0x19ac21686790d06 0x19cc21280dd0cf6))) (q (q (w 0x1ec2284037800e 0x10b4123803304c6 0x3942284033800e 0xc01981bb0cd2) (w 0x94212867b006e 0x1e21880070ce6 0x2dc1d540338026 0x15fc3db85eb0bee)) (q (w 0x1ee11180c2806f 0x1baa043c42d1029 0x18c13d8367043a 0x18e216854b07ae) (w 0x14ac1538301021d 0x9ec17582790fc2 0x152c031878b0632 0x10942178007085a)))))) (q (q (q (q (q (w 0xd9c114815480c7 0x2a82049c0f104f6 0xbcc006806d00aa 0x18c00980f10126) (w 0x10942178101000e 0xe8403d837c801b 0x34047827d0026 0x10bc0808007085a)) (q (w 0xca006c0cf010e 0x36067800d01aa 0x72a019c0e1000d 0x18e53c80558806) (w 0x234388406d8066 0xeac34582db0e26 0x15fc3db85eb0bee 0x1c012870711ae))) (q (q (w 0x25b4051407b8142 0x2362168497052a 0x7ac3648a0d0d35 0x2a1c438804901e6) (w 0x14ac29882cb07e6 0x1c216854b0936 0xdc46b40498202 0x12440d80378142)) (q (w 0x109401282690376 0xc003842f011a 0xdc4bc81028093 0xc8425040378a96) (w 0x67c52986c9006e 0x1ec13480490332 0x284036808d0082 0x1c006842f0026)))) (q (q (q (w 0xde01280cf010e 0x1c2c3c082db11fd 0x1b404680370eba 0x10bc2128013019e) (w 0x940038087001a 0x1edc053868c806f 0x10601288d701ca 0x16dc1348067077d)) (q (w 0x235c07287b70072 0x209a024c1af0202 0x104024873504d2 0x10bc00980370006) (w 0x1c0128087001a 0x1243854041819e 0x4c01b80410eba 0x21c006842f084a))) (q (q (w 0x94a006c007019e 0xb7a002c00502da 0xde067800d0862 0x28e40ac827d0445) (w 0x1c009803301e2 0x35400940418862 0x3400380410093 0x5c51c4041819e)) (q (w 0x4c325803300b6 0x234412f834b09a2 0x1ac435f83a5048e 0x10c400e81a90d72) (w 0x10b40208815084a 0x33c0068007004a 0x1d2006c42f006e 0x10940584017840a))))) (q (q (q (q (w 0xde305800d801a 0xce00380330025 0x23414a84030131 0xdc21780070a96) (w 0x3c4111866c8083 0x1c33e827d0026 0x1c024800d0066 0x91c04a4007806e)) (q (w 0x19fc16d80070cde 0x10c433b866b0082 0x19e401281cd085e 0x1e212800d085a) (w 0x206a006c7bd0209 0x1edc00185f71436 0x126401d40259222 0xe62019c22f0a5a))) (q (q (w 0xca01bc6510426 0x74c09f823b05de 0x1c000854b0d22 0x10b41548a408067) (w 0x1060a380068077 0x12024c5f900e5 0xa6c43f40058b5e 0x80c03a405b84d6)) (q (w 0x33c20080cc80cf 0xa5402a406d8026 0x290202ac06d019e 0x10bc067842d052a) (w 0x1b6003800102f2 0x5440f0405580aa 0x1c000820709fe 0x21e0a1866480f7)))) (q (q (q (w 0x23e41e2879d0ed2 0x21ac1e2839c811b 0x23436286bf0d82 0x50c39f408d88c2) (w 0x23435887350caa 0x11cc47e408d8b3e 0x26c29a8a770772 0x10b44e18431075e)) (q (w 0x10bc00380cf0006 0x16dc2b58a76811f 0x89c0e28263056e 0x168c434803d00be) (w 0xe4048808f00c6 0x1c000803f002a 0xe606780550862 0x1f94034814300dd))) (q (q (w 0x10b44e1842f14ee 0x2864218859f00aa 0x33c00383af0136 0x11423985e2807f) (w 0x1a403783b90a6a 0x16c450c8a771406 0x152c2cf803f00c6 0x10c421780070002)) (q (w 0xc02a842d1386 0x1c13b80a4807f 0x21a406f805e808b 0xe401f804500c6) (w 0xe606780070002 0x2cc03d808d1431 0x1ac02081770136 0x10bc00380010072)))))))) (q (q (q (q (q (q (w 0x15421689c30862 0xfe05788648073 0x10638f805b0ed1 0x142f8820f0fc9) (w 0x1c000803104d6 0x104001842d1386 0x219403e8003085e 0x15421689c3007e)) (q (w 0x10c453b80030072 0x1429a804a800b 0x1650c80030862 0x404b801700c5) (w 0x152c00380cf01f2 0x1d407f8032802f 0xc600380010416 0xba2002c0130009))) (q (q (w 0x3bc06781550802 0xe3c01d403381e2 0x33c14a806d039e 0xe621780070002) (w 0xee1aa80570c4d 0xa5a020cb2300e1 0x116067807100a6 0x83a01cc0390009)) (q (w 0x12e21688150672 0x19141aa85f71355 0xa3a02ac0370ca2 0x33c10f85ff0802) (w 0x10202bc0070002 0x1c000805701de 0x1c5c38880550083 0x10bc019842d102a)))) (q (q (q (w 0x1e7202ac039000a 0x12c330405b810e 0x10b440a805b0076 0x56c14980648077) (w 0x1c41408291007a 0x6d402b803b008a 0x2bc01c80070002 0x10b4002881500aa)) (q (w 0x1c1c01080c08077 0x1c000803b0e6a 0xcc2168815085e 0x14ec0014021800a) (w 0x1f0440b851700e6 0x41f685bb0b7e 0x10b440a83c5000e 0x8435886c50726))) (q (q (w 0xe00280330862 0x1c2c42082d90019 0x400187390d72 0x140198431000e) (w 0x194432287e88007 0xcc020400d806e 0x1c38880c9001a 0xe440a842f019e)) (q (w 0xc0028033085a 0xd540188660801b 0x1a2c22182db0f36 0x17ac2fb80c90756) (w 0x33c488857f0f6e 0x2bc0018039000e 0x140198815001a 0x324003400d885a))))) (q (q (q (q (w 0xe40028033019e 0x3438380250006 0x140198815085e 0x13c268400d885a) (w 0x35c2eb40218696 0x17dc054864500fe 0x15c010844311c6 0x1a9c06780070002)) (q (w 0x10c41d286bf0d5a 0x10bc2168033102a 0x1c00680c9003a 0x140198039019e) (w 0x9c432e400d8006 0x16043c18067103a 0x244402b80170016 0x1c2c16d88ff077a))) (q (q (w 0x3435c87810eba 0x406780390006 0x2054218842f000e 0xac21680050066) (w 0x109421880cf000a 0x2f404483268003 0x12044ab82e5052a 0xe14a817d0102)) (q (w 0x26c05780bd1385 0x14ec06c8388800b 0x180431d83cf00e6 0x11b400186c9106e) (w 0x1cc4260872f0e4a 0x9d405c8048800f 0x1c3808347007e 0x6ac4e184730e62)))) (q (q (q (w 0x1e391872f01a2 0x1fac18285e11449 0x40407d81f502ba 0x20c4d5400b86a6) (w 0x1c041a389c3000a 0x2c36480470022 0x1c8c003872b06a6 0x1606882950e5e)) (q (w 0x34c0c7839100e5 0xd441a687c10bee 0x41c474857f0f6e 0x9bc02e85870c2a) (w 0xf14028846d04c6 0xada003c1ed03de 0x16dc28b851900c2 0x15fc3db83510f82))) (q (q (w 0x7b4003810711d2 0xed429a82ad0dea 0xc3648051078a 0x1304002846d009a) (w 0xe06881ab1386 0x9ac05c857f1221 0xfc003c04d10ca 0x3440d589c30006)) (q (w 0x1e145014003800a 0x1406880470d92 0x2604501400b8006 0x270c01f804d078a) (w 0xa54001800b0636 0x1a450c800501a2 0xdc409981508007 0xc186800901a2)))))) (q (q (q (q (q (w 0x4409800389da 0x1bcc1fd8184800b 0x972004c295082a 0x1444a829506fe) (w 0x10a002c0d1052a 0x16ea005c2a70266 0x6e2006cb050172 0xbc40bf81b3077a)) (q (w 0x194c0f1800d0122 0x1cac38083470af6 0x24003871f0e5e 0x2c4af818506ea) (w 0xa5418d89c3007e 0x1600180d1000a 0x416981f30685 0xc002830d0052))) (q (q (w 0x49450c400389da 0xd2003c003000b 0x444080811506e6 0x106406f887d0002) (w 0xc08b800700f2 0x4011400389da 0x1c4098788800f 0x6418840098002)) (q (w 0x2ec1898053004e 0x31c0078447088a 0x7ec05f801f114e 0x542005c0010a9a) (w 0x1154256837f0b16 0xb6c2468913060a 0x2394037800b1386 0x15fc2c0860d10e6)))) (q (q (q (w 0x3600d8069020e 0xbc22a837f1049 0x3e000854d1226 0x235c04d83af0d09) (w 0x3c3098585020a 0x2c09689c305b6 0xf417685a30d9a 0x1b242a68555001a)) (q (w 0x243d289f70f0a 0x1cc43cf87ab00d2 0x34400181010036 0x98404240098002) (w 0xb9c204841d087e 0xf740b187890616 0x270c34280e7077a 0x22fc04d80af013e))) (q (q (w 0x1cc43d5871904d6 0xf22004c0d10012 0xeac04e84b10116 0x16042f5860d10e6) (w 0x1ca424287250afe 0x1b4422a858a8017 0x36394802d013a 0x21fa007c0070e5d)) (q (w 0x26c05d80910a1a 0x7c20b829d0832 0x3440fd800f1432 0x2862007c0010006) (w 0x280a003c72f000e 0x1c7c08288130016 0x2e000801b0772 0x3600088130019))))) (q (q (q (q (w 0x51404887a70ca5 0x4600080ed0282 0x280c55f854114c5 0x16dc00686c90022) (w 0x16043db860d10e6 0x12f2006c7290afe 0x1bc36483af0b46 0x41c49e803d053e)) (q (w 0x2c04d8aa3001a 0x3c4e183b9000e 0xc397801b0e3e 0x14d408080d10012) (w 0xf7c31a40078012 0x1cbc391847304ea 0x1dc1c0400b9386 0xa940b880e30ab6))) (q (q (w 0x128447980910542 0x1b3c392800910fe 0x3441a387010e52 0x1a3a006c003000e) (w 0xc2c0dd82e7083a 0xef41ee81630e46 0x26c04f80e70ce2 0x1c0400480d1001a)) (q (w 0x6c2006c007068e 0x17ac0a580ab0282 0xa9429e81710f82 0x21fc250857f0122) (w 0x2c05789110b8a 0x1c041a3800d1386 0x1c004872f0e52 0x2429a80010006)))) (q (q (w 0x16002800389da 0x114407180c705a1 0x34400a80df00de 0x48408e8101000a) (w 0x4c27680010006 0x600089368007 0xe02001c00314ed 0xc06880eb01d2)) (q (w 0x1607880038026 0xe02001c0ef0005 0xc002825d0002 0xb2) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h61 h67 h77 h95 h96 h97 h109 h117 h119 h123 h126
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2549005 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z1202,(R u109 (R u77 Z2315 77) 109),Z3764⟩,⟨(R u1 Z426 1),Z1436,(R (R Z2646 u119 119) u123 123),Z3936⟩,⟨Z724,(R u98 Z1839 98),Z2989,Z4034⟩,⟨(R Z966 u67 67),(R u109 Z2102 109),Z3464,Z4135⟩⟩,⟨⟨(R u1 Z206 1),Z1271,Z2370,Z3826⟩,⟨Z519,Z1513,Z2697,Z3958⟩,⟨Z785,(R u34 Z1923 34),Z3111,Z4054⟩,⟨(R u82 Z1012 82),Z2166,Z3559,Z4162⟩⟩,⟨⟨Z305,(R u82 Z1319 82),(R (R Z2459 u47 47) u64 64),Z3874⟩,⟨Z557,(R u34 (R u1 Z1668 1) 34),Z2859,Z3977⟩,⟨Z816,Z1989,(R u61 Z3186 61),(R Z4075 u96 96)⟩,⟨(R u18 Z1088 18),Z2226,Z3619,(R u18 Z1088 18)⟩⟩,⟨⟨(R Z348 u67 67),(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z3912⟩,⟨(R u77 Z652 77),Z1780,(R u61 Z2918 61),Z3996⟩,⟨(R u82 Z907 82),Z2042,Z3328,Z4107⟩,⟨(R (R Z1177 u95 95) u119 119),Z2258,Z3688,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1215,Z2329,Z3784⟩,⟨(R u65 Z446 65),Z1447,Z2665,Z3941⟩,⟨(R (R Z749 u31 31) u47 47),(R u117 Z1881 117),Z3001,Z4039⟩,⟨(R u18 Z974 18),Z2117,Z3489,(R Z4140 u126 126)⟩⟩,⟨⟨(R u77 (R u65 Z231 65) 77),Z1280,(R u127 Z2416 127),Z3831⟩,⟨Z528,Z1525,(R (R (R u117 Z2748 117) u119 119) u125 125),Z3962⟩,⟨Z790,(R u98 Z1943 98),(R Z3118 u123 123),Z4059⟩,⟨Z1051,(R (R Z2193 u47 47) u59 59),Z3575,(R Z4166 u126 126)⟩⟩,⟨⟨Z314,(R u82 Z1332 82),Z2482,Z3896⟩,⟨Z572,(R u98 Z1735 98),(R (R Z2881 u55 55) u64 64),Z3982⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2010 u119 119),(R Z3203 u64 64),Z4079⟩,⟨(R u82 Z1107 82),Z2231,Z3635,(R u82 Z1107 82)⟩⟩,⟨⟨Z377,Z1400,(R u98 (R u82 Z2586 82) 98),Z3918⟩,⟨(R u109 (R u77 Z657 77) 109),(R (R Z1796 u67 67) u97 97),Z2946,Z4006⟩,⟨(R u82 Z914 82),Z2052,Z3339,Z4112⟩,⟨(R (R Z1181 u95 95) u119 119),Z2265,Z3716,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1230 u96 96),Z2344,Z3791⟩,⟨(R u65 Z452 65),(R (R Z1495 u95 95) u125 125),Z2679,(R Z3946 u96 96)⟩,⟨Z777,(R u117 Z1894 117),Z3071,Z4044⟩,⟨(R u82 Z997 82),(R u34 Z2134 34),Z3496,Z4148⟩⟩,⟨⟨(R u77 (R u65 Z238 65) 77),Z1288,(R u127 (R u109 Z2424 109) 127),Z3854⟩,⟨Z532,(R (R Z1552 u96 96) u126 126),Z2767,(R Z3966 u96 96)⟩,⟨Z795,Z1955,(R Z3122 u123 123),(R Z4064 u126 126)⟩,⟨(R u117 Z1059 117),Z2211,Z3582,(R u117 Z1059 117)⟩⟩,⟨⟨Z320,(R (R Z1364 u31 31) u59 59),Z2486,Z3901⟩,⟨Z598,(R u98 Z1740 98),Z2899,Z3986⟩,⟨(R u82 (R u65 Z862 65) 82),Z2016,(R u127 Z3296 127),Z4091⟩,⟨(R u82 Z1120 82),Z2242,Z3661,(R u82 Z1120 82)⟩⟩,⟨⟨Z402,Z1412,(R (R Z2615 u55 55) u59 59),Z3924⟩,⟨(R u109 (R u77 Z664 77) 109),(R u34 Z1811 34),(R (R Z2959 u123 123) u125 125),Z4013⟩,⟨Z926,Z2056,Z3395,Z4117⟩,⟨Z1189,Z2269,Z3724,Z1189⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1262,(R u109 Z2359 109),Z3800⟩,⟨(R Z510 u66 66),Z1503,Z2690,Z3952⟩,⟨Z781,(R u34 Z1911 34),(R (R Z3096 u59 59) u64 64),(R Z4049 u126 126)⟩,⟨(R u82 Z1007 82),(R u98 Z2151 98),Z3540,(R Z4152 u126 126)⟩⟩,⟨⟨Z288,(R u18 Z1299 18),Z2435,Z3863⟩,⟨Z545,(R (R Z1630 u31 31) u64 64),(R u117 Z2783 117),Z3972⟩,⟨Z808,(R Z1980 u47 47),(R u61 Z3182 61),(R Z4070 u96 96)⟩,⟨(R u117 Z1069 117),(R Z2221 u123 123),Z3615,(R u117 Z1069 117)⟩⟩,⟨⟨Z336,(R (R Z1389 u95 95) u123 123),(R u117 Z2525 117),Z3906⟩,⟨Z617,Z1751,(R Z2908 u119 119),Z3991⟩,⟨(R u82 Z901 82),Z2025,Z3318,(R Z4101 u126 126)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2253,Z3680,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z408 1),Z1424,Z2636,Z3929⟩,⟨(R Z695 u13 13),(R u98 Z1828 98),Z2965,Z4018⟩,⟨Z950,(R Z2089 u45 45),Z3458,Z4122⟩,⟨Z1196,(R u109 (R u77 Z2306 77) 109),Z3760,Z1196⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1211,(R u109 (R u77 Z2317 77) 109),Z3765⟩,⟨(R u65 Z434 65),Z1440,Z2647,Z3938⟩,⟨(R (R Z745 u13 13) u31 31),(R u98 Z1841 98),Z2990,(R Z4035 u96 96)⟩,⟨(R Z967 u67 67),(R u109 Z2103 109),Z3465,Z4137⟩⟩,⟨⟨(R u1 Z207 1),Z1273,(R Z2381 u126 126),Z3828⟩,⟨Z522,Z1514,Z2699,Z3959⟩,⟨Z786,(R u98 Z1936 98),Z3113,Z4056⟩,⟨Z1021,Z2170,Z3560,Z4163⟩⟩,⟨⟨Z308,(R u82 Z1323 82),(R (R Z2460 u47 47) u64 64),Z3875⟩,⟨(R Z560 u67 67),(R u34 (R u1 Z1669 1) 34),Z2875,Z3978⟩,⟨Z818,(R Z2005 u119 119),(R u61 Z3187 61),(R Z4076 u96 96)⟩,⟨(R u18 Z1089 18),Z2228,Z3620,(R u18 Z1089 18)⟩⟩,⟨⟨(R Z352 u67 67),Z1394,(R u34 (R u18 Z2561 18) 34),Z3914⟩,⟨(R u109 (R u77 Z653 77) 109),Z1789,(R u61 Z2919 61),Z3999⟩,⟨(R u82 Z909 82),Z2043,Z3333,Z4108⟩,⟨(R Z1178 u119 119),Z2259,Z3697,(R Z1178 u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1218,Z2341,Z3786⟩,⟨(R u65 Z447 65),(R u61 Z1454 61),Z2670,Z3942⟩,⟨(R (R (R Z750 u13 13) u31 31) u47 47),(R u117 (R u109 Z1886 109) 117),Z3007,Z4041⟩,⟨(R u18 Z983 18),(R u34 Z2122 34),Z3491,Z4142⟩⟩,⟨⟨(R u65 Z232 65),Z1282,(R u127 Z2418 127),Z3847⟩,⟨Z529,Z1532,(R (R (R u117 Z2750 117) u119 119) u125 125),Z3963⟩,⟨Z791,(R u98 Z1944 98),(R Z3119 u123 123),Z4061⟩,⟨Z1052,(R (R Z2195 u47 47) u59 59),Z3577,(R Z4167 u126 126)⟩⟩,⟨⟨Z315,Z1341,Z2483,Z3897⟩,⟨Z588,(R u98 Z1736 98),(R (R Z2883 u55 55) u64 64),Z3983⟩,⟨(R u18 (R u1 Z838 1) 18),Z2011,(R u127 Z3251 127),Z4081⟩,⟨(R u82 Z1109 82),Z2233,Z3637,(R u82 Z1109 82)⟩⟩,⟨⟨Z378,Z1401,(R u98 (R u82 Z2587 82) 98),Z3919⟩,⟨(R u109 (R u77 Z659 77) 109),Z1799,Z2947,Z4010⟩,⟨(R u82 (R Z916 u66 66) 82),Z2053,Z3341,(R Z4113 u126 126)⟩,⟨Z1182,Z2266,Z3719,Z1182⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z1234 u96 96),Z2345,Z3792⟩,⟨(R Z483 u2 2),Z1500,Z2680,Z3947⟩,⟨Z778,(R u117 (R u109 Z1898 109) 117),(R (R Z3092 u59 59) u64 64),Z4046⟩,⟨(R u82 Z998 82),(R u34 Z2137 34),Z3517,Z4149⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1293 18),(R u127 Z2425 127),Z3858⟩,⟨Z541,Z1617,Z2768,Z3967⟩,⟨Z796,Z1958,(R u63 (R u61 Z3125 61) 63),(R Z4065 u96 96)⟩,⟨Z1063,Z2214,Z3602,Z1063⟩⟩,⟨⟨Z329,(R (R Z1366 u31 31) u59 59),Z2487,Z3902⟩,⟨Z614,(R u98 Z1742 98),Z2900,(R Z3987 u96 96)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2019,(R u127 Z3298 127),Z4095⟩,⟨(R u82 Z1121 82),Z2247,Z3665,(R u82 Z1121 82)⟩⟩,⟨⟨Z403,Z1413,(R (R Z2619 u55 55) u59 59),(R Z3925 u96 96)⟩,⟨(R u77 Z665 77),(R u34 Z1814 34),(R (R Z2960 u123 123) u125 125),Z4014⟩,⟨Z935,Z2057,Z3417,Z4118⟩,⟨Z1190,Z2271,Z3726,Z1190⟩⟩⟩,⟨⟨⟨Z194,Z1264,(R u109 Z2362 109),Z3813⟩,⟨Z512,Z1504,Z2691,Z3953⟩,⟨Z782,(R u34 Z1916 34),Z3108,(R Z4050 u96 96)⟩,⟨(R u82 Z1008 82),(R u98 Z2154 98),Z3542,Z4154⟩⟩,⟨⟨Z293,(R u18 Z1302 18),Z2446,Z3864⟩,⟨Z548,(R (R Z1631 u31 31) u64 64),(R u117 Z2789 117),Z3973⟩,⟨Z810,(R (R Z1982 u47 47) u55 55),(R u61 Z3183 61),(R Z4071 u96 96)⟩,⟨Z1070,(R Z2222 u123 123),Z3616,Z1070⟩⟩,⟨⟨Z340,(R (R Z1390 u95 95) u123 123),(R Z2538 u97 97),Z3907⟩,⟨(R u77 Z646 77),Z1763,(R Z2909 u119 119),Z3993⟩,⟨(R u82 Z902 82),Z2031,Z3324,Z4103⟩,⟨(R (R Z1153 u31 31) u55 55),Z2254,Z3683,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z414 1),Z1428,(R (R Z2641 u119 119) u123 123),Z3931⟩,⟨(R u77 Z702 77),(R u98 Z1829 98),Z2966,(R Z4019 u96 96)⟩,⟨Z952,Z2093,Z3460,(R Z4123 u126 126)⟩,⟨Z1197,(R u109 Z2307 109),Z3761,Z1197⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1212,(R u109 (R u77 Z2320 77) 109),Z3769⟩,⟨(R u65 Z440 65),(R Z1441 u96 96),Z2652,(R Z3939 u126 126)⟩,⟨(R (R (R Z747 u13 13) u31 31) u47 47),Z1852,Z2994,Z4036⟩,⟨Z970,Z2106,Z3467,Z4138⟩⟩,⟨⟨(R u1 Z213 1),Z1274,(R u127 (R u109 Z2411 109) 127),Z3829⟩,⟨Z524,Z1515,(R u117 Z2745 117),(R Z3960 u126 126)⟩,⟨Z787,(R u98 Z1937 98),Z3114,Z4057⟩,⟨Z1023,Z2179,Z3561,(R Z4164 u126 126)⟩⟩,⟨⟨Z309,(R u82 Z1325 82),Z2475,Z3881⟩,⟨(R Z564 u67 67),(R u34 Z1723 34),Z2878,Z3979⟩,⟨Z821,(R Z2008 u119 119),Z3195,(R Z4077 u96 96)⟩,⟨(R u18 Z1093 18),Z2229,Z3632,(R u18 Z1093 18)⟩⟩,⟨⟨Z353,Z1395,(R u98 (R u82 Z2577 82) 98),Z3916⟩,⟨(R u109 (R u77 Z654 77) 109),(R (R Z1794 u67 67) u97 97),Z2922,Z4000⟩,⟨(R u82 Z910 82),Z2047,Z3335,Z4110⟩,⟨(R (R Z1179 u95 95) u119 119),Z2261,Z3703,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1224,Z2342,Z3787⟩,⟨(R u77 (R u65 Z449 65) 77),(R u61 Z1456 61),Z2673,Z3944⟩,⟨(R u77 Z754 77),(R u117 (R u109 Z1892 109) 117),(R Z3016 u126 126),Z4042⟩,⟨(R u18 Z984 18),(R u34 Z2125 34),Z3493,Z4146⟩⟩,⟨⟨(R u65 Z233 65),Z1285,(R u127 (R u109 Z2420 109) 127),Z3848⟩,⟨Z530,Z1534,(R (R (R u117 Z2752 117) u119 119) u125 125),Z3964⟩,⟨Z792,(R u98 Z1948 98),(R Z3120 u123 123),Z4062⟩,⟨(R u117 Z1053 117),(R (R Z2196 u47 47) u59 59),Z3578,(R u117 Z1053 117)⟩⟩,⟨⟨Z317,Z1349,Z2484,Z3898⟩,⟨Z590,(R u98 Z1737 98),(R (R Z2884 u55 55) u64 64),Z3984⟩,⟨(R u18 (R u1 Z840 1) 18),Z2013,(R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127),Z4085⟩,⟨(R u82 Z1113 82),Z2235,Z3639,(R u82 Z1113 82)⟩⟩,⟨⟨Z400,Z1404,Z2594,Z3921⟩,⟨(R u109 (R u77 Z660 77) 109),(R u34 Z1800 34),Z2948,Z4011⟩,⟨Z917,Z2054,Z3359,Z4115⟩,⟨Z1184,Z2267,Z3721,Z1184⟩⟩⟩,⟨⟨⟨Z184,Z1235,(R u109 Z2356 109),Z3794⟩,⟨Z497,Z1501,Z2681,Z3949⟩,⟨Z779,Z1905,(R (R Z3093 u59 59) u64 64),Z4047⟩,⟨(R u82 Z999 82),(R u98 Z2145 98),Z3536,Z4150⟩⟩,⟨⟨(R Z270 u2 2),(R u18 Z1296 18),(R u127 Z2427 127),Z3860⟩,⟨Z542,(R (R Z1628 u31 31) u64 64),(R Z2776 u53 53),Z3969⟩,⟨Z797,Z1965,(R u63 (R u61 Z3128 61) 63),(R Z4067 u96 96)⟩,⟨(R u117 Z1064 117),(R Z2217 u123 123),Z3613,(R u117 Z1064 117)⟩⟩,⟨⟨Z330,(R (R Z1367 u31 31) u59 59),Z2488,(R Z3903 u96 96)⟩,⟨Z615,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2906 u119 119),(R Z3988 u96 96)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2020,(R (R Z3316 u96 96) u126 126),Z4097⟩,⟨Z1129,Z2250,Z3668,Z1129⟩⟩,⟨⟨Z404,Z1418,(R (R Z2620 u55 55) u59 59),Z3926⟩,⟨Z671,(R u98 Z1826 98),(R (R Z2961 u123 123) u125 125),(R Z4015 u126 126)⟩,⟨Z937,Z2064,Z3439,Z4120⟩,⟨Z1191,(R u109 Z2303 109),Z3756,Z1191⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z1265,(R u109 Z2364 109),Z3816⟩,⟨Z513,Z1510,Z2693,Z3954⟩,⟨Z783,(R u34 Z1917 34),Z3109,Z4051⟩,⟨(R u82 Z1009 82),(R u98 Z2157 98),Z3543,Z4156⟩⟩,⟨⟨Z300,(R u18 Z1306 18),(R (R Z2456 u47 47) u64 64),Z3866⟩,⟨Z550,(R u34 (R u1 Z1663 1) 34),Z2795,Z3974⟩,⟨Z812,(R (R Z1983 u47 47) u55 55),(R u61 Z3184 61),(R Z4072 u96 96)⟩,⟨Z1076,Z2223,Z3617,Z1076⟩⟩,⟨⟨Z341,(R Z1391 u123 123),(R u34 (R u18 Z2551 18) 34),Z3909⟩,⟨(R u109 (R u77 Z648 77) 109),Z1777,(R Z2910 u119 119),Z3994⟩,⟨(R u82 Z903 82),Z2040,Z3325,Z4105⟩,⟨(R (R Z1154 u31 31) u55 55),Z2256,Z3684,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z420 1),Z1429,(R (R Z2642 u119 119) u123 123),Z3933⟩,⟨(R u77 Z704 77),(R u98 Z1836 98),Z2977,Z4020⟩,⟨Z961,(R u109 Z2096 109),Z3462,Z4133⟩,⟨Z1199,(R u109 (R u77 Z2309 77) 109),Z3762,Z1199⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1214,(R (R u109 Z2323 109) u125 125),Z3773⟩,⟨(R u77 (R u65 Z443 65) 77),(R Z1446 u96 96),Z2653,Z3940⟩,⟨(R (R (R Z748 u13 13) u31 31) u47 47),(R (R Z1877 u45 45) u53 53),Z2995,Z4038⟩,⟨(R u18 Z972 18),(R u109 Z2109 109),Z3488,Z4139⟩⟩,⟨⟨(R u65 Z226 65),Z1277,(R u127 Z2414 127),Z3830⟩,⟨Z525,Z1516,(R (R (R u117 Z2747 117) u119 119) u125 125),Z3961⟩,⟨Z789,(R u98 Z1942 98),Z3116,Z4058⟩,⟨(R Z1048 u53 53),(R (R Z2191 u47 47) u59 59),Z3572,Z4165⟩⟩,⟨⟨Z310,(R u82 Z1329 82),Z2477,Z3895⟩,⟨Z565,(R u34 (R Z1729 u2 2) 34),(R (R Z2880 u55 55) u64 64),(R Z3980 u126 126)⟩,⟨(R Z827 u96 96),(R Z2009 u119 119),Z3196,(R (R Z4078 u96 96) u126 126)⟩,⟨(R u82 Z1103 82),Z2230,Z3633,(R u82 Z1103 82)⟩⟩,⟨⟨Z362,Z1399,(R u98 (R u82 Z2583 82) 98),(R Z3917 u126 126)⟩,⟨(R u77 Z656 77),(R (R Z1795 u67 67) u97 97),(R u61 Z2931 61),Z4004⟩,⟨(R u82 Z912 82),Z2051,Z3337,Z4111⟩,⟨(R (R Z1180 u95 95) u119 119),Z2262,Z3706,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),Z1227,Z2343,Z3789⟩,⟨(R u77 (R u65 Z450 65) 77),(R u77 Z1490 77),Z2678,Z3945⟩,⟨(R Z775 u95 95),(R u109 Z1893 109),(R Z3017 u126 126),Z4043⟩,⟨(R u18 Z985 18),(R u34 Z2132 34),Z3495,Z4147⟩⟩,⟨⟨(R u77 (R u65 Z237 65) 77),Z1286,(R u127 (R u109 Z2422 109) 127),Z3849⟩,⟨Z531,(R (R Z1548 u96 96) u126 126),Z2753,Z3965⟩,⟨Z793,(R u98 Z1950 98),(R Z3121 u123 123),Z4063⟩,⟨(R u117 Z1058 117),Z2198,Z3579,(R u117 Z1058 117)⟩⟩,⟨⟨Z318,(R (R Z1363 u31 31) u59 59),Z2485,Z3899⟩,⟨Z597,(R u98 Z1739 98),Z2898,Z3985⟩,⟨(R u82 (R u65 Z859 65) 82),Z2014,(R u127 Z3295 127),Z4087⟩,⟨(R u82 Z1115 82),Z2240,Z3641,(R u82 Z1115 82)⟩⟩,⟨⟨Z401,Z1407,Z2604,Z3923⟩,⟨(R u109 (R u77 Z663 77) 109),(R u34 Z1801 34),Z2958,Z4012⟩,⟨Z922,Z2055,Z3375,Z4116⟩,⟨Z1187,Z2268,Z3722,Z1187⟩⟩⟩,⟨⟨⟨Z185,Z1260,(R u109 Z2357 109),Z3799⟩,⟨Z498,Z1502,Z2682,Z3950⟩,⟨Z780,(R u34 Z1910 34),(R (R Z3094 u59 59) u64 64),Z4048⟩,⟨(R u82 Z1000 82),(R u98 Z2148 98),Z3539,(R Z4151 u126 126)⟩⟩,⟨⟨Z283,(R u18 Z1297 18),(R u127 Z2428 127),Z3861⟩,⟨Z544,(R (R Z1629 u31 31) u64 64),(R u117 Z2782 117),Z3970⟩,⟨Z804,(R (R Z1979 u47 47) u55 55),(R u63 (R u61 Z3137 61) 63),(R Z4068 u96 96)⟩,⟨(R u117 Z1065 117),(R Z2219 u123 123),Z3614,(R u117 Z1065 117)⟩⟩,⟨⟨Z334,Z1370,(R Z2513 u53 53),Z3904⟩,⟨Z616,Z1746,(R Z2907 u119 119),Z3989⟩,⟨(R u18 (R Z900 u2 2) 18),Z2021,Z3317,Z4099⟩,⟨Z1135,Z2252,Z3670,Z1135⟩⟩,⟨⟨Z406,Z1423,Z2624,Z3928⟩,⟨(R Z694 u13 13),(R u98 Z1827 98),(R (R Z2964 u123 123) u125 125),(R Z4016 u126 126)⟩,⟨Z948,Z2068,Z3452,Z4121⟩,⟨Z1192,(R u109 Z2304 109),Z3758,Z1192⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z1268,Z2368,Z3823⟩,⟨Z518,Z1512,Z2696,Z3957⟩,⟨Z784,(R u34 Z1918 34),Z3110,Z4053⟩,⟨(R u82 Z1011 82),(R u98 Z2160 98),Z3553,(R Z4157 u126 126)⟩⟩,⟨⟨Z302,(R u82 Z1316 82),(R (R Z2458 u47 47) u64 64),Z3868⟩,⟨Z554,(R u34 (R u1 Z1666 1) 34),(R Z2805 u126 126),Z3975⟩,⟨Z814,(R (R Z1984 u47 47) u55 55),(R u61 Z3185 61),(R Z4073 u96 96)⟩,⟨(R u18 Z1081 18),Z2224,Z3618,(R u18 Z1081 18)⟩⟩,⟨⟨Z342,(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z3911⟩,⟨(R u109 (R u77 Z651 77) 109),Z1778,Z2912,Z3995⟩,⟨(R u82 Z906 82),Z2041,Z3327,Z4106⟩,⟨(R (R Z1155 u31 31) u55 55),Z2257,Z3686,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z421 1),Z1430,(R (R Z2645 u119 119) u123 123),Z3934⟩,⟨Z723,(R u98 Z1837 98),Z2978,(R Z4033 u126 126)⟩,⟨(R Z964 u67 67),Z2100,Z3463,Z4134⟩,⟨Z1200,(R u109 Z2313 109),Z3763,Z1200⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

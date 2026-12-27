import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2567623 : Store4 := (node (node (node (node (node (lf 548871) (lf 133603213615283) (lf 120960977617098) (lf 133051511095326)) (node (lf 30238650343447) (lf 1548349) (lf 66528037642343) (lf 14362124374)) (node (lf 87421510402190) (lf 7047094345) (lf 66528306159669) (lf 87421510402190)) (node (lf 58827026554891) (lf 14027399313) (lf 3252619) (lf 58827026554891))) (node (node (lf 112711552868493) (lf 16443187381) (lf 995415378645057692) (lf 11677769774)) (node (lf 101715094462601) (lf 516155) (lf 130307900137643) (lf 15704342629)) (node (lf 10805829785) (lf 129207314784459) (lf 1007675) (lf 10805829785)) (node (lf 11879686315) (lf 5973385299) (lf 133050571571216) (lf 11879686315))) (node (node (lf 1187857) (lf 101167352037526) (lf 1712289) (lf 12214730806)) (node (lf 10671595675) (lf 34088887451680) (lf 7584211023) (lf 10671595675)) (node (lf 1876141) (lf 14832771277) (lf 1007679) (lf 1876141)) (node (lf 4058562945784431820814) (lf 1761367) (lf 10201464856) (lf 4058562945784431820814))) (node (node (lf 1728661) (lf 101717040758936) (lf 1908965) (lf 14630469699)) (node (lf 121506572181645) (lf 125358554317000) (lf 508967238280806448) (lf 121506572181645)) (node (lf 126456052383911) (lf 114363102478534) (lf 3326251) (lf 126456052383911)) (node (lf 7583703085) (lf 66526426882073) (lf 10469900316) (lf 7583703085)))) (node (node (node (lf 4765048839) (lf 16308953267) (lf 1810525) (lf 548899)) (node (lf 10671562903) (lf 499771) (lf 128108407095464) (lf 14362214486)) (node (lf 2214846493) (lf 13490512009) (lf 134706416615604) (lf 2214846493)) (node (lf 102816082665643) (lf 63228026216531) (lf 85771570872336) (lf 102816082665643))) (node (node (lf 25840603766799) (lf 9002857885867424759956) (lf 6376054863) (lf 11677859886)) (node (lf 119309428007049) (lf 4228341815) (lf 129758144315562) (lf 16242221170)) (node (lf 10805813393) (lf 128657491853515) (lf 8255266907) (lf 10805813393)) (node (lf 12685025453) (lf 7852499029) (lf 10200834072) (lf 12685025453))) (node (node (lf 97316511015049) (lf 3825655833) (lf 106993846205060452603936802) (lf 113262180548666)) (node (lf 14698127515) (lf 581699) (lf 7449960495) (lf 14698127515)) (node (lf 30239724216359) (lf 14832738445) (lf 67077592039486) (lf 30239724216359)) (node (lf 96218744414351) (lf 423386749323591702) (lf 10469269532) (lf 96218744414351))) (node (node (lf 1466523) (lf 4501284810151336230938) (lf 61029808365639) (lf 917571)) (node (lf 8117414157133615939732) (lf 98530627489893313900199942) (lf 549502933931933778) (lf 8117414157133615939732)) (node (lf 12416524455) (lf 1712209) (lf 3293509) (lf 12416524455)) (node (lf 97318524526737) (lf 14564384969) (lf 95668115193886) (lf 97318524526737)))) (node (node (node (lf 109962438312073) (lf 4094107701) (lf 6241755165) (lf 917539)) (node (lf 118208171548823) (lf 499757) (lf 59930565173323) (lf 15369715802)) (node (lf 18143888220177) (lf 15638143177) (lf 66527500640313) (lf 18143888220177)) (node (lf 102266259734699) (lf 133605361361107) (lf 102264245534736) (lf 102266259734699))) (node (node (lf 96217938927759) (lf 279253966913847318) (lf 1810649) (lf 12214362166)) (node (lf 7969822186296669536392) (lf 4228309023) (lf 7584194637) (lf 133056342933606)) (node (lf 417827) (lf 6241755211) (lf 8255283261) (lf 417827)) (node (lf 15906349229) (lf 14295916693) (lf 10201096216) (lf 15906349229))) (node (node (lf 6493974569610265067656) (lf 8120639541) (lf 128658297356515) (lf 15369453626)) (node (lf 120409073901723) (lf 598083) (lf 110620845065368920025317422) (lf 120409073901723)) (node (lf 88858040197222780681601030) (lf 4058707078566841499718) (lf 3195173) (lf 88858040197222780681601030)) (node (lf 96218677297294) (lf 119311441649815) (lf 10469531676) (lf 96218677297294))) (node (node (lf 10537345173) (lf 103916399648923) (lf 495452590436827174) (lf 119860592590926)) (node (lf 1302559) (lf 127008023109831) (lf 134706483716307) (lf 1302559)) (node (lf 11879653513) (lf 62127843418129) (lf 3342681) (lf 11879653513)) (node (lf 1466419) (lf 14564270233) (lf 113260301500446) (lf 1466419)))) (node (node (node (lf 5033517067) (lf 12685058227) (lf 121510733455517) (lf 11677491246)) (node (lf 14429905047) (lf 103916332548268) (lf 4501501009324950700074) (lf 133055537627226)) (node (lf 88521357631641) (lf 1663051) (lf 66527433523256) (lf 88521357631641)) (node (lf 3288703019) (lf 14698602707) (lf 15369109520) (lf 3288703019))) (node (node (lf 95668115996815) (lf 101717107859607) (lf 1810593) (lf 12214640694)) (node (lf 32437673631771) (lf 4094107681) (lf 130307833233580) (lf 15704457322)) (node (lf 1417385) (lf 14027432139) (lf 67077994676284) (lf 1417385)) (node (lf 61026184060967) (lf 16443482325) (lf 10201374744) (lf 61026184060967))) (node (node (lf 7674638256168252833928) (lf 101717107974297) (lf 860261) (lf 133053390143546)) (node (lf 103914386186389) (lf 1745097) (lf 62129722695729) (lf 103914386186389)) (node (lf 127005875314855) (lf 114912858300615) (lf 3162407) (lf 127005875314855)) (node (lf 62125695688745) (lf 118211594469526) (lf 10469810204) (lf 62125695688745))) (node (node (lf 99516339658901) (lf 103366643826858) (lf 1044962122311188646) (lf 13825343566)) (node (lf 88521357582479) (lf 126458200178887) (lf 1099011914909499570) (lf 88521357582479)) (node (lf 15637749897) (lf 14027448521) (lf 3342691) (lf 15637749897)) (node (lf 102816619602099) (lf 4501428942933745811482) (lf 15369224222) (lf 102816619602099))))) (node (node (node (node (lf 548875) (lf 16308936883) (lf 120960977617050) (lf 10604183582)) (node (lf 47830836387863) (lf 4094124085) (lf 66528037642313) (lf 15369683030)) (node (lf 1318945) (lf 14027399367) (lf 8121131093) (lf 1318945)) (node (lf 90067113590792198824411146) (lf 941365585509941392) (lf 3187075) (lf 90067113590792198824411146))) (node (node (lf 112161729937549) (lf 12685058197) (lf 6376087639) (lf 15369355310)) (node (lf 119307280507017) (lf 516151) (lf 129207851638955) (lf 15705350250)) (node (lf 10805829777) (lf 129207314800843) (lf 8255332459) (lf 10805829777)) (node (lf 12684992683) (lf 6241820755) (lf 9664659472) (lf 12684992683))) (node (node (lf 79724190736521) (lf 100617260679318) (lf 120960776274080) (lf 133053121708086)) (node (lf 102815008792731) (lf 34088887386144) (lf 7584210991) (lf 102815008792731)) (node (lf 1876149) (lf 15906513101) (lf 909407) (lf 1876149)) (node (lf 4058562945234340462606) (lf 52232775721031) (lf 133051108442136) (lf 4058562945234340462606))) (node (node (lf 1269911) (lf 101716906541208) (lf 1941733) (lf 827459)) (node (lf 121508719730829) (lf 1630279) (lf 508967238012370992) (lf 121508719730829)) (node (lf 1384489) (lf 114363102478478) (lf 3162419) (lf 1384489)) (node (lf 3288670225) (lf 12691760790363645214744) (lf 133051376877596) (lf 3288670225)))) (node (node (node (lf 92919001391241) (lf 16308986035) (lf 6241869909) (lf 14362001443)) (node (lf 12282175639) (lf 4094124085) (lf 1925227) (lf 133055269191766)) (node (lf 18144022437905) (lf 14564335817) (lf 134705476960436) (lf 18144022437905)) (node (lf 129204361732267) (lf 120410953392339) (lf 86871082516496) (lf 129204361732267))) (node (node (lf 43432789811215) (lf 1499191) (lf 6376054815) (lf 133052584837166)) (node (lf 6789122479188201341064) (lf 4228341807) (lf 129207784521898) (lf 1876088)) (node (lf 10805780625) (lf 128657491869899) (lf 8255266875) (lf 10805780625)) (node (lf 11879686285) (lf 14564368595) (lf 95667712540696) (lf 11879686285))) (node (node (lf 114908697059465) (lf 8120639543) (lf 106994141352965631956762658) (lf 117660227125306)) (node (lf 120409073885339) (lf 614467) (lf 7449927759) (lf 120409073885339)) (node (lf 30239724199943) (lf 15906480269) (lf 3162371) (lf 30239724199943)) (node (lf 96768768688294) (lf 423386749323493398) (lf 95667980976156) (lf 96768768688294))) (node (node (lf 1728667) (lf 4501284810151336165402) (lf 495453140528414790) (lf 16241279043)) (node (lf 8117414157133615939724) (lf 118211393167559) (lf 549502933931933746) (lf 8117414157133615939724)) (node (lf 11342766217) (lf 62127843434573) (lf 3342661) (lf 11342766217)) (node (lf 97318524493969) (lf 14564384921) (lf 100066161770526) (lf 97318524493969)))) (node (node (node (lf 2885787659) (lf 7852204085) (lf 14832853205) (lf 16241279011)) (node (lf 118209782161559) (lf 499741) (lf 61030076801099) (lf 126458467762266)) (node (lf 2214830105) (lf 14564270217) (lf 66528238960728) (lf 2214830105)) (node (lf 128654538801323) (lf 14698586323) (lf 113259361976336) (lf 128654538801323))) (node (node (lf 113810124972175) (lf 279253416822489110) (lf 14832836769) (lf 113261912113206)) (node (lf 7969822190145161576584) (lf 4228243487) (lf 7584194605) (lf 15436021862)) (node (lf 811043) (lf 6241787981) (lf 7852630077) (lf 811043)) (node (lf 15906218125) (lf 14832836821) (lf 113259898847256) (lf 15906218125))) (node (node (lf 7674566190327676371080) (lf 3825541145) (lf 133056343867619) (lf 126456320278586)) (node (lf 14698373275) (lf 630851) (lf 62129856946225) (lf 14698373275)) (node (lf 88859811084653856798556166) (lf 4058707078566841499662) (lf 3227941) (lf 88859811084653856798556166)) (node (lf 1450033) (lf 118761685926086) (lf 113260167282716) (lf 1450033))) (node (node (lf 12147957909) (lf 103916399583387) (lf 127008828350631) (lf 15369617486)) (node (lf 17044242358287) (lf 117661570236615) (lf 134156727894226) (lf 17044242358287)) (node (lf 15637815465) (lf 12396576851988690042896) (lf 3318163) (lf 15637815465)) (node (lf 63225878454323) (lf 52233044189259) (lf 117658348077086) (lf 63225878454323)))) (node (node (node (lf 42333143965709) (lf 16443154611) (lf 121510733389981) (lf 113261375242286)) (node (lf 118209782210711) (lf 103916332548252) (lf 4501501009324950503466) (lf 14630715482)) (node (lf 88521357631633) (lf 58829979639883) (lf 1007731) (lf 88521357631633)) (node (lf 3020251149) (lf 16309215443) (lf 126453501706256) (lf 3020251149))) (node (node (lf 113260302041231) (lf 828762948696850582) (lf 1777873) (lf 15369420854)) (node (lf 50029859676187) (lf 4094042145) (lf 130307430383788) (lf 16241279088)) (node (lf 1482921) (lf 14832738507) (lf 67077457805372) (lf 1482921)) (node (lf 61026049810471) (lf 14832803989) (lf 15369175064) (lf 61026049810471))) (node (node (lf 1237141) (lf 101717107875993) (lf 893029) (lf 12483231802)) (node (lf 121506572230797) (lf 1876169) (lf 62129722499121) (lf 121506572230797)) (node (lf 127005875364007) (lf 114912858300559) (lf 3211559) (lf 127005875364007)) (node (lf 3288719377) (lf 1777753) (lf 15369207836) (lf 3288719377))) (node (node (lf 117108525703317) (lf 103366643826842) (lf 127558852591782) (lf 133054732320846)) (node (lf 87971601793174) (lf 1646665) (lf 133605831098546) (lf 87971601793174)) (node (lf 1400875) (lf 114912858284177) (lf 3244397) (lf 1400875)) (node (lf 12282405043) (lf 4501428942383386017818) (lf 126454441230366) (lf 12282405043))))) (node (node (node (node (lf 1161964990027087878) (lf 12550856883) (lf 120960977551514) (lf 11677319203)) (node (lf 47832447000599) (lf 4094124077) (lf 66528037642281) (lf 126458199326806)) (node (lf 18144022470681) (lf 14564270279) (lf 8121131061) (lf 18144022470681)) (node (lf 90068884478223274941366282) (lf 1728595) (lf 3219847) (lf 90068884478223274941366282))) (node (node (lf 112161730035853) (lf 16443220149) (lf 6376087631) (lf 126455514972206)) (node (lf 119307280490633) (lf 516143) (lf 129758144512202) (lf 917605)) (node (lf 88521223381137) (lf 119860593524939) (lf 8255332443) (lf 88521223381137)) (node (lf 11611234445) (lf 6241853525) (lf 85772107743256) (lf 11611234445))) (node (node (lf 97316511015053) (lf 1515577) (lf 1859683) (lf 12214796342)) (node (lf 120407194837147) (lf 34088618950688) (lf 7449960551) (lf 120407194837147)) (node (lf 125356406571176) (lf 14027432077) (lf 909375) (lf 125356406571176)) (node (lf 97318524510375) (lf 52232641470487) (lf 10201530392) (lf 97318524510375))) (node (node (lf 1466519) (lf 1531963) (lf 2007269) (lf 15435874371)) (node (lf 6936696433977169445004) (lf 56630151028807) (lf 1990771) (lf 6936696433977169445004)) (node (lf 3825606697) (lf 114363102445710) (lf 3350935) (lf 3825606697)) (node (lf 7583703081) (lf 14564384981) (lf 10469965852) (lf 7583703081)))) (node (node (node (lf 110511187435657) (lf 1089973376620331187) (lf 6241869853) (lf 14630469667)) (node (lf 14429659287) (lf 4094124061) (lf 61030211084363) (lf 14362280022)) (node (lf 2214846489) (lf 15638077641) (lf 66528306077785) (lf 2214846489)) (node (lf 129205167038635) (lf 133605092925651) (lf 95667175669776) (lf 129205167038635))) (node (node (lf 43433863553039) (lf 279253966913945638) (lf 6375989279) (lf 11677925422)) (node (lf 7969714099905612644488) (lf 4228341791) (lf 1941613) (lf 128658296356966)) (node (lf 319523) (lf 1679437) (lf 8255135803) (lf 319523)) (node (lf 15906250925) (lf 14832804051) (lf 100065759117336) (lf 15906250925))) (node (node (lf 114908697043081) (lf 66524279136281) (lf 106994141370980030466244642) (lf 119859250413626)) (node (lf 12550660251) (lf 680003) (lf 7449927727) (lf 12550660251)) (node (lf 56628540203047) (lf 8707854109071898132620) (lf 3350935) (lf 56628540203047)) (node (lf 96768768688270) (lf 423386199232135190) (lf 100066027552796) (lf 96768768688270))) (node (node (lf 1728691) (lf 4501284809600976371738) (lf 495453140528414758) (lf 983107)) (node (lf 8117414155484147122316) (lf 127007486189767) (lf 549502933931802674) (lf 8117414155484147122316)) (node (lf 15637749927) (lf 62127843434569) (lf 3342663) (lf 15637749927)) (node (lf 97318457409704) (lf 119311441666201) (lf 102265185058846) (lf 97318457409704)))) (node (node (node (lf 2885804043) (lf 7852236853) (lf 14832853197) (lf 100067235512366)) (node (lf 12282224791) (lf 103916399665309) (lf 61030076604459) (lf 128657491050586)) (node (lf 2214830097) (lf 15638012041) (lf 66528238960696) (lf 2214830097)) (node (lf 128655344107691) (lf 16309199059) (lf 117657408552976) (lf 128655344107691))) (node (node (lf 113811198713999) (lf 101717107957927) (lf 1810641) (lf 117659958689846)) (node (lf 7969822190145161560200) (lf 4228259873) (lf 110016382146554406048989228) (lf 15704391786)) (node (lf 434221) (lf 7315628109) (lf 67077994807388) (lf 434221)) (node (lf 1433647) (lf 16443449557) (lf 117657945423896) (lf 1433647))) (node (node (lf 7674638256168252850316) (lf 8120639529) (lf 133056612303075) (lf 128655343566906)) (node (lf 981886983952629915) (lf 11953940565911115726914) (lf 62129856913457) (lf 981886983952629915)) (node (lf 100617059377319) (lf 4058707078566841466894) (lf 3309861) (lf 100617059377319)) (node (lf 3288719405) (lf 118761685926038) (lf 117658213859356) (lf 3288719405))) (node (node (lf 12147990677) (lf 102816351084699) (lf 127558852821190) (lf 126457662455886)) (node (lf 88521357615255) (lf 126457663258823) (lf 134156727894194) (lf 88521357615255)) (node (lf 12416524425) (lf 14027448525) (lf 3162467) (lf 12416524425)) (node (lf 63225878470707) (lf 4501428942933745877066) (lf 119857371365406) (lf 63225878470707)))) (node (node (node (lf 95118293082253) (lf 12685090997) (lf 14832803997) (lf 117659421818926)) (node (lf 1253401) (lf 103916332482716) (lf 4501501008774590709802) (lf 15435874405)) (node (lf 10805829789) (lf 120410416455883) (lf 1007723) (lf 10805829789)) (node (lf 4094042157) (lf 16309248211) (lf 128652524994576) (lf 4094042157))) (node (node (lf 113261375783055) (lf 101167352135846) (lf 14564335777) (lf 126456051843126)) (node (lf 50031738724379) (lf 3825606689) (lf 7584211051) (lf 983152)) (node (lf 1876137) (lf 15906480331) (lf 1007727) (lf 1876137)) (node (lf 4058562945784431853606) (lf 16443416725) (lf 126454038577176) (lf 4058562945784431853606))) (node (node (lf 1269909) (lf 101717040857256) (lf 958565) (lf 13825065027)) (node (lf 121508719730843) (lf 1745101) (lf 508967238281003088) (lf 121508719730843)) (node (lf 100067236446375) (lf 114912858267791) (lf 3162411) (lf 100067236446375)) (node (lf 7583703087) (lf 66526426882133) (lf 126454307012636) (lf 7583703087))) (node (node (lf 954862087519273109) (lf 103366643761306) (lf 127008761233574) (lf 13825409102)) (node (lf 87971601793166) (lf 5973286983) (lf 2007157) (lf 87971601793166)) (node (lf 58827026571307) (lf 14027448465) (lf 3342701) (lf 58827026571307)) (node (lf 133602945179827) (lf 121510733439179) (lf 128653464518686) (lf 133602945179827))))) (node (node (node (node (lf 2617434119) (lf 133603213631667) (lf 120410617757850) (lf 12482723875)) (node (lf 47832447049751) (lf 4094124061) (lf 128108541542568) (lf 128657222615126)) (node (lf 18144022470673) (lf 15638012103) (lf 134706483601589) (lf 18144022470673)) (node (lf 90068884532266470469812234) (lf 50033618231379) (lf 83572547584016) (lf 90068884532266470469812234))) (node (node (lf 1171471) (lf 16443154581) (lf 6376087583) (lf 128654538260526)) (node (lf 119309428007061) (lf 516127) (lf 129758144512170) (lf 1876080)) (node (lf 10805813401) (lf 128656686547147) (lf 8255332411) (lf 10805813401)) (node (lf 15906218155) (lf 7852466261) (lf 86871619387416) (lf 15906218155))) (node (node (lf 114908697059469) (lf 3825655861) (lf 63229100089443) (lf 12482797626)) (node (lf 12550643867) (lf 32989107322912) (lf 7449960527) (lf 12550643867)) (node (lf 1368103) (lf 15906611405) (lf 778303) (lf 1368103)) (node (lf 97318524510351) (lf 423386749323591750) (lf 86871887822876) (lf 97318524510351))) (node (node (lf 1728663) (lf 4501284810151336230954) (lf 1892455) (lf 15704342595)) (node (lf 8117288054694580748428) (lf 56630687948871) (lf 64329148424243) (lf 8117288054694580748428)) (node (lf 11879653543) (lf 113813011087502) (lf 3178821) (lf 11879653543)) (node (lf 7583703057) (lf 119311441764505) (lf 10603487262) (lf 7583703057)))) (node (node (node (lf 109962438246537) (lf 3825639475) (lf 6241820701) (lf 15704342563)) (node (lf 100615985504407) (lf 499765) (lf 61030211084331) (lf 14630559834)) (node (lf 2214846481) (lf 14027399305) (lf 66528306077753) (lf 2214846481)) (node (lf 129205167055019) (lf 14430150867) (lf 100065222246416) (lf 129205167055019))) (node (node (lf 43433863667727) (lf 279253966913945622) (lf 14832836817) (lf 102266795671606)) (node (lf 7969822190145161576596) (lf 4228309039) (lf 7584194667) (lf 15435956326)) (node (lf 352291) (lf 5436448843) (lf 8255348797) (lf 352291)) (node (lf 12684992653) (lf 16443416787) (lf 102264782405656) (lf 12684992653))) (node (node (lf 114910844559497) (lf 3825639449) (lf 133606435250403) (lf 12483076154)) (node (lf 14698143899) (lf 811075) (lf 7449731119) (lf 14698143899)) (node (lf 56628540137479) (lf 1695823) (lf 3178789) (lf 56628540137479)) (node (lf 96768768655502) (lf 119311441748167) (lf 102265050841116) (lf 96768768655502))) (node (node (lf 945853788618670228) (lf 103916399648939) (lf 495453140528185382) (lf 117661569302606)) (node (lf 8117414157133615890572) (lf 127008023060679) (lf 549502383035138098) (lf 8117414157133615890572)) (node (lf 12416589993) (lf 62127843434513) (lf 3244369) (lf 12416589993)) (node (lf 97318323159184) (lf 14564368537) (lf 10603749406) (lf 97318323159184)))) (node (node (node (lf 2885902347) (lf 12416622771) (lf 14832853149) (lf 102266258800686)) (node (lf 14429708439) (lf 103916399599773) (lf 4501501009324950700106) (lf 14630649946)) (node (lf 2214797329) (lf 8560262142083443769480) (lf 66528238829624) (lf 2214797329)) (node (lf 1417261) (lf 133605361377491) (lf 119856431841296) (lf 1417261))) (node (node (lf 113811198828687) (lf 101717107957911) (lf 14832771233) (lf 119858981978166)) (node (lf 1269787) (lf 4094107697) (lf 130307900154029) (lf 133056611369066)) (node (lf 10773348927599370633250) (lf 7315496973) (lf 67077994807356) (lf 10773348927599370633250)) (node (lf 61026184060971) (lf 14564368533) (lf 119856968712216) (lf 61026184060971))) (node (node (lf 7674638256168252850312) (lf 8120639513) (lf 827491) (lf 12483166266)) (node (lf 3394471143134332141580) (lf 1679561) (lf 62129722695761) (lf 3394471143134332141580)) (node (lf 127005338443943) (lf 4058707078016750108686) (lf 3326245) (lf 127005338443943)) (node (lf 3288719401) (lf 118761685827734) (lf 119857237147676) (lf 3288719401))) (node (node (lf 14295474325) (lf 846779546229620890) (lf 127558852821158) (lf 128656685744206)) (node (lf 88521357615247) (lf 126458200129735) (lf 134156727763122) (lf 88521357615247)) (node (lf 15637881001) (lf 114912858316945) (lf 3309923) (lf 15637881001)) (node (lf 11289920813158069854242) (lf 4501428942933745877018) (lf 10604027934) (lf 11289920813158069854242)))) (node (node (node (lf 112710479126669) (lf 12416622741) (lf 14832738461) (lf 119858445107246)) (node (lf 101715094462613) (lf 103915929829532) (lf 130307900334283) (lf 15436914790)) (node (lf 88521357598865) (lf 129206509478091) (lf 1007707) (lf 88521357598865)) (node (lf 7315267629) (lf 1089990970954121427) (lf 9664593936) (lf 7315267629))) (node (node (lf 113261375897743) (lf 101167352135830) (lf 1777825) (lf 128655075131446)) (node (lf 50031738740763) (lf 34088887451696) (lf 7584211047) (lf 16241328242)) (node (lf 1482925) (lf 13758980237) (lf 1007711) (lf 1482925)) (node (lf 4058562945784431853582) (lf 9003002018649834406036) (lf 128653061865496) (lf 4058562945784431853582))) (node (node (lf 1466517) (lf 101717040857240) (lf 1876195) (lf 14362001475)) (node (lf 103914654638229) (lf 1876173) (lf 508967238281003056) (lf 103914654638229)) (node (lf 126455515512999) (lf 113813078204559) (lf 3244331) (lf 126455515512999)) (node (lf 62125695688721) (lf 66526426882121) (lf 128653330300956) (lf 62125695688721))) (node (node (lf 1237015) (lf 102816283967642) (lf 1908841) (lf 119861129461846)) (node (lf 87971601760398) (lf 5973352521) (lf 8121131123) (lf 87971601760398)) (node (lf 58827831894059) (lf 14027432081) (lf 3244399) (lf 58827831894059)) (node (lf 12550840499) (lf 121510733373595) (lf 10604118046) (lf 12550840499))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1632360c39707a5 0x19d2361c1e703ba 0x166a362c4bf0982 0x12fc2618625006a) (w 0x1b2618582e08d8f 0x1b2e1b3830306c5 0x1892366c6c309c5 0x18a2367c6af0986)) (q (w 0x1b3e36784bf099a 0x11c2368c1db0589 0x18c13d46d3829a 0x1b5e1bb83628dab) (w 0x79c16246d9806a 0x1b7605b827a8db7 0x11d236fc24b0a29 0xfb417046e1889e))) (q (q (w 0x1b9624085128dc7 0x1b9e15282a30c29 0x1522374c2570589 0x92c11646eb8a5a) (w 0x51c23646ed8546 0x1bc619184008ddf 0x1222379c245047d 0xce436446f582da)) (q (w 0xb8237cc3650def 0x8fa1bdc37706f6 0x90a37dc08b0412 0x82427d86fd88e6) (w 0x1c0617183c68dff 0x8fa381c18f03a1 0x7741624705840e 0x1c2614385e08e0f)))) (q (q (q (w 0x1c2e07f806301f9 0x1c3610580cd04f5 0x1c3e2f4818f0bd9 0x90a388c2450a2d) (w 0x1932389c471028e 0x18ba38ac5290a56 0x1aba38bc2a10546 0x100a38cc4bd098a)) (q (w 0x1be41b3471b819e 0x11ec0bb823c8df3 0x1204366471d82b2 0x1c7e0bf81be8d9b) (w 0x1c8615282a10c2d 0x3fa391c37d06c9 0x160c2b147258246 0x7de09b81f70a9e))) (q (q (w 0xafa2b1c09b0201 0x88428547278512 0x141414585368e53 0x76424284de8517) (w 0x1cae240846e83b3 0x1b72396c4810a31 0x56c23b46dd8502 0x1cc615382c28e5f)) (q (w 0x3ec04780910c69 0x1cd601b80fc8e67 0x1cde30a80370c65 0x17d239cc2a10585) (w 0x147c326473b8846 0x31c064864c8e7b 0xb542a6856a8e7f 0xde417047418aae))))) (q (q (q (q (w 0x1d1617883608e87 0x1b8a3a1c4150e85 0xdc33846e387ce 0x10a433f47478c3e) (w 0xdd41704749884a 0x17c4215866e8e97 0x10b421485f28e9b 0x108c31b474d8e9a)) (q (w 0x33c33f474f8c6a 0x1a323a8c4250852 0x90a3a9c6350496 0x146c29c475582b6) (w 0x1d6634181448eaf 0x1d6e2ff84c10be1 0x153609b854d0aad 0x155e13e806904f1))) (q (q (w 0xa8c2f5475d8312 0x1d8604480fa8ebf 0x119427a4763819a 0x1d9e06881008ecb) (w 0x72a3b4c39907a9 0x63c254476b831e 0x1dbe01b81008edb 0x129a3b8c09701f5)) (q (w 0xdc2d94773889e 0x33c07d47758b56 0x1de622784fa8eef 0x18723bdc38907ed) (w 0xd923bec5e90856 0x10ac341477f8072 0x14b434a47818bf2 0x185a38ac7150caa)))) (q (q (q (w 0x17b23c1c5e9055a 0xaae3c182b30556 0x1e0e30d842d0bd1 0x19fa39dc73b0be5) (w 0x1cee39d842b084e 0x1e162ff84bd0bf9 0x17f23c3c15b03a1 0x15223c4c5f1098e)) (q (w 0xa4c2e5478b8a36 0xa9c15285e88f1b 0x180c213869a8f1f 0x180c216867c8f23) (w 0x180c215868c8f27 0x1e5e15382c48f2b 0x1e6630084470bf9 0x1e6e22f846509e5))) (q (q (w 0xf523cec2b30381 0xf9e1f3879f871e 0x1e8626284bf0d69 0x22c3d1c205047d) (w 0x1ad426486288f4b 0x130c25e86268f4f 0x13fc28b47a78f4e 0x1eae04282308f53)) (q (w 0x97a3d6c2930581 0x1b4212fc2610276 0xf8428b42618a8e 0x1ec60fa82688f5f) (w 0x12bc3d9c48109b9 0x4e409f825c8f6b 0x18dc0a686928f6f 0x1eee25785348f73)))))) (q (q (q (q (q (w 0x1ed23dec1f509d5 0x87413d47bf8a86 0x160c2a547c1842e 0x4dc002854f0a97) (w 0x14520bec17d0302 0x13fc301418188fe 0x13b41e2822e8f87 0x3a1e2c5470a7e)) (q (w 0x92c35c43138626 0x1f1e0f8823a8f8b 0xbda3e4c28d0ead 0x12bc29d47cb8606) (w 0x1f3e27f84ec8f9b 0xd8a3e8c2490461 0x6523e5c3670f96 0x74c16147d38342))) (q (q (w 0x1f5e14082c08fab 0x17123ecc1470461 0x12723edc2490496 0x92c30a449d888e) (w 0x1f7e06884028fbb 0x169a3f0c24d0a2d 0x5340e147e3849a 0x1f9e20485348fcb)) (q (w 0x114a3f4c28d0a71 0x13fc1e2445388be 0x1fae12582c4878b 0x7323f6c2870581) (w 0x7d411647ef831e 0x1fce0fa84ee8fe3 0x1fd60698399080d 0x7023fbc06701f5)))) (q (q (q (w 0x20411747f9829a 0x1ff606984028ff7 0x1ffe0d181a90399 0x126a400c1670399) (w 0xe44200480382fe 0x201e0f8822c900b 0x101a3a1c4130e85 0x151c36d48098646)) (q (w 0x18a40ed859e8db7 0x20360da81dd1017 0x1452405c6c31015 0x1ac202480f89fa) (w 0x1382409c4011023 0x10e43fb48158d86 0x33c40bc405080e 0x87c1db807c9033))) (q (q (w 0xf94170407d80de 0x87e1ec83d505d6 0xf641ea830505e9 0xfa417583d6876f) (w 0x207603583d89037 0x138240fc397080d 0x10cc1ea4821895e 0x208e21f80fa8867)) (q (w 0x20960af8169047d 0x1012413c2f106cd 0x10541704829882a 0x20b620a84009057) (w 0xb82417c4810a29 0xdc1b148318766 0x20d622080fe9067 0x20de201806307a9))))) (q (q (q (q (w 0xf52219c4330805 0x4fc0f74839860a 0xf941f482e083df 0x20f603583d49077) (w 0x98a41fc4ff09d1 0xcec20148418272 0x211641d83d69087 0x20aa423c3ad05c1)) (q (w 0x13fc28a48498826 0x213603580fa9097 0x213e218843907aa 0x11b2428c35d01fd) (w 0x7c413f4853829a 0x215e21c80fc90ab 0xf4a42cc1f509d9 0x120426f485b86b2))) (q (q (w 0x217e222849690bb 0x11da430c4af09b9 0xde43a5486382ba 0x219641282428e97) (w 0x219e04a80fb00d2 0x21a633984250d21 0xb54002854b0acd 0x152e2408852800b)) (q (w 0x1a6a429c2250a15 0x152a435c67d084a 0x1094319454b8a86 0x10942db486d8c6e) (w 0x111427a486f8b66 0x21ce103824290e3 0x1d2433884230cdd 0x1a0c214867290eb)))) (q (q (q (w 0x21e6103827e90ef 0x14e23a0c741026d 0x10a42c9487b89fa 0x10a430e487d8b2a) (w 0x10a433c487f8c36 0x108c32648818d12 0x151c16248838c96 0x1a142118692910b)) (q (w 0x1874211861e910f 0x16d421185b69113 0x2236206853a9117 0x223e34484230d2d) (w 0xf52228c45f08a1 0xee42794891872e 0x22561c884031127 0xd8244bc1210ec5))) (q (q (w 0x186c3a588998646 0x188c227862505ce 0x20e41ec489b85c6 0x210e42184069073) (w 0x114a44ec20709f5 0x7ec11f489f88e6 0xab414482689143 0x228e1938400855b)) (q (w 0x1522452c0d104f5 0x128c13f48a78dce 0x22ae06884071153 0x147425e84af092d) (w 0x22be1848010915b 0xfea002c3870009 0xe1e2a484e90926 0x124e1f883ef05c1))))))) (q (q (q (q (q (q (w 0x22c610d822504f1 0x41e2c381070b49 0xf62008c01100b1 0x20040e848b385e2) (w 0x22d626785489003 0x22de0d380c70321 0x13a422284a50956 0x1af420684ff0bc2)) (q (w 0xfdc3d384c30632 0x2dc292854907f6 0x172a45cc2a70712 0x103425284ab116e) (w 0xfec1fb84450632 0x14941c3862709d2 0x22e431684ff016e 0x14621c3c2a70712))) (q (q (w 0x1b3c2a448b784ae 0x22ee08f80fe9173 0x13d236bc31d0dad 0x30c07e48bd840e) (w 0x3f245fc0330236 0x21c1e548c1818a 0x231628f85489187 0x172a463c16702bd)) (q (w 0x14dc206828101da 0xb9c1e548c98a6a 0x15ae2b582d49197 0x1522466c0af0b55) (w 0x1b9431448cf8a42 0x234e04c83d491a3 0x1b3c46ac48108d5 0x24c2d548d78c52)))) (q (q (q (w 0x236e03283d491b3 0x12ac46ec44508d5 0x237e25d8481034e 0xf4c17186290d9e) (w 0x189416e8623076a 0x235e46b862491c3 0x235a3fdc2b10ff5 0x111441d83d305c6)) (q (w 0x188c31688e109e6 0x1b3c3d948e185ba 0x93428c48e38c52 0xda4471862c91cb) (w 0x12b447082f706c2 0x20ec1e948e18c4a 0x3ea471c2dd0c46 0x237c31448e78206))) (q (q (w 0x186c26582dd0c46 0x238c30e862d05ce 0x1894470861b05ea 0x238622288d691bf) (w 0x1522468c8d10c49 0x82430b86150552 0xaa628f820b0d9e 0x1e3a464c51f1191)) (q (w 0x222415448e38242 0x23a624f84fb0c3e 0x236c47480690805 0x13cc27d83b50772) (w 0x9a224fc8df093e 0xab246fc28d017a 0x235431642ad817e 0x23ae171846a91d3))))) (q (q (q (q (w 0x1f82476c8cf0c2d 0x48407d48ef87c2 0x11dc104815c91e3 0x113c479c1390912) (w 0x13ec31182dd0976 0xf4a24fc49f089e 0xbdc1b042f585ea 0x23de105819091eb)) (q (w 0x12ac474c44511d1 0x1b3c312862911ee 0x23e447484fa91f3 0x1894314836105c6) (w 0x109415448e98d9e 0xd0c25b88e90c36 0x127c31182e1067a 0x23ee0af823c91f3))) (q (q (w 0x1ca4285813b114e 0x186c21288f909ee 0x12dc1a1833d11d2 0x127c170851f0d9e) (w 0x4ec0af48a78c46 0x100430f48e9847a 0xb841a3833d114e 0x12aa453c623093e)) (q (w 0x229c22784fb11ee 0x127c170833d096e 0x2fc1fb449f8c46 0x229e17383c6896f) (w 0x187a47bc2070e41 0x239430a48f9873a 0x23f609585aa91cb 0x137c28c86c304ae)))) (q (q (q (w 0x15d42c1856691ff 0xdbc26e456785aa 0x110c2d5812b0b1a 0x21fc45383db07c2) (w 0xe6c30e88f50c36 0x12b419e83470686 0x1204367849f070a 0x229e312862d0c52)) (q (w 0x127c480c39505c1 0x1632453c623114e 0x19c11f49038256 0x241e0ac8476920b) (w 0x11f2484c2f308e9 0x232237ac4750dea 0x1b403084f509fa 0xb841a3834b00d6))) (q (q (w 0x113c24f84ad0c46 0x2fc13548a7914e 0x127c1ca88a69193 0x23d224fc49f11f2) (w 0xb843a588a7863e 0x20b6190882c91f3 0x344390490b8c3e 0x1ca411f490d8f1e)) (q (w 0xaac10384f70132 0xb562b482d48557 0x15222b4c2570b55 0x23aa487c51f084e) (w 0x12941b088eb888a 0x1204367831f06ea 0x243a488c6250c52 0xaac30a49138562)))))) (q (q (q (q (q (w 0xaae31185e91226 0x13cc27d821b0a15 0x111446b862c9227 0x245e3118913122b) (w 0xaae2f482ab121d 0xf64155809b11c9 0x1204367891705c6 0x242c31286290c5a)) (q (w 0xbd41ed83eb0b56 0x188c170849f1222 0xb9c23542ab8c5a 0x120436788f90c36) (w 0x111431286290c5a 0xaac30e86231226 0x239608982c08557 0x23dc373490b84ae))) (q (q (w 0x101c13a88ec91ef 0xf8428948ed8952 0x244625884dc921f 0xbd248bc07b077d) (w 0x3ea48cc87f07ca 0x5ec133491b80ca 0xaa427b491d8952 0x247e19284a48553)) (q (w 0x238c04780cd01f5 0x24863c787210dce 0x1524490890f0b55 0x18b431486cf0902) (w 0xaa428f84fd0c4a 0x26c37342a98c3a 0x238427d490f8f1e 0xf941e982e311b6)))) (q (q (q (w 0x2362470c62d0556 0xaa246cc7dd04ae 0x82c30b42a991c2 0x238626585490a42) (w 0x14f413a891d0c2d 0x12a447684070f1a 0x186c37883230832 0x13dc0f888f711c2)) (q (w 0x187c31282ab093e 0x240c22148ed8552 0xd42481c36906de 0xb0248ec6250996) (w 0x48c12b878d0f1e 0x16342d581030252 0xda41b789030886 0x18941738629123a))) (q (q (w 0x100437883190c36 0x18b415588ed0772 0x240e30e82a90c3e 0x1bc430d890d11c1) (w 0xed41d984f70806 0x187c15586251206 0x1bc417a48e18552 0x238447683b50772)) (q (w 0xaa615582a90c3e 0x2224470c4130de1 0x188c032821e91db 0x240e48c88ed05ba) (w 0xf4c27d848111d5 0x23b41f289030c52 0xaac15485431232 0x642154c6250c5a))))) (q (q (q (q (w 0x188c27d820b11e6 0x127c1548773089e 0xaae17883d28553 0xb12475c2570581) (w 0xf8445b48f38492 0x18a424089210b56 0xc9425448b78c5a 0x22de45b86249207)) (q (w 0x187c28f88891171 0x142245bc61d116e 0x1194394450988ca 0x142e232850a8e53) (w 0x121a363c6c70d89 0x1184244448788c2 0x12ee23184ba8913 0x214a25cc4630971))) (q (q (w 0x4bc0c248538772 0xa2e290828a830b 0x5420c3c12f030d 0x116c25a4151825a) (w 0x60e0978182896b 0xba2096c12d02a5 0x4cc22541538592 0x1126099844885d3)) (q (w 0xf9a225c1330899 0xa8439343e7811a 0x4c609881f6889b 0x5f20fbc4bf0d99) (w 0xac4117417d825e 0x1c9e28f83f48d9b 0x4da002c2cd0009 0x154409b454f8a9e)))) (q (q (q (w 0x154e2a981368aa3 0x134209bc555026d 0x160c2ba44d18afe 0x15662c185588aab) (w 0x15422aec5830ab9 0x16042a945518b0a 0xb562b982d48aa7 0xba22b0c5650ac1)) (q (w 0xb3c22442e9859e 0x112e167844a8893 0x1122174c45705d1 0x115c225444988ae) (w 0x115622f84548897 0x76222bc46510a5 0x10ac46141d98986 0xe341c888b68acb))) (q (q (w 0x15ce31182a905c2 0x15d61ef83dd05a9 0x235c2258577078e 0x139430c86210c5a) (w 0x15cc19683850916 0x23e430d82e70552 0x189431188890c3a 0x7da2bfc57305ba)) (q (w 0xaa22c0c36906fe 0x112a2bfc57f0736 0x245425245838aee 0x1874252889b0642) (w 0x127c2bf83970642 0x15ce2b982dd0552 0x8940c8806b04f5 0x1b427a850b027e)))))))) (q (q (q (q (q (q (q (w 0xaa4311890105ba 0x15cc24f844f0ee6 0x15ce47185aa8553 0xaa431384c50f69) (w 0x14522bfc6290c5a 0x161626f8537056e 0x13f43dac481095e 0x114427986290c5a)) (q (w 0x187c2948625098a 0x1892429c2a90c4e 0x1b0a2bfc3690afe 0x23fc26f83e111fa) (w 0x12bc240857f0886 0xeac30e86290c5a 0x131442983ad071a 0xb8415486270c4a))) (q (q (w 0x14743da457f8c46 0x13cc27e862d0c52 0x188c170857f0722 0x189c31284c508a2) (w 0x14a42a4457f8552 0x214e17f87408f6b 0x64a45bc06710c9 0x22e613f827b0346)) (q (w 0x1b741fb48c380d6 0xa2439c46dd8a72 0x23fe03684f491f3 0x12bc240858509fa) (w 0x14a4314862d1226 0x131422886230c3e 0xb7415486270c4a 0x22e439049018afe)))) (q (q (q (w 0x23d248ac90d11ee 0x21fc2a44919863a 0xe5c2c089151232 0x244c314862d0a3a) (w 0x188c2bf82dd1202 0x189c31284c508a2 0x30c074457f8552 0x224e1d688928b03)) (q (w 0x240627a83af09f5 0x22b248ec0870d99 0x1e9c2a449218636 0x249626385489247) (w 0x186a493c32906c1 0x228c30f49298556 0x186c43f8425071a 0xe441c688889257))) (q (q (w 0x10743c6853a925b 0x12bc28e892f8812 0x18a445686269263 0x13f423f85849267) (w 0x24cc22284f31212 0x12bc28e862d0f4e 0x152249ac6290c4e 0xc6c49a83d5121e)) (q (w 0x14743d388a30c3e 0xb84314861b1262 0xaa4313857f0c46 0x24e622288ac926f) (w 0x1bd249dc6270c52 0x187c18d893b05e6 0x186c3118391071a 0x24ee15486270afe))))) (q (q (q (q (w 0x187c1f2831b1269 0x24c449d88a3126e 0x15fc15486270c36 0x24d6314862305c2) (w 0x20561b4837d1029 0xd8c23980f90485 0xc6440a844306c2 0x1b9c27d84451266)) (q (w 0x12bc3d388f70f1e 0x1522499c6290c4e 0xa442a649378a3a 0x24bc49989369277) (w 0x189c28e8629095e 0x23dc2a4492f8f4e 0x1e9c49783b509ee 0x24be1ca86270a3a))) (q (q (w 0x24ce361878d0585 0xb842bf892f1269 0x24aa497c2a90c46 0x2222495c6271262) (w 0x24c61d984130556 0x24d6444871b0ef9 0x24c449a83e50555 0x18a4497892d1256)) (q (w 0x188c170857f0552 0x24b6146888c9257 0x2232492c9250c4d 0x1ba2446c5cb0f1a) (w 0x4a4497c5ab0d86 0x18b44468931824e 0x16c073488d8206 0x230c390493d81f6)))) (q (q (q (w 0x4fc0c988b0927f 0x23dc49f84f70a16 0x24ac16e82a90e42 0x24fe222892091ef) (w 0x1ed24a0c2930585 0x23dc15486270f4e 0x23de1c284f68f6b 0x21c24a1c2570a2d)) (q (w 0x25411f487183e2 0x1bca4a3c209128b 0xaa448a46f383e2 0x1e9c49b8626922b) (w 0x1ed430f8915126f 0xce420042a98552 0x24561cd83d88f6b 0x186c2f482f1012e))) (q (q (w 0x187c4448425084e 0xc741ce84009293 0x33c3c1494b90fe 0xe5c4218401063a) (w 0xaa44a484151296 0x13a2154c57f1256 0x1e3429c457f888e 0x24ae292877a8f07)) (q (w 0x1e0a4a4c08f015d 0x187c292841d0812 0xb8431584ff0826 0x1e0e31682a90c46) (w 0x24a24a5c44509d1 0x24a630f8889084a 0x1c9a4a6c2490f59 0x139c1fb494f8636)))))) (q (q (q (q (q (w 0xa34292853911be 0x7c427644e7817a 0xf2236ec5250dba 0x17a44a8c3e10106) (w 0x254e093811d0b56 0x48c2f480bb1255 0x255614985389257 0x25662928957881a)) (q (w 0x2576316895b89fe 0x30c4afc09501f5 0x2586390878f0dce 0x25744b1c5cb0a92) (w 0x18a4292861b0982 0x3a24b2c2a90c56 0x95c14085ab00f6 0xe1c4b3c2c50586))) (q (q (w 0x30c30b4387821e 0x259e16189670512 0x113412289490fb9 0x16ac03d88970c2e) (w 0xe1c2f48967022e 0x2584221837d0b1a 0xdf4361895d0b96 0x188c170844312ca)) (q (w 0xaa431586290f06 0x95c2b943878c5a 0x24ac36182c70586 0x254c2e5878d081a) (w 0x18b41c483870206 0xe1e31482a90c56 0x258a2b9c127125d 0x149430d84c112b2)))) (q (q (q (w 0xaa431584ff0c52 0x214642883d69257 0x12ea497c78f121e 0x254e2558949834e) (w 0xd642298959894a 0x23321acc3d30556 0x233612288d904ae 0xa0430b85810bd1)) (q (w 0xb1415f844d021e 0x172c1ac83b1119a 0x1634361892f12b6 0xb84221892b06fa) (w 0x187431487830c46 0x18b4154862b070e 0x1b0c12b82c686b3 0x47409185ab0f1a))) (q (q (w 0xe1e081878f11c6 0xe1c4ad89310b95 0x18ac31683590206 0x18921acc6290552) (w 0x11fc24088151212 0x13fc31485250b0a 0xec631682a90c56 0x188c170890f0f3d)) (q (w 0x2054492861a8b03 0x1e0c22183b10b02 0x18ac3d384550a4a 0x189c31484af0552) (w 0xe1c44643b186b2 0xd6431384af0762 0xaa431585250c5a 0x14942a443598c52))))) (q (q (q (q (w 0xec62608548870f 0xf6c31682570f51 0xb841ac83ef0b56 0xd66154862b0c46) (w 0x100a2c0c2570e59 0xb8448688158726 0x1b92446c7830c46 0x223430f48cd89fe)) (q (w 0xe141e3488d86b2 0xec61d8862891c7 0x914162490d8a36 0x24ae1c58836924b) (w 0x2436154890d0c55 0xe4c28d86f11245 0x188c170890d0c36 0x187c154862b0f06))) (q (q (w 0x212a1acc88d06b2 0x189424083d511b2 0xe3c31488891252 0x95c36d48899112) (w 0x1e342578536911b 0x100c47680c50c4e 0xe4c43f877d0a7e 0x2224495862909fe)) (q (w 0xeac49a487f8c56 0xaa41ac887f07ca 0x18b43c1862305c2 0x131c18d835086b3) (w 0x1f2620687c88f07 0x21fe25984b10e81 0x95c444c1170589 0x23b612287ac91b3)))) (q (q (q (w 0x139a486c32312b1 0x10341fb44e7881a 0x1b445b49298176 0x4a40818572916f) (w 0x24ae0f8827a8ae7 0x3aa497c52507e9 0x1e3a075c0ef00ba 0x188c0a24931823a)) (q (w 0x256604883d4926b 0xfd24aec44509dd 0x120c26e4961870a 0x259627f853492c7) (w 0x259e1eb806707a5 0x13aa2bdc57b0969 0x115423a49698892 0x25b604883d692d7))) (q (q (w 0x244a4b7c259047d 0x113c2524971889e 0x25d604983d692e7 0x100a4bbc0c90805) (w 0xcc424b49798fee 0xe5c41b497b866a 0x238e471897092fb 0x12ea4bfc4ff0f75)) (q (w 0x12ac24f81a705ae 0x11da24fc44f12e6 0xb024c0c47d060e 0x8942854983848a) (w 0x25cc19d891e930b 0xe643fe4987889e 0x262e105827e9313 0x20b24c6c20109e9))))))) (q (q (q (q (q (q (w 0x10544c7c3211022 0x264e034823e9323 0x11324cac2e308e9 0x14524cbc1e504aa) (w 0xc644b0499989b2 0x230e03688c292c3 0x242e2e5878d1215 0x16342e581151265)) (q (w 0x24cc48588fc9267 0x1b84257862691fb 0x7dc361862509c2 0xda41c0830d0606) (w 0x79415f41f78552 0x140c43f82550d87 0x24ce29d85390a0a 0x23f24cdc18d0975))) (q (q (w 0xe2436e48fd8ae6 0xff44b846dd89fe 0x146224fc623093e 0x15a61f8856907b6) (w 0xb64311839d12e1 0x15a40fb8442933b 0x18b44ce86250902 0x189c31482a90a7a)) (q (w 0x187c28d862b0a3a 0x1f720fbc3b10a3e 0x17a22b4c2450f4a 0x15a43d68109112e) (w 0x105c2e5890b0b56 0x12ac4cd84a48ad3 0x18b42b481f69337 0x148430b851f0c3e)))) (q (q (q (w 0xdac48841f78762 0x18a447e862c8763 0xbbc4b341f783ee 0x23f647e84429223) (w 0x10124cec39b07a5 0x267e451806b064e 0x2d24d0c2070479 0xb824d1c0b300b6)) (q (w 0x252220cc41b0832 0x252625284ab068e 0x26962a9855f0309 0x242237bc3ab0ded) (w 0x1b224d3c475060a 0x60a364c3b30682 0x90a0c1c54f0aba 0x2c059455d840a))) (q (q (w 0xb6416e83589353 0x26b61ce84fa9357 0x159c17449af8412 0x26c61a082e08acf) (w 0x8fa4d9c20704f5 0x23fc27949b580c6 0x26de10388fa91ff 0x26e622585550a9d)) (q (w 0x11d24ddc9491025 0xe241e349bd85e2 0xd8418288f4937f 0x270e18e88129383) (w 0x6423cfc0970f3d 0xebc37841a7834e 0xbc44b349c58772 0x272619189ba938f))))) (q (q (q (q (w 0x259a4e5c4190809 0xbb41b049cd85d6 0x259628d8964939f 0x1bc24e8c3e705c1) (w 0x1d5a408c3231022 0x7942a6475789fe 0xcec41849d383c2 0x275e1ce840693ab)) (q (w 0x2b2469c39b11a5 0x101a4ecc0710112 0xd824edc39d01a6 0xc7c1b049dd879e) (w 0x27861cd83d493bf 0x1c9a453c2d7114d 0xca43a247278632 0xb5c175892693c7))) (q (q (w 0x279e047823e93cb 0x13dc4f4c729047d 0xcec42349eb840e 0x27b60f884ee908f) (w 0x27be064839d0805 0x22ca4f8c0670555 0x1bd24f9c06b00c6 0xb824fac4750622)) (q (w 0xe241e443438686 0x1c061c4870093ef 0x14624b6c6e312d9 0x3a24fcc4e3057a) (w 0x31c4fdc27b00be 0x27f614082890c2e 0x18ac18f87a7070d 0xd8c18282a906b2)))) (q (q (q (w 0x186c4d5874b0e46 0x39a4ffc62303ee 0x1c411f801f00d2 0x1f742d5808b0926) (w 0x4a4311824504ae 0x18b44fe82c10fbb 0x188c4d5874b0886 0x27f60fb861b0252)) (q (w 0xfc415487a90c55 0x1f742f4810d0b56 0xf6c31689ff0066 0x188c4d5874b0886) (w 0x1f760fb861b0252 0x187c49bc811126d 0x7dc30d89fd0fba 0xa2436e86168fbb))) (q (q (w 0x181430c86211266 0x1b764e6861d0a3e 0x187c17d81f70c36 0x2676175899c93fb) (w 0x31c4ffc20b04f5 0xa0414486171403 0x27f43158a039266 0x18a430286190c42)) (q (w 0xbec21884090c5a 0x187c28f841f06b2 0x27da3eec7dd082e 0xc7c3d349fd8106) (w 0x20ec3c58a058e8a 0x7dc30d89ab0e96 0xc7c22a4a078c46 0x1c0416b86f506c2)))))) (q (q (q (q (q (w 0x250c2d5470189ca 0x281c30e87010926 0x26ac3a583db11a2 0x13fc31181f70c36) (w 0xbec36e47018c5a 0x110c204841f06b2 0x186c4d5874b0e02 0x18b4314862303ee)) (q (w 0x23642d546dd8c3e 0x1c06154862d07e2 0x181430c86211405 0x102417d862d0c52) (w 0x187c28f87010886 0x18ac154858d1016 0x26ac3a587dd0dba 0x15cc0fb861b0c46))) (q (q (w 0x24da2b9c62d0c52 0x7dc30d8573082e 0x187c20685388ae7 0x15cc3c6851b0b96) (w 0x114a2c6c62d09fe 0x25241ac860585da 0x2044191841506c2 0x139428d858d1246)) (q (w 0x7dc30d89ab0e96 0x226c46b43598c46 0x127e24f890d088a 0x15cc1f8890b0b55) (w 0x18b41ac862b0552 0x1d2c21088fc8b1b 0x188c0fb861b1356 0xd6431582a905ae)))) (q (q (q (w 0x16342b9862d0c52 0x188617586c08ae7 0xb5c4d5849f1021 0x15cc310861d0c5a) (w 0xd6431582a90b1a 0xd6649181f70c36 0x185c30f85691021 0x1474290851f0c4e)) (q (w 0x7dc30d862d06b2 0xd661c4892e83ef 0x11b224fc08f01fd 0x5ec24c4569888a) (w 0xc440b984888ae7 0x1414281887e8b1b 0x189e19f80228c37 0x1bd236ec47f09c5))) (q (q (w 0x4fc25d4701889e 0xc8c31f478d8a16 0x1f7628f851d0c6e 0x1d8244dc0890b59) (w 0x235e08c88d18182 0x147c31780d10c6d 0xfac1eb48d98a42 0x242e214854891fb)) (q (w 0x1040da834f0079 0x45c44d80fa9247 0x45447c489b8206 0x3342e6862f125f) (w 0xc8c4eb49378182 0x146c31b863f0c86 0x18f24a1c51f0a3a 0x111423f848108ea))))) (q (q (q (q (w 0x18fc257849709be 0x205c18c832306be 0x24dc4a185490e9e 0xa941e086450c82) (w 0x1d3e491863303b6 0x10a440bc2a50a91 0x33431b862f0a5a 0x13dc3214923819e)) (q (w 0x145c28d893789fa 0x16b41f082570a92 0x3ec044806700ca 0x10a449181230c8a) (w 0x1d3c2c780330c66 0x130c320474f854a 0x63c4c5474f8e9e 0x19024a1c6431247))) (q (q (w 0x1d3c39b89ab8982 0x18bc4a1863e9407 0x148428e851b11b2 0x1d3c30a87371216) (w 0x47407d490b9406 0x1734501c0651287 0xb1c140829304f6 0x19042d681e704ae)) (q (w 0x1c5c066889b112e 0xc42c7890b0c8a 0x1cda3a7c74f0c2a 0x191239bc4c10986) (w 0x256c31b489b84ae 0xe6c1cc86431217 0x208c08e83d50b9a 0x281e322809701f6)))) (q (q (q (w 0x24de4ad89370a71 0x173431b8293081a 0x33c034806b11b2 0x18d43228a070182) (w 0x63c13f474f8e9e 0x282622784aa940f 0x163c3a780630e49 0x120c242887e9417)) (q (w 0x208625e8820941b 0x79c06888f90c5d 0xb0a507ca0b0c82 0x24da508c29303ce) (w 0x1034149806900d6 0x236432280c10b9a 0x173246cca0f0c6e 0x282c46c80c1022a))) (q (q (w 0x24de0f382c691b3 0x17342d6829304ae 0x48432286410b1e 0x3f40818123023a) (w 0x18ba3a7c74f11b2 0x14743e64a0b8a42 0x283e3ea81cc8f9b 0xb02509c1dd0585)) (q (w 0x14e250ac251051e 0x285e14782c10426 0x7560ea81d70a9d 0x75e20f841d05c1) (w 0x9fa36cc31f0db1 0x51250cc27d0432 0x27f43214a1b8c76 0x1cdc31e85eb0dc2))))))))) (q (q (q (q (q (q (q (q (w 0xc8c31b8641097e 0x1cde31983610a86 0x287631f84bd0c81 0x16b431a86f90e6e) (w 0x26ac31983f107d2 0xb6418883050616 0x13ca39bc3db0c76 0xb8250fc3b50756)) (q (w 0x28862278a1f13be 0x124c31a89fd0b59 0x150c1ed863b1076 0x12fc31e8a210c86) (w 0x1d3c2f587370c76 0x190450e88990c6e 0x26ae4d5863293fb 0x20fa4fec2dd13fa))) (q (q (w 0x277c4d54a21888a 0x18ec50e89fd05c2 0xf6c38847378e6e 0x1cde21d87368e23) (w 0x287a4fec18f04f9 0x5840e84a23889e 0x26fc31a4a259002 0x150c1ed863d05e2)) (q (w 0x139444f4a2785c6 0x18ec51188e29453 0x18d4171854307b6 0x190425f863d05e2) (w 0x12fc51348e38e6e 0x238c32187370c82 0x1cdc40886368e6f 0xecc41547378862)))) (q (q (q (w 0x73c3e981d091c7 0x1cde39b8a1c8fa7 0x17aa513c15708ed 0x1cdc4d54a2b8e9e) (w 0x28b608e80fc8e6f 0xdc1b24a2f8186 0x28ce19c83289463 0x12ac253833d0649)) (q (w 0x28de06380e8946b 0x14c02a8171115d 0x28e601a81ce915f 0x254a03ac075146d) (w 0xb824a9c973089e 0x113c51189a70622 0x28de10589ac934f 0x8a51dc1570395))) (q (q (w 0x28f607380e9035e 0xb8251fc31b07f1 0x151c1604a4185da 0xb841d984029487) (w 0x291e0a381c0948b 0x2082524c7c312a9 0x79c2714a4b83ce 0x287c46d8900949b)) (q (w 0x1b7636e847a949f 0x90a528c24904c1 0x9241604a5393da 0x86414f4a558a8e) (w 0x29561438a5494af 0x9ea52cc249045d 0x26c252dc10100ca 0xc0c2038405075a))))) (q (q (q (q (w 0x58409c81949363 0xd9252ec7d3144a 0x1bdc1eb4a339466 0x25c3bb46f786ca) (w 0x297e1cc83b68eef 0x2912530c39709f5 0xf641ea8843060a 0x29164218a4494c7)) (q (w 0x902532c1e711f1 0x2540804a6782b6 0x9ec3254a69806e 0x8ca535c2810512) (w 0xed42854a6d828e 0x29c62a388f294df 0x5723e8c5470fa1 0x29ce23a847d02da))) (q (q (w 0x2ba52ac11314a9 0x45c36d4a7580e2 0x76c08b888494ef 0x129253cc249110b) (w 0x11ea0d3c4ab034e 0x25c2da4a7b8622 0x29fe3a982c494fb 0xd8a540c2e308e1)) (q (w 0x29ca4d8c3671362 0x11142384a8385e2 0x774479447189f6 0x2a1e04b8100950b) (w 0x1a7a544c5471509 0x2a2e22f8461137a 0xbc441386f71165 0x209e0a6846e8def)))) (q (q (q (w 0x2912546c1b10975 0x29161ec83d505de 0x7740df4a8f8732 0xe3c1d983d49523) (w 0x33c03381008767 0x2a5618c849a9527 0x8f254bc1f50789 0x2a6e1208a9980ca)) (q (w 0x13da54ec3e10f51 0x29444454a9f80ce 0x40c09181210b2e 0x2a86211873b14a3) (w 0x29d2538c11714e1 0x3044114a758112 0x250253ac08914ea 0x16dc53a85d7022a))) (q (q (w 0x108c39d854714e2 0x22407f49419542 0x1f4253ac03314e3 0x165c53a888b010a) (w 0x108c43a873b1282 0x77444747d19542 0x18c07f47d18fa2 0x1cec1ae870a9283)) (q (w 0xda42a186dd10ea 0x108c1be859703be 0x5344438875111e 0x1a6a1aec7d1028e) (w 0xbb453d46dd8496 0x1a540be849894f7 0x1a6423b844f088a 0x1414281847f141a)))))) (q (q (q (q (q (w 0x1a6c28b851909fe 0x14fc2a183db111e 0x52c330860d0d1e 0x221c0a386dd0292) (w 0x52e21187d1029a 0x137c28a83df0c35 0x28320bec5430a32 0x14e428b828f07ba)) (q (w 0x221e241853f0c36 0x140c1b882910e81 0x14d4270853b0a0a 0x76c0be8483110e) (w 0x110c204888f0d36 0x1c2c01985970296 0x14fc2a1835d0dba 0x183434788750e76))) (q (q (w 0x1f440a484230cc2 0x526211873b14a2 0x175c14381db0585 0xcc081811d0b2e) (w 0x1a4441810101f6 0x151c04a823f040a 0x52431b873b10ea 0x111c24c41498846)) (q (w 0x5f636885968297 0x1a621aec0950e75 0x454130437189fe 0x9862cb80c10bae) (w 0xd7407f80fb0066 0x91421188750e76 0x98407d435d8292 0x1cec12f808914ea)))) (q (q (q (w 0x524122842310ea 0x48c0be426186ba 0x52412282610206 0x526211873b0a8e) (w 0xbda0bec53f0afd 0x4545324261860a 0x15fe125844c86bb 0x1d2421187470e15)) (q (w 0x1eb20a4c1490e76 0x95c34d460d8a8e 0x175c08184230c1a 0x4844458423023a) (w 0x1ba20a4c73b0292 0xcf4255468f8a8e 0xdbc52646dd894e 0x162a3a3c4c10dd3))) (q (q (w 0x138a3a4c02d005e 0x21c1e447d186de 0x20a619088289107 0x195c2ff80b90bc1) (w 0x129c546827c910f 0x34413f488f8dba 0x29460678760949b 0x51253ac4ff0f91)) (q (w 0x1d7a546c5f90eba 0xd6c221475f854e 0xed41dc876d1206 0x27ac27b845105ba) (w 0x1d5c300435b913a 0x1d7c3c7835b1207 0xd6e30182a10bda 0x40c09589370b15))))) (q (q (q (q (w 0x17d420685ff06b6 0x8d413f80d300d6 0x171c0e5815b0472 0x1ffc14b81a30362) (w 0x91454681450502 0x17b412d82590f1e 0xd6e2fc875f0542 0x51449bc1a90eb9)) (q (w 0x2a861c484ec93d7 0x9643c789eb06b5 0xa842f6875f04b6 0xdbc410435b8bf2) (w 0x2a8e2fc814493d7 0x2a96149840d0f99 0x14d2553c1890289 0x24043944aa9881a))) (q (q (w 0xa9c1ad4aab89ea 0x5860b081ca86b7 0x224556c0cd0201 0x2ac61c484e8955f) (w 0x3fc559c03702bd 0x85c11a825c956b 0x26041794ab782d2 0x90c034895e9573)) (q (w 0x2af60908a509577 0x11da55fc44f08f9 0x87413c4ac1889e 0x5bc0b481ca9587) (w 0x2b1e171847c958b 0x151c2a2831b06ad 0x23c41ad4ac985ce 0x7440c587d29597)))) (q (q (q (w 0x9fc0c688c2959b 0x6243ff827c959f 0xd6c0448aca95a3 0x2b0e10b8ac29597) (w 0xa8c56588d906b5 0x2b4e09080fe91b3 0x2b561ad88d9011e 0x194c32b84810dd1)) (q (w 0x196c2a2824302b6 0x1a42c882a10c92 0x23c01b8031019a 0xa845658ad511b2) (w 0x33439046e986b6 0xd6e3748acb06b6 0x1962374c6510289 0x194c32d87a908e2))) (q (q (w 0x1514150872102b6 0x1a41218147048a 0xf6417183d507b6 0x195a238c09b00d6) (w 0x56c01e45818b02 0x22cc55947a9876e 0x19644ad865a91b3 0xedc1cc839b0c9a)) (q (w 0x11c42b1809b006e 0xdbc1aa4ab38b9e 0x164432485470a8a 0x1b41ec82e30cae) (w 0x26c013815b0486 0x2b2e2b18031006e 0x3ec565811d1565 0x1c84150809b08e2))))))) (q (q (q (q (q (q (w 0x15342bc82e888e3 0x2b2e06087709567 0x1c5a56ac39b076d 0x3343b8447188e2) (w 0x2b5e0e4827e8ee3 0xf5256cc2050486 0x210c193407d80fa 0xa8c2c74adb880e)) (q (w 0x25c080803115b2 0x97a56cc471019a 0x25c1ad807d040a 0xa7c13d4add88e2) (w 0x2b7403681890f82 0x2b7623880cd08e2 0x157456fc2a30e9d 0x30c54380f90392))) (q (q (w 0x11c43b8847115ba 0x2b76151863681f3 0x10412f87a90ab9 0x334080803715b2) (w 0x97e1ad809708e2 0x33412f806d04fd 0xb8207cc47101f2 0xa9449a425f871e)) (q (w 0x236408d87a8926b 0x157403e810102d2 0x26c0668771040a 0x2b3c3e0893480fb) (w 0x15740b486e7040a 0x1b9c03e809b019a 0x1f61ad847101f2 0x1ada07cc4ff0cf5)))) (q (q (q (w 0x13fc2d0411b89fe 0x1ea61ed851688e3 0x14402b83450049 0x23663a7875e80a3) (w 0x5a40e74acf8546 0x246e48d827a95b3 0x286a51ac18f1469 0xa8c2e64ae18546)) (q (w 0x2b960c784aa95c7 0x2b6a47bc4fd11ed 0xa8c3214ae78fee 0xb5c16c842095d3) (w 0x2bb6036827a95d7 0x145a577c0d3080e 0x1ac27b4af18f86 0x17f257ac9ff15e7))) (q (q (w 0x12042364af7895e 0xdfc1c082e095f3 0x844199885295f7 0x14d426e819d02ca) (w 0x138a0cec4df0a6e 0x21242fa42118986 0x2b12429c5f90a3e 0x21720cac139032a)) (q (w 0x2b257ec4cd03ba 0xccc3a04aff801a 0x2c0606584028e83 0x17ea581c3110911) (w 0x17fc3ad84bf1166 0xc4418286e0960b 0x288c2fc89128623 0x2aa42e34b07889e))))) (q (q (q (q (w 0x1ac2fa80ed0a3e 0x13f42858225073a 0xd2c489806111fe 0xc7c4b984ad068e) (w 0x2aa622785f905ba 0x6cc0d880ed0b8d 0x147c25684bb125a 0x2c26244886281db)) (q (w 0x73a585c1390316 0x6440ab847702e6 0x3b43b98b0b1546 0x82c10480690bda) (w 0xef42fa895306be 0xe5427986f10a0e 0x2aa417088931202 0x3b622785f905da))) (q (q (w 0x2c1c05887e30a29 0x180c22784f309fa 0x11dc23f817702f2 0x113c551819102ae) (w 0xc9416e89128fc7 0x218c18382f3148a 0x17ac3f181390316 0x824034805f00ca)) (q (w 0x113c2fc806d0406 0x247a183c20b01da 0xe6c17982d7073a 0x113c250830709f6) (w 0xe74192430781da 0x3b42fc82d91226 0x1f8e22783070dba 0x1a40328a4505e5)))) (q (q (q (w 0xb8448080ed0722 0x17e418386dd0fc6 0xc1c36e8325089e 0x254a183c0ed089e) (w 0x2aac11f47e385ba 0xe6c3f189129553 0xbcc183844f0bf2 0x8fc2f540ed81da)) (q (w 0x2c42d383e10fc2 0x1ca4036806700c2 0x17cc47f84fd1226 0xb6418282ef0612) (w 0x113c2fc860301da 0x122416b895281db 0x113c23e816d0942 0x29ca183c0ed0dc2))) (q (q (w 0x141c4898067047e 0x23fc10d82210bf2 0x3a23f1c44f01da 0x2f420485c7024e) (w 0x169c29083fb07ea 0x17d42f9873b11de 0x1c3c1ce839b00d6 0x8fc2f587e3036a)) (q (w 0x89c489838500ce 0x141c10d82250442 0x17e447f860309fa 0xc1c4b98319089e) (w 0x86c1d7850a8437 0x89e227806d09ea 0x13ea183c20914e5 0x2a8c0c58307044e)))))) (q (q (q (q (q (w 0x113c23e816d0436 0x137a10dc0ed0dc2 0xb6438041df83be 0x3b42fc806d1226) (w 0x24043c640ed889e 0x129c36e80ed09ea 0x1522076c44f0436 0xd41b1421b8e9a)) (q (w 0x14842f6422786fa 0xa6c09f829c860f 0xa761ad80ae8537 0xebe32d83e10b5d) (w 0x2aea1fac30d0911 0x51c23747e3812a 0x114427d446f85c6 0x2c1e187800e9577))) (q (q (w 0x73a586c0ed0c01 0x1b2a587c17302da 0x1e8a588c2d70652 0x55c0a24b13812a) (w 0x18d258ac45f08a2 0x63c4584b178546 0xa3405c82689163 0x2c6e03c80b49633)) (q (w 0x152258ec02f0c65 0x132438f4b1f8992 0x238e1f488e28e3f 0x1d20a4c3c10291) (w 0x10ac4414075852a 0x27de21189f69107 0x237a494c4271251 0x13041d848df8a3e)))) (q (q (q (w 0x1f4626087d08763 0x24b2489c79b1225 0x148c4bf492d8a42 0x2a161518a8492ff) (w 0x2b9a548c2a51521 0xb5c48c4ae7819e 0x254621589509233 0xfea43fc45b10fd)) (q (w 0x11645064b218846 0x186e22d861a88b3 0x23ca0dfc2a5037d 0xa8446748f38546) (w 0x218625e8860941b 0x1c1a591c429078d 0x147c4944b25854a 0x26fe21189be9253))) (q (q (w 0xd6257ac20b15e9 0xffc19443598846 0x240428584f48847 0x2ca61918226964f) (w 0x1b82595c4bf11a9 0xc8c4d84b2d85e6 0x260048150965f 0x117c16f8463123d)) (q (w 0x2c8e1738b2282a3 0x257a598c219047d 0x8241214b338182 0x2c4417b4b35812a) (w 0xd8c18c8b209623 0x11dc4c08488966f 0x232e2a388ca9673 0x15459dc33f0049))))) (q (q (q (q (w 0x2544c9895e967b 0x2d06018870a967f 0x3ea5a1c09501fd 0x10243ab4b45811e) (w 0x2c861c48b20968f 0x12ea392c0310e49 0x1afa5a4c4a70dba 0x1ae25a5c6b10902)) (q (w 0x5125a6c6ad0902 0x2ae423e4b4f8d56 0x264e04a89929573 0x1a2a5a8c0950ede) (w 0x1f411f4b5389fe 0x2d5e18d849a96ab 0x2aaa5acc093047d 0x107c41d4b5b840e))) (q (q (w 0x1f4624087d096bb 0x1aa25afc4af09bd 0x5145b0c6ab09fe 0x2d9622f814496c7) (w 0x19ea5b3c1f90289 0x13ba5b4c5a106de 0x13fc35d4b6b888e 0x2dbe27f864496db)) (q (w 0x2bb60698aed0ff9 0x13ca5b8c18f0aad 0x2a542024b73872e 0x2dde065840496eb) (w 0x18025bcc2930f99 0x81c13c4b7b89ee 0x1574031827696fb 0x6240e581a9040a)))) (q (q (q (w 0x13f43d7860296ff 0x26403385f309ee 0x17b43af820710e6 0xd6c2d382450542) (w 0x2e0e5a384029703 0x27dc2fa827b0502 0x18c03f85f307c2 0x8142ae809900ce)) (q (w 0x1d7c300835b0b4e 0x180c5c082a10bda 0x180c1228af0970b 0x114411084f495e3) (w 0x2e040aa815b1546 0x6240c7875f040e 0x2e0615085ed0f1e 0x2bc41ed8a8107ad))) (q (q (w 0x56c11c85fb0f32 0x17b40c78545028e 0x1d7c272878f0542 0xf845784a81970a) (w 0x17cc1ad85a70c06 0xc144184a819502 0x171a418c3d507b2 0x34c2fa4af18196)) (q (w 0xd6c10e8262970b 0x9e411a8b7e970f 0x1e3c15085ed0312 0x18c1214b7f970e) (w 0x2a0654086009713 0x17b40c7845116b6 0x2e225c5c78f0542 0x9ec5c58b8982b6)))))))) (q (q (q (q (q (q (q (w 0x1e3c15085ed04f2 0x27de1f089f69717 0x2e1c5bf8b671715 0x2dfe15085ed0bf2) (w 0x5a40e58b811501 0x1d7c5bf878f02de 0x2dfe031827e9503 0xa842f68205047e)) (q (w 0x72a5c0c75f1502 0x6b42534b878352 0x9d44da4b8b9692 0x1d7c54082a10bda) (w 0x81413d4b8d9702 0xa842f6875f171f 0x95c54e4b8d971a 0x1e942d386030c02))) (q (q (w 0xa842f6875f1502 0x2e4604c823e953b 0x17ca5c9c15b0479 0x2e341378b91153a) (w 0x17b45c0875f1502 0x19c55d4a9d8542 0x81c4d0823f02b6 0x17b43c7818f153a)) (q (w 0x2e043af8a810542 0x9040ac8b668ebf 0x23dc29c478f847e 0x23342ff43f787ee) (w 0x2a0625f85fa91ef 0x17f254ec2e70be1 0x2e063008abb81da 0x14da5c6c51b0a3a)))) (q (q (q (w 0x1eaa5c8c4af09fe 0x26c53347ab849a 0x2e5e28d84ea972b 0x2e665618ac516c9) (w 0x11dc0bb8a990f1d 0x12bc0ef4b9b82b2 0xa4c29d41df8902 0x10242578b9d8a7e)) (q (w 0x222c3a589e2973f 0x169420b841f083a 0x2e7e2dd85bf173e 0x1b241d682ab1115) (w 0x2e862dd874b0e86 0x1d1419d883b138d 0x17025d1cba10b76 0xb841768899173e))) (q (q (w 0x2e8c4458413082a 0x77a5cfc5bb1742 0x161c2e285c10a86 0x16f401b80330b56) (w 0x16fc2da842b0b4e 0x2e7c1ff832310ae 0x20642da842b0b4e 0x77e2da842b0b4e)) (q (w 0x2e7e1e983fd06c1 0x104c17082eb1076 0x77e2dd81df082a 0xcec4238a7d1061) (w 0x256c2d24ba18b76 0xe6c17085c3083e 0xbac53e83d50766 0x169c0a485bb06c2))))) (q (q (q (q (w 0x10c444585b7084e 0x206a1d9c1df0b8a 0x5241d98ba114fa 0x16dc21385a71116) (w 0x45450841df83be 0x10742c385a50a8e 0x77c3a5837d0b82 0x13fc4aa41df8b76)) (q (w 0x16d41cc886e8767 0x222e0ef85b30852 0x20ec4458a7d07a9 0x10b420a85b50b4e) (w 0x77c2d9886f0852 0x13043ba41df8b76 0x19cc0a247758986 0x19d40a686329117))) (q (q (w 0x29f6150826a9423 0x2e8626684c90d59 0x126a38fc2a10e3d 0x126e295817f0992) (w 0x1ec25d1c52b04d5 0x2042da47b18a4e 0x7d41174ba5810e 0x1fc615087f0974f)) (q (w 0x2ea621284270be1 0x2e942d680830c69 0x2eae34f81448107 0x2eb6322814d0d65) (w 0x1b02531c39714c5 0x13da185c3030616 0x10b41ab4baf80ca 0x2ece04382309763)))) (q (q (q (w 0x9a25dac0870465 0x51c54d4bb78542 0x11b427e88709773 0x6f2438c5150dda) (w 0x6345be4bbb82f6 0x2efe1da8728977b 0x2e625e0c14d0f55 0x4341604b87970e)) (q (w 0x6125e2c2491787 0xa841338269002e 0x82454f823e84d3 0x2a7e0328a9e978f) (w 0x2ac21a5c34b0975 0xbc3ce4ab1888a 0x6ec1184bc9899e 0x1e5a0ddc54904d6))) (q (q (w 0xe2442c4bcb83b6 0x2f36153875e90b3 0x3a5e7c4d30a6d 0x19da187c30f0096) (w 0x7b25e8c4cf0992 0x5c40f64bd382de 0x17ea5eac05500a6 0x13da5ebc5bd021a)) (q (w 0x1b446d4bd9840e 0xb9c265835491b7 0x210609f884086ab 0x1525edc52d07f1) (w 0x1a225eec1b3035a 0x23a45934bdf95fa 0x129434348e99556 0xc6422284ad0922)))))) (q (q (q (q (q (w 0x153428285148923 0x2aae272844b0af2 0x1a045558b530a29 0x23a2555c68d0c16) (w 0x1484345864b040e 0x22c44c648e98a36 0x146c290868b0c96 0x23c01b80fe9163)) (q (w 0x13fc28289b8931b 0xa245b8864a9373 0x82c5934be18502 0x1484458868b0c96) (w 0x14bc28a48b18a36 0x24ee147893a97c7 0x554561835b04c5 0x63c5c581cb1626))) (q (q (w 0x2f3458b864b0c3a 0x24625f2c2a1054a 0x43c486859506fe 0x24662f9873b0e9a) (w 0x263439987510cdd 0x16d416181031232 0xafc125875304ae 0x1a1c34684450a92)) (q (w 0x22c434484bf08ce 0x1cce343844517c2 0x40c2a48b3f1231 0xafc12287530ea3) (w 0x1a1c34484bf0586 0x145248cc44508ce 0x1a342408afd0a66 0x95c3d285b4931b)))) (q (q (q (w 0x2fa6122875317cf 0x2464144864b131a 0x1ccc30e868d0d12 0x23a43a982be9233) (w 0x24643998467088a 0x1a242408be297d7 0x2f8e5f589190d1a 0x24645f188e90ea5)) (q (w 0x1cce23384450e66 0x23a639d89c90e99 0xdf417e83510cdd 0x124426d844310fe) (w 0x161420483db074a 0x2cfc47487570dca 0x111432f89b90256 0x16d43a982450d0e))) (q (q (w 0x274c2bc844b04ae 0x79c2ca8aab04a2 0x12fc24081e103ca 0x1a24340860b0d1a) (w 0x18743438be10e66 0x22c4344873303ba 0x111439981dd0c3a 0x155a1a8c6890d0e)) (q (w 0x63c2538b490362 0x13f445e8b528923 0x1a1c5f2835089b7 0xf6c2214351888a) (w 0xccc3e647338812 0xb5417f872c91d3 0x1414281813711d2 0x145430586810cbe))))) (q (q (q (q (w 0x23a6240864b0512 0x145427e820b09e9 0x1204430848111d2 0x246627e8bc691d3) (w 0x23a412287530b0a 0x131426f81e103ca 0x12bc28e868d0902 0xd44223868b088a)) (q (w 0x89459343518d12 0x2c5c45e82070e1a 0x1c36150864b179a 0x61a474c0670e09) (w 0x2d6c4744015802a 0x2a645334187913a 0x1d4c555c15b11d3 0xd44342844d048a))) (q (q (w 0x6445a44be38c96 0x265c128854d032e 0x1a043258be3089a 0x15e434384450c16) (w 0x1a3434483510892 0x2f8e5f4868c832f 0x51c0de80150381 0xa442a681631672)) (q (w 0x130c5f182bf051e 0x65c13284910c3a 0x1a14222860b0d02 0x11242bc85610d0e) (w 0x187200ac68906a2 0x65e344849103ba 0x94414589990d11 0x265c0f089d31372)))) (q (q (q (w 0x1a3430586810d12 0xd442248579002a 0x7040cb864a8383 0x5600a8687088a) (w 0xccc1d484ff0acd 0x1f3429b84df0602 0x147425e84af1042 0x13fc2828ab2832f)) (q (w 0x7840f285370383 0x13b2180c51d095e 0x102c1d1873f1256 0x25fc27f83330ad6) (w 0x12142a6857905d2 0x12bc41084df0906 0x65a276c51d097a 0xa241a886810cbe))) (q (q (w 0x1a320cbc0150d1a 0x1a0434481970602 0xa2400a83510c16 0x136c29b41978c96) (w 0x147422282bf0ea6 0x5425781970d1a 0x2ce409c8b9a8acf 0xc042b3492b82b6)) (q (w 0xd4430586810d12 0x1a22180c0150d1a 0x182c340865f09da 0xa4c2ea868d04ca) (w 0xc04140828f0522 0x65e1a88015032e 0xbca276c031145d 0x11d4221830306fa))))))) (q (q (q (q (q (q (w 0x25fc1ed847f0812 0x4a417485170a2a 0x274c2ca81c10af2 0x1a0434481e703ca) (w 0x1a3434284450c16 0xa3c14882930baa 0x65c15b8351002a 0x7fc13d40158602)) (q (w 0x1d64174c0c7032f 0x1564003812c8603 0x2ce2003c6ed045e 0x2d22096c477161e) (w 0x23fc5a945679776 0x26e628a86ed89fa 0x2c5c152892b0c39 0xd4434284450d06))) (q (q (w 0x5600a82a10c96 0x60a1a8c35b0f49 0x5dc47441838032 0x23a6397815b1672) (w 0x23e415f82450ea1 0x2f844748685097e 0x1d46248864b1162 0x12fc3a88b5f0d0d)) (q (w 0x1a3447486850902 0x22c65f082be8ea3 0x147445681830931 0x12140c1c4af097a) (w 0xafc147829109be 0x1a1c25e84af089a 0x5430586811162 0x1d443a9868d036a)))) (q (q (q (w 0x18745dc81bc8ea3 0x192a0dec4a702f6 0x146c290868b030e 0x143e28785369163) (w 0x6f4256892b89be 0x187426182bf048a 0xc020dec8b10d1a 0x2f9a180c6831736)) (q (w 0xc04342898d048a 0x1a3430e84a7031a 0x192c14985d50502 0x246a180c1bd0512) (w 0x13824c6c0c3023a 0xe8c24184850e82 0x12b429a858509d2 0x136c0c3868b0602))) (q (q (w 0xa3c14482910c96 0x182c340865f037a 0x1a3430e84c3002a 0x159a0dec7511162) (w 0x218c23b8139028e 0x145429984de8603 0x120418086848acf 0x1d4c15f856708fe)) (q (w 0x130c34381bd0d1a 0xafa0dec7510c3a 0xc06257851d0a1e 0x102c39f820514d5) (w 0x136c29a833305aa 0xa4409b864b0baa 0xc0414782890526 0x208426f81d90906))))) (q (q (q (q (w 0x182c340865f0d1a 0x14743a8861d0986 0x155a0ecc1bd095e 0x1a1443181390326) (w 0xa0426f8bdf08fe 0x1d4c22682bf0c96 0x1d4430e84c30d1a 0x7640de84af0916)) (q (w 0x7660318a06837b 0x1ef2205c2050aba 0x136e290868b16a6 0x7c413c8281057d) (w 0x543458b5309d6 0x91436a87048a1f 0x81c16182c50502 0x1cfe1ce87fc8e0b))) (q (q (w 0x130c3428aab0c39 0xe8c2744741897e 0x144a3a8c68b002a 0x11642b584e305fe) (w 0xcd4259854d0ea2 0x1a2c5a987570a6e 0x182c340865f089e 0x246429c42ff8e82)) (q (w 0x229c24984430812 0x1b9219ac4530d06 0x24cc30d887f074a 0xda419a866f06da) (w 0x1a1424084e309be 0x9442da874105fe 0x1a343a9899704ae 0x6f430586810cbe)))) (q (q (q (w 0x23e408182890a42 0x155a17fc44d048a 0x56c20543358502 0x102c3a9850e8817) (w 0x1874227818f0d1a 0x14f425f84c30d0a 0x102e17f864b037a 0xa3c22c83a109d1)) (q (w 0x182c32f82bf0a2e 0x138c5f4851b002a 0x102c17f864b09c2 0x113c3468b530d16) (w 0x1f9c22143a1837a 0x145c08184d707b6 0xda434682c50a2a 0x1a345a983a117d2))) (q (q (w 0x6f4227868b0a36 0xe8634382ff0c96 0x9143a986ef1341 0x1a342408015057e) (w 0x135e34281bd08a6 0x120426b82b90acd 0x1d4a26bc6850d1a 0x114c26b82c50e0a)) (q (w 0xbfc325840b0742 0x2df217fc687037a 0xa0428e80150ae6 0x19fa1d0c2890c96) (w 0x9f41b980cb0636 0x1264456817b065e 0x12bc28e84bd002a 0xa243258281021e)))))) (q (q (q (q (q (w 0x29fc2f982930baa 0x154c4c6856f0742 0xa4c148864b0baa 0x120c140828f0512) (w 0x208426f84850602 0x12f43058681095e 0x1a340de848b08aa 0x80c27a41bd85fe)) (q (w 0x145425184fd16a6 0x1d4c3ac868d044e 0x7340ad81570316 0x1a143378035039e) (w 0x74c25f84d50982 0x79c2ca81dd0c3a 0x18d2148c687037a 0xbfe346801509b6))) (q (q (w 0x2352180c5150d19 0x1b941d183e305fa 0x274c2b8875709d2 0x1204180825704a2) (w 0x2d4c17f88e90d0a 0x5430586810d16 0x1a340de81dd0c3a 0x3f2197c2890a42)) (q (w 0x7c400343738062 0x13f428284f50a9e 0x119c30586810a2a 0x1bb429b40078c6a) (w 0x23a43a9800709b2 0x77430e81e503c2 0xa24290868d037a 0x11b2003c64b065e)))) (q (q (q (w 0x9a2004c8d50012 0x13d42a981f10abe 0x9a629084fd0a0a 0x1564004c4810011) (w 0xc041d0c2510a9e 0x182c340822b04d2 0x7740f281e1002a 0xa441978289037a)) (q (w 0x26e2134c68d0902 0x1a1424082690ea6 0x192c148868d000e 0xd4018821a800f) (w 0x86e290815b039e 0x14542ad85050aa1 0x1a3414884810012 0x6f40f081dd03ca))) (q (q (w 0xe84340860b002a 0x1a04115821b0d0a 0x7840e980150c16 0x16540ee861d03ca) (w 0xa4434681bd03ce 0x28e433740098c96 0x235423682e5028e 0x1d3210dc481002a)) (q (w 0x54c0e7834f0062 0x11b410d8147029e 0x15b4240801511aa 0x18740e9850513a6) (w 0x18d40f3859503ba 0xbfc2278685119e 0x192c00480070d0e 0x182c0de868d0522))))) (q (q (q (w 0x1a1424085150d02 0x243a982ff089e 0x1a34343864b000e 0x146c4cc8536800f) (w 0x113c3a9868b16a6 0x1a340ee861d02b6 0x2457c86848013 0x155c0e58281028e)) (q (w 0x540038491031e 0x6f40ee861d03a6 0x1e148868d0d0e 0x26257851d0a6d) (w 0x60c14785050a6d 0x182c34084af0a3a 0x7740f281e1002a 0xdb4430414f837a))) (q (q (w 0x89c2b5866f0906 0xc6419889d30752 0x22b4145853b0a6e 0x5430586810cbe) (w 0x79c2ca81dd0c3a 0x12bc295868d037a 0x1a320a9c289000e 0x1e0a98007029e)) (w 0x63c0a7c0d31315 0x2a7 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2028466291749516060052333485178886),(3,117655328178238),(4,63779258589244),(8,515043509127709532471063355532),(10,14362107990),(40,53199082463666751791022216),(58,990894734506721437),(62,118209916428351),(65,963870386016215063),(117,990895282853224588),(118,1094503917570736158),(124,1089984367642452046),(131,5756068777307792465944),(141,1089999760805240938),(150,1040455770481934478),(152,34458075451054643992690728),(155,14905419600110310195234),(164,14630510679),(165,36876480744838482845556778),(167,133605361148074),(168,129207985979598),(169,1094503916765667503),(176,8486322025807343861928),(190,4280162597888548659282),(192,128101225758776),(194,10994736874783114616842),(195,133605830910135),(202,1053944579802652841),(203,103366643851418),(206,1360503366906196100025548455664108345833758754),(211,1058470170803519662),(221,20272633635745411254452314752592068630),(223,495422350444281870),(224,299616854350871959857212489762),(234,14315123789751940145186),(235,125359158263965),(236,1058448728716075159),(239,121506236194840),(247,99517681959056),(251,95663820357678),(264,508963937866612783),(271,8412683686994054316182),(275,113813010899089),(303,1026938926702100680),(304,126458401571015),(333,12685099164),(334,7969714099905612644415),(340,133604085973038),(341,1040450275608510671),(342,549489186278096927),(362,14942313105852063088706),(372,103366643851421),(378,8486475169637500305608),(387,102265185591326),(389,1094495120404390089),(391,114910240563337),(392,1094503917571219657),(393,119308287082633),(410,12550750269),(417,1067478470241165512),(421,15906209933),(424,102816619372607),(426,3800452665383265624078),(428,517964540790104138),(429,12416393279),(430,62126366629905),(440,1089990964712218714),(441,788217906391629969),(445,1026937277300465809),(451,517974436596113470),(471,837753099548024890),(472,62129386938445),(473,549505682710954013),(475,1035946125889749142),(482,36574249222369282846285874),(499,14430150809),(506,15638077608),(507,601692660793096607532994494490),(524,1026942225773822109),(529,1053963822531436699),(537,8080642293664194969750),(548,194620672491619),(549,194621209395299),(550,3959881776),(552,15705358563),(553,16242229475),(554,16242262243),(555,16443482301),(556,299615645683329272013247643682),(567,896308142450475111),(568,1089950282781990928),(579,15638249640),(580,15638003880),(584,129207784399023),(585,125358889861273),(589,486447588594638895),(590,36876480744837932821069866),(591,824246703410585742),(602,13429734148749316948012),(603,36875705900513246224801823),(604,15906717868),(605,15906472108),(616,119687788712478638835613742),(627,4243174525350109995037),(630,842269348257308817),(644,16443654324),(645,16443408564),(677,36574175471427834958241839),(681,14647165183078376472610),(682,3187043),(683,12617998506),(686,102816619479190),(688,3350827),(689,968374535870169230),(690,396364600662482975),(692,1022377595532795942),(693,15052993570294320398402),(697,6309335972843594014818),(698,122408203798455938494070850),(701,14610325769466728251436),(703,66524413354032),(704,6862733787605619916825),(705,222109000089699),(706,36876702132791714104836200),(710,15638143153),(770,1089995918286594247),(774,52230560677917),(781,299616854756740847033538379810),(784,8966104026902922125513),(787,111611974123661),(839,544987784935637017),(864,1094495120471548102),(865,508940846780317737),(866,126457662546031),(867,1035906536960811024),(868,125359158403281),(869,113813011112078),(870,252231819058208790),(871,15436464239),(872,279253966376927249),(873,4058747620858488348719),(874,103366643826839),(875,986402131606118542),(876,1058459725644292241),(877,508958988453543953),(878,129207784546474),(879,66528238960695),(880,1094503917638443206),(881,1026940026482163865),(882,544999334170386520),(883,12215238719),(884,837768498281513018),(885,495447642164674619),(887,752161617890566242),(888,1058466873409683663),(889,100615380738099),(890,1040456873416392902),(891,8523422700980246069390),(892,8412692695292820635790),(893,133603012305049),(894,8523418188582915293334),(895,8966158066798841749654),(896,8966176092744169619654),(897,1058448728514674830),(899,508940846511808544),(900,85769423659067),(901,10738720910),(902,1094498968626970687),(903,8670739917045080899614),(904,119309427744884),(905,55314923963859949501300806),(906,128657491705979),(907,12483739711),(908,15435948139),(909,120960977617055),(910,1040440377856114857),(911,481917598943272974),(912,12483674175),(913,113812742217870),(914,96217938968721),(915,914282407577477202),(916,16443408569),(917,4464621033075656671270),(918,544997684231733304),(919,1044962122311065775),(920,32988570320927),(921,114359947468889),(922,932341340871843994),(923,119309226336310),(924,32989308649504),(925,119861130018911),(926,119859250683962),(927,133605428519099),(929,1026942225773895887),(930,1040449725382910154),(931,62129386938385),(932,711647911263723535),(933,125358554357967),(934,117661569892447),(935,12215115830),(938,1040432131183337622),(939,66528171753532),(940,963869287847886934),(941,113260301770782),(942,103366643802285),(943,10603716638),(944,87971601793177),(945,102815075917977),(946,133606032556210),(947,986391133402873998),(948,120411020517526),(949,1058448728581857446),(950,1062978718233223343),(951,932341340804694166),(952,118210050654367),(953,1094504467595583658),(954,5866749241205663326232),(955,120410952958111),(956,1094503917571162290),(957,36876480672772091640733722),(958,963865988372881454),(959,7674777888649368551568),(960,125908443971679),(961,3948026620171965292614),(962,128653464559646),(963,1040432130981970062),(964,1053955573106466846),(965,63229301342270),(966,134706080940236),(967,69823878640316744065187990),(968,119857371611231),(969,113260301844575),(970,117658348355679),(971,30789547065375),(972,8929278060856559296542),(973,16309330130),(974,4058499894839288782862),(975,118761685950623),(976,15704383591),(977,102816686727318),(978,102816686727321),(979,15704899695),(980,119305132736568),(981,4464503913093844484121),(982,34088618819613),(983,544999332425170969),(984,4243030393119402549274),(985,4464621033075992485968),(986,990912328639324365),(987,12416630957),(988,8486484158686758821927),(989,549502933797789788),(991,4464621031426389434448),(992,102816753819802),(993,86869271273502),(994,128649974456375),(995,828762947891413043),(996,522480784800964637),(997,1035945575932575886),(998,62129588371516),(999,549505682710872114),(1000,4464621029225755181073),(1001,1053944579131490446),(1002,97310940299296),(1003,103908010033184),(1004,752135226389880854),(1005,10201014327),(1006,932356735510732854),(1007,990912328639144095),(1008,544999332492271641),(1009,100616455323807),(1010,33249260347934903093248014),(1012,549502932388110365),(1013,544969643463671840),(1014,279255616248348701),(1015,1058448728581857422),(1016,517946396499173414),(1017,4501523521823851372599),(1018,120410953302203),(1019,116009215451290),(1020,33249260347934903160397838),(1021,252231819058208793),(1022,120960977617083),(1023,103915594293390),(1024,96218677321870),(1025,36876296268389994524532783),(1026,1094495670428672202),(1027,806178421918326822),(1028,1058466323049865370),(1029,11678122033),(1030,9664077871),(1031,134698295427128),(1032,129207382008015),(1033,14765744330),(1034,120960977641626),(1035,67077592039471),(1036,14698496159),(1037,118211393167510),(1038,118210788810902),(1039,1094495120404332698),(1040,62129588273200),(1041,119307683184790),(1042,8486326530506415726742),(1043,4058752127206894788655),(1044,129207314784410),(1045,1026942225773920456),(1046,129207314825421),(1047,544999334170386488),(1048,8412710711340798935190),(1049,936862535503962271),(1050,114909636640910),(1051,990912329042026706),(1052,118211594494102),(1053,125358889951436),(1054,118761685475478),(1055,549505682711003218),(1056,12416557208),(1057,120410617782426),(1058,1026938926232289430),(1059,1026942225236975816),(1060,125359158419656),(1061,66528171851832),(1062,116009215451286),(1063,121510464577686),(1064,65289927300507802853957782),(1065,995405479415865374),(1066,102815746965555),(1067,121506706440334),(1068,36876517660835281210138679),(1069,7969961829225159319755),(1070,4464621033075992485936),(1071,8375371309099063795786),(1072,62129588469840),(1073,8560329705972183711912),(1074,1035928531555958934),(1075,1035928531287408799),(1076,125908712800351),(1077,119860592836703),(1078,981897980679020598),(1079,981897978665754648),(1080,601675433157490283339464499238),(1081,1094477526070509718),(1082,119861130412127),(1083,125908444364895),(1084,1094477526070542490),(1085,134698362437692),(1086,963883579619401744),(1087,279807395206457740615961870370),(1088,117661569515615),(1089,396364601467789343),(1090,427872754080096273),(1091,837756402579406875),(1092,279253966443978769),(1093,927840490828922958),(1094,4464621024824554364945),(1095,1058470169796755610),(1096,1094495120471548054),(1097,133605831188693),(1098,1094498968963555482),(1099,12550660249),(1100,1058466322915647686),(1101,100059383775257),(1102,1094498968359362743),(1103,133056142303399),(1104,101167352160406),(1105,8634067138824709456076),(1106,986391685037965471),(1108,8670992143371883397274),(1109,71032767710572707816292511),(1110,62129588420682),(1111,62871485144761566481203340),(1113,1040449725517127830),(1114,549490836887814191),(1115,126457998663854),(1116,1053945129088696474),(1117,716156463458951310),(1118,1099011914909311159),(1119,932347937874485393),(1120,986376289995956366),(1121,128657021952174),(1122,60479448506430),(1123,126455716888743),(1124,36875595084923771172503583),(1125,3800425643785434161174),(1126,544998784414572632),(1128,87971601817753),(1129,133605160050871),(1131,10671595673),(1132,12214329398),(1133,14497276083),(1134,1022377595532795974),(1135,409861654911008797),(1136,1058466323251216591),(1137,1026942225773961431),(1138,279256166004138009),(1139,87421510402081),(1140,127008761110703),(1141,544969643799085081),(1142,101708986581021),(1143,544999332425162777),(1144,87421510426774),(1145,30239791251481),(1146,8486466158589753508040),(1147,5829716126075961671710),(1148,3959816224),(1149,8486331036855090659496),(1150,118210788794518),(1151,16376553698),(1152,133605831123122),(1153,8928935766943175507998),(1154,116010826260658),(1155,1044962122311065769),(1156,8560329705974331457736),(1157,8043600137797717377053),(1158,1058470171944542412),(1159,118209178165311),(1160,127008090284233),(1161,133605831114962),(1162,133605092802710),(1163,73752592536779443454320793),(1165,846779545021571226),(1166,391843957598208031),(1167,8707921672962785788108),(1168,508965588342366287),(1169,1094503914618085530),(1170,101708986712096),(1171,8634058125577939419334),(1172,50033282244637),(1173,302093943761135745602945490992),(1174,59379735289885),(1175,32438814482449),(1176,95668317429823),(1177,20273181387086684332415868167023722530),(1178,810743601982406719),(1179,102816216899757),(1180,124802153930826),(1181,1842027227269890082),(1182,8117288055794293751948),(1183,1022379245001465935),(1184,87971601801358),(1185,87421711761558),(1186,101167352135839),(1187,133603012305055),(1188,129207784677578),(1189,1022384193407967314),(1190,279253415614455833),(1191,3948026620722459328591),(1192,544983389170819097),(1193,1094503917571113162),(1194,67077994676253),(1195,67077994668061),(1196,972895731106177177),(1197,66528171745309),(1198,1022384193340588082),(1199,100616052662426),(1200,7785440296906305273947),(1201,4464621033075992297545),(1202,66528171884636),(1203,14497276102),(1204,106994436563929452900040754),(1205,1089999768255258822),(1206,8412683683694915084441),(1207,824258249557745814),(1208,8966176092744169717970),(1209,1094504467595583690),(1210,972895730301067417),(1211,120960977617053),(1212,990912325283471514),(1213,4501501008774590865485),(1214,1094495670428696791),(1215,544998784414605404),(1216,127008761258150),(1217,101708986810400),(1218,16443408573),(1219,73450951463264434129682638),(1220,120960977658043),(1221,133603213525146),(1222,103366643671197),(1223,129207382008013),(1224,15772377293),(1225,101167351980187),(1226,127558852821063),(1227,66528037265449),(1229,1058470170937868475),(1230,1094493471136932041),(1231,1053963273782280396),(1232,1094477526137757862),(1233,972878685320454280),(1234,2150183021712667094620374800023562),(1235,601709892008019875145216278732),(1236,65288783422205408773849233),(1237,113261912383542),(1238,133605831172274),(1239,133605831172279),(1240,8412701699742960402574),(1241,1094478076094898330),(1242,101167352135835),(1243,73450729886136926427529384),(1245,129207784661194),(1246,1044962122311327951),(1247,517963990832963654),(1248,8486479672687237652682),(1249,120960977592525),(1250,1103511116020621519),(1251,127008090284239),(1252,129207784661199),(1253,8412701696994047139994),(1254,118761685901513),(1255,1040445877025063113),(1256,1026938926232305817),(1257,15089945614031377539106),(1258,1026942225639629000),(1259,133605361270938),(1260,7969714103204617330824),(1261,133605361270971),(1262,8006855317922267128010),(1263,1058460275534569670),(1264,133605160050838),(1265,70730683825120790760251596),(1266,8634058129426297249993),(1267,828762948696793241),(1268,1103498469220696214),(1269,508965587066945553),(1270,806211411226935378),(1271,133605428519069),(1272,1040450275608486039),(1273,127008023109787),(1274,1040456873416532166),(1275,4464630029828476837910),(1276,36574175502956330415161377),(1277,8117414171977224265882),(1278,1058449279075868826),(1279,133603280773274),(1280,133603280773277),(1281,98416962281626),(1282,69823399119559065651757167),(1283,1058448728716075162),(1284,1094503917571096746),(1285,102266796204086),(1286,7382745147),(1287,6457126115804482863136),(1288,8486430115490425069607),(1289,508940846780244000),(1290,66524614664224),(1291,549489736235261984),(1292,102816485294234),(1293,819754099772031030),(1294,128655075172406),(1295,133605831155925),(1296,1022384193743511634),(1297,1094503917571219669),(1298,1035927981598785678),(1299,1044962122311000233),(1300,124807925784691),(1301,12214255646),(1302,87421711761550),(1303,102815008792718),(1304,936862535235526815),(1305,8634058125027915120782),(1306,8670987648019868377263),(1307,133605831172283),(1309,1040428282691272873),(1310,66498447071048940483936400),(1311,36876185524866912287842330),(1312,8523422699330979070151),(1313,52230829309984),(1314,69823878784448976383066262),(1315,6161707950666083065870),(1316,5829720629674850369565),(1317,62129588273169),(1318,986391134678106271),(1319,1094498968695120082),(1320,120407261962393),(1321,55314481242008778347135058),(1322,427874403884441625),(1323,103915862720668),(1324,279253416822382614),(1325,846779544954421390),(1326,8634112156677162000526),(1327,1035948325248549014),(1328,1094498968963571890),(1329,8966144560948835467414),(1330,62126366654481),(1331,1040432681274695830),(1332,932345739924988058),(1334,752135226322731030),(1335,16443449524),(1336,87971601784974),(1337,1040455772025569454),(1338,544998782937817117),(1339,508958988453486609),(1340,427872204324282385),(1341,1040450824827379878),(1342,549472143847800858),(1344,1035914783298019358),(1345,8523413693780991590574),(1346,508936997617008665),(1347,118208171557006),(1348,4169392032862683004953),(1349,125908511481958),(1350,56826413414915290053197854),(1351,8523422703179806228630),(1352,508967234186854414),(1353,120410684514446),(1354,7489927593561005318186),(1355,36574249222369283047620663),(1356,101167352037527),(1357,12349530278),(1358,7600770183740147687454),(1359,16376553623),(1360,4501528034769931788338),(1361,810742502202261534),(1362,62129588363293),(1363,8412557569709665771688),(1364,1094498966547349654),(1365,127005942538415),(1366,102815008735374),(1367,102815008759950),(1368,8375371312398068310103),(1370,69520872336584250657857686),(1371,12416606375),(1372,1040455773099507878),(1373,1094501713648107550),(1374,14698143897),(1375,1094503917571063974),(1376,1094503917638443174),(1377,102816753819818),(1378,101716571013289),(1379,127008760971335),(1380,32342566113845914739662862),(1381,118208238706845),(1382,837765749569536142),(1383,1491007),(1384,842269349196808334),(1385,87421443293326),(1386,1094501167718318230),(1387,6899884020519520125071),(1388,833262699832221838),(1389,1053962723422486682),(1390,119858981978175),(1391,12215115839),(1392,819754099772031039),(1393,100066027626524),(1394,1058470170803527855),(1395,1053962723153674399),(1396,133053121708095),(1397,121510666248348),(1398,120960977436859),(1399,120410080772283),(1400,8080516164286922604572),(1401,134156727500955),(1402,134156727582907),(1403,1053929181807484958),(1405,125358554357905),(1406,544997684567400495),(1407,65289410570967669760229521),(1408,990912328639144093),(1409,15638143144),(1410,7933045794488340832286),(1411,114910240571529),(1412,8523413685532976595112),(1413,71032915316044996990574763),(1414,1058472916629209118),(1415,128104850071694),(1416,70730646931632093518160014),(1417,102816686727327),(1418,8634098642579275219111),(1419,117659958689855),(1420,4501284809600976281629),(1421,65288783476248604570755208),(1422,7600878243190485016591),(1423,549497984720027695),(1424,4501523517975896342554),(1425,463919145969926223),(1426,62126165450784),(1427,133605830852786),(1428,1058466322848276625),(1429,544997684231815238),(1430,73450914556265487358607560),(1431,8670996655768945770638),(1432,851281496925184150),(1433,100616052662429),(1434,133602945056927),(1435,515045623493308057539496787994),(1436,127008760987814),(1437,111611974221965),(1438,515044415822092257841722302606),(1439,101167351988383),(1440,96218006151313),(1441,100616052662414),(1442,824246703410593945),(1443,121504155983932),(1444,129207784276138),(1445,1089997561312190569),(1446,1053968764226060393),(1447,98967590600824),(1448,932346290217803935),(1449,1089988765688963158),(1450,7932924208294122405951),(1451,36876296268389995665547306),(1452,968375087236792473),(1453,1094498966815842487),(1454,1026942225639727261),(1456,16242221173),(1457,1089970077414260853),(1458,124806650757288),(1459,8412557571359201657000),(1460,8929151952371149840465),(1461,4501523526773063172146),(1462,133049028092016),(1463,100063410806838),(1464,129205234262191),(1465,1099011914909573335),(1466,544759811656337896240399081514),(1467,990912328102273181),(1468,62129588371485),(1469,9002956961759147999262),(1470,1094478076094898346),(1471,102816283967639),(1472,1040418382992457758),(1473,8080619744877047865404),(1474,842260002139488286),(1475,68613513974664914764382374),(1476,1040432131183337627),(1477,129207784317098),(1478,127004197216286),(1479,103366643867802),(1480,4501550552769545199676),(1481,1040432681274720431),(1482,8523364137141049614495),(1483,63779392733234),(1484,8375664084311025746090),(1486,59380003995677),(1487,66801232180508277658476742),(1488,128658296397871),(1489,3947882487940049616922),(1490,963853886832238615),(1491,4243030392569445408790),(1492,113260301639771),(1493,1035926881885814886),(1494,1035927977906790439),(1495,134156727763095),(1496,4058639521273291726862),(1497,3210012722792375828511),(1498,3210012722242284470303),(1499,549472143847866394),(1502,8966176069101918019757),(1503,16443449529),(1504,36573806464468972835561497),(1505,279256166004154393),(1506,279256165937045529),(1507,134156727550135),(1508,355810761995763743),(1509,252227419803738129),(1510,1294399),(1511,4501528033671762116657),(1512,128656685785135),(1513,101716705263788),(1514,62870562861605474578579596),(1515,1035914785915191329),(1516,1099011913835569335),(1517,3468402267055859392538),(1518,8744693534779314937998)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2567623,get4 s2567623 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2567623 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16d2003c0070d11 0x2f34122825713ce 0x281a0c1c007162e 0xa843258207019a) (w 0xa9430e8b17179a 0x2542ae41bd800e 0x2f34134c15b0437 0x1874150864b162e)) (q (w 0x1242145c007054a 0x192c0de828b08a6 0x1c152861d0542 0xa2e04a8872837b) (w 0x192c386845102b6 0x187458b8bcd0542 0x279a148c007054a 0x60c41742e586b6))) (q (q (w 0x23a45cb868503e2 0xa44345845516a6 0x18740de86890d1a 0x1c00a82a5162e) (w 0x560e48aac800f 0x23220c1c39d09ed 0xa8416041bd8542 0x15ea17fc2890523)) (q (w 0xa842a443018aa6 0x1d34191873a865f 0xe8605f8bb68663 0x270a1d1c24b05fd) (w 0x340eb43e3882a 0x14841508b188817 0x135e15086ea89ab 0x1ce226dc2a10f61)))) (q (q (q (w 0x7d45db450f83ce 0x153626084e08a27 0x23e22a7c52b065d 0x6e43f8455183ba) (w 0x99e15082668ab3 0x156e14680b909b5 0x20822afc2a1163d 0x1404275456786d2)) (q (w 0x11262bb81370892 0x12a2280c0830be5 0x241a2b6c1a1035a 0xa04398456f82ee) (w 0x86410e823c8ae3 0xb601681be847b 0x1ab22bbc4ff0bc5 0xb022bdc7190f42))) (q (q (w 0x147c34a460b8496 0x92c2e646818a3a 0x1bb628d86988dd7 0x9ec13f81a3053d) (w 0xfde28f83f68e0b 0xf32386c7ad0bc9 0x2a023a0c2c9059a 0x1d463c285ff01da)) (q (w 0x1bb23a9c3db1105 0x146c35b46ed8a3e 0x12f434b47b18a3a 0x131c25e86788f7b) (w 0x220e18a800e8fcf 0x229e26784cd0ce9 0x19cc48484cb0d3d 0x22c622f82db08c2))))) (q (q (q (q (w 0x23260c481e90399 0x16b2467cb1d0bd5 0x169a44dc7db1136 0x23561e08083010a) (w 0x24723fcc4cd0ff1 0x92c38349078496 0x266601381c29233 0xb24dcc6a90289)) (q (w 0x130c33c402d83b6 0x92c2c741db899e 0xa4c2f049e78b46 0x178405d86969473) (w 0x17ac30586028177 0x29fe1228b5894d7 0x1ce2540c2930ead 0x6de29e826b036e))) (q (q (w 0xb9c413426b817e 0x2a8629e8aa08e73 0x2a6a559cb810bf5 0xa241354af982b2) (w 0x18da135c52d0a92 0x8c233fc67f010e 0x1c1c51c4b178372 0x5ec0df4b198582)) (q (w 0x1b3c22787a6837f 0x2c7e2908656963b 0xafa5acc01f01cd 0x96c4d44b5f848a) (w 0x9ae153826a9353 0x1a5a153c51d0d69 0x15540ea4b978a3e 0xa5c14a8aa283ab)))) (q (q (q (w 0x1bae37585e48aab 0x2e6e319824b0cf9 0x2ee650d824b169d 0x39a5ddc2a50585) (w 0x5125efc299035e 0x20bc32d4be18342 0x1ae25f1c6530cae 0x19525f2c65b0a56)) (q (w 0x5fc35a4be78a42 0x14742fe417f8cae 0x2fae293860097d3 0x1ba239ec5210e79) (w 0x146c32c46e98a42 0x147c2cb4bed8a42 0x2fc628f869297df 0x2fce292852d0cb1))) (q (q (w 0x2fcc32685270d31 0x2fd6353814497e7 0x28fa5fbc2e70d5d 0x16640a24a3f8a52) (w 0x2f9e28e8be697f3 0x9025fdc323034d 0x57e0af88fb00ca 0xf6247dc9c50e51)) (q (w 0x27d41eb49c588e6 0x2ffe3c586ba97fb 0x2ff61788a8b17f9 0x27c2600c6e50bb9) (w 0x119c1788a8b13ea 0x2ff62338bfc93e3 0x11d2601c8b707a9 0x8144324c0588c2)))))) (q (q (q (q (q (w 0x1e8a604c099180f 0xbc41eb4c0b8132 0x26d64da827a981b 0x3a2607c4d50bc1) (w 0x22c4504c118192 0x46e257811a9143 0x26ea609c5db0289 0x27cc01e49bb8642)) (q (w 0x305604d80fb01fe 0x108a60bc0cf12bd 0x6cc1a544238676 0xd2e04d8b548367) (w 0x23525aac29505d1 0xa8413648d58456 0x237e15088de84db 0xd525d1c2a11745))) (q (q (w 0x10943c143558852 0x1b5603286d48f07 0x1b425e2c2a31789 0x87459846d1854a) (w 0x4ce09981c09663 0x157a0e0c52510b1 0x116c18045258a56 0x116e15787f88603)) (q (w 0x2f2a016c4cf0059 0x132c39c452b821e 0x1ce615789188abf 0x1faa3fcc2a5057d) (w 0x10b445a47eb8546 0x139e15084e690b3 0x29aa24ec4c50939 0xabc0dd48b58ebe)))) (q (q (q (w 0x246622784f28377 0x2e9a535c2b11765 0x12fc42e4ba78542 0x28fe2128a3e90bb) (w 0x2162099c45d0265 0x15140db42b38566 0x117628e8b90836f 0x1eba24ec5230939)) (q (w 0x170435e868916da 0x216654e85fa8f5f 0x2a7632982e70c91 0x2e462e185270b5d) (w 0x173a1d7c3af0c95 0x16225d9c64d081a 0x41c2d3410b8216 0x41c082810a820f))) (q (q (w 0x42e5f98548820b 0xd523e8c7d10cdd 0x1d0432f4bcb86de 0x2fce0d88b488e83) (w 0x1daa0a5c4af0295 0x13fc5a5476b82aa 0x1abc26586789697 0x30662a486c58d8a)) (q (w 0x14ec29b840d0aed 0x1aea60dc53706e2 0x146c35f4c1d8a36 0x3086102834a983f) (w 0x2d8c28a84811755 0x20ec17a4b6397ea 0x672611c397105a 0x27c45fe419d90fe))))) (q (q (q (q (w 0x2ff61cb840093e3 0xf642398bbf09f1 0xe6c3f188d30412 0x19d227ccb3f0136) (w 0x4442c54bbf898e 0x41608281070b8e 0x41e32b84bf0ca5 0x195a5f5cbeb0bd9)) (q (w 0x149c32d4c258a4e 0x30a603e8b3e984f 0x15ca377c4450ddd 0xb8c5954573888a) (w 0x1af425f86b29857 0x30be0338406985b 0x21ca618c0990ed1 0x18a2412c207104a))) (q (q (w 0x47c3b14629854a 0x1d8e01888ba823f 0x9fa45dc06d0485 0x4940554c33837e) (w 0x2642ae4c3580e2 0x30e609280e4986f 0x63c61dc20504fd 0x90c37784fa987b)) (q (w 0x2bc18980aa8ddf 0x1bbe24086ee8627 0x30fe32b852d0d2d 0x2192620c00d00a5) (w 0x148432d4c438412 0x311e28f869a988b 0x1ae2624c3230f95 0x30845e64c4b8a3a)))) (q (q (q (w 0x313e45b8402989b 0x1ca2482c06d1209 0x8244a384f70772 0x2efe5df86ac98a3) (w 0x19da54ec5211539 0x2efe5df84c50996 0x314e2fd84c50bf9 0x3156034806b09f5)) (q (w 0x2eda62bc73d065d 0x1a1a379c2c10de6 0x19c2343c5fd0856 0x2ea65d485f5085a) (w 0xf0e2a183c308d5 0x1b92235c2070e39 0x1a7c353871d96c2 0x20ec62dc6ab18b3))) (q (q (w 0x10b43394c5d87b6 0x10b433a4c5f8bf2 0x4342d94c618bf6 0x17fc216867898c7) (w 0x7440b78aa698cb 0x10b42d94c67839e 0x1eb42e34c698b4e 0x1d1e240874698d7)) (q (w 0x17ea636c149000d 0x1a42637c693084e 0x19d2638c5f9084e 0x19e2639c693084a) (w 0x165a63ac697084a 0x10941b84c77884a 0x31e628b837181f2 0x275a63dc451135d))))))) (q (q (q (q (q (q (w 0x17b24ebc32300c6 0x275c63d4c7d889a 0x8241ce86ee93af 0x1e5421585ff0bf6) (w 0x150c6218037000e 0x1bbe4eb8c7b1892 0x33c4af84390805 0x1bbe377874d073a)) (q (w 0x1144416883b11a5 0x1bbc1cb879b135e 0x1a5c21385fe8ddf 0x187c21385e893af) (w 0xf443a583608bd3 0x109c2d34c4387ca 0x1b943c84c498b6e 0x234c27b83db09fa))) (q (q (w 0x87a63dc2090736 0x31fe1ba874b071a 0x31b44eb8c7b18dd 0xf943944c7b8dde) (w 0xe6c469894709ee 0x31ec3778c6d0412 0x17ec47b86008ddf 0x1a1421585fa91ef)) (q (w 0x1a2421585fe98f7 0x1f0c1e186e49903 0x10ac24086010f32 0x1bbc0038c838f2a) (w 0x22b2642cc8118f6 0x27246424c87888e 0x1d3439d86ef08a6 0x206c12f821e990b)))) (q (q (q (w 0x206e42d840084bf 0x216e18e8c5b04bd 0x216c409841518b9 0xe6461883b707b6) (w 0x216e64286ef0132 0x233447b84270d31 0x23de1ed89d718de 0x236c4b3846f0485)) (q (w 0x264377854311ee 0x31bc4eb8481190a 0x1a5421385fc88df 0x1e4442d846e91ef) (w 0x25fc355446f90b6 0x216e35386a90d46 0x19da4b3c42d0cf5 0x180262dc5fd085a))) (q (q (w 0x109c300496792ce 0x14fc29b4c858d32 0x1a9c3df86a29913 0x14fc2a184968f7f) (w 0x20560678814892f 0x16ca19ec33d1025 0x10a433e468f8d1e 0x29a46274c8b8d1a)) (q (w 0x305a627c46f019e 0x313c2378c8d8872 0x10a4347867c989f 0x1a143e8868c8d1f) (w 0x48c43e81e70d1e 0x11bc60b81030242 0x297a342cc4f1102 0x11bc62786850136))))) (q (q (q (q (w 0x300a347cc6d0d0b 0x1f4604d8a691046 0x90c21f81551569 0x1ac03483d510ca) (w 0x1a3c237809b0fa2 0x21ac1b8882e8d1f 0x26c1db8905048a 0x1a3c43a8c7318ea)) (q (w 0x11be377846f0d0a 0x1922342c09914bd 0xb046358289085a 0x1932347c54704ae) (w 0x192a377c649084a 0x17b23e8c42b0936 0x14fc2a187d11006 0x126c0ad877c8fa3))) (q (q (w 0x17b403180690486 0xc6423787fd0806 0x1cec40983310d0e 0x1df446187d08937) (w 0x126c1ce845511d2 0xc641988687095e 0x1cec003842b1026 0x171a24dcc8108de)) (q (w 0x12bc003842b173a 0xb8417688990d0e 0x102420a8413082e 0x1e0439d8c810936) (w 0x27d224dc46f0e9a 0x2494482477d980a 0x1c6c08181231016 0x151c0678c1714d2)))) (q (q (q (w 0x31b424d8c8d0936 0x16cc446887c8fa3 0x220408181210246 0x305c43a48038852) (w 0x1c214867d1006 0x245224dc7d10936 0x1bd422a87d18132 0x271c1f4883b13be)) (q (w 0x11bc2338a8b05e2 0x115437a49158936 0x297e1cb89f5879e 0x29a6324842d0bd9) (w 0x2ad624d843f1861 0x1a3c0f680110209 0x90c420815902b6 0x26403480c9047e))) (q (q (w 0x26242018401067e 0xfa441d8c6914be 0x11bc55a844307d6 0x24543c98c5f0936) (w 0x110c4c7883a820b 0x317c24d8105156a 0x25fc62d4105922a 0x259c347c79318ca)) (q (w 0x297e4a58948931f 0xe141fe84ff131e 0xbbc36083d312ce 0x1054209883b05c2) (w 0x317c3c981050812 0x245424d846f0a7e 0x26c4118c30820b 0x416082849b019e)))))) (q (q (q (q (q (w 0x1b6c4c7cc770b25 0x2ad2601c257156b 0x95c0818c750246 0x21ac5d4812110de) (w 0x110a55ac915020a 0xdc455a8b3f0e22 0x2454082886b1752 0x48c601886e8e23)) (q (w 0x1c4427c81030242 0x31d424d846f10d6 0x213c48a81051752 0x126c0828ba90136) (w 0x10942eb4105922a 0x13e63d6849b8ba6 0x30c2388c3710a71 0x1d34427c1050876))) (q (q (w 0x10ac2f649159752 0xe2c155464b8c96 0x4141ba874b1076 0x2ad623784671516) (w 0x14fc4f88a210f21 0x20ec1558385190a 0x4141ba84671516 0x245455a846f122a)) (q (w 0xda441086869443 0x24541be858b03ce 0x1c2158c81020a 0x252e1c2894a9043) (w 0x13fc41086f1121a 0x1c3ca842b0c02 0x41448a83750a7e 0x11ba410ca210e76)))) (q (q (q (w 0x2886082842f138e 0x288439d87810e85 0x20864108915020a 0x1d2c41d838d0555) (w 0xdd423784671516 0x28864108105122a 0x12bc4d78445092d 0x238420086870632)) (q (w 0x32043a587430722 0x2084510873b0f02 0x1f8a24bc105122a 0x10f457d8c1502b6) (w 0x11bc24b810507ca 0x213424b443d90d2 0x208422081049043 0x26c427843d07aa))) (q (q (w 0xbc4422443d892e 0x26c21e83751516 0x125c082846f08ce 0x125c2208c16887b) (w 0x41621e8c6d020a 0x4142f5842d0c65 0x29a44c4874c885b 0x11be4178c60887b)) (q (w 0x1ea422181031485 0x10f412584ff0512 0x10f621689670f26 0x1d3224bc7b51145) (w 0x10ec1cc87b5906e 0x20ea21ec43d0e9a 0x2045d34821863a 0x213e1258a96908b))))) (q (q (q (q (w 0x2386082842b0bd6 0x11544f8831d18b9 0x26264ee8400922b 0x1bc248ac43d122a) (w 0x10f448a8899079e 0x24541cc8836922b 0x17ac2158634922b 0x10ac30049dd820a)) (q (w 0x10ac47086009443 0x1ff2470c0070c96 0x192c17682e10756 0x18042fd8a970efa) (w 0x32043ed842b1906 0x124c4ee8455000e 0x1e0421e83e30f2a 0xcc440943ab922a))) (q (q (w 0xeae48a83ab0663 0xa041498af104f5 0x18041e281f10582 0x1e5421588e10496) (w 0xeac22180070206 0xeae2a3891513ba 0x117c35589f118b1 0x1a7a1e2c3db1076)) (q (w 0x1aa45b086a302fa 0x5f61c2838b0e96 0x24341c5845f0e95 0x206a470c3750de2) (w 0x238422a89f102fa 0x10f41d58375078a 0x2d4c27f8a2082fb 0x1d2c1c987fc878b)))) (q (q (q (w 0x10f40be83ab0f02 0x10ac42786008757 0x27741d580070c96 0x162a0bec17d0f2a) (w 0x18da1d5c5950856 0x10f608285eb084e 0x165663784810dbd 0x2ea439d89d713e2)) (q (w 0x32143c884ff087a 0x31ba325c45502fa 0x20ea36fc4af0f66 0x1d144e3884f863e) (w 0x1cec4eb88e18b2a 0x13fc21e8c711752 0x5f43258c850f22 0x31c441d873a8c97))) (q (q (w 0x27c44a582aa922b 0x2ea4642873b0a7e 0x162a48ac17d122a 0x1652213c597084e) (w 0x192c1ba89d7122a 0x32145d4879109fe 0x31920bec17d087a 0xe5c2008319115a)) (q (w 0xb74489844502fa 0x5f41cb8c5b1146 0x165441088368b2b 0x5f41cb84010f36) (w 0x165642f8a1e8803 0x192e2a387d914f5 0x165629f85430b29 0xb84325872d18f5)))))))) (q (q (q (q (q (q (q (w 0xc7424988d50b2a 0x12bc12588130632 0x1d340be80071902 0x1e5434389dd0f02) (w 0x171a2cac3db0802 0x1b6c3d683ab0252 0x320422181030a8e 0x1e5412580070856)) (q (w 0x292c1d5464b93ba 0x3204325836906fa 0x10043a686870b2a 0x100646a85008757) (w 0x1bc4416883b0f69 0xeac0be83970f36 0x24e2198c3ab0662 0x1d14178877d0632))) (q (q (w 0x14063968c6e8757 0x312412689d70756 0x10f45d483db07d6 0xcc439d879111ee) (w 0xe6c46d84fa8757 0x2ea41d589c708a2 0xeae198817d0e76 0x31bc25787b30f21)) (q (w 0x275c41d838d0556 0xeac1b483750e96 0x31c45d4854311ee 0xeae0be83310e76) (w 0x14063a2824d0a01 0xf6c1f5884f1892 0xeac4eb8791087a 0xcc439d8ba918e2)))) (q (q (q (w 0x19446e84fa8b2b 0x31bc240854307aa 0x1e440be8595138e 0xd84171873b13ae) (w 0x5f41cd83311752 0x17a2325c3310e76 0xd7c2518827144a 0x236c1e984fb05c6)) (q (w 0x31bc240864b0736 0x1e444eb8595138e 0x1cec21e81050a86 0xcc45d483ab02fa) (w 0x1e44125843c8757 0xdf421345958662 0x109e1988ba90756 0x2340f388891891))) (q (q (w 0x31fc4eb8595084e 0x1cec5d48c710756 0x5f62a3817d0662 0x1a3a198c24b0f25) (w 0xeae0be89670812 0x297a198c3310859 0x14fc1e9838507fa 0x13fc20a8c5f1076)) (q (w 0xbbc237442782fa 0x1e4c63284ff084e 0x259c17083ab0662 0x5f4209841518be) (w 0x18b41498bba8663 0x243442d43ab8bca 0x271c175845305c2 0x10542048431173e))))) (q (q (q (q (w 0x2d8c35544278826 0x10b60a1813d0282 0xcc60be84270661 0x244c632848111b9) (w 0xb8c1778c610f26 0x150c41d82e10d82 0x1e6c0be84150826 0xb82213c331072e)) (q (w 0xe5c3cd883b0c42 0x104c20a8331084e 0x10d40be433182fa 0x10ac2e343318662) (w 0xcc40be84170baa 0xcc412589dc884f 0xf144178c7a8857 0x11d2237c3311902))) (q (q (w 0xbb444c84550302 0x1d0c1e2842b08de 0x10543c082e10e9a 0x1e54198817d0826) (w 0x10c40be43c58662 0x109c2048b9c8857 0x5f41988c81095e 0x31ea213c3310d0e)) (q (w 0x254c22282e31656 0x109c191890d1132 0x1e043a184151902 0x1e541e2874d02fa) (w 0xcec4f143318662 0x25fc4eb43c58e8a 0x32143c8840911ee 0x10f2213c33102fa)))) (q (q (q (w 0x1e4463884ff11c2 0x1cec5d4842713ae 0x5f421a8331190a 0x275428081de884f) (w 0x10f45d483db07d6 0x31c44eb873b0f22 0x244a21ec33102fa 0x1144449846f8736)) (q (w 0x2ea40be843d138e 0x2794198873b084e 0x10f61988ba90e76 0x275c1c682ab0dbd) (w 0x10f41b4842f0e96 0x2ea40be854311ee 0x1cec213879118e2 0x211c4a4442f8662))) (q (q (w 0xf4a21ec8931226 0x31bc215839b1856 0x275c21e8445089e 0x1cec3c88c7102fa) (w 0x5f6198842f084e 0x109c0be83e91339 0x5f61988ba90e76 0x161a198c0d11235)) (q (w 0x44c5214427822a 0x10be573817c8857 0x126c00f80c11279 0x14061ed8c7888eb) (w 0xfac4378a77131d 0xa4c472459598ea 0xfac43785e98a8e 0x21a441d859508ea)))))) (q (q (q (q (q (w 0x1d3c21f87db085e 0x10be1f5817d020a 0x10fc23ac77702f9 0x188612685e88b2b) (w 0x1cb4639839b12e1 0x93443483e507b6 0x41443683eb10de 0x93463a850110d6)) (q (w 0x1654436886b10de 0x10be1f58105085e 0x126a212c4250d29 0x10c421745018bd2) (w 0x10962128676885f 0x5f4082824b0e9d 0x17a6081860c8b2b 0xa4c306c4ff1911))) (q (q (w 0x29dc2d2464b895e 0x100a343c5e10b12 0x17a434340f581ea 0x110c08e81210246) (w 0x17a6217859502fa 0x2dcc1498b610a71 0xb8422f84650bb6 0x102420a8413082e)) (q (w 0x20aa2f4c53f0bd2 0x48405784430776 0x414122889b0122 0x1c32343c6ab02fa) (w 0x151c2218103023a 0x1aac343884902fa 0xf522f4c42f0bd2 0x13e207ac17d01ea)))) (q (q (q (w 0x151c2218103023a 0x414436824b02fa 0x13e62f4842f10d6 0x102421287cd18e9) (w 0x13e40eb849b0526 0xbd2212c5e910d2 0x10f422786878736 0x17a443484f9085e)) (q (w 0x21344ac4425884a 0x1094388442f8122 0x10240eb849b0526 0x17a4434886b09f2) (w 0xe4445144258a7e 0x200c0be449b85ba 0x1c43a817d15ce 0x13e62128c8b084a))) (q (q (w 0x26442f4c81505c1 0x21dc43a884909f2 0x1622212c17d084a 0x1eb227cc113022e) (w 0x151c08181211136 0x1794347c17d020a 0x1adc55286988dbf 0x1c362bb84ff16da)) (q (w 0xa4c51c882f0bb9 0x1c4629f870d0a72 0xf443b780cd14b9 0x5f408280371462) (w 0x16ec44685988e77 0x5f408181210246 0x1a4c55285dc8e9b 0x1e4604b89e08f03))))) (q (q (q (q (w 0x1e5621f879382fa 0x1a5c388c40d0e21 0x1c3428a47b38bc2 0x1c363d987810902) (w 0x1c342ef87110d29 0x179455286bc8e1b 0x1c34388c69b0d72 0x10fc3ed89c70f2a)) (q (w 0x1d3c212811d0242 0x208a3c0c10502fa 0x1e560be809713e6 0xf943ca845108dd) (w 0x1c32237c4250f26 0x4140be874f0496 0x1e0422181d70e22 0x11bc22a842513e2))) (q (q (w 0x109e21385a48e1b 0x145c28c8b4b16d9 0x167c08b85c08e23 0x3fc1e886f88f67) (w 0x1c421e8c3e502fa 0x1d3c3ed845513e2 0x18b23dac10502fa 0x1ed42e285a3110a)) (q (w 0x1cec3ed83d10066 0x27c438683db07d6 0x1d3c212846f08aa 0x11be3c0810502fa) (w 0x1c363c983cf0f35 0x1c3442d87330e39 0x1aac54586a7124e 0x10943c0846f05be)))) (q (q (q (w 0x11c44aa858888df 0x25c12f44718a7e 0x5f4419831f0a7f 0xa04306862a8e1b) (w 0x334405827b1866 0x9c01984ad11b6 0xc7c1b184a5034e 0x271c229817d0a86)) (q (w 0x14fe29f817c8a87 0xcc40585430755 0x1c3429f831f06c6 0x1ac07d811d0206) (w 0x5f43c9809707aa 0x1aac4ad86a88757 0x4741d585db0d22 0x25c1ea806b01f6))) (q (q (w 0x168a2a1c17d0f26 0x13f428b85c514f2 0xaa6154806909ee 0xaa42298771034d) (w 0xd840198823079e 0x213c1e888331886 0x1f6c3ca843f07b6 0x1094237854307d6)) (q (w 0xaa6082817d0e9e 0x1aac545872d0d4d 0xf6c1f587db0552 0x414237874f0a86) (w 0x3d2154c42502fa 0x212422180f58732 0x26f45b143d18552 0x11843558bb916e6))))))) (q (q (q (q (q (q (w 0x117c09e84650282 0x2622237c1050286 0x11bc42483d11042 0xd8a154c4250552) (w 0x3de0be840501ee 0x17a21e8c39d0e35 0x10940be884907c6 0xf8e15480070292)) (q (w 0x215c237c0670805 0x33c01b876f0a87 0x10940be810510c6 0x117c15480070292) (w 0x17a61f18461027a 0x10b61fe879b0859 0xf0a306c3d102f9 0x1834354871d088e))) (q (q (w 0x1a7c47a8481085a 0x24345dc86a30bd2 0x50416f86ab0d4e 0xf8c0a1845f027a) (w 0x109415480070292 0xfa448842a9820a 0x1e4a1e1c2a910ea 0xdc428a43e387d2)) (q (w 0xf0c639848107c6 0x21d4435859518ea 0xeac49343c38552 0xb5c00383e905d6) (w 0xf0c0a482a905b6 0xf0e23885a28757 0xfa41d5843901e9 0x13e416240f58552)))) (q (q (q (w 0x5f407a877687c7 0x10a42e940f58756 0x47434784258baa 0x11c60be80f5085b) (w 0x15c2cac1ab0049 0x29440ef45e980a6 0xa4c3a7824b0856 0x5f40828417084a)) (q (w 0xeac07a84711916 0x10ae1d5817d07a2 0x183634584290cf5 0x102420b8a810849) (w 0x1a2e07a8c8b0756 0x2a5c32480d112f1 0x1c3a784290496 0x414215860d0d16))) (q (q (w 0x11c464583ab02fa 0x223451c442b81ea 0x16240be811d0206 0x5f4091811d0526) (w 0x11c608185470582 0x5f41d5843907a1 0xbb45188a728d17 0x10ac154817d020a)) (q (w 0x170432585a48e1b 0x47423885bf0b86 0x1a2c36f817d0242 0xeac21c80f70646) (w 0x48444d811d0856 0x77a07bc10502fa 0x4142a3889b07c6 0xe74201880b082e))))) (q (q (q (q (w 0xcc1d58a31019e 0x5f415482ed06ca 0x29440be43e38856 0xf8c238c0f70756) (w 0x11441ce891287c7 0xf8c1d582a905b2 0x192e191881887c7 0x10ac1d5817d07c6)) (q (w 0x1c3444c845487c7 0x10ac1d582a905da 0x1c1f0871107c6 0x18b207ac3e301ea) (w 0x34407e80371512 0x179452a81130cb6 0x226c07a86450d7a 0x3dc215817d020a))) (q (q (w 0x3d60ef83ab082e 0x5f407a80cf12f1 0x3d623880f70756 0x41431a84290c65) (w 0x16cc21485b481ef 0xeae21a80f48553 0x21bc4c787db14ed 0x21b40be81210246)) (q (w 0x1e4c43a43e3820a 0x29dc4c78afb07ca 0x934434887501ea 0x31d4435810510da) (w 0x21bc1f587928857 0x2bea215c8750856 0x5f453b898f0f3e 0x1ea4434887501ea)))) (q (q (q (w 0x11c6082886d049a 0x21bc217c3eb085d 0xf8c215837108e2 0x31d4435887502fa) (w 0x21d404b817c86e3 0x27444d86da87c7 0x20ec3c9442b820a 0xdc407a837508e3)) (q (w 0x1aac3df8a8a8b6b 0x3d41b883690b6a 0x10ae08b842a8b6b 0x166c4bf83f3190d) (w 0x168c2ce85970b42 0x11544f8837d0856 0xfce07a83710b6a 0xdd41f986a70a7d))) (q (q (w 0x31721f9c0f506e2 0x3d422a89f106ea 0x16fc55285c08857 0x47409085a50b6e) (w 0xdd429f462d82fa 0x2ca29fc37101ea 0x16ec12e800f0122 0x18b429f8143027a)) (q (w 0x4142da842b07e6 0x3d41bc837d02fa 0x2460a4800706e2 0xfce0f3856701e9) (w 0x1782215c32906cd 0x14fe0be811d0d1e 0xc2c1cb8849092d 0x242185c09101ea)))))) (q (q (q (q (q (w 0xf4a23ac53f08ea 0x29dc1e1453f8606 0xc0c4b681df1136 0x104c20b884915f6) (w 0x5f408284090682 0xc2c23a809101ea 0x101419c832683bf 0x125a185c09101ea)) (q (w 0x24407a81df0732 0x5f4091877683bf 0x77c16d82df0706 0x3d20efc09101ea) (w 0xe2c40d43838e86 0xde41ba82e11076 0x77c048838301ea 0x3f40688a5c8707))) (q (q (w 0x1d342a58623006e 0x26e44de869f088e 0x18ec35186a716e6 0x11940a084610d56) (w 0xe0c0a1845f027a 0x2440be810503be 0xe0e35382e083bf 0x21f21c5ca970c91)) (q (w 0x183424d8afb06ba 0x24407a824b152e 0x19240ef887701ee 0x31400384250852) (w 0x2440be830b01a2 0x77c4408c8b0756 0x24440a817c83bf 0xdd41bc83830756)))) (q (q (q (w 0x1d2a185c0f503be 0xd760be80f5102a 0xd7435183f30b31 0x77c1be83ab0122) (w 0xe2a048c30b01ea 0x322c3068429049a 0x14020efc0f7000e 0xc2e082886d049a)) (q (w 0xb0457d8117131d 0x21d407a854707ca 0x414436824d10d2 0x263c08b850e820b) (w 0x1ba126cc7510de 0xe3c06088db00ee 0x4141268afb07c6 0x3d40be82890616))) (q (q (w 0x21bc435886910ea 0x1e6c23841058dde 0x2445fe83970642 0x322c31080f6849b) (w 0x41412689ef084a 0xeac12682a90756 0x11043bb40f7820a 0x77c126c0f502fa)) (q (w 0xaa207bc0f7020a 0x3de08280f7049a 0x3d443a84410ee1 0xf2082c0f702fa) (w 0x21dc13f8afb031e 0x3ec07e809700ca 0x34407a84370826 0x5f20efc09102fa))))) (q (q (q (q (w 0x100c12687f7085a 0x5f408280d103be 0x25c42840f781ee 0x3d40be843b0882) (w 0x3dc0a48007020b 0x117c424881283bf 0x2440ef8323121a 0x3d407b837906ea)) (q (w 0x117c23184a481ef 0x3dc55e817c83bf 0x1c08280f786e2 0x117c3a18812820b) (w 0x4140a48323121a 0x24407a80f706ea 0x3d627c84268123 0x1ad207bc0910a91))) (q (q (w 0x1622082c7e70982 0x16ea0a4c10f0212 0x12da0bec63b0102 0x4242eb424d8122) (w 0x4342d242a98bea 0xcbe048832e8617 0x10821aec09109ad 0x261c22783471126)) (q (w 0x1a54263867086e3 0xe0e1328c5686f3 0x2444a7438b8122 0x1f9c08286768757) (w 0xf8e04883830787 0x244c4a483850e4d 0x1024362844f1126 0x25844a943f38122)))) (q (q (q (w 0xe2a212c09112e2 0x2c9a1c5c3e307e6 0xe0a1f1c14308be 0xe2c34b86710982) (w 0x79c2cd43838122 0xfce57b85fe8717 0x164a185c1090615 0x218a213c5f1021e)) (q (w 0x10a622f813d08c2 0x2b2216c98314cd 0xa4221bc071011a 0x14b41264291850e) (w 0x113c1778a728883 0x169c08985c6888f 0x2b3c07b44718616 0x10c434088d30786))) (q (q (w 0x125e5bc85fe88eb 0x11d457583710d0d 0xa9450943718862 0x174c49485f08937) (w 0x135e1008aa6896f 0x9ea280c68101ed 0x90a26bc27d09ae 0x82c45c450f8132)) (q (w 0x15260e987968a8f 0x75a2a5c091102d 0x15aa2b3c4311222 0x120442e89d30762) (w 0x194c10a85030a66 0x92c212893317c6 0x181c328862f0e2e 0x195c32d86470c9e))))))))) (q (q (q (q (q (q (q (q (w 0x2d740eb82fb11a6 0xdc4204841d083e 0x192423a873d0ca2 0xcd416042158706) (w 0x280406e898a866b 0x37623a818f06e2 0x111c21e4425842a 0x109460c844f0852)) (q (w 0x1094373809108ea 0x10a61258870884b 0x234a212c51f0849 0x81c1f1843d96ba) (w 0x85610a8371084a 0xf8e357814d0c81 0x1a4c0a684810851 0x111c30f86c50d2e))) (q (q (w 0x11d41b881d701ba 0x18dc1c1864d0d22 0x10f206ec2150d36 0x85406e83710d22) (w 0x8560f3879681bb 0x5242e381150b15 0x3e607c867c8293 0xdc633e84c70d71)) (q (w 0xfe21c1c091078d 0x2441e543c78122 0xf3604883cc8797 0xfea1e4c0910791) (w 0x2441a943f98122 0xd5e048835686a7 0x139a1fdc0910f15 0x2441c344258122)))) (q (q (q (w 0x7de04881f6870f 0x153a21ec0911419 0x2440dd44478122 0x11d60488bda8377) (w 0x1492273c0911189 0x2441fb45258122 0x9ae048826a87ef 0x1dea2a7c09117fd)) (q (w 0x24408545938122 0x24604887408217 0x19622ccc0b707f1 0xc6c1ab45b58e3e) (w 0x20c20085ea8c1b 0x188604283ca8803 0xd4a316c1cf03ed 0xe2425b43538632))) (q (q (w 0xf3225bc66f0ce2 0x19be17386358712 0x1e0a343c31d0e89 0xbfc32c468b85c6) (w 0x91455581f68d1f 0x1b4236dc49b0582 0x77435d46df822e 0x56c54c46ef8c56)) (q (w 0x1b4612286d08e1b 0x3da388c04b0159 0x130c315471d8986 0x194114472781ee) (w 0x1b2636480b48453 0x162393c0350e4d 0xc3c056473381c6 0x1cee26080f6861f))))) (q (q (q (q (w 0x235c2f147418cf6 0x168408781150c02 0x33c390810a8e9b 0x22407d8763019a) (w 0x1dee081874d0982 0x19ec385c0330e15 0x1dee3a681030ef6 0x12fc13d832f0cb1)) (q (w 0x38c06d86b100ca 0x75c1b2805305da 0x1c9e39381030d52 0x1c9c3c0c0710159) (w 0x10c421a8bcd0206 0x105c37681d7001a 0x1dec30081090bc6 0x1bb43a086a90e9a))) (q (q (w 0x2f3408485e3082e 0x1c9e35d877b0c02 0xa0414980eb0bc5 0x22c61a477b857e) (w 0x3bc0d48bd48f17 0x28c052804914ce 0x2cfc300478b8f16 0x110c3c585e30212)) (q (w 0x92c32182450206 0x19ea3c5c7270d7e 0x46c30d831f06da 0x19ac37284e309be) (w 0x1bb208dc4bf0c26 0x46a309c7b11322 0x124c1ed877b04aa 0x1afc35d84810d52)))) (q (q (q (w 0xd6c59f8ace8237 0x1ac230dc103179a 0x186c3bd811b0f16 0x40c2218493069a) (w 0x180208dc6a90e4e 0x1142f1810914e2 0x110c249811b003e 0x46e35481030e4e)) (q (w 0x16d40c884a90d6d 0x1d8c08f80270c56 0x424300808901fe 0x7c010833f0bc6) (w 0x47e35484930206 0x210c32c83a10d31 0x1e9430081f100d2 0x190c59f823f120a))) (q (q (w 0x2a43bd824b0572 0x47c02c861b0146 0x124c30986bf0236 0x1aa439381030886) (w 0x8fc2bf86428237 0x1a432c8299043a 0x3ac07381b1018e 0x18c073411f80e2)) (q (w 0x1afc038811f0573 0x180408485e30366 0x47e08187270236 0x23442f182931835) (w 0x12b430986bf023e 0x1aa4249811b067a 0x46e08187270886 0x3fc07d805d0e21)))))) (q (q (q (q (q (w 0x18c056411f8112 0xefc10e85088367 0x3bc031806b015e 0x6ce03d81b3009a) (w 0xa040268b5f0169 0x6cc03d80e901ce 0x18045e681090bc6 0x46c21d8afb023e)) (q (w 0x46e35487270206 0x180408481b30bc5 0x40c21d8afb023e 0x1d0208fc6a90e4e) (w 0x178c00f8055006a 0x18c3b186010212 0x47c22184930c26 0x7740fb81d30206))) (q (q (w 0xad435487270d76 0x29402c411f8236 0x124c00f81b381ce 0x11c56c433d8886) (w 0x7405a821d1372 0x1ec07380e9009a 0x178c19e843b15f6 0x47c1b986010212)) (q (w 0x74c15a81dd03ee 0x40c35486bb0236 0x263208dc74d0e4e 0x113415f86590502) (w 0x1964276862a823f 0x7da15ac2a1054a 0x95c08f81dd1682 0xad408186bf0d76)))) (q (q (q (w 0x45c2d081130bc6 0x46c2e1810d0c02 0x47e0178bb08237 0xd9215ac2930935) (w 0xd40e884a7113e 0x130c2a543a1831e 0xd5e0138356889b 0x2dfa254c02b1795)) (q (w 0x28cc1b344ed840a 0x34c0338ada8aff 0xfde20683f68b43 0x18c44e8c3d08a1) (w 0x16d64d0815b00ce 0xa7a30dc18f09d9 0x2892335cb8f082e 0x5642ae467b831e))) (q (q (w 0x2e3c0d18c3a8e23 0x56c23e474181a2 0x1dee6148ace8e9b 0x1623c5c1f51239) (w 0x164a3c9c1a9035e 0x21c31a4795881a 0x11d623a86568c6b 0x1dba3cdc3191641)) (q (w 0xa1c26d479f816e 0x1ea605f83f8850f 0x1ed632c83590c99 0x7da291c52301ed) (w 0x43447946e78dce 0xcd60c783348f7f 0x1b123ecc1090589 0x3da3f3c3c3089e))))) (q (q (q (q (w 0x107c5ac4803979a 0x205e28e80f6902b 0x29023dfc1dd0f7d 0xdec1b18365063a) (w 0x206e25e80f69033 0x3da410c4bf01ed 0x14a45ab48238992 0xa540a24529898e)) (q (w 0xdac2b5482b852e 0x194503436b86da 0x213626580f6906f 0x39a428c73701ed) (w 0x141c14345868a 0xd9418289d4800b 0x1c7c35a485b86c6 0x2f3408487ec8e3f))) (q (q (w 0x15ec07b47ed81e2 0x2fd410e823e90d3 0x21ae0aa86a716ce 0x2f3408488ed047d) (w 0x178413880cd0bfe 0x21a2436c86b052e 0x1c942cf486f983a 0x178408481150bfe)) (q (w 0x19e4564869690e3 0x1dbc34480270e82 0x21bc5e68c210202 0x21e422984a70d6a) (w 0x21ac0d881a310da 0x2e3c3a0c15b0d5e 0x62413c806910d7 0x2db44aa486d8e82)))) (q (q (q (w 0x17841108af50d7a 0x1a5c5cb840d0f46 0x5544368bf501a6 0x21ac06385e10e82) (w 0x2b140d48bf48e83 0x1572435c21d0396 0x96c5fa47418e82 0x2543a0486d84b2)) (q (w 0x9143eb86d490df 0x21bc2ff810d179a 0x21be43687410b82 0x21bc0c4886b04f1) (w 0x8de3a08239046e 0x56c03384511139 0x1d02435c18f1342 0x1aea2dac2370b6a))) (q (q (w 0x148e35a85b50a46 0x8dc291870d0af5 0x186c3a042378e82 0x148c5e682368a47) (w 0x15a11bc741012a 0x11d219ec33d0816 0x102420b869716aa 0x1e440a84930886)) (q (w 0xcf40f581e917ea 0xdf411380350632 0x4242cf85c10bc2 0x1a9c081810f021a) (w 0x2fc3e08656867b 0x105c00686971636 0x2054249844303ae 0x42419e85e100f2))))))) (q (q (q (q (q (q (w 0x1cd41be85ff17ea 0x1a4c25f832e867b 0x2a7c39387b506b2 0x1c3e082210e7a) (w 0xbb417580ad1636 0x10240eb8417001a 0x1e440a84930886 0xd941138319028a)) (q (w 0x14a205c37d006a 0x11d619d800d004a 0x148e057821700dd 0xa6c29180a10451) (w 0xf9c17b89190742 0x14c01a83650652 0xeec0a280250143 0x212442382e10772))) (q (q (w 0xcec42d84750976 0x102c1be8035044e 0x80c08d4229867a 0xe0c1c2838900de) (w 0xaa402980a50146 0x1c36b833f028a 0x110c1ed83eb0926 0x1cd419e840b0452)) (q (w 0xd41b282e3044e 0x10342ef40a386fa 0x124c56180ae8453 0x177a14dc6d9031e) (w 0x140425e87850212 0x51402e88710536 0xcf65e680d500c6 0xc741d0c4930885)))) (q (q (q (w 0x19fc2fa43ff87fe 0x196a205c9bf0796 0x102c08d45018496 0x894450806b09ee) (w 0x14c07780a90432 0xfac2498007003e 0xd9417183db0862 0xdf411383ff006a)) (q (w 0x31040eb407980f2 0x1e422180db81b6 0x29c41ff833d028a 0xd4113837d0146) (w 0x18c02e829a80f3 0x108c0a280db01aa 0xdf401a82270886 0x15943f586028147))) (q (q (w 0x2a40a288a110a2 0xcfc3408053000e 0xf6c1f58493063e 0xb8c11380a301b7) (w 0x1e41be803506ca 0x36c11340a3979a 0xdf401a836505c6 0x28206dcbcd00f2)) (q (w 0x9442383b90776 0xcec01a84750842 0x344928b1a8143 0x51425d80a103ae) (w 0x28c06d84430676 0x7a403c837d044e 0x1e65e681d303d6 0x110c20b84751091))))) (q (q (q (q (w 0x2861be831d0926 0x7a40508a7100f1 0x200a03cc227006a 0x90a050c7a70d02) (w 0xc7c05040a3948e 0x28638580790926 0x9aa06dc6ed1005 0x178434b86570212)) (q (w 0x155c06d84c30bfe 0x16545ea81a10352 0xee41f382f71232 0xca40eb884705c2) (w 0x2f340fb84430676 0x2d40d58bd281b7 0x2bac006807100a6 0x1c2c03c835f01b6))) (q (q (w 0x36e1be80a10886 0x2b45e9808b0f6d 0x1c421041a1816a 0xd9402481a10776) (w 0x284221833b01b6 0x28a050c07906fa 0x7dc04581a100be 0x9c1ad8bd30f6e)) (q (w 0x165400680531346 0x110c3d384171092 0x284191831d0926 0x28603c81d306fa) (w 0x90c051c069080d 0x1edc463808b116e 0x21244d182ed17a6 0xd8402488130862)))) (q (q (q (w 0x28403c837d06c6 0x1c4031881481b7 0xd340d68bd3186a 0x6820d5c4430926) (w 0x1140d5843100e2 0x1e41be83630092 0x1e9c52341ab8142 0x2f4c3db856d0486)) (q (w 0x68402d805f0166 0x6860fb81d30862 0x1a5c35e895b0d75 0x1bb440184c30bc2) (w 0x12e40b38477089e 0x9841a681ad03da 0x110c1f584930b1a 0x1145e681f70342))) (q (q (w 0xd8401380330092 0x28403c837d06c6 0x1792022c1ab01b6 0x2fc32b40798212) (w 0x9c22d40a18d2e 0x6861f0862081b7 0xf320d5c15d08f5 0xac43af41ad810e)) (q (w 0x34c4618ada84c3 0xca60928afe8537 0x1c0a19ec1dd09c1 0x59e0c781cd02ce) (w 0x1fea1ffc5710aad 0x31c072440b8492 0x1086240882681cb 0x7e612c81f9047d)))))) (q (q (q (q (q (w 0x108e0e981dd0c59 0x170a23ac6cf01ed 0x1bb407b45238a36 0x17fc1f984de8adb) (w 0x163651c82c28ae3 0x1a2cac7b101ed 0x2f442a545b585e2 0x18860c784a68c37)) (q (w 0xb82316c5210ca5 0x1b5e1c0837d0ce6 0x1b660b487c10289 0x3da386c15b1571) (w 0x1cd2130c0f104c2 0x185a393c0371282 0x1d063af82a1019a 0x1c123dac0950c29))) (q (q (w 0x2e3c1028b311262 0xa8430b87b501f6 0xa8c3af87410c2a 0x1d3c3af4617854a) (w 0x2dc1e347418546 0xc642a080950ede 0x3343b747b59066 0x1fac067864c8fd7)) (q (w 0x1fae04a82a10ede 0x25441a47b58f6a 0x1d7c3a087b5006e 0x10343f547b58c2e) (w 0x185c3af87410f6a 0x1d0404a875e8f6b 0x47455685ce8fd7 0xa843da87eb01fe)))) (q (q (q (w 0x1ed630b875f006e 0x1d7c15080cd0c91 0x1fae3af81010f6a 0xa843248ad70c2d) (w 0x33410282430f6a 0xa843da86490fd6 0x1d0404a87410ebe 0x3c45e646178ebe)) (q (w 0x1d0607b86178c2e 0xce61b3833906c9 0x9321b3c887176d 0xbc43e8424d8712) (w 0x2f1c36c82428f6b 0x21e40d18207153e 0x1f465ec806b1366 0x19f4240856916b5))) (q (q (w 0x51c33a86c50cf2 0x2f6422788c28ceb 0x8e41038755117a 0x174c3ec85f08fd7) (w 0x7742a380c7019a 0x185c103875503ee 0x6c43b947d98cf2 0x5143ec818d177a)) (q (w 0x5a433a87eb0442 0x19d633982450472 0x1f6627681a30da9 0x1bec3f5cc630be1) (w 0x7dc0ee82c3012a 0x185c14084ed10d6 0x81c33a823f0cf2 0x81c33a823f0daa))))) (q (q (q (q (w 0x2545e185f08ceb 0x16cc36a82810c2e 0x13b40d1888b04b6 0x268412286d5043a) (w 0x1d9233ac67510e6 0x21e40d186d916ca 0x1d9610e8169040e 0x20943bc84730855)) (q (w 0x8845b284f10ffe 0x90c3b280d302d2 0x117c3e8872905ba 0x110a215c207047e) (w 0x10ac1608103061e 0x115c02e8729076a 0x98c12282810eca 0x5a422f87d10442))) (q (q (w 0xc3e1038243047e 0x2c7423989990afd 0x34c0bd81f7104a 0x26cc5be875d177a) (w 0x1f441108b65061e 0x8fc0b4814708be 0x8fc5ad82070486 0x19c44e430f840e)) (q (w 0x128c4cc87ca8857 0x5640fb8193163a 0x2644d0886b028e 0x1f645b284ed02f6) (w 0x10ac22f87d1044a 0xe2278c30f0daa 0x128c3e588f506fa 0xb020c9c193089e)))) (q (q (q (w 0x319c01a8a3d0206 0x142c16c82dd0326 0x13c4122823908ae 0x16c3ec82250e0a) (w 0x1f442768063012a 0xa04215845f0132 0x185c33a830f0daa 0x1d944d94193840e)) (q (w 0xc3e103823f0486 0x29841cb89c508a1 0x16fc5288be88857 0x1ec420b873e89e3) (w 0x13c233ac68117ce 0x19d42ef81090226 0x13c634081030a3a 0x1b5a082c34f0209))) (q (q (w 0x964450467586fe 0x1d9609488148daf 0x112395c4bf0e55 0x232c30b40458256) (w 0x1f6626687e48fa3 0x8c23f2c1030ee1 0x4bc4d242b18562 0x15c63c28570825f)) (q (w 0x42a3fdc2a51631 0xa84379410b84ca 0x10b6150842c8de7 0x1f3a40ac0f11005) (w 0xabc3ec47cf8a36 0x85608782148fb3 0x42a412c18f111d 0x34c5f3410b8542)))))))) (q (q (q (q (q (q (q (w 0x147431f48278d02 0x2f9c41388b89067 0x79c1534835836a 0x209c13d82810e62) (w 0x60a153c4f117ce 0x209c13d8681044a 0x2b6a278c7b117ce 0x7ac0e78035073a)) (q (w 0x1ec4278814502ae 0x9ec0d186a30d02 0x7dc5f3882704fe 0xa9c2ce8541106a) (w 0x26b43d842a78a3a 0xa9e15384510d02 0x1ec43ef845709ed 0xa9c5f48be7114a))) (q (q (w 0x1a043d8839d0d02 0x13c612585ea854f 0xd0e365834306c5 0x11021c1c8590705) (w 0xac55144418712 0x2164395402b97f2 0x17cc30185ff0bf6 0x209e39e80f68d97)) (q (w 0x20d608180e908e1 0x18da428c51f0c6d 0x3a242dc5b70102 0x95c32d486b97be) (w 0x62c0b0486f8b5e 0xe6c10584fa8317 0x13c6278860290e3 0x1af2280c5010c5d)))) (q (q (q (w 0x21de32088758496 0x162a43ec2891789 0xb12440c5ff03ce 0x19e2442cbcd09e2) (w 0x173a444c5ff005e 0x1ee2445c2890526 0x147c2fa47b98a3e 0x19f426586b2911b)) (q (w 0x60e1058182911f 0xc8c3a587431009 0x9c3ec48059132 0x12ac1a181f702f6) (w 0xc7c16e84a515ca 0x13bc0f88754894b 0x1f66272844508a6 0x190a449cbf70cf1))) (q (q (w 0x194244ec62f0a4e 0x16f2450c6910a5a 0x2c8c1e4863d010a 0x22de29085ae9147) (w 0x1ba2462c5210c91 0x1ba60a1813d0282 0x173a463c5210b21 0x66409748cb8a42)) (q (w 0x5e5db8267002e 0x99e2d382570c05 0x23560f481eb1545 0x146c387814f0c01) (w 0x9940da888d17d2 0x2aa46bc307029f 0x19402f826f158a 0x23863af80f684df))))) (q (q (q (q (w 0x3a23c4c0350f12 0x31c03881690d92 0x2c02b85f9039e 0x2c09c805111aa) (w 0x1f0c5bd405191aa 0x2b4033800909fa 0x281c3b285fd0926 0xa7c13780c700e2)) (q (w 0x2c09c85f90502 0x17d454a8aee84df 0xd40bd85f10a52 0x155c2fe878507e6) (w 0x17fc1378b7100a2 0x20d2028c8d70206 0x180402f89650812 0x180c0638a0104f6))) (q (q (w 0x281a137c3f308e2 0x31c0a38249100e 0x1c3c3b581cb0bd6 0x14a6132875f036a) (w 0x21c43cc83f30931 0x17f4063827f02f6 0x17ec6298297162a 0xa540a7855502ae)) (q (w 0x8b411881f10802 0x51c0aa85eb0492 0xa5446a85290ebe 0x73a24cc5a70aaa) (w 0x53c29484990f12 0x11c414a855511aa 0x9be137814f8b4e 0x53c13780c713f9)))) (q (q (q (w 0xedc365414f88e2 0x8e40ad870500d6 0x9be0a387b7046a 0x17d420683f71205) (w 0x7c438280b701a6 0x1e942f584f1045a 0x180c01a814704de 0x171c3af88c90396)) (q (w 0xa040a78aa30312 0x1d5c1c28b7a845b 0x2dd2137c40d0756 0x9fc0bd87cd0812) (w 0xfcc13785f501a6 0x17fc14085fd17d2 0xeae3ad85f10c06 0x1ac20684f71205))) (q (q (w 0xeac50380d30bea 0x2cf21d5c6030502 0xeac1be8227006a 0x8b409f8219044a) (w 0x2cf2116c1030b8e 0xdf411380351192 0x2cec01083268757 0xcac4248aec8043)) (q (w 0x2dc42fc8059001a 0xedc1bf8326876f 0x865b883ab0042 0xa4c20687cd0bfd) (w 0x2bbc5b885f50bfa 0x53c2e3822d0042 0x4ec02840218206 0x15cc13c4051829e)))))) (q (q (q (q (q (w 0x1f0c300820109ea 0x2fa41f9853709fa 0x8b6149875b0bfa 0x180428d87c309d5) (w 0x9e422281f10402 0x6d4116870f1692 0x11446a81e904ca 0x13c415f42018bf2)) (q (w 0x74c3af81c5047a 0x9bc5c241c58502 0x71413f85fd0c06 0xa042fc80450be2) (w 0x71646a82250432 0x281c3ab8af30c01 0x8b42068b84845b 0x8940e28a070c06))) (q (q (w 0x235410082810432 0x1440a785c70042 0x53e5f488e08043 0x84028855505d1) (w 0x840288555151a 0x7160fa88de80a3 0x75c2e38409092d 0xe1a100cabb0bf2)) (q (w 0x1024524422d8986 0x17e40eb85c710a6 0x17ea100c2010c02 0x214c100823d9042) (w 0x17fa100c75f0bfe 0xe2a11ec75f047a 0x12042af426f897e 0x195c25e865485d3)))) (q (q (q (w 0x1f603e8bcc864f 0xa9a1c5cbcd0e75 0xc5a1dbc91d03e2 0x43c2c742f985f2) (w 0x12660878596892f 0x1ec0568067077d 0x178460085e48a53 0x17fc08485e08aab)) (q (w 0x1bac08484f08abf 0x180c1f085a68ae7 0x1c3e12b85a48d93 0x2e223b5c8cb01ed) (w 0x113c62a47898412 0x201e1c68a4e8f33 0x1b6241ac4cd0da5 0x244a429c27f031a))) (q (q (w 0x5e44414871912a 0x167c08785fe9107 0x125e24b85ea9193 0xc46511831105c1) (w 0x232e1c9841912ed 0x64a3fbc0c10fed 0x12642fa48d5869e 0x11d60da84748933)) (q (w 0xa62cf80290bfd 0x235e2e2810d0c05 0x69a472c6cf0a95 0x22f445041a7863e) (w 0x147c2db48ed8dda 0x13b41398c2e91ef 0x23543d886ed0646 0x34c61d44ed8daa))))) (q (q (q (q (w 0x245638884529207 0x51448a89bb1335 0x6340ef8b8f1662 0x1bb419184ed1206) (w 0x1bb406988d50f62 0x13b65f681df91aa 0xe7427b88fb047d 0x1cf42768209054e)) (q (w 0x77c39e44ed83be 0x77e0ef8be691ab 0x23ee03380631011 0x77e0ef84ed11aa) (w 0x1fec08d83590551 0x4ac24984430812 0x5043bf80071082 0x9141a7861703ee))) (q (q (w 0x17e408485da86b3 0xe041bf89d089db 0x1dfe27684710292 0x25242bd83c50785) (w 0x1b4121889f01ee 0xf5442388fd179a 0x24c42482a90a3e 0xfac3bf84ed0886)) (q (w 0xfac469810308e2 0xbbc34243c588e2 0x110c1e282eb15d6 0x1dfc04988fd07d6) (w 0xbe2175c4710206 0xbe601f815b090e 0xbe41af8181062d 0x17a427b811b09fe)))) (q (q (q (w 0x1ca40308243080e 0x2bac02f805d048a 0x110c05680b300f2 0xb641f8800d1352) (w 0x524238810305ae 0x1de41ac405d85d6 0x11ec36740b390ca 0x2bc0598ab7102a)) (q (w 0xd417089270776 0x1c8c18c88470676 0x110c42481df06c2 0x1b5c0a2805d0912) (w 0x13b423881491352 0x1f3a059c2eb0206 0x25243d3418183e2 0x129a17cc35f006a))) (q (q (w 0x1545ee87a7034a 0x227c1c382f90eaa 0x46c1c481810486 0x1c5e683ad0dfe) (w 0x21241548079008a 0x26a436b81450886 0x13b423881030292 0xbac02e80b305ee)) (q (w 0x227c17c8386834b 0x46c1c481810486 0x5241758007179a 0x1bf447f42438552) (w 0xcec1b182430412 0xbdc0d282e10a16 0x212436b80790166 0x17417581030886))))))) (q (q (q (q (w 0x8fa059c4ed08e2 0x124c1a480590152 0xdf408182090166 0x11c40a480450116) (w 0x1e9406a41a589da 0x294054818100de 0x1e415480590712 0xfbc4248349073e)) (q (w 0x40c059805d0926 0x22c1be82eb000e 0x52423884ed008a 0xaa206ac1a50236) (w 0x1c08d89c3137e 0x82437e8aa8834b 0x22c17182f7034a 0x25ac0af41a588e2))) (q (q (w 0x2c05484890df6 0x277c19f803500b2 0x124c0d283610e46 0x2cc02e80d507b6) (w 0x11c4081808b008a 0x5241be82eb09da 0x2ce0ed854a80bb 0x178206ac4cf0a95)) (q (w 0x15ca0afc0f10716 0x69623882450f4a 0x12fc2ef89190bb9 0xee41d680f7097a) (w 0xeac11681f68487 0x174c30b84410b9e 0x27243028898845b 0x177c11682a91092)))) (q (q (q (w 0x146c03c85770f76 0xdf420481030236 0xc2c2ed8149008a 0x268a116c5d30b8e) (w 0x3402c80250f6e 0xdf42188849082a 0x124a012c5db008a 0xdf401284431386)) (q (w 0x2c0c0d540258bb6 0x154005803506be 0x15920d5c33f00b2 0x17740d5836105c6) (w 0xdf41ed84930e5a 0x17342ed85d3008a 0x1eec28684de8357 0x130c2ef8565095e))) (q (q (w 0x7dc4b982e303ba 0xcec11388f506c2 0x2bac12182e1068e 0x147c0d584430812) (w 0x1e42b980250bae 0xdf430b83c10206 0x173418585db0292 0x962e985c700ba)) (w 0x110c03c85730355 0xdf402e8025045a 0x171c08181490616 0x258ba6)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,16617195864489124568339110882378334214),(3,1753174),(4,63779258589244),(8,515043509127709532471063355532),(10,6899870507521614798998),(11,20272877118744098060168285864786772008),(16,56523739139064225023139870),(18,47758325767883441664434204),(20,711647913478316047),(21,54408008319311277428695055),(22,43433863757841),(34,1026934526373470353),(40,6899870500373311791134),(46,7637776292119451017247),(58,990894734506721437),(60,85769960300575),(62,14429921343),(65,963870386016215063),(72,14361845782),(80,981886980864598043),(81,120410617757875),(89,13825425455),(93,981870488190181403),(106,8187928623),(109,644071375254192175),(110,1094496220117393614),(114,6936818032816577216652),(117,990895282853224588),(118,1094503917570736158),(122,85772108693537),(123,8188182590),(124,133054732345422),(130,15704383567),(131,126456320352314),(133,133055537594427),(141,16241279009),(143,4058639521273291857951),(150,1040455770481934478),(151,262473513392659557448776220682),(152,34458075451054643992690728),(153,4464639043075850993704),(155,14905419600110310195234),(164,86871888756769),(165,36876480758350381239296042),(167,128653464551454),(168,129207985979598),(169,1094503916765667503),(175,702628617380945948),(176,8486322025807343861928),(179,1058448728514699406),(190,1031424380426772503),(191,1053944574902657067),(192,98414411800658),(193,134156727836859),(194,10994736874783114616842),(195,133605830910135),(197,71032878224385271357874344),(201,133603213631566),(202,1053944579802652841),(203,103366643851418),(206,91301835421250014169249773069507669253481261615611938),(208,544983388365709337),(210,842260002206326817),(211,8670987641972487307438),(214,391858252256043039),(217,36558171682005433899783182154179158156),(219,4095447432779910086682),(221,302075505649895039029590835222),(222,4501415414540529909791),(223,770176012641493006),(224,4280162589091381600311),(226,517963988886544413),(234,13097638680887109738530),(235,125359158263965),(236,1058448728716075159),(237,13825335343),(239,13893034107),(247,99517681959056),(251,11677450286),(252,842273747780182166),(256,121509457936414),(264,508963937866612783),(266,62126165319697),(269,102816619479199),(271,8412683686994054316182),(275,113813010899089),(276,1053928081825964123),(283,102816619552880),(286,126454441394206),(294,36876480663764342361514015),(303,1026938926433665174),(304,67077591719967),(307,86871619608606),(308,1040434330542137503),(309,409860004838113311),(310,549471593488007194),(311,1035907086716624945),(323,517946396431851546),(325,1094477526070509727),(328,32439351377949),(333,1053962723153895598),(334,7969714099905612644415),(339,15704932475),(340,981871590655082529),(341,1040450275608510671),(342,549489186278096927),(344,252231818252902422),(345,67075511279647),(346,62125561348125),(348,8117288054694379421836),(362,14942313105852063088706),(370,824256599015235647),(372,36574175471421786570547247),(373,968374535803076641),(378,8486475169637500305608),(383,3959881760),(384,277331515939561726010775109666),(387,102265185591326),(391,1094477526070411414),(392,8966176092744169758924),(393,55616786528941771532173456),(403,128655343607866),(404,65289410557456870878118033),(407,8188182587),(408,986391685037818015),(410,8670811983985236181024),(412,113813212414094),(414,508967238280806447),(417,8744783628215493673102),(418,66498631741153310279942292),(421,968374537145278527),(424,102816619372607),(425,914291202865094670),(426,463918595744325646),(427,644075225155715142),(429,12416393279),(430,7382720571),(435,460561452939969891843472580658),(437,123314603015258981840576578),(440,128656685858927),(441,788217906391629969),(444,1053962173397459034),(445,1026937277300465809),(449,69520835398016671356174366),(451,63229301317694),(464,8412706203892477853849),(465,66524413354016),(471,963872585039945786),(472,62129386938445),(473,549505682710954013),(475,8633630217082751082527),(481,15705161839),(483,549489738181591066),(484,48384350765078),(485,48384350666774),(486,47834259308566),(488,133605428519071),(497,1035927977369919527),(499,14430150809),(505,128653464543262),(506,15638077608),(507,8965919310588319866906),(508,549489187821797402),(509,7718420542),(511,842266592028131359),(512,963870386419859479),(517,30239925461017),(524,1026942225773822109),(528,36574175502955779451183151),(529,747675611052884017),(530,63228025987101),(531,927828394321231905),(532,73446708149107700602953766),(533,73450877604221746274427030),(534,69822218379288214724108320),(535,118208238706841),(537,8080642293664194969750),(539,7969961801733878521992),(542,901179),(547,7382851643),(548,549916578125628597215060713394414268252194),(549,194621209395299),(550,8188207151),(552,15705358563),(553,16242229475),(554,16242262243),(555,16443482301),(556,299615645683329272013247643682),(557,463901001410535438),(558,544998784414605372),(565,8966158060200966676649),(567,120960977158295),(568,86871888822305),(570,126452024983599),(580,15638003880),(584,129207784399023),(585,125358889861273),(587,819742003264143393),(588,981871589849776161),(589,62126433886240),(590,517972787932512298),(591,824246703410585742),(594,4766930825828003366646757038997559),(596,4169428079254035488785),(602,13429734148749316948012),(603,65894353303289232836419662),(604,15906717868),(605,15906472108),(616,119687788712478638835613742),(618,32438948716573),(619,73450656103665879947215002),(621,517946946456313882),(627,7382720574),(630,125904685858849),(632,100066161795102),(636,85771570913305),(640,102266795671609),(644,16443654324),(645,16443408564),(647,118209782366374),(649,4501523500931586908186),(657,133051108515864),(658,7181131823),(660,604181238061297173290005241992),(661,30789479948305),(671,972895731106586825),(673,986375739904549006),(675,1094503364862263450),(676,97310537416735),(677,8188182575),(678,508966136890122288),(679,133048424054846),(680,62126366777376),(681,14647165183078376472610),(682,1035913683987529756),(683,12617998506),(684,34760712756848120325087279),(685,517946396431867933),(686,102816619479190),(687,86871888494625),(688,3350827),(689,968374535870169230),(691,1040456873080971421),(692,1022377595532795942),(693,15052993570294320398402),(694,133055537594430),(695,1040455771153162409),(696,1053929181203005470),(697,819742004069474337),(698,122408203798455938494070850),(699,1089956879851757596),(701,15705358447),(703,1053962173465280654),(704,6862733787605619916825),(705,222109000089699),(706,36876702132791714104836200),(710,702623118682095648),(713,4501523518525920698394),(714,133056611336254),(716,698125018559299658),(720,1053962723153895575),(730,127007486173270),(773,544969643799273504),(774,4058765631409311236110),(777,16242024571),(779,639039),(781,128656685875247),(784,1062978719843836079),(787,111611974123661),(788,11677859903),(790,126456320450662),(794,4243161012352741466143),(805,129207314800799),(821,66801232049886294399352986),(823,4243215057748434214934),(826,116562259484750),(829,8671005645374336917646),(831,8043744286519219970071),(832,15705260155),(835,8523382168583667310797),(837,896275155826376783),(839,1089973372055912480),(864,1094495120471548102),(865,508940846780317737),(866,15436726383),(867,1035906536960811024),(868,711652309981650974),(869,8486466157486952202270),(870,252231819058208790),(871,15436464239),(872,101707979948049),(873,4058747620858488348719),(874,12617998487),(875,12282405017),(876,8412557572458243481754),(877,8523219982912189857824),(878,129207784546474),(879,30789479899153),(880,1094503917638443206),(881,1026940026482163865),(882,544999334170386520),(883,12215238702),(884,15369453691),(885,100066027577372),(886,16242131067),(887,133052584837169),(888,1058466873409683663),(889,55313890820063541456011290),(890,1040456873416392902),(891,8523422700980246069390),(892,8412692695292820635790),(893,133603012305049),(896,8966176092744169619654),(897,1058448728514674830),(898,842272098311438490),(899,508940846511808544),(900,85769423659067),(901,113810192195729),(902,8523413693231168676015),(903,702645112874147868),(904,1040434330542088342),(905,55314923963859949501300806),(906,128657491705979),(907,12483739711),(908,15435948139),(909,120960977617055),(910,67077793103919),(911,8633580662093150281742),(912,12483674175),(913,113812742217870),(914,96217938968721),(915,113811198836895),(916,16443408569),(917,544997684231585830),(918,544997684231733304),(919,1044962122311065775),(920,32988570320927),(921,547232368480420023590592848008),(922,932341340871843994),(923,119309226336310),(924,544997681010171936),(925,67077793243198),(926,14631256187),(927,133605428519099),(928,8188182606),(929,1026942225773895887),(930,1040449725382910154),(931,544997684231659537),(932,711647911263723535),(933,125358554357967),(934,1040455772025577647),(935,12215115830),(936,133601266884638),(937,977328953398583327),(938,1040432131183337622),(939,66528171753532),(940,963869287847886934),(941,113260301770782),(942,103366643802285),(943,10603716638),(944,87971601793177),(945,788217356233130129),(946,923324245609709713),(947,986391133402873998),(948,120411020517526),(949,837755299980361756),(950,1062978718233223343),(951,932341340804694166),(952,118210050654367),(953,1094504467595583658),(954,5866749241205663326232),(955,120410952958111),(956,1094503917571162290),(957,118208238706751),(958,127008761389254),(959,968388829454237729),(960,7969714102104837243016),(961,481935193277063238),(962,128653464559646),(963,1040432130981970062),(964,1094501715326394523),(965,4243142982560129671199),(966,134706080940236),(967,69823878640316744065187990),(968,133605160050847),(969,7674696810111240904840),(970,4501523517975895973914),(971,30789547065375),(972,133606435250331),(973,7489927596308643373082),(974,4058499894839288782862),(975,932341340804661275),(976,15704383591),(977,102816686727318),(978,102816686727321),(979,15704899695),(980,4501415426636164587551),(981,4464503913093844484121),(982,34088618819613),(983,1089988767769296952),(984,16242262139),(985,83572548304929),(986,1094501717474140343),(987,12416630957),(988,8486484158688973414439),(990,119854217388122),(991,508936997617000473),(992,102816753819802),(993,86869271273502),(994,128649974456375),(995,828762947891413043),(996,522480784800964637),(997,1035945575932575886),(998,62129588371516),(999,66528171671602),(1000,463919145969770518),(1001,1053944579131490446),(1002,97310940299296),(1003,103908010033184),(1004,68613292559673589710610514),(1005,10201014327),(1006,932356735510732854),(1007,990912328639144095),(1008,544999332492271641),(1009,100616455323807),(1010,118210050646049),(1011,133605898174575),(1012,549502932388110365),(1013,927828394858102817),(1014,32439351369757),(1015,1058448728581857422),(1016,517946396499173414),(1017,4501523521823851372599),(1018,120410953302203),(1019,116009215451293),(1020,32989107322927),(1021,85765665447968),(1022,120960977617083),(1023,103915594293390),(1024,96218677321870),(1025,10604200046),(1026,8966176091094298255558),(1027,133605831139541),(1028,1058466323049865370),(1029,11678122033),(1030,9664077871),(1031,134698295427128),(1032,129207382008015),(1033,14765744330),(1035,7382851646),(1036,69823878784447326914224270),(1037,67077793472574),(1038,118210788810902),(1039,1094495120404332698),(1040,67077793439806),(1041,67077390450735),(1042,1058470169796796570),(1043,119859250577470),(1044,129207314784410),(1045,1026924631440031901),(1046,129207314825421),(1047,544999334170386488),(1048,8412710711340798935190),(1049,128655075270710),(1050,463924642386993199),(1051,1058448728514576535),(1052,118211594494102),(1053,125358889951436),(1054,118761685475478),(1055,549505682711003218),(1056,12416557208),(1057,120410617782426),(1058,4243016880121228550169),(1060,125359158419656),(1061,66528171851832),(1062,67077122154558),(1063,8670996654669971448011),(1064,119858982248502),(1065,71032804459931922660122778),(1066,102815746965555),(1067,121506706440334),(1068,8486430102296889712670),(1069,8043600154838469697559),(1070,544997684567400496),(1071,8375371309099063795786),(1072,62129588469840),(1073,8560329705972183711912),(1074,1035928531555958934),(1075,1035928531287408799),(1076,128658296487998),(1077,66497783078335928956305556),(1078,833266547921461360),(1079,102264782405689),(1080,1094498968963530906),(1081,1094477526070509718),(1082,7516659767),(1083,12214730809),(1084,1094477526070542490),(1085,134698362437692),(1086,32439284260889),(1087,279807395206457740615961870370),(1088,86871082672158),(1089,15637545097),(1090,819741996821512222),(1091,837756402579406875),(1092,927828392173494287),(1093,12483526717),(1094,119857371635742),(1095,126457662603375),(1096,1094495120471548054),(1097,1035941171509780551),(1098,1094498968963555482),(1099,12550660249),(1100,1058466322915647686),(1101,12215058489),(1102,1089973376619864118),(1104,125908712636539),(1105,69519949927279535533473871),(1106,986391685037965471),(1107,126457662529583),(1108,8670992143371883397274),(1109,71032767710572707816292511),(1110,62129588420682),(1111,62871485144761566481203340),(1112,125908444364911),(1113,1040449725517127830),(1114,819741997626818590),(1115,102264782938136),(1116,1053945129088696474),(1117,116010759012502),(1118,1099011914909311159),(1119,932347937874485393),(1120,986376289995956366),(1121,128657021952174),(1122,113262180917326),(1123,102264246067216),(1124,86871083188257),(1125,1026941125859541149),(1126,544998784414572632),(1127,7600878300365559554063),(1128,87971601817753),(1131,86871620124705),(1132,12214329398),(1133,14497276083),(1134,1022377595532795974),(1135,50031738896413),(1136,86869606776862),(1137,1026942225773961431),(1138,126455515136047),(1139,87421510402081),(1140,127008761110703),(1141,544969643799085081),(1142,9003042556544374202491),(1143,544999332425162777),(1144,87421510426774),(1145,30239791251481),(1147,119856968982552),(1148,3959816224),(1149,129207314800791),(1150,118210788794518),(1151,16376553698),(1152,133605831123122),(1153,120409074098346),(1154,14161477815),(1155,544983387359035423),(1156,8560329705974331457736),(1157,8043600137797717377053),(1158,1058470171944542412),(1159,118209178165311),(1160,127008090284233),(1161,133605831114962),(1162,8929246551607455588502),(1163,73752592536779443454320793),(1166,391843957598208031),(1167,8707921672962785788108),(1168,508965588342366287),(1169,1094503914618085530),(1172,50033282244637),(1173,302093943761135745602945490992),(1174,59379735289885),(1175,32438814482449),(1177,20273181387086684332415868167023722530),(1178,810743601982406719),(1179,102816216899757),(1181,1842027227269890082),(1183,1022379245001465935),(1185,87421711761558),(1186,101167352135839),(1187,133603012305055),(1188,129207784677578),(1190,279253415614455833),(1192,544983389170819097),(1193,1094503917571113162),(1194,67077994676253),(1195,67077994668061),(1196,972895731106177177),(1198,1022384193340588082),(1199,100616052662426),(1201,4464621033075992297545),(1202,66528171884636),(1204,106994436563929452900040754),(1207,824258249557745814),(1208,8966176092744169717970),(1209,1094504467595583690),(1210,972895730301067417),(1211,120960977617053),(1213,4501501008774590865485),(1214,1094495670428696791),(1216,127008761258150),(1218,16443408573),(1221,133603213525146),(1224,15772377293),(1225,101167351980187),(1226,127558852821063),(1227,66528037265449),(1231,1053963273782280396),(1232,1094477526137757862),(1235,601709892008019875145216278732),(1237,113261912383542),(1239,133605831172279),(1240,8412701699742960402574),(1241,1094478076094898330),(1242,846779546632380594),(1243,73450729886136926427529384),(1246,1044962122311327951),(1247,517963990832963654),(1248,8486479672687237652682),(1251,127008090284239),(1252,129207784661199),(1253,8412701696994047139994),(1254,118761685901513),(1255,1040445877025063113),(1257,15089945614031377539106),(1260,7969714103204617330824),(1261,133605361270971),(1263,1058460275534569670),(1267,100065222270992),(1268,1103498469220696214),(1269,508965587066945553),(1270,806211411226935378),(1271,133605428519069),(1272,127008761372879),(1273,127008023109787),(1274,599233709697994210938191503560),(1275,4464630029828476837910),(1276,36574175502956330415161377),(1277,8117414171977224265882),(1278,1058449279075868826),(1279,133603280773274),(1280,133603280773277),(1281,98416962281626),(1282,69823399119559065651757167),(1283,1058448728716075162),(1284,1094503917571096746),(1285,102266796204086),(1287,6457126115804482863136),(1288,8486430115490425069607),(1290,66524614664224),(1291,549489736235261984),(1292,102816485294234),(1293,819754099772031030),(1294,128655075172406),(1299,1044962122311000233),(1300,124807925784691),(1301,12214255646),(1302,87421711761550),(1303,102815008792718),(1306,8670987648019868377263),(1307,133605831172283),(1308,10469900349),(1309,1040428282691272873),(1310,66498447071048940483936400),(1311,481935743771074586),(1314,69823878784448976383066262),(1318,986391134678106271),(1320,120407261962393),(1321,55314481242008778347135058),(1323,103915862720668),(1324,279253416822382614),(1325,846779544954421390),(1328,1094498968963571890),(1329,8966144560948835467414),(1330,62126366654481),(1331,1040432681274695830),(1333,391843957598109727),(1334,752135226322731030),(1335,16443449524),(1337,1040455772025569454),(1338,544998782937817117),(1342,549472143847800858),(1343,968374537145229369),(1345,8523413693780991590574),(1346,508936997617008665),(1347,118208171557006),(1349,125908511481958),(1351,8523422703179806228630),(1352,508967234186854414),(1353,120410684514446),(1357,12349530278),(1358,8486430117692468551751),(1359,16376553623),(1360,4280162600086766542898),(1362,62129588363293),(1364,1094498966547349654),(1365,127005942538415),(1366,102815008735374),(1367,102815008759950),(1368,8375371312398068310103),(1369,711631420401696798),(1372,1040455773099507878),(1374,14698143897),(1375,1094503917571063974),(1376,1094503917638443174),(1378,101716571013289),(1379,127008760971335),(1381,118208238706845),(1382,837765749569536142),(1383,1491007),(1384,842269349196808334),(1385,87421443293326),(1386,1094501167718318230),(1389,1053962723422486682),(1390,119858981978175),(1391,12215115839),(1392,819754099772031039),(1393,100066027626524),(1394,1058470170803527855),(1395,1053962723153674399),(1396,133053121708095),(1404,127005942538409),(1405,125358554357905),(1406,544997684567400495),(1408,990912328639144093),(1410,7933045794488340832286),(1411,114910240571529),(1412,8523413685532976595112),(1413,71032915316044996990574763),(1414,1058472916629209118),(1415,128104850071694),(1416,70730646931632093518160014),(1417,102816686727327),(1419,33549979142802918573727766),(1422,133605897912431),(1423,12483256432),(1426,62126165450784),(1427,133605830852786),(1428,1058466322848276625),(1429,544997684231815238),(1430,73450914556265487358607560),(1431,8670996655768945770638),(1432,103916131229846),(1433,100616052662429),(1434,133602945056927),(1435,515045623493308057539496787994),(1436,127008760987814),(1441,100616052662414),(1442,824246703410593945),(1443,121504155983932),(1446,1053968764226060393),(1447,98967590600824),(1448,932346290217803935),(1450,12550840477),(1452,66498483964537087903039633),(1453,1094498966815842487),(1454,1026942225639727261),(1458,124806650757288),(1460,8929151952371149840465),(1461,4501523526773063172146),(1462,133049028092016),(1463,100063410806838),(1464,129205234262191),(1465,1099011914909573335),(1467,990912328102273181),(1470,1094478076094898346),(1472,1040418382992457758),(1473,8080619744877047865404),(1475,68613513974664914764382374),(1477,129207784317098),(1478,127004197216286),(1479,103366643867802),(1480,1089973374606598168),(1481,1040432681274720431),(1482,8523364137141049614495),(1483,14630740080),(1484,8375664084311025746090),(1485,113261912113209),(1488,128658296397871),(1489,481918149437243418),(1490,963853886832238615),(1491,517946396499173398),(1493,1035926881885814886),(1494,1035927977906790439),(1495,134156727763095),(1496,4058639521273291726862),(1497,981886983817895994),(1498,3210012722242284470303),(1500,819754099772031033),(1503,128658297176175),(1504,36573806464468972835561497),(1506,32989040074777),(1508,355810761995763743),(1510,1294399),(1511,4501528033671762116657),(1512,128656685785135),(1515,1035914785915191329),(1520,1026919682966642856),(1521,1035930176661700664),(1522,128655343706232),(1523,15704998011),(1524,128653464657950),(1525,1089973375009251358),(1526,16241868923),(1527,119856432111632),(1528,126458467934310),(1529,1067482319471222954),(1530,98967590600816),(1533,8670987648569691291822),(1534,1094495670428688586),(1539,1035930730914758806),(1540,1035946124346056878),(1541,118210050850999),(1542,1040450275608486038),(1543,702623118480785439),(1544,8117553784115428565140),(1545,810742502202245148),(1547,120408805474463),(1551,16241352824),(1552,968376736504078399),(1553,601709891971126388097375912136),(1554,102262836715632),(1555,102262836756595),(1556,968374535937318975),(1558,15436021871),(1563,118210050842790),(1564,56825306493165181198278796),(1566,1058448729051619482),(1567,119859250684016),(1570,12483256440),(1571,14630740088),(1573,15704481912),(1574,118210050842687),(1576,1094496219580260511),(1578,16309305499),(1598,837756395867996190)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2567623 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa04445875d03ed 0x27f20d5c2c10ff6 0x304a116ca0714ae 0x7743fc41ab8356) (w 0x4ec0f7424383ee 0xbde0a3872a83df 0x6b217cc4c70ba5 0xe74438430b85c6)) (q (w 0x2414375431798aa 0x57c012433b848a 0xb0408180fb0b8e 0x1784571827b1116) (w 0x19c62a8aa9130a 0x13d41cd85d5072a 0x175c28f833b00da 0x1bac48e415f862e))) (q (q (w 0x172c3b785c70b9a 0x315426084c30ba6 0x1754104806503e2 0x80c279850b100e) (w 0x3dc2f0815f09f6 0x82c2e7852d0542 0x57c27d83170bae 0x11dc0bb8b3882bf)) (q (w 0xc540bc848882ef 0xc5604a8bcc82f3 0xcee2f2882f0bc1 0x1baa19fc0350ba5) (w 0xd1e122870f0df6 0x172c2c4836b067d 0x13740f3842313a6 0x17242ec84df15fa)))) (q (q (q (w 0x179424084bf0ba2 0x21fc29986c2867f 0xe9c17e8505067e 0x17442e4872d105e) (w 0x11b40a383470bca 0x177425f84811656 0x179440d85df089e 0x20ea17ec15f088a)) (q (w 0x1c1cb86c1105a 0xb8c40285d305ce 0x57c22785dd0bb6 0x175c22785dd1656) (w 0xbf428e851f0bbe 0x57e0af84450bca 0x33417ec095061d 0xa842e78ae3179a))) (q (q (w 0xbfc2e7415f82be 0x57e0af85e0867f 0xd1e571834b1799 0x13042ee89c70ba5) (w 0xd1c07b8349897e 0x178c28d85e111b6 0xfec2f1434782be 0xcd419f434b82be)) (q (w 0x172c1a584bd0bbe 0x17842e686eb0e72 0x21fc29b433f8bca 0x17242e7888b132e) (w 0x146c2f285770ba2 0x6aa1a5c15f0bc6 0x15743d28169048a 0x1b5c0458a150696))))) (q (q (q (q (w 0xf741ef85e1067e 0xd1c2ea83e10b4a 0x173a0d5c5e507b6 0x6ac1508bcd112e) (w 0xd1c2ea83e10b4a 0x172a0d5c5e507b6 0x130c2e980250e4e 0x6ac08185e10982)) (q (w 0x1c1a485e0867f 0x145219fc3db067e 0xe9422c85cd14fe 0x14dc0f881f503e6) (w 0x15dc44587cf0eae 0x172404683d5070a 0x149c2f283db0ba2 0x17840af85e30b9e))) (q (q (w 0xcec16a8448868f 0x4d412881f30962 0xd2c4cb80090a6e 0xf7c1ee85771116) (w 0x17642f083470baa 0x149c2f285d10b92 0x4d60af85e30b9e 0x1c2f083490ed5)) (q (w 0x179409a85a507c2 0x1f94238413587b6 0x17942d283e1000e 0x68c36c41f38356) (w 0x18413f827b015e 0x177423f847700d6 0xbac375882f0a2a 0x13a40f88445112e)))) (q (q (q (w 0x2341ea83850f9e 0x6ac08183db0bb6 0x178c28d85e10aee 0x4d40f985e502be) (w 0x1c143e080ae826b 0x1c1216ac06b00c2 0x1cc38242eb8f82 0x14da039c2d500de)) (q (w 0x67216ac2bf09b2 0x67612882550a22 0x15ac4b2833309c1 0xa3c15d893b10fe) (w 0x67428a848505aa 0x4d42ea83df07ba 0x17642bb85e10a36 0x57c2f185d10b92))) (q (q (w 0x4d619f81ab0bca 0x173c0f98351159d 0x157209ac1350542 0x1e8c42080cd0db2) (w 0x6ae2bb8516833b 0x4d42f2815f0e1e 0xd6c3d28ae283e7 0x7ce15085cf03e6)) (q (w 0x304c102818904fd 0x7e43d1825b019a 0x214c45c41f9812a 0x33410287a50aba) (w 0x67404a85db03f2 0x1daa0cec0950bb6 0x1dbc2e985e10982 0x6760ce809503e6)))))) (q (q (q (q (q (w 0x7e62ee872d0bc1 0x1c3c0ce80690eaa 0x67604a81350bca 0x264c3aa824503f1) (w 0x25409a85e500d2 0x67604a819d11e2 0x7e62f084c307f5 0x57c2f1819d0b96)) (q (w 0x7e42f1419d83e6 0x6aa0fcc1f302be 0xa3e09a85e502be 0x15520cec19d0dd6) (w 0x1bac0458a670aee 0x179414782450e1e 0x1782147c13502be 0x1e942e585cf0aa2))) (q (q (w 0x1794122870f0dd6 0x17940af81ab051e 0x16d439141ab826a 0x13042e98025006a) (w 0x15540fc83fb0b96 0x6ac0a485770bc2 0x57c2f185e5033a 0x129a09ac1f3026a)) (q (w 0x79c2ce415f97e6 0x6ae0bd826c833b 0x11420f9c53f05e9 0x2cd422a41f991f6) (w 0x2e62136cbcd02b6 0x2a6c0c781cb126e 0x56c136844f0cb2 0x151a136cacf0542)))) (q (q (q (w 0x1c84315844f019a 0x9b61528bcd04da 0xa9439081870c55 0x185c1a78ab8851f) (w 0x2e5217ac15b0577 0x56c55c833380fa 0x2b3c136828f0677 0x9b630b834f179a)) (q (w 0xa3e30b834f0675 0xcee11a80cd05d5 0x2f3414787210576 0x2f3414787211626) (w 0x2f3414787211842 0xcfe4f6823e8577 0x294c390833b1799 0xe24222851f067e))) (q (q (w 0xaec3908c4d0c3a 0x2f3404a826d054a 0x1c1c487d88677 0xccc5e680950a3e) (w 0x9b45e682bb0676 0x9b61518bcd0e9e 0xa2c15dc455051d 0xa2e0ad80c3187a)) (q (w 0xaee0ad8b350575 0x1f6217ac44f05e9 0x19641478389012a 0xa2c00382bb05ea) (w 0x250a147c2a10666 0xa3c04a87210186 0x2b3c1368bcd0a3e 0xa3e08e8b3284db))))) (q (q (q (q (w 0x157400ac01504fd 0xa3c56742bb840a 0x48c1b942f5979a 0xcee0908b448667) (w 0x1f0411d81c90201 0x2f34102827f0e0a 0xc545e682f5019a 0x8ee1518bcd0e9e)) (q (w 0x16440f3886f058d 0xa845e681230242 0x8ec17a888b0206 0xb1e150823b0cae) (w 0x30a432d83af0b01 0x9b43298717058e 0x2f3411d82a10b5e 0x1c5c1ad894685eb))) (q (q (w 0xa7402f82e4862b 0x30a400389bf07b6 0xa8432c8bcd011e 0x1c17382f5062a) (w 0x194c38b82c71852 0x2f3430b82a10476 0x301c373423b84da 0x187214ec721054a)) (q (w 0x185c03f890f0cde 0x9b411d82a50c4a 0x9b611d826d053a 0xa9437382fd0c55) (w 0x8ec5e6826d0e42 0x8ec3908bcd019a 0x12f45f2832e8477 0x3da136c65b0d72)))) (q (q (q (w 0x56c359429d86e2 0x2b6a163c4c50396 0x19c15d42e580da 0xd3c11d869915b6) (w 0x2f3415186430c2e 0x1964152862b140e 0xa8432c80cd0542 0x81432c42bb979a)) (q (w 0xaee57482bb0542 0x202437642f581ee 0xc5603682fd8f62 0x46c3158b250d75) (w 0xcfc12b86be867f 0x130c35d433f8b86 0x184c24943478c56 0x105c15a85e28693))) (q (q (w 0xcf429887308697 0xd444088b6886a3 0x1bbc35d811b0c56 0xd1c17a86ed0f62) (w 0xd6629882c286a3 0x4ac2218369067a 0x46c31582bb06a2 0x1aec354833f0692)) (q (w 0xcf61a382f50dde 0x180409080d10ec1 0x2fb4376833f067a 0x1aec1a5834705ea) (w 0xd1c17a86ed0236 0x38405a42f58c56 0x6ce09281b2867b 0x76219fc353080d))))))) (q (q (q (q (q (q (w 0x1aea0ecc2f500ca 0x1adc3d882bb1036 0xbfa0ecc1d9068f 0x15842be434984ae) (w 0x6c2478185096a 0x35c29d819b0026 0x6e10b87548027 0xbd415d83350d1d)) (q (w 0x27d20c2c24b0236 0xfa40658b011052 0x46c15d86da8337 0x46c0c286428237) (w 0x1aec35f86590512 0x190c0c286be8237 0xd2e0d48b98830b 0x6140ad8b8714cd))) (q (q (w 0x46c248818f03b2 0xbd408d8b7105ea 0x208435d411b868e 0x1ec42488bec830b) (w 0x76608d845305ea 0xaec08d81850d61 0xd2c13c411b83b2 0x6160ad81cb1726)) (q (w 0x7662d984c10b81 0x244a15dc8cd0b89 0x120415d811b11ba 0x1d1417183cf0b7a) (w 0x20ec1ed831f13be 0x16cc2e283e50b76 0x131430b88168577 0x1d0217ac5bd0b7e)))) (q (q (q (w 0xbd43a2831d0d02 0x20ec2d983e50e96 0x12f42e042f58b76 0xaea17ac5bf05ea) (w 0x1d142de85c1097e 0x16cc3a582f5063e 0xaee1f285bb1076 0x46a17ac8f701ed)) (q (w 0xbd21a3c5c5119a 0x308c1a5c5b70476 0x16ec1f483db068e 0x16f415d84cb069e) (w 0xfec08d43478b82 0xd4615d85c10982 0xd4438083cf12e1 0xd1c1f283e90b76))) (q (q (w 0x10fc3bd8bcc868f 0x1a2c37a4347868e 0x22ba1a8c93f06de 0x11143be82e306ae) (w 0x7c18d84c71242 0xd442c3431b8b82 0xfa455285a50636 0x10ec15d85bb1076)) (q (w 0xd1c2df85c1087e 0x2c041cb819a8637 0x27bc22e811a8337 0x20ec0cd85af0512) (w 0x170421885c50b76 0xc6c2db83470b7e 0xc6442f89128337 0x117408d8bfd072e))))) (q (q (q (q (w 0x16dc0cd81350526 0x170428e84af0636 0x131c2e283e50862 0x66e15d83470b7e) (w 0x140c2b589d310b9 0x1464372836d0426 0x16c42d484af10c2 0x20ec19683db0b72)) (q (w 0xd1c15d85bf0b76 0x66c2de85c50902 0x7c45c9419b8b82 0x16bc62685ac8427) (w 0x16fa15dc2a10546 0x2cac2228491102e 0xaec0cd83d705c6 0xc6e2e085c5097e))) (q (q (w 0x3344f58a070b7d 0x16f460685b300da 0x1c942c381e70636 0x17040cd809707aa) (w 0xf44e38c088637 0x271c22d85bc868f 0x17042d581dd007a 0x4041a385ad004e)) (q (w 0xc6c04b8041019a 0x48c3b840418336 0x111a020c0410b0e 0x271c2d9431b897a) (w 0xd1e25f84c10b7a 0x17043ba82bb01ed 0x1040cd87911722 0x20f2020c0970202)))) (q (q (q (w 0x106020819b012e 0xd4628a82bd09c5 0xd1c15d88b701ed 0x7da1a9c5c10336) (w 0x1f3424d85bf02a6 0xaec2e0841708e2 0xbd420483530082 0xaec2e0819b068e)) (q (w 0x10243ab85c482a7 0x20842de42f58236 0x54e0a982f486a7 0x105c47b856706a5) (w 0x16ec0a982930b4a 0x23da0a9c2bb0b82 0x3da17ac52312fa 0xbd42e082bb068e))) (q (q (w 0x46a0a9c19b02a6 0x7c457419b957e 0x46a15dc3770672 0x91448e42f594c2) (w 0x170404286408673 0xd1e0408152810b 0x13ec08d43538802 0xd1e1a38ba486d7)) (q (w 0xd3c30b88210d79 0xa9a1b8c0d3188e 0x24a21bbc6ed0ef2 0xe2e3bc811b0712) (w 0xe7e35c84bd0d79 0x1a341bb80f70716 0x1a6c1b886b313e6 0x31c06986030bca)))))) (q (q (q (q (q (w 0x185c0358069019a 0x185c5074371869e 0x8ca1c5c281069e 0x74c0e5814710aa) (w 0xdc30183710e62 0xd3c30b86450716 0xb1c35c438b8502 0x1cc407b8c3d03a6)) (q (w 0x185c01b860306e2 0xe2c50781df069e 0x9f41a786170502 0x74c1ff42c786e2) (w 0xdc30181cb021e 0xe2e40080350b46 0x1a6c35c84c5070d 0x2c43718843094a))) (q (q (w 0x21c040868d0b8a 0x1b41a786170d56 0x7c4032823300be 0x2b141a7861704fe) (w 0x51c08d80370c06 0x55c22986b302d6 0x191440083711316 0x1a321c5c38b02aa)) (q (w 0x1e445982c7010e 0x6a414b860302c2 0x1b45a786450ede 0x9fc50c820500ca) (w 0x1e61c583710aae 0x307c03c888f01ed 0x81432282a31316 0x8ec27342c784fe)))) (q (q (q (w 0x1af21c5c69b06e3 0x1e433e838b0982 0xe9639d86bc8717 0x19f21d3c18f0715) (w 0xe960c78079074a 0x1b43ef843901f5 0x2d3c3ff80650076 0x286413f827d00f2)) (q (w 0x19121d3c18f074e 0x295c5e682a30516 0x9f41d38139074a 0xb1c2278c1f04fe) (w 0x194556428b831e 0x2d3a1d2cbcd0062 0x63c50c816715a2 0x29145da868c874f))) (q (q (w 0x194322806d0c06 0x51c0ad83a50062 0xe2c41281cb0516 0xb1c3558b4f0352) (w 0x9fc0f88a1904fa 0x1bb2145c3a7031e 0x1b415180f7067e 0x9c13f8c3d0c8a)) (q (w 0x55c0b98ac1074e 0x168c35e836f0982 0xa2c1638a3b03d6 0x5ce0c780790cfa) (w 0x13040698c4701ed 0x63c03c867d0d7a 0x5cc0668bcd02e6 0xb1c0e4855c8517))))) (q (q (q (q (w 0x191410280950eaa 0xb1e5e680cd0546 0xcfe153820b0f61 0x46a1c5c98b0235) (w 0x26144ff43a595aa 0x82c62a84f51202 0x3dc145839e874f 0xa2e14582c7067e)) (q (w 0x27e2163c1090269 0x24aa1d5c48306da 0xafc128825510fe 0x27041c28382875b) (w 0xb1c076882d0642 0x13b4249843b07b6 0xe0e23883eb000e 0xeb62b589d30759))) (q (q (w 0x120c28c82bd0ae1 0x242818505075a 0xcb41c185fd17d2 0x13b45e683db0926) (w 0x179c2f785f708e2 0xa4c30185ff0ea2 0x258a196c135058e 0x104422183ad06d2)) (q (w 0x140c28287cd0812 0x17f41f98be90012 0x17fc2f385ef0bee 0xf7c1d543838526) (w 0x25f41be80070be2 0x40c17d88490886 0xda4282835085f7 0x10442078443075a)))) (q (q (q (w 0x40c17d89330812 0xa4c2f385ef0bee 0x3b607685fb0902 0xc1c01081a50485) (w 0x2f34196838301da 0x1d440a484ed0206 0xb1c14986030bfe 0x64c2b940ed826a)) (q (w 0x77410882bf06da 0x8449981f70906 0x2234206835d0bda 0x180c14980ed0552) (w 0x17bc2f387510bfe 0x2f3409a82c70bee 0x281c0fb40218292 0x69628e85be81db))) (q (q (w 0x1ab2108c51d0ced 0x84417382438a3a 0xcb6087859a85f7 0x161a1a8c2ff0cad) (w 0x169a1b6c58b021a 0x45e1b68117021e 0x1ad21b6c28909b5 0x2cac3294383969a)) (q (w 0x91c00b43ab8cae 0x46a00bc16503ea 0xabc07b43ad8ee6 0xe5e1cb811a8777) (w 0x46a0fec1fd0235 0x141c08d42038406 0xf1627a811a8783 0x46a1e7c4f30235)))))))) (q (q (q (q (q (q (q (w 0x113c08d43d789ee 0x82e105811a87bb 0x46a1efc4e508a9 0xe4408d438d871a) (w 0xe561ca811a8723 0x46a1cec39d0235 0x81c08d439b8736 0xfa62728508840f)) (q (w 0x46a106c4e50419 0x207c08d42098412 0xffe272845287e7 0x46a207c8950235) (w 0x21cc08d44119226 0x11064b8811a882b 0x46a223c6e10235 0x25cc08d44499202))) (q (q (w 0x114e360811a889f 0x46a22ac8ff0235 0x276c08d4459936e 0x12164f7811a88f7) (w 0x46a243c9530235 0x269c08d449b946e 0x12be4ff811a894b 0x46a25acb5b0235)) (q (w 0x2cb408d44d9964e 0x137e5b9811a89bb 0x46a270c4e516d9 0x2df408d44e3917a) (w 0x13ce4d0811a89db 0x46a27ac8910235 0x2a7c08d44f794c6 0x140e504811a89f7)))) (q (q (q (w 0x46a283c73f0235 0x1d4408d45098df6 0x144658e811a8a1b 0x153a28bc4e50f5d) (w 0x1394085452389ca 0x14c62728bec8217 0x46a299cc230235 0x26bc08d453f98a2)) (q (w 0x153e2728bea8a8f 0x46a2aacc550235 0x280408d40dd81ba 0x15965fe811a8ac3) (w 0x46a26bc4d70235 0x139407c44298852 0xf461e8811a81f3 0x46a2b8c8790235))) (q (q (w 0x2b0408d45738ef2 0x15f64d9811a8aef 0x46a0c9c1930235 0xc3c08d43f787ee) (w 0x10ae215811a861f 0x1ec22c0c4e50dd9 0x1ed408d458789ca 0x11ae235811a8b13)) (q (w 0x22722c5c97d0235 0x13942b6459b89ca 0x60e0c1811a8adb 0x46a2d1c7990235) (w 0x2ebc08d43118622 0x16a627289148b4b 0x46a2d5c9230235 0x1e2408d45b5900e))))) (q (q (q (q (w 0xbf627282fc8b73 0x46a0c3c1870235 0x2cd408d4317862e 0xc5627283148b87) (w 0x46a272c4e50b29 0x8408d43a7874e 0x46e3f3811a8043 0x195a0ccc1990585)) (q (w 0x8ec56e45958e12 0x172615180f68b8f 0x72a2e5c6c501ed 0x28d41ec8a290faa) (w 0x40c3b782a30866 0x1b42ab82810ee2 0x175604b80cd04fe 0x25c066876f0785))) (q (q (w 0x175615185d501ee 0x25c3b783c30b91 0x17262ea818f019a 0x1bc11180df053d) (w 0x82c257839b0312 0x25c3b885c90716 0xa8c30540df819a 0x7243eb82768447)) (q (w 0x3084102855d048a 0x404081874f1816 0x33406f80970ee2 0x1604036843284ef) (w 0x1dc419f85ab140e 0x9de13b80cd012e 0x2b2a219c0cf151d 0xfac41e45c98206)))) (q (q (q (w 0xc42e484f90082 0x40c04b80fb01fe 0x18bc18d86408063 0x151426481f68083) (w 0x7dc11d861e81ff 0xa8411d864c8637 0x15163de869489f3 0xfea2e4c7a701ed)) (q (w 0x28aa2eac8d90e6e 0x110a2ebc5cd0212 0x124a19ec493067a 0x18ec03185d98eca) (w 0x40c05580b50bae 0xf5a2edc5d700e2 0x1ca42efc06b00d2 0x29c2eb87650baa))) (q (q (w 0x286a053c2dd0bb6 0x124a2f1c16f043a 0x2762053c63b014e 0x17962eb80a70206) (w 0x3842f4cafb0885 0x93431740e180f6 0x23436a84fb000e 0x38c20b86370a3e)) (q (w 0x2bec39484430812 0x18ec2eb80e1015a 0x108c15f424d8206 0x8941408a1b02d2) (w 0x19c031891701d2 0x2b412285d7159e 0x107422180470206 0x17ac32080e1049a)))))) (q (q (q (q (q (w 0x40c31d801d0bca 0x7605385db0bae 0x175c081841d0571 0x11e2ed809f003a) (w 0x30e43db85e300b1 0x40c31d806315f6 0x74023809f0bae 0x29c08187810bb6)) (q (w 0x26142ef401d8bae 0x17540d983ef01de 0x10c0eb8443014a 0x40c31d804b0092) (w 0x10e00e800d0bae 0x2ba023c21d04b9 0x40c02a843b00c6 0x86403583d68093))) (q (q (w 0x110c50d85d5044a 0x11c024804f0352 0x40c021800b01b2 0x175c00e800d03ae) (w 0x2942f440438c76 0x11e00681d700f6 0x75c00f804d0741 0x10c0734049801a)) (q (w 0x75c023804901de 0x342eb81030c76 0x1d3c24b401d803a 0x5bc19e401d803a) (w 0x2c0298057003e 0x124c07080ac8087 0x4342f54047803e 0x7600e85ad0e9e)))) (q (q (q (w 0x12e3a78bcd07f5 0x23e2026c74f1005 0x13e29e8289179e 0x1c40938065015d) (w 0x31c122889b140e 0x2dbc027862f066a 0x17543a78bcd003a 0x19042618615143a)) (q (w 0x10f4317404b8096 0x265c0f08130809f 0x18e415688f9142a 0xf7418b8637003a) (w 0x13c25f8a1d0c7a 0x2f342f586411416 0x1914317804b0e9e 0x16620b885080a7))) (q (q (w 0x147c3ee8b770c6d 0x1cec1ac854c80f7 0x2f340f3836f003a 0x2dda04fc6410e9e) (w 0x16402640a58642 0x12441ee863c814f 0x130c50e84bf0c2a 0xf7424840d98c82)) (q (w 0x27c03d863281c3 0x12c02980d9014e 0x3643a78bcd01ee 0x13203dc04b00a6) (w 0x136025805301b2 0xf6c1f884a51145 0x1c57d82e10886 0xe141cb83910c66))))) (q (q (q (q (w 0x2ddc58083210fba 0x16428f88330c6e 0x1ec2c78129009a 0x13631d804b00a6) (w 0x982029c2910ba5 0x76c07b40598986 0x149c38e407b83ee 0x155403284f6813f)) (q (w 0x36631d80a785ea 0x9c46787d30c29 0xc84319842b1762 0x1cdc1da82e1063a) (w 0x13d41eb82e3060a 0x18c03485eb07b2 0x100c18c8507019e 0x3be1cb863b0aca))) (q (q (w 0x6ce077863b11c5 0x3641cb82ab03f1 0x13d20fcc1b309ea 0x1fa210ec1b300c6) (w 0x18542d5862f1416 0x13f402685cd023e 0x19404b83d70bd6 0x132c10e83f30632)) (q (w 0x3641cb83dd0c7a 0x114c17180ef0812 0x7e431981b309ea 0x20cc2048538823f) (w 0xbbc20c85cd051a 0x6cc22980d908a2 0x169206cc0ef0c76 0xe5c31780d909fa)))) (q (q (q (w 0x168408f81b309ea 0x7e40d984f5023e 0x1904260804e81b3 0x3be5878144809f) (w 0x195a08fc2190419 0x118448441b38982 0x1cec32b41f985b6 0x1c0c1ef42198c92)) (q (w 0x7e622f81f8843b 0x93609680371571 0x3342ab81c914b5 0xaae0668a1884bb) (w 0xae61ef80370259 0xae40a382310e9d 0x2abc44d834f0c2e 0x334080883700fe))) (q (q (w 0x8b2134c269006e 0xf7c0668a071406 0xbe215cc2691572 0xde43ab8229081a) (w 0x512114c0f70502 0x55c0e481f90556 0x8a2155c2690572 0x171c14e85c70b0e)) (q (w 0x2ab4139806715b6 0xa543f781cd0b0e 0x3f408182810faa 0x8a61348adf019a) (w 0x2d3c0a288eb0b75 0x161c1e180f6853b 0xa7c08c829d02ce 0x33407e81030452))))))) (q (q (q (q (q (q (w 0x8a656f82690502 0xa761e18adf09c9 0xa7212ec25d0e05 0xaac114825d04d2) (w 0x56c10e870c8453 0x87613482ab0452 0x1e3c3e087111269 0x1b9c31181f7012a)) (q (w 0x87610e831b01a2 0x1a4212ec66b133d 0x34412e42698476 0x188430b834f05be) (w 0xa84328846308be 0x50c09e8ae1126a 0x9761348bcd0282 0x117c22a426981ee))) (q (q (w 0x12fc353429d88ca 0x1944450832e8557 0x4f40a08bab0556 0xe1c27142b98286) (w 0x117c5d582ab0572 0x5040a1813d08ca 0x23b215cc69104ba 0x130c07b846508be)) (q (w 0xae439781f70d4e 0xae612e846108be 0x50c09e8bb914d5 0x26f43ac863b0282) (w 0xae40a08143027a 0x117c2308477028e 0x28fc2048442857f 0x5f4079812b07d6)))) (q (q (q (w 0x1a8c3c183690462 0x50c0a0802b0d22 0x54431d813d01e2 0xafc33981f91772) (w 0x51c0a08143027a 0x118412e82b908ee 0x118422f899508be 0x1fc47e817c8057)) (q (w 0x50c09e8bb90462 0x3ce31d825d0282 0x50409e81431771 0x54426386a282fb) (w 0x7e61558a8b0ce6 0x2a2c015860d0ce5 0x1a8a015c6910d3e 0x1cac545802b02a2))) (q (q (w 0x3cc17181f90d4e 0x1aac0be8a6b0d06 0x1a42015c2b90c76 0x97407b80f38a3e) (w 0xaac23b869e82a3 0x5440fcc46108be 0x2562015c02b028e 0xc443142bf87d6)) (q (w 0x117c23082ab0d3e 0x17e40a8813d0572 0xa2428940318056 0x8a439a8651016e) (w 0x40c018829d1162 0xac2fc863b0282 0xaac34f886301e6 0x4f415c845f08c2))))) (q (q (q (q (w 0x1fc4328403182a2 0x5f431d829d0452 0x51c01585f90282 0xaac34f886303f2) (w 0x4f415c845f08c2 0xa2430540f382a2 0xc407982770ca2 0x544155869f10c6)) (q (w 0x18ec355802b0bf2 0x4f4230845f0572 0x105c580402b84ba 0x19cc48686a28063) (w 0x117c35384c1097a 0x2eaa079c02b05be 0x243433984dd05d2 0x188435581f70d4e))) (q (q (w 0x138c35187590c76 0x146c374851d09be 0x117c01580f304d2 0x118416f846505b6) (w 0x5040a1813d08c6 0x15240e5402b84ba 0xdf4095844281e7 0x50640582c2827b)) (q (w 0x1a4a0a1c14d14d5 0x3da0a8c697097e 0xac170417d8a62 0x97601586e283f3) (w 0x1d2a10fc02b043d 0xac41d42698056 0xaae01586f8853b 0x110215cc02b0925)))) (q (q (q (w 0xac0a242db8056 0xb7e0158418828b 0x26c2170c02b0ded 0xac52242f58056) (w 0xc160158afa85f3 0x20c2190c02b0e85 0xac299433d8056 0xdbe01589ca86b3)) (q (w 0x213a12fc02b04bd 0xac26b43798056 0xed601588488743 0x75a1f7c02b16b9) (w 0xac41541d78056 0x116015804487e3 0xdea1f9c02b17c1 0xac36c437b8056))) (q (q (w 0xd0e01583428833 0x2cba20ec02b1031 0xac18844238056 0x10ae01588ca8623) (w 0x10ca21dc02b0acd 0xac2ec44338056 0x12601580488883 0x11a021c02b0085)) (q (w 0xac05340478056 0xae01580ee814f 0x7dc07f84cd1565 0x1440a440ef8ebe) (w 0x197c043809081ff 0xb34167883e8123 0x117e04885ee88a7 0x114a230c2df1821)))))) (q (q (q (q (q (w 0x149c3f944538a36 0x1ea2231c2cd059e 0x19b2232c2cd0596 0x23427a445388a6) (w 0x124e262881688ef 0x1984232c52d08c9 0x129623285ee892f 0x11941fc879f0bdd)) (q (w 0x203a262c2cd0596 0x20d430c447f88fe 0x19b2263c2cf0592 0xb2c45644cb9656) (w 0x19a226bc669059e 0xeea157c2af0e3a 0x146c15743bb8986 0x126c33042af8c32))) (q (q (w 0x131c33283dd0a3e 0xabe26b8667055e 0xeee33483bb0c31 0x14841dd42af855e) (w 0x2fea157c2af0c8e 0xf7454143bb87ba 0xb3c16484ca8937 0x2b92263c6650cd2)) (q (w 0x132e2c385810646 0xabc07085210c8d 0x137428e866689bb 0x15ca26ec4c70a36) (w 0x137e3b7806700ca 0x202403284c50cc1 0x2461cd8090898b 0x17bc04884c506d5)))) (q (q (q (w 0xf742d184dd09be 0x131c260865d055e 0x118c33484bd0cce 0x24615184dd01ee) (w 0x197406689f308bd 0x13bc0f88a070982 0xb3416784c701c2 0x137407b84bd0cce)) (q (w 0x24432386690546 0x28b42e84091855e 0x151a05ec0b7017a 0xabe048863107ba) (w 0x131c15784d70ccd 0x18c439d8192855f 0x147c11d86690122 0x1211dc2af0cc2))) (q (q (w 0x182433182d30592 0x198416880030002 0x166419d4001855e 0xf842d884650bde) (w 0x18c416682cb0002 0x8ec323852d0122 0x1122000c2af0cc2 0x433640038412)) (q (w 0xabc24b40018cbe 0x2192002c23b0c8e 0x26c01b82090b12 0x24431880050bde) (w 0x158a167c0010cba 0x18c416682cb0b32 0x8ec323852d0122 0xb3c00082af0cc2))))) (q (q (q (q (w 0x191c1578661094a 0x2f433040018476 0x17bc11d8647055e 0xb3416583f9000a) (w 0x198411d86470a5a 0x42608357055e 0x616582c90cd2 0x161a781df0e81)) (q (w 0xbc44e383e50555 0x622980008123 0x1e3425381c906c9 0xb642438455064a) (w 0x5b424483f505ae 0xf74539819b088e 0x82409f84d8817b 0x56c1ee81870322))) (q (q (w 0x11520b6c19b017a 0x5b41d686dd0f1a 0xe1ee80bd0006 0x140c0fc82ed0649) (w 0x2f600183dd0dba 0x2e2c0e681391611 0x824192835f0976 0xc36e8503075a)) (q (w 0xf7405e844905b2 0xbb418f81f8817b 0xb6c1cd82f282db 0x5b448f82d70337) (w 0x5b6227800307ba 0x6440a2802b144d 0x82c10482031616 0xb74224891f06be)))) (q (q (q (w 0xf74227816d05b2 0x121a015c0bd0006 0x2f401584a105ba 0x5b40cd800282db) (w 0x128416b84868007 0x142a0c8c0bd0056 0x61c0ae819b8276 0x11540fc81c9034e)) (q (w 0x644001834307ba 0x5b405e802b0942 0x11540cd8b388007 0xe1ee816d0006) (w 0x7b2015c295032d 0x195a008c0110352 0x105c22140bd846e 0x61e182844282db))) (q (q (w 0x59c5688a190289 0xdf451e4167831e 0xef422b82dd0886 0x62a0c8c50b14de) (w 0x1fdc201418b8272 0xa720cbc417018a 0x66e1cb858b105a 0xf120d3c33f17cd)) (q (w 0xa9c1ee857708fe 0x8bc11881f1028e 0xe6c2da82da839b 0x2e6c38341ed87ba) (w 0x6d4472423b8cf2 0x1c1f58c0c852b 0x1fc04080870b82 0x2c5c3cb42ab8c82))))))))) (q (q (q (q (q (q (q (q (w 0x21dc320854b0556 0x22fc2ff42ab88ea 0xabe2e087b3021a 0xb2615080bd0c51) (w 0x1f42165c3dd062d 0x2f32166c007075e 0xa8c150862f182e 0xd6c10b8262859f)) (q (w 0xb3e16784f885a3 0xa8432d886f0e59 0x185c3a3865a85a7 0xb3c09185910ca6) (w 0xa8431782c9179a 0x170c5e642cf8546 0x18bc167872102b6 0x1d5216dc2a30542))) (q (q (w 0x2f3404a8a9b05a2 0xa8431782cf02b6 0x2a6a168c7210546 0xa8c3178155032a) (w 0x65615082d10e42 0xe243aa80a30c99 0xf7404a80070946 0x2a6c2b7807d158a)) (q (w 0xb440aa8bcd032a 0xa8c150862f0e42 0x23c04d82cc8147 0x5545e6824100fe) (w 0x1c84151862f05a2 0xb3a047c6530542 0x1f64126409b8146 0xb6c04a82d30ca6)))) (q (q (q (w 0x150412d807d075e 0x1c841688155179a 0xa8c150862f0592 0x18bc57c82d080fb) (w 0x1f404782a30542 0x22ea03ec09b0542 0xb440aa8bcd012a 0x1c8415182a10c5e)) (q (w 0x2514102807d80fa 0x33403e408f979a 0x86c5e6409b979a 0x9fc03e40a380fa) (w 0x8d400a8bcc82ab 0x1f404780a30472 0x68c20c40158136 0x540aa831b114a))) (q (q (w 0x23c04d80a3046a 0x1d3c03e82a5179a 0x3dc00acbcd0546 0x23e00a856c80fb) (w 0x2ba04dc015045d 0xfac093843702ea 0x6342ab40a380e2 0x28e429d40af852e)) (q (w 0x285c19b830082ab 0x28e4308815501ae 0x16342f087ad02ca 0x16340aa819f002a) (w 0x1d540fb40d7802a 0x17842ad85fe82ab 0x13542ff41658cae 0x5920cac5e102eb))))) (q (q (q (q (w 0x190406780d30192 0x1ad40bf8ba2833f 0x165432b80b70b46 0x540fb80c901a6) (w 0x14c40db807c82ff 0x34c2ca8657016e 0x5fc06480cf0abe 0x1fb20bfc01503ee)) (q (w 0x1a4031823f048a 0x178406986570bfe 0x3da0dbc0c9019e 0x12aa10dc015184a) (w 0x15ec36283230356 0x195c0fa8c25016e 0xffc0db864101a6 0x540698c2501ee))) (q (q (w 0x34c58f80f68357 0x29f2117c015036f 0x2ca42cf828d0026 0x17840698657016e) (w 0x1abc26686cf0a7a 0x1ac36286f10812 0x6ac010822f0af6 0x29f2009c0cf0192)) (q (w 0x13f41468537091e 0x2dc2d186b507ae 0x34c32b806b00d2 0x14f400980c90bc2) (w 0x18c3aa819e8193 0x4c0bf801300d2 0x4e00a81b70192 0x22e2064c2a700f9)))) (q (q (q (w 0x1f8435e417f846e 0x21ec1eb419f87b6 0x2c7c14684d503e2 0x195c20484170bc2) (w 0xe7400984030bfe 0x1e9c4e481da8357 0x6de00a81f70a22 0xc5c08d85a50edd)) (q (w 0x14e407b84fd036e 0x100c2048b1f0512 0x6ac32b839d0026 0x22a41b541ab802a) (w 0xe7420381ab0416 0x25542f041b78026 0x13f419f84090062 0x82c0db840307ae))) (q (q (w 0x6ae009839d0356 0xd9a0dbc84d0d5d 0x21aa117c6570b2a 0x7ec02f8125082e) (w 0x542e542358026 0x8e40ad8acc8473 0x2be4362843c8483 0xec1208bf510da)) (q (w 0x195c0f8822f046a 0x1ec0fd81ab184a 0xcec00a81ab184a 0x4840ba422f8026) (w 0xc4c09386570bc2 0x4960928c0e82eb 0x2ac0068461181d 0x19402f81f1024a)))))) (q (q (q (q (q (w 0x7c40ba87630bfe 0x47c32b806500be 0x6ac10682170276 0x6ac612822f00f6) (w 0x21452c411f802a 0x170434481f10c82 0x98a092c015023e 0x101c55c84a3158a)) (q (w 0x4143628a6702b6 0x19400980f70cf2 0x47c0d58c2500da 0x1ec00a812503f6) (w 0x1ee00a81ab184a 0x1b403282f90d89 0x3094009807b01ee 0x21a203dc0150356))) (q (q (w 0x47e00a8809184a 0x496533815b02ed 0x5d635a85250cad 0x100c32b84170329) (w 0x83643b82c083f7 0x5d40fb876f03f5 0x1ec404806503e2 0x1ee00a806d0026)) (q (w 0x17820fdc0150b91 0x10240d583b30062 0xc42af422f8ffa 0x8be11786bc846b) (w 0x1ec00981ab062a 0x8bc03d424180da 0x8be0d5851b00da 0x5408284cf01d9)))) (q (q (q (w 0xd940e4898081db 0xf340fc82e304d2 0x1a2404383850726 0x25745fd4105863a) (w 0x9361c281ab184a 0x47a146c20502fd 0x1f4a08fc1ab0026 0x17243a6815b06be)) (q (w 0x101c17e828d023e 0x6ac009880907be 0x149435a411f802a 0x540ba81f68543) (w 0x5d4126880882eb 0x6ac32b81f50026 0x51c23c86ae82eb 0x8cc441844508d2))) (q (q (w 0xb8c1ed80b109de 0x5404381ad0792 0x1a2403083850356 0x4c3b785ff0732) (w 0x254435e40b180ce 0x2c2126c6890b82 0x17fc1c2824d0672 0x1a2403380130ede)) (q (w 0x10742bd40b18732 0x2c2126c0350846 0x4c1c9824d0a7a 0x9361fe82f48163) (w 0x3da151ca6d0fa5 0x1b415380b18162 0xa9600a80130846 0x19040928b6b0d5d))))) (q (q (q (q (w 0x1ad40338385054a 0x108c1ef806d054e 0x1aba092c1ab0026 0xc640bd849d020a) (w 0x7d432b840504fe 0x1dbc2ff839900da 0xf7c35a824d00ce 0x4940d580130846)) (q (w 0x19043aa8868820b 0x1b421182a7020a 0x41600a80670026 0x3da092c4e10d79) (w 0x1ad2126c0150e32 0x1d541ff824d1392 0x19c03681ab03be 0x281c19f8868849b))) (q (q (w 0x2c2152c0150026 0x6ac32b8c2503ea 0x2c600a824d0c82 0xf7c0e48ac70359) (w 0x2c450382a504fe 0x17fc082824d0c82 0xe140d580130ede 0xe64344806d00ce)) (q (w 0x41615385c88163 0x1b400980390846 0x5020e4c0150162 0x72445282810162) (w 0x2262126c01500da 0x1b41c281050616 0xcc3b34105802a 0x2fd42d48948854b)))) (q (q (q (w 0xc8c48188110346 0x4c0bf8b8f1662 0x5fe03680670356 0xdec15281050bfd) (w 0xe64344839300ce 0x4160bf86410162 0x4140e488e70499 0x239a082c0670026)) (q (w 0x2c40ba417f8026 0x2a4c0144175820a 0x5405881f7004e 0x5438f81f68053) (w 0x5fc368823e8347 0x108c0ba80390c82 0x19c009880d0346 0x195c05881f700da))) (q (q (w 0x54014859f020a 0x309405885c88053 0x5d600a81ab020a 0xdbc2af888701ad) (w 0xcc1ff840905da 0x108c5fd88111132 0xdec0ba848b0646 0x2c40828c250052)) (q (w 0xa60d580130726 0x4c01488090541 0x2c600a865703ee 0x1dbc01b807f0545) (w 0x2c400980291012 0x540d5865703ea 0x195c43a8ba68163 0x2112082c1ab00fe))))))) (q (q (q (q (q (q (w 0x1bc03885c10492 0x17fc32b81ab020a 0x4c014807b0162 0x5d62bd807c820b) (w 0x4142f0855b0cad 0x2c60d580b10bfe 0x2c43208029023d 0x40c39382348163)) (q (w 0x5416080b10052 0x47e046833c820b 0x9ec14088770209 0x4c0148809051a) (w 0x20242e482410162 0x6ac009802905fa 0x146c0d54029802a 0x19e400980ed01ee))) (q (q (w 0x2c611780150052 0x3b600a8c250b95 0x4160d580b10435 0x55636281db02a9) (w 0xa40d5875501d9 0x3b6045822f0162 0x3b40fb81db0435 0x5fe0db867881db)) (q (w 0x68e5c982450a2d 0x2c4612802902fd 0x7dc0d180150356 0x309401486790566) (w 0x8bc2ff81ab0162 0x124023417f802a 0xa4076817e808f 0x3b600a81ab0162)))) (q (q (q (w 0x6bc02386270809 0x49c20b80e901ce 0x65420b846f00e2 0x5fe05886570026) (w 0x170432088771089 0x3b432081f502fe 0x17fc0d580b10cae 0x55600a815481db)) (q (w 0xbbc1e98125033d 0x1704320816505be 0x210c17c811f0132 0xe6408286c50806) (w 0xa40d5801301da 0x10cc34440138162 0x1b14009807f010a 0x9245d38029020a))) (q (q (w 0x2c432b81ab013a 0x2af42e040858c82 0x552042c013010a 0x414058809500f6) (w 0x214009c0130052 0x1ee3b781408053 0x2163d380030d9d 0x195a04ec1210ec1)) (q (w 0x16540148c3f0de6 0x2c605b80cd0182 0x167c0198155065d 0x30fc32b80b1022a) (w 0x3040348ad30bc2 0x224014809d019a 0xa420686968067 0x22604e80c10bc2))))) (q (q (q (q (w 0x1a22058c5930d2d 0xf0c2d180b1057e 0x30fc03580b70d8a 0x22404e8029019a) (w 0xa40668c3f01ee 0xcba044c015013a 0x2c632b8029187e 0x1b3c3d381c50b45)) (q (w 0x195c01486970162 0x33409080890e4e 0x190404e80c10bc2 0x56c2e140338066) (w 0x4744a685e08113 0xc1e187270206 0x170401480890c82 0x2f204ec0150066))) (q (q (w 0x195a058c5e10522 0x95c058867b0522 0x170408e85e10d7a 0x40c2bd80370066) (w 0x21404e86c50e4e 0x1384477409d8052 0x41632080ed8d7a 0x30408e811592be)) (q (w 0xcc2e0809d0d12 0xcc08a85c08183 0x76a08ac123013a 0x18c39281f70e16) (w 0x1a2400a8123022a 0x814175823e822b 0x1ee00a807a823f 0x1ec362842d0079)))) (q (q (q (w 0x40408f86570b2a 0x17042cf8111012a 0x30408a85e10066 0x170404e8689020a) (w 0x2dc3ca407b8066 0x1a2406085e100f6 0x27429e80290d2e 0xb8418f857a80f7)) (q (w 0x281436740c186c6 0x97c1ba80c1006e 0x1782082c07b012e 0x257c08e86bd14ea) (w 0x5540fb8069017a 0xa434b810503b6 0x5403d8097013a 0x178405b82868223))) (q (q (w 0x25c04e8acb01f6 0x1ec29e80df0cae 0x76c0fb81110c82 0x92417f4097802a) (w 0x37c32b80970206 0xcc2e081db03ee 0x444320807b0a7a 0x2f02019c105002a)) (q (w 0x2e5c03e407b802a 0xcc04ec029012f 0xe6c1f583d48067 0x10a06fc689011a) (w 0x88c46482af006a 0x6441eb839504d2 0x46c2888281028a 0x2d541d384af052e)))))) (q (q (q (q (q (w 0x1af404e80c70416 0x12402a40438066 0x1161be804500ae 0x12636280030785) (w 0x11401a81bb03ed 0x2f1416085c11192 0x10c32b80a10512 0x14f401985ff010e)) (q (w 0x21dc014809d0092 0xf5a021c0150456 0x31c5aa84af0322 0xbfc366865703e2) (w 0x8ac43b80330bfe 0xe6c2e08347021a 0x17fc021868901be 0xa404e80490066))) (q (q (w 0x21414480bc8087 0x95c00a80f70582 0x170408686bd172e 0x190401985ff0052) (w 0xc3c1a840558086 0x22c10483d700d6 0x15e02a80430c82 0x1d94220832903f1)) (q (w 0x23241eb806b072a 0x82402b80710066 0x190428482450116 0xcba02bc0550086) (w 0x31c1be86570092 0x2b40378443001e 0x29bc16c83950772 0x22c03882090e52)))) (q (q (q (w 0x2e5c02b825b04b2 0x15402186410a12 0xa045e240438052 0x15e43e865680ab) (w 0x195c2e083490d79 0x1be02181270206 0x64c0bd802d03ed 0x1bc0638571046e)) (q (w 0x5402181290b3e 0x31c02a84ae805b 0x49c01686410b82 0x15c01985ff0086) (w 0x49c2e0802d0c82 0xb601985ff0086 0xb42c080990de5 0xa401985ff0142))) (q (q (w 0x28437940438cae 0xb42c080330bfe 0x15632b82890052 0x94c1278199025d) (w 0x1ea42e08019092a 0x22c07b81bd0582 0x10c344838900aa 0x9ac01685810d4a)) (q (w 0x195c01985ff0512 0x6600a80290d2e 0x22c2e089f70d79 0xb4014869700fe) (w 0x8fc14b84188087 0x8140638b8f0aba 0x3a2021c0190086 0x1c4093886d052e))))) (q (q (q (q (w 0x1d41314055818e 0x4a436f859e80df 0x91402a85c100de 0x219460581590876) (w 0x10c3448099186e 0x64102823703ee 0x5542914019802a 0x2a43c94043802a)) (q (w 0x8fc021837d027a 0x3ac03480c70532 0x11c038802d01ce 0x170436b81030116) (w 0x6446485ff021a 0x10c419440438066 0x1c4464804303ae 0x6408685c10116))) (q (q (w 0x17fa00cc0330bfe 0x6432080330ea6 0xa434b802d0712 0x15621a87328087) (w 0x15422185290609 0x2fd400580b502de 0x392005c127052e 0x49c03886d5008e)) (q (w 0x31c01583e90016 0xdb2005c071005a 0xa400586570142 0x6432080330bfe) (w 0x10c344400b805a 0x2e005802b87d6 0x10e20f83450885 0xa043ae802301c9)))) (q (q (q (w 0x1384295853903ee 0xcc2ff86bd10ee 0x64014802d0b02 0x10c51e84090b3e) (w 0x31c00580710056 0x2e9a011c015024e 0x21c011865710ee 0x190401680330bfe)) (q (w 0xc2447e40238032 0x3e21b80a3001e 0x8c3448043811a 0x2e093800b0056) (w 0x25c1e189c70af5 0x8e01488db140e 0xfbc160828113f5 0x1904076802c8057))) (q (q (w 0x11e00585c10032 0x7dc04b82ab03b5 0x17fc08680290046 0x31c01580150066) (w 0x1a2443b810d00ae 0x160401985ff008e 0xb400c86410052 0xae00a800b0b82)) (q (w 0x10fc02b80c70045 0x1704124852b03ee 0x167c00c86410016 0xcc2ff802b0252) (w 0x2e9c32b4023802a 0xb8c1ef847c808f 0xf3419a857b028e 0x160400a80f714d6)))))))) (q (q (q (q (q (q (w 0xe24023852b03ee 0x40c094859f0492 0x6432083470056 0x1a5c01985ff005a) (w 0x1a2400585c10052 0x1a5a005c0150046 0x2ec2c085e10f2a 0xcc2ff80290016)) (q (w 0x12343b686b48033 0x14d2011c319095a 0xf1c32b8023024a 0x178434b840d084a) (w 0x2c05d858101ee 0x5401985ff0052 0xe41bf83608047 0x244178829d06f2))) (q (q (w 0x1b3c3d381db138e 0x64344802303ee 0xa42c0803301ee 0x844754019802a) (w 0x28e435e80330032 0x1442011c0150016 0x1b5c26c84e70eaa 0xae00a82090116)) (q (w 0x2192016c0150419 0x142401582450162 0x170401682090116 0x640108a390046) (w 0xcc01486970016 0x8e04683d48017 0xb12014c0150385 0x54161402b802a)))) (q (q (q (w 0x15e00a82308073 0x8ca034c0150581 0x541fd406f802a 0x25e00a87ac80eb) (w 0x15aa04ec0010ae9 0x541c340018002 0x2c600a81f68153 0x1eaa05ac0151429)) (q (w 0x5436d40bb802a 0x37e00a8334817b 0xb52072c0151041 0x5439d40e7802a) (w 0x3b600a882281d3 0x86207bc01509c9 0x540be4105802a 0x27e00a809e8223))) (q (q (w 0x124a08ac0151035 0x54413411b802a 0x49e00a81cc823f 0xaaa094c0150475) (w 0x31c2b84015802a 0x4f61408068825f 0x17fa0a0c3c300f9 0x7c404d41558066)) (q (w 0x1b1407083c282b3 0x35606a80b082cb 0xd4a02ec0f100b9 0x12fc0a5417d81e2) (w 0x5fe25f84208297 0x1f20c8c2770451 0x6b441941959742 0x106020863e8333))))) (q (q (q (q (w 0xaa0cfc2071369 0x111438941a383a6 0x1f20d5c5470412 0xb8400341ad8f42) (w 0x7d4023891d00fe 0x6b435740478cae 0x6b44f88140835b 0x24740038c2507be)) (q (w 0x1ba0d6c65703ea 0x130409241af810e 0x133c1b8412581f2 0x6ee1b885f4836f) (w 0x6f633884c10d2d 0x1dda00dc01b14cd 0x53402b41c38206 0x7261328110838b))) (q (q (w 0xf5a0e6c44d0161 0x1f20fbc221042e 0x1a0403e4207977e 0x85e3e980b0841b) (w 0x73c0e8816f07e5 0x86638a807c82df 0xe6423883eb0045 0x86e20b89768047)) (q (w 0x40c3bb83990046 0x886081842e8047 0x40c56581130269 0x1dfc110c22102a6) (w 0x18c1e0886a8453 0xf5403283d700ee 0x374182829d071a 0x8a41bf80230206)))) (q (q (q (w 0x19d41f387ea80ef 0x1dc00c807d0982 0x28c58340778442 0xfac081808d086e) (w 0x2e04087859c8147 0x45c051814881bb 0x1de11080770147 0x442114c4c10151)) (q (w 0xdf4051422f8982 0x75a03bc0770442 0xfac051c443139a 0x8c608181170292) (w 0x273410081d7058d 0x88403b81030886 0x8d601a80b08467 0xa62119c3eb0465))) (q (q (w 0xd4008813b0272 0x107c00f82bb01d6 0xa74051401185ae 0x8c411984710022) (w 0x28e03b82210206 0x8e2118c98509f5 0x1ac5ac40a38146 0x1c41f383d503f2)) (q (w 0xfb41944233811a 0x75c1f582328477 0x1c404681030476 0x1c41f5800e80e3) (w 0x802007c08d0206 0x244409a84430212 0x884081800f07d6 0x802007c0a300ee)))))) (q (q (q (q (q (w 0x110c488843b058e 0x28c03b82210206 0x806260800a80e3 0xcac1a681b10971) (w 0x3ac10080750006 0xfbc00f80110fd6 0x11c408b8071053a 0x88403b80a3001e)) (q (w 0x66a007c1030046 0x14c439e8be7082e 0x1cf2008c00f08e2 0x4400fc00f0386) (w 0x1cf420b858a8023 0xfac00f800f0042 0x3e00785310022 0x2b4039800d03ad))) (q (q (w 0x1ac03680610886 0x2341f383d5060a 0x361f5800f0206 0xfac00680430291) (w 0x2d1c221400d8206 0xf541cd838f060a 0x1540e3803e8023 0x38c4e68309115e)) (q (w 0xf4c13f844303ae 0x9ec140801100ce 0x235c00780c711b6 0x3423881170206) (w 0x8e0738514803f 0xc141bb83bf09fa 0x7c1be843503e6 0x264033889b0062)))) (q (q (q (w 0x9ec140801100b6 0x3c063800b11b6 0x11c408b810311ae 0x2c1403e4011801a) (w 0xf5c28d805b021a 0x17c5aa8a6f00c2 0x31c008829d0eca 0x45c2388153001e)) (q (w 0x43c278400d801a 0x1dc4006401193ce 0x2c2006c103001e 0x2f9c03e400f8e4e) (w 0xc60c480b0803f 0x2c201fc29307ed 0x37c058404395a2 0x16e0b380b080ab))) (q (q (w 0x2c2030c2e70341 0xa2405e407181c2 0x1de57280b080e7 0x5a04cc2450345) (w 0x153c03e4017856e 0x23e400b82fe8147 0x151403e40178aa2 0x190425f863c815b)) (q (w 0x386193807c81bf 0x62a071c16f14cd 0x79c4f340e783d2 0x23e2075c03900d2) (w 0xaf453541539102 0x56c00d80e282cf 0x38e1b686448037 0xbfc15682450425))))) (q (q (q (q (w 0x6265d983b282df 0x18ca071c0bf01c5 0x68e324867d0746 0x5be135816f0161) (w 0x7d448341b18b02 0x192411486568387 0x75e0f3802a838f 0x1f20f4c36d0c65)) (q (w 0x5bc0e341f3837a 0xdb432042138b02 0x8a410981c7017e 0x84c0e380bf03d2) (w 0x2aaa0e3c58103e6 0x128c3c341e9848a 0x89c474803507be 0x79c0f4802a8427))) (q (q (w 0x130c05882130b22 0x71c32686570152 0x165a0d8c1b10153 0x130c058821314ca) (w 0x2a40d8869700fa 0x154a054c1c70b02 0xd7401584d103c6 0xa0c01a848b0b3e)) (q (w 0x2c402381ad050a 0x28400a887709b6 0x190432b86110d4a 0x71c1a7858108ce) (w 0xd1c04d40478152 0x286071865a8137 0x2441718635000d 0x16441be803506ca)))) (q (q (w 0x140439c80b1042a 0x2a402380a10c5e 0x24bc2e640e3838e 0x279c02581ad83ce) (w 0x26a050c0a10496 0x271c2ea83eb03ea 0x12c0d6858e8137 0x28404d80070f16)) (w 0x137 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1837523629186318408),(1,129208120197234),(2,13893034094),(3,1753174),(4,63779258589244),(5,112),(6,1761313),(7,113810192195630),(8,819742003264167969),(9,14698340464),(10,62568626329400620412567583),(11,302092130372388304862560313376),(12,942192),(13,1040432130981806222),(14,12214255649),(15,15704997998),(16,86871888511009),(17,4501550553319300628536),(18,47758325767883441664434204),(20,495421800352890894),(21,3758489632),(22,100063074811936),(24,102815948431406),(25,1302640),(28,4026925088),(31,801703411941875738),(32,128655344189494),(33,842268248410013742),(34,7637672708778065272974),(35,571994191469721455249276010527),(36,119860592787567),(37,100066095161398),(38,12215099446),(39,102266795843638),(40,6899870500373311791134),(41,7600761162795118428192),(42,1058448720527736864),(43,30790016876566),(44,549501280637542431),(45,1058448727105191982),(46,932345738648887327),(48,4464575984433388511257),(52,4026990624),(55,30239925518358),(56,1058472918575366190),(57,1040432126820311072),(58,942190),(59,1058470170803527726),(60,932347938948333688),(61,4464575984431777832985),(62,999534),(65,963870386016215063),(66,119858445303919),(68,1040432130981879922),(71,14630674542),(72,127008023109774),(75,3758358557),(76,12416589856),(77,38385657297646107778009383150547329055),(78,14942407690241203429452),(79,63229502382127),(81,837756399827927070),(82,8670960626971792859293),(83,124259512541298),(84,69823509700931115926421535),(86,128657491181658),(87,129205167038621),(88,1425454),(89,13825425455),(90,8120606752),(93,544983387358937113),(94,1040432126820319264),(96,64987437582178814188961903),(100,15704932462),(106,11677941839),(107,47152608474985961500180506),(108,986406528108871734),(109,644071375254192175),(110,70730683554865774146175009),(111,126456051916854),(112,128655343697978),(113,571994191469721443702189326367),(114,8188207207),(115,8671005642625088069777),(116,8188207183),(117,819734304602423328),(118,8188157999),(119,783713204232380446),(121,6457126128998219513887),(122,85772108693537),(123,15704416366),(124,113257550340174),(127,6899870500374049988638),(130,113262180909114),(131,126456320352314),(133,119854485848123),(136,12483190894),(138,8188207211),(139,86871620321313),(141,876647),(143,14631256174),(146,113257550340207),(147,69820004526785198222139414),(148,927841584031326240),(150,1040455770481934478),(151,842273747042017394),(152,34458075451054643992690728),(153,4464639043075850993704),(154,1277980),(155,14905419600110310195234),(158,12684034080),(160,15705161850),(161,3800421123141765816351),(162,12081004712),(164,86871888756769),(165,4501523530071866662954),(167,128653464551454),(168,126458467835994),(169,711647909921423390),(170,917534),(172,98410049232918),(175,129207784415402),(176,8486322025807343861928),(178,927844339320504431),(179,3209981193745552646175),(182,986407079609893021),(183,69822218140564998813122591),(185,1058448728514576504),(186,15705358458),(187,127008761127078),(188,1908873),(190,819738698756382743),(191,4464621029225151258671),(192,98414411800658),(193,134155116961906),(194,69823841746828046554751146),(195,990910679505698961),(196,539798077934971536792732778525),(197,8671005642625155195053),(200,69822365984779753204473971),(201,102816619053134),(202,128658296487983),(203,120407261962397),(204,70728875616289225422979103),(205,1058466873409724530),(206,1053921485226065969),(207,846779546632380530),(208,544983388365709337),(209,927843790034157600),(210,128653062004760),(211,1917051),(213,66195440807834548662231110),(215,391843407506751519),(217,102262031114298),(219,6107553839),(221,119857371529246),(222,119860592762970),(223,770176012641493006),(224,4280162589091381600311),(225,4464630027627574779935),(226,463901551636111382),(227,69823509791004757741273119),(228,7718420539),(230,11677941873),(234,13097638680887109738530),(235,62126165327889),(236,113259899117592),(237,13825335343),(239,13893034107),(246,129208120172658),(247,12148154512),(249,119860592853082),(251,115461137539186),(252,14228750536),(253,15704899706),(254,100617462112370),(256,909391),(257,12148170866),(259,128658297176186),(260,12282388594),(261,12550824050),(262,15705260142),(264,128656685883470),(265,8523328107793737719923),(266,62126165319697),(267,1053944578527313966),(268,128657491705966),(269,14698561693),(270,69823362131476081516896302),(271,968389382498779286),(273,66524480462880),(278,8670811983992618975386),(279,102262299828303),(280,116560917356658),(282,113809185431598),(283,102816619552880),(284,15436726394),(286,126454441394206),(289,128658296496230),(302,119311441690777),(304,67077591719967),(307,86871619608606),(310,128655343681649),(311,1035907086716624945),(315,118210050777247),(325,102816082419832),(327,12282224797),(330,15436038191),(333,1053962723153895598),(339,15704932475),(340,981871590655082529),(342,549489186278096927),(344,252231818252902422),(345,67075511279647),(346,62125561348125),(348,14564294809),(355,10469253151),(357,129208120205426),(370,1053962723153830042),(372,36574175471421786570547247),(379,752167665808498758),(381,8634112167668318134343),(383,3959881760),(386,14228791441),(387,102265185591326),(391,842273745968218226),(392,1058472920589369458),(394,932343539492151411),(395,15168397426),(400,121510733422799),(403,128655343607866),(406,1035907085977788447),(407,8188182587),(408,986391685037818015),(409,96217939001489),(414,995413729243398294),(419,83566574952471),(421,119856968876056),(426,463918595744325646),(428,71032878391039900127920242),(430,7382720571),(440,901211),(441,788217906391629969),(449,128658296356969),(453,102815746965618),(456,120410819158130),(459,120410953375858),(461,14430134386),(462,14698569842),(463,15704457327),(464,6936818041063652671602),(465,66524413354016),(466,1035946125620854898),(467,15168135282),(469,8486340009964115378234),(472,62129386938445),(474,14832853192),(475,8633630217082751082527),(477,71032915284523648158122098),(481,15705161839),(485,48384350666774),(487,134155586912370),(488,120960977199218),(491,134154512908402),(494,129208120270962),(495,15705333875),(497,1035927977369919527),(504,103916399558813),(511,15436898419),(512,963870386419859479),(517,30239925461017),(519,1017933926604423282),(520,124259042738290),(522,842273746773524594),(529,1058466322848104590),(531,927828394321231905),(532,36574212396444478840692774),(533,120410819068061),(542,901179),(547,1058473471284658290),(549,194621209395299),(550,8188207151),(552,15705358563),(556,69520134538887693346340978),(557,463901001410535438),(558,544998784414605372),(565,8523287577596651708530),(571,986407080079597682),(573,120410080764018),(578,120960977182834),(584,129207784399023),(588,981871589849776161),(589,71032915266509249380204658),(591,824246703410585742),(596,4169428079254035488785),(599,103366643630194),(602,1017916332539568242),(603,65894353303289232836419662),(613,8338860669255665279091),(621,517946946456313882),(624,66528306159728),(630,846779546565165170),(632,100066161795102),(633,842274297670320242),(637,16375799922),(640,102266795671609),(646,86869069914142),(647,118209782366374),(658,7181131823),(664,12483256435),(671,995410978652020850),(673,986375739904549006),(674,128657491091546),(677,8188182575),(679,837756400364838942),(683,12617998506),(684,34760712756848120325087279),(688,103366643654770),(690,990912328974811250),(692,1022377595532795942),(697,1058472920119394418),(701,15705358447),(702,846779546565034098),(703,1053962173465280654),(704,14630740083),(705,222109000089699),(706,36876702132791714104836200),(707,15704481907),(717,837769594504372278),(725,1058448728514576498),(732,1040432130981847154),(737,100616455315570),(781,128656685875247),(790,126456320450662),(805,129207314800799),(829,8671005645374336917646),(831,8043744286519219970071),(832,15705260155),(835,8523382168583667310797),(866,15436726383),(867,1035906536960811024),(868,711652309981650974),(869,8486466157486952202270),(871,15436464239),(873,4058747620858488348719),(874,12617998487),(882,544999334170386520),(885,100066027577372),(889,55313890820063541456011290),(897,1058448728514674830),(898,842272098311438490),(900,85769423659067),(906,128657491705979),(909,120960977617055),(914,96217938968721),(917,544997684231585830),(918,544997684231733304),(920,32988570320927),(922,932341340871843994),(924,544997681010171936),(926,14631256187),(931,544997684231659537),(932,711647911263723535),(935,12215115830),(938,1040432131183337622),(941,113260301770782),(948,120411020517526),(951,932341340804694166),(952,118210050654367),(955,120410952958111),(962,128653464559646),(965,4243142982560129671199),(970,4501523517975895973914),(971,30789547065375),(973,7489927596308643373082),(974,4058499894839288782862),(979,15704899695),(988,8486484158688973414439),(991,508936997617000473),(992,102816753819802),(993,86869271273502),(994,128649974456375),(995,828762947891413043),(996,522480784800964637),(997,1035945575932575886),(998,62129588371516),(999,66528171671602),(1001,1053944579131490446),(1005,10201014327),(1009,100616455323807),(1013,927828394858102817),(1018,120410953302203),(1021,85765665447968),(1023,103915594293390),(1024,96218677321870),(1028,1058466323049865370),(1032,129207382008015),(1033,14765744330),(1038,118210788810902),(1042,1058470169796796570),(1046,129207314825421),(1049,128655075270710),(1052,118211594494102),(1056,12416557208),(1061,66528171851832),(1067,121506706440334),(1068,8486430102296889712670),(1069,8043600154838469697559),(1075,1035928531287408799),(1079,102264782405689),(1083,12214730809),(1088,86871082672158),(1090,819741996821512222),(1092,927828392173494287),(1093,12483526717),(1094,119857371635742),(1097,1035941171509780551),(1099,12550660249),(1101,12215058489),(1107,126457662529583),(1109,71032767710572707816292511),(1113,1040449725517127830),(1114,819741997626818590),(1115,102264782938136),(1116,1053945129088696474),(1120,986376289995956366),(1121,128657021952174),(1122,113262180917326),(1123,102264246067216),(1124,86871083188257),(1128,87971601817753),(1131,86871620124705),(1135,50031738896413),(1136,86869606776862),(1140,127008761110703),(1143,544999332425162777),(1145,30239791251481),(1147,119856968982552),(1148,3959816224),(1154,14161477815),(1157,8043600137797717377053),(1166,391843957598208031),(1174,59379735289885),(1181,1842027227269890082),(1195,67077994668061),(1204,106994436563929452900040754),(1207,824258249557745814),(1210,972895730301067417),(1213,4501501008774590865485),(1218,16443408573),(1224,15772377293),(1227,66528037265449),(1237,113261912383542),(1251,127008090284239),(1252,129207784661199),(1255,1040445877025063113),(1257,15089945614031377539106),(1268,1103498469220696214),(1272,127008761372879),(1278,1058449279075868826),(1283,1058448728716075162),(1288,8486430115490425069607),(1292,102816485294234),(1294,128655075172406),(1299,1044962122311000233),(1300,124807925784691),(1301,12214255646),(1303,102815008792718),(1306,8670987648019868377263),(1309,1040428282691272873),(1318,986391134678106271),(1320,120407261962393),(1333,391843957598109727),(1346,508936997617008665),(1347,118208171557006),(1352,508967234186854414),(1353,120410684514446),(1357,12349530278),(1358,8486430117692468551751),(1360,4280162600086766542898),(1368,8375371312398068310103),(1372,1040455773099507878),(1374,14698143897),(1378,101716571013289),(1385,87421443293326),(1389,1053962723422486682),(1395,1053962723153674399),(1414,1058472916629209118),(1416,70730646931632093518160014),(1423,12483256432),(1426,62126165450784),(1428,1058466322848276625),(1429,544997684231815238),(1435,515045623493308057539496787994),(1441,100616052662414),(1448,932346290217803935),(1450,12550840477),(1458,124806650757288),(1464,129205234262191),(1467,990912328102273181),(1473,8080619744877047865404),(1478,127004197216286),(1483,14630740080),(1485,113261912113209),(1488,128658296397871),(1491,517946396499173398),(1494,1035927977906790439),(1503,128658297176175),(1508,355810761995763743),(1512,128656685785135),(1515,1035914785915191329),(1521,1035930176661700664),(1523,15704998011),(1524,128653464657950),(1527,119856432111632),(1528,126458467934310),(1533,8670987648569691291822),(1547,120408805474463),(1555,102262836756595),(1558,15436021871),(1570,12483256440),(1571,14630740088),(1573,15704481912),(1598,837756395867996190)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2567623 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2440038389166d 0x1f426180b1006a 0x38c05f809b06fa 0x2a40e38581008e) (w 0x26e10a8696808f 0xd4048867f174d 0x1ce4058809b0b2e 0x1a6c34b86370496)) (q (w 0x71c05480470c9a 0x195c100810a808f 0x3a432440918cf2 0x111407c84e88137) (w 0x130c26080b111d2 0x1c2c08389011e 0x7cc0488047001a 0x3e40e040a18b02))) (q (q (w 0x1c04d807d0982 0x724326409b801a 0x28400e809b037a 0x24602385810122) (w 0x13bc0f8808b0ea9 0x23a41098445022e 0x2c04784c30162 0xe24048858101e2)) (q (w 0x26e023800d000e 0x28602280350399 0x2e9a054c5910b5e 0x2cda071c01d0022) (w 0x2c4071837d006a 0x9405480bf00b2 0x26c00e80870032 0x40c2c080f10712)))) (q (q (q (w 0x434084810f000e 0x2441a78047001a 0x126405085b680b3 0x24402c86970552) (w 0x3c40238103021a 0x6c05840478b02 0x1661ee88e88037 0x12403e40918162)) (q (w 0x12602380030e2a 0x1660ef80590399 0x1640b781df01c1 0x1240ef80470016) (w 0x2b402c86968137 0x26c02481df008e 0x26e023800280b3 0x28604d871501c1))) (q (q (w 0x2a635c84bd06b9 0x2fe1258a1d06b9 0x28402c82890059 0x2a405f82fe81c7) (w 0x16404d80a101c6 0xc38a80ac80b3 0x21202cc04700b2 0x170403e8045006a)) (q (w 0x3c401081031192 0xd402240a1821a 0x2b604d82188153 0x21406e80a90b7d) (w 0x1c5405080ad097a 0x40c08680490136 0x11c07880590042 0x1262988104808f))))) (q (q (q (q (w 0x2a6a02cc0e90d79 0x23a4058409b848a 0x2a622686568143 0x19f2056c88b0179) (w 0x35a02ccc2700b2 0x2e4293807d0982 0x2f433c40bf826a 0x102420b888b017e)) (q (w 0x122c0248813008e 0x26454d40bf808e 0x23a40ad84a30396 0x12429380bf01aa) (w 0x128c04d80f28133 0x19e40e688e902b6 0x2fc02485270132 0x26e44582228133))) (q (q (w 0x13a05fc0e90c81 0x4d444580b909b6 0xd1c1f58768809f 0x12c1258ba700fe) (w 0x1240d18047009e 0x2fa025c09900b2 0x1c02481c30a4e 0x13e04c80590096)) (q (w 0x13c3198b9b0f15 0x26402580070092 0x273a025c0470596 0xc8c40983b50642) (w 0x12e023804b009f 0x166213822f1191 0xc1204cc22f0b81 0xae422183810856)))) (q (q (q (w 0x2643f540b9882e 0x43408180590172 0x26440788109026a 0x105c40880470096) (w 0x11c0258109026a 0x26620b848480b3 0x12c05cc109026a 0x7c025c059008e)) (q (w 0x106025804080b3 0x16602583c300b1 0x7ea05fc0990041 0x12c1ef81df11d2) (w 0x2f400540d580b2 0x2f602384171116 0x1cc206bc00500b1 0xd400984bd033a))) (q (q (w 0x35c3d3815b0fa6 0x11c02c804b1116 0x11c06a80bd090a 0x4c04c805c8027) (w 0x4e023805901aa 0xc9c03a40418082 0x92c136405d8096 0x21c02e8ba710ee)) (q (w 0xf7c4f880070082 0x4e02580590026 0x1f402cc3a3073d 0x12c5f3804101c2) (w 0x1762c381408083 0x11c02080130171 0x1062c382068027 0x2042023cc2d00f9)))))) (q (q (q (q (q (w 0x146c0234099882e 0x1f3c0a387c68173 0xf5417183850e56 0x274003809312ea) (w 0x95425884b3026e 0x2d4122850110de 0x12041ed85150b0a 0x194c08386570dca)) (q (w 0x13fc28d864f0c0e 0x1144968134816b 0x134c137812b006a 0x12fc0a885bd11f2) (w 0xffc12b80191392 0x15ec36786c50172 0x2e405a807505fe 0x7f44b740358026))) (q (q (w 0x7840f28130816b 0xbfc15688f9041e 0x2742c140b98d3a 0x193c1e583ab0762) (w 0x2f658f86530902 0x1a206ac1ab0ca5 0x105c049888b10de 0xe5c0cd882d067a)) (q (w 0xd408f807d17ce 0x192428e80bc8127 0x35205ec1df153a 0x1c54e80bd00fe) (w 0x196c03e81df0126 0x10f408f80350026 0x1a42978be28127 0x4c049850100fa)))) (q (q (q (w 0x4c0834093887a 0x7dc0a240bd8126 0x35e1d180de81ab 0x8ac00584bf0171) (w 0x54461680d70a7a 0x2f404980350026 0x2dc03186f28173 0xf5a070c0671012)) (q (w 0xe74104841313d2 0x35c19180e11026 0x2e4362857b185a 0x24c29e80bd0512) (w 0xd6201ac0350026 0x1aba049c3971072 0x17745eb80450d8e 0x43c08180f1065a))) (q (q (w 0x8a05cc6c50212 0x2a011c2510a0a 0x1cf403e80b9097e 0x2fa05ec0350026) (w 0x1f407880bd0a62 0x2ca446440bf806a 0x2e425f86cf0af6 0x3c405e80bf0d8a)) (q (w 0x1922009c0350026 0x15e44b440358366 0x2f6001863e8173 0x2fe35e84c10cf9) (w 0x1a1c18e83410ac9 0x386362811081af 0x17ea071c8930da5 0x6d40ae40e581ca))))) (q (q (q (q (w 0x3c60c780b081d3 0x2c201ec1b50079 0x73c05840f38396 0x4160e880b081f3) (w 0x1b3a083c15b0161 0xdc058410b836a 0x4ae0ab80b0806f 0x1e9a098c1eb0161)) (q (w 0x1ffc0584157836a 0x57640080b082b7 0x11620b7c1b51185 0x28ec058418f836a) (w 0x68e56280b0833b 0x2c20d5ca350161 0x1dbc05841ad8e06 0x6ce5a880b08363))) (q (q (w 0x2c20e1c7250161 0x6d443341c79652 0x7360da8bfa8397 0x22e20e7c3a10161) (w 0xdcc05841d1836a 0x7965b880b083c7 0x2c20f3c9fd0161 0x209405841e9940e)) (q (w 0x7ce39a80b083d7 0x2c20fbc2370161 0x6d414d416182c2 0x7f651380b083f7) (w 0x2c2028c0510161 0x16e405842018b56 0x83e24880b0840f 0x2c210ac22d0161)))) (q (q (q (w 0x5cc05842198666 0x6160c280b082e7 0x2c2110c28b0161 0x4b4058407980f2) (w 0x89e13b80b0825b 0x3ba0c8c1910161 0x3fc05840ef836a 0x8a60da849a81ff)) (q (w 0x2c2116c4cb0161 0x62c058422f8cf6 0x22604480b08317 0x2c2042c1b50109) (w 0x6d41dd416582ca 0x39e07380b0836b 0x1a058c2130161 0x15a40e64213801a))) (q (q (w 0x7063e181c08467 0x17fa11bc103001d 0x464007423b889a 0x90638482228233) (w 0x31601b80c50845 0x92600983070479 0x1b14126c11d001d 0x92403e809b0216)) (q (w 0x71c0eb88c68137 0x10e40cd41d78e7a 0x231403080070eee 0x2c7c55e88b703ae) (w 0x66e125873d0a62 0x18b40cd8739163d 0x3d204dc2490136 0x26a062c0c5038e))))))) (q (q (q (q (q (q (w 0x66e11c8249046e 0x22dc06280611189 0x66c316873d14a2 0x92404d82130206) (w 0x1cf20cdc295018b 0x2a740bf41c78466 0x2c7c0a68481038e 0x84c085819b0c5a)) (q (w 0x11c04dc0c50136 0x1aba023c09b188a 0x153c00b409b81c6 0x122c2ff85ed0bee) (w 0x17d200bc0470096 0x62204cc0990382 0xd412685cf009e 0x196c00b804700fa))) (q (q (w 0x4740cb40358a62 0x14e1258052818b 0x2fc02984c10481 0x1baa029c04f018a) (w 0x1a6c05f811911be 0x14c17f87db0496 0x5c01a81f50392 0x84a00bc22b008e)) (q (w 0xaa201ac75b0132 0x1d6c01a804f0382 0x11c02585ed0146 0x12201ac0170426) (w 0x5c0818035001e 0x762025c1c90093 0x2fc468812511de 0x2af408981d880a7)))) (q (q (q (w 0x266081800f026a 0x6f409287c90269 0x12402580530132 0x84c0818035001e) (w 0x1ce432b4017802e 0xcba01ac0170cb6 0x92c293802b0ab2 0x1af2015c035002e)) (q (w 0x149c00b802b089a 0x2a400b402b806a 0x1a5c22281cc806b 0x76c2708aa109d6) (w 0xd40fa81c90986 0xac10980170a62 0x196c04f86bc8057 0xa00bc0170056))) (q (q (w 0x5a40a2402b8596 0x11c00b802a806b 0x11e06781b0802f 0x1e12024c0130f85) (w 0x55c03e404b8026 0x19545f3811480a7 0x14a04cc657002e 0x5c00f409f97ce)) (q (w 0x5c04c80590147 0x4241851880b3 0xea4099897b013a 0x78400489d3026e) (w 0xa2401187cd08ce 0x17dc0728c7d132e 0x180c2ff85fd0bce 0x264115801309e2))))) (q (q (q (q (w 0x5c5f380590426 0xf0a000c0170096 0x40c00b80a3001e 0x5c04f800100b2) (w 0x2601b82168003 0x6a007c0010e9d 0x2540234017812a 0x8e588857e8037)) (q (w 0x11e00080131455 0x11c0ef80130479 0x266002804680b3 0x27610f83750181) (w 0x274003879b0f95 0x77c04c815100d6 0x6c405b80370036 0x6e02c8047012a))) (q (q (w 0x1ac420816901a9 0x2b4c00d81b30b86 0x16401b80950362 0xdc5a1401b808e) (w 0x17b4058815280b3 0x6c02380130122 0x1ac01b801680d7 0x3e200bc0470036)) (q (w 0xe40e98881046a 0x41c00985ed0512 0x5c004801b008e 0x5e00d8047020e) (w 0x17d405080491561 0x1640098091009e 0x740ef82130206 0x12600d8001002e)))) (q (q (q (w 0x77c025801311c1 0x1240008017003a 0x7408380490012 0x26000801b002e) (w 0x2402381df0529 0x42cd844c802f 0x11e02980088037 0x1261ce853f07a1)) (q (w 0x4004801b0c81 0x6c0da80bc8037 0x5c00480010916 0x6c292863e8037) (w 0x6e00480010c5e 0x77c004844d0031 0x6d4001404b8036 0x2600b80090096))) (q (q (w 0x6c00481df008d 0x164200bc0e10013 0x196c32486530e8e 0x1b24396401b8012) (w 0x3a023c60304ce 0x5e12480170092 0x5c00486c5023d 0x12e0918c16802f)) (q (w 0x13e08e803d1181 0x17ac2ff80730bd9 0x14e00b80130002 0x3c00b828f0159) (w 0x3e029803300a6 0x1d6c009843d0bd9 0x70a00bc0130012 0x7400b8053812a)))))) (q (q (q (q (q (w 0x40c0e58001001e 0x3c000801d002e 0x14c4197801a80b3 0x6e02c80090d8a) (w 0x5c00d8049023d 0x243628001003a 0x444001401b801e 0x6c02981db0096)) (q (w 0x4007801d002e 0x2cc02940498012 0x12c02487150012 0x5c000800f003a) (w 0x40c08387e28093 0x40c01e849e8097 0x5c00d804b0012 0x1240078001003a))) (q (q (w 0x240ed811080a7 0x7400b801b0096 0xa02cc00f0002 0x16407a801f009e) (w 0x12402581db00a6 0x7400480170036 0x4c0aa8001001e 0x261b886368003)) (q (w 0x3e00083ff041d 0x4e000832308f5 0x5e000887700a9 0xc8c03b83ff0025) (w 0x804000401b8002 0x400780d3003f 0x12e0a586b28093 0x1ae41c187c51095)))) (q (q (q (w 0x12c35e404f8c7e 0x4172827e8097 0x1660ff800080a7 0x2035c18d0001) (w 0x82c000407381e2 0x246069800080ef 0x204cc0cb0001 0x9d4000409d81a2)) (q (w 0x28e1388000813f 0x2054c0c30001 0x31c00040ad819a 0x2ce13c80008163) (w 0x205ec27d0001 0x9fc00040bf84f6 0xc601880008183 0x2061c2050001))) (q (q (w 0x9cc00040c7852e 0x33644b80008197 0x2067c8ab0001 0x5bc00040d1882a) (w 0x3560c7800081a7 0x2070ca2f0001 0x155c00040e38716 0x3c6257800081cb)) (q (w 0x207cc1ab0001 0x10c0004111835a 0x44e3b880008087 0x208ac7c10001) (w 0x13b40004119896a 0x47e2798000823b 0x2092cb550001 0x73c00041338ac2))))) (q (q (q (q (w 0x52e3828000826f 0x20a8c1d10001 0x794000415396ee 0x5a60f3800082ab) (w 0x20b7c1e90001 0xcc4000417f83d6 0x6361f880008313 0x20c7c1f70001)) (q (w 0x7ec00041978afa 0x6ae36a80008337 0x202ac0550001 0xc3c00041938326) (w 0x1460288000835b 0x20d9c46b0001 0x83c00041838306 0x6f610a8000836b))) (q (q (w 0x20b9c1730001 0x61400041c1874e 0x70e50c8000830b 0x20e3c2210001) (w 0x2934000407980f2 0x73611380008393 0x20c8c1910001 0x29400041cf843a)) (q (w 0x3fe07f8000814b 0x20e8c22d0001 0x4bc000407180e2 0x75e3fa8000825f) (w 0x20ecc22f0001 0x2bc000405b80b6 0x5960b28000815f 0x512000c19f0001)))) (q (q (q (w 0xc5a021c04302ba 0x824153415d88a2 0xa4c01c419f8b0e 0x7860cf807c83bf) (w 0x79622e82230c81 0x5d20f3c1b502e9 0x92c02a41e98d02 0x2ca02ac07d01be)) (q (w 0xffc0f340df80ee 0x18c1d241e78b02 0x7d61ff80f883d7 0x7660fa803703b1) (w 0x1f20fac0ad003d 0x16c01141f7834e 0x5d2011c1cd006e 0x7461ff81d10036))) (q (q (w 0x1060e880730081 0xffc020817f00a5 0x60405f404183a2 0x13c02581e50502) (w 0xe44201404b8b0e 0x6c0ae404f8826 0x104400f845082bb 0x10a0bfc04f072e)) (q (w 0xbec0cc40438386 0x1c1c2807d17d2 0x7c0ae8bbf02fe 0x3c44c283cf0082) (w 0x10400f8451009e 0x5fe5df80c88083 0x17320c0c04103cd 0x7a0ccc04d03be)))))))) (q (q (q (q (q (q (q (w 0x10602081e90302 0x7460f381818122 0x5ae0b8816b01e5 0x6a405881ef053d) (w 0x51c08880f3046a 0x2fc45cb848108da 0x6c02080550a7a 0x6d4222807300f2)) (q (w 0x5d200dc07301ca 0x6c020809f054e 0x37c05180c880ab 0x15ec02a81d10082) (w 0x4c40a2401b8036 0x7ac020405581ce 0xa7a051c01b03a2 0x5540b080b10276))) (q (q (w 0x2e6a06fc0730316 0x15448e8bef0952 0xa0405981f10406 0x1cc03e8bf10072) (w 0x74c00b80070d8a 0x37c0e98199110a 0x74402081810146 0x60410640178036)) (q (w 0x5e00d8017177e 0xffc048815f02d1 0x3c00f401b80e6 0x10605880208073) (w 0x5e01c800f002e 0x74400b84510381 0xdc2a181b0802f 0xe140254055813a)))) (q (q (q (w 0x1540298adb02f6 0x6e00b809d0036 0x6c2c081d902e9 0x6840d2401b802e) (w 0x48403e8c4b05f6 0x7c5df874f15ce 0x734003809d02ba 0x8a00fc01b002e)) (q (w 0x8e00f8017015a 0x6e00d81f5002d 0x6c5df801f0419 0x5bc0bf401b8046) (w 0x5c0f980fb00ca 0x5c056801b0206 0xd3c0078192802f 0x2cac34d400f802e))) (q (q (w 0x8e45f8851f05ce 0xffc0f58193000e 0x63c02480f9088a 0x3e01c800f002e) (w 0x3c2bd81e1002d 0x5e0b780c8801f 0xe7c125813d017d 0x5e0b78017143a)) (q (w 0x6e07f81090049 0x43c09682350b39 0x5143c284bd0256 0xa9c00d812500fa) (w 0xf7c005834f0062 0x1c00b800f02de 0x5bc1ef800f13e2 0x16fc11a80448037))))) (q (q (q (q (w 0x143425e810d01ba 0x5c081802100fa 0xa9c007801b0016 0xf0c064401782de) (w 0x5e060816f002e 0x2e200dc07301ed 0x183c35080691276 0xe7c25e824b09fe)) (q (w 0x58c005801b143a 0x3c2338059028a 0x161c00b803103e2 0x2ac08b401b80e6) (w 0x5dc0bc8235003f 0x51409581fd025a 0x3c02f805900ca 0x40c03983df0062))) (q (q (w 0x1cc2c3801b0282 0x6e00b8077002e 0x6bc2fa87c312ad 0x4d407981471216) (w 0x8e0a2818d0352 0x4e40de82230099 0x202445980070046 0xa040b981f1062a)) (q (w 0x1940e1806d02d2 0x1f40d789aa8047 0x2e0c2c088b5000e 0x3cc0a3847307b2) (w 0x5cc0f881450352 0x70c03681690502 0x6c01181b500ca 0x672012c00f002e)))) (q (q (q (w 0x8c01d80250262 0x6c00b800f00b6 0x1f41118a1c8047 0x1e405e80258502) (w 0x50401185870036 0x522011c0230b0e 0x10c0a28235018e 0x6c01180bd0386)) (q (w 0x14405782c68073 0x6d40e1803b16ca 0x6c01c805d00b6 0x19400f40398046) (w 0x68c0b5813100be 0x8c0818039033a 0x38c00d8017001e 0x88c0e340178036))) (q (q (w 0x1f43ca85448037 0x2c4048801f826a 0xf7c00789f1000e 0x2dc039809f054e) (w 0x27c1538141002e 0x5a011c073002e 0xfc2a240398122 0x4d403982a700fa)) (q (w 0x32c05b81330122 0x8e0118017013e 0xa0409a82231215 0x1e404880b102aa) (w 0x66201dc023002e 0x3cc0e381d30446 0x18c40e403f820a 0xec07c803f1452)))))) (q (q (q (q (q (w 0xe414080170046 0x1f426084b6807f 0x1604140803f005a 0x5c01d80b10072) (w 0x2c400f403b82aa 0x2dc00789f1000e 0xec2c383df002e 0xec2c381410072)) (q (w 0x5241638050803f 0x7e00f80170162 0x1a0403c802501c9 0x7c03880170122) (w 0x832011c00f0046 0x3c03880170122 0x10400f802302ca 0x61200bc01f002e))) (q (q (w 0x2841ef80730186 0x8e0078017003f 0x6cc17982d90461 0x3440cb8115028a) (w 0xc40c9834f023e 0x81c08382090a1e 0x2840118209030a 0x2f200bc00f002e)) (q (w 0x59403e4023818e 0xa0400d80e0804b 0xc40c8874f01e2 0x9200dc017001e) (w 0x69c00d810303e6 0x5c018819100e6 0x64403b814b001e 0x6e00b800f0062)))) (q (q (q (w 0x9601b815b0179 0x3943a782810445 0x17400b801b02e6 0x6c0e681cf004a) (w 0x3d2012c00f002e 0x9408181e3019a 0x6c0e681cf0046 0x6c0718017001e)) (q (w 0x8e075802c8037 0x8c08184fb01f5 0x4dc14082250432 0x6c09d813f0322) (w 0x5c0568017001e 0x224007801f0037 0x3e00780170036 0x2f2433e4017852a))) (q (q (w 0x146c00b401b975a 0x1e5c0dc8056803f 0x3c0ed80748047 0xb65c6807c804b) (w 0x1f400ac4c30029 0xc6012851b001e 0x1f426487c50045 0x130c0164037810e)) (q (w 0x3a01cc00f0bfe 0xe400f403b8476 0x18fa018c031003f 0x14012403981da) (w 0x130c00c40058062 0xb1c00780050033 0x54c19180d2800b 0x3c002821b082e))))) (q (q (q (q (w 0x3c00c808f004a 0x6fc0e44005803e 0x3c01e8a868033 0xc8c0eb401f800a) (w 0x7c0918112804b 0x48c07d401f800a 0x2a4c0338031807a 0x229c0ee8018807f)) (q (w 0x4ec0748ab90066 0x19401380cf0296 0xfc09180fb01fa 0x66002800f003e) (w 0x1c6c00c803d10ad 0x66002800f007e 0x6404a80310201 0x23a00cc005001e))) (q (q (w 0x64007801f83b6 0x3c062801e8033 0x1200cc019000a 0x6600c808f0c96) (w 0x3c00c84c30065 0x55c07b8019800a 0x14056800f0032 0x6612287fa800b)) (q (w 0x190200fcb25001d 0x1e5c0ee86bd024e 0x4a4002800f0566 0x9e0028b0d001e) (w 0x2942078311030d 0x8408b8099082e 0x1400183dd0206 0x100444d80270063)))) (q (q (q (w 0x216a013c00503da 0x25c2e6403386e2 0xf8c158403d809a 0x18da01fcb25007a) (w 0x5f404180d9036e 0xfe002800f007e 0x18cc508817d00ad 0xfe013800f007e)) (q (w 0x1fc20080930375 0x17ac2fd814d00ae 0x3c4538005007e 0x2f5a01fc89b004e) (w 0x74200889b038a 0x3c013803f001a 0x15cc08c8904801b 0x9e002820907ba))) (q (q (w 0xa7c014817b025d 0x409d8139028e 0x64c26780d5023e 0x342000c00f000a) (w 0x5ec01481470356 0x9140348281023a 0x64c267802f0002 0x9c000c00f000a)) (q (w 0xfe592800a8053 0x4133801f0bfd 0x1702000c00d004e 0x133c017810d1522) (w 0x4bc0bd800f0326 0x11c2ff401f800a 0x84c0108bd7003e 0x1400680270002))))))) (q (q (q (q (q (q (w 0x6940f8840a8003 0x361598833054e 0x2f4400682110a95 0x1f2006c001001e) (w 0x340a7401f9066 0x36007800117a2 0x4006819f0281 0x36002802a8003)) (q (w 0xae5cb8a8511ed 0x3a020c9850305 0x10201fc89b007e 0x1404e8189009e) (w 0x18434d40418206 0x84c5f8851f0ce2 0x10e00788a700fa 0x17142e082e90b79))) (q (q (w 0x3c10980430b66 0x1401f80410006 0xfe000874f0002 0x832020c00f0336) (w 0x104007803f17a2 0x8fc0548018807f 0x14104800f035a 0x404a8001007e)) (q (w 0x2b40a84019807e 0x1060028209001e 0x10400780270395 0x401f80190206) (w 0x6622685c08003 0x3c2a58a85172d 0xfc47b8018807f 0x140094019801e)))) (q (q (q (w 0xd2a020c001007f 0x10e004800f0f7e 0x17aa023cb970529 0x77402185a711e6) (w 0x10e007810b008e 0x18f431b84cd06e1 0x3c11481f6808f 0x14000834f0326)) (q (w 0x12e0938c4a8093 0x146002800f0a96 0xfc02888330a95 0x226c00780490802) (w 0x14000834f0326 0x226c00c803c8093 0x14000834f0326 0x20401140198092))) (q (q (w 0x6429e80148047 0x41a78193001e 0x2c340a74015800a 0x14007801501de) (w 0x660128000802b 0x64c00787b900ad 0x2403e8005069e 0x64c00a889b0032)) (q (w 0x260028001069e 0xd3c0c9817d01b1 0xd3c0c980090066 0x832004c0050002) (w 0x540048451014e 0x1040214009800a 0x41a78193002a 0xedc2a54019800a))))) (q (q (q (q (w 0x1c00c801f001e 0xd3c0c9889b0012 0x16f2004c0050002 0x24266863d0046) (w 0x64c00a889b001e 0x260028001069e 0xec5f480251119 0x17ec0a680570802)) (q (w 0x226c00a80090bd6 0x41a78193001e 0x3b42df4009800a 0x4340078031034a) (w 0x50c5eb40158012 0x74109800f002a 0xd3c0c980091136 0x2f5a00ac0050002))) (q (q (w 0x3bc2d3802d00f6 0x84c00e88d7002a 0xd3c0c9800f0012 0x69a004c0050002) (w 0x340ab807d001a 0xac007400d801e 0x141a781930e9e 0x1f40008009007e)) (q (w 0x26006800f0216 0x240ca4015834e 0x26007800d002a 0x311c47b87b90175) (w 0x74109800f007e 0x24002834f0326 0x60d3800d0002 0x6000800d002d)))) (q (q (q (w 0x752004c10b0135 0x29ac3ce844b048e 0x18441f186a50012 0x42c00285ff1112) (w 0x106c0524009801e 0x5639c8c46801b 0x240ee87390035 0x141654009801e)) (q (w 0x141f58476802f 0xad432040198002 0x3c004804d0b9a 0x5c00c80070026) (w 0x2a004c48b000a 0xc0078295002a 0xc02380050012 0x26002800f0012))) (q (q (w 0x53401f80190d95 0x17ac0028b0d0bf6 0x3bc0dd800f0012 0x26002800f0012) (w 0x17cc068885905ed 0xd3c00080190116 0x142ff86030326 0xa40dd80270bf6)) (q (w 0x3c0048193099e 0x22c0004009800a 0x8fc05a80348017 0x4bc035800b01a2) (w 0x2e00080050412 0x109c3a483550659 0xc0c1b48305088e 0xc8c0fc816d061a)))))) (q (q (q (q (w 0x340a9804f0572 0x40c00784170132 0x2401080010426 0x2fc4130400d800a) (w 0x34001800f010a 0x14010800b003a 0x59c22d40138012 0x560a68213005e)) (q (w 0x19e400bc4810851 0x4c0a680150cfa 0x74006800f010a 0x2400280210016) (w 0xc5f8807c8027 0xe0078005010a 0x4415e80db0089 0x4c001814d14d6))) (q (q (w 0x84c00e800f001a 0x2401081030016 0x5a001c001000a 0x17ec2ff8603029a) (w 0x7400180ef161a 0x3c00480210016 0xe6c4594003800a 0xdc0034009811a)) (q (w 0x361258c4a8017 0x69c00780030c35 0x35c12e40118006 0x40028011138e) (w 0xc00781a70016 0x18fc41980ec8023 0x46001800f0022 0xc00886810281)))) (q (q (q (w 0x2c00280010012 0xc0088681001e 0x3c00886810072 0x340ac40098006) (w 0x2e842a58087054e 0x46c31e400b801e 0x29c003800b0c7e 0x240018451000a)) (q (w 0x2400181e8800f 0x2fa401d4007800e 0x152a003c0070006 0x64c2678003033e) (w 0x14006804a8013 0x1c0ab801d00fa 0x84c0438003001e 0x1ba005c007003a))) (q (w 0xa9c12181f1029a 0x740438003001e 0x1f400580070426 0x53c007800302ae) (w 0x24001800f02ae 0x4066800f000a 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h32 h59 h62 h67 h69 h73 h95 h96 h112 h126 h128 h143
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u112 Z3296 112) 127) 128)
  have u120 := (R u128 (R u127 (R u112 Z3298 112) 127) 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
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
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2567623 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1268,(R (R Z2323 u111 111) u125 125),Z3978⟩,⟨Z518,Z1500,Z2652,Z4116⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1811 34),Z2969,(R (R Z776 u95 95) u111 111)⟩,⟨Z1039,(R u112 Z2055 112),Z3854,Z1039⟩⟩,⟨⟨Z289,(R u82 Z1329 82),(R Z2380 u126 126),Z4026⟩,⟨Z599,(R u63 (R u32 Z1557 32) 63),Z2736,Z4143⟩,⟨(R u112 Z810 112),Z1886,(R u63 (R u62 Z3128 62) 63),(R u112 Z810 112)⟩,⟨(R u82 Z1103 82),(R u34 Z2119 34),Z3915,(R u82 Z1103 82)⟩⟩,⟨⟨Z353,(R (R Z1392 u95 95) u123 123),(R u128 (R u112 Z2481 112) 128),(R Z4046 u120 120)⟩,⟨(R u73 Z645 73),(R (R (R u32 Z1629 32) u64 64) u160 160),(R u63 Z2814 63),(R u73 Z645 73)⟩,⟨(R u82 Z912 82),(R u98 Z1942 98),(R u63 Z3240 63),(R u82 Z912 82)⟩,⟨(R Z1154 u151 151),Z2170,(R Z3936 u120 120),(R Z1154 u151 151)⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R (R Z1445 u96 96) u124 124),(R u98 (R u82 Z2583 82) 98),Z4083⟩,⟨Z715,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2883 u64 64) u184 184),Z715⟩,⟨(R (R Z967 u67 67) u81 81),(R (R Z2005 u111 111) u119 119),Z3525,(R (R Z967 u67 67) u81 81)⟩,⟨(R u32 Z1197 32),Z2233,(R Z3957 u120 120),(R u32 Z1197 32)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u73 Z1277 73),Z2329,Z3989⟩,⟨(R u73 Z539 73),(R u62 (R u32 Z1504 32) 62),(R (R Z2699 u120 120) u124 124),(R Z4120 u120 120)⟩,⟨(R u32 Z780 32),(R u98 Z1829 98),(R (R Z3013 u124 124) u126 126),(R u32 Z780 32)⟩,⟨Z1051,Z2076,Z3896,Z1051⟩⟩,⟨⟨Z308,Z1337,(R u63 Z2399 63),(R Z4030 u120 120)⟩,⟨Z611,(R u63 Z1566 63),(R (R Z2750 u119 119) u125 125),Z4148⟩,⟨(R u112 Z818 112),(R (R Z1903 u69 69) u97 97),(R u63 Z3138 63),(R u112 Z818 112)⟩,⟨(R u82 Z1113 82),(R u34 Z2134 34),Z3920,(R u82 Z1113 82)⟩⟩,⟨⟨Z385,(R u32 Z1400 32),Z2511,Z4053⟩,⟨(R u73 Z651 73),(R u34 (R u1 Z1663 1) 34),(R u63 Z2821 63),(R u73 Z651 73)⟩,⟨Z922,(R u98 Z1949 98),(R (R (R u63 (R Z3247 u59 59) 63) u64 64) u191 191),Z922⟩,⟨Z1167,(R (R Z2193 u59 59) u171 171),Z3941,Z1167⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R Z1470 u157 157),Z2606,(R Z4095 u120 120)⟩,⟨Z720,Z1768,(R (R Z2933 u59 59) u185 185),Z720⟩,⟨(R u82 Z998 82),Z2011,Z3639,(R u82 Z998 82)⟩,⟨Z1211,(R u112 Z2254 112),Z3963,Z1211⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u18 Z1299 18),(R u62 Z2349 62),(R Z4009 u120 120)⟩,⟨Z545,(R u62 (R u32 Z1515 32) 62),Z2706,Z4126⟩,⟨Z788,(R u98 Z1839 98),Z3091,Z788⟩,⟨(R (R Z1070 u69 69) u81 81),Z2096,Z3902,(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨Z334,(R (R Z1366 u59 59) u155 155),(R u128 (R u112 Z2473 112) 128),Z4036⟩,⟨Z615,(R u63 Z1572 63),(R u62 Z2767 62),Z4155⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1910 34),(R u62 Z3186 62),(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1120 82),(R u98 Z2152 98),Z3926,(R u82 Z1120 82)⟩⟩,⟨⟨Z400,(R u32 Z1407 32),(R (R Z2537 u81 81) u97 97),Z4058⟩,⟨Z660,(R u34 Z1714 34),Z2829,Z660⟩,⟨Z938,(R Z1979 u167 167),Z3489,Z938⟩,⟨(R (R Z1181 u95 95) u119 119),Z2205,Z3947,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u73 Z486 73),Z1479,(R (R Z2620 u59 59) u179 179),Z4104⟩,⟨Z724,Z1789,Z2946,Z724⟩,⟨(R u82 Z1008 82),Z2027,Z3732,(R u82 Z1008 82)⟩,⟨Z1235,(R u112 Z2267 112),Z3969,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R u82 Z1319 82),Z2362,Z4020⟩,⟨(R u73 Z554 73),(R (R Z1548 u96 96) u126 126),(R Z2722 u181 181),Z4130⟩,⟨Z804,Z1852,(R (R (R Z3096 u59 59) u64 64) u188 188),Z804⟩,⟨(R u18 Z1077 18),(R u73 Z2103 73),Z3911,(R u18 Z1077 18)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z1375,(R u128 (R u112 Z2477 112) 128),Z4042⟩,⟨Z621,(R u32 Z1618 32),(R (R Z2801 u120 120) u126 126),(R Z4160 u124 124)⟩,⟨(R u82 Z906 82),(R u98 Z1932 98),(R (R (R u62 Z3200 62) u64 64) u190 190),(R u82 Z906 82)⟩,⟨Z1136,(R u98 Z2160 98),Z3932,Z1136⟩⟩,⟨⟨Z405,Z1423,(R u34 (R u18 Z2557 18) 34),Z4062⟩,⟨Z703,(R u98 Z1736 98),Z2872,Z703⟩,⟨Z952,Z1985,Z3498,Z952⟩,⟨Z1189,(R (R Z2222 u111 111) u123 123),Z3953,Z1189⟩⟩,⟨⟨Z497,(R (R Z1495 u95 95) u125 125),(R Z2643 u119 119),(R Z4110 u120 120)⟩,⟨Z755,(R (R Z1798 u67 67) u97 97),(R Z2962 u123 123),Z755⟩,⟨(R u82 Z1012 82),(R u112 Z2042 112),Z3774,(R u82 Z1012 82)⟩,⟨Z1262,(R Z2300 u173 173),Z3974,Z1262⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u73 Z1271 73),(R (R Z2325 u111 111) u125 125),(R Z3979 u124 124)⟩,⟨Z519,(R u32 Z1501 32),Z2664,Z4117⟩,⟨Z777,(R u98 Z1826 98),(R u62 Z2977 62),Z777⟩,⟨Z1044,(R Z2060 u120 120),Z3866,Z1044⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u82 Z1331 82),(R u63 Z2394 63),Z4027⟩,⟨Z600,(R u63 (R u32 Z1560 32) 63),Z2745,Z4144⟩,⟨(R u112 Z812 112),Z1892,(R u63 Z3135 63),(R u112 Z812 112)⟩,⟨(R u82 Z1107 82),(R u34 Z2122 34),(R Z3916 u124 124),(R u82 Z1107 82)⟩⟩,⟨⟨Z380,(R (R Z1393 u95 95) u123 123),(R u112 (R Z2483 u111 111) 112),Z4047⟩,⟨Z647,(R (R (R u32 Z1630 32) u64 64) u160 160),(R u63 Z2815 63),Z647⟩,⟨(R u82 Z914 82),(R u98 Z1943 98),(R u63 Z3244 63),(R u82 Z914 82)⟩,⟨(R Z1155 u151 151),Z2175,Z3937,(R Z1155 u151 151)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R (R Z1446 u96 96) u124 124),(R u98 (R u82 Z2586 82) 98),Z4087⟩,⟨Z717,Z1746,(R (R Z2884 u64 64) u184 184),Z717⟩,⟨Z970,(R (R Z2008 u111 111) u119 119),Z3553,Z970⟩,⟨(R u32 Z1199 32),(R Z2245 u48 48),Z3958,(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨Z184,(R u73 Z1280 73),(R u62 Z2335 62),Z3995⟩,⟨(R u73 Z541 73),(R u62 Z1507 62),Z2700,Z4121⟩,⟨Z782,(R u98 Z1836 98),(R (R Z3017 u124 124) u126 126),Z782⟩,⟨Z1053,Z2091,Z3897,Z1053⟩⟩,⟨⟨Z309,Z1341,(R u63 Z2401 63),Z4031⟩,⟨Z612,(R u63 Z1568 63),(R (R Z2752 u119 119) u125 125),(R Z4150 u124 124)⟩,⟨(R u112 Z821 112),(R (R Z1904 u69 69) u97 97),(R u63 Z3139 63),(R u112 Z821 112)⟩,⟨(R u82 Z1114 82),(R u98 Z2145 98),Z3922,(R u82 Z1114 82)⟩⟩,⟨⟨Z386,(R u32 Z1401 32),Z2512,Z4054⟩,⟨Z654,(R u34 (R u1 Z1666 1) 34),(R u63 Z2823 63),Z654⟩,⟨Z934,(R u98 Z1950 98),Z3317,Z934⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2195 u59 59) u171 171),Z3943,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R Z1471 u157 157),(R (R Z2615 u59 59) u179 179),Z4097⟩,⟨Z721,Z1777,(R (R Z2934 u59 59) u185 185),Z721⟩,⟨(R u82 Z999 82),Z2014,Z3641,(R u82 Z999 82)⟩,⟨Z1214,(R u112 Z2256 112),Z3964,Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R u18 Z1303 18),(R u112 Z2356 112),Z4011⟩,⟨Z548,(R u62 (R u32 Z1516 32) 62),Z2712,Z4127⟩,⟨(R u32 Z789 32),(R u98 Z1840 98),(R (R (R Z3092 u59 59) u64 64) u188 188),(R u32 Z789 32)⟩,⟨(R (R Z1072 u69 69) u81 81),(R u73 Z2097 73),Z3906,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨Z335,(R (R Z1367 u59 59) u155 155),(R u112 Z2474 112),Z4038⟩,⟨Z616,(R u63 Z1573 63),(R u62 Z2768 62),(R Z4156 u124 124)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1916 34),(R u62 Z3195 62),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1121 82),(R u98 Z2154 98),Z3928,(R u82 Z1121 82)⟩⟩,⟨⟨Z401,(R u32 Z1411 32),(R (R Z2538 u81 81) u97 97),Z4059⟩,⟨(R u73 Z663 73),(R u34 Z1715 34),Z2863,(R u73 Z663 73)⟩,⟨Z940,(R Z1982 u167 167),Z3491,Z940⟩,⟨Z1182,(R (R Z2217 u111 111) u123 123),Z3949,Z1182⟩⟩,⟨⟨(R u73 Z488 73),Z1481,Z2636,Z4107⟩,⟨Z735,(R (R Z1794 u67 67) u97 97),(R (R Z2959 u123 123) u125 125),Z735⟩,⟨(R u82 Z1009 82),(R Z2033 u48 48),Z3756,(R u82 Z1009 82)⟩,⟨Z1242,Z2278,Z3970,Z1242⟩⟩⟩,⟨⟨⟨Z262,(R u82 Z1323 82),Z2364,Z4022⟩,⟨Z557,(R (R Z1549 u96 96) u126 126),(R Z2724 u181 181),(R Z4131 u124 124)⟩,⟨Z805,Z1866,(R u63 (R u62 Z3125 62) 63),Z805⟩,⟨(R u18 Z1082 18),(R u73 Z2106 73),Z3912,(R u18 Z1082 18)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R Z1388 u95 95),(R u128 (R u112 Z2478 112) 128),Z4043⟩,⟨Z622,(R u32 Z1620 32),(R (R Z2805 u120 120) u126 126),(R Z4162 u120 120)⟩,⟨(R u82 Z907 82),(R u98 Z1936 98),(R (R (R u62 Z3201 62) u64 64) u190 190),(R u82 Z907 82)⟩,⟨Z1142,(R u98 Z2161 98),Z3933,Z1142⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),Z1428,(R u34 (R u18 Z2560 18) 34),(R Z4063 u124 124)⟩,⟨Z706,(R u98 Z1737 98),Z2875,Z706⟩,⟨Z961,Z1988,Z3500,Z961⟩,⟨(R u32 Z1190 32),Z2223,Z3954,(R u32 Z1190 32)⟩⟩,⟨⟨Z498,(R (R Z1496 u95 95) u125 125),(R (R Z2645 u119 119) u123 123),Z4111⟩,⟨(R (R Z773 u95 95) u111 111),Z1799,(R (R Z2964 u123 123) u125 125),(R (R Z773 u95 95) u111 111)⟩,⟨Z1023,Z2044,Z3813,Z1023⟩,⟨(R u73 Z1264 73),(R Z2302 u173 173),Z3975,(R u73 Z1264 73)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),(R u73 Z1273 73),(R (R Z2326 u111 111) u125 125),Z3981⟩,⟨Z522,(R u32 Z1502 32),Z2665,Z4118⟩,⟨Z778,(R u98 Z1827 98),(R u62 Z2978 62),Z778⟩,⟨Z1046,Z2064,Z3868,Z1046⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u82 Z1332 82),(R u63 Z2396 63),Z4028⟩,⟨Z606,(R u63 (R u32 Z1562 32) 63),(R (R Z2747 u119 119) u125 125),(R Z4145 u120 120)⟩,⟨Z814,(R (R Z1900 u69 69) u97 97),(R u63 Z3136 63),Z814⟩,⟨(R u82 Z1108 82),(R u34 Z2128 34),Z3918,(R u82 Z1108 82)⟩⟩,⟨⟨Z382,Z1394,Z2488,(R Z4048 u124 124)⟩,⟨Z648,(R (R (R u32 Z1631 32) u64 64) u160 160),(R u63 Z2817 63),Z648⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1944 98),(R u63 Z3245 63),(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨Z1156,Z2183,(R Z3938 u124 124),Z1156⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z1447,(R u98 (R u82 Z2587 82) 98),Z4091⟩,⟨Z718,Z1752,Z2912,Z718⟩,⟨(R u18 Z981 18),(R (R Z2009 u111 111) u119 119),Z3613,(R u18 Z981 18)⟩,⟨(R u32 Z1200 32),(R u112 Z2250 112),(R Z3959 u124 124),(R u32 Z1200 32)⟩⟩⟩,⟨⟨⟨Z185,(R Z1283 u81 81),(R u62 Z2339 62),Z3997⟩,⟨(R u73 Z542 73),(R u62 Z1510 62),Z2703,(R Z4122 u124 124)⟩,⟨(R u32 Z783 32),(R u98 Z1837 98),Z3085,(R u32 Z783 32)⟩,⟨Z1058,Z2093,Z3900,Z1058⟩⟩,⟨⟨Z310,(R (R Z1363 u59 59) u155 155),(R u63 Z2402 63),(R Z4032 u124 124)⟩,⟨Z613,(R u63 Z1569 63),Z2753,Z4153⟩,⟨(R u18 (R u1 Z833 1) 18),Z1905,(R u63 Z3140 63),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1115 82),(R u98 Z2148 98),Z3923,(R u82 Z1115 82)⟩⟩,⟨⟨Z392,Z1404,Z2513,Z4055⟩,⟨(R u73 Z656 73),(R u34 (R u1 Z1668 1) 34),(R u63 Z2824 63),(R u73 Z656 73)⟩,⟨Z935,Z1955,Z3328,Z935⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2196 u59 59) u171 171),Z3944,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R Z1473 u157 157),(R (R Z2616 u59 59) u179 179),(R Z4099 u124 124)⟩,⟨Z722,Z1778,(R (R Z2935 u59 59) u185 185),Z722⟩,⟨(R u82 Z1000 82),Z2017,Z3651,(R u82 Z1000 82)⟩,⟨(R (R Z1230 u96 96) u120 120),Z2258,Z3965,(R (R Z1230 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u18 Z1306 18),(R u112 Z2357 112),Z4017⟩,⟨(R u73 Z550 73),Z1532,Z2716,Z4128⟩,⟨(R u32 Z791 32),(R u98 Z1841 98),(R (R (R Z3093 u59 59) u64 64) u188 188),(R u32 Z791 32)⟩,⟨(R (R Z1074 u69 69) u81 81),(R u73 Z2100 73),Z3907,(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨Z336,Z1369,(R u128 (R u112 Z2475 112) 128),Z4039⟩,⟨Z617,(R u32 Z1614 32),Z2776,(R Z4158 u120 120)⟩,⟨(R u18 Z894 18),(R u34 Z1922 34),(R (R (R u62 Z3198 62) u64 64) u190 190),(R u18 Z894 18)⟩,⟨Z1129,(R u98 Z2157 98),Z3929,Z1129⟩⟩,⟨⟨Z403,(R u32 Z1412 32),(R (R Z2539 u81 81) u97 97),Z4060⟩,⟨(R Z668 u69 69),(R u34 (R Z1729 u2 2) 34),Z2866,(R Z668 u69 69)⟩,⟨Z948,(R Z1983 u167 167),Z3495,Z948⟩,⟨(R u32 Z1184 32),(R (R Z2219 u111 111) u123 123),Z3950,(R u32 Z1184 32)⟩⟩,⟨⟨(R u73 Z491 73),Z1490,(R (R Z2641 u119 119) u123 123),Z4108⟩,⟨Z751,(R (R Z1795 u67 67) u97 97),(R (R Z2960 u123 123) u125 125),Z751⟩,⟨(R u82 Z1010 82),(R u112 Z2039 112),Z3765,(R u82 Z1010 82)⟩,⟨Z1248,(R Z2297 u173 173),Z3971,Z1248⟩⟩⟩,⟨⟨⟨Z287,(R u82 Z1325 82),(R u112 Z2368 112),Z4023⟩,⟨Z565,(R (R Z1550 u96 96) u126 126),(R Z2726 u181 181),Z4141⟩,⟨(R u112 Z807 112),Z1880,(R u63 (R u62 Z3126 62) 63),(R u112 Z807 112)⟩,⟨(R u18 Z1087 18),(R u73 Z2109 73),Z3913,(R u18 Z1087 18)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z1389 u95 95) u123 123),(R u112 Z2479 112),Z4044⟩,⟨Z628,(R u32 Z1623 32),(R u63 Z2808 63),(R (R Z4163 u120 120) u124 124)⟩,⟨(R u82 Z909 82),(R u98 Z1937 98),(R u63 Z3238 63),(R u82 Z909 82)⟩,⟨(R Z1151 u151 151),(R u98 Z2163 98),Z3934,(R Z1151 u151 151)⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R (R Z1442 u96 96) u124 124),(R u34 (R u18 Z2561 18) 34),Z4079⟩,⟨Z707,(R u98 Z1739 98),(R (R Z2880 u64 64) u184 184),Z707⟩,⟨(R (R Z964 u67 67) u81 81),Z1991,Z3517,(R (R Z964 u67 67) u81 81)⟩,⟨(R u32 Z1191 32),Z2226,Z3955,(R u32 Z1191 32)⟩⟩,⟨⟨(R Z511 u66 66),(R (R Z1497 u95 95) u125 125),(R (R Z2646 u119 119) u123 123),(R Z4112 u124 124)⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 Z1801 34),Z2965,(R (R Z774 u95 95) u111 111)⟩,⟨Z1027,(R u112 Z2046 112),Z3817,Z1027⟩,⟨Z1265,Z2307,Z3976,Z1265⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z1274,(R (R Z2328 u111 111) u125 125),Z3985⟩,⟨Z531,(R u32 Z1503 32),(R (R Z2695 u120 120) u124 124),Z4119⟩,⟨Z779,(R u98 Z1828 98),Z3001,Z779⟩,⟨Z1048,Z2065,Z3895,Z1048⟩⟩,⟨⟨Z300,(R u82 Z1334 82),(R u63 Z2398 63),Z4029⟩,⟨Z607,(R u63 (R u32 Z1563 32) 63),(R (R Z2748 u119 119) u125 125),(R Z4146 u120 120)⟩,⟨(R u112 Z816 112),(R (R Z1901 u69 69) u97 97),(R u63 Z3137 63),(R u112 Z816 112)⟩,⟨(R u82 Z1109 82),(R u34 Z2131 34),Z3919,(R u82 Z1109 82)⟩⟩,⟨⟨Z383,(R u32 Z1395 32),Z2499,Z4051⟩,⟨(R u73 Z650 73),(R (R (R u32 Z1632 32) u64 64) u160 160),(R u63 Z2820 63),(R u73 Z650 73)⟩,⟨Z917,(R u98 Z1948 98),(R u63 Z3246 63),Z917⟩,⟨Z1158,(R (R Z2191 u59 59) u171 171),Z3940,Z1158⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R Z1469 u157 157),Z2594,Z4093⟩,⟨Z719,Z1763,Z2922,Z719⟩,⟨(R u82 Z997 82),(R (R Z2010 u111 111) u119 119),Z3632,(R u82 Z997 82)⟩,⟨(R u32 Z1202 32),Z2253,Z3961,(R u32 Z1202 32)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u18 Z1290 18),(R u62 Z2348 62),Z4007⟩,⟨Z544,(R u62 (R u32 Z1513 32) 62),Z2704,Z4125⟩,⟨(R u32 Z785 32),(R u98 Z1838 98),Z3086,(R u32 Z785 32)⟩,⟨Z1064,(R u73 Z2094 73),Z3901,Z1064⟩⟩,⟨⟨Z320,(R (R Z1364 u59 59) u155 155),(R u112 Z2472 112),Z4034⟩,⟨Z614,(R u63 Z1571 63),(R u62 Z2755 62),(R Z4154 u120 120)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1906 34),(R u62 Z3184 62),(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1119 82),(R u98 Z2151 98),Z3924,(R u82 Z1119 82)⟩⟩,⟨⟨Z398,(R u32 Z1406 32),Z2525,Z4057⟩,⟨(R u73 Z657 73),(R u34 (R u1 Z1669 1) 34),(R u63 Z2826 63),(R u73 Z657 73)⟩,⟨Z937,Z1958,Z3488,Z937⟩,⟨(R (R Z1180 u95 95) u119 119),Z2198,Z3945,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u73 Z455 73),Z1478,(R (R Z2619 u59 59) u179 179),Z4103⟩,⟨Z723,Z1780,(R (R Z2938 u59 59) u185 185),Z723⟩,⟨(R u82 Z1007 82),Z2021,Z3691,(R u82 Z1007 82)⟩,⟨(R (R Z1234 u96 96) u120 120),(R u112 Z2262 112),Z3967,(R (R Z1234 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R u82 Z1316 82),(R u112 Z2359 112),Z4018⟩,⟨(R u73 Z551 73),Z1534,(R Z2721 u181 181),(R Z4129 u120 120)⟩,⟨(R u32 Z794 32),Z1850,(R (R (R Z3094 u59 59) u64 64) u188 188),(R u32 Z794 32)⟩,⟨Z1076,Z2102,Z3908,Z1076⟩⟩,⟨⟨Z346,Z1370,(R u112 Z2476 112),Z4040⟩,⟨Z618,(R u32 Z1617 32),Z2789,Z4159⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1924 34),(R (R (R u62 Z3199 62) u64 64) u190 190),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1133,(R u98 Z2158 98),Z3930,Z1133⟩⟩,⟨⟨Z404,(R u32 Z1413 32),(R u34 (R u18 Z2551 18) 34),(R Z4061 u120 120)⟩,⟨(R Z695 u142 142),(R u98 Z1735 98),Z2871,(R Z695 u142 142)⟩,⟨Z950,(R Z1984 u167 167),Z3496,Z950⟩,⟨(R u32 Z1187 32),(R (R Z2221 u111 111) u123 123),Z3951,(R u32 Z1187 32)⟩⟩,⟨⟨(R u73 Z492 73),(R Z1494 u95 95),(R (R Z2642 u119 119) u123 123),Z4109⟩,⟨Z752,(R (R Z1796 u67 67) u97 97),(R (R Z2961 u123 123) u125 125),Z752⟩,⟨(R u82 Z1011 82),Z2041,Z3773,(R u82 Z1011 82)⟩,⟨(R Z1259 u9 9),(R Z2299 u173 173),Z3973,(R Z1259 u9 9)⟩⟩⟩,⟨⟨⟨Z288,(R u82 Z1328 82),(R u112 Z2370 112),Z4024⟩,⟨Z594,(R (R Z1552 u96 96) u126 126),Z2732,Z4142⟩,⟨Z808,Z1881,(R u63 (R u62 Z3127 62) 63),Z808⟩,⟨(R u18 Z1089 18),(R Z2111 u97 97),(R Z3914 u120 120),(R u18 Z1089 18)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R (R Z1390 u95 95) u123 123),(R u128 (R u112 Z2480 112) 128),Z4045⟩,⟨Z634,(R (R (R u32 Z1628 32) u64 64) u160 160),(R u63 Z2811 63),(R Z4165 u124 124)⟩,⟨(R u82 Z910 82),(R u98 Z1938 98),(R u63 Z3239 63),(R u82 Z910 82)⟩,⟨(R Z1153 u151 151),Z2166,Z3935,(R Z1153 u151 151)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R (R Z1443 u96 96) u124 124),(R u98 (R u82 Z2577 82) 98),Z4081⟩,⟨Z709,(R u98 Z1740 98),(R (R Z2881 u64 64) u184 184),Z709⟩,⟨(R (R Z966 u67 67) u81 81),Z1997,Z3521,(R (R Z966 u67 67) u81 81)⟩,⟨Z1192,Z2231,Z3956,Z1192⟩⟩,⟨⟨Z512,(R (R Z1499 u95 95) u125 125),Z2647,Z4114⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 Z1810 34),(R u62 Z2966 62),(R (R Z775 u95 95) u111 111)⟩,⟨Z1038,(R u112 Z2052 112),Z3821,Z1038⟩,⟨(R u73 Z1267 73),Z2311,(R Z3977 u120 120),(R u73 Z1267 73)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

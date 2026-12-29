import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2567062 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 63225878437907) (lf 6376087583) (lf 3449251)) (node (lf 97317584773263) (lf 581699) (lf 199018786078794) (lf 15704752234)) (node (lf 10738704532) (lf 14027432139) (lf 3227907) (lf 12214362166)) (node (lf 127004935774343) (lf 1744981) (lf 3195205) (lf 131956025983066))) (node (node (lf 9597689991) (lf 31339772698647) (lf 15101198496) (lf 86871082516496)) (node (lf 12013707411) (lf 98530627489893313900199942) (lf 1679533) (lf 126454441230366)) (node (lf 18144022437905) (lf 114363102478478) (lf 3375385) (lf 123157785346106)) (node (lf 8560118009301034123400) (lf 103366625961301253300994070) (lf 3293523) (lf 133056342933606))) (node (node (lf 11476787339) (lf 101717107974297) (lf 57731273482279) (lf 136349106503696)) (node (lf 47830836387863) (lf 14027399367) (lf 16309313747) (lf 704547)) (node (lf 88521223381137) (lf 114912858316945) (lf 3211559) (lf 16241279040)) (node (lf 26941189349391) (lf 53332287234073) (lf 3490145) (lf 26941189349391))) (node (node (lf 96216999387271) (lf 12550824107) (lf 62129454243913) (lf 128653061865496)) (node (lf 819742003734659206) (lf 120410416455883) (lf 1693423836756377656) (lf 100067235512366)) (node (lf 1482915) (lf 8855378520966094717072) (lf 3424567) (lf 128656685744206)) (node (lf 62126769446929) (lf 6241869907) (lf 3457387) (lf 62126769446929)))) (node (node (node (lf 1204363) (lf 133602945163411) (lf 1843297) (lf 3187075)) (node (lf 936845489248256136) (lf 11953940565911115726914) (lf 15772442827) (lf 10603487262)) (node (lf 10738704532) (lf 44535523139655) (lf 3293443) (lf 123157516910646)) (node (lf 6715398561535624495238) (lf 6241820693) (lf 3162439) (lf 126458870415456))) (node (node (lf 11208351879) (lf 1396146674501730326) (lf 63229100089443) (lf 102264245534736)) (node (lf 14161436819) (lf 113812943986823) (lf 1657395039200673872) (lf 136350046027806)) (node (lf 53328528793617) (lf 53331750412365) (lf 3473695) (lf 131953878499386)) (node (lf 1342130966965346338) (lf 1777753) (lf 3473751) (lf 136355146301546))) (node (node (lf 17043571204103) (lf 136901614297241) (lf 1612345848116297766) (lf 10939990040)) (node (lf 47832446984211) (lf 14564335817) (lf 16712098005) (lf 15033172003)) (node (lf 725166411895472272) (lf 132506252353743) (lf 3359023) (lf 14630469699)) (node (lf 1360113478899417102) (lf 136903762026649) (lf 3309923) (lf 1360113478899417102))) (node (node (lf 113810124955787) (lf 1532087) (lf 13282196226605860028488) (lf 10604478494)) (node (lf 6789122479188201341064) (lf 120410282221707) (lf 1056863) (lf 113261375242286)) (node (lf 98967590600866) (lf 63227757764691) (lf 3309881) (lf 14630469718)) (node (lf 132503030849709) (lf 1794258) (lf 3375473) (lf 132503030849709)))) (node (node (node (lf 1105927) (lf 8929061900174174208146) (lf 106390194929471084095537232) (lf 3383707)) (node (lf 1204243) (lf 14228750536) (lf 16175161549) (lf 102265185058846)) (node (lf 18144022421519) (lf 12322848423588720590862) (lf 3482023) (lf 131953610063926)) (node (lf 12416524455) (lf 1777877) (lf 3162443) (lf 136354475212896))) (node (node (lf 13356032135) (lf 12282290327) (lf 133606435250403) (lf 9664380944)) (node (lf 99516339626131) (lf 1035941177416278150) (lf 16175145169) (lf 12215148598)) (node (lf 53330676293657) (lf 53331750412305) (lf 3293473) (lf 13825065024)) (node (lf 6862972516324592599178) (lf 53332287348809) (lf 3490139) (lf 6862972516324592599178))) (node (node (lf 25840603750407) (lf 1116994424628740264) (lf 128108608413863) (lf 10201071640)) (node (lf 47832446984199) (lf 8560262142083443769480) (lf 2040021) (lf 15704342563)) (node (lf 811043) (lf 123709085556881) (lf 3506479) (lf 16107044931)) (node (lf 11879702671) (lf 136903761928345) (lf 3457383) (lf 11879702671))) (node (node (lf 113811198828687) (lf 1499295) (lf 136904835915977) (lf 12483526714)) (node (lf 7969822190145161576584) (lf 129207314768011) (lf 8658034753) (lf 11677769774)) (node (lf 56628003266567) (lf 63227757748243) (lf 3350935) (lf 15704342614)) (node (lf 132503030833297) (lf 53332555817037) (lf 3506545) (lf 132503030833297)))) (node (node (node (lf 2617434119) (lf 1515701) (lf 123709622460577) (lf 3506559)) (node (lf 417811) (lf 56630687948871) (lf 15772262573) (lf 10603905054)) (node (lf 10805829775) (lf 114912858267791) (lf 3522823) (lf 12482797626)) (node (lf 11879653513) (lf 48934106587159) (lf 3440975) (lf 16241279077))) (node (node (lf 92919001391241) (lf 66524816023607) (lf 827491) (lf 126453501706256)) (node (lf 954862087519273109) (lf 5973286983) (lf 203417369460818) (lf 1335360)) (node (lf 88521357631633) (lf 53331750363153) (lf 3260709) (lf 827456)) (node (lf 1417387) (lf 66526426882073) (lf 3342685) (lf 1417387))) (node (node (lf 9961593097067841052678) (lf 3959840811) (lf 127558852591782) (lf 119856968712216)) (node (lf 100615582834823) (lf 58829979623499) (lf 2039929) (lf 16241279011)) (node (lf 1859747) (lf 132505178546321) (lf 3277107) (lf 119860592590926)) (node (lf 1450033) (lf 1117012018828214424) (lf 3342697) (lf 1450033))) (node (node (lf 26940249612303) (lf 4362543137) (lf 132506789159081) (lf 14631010394)) (node (lf 6107389983) (lf 1679437) (lf 3162371) (lf 133052584837166)) (node (lf 10847144912192639614982) (lf 120410819158163) (lf 3506497) (lf 123159932829786)) (node (lf 1466419) (lf 6510338127) (lf 3506547) (lf 1466419))))) (node (node (node (node (lf 1138823) (lf 11289668611578869858322) (lf 6376054863) (lf 3473785)) (node (lf 114910844690577) (lf 614467) (lf 199018786078762) (lf 16107405424)) (node (lf 10738704532) (lf 1679563) (lf 3252619) (lf 113261912113206)) (node (lf 127005875364007) (lf 5973385299) (lf 3227973) (lf 133055537627226))) (node (node (lf 11208302727) (lf 30239992635415) (lf 123709555343520) (lf 10939924496)) (node (lf 14161191059) (lf 98531217785703672605851654) (lf 131957100478636) (lf 128653464518686)) (node (lf 35736342749209) (lf 114363102445710) (lf 3277083) (lf 12483076154)) (node (lf 1400875) (lf 12617996333166656897046) (lf 3342675) (lf 136354877866086))) (node (node (lf 13624270987) (lf 136901614297269) (lf 57731273252903) (lf 10470227992)) (node (lf 47832447000599) (lf 14564270279) (lf 16309182643) (lf 1335382)) (node (lf 123705863938201) (lf 123709085573321) (lf 3309863) (lf 16643981376)) (node (lf 26941189316623) (lf 66526963769369) (lf 3514795) (lf 26941189316623))) (node (node (lf 113809185431687) (lf 12550815914) (lf 66527500755017) (lf 131951596797976)) (node (lf 1253401) (lf 129206509478091) (lf 13872528070709319761976) (lf 102266258800686)) (node (lf 1417385) (lf 8855446076609772716176) (lf 3473719) (lf 131955220676686)) (node (lf 1369155862660497424) (lf 6241869899) (lf 3506539) (lf 1369155862660497424)))) (node (node (node (lf 1335435) (lf 133603213598867) (lf 53332555800657) (lf 3219847)) (node (lf 936845490254913678) (lf 1679561) (lf 15772246187) (lf 10940039198)) (node (lf 1302559) (lf 44535523106831) (lf 3326211) (lf 12214640694)) (node (lf 8486285992611741450374) (lf 14564368595) (lf 3211591) (lf 128657893703776))) (node (node (lf 13355835527) (lf 1396146124410372118) (lf 106993846205060452603936802) (lf 9664200720)) (node (lf 945853788350218387) (lf 127007083520135) (lf 1657395039200673840) (lf 11677319203)) (node (lf 53330676293663) (lf 62127843434573) (lf 3490079) (lf 133053390143546)) (node (lf 129205167038635) (lf 53332287348821) (lf 3490135) (lf 133057014022256))) (node (node (lf 25840603766799) (lf 136901614280857) (lf 1612345848116068390) (lf 95667712540696)) (node (lf 30238650327047) (lf 15638077641) (lf 16712097973) (lf 15033720928)) (node (lf 319523) (lf 123709085573265) (lf 3408175) (lf 15033172035)) (node (lf 1360113478899384334) (lf 136904298930377) (lf 3342691) (lf 1360113478899384334))) (node (node (lf 96217938911367) (lf 1532079) (lf 136905372803303) (lf 1277987)) (node (lf 7969714099905612644488) (lf 129207314800843) (lf 25636634718) (lf 11677646894)) (node (lf 1368103) (lf 63228026200147) (lf 3244349) (lf 15033172054)) (node (lf 97318524493969) (lf 1794250) (lf 3441009) (lf 97318524493969)))) (node (node (node (lf 1543626759) (lf 12148170901) (lf 106390194929471084095537184) (lf 3408255)) (node (lf 188435) (lf 1630279) (lf 16175161517) (lf 10603724830)) (node (lf 2080563215) (lf 12322848423038629232654) (lf 3514795) (lf 133053121708086)) (node (lf 11342766217) (lf 14564368533) (lf 3293515) (lf 15435874405))) (node (node (lf 7305658333200028598407) (lf 828762948696850582) (lf 128658297348258) (lf 119856431841296)) (node (lf 99516339658901) (lf 126457260597382) (lf 16175145137) (lf 12482723875)) (node (lf 53330676293649) (lf 62127843434513) (lf 3178789) (lf 704576)) (node (lf 8633859947400709554314) (lf 66526963769431) (lf 3195229) (lf 8633859947400709554314))) (node (node (lf 43432789794823) (lf 1116994424628740248) (lf 127558852821190) (lf 10201096216)) (node (lf 87421443301523) (lf 1663051) (lf 2039989) (lf 15704809578)) (node (lf 1368227) (lf 132505178579089) (lf 3522863) (lf 16241279043)) (node (lf 11745452199) (lf 1117015867454554312) (lf 3178857) (lf 11745452199))) (node (node (lf 6420178585566483398790) (lf 1433759) (lf 136904835915945) (lf 1278016)) (node (lf 7969822190145161560200) (lf 981897982156300426) (lf 8657969249) (lf 126455514972206)) (node (lf 56628540137479) (lf 102157552558725185994768402) (lf 3375425) (lf 16107044950)) (node (lf 132503030800529) (lf 1567303803656110156) (lf 3539313) (lf 132503030800529)))) (node (node (node (lf 4764917767) (lf 1482901) (lf 15101264080) (lf 3539327)) (node (lf 679955) (lf 47834057990151) (lf 1974477) (lf 119857371365406)) (node (lf 10671546511) (lf 113813078204559) (lf 3162383) (lf 113262180548666)) (node (lf 15637815465) (lf 52232775721031) (lf 3457359) (lf 16643981413))) (node (node (lf 110511187435657) (lf 66524279136281) (lf 860261) (lf 128652524994576)) (node (lf 1237015) (lf 7047028807) (lf 203417369460786) (lf 1335363)) (node (lf 123705863954589) (lf 62128917192721) (lf 3309861) (lf 15435874368)) (node (lf 1450157) (lf 66526963769429) (lf 3318163) (lf 1450157))) (node (node (lf 9961593105863934074886) (lf 483379) (lf 127008761233574) (lf 123155503644696)) (node (lf 100615985488019) (lf 58829979639883) (lf 66527500640313) (lf 16241680498)) (node (lf 19596607522) (lf 132506252353681) (lf 3309875) (lf 123159127523406)) (node (lf 35737416622097) (lf 1117015867454455960) (lf 3359083) (lf 35737416622097))) (node (node (lf 44533509398543) (lf 4362477601) (lf 136904835670185) (lf 15033663584)) (node (lf 6107389971) (lf 5436448843) (lf 3187075) (lf 136351119769646)) (node (lf 127005338443943) (lf 133605361344659) (lf 3522881) (lf 14630559834)) (node (lf 32439284424723) (lf 6510338079) (lf 3252619) (lf 32439284424723))))) (node (node (node (node (lf 1204359) (lf 11289920815357025861650) (lf 6376054815) (lf 3506553)) (node (lf 792721505079378056) (lf 680003) (lf 199018785882154) (lf 16241623154)) (node (lf 1310877) (lf 1712333) (lf 3260675) (lf 12214517814)) (node (lf 127005338427527) (lf 6241820755) (lf 3293509) (lf 136354072559706))) (node (node (lf 13355786375) (lf 1396146674501828646) (lf 123709555343520) (lf 95667175669776)) (node (lf 12013723795) (lf 98531217821732469624815622) (lf 1974385) (lf 131951999451166)) (node (lf 53328528793625) (lf 113813011087502) (lf 3359007) (lf 126456320278586)) (node (lf 58827831894059) (lf 12617996333166656798742) (lf 3359063) (lf 131957099724906))) (node (node (lf 13624500363) (lf 101717107875993) (lf 56631493189671) (lf 86871619387416)) (node (lf 30238650327059) (lf 15638012103) (lf 133605831098546) (lf 14630469667)) (node (lf 123705863938193) (lf 132505178595529) (lf 3162411) (lf 13825065027)) (node (lf 25841409253391) (lf 136904298930389) (lf 3539297) (lf 25841409253391))) (node (node (lf 113810124972175) (lf 2588730) (lf 13282160193960349040712) (lf 133051108442136)) (node (lf 84628054252200188107210772) (lf 113813212455051) (lf 16712016089) (lf 11677466670)) (node (lf 1482921) (lf 1728595) (lf 3506487) (lf 133054732320846)) (node (lf 1369155863667154960) (lf 12765570287955625001034) (lf 3539307) (lf 1369155863667154960)))) (node (node (node (lf 1335443) (lf 6863008549520194945170) (lf 53332555800609) (lf 3416479)) (node (lf 7674638256168252850312) (lf 1745097) (lf 129207784521898) (lf 95668115193886)) (node (lf 2214846487) (lf 12322848423588720623686) (lf 3350935) (lf 126456051843126)) (node (lf 8486322021408760414342) (lf 1745107) (lf 3293511) (lf 131956428636256))) (node (node (lf 11208417415) (lf 12416639143) (lf 106994141352965631956762658) (lf 9664225296)) (node (lf 86321931657363) (lf 127007486173319) (lf 1657395039200477232) (lf 11678277678)) (node (lf 35736342700049) (lf 53331750412361) (lf 3522847) (lf 136351925076026)) (node (lf 129204361715851) (lf 66526426882133) (lf 3539287) (lf 136355548954736))) (node (node (lf 43432789811215) (lf 136901614182553) (lf 1612345298024710182) (lf 100065759117336)) (node (lf 47830836371463) (lf 15638143177) (lf 1990869) (lf 15435874339)) (node (lf 352291) (lf 132505178595473) (lf 3440943) (lf 15435874371)) (node (lf 1360112928808026126) (lf 123709622395033) (lf 3359079) (lf 1360112928808026126))) (node (node (lf 113810124955783) (lf 1532063) (lf 132506789404873) (lf 11678220334)) (node (lf 7969822190145161576596) (lf 120410416439435) (lf 8658034801) (lf 119858445107246)) (node (lf 30239724199943) (lf 63228026216531) (lf 3277117) (lf 827478)) (node (lf 132503030849705) (lf 14698561738) (lf 3457393) (lf 132503030849705)))) (node (node (node (lf 2617368583) (lf 1482931) (lf 106390194929471084095471648) (lf 3441023)) (node (lf 3422740499) (lf 47834058006599) (lf 1925325) (lf 10603749406)) (node (lf 10551960966121102950414) (lf 114912858300615) (lf 3547567) (lf 136351656640566)) (node (lf 15637749927) (lf 1745045) (lf 3342667) (lf 15704342629))) (node (node (lf 84122371432583) (lf 1515577) (lf 133056343859362) (lf 123154966773776)) (node (lf 117108525703317) (lf 1646665) (lf 132506722107568) (lf 12483584058)) (node (lf 10625612834976808763408) (lf 62128917192781) (lf 3195173) (lf 14630469696)) (node (lf 8633913990596238000266) (lf 53332287348761) (lf 3244381) (lf 8633913990596238000266))) (node (node (lf 43433863536647) (lf 1116994424628641944) (lf 127558852821158) (lf 113259898847256)) (node (lf 100615582834835) (lf 50033081294923) (lf 1745077) (lf 16107044899)) (node (lf 1400995) (lf 132506252353737) (lf 3211569) (lf 16643981379)) (node (lf 11745419407) (lf 1008925627771322520) (lf 3211625) (lf 11745419407))) (node (node (lf 7600842271574514024582) (lf 102266796621982) (lf 136905372803273) (lf 13825704014)) (node (lf 3959676947) (lf 1053955576194228362) (lf 8657969217) (lf 128654538260526)) (node (lf 10846928735012479320070) (lf 102158438020455122562727954) (lf 3440961) (lf 16241279062)) (node (lf 797232803100295312) (lf 6510338139) (lf 3391859) (lf 797232803100295312)))) (node (node (node (lf 4765048839) (lf 1499191) (lf 123709555343520) (lf 83572547584016)) (node (lf 5570453523) (lf 56630151012359) (lf 1974445) (lf 123155906297886)) (node (lf 87971601760398) (lf 114363102478534) (lf 3211535) (lf 12482953274)) (node (lf 15637881001) (lf 48934106488855) (lf 3490127) (lf 128658296356966))) (node (node (lf 756688309946753158) (lf 66524816023577) (lf 1892455) (lf 131951059927056)) (node (lf 17044108140551) (lf 7047094345) (lf 203417369329714) (lf 13825064995)) (node (lf 123705863954585) (lf 123709085573325) (lf 3326245) (lf 15704342592)) (node (lf 1433647) (lf 53332287332377) (lf 3375457) (lf 1433647))) (node (node (lf 113809185431691) (lf 483371) (lf 1908841) (lf 10201374744)) (node (lf 100615985488007) (lf 12175328513094859710530) (lf 1693423836756508760) (lf 16643981347)) (node (lf 1384611) (lf 8855446076609906966728) (lf 3359031) (lf 13825253454)) (node (lf 62126769446959) (lf 1794139) (lf 3391851) (lf 62126769446959))) (node (node (lf 44533509398537) (lf 35737953509409) (lf 1117024664621220008) (lf 1278053)) (node (lf 155037179789330) (lf 6241755211) (lf 3195139) (lf 102266795671606)) (node (lf 100616656707719) (lf 119860996235410) (lf 3547567) (lf 126458467762266)) (node (lf 63225878470707) (lf 6376087639) (lf 3375481) (lf 63225878470707))))) (node (node (node (node (lf 1335431) (lf 133603213631667) (lf 6375989279) (lf 3539321)) (node (lf 936836693155233928) (lf 811075) (lf 1630361895557480490) (lf 16644276344)) (node (lf 1286292) (lf 1695823) (lf 3285391) (lf 119858981978166)) (node (lf 127005875298439) (lf 6241853525) (lf 3342661) (lf 15033213024))) (node (node (lf 10134610055) (lf 1396146674501828630) (lf 1859683) (lf 100065222246416)) (node (lf 14161207443) (lf 127007486189767) (lf 62129454063665) (lf 133051511095326)) (node (lf 35736342749201) (lf 1712209) (lf 3440927) (lf 128655343566906)) (node (lf 1342104577880973346) (lf 12617996332616565440534) (lf 3424599) (lf 133056611369066))) (node (node (lf 1171471) (lf 136901614297257) (lf 1612345848116297798) (lf 10200834072)) (node (lf 47830836371475) (lf 13490512009) (lf 2040051) (lf 14631067738)) (node (lf 123705863905425) (lf 114912858284177) (lf 3309867) (lf 704579)) (node (lf 1360113478899417126) (lf 123709622493337) (lf 3162467) (lf 1360113478899417126))) (node (node (lf 113811198713999) (lf 2588736) (lf 13282196222757368004680) (lf 136349643374616)) (node (lf 101715631349897) (lf 129207314784459) (lf 136904768684216) (lf 11677491246)) (node (lf 1482925) (lf 50033618231379) (lf 3522871) (lf 136353267253326)) (node (lf 97318524526737) (lf 14698561738) (lf 3285391) (lf 97318524526737)))) (node (node (node (lf 89070240874630) (lf 8929043885775664726162) (lf 53332287299617) (lf 3359103)) (node (lf 936845490254913672) (lf 1745101) (lf 1974507) (lf 100066161770526)) (node (lf 2214846479) (lf 12322848423588720623630) (lf 3449251) (lf 128655075131446)) (node (lf 11879653543) (lf 14295916693) (lf 3342663) (lf 133055940280416))) (node (node (lf 13355901063) (lf 12282388647) (lf 106994141370980030466244642) (lf 113259361976336)) (node (lf 117108257235091) (lf 113263121064070) (lf 13577380161131920359472) (lf 12214255651)) (node (lf 53328528744465) (lf 62128917192783) (lf 3178785) (lf 548928)) (node (lf 129205167022219) (lf 48934106603545) (lf 3391835) (lf 136355683172466))) (node (node (lf 43433863553039) (lf 833265998702641304) (lf 128108608643239) (lf 102264782405656)) (node (lf 47832447049751) (lf 15638012041) (lf 1990837) (lf 15436374118)) (node (lf 417827) (lf 132506252353741) (lf 3457327) (lf 15704342595)) (node (lf 11879702695) (lf 136904298930329) (lf 3424615) (lf 11879702695))) (node (node (lf 113811198697607) (lf 1499311) (lf 132506789404841) (lf 12215091254)) (node (lf 7969822186296669536392) (lf 129206509461643) (lf 8658034785) (lf 123156980039726)) (node (lf 56628540203047) (lf 50033618214931) (lf 3309885) (lf 15435874390)) (node (lf 132503030849681) (lf 53332555817045) (lf 3482023) (lf 132503030849681)))) (node (node (node (lf 4764852231) (lf 12416622741) (lf 106390194929471083827036192) (lf 3473791)) (node (lf 5570224147) (lf 56630687899719) (lf 1925293) (lf 113260301500446)) (node (lf 10805829783) (lf 114912858300559) (lf 3383707) (lf 12482773050)) (node (lf 12416589993) (lf 48934106587207) (lf 3359055) (lf 16107044965))) (node (node (lf 92919001325703) (lf 35737953558553) (lf 133056612294818) (lf 9664503824)) (node (lf 954862087250813074) (lf 5436416071) (lf 1990771) (lf 524323)) (node (lf 88521357631641) (lf 62128917192777) (lf 3227941) (lf 15033172032)) (node (lf 11879686315) (lf 48934106505241) (lf 3293533) (lf 11879686315))) (node (node (lf 43433863667727) (lf 1531963) (lf 1044962122311188646) (lf 10201251864)) (node (lf 87421443301511) (lf 58829174317131) (lf 136355683926196) (lf 16107462768)) (node (lf 1466531) (lf 123709085524113) (lf 3244337) (lf 13825130574)) (node (lf 792729753094504590) (lf 1117015867454554264) (lf 3309929) (lf 792729753094504590))) (node (node (lf 1187857) (lf 4362543153) (lf 136905372803241) (lf 1278038)) (node (lf 6107160595) (lf 1053962173263995018) (lf 8657838145) (lf 131953073193006)) (node (lf 10847144907794593103878) (lf 133605361361107) (lf 3473729) (lf 16643981398)) (node (lf 1080961229026328744) (lf 6510338135) (lf 3424627) (lf 1080961229026328744)))) (node (node (node (lf 79187223900077411688054791) (lf 31339772796967) (lf 15101264032) (lf 10470162448)) (node (lf 10134659219) (lf 56630687883271) (lf 16174915757) (lf 10604027934)) (node (lf 1318945) (lf 936862535504150670) (lf 3244303) (lf 119859250413626)) (node (lf 15637749897) (lf 12617996333166656897094) (lf 3539279) (lf 131956831289446))) (node (node (lf 900812294652502150) (lf 1405189058732695576) (lf 57731273482311) (lf 133050571571216)) (node (lf 30238650343447) (lf 7047159881) (lf 1666395090623021106) (lf 13825761358)) (node (lf 123705863954577) (lf 132505178595533) (lf 3162407) (lf 16107044928)) (node (lf 26941189349415) (lf 66526963769417) (lf 3440993) (lf 26941189349415))) (node (node (lf 87420906365063) (lf 3959840811) (lf 66528037642343) (lf 126454038577176)) (node (lf 819738705199775878) (lf 12175328519691929477186) (lf 1693423836756508728) (lf 16644333688)) (node (lf 1417379) (lf 8265082710607389065360) (lf 3408183) (lf 126457662455886)) (node (lf 62125695688721) (lf 51133398278219) (lf 3441003) (lf 62125695688721))) (node (node (lf 88520417992841) (lf 11806492703664302850080) (lf 1925227) (lf 15436316774)) (node (lf 10738704532) (lf 6241787981) (lf 3219847) (lf 12214337590)) (node (lf 127005875314855) (lf 133055135768722) (lf 3178821) (lf 128657491050586)) (node (lf 63225610002451) (lf 6376087631) (lf 3424633) (lf 63225610002451))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ec60ef81e10dc9 0x1ec431281dd0c55 0xcbc1fc830c8f63 0x52c0a884488f67) (w 0x1ede16482908f6b 0x1ee619282c10641 0x7223ddc7b1095d 0x18442e647bd8096)) (q (w 0x149630885248b9b 0x1a843dfc0f90e49 0x15323e1c77d0f83 0x117c3c847c58c02) (w 0x3e439647c78f12 0xc823e4c7850d52 0x14542bd47cb8682 0x173c30085268af7))) (q (q (w 0x9fc28985788f9b 0x18042ff45798a56 0x17aa3e8c5750f9f 0x9fa2f5c5ff0c02) (w 0x10c422947d383c2 0x152630885488fab 0x105c2ff86010b7d 0xfec20b45ff89c2)) (q (w 0x117c26e47d78256 0x1efe3df877c8fb3 0x145e28b860f09d5 0x16f23edc6110bf9) (w 0x184430747dd8c22 0x1f8627585bd0fbf 0x17342fe47e3882e 0x1e7c19d86388fcb)))) (q (q (q (w 0x1a9419d86208fcf 0x16142dd853a8fd3 0x17423f5c28902b6 0x1fbe22687ed8a22) (w 0x1ca43f8c0f90d49 0x1f7c2fe47f38f02 0x1f643fac4eb0fbf 0x1f6e3ed855c8fef)) (q (w 0x11f23fcc2eb07cd 0xc043db47fb832a 0x17a23fec3230f6f 0xd1c14847ff8c22) (w 0x14ec0ad48018682 0x200e05681088a77 0x14b2402c2ed07d5 0x15ac13248078a2a))) (q (q (w 0x9960ad85370a06 0x17a2281c16f038d 0x77413f456b8a92 0x202e30c84ea9013) (w 0x14b427585150c35 0x153c2f785288a5b 0x203e1498322901b 0x1aa2408c0f90d41)) (q (w 0x4bc20b481381f2 0xfdc3b4412f8676 0xff43bc43f587ea 0xc921fac3f50ed6) (w 0x117c3dd47fd8ffa 0x20560d281c88f77 0x18d240bc68d0d22 0x1f8a40cc12b024e))))) (q (q (q (q (w 0x1c74390872d0766 0x136e26d84ae9037 0x16f42f4827f082e 0x82c007481d8ae6) (w 0xd2c191481f82ae 0x208e11c82249043 0x209627185eb0955 0xb04158833f0521)) (q (w 0x49405f81148563 0x20a60a18736904f 0x107c210838b0f6d 0x3a3dbc3eb07d2) (w 0x914074482b8d86 0x20be2e185c0905b 0x108a2cdc5ef0b35 0x13dc349483186aa))) (q (q (w 0x196a41ac69d1067 0x167241bc65109ee 0x20e62a8859d8b86 0x1a6a287c50f0ac1) (w 0x13dc390483b87fa 0x13dc39a483d8e2e 0x1b1c007483f8ef2 0x210635c800e8d8f)) (q (w 0x3a365c6cb001d 0x185427546b58d6a 0xa4419e84208c2b 0x107c421c3cd078e) (w 0x211e17083ea908b 0x1da2424c8450eb1 0x153a425c3ff0806 0x15dc0e5884d8a22)))) (q (q (q (w 0x1b2c034875a909f 0x1d5c034800e90a3 0x214642883f70d86 0x214e1fc84030ed5) (w 0xfdc399485190a2 0xfdc37748558e6e 0xcf414848578dd6 0x1d5a42dc73110b3)) (q (w 0x1cca42ec697080a 0x1a6242fc693080a 0x217642e84070806 0x8a22aec6110ab9) (w 0x15742b948618fb6 0x1592432c22910c7 0x18042d348678a26 0xe94434c5270b4f))) (q (q (w 0x169630885a490d7 0x143c293486d8bfa 0x12bc28a85f290df 0x1ac6358800e90e3) (w 0x13ac2a785ef0c2d 0x154a439c1cb0a9f 0x21d60e585158a2a 0x169c2cc48778b5a)) (q (w 0x1c1411c87768b33 0xecc38a48798e66 0x21f6384887b8e0a 0x14aa43fc5a50b79) (w 0x8e43c8452b8a26 0x1052440c7090e6e 0x1562289c5130b82 0x141e29c82050a0e)))))) (q (q (q (q (q (w 0xa222acc6c302d1 0x143429e46c38afe 0x29c1f4450d82b6 0x10141fb869c8a7b) (w 0x1c841fb871c9107 0x1cc40348840910b 0x22263088596910f 0x18342d7488b8b7a)) (q (w 0x1a4c27886a88b5f 0xa441a7841a911b 0x223e27384d108ea 0x1d0a448c4f10eed) (w 0x1082449c4ed09ea 0x225639f8291069e 0x1e4244bc59b0a51 0x1d0a44cc4ed09e6))) (q (q (w 0x1e4244dc73709de 0x226e44d84f709e2 0x22760bd846f08b1 0x72c2b0c7c50ac1) (w 0x101437547c58452 0x10c039489f8d1a 0x452450c323063a 0x20ec34c486b90d6)) (q (w 0x101420087689077 0x117c22544019076 0x1aa420287769077 0x15e62bc81149147) (w 0x3a356c6ad001d 0xfec34c46bf8d7e 0x1a8a441c8830ed6 0x229e35388a58852)))) (q (q (q (w 0x452454c4290f15 0x12d2455c1cb101a 0x54c0c542b18562 0x63c0ca84b48317) (w 0x18662e18618915b 0x1eb2296c52d0229 0x226644c878d09de 0x22be16482cd0969)) (q (w 0xc94164830106c5 0x14442f643638646 0x1bac1d986fa9163 0x22d623682d09167) (w 0x18442ed48b7868a 0x184615683228bb7 0x94e12a816504a5 0x9fa12ac1db04fd))) (q (q (w 0x213e27481db109e 0x12aa45cc36507d9 0x18042fb48bb8ad6 0x58c0b38250917b) (w 0x23060cb81f4917f 0xc8a427c16f109d 0x15840e648c3864e 0x231e30484f8918b)) (q (w 0x23260ad80010a66 0x13f627f84fd0001 0x1c6c34880650c51 0x232e1e184e089ff) (w 0x7322fac60d0be9 0x8e439e48cd834a 0x13e400048cf8f52 0xb0415944f989f6))))) (q (q (q (q (w 0x37406d800e89f7 0x234e017832291a3 0x1f6e11487db09c5 0x13ee19284fb0641) (w 0x199a46ac60d0a95 0x1bea46bc2370472 0xa4246cc72d034a 0x8dc32b48db868a)) (q (w 0x8ec46548dd90aa 0x237e0b7844c9197 0x158a21ac1590869 0xbac19248e18a22) (w 0x104021848c91c7 0x239e1fb875691cb 0x8e413f48e98eb6 0x23b622f84e291d7))) (q (q (w 0x15da2cbc7ff0b2d 0x144613f85ed0a22 0x12fa3ffc2390d25 0x214c47448ef83fa) (w 0x22ee45d81c890a7 0x2322474c39109ad 0x17bc2f048f1818a 0x174647085d08bc3)) (q (w 0x1772470c1a50909 0xe341bf460d8c1a 0x23d61a2832291e7 0x23de06b80d3001d) (w 0x12042fb86010bbd 0x15ac0e445f78972 0x23e60b688c88ad7 0x16422eec8d50bb9)))) (q (q (q (w 0xd2420d45918c12 0x1b403886ac91ab 0x1f4e27487d280e3 0x23ee37b81db0c79) (w 0x23ea47ec1bd03ba 0x13a447648fb8f62 0x23fe17583ea91db 0xff4480c3eb0e69)) (q (w 0x8ec3a149038e66 0x241e2f484ac920b 0x19ca484c2a70645 0x18042e7490b8276) (w 0x1cc41a1885a8b9f 0x1cc403688868c03 0x221e1c8829090b7 0x71a486c13b0841))) (q (q (w 0xa422b0c2290ac2 0xb0c148490f8796 0x217c485811c9223 0x242c42f491390aa) (w 0x215448983170842 0x1cc42018732862f 0x21d43034317862e 0x242e1dc84e090eb)) (q (w 0x1cf218bc3171205 0x139a481c73b0852 0x245611a891388ba 0x1cd248bc5e10909) (w 0x246639983fd07d2 0xbc191838d0c01 0x246405380df10b6 0x1ae417688f711a2))))))) (q (q (q (q (q (q (w 0x1cc442f8855062e 0x1ccc1fe87350806 0xc5e39983fd1202 0x12b235cc34310b1) (w 0x21340e4456b8ad6 0x5bc43a88ec90ab 0x154e438855290b7 0x217e36383fd1055)) (q (w 0x15fa324c649001d 0x15fe1448001118e 0x3a438c1fb1191 0x77c42d415d82ba) (w 0x21d61aa829090b7 0x212c3ac83fd0ead 0x1084164841e9097 0x18c4201862e918f))) (q (q (w 0x1ba420186ea91a3 0x1dcc201876291ef 0x1c741fe871e9233 0x1dbc1fe877c9237) (w 0x1bac1fe86ec923b 0x195c1fe8658923f 0x1dcc1fe87809243 0x249616182ae9247)) (q (w 0x17c2493c33b082d 0xb9c1f545f18b86 0x24ae1bb83e89253 0x9fa496c2eb0639) (w 0x189a497c22710c6 0x24ce37089318096 0x1382283c50702b5 0x104a3efc4eb0fbe)))) (q (q (q (w 0x16bc30949358fc2 0x15fa49bc4eb07ca 0xb0422c493985aa 0x21bc08a493b8596) (w 0x130c26b486f844e 0x97c25f44c3842a 0xb1c01f493d890e 0x11ac25a403f804a)) (q (w 0xe9443f8416927f 0xdbc1b3857e9283 0xf341e3829086df 0x251622e84b49287) (w 0x8f413f84e303b2 0x243e1e2890e928f 0x228243ac34f10e9 0x17024a4c3230052))) (q (q (w 0xcdc25445c18be2 0x219c2d5446188c2 0x219e24786f68be3 0x252e1d188690229) (w 0x11524a6c32f0951 0x105a4a7c17f08de 0x63c0c54951865a 0x13ac30c85aa92a7)) (q (w 0x13aa4aac3a50c33 0x161c14446138c26 0x2bc1e380ec8b0f 0x185e30b84ea815f) (w 0x12a42f6c5ed0bde 0x183c3ee84108bdf 0x16ae2e185aa8c1f 0x159a3eec0cf12a9))))) (q (q (q (q (w 0x89c30d85678afa 0x30c11d895589d6 0x25664a386e492af 0xc724adc1311269) (w 0xd244aec3210056 0x1894032868c92bf 0xc744ae82b292c3 0x259619784ac92c7)) (q (w 0x259e336813b0d19 0x13344b4c4950521 0x25b6182841a92d7 0x111a4b7c5fd09b9) (w 0xc0c1f5497188be 0x11540c884e692e7 0x5fc22a497588e6 0x160c144497788e6))) (q (q (w 0x115401882ae8b07 0xab422d497988a6 0x114c3fd845a92f7 0x25f622e84a88ff7) (w 0x1b924bfc0290645 0x51431249818266 0x260e1938333084a 0x25822c2c5850511)) (q (w 0x13aa4b0c12b0266 0x170c2d8460f8c1e 0x170e06782268b63 0x261637987f70ded) (w 0x1eca4c3c1310dc9 0x8dc13f49898532 0x10ce0ac84329317 0x622108c1570421)))) (q (q (q (w 0x56421b418982a6 0x83e0ab820e886f 0x6d20d8c1550361 0x5540d941b582aa) (w 0x6360a9818c8367 0x1c2106c1570419 0x13b43ec407180d2 0x119621d84648fb3)) (q (w 0xa923ebc4f70fad 0xa0c16f42a58502 0xb7614182dc85bf 0x119a0d4c14d0351) (w 0x10ec23444678876 0x8160a7820488d3 0x5d2101c14f0405 0xa141ba41758296))) (q (q (w 0xdce142837286eb 0x5e20d3c14d034d 0x52c0bb41798296 0xa8e14082a282ef) (w 0x10b2150c2810541 0x544215442d82a2 0x10be0a8842e8857 0x220a413c3fb104d)) (q (w 0xa9c45b485190a2 0x232e27788ca916f 0x249a097c4f3025d 0x534464492789e6) (w 0x25061fb8940931b 0xdba49cc2831271 0x13c440e436f850a 0x14262848000903b)))))) (q (q (q (q (q (w 0x2285c50b0001 0x141400045018a02 0x7e28c801e8003 0x56a282c53302b5) (w 0x14dc0ad45198a6a 0x56e29c815a8a67 0x13aa144c5810511 0x15f400f44eb8c36)) (q (w 0x14d630485c6803f 0x146a29bc6090b11 0x182429f451b8c12 0x14fe30485448a73) (w 0x14622a2c60b0b65 0x182c14445198c16 0x14062fd85008513 0x160a299c5fb0a65))) (q (q (w 0x179c000457d8bf6 0x56e2f3815a8003 0x1632298c5bb0a61 0x16ec2c945818b76) (w 0x16262dd85a08b07 0x14222c6c5bb0b6d 0x16ec2c245098b76 0x142e2b8850a8b0b)) (q (w 0x3a0a9c153001d 0x564007416182c2 0x5560aa800e82b3 0x3a0abc157001d) (w 0x1aec007415f82be 0x164e345800e8ae3 0x3a2d0c6cf001d 0x1b5c00745b38db6)))) (q (q (q (w 0x16ee36f800e8b6f 0x3a2e3c6d3001d 0x1c0b4400f8c46 0x2e0058168800f) (w 0x10b2006c00d02d1 0xa1c2154169850e 0x10b6143842e8857 0x10aa0b4c43902d1)) (q (w 0x10e4216442b8872 0x10be1c684c2885b 0x1f72261c4ed0f75 0x221440d45e7880a) (w 0x1826149831c8bf7 0xf64305c1430cd9 0x188e26682908c37 0x62a345c27709bd))) (q (q (w 0x1c0ab46bb8046 0xc1421046cf8016 0x1b5e11e827e8da7 0x1b8236dc5170ae5) (w 0x30c34686df84e2 0x16ac3ddc3a30182 0x126c37b47dd9016 0x14242ad481b89da)) (q (w 0x263e18083ea8ab7 0x21b6270886d0745 0xc4a4c8c2e112c5 0xe3426249938b32) (w 0xc7402182f6932b 0xfa448f49978646 0x334063850a9333 0xa542bf499b822a))))) (q (q (q (q (w 0x12b24cfc29b133b 0x142c2e549a19162 0x26960a284209347 0x1b6c13f49a786a2) (w 0x26ae28585a29353 0x2c00680070d59 0xc3c0268966935b 0x1ba440582db0b3a)) (q (w 0xc9c1a8833d0c4a 0x259e37a841f0836 0xe8c4d7c0bb0239 0x5c14a868d06de) (w 0xc3c1868047009a 0x202c16d859d0b56 0xcf420c86250dd2 0x1aac378832706a2))) (q (q (w 0x26c61d486f505f2 0xf644d8860b0841 0x188c4b5828f12ce 0x1bb24b3c4c70dd6) (w 0x259e3118967131e 0x106c210828f0c35 0xfa230dc62312ce 0x131c30d496786ca)) (q (w 0x263e19e88f68c37 0xc841f3837b00e1 0x263c44f88f705c2 0x1c6311861b123e) (w 0x1c6038881b0c45 0x1c430dc4c70df5 0x206e061886c80e3 0x10c00182b30645)))) (q (q (q (w 0x21b64b182f70087 0x263e33683950205 0x54a4d8c0c30745 0x8ec40d49b38052) (w 0x26d614a89389037 0x109c25c49b78536 0x26ee2c285d69373 0xee406081211295)) (q (w 0x263e4c782909297 0x26f61dc860b0c95 0x26fe2d285fd09c1 0x182c325823d0f76) (w 0x182e1b686e5137a 0x1eee28c85d508c9 0x1baa4dec9a30855 0x182e03886f90c16))) (q (q (w 0xe7c24085e10b51 0xdb416d82990852 0x1bec305898e8b53 0x263e1c683e88c17) (w 0xe2c1f449c18522 0x182c4e086ec9387 0x271616983ea8c17 0x10824e3c047101d)) (q (w 0xe344cc49c9864e 0xa42305c2910c16 0x182e305899989a2 0x272e285858f0545) (w 0xd944e6c2d307cd 0x16741d3830d139f 0x274630a880b0b4e 0x1b943d886d70c95)))))))) (q (q (q (q (q (q (q (w 0x1b5e0a2811f0286 0x19b2369c6d30c15 0x126c31149d3820a 0x161c049850a93ab) (w 0x24de16d893693af 0xe7c1f283090821 0x202c2d385af105e 0x183a184c6150c26)) (q (w 0x119426e45af865e 0x1b8c0fe86e093b3 0x10a424049db84e2 0xc261b6830893bb) (w 0x40a4efc49b0521 0x4c432549e1871e 0x279610d810893c7 0x50437287b11039))) (q (q (w 0x105c1e1866d0c96 0x145c41789d3023e 0x279e37d832f1016 0x192a4eec9dd0de5) (w 0xcc4312814112b2 0x274c08f8417064e 0x1f3c37d880b105e 0x19b427586150af6)) (q (w 0x11624acc9e70dee 0xf7c3d949e782fe 0xbf418649e9873e 0x4c28549eb85fe) (w 0x17544ec49ed8622 0x16d41f949ef8512 0x24ac148457d8afa 0xdd44f685a28b6b)))) (q (q (q (w 0x27c61cf83a5012e 0xdca4f9c30305e9 0x27625d84b9013a 0x12021b9c2df0619) (w 0x27de21489f5938a 0x12a24fcc5810a75 0xbf424049fb88be 0x27fe28685d893fb)) (q (w 0x10a4500c9670971 0x2562502c6f51407 0x47c4e949599166 0x281e17883ea93a7) (w 0x3f2504c0390341 0x1152000c0010a46 0x9fa07ec45b058a 0x2b405545238ae6))) (q (q (w 0x283643a84209417 0x283e179800906f9 0x182a508c299073d 0xd3e20d8355069e) (w 0x1b4a1aac3650979 0x1b4e4ac86ef118e 0x15ec36bc6d70cd9 0x182c24d86f709d6)) (q (w 0x1b4c37d89590dde 0x22c43d884ac8da7 0xc9c1ab8a138c2e 0x1bbc1a7841b0dee) (w 0xfaa50ac6d312b2 0xdfc0048a1785ea 0x8f43ef4a1987d2 0x192c37d8a1b8dca))))) (q (q (q (q (w 0x1bbc50a83a9079a 0x1b0a369c6d312b2 0xbf44acc3730b22 0xcbc4c483b10532) (w 0x144c4054a15870e 0x26ee4dd84668a27 0x12fa50ec0310311 0x9b44ed4a1f92ce)) (q (w 0x2886169848093b7 0x287622a8a1d08a5 0x184c511c60d13e9 0x289e3798a258852) (w 0x1a344ed835507d1 0x1bb437c8615117a 0x139c1168a1c86ab 0x2494116c45512ea))) (q (q (w 0x249622984550062 0x28a61b880c7074d 0x1052515c4750521 0xc440888417142a) (w 0x166c23f829913a2 0xcbc405882f0c2e 0x274623884528223 0x285622982c312f1)) (q (w 0x28b61e883c90521 0xe5c23889b91249 0xb4c173830d0522 0x1f5c3724925860e) (w 0x1be437583eb124a 0x123c37b832f09a2 0x134c12689ac924b 0x192c254845d09ce)))) (q (q (q (w 0x2492517c417076a 0x202c45e859b105e 0x249636986150c2e 0x192c1e883c912d1) (w 0x202c4178417024a 0x28c61d486d3065e 0x1b9c37881110dd5 0x1bcc376848f0dee)) (q (w 0x1bb41aa86ef124a 0x12a415f89ba8223 0x12a422e8a14924b 0xcbc18385170bd2) (w 0x28d6235822c9467 0x25f251bc6d3144e 0x128450c497d865e 0x86412684d1135a))) (q (q (w 0x1bb4183897d09ce 0x1bac1da864b0da6 0xcbc20b85e90dde 0x1bb421b8a370dee) (w 0x1bd428b85bd0df2 0x1b924bec6ef0222 0x1bbc1aa897d0256 0x25f62358a1486ab)) (q (w 0xc1c4be8a330ded 0xe142c34a338da6 0xd545198a26946f 0x10dc37786ed0df2) (w 0x5da088c1110dea 0x9a437043558a82 0x14c2858594944f 0xa64514831106e6)))))) (q (q (q (q (q (w 0x141429f81a686e7 0x165649486ec834f 0xd3c37b83271425 0x106c2ca860b06ae) (w 0x25b4088434f8222 0x185445e84b88b2b 0x2862519c4291427 0x16543058a39851a)) (q (w 0x1bb40888307069e 0x165622e8452869f 0x28ee1b483710afd 0x4441a78973121d) (w 0x24e2088c6d30dda 0x10ac25c434f81ee 0x17241b6843d1273 0x1b9c37882d50b0a))) (q (q (w 0x28fe4ba89ac947b 0x16142e4c5c91271 0x28bc20689e9052a 0x1bc41f883ef092e) (w 0xdb421e847f0dce 0x103624786f7065e 0xf941d883ab1479 0x16c445e840d0612)) (q (w 0x16f42f4859d0b56 0xdb428b880b0c2a 0x11fc37c81110da6 0x109c4ba440d8dde) (w 0x24e626984b9135a 0x139a206c40d0dd5 0x11843f549e9848e 0x1bdc35586e70de2)))) (q (q (q (w 0xe40784a3d891e 0x28f2521c24d1483 0x17a437783f107de 0x103437981110a2e) (w 0x28f626989ac881b 0x26b4372824d13c5 0x12a422e84e709a6 0xcbc20a89e3892e)) (q (w 0x17a4206848f0dee 0x1b4c37785170b7a 0xa34147860a881b 0x22f424b8938948b) (w 0x1be41b686d30c2a 0x30c37049398222 0x11ec4d64a478c96 0x134c24a84970c16))) (q (q (w 0x91c1268a469493 0x291c24b89ac948f 0xe9c52484d309ce 0x1bcc14c880b0b56) (w 0x1be4088836d1272 0x103637586d3081a 0x24e62c380fb0a15 0x26ea51fc49d147d)) (q (w 0xcbc3d984a90576 0x1b9c3788a3f0dee 0xfc4269843d09b2 0x167430689dd07de) (w 0x145c40586130bd2 0x1bd416d84370df2 0x1b4c3778111081a 0x24dc1b686ea9377))))) (q (q (q (q (w 0x44420686f50df2 0x98c37149379376 0x68c25d81f904be 0x184c45e860d090e) (w 0x97e37984290c2a 0x1ec24c1c9830cd9 0x260c257841b06a2 0x145c2f489370c16)) (q (w 0x117423584710dee 0x103421b822d0da6 0x1bd416d825f0da6 0x97e37c8111081a) (w 0x97a206c11f0209 0x97a49bc6d309ca 0x26724c1c8671462 0xe8c1cf809301a2))) (q (q (w 0xfbc25f85f90b56 0xdb4184842707e2 0x276c37086eb142a 0x1bc44c1868d04e2) (w 0x44418386ab0dce 0x24dc12f83a90df2 0x97c1838a148613 0xc261848437126e)) (q (w 0x1bba49bc5f50c25 0xdb450843098612 0x202c2d586eb1307 0x4441d483090de6) (w 0x1f72184c25f0df2 0xf3c375864b06da 0x97c1d483090fbb 0x44636986f90222)))) (q (q (q (w 0x131212fc9751439 0x20bc2f1430986f6 0x186630c839e8bc7 0x44636984c70221) (w 0x1412369c0930a11 0x18224cec42d0a6a 0x22e41cf460985a6 0xc7416189629173)) (q (w 0x276e1c587f89377 0xe7c1f283270c11 0x16f42d585b10822 0x44437485171016) (w 0x1bac4eec36d0c13 0x28461d486f90dde 0xf441e488470521 0xea44c389349463))) (q (q (w 0x28443768a310c96 0x284637781110dd2 0x22e2518c2e30521 0x6c245cc31d0526) (w 0x14642aa41b18372 0x17435641e383c6 0x164416e455580c6 0x258437242dd8d86)) (q (w 0x219a356c3210b23 0xb7417d841513c6 0xb7637386f108fe 0x1a3427c80d10dbd) (w 0x11c1d3899b0126 0xc7419086ad0526 0x44437486ab0dce 0x1ab621484b885f7))))))) (q (q (q (q (q (q (w 0x1b7e19f83451331 0xc9c35689250dee 0xb64361858705f6 0x1b9c37882dd0dea) (w 0xec426c81110dd2 0x145c2f485bd0756 0x185445e85ab0a56 0x16c41f282d313ba)) (q (w 0xb7637c836d1016 0x1baa17dc14101fd 0xb7650886ef05ba 0x26c2356c38d0ff1) (w 0x23fc37447f9876a 0xb7437688678222 0x139c124825e924b 0x2586423899884bf))) (q (q (w 0x10dc11689b188e2 0x4443748925045b 0x249616e86ed1422 0x185445e8a050df1) (w 0x1bb408886e911fe 0xa4c510831c93c7 0x278c3794a05888e 0xa8a16ec2dd124a)) (q (w 0x24961d1839f0036 0x1bb2020c0410641 0x164419149dd93ba 0xa4c4b3839e8b23) (w 0x24d440585ab0b22 0x1bac4ee81110dd2 0xc9c30749dd8df2 0xb7437788b313ba)))) (q (q (q (w 0xa26144858a85bb 0xa82307c3350fd5 0x4524eec01d13f2 0xb4c19049e3819e) (w 0x2846153896a93f3 0xb7251fc2930c31 0x334346461b8c36 0x291e1498065074a)) (q (w 0x137422e8a110fa9 0x44437485bf0f9e 0xc9c50885909493 0x1ba452484130822) (w 0x291c1b74a498222 0x1204169831d0642 0x1894361853502d2 0xc9c19d8335066e))) (q (q (w 0x16f42d5860d0822 0x145c405861306ce 0x1bc452486f50c12 0x1bdc25b86ab0dce) (w 0x1bac08886e9087a 0x182622e845886cf 0x1554523c37b07d1 0xa9c17085b49493)) (q (w 0x189452483230642 0x1f8420883270676 0x44437483670dda 0xb7430d86f70dde) (w 0x1f2a1b3c61b130a 0x136445947cb85c6 0xd9e37783670c36 0x236a525c2e30639))))) (q (q (q (q (w 0x65c25a433f867e 0xa2c14783d291b7 0x16461618590949b 0x26b2371ca270dc5) (w 0x12744568a27899e 0x24d2527c46d08b2 0x265a528c4d91166 0xc8c5248a53891e)) (q (w 0x289a52ac3450516 0xaa4158849d03e6 0xec45b8a55058a 0x16444c0864b0c4a) (w 0xa341a28a51130e 0x1ba41b3861b13aa 0xac616e86ef0222 0x12a416ec5c1082d))) (q (q (w 0x164614988c286cf 0x105c26e82bd13dd 0xfa22e0c5bd0bfa 0x61c4bd461b86f2) (w 0x61c1568458916f 0x3e441386e292f7 0x209e11e86e48dc7 0x1b8c32580ad05f5)) (q (w 0x1b8e02380650d1a 0x265a4c0c9850df5 0xb343fd49858936 0xe4c080498788a6) (w 0x155637185548727 0x1b8e36185371249 0xe7c19b801b13ad 0x16f42d584170746)))) (q (q (q (w 0x123c37b85171016 0xfc435586e70de2 0xdb437782b107de 0x275e37686f90dd6) (w 0x16ac20b83370dc5 0x1bdc28b880b0b7a 0x27be08886e70de2 0x12d40c781bb1479)) (q (w 0x169c2df8417064e 0x114c22a8293073e 0x16942e04a2788d6 0x126c4cb8293073e) (w 0x1bec25286e70de2 0xfbc21e89ef144e 0x275c21b82b107e2 0x1bac37c86ed06da))) (q (q (w 0x170608886e90dde 0xe7c37182bb09b9 0x16f42df85a50f9e 0x1b9c3788327082e) (w 0x170451386fb087a 0xfc4088843d13de 0xdb437782b107de 0x10dc37686f90dd6)) (q (w 0x2542bf45bf93ae 0xe7c25f801b052e 0x184c2d585f50746 0x16fc37984291016) (w 0x1b9c37889d70dea 0xac41f783f10d56 0x1be4375836d0dde 0x93427345bf8dda)))))) (q (q (q (q (q (w 0x125c51e45c188e6 0x11742f786f68dc7 0x1b8c21b825f08d6 0x17a451745ef8b82) (w 0x123c37b85170b7a 0x1bd2371c6ef092e 0x17bc37986e31466 0x102c45983b50c96)) (q (w 0x1bac1b685bf0752 0x1be415886ef0dda 0x27422f7c8670b7f 0x27464cc86e3854e) (w 0x25ba4ebc9670b7d 0x1bec229845d0a2e 0xb842f7843713a2 0x16fc08886e9063a))) (q (q (w 0x25be4eb86eb147e 0x25bc4ebc3270fc5 0x8b4459496f8dde 0x1bbc2f7896f0752) (w 0x8b608886e90b7e 0x16fc47f8a250de9 0x8b437981110dd2 0x2844191422d8df2)) (q (w 0x249c19386250aaa 0x202c2de852b082e 0x123c37b866d0a2e 0x44437486ef045a) (w 0x131c4c045bf8dda 0x123c4b7c22d0bdf 0x27be05181009303 0x28822dfc5bf1301)))) (q (q (q (w 0x155429a832102d2 0xc9c19b86250d86 0x20bc3068417124e 0x1bdc40586130a56) (w 0x44437486e70de2 0xfbc1f8822d096e 0x1bd437782b10cda 0x265c15386228aab)) (q (w 0x155424d81110dd2 0x1bb411685bf087a 0x19b41a286228cdb 0x1ba421e85550936) (w 0x16fc376822d0222 0x19b6181831c8aab 0x277c021828f05ed 0xad43f5404392c6))) (q (q (w 0x105c193896f0086 0x1bc42aa880b105e 0x44437486ab0dce 0x1bbc15883ef07e2) (w 0x22ca021c6ed0b7e 0x1bbc1168555898e 0xa3c25140438086 0x138c253827e8b7f)) (q (w 0x20bc3e78573082e 0x22ce40586150a2e 0x1f844938a490c49 0x211c14882a70646) (w 0x1ba4021822d0dde 0x1bdc26689d70222 0x293a312c22d0dde 0x13344238291054e))))) (q (q (q (q (w 0x10c31284cd067e 0x155411681110dd2 0x17bc312c22d0dde 0x28dc1cf45ef845a) (w 0xbfc240843f0a1a 0x22e420b84dd05a6 0x16ac41787cf0c1a 0x1bc440586150c26)) (q (w 0x1ba437786ab0dce 0x1bac43386f50222 0x131c37d86f30086 0x17bc26689df056a) (w 0xcfc158822d0c4a 0x44437484cd0bde 0xaa41914043845a 0x8b42aa80428563))) (q (q (w 0xdb41d140438dde 0x155605a8102845b 0x10a2f7c36d073d 0x47c084404393a6) (w 0xea43ee80428c4b 0x1ae436b84208d57 0x10c08886e9148a 0x1bec275857b0dee)) (q (w 0x1aae37c86ed0d56 0x10c36bc49b121d 0x10c24d860a8ddb 0xa2c1618a528c17) (w 0x1ae4355860b0de3 0x4443748043148a 0x1ba452286b90836 0x1bea305c0430222)))) (q (q (q (w 0xf3432583cb104e 0x1fd427146ab80e2 0x1bcc22f86ab0deb 0x291435c89970faa) (w 0x1bdc14581110dd2 0x1bec16182cd0752 0x10c30580710796 0x1ba452286b90836)) (q (w 0x106a355c0430222 0x182c03886ab0de2 0x4443748a450d72 0x59c26b460b8086) (w 0x106c423890f0946 0x291435c860b11fe 0x1aae08886e90086 0x1bec4a18a1b0c95))) (q (q (w 0xea435586ed108e 0x291435c860b0836 0x182e08886e90086 0xf2c37d83a91435) (w 0x182c03883cd0c96 0x1ba452286b90836 0x2662021c0430222 0x126c44340718936)) (q (w 0x1bbc27b86e48223 0x1aae05f886e8c17 0x10c37b84f50dc9 0x1bb636b841a8dd3) (w 0x13c437246ef8c16 0x1bbc37d80430de7 0x21d2377c6e90086 0x134443a46f78722))))))))) (q (q (q (q (q (q (q (q (w 0x1f7437986fa8fbb 0x10c30586e90dde 0x126c4e182908087 0x1ba619e890e8c17) (w 0x1bbe19e83431331 0x137a379c4310ff5 0x29c0a947e19102 0x14fc0d447f5805a)) (q (w 0x8f438a48278a0a 0x22e6218848c90cf 0x14224b1c0f50a15 0x2c358496f81ee) (w 0x3e437e4981801a 0x2606003898093a7 0x1a3a4e9c26b13a5 0x9cc3474a1b81f2))) (q (q (w 0x28961f487069443 0x289e37e80f90e0d 0x21aa517c1430cdd 0x5ec22a486b8182) (w 0x28de18082f69467 0x264e14c89931305 0xf6a51ec88b061d 0x10821ebc3d7051a)) (q (w 0x13dc40543db8696 0x22c0cc803e947f 0x2c4081403f810e 0x138c3f2844a8163) (w 0x6360ca818c8fcb 0xa42522c2d70909 0x18c1914a49854e 0x294628a81c8949f)))) (q (q (q (w 0x24ba2a9c5530395 0x219413f492f846e 0x131410a820c90cb 0x28de51b8322841b) (w 0x2192497c4e9125d 0x9cc4414865846e 0x116c0ca818894a7 0x23e40e54a5588a6)) (q (w 0xc0c19048f98a2a 0x268e4d1842c94af 0x3b252cc1a5038d 0x4744414a5b815a) (w 0x1f4e09687d294bb 0x123252fc1050cf5 0x177424241b18362 0x298616684588bbb))) (q (q (w 0x239a531c5f50979 0x24ba473ca5f07f2 0x1b4428492f83b6 0x19da428c8e71106) (w 0x21441f480a30202 0x214652f83f707ea 0xfdc46e48e794ba 0x5bc2b048dd94be)) (q (w 0x24ec1a2876f11f6 0xfa22b0c6eb068e 0x6942b0829113c2 0xc5c44282eb0ee2) (w 0x9b41918325108e 0xb401788dd0cee 0x21441fa888301ae 0x294c37588530176))))) (q (q (q (q (w 0x3743828a5f07ee 0x220c42988051056 0x239c52f83f707ea 0x3760b5893a805f) (w 0x2144017853d0239 0x2322017c3f51106 0x854108453d82e2 0x21460fe84bc8ac3)) (q (w 0xa8229fc53f0a09 0x71a144c2810512 0x7f411248538a2a 0x239e0ee898a91bb) (w 0x23224c5c2e50641 0x116a4f0c2870872 0x6c252ec0290056 0x17d425f431b8636))) (q (q (w 0x2996457829094bf 0x37a42bca5310ad 0x1e2206fc0030012 0x28c0834a5382de) (w 0x19dc1f488f314cf 0x29a605b810691e7 0xfa4523838d099e 0x29b633b8a6b826e)) (q (w 0x23ca47ac2a911e9 0xfd4441802f14da 0xfdc535867a91e7 0xfd4441802f11e6) (w 0x18d4061892e87eb 0x19ec09b81390cb6 0x1c241fa878f03fa 0xc5c44288f307ee)))) (q (q (q (w 0x47c441827104da 0x1152017c857005e 0xc9c4a243f588d6 0x13a4061886490af) (w 0x18cc49081db10cb 0x47c09f813d062e 0x220e1fe8401005e 0x1b1a432c12d10c9)) (q (w 0x108a442c0d301ae 0xbc07680b50d72 0x210e0178843110a 0xbc43288450cb1) (w 0x23ce44183fd1096 0x24be31983db005d 0x220c1fe884b11e6 0x23cc0ed892e91e7))) (q (q (w 0x1cd444183fd1096 0x4b4473488387fa 0x13a433c88431242 0x1e0a421c84b0802) (w 0x2ba479c1fd099a 0x89c11b8659110a 0xab442f88f3135e 0x12bc22e84590632)) (q (w 0x15cc2bb855d1162 0xc5c136891b1086 0x1ae4491863303be 0x13a419383490696) (w 0x5ac1fe8401005e 0x212c441816f123a 0x1b60368610815f 0x2bc18cc421005d)))))) (q (q (q (q (q (w 0x210e1538a60815f 0x2bc42fc13b0cf1 0x2be1fe8401005e 0x100405782710e0d) (w 0x217c01740af87fa 0x108242fc3fd0802 0xbc441c41f0dd2 0xbc4228252910b)) (q (w 0x100413880af1096 0x2be42f884b110a 0x37a129c2c50565 0xaca06fc11d04e2) (w 0x211406f48858586 0xbc057806910be 0x1002057c84b0802 0x2be057891f04e6))) (q (q (w 0xee413f87d111d9 0x12ea06fc4e9047a 0xc0c24647d18852 0x13d40ee88ba9097) (w 0x13c02b862090bf 0x1a5c025862e9177 0xccc25748ed9176 0x13cc197836691e7)) (q (w 0x246e02b852c86cf 0x105a48eca530e11 0x247e279832f147a 0x18aa490c0cf0745) (w 0x4a639b86930252 0xc3a437c0cf10dd 0x7743984923865e 0x24be25484ab065e)))) (q (q (q (w 0x1a4a4a2c4f31299 0x16ca4a6c73100ae 0x1ad22d9c00b000e 0x28f6006800b000e) (w 0x34003800b0b25 0x2c006884094a7 0xab40194a6b800e 0x29be07e82ae94db)) (q (w 0x1cca538c43108b5 0x1152539c73b0532 0x4dc0824a758862 0xcc419d876294ef) (w 0x29ee16d830e94f3 0xdba53ec4290e19 0xe40464a7f85aa 0x2a0e05980fe9503))) (q (q (w 0x107a542c3a9083d 0xd5c1484a87879e 0x7a4529435186a2 0xcbc20a435783da) (w 0x2a2e1c8841a9513 0x774546c45f0955 0x114c16088ac951f 0x294a548c47908aa)) (q (w 0xc32549c1f103e6 0x294a2ccc39f0b32 0x2a5625a849d031e 0x102401784f712b5) (w 0x236e23b88da92b7 0x1faa54bc8750835 0x105c209838905fe 0x145c29085bd01ca))))) (q (q (q (q (w 0xad411b80c30262 0x28b414886990c8a 0x1a7c34a86890936 0x13dc204802f0752) (w 0x24dc25d40e58d1e 0x134413480e48713 0x1b5c34e40e58d26 0xed434c40e581ca)) (q (w 0x4c425a83270fc6 0x2a5c017869d09ee 0x9340cb86930c8a 0x11dc07284e709a2) (w 0xe22072c4d314a6 0x1a3c35081fd114e 0x10dc0c8824708aa 0x1a9c23b848f09ce))) (q (q (w 0x20cc0728691098e 0x2a5a1c4c409005e 0xe2434e852189a2 0x20ce2698a528713) (w 0x24de27283898712 0x184c54cc60d0905 0x229c27b8a9b834a 0xbc34e868d0d26)) (q (w 0x115448783570d42 0x10dc24d84b5152a 0x1a4424786a3098e 0xd5c164807086af) (w 0x134c49b838901ca 0x3961ac829080e3 0x1f521abc1a50905 0x11521c4c2cd0586)))) (q (q (q (w 0xbc42c9493788e6 0x72a507ca0f06f6 0x1ec418988399072 0xb4c47280891176) (w 0x2a541f482f2952b 0x294c0c7817b0d1a 0x85424784970d4a 0x21740b58a0f098a)) (q (w 0xb0415582c701fa 0x284434b8293051a 0x188c218848b1096 0x188e218848b1096) (w 0x71c47681d90111 0x12d43524a0f839a 0x188445d83110666 0x133c52948bb8112))) (q (q (w 0x167445d818f152b 0x6b43468a0f0aa2 0x6e434b829311ca 0xb04311848d0346) (w 0x284442e82c7058a 0x10c44b580fd02d6 0x19141dc881a8aa3 0xd943fa80a301de)) (q (w 0x1a3c0d8820b098a 0x13b40c8817f02f6 0x123c26786a514a6 0x164c218848d0372) (w 0x3f434c885d0aa2 0x25ac16182ab058e 0x284421886a90c46 0x125c54a420b898e))))))) (q (q (q (q (q (q (w 0x82c3ea845b032a 0x125c529420b8862 0x188e17583208aa3 0x26a2346c4e70d51) (w 0x206e09884f7046e 0x1fbe21487ef0c2d 0x22ee39683b90c9d 0x25ae38a83b90c99)) (q (w 0x196a507c2cb08f9 0x1e42508c3b30772 0x28465088667076a 0x2a563b583c30cad) (w 0x1dda54ec3c30c89 0x1e3a508ca11152a 0x106a54ac665076a 0x250c4184a9f864e))) (q (q (w 0xd6c47648318516 0x82c3534aa18692 0xa2c17b87b89547 0x9a413886908f73) (w 0x1884099869c954b 0xcbc38148199032 0x15c3814aa78e22 0x135626a82909553)) (q (w 0x2aae1648305110d 0x4a2556c13f0841 0x3436741299032 0x206620289208d9f) (w 0x260a116c3fd0459 0x1014514492187fe 0x1bc616486f09307 0x28fa4f1c40513c5)))) (q (q (q (w 0xfe41b343fb87f6 0x27860a889e086cf 0x2a3a514c4f31511 0x13b43fb4a3f89da) (w 0x264614589908fef 0x252a2d7c4f30b5d 0x13cc497494b880a 0x14f60a5853c925f)) (q (w 0x1662435c40510d5 0x10144cd45998806 0x17ee44c85fa9337 0x251a4dfc4f1137d) (w 0x101c1b9494789e2 0x1186279846086e7 0x17ba1fbc3f70ff1 0xfe449143fd87fa))) (q (q (w 0x1fe61fc8a288bdf 0x239a48fc3f9123d 0xfe42d748e789ea 0x248e20189928b5f) (w 0x27ea2d4c4030b51 0x156c101499389da 0x140428f805a8407 0x1406214844880b7)) (q (w 0x63601884510319 0x11f2228c2990895 0x5d228fc45501fa 0x27fc23349fb8a82) (w 0x2de1ca80b688cf 0x28a631a83330eb5 0x2a263ce845f0f51 0x1c005800d0b75))))) (q (q (q (q (w 0x29be537845a951f 0x2abe00182ef09f5 0x1e3c3bc822d0ed5 0x2ace16d84869563) (w 0x5d455ac5190a81 0x2ae61b684b8956f 0x1c005800d02b1 0x2af600681529577)) (q (w 0x2afe31f83330ec9 0x2b06170890f0835 0x137a4b5c96b0e09 0xbc41f64ac388be) (w 0x2b161dc822c87db 0x139a26bc5bf09ad 0x12ea2dfc2cb0592 0x77c3104ac78bea))) (q (q (w 0x2ade00e8ab69593 0x27c2565c2990d2d 0x82c35149f18532 0x30c3ed420b8d4e) (w 0x89a3edc23b0772 0x16741894acd83fa 0x343244acf9016 0x171a324c0070016)) (q (w 0x2b46006800b000e 0x556006800702a9 0x3400580070d7d 0x1d7c0b787028d7f) (w 0x2b5607c867895a7 0x17760d285dd1029 0x1df256bc46b1439 0x2fc32b4ad98852)))) (q (q (q (w 0x3e43c14adb819e 0x1bf40d2870e95bb 0x2b86277851295bf 0x199427783c31269) (w 0x1b2a571c02f0f1e 0x2b96005800d000e 0x1c72573c4ef0fc5 0x2ba632786910182)) (q (w 0x2b6c32680c10e09 0x1c3c53d870295d7 0x3400385a094f7 0x342d94aed8016) (w 0x2bbe025861e8b67 0x13aa578c2d30909 0x5bc3d1485390a6 0x3e43514af38e2a))) (q (q (w 0x2bde1a684b495eb 0x2be614c80570625 0x28fa57dc0cf0451 0x137a288c1dd0a22) (w 0x17442244afd8f9e 0x7ee0fd822a8ba3 0x1de257fc4d31135 0x15c3ad4b0181f2)) (q (w 0x2c1602b88aa9607 0x15e2558c5ab1561 0x2142583c1db0096 0x1ec439f485186da) (w 0x13c43d64b0991fa 0x6640fb4b0b89ea 0x1a82045c08b010e 0x26a20ccc65f0246)))))) (q (q (q (q (q (w 0xe441ec41f78472 0xc42586c8af1353 0xbc42464b0f8532 0x2c4e0d481c69623) (w 0x5e24a8c3bf12a1 0x2c560e381c9002a 0xa4258bc01902ed 0x14e458a4b1981fa)) (q (w 0x1f6458a4b1b8a0a 0x141428a83bb0a72 0x69428684eb0b0e 0xcbc4968756962b) (w 0x11c1914b1d864e 0x2c860318610963f 0x120a4fcc04713f1 0x29745374b238bc2))) (q (q (w 0x2c9e0c78a1c964b 0x24da594c32712b9 0x117422a493782f6 0x2cb6037882a9657) (w 0x1002597c35b0969 0x108a598c85d05d6 0xbb45964b338696 0xa4416189bb0ffa)) (q (w 0x250c20f4b2d9322 0x18c433b8b35934e 0x47c09581270ed6 0x23ca59bc1230cae) (w 0x26541be4b3983c2 0xcf44c84b3b898a 0x2cfe06584f8967b 0x1f7a5a0c0ad01c1)))) (q (q (q (w 0xbc26387771422 0x2d1612d89549687 0x2d1e07c83eb0ed1 0x23c25a4c3051285) (w 0x13c45a288f18196 0x1b043b68747005e 0x21741d487de9697 0x2d2c0a18845083e)) (q (w 0x131c3bb887909e2 0x1c7434c87330e0a 0x1dac27b8b429697 0x2d0e3828657046e) (w 0x2d125a6c6b90835 0x1c1432b823715d6 0x210c0ea87fc968b 0x106c59683d90586))) (q (q (w 0x217420086b9148e 0x13343bb84f1168a 0x1c7434c8b43098e 0x1082596c7331696) (w 0x2d0e20f8aab9556 0x2112596cb2d0ced 0xbc42e8b458286 0x2d3e0a18a869697)) (q (w 0x13dc278876b0eee 0x3e41f4876896a3 0x2d4e2fa84bd06ca 0x2d443ba81fd0c26) (w 0x1ccc382871d1696 0x2d2e33b8b2d0d32 0x1c740fe8b2d0ee9 0x2d4c2af4b518e0a))))) (q (q (q (q (w 0x8dc5968775159a 0x1c745a5865715d6 0x2d4434c87330e0a 0x28341e2841e965b) (w 0x2cb61398b2c9697 0x107c210839306a1 0x10841e3835096a3 0x13b45614b53883e)) (q (w 0x2d5e213835696ab 0x112422682bb08d1 0xa4423884e696b3 0x734089822a96b7) (w 0x2d7e07a84f896bb 0x31459f4b618a0a 0x2d8e2168448967f 0x14d45b2c42b0975))) (q (q (w 0x4c4384b678a0a 0x208c1148259039a 0x2da6360876d0e8e 0x1b043b6874710e1) (w 0x2dac369895496d7 0x159c5b4816d0a76 0x21e427b84eb0a2a 0xbc3b587330eee)) (q (w 0x1c743828b2d0dd6 0x1b4e3a3876d0d82 0x237413b825d038d 0x14542b384c70eea) (w 0x13dc017816f09d6 0x29645b348798ed6 0x29660fe822504ee 0x14ec284809b0979)))) (q (q (q (w 0x14542b38a5902da 0x7f430984eb0bea 0x1d1c43c84c70eea 0x13dc01786c10eda) (w 0x1c7439986d30ed6 0x12f659686eb0e0a 0x1122369c0510a11 0x15b41334879933a)) (q (w 0x56e360876d02b6 0x1dca2b6c5cb16c9 0x2d960ee8a59891e 0x1dcc31881451419) (w 0x10825b4c1dd03b6 0x2db609f8b6b86b6 0x2c6621884cd1631 0x1a625b7c35b1349))) (q (q (w 0x1b4c29d4b7195d6 0x10845a4841e96e7 0x2dde1a484b496eb 0x412596cb2d04e9) (w 0x2dee33b8b798276 0x72225ec4bd165a 0x91c2ac480d901a 0x127c51542438486)) (q (w 0xd4c0724247896a 0x251a123c24701cb 0x1ddc32b8a1113ae 0x13dc28b85fd0ae6) (w 0x12fa1a9c02f0ed6 0x17a4546449f8852 0x1baa4ebc4f70a2e 0x1dba596c4bd04de)))))))) (q (q (q (q (q (q (q (w 0x1ddc3b5802f13ae 0x1ccc247877303ba 0x125458c49d7965a 0x133c2ac817f1633) (w 0x104a5bec497097a 0x10ac1dd8a13070a 0xcd419b85cb0b0e 0x145c2de881d0a1a)) (q (w 0x275c21e8b7d0eea 0x11fc247877303ba 0xbc360876d0e8e 0x2cb4399876b09ee) (w 0x9c434c49d78eee 0x2325bfc04b16fb 0x50401c81a10962 0x5ac5bf863103e6))) (q (q (w 0x20540e38677008e 0x13dc2758515034a 0x2dfe25e82450e3a 0xb6c16b83bb07e5) (w 0xc9c3ab8ae115ce 0x137c22e84b515ee 0x9dc29d858d090a 0x2dfc0ec81db0c62)) (q (w 0x694360876d0ab2 0x184c30685170bfa 0x2dfe267871d09ee 0x1dd45c0c42906ad) (w 0x1ddc1a9849d16fe 0xbc309860d0ede 0x2dfe3b584f70e3a 0x207419a83371629)))) (q (q (q (w 0x2dfc3b981dd162b 0x1db43a385170bfa 0xbc25e821d0d82 0x1c743bb876b09ee) (w 0x145458d4b7f8ee2 0x1b043b684eb1707 0x13dc01784bd043a 0x10f438e81a50ed6)) (q (w 0x11b41ac84b4970b 0x2a0a4eac9d506b3 0x5040824a838282 0x2e2624e8558970f) (w 0xd4c4a786771506 0x76c31889d5086e 0x1dc425e8b8503b2 0x17f458a435396fe))) (q (q (w 0x27560ee84f70a2e 0x1dca541c2d3063d 0x275c3b8835313aa 0x1b043b687470eee) (w 0x1ccc25e821d0e3a 0xd4e596876b005e 0x131c3ba84291535 0x1dbc24787710e3a)) (q (w 0x25dc5c449d589ee 0x134c24784c7086e 0x12f43b5802f13aa 0xb0c58e876893ab) (w 0x161c1ea893507de 0x143426883a9145a 0x12b422e833509ce 0x17a424a84ab08c2))))) (q (q (q (q (w 0x1db43a382430a2e 0x1dac27b802f0d82 0x77424b876f097a 0x1162230c9d50ee6) (w 0x28b40bf83d50586 0x134c273855909a2 0x11c44cc49d78486 0x12f424a89d71537)) (q (w 0x1ccc1a98461092e 0x80425d4461965a 0x21340e3853d0403 0x10a430986170bea) (w 0x6943b687470eea 0x7743b784c713af 0x156258ac7710ee6 0x131c21b897709a6))) (q (q (w 0x13dc25e89d5162a 0x156638e802f0ed6 0x266258ec4f70a9d 0x2c740e3816b01fa) (w 0x156426384370942 0x11843b881a5162a 0xd4c4ea877303ba 0x13dc017871d165a)) (q (w 0x139a1a9c7330ed6 0x1186124847107a2 0x10a4309860d090d 0xd4c0958b7c8ab3) (w 0xd4e399876b097a 0x275638e82eb168d 0x12f258acb470e39 0x8241844b1d84de)))) (q (q (q (w 0x1ddc27886da8613 0x50c5a14b2d8e66 0x8f433b8657168f 0x19da5bfc4f104fe) (w 0x18c41ad8421028a 0x2dfc0ee81db0ee6 0x1ddc58e86eb165a 0x1a62596c3530e66)) (q (w 0x1da438e80f916f6 0xb4c58a4b7b86a6 0x1d5c1938057061e 0x24a448789d50836) (w 0x9bc37582710d32 0x2bc41f54757897a 0x1dc458ac1a513ab 0x2dec13786eb0eae))) (q (q (w 0xd4c38e88890bb6 0x106a3abc4bd165a 0x125448782910b7e 0x2dee13f823509a2) (w 0x2d945bd84f514b1 0xd4c399826f0dd6 0x90c4474a59897a 0x90e24d849d121e)) (q (w 0x12ac25682bd08cd 0x90c5b4877313ae 0x1db4263867709a2 0x17a426c87330d82) (w 0x12f413786eb06a6 0x15cc52c87710e3a 0x1dca3abcb2d0eae 0x2cb43ab84f50486)))))) (q (q (q (q (q (w 0x90e1a98733097a 0x13c422f868b1519 0x1d5e16d88e08d17 0x12f44ebc2710801) (w 0x1f3c4a34a598486 0x2cb62f285df0af6 0x20544fcc9f90909 0x2dfc2b985490bb6)) (q (w 0x76458645db834a 0xd2446a89430bb6 0x12f438e827110ba 0xd4c3bb82430e66) (w 0x1dc424d8b1d0dd6 0x50c33b4b0d891e 0x144411e8657108a 0x24b44ed8a488a23))) (q (q (w 0x106c2ed8771092a 0x15dc45884ad064e 0x1c74288876f16fe 0x29643bb824309d2) (w 0x2c343b981dd06a6 0x144658e86eb0e66 0x14442edc27110b9 0x2d32288c243097a)) (q (w 0x276e48786eb89a2 0x10dc4e84b0d967a 0x2c3447f84c7108e 0x144452c827110ba) (w 0x90e1a984bd0486 0x2d4a1a9c90f083d 0x4ec3db4511828e 0x12f459b8b7c94b3)))) (q (q (q (w 0x722121c7330486 0x8e43374b0d809e 0x8162ad8204963b 0x11622adc1db11d5) (w 0x11bc57b4b538526 0xa0414283a696cb 0x53c04c820496d3 0x2dee14c88de840b)) (q (w 0x139a000c0530001 0x14b223dc29108f6 0x2df63498043129a 0x1c425bfc91b0ce9) (w 0x18f25c2c70d08d6 0x29e653c862f065e 0x25ba5c4c47308b1 0x1342964b8b80a2))) (q (q (w 0x11dc0f984b4971b 0x2aa43474b8f869a 0x235c433864c9553 0x235c482865090cf) (w 0x2bac0618644920b 0x30402b81149723 0x55600581549727 0x21ca2f6c5ed095d)) (q (w 0x162c151487382de 0x2e5e14983fc972b 0x16ac5ccc3e10745 0x189a5cdc80b126a) (w 0x27ca5cec6410472 0x25924f9c0450916 0x13c315496583ba 0x7744a64b9f8e62))))) (q (q (q (q (w 0x1dac27b87329743 0x2e8e19487ea8ed7 0x2e9606480d11191 0x2c3a56acad50ce1) (w 0x1a4a41cc16f1072 0x9925d3c73501f2 0x1c825d4c7230d66 0x10ec26e4bab9602)) (q (w 0x2ebe07c8734975b 0x1c5a5d8c25d0391 0x11ac2734ba7974e 0x1da406787069767) (w 0x218e4318afa8ed3 0xa8a5dac0350109 0x218c13f4bb78572 0x992431c12b09ee))) (q (q (w 0x29b2360c76d0d82 0xd406c8063030e 0x2d445783d294db 0x2ee610a86ce87a7) (w 0x1e125ddc0b301d1 0x23643d44bbd81f2 0x2d8e29a8b6291b3 0x29025dfc46f0969)) (q (w 0x1b541324a41848a 0x9925e0c2570f2e 0x32c5b04bc38f32 0x2f1e05980ec978b) (w 0x7da5e4c0f91751 0x2d925e5c4f103ba 0x11e457b4b6583e6 0x14e40bc447983e6)))) (q (q (q (w 0x23141154bcd8a0a 0x10cc0c38158918b 0x11460b78450979f 0x13dc11c83b309c5) (w 0x2f4e14c844c97a3 0x1d9a58ecb1d0d0d 0x2a3a5eac7030472 0x3b25ebc9810472)) (q (w 0x16da1e4c3c9016a 0x2f660058007001a 0x2f6e0fe836d097d 0x1dec36287490fd5) (w 0x1aee0c986ba97bb 0x1422128c25101e1 0x16544a24bdf81f6 0xadc3f545958526))) (q (q (w 0x2f8e07c871697c3 0x118c26e4207840e 0x2e5e1d48b9688c7 0x14025f2c10d0459) (w 0xecc3ef4be782de 0x2fae57a872697d3 0x1cb25f6c0f90d2d 0x2b0e39287291586)) (q (w 0x2fbe39681a50f51 0x1e92564cac90d49 0x1a425f8c729034a 0x15aa5f9c71b00ae) (w 0x2fac3bf456b8346 0x2fd65c0867e97d7 0x19425fbcbbd0e59 0x19125fcc12b024a))))))) (q (q (q (q (q (q (w 0x19125fdc12b0262 0x3045cd4bfd81f2 0x1c3634b9b876a 0x1ca25ffc00d0016) (w 0xa643cf4c0181f2 0x301607c87809807 0xf0c3964c078e52 0x302e07c87589813)) (q (w 0x2f8c39a4c0d8e36 0x3026604864e981f 0x1f8a608c8e5155d 0x2fb43ac4c13865e) (w 0x15c48f4bed8e36 0x6be0d7848c923f 0x2af260ac0f90ef9 0x2fca55ec00b000e))) (q (q (w 0x302e08a80571816 0x3fa60bc45f0de9 0xc40c540ff8426 0x17b622f85ec8427) (w 0x115260cc53d10a5 0x1dca60dc17f0336 0x1c7260ec663076a 0x1d9a60fc64f076a)) (q (w 0x2c22610c641009e 0x8745c84b09837a 0x2c3e2018b0e9723 0x2be259cc4f51671) (w 0x101c5824af98806 0x202627a8808960b 0x2a321fcc3f912a1 0x10ec233495189da)))) (q (q (q (w 0x69e0a681a688cf 0x2cd2437c40510dd 0x100c5c94a8d8282 0x2c1e0938b06966b) (w 0x21c22ffc4ef0bfd 0x101c48d4871829e 0xffe1ff8ace880f 0x25921fcc4ef07f1)) (q (w 0x13c42ad491b89ea 0x7de27881f68ab7 0x27c2123c1f1048d 0xcc418749658806) (w 0xdfc1478a1693e3 0x6e40aa4acf87d2 0x2fd65fa86809727 0x6ca26ac49b09a9))) (q (q (w 0x2b2c35041b3836e 0x2b2e45d871c836f 0x308e20f83c71419 0x1f625b4cb690e8d) (w 0x1c822f5c9510bd6 0x21aa38ec71d0766 0x11044294c25809a 0x205e40b86a2984f)) (q (w 0x1eb43b983b30f19 0x30ae38e872c9853 0x2c3a616c04f1029 0x2fec3494c2f865e) (w 0x2e840e64bfb97f2 0x4c43274ba1838e 0x1745574c318e2e 0x30d640287309867))))) (q (q (q (q (w 0x28fa16ec2dd095d 0x1f0c61bc5170bd2 0x9a41388043174e 0x30d66098c348f87) (w 0x30d461cc3b30485 0x30de61b8042986b 0xb4c176891f0ebd 0x30dc3508c3907d6)) (q (w 0x10c13887c3186a 0x41433447c384d2 0x19ca48fc12b04e2 0x47c48f811f020a) (w 0x30e43fb47c38f86 0x3a248fc2690e76 0x2042074c0ad0282 0x20463be872504e2))) (q (q (w 0x40c11e81410cbd 0x15cc33f87e71012 0xfa4051851715ce 0x30dc2d088111872) (w 0x10c48f87c304d2 0x204613885928fcf 0x9c45fd88030cd1 0x1f9c095811f1022)) (q (w 0xc4a3e1c7c3123e 0x121c02b81cd088a 0xbb43d28bf10ec6 0x301c1f582d305e2) (w 0x145430682710d4a 0x202c27586130b3a 0x1f0c3cf82690086 0x1e0413887f08fcf)))) (q (q (q (w 0x2fc42ac47f18e52 0xa4c3b1892d0f4a 0x90c3d5839f15f2 0xfa4169836506f6) (w 0x1674573832707d6 0x1a94614880b0b56 0x16dc20487f104e2 0x204652387aa8fe3)) (q (w 0x9a402187e70fe1 0x1a923f3c7c30f3e 0x1f9c09587f184e2 0x2c423e1c7c30e7e) (w 0x3345af41ad835a 0x19cc09586688fcf 0x1cc40958696923f 0x1cec09586a09623))) (q (q (w 0x21040958592986b 0x1f0e13787c2986f 0x214a3e4c2710f91 0x23643d98487088a) (w 0xbb417887670f52 0x18343e483eb05a6 0x77440586130b3a 0xbc63a187ad0df6)) (q (w 0x1e8a222c2711025 0xbc63e1826905e2 0x1562222c4450e59 0x1d9c17587a911b2) (w 0xb4c3d787771312 0x11143c283eb148e 0xbc42dd880b0b3a 0x1f0c3d187ad04d2)))))) (q (q (q (q (q (w 0x1b6c12a42f184de 0x53c0a884be888b 0x10602280408db7 0x1cf2022c36d093d) (w 0x127e39d87410fde 0x1b0a37dcb990485 0x33406384f908c6 0x2eb438c86b3154a)) (q (w 0x6941f1848488c7 0x184c306846315ea 0xfc41f786150f9e 0x1f0413883b3126a) (w 0x16ac49a86fb04e2 0x10c121880b0766 0xbc2231c26f04d2 0xff2231c463091e))) (q (q (w 0x19b44cb46fb97c2 0x1dde14789de8cdb 0x10a3e0c4290905 0x9dc61347c384de) (w 0xecc5f484dd06ae 0x184c30685170bfa 0x1c7c247877f034a 0x1df439a82430f86)) (q (w 0x118e134846305e2 0x123c30689f70e79 0x1f0e39d87410c26 0x1cf23e4c8ad0315) (w 0xb1c07748139702 0x29cc3984af58586 0x1f2421782329733 0xe8c05d87df046a)))) (q (q (q (w 0x9a440585ab0486 0x1f8c19383e906ca 0x118c13482430766 0xc72217c26f05e2) (w 0x2bd41594463867e 0x3ec13d8c188567 0x1a5434d86a3034a 0x2e9c0958691091e)) (q (w 0x17f412183b3175a 0x9c41788c350a2e 0x1f260218269085e 0x2bd61a682ed0639) (w 0x1a5a5f0c2931732 0x2bd6149829915ea 0x1f0e17887c30f91 0x1a9c24789f70d45))) (q (q (w 0x1f0c09586130c1a 0x1f241388c3505e2 0x2f841cf47c3885e 0x27de12186150b4e) (w 0x27dc0958af50c31 0xfa41b282430766 0x186661a84090252 0x8244fbc0d51415)) (q (w 0x9a430c8c3706f6 0x247c5fd82f10f86 0x9bc21787c904e2 0x18661a68322885f) (w 0x1f0e32081390d0d 0x1bae42e86eb005d 0x19d23e4c41f005d 0x10143b84a0b8806))))) (q (q (q (q (w 0xb8448747718d46 0xbc56083ea95eb 0x1bae48786ea9583 0x9c4017885d167a) (w 0xab44d88458967b 0x217459e89b1830e 0x191259ec9d704e2 0xbc08f814301be)) (q (w 0xab421a4be1880a 0xc17588e30362 0xea411e882497d3 0xe2c1bf48258c8a) (w 0x309e4a386449833 0x15ec3e783a91286 0x17942ef88d5023e 0x2f8455587c88bbf))) (q (q (w 0x228c01786a10cd2 0x2aae20286a503ba 0x10dc61dc4cd0d71 0x61c156845b0c22) (w 0x217459e802f1556 0x90c137889f062e 0x177c2424aab84e2 0xd2416982e10842)) (q (w 0x21740178aab12be 0x69418b8b3d1146 0x9c4137889f0ee2 0x177e1218405154a) (w 0xbc2618be11391 0xb4c59449c9862e 0x109c22e8487095e 0x27243508a5d08b2)))) (q (q (q (w 0x18c014840509d2 0x47c61349c98056 0xb8421083a91286 0x1a944af834911aa) (w 0x15cc2f486691392 0x15342a4860d0f9e 0x18840ed88170a96 0x6942ef804700c6)) (q (w 0x228c42e802f0ee2 0x9bc44f8317167a 0x90c2028aa504e2 0x152e138885d11fe) (w 0x17344b8839b0bd5 0x106c19384c30bd2 0x37c32281471286 0xc5c202802f023e))) (q (q (w 0xe6e134854a81bf 0x275a2a5c1230ca9 0x20142c9439b8736 0xe6c1348243080a) (w 0x176c13884330612 0xba2e6c5db11fe 0x17344eb45df8836 0x20ac20285928b9b)) (q (w 0x1dbc20286a08bd7 0x1dcc20286a48edf 0x2dd441287c89057 0x13a4451845f01be) (w 0x1004017885d108e 0x101444f831703ba 0x90c20288a70dd6 0x2174423826904de)))))))))) (q (q (q (q (w 0x1dbc200802f0b9a 0x217420088ff1056 0x17360b388e881bf 0x211c2e688ff0945) (w 0x37e13880de8dd7 0x17ac17689bb11a9 0x37c01783490736 0x2cb41ab47c98802)) (q (w 0x10145528645114e 0x9a444f83170486 0x47c46a83a904de 0x1dc401783490842) (w 0x123c45184330612 0x1dbc46a890f1286 0x37c01783491322 0x176c13887c90802))) (q (q (w 0x1bac523840081bf 0x21741cd88050bd6 0x176e017841b0802 0x176c3e4c847121d) (w 0x2174200802f0836 0x191459684848bb7 0xb843b88943034a 0xfac55282d31662)) (q (w 0xc5c121889f080a 0x100413488a304de 0x47c42e88d50752 0x1dc601785db0842) (w 0x204137880500e5 0x243c18184b50642 0x2354210877108d6 0x37c42e84010736)))) (q (q (q (w 0xe6e138802f0bb6 0x21722edc7450fd5 0x1dc61cd802f0692 0xfaa06ec0dd06c1) (w 0x10dc4cc87fb062a 0xcf41a180df0ee2 0x1004017839b10ba 0x217420086b90d5a)) (q (w 0x1ae206fc02f0736 0x217406f84011256 0x37e138839b005e 0x37c34784050e09) (w 0x2040e888a0867b 0x1416188af0646 0xfa41c5837f07b2 0x250c48786eb0842))) (q (q (w 0x106c017885d108e 0x1014310439b805e 0x263c35c44058c62 0x2174017839b0c63) (w 0x8e418b439b8802 0x291c2f546eb867a 0xb0c42187fd0052 0xe6c42e880507b2)) (q (w 0x106c1cd892b0ee3 0x213c44f47eb805e 0x7440238317080a 0xb0c45787fd0102) (w 0x1fac3b783910522 0x21741f582e11286 0x1bac08f841b067a 0x1fae451802f0842))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,222853085791537283609869303823),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(15,130868802688602808906743815),(23,1835103),(31,7674741838960152158350),(32,114363102224523),(33,11677712430),(34,111829881547431942942285874),(45,193138595101796551330933891078),(54,1040445877024710791),(56,1121528809910419486),(69,72543223806133317556904078),(78,111838108831314865575084116),(87,14630510679),(88,99516541018259),(91,98966248267922),(110,72544072514005389804699687),(111,1499231),(114,132505379938449),(116,55616380669045303061651592),(126,127008761258150),(127,99517816111261),(136,16175014088),(148,123155906691105),(151,106389641527148872540037137),(169,91819019944070),(170,98967590625448),(171,98416089710726),(172,124804368777350),(173,704576),(174,92918531571846),(175,95117554827398),(176,99515601338502),(180,194621209362531),(186,1324087980348203014),(187,1324114368627269638),(188,1324114369164140550),(196,819750800968704134),(197,1035923583082487942),(198,128106460790951),(204,8486213926217247629345),(211,54979474079787),(212,163834346553387),(214,1058470171944280203),(215,1058470170803527819),(216,8670987639222433071242),(217,1053939631262097546),(218,1053944578930204810),(219,8486430102296889712670),(241,4132521059414798778384),(251,4464535439940503601184),(253,11437247068317056942099),(256,1666395090622832659),(257,19949416089176351397003270),(258,513446645296685062),(259,8965941876967049003039),(261,1040418382992457758),(262,8966135548799832473746),(263,1089971177462849682),(264,1089973376486105234),(265,1035937327380496551),(278,12618090910408166268950),(289,1523798),(291,1121528812594897041),(296,5030572426815351926442546225660040),(297,128108541304966),(298,96718788228417968880746513),(303,75264192600716640590872729),(306,6711361570),(324,247614002861602096447494873094),(336,12027664488512367419398),(337,12027736546106405347334),(338,12027736550504451858438),(344,936862535436583047),(345,69520577260728968090386566),(366,2596428235151942711924782415609888),(367,1486246157188956235),(376,614090803521052000414520320094),(381,86321931649169),(388,1094498968963309715),(395,778304),(396,13959954527),(397,581900130410785320858819879050),(414,10603978806),(415,132505379938511),(423,2028466290842674116885172300537862),(424,123709286916241),(425,136904298823840),(426,1765467132109578246),(427,1630361895557357615),(428,1085494517279621265),(433,72543814295617704243101838),(435,4169432588351825371168),(439,247615514129579597174357114886),(441,31243321878943707634555287773012210295862385197087),(442,12470512453668838203410),(452,1094503917571219657),(457,119311307112605),(461,16241639519),(484,75263491412736369298186390),(489,614091105531299120666320773269),(491,136354476007576),(493,123708950970513),(502,129207314825355),(506,1121528813870399654),(507,12618009843415447429145),(508,12987052816778052313120),(509,235301998436383),(510,12618090910408166268998),(511,4722776353871411855374),(512,14631026783),(514,86871083048976),(515,4722722293080878473238),(518,1286177),(533,194620672491619),(534,194621209395299),(535,614087779472288341232139903070),(537,15705358563),(538,16242229475),(539,16242262243),(546,38689094508318756245340177),(552,108202698242195238399959087),(560,1121523314298642585),(561,1085484072322023622),(562,1621357445551800392),(563,540489686490611746),(564,1621361844068098120),(572,1085481323140030609),(573,9187451442788792991913),(591,599233709660650295198338252838),(606,12483739734),(609,111227595520068409375907920),(618,16174874805),(619,9150675063626861543596),(621,911162559004888571988586995760),(629,28992077918),(636,1751936541212688390),(637,1035941727305842822),(638,1769950939722170374),(639,6862832853051513225232),(640,13208386729564038815782),(641,11142297321521979711530),(642,26039058466),(643,4206308040657774854162),(644,1823994135250616326),(645,1842008533760098310),(646,27448344610),(647,3449143),(648,15100747921),(649,4722803383716721328160),(650,3547439),(651,27717009502),(652,26374602786),(653,3186959),(655,9150666051479267508390),(656,136905372737752),(657,15200693613226860347424),(658,3383583),(661,3514655),(662,4722789838828884639758),(664,3318049),(665,26643038242),(666,3187043),(667,3187015),(668,3186983),(669,27112800290),(670,3800479675433942835218),(671,20066369570),(674,3219805),(676,3383599),(677,7600743148397011410975),(679,20335034462),(680,1058444879754149918),(681,316946806048744545341571121166),(682,117108727062681),(684,38689869460746878073782314),(685,96718529974000387191210001),(686,3383607),(688,133053390676114),(691,3547447),(693,51686301663959008443490318),(694,15054209559238154174514),(696,80273610948675),(700,2596381181641910286021285139103758),(701,3547457),(702,30226576990133590396829762),(703,247613398103517356855681761286),(704,3318087),(705,3318091),(706,14942313105852063088706),(707,15052993570294320398402),(708,3318099),(710,3318109),(712,113808983597127),(713,711649014735487006),(714,111229698818183582588723271),(715,3023183),(716,26599578134329822517215302),(717,3481935),(718,3514703),(720,1035908187906162790),(722,3383639),(723,3449175),(724,34760565381073157921366095),(725,3514711),(727,508960090381549647),(728,3514715),(729,1089970077414260850),(730,133605361287368),(731,1080944184179867760),(733,1116972981198831736),(735,136903225057464),(736,1121523315305160857),(737,11437373169657520209951),(739,1053922586415644778),(740,14906635606648477761618),(742,136355683967149),(743,3449191),(744,1400676665629884454),(749,62263369437313399161159714),(750,3947936530585084092430),(751,14497218655),(752,3481963),(753,2974049),(755,4722762847470307696671),(757,711649014735487071),(758,38690090848697360352673840),(759,12322934001327489499150),(760,2810167),(762,3416435),(763,517972787597033546),(765,74962256262170965898117152),(767,36573585135079581041492000),(768,1013426478417297472),(772,127006881923177),(773,132505849766088),(774,3416427),(775,279804675603033005059975168034),(776,1040445877024571527),(777,27918336094),(778,28186771550),(779,28455207006),(780,1085481322938507406),(781,14698586259),(785,1058466322915647630),(786,10537304097),(792,123709756678351),(804,810742502202212376),(822,1053962173532463302),(837,13873608934620492783681),(838,8560262128886417915934),(853,232749654376493142173167067150),(854,129207314849999),(856,819735405792378934),(858,837749804301860922),(860,123709286916303),(861,126455515504777),(863,927840490828922958),(864,704570),(865,14315123807345938333762),(867,981864992377716826),(869,1008886590141939808),(871,98968060395688),(873,122406174417886809864421391),(875,136905372737753),(877,203417369329699),(879,136905372606671),(881,1121523315976560841),(884,1121520016837714127),(885,86869539545145),(886,136905372737744),(887,136904298864847),(888,1085487371528036553),(889,74962367014719950362837190),(890,4722911475605470642232),(891,132506252419281),(893,465525387628749518235464580135478538813474),(910,1008908579233275962),(939,13355924644558925160495),(948,981884780364947479),(949,15033442390),(951,126454441230431),(952,614088083032282663147564892255),(955,16174915784),(984,95667176218673),(985,12322934001327489499206),(986,196819561537571),(987,15101288608),(988,8634058125027780444298),(989,4132543606553617956898),(990,11142049619144025038865),(991,1035947773545725983),(992,1630366294208208938),(993,1116981228945211408),(994,16926990832651539683917838),(995,9150621011627119288416),(996,1121520016971997391),(997,1058459725644046478),(998,2941215),(999,3449209),(1000,1666395091227172914),(1001,96718234961208694821560337),(1002,1094503917638443206),(1003,12986944725439260139551),(1004,1693419987928932440),(1005,38690090808156164995727385),(1006,136905372737745),(1007,576527279065858104),(1008,931005871208383144263898955872),(1009,4722803383716452892704),(1010,316949223900487379383126261798),(1011,117571245988261525983584279),(1012,8855148803293056737310),(1013,9150670548480617070687),(1014,3481959),(1015,38689869460746878073749542),(1016,131953677172766),(1017,1080983769819889776),(1018,116009685147786),(1019,544997684231782488),(1020,12987016787981905813536),(1022,977397681265098894),(1023,711635265403674654),(1024,116562259992721),(1025,87971467567251),(1026,14698537099),(1027,3547423),(1028,11806425149669892284448),(1029,28723642462),(1030,1292559484488859662),(1031,114363101986887),(1032,1080984316958097520),(1033,109416420269321022672953391),(1034,11142315338119512449038),(1035,747786512751789650465547075598),(1036,12617969311018801094687),(1037,3579091724402445123609),(1038,8356652372349728772538716756770848),(1039,1094477525801844870),(1040,1013423728900579470),(1041,11437526296992653131814),(1043,477436539975327778),(1044,725165861937872960),(1045,131951999451231),(1046,55314591967526261657600136),(1047,3514721),(1048,1085491218744606873),(1049,1121490876490825758),(1050,123155906568222),(1051,123155503915032),(1052,2089320948200596116642836349575182),(1053,13208413754460270542886),(1054,123157785616442),(1055,123159933100122),(1056,80273610948672),(1057,1040450824827379878),(1058,123708950970521),(1059,14698537165),(1060,8302016705859263610958),(1061,129207784546474),(1062,3481903),(1064,13651108578535833821239),(1065,4722789847626051567654),(1066,1914056233065988110),(1067,132502963167313),(1068,1013426478418354376),(1069,20106865603576428544311360689992245262),(1070,13825720415),(1071,4169432570756887560206),(1072,1697887849535553558),(1073,240186664156269352916145717279),(1074,235234903999123324367959957521),(1075,1116992773347090489),(1076,2810143),(1077,26599578080260235488075790),(1078,70730646931628794983317704),(1079,26296202859679909463449614),(1080,3689646084756601200646),(1081,38689426680315922522431502),(1082,132506252378321),(1083,1544761063621574670),(1084,886399526425369468378483572770),(1085,1116992769656299574),(1086,1117015865104736310),(1087,2892119),(1088,1117015865104793657),(1089,136904298848416),(1090,126458401448070),(1091,14564294856),(1092,3383631),(1093,2892111),(1094,136350046101534),(1095,1121528813467664568),(1096,136348099592257),(1097,16644055153),(1098,8301989706252201885760),(1099,2744607),(1100,136355549806721),(1101,16644833409),(1102,1085494517078286505),(1103,95668115595310),(1104,62871780463815627174445190),(1105,136350046027871),(1106,8633787858466026315806),(1107,8929278060856559296542),(1108,8634085096041432768608),(1109,232747236229651964539936358414),(1110,132505111175335),(1111,132505715417264),(1112,3481969),(1113,2596448044912654372142095438118944),(1114,72846304000435343800713352),(1115,1040455772629557383),(1116,1094503917571096746),(1117,9150422813659485626426),(1118,3449203),(1119,136351858475181),(1120,833263249520951440),(1121,113812742193233),(1122,16624574905800796888285198),(1123,15101141152),(1124,450396248902615046),(1125,1693419986854797337),(1126,11142315338119445266446),(1127,1117021357562339383),(1128,113259362115600),(1129,936862532081139847),(1130,132506252411087),(1131,1116976274834137143),(1132,9150639005139001606187),(1133,1121528812326559913),(1134,11437499272096421175334),(1135,13208332681418425950255),(1136,1630361893946744879),(1137,1058466322848465038),(1138,129207784038539),(1139,96718234826095207838384153),(1141,96718788480624496352821280),(1142,927828394320977935),(1143,13651108582383788974135),(1144,3689646082556168495127),(1145,111225898279992691517685777),(1146,1085481323139809415),(1147,113261375381550),(1148,8782530966338335751312251983904782),(1149,1080959577744744497),(1150,1080943079768596527),(1151,15772377295),(1152,13556727872),(1153,1053968764360220736),(1154,136349642858551),(1155,1855553422804779056),(1156,1040445877025054862),(1157,13872528070708178649113),(1158,123709018071197),(1159,136904298930380),(1160,119311240364231),(1161,136903694680169),(1162,136903694032953),(1163,233653402157098),(1164,131955220676703),(1165,13577312598339738935343),(1166,8486511180284925698087),(1167,86871888371745),(1168,103367400792108542938767439),(1169,284757342233196325944452268046),(1170,6937391252185562137352696987500616),(1171,106389641527148872540094481),(1172,15772377293),(1173,16309248213),(1174,1058466322915647686),(1175,13577731441902855397423),(1176,6715263390866586460175),(1177,6715398548333900587023),(1178,4722803383716721393696),(1179,1121523315976298665),(1180,2028466290842563422906634303979526),(1181,127007620407462),(1182,916185041101089603360561643579),(1183,1121528813870252208),(1184,316941969755201819257287737366),(1185,123709622419609),(1186,1657386792259428431),(1187,7626978365443625745080110658355225),(1188,62871780463815627778539664),(1189,36573216146123571549315086),(1190,927828388952268815),(1191,1085494518957400233),(1192,1657391190909968432),(1193,1035925232752582790),(1194,4722789852024635015190),(1195,38690090763120168722120729),(1196,3724368744495445259213762556098501381221564482),(1197,436899747295928345),(1198,114363102478471),(1199,1085491219147604103),(1200,136903896195272),(1201,15089733922307694649350),(1202,3813882065134531181969828853543102339344777250),(1203,1794131),(1204,15772319944),(1205,1116992773347287094),(1206,15101264077),(1207,14942272563556993196038),(1208,13208413754460270772294),(1209,1794253),(1210,1121523315976634537),(1211,1121523315976364201),(1212,1044962122311254216),(1213,1044962121035997319),(1214,9187564043226314383566),(1215,936862535235461255),(1216,819754099772031030),(1217,12618090908207934595091),(1218,8892384605701536342214),(1219,9150666051479267909830),(1220,100949475365906288218857546),(1221,936862535705018507),(1222,450396249506594822),(1223,1794261),(1224,1035948324778795213),(1225,1657391190909968464),(1226,133605831123122),(1227,8634058125577939419334),(1228,16711778504),(1229,1012721393541574235948188950542),(1230,513468638348206114),(1231,2028456387322359838346025126608914),(1232,1914100217960595504),(1233,34458297014653207179313158),(1234,123709018054801),(1235,123708816728209),(1236,136354006106264),(1237,1526756559844163590),(1238,810743601982406702),(1239,87971601694743),(1240,9187519000631695564935),(1241,91819019985034),(1242,16617195862012337906097615151594356742),(1243,2028466291749552967052931537059858),(1244,203424885792850),(1245,1035947225267167434),(1246,32040297801471359153487878),(1247,1544801198547673144),(1248,14698512584),(1249,14698619093),(1250,1794123),(1251,114363101405199),(1253,252563344724350999822212415494),(1254,14698561611),(1255,14697521227),(1256,1121523315976560844),(1257,819751345556209695),(1258,199026302345258),(1260,931039717589282763353918996552),(1261,136904298848460),(1262,30226318681666765529079842),(1263,16174973128),(1264,6643924998),(1265,10551929453568162258958),(1266,12148015261),(1267,1044962120432017577),(1268,1121523865061089449),(1269,12322848430735546228806),(1270,67963555842068352477073370509482319890),(1271,116009215434899),(1272,100948885029553636389298190),(1273,13826089131),(1274,199026302345314),(1275,7748456767556892696723),(1276,13356379571894842900495),(1277,1765440743830511622),(1278,1630361895557636173),(1279,24227119138),(1280,203424348921954),(1281,1666452266368720999),(1282,896376794978248666954993557602),(1283,15772377227),(1284,70124486732194071539032209),(1285,113260167422039),(1286,132506252378272),(1287,1117024664621293736),(1288,136354475475033),(1289,576523980799459410),(1290,1044962122311344334),(1291,1053962723154034826),(1292,8929278094398979686604),(1293,819741999707414582),(1294,8560329705972183711912),(1295,1666452266368647218),(1296,100067302621214),(1297,229262872109154),(1298,115460935467062),(1299,981886985562406943),(1300,8265069165717538734161),(1301,1121528814004502732),(1302,136903761952921),(1303,1013409982522269750),(1304,1058462474557808840),(1305,1044962122311000233),(1306,9187564043226314375342),(1307,70730204160228680669446282),(1308,8929278094398577017033),(1309,2332724718724998253256492586385414),(1310,837768498281513018),(1311,13577348635934461534255),(1312,65288746528717261354746001),(1313,75263602025646816876478609),(1314,1630361894282436650),(1315,16309248147),(1316,1040448076048335047),(1317,1058460275534569670),(1318,136354476007629),(1319,936862535235281031),(1320,1950085030084952078),(1321,810742502202261534),(1322,8523413684433464967302),(1323,114363102503054),(1324,123709756268701),(1325,65288783381671362860073107),(1326,127008760782983),(1327,1878064273109434418),(1328,1040450824424702118),(1329,229255892582450),(1330,1085486821436653744),(1331,14161256595),(1332,954862087586381970),(1333,98967590600768),(1334,8523328107792261324935),(1335,1040455772562309254),(1336,1094503917571063974),(1337,126449139376192),(1338,1094503917638443174),(1339,10671595673),(1340,1080977169931051089),(1341,6774904225824438227951665614864398),(1342,8486321992267675230262),(1343,2028466291749516073564784185065478),(1344,62870636635070971071570062),(1345,936862535235256395),(1346,15100805209),(1347,136904298463385),(1348,9150639029324163661929),(1349,15101239504),(1350,123705595469969),(1351,1116991675178483832),(1352,1085494518957547689),(1353,8892141388778314014750),(1354,8929233021562488823895),(1355,132506252411092),(1356,229255355842602),(1357,136904835915980),(1358,5829855740962542395422),(1359,15101263953),(1360,8892344068353730928655),(1361,1058472916629209118),(1362,12281397278),(1363,8855364996965891448886),(1364,7600878300365559554063),(1366,123709018071185),(1367,1058472370161959051),(1368,129666223386726824151810070),(1369,13355924648408021327914),(1370,19797934114),(1371,3689668600005354905634),(1372,1666395090623094871),(1373,124806650757288),(1374,98967590600871),(1375,8929151952371149840465),(1376,1121516717698834527),(1377,931005871798895159291024982072),(1378,103367622207080622914215958),(1379,229255892713522),(1380,8855148803289835233310),(1381,1116994972370542650),(1382,11437499272096421175318),(1383,8929278094398576541834),(1384,1053941280395296874),(1385,8486430115490425069607),(1386,119859250954271),(1387,75264524642109965081100456),(1388,8486484121854260568154),(1389,83566574952471),(1390,1089990964241981471),(1391,8633913996085943459883),(1392,4464548966684787605536),(1393,73148276912643758413807648),(1394,1008905284121591904),(1395,4464548966684519170080),(1396,837756402310529047),(1397,100065758928919),(1398,1035926881885814886),(1399,702640709861367823),(1400,199025228603434),(1401,9150620988537844391975),(1402,9187491979034602627275),(1403,1085495067438088337),(1404,100949106358957323512569887),(1405,11437373169657520111647),(1406,1896085819988181048),(1407,15033868417),(1408,1008926169741352991),(1409,8265069139324829949967),(1410,23878056036510077672480790),(1411,316941062212147251161759662097),(1412,131951059410991),(1413,136355549028417),(1414,11142189231282564972561),(1415,12322888959833724805134),(1416,927828391167115297),(1417,91284894117785883143168038),(1418,1630423468812492847),(1419,1324114368627269655),(1420,133606435250342),(1421,747746615026361894596247896098),(1422,1116992773615525945),(1423,114363102445583),(1424,1040445877024596103),(1425,233653402353706),(1426,1040455772562309263),(1427,70126220951324129169359015),(1429,127008760971369),(1431,1085495068646047889),(1433,1013428677307007121),(1434,86441406191725022686732313),(1435,47283362340895),(1436,13577312602188029632529),(1437,1094498968896159890),(1439,14351864157160289329175),(1440,55011954670742183938793606),(1441,1843360),(1442,123708950945945),(1443,15100780697),(1444,123709622460569),(1445,136905372737696),(1446,123709555376335),(1447,136904298438809),(1448,123705796829329),(1449,127558852329543),(1450,1693419987928932408),(1451,1630427866859003951),(1452,108816532174566936611143718),(1453,9187518998982763839672),(1454,767614100285683728870908674079),(1455,14351864159359312584710),(1456,3689646084755191750662),(1457,117581244339748101895807014),(1458,1085494517682217105),(1459,111829881542927794162778146),(1460,188022797131798),(1461,132506251952273),(1462,132506251944081),(1463,132506251927697),(1464,819742003801276439),(1465,30225580672271335293075471),(1466,15100805273),(1467,1085495068646301872),(1468,15100797085),(1469,108202661326189092844003375),(1470,510083890288477549353402368022),(1471,510078449015331490871541751830),(1472,13355960682153647759407),(1473,1072086905319131526619818442786),(1474,9187527987483609186358),(1475,10537345169),(1476,1121523314097201318),(1477,122407096840666035289055247),(1478,38689094571355955815170065),(1479,1121528812259319953),(1480,711652309847171095),(1481,12080996520),(1482,14462706763836066160646),(1483,12618550336945597931607),(1484,126457662201920),(1485,316941969976580766386052390937),(1486,9150404794861318774800),(1487,927820692370874383),(1488,91281500151093737711550502),(1489,247617327407619549125874827298),(1490,3689740664197066539031),(1491,119859250970688),(1492,1523770),(1493,1008926175781453855),(1494,1693423836756484184),(1495,119851062878239),(1496,1360119526280519694),(1497,1121528813870317752),(1498,6493974574008512921735),(1499,12027736552154121953286),(1500,12013895848),(1501,55617266144289887205113992),(1502,1117012562408857631),(1503,1085494517749383337),(1504,16107659376),(1505,133048557846562),(1506,30225580726326075895046167),(1507,65288783476248604570755222),(1508,12482994207),(1509,36574175430877293685628960),(1510,3763586180688917053446),(1511,8634098644228005576842),(1512,113643491624268673533354039),(1513,13208332681419566997542),(1514,9150512902143969075257),(1515,74960116241692341310070841),(1516,1080962878159519856),(1517,111829881506892948957519927),(1518,981834202427785288),(1519,14942272563558670942214),(1521,102260688814111),(1522,103367400738063698075328543),(1523,108203104088588605979025455),(1524,599234011486632664189098901639),(1525,1053962172055666794),(1526,981897980947972174),(1527,9150639005135377129515),(1528,8855491099955487432747),(1529,7600896314764337471503),(1530,109416420787264120301248559),(1531,1117012566838542367),(1532,83569393541151),(1533,86871619936289),(1534,711652310115639320),(1535,981883686357368922),(1536,1080966172667240479),(1537,8855473044873370263623),(1538,1080983764853022751),(1539,1080983769819512863),(1540,9150422813660022513722),(1541,47524322924691855586246767918727815190),(1542,981897980947316767),(1543,119859250200607),(1544,1058472371437559947),(1545,38689795628729638756933664),(1546,1035947767908229151),(1547,38690090848697360352739384),(1548,133055471313042),(1549,1040455771018895529),(1550,1080947480969617497),(1551,837753100084912186),(1552,9150512881256066572303),(1553,132506251952281),(1554,217903743965704379781087436817),(1556,1117024664016519257),(1557,1117015865373171770),(1558,91277847339953085911261201),(1559,100949475365906288218857486),(1560,837753100084658209),(1561,1058472370161983627),(1562,1035914782559707169),(1563,5829828728713110102049),(1564,102262702350425),(1565,133605763981519)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2567062,get4 s2567062 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2567062 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bc202885b113d 0xfa41bd85eb00c6 0x1ff43b880470ede 0xbb441586eb067a) (w 0x133414882c31286 0x228c1d483eb05c2 0x106c1cd87eb10ba 0x2e445b8433d805e)) (q (w 0x217461d833c880b 0x217219ec39b005e 0x1ae22f5c33d1582 0xcf442e85eb0992) (w 0xcf6200839b005e 0x22b40e780230311 0x11b425a845905a2 0xe6e09d86828313))) (q (q (w 0x100630f812d0c85 0x17ae31e812d0cc5 0x26a2375c00305ed 0xcf40178421027a) (w 0x57428f476f8bbe 0x564036815d82a6 0x9b425e477180da 0x1fee50586768fd7)) (q (w 0x21940b5845915a5 0x100c0ed87030caa 0x9b413984bd11ee 0xc5c2ef82cd0586) (w 0xbc09e813f11a2 0x231c3b7833d01be 0x1ff22efc76f005e 0xa3420d82c30232)))) (q (q (q (w 0xbc19e85df0ede 0x100c38143198632 0x195a2efc0df0e0a 0x1c42201c6550806) (w 0x1c1638186271672 0xbc19e813b0ff5 0x37c05787ea8edf 0x1f243b740af867a)) (q (w 0x2bc01783190836 0x107a06fc02f0842 0x263c43a4319827a 0x2bc06f802f0f93) (w 0x7844d085768fd7 0x241446883170fa6 0x13a409e813f0806 0x24642ef8327067a))) (q (q (w 0x1edc06f802f0fd6 0xbc31880af005e 0x1eda18bc0af01be 0x2be057802f0ede) (w 0xbc18b86ef01bd 0xab4471402f815e 0x37e14389bc815f 0x187a18bc9050dfd)) (q (w 0x2c443ad433d824e 0x1e2c095873c8807 0x1a6c095873489d3 0x13a627486a28aef) (w 0x7322efc1230c85 0x153e017816f0a9e 0x27a22bbc5770ef1 0x13c43b3463188ee))))) (q (q (q (q (w 0x13c4343476f8e62 0x1cd23f5c6730fa7 0x1cfa3fdc78509e2 0x1bfa412c8931616) (w 0x20ae017831712aa 0xd62427c91f0cf5 0xcbc352485b83de 0x13dc39f485d8d2e)) (q (w 0x219c13f486589e6 0x19cc2ef86689127 0x18e40b786268bbf 0x1cec2a786fe913f) (w 0x7cc51e48a3929a 0x5ec5c448d183e2 0x238e11c8afc82f7 0x1c42474c8ed0391))) (q (q (w 0x185247bc79f02de 0x7842bc4615805e 0x154a482c02f009a 0x18ac5848333009e) (w 0x2f2c3c645538e7e 0x1aa248cc02f0f22 0x19a248fc7910256 0xbc08a433d867a)) (q (w 0xe7e017839e822b 0x104a20bc02f082d 0xbc0974413805e 0xf9601783e4825f) (w 0x104220ac02f0829 0xbc1d24411805e 0xe9e01783a6874b 0xe821d1c02f0745)))) (q (q (q (w 0xbc40e43a1805e 0xc3e017830e903b 0xc32188c02f0621 0xbc189430d805e) (w 0x14b6017852c8627 0x15e2455c02f1155 0xbc49a4579805e 0x249e0178926926b)) (q (w 0x255a4aac02f12a9 0xbc28b4957805e 0x1f7e01787de8a2f 0x184a275c02f09d5) (w 0xbc4054613805e 0x185e01786169017 0x27aa4d0c02f13d9 0xbc4ac49bd805e))) (q (q (w 0x10e017804292b3 0x1f8a492c02f1249 0xbc3f747e3805e 0x27260178a128fdf) (w 0x206a2ffc02f0bfd 0xbc289481b805e 0x1fde01787f68a27 0x7da4ebc02f14f5)) (q (w 0xbc57341f7805e 0x27b60178ae093d7 0x214a2acc02f0ab1 0xbc4394853805e) (w 0x20e6017883890e7 0x2c1a505c02f16f9 0xbc5c64a13805e 0x2aae0178b9a94f7)))))) (q (q (q (q (q (w 0x1aaa560c02f1795 0xbc60b46ab805e 0x27c601789f095c3 0x2dfa37ac02f0de9) (w 0xbc6054ae7805e 0x2c1e0178b6895fb 0x10ba16ec02f05b9 0xbc222442f805e)) (q (w 0x127e017849e888b 0x304a178c02f05e1 0xbc4594b0b805e 0xbe01785ec9167) (w 0xe922f6c7dd0dd9 0x101434746ed8b56 0x2bd44dd440595d6 0x21dc1d247dd8692))) (q (q (w 0x10a43bc0c302de 0x21a41d34af584e6 0x2ca60d2877e9623 0x452596c04d0229) (w 0x75c0214b318096 0xef41e08586967b 0x93e10c824e96d3 0x19925b8c26f0085)) (q (w 0x2d4c1884b7d8182 0x2e2609d868496ff 0x7640ee8b2f0f55 0x2e3602e8322965f) (w 0x2dc25cdc2690e25 0x5042aa4bcb80ae 0x241e19a89068aab 0x10525f0c0570621)))) (q (q (q (w 0xd72605c32907e2 0x225c188435d8602 0x20364068114912f 0x15fe1c2809b0afd) (w 0x72c04980191191 0x304e4038515022a 0x12d260bc49d0b65 0x9145044c2788ea)) (q (w 0x24fa122c17f08de 0x9ec47c4a098376 0x47c082868491f3 0x30fe02e8086987b) (w 0x2f0e12b86d91785 0x1382620c1390209 0x8f440485750f9e 0x222c1884c4389e2))) (q (q (w 0x18fa445c32f082e 0x1f8c3b2833b00ca 0xc8c55586a71616 0x31163c184f3187a) (w 0x221c16482c31259 0x2aaa624c929188f 0xb0c6224c4b89e6 0x123c3d583a90592)) (q (w 0x28b4332890f0f1e 0x125444383dd0eea 0x1ef2443cc490f06 0x8b439a47bd83be) (w 0x31260908650988b 0xc92626c3330c55 0x165c1874a37946e 0x31460c1845a989f))))) (q (q (q (q (w 0x1bfa629c5ab07f9 0x1aa262ac6510492 0x10a43d44c5780e2 0x316e0e5804298b3) (w 0x16ac18689cf074d 0x273e2b185650b36 0x225e02688971659 0x317653584f715c9)) (q (w 0x226a259c4b309cd 0x2bfc62e4c5f91aa 0x23540cb8aff893a 0x277a0cbcc5f0966) (w 0xcfc0cb84b508ea 0x13d439b419798be 0x2d34259c8650f1a 0x13444124197832e))) (q (q (w 0x21942688c5e90cb 0x13c438b4197832e 0x13c43d748658e5a 0x13dc39d4c5f8e82) (w 0x13d43a04c618f12 0x13d43414c638f56 0x934125815498cb 0x1e2c27b873c98cf)) (q (w 0x126c23a886c98d3 0x11d6247893f096a 0x21b638484f70dfd 0x31ae5ec84f514d5) (w 0x1ca2632cc650ce5 0x101408a4c6d83fa 0x1d02637c129106a 0x12ca638c78f09ee)))) (q (q (q (w 0x522639c8250796 0xb0c14687fd0232 0x65c1e682c90842 0x1ea4278873c98eb) (w 0x5940028a6898ef 0x29aa039c1f500e6 0xfa20b2ca8f09e2 0x1bc0b2816114ce)) (q (w 0x31d4486807303da 0x1ff445783cb079a 0x127417682c3051a 0x1ce0cb8c730592) (w 0x9b4134880718dd 0x1774240883d0bca 0x74463080430852 0x131c21b8c710dc6))) (q (q (w 0x1ff402388af03b2 0x31a4169828d18e6 0xf4416182c9125a 0x1bc40cb80731136) (w 0xa341618c7308c6 0x13c43284073832e 0x4440cb41d18cce 0x131c21b42c980e6)) (q (w 0xf4643483a285db 0x1a4a231c8590965 0xa4c023886b0232 0x1ccc328831d0642) (w 0x47c1e783a909ea 0x65c1e284630842 0xb242598073104a 0x21ac1cd86a48233))))))) (q (q (q (q (q (q (w 0xc741908293008e 0x4643b98663023e 0xf141e784630842 0xea416488250966) (w 0x243a08cc073032e 0x44425942c98606 0x1faa088c073032e 0xc7607c888d0276)) (q (w 0x250a1cdc391032d 0x1cc0cb83d90606 0x1ce1cd81110232 0xe6e39484f50e2d) (w 0x118e39a84f50f01 0x177635284f50d25 0x46408882c900e5 0x13d43284073832e))) (q (q (w 0x13d43b941118cc6 0x126c63241198e66 0x2043fe4197921e 0x2a2c1ec82c3115e) (w 0x10840a3841b104a 0x10840a2819700e6 0x2bfa0cbc0730836 0x65c44d84b3171e)) (q (w 0xd2c259419780e6 0x1cca039c073069a 0x1cc0cb483d9122 0x221437589ba80e7) (w 0x13dc3ad4197932e 0x1daa375c0730e62 0x216637583a90b52 0x2164434c4c718e1)))) (q (q (q (w 0x28e242cc89b107e 0x2164263860b0516 0x12cc44d807318d2 0x182e259848f18c2) (w 0x285242cc4c71431 0x182c235848f05da 0x182e259889b00e6 0x1e8a448c5ed18bd)) (q (w 0x182c39d84f1121e 0x1bde37b860a925b 0x28e632880c30dfd 0x13c433380c30e29) (w 0x7dc3204a679472 0xc5e433831694d3 0x2bfe14882cd1429 0x20f450c85a90ff5))) (q (q (w 0x1cc3b783a9125a 0x13c437f45a998ee 0x10dc57f4c5f8e2a 0x1cc24d848f0b52) (w 0x243c30588910722 0x21da2d4c49b0c16 0x5ac3e248778532 0xea443b892d08b2)) (q (w 0xb0c16680730ede 0xc5c62f83910522 0x17b44a1883d14ce 0x2db444647c58c16) (w 0x1cc3b78c2100ae 0x22460ec88ae90ef 0x199c1c882910f8a 0x182c2f688771286))))) (q (q (q (q (w 0xe444488290925b 0x203413488d894cf 0x199c021883d0182 0x203630585ed1286) (w 0x299c40682711119 0x108408f8877125a 0x182c2f6849b0dee 0x9c43e2480d8086)) (q (w 0x250c40684f10ca2 0x1f1624d80430c16 0x21ac0b584591731 0x1f1444680c1160a) (w 0x47c039876f0752 0xb3441e86f70842 0x10c1c882910586 0x250c40684f10ca2))) (q (q (w 0x1bde30585ed0936 0x1f165cf8b6d1299 0x13c43e288910ded 0xa440398043101a) (w 0x1bde305849b0722 0x22bc0f684cf02c9 0x127424d82910dee 0x182c2d485ed0722)) (q (w 0x4ec6324165891e 0x9ac07c839a8b53 0xe6e0b282730bba 0x285237bc5a90bb9) (w 0x594412807309ca 0x1cec27a879e89cb 0x20361a884208f8b 0x9c43884877827e)))) (q (q (q (w 0x12dc21b84e49123 0x48c59a44e588fe 0x5942638824925b 0x13960b284e518c6) (w 0x248e49184c718c5 0x4641d48073173e 0xe6c02182db104a 0x299e0b284e50f8a)) (q (w 0xa4453389a718c9 0x182c4128c73078a 0x48c4354a6782ca 0x13c4914aff80ae) (w 0x2bfc2ee88770c7a 0x1f1414c8a6709ea 0xb6c1cd804309ca 0xf3c08881190752))) (q (q (w 0x182c0b28825078a 0xe6c4b984628737 0x20941e28c730522 0x1d8a1cdc1650c16) (w 0x1396039873109ea 0xa4427a84950f49 0x182c6398825078a 0x21de0b284e50736)) (q (w 0xe6c43b84950e79 0x31cc1e2829109ca 0x5963058165104a 0x31941cdc145083d) (w 0x182e2598165078b 0x166c1d18a7f061d 0x14a414d82950b4e 0x13408a88970a4e)))))) (q (q (q (q (q (w 0x248e08f841e90ef 0x182c315833310ee 0x1adc39c84b302ca 0x50c6324a678e7e) (w 0x19442598a7f883e 0x299e53381650182 0xc3a57fc5110c55 0xa6c1a7c59b069e)) (q (w 0xebc08a88970a52 0x50c08880c1076e 0x59420f811f18ca 0x299c35b87390966) (w 0x18ac026873f0666 0x31521dbc1190c16 0x201c59689e30182 0x16fc026830f0b3e))) (q (q (w 0x20941a882910c56 0xb4c20f811f064e 0x594259841b0602 0x118c1f58119131e) (w 0x7f411543b7876e 0x5942d4841e94cf 0xede1db85dd0966 0x29fa09fc13f083d)) (q (w 0xd3a53fc4b302ca 0x2cb443b8529075e 0x1b542ee80c1009a 0x47c20d83270f2e) (w 0x118c2598165083e 0xa5414d8a7f0222 0x16a41db84f50c7a 0xf142598165083e)))) (q (q (q (w 0x225a1a7c4b302ca 0x182c31e86f70182 0xc9c1db84f5069e 0x59420f811f0836) (w 0xd3e53f81110966 0x1dca1d7c96d06c1 0xd3e1db84f5069e 0xfac18084971431)) (q (w 0x1cc2698c6b098e 0x59420d834f104a 0x16fc1d743c58966 0x12cc20d8073049a) (w 0x10a1d7c82502ca 0x8a4231c27302de 0xa6444b89cf0bba 0x1c4422c80c30f8a))) (q (q (w 0x16fc4f482350322 0xc0414882c10596 0xebc088811907d6 0x20941a8863d078a) (w 0x106c19383b709ea 0x12cc0b2841f023e 0x44641284d1069e 0x219208cc13b083d)) (q (w 0x226c20f831d04da 0x46433b431d82ca 0xd3e1b681650ed6 0xc741d7c5ed10d1) (w 0x19e218ec111069e 0xc740b2811907d2 0xfa441f434f86ca 0xc761b2831d069e))))) (q (q (q (q (w 0xdfa1a7c4290bed 0x2444d84c7051a 0x1cc247849b05ea 0xede1f5849b1382) (w 0x4421e2c4d318b9 0xd3a1dbc3e9076e 0x226c2638c7105b6 0x10dc1398a34869f)) (q (w 0x12dc0b284b3891e 0xebe088889b075e 0x3184247834f18d1 0x4441db883f075e) (w 0x2a5c088431d863a 0xd3e268831d02ca 0xc741a781190fd5 0xd6c20d431d82ca))) (q (q (w 0xebe0a18672869f 0x1f4c44d8165083e 0x13c431543b78286 0x1f2408845a98c82) (w 0xedc0e845dd9136 0x47c44d81150182 0xb6c2478c7683a3 0x744294859b061e)) (q (w 0x223419385dd0ff6 0x44444d841f063a 0x226c20d883d02ca 0xd3c2d441d182ca) (w 0x226c44681d1009a 0x74618e811102ca 0x18aa1a7c1110bda 0xf121dbc63509ee)))) (q (q (q (w 0x44425a8477093a 0x134407245a983a2 0xedc0f785a90bbb 0x20d402b804d0086) (w 0x74418e8111069e 0xede4e2830e869f 0x1344247849b10b1 0x16a60e8811100e6)) (q (w 0x20dc5fd81230e6d 0xb45a045f7906a 0xe40d080f301e2 0x11dc31881f3049a) (w 0x5942908c60805b 0x107a0d0c1d10222 0x278c202886d145e 0x594318834f022a))) (q (q (w 0x44418e816300e2 0xb6c634416383a2 0xc9c20d848f107e 0x14a42cd8b0f0626) (w 0xd3c0b2829902c6 0x1daa0b1c1110b52 0x74408881650a42 0x25d42478436849b)) (q (w 0x58c0d0434f898e 0x4440e8834f049a 0xb42fb416382ca 0x4440b28129109e) (w 0x58c08f81d1063a 0x5940b1811f083e 0xf1424e8110805b 0x742016c02d03a2)))))))) (q (q (q (q (q (q (q (w 0x4440168a9709a2 0x14843b7402d82ca 0xb427286eb00e6 0x127435f402d82ca) (w 0x446269834f00e7 0x58e24d86e30521 0x44419f8a091576 0x446268834f09a6)) (q (w 0xd5c61b826d11a1 0x184c2b9860d04fe 0xb44d688c10a2e 0x596535823503b2) (w 0x4cc0d0c5170a45 0x10a40b281ef001e 0x16cc46a8aed15ca 0x2c0038ad114d6))) (q (q (w 0x8d446d84d3001a 0x123c27381d9093a 0x59601684c7096a 0x184c2e7860d1409) (w 0x131c2d984290c2a 0x12742478ad115da 0x59423b845d005a 0xdb41d3416589a6)) (q (w 0x1b7c088816483a3 0x936096844482cb 0x59431884d300e5 0x12ec45e861480e7) (w 0xc760fe84ba84ff 0xf1601689671391 0x176a23bc1650eca 0x120414882d9056a)))) (q (q (q (w 0x11dc3ac836b0936 0x184c30686bd0eba 0x1d9401689c909a2 0x131c3b2842902ca) (w 0x44608881650ebe 0x594088848f0ec1 0x25e416084528223 0xdae458861685b3)) (q (w 0x1cc214bc297088d 0x3041d1447797aa 0x78425644e58772 0x68445884da8a43) (w 0x50c08444db8c2e 0x14a62d583a68a47 0x121a2d4ca630c25 0x10a2d9c14d02a2))) (q (q (w 0x9b434c45db84d6 0x56e0ad8b370486 0x20b22fbc9170c2d 0x13aa01bc03701b2) (w 0x95c360460b9826 0x93c27344bd897a 0x18c62f08616849f 0x211233bc1c30451)) (q (w 0xb8452446c1827a 0x1bae40083210646 0x105237bc0a9041d 0x254283476b8676) (w 0xcbc20b476f8452 0x1f2622e8b388f8b 0x2d623e9c1431845 0x9dc11247eb843e))))) (q (q (q (q (w 0x209603283228ff7 0x1bfa2fbc2db0bed 0x5c28447058e0a 0x161a416c7b30bde) (w 0x251a41ac3ab0762 0x202a41bc5730bfa 0xe7a41ec2990dda 0x39c01e436f86de)) (q (w 0xc8c0c8807f0042 0x108c27382d108b2 0x861e58471054e 0x121a01ec02d0c25) (w 0x1da434d407f8c62 0x1c5a073c3fd074a 0x1a4a168c72d0472 0x1cda1e5c02d0342))) (q (q (w 0x7740e3447197f2 0xe942f88acc838f 0x18c61dc80c30be3 0xa0c14384810e9d) (w 0x6e424581b4907f 0x1eba020c1d70082 0xc0c345829109a2 0x185430b87cf1162)) (q (w 0xe9a0dac02d0e82 0x3e4067878312ce 0x9bc13987130d4e 0x1eba0ebc3230526) (w 0xb0c11a84e7147e 0x10c0da8809058a 0x1cac61e874103ae 0x169c3ba83230642)))) (q (q (q (w 0x15ec30b88b10c2a 0xdd20dac7a109d6 0xc0e1d283a70706 0x10c61e8ac10f55) (w 0x1d04138871304e6 0xfca42cc48f0af7 0x10541c085f705ae 0xc9c0728765090a)) (q (w 0x137c22e84b515ee 0x18fc2de853b0b1a 0x76428b860d0f9e 0x6943098615088a) (w 0x1e6442c87a703ee 0x9cc0218c3d0db2 0x8e4016826d0e56 0x15ec3a082710e26))) (q (q (w 0x1e3c5c4841e85af 0x27ac3c742d785ae 0x18fc25a8b2f064e 0x1bd40ec81db08ba) (w 0x9cc0218c3d03ee 0x9c43898239005a 0xb5c1d4857b0e82 0x221c21b816285af)) (q (w 0x11ac21b8a1482c7 0xb5c3d7839102c6 0x126c5324163891e 0x1e9c0d2885303b2) (w 0x58c3d0816f091e 0x1cac13887130722 0x9cc021802d04da 0x15443887fa82c7)))))) (q (q (q (q (q (w 0x13ac429854f0ace 0x1e643a987a7034a 0x1e84247816f0e56 0xb4138871304da) (w 0x44413980430e82 0x12cc16b87af02c6 0x58e16b87af02c6 0x125416bc4d116b5)) (q (w 0x29dc3324415846a 0x1c4c0d08685046e 0x1eac0ee802d04e2 0x9cc0218c3d02c6) (w 0x16fc0eb41638e82 0x16ac11a87af1332 0x1c4c40581a103ee 0x211c0168c3d04de))) (q (q (w 0x1bac35687a68967 0x12c58d863f034a 0x87427585151826 0x1d4c259804304ea) (w 0x1a9c61e86d90f32 0x10f4016872b02c6 0x15ee016860a8967 0x9bc38980cf0a59)) (q (w 0x12cc023857b0df2 0x30f436c87990ea6 0x12ce01681630d4e 0xcbc55f89a50f1d) (w 0x17a434284ad064e 0x15ee01687650a2e 0x11c5168b7d0a59 0xc9c22e81b509ce)))) (q (q (q (w 0x254425684ab0f5e 0x145c0d085e9046a 0x30f442384b30f42 0x15ec01681630d4e) (w 0x58c3538add0eea 0x155454a41b58e56 0xd2c3c786850fae 0x1dd40eb83271002)) (q (w 0x75e0b186a700ce 0x1e3a259c05316c1 0x199429d8a8d105a 0x1b643cc8753046e) (w 0x141459f89548aab 0x1a14169855504b6 0x1e643a980f507d6 0x16740b186a70db2))) (q (q (w 0x3e43c1802d1016 0x16f42d581d70eca 0x58c35385171016 0x75e1378713005a) (w 0x1a9c07c88ff0f05 0x75c31f455582c6 0x6d40ee81e10df2 0x63402041b58e56)) (q (w 0x19c57b83210646 0x1061a6826f03de 0x14b40e6801916c1 0xb42758515034a) (w 0x75e5788320831b 0x184c30689f90319 0x10c24787a7034a 0x1e643a9834d0082))))) (q (q (q (q (w 0x58c3538c3d0db2 0x6d43d5802d0e56 0x10c025818c83df 0xb45e2852c8af7) (w 0x1b643cc87530b1b 0x182e0b186a7187a 0x1d4c305804916c1 0x58c35386d90f32)) (q (w 0x1e9c2bd826f0e26 0x30f436c87990ea6 0x18fc39581630d4e 0x7be395855503de) (w 0x6322aac48f0f55 0x12cc2c6418d80ae 0x1be413787130967 0x30f40b186a7031a))) (q (q (w 0x1e9c3a987990db2 0x7bc3b281b50aaa 0x1d920c6c7410e56 0x313c25641b591fe) (w 0x1556391826483df 0x231a2bdcc090f89 0x50c210458d8276 0x184e09186aa8c17)) (q (w 0x184a355c5470351 0xf344b44613846e 0x20c08446ad878e 0x134448884e68107) (w 0x20b640089088ff7 0x2cc242cc0570625 0x2c444f14865824e 0x10a413f4869819e)))) (q (q (q (w 0x21b658488e884ff 0x196c34e812308e1 0x22a43c4487797f6 0x22364b383a2910f) (w 0xd4a44bc6150b4e 0x7421a9c9a7028a 0x311439941d18532 0x22a60ee86929137)) (q (w 0xd8a46dc7d10efd 0x202a1b1c3230832 0x30743c64419805a 0x1bb6376841891d3) (w 0x242608f8101109d 0x212488c0570d41 0x28a43c649178336 0xb2c1ae494794f2))) (q (q (w 0x47c042812886bb 0x25e6563803c92db 0x229e35386a1114e 0x119a4d6c3330621) (w 0x5141ed49cf857a 0x22bc43a83d493d3 0x28165d9893f0722 0x139a514c0c30749)) (q (w 0xc041914a2f921e 0x84c4bf4301864a 0xd24210418b8316 0x25fe07c877e8427) (w 0x1a5a531c0670645 0x11439a454b8a96 0x1cf439d87330e82 0x1cec13f874094cb))))))) (q (q (q (q (q (q (w 0x2a5a13fc02d0e7a 0x1f6253cc291115e 0x61407e4a7f8766 0x2a56102822a830b) (w 0x304a209c3b30825 0x18c47a4abf80ae 0x2b765c688a0958f 0x2c4616583cd0835)) (q (w 0x7340e581dd17e1 0x2cc619e8672965f 0x912010c3430041 0x13cc3b5424583e6) (w 0x4260a281088ed7 0x10ba3e2c4f30f89 0x13cc483442f89de 0x2cde0a38844920f))) (q (q (w 0xb7257ec10b15f9 0x13d448242dd89e6 0x1eee21d87ba89eb 0x20b2318c23b0c61) (w 0xc56e482d851a 0x2aae0928aaa920b 0x15fa017c4ed005d 0x4e420f457f850a)) (q (w 0x28ee1428a3a95bb 0x20aa27bc4f71165 0x13c4471482b805a 0x13c627887de9167) (w 0x10ba471c3c31885 0x13b4570442f89b2 0x127e016849e89db 0x222a27ac12709e9)))) (q (q (q (w 0x13cc585488b89e6 0x4960928c4a89e7 0x228a505c02d1415 0x27c07048a3805a) (w 0x3864df888c813f 0x1a3a446c9bf0745 0x30ec20d47ff8ffe 0x14cc2ab81e495c3)) (q (w 0x14ce4e18a0c83cb 0x1c822abc04f0c79 0x2fc38349c39862 0x8f43964b0b8cb2) (w 0x8ec3ef4b398c9e 0x47c082884e9683 0x1e443e387e096b7 0x1d0a3f0c8990f1a))) (q (q (w 0x1ffc3544899923e 0xb4616886fc96fb 0x1c4439f82390f59 0x394160835e9713) (w 0x1eb21afc4b50936 0x7843104b8d89e6 0x2f163498b9f8d4a 0x1d8a581cb030d39)) (q (w 0xe7a5eac6a500ae 0x76c3194bf98532 0x249429b85d297f7 0x2e4e5c9848c9813) (w 0x129c18f82930895 0x153c281816f008e 0x9c409444a7864e 0x300e6018762983b))))) (q (q (q (q (w 0x308638680cf0d41 0xe8c38680c30cbd 0xd941d14c2397f2 0x1cfc19787309863) (w 0x311619787289887 0x268e0a882871345 0xa0c4ac4c4b96f6 0x1aa2627c30d05fa)) (q (w 0x294a62ac645047a 0x20f20f3c1e703d6 0x7ae34c84050772 0x1912030c0611769) (w 0xf3c59941eb83d6 0x2cce08f833d0bbe 0x117c5878597095d 0x13c0ef8838976b))) (q (q (w 0x1c3c47587a898bb 0x166c18948eb8e7a 0xb6c1874c5f8c2e 0x3c410b80ea98c3) (w 0x85e59a864281d7 0x20da631c4c70e85 0x49c3194c658772 0x49c6094c698e6a)) (q (w 0x1e5c3a88b090c7a 0x1942635c73f0daa 0x1482637c731166a 0x77425645218666) (w 0x1aa41dc864498e3 0x152e2a5873098e7 0x2e363b38b8d0f21 0x31d63c881330c81)))) (q (q (q (w 0x309a0fdc0c903f5 0x1c92613c291067e 0x1c3a63bc7270852 0xecc3f14a7d94fa) (w 0x31ee0d2850298f3 0x2c2263ec59d0625 0x29cc62f4c7f891e 0x9c437f4a73805a)) (q (w 0x29ce4e28a7298bf 0xb40238c7f10e5 0x10c0148a710e76 0x317c015805f00d6) (w 0x1ae1348be280bf 0x153c4b780f90d55 0x1ae03586fe97c7 0x17c349826b181d))) (q (q (w 0x1cbc0168be298ff 0x10c03587350d6e 0x4423f804718fe 0x1cd402f86930e76) (w 0x17e014802b14e2 0x17a035c06f0085 0x29cc398406f91fe 0x29c402f804700de)) (q (w 0x2102015c0290056 0xac1f4837b140e 0x185c3f688788057 0x1be22f8be680bf) (w 0x1a92246c56b0919 0x15ae39f863d024e 0x1cbe31587d31891 0x48c09387d30c39)))))) (q (q (q (q (q (w 0xd0c20e472f8e5e 0xe241484343879a 0x178c20b43898722 0x1cdc43b8487076a) (w 0xc9c1a582d3034a 0x2c8419287170086 0x109c016826904de 0x18c156818708b6)) (q (w 0x2cea1c8ca6d0ca2 0xb842198735040e 0x18444ae829105c6 0x1a4c03188010562) (w 0x24ac39a43cd84e2 0xe442198995040e 0x81e13886930e7a 0xf3410388ff175d))) (q (q (w 0x1c5c13886930e66 0x156439d420784d2 0x1cf41698391034a 0xb45d38be907d6) (w 0x1c5c13880630e66 0x81c3a0826f0086 0x2eba103c84104d2 0x1c5c0d8839185d6)) (q (w 0x10d430b85e11026 0x9a438b802d0e82 0x10c21e82710d26 0xecc63143cd84de) (w 0xc9c39b8c1d0fc6 0x2bc4016895d12be 0x21342f088151612 0xb439e81a50c2e)))) (q (q (q (w 0x10c02582690e2e 0x9c4349862b04de 0x9a41c887168bc7 0x1ccc2f182710d26) (w 0x3e448043cd879a 0x9a438b83cd0bc7 0x1a4a1e6c2710d26 0x9a438b82710bc6)) (q (w 0x1a4c13487170722 0xb4c2f1439184e2 0xe4439e81a500fe 0x61c156845b084e) (w 0x1c5c02183cd0e76 0x9c4134826f0d26 0x81e1038841005a 0x304a1b5c36b095d))) (q (q (w 0x1a9c31f83918096 0x76c1c843cd8ea6 0x107460c83e88723 0x2260d98088883b) (w 0x1dec3cc8ab90ed9 0xecc1cf41b38872 0x1db6634869a8bc7 0x1a8434d80450d45)) (q (w 0x18f402586a49027 0x202c3f18ab090f3 0x257e47d81a09203 0x29b633381230d51) (w 0xdac0178c350f8d 0x29ce48f802d03ba 0x29cc352812b0f19 0x134c263821094e7))))) (q (q (q (q (w 0x6c25d7c0051563 0xe4427542e385c6 0x9a45d7823297c7 0xa425d7c24901b2) (w 0x28b407785bf072a 0x92406c818b0602 0x5f40c3802904de 0x8e5d780230062)) (q (w 0x9c42828b5f0d49 0x1d443cb86d50e52 0x4401681a103ba 0x30455240ef8086) (w 0x18c1918293074a 0x1f8c09783270c52 0x1ca43278721183e 0x16ac0118243005a))) (q (q (w 0x4be1348419105e 0x14145af82710d39 0x443a587870d92 0xe562b082328317) (w 0xc9c19184c70062 0xc6002802d0fc6 0x194c32289631069 0xed4483865d0c8e)) (q (w 0xc22b0c51711d2 0xb43f1832711a6 0x9c01483948063 0x9dc2b08031098e) (w 0x141038011005a 0x8c13482430006 0x4bc077818b04e2 0x9bc0018005040e)))) (q (q (q (w 0x8d4077403184d2 0xc00282070062 0x25ea018c26904de 0x9a460340ef88d6) (w 0x62e2648290825f 0x12aa1cac27110ed 0x10c0ee85170bd2 0xc002820704de)) (q (w 0x1fcc016897b08ba 0x3bc4d8826904e2 0x2574164841a81df 0x2ac411942c98dde) (w 0x6ec4a480271182 0x309c15488f5158e 0x9bc13480050522 0x9c426880ef1322))) (q (q (w 0xa3c2478196804f 0xc1c0b286f107aa 0xb240778023004e 0xb2401840278dbe) (w 0x8c1ca4027804e 0x2eea011c2c9004e 0x2d404140278482 0x213c04280871002)) (q (w 0x3074031803504e2 0x249c39f4031823e 0xb72041c7370c56 0xc41ca408783ba) (w 0x3be28885de8063 0x262a147cb31109e 0x7740d0405d80ba 0x77426d89ea8593))))))))) (q (q (q (q (q (q (q (q (w 0xb3c0cf847c85bb 0xb3e1d48818833f 0xe5655e8abb07e9 0x23ca1eacb2708a9) (w 0x1245af44db8b2e 0x9ac0c64049822a 0x165e19b860e8ac3 0x27e2307c0bf080d)) (q (w 0x1b7e30b852d0bc2 0x8f4377c02d0fbd 0x1bc633283c30e82 0x144c1de83c11745) (w 0xed44ad47df926a 0x234e3a086650eea 0x1cac02b826d0d4d 0x121408881a5061e))) (q (q (w 0x15f420583a905fa 0x1e643a983bd0782 0x1bc43d783dd0cca 0x1784405859d11a6) (w 0xb437c87a70c2e 0xf0612b818c877b 0x1dd2205cb8f182d 0x1d941f4836517f2)) (q (w 0x24fc3d084d30816 0x202c2d587af03b2 0x4c401687e3064e 0x206c5cd440b8e82) (w 0xef41e0872b0816 0xef637886650e82 0x1a9c389860f0369 0xef40c6816304d2)))) (q (q (q (w 0x1d04098802d0df2 0x9a40c641b58cca 0x77440d818d8e26 0x199437c81b50f56) (w 0x58c35341b58e82 0x2da419687e2877b 0x4c429d850d0b0a 0x75e03281d68783)) (q (w 0x3e430b86a70bc2 0xd3424787a7034a 0x1be411b82c90f56 0xf043b2802d0e82) (w 0xfbc1f88bc30e56 0x4c43cc87530db2 0x1f7a1e0c02d0e82 0x4c43cc87530db2))) (q (q (w 0x102e01687410cca 0x24d43d783a90221 0xb243d5840915c6 0x1d0409886f9046e) (w 0x1e0c1e0840b005a 0x6d60c681b50cca 0x1f8c1f7832d0b0d 0x20bc6058b69126a)) (q (w 0x58c1e643c19016 0xb43cc86d909d6 0x1d0431f81db0262 0x6d60da86650df2) (w 0x1eaa0c6c2370319 0xb437c848f0592 0x19940c68741187a 0x24b43ba418d8e82))))) (q (q (q (q (w 0x13ac0b186a7100e 0x1be43a08665005a 0x1ebc1a98684879b 0x1a9c1c8863f047a) (w 0x1b643a9879902c6 0x199461e802d09d6 0x6d43c786f90e82 0x14b40e086de8817)) (q (w 0x183c06087748c1f 0x1d941a5840b0342 0x1a9c1c8863f079a 0x6343d384eb02c6) (w 0x19940da878f187a 0x1be43cc87530db2 0x1a120b1c741005a 0xdd20b1c163170e))) (q (q (w 0x1b645f1418d9356 0x30f401687990ea6 0x1be40b1863f0e82 0x8a20b1c561077a) (w 0xee451441b58476 0xdd61ef830c8697 0x13cc197839d0621 0x282423582d8877b)) (q (w 0xf7e15e87ba879b 0x16f41d28591082d 0x102e29385250b4e 0x63e0cd818f08b1) (w 0x1496016825b12a9 0x149e11e83b909e1 0x26b22b0c26f0dc9 0xee437644db89b6)))) (q (q (q (w 0x18fe169893c8c1f 0x19961f4836507d6 0x2ff2342c1db0c39 0x1a9e32c8643121a) (w 0x1b661ec838b07d2 0x9bc50a8b570c95 0x178418b8bf90cbe 0x202c30b84f10b56)) (q (w 0xfa41b2802d0ca2 0x198436c82cd0d4e 0x195432b8667091e 0x198c36b83a90cc6) (w 0x192e5388162859b 0x195e1f783f10d85 0x190a1bac3750821 0x58a353c11f020a))) (q (q (w 0xfc18044c7898e 0x259c2d4403f8682 0x134381434183fa 0x27ac34e46d78c4e) (w 0x30c38846d98d52 0x13bc20b46e58cc6 0x1bc6577852c89df 0x2d62299c533083d)) (q (w 0x13140b146f98ba6 0x13362668162898b 0x2d9a389c92b02c5 0xccc62e472b917a) (w 0x1a4c5cf83ca8e83 0x3ca3a9cb7d0797 0x6760cf847d033a 0x11f631c81270e75)))))) (q (q (q (q (q (w 0x18721b5c02d06d5 0x19123b2c6210246 0x1d963b2812d024e 0x5340a7814b1189) (w 0x1e0e54487a48eeb 0x1e3e39489710e49 0x2f843ccc9b7061d 0x13c56947a180ae)) (q (w 0x155c3b147a7913e 0xb41e18b408aaf 0x1ebe54e86a88f57 0x58a108c4b70421) (w 0x133c0b144cb8996 0x10c62188162899f 0x10da3efc81f02c5 0x13040b14437896e))) (q (q (w 0x83e25b820e8983 0x138220bc02d082d 0xb427144e1805a 0x137601684dc89c7) (w 0x58a26fc02d09bd 0x12dc1bf437786ee 0xdee1bd816286ff 0x12a2256c02d0959)) (q (w 0xb425544a9805a 0x104601684108957 0x58a264c4c902c5 0xb425742098412) (w 0x14b6016852c895f 0x10d22bcc02d0af1 0xb44a04435896e 0x207e01689349017)))) (q (q (q (w 0x255a462c02d12a9 0xb42f348d3805a 0x1f563ea81628bcf 0x276228bc02d0a2d) (w 0xb427548f3805a 0x1856016861489d7 0x58a30bc02d0c2d 0x12dc50c492b932a)) (q (w 0x1bce3798162926b 0x1f8a49eca4702c5 0x16d40b147e3805a 0x1fbe01687ee8b6b) (w 0x144a4a0c02d1391 0xb43ed4513805a 0x135e25b84d68fb7 0x58a485c02d1215))) (q (q (w 0xb41ff420d841a 0x255659d816287ff 0x156245cc8b902c5 0x2c640b14559805a) (w 0x214e016885292af 0x9524adc02d1759 0xb44394255805a 0x101e016840690e7)) (q (w 0x29ea4c5c02d1425 0xb45554991805a 0x26ae0168ac2932b 0x1bd23f2c02d0fc9) (w 0xb457346f5805a 0x11160168444935b 0xbc224fc4b7093d 0xc240b142f1805a))))) (q (q (q (q (w 0x173625b85cc8613 0x224a2a7c02d0a9d 0xb42a94893805a 0x26c60168c0a8aa7) (w 0x6824dbc4b7159d 0xb412641a1805a 0x272653a8162849b 0x20f22bdc02d0af5)) (q (w 0xb40f7483d805a 0x1fe016807e83df 0x104a2fbc02d0bed 0xb444b4413805a) (w 0x276625b8a64912f 0x9fa4fccae102c5 0x12dc453427f896e 0x16a601685a8914f))) (q (q (w 0x7aa253c02d094d 0xb45da41eb805a 0x148601685209427 0x23aa50cc02d1681) (w 0xb45f148eb805a 0xe261c481629453 0xb22015c02b02c5 0xb44af42c9805a)) (q (w 0x62e0c5816292bf 0x6ca16ec02d05b9 0xb41e041b3896e 0x107625b841c8783) (w 0x31c2246c02d0919 0x12dc37b4a47805a 0x58e61d81628def 0x12de01684b71201)))) (q (q (q (w 0x17a36fc02d0dbd 0xb4205405f805a 0x136e01684da8817 0xdd2480c02d18f1) (w 0xb41a04375805a 0xb601686f08683 0x18aa378c7b118b5 0x22c452347b1973a)) (q (w 0x29c62148ab294cb 0x2c8a53ac8670341 0x1d8453dc6170852 0x2b642414a898ebe) (w 0x2a7630b85e10bee 0x2aae3bc83b30f09 0x17de38d85f70e3d 0x2ac639387ef0e49))) (q (q (w 0x1a9434e87e90959 0x1a8c45283568fd3 0x117c2804ac38d42 0x12b44e784aa959f) (w 0x230e02388c2939f 0x1c6a56cc1fd04fd 0x2b86394872109e6 0x8dc571c1fd1189)) (q (w 0x2b9e39f86630e22 0x28da577c4f30e21 0x1ba4525831f05ca 0xa4c02386d7108e) (w 0x1a3c1d486ed0a5a 0x12f43378353121e 0xd4c57586270242 0xc7e326866f0d1e))))))) (q (q (q (q (q (q (w 0x139411683651449 0x12f457584190b56 0x1c54326868f0752 0xc7e3378b47063e) (w 0x8b4374c5a70c29 0x19bc5bc831e944b 0xe2c401837e863f 0x195a1c5c66f07d2)) (q (w 0x28de40f82b709f2 0x1c2c37f812b0fae 0x1c241d487010d5e 0x2c6628b85bd063e) (w 0x31c0668a3713d5 0x2c640734a37944a 0x106406680c70b56 0x1a3c1d484bd144a))) (q (q (w 0x4143374b198e0e 0x2c9e5a983a49647 0xd4259dc40d0cdd 0x10841cd831f099a) (w 0x9ac4994b41828a 0x26a2499cb3b0a5a 0x24cc37e4b53918e 0x2d0434784051436)) (q (w 0x243418f81629267 0x2232499c9330232 0xc5c3db813b080a 0x1c1c1f483650dfe) (w 0x1c5425e896b1266 0x9cc4e9868e911b 0x13451086e09267 0x1f3c270496b809e)))) (q (q (q (w 0xc5c37082550aea 0x2cec38389330dfe 0x2d0431383a90e2a 0x12f44b3894a8dc3) (w 0x296434787150c9a 0x25ac5a086270dc2 0x22343818b410c4e 0x8d448984ae8dc3)) (q (w 0x145c53a81a10bd2 0x1bfc0a1832703c2 0xe6c20f841b0c4e 0x244e18f8b3b0e22) (w 0x235436b84050a59 0x2d045bc868f1676 0x107c489831f0286 0x24ce2638913863e))) (q (q (w 0x24cc446cb451119 0x10845a486e09297 0x2642370c933083e 0x2cec3708143080a) (w 0x252c5a086270e06 0x182a370cb790d1e 0x31d43a14933860a 0x1cb463d87a29297)) (q (w 0x274e025887292d7 0x112450dc7ed0c2d 0x2bec46e86908893 0x17643f584ba9443) (w 0x2c5c11245d98a1a 0x7c40474227844e 0x7c61d984ec811f 0x298202fc45f00bd))))) (q (q (q (q (w 0x9c459d47eb8586 0x99e2b7826694c3 0x19ba1e8c3d10229 0x29d6384856f8dc2) (w 0x144c2ce89bd12b1 0x1f8c1d583b10832 0xf7459d87010e16 0x185a4acc32f097a)) (q (w 0x11fc4ac4b178b36 0x2d061c28bf892b3 0x25645a4c48f0e21 0xd9c384495994ea) (w 0x1c4426386f31622 0xe7408584051676 0xa6438687d508ba 0xd9e4ac8293097a))) (q (q (w 0xa4449584931771 0x6541b3849108da 0x1c34218864b0faa 0x12f44ac82930532) (w 0x2cec19387e286cf 0x256618f87090752 0x308c49083690af9 0x25f4380870b0e1a)) (q (w 0xcb4388848f086e 0x1c241d48307065e 0x12f451682ff063e 0x28cc26989809243) (w 0x2824235843707aa 0x2c464ac848f127e 0x20924e8c43713a1 0x26541fe868f0526)))) (q (q (q (w 0x27445b4cc470e0e 0x2c44388833b0c4e 0x28b432684bd12b2 0x18542d389210e06) (w 0xc7c384881f0fc6 0x2da24e8cb3b0752 0x28b432684bd12b2 0x18542d389210e06)) (q (w 0xc7c384881f0fc6 0x65a588cb3b0752 0xda44a04b6987ba 0x2e6c55c857c9737) (w 0xcec3138b1114fa 0xbfc380870b066e 0xea459d87e3103e 0x185445e831f0e12))) (q (q (w 0xa5a55cc9d1097a 0x29f45cd857d057a 0x1c442478b69052f 0x1c0c4e8870d1572) (w 0x1c0438584bd1242 0x1f8c40f82ff12b2 0xc7c38483a91676 0x248630a85cf0b4e)) (q (w 0x1c0438582970e19 0x2cec3f1881f05fe 0x173c18f87090752 0xdb449242978c2a) (w 0x256621e84bd124b 0x2cec279849b0e21 0x27461d4831f0e12 0x2ae61c28c0911e5)))))) (q (q (q (q (q (w 0x15f4361853712b1 0x169c17f84bd1572 0x207c30a87e30f9e 0x1c04385843d0752) (w 0x129418f87091676 0xe2c38349598e2a 0xcec31383d70282 0x1c24388866f0fc6)) (q (w 0xe2e1d48b3b063e 0xe2c32b85371249 0x207c380870b097a 0x1f8c19b86150b4e) (w 0x1c2438883a91676 0xe2e21e8921063e 0x189c5b284d51301 0x256415a8339093a))) (q (q (w 0x1c0c3f189210716 0xc7c3848b3b0752 0x1c2c37d84bc8673 0xfbc3f187010d5e) (w 0x207c30a85a707e2 0x2cec1d4831f0e12 0x311c14b438b8e0e 0x189c19887030672)) (q (w 0x12f41eb8b230282 0x1f8c1c583dd0cde 0xc7c38483a91676 0x9b458c42979242) (w 0x24e219cc29712e6 0xff41f7801b056e 0x169c3f1881f144a 0x2744381438b8c2a)))) (q (q (q (w 0x1bf41c58707108e 0x1c2c1d484bd0672 0x1c2459d87010d5e 0xce614b82f9063e) (w 0x2cec3818aef0e11 0x1bee45e86148717 0x2b82490c2791599 0xe5249cc721183e)) (q (w 0x7b40f48bb30432 0x8664e1893883d3 0x13da127c34f049d 0x12b21a7c2390766) (w 0x274a49cc33b03c2 0x30dc365495983be 0x27460a1841e9387 0x274e26382dd0d51))) (q (q (w 0x1c5a55cc3270959 0x1062577c7290592 0x4ac39f45298a52 0x2c6614689989623) (w 0x2c8e39b89010e85 0x14925b4c84d0c2d 0x2df41644b9b8472 0xe825cfc6a50d26)) (q (w 0x12f21d0c41710fe 0xd9405d8293074e 0x1e9c528487f8b56 0x6d23d3c85309d6) (w 0x26c0c641b58186 0xa6441e85290706 0xc4204dc52d00a6 0x1164350418d8f32))))) (q (q (q (q (w 0x5ac149844308ba 0x8ec0da834b0dea 0x16ac27585670c8a 0x136434c8c730832) (w 0xe0e11081a08623 0x2c1a221c2690e01 0x1fa3ccc747019e 0xa1c1418043034a)) (q (w 0xf4306883e94a3 0x1d525d1c47f107f 0x123c3a74bad898e 0x12441c44ba39746) (w 0xa1414388ee975f 0xa0458b885891df 0x33c2944bb58506 0x23be37d88ee9773))) (q (q (w 0x1c625ddc0f90d29 0x69c03f48ef91de 0x18542d387989787 0x2f8e13687998d2a) (w 0x192a413c8270a05 0x2ab43a54be98302 0xc3402783270c5a 0x166c34a83130f66)) (q (w 0xa0c1408617176a 0xa0e5d187510dce 0x194a189cbe311dd 0x1d1c58380c30d82) (w 0x30e14187450dd2 0x178a141c313098d 0x1d543a382850502 0x30c3a586e90506)))) (q (q (q (w 0x1a52061c2730f32 0xa043a380c31772 0xb9c0d840c3850a 0x61c07e82690522) (w 0x1c0421883090ae2 0xfa41bb8a070186 0x294413487188507 0xa0c3a780c30e02)) (q (w 0xb9e06184428507 0x30c380826f0505 0xa0450d89708507 0xa0c5d6874d050e) (w 0xa0424787508503 0x9c45dd4281907e 0xa043a480c30e02 0xf2140c2e70e32))) (q (q (w 0xa14143828394be 0x9a438c825b0502 0x1bd2061c0c30e02 0x1f4c1b042818f76) (w 0x144442289330842 0x13245074285918e 0xbcc30886b9050f 0x1b3c5c9884b0926)) (q (w 0x1314106821504c2 0x1400187d5032a 0x192c0c3843114ba 0x131c25886f284c3) (w 0xdf43ea828d1516 0x986002826105cf 0xc8c35c84b1050d 0x832143c19505e6)))))))) (q (q (q (q (q (q (q (w 0x212c143800905ce 0x9ac0e981d51172 0x10c452a87d50c96 0x50c05b41d384c2) (w 0x131205bc105020e 0xb9c3258431045e 0x6c2082c00903a6 0x60c21882690916)) (q (w 0x60e082864b03a6 0x6c6495820902a5 0x212c17983891699 0x4140d881831172) (w 0x10c4325826103a6 0xb042668290820b 0x41424a83890836 0x60e1538a30820b))) (q (q (w 0x6c60f081270341 0x2b4a0e9c7bb09c5 0xd4420d41d59222 0xa1e2bf83a284c3) (w 0xb0606185671529 0x194431581210d25 0x4cc0fb41218eca 0x1eb439f87110c7a)) (q (w 0xa4c2f384bc85cf 0x110e4e2807e8627 0x30c098850d0781 0x95609682548783) (w 0x124e3b184770591 0x52c1c1870b1825 0x13ac20380570396 0x12c60618617109a)))) (q (q (q (w 0xcbc38285111239 0x7dc386802f08be 0x213445881cb15e6 0xc5c24981dd0c2e) (w 0x144418b45718592 0x22041978a648bc7 0x15c40278b9d0bc6 0x15c624986170592)) (q (w 0x18b6061805509f1 0x1a92325c0c3167d 0x964394864b04da 0x254282862d039a) (w 0x23dc5c48229044a 0x15c43cb86d50e22 0x213430a850f0926 0x9b439445718c2e))) (q (q (w 0x1c444f184bc8ca7 0x8a234ac4190a56 0x143c34a81c311e2 0x1b543cb861503ee) (w 0x30c5c487ad0e22 0x1b9e09c811c8d2b 0x68402881c30581 0xb06067852d09d6)) (q (w 0x1bce0618b8b0229 0xec407b80171395 0xdb4512852d0a52 0x2f4c36647018186) (w 0x13ba382c14b02a2 0x24043b347198766 0xcb459f86568e8b 0x1d1e06187e3103e))))) (q (q (q (q (w 0x2f823a4c0c3133d 0xc2c3f1474b962e 0x14b4474874d8dda 0x4ac3b986630182) (w 0x33c296474f8f1a 0x1a923a8c6a517aa 0xd0439447559622 0x115c3cf47999022)) (q (w 0xc8c214816b0596 0x143c14984bf0456 0xf430a85290bea 0x1a943b98365019e) (w 0x23fc21b87a504e6 0x9bc38847bb9022 0xb8414887bb107f 0x9ac39447bb86f2))) (q (q (w 0x9bc388884b83fa 0xfac40880470f76 0x1eee3dd83ea9173 0x20fc3dd884b1021) (w 0x22e42b5852c8f77 0x1c4406787bb00ce 0x1dcc13986a504de 0x21e463584ea8f77)) (q (w 0x9b43dd80430d4a 0x14b44e38528907f 0x1e32425c365019e 0x212c3aa86830212) (w 0xde4400826d0d4a 0x9a438887730146 0x1e643884109907e 0x21e408482710f33)))) (q (q (q (w 0x205241fc7bb0086 0x22e63d2884b96d2 0x2c2447f88e98086 0x42439487bb0086) (w 0x1f9c08a483f907e 0x1a0c4d2878d0256 0x14ac39486d50d4a 0x1f9e061873f0832)) (q (w 0x185c4268b731199 0x1f9c28248ef8186 0x8cc11a81a10386 0x1e3409588ef02d6) (w 0x9c43528683134a 0x1e5c36a80910e7e 0x20043b980a9014e 0x10c3d28379107e))) (q (q (w 0x1e6408487bb0e52 0x2a61f488ff0212 0x1d4408f81030d05 0x1c443b983e90146) (w 0x9ac021826d04d2 0x101c5b840a38152 0x198c06081230213 0xde639f87730ec6)) (q (w 0x148e34180ad0a45 0x148c35280a906f1 0x18f4026861286f3 0x1d8c3db81450e7e) (w 0x198c341871103fa 0x1ca405483790a46 0xde635288110146 0x1a943b1874f0e7d)))))) (q (q (q (q (q (w 0xa644de85128a47 0x150c41a81770652 0x14c3a685090a16 0x10642ce84070a5a) (w 0x8ac58886138186 0x1b5404886150a1e 0xde43c687630f2e 0x28c39481fd0152)) (q (w 0x1a943b980cf1022 0x2f5417d8c6a8e9b 0x1a0c056826f0086 0x148c3a6871109d6) (w 0x2a635280a906f2 0x9cc02388f90085 0xbee061811f023a 0x1a0c05681370201))) (q (q (w 0x2a21bcc0a90203 0x1b943b940a984e2 0x1ca41bc80a915ce 0x2952051c8110146) (w 0x21cc3cf84310636 0x1403288fb11d2 0x11c39487110012 0x31843d2431b8086)) (q (w 0x16740c643798ec6 0x8dc12a474d8832 0x8dc47b822884ab 0x874139873f0086) (w 0xc6c373863c8e9f 0x198c39f8ae704aa 0x15cc08086e504ae 0x1dcc13887110a2e)))) (q (q (q (w 0xc6e34182730086 0x1ee401f818b0f59 0x954218863d1216 0x2b9c0218237098a) (w 0x45c3a7811b0e7e 0x15cc2fe856704e6 0x1c443b9851709d6 0x2ec06d80a7014a)) (q (w 0x40433180090636 0x1bbc3d6403f8146 0x18f456e83530752 0x1b541e0824d0f1a) (w 0x1d8c05187810f2e 0x8dc1398043007e 0x198c13887110e7e 0xfe32986830202))) (q (q (w 0x4ba053c16f0369 0x36e01f86a50146 0x198c11b898b0bb5 0x2b6c0a2863d0e7e) (w 0x2d0c0a180db0e22 0x28c603803f0d4a 0x10a06dc03f0d4a 0x1a0a080c0c31452)) (q (w 0xb6c24040db81b6 0x46e061898c822f 0x142a097c0c30a11 0x30c4cd418b8186) (w 0xc6e061857c84ab 0x1b0a1e0c0c30b09 0x30c2c344818186 0x13e606184f8898b))))) (q (q (q (q (w 0x268227ec0c309f9 0x30c1b945098186 0x142e061896e86e7 0x14f22bec0c312c5) (w 0x30c464453d8186 0x161e06189648b0b 0x21c2329c0c30da5 0x30c5af46c38186)) (q (w 0x81606182048da7 0x2f7a000c0c30001 0x30c609474f8186 0x1dce0618b608ea3) (w 0x20d2259c0c30965 0x30c02d47998186 0x1ee60618abe80b7 0x165a3ddc0c31749))) (q (q (w 0x30c51445978186 0xe4606183908fcf 0x122101c0c30405 0x30c32b40498186) (w 0x20460618a368caf 0x8a204dc0c30135 0x10c47b84eb0ace 0x3dc27c40c38e22)) (q (w 0x1061358040906b 0x1f9a135c10b051d 0x20fe30f867d0cd6 0x21c627585151761) (w 0x1cbe094872f1661 0xc6a464c1ff0455 0x1f5c4de83b10756 0x16f430b859b0a26)))) (q (q (q (w 0xc2c1d247d78a2e 0x23a627c84808617 0x2c32478c50d0989 0x286c28048f983b6) (w 0x14244de87988a03 0x15fa488c0c9073a 0x1382499c2b705fe 0x6c431449638472)) (q (w 0x1a44496864e92cb 0x14f40e5496f8e36 0xa644c180009317 0x9cc352498d83a2) (w 0x1b543cb85050c96 0x1e34546866284e7 0x1a0c2b5812b0246 0x16da2b5c73f0d4a))) (q (q (w 0x3b407880ad006a 0x13e432b40ed8282 0x267e218820c9337 0x1a42373c0d30dcd) (w 0x24824d0c7170256 0x21aa490c6150a1e 0x26a435c299076a 0x31f420c49cb8226)) (q (w 0x31b43884a0f8532 0xea422e868c9437 0x13cc1b5881d046a 0x119a346c5170342) (w 0x119e2de87c5057e 0x144a514c50b0a75 0x1674194830f05fa 0x7cc5df4a318832))))))) (q (q (q (q (q (q (w 0x119e23384ae83e7 0x93a41ac8350cad 0x12ba127c711170a 0xeec4784a378be6) (w 0x5c15c899a94a3 0x3dc1f1830d061e 0x1d1c1dd8480861b 0x5ac0e543e38c96)) (q (w 0x266e05a82908e8f 0xdac2ce845d16fd 0x194c29d4a5d8832 0x29962188a1c94bf) (w 0x214a545c4fd0b15 0x212c3904a95923a 0x4cc3c4484b8f16 0x1e22556c73b0c72))) (q (q (w 0x26843904abf986a 0x2b762888b309343 0xc82573c11f0f6d 0xbec2754b079002) (w 0x18a40968716961b 0x2c463a58760825b 0x1e3206dc0db0b6d 0x17a425447558eaa)) (q (w 0x10a58bc45f0a2e 0x200c4e14b3180ce 0x83e1078262967f 0x2df256ec28515b9) (w 0x41a5a1c7b1024e 0x214a050c1570142 0x2bdc3d241078a7a 0x13aa5a6c1d903ba)))) (q (q (q (w 0x1a025afc1dd0ea2 0x16741864b61881a 0x2dce029857c96d3 0x215e3f188570de9) (w 0x11925bfc1fd16cd 0x17fa232c3c10bae 0xfc447845ff864e 0x2374220842a970b)) (q (w 0x172c1f88265013a 0x14ec28685890782 0x5400b87ee813b 0xfc625089988783) (w 0x1e120bdc17b0085 0xfbc4784441845a 0x133c24e8aba8943 0x14b42d5830a8b13))) (q (q (w 0x258a185c7e30832 0x204462947cf8f9e 0xbfc143481187f6 0x207c2d582b7002e) (w 0x1de420c86ed0a5a 0x2894362877b096e 0x1d7435e8932850f 0x5c185881f0fc6)) (q (w 0x10642d583a30a5a 0x20f42d5875b074a 0xc2c3c444b78832 0x195a25bc4b70ebe) (w 0xff415b89250a6e 0x106440f87e30b56 0x12dc0db86ec8a6f 0xd5627e8354896f))))) (q (q (q (q (w 0x28ec5fc49258456 0x169c2cd89bd065a 0x185c40f87e3019a 0x20f614c883d0c2a) (w 0x1c7a2a1c12f0a85 0x2492499c1fd06da 0x2496275856703fa 0x16124b1c24b178d)) (q (w 0x17144038115019a 0x189c19884ef01ea 0x1c0c357870b0dae 0x169c3e7844089df) (w 0x15da220c5a71136 0x3e44d046d781f2 0x299e0678a669717 0x1c22054c0a90b6d))) (q (q (w 0xbf41b94ba38966 0xdce4c487f9065e 0x1e1c3ad8ba30e41 0x13dc3524ba58d92) (w 0x2eb634986a916fa 0x13e402d86570ed5 0x1abc41e87028caf 0x1dae067870b019e)) (q (w 0x1b343be8c210e01 0x20443c04bb58d42 0x1df25ddc73f0daa 0x1dac25b4bc78a6e) (w 0x1dae19b87e2896f 0x1a4a2e9c4f90ba5 0x2f4e256827b021e 0x13ac0218b090ea1)))) (q (q (q (w 0x2e5627e8b9497bf 0x289429480170572 0x7325f1c36d01ee 0x2eaa5fec14d0296) (w 0x1b6c51380cf0e02 0x12f41b6803d0bea 0x302e43e838a9813 0x1fda609c00714dd)) (q (w 0x1fdc38a4c178766 0x1b5c4d04c198e1a 0x2fe414c8374983b 0x1e143d687a3065e) (w 0x13bc38a43758ece 0x13be12186fd10fa 0x27de1bd820913ed 0xd9e06783670e05))) (q (q (w 0x1e6a55acab5044d 0x14c474495b92b6 0xf8c42b852d0776 0x1cb40d083f903b2) (w 0x26c439186b305a2 0x303c07c80f7144e 0x215e20c882f1756 0x215a1f1c3f907c5)) (q (w 0x12cc383485784de 0x1b143bd871f11d3 0x42c60e826f10ae 0x46c00d83fe90af) (w 0x123c39385f705b6 0xffe07b8723060e 0x14ac1838afd01f2 0x215c02180570832)))))) (q (q (q (q (w 0x16122fbc10b1716 0x6c42c49b18032 0x14ec2c1812f05be 0x2bf407a89b1119a) (w 0x1de42bb871f1462 0x15c5fe85f70ef6 0x167428a88570086 0x42c20c84eb0a56)) (q (w 0x13344ef42df860e 0x193c56282428b07 0x1bf456a87d315b6 0x1cb420c85ab04de) (w 0x15c1ff84068bef 0xffe16f85f70086 0xffa2fbc51115b5 0xea45f243ff81f2))) (q (q (w 0xd6c20c84230b56 0xffc08f815b0e5e 0x29e21adc2df0216 0xffe0ec849b099a) (w 0x1c5c13786fd03ee 0x1f4c57444238e5a 0x108c021840715aa 0x3e416f835b0216)) (q (w 0x108e5b5872e86b7 0xb7c085835b023e 0x19e43e98b0a86b7 0x2c2e5b7863290af) (w 0x19e409187d30cb1 0x2c2c56a4b6b8e6a 0x2c2e3bd86c50fce 0x1c1c11c88570a49)))) (q (q (w 0x2dac585804304de 0xd6c38f87350f0a 0x2dac2bb42df85be 0xb7c606435b8216) (w 0xea446a8c2a90af 0x10642d580f907fa 0x2c2e62882930486 0x1c841218c2b1021)) (q (w 0x1c8c35987170e5a 0x14443144b6b81f2 0x20dc3f38b8b8c9e 0x1acc38b872d0a2e) (w 0xea407c8be58e46 0x10c5b583490836 0x123c21b88571616 0x1617))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,27203745788120274705727503),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(15,130868802688602808906743815),(16,1121523315909451977),(17,136903090692231),(19,55315034689386229911437448),(21,1058466318552809536),(22,5756032695184392445974),(23,544997684231667760),(24,1008920128266493985),(27,6752269527285920596103),(30,416),(31,131952066846832),(32,132505044115601),(33,1425454),(34,111829881547431942942285874),(36,963203790936997240536834424849),(45,23575750736072334194630662),(46,936862535705043083),(47,299615948062362642307487154210),(48,6494042131851751071879),(53,113809051148334),(54,1040445877024710791),(55,886401642377635721902182293551),(56,1121528809910419486),(57,1121528812863414350),(63,58830449360938),(65,106394327572128235233214496),(67,279805884528870633537433624608),(68,579418808948415062281202778248),(69,72543223806133317556904078),(71,8892267487368991350920),(77,2312449737668424247267662166745110),(78,276895188052626681155777485476083123530956033919213602),(79,819742003734683782),(80,98416827908230),(81,131956093378672),(83,93696215596118192817561625),(84,8855423544313554976880),(87,8671010166567827783815),(88,99516541018259),(91,123707139006610),(97,72544035498902454085812246),(109,1080987614889164912),(110,72544072514005389804699687),(111,3911169165216524156934),(112,66193153132331385353601046),(114,132505379938449),(115,846816880043695580120248672326),(116,55616380669045303061651592),(117,7969808679346279465096),(118,4868313150589752855071399657685104),(119,1013396788047126561),(126,127008761258150),(127,99517816111261),(128,52591962794803780634533905),(130,1058472921126355058),(131,3800479665538338209810),(132,824202164665835542),(136,136905372663886),(138,1288047087694561294),(139,1630361895557619791),(140,123709554942109),(141,54978467217414),(144,86871620321313),(146,4169401059855831392281),(148,123155906691105),(150,837748699420696601),(151,222653386473478),(159,123709554942097),(169,91819019944070),(170,98967590625448),(171,98416089710726),(172,124804368777350),(173,704545),(174,74962256293718157952106630),(175,95117554827398),(176,99515601338502),(177,123709085573234),(178,1121528812863610958),(180,194621209362531),(186,1324087980348203014),(187,1324114368627269638),(188,1324114369164140550),(189,1121523314097201198),(193,8671010162719537586375),(194,1040455772226838663),(196,72846304000435343800713398),(197,224852409729030),(198,55497297290311987246705503494408912910),(199,127006882013353),(203,70730646931633742852776140),(204,8486213926217247629345),(206,614090803631881119930512515220),(207,136355549880457),(208,35737886392352),(211,54979474079787),(212,163834346553387),(214,1058470171944280203),(215,1058470170803527819),(216,508942495779119121),(217,203424281813093),(218,11437526309087280939033),(219,8486430102296889712670),(227,11142342363015744405542),(232,103367400792108542871592982),(233,930967483681179397312951549986),(234,569514684466311547505743290383),(235,109415461452991147256143914),(241,4132521059414798778384),(242,4132521067661337313296),(243,6641625099887354978334),(244,9187564043225642967215),(245,55011954648206590394097694),(247,4169324492064224051214),(248,4464621029226963460152),(249,1085494517749325969),(251,544971292731113504),(253,11437373171306787553299),(256,1666395090622832659),(257,2140065534970014351366),(258,62676055515142),(259,932345737978658880),(260,100617327632498),(261,1040418382992457758),(262,8338874179505261527154),(263,6899902037667009937523),(264,837768498751094899),(265,132506252337312),(267,708148856186404542789261197343),(268,8855446074959296921658),(275,93702598165047054264844334),(278,12618090910408166268950),(289,1523798),(290,8892371075658583056529),(291,1121528812594897041),(294,292764765258981393),(295,616563963000015300279711612982),(296,5030572426815351926442546225660040),(297,128108541304966),(298,123623216985037856403873806),(303,75264192600716640590872729),(304,123709555376273),(306,6711361570),(307,3309632),(309,10469253151),(313,1080960125352992791),(319,1053968764359934002),(320,36574138573430588810133538),(321,63228495937586),(322,123705796829337),(323,554663028300166861996138160150),(324,247614002861602096447494873094),(327,10604478497),(331,977393281540186166),(336,12027664488512367419398),(337,12027736546106405347334),(338,12027736550504451858438),(344,936862535436583047),(345,69520577260728968090386566),(352,2312410116030310727779912348074015),(356,508942495779250208),(358,557138609578908577094145892376),(359,12618550275370731888671),(360,1116994974383554617),(363,1121523315305447608),(364,1044962122311278798),(366,36574175444396339576037408),(367,9150670547929384214559),(369,71032730763038616022532234),(371,74962256072996693952176176),(374,16712024291),(376,9150666050926625734753),(381,8782677068652073921624128320970770),(384,113813212414094),(385,846853145309220564801958363154),(388,1017933924591100018),(389,29319698144468330805977110),(390,55497297305169081365154438718316363807),(391,1504246261309063182),(392,711652312128872478),(393,896316387310886943),(395,136351656902713),(396,123709554942105),(397,3689767698990916796488),(398,1666395090622832695),(399,1013429225384730678),(412,119309226369078),(414,711654512695713825),(415,132505379938511),(416,120404241244215),(417,1013423729102028953),(421,12618117929805699014681),(423,36574175444400187866800160),(424,123709286916241),(425,136904298438801),(426,3763342978062366162950),(427,1630361895557357615),(428,1085494517279621265),(429,1085487363003785247),(430,8855486617253091852491),(431,72846340929954487597588656),(433,72543555996159725750321294),(435,581898014753630906328421752855),(437,62129386946608),(439,56826525286097205461726660409856114694),(441,263428914408203592401110826309308451886705307153596447),(442,3925396716719636972610987755766758735925149783),(443,120410819158130),(444,827016490425814930981164548110),(445,120410684416114),(447,116562393710707),(449,2398324453952643661847),(452,1058472920589369458),(453,8855446074959027961910),(456,1072086299564918101250582765585),(457,119311307112605),(458,9187564043223227007144),(461,123709554925713),(463,1540279456911474758),(464,240186967199498103152342990870),(465,1540279456911474710),(466,1540279456911376406),(467,1540278906820018198),(471,123705863905344),(475,1504322677434343438),(478,826978101976098343806891646990),(480,517972787932028935),(482,14697783394),(484,75263491412736369298186390),(485,8855148803290304872478),(486,9187564043226314293421),(488,26599578134303431016497166),(489,614091105531299120666320773269),(490,8560329705972183736494),(491,136354476007576),(493,123708950970513),(495,504460889471721506),(497,3925095868224296973498571551654234572789637143),(498,1558296054712647754),(502,129207314825355),(504,16711745709),(506,1121528813870399654),(507,12618009843415447429145),(508,12987052816778052313120),(509,235301998436383),(510,12618090910408166268998),(511,132506251575345),(512,702645114417717281),(513,1008919576832491553),(514,100066162573335),(515,355810211233259542),(517,710640149700285549333606301718),(518,1286177),(520,1585320401323098192),(521,12987052816778924843040),(522,1121525515335434297),(523,1585320401054597152),(524,428),(526,8302021235847640268915),(529,8892344041415695933471),(533,194620672491619),(534,194621209395299),(535,1035928528602734689),(536,129208120270962),(537,15705358563),(538,15436898419),(539,15705333875),(544,1042420474522404676952757035030),(545,120403704692778),(546,292764765259038737),(548,57181517660198),(552,108202698242195238399959087),(560,1121523314298642585),(561,87418087071783),(562,33853797224887239108558920),(563,560846487607681651636061303842871993188384),(564,1621361844068098120),(568,1008889883709939743),(570,9187564036078280761520),(571,1117005969499996217),(572,1085481323140030609),(573,9187451442788792991913),(574,1035907085977788447),(576,1747451636638908488),(582,581900130225930512271197724686),(585,614090802635603750486280626208),(591,8634112117636982112294),(592,30226724577600827246051362),(595,59489078611643519304379446552884011050),(596,202317723664464),(597,202317723664432),(598,202317723467824),(599,1657386792259289136),(600,55009039670789640770813983),(601,30226060341671992343396383),(603,2564890625063095503373131948253274828727123999),(606,1491030),(608,15235440754),(609,111227595520068409375907920),(610,1837523629186318408),(611,2039922),(612,16711852146),(613,16711590002),(614,1745010),(615,1482866),(618,16174874805),(619,9150666053125447975027),(621,34155991682703462462791694),(622,206716307046488),(623,206716307046456),(624,206716306915384),(625,1693419987324829752),(626,12618117929806504124441),(628,1053965468711075873),(629,432),(630,544997684231733304),(631,41210611639171127985645151074597994527),(632,66526359593016),(633,508960090113040416),(634,34155069282441684479819793),(635,36574175444400737622622240),(636,213857293451270),(637,1035941727305842822),(638,216056316706822),(639,6862832853051513225232),(640,517972787999858726),(641,11142297321521979711530),(642,26039058466),(643,4206308040657774854162),(644,1012735900393213761052850970642),(645,1824007879146070022),(646,27448344610),(647,3449143),(648,15100747921),(649,53332488618016),(650,3547439),(651,413),(652,26374602786),(653,3186959),(655,9150666051479267508390),(656,1657386790581444625),(657,8855446074957417873520),(658,32439351566358),(659,66526292484121),(660,47834259308566),(661,3514655),(662,17594266599438),(664,3318049),(665,132506252435616),(666,3187043),(667,2332729674414680884921992781348896),(668,3186983),(669,27112800290),(670,463925740354986002),(671,20066369570),(673,162180246945798),(674,3219805),(676,3383599),(677,927828394858102817),(679,463901001343385614),(680,1058444879754149918),(681,72540862307588775084417062),(682,12482723874),(683,8855364976076176875535),(684,517972787932512298),(685,96718529974000387191210001),(686,3383607),(688,12281446446),(691,3547447),(693,131951999451169),(694,15054209559238154174514),(695,15100985398),(696,614090803521155609590000640032),(699,1008926173902356513),(700,19647110820264355939139598),(701,7140022254965532469084536254709792),(702,1842004685469507590),(703,30226576958603994689978374),(704,3318087),(705,16174874738),(706,54977863237638),(707,465561775529117575924051373723523234783266),(708,132506386235506),(710,123708548309149),(712,113808983597127),(713,711649014735487006),(714,111229698818183582588723271),(715,4169414573953047470114),(716,26599578134329822517215302),(717,3481935),(718,3514703),(720,1035908187906162790),(722,3383639),(723,3449175),(724,7718191154),(725,3514711),(727,508960090381549647),(728,3514715),(729,199018785882147),(730,120410215088242),(731,1080944184179867760),(733,1116972981198831736),(735,136903225057464),(736,1121523315305160857),(737,11437373169657520209951),(739,1053922586415644778),(740,14906635606648477761618),(742,136354005885043),(743,3449191),(744,1400676665629884454),(745,198464130662406),(748,503677388429974213412066381604505143140386),(749,1531950),(750,136905372606609),(751,86871888822305),(752,3481963),(753,1117016414861008953),(755,396364600662482975),(757,8855121781696299016225),(758,16712081633),(759,12322934001327489499150),(760,284752808613717738307371589654),(762,3416435),(763,1013389634442616855),(765,74962256262170965898117152),(767,7711284011697724391456),(768,1013426478417297472),(772,127006881923177),(773,123709018054809),(774,3416427),(775,544983388365463574),(776,1040445877024571527),(777,16617317556468447182921445626469335058),(778,420),(779,424),(780,1085481322938507406),(781,14698586259),(785,1058466322915647630),(786,10537304097),(790,14351922699557398528015),(792,36574249186331140179812377),(799,916185044347752594079337824315),(804,810742502202212376),(805,1751930493898842135),(809,14942074387581001416719),(811,32154296149512646684405254918941967258340066189318),(818,111838994743414111869878331),(822,1053962173532463302),(827,93693817303194937204064271),(834,5608458752491461664792),(837,13873608934620492783681),(838,3204900521145245383452451831808030),(842,614090801749844775826272550943),(851,10200817688),(853,222108462825515),(854,129207717535897),(856,819735405792378934),(858,837749804301860922),(860,123709286916303),(861,126455515504777),(863,927840490828922958),(864,123708950962329),(865,450392402021474310),(867,981864992377716826),(869,1008886590141939808),(871,98968060395688),(873,1751932692922097670),(875,8265123216606024179743),(876,74961665669069155716038686),(877,203417369329699),(879,62871780053915484859654166),(880,123707273224246),(881,1121523315976560841),(882,8855256894083166822423),(883,5866771764703640297614),(884,343),(885,8523382166934332252302),(886,48384350666774),(887,8120893496),(888,11142617126028152455182),(889,1002817873374779577945752330262),(890,66527433523256),(891,950359589014364275),(892,117279012911869340834086950),(893,371),(896,19109721485375612037220243545558081558),(898,1612415116274950179),(905,14698586226),(908,12987052816778589241376),(910,1008908579233275962),(917,127243685743014316140281890),(919,1085454381278830623),(928,34155954825249060334985233),(930,74961001311562375147143200),(931,1360178899908419598),(932,247614305093061503704348508178),(933,360331405596942367),(934,2028466291749552971558727704526862),(935,1824007880823816198),(936,1072086298937728802744458010638),(937,74962256073004392680521758),(938,1080987066475348001),(939,13355924644558925160495),(946,711652313672458273),(948,981884780364947479),(949,508960090112991264),(950,981871589849776161),(951,6287829257686260463036423700004898),(952,614090803558058118686878875786),(953,450392400612024326),(954,247723820377620494),(955,16174915784),(961,9150666053128802877545),(967,886437612163849164542370693178),(972,15052993577442018517068),(976,454633859402235799525011484633345714020370),(979,69520835506133846121111594),(981,66526963490841),(983,9150296712870456139806),(984,1116992772810154000),(985,12322934001327489499206),(986,196819561537571),(987,15101288608),(988,1072086300081431446061037387807),(989,450407795184123927),(990,11142342353119804121105),(991,1035947773545725983),(992,1630366294208208938),(993,1116981228945211408),(994,12987016787981637378080),(995,9150621011627119288416),(996,13577853039091116417041),(997,1058459725644046478),(998,2941215),(999,1896081969482571831),(1000,1666395091227172914),(1001,132506251927705),(1002,1058473471284658290),(1003,16617317563898506783108653454631108639),(1004,1693419987928932440),(1005,4464580488031405129753),(1006,75264524637605818181296335),(1007,842271545871089778),(1008,113648177709826071799971936),(1009,53332220182560),(1010,36573843430029008950460454),(1011,30225543778783187941187601),(1012,111230030850594452271398942),(1013,127008157278374),(1014,3481959),(1015,517972787932479526),(1016,131953677172766),(1017,1080983769819889776),(1018,116009685147786),(1019,66528037625944),(1020,12987016787981905813536),(1021,1121523864255914168),(1022,977397681265098894),(1023,819742001720664094),(1024,116562259992721),(1025,87971467567251),(1026,14698537099),(1027,3547423),(1028,11806425149669892284448),(1029,29319698144468883111936022),(1030,123709286514833),(1031,114363101986887),(1032,164715775270654772721044123430213499748383),(1033,7505070978810781734718419558088734),(1034,11142315338119512449038),(1035,747786512751789650465547075598),(1036,12617969311018801094687),(1037,436884901674221593),(1038,1020099166546597742856454406176),(1039,53332488683552),(1040,1013423728900579470),(1041,11437526296992653131814),(1042,936862535235395729),(1043,6125550174724662433780809840582690),(1044,725165861937872960),(1045,9150404799259298119702),(1046,1040445326866129038),(1047,3514721),(1048,1085491218744606873),(1049,1121490876490825758),(1050,247617327739705974598079340550),(1051,1020135437826175646525613670425),(1052,255041945181199821217651351566),(1053,13208413754460270542886),(1054,19109741775214669350266416369177460767),(1055,5756032705081003737119),(1056,80273610948672),(1057,1040450824827379878),(1058,123708950970521),(1059,14698537165),(1060,8302016705859263610958),(1061,70730425426523139070091278),(1062,3481903),(1063,123155906789409),(1064,13651108578535833821239),(1065,26391433527334),(1066,1914056233065988110),(1067,9150670547930727268383),(1068,12322780866295170981919),(1069,1085494517279613073),(1070,8855364983771751915550),(1071,4169432570756887560206),(1072,1697887849535553558),(1073,240186664156269352916145717279),(1074,10551830369978246414353),(1075,1116992773347090489),(1076,26297162157928485549760526),(1077,255044967754003262176997089294),(1078,91282754745888277596069930),(1079,26296202859679909463449614),(1080,32438814629902),(1081,463901001410535438),(1082,132506252378321),(1083,123155906756641),(1084,8855148803294063091727),(1085,1116992769656299574),(1086,1117015865104736310),(1087,1932160251974828183),(1088,1117015865104793657),(1089,136904298848416),(1090,126458401448070),(1091,8634112177563386011744),(1092,3383631),(1093,34155733468823776454246414),(1094,9150598484287764537398),(1095,1121528813467664568),(1096,131952066560054),(1097,96723215973969593341706272),(1098,8301989706252201885760),(1099,120402429534230),(1100,1117015863494377505),(1101,12618554794363924774934),(1102,1085494517078286505),(1103,8486322008206566809616),(1104,62871780463815627174445190),(1105,69520835506141543776247850),(1106,8633787858466026315806),(1107,8634112141279501893662),(1108,711630866820227102),(1109,14508844000472858901004302),(1110,132505111175335),(1111,132505715417264),(1112,3481969),(1113,1896081970556313655),(1114,72846304000435343800713352),(1115,1040455772629557383),(1116,72544182757539843632652302),(1117,9150422813659485626426),(1118,3449203),(1119,136351858475181),(1120,833263249520951440),(1121,113812741693455),(1122,30790016974870),(1123,15101141152),(1124,11437499269896189689875),(1125,1693419986854797337),(1126,11142315338119445266446),(1127,1117021357562339383),(1128,8892168412026620747834),(1129,544983387359035417),(1130,132506252411087),(1131,1116976274834137143),(1132,9150639005139001606187),(1133,111834272372427642328793138),(1134,11437499272096421175334),(1135,13208332681418425950255),(1136,1630361893946744879),(1137,36574175444388092030746649),(1138,129207784038539),(1139,96718234826095207838384153),(1140,4422015933996830290956369585766431),(1141,96723216208173269390852128),(1142,927828394320977935),(1143,264949393729489235330996625426),(1144,450406147326279714),(1145,113652309244505347708354632),(1146,1085481323139809415),(1147,8855473083357954695207),(1148,11142189240628413808657),(1149,1080959577744744497),(1150,1080943079768596527),(1151,15772377295),(1152,544988887064903712),(1153,1053968764360220736),(1154,7674777888649368551563),(1155,1855545175393804336),(1156,123155906723873),(1157,1693419986183716889),(1158,123709018071197),(1159,136904298930380),(1160,454633859523945113938808465196839636058135),(1161,1013409982253522998),(1162,136903694032953),(1163,8596943934656338837640),(1164,614090803299299220424373952544),(1165,13577312598339738935343),(1166,8486511180284925698087),(1167,9150593953745940783137),(1168,4243043903368260231190),(1169,15101263905),(1170,2332729662021641504678177730084870),(1171,12987016787981636993041),(1172,15772377293),(1173,124259109585010),(1174,86441406191734919298015257),(1175,13577731441902855397423),(1176,6715263390866586460175),(1177,65893319875754501448589363),(1178,8634062631376522936435),(1179,1121523315976298665),(1180,1657386791789404177),(1181,127007620407462),(1182,14698045554),(1183,1121528813870252208),(1184,7718322258),(1185,123709622419609),(1186,1657386792259428431),(1187,1080987069696835665),(1188,62871780463815627778539664),(1189,1117015862554853409),(1190,927828388952268815),(1191,1085494518957400233),(1192,1657391190909968432),(1193,1035925232752582790),(1194,1017933374499733618),(1195,129208119771250),(1196,4169428061659701960721),(1197,206724829847640),(1198,114363102478471),(1199,8855220860884946976800),(1200,136903896195272),(1201,75263602079690012673384598),(1202,56220363783315980888244255),(1203,1794131),(1204,15772319944),(1205,6125901788082387373775800200724527),(1206,8264934065427245498401),(1207,5801279234161443785724697627803695),(1208,13208413754460270772294),(1209,1794253),(1210,1121523315976634537),(1211,1121523315976364201),(1212,7718322226),(1213,1044962121035997319),(1214,9187564043226314383566),(1215,1053962166686146591),(1216,819754099772031030),(1217,12618090908207934595091),(1218,8892384605701536342214),(1219,9150666051479267909830),(1220,100949475365906288218857546),(1221,91277699860570041028329486),(1222,56826829551951518652948251692926943247),(1223,1794261),(1224,355801964828868625),(1225,1657391190909968464),(1226,436899197472727065),(1227,8634058125577939419334),(1228,16711778504),(1229,918844285683703957),(1230,513468638348206114),(1231,71032915243979706371031154),(1232,1008908581716049953),(1233,513468638280433670),(1234,123709018054801),(1235,123708816728209),(1236,136354006106264),(1237,113648177709826069248819256),(1238,7600761145750876053526),(1239,87971601694743),(1240,450381405495681042),(1241,91819019985034),(1242,16617195862012337906097615151594356742),(1243,8634062628073960980595),(1244,203424885792850),(1245,1035947225267167434),(1246,1504253408134668358),(1247,1544801198547673144),(1248,14698512584),(1249,8264852994036614610977),(1250,1794123),(1251,114363101405199),(1252,1058473471284396146),(1253,2312449737668424247267662166745103),(1254,14698561611),(1255,13577344132334766915618),(1256,123709554925721),(1257,3204903001861654426473624013897758),(1258,199026302345258),(1259,827014676003959742973000204302),(1260,111834272426527463511162930),(1261,136904298848460),(1262,30226318681666765529079842),(1263,16174973128),(1264,6643924998),(1265,10551929453568162258958),(1266,12148015261),(1267,1044962120432017577),(1268,123708950945937),(1269,544988887132012576),(1270,544988887400448032),(1271,116009215434899),(1272,12322861933837510909966),(1273,13826089131),(1274,199026302345314),(1275,8080498149338524049522),(1276,123709555335282),(1277,1765440743830511622),(1278,1630361895557636173),(1279,24227119138),(1280,203424348921954),(1281,1666452266368720999),(1282,9187564043223495475352),(1283,15772377227),(1284,1121528813870252205),(1285,7600842271569211555862),(1286,132506252378272),(1287,463918595677175822),(1288,136354475475033),(1289,299615645461887276137289482254),(1290,1044962122311344334),(1291,1053962723154034826),(1292,66526359511065),(1293,8855274924974552252467),(1294,8560329705972183711912),(1295,1666452266368647218),(1296,767579045237236939775961128998),(1297,229262872109154),(1298,517963990832963606),(1299,981886985562406943),(1300,450409992798068742),(1301,1121528814004502732),(1302,136903761952921),(1303,1121523865665241272),(1304,436892599731879950),(1305,1044962122311000233),(1306,9187564043226314375342),(1307,1945617168411000880),(1308,819738700904136727),(1309,284756435391235138336973930502),(1310,837768498281513018),(1311,13577348635934461534255),(1312,65288746528717261354746001),(1313,75263602025646816876478609),(1314,1630361894282436650),(1315,1657386790648553519),(1316,1040448076048335047),(1317,1058460275534569670),(1318,136354476007629),(1319,936862535235281031),(1320,36573695829055371668422690),(1321,810742502202261534),(1322,8523413684433464967302),(1323,114363102503054),(1324,123709756268701),(1325,65288783381671362860073107),(1326,69821590910728050070388750),(1327,3689560502618174930959),(1328,10670751777),(1329,936862535235526801),(1330,71032952232041246404968562),(1331,93695994163116321102151711),(1332,74958713771164452752982032),(1333,98967590600768),(1334,9150296712871999447073),(1335,1040455772562309254),(1336,109412029908202684592807978),(1337,5030631862445970728469795275399201),(1338,12214599734),(1339,10671595673),(1340,1085491219483164848),(1341,63229100089386),(1342,8634112154473641828406),(1343,13872496541113814622295),(1344,62870636635070971071570062),(1345,936862535235256395),(1346,15100805209),(1347,136904298463385),(1348,8634112167667781189674),(1349,179772432990214),(1350,123705595469969),(1351,1116991675178483832),(1352,1085494518957547689),(1353,8892141388778314014750),(1354,69521499588894111385903146),(1355,132506252411092),(1356,229255355842602),(1357,136904835915980),(1358,8486484121854260404266),(1359,15101263953),(1360,8892344068353730928655),(1361,1058472916629209118),(1362,12281397278),(1363,8855364996965891448886),(1364,7600878300365559554063),(1365,9150593986729276547159),(1366,1035951069262037025),(1367,1058472370161959051),(1368,70730646787462470421659686),(1369,13355924648408021327914),(1370,767553655654936990042380681250),(1371,3689668600005354905634),(1372,202324166189104),(1373,124806650757288),(1374,98967590600871),(1375,1035951070201561121),(1376,4464621008333423632416),(1377,896339319089276680707082936350),(1378,103367622207080622914215958),(1379,1085481323139833991),(1380,8855148803289835233310),(1381,1116994972370542650),(1382,11437499272096421175318),(1383,108203325485551235583762470),(1384,1053941280395296874),(1385,8486430115490425069607),(1386,119859250954271),(1387,75264524642109965081100456),(1388,8634112117636579418167),(1389,83566574952471),(1390,1013397887693037601),(1391,8633913996085943459883),(1392,72543814246066556087255072),(1393,517946396499173398),(1394,1008905284121591904),(1395,15101288481),(1396,837756402310529047),(1397,100065758928919),(1398,1035926881885814886),(1399,8855274856800871374880),(1400,199025228603434),(1401,9150620988537844391975),(1402,1302574),(1403,1085495067438088337),(1404,100949106358957323512569887),(1405,11437373169657520111647),(1406,708167596529302768272017711126),(1407,123705326305296),(1408,1008926169741352991),(1409,8265069173412978876431),(1410,23878056036510077672480790),(1411,954876934013198478),(1412,131951059410991),(1413,41210956502041063582617891829455257631),(1414,393710270900628054968514125842),(1415,12322888959833724805134),(1416,70729760983439720719966239),(1417,91284894117785883143168038),(1418,1630423468812492847),(1419,66528037625936),(1420,16711852236),(1421,747746615026361894596247896098),(1422,1116992773615525945),(1423,114363102445583),(1424,1040445877024596103),(1425,9150593914710593634336),(1426,1040455772562309263),(1427,103371717906723774963310614),(1428,8634058060696819982379),(1429,127008760971369),(1430,10551893412126692392977),(1431,747788327911460495553596801038),(1432,113809185431598),(1433,75263934238175830177488929),(1434,86441406191725022686732313),(1435,123708950913169),(1436,9150422813657874776121),(1437,12214255649),(1438,792727004046802990),(1439,554645500462513224877413023777),(1440,103366958025213128301256783),(1441,74960116142597749432852513),(1442,123708950945945),(1443,15100780697),(1444,129204830994486),(1445,136905372737696),(1446,579426063720700743885124935727),(1447,136904298438809),(1448,123705796829329),(1449,1117016417209942168),(1450,1693419987928932408),(1451,1630427866859003951),(1452,108816532174566936611143718),(1453,15033679905),(1454,767614100285683728870908674079),(1455,279804674422274725315143262222),(1456,15704342561),(1457,117581244339748101895807014),(1458,1085494517682217105),(1459,111829881542927794162778146),(1460,71281879755114957355887147559145455647),(1462,132506251944081),(1463,132506251927697),(1464,1499182),(1465,15089792469102850465807),(1466,15100805273),(1467,1085495068646301872),(1468,15100797085),(1469,108202661326189092844003375),(1470,1116992773749678110),(1471,916110389599664489782082723874),(1472,13355960682153647759407),(1473,1072086905319131526619818442786),(1474,30226724577600827782922274),(1475,10537345169),(1476,1117024661197946937),(1477,1013412174632255504),(1478,74962256262181963698995232),(1479,1121528812259319953),(1480,711652309847171095),(1481,1058470170803470504),(1482,30830486416546750760370182),(1483,12618550336945597931607),(1484,126457662201920),(1485,544971292999606294),(1486,9150404794861318774800),(1487,74962256073004386170961950),(1488,91281500151093737711550502),(1489,4543710391618961674428937608101919),(1490,67707446794747194810564639),(1491,119859250970688),(1492,1523770),(1493,1008926175781453855),(1494,614090801750051959004069101598),(1495,1085496718316478578),(1496,1360119526280519694),(1497,1121528813870317752),(1498,38219726894767858523100628846864089120),(1499,12027736552154121953286),(1500,391858252256043039),(1501,326707296161442385986876745559641333956639),(1502,1117012562408857631),(1503,1085494517749383337),(1504,16107659376),(1505,3948053645617617387566),(1506,1080950781651591198),(1507,38219726728866967743960222044709830688),(1508,12482994207),(1509,100610615795727),(1510,3763586180688917053446),(1511,8634098644228005576842),(1512,113643491624268673533354039),(1513,13577515269119130476559),(1514,8855364983772758269967),(1515,74960116241692341310070841),(1516,1080962878159519856),(1517,111829881506892948957519927),(1518,981834202427785288),(1519,594263812443248440205612670990),(1520,12322785372643577421855),(1521,2332729671694228797331117218906127),(1522,41210956487182760796216418654094622751),(1523,108203104088588605979025455),(1524,8671010155020405497970),(1525,1053962172055666794),(1526,981897980947972174),(1527,9150639005135377129515),(1528,8855491099955487432747),(1529,7600896314764337471503),(1530,109416420787264120301248559),(1531,1117012566838542367),(1532,12618036865563303231567),(1533,8043428983966091583535),(1534,166029410197518),(1535,981883686357368922),(1536,1080966172667240479),(1537,8855473096552094556231),(1538,1080983764853022751),(1539,1080983769819512863),(1540,37222805907839945487623500226755821599),(1541,9150666047629634748470),(1542,981897980947316767),(1543,119859250200607),(1544,1058472371437559947),(1545,69823804938906642385535142),(1546,1035947767908229151),(1547,544997684231807063),(1548,9150620988537374965814),(1549,1040455771018895529),(1552,8486322015906839584791),(1554,217903743965704379781087436817),(1556,1117024664016519257),(1557,1117015865373171770),(1558,91277847339953085911261201),(1559,100949475365906288218857486),(1560,1540347076943732758),(1561,1058472370161983627),(1562,1035914782559707169),(1563,5829828728713110102049),(1564,102262702350425),(1567,7674777867756701311112),(1568,10671595665),(1569,1080977166776803392),(1570,8855274878243026100282),(1573,59485265268544222981318674349803323398),(1574,648580474184785984),(1575,55497419007054343473973257905663180870),(1578,9150296712868308394014),(1579,1085462078800461854),(1580,9150638968851158327395),(1583,10670833718),(1584,12322906976431257542670),(1586,1020135437826175645975857856537),(1587,1121498023584948377),(1589,130875075059018910893596686),(1591,708163967759149717407607816223),(1593,9150296712869919252510),(1595,8634112156672665083962),(1597,91277847448039477437923375)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2567062 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26125b5c43d1811 0x106c1d4831f0626 0x123c6068b6b0692 0x279a18fc2df1616) (w 0x133c51e49e788de 0x18a45b28a3d893a 0x10c35987230fce 0x30ac2ff4b0b84de)) (q (w 0x7b45bb84b50e42 0xb443968a3d08de 0x42c38b8b0b04ea 0x2efa18fc857063e) (w 0x3e418f44b583da 0x5ac02388cc863f 0xfca2ffc45b0646 0x23bc0bc85410a8a))) (q (q (w 0x3341c28545843a 0xa4c1d2839f018e 0x207c48082ff130a 0x196459b87791556) (w 0x18cc2d5834d18ca 0x10c3f384190a2e 0x123c13782430efe 0x1c7c3bd86c5087a)) (q (w 0xc7c3ac87850e6a 0xaf40e9485785be 0x1de45558bd10e32 0x74e3c282390d8a) (w 0xd243e98c650cb1 0x157441785fd03a6 0x90c33c85c30aca 0xb7c3ac84a5087a)))) (q (q (q (w 0x7f439a87850472 0xc7c38f88570e0e 0x1de4555880a83a7 0x2efc5bb8293064e) (w 0x2ffc237889d03da 0x9d41218769099e 0xb7c3ac810b093a 0x74e0e9831f10ae)) (q (w 0x152c20187d30ce9 0x84c5d541ed8216 0x4ac16f81ed023e 0x144a0e9cc0f03a6) (w 0x13cc16fc41916d2 0x1c6c3908729065e 0xc7e38f87230d66 0x215e19782dd16e1))) (q (q (w 0x1d643c287810ef2 0xc7e0e9831f01f2 0x90a4c2c64b0a09 0x1de43838b0b869e) (w 0x2f245b4c7850f02 0x2d4218fc1d3063e 0x14445a94b51828a 0x18cc5a9c1450736)) (q (w 0x17a43c08ad50a42 0xc7c5e487590a2e 0xcec40e431f83a6 0x1c04121481d83c2) (w 0x2dae3598307087a 0x44c5bbcb5f16e1 0x1c84359872316d6 0x1f9c5b84b6b8e52))))) (q (q (q (q (w 0x1acc39186291793 0xb2459b8b3897ff 0x2cde5ff826f0086 0x74c38f8b6b0e52) (w 0x303607c8b6b863e 0x1dfc0c1c3810305 0x694191832117ba 0x2c6c4838327066e)) (q (w 0x2d7c0ee82dd008e 0x145c28a826f0086 0x87418f843d09d6 0x1e143bd86c516d6) (w 0x30343bc81d30f02 0x10c11e824c96d7 0x2d4413786590c66 0x9363c28679168a))) (q (q (w 0x2dae18f8b6b181a 0x1c82606c1d3180d 0x307639682d109ee 0x303407c8c1f9856) (w 0x2dac0e98b6916d6 0x18a44f48ad496d3 0x2da460682d10362 0x19ba606c31f16d6)) (q (w 0x3e46064c239226 0x309e0d88780981b 0x18c40a288490cb1 0x208412182930cf2) (w 0x10c613863300ce 0x1e0438382391582 0x2da4606871f0f0a 0x74c18f830716d6)))) (q (q (q (w 0x18c40958baa8c63 0x19e407c8b8a8cf3 0x212631881270246 0x19663b685110cb1) (w 0x18c4091810b1092 0x1c82318cc0f0cf2 0x19e638d872d10ae 0x20d23b6c32f08cd)) (q (w 0xb7440f8051066e 0x30ac137804316be 0x1c8c359872d0e42 0x20d60e98c0701f2) (w 0xc7c41a8b371801 0x10ec255483583a6 0x20d607c88349093 0xc8c190818317b9))) (q (q (w 0x11c1938335066e 0x10c0ee887105ba 0x60e3c0878504de 0x77459bc1a51635) (w 0x13ac28a826f0086 0x10f40c1877f16d3 0x1dec362831f043a 0x74c41a87810e3e)) (q (w 0x60c12687788307 0x1ca20c1c31f106a 0x14343cc41d3983e 0x1c2443e84f6849b) (w 0x90c28385c2863f 0xb44275856701ee 0x18c439186b30dfa 0x1492318c0f90306)))))) (q (q (q (q (q (w 0x1e1438382390ed2 0x303c0c186310e3e 0x42c5c589a08307 0x3e40c18123024e) (w 0x18c432c85768c63 0x60e0c181230216 0x672318c4cd1019 0x10c44e480fd1336)) (q (w 0x125c55e419d8712 0x303a0bfc4cf02fe 0x27144f841838306 0x1c6c3908629009a) (w 0x151a32cc4190b3a 0x1f9c3204547825e 0x1ca23b4c79b0dba 0x2744a246798cf2))) (q (q (w 0xeec2f485670bea 0xf44f68901077e 0x1c8c60e851709d6 0x1c84197872d0d66) (w 0x11fc33c82d10dfa 0x27624787290e36 0x145c41ac5e90ed9 0x266e3d686dd087a)) (q (w 0x1eb44cd81dd16e1 0x27c600885849337 0x1b5407a8a070b6e 0x123c0c180a30f2e) (w 0x123c4cd8857013a 0x266e259871490af 0xa0a5b5c79b0dba 0x442be85cb0856)))) (q (q (q (w 0xfa450383650b6e 0x286c05186d508fe 0x1462141c43d0306 0xa942c583410d5e) (w 0xc6c51889bd00a6 0x17a42ce89450876 0x106448083bf0776 0xcbc27985130a2e)) (q (w 0x10f442b8b6b0506 0x274247818307ba 0x2d7c02887728507 0x157c2fa8a1e8b17) (w 0x14d429c842b044e 0x1c0c23b81fd0a0a 0x1af42c5804304de 0x10f414187630eba))) (q (q (w 0x274247818308fe 0xa0e19782dc844f 0x1b24215cbcb16ed 0x14d65d1878d0f0e) (w 0x89c36487870eb6 0x17ba04ec48f013a 0x12343a882d30b3e 0x30ac3f1422783ba)) (q (w 0x123c246c729065e 0x2ff43b945398e42 0x17f428a895b0abf 0xc2c28b84eb019a) (w 0xc2a42bc3b300ae 0xcbc113430b8766 0x15c3cd86dd0f5a 0x215e42b8242844f))))) (q (q (q (q (w 0x10c113826f0086 0x14e404e843104de 0x24f42dd4b77891e 0x10c0d685b5030a) (w 0xc2c2188495044e 0x90c1b381830486 0x2740c1848f16ee 0x89e02b8b5e830b)) (q (w 0x1b243c3848f0a69 0x6720c2c539030a 0x125432a814102fe 0x251c0d0823d0cea) (w 0x7743ad876705ba 0x123c3b1826f0086 0x1c0a04ec09d030a 0x123c3b1809d1616))) (q (q (w 0x2760c287670eb6 0x27604e88ff0305 0x90a0bfc3eb0305 0x123c39b8c431646) (w 0x5ac5d0409d813a 0x60c47f809c830b 0x18a40a387b6813b 0x42c20387e715d2)) (q (w 0x952185c6b30e46 0x22f412d856d1796 0x1cb420c86150a56 0x11fc21e86dd0ece) (w 0x193c4a1841a86cf 0x16b418784e5064e 0xd940ee87b90b3e 0x2f2c13783e90086)))) (q (q (q (w 0x1c8c359871b0e52 0x90c24783671252 0x5fc1698183013a 0x504193841c86cf) (w 0x1a0c33180a3061e 0x3040ee88fb0b3a 0x10c20388710832 0x90c04e8bcb04de)) (q (w 0x60c0bf82d3091e 0x2d4433a417f86ce 0x9bc02187e70c5e 0x2740bf875d0d7a) (w 0x1d9c5b5872c82ff 0x144445d80e086cf 0x7fc00040e1819e 0x13d407086288003))) (q (q (w 0x1ca437e82d1019e 0x33c5cd441d8e36 0x90c20e8c2309eb 0x60c0bf848f06ce) (w 0xb2c2da417f813a 0x12541c4841b05b2 0x60c04e82cb8862 0x60c47f817f0a6b)) (q (w 0x304305865082ff 0x6c2be858f054a 0xc3c42c8327056e 0x10642ce83eb05a6) (w 0x42c4a684070ce6 0x1adc04e8183087a 0x2760bf87310e2e 0x14b407a80531249))))))) (q (q (q (q (q (q (w 0x158437f8243019e 0x1c5c35b843d013a 0x23fc29a817f0e62 0xeb43a4409d8306) (w 0xfa41b285290746 0x5fe20c85ab01ea 0x16740bf832b076d 0x2c0c086817f8832)) (q (w 0x123c3c6826f0086 0x22644d0815b0306 0x100c09587870d92 0x2b8a152c09d0216) (w 0x2cec15bc881019e 0x26840ad82a5061f 0x23fc04e810b0256 0xaac45a42a58306))) (q (q (w 0x1244389829101ca 0x672072c035175e 0x942155c187092a 0x6743fa8181099e) (w 0xaac4cf84950712 0x1b2c01a80e5033b 0x47c0c18a07127a 0x42c094884f10ee)) (q (w 0x396152809d0256 0x94608f810b0845 0xb4c5e581dd03dd 0x152c1f583270086) (w 0x2dd4210856b04de 0x3940858251023e 0x18a20f7c183013a 0xa9659d8b4315c6)))) (q (q (q (w 0x48c08f8b750c9d 0x2b8a155c09d01ca 0x47c5ba8423862e 0x144421145359676) (w 0x2cec06782a50556 0x42c093815b03de 0x60c47f80e5013a 0x60c16580e483df)) (q (w 0x3960c188ff03de 0x1674085894d076d 0x24920f7c7310832 0x179c40c829b06e2) (w 0x7bc2b08b3b019e 0x123c62184190b56 0x1adc0c1843d0e62 0x56c39b83b30e2e))) (q (q (w 0x23fc04e80e50e86 0x123c0ce41ef8306 0x281c49e8c37006a 0x21dc339811f0306) (w 0x27439b810b0252 0x1bc20cec1ef01ca 0x250c288842501ba 0x25340bf80c10ca2)) (q (w 0x1adc08f8561037a 0x145449487170e72 0x94439f873109d6 0x1d0c0858183033a) (w 0x37604e815b01ca 0x37459d80cf0a69 0x274072815b0e2e 0x2760c188ff033a))))) (q (q (q (q (w 0x2bc0c1819d0596 0x274015893d1082 0xae0c180e5140e 0x1c84394832f13d9) (w 0x1c8204ec71b0e5a 0x24d2057c72d0826 0x60c24d83e9071a 0x2af460940dd8056)) (q (w 0xa3449a40e589aa 0x10dc24d849d01ca 0x5e2072c437129e 0x67600c817f8a86) (w 0x77441a85490391 0x1e443d688d900ae 0x7be02186dd0ece 0x1c6c39082830e51))) (q (q (w 0x1e944d888cc84a3 0x2ff407a81dd0f2e 0x145402b840710e2 0x162c3b142a589d6) (w 0xa96152875d0d7a 0x942155cb0316bd 0x9bc02181ef054a 0x374128c02b087a)) (q (w 0x18a45c38670854b 0x1ca42bd881d071b 0x145c2de871b0e42 0x14940658772876f) (w 0x1b543cb87111712 0x10962ca89bc8847 0xc6c29ac43b1289 0x1fe42798387084a)))) (q (q (q (w 0x10dc0c183dd07f2 0x167428b85e90b7a 0x14e601584230832 0x124c2a1c1fd1569) (w 0x1d7435e84770e06 0x10f430a850f0a72 0x220456085428a73 0x14e436487870e12)) (q (w 0x143c1b383b70846 0x10f406e82a50c2a 0x2684187815a854b 0x774425430f8216) (w 0x1e34137804300ae 0x100c095830f01ca 0xac0c1810b054a 0x3d40ce88cc81cb))) (q (q (w 0x8742b0894d080e 0x1cc435b843d0216 0x20620cec4eb0a2a 0xfa412183650766) (w 0x1bfc20c85ab0306 0x1c5c3a1873d033a 0x109418d42a58056 0xa96152873686cf)) (q (w 0x9404243b781ca 0x5ac22d8a6f164a 0x253440a88cd03b2 0x1cf438b84370ac2) (w 0x2062042c4eb0a2a 0x56c20c85ab12ce 0x108c0428b3a8847 0x47c0ad81290766)))))) (q (q (q (q (q (w 0x3943a18737076e 0x21601581830216 0x17fc153861b0521 0xe4432080e5869a) (w 0x1e6c13788470086 0x14543d4872d0dba 0x10dc45b85bb09d6 0xede0158183100a)) (q (w 0x299c4f180150ee5 0x1854295850f0486 0x1cb41db87150832 0x14b21dbc79b0dba) (w 0x1214329811b019a 0x297c3a844238a76 0x10c1698422890b 0x108e048826f07d6))) (q (q (w 0x119626e82bd08c9 0x1c9c35a84230485 0x22dc40287230d66 0x297c4384539886e) (w 0x171c04882770a87 0x152621b88b70da2 0xf9c2a282d30b65 0xe7c066836506d2)) (q (w 0x17fc14989830dda 0x9bc02184f10a92 0x201421b83dd087a 0x10642d584eb0a2a) (w 0x23ba2a2c03d0c1a 0xbfc2a24549979a 0x2404209895b064e 0x145c2fe85bd0766)))) (q (q (q (w 0xedc01e860d0a72 0x60c01580850486 0xe4407286348a8b 0x145413788470086) (w 0x22dc36587870d92 0x14e42a2878b100a 0x18342758183086e 0x3960158085007a)) (q (w 0xb443f183df0de9 0x10f435987211856 0x135415a88f28a73 0x127428c8bd70baa) (w 0xad6357895b094a 0x145c2fe843d096a 0x2d9415a454589e2 0x151402183910c4e))) (q (q (w 0x256c275843d09e2 0x240419385170bfa 0x90c1d987cf0d5e 0xadc38442b58c2a) (w 0x39429c8243056a 0x39604284a5076e 0x1e6c36e88d91635 0xe0418d42b58086)) (q (w 0xcdc02382b78dd6 0x17ec0578b5f120e 0x1c8c359872117fe 0x145c2de824307ba) (w 0x201445b80a903ba 0x9bc02180850306 0x2be015843701ca 0xc6c1498369073d))))) (q (q (q (q (w 0xc9c19b895b0646 0x240420983b3120e 0x16ac28b85fd0b7a 0x1e1c59b43698832) (w 0x11c1b4878b0d92 0x77415a80af10e2 0x22dc13780a90086 0x20141ee843d043a)) (q (w 0x13ac28a82430306 0xac21b808501ca 0xec415183a6815f 0xfa444b858f06ca) (w 0x299c4f180150afa 0x1b743c88715019e 0x143c20c85ab0a56 0xe042cb42b58c2a))) (q (q (w 0x17f41d9895b0dd6 0x10a29cc9010a2e 0x14e4023806716be 0x1abc388881d0c4e) (w 0x18541d9895b0f9e 0x170a29cc5170bfa 0x14e4384888103fa 0x143c05781d3056a)) (q (w 0x10f407282430c2a 0x2be04283070306 0xc3c072c031167d 0x47c43b884f0256) (w 0x214402810b015e 0x259c1cf40af8306 0xc9c2ff829303a7 0x24041d985150b56)))) (q (q (q (w 0x158412184eb0832 0xad639e8717086e 0x278c1938313163d 0x201c1218b230766) (w 0x1cdc3a1808509d6 0x21415a80af0dfe 0x1cdc01587430306 0x2b431242b5815e)) (q (w 0xd345908c37061f 0xad443b884f0252 0x60c04288050216 0x28ea15ac0af0e6e) (w 0xa4c1d2839f019a 0xc9c19b83350bfe 0xecc39c86b71646 0x10642d587430e6e))) (q (q (w 0xc3c42745398ac2 0x42c103853910ee 0x13ac28a8437100a 0x1372187c73d0e7e) (w 0x299c0b5845708ba 0x17f418786ff0626 0x13ac28b83b30ace 0x1d0c39b82b50486)) (q (w 0x10dc04280af0e2e 0x1792042c02b0306 0xd7c0ec84830ea2 0x1c4c2c4846f13ce) (w 0x9bc02188d900ae 0x1d9c3d486dd0f36 0x2140858899084e 0x2a3a057c1830056)))))))) (q (q (q (q (q (q (q (w 0x2bc4a784cf093a 0x27f418d40af810a 0x2bc13781ee856b 0xac0858899087a) (w 0x7be15689e6815f 0x201449e85890b76 0x22dc2dd430f8306 0x21a22bc8050612)) (q (w 0xcc19380d91422 0x25ec22e82ad0c22 0xcc023885e8067 0x2f3c4bd845d033e) (w 0x10c46c893d0b76 0x115c18787ad04de 0x2140c180af100a 0xac3c8810b1132))) (q (q (w 0x1e6c36e84b28067 0x1cb40858899010f 0x2be3b380330e2a 0x16ec187c2ad1139) (w 0x133c13a893d151e 0xc0a29cc805093a 0x163c2d183b10546 0x4407a857d112e)) (q (w 0x24f412185bb019e 0xc1c40284190b56 0x1e440198715015e 0xf7421e86dd0e5a) (w 0x1962019c183010a 0x11bc4f3835f11a2 0x2142678713147a 0x7743a840af8306)))) (q (q (q (w 0x1714137804300ae 0x1ca419782430e32 0x1acc38d8721015e 0xcc42b80330e46) (w 0xc9c0f9862e815f 0x1af43a286bf0fce 0x133c24e80af0eba 0x214121826f0086)) (q (w 0x196c1228634815f 0x127429387e715ca 0x1b241378043099e 0x90c05782a38f0e) (w 0xaaa057c033010a 0xaae3c386c90216 0x212a057c0af04a1 0x9bc0218b0304f6))) (q (q (w 0xac08580af0256 0x9460658114815f 0x8e4277885b13bd 0x90c1d9871309e2) (w 0x60c0428033015e 0xc0e057810b04ea 0xd7e29280cf0485 0xc0c39087091102)) (q (w 0x123438d4303815e 0x13d4605448d8606 0x2bc019848d0486 0xc0e0578ba50606) (w 0x2cec06788810a49 0xc0c0ad89a10256 0x18a2057c10b015e 0x10c35a87e71642))))) (q (q (q (q (w 0x1c8c402826f0846 0x240430683270d66 0xc0e3938243007a 0x150c119844f1699) (w 0x244184820901aa 0x1f9c31d8b210b8e 0x82640286d10cc2 0x8242a4811317f9)) (q (w 0x149c02184f1046a 0x145410e843d04de 0x82606680c709d6 0x17f4193895b112e) (w 0xc0c1d985171202 0xc0e0c182430056 0x2bc18182a30485 0x1ad2151c0850066))) (q (q (w 0x249c3148b21127a 0x240419388050e52 0x90c1d985170b7a 0x1b440ee85428607) (w 0x71c36a44238f4a 0x6942a4844f8296 0xc0c13780430846 0x145406380cd12b6)) (q (w 0x145c27588970bfa 0xac21e82430766 0x214057821d0306 0x1e32181c2a30066) (w 0x1c84364878716d2 0x10f415183030f16 0x270a151c21d0056 0x21dc427803113ee)))) (q (q (q (w 0x2014042810b0546 0x13c2151c183015e 0x133c5eb43038472 0xc9c25a8423893a) (w 0x90c1d9890109e2 0xa8c019810b04ea 0xd140c4448d810a 0x13d41214189854e)) (q (w 0x1b2c1878ae4868b 0x127413a893d099e 0x2bc40280850216 0xc3e151848d0306) (w 0x2c84246c93d0d61 0x2074193862709df 0x2014388851713d6 0xa8c12183b3061e))) (q (q (w 0xcc0c18085015e 0x150e1d98896861f 0x90c1878545819e 0x1c22187c1830066) (w 0xa8c1878721068a 0x133440040338066 0x4ac49e86cb1642 0x2bc40280330252)) (q (w 0xce0858183010a 0xa6c0bf40af854a 0x73408683a501ea 0x106427585ab0a2a) (w 0x2534057815b0766 0x1adc21e810b0e62 0x69410e87370e86 0xcc39e87170ac2)))))) (q (q (q (q (q (w 0x273403f40af8056 0xdec1848427021b 0x2bc40282070547 0x60c0428561034a) (w 0xcc015873d0e2e 0x2be5b9852c810b 0x2bc06580c50315 0xa961dd82b4815f)) (q (w 0x184215ac5450485 0xf44420833f008e 0x20141b2837b06ee 0x1cdc15a8742861f) (w 0x60c01980850dfe 0x1d9c11387ac8067 0x2d7a042c79b0dba 0x1c8c359872917e6))) (q (q (w 0xe6c47642b58216 0x14ac0858115135a 0x1d742a443458832 0xe7436d874b1622) (w 0xd1406380cd0732 0x10f41d4841b064e 0xad430a88bd0066 0x144432a43458056)) (q (w 0x42c08a840711da 0x334089855e86f7 0x149c1a2895b06f6 0x145c2fe821d0486) (w 0x13ac28a84190a56 0x9bc02182b5010a 0x1cf21a2c03301ba 0xac1a28717033a)))) (q (q (q (w 0x24b42888666833b 0x1c6a1a2c7670ed2 0x1444476430b8616 0x33418582cd0abe) (w 0x256c1a2883706f6 0x13ac2fe852b0a2a 0x90c08585170832 0x21d454b83a9094a)) (q (w 0xcc13780430e26 0x198a0cec183033a 0x10c0ee88fb0a22 0xb340898870859b) (w 0xad4295852706f6 0x90c0198419010a 0x676137819d0086 0x3d4066817f1199))) (q (q (w 0x90c27584070a2a 0x1cf42b08731129a 0x42c0ce86b70e2e 0x5fe10e802b087a) (w 0x6760198ae70305 0x1034147417f82fe 0x2384330430b8216 0xedc5f2860d0a4e)) (q (w 0x9bc0218243007a 0x211c4a183a90692 0x235401583eb05a6 0xd160c1803302fe) (w 0x19440d280c10dbd 0x250c1a287170e7a 0x211c121834911aa 0x60c13780430056))))) (q (q (q (q (w 0x2a7a1a2c17f0066 0x17a42518a470b9a 0x2c5439e437b8a2e 0xf4306837b0e2e) (w 0x211c02183450152 0x60c402803304de 0x5fc0158437116e 0xd160c1803315ce)) (q (w 0x24f42c481ef02b1 0x51c01641ef900a 0x319432482090fa6 0x90c28b85fd12b6) (w 0x14cc13780430692 0x133c4a784570752 0xc2445b86b502be 0xcc01589f903de))) (q (q (w 0x60c0bf8805068a 0x81c0d282a2805b 0x10c01687170e7a 0x5fc402802b04de) (w 0x210a016c183068a 0x26941ec82a71292 0x13040554147968a 0x261c118822f02a6)) (q (w 0x2e415388431642 0x250c14884cf0292 0x9bc0a383eb05c2 0x58c4fc8421099a) (w 0x5fc08588050066 0xb60168183068a 0x47c055c1630841 0xcc0bf8345005a)))) (q (q (q (w 0x1acc000871a805b 0x657188c50a5a 0xb4343841d0485 0x2e60c1803301ba) (w 0x12ca06ec5f70c3d 0x19d4337866b0cfa 0x205cc02d0172 0x244c0a1831715b6)) (q (w 0x60c1ee87b70172 0x1faa000c02d0066 0x2a5c53c8291039e 0xcc13a87130936) (w 0x42c0c18001005a 0x18a41d482608173 0xb4439481b109e2 0x51e019802d0e5a))) (q (q (w 0x1a0c0d880dd0a49 0x21a06ec66f163a 0x1b841af84770472 0xcc266814701ba) (w 0x605c8001005a 0x21e37f8adb1055 0x7f404383af0f6d 0x1bfc38b80330306)) (q (w 0x18c205cc001005a 0x278c12140dd828a 0x19cc06e862b009a 0x106429580b90dfe) (w 0xb401980010e62 0x136278872c8003 0x7f42f889c710dd 0x90c18b8adb009a))))))) (q (q (q (q (q (q (w 0x235414b83a91286 0xcc00083490936 0x3844b2404d805a 0x1cb437e82d10e52) (w 0x90c01680330306 0x2d1458e404d809a 0x15bc067852510ce 0xb40008243009a)) (q (w 0xb844a1404d8066 0x30c205cc3eb0292 0xc5c56d820d137e 0x24f42c485390486) (w 0x12d405c888d0fa6 0xea405581630082 0x13413a818313f2 0xb408580010066))) (q (q (w 0x19e03386ea8083 0xa9c42189b306c5 0x2e45a2893d07b2 0x9d402084cd00ce) (w 0x42c02689f90156 0x4402802d0066 0x26402d40418306 0x3865a28672809b)) (q (w 0x7f40008033010e 0xb402086ff0e2e 0x33c18783e8810f 0xc4c0238362828f) (w 0x51c26680670a5a 0x27e405583a904ea 0x1bfc12180cf0216 0x60c0008041010e)))) (q (q (q (w 0x60ce802d0066 0x47c5a283db0241 0x1c9c63b8116805b 0x2a22019c71f0e36) (w 0x9bc02181a5153a 0x289c000848f12fe 0x123c01e860d0066 0xc50b40338002)) (q (w 0x1cb439086fd085e 0x13e43cd85048083 0xc00d842f00cf 0xfac16982f510b2) (w 0x10642ce840701ea 0x21e30a88bd0db6 0x1d843af81a514f5 0x21e1f48365010e))) (q (q (w 0x2c0c46681710abd 0x21c3c587870f12 0x1454085826f0086 0x126c247804109d6) (w 0x2802020c0010066 0x185445e804114fa 0xce0008033091e 0x22f407c88db0ef9)) (q (w 0x2ea4020c1fd0c2a 0xd045d440878002 0xce019848f010e 0x21e19389010485) (w 0x23d43bb82f70642 0x2fec43840038006 0xc023806301f2 0x2ef4217826f0086))))) (q (q (q (q (w 0x2ea424780330002 0x2ae5d48b01144e 0x2ac24780010081 0x288c01e40419752) (w 0x43d187a90852 0xa4c1d981d28157 0xd3403183230486 0x9bc02187e70c76)) (q (w 0x1c3c3ca86d1085e 0x1dca0a3c4190b56 0xecc4ad8897019a 0x145c2fe85b30486) (w 0x90a0a3c9c5028e 0x7f411c81538b86 0xf4287860d028e 0x10405580010c2a))) (q (q (w 0xce019848f1752 0x1992055c3650c7d 0x185401e88bd0c1a 0x10401988870f16) (w 0xce000848f1752 0x42c5f68283180d 0x51e19789928083 0x9bc38687030e22)) (q (w 0xcc5fb80410086 0x10600085170bd2 0x301c36985350a09 0x52c00c810b17da) (w 0x2ef411c88230a4a 0x17a4019804103fa 0x2eac30a850f0a2e 0x2eec3ec8bc68033)))) (q (q (q (w 0x17f412181b30766 0xc1c30a88bd0a2e 0x1b4c3bd85048083 0x1045fb415f81f2) (w 0xcc00c8bab0002 0x9bc4cd40199752 0x1e6c3b380850086 0x10647f872d0dba)) (q (w 0x1ca438d832f162d 0xcc00c804102ff 0x6447f80010e4a 0x10c5ea855e8307) (w 0x42c217801104de 0x6763cb84eb0a2a 0x2e2402182730a49 0x6740e7c5710e22))) (q (q (w 0x1af42c541ef8002 0x82616e832f0eba 0x1e4c36684b30e19 0x165c4c9420d8ebe) (w 0x1d7423b84f70776 0x83422f87b5028e 0x7bc104804304de 0x17a401980190082)) (q (w 0x60c30a85cf0a2e 0x10600c88ff0002 0xb4c2948113141d 0xa641f483eb06ca) (w 0x10c13787e08307 0x17f4019878d0556 0x23fc00080410a2e 0x32c0af40418032)))))) (q (q (q (q (q (w 0x2160428b7083df 0x676042819d0cf1 0x2140ce820916e1 0x21601980010cf2) (w 0x27457083f90549 0x1cb43938c770e36 0x27628b85bd0e46 0x27f41f980af0b71)) (q (w 0x1c5421487f9070e 0x1ea43d68767171a 0x145c2de86dd0f46 0x67600081ce815f) (w 0x29f45678ab712e1 0x117c3da870f0e16 0x83458586150b9e 0x15c404e80af033a))) (q (q (w 0x10401e860d010a 0x641ee80010066 0x1ca451f8724810b 0x428b85e90e5a) (w 0x1ea446c87c0813b 0x10a422140af8f46 0x6763cf87a517e2 0x1e743c986cd166d)) (q (w 0x6740ee8a3f039f 0x9bc021809d015e 0x145428b85e9043a 0x401e860d09d6) (w 0xd3c1df89dc813b 0x1bf460e878f159e 0x1c9c394872518ee 0x173c39186b30e5a)))) (q (q (q (w 0x7f450f40af8c2a 0x1e8c3d487150852 0x2ad20cec615117a 0x1c340fe82391582) (w 0x143c3cf87930d9a 0x54c38842098c2a 0x18542878b891436 0xefc4fe828882a7)) (q (w 0x1f8c48089ed0702 0x83618383271002 0x8345318a3f0085 0x2b3c4b88293003a) (w 0x1c3c385862714fa 0x207401e860d0bd2 0x18542e782090a2e 0x6740a98b0b0002))) (q (q (w 0x214183809d015e 0x6400080330082 0x1e2c33287208067 0x183400c8033110e) (w 0x10430a803d117a 0x15c2af40198002 0x14f447740338086 0x12ec12c84828083)) (q (w 0x10a4042c615117a 0x2be01e860d013b 0x43d1848f0f52 0x30402441538e5a) (w 0x51433386410486 0xc9c210860b0a0a 0x1e6c13b8687095a 0x145c2f4872d0dba))))) (q (q (q (q (w 0x1a1a0cec4190a56 0x6740d8864116a6 0x22f412d84ba833b 0x6743d6420d8c2a) (w 0x197a0a9c01902a6 0x1dca0cec67f0fa6 0x14140f18049017a 0x2f656d8acc8093)) (q (w 0x126c4c78943152d 0x19320f1c7d315aa 0x84a117c1e304de 0x190c32a861d028a) (w 0x986288861e84b7 0x2a84025825b0c16 0x8bc021887100ae 0x42c11c823d04ee))) (q (q (w 0x124321422f8032 0x1b8212dc66b0cfa 0x129405e825b04de 0x185428784190a56) (w 0x78e0f181bd0342 0x2dbc31d8b810c71 0x78c02181db17ea 0x54c00c822f0342)) (q (w 0x401e860d091e 0x9dc4a841e39752 0x17f42f489ab045f 0x54c0f187290a2e) (w 0x197a12dc0010e4a 0x9ce11e8663045e 0x19fc141c6ad13a1 0xa0c11786828513)))) (q (q (q (w 0x90a139c2730512 0x2dc2141c65f0a4e 0xa26341866f1012 0x198c024c8fd0091) (w 0x2d541cd86d50f2e 0xa0c14484f10752 0x145c2fe8573017a 0x185428784190a56)) (q (w 0x6c413042838342 0x2a1427842618d06 0x9cc14182610286 0x78c0a985170bd2) (w 0x9ce12d80190002 0xa0e33189510cbd 0x187c2a087e702e9 0x144428c8971003a))) (q (q (w 0x19ac33e8429159e 0x173c341867f0d02 0x9dc14182390c2a 0x5d628b85e9047a) (w 0x3054603845f095d 0x50c30587b7064e 0x8f413b828302ea 0x27ea0bac5170bd2)) (q (w 0x10a428c8447003a 0x19f422f8809159e 0x1a0c33f86810cd6 0x198c5a88048803b) (w 0x18e2024c6d50f2e 0x1240d88b5516a2 0x17f42b980bd003a 0x143c20c852b0a2e))))))))) (q (q (q (q (q (q (q (q (w 0x5d40d086150b9e 0xea42768c06803b 0x50c3db841f182a 0x9cc0ba801d04c2) (w 0x78c0a9801904b6 0xfac60740198002 0x1cf4057873a803b 0x123c00080498e2e)) (q (w 0x23fc60740bd8032 0x1cdc0a3873102a7 0x17a439d87430e7e 0x6400080bd0a2e) (w 0x26946268730828f 0x303c00e867305d6 0x1cfc22f84a9064e 0x145c2f4873b0e86))) (q (q (w 0x640a38001017a 0xfa4055801c817b 0x185445e8717181e 0x12200ec03d0c1a) (w 0x660008019017a 0x2ae197830d0ff1 0x1f4c59c8acb09e1 0x4401940bd8e5a)) (q (w 0xce28a842f04de 0x192c1dd8a310901 0x8e429284f10226 0x1b141fc8033144e) (w 0x145c2de84eb0ef6 0x18c319403381f2 0x10bc02180030fce 0x1e143bd86c504de)))) (q (q (q (w 0x8e40f785248007 0x2fb2031c0f90d8a 0x42c24780330006 0x3e43c28063144e) (w 0x1e0461c87f68007 0x3e43c2877d0006 0xce0a2880c8007 0x13340198bc90c65)) (q (w 0x18c51380031756 0x3e43c286c50ef6 0x640008ad51752 0x1c6c1498a4e8007) (w 0xb4c1218af9073e 0x18a41f483eb06ca 0x10c3f187e7064e 0x1c8c217826f1872))) (q (q (w 0x16ac2ce87250d66 0x30ac27840638832 0x1cb4204806305a2 0x2e438d40638002) (w 0xea43278bf90a22 0xddc1218a970a4e 0x2f41f4853306ca 0x6408580630e42)) (q (w 0x10642d587250e5a 0x1a2c39440638002 0x145c2f485fd00c6 0x18e000872d0e4a) (w 0x1d9c05cc47913bd 0x1e6c3f38af90c82 0x10642ce87a30dba 0x1d9c19f8322817b))))) (q (q (q (q (w 0x26c29480470526 0x9bc38a80cf13c6 0x127454780bd0086 0x1e8c36e83dd099e) (w 0x41a04dc4190a56 0x1e6c02188d903ba 0x16c0f08906817b 0x1c5440c89e30f32)) (q (w 0x15f405e81bd04de 0xbac40285bb0022 0x1e6c07a89890ece 0x14ac28b82d30dba) (w 0x16e20c85ab0b3a 0x4040d8826f10cd 0x1edc01981430c82 0x26c3d6805b0f22))) (q (q (w 0x24f41b283770486 0xfac34382d307d2 0x16e3cd86dd0f46 0x44c1b283a30485) (w 0x30e44ad855f07d2 0x9bc21780430022 0x10642d585170bfa 0x1dca008c4eb0a2a)) (q (w 0x256c06780cd0d5e 0x4412183b3112e 0x1e22008c5170bfa 0x144441f409b833a) (w 0x18d205ec67b0c86 0x1d6c57287e70172 0x1f9a05cc6c90f0e 0x1f4c30e865d0c8e)))) (q (q (q (w 0x133c24e80b916de 0x10642ce8af9017a 0x33c29240b98136 0x51e58e866f0203) (w 0x5d644081010e11 0x5d454b82cf0dc1 0x2e4021826f028e 0x90c27283eb05a6)) (q (w 0x441f4836506ee 0x10642d580190002 0x64001806300b6 0x30645c440118002) (w 0x1bbc2af804304de 0x225c08980cf019a 0x17f412183b312b6 0x16c27585150a2e))) (q (q (w 0x400c800300c6 0x2f45b840b98022 0x7740d28106817b 0xbac3c5826f0086) (w 0x1e243c381830eb6 0x60e1f580f50f1a 0x187432e86471791 0x60c3db80330286)) (q (w 0x13941bb8001017a 0xfa41b280190486 0x1b8205ec4190b56 0x2f40a3817509ea) (w 0x18c02d80b90486 0x4400080190006 0x464e58a0e8007 0x202a02dc3430521)))))) (q (q (q (q (q (w 0xecc197888b0226 0x2e6553871880c7 0x1e2432f85110c71 0x51e1d484f0817b) (w 0x303a0bac3a909d9 0x2e6403141838006 0x123c39f87310486 0xc39b80010e86)) (q (w 0x30920cec18311fe 0x514328862b0772 0x2e643db86730286 0x420f0c7310486) (w 0x1adc1f5824305a6 0x7843a1401187ba 0xc0ce81830002 0x2fe20cec18311fe))) (q (q (w 0xfa41b282430766 0x1d0c20c85ab0e76 0x78600080030306 0x33c37f8309040d) (w 0x201412183b3112e 0x60c3a181e10e62 0x67400084330032 0x44398419d8006)) (q (w 0x20a402d40118e76 0x13941f5865105c2 0xfa4339836506ee 0x67400882430e6e) (w 0x1d0c0c184190b56 0xe00080190006 0x463d181d10f09 0x264a00cc2db141d)))) (q (q (q (w 0x9f4257405b85fe 0x10841d4832709da 0x60e22f811f083e 0x3920cec10b16b5) (w 0x20144278877023e 0xe185800281cb 0x24fc5d981e91181 0x11ac16c83cd12fa)) (q (w 0xc247843703c3 0x7a6269839483c7 0x7be2ee8a0903e6 0xa0f1c00303c6) (w 0x8f60f18207898e 0x96e28a8bfd0ea1 0x42c603832f17d9 0x1e32130cbab047a))) (q (q (w 0x2f845f642738556 0x167408587e3073a 0x90c20c852b15fa 0x2b82139cb7104e6) (w 0x1c8c359871f05be 0x1b143bd84b28507 0xa0c144ca2701f2 0x2fb411e826104e6)) (q (w 0x9841398ba50216 0x311438d4261847a 0x1dec474875884e7 0x14c12842838d8a) (w 0xf4306811684a3 0x45e38d8c770e4e 0x984263848f01f2 0x2743bf42978006))))) (q (q (q (q (w 0x18343be871f091e 0x131c14b8261007a 0xad45b842978006 0xa9614b80f90547) (w 0x1dec3ac842b0f01 0xa5e14b82a50d8a 0x1c6c39480ab15c1 0x16f439186b30e3e)) (q (w 0x2ae20c859d0a2e 0x2ac07c82890eb1 0x1c7a055c297091e 0xa0c07c8117822e) (w 0x2ac14b8261022e 0x2ae5d58003098e 0x45e21b81ef03c1 0x45a0f0c23d0545))) (q (q (w 0x125c55d4117891e 0x28b450380ec847b 0x2c2433186830492 0x2ec459a80bb077a) (w 0x9bc0218057080e 0x10642ce852b1252 0xc12184eb0a2a 0x3b60f181e10156)) (q (w 0x26dc23082e91331 0x28e051852307d6 0x14d43eb839d0211 0x42c051832f09e6) (w 0x90c28b85e907ba 0x78c055800301da 0x12244bb86be8147 0x134c4b98935092e)))) (q (q (q (w 0xc05184d107d6 0x27d2051c2070156 0x1834247872718ee 0x5e446640ed807a) (w 0xfac1698a0f0f3a 0x33438284fd0a82 0x101c2e7851501ea 0x123c121861509d6)) (q (w 0x874137804300ae 0x1e6441e40ed81da 0x5e64e28a0e8213 0x3b605180ed0155) (w 0x14b20f0c42b0f3d 0xa0e20c859d077a 0x3342be87970211 0xa26518852d0506))) (q (q (w 0x1e5c08483290fad 0x14d43eb41098532 0x145c2f48109065e 0xa24029818b0532) (w 0x10642d582991306 0x4243c981e08213 0x90c30a85cf0e0a 0x2ac1ee80ed0546)) (q (w 0x280c3b040ed8146 0x185445e875f091e 0x14b4066855e8317 0x1d7427585150e36) (w 0x62e0c580aa83c3 0x1d74137858b0085 0x62c3b1871b0d7a 0xe82051c0a301da))))))) (q (q (q (q (q (q (w 0x44c2be87490f32 0x81a029c05301ea 0x10ac3c640a38146 0x1b24001811701db) (w 0x62e051875b0f0e 0x123c3c588870cc9 0x3b430a88bd0e42 0x1e1c055803d0c1a)) (q (w 0x28c3ad818b0d92 0x278a051c003098e 0x1c6c37e80cf131a 0x16ac29586b30e4a) (w 0x27438740ed8832 0x10e425d418b8e1a 0x299c07a861304df 0x22f428781fd019e))) (q (q (w 0x123c0c582898c2a 0xa5e30a85cf0e0a 0x1d7c08883a9096d 0x90c07682970216) (w 0x28c0f1803d0c1a 0x192c37c41e38006 0x145c2f48466852f 0xa961f889808547)) (q (w 0x1092155c4270975 0xe5c02984b9084e 0x1fe41f582d30f66 0x1c4455383ab0506) (w 0x1c2c37e86af0716 0x145c2f485bd0e06 0x185445e84190b3a 0x26441c640538486)))) (q (q (q (w 0x5da10cc71b0432 0x15043ae87630b16 0x52c00a84fd0512 0x278c10c8a6701ea) (w 0x14ac2878053019e 0x10f412184190c2a 0x14e0f180a30156 0x1c3438186af0211)) (q (w 0x544f083c48213 0x4244f18a6701ea 0x14ac287824301da 0xf7402984190c2a) (w 0x14e0f180a30156 0x52c1aa40ab898e 0x23b2076c22b01ea 0x60455e410986a6))) (q (q (w 0x3b60fe80ec82ef 0x1f8a0f1c2931041 0x866189852d1186 0x182437a42898766) (w 0x2a4453242cf82d6 0x29341c442d988da 0x66c1ae808c85b7 0x115428f83eb006a)) (q (w 0x15fa0cdca6f164a 0xa5414d881905fa 0x10642d585e70b5e 0xb7e50c864e852b) (w 0xba621088c706c1 0xa5216cc43105b1 0x3dc2f787a10756 0xb2a14ac4190b3a))))) (q (q (q (q (w 0x41217ac10511fe 0x16c28942f78f6e 0x23fc3ad405b866a 0xc261df876a85fb) (w 0xc2e01e860d13a9 0xa82186c385103d 0x33c06580c51516 0x1440ff811a8543)) (q (w 0x1854287852d0456 0x8ac0288204861f 0x29ec14f811a840b 0x8ac558831383fe) (w 0x1bf4392872302de 0xca630a850f0e4e 0x1aaa102c16f0409 0x32c089854f025e))) (q (q (w 0x17a402d4343818a 0x81408a405b8a2e 0x1c6a08ac8070ace 0x1ba4392871f03a2) (w 0x16427e851c868b 0x34406f8bda869f 0xd763a7853a81bf 0x106441784130485)) (q (w 0xf43068ac286bf 0xd8e1f085a886c3 0x69463d807b0a9d 0x1abc385835c80f7) (w 0x313a0b8c70d02e2 0xcbc3fc82990a6a 0x13ca1aec3b10756 0x123c35243778766)))) (q (q (q (w 0x7f445284ba86f7 0x185445e86910d42 0xeec02d84808703 0x4321c2c3090fee) (w 0x185445e84bf06ca 0xe2622f87da821b 0x1cb438d845f08a1 0x268a1c5c7290e4a)) (q (w 0x117c41d8449053e 0x5bc0fd86150b9e 0x7a1c6c4eb0ace 0x21cc4d1807d01a2) (w 0x155c31e8b7b161e 0x5bc0fd87631806 0x1d04320401f8ace 0x13ac00f838d0ece))) (q (q (w 0x18542e784190b3a 0x2b244768816803f 0x242c121407d8086 0xb7c396438d8476) (w 0x5640ae42df9596 0x5760de81f482b3 0x1d20fac1bd04e9 0x6f42614075837a)) (q (w 0xe5e0de88a084eb 0x287212fc1bd04bd 0x6f451a4399837a 0xe7e0de8a54873b) (w 0x2b5a045c1bd0115 0x6f450543a1837a 0xede0de8816875f 0x254a0d6c1ad0085)))))) (q (q (q (q (q (w 0x6f435d43b9837a 0xf3649b8042877b 0x24121e8ca330085 0x18402143db837a) (w 0x10e0f3804280c3 0x2220f3c1bd12bd 0x6f41714089837a 0xf560de83d485c7)) (q (w 0x2f7a061c1bd0185 0x6f416643e1837a 0xb660de82d8859b 0x278203ec1bd00f9) (w 0x20ec0fd8449053e 0x2340128252837b 0xfc60348aae804b 0x14ea1f9c36d0b51))) (q (q (w 0x304a206c1350a62 0x2f6c218441d9576 0xed425e4425884e 0xb3e14982ce876b) (w 0x12f2215c0c90b09 0x10ce28b85fd1216 0xeec1df805b11e1 0x1a240f884ed02b6)) (q (w 0x8745be86a50d3e 0xc34e86a90d42 0x56c5a0858680b7 0x169441787c50822) (w 0x138c2fe86051112 0x123c02d43bb88be 0x5bc149883a80b7 0xcec3158af5104a)))) (q (q (q (w 0x173c22f84a9064e 0x1cfc28b86150bd2 0xcee02d873b0e6e 0x8242b384631045) (w 0x2ea40fe821d09d6 0x7c4394441180b6 0xbea21cc7210e4a 0x208c0d984438296)) (q (w 0x159c45e80bb0192 0x8e42758615118a 0x56c21c81fd02b6 0x23fc19d82390822) (w 0x24e402c433b80b6 0x8ac28280130a36 0x7740b788730823 0x17a40fe830715ea))) (q (q (w 0x1e8c27585670a2e 0x1e4436e879b0f5a 0xc19d872d0e86 0x310c58b433b80b6) (w 0x10e639d87370e7e 0x5fe390817f0e49 0x111e10e857115e9 0x2bd40b787931619)) (q (w 0x2ec223815b0192 0x208c0a58239118a 0x5fc0fe84eb0ace 0x5fe19d805b0872) (w 0xb543cc80c90a11 0xfac3c283750022 0x56c4c4829905a6 0x16f42ce85ab088e))))) (q (q (q (q (w 0x1e8c28b832f0832 0x1b743cd87670f5a 0xcec0bf87430f22 0x16a008c48f00b6) (w 0x22cc2ba417f95ea 0xb4438b880905ab 0xcee396845f043a 0x22c41918327095d)) (q (w 0x13fc3f286030526 0x56c099871d17a2 0x5fc0b781dd0676 0x1cb438b82d108be) (w 0x87439087250e52 0x2d8a19dc3070006 0x117c30a83850b9e 0x17e0b7805e86eb))) (q (q (w 0x1cec3a1873f15ea 0x4423f86b70e72 0x17f426f438580b6 0x1a0a21cc2390a2e) (w 0x79e0f384479882 0xe1402d82391582 0xecc377405b82fe 0x115e11c815b0893)) (q (w 0x1e1c3c4805f0f19 0x5fc02d84570d92 0x16e1c2801108fe 0x17a42b382590821) (w 0x145c275887310a6 0x1b74183800303ba 0x5fc57987ad0f36 0xe1402d87910f46)))) (q (q (q (w 0xc0a02fc21d0676 0x8742b843038766 0x7ec625433b8e86 0x13ac30a85670b9e) (w 0xcec0ad883900aa 0x1e8c579832f03ba 0x1d0c3c887670f5a 0x17c0bf805b0e5a)) (q (w 0x123c008847f043a 0xea41cd86688023 0x123c35284ed0796 0x4410e8b7d0d42) (w 0x13b41bd40558006 0x2df435089230752 0xc0088055043a 0x16e0a3811880ab))) (q (q (w 0x13b202fcaf500a9 0x1cec39f82750bc6 0x51c11c805a828f 0x46448683a9064e) (w 0x51e28b85e9043a 0x5fe28b85fd16a9 0x1b0428885530e61 0x5bc22f817f062e)) (q (w 0x5fe10e873b0e7e 0x51c0bf8ac10d05 0x17c02a8011091e 0xb7c360838a828f) (w 0x9d630a85cf03fa 0x107c0bac1750cc5 0x14440ba433b8d82 0xcec1c5801f027e)))))))) (q (q (q (q (q (w 0x159c05386150b9e 0x5bc112827509d6 0x51c0ad811f08fe 0x5fc11c84eb0ace) (w 0x7e008805500be 0x4640a3c3a90ddd 0x5fc11c801f0cfe 0x123c02f801100aa)) (q (w 0xc57a86a8803f 0xc9c5234055803e 0x4402a8687121a 0x1eb400186a90e86) (w 0x123c00f85170bd2 0x7e0a986928023 0x131c25e80f906e5 0x11fc10e801f0e62))) (q (q (w 0x1cec35b86930e2e 0x145c2de873f0e6e 0x4420c85ab0b3a 0xd941f38c0e80ab) (w 0x2e644c4852905a6 0x56c06781530806 0x1cfc20c859d00aa 0x156349873b0e6e)) (q (w 0x278c2e181730099 0x1a4439287290362 0x52c2758567100e 0x294c633847a809b) (w 0x2cc44b18b3d09a2 0x2e445e28141145a 0x2b342e186690176 0x28840b5804d03fa)))) (q (q (q (w 0x13ac2b381a103b2 0x5c32b404d860e 0xec407b836d0a52 0x33c47f82870e3e) (w 0x1a44390872913c6 0x145c2de86b30e46 0x12f418384eb100e 0x23fc0af4017843a)) (q (w 0x278c533814b002a 0x39a02fc21d097a 0xc9c598843f0c46 0x12ec20b87e90956) (w 0x9dc483850d0f32 0x1a7c34e86a10d4a 0x5c0fe805f0d12 0x125c24a84bd009a))) (q (q (w 0xf42fa8055043a 0x201c28b85e90b7a 0x10642d584eb0ace 0x5e00884c70022) (w 0x13634880530e41 0x7420a9c0531749 0x13cc3fc835d1222 0x1a84352869710ba)) (q (w 0x54c344869f0d3a 0x15423f821d097a 0x167428b85e90b7a 0x131c00b84190b56) (w 0x290c52940178022 0x2ec490415f92c6 0x2cc43e58a2d02be 0x30ba0afc497023e))))) (q (q (q (w 0x57c34b885d17a6 0x56c02a819d0d3a 0x213c4d088770252 0x10642ce85170bd2) (w 0x4400b8abf0ad6 0x5e57a8011098e 0x161202ac0f714bd 0x7ec0a6815f81a2)) (q (w 0x5ce0b785030456 0x7d20bacbb50f11 0x67600b817f843a 0x1c5c13ac8510e69) (w 0x1c92143c615117a 0x2d9a19dc6b3104e 0xcec0fe81730d9a 0x13ac2b3851503ba))) (q (q (w 0x27c20b9c615117a 0x1ca447b85b703f6 0xa1c0b986d5007e 0x23fc25e83f10366) (w 0x13ac2b3847f043a 0x131c01fc615117a 0x6760088017033a 0x1fe411589110979)) (q (w 0x310c0fe816f09e6 0x1cec39b873f0e62 0x87438b86b70e72 0x13ac2b385170b7a) (w 0x143c4190b3a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136354945515551),(1,16644522015),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,1117021915640709175),(11,72544220182543466051854382),(12,3948067152569081389070),(14,6862706768207550087199),(15,1058459724369084480),(16,1121523315909451977),(17,136903090692231),(18,576949579216356897037319544974),(19,55315034689386229911437448),(21,1117021915707818015),(22,1013423726216323105),(23,544997684231667760),(24,1008920128266493985),(25,123709286490257),(27,6752269527285920596103),(30,416),(31,4868360206215737448121185780293679),(32,264950301936541008490391658514),(33,6641625090540632915998),(34,111829881547431942942285874),(36,1053968769125081152),(38,554659404142460943944663908384),(41,554659404142267279265082114079),(42,3689758668148806246415),(45,8301750991829833621560),(46,936862535705043083),(47,6288255149866518441293266397954079),(48,6493974574008512864302),(49,299615645240526346702414938143),(51,1116958680567398406),(53,113809051148334),(54,1040445877024710791),(55,886401642377635721902182293551),(56,1121528809910419486),(57,1121528812863414350),(58,7600770205733803311151),(61,747748126294438480562763456529),(62,6125881982251422794334598297149470),(63,58830449360938),(65,106394327572128235233214496),(66,1630366294208167995),(67,941354584822784032),(68,579418808837617502599097942063),(69,72543223797119520225738799),(71,8892267487368991350920),(77,1085493960879374360),(78,1630366294208208955),(79,819742003734683782),(80,98416827908230),(81,67707446794747742486003743),(83,93696215596118192817561625),(84,8855423544313554976880),(85,616561847010914077363249872927),(87,63229100089403),(88,99516541018259),(91,123707139006610),(92,7140002453970639841746503871152160),(94,1035883995830878224),(97,72544035498868365467181078),(109,1080987614889164912),(110,123705595404402),(111,503637012845616319352831089184252593627154),(112,123708950913088),(114,8265127747152008953889),(115,846816880043695580120248672326),(116,55616380669045303061651592),(117,7969808679346279465096),(118,6287831734170838832583886732705798),(119,1013396788047126561),(126,127008761258150),(127,99517816111261),(128,391845606932799519),(130,1058472921126355058),(131,3800479665538338209810),(132,75263934233672230617079823),(134,8080191877072380379178),(136,136905372663886),(138,8782565639842110285384908540207126),(139,1121528813870235763),(140,123709554942109),(141,54978467217414),(144,86871620321313),(146,4169401059855831392281),(148,123155906691105),(150,837748699420696601),(151,222653386473478),(159,123709554942097),(163,14563614776),(169,554659404142569030335720587295),(170,98967590625448),(171,98416089710726),(172,9150666051473898553478),(173,704545),(174,797231703320035375),(175,3689740658148343210002),(176,99515601338502),(177,123709085573234),(178,1121528812863610958),(180,194621209362531),(184,69519949652544013130391591),(185,38219077691762975657885035095063453743),(186,38219848678364418403066779981113311264),(187,1040430481513177223),(188,986344949082087438),(189,1121523314097201198),(191,102265185034287),(193,111229476984376737602740257),(194,91281500191650877798735914),(196,8892371093803075444918),(197,109416420787278413952409654),(198,55497297290311987246705503494408912910),(199,127006882013353),(203,70730646931633742852776140),(204,8486213926217247629345),(205,337599989511240738281074084756503936573585),(206,72544220182543467462213687),(207,136355549880457),(208,35737886392352),(211,54979474079787),(212,163834346553387),(214,1058470171943985198),(215,1058470170803527819),(216,508942495779119121),(217,203424281813093),(218,11437526309087280939033),(219,8486430102296889712670),(222,59489240657967762829129615321139175462),(227,11142342363015744405542),(231,747786514374778815353394167855),(232,103367400792108542871592982),(233,1540351474990243910),(234,569514684466311547505743290383),(235,109415461452991147256143914),(240,510087514446273528952130887694),(241,1013423725343785031),(242,4132521067661337313296),(243,72541415745932086271664160),(244,1121528813869957288),(245,55011954648206590394097694),(246,1085480765128712223),(247,136905372786833),(248,4464621029226963460152),(249,1085494517749325969),(250,102266796490799),(251,544971292731113504),(253,11437373171306787553299),(256,1666395090622832659),(257,2140065534970014351366),(258,6287829258592954823239396564844559),(259,12483182623),(260,4868347812305061599175295669592096),(261,1040418382992457758),(262,7718322235),(263,6899902037667009937523),(264,837768498751094899),(265,132506252337312),(267,708148856186404542789261197343),(268,512562185968004596741265678358),(275,279804674938864631319263182879),(278,12618090910408166268950),(279,13577348635934461534265),(286,129207851450536),(289,1523798),(290,8892371075658583056529),(291,1121528812594897041),(294,3689785712839871791138),(295,616563963000015300279711612982),(296,10551893424771143294983),(297,128108541304966),(298,123623216985037856403873806),(301,130869909538296972857040910),(303,75264192600716640590700591),(304,571996006039452366156725485599),(306,6711361570),(307,3309632),(309,10469253151),(311,203417369485362),(313,8855364999164914704442),(314,111833681612731126223691831),(319,1053968764359934002),(320,36574138573430588810133538),(321,34155733464320174276730894),(322,123705796829337),(323,39881505382415720213578980798675410976),(324,4198909434703780759713382784032790),(327,10604478497),(330,1260128232782483946473938960096592820500160526),(331,59485386977857125768486055215932629015),(336,23576710133417695477227543),(337,2434168957718266375670545084858400),(338,9187379368700469903414),(341,203424885792818),(344,936862535436583047),(345,69520577260728968090386566),(346,594273485399174246638800863263),(347,38385900738543650610354465459027935304),(352,2312410116030310727779912348074015),(356,508942495779250208),(357,8671010169867168497778),(358,8855450501034159759384),(359,8522940745992001486887),(360,1116994974383554617),(362,1445722007819264055),(363,1121523315305447608),(364,72846451641938078321229871),(365,9150643533480996839538),(366,36574175444396339576037408),(367,1116994972370288695),(369,71032730763038616022237231),(371,74962256072996693952176176),(372,8855450578560132317328),(374,16712024291),(376,9150666050926625734753),(378,129208120254578),(379,1058472921125879922),(381,8782677068652073921624128320970770),(382,1058469072432005198),(384,113813212414094),(385,544988887064780855),(388,544997683828957216),(389,14697717802),(390,436897548071493664),(391,2332724709052263382128670418395158),(392,711652312128872478),(393,284758551601791841537647632435),(395,136351656902713),(396,123709554942105),(397,3689767698990916796488),(398,1666395090622832695),(399,5030592233853803528976034066513952),(404,4746653355894327899014987094810646),(412,119309226369078),(413,6125857208939837515174258799935535),(414,711654512695713825),(415,132505379938511),(416,120404241244215),(417,262474420308425731350481592343),(418,569518312129340214870402351126),(421,12618117929805699014681),(423,23575307996200166655909894),(424,123709286916241),(425,136904298438801),(426,3763342978062366162950),(427,1630361895557357615),(428,1085494517279621265),(429,1085487363003785247),(431,837736057654706208),(432,70730646661361680116998174),(433,63228160466994),(435,4103791772157883514494305941329610709045731400),(436,337594504640363670422709973786928938876960),(437,62129386946608),(439,56826525286097205461726660409856114694),(442,2454453846526874765782938726744096),(443,4464621025927757422624),(444,827016490425814930981164548110),(445,129203220381726),(447,116562393710707),(448,70730646787486112941531166),(449,2398324453952643661847),(452,36574175471421784959795225),(454,1693455722593312793),(456,1072086299564918101250582765585),(457,119311307112605),(458,9187564043223227007144),(459,62871780463806830141816879),(460,8560329705972183662639),(462,9187564043226314375215),(463,8523413684433464639535),(464,75264524642109965081051183),(465,1540279456911474710),(466,1540279456911376406),(467,1540278906820018198),(471,7600770162296986271766),(474,100062068416537),(475,747786512751717532398302511118),(476,1035925232282550319),(477,164715609380841481547965671439031605854242),(478,126455045496879),(480,517972787932028935),(482,14697783394),(484,75263491412736369298186390),(485,8855148803290304872478),(486,1121523315976249390),(488,1044962122310950958),(489,614091105531299120666320773269),(490,8560329705972183736367),(491,136354476007576),(493,7674777888648294653999),(495,504460889471721506),(496,594254743876049161220111196174),(497,3925095868224296973498571551654234572789637143),(498,1558296054712647754),(502,129207314825355),(505,63228026216498),(506,1121528813870399654),(507,12618009843415447429145),(508,12987052816778052313120),(509,235301998436383),(510,12618090910408166268998),(511,132506251575345),(512,702645114417717281),(513,1008919576832491553),(514,100066162573335),(515,355810211233259542),(517,710640149700285549333606301718),(518,30225506826747695476178960),(521,12987052816778924843040),(522,1121525515335434297),(524,428),(526,8523323602544641769638),(529,74962292966498035644768313),(530,916146661986501892092209881143),(533,3689740658148343209990),(534,194621209395299),(535,1035928528602734689),(536,129208120270962),(537,100063678758937),(538,15436898419),(539,15705333875),(540,66527433334839),(544,1042420474522404676952757035030),(545,8782677068652073921624128656515090),(546,292764765259038737),(547,131952066830448),(548,66526963753016),(551,11142914320168420458531),(552,108202698242195238399959087),(560,1121523314298642585),(562,7626485626316221676839692598386764),(564,1621361844068098120),(568,1008889883709939743),(570,9187564036078280761520),(571,1117005969499996217),(572,1085481323140030609),(574,1035907085977788447),(578,1072086298937728802744458010642),(582,8080493635292260876342),(585,614090802635603750486280626208),(591,8634112117636982112294),(592,30226724577600827246051362),(595,59489078611643519304379446552884011050),(596,202317723664464),(597,202317723664432),(600,55009039670789640770813983),(601,30226060341671992343396383),(606,1491030),(610,1837523629186318408),(611,2039922),(612,16711852146),(613,16711590002),(614,1745010),(615,1482866),(618,16174874805),(619,9150666053125447975027),(621,34155991682703462462791694),(622,206716307046488),(624,206716306915384),(625,1693419987324829752),(628,1053965468711075873),(629,432),(630,544997684231733304),(631,4685778899052523256234309738971190),(632,66526359593016),(633,508960090113040416),(636,213857293451270),(637,1035941727305842822),(640,517972787999858726),(641,11142297321521979711530),(642,26039058466),(643,4206308040657774854162),(645,1824007879146070022),(646,27448344610),(647,3449143),(648,15100747921),(649,53332488618016),(650,3547439),(651,413),(653,3186959),(655,9150666051479267508390),(656,1657386790581444625),(660,47834259308566),(661,3514655),(662,17594266599438),(665,132506252435616),(667,2332729674414680884921992781348896),(669,27112800290),(670,463925740354986002),(671,20066369570),(673,986354845357891606),(674,8080218893171848306719),(675,164379270201350),(679,463901001343385614),(680,1058444879754149918),(681,72540862307588775084417062),(682,12482723874),(683,8855364976076176875535),(684,517972787932512298),(685,96718529974000387191210001),(686,3383607),(687,91277588995457463219240966),(688,12281446446),(691,3547447),(693,131951999451169),(694,15054209559238154174514),(695,15100985398),(696,614090803521155609590000640032),(699,1008926173902356513),(700,19647110820264355939139598),(704,3318087),(705,16174874738),(706,54977863237638),(710,123708548309149),(712,113808983597127),(713,711649014735487006),(716,26599578134329822517215302),(717,3481935),(718,3514703),(720,1035908187906162790),(723,3449175),(725,3514711),(728,3514715),(735,136903225057464),(736,1121523315305160857),(737,11437373169657520209951),(740,14906635606648477761618),(743,3449191),(744,1400676665629884454),(745,198464130662406),(748,503677388429974213412066381604505143140386),(749,1531950),(751,86871888822305),(752,3481963),(757,8855121781696299016225),(758,16712081633),(759,12322934001327489499150),(762,3416435),(767,6125859696912937899834266526113839),(768,1013426478417297472),(774,3416427),(775,544983388365463574),(778,420),(779,424),(780,1085481322938507406),(790,14351922699557398528015),(805,1751930493898842135),(809,14942074387581001416719),(822,1053962173532463302),(827,93693817303194937204064271),(834,5608458752491461664792),(837,13873608934620492783681),(838,3204900521145245383452451831808030),(842,614090801749844775826272550943),(851,10200817688),(854,129207717535897),(856,819735405792378934),(858,837749804301860922),(860,123709286916303),(864,123708950962329),(865,450392402021474310),(867,981864992377716826),(871,98968060395688),(875,8265123216606024179743),(876,74961665669069155716038686),(877,203417369329699),(879,62871780053915484859654166),(881,1121523315976560841),(882,8855256894083166822423),(883,5866771764703640297614),(887,8120893496),(889,1002817873374779577945752330262),(890,66527433523256),(891,950359589014364275),(893,371),(896,19109721485375612037220243545558081558),(905,14698586226),(917,127243685743014316140281890),(919,1085454381278830623),(928,34155954825249060334985233),(931,1360178899908419598),(932,247614305093061503704348508178),(933,360331405596942367),(934,2028466291749552971558727704526862),(935,1824007880823816198),(936,1072086298937728802744458010638),(937,74962256073004392680521758),(938,1080987066475348001),(939,13355924644558925160495),(946,711652313672458273),(950,68462706006797076615730139077420531744),(951,6287829257686260463036423700004898),(952,614090803558058118686878875786),(953,450392400612024326),(954,247723820377620494),(961,9150666053128802877545),(972,15052993577442018517068),(979,69520835506133846121111594),(981,66526963490841),(983,9150296712870456139806),(984,1116992772810154000),(987,15101288608),(988,1072086300081431446061037387807),(989,450407795184123927),(990,11142342353119804121105),(991,1035947773545725983),(993,1116981228945211408),(994,12987016787981637378080),(995,9150621011627119288416),(996,13577853039091116417041),(997,1058459725644046478),(998,2941215),(999,1896081969482571831),(1000,1666395091227172914),(1001,132506251927705),(1002,1058473471284658290),(1006,75264524637605818181296335),(1007,842271545871089778),(1008,113648177709826071799971936),(1009,53332220182560),(1010,36573843430029008950460454),(1011,30225543778783187941187601),(1013,127008157278374),(1014,3481959),(1015,517972787932479526),(1016,131953677172766),(1017,1080983769819889776),(1019,66528037625944),(1020,12987016787981905813536),(1021,1121523864255914168),(1022,977397681265098894),(1023,819742001720664094),(1024,116562259992721),(1025,87971467567251),(1026,14698537099),(1027,3547423),(1028,11806425149669892284448),(1031,114363101986887),(1032,164715775270654772721044123430213499748383),(1033,7505070978810781734718419558088734),(1034,11142315338119512449038),(1036,12617969311018801094687),(1037,436884901674221593),(1039,53332488683552),(1041,11437526296992653131814),(1042,936862535235395729),(1046,1040445326866129038),(1047,3514721),(1048,1085491218744606873),(1049,1121490876490825758),(1050,8356649896469834682729152039370784),(1053,13208413754460270542886),(1056,80273610948672),(1057,1040450824827379878),(1058,123708950970521),(1059,14698537165),(1060,202317723639856),(1061,70730425426523139070091278),(1062,3481903),(1063,123155906789409),(1064,13651108578535833821239),(1065,26391433527334),(1066,1914056233065988110),(1070,8855364983771751915550),(1072,1697887849535553558),(1073,240186664156269352916145717279),(1074,10551830369978246414353),(1075,1116992773347090489),(1076,26297162157928485549760526),(1077,255044967754003262176997089294),(1078,91282754745888277596069930),(1080,32438814629902),(1081,463901001410535438),(1083,123155906756641),(1084,8855148803294063091727),(1085,1116992769656299574),(1086,1117015865104736310),(1087,1932160251974828183),(1088,1117015865104793657),(1089,136904298848416),(1090,126458401448070),(1091,8634112177563386011744),(1095,1121528813467664568),(1096,131952066560054),(1097,96723215973969593341706272),(1098,8301989706252201885760),(1099,120402429534230),(1100,1117015863494377505),(1101,12618554794363924774934),(1103,8486322008206566809616),(1105,69520835506141543776247850),(1106,8633787858466026315806),(1107,8634112141279501893662),(1108,711630866820227102),(1109,14508844000472858901004302),(1110,132505111175335),(1111,132505715417264),(1112,3481969),(1113,1896081970556313655),(1116,72544182757539843632652302),(1118,3449203),(1119,136351858475181),(1122,30790016974870),(1123,15101141152),(1124,11437499269896189689875),(1125,1693419986854797337),(1127,1117021357562339383),(1129,544983387359035417),(1130,132506252411087),(1131,1116976274834137143),(1134,11437499272096421175334),(1135,13208332681418425950255),(1137,36574175444388092030746649),(1138,129207784038539),(1139,96718234826095207838384153),(1141,96723216208173269390852128),(1142,927828394320977935),(1144,450406147326279714),(1147,8855473083357954695207),(1148,11142189240628413808657),(1150,1080943079768596527),(1151,15772377295),(1152,544988887064903712),(1153,1053968764360220736),(1155,1855545175393804336),(1156,123155906723873),(1158,123709018071197),(1159,136904298930380),(1162,136903694032953),(1163,8596943934656338837640),(1164,614090803299299220424373952544),(1165,13577312598339738935343),(1166,8486511180284925698087),(1167,9150593953745940783137),(1168,4243043903368260231190),(1169,15101263905),(1172,15772377293),(1173,124259109585010),(1175,13577731441902855397423),(1176,6715263390866586460175),(1177,65893319875754501448589363),(1181,127007620407462),(1182,14698045554),(1184,7718322258),(1186,1657386792259428431),(1189,1117015862554853409),(1190,927828388952268815),(1192,1657391190909968432),(1194,1017933374499733618),(1195,129208119771250),(1196,4169428061659701960721),(1198,114363102478471),(1200,136903896195272),(1203,1794131),(1204,15772319944),(1205,6125901788082387373775800200724527),(1206,8264934065427245498401),(1207,5801279234161443785724697627803695),(1208,13208413754460270772294),(1210,1121523315976634537),(1211,1121523315976364201),(1212,7718322226),(1215,1053962166686146591),(1216,819754099772031030),(1217,12618090908207934595091),(1218,450390201588768791),(1221,91277699860570041028329486),(1226,436899197472727065),(1227,8634058125577939419334),(1228,16711778504),(1230,513468638348206114),(1231,71032915243979706371031154),(1232,1008908581716049953),(1235,123708816728209),(1236,136354006106264),(1239,87971601694743),(1242,16617195862012337906097615151594356742),(1244,203424885792850),(1245,1035947225267167434),(1247,1544801198547673144),(1248,14698512584),(1249,8264852994036614610977),(1250,1794123),(1252,1058473471284396146),(1255,13577344132334766915618),(1257,3204903001861654426473624013897758),(1258,199026302345258),(1259,827014676003959742973000204302),(1260,111834272426527463511162930),(1261,136904298848460),(1263,16174973128),(1264,6643924998),(1265,10551929453568162258958),(1266,12148015261),(1268,123708950945937),(1269,544988887132012576),(1270,544988887400448032),(1271,116009215434899),(1273,13826089131),(1279,24227119138),(1282,9187564043223495475352),(1283,15772377227),(1284,1121528813870252205),(1286,132506252378272),(1288,136354475475033),(1289,299615645461887276137289482254),(1290,1044962122311344334),(1293,8855274924974552252467),(1295,1666452266368647218),(1296,767579045237236939775961128998),(1298,517963990832963606),(1299,981886985562406943),(1300,450409992798068742),(1301,1121528814004502732),(1302,136903761952921),(1303,1121523865665241272),(1304,436892599731879950),(1307,1945617168411000880),(1308,819738700904136727),(1311,13577348635934461534255),(1312,65288746528717261354746001),(1314,1630361894282436650),(1315,1657386790648553519),(1316,1040448076048335047),(1317,1058460275534569670),(1320,36573695829055371668422690),(1321,810742502202261534),(1323,114363102503054),(1324,123709756268701),(1325,65288783381671362860073107),(1326,69821590910728050070388750),(1327,3689560502618174930959),(1328,10670751777),(1331,93695994163116321102151711),(1332,74958713771164452752982032),(1333,98967590600768),(1334,9150296712871999447073),(1336,109412029908202684592807978),(1337,5030631862445970728469795275399201),(1338,12214599734),(1339,10671595673),(1340,1085491219483164848),(1341,63229100089386),(1342,8634112154473641828406),(1343,13872496541113814622295),(1344,62870636635070971071570062),(1345,936862535235256395),(1347,136904298463385),(1350,123705595469969),(1351,1116991675178483832),(1353,8892141388778314014750),(1354,69521499588894111385903146),(1356,229255355842602),(1357,136904835915980),(1361,1058472916629209118),(1362,12281397278),(1363,8855364996965891448886),(1364,7600878300365559554063),(1365,9150593986729276547159),(1366,1035951069262037025),(1368,70730646787462470421659686),(1369,13355924648408021327914),(1370,767553655654936990042380681250),(1372,202324166189104),(1373,124806650757288),(1374,98967590600871),(1375,1035951070201561121),(1376,4464621008333423632416),(1377,896339319089276680707082936350),(1378,103367622207080622914215958),(1379,1085481323139833991),(1380,8855148803289835233310),(1382,11437499272096421175318),(1383,108203325485551235583762470),(1384,1053941280395296874),(1385,8486430115490425069607),(1386,119859250954271),(1388,8634112117636579418167),(1390,1013397887693037601),(1391,8633913996085943459883),(1394,1008905284121591904),(1395,15101288481),(1396,837756402310529047),(1397,100065758928919),(1398,1035926881885814886),(1399,8855274856800871374880),(1400,199025228603434),(1401,9150620988537844391975),(1402,1302574),(1403,1085495067438088337),(1405,11437373169657520111647),(1407,123705326305296),(1409,8265069173412978876431),(1410,23878056036510077672480790),(1411,954876934013198478),(1412,131951059410991),(1415,12322888959833724805134),(1417,91284894117785883143168038),(1420,16711852236),(1421,747746615026361894596247896098),(1422,1116992773615525945),(1424,1040445877024596103),(1426,1040455772562309263),(1427,103371717906723774963310614),(1428,8634058060696819982379),(1429,127008760971369),(1430,10551893412126692392977),(1431,747788327911460495553596801038),(1433,75263934238175830177488929),(1434,86441406191725022686732313),(1437,12214255649),(1441,74960116142597749432852513),(1442,123708950945945),(1443,15100780697),(1444,129204830994486),(1445,136905372737696),(1447,136904298438809),(1448,15100780689),(1451,1630427866859003951),(1452,108816532174566936611143718),(1453,15033679905),(1454,767614100285683728870908674079),(1455,279804674422274725315143262222),(1456,15704342561),(1458,1085494517682217105),(1459,111829881542927794162778146),(1462,132506251944081),(1463,132506251927697),(1464,1499182),(1468,15100797085),(1469,108202661326189092844003375),(1470,1116992773749678110),(1471,916110389599664489782082723874),(1472,13355960682153647759407),(1473,1072086905319131526619818442786),(1474,30226724577600827782922274),(1476,1117024661197946937),(1477,1013412174632255504),(1479,1121528812259319953),(1480,711652309847171095),(1481,1058470170803470504),(1482,30830486416546750760370182),(1483,12618550336945597931607),(1484,126457662201920),(1486,9150404794861318774800),(1487,74962256073004386170961950),(1491,119859250970688),(1492,1523770),(1493,1008926175781453855),(1494,614090801750051959004069101598),(1497,1121528813870317752),(1498,38219726894767858523100628846864089120),(1499,12027736552154121953286),(1500,391858252256043039),(1503,1085494517749383337),(1504,16107659376),(1505,3948053645617617387566),(1506,1080950781651591198),(1512,113643491624268673533354039),(1514,8855364983772758269967),(1516,1080962878159519856),(1521,2332729671694228797331117218906127),(1523,108203104088588605979025455),(1524,8671010155020405497970),(1525,1053962172055666794),(1527,9150639005135377129515),(1532,12618036865563303231567),(1534,166029410197518),(1537,8855473096552094556231),(1538,1080983764853022751),(1539,1080983769819512863),(1540,37222805907839945487623500226755821599),(1543,119859250200607),(1544,1058472371437559947),(1547,544997684231807063),(1549,1040455771018895529),(1552,8486322015906839584791),(1556,1117024664016519257),(1557,1117015865373171770),(1558,91277847339953085911261201),(1559,100949475365906288218857486),(1561,1058472370161983627),(1562,1035914782559707169),(1563,5829828728713110102049),(1564,102262702350425),(1567,7674777867756701311112),(1568,10671595665),(1569,1080977166776803392),(1578,9150296712868308394014),(1579,1085462078800461854),(1580,9150638968851158327395),(1583,10670833718),(1584,12322906976431257542670),(1586,1020135437826175645975857856537),(1589,130875075059018910893596686),(1591,708163967759149717407607816223),(1593,9150296712869919252510),(1595,8634112156672665083962),(1597,91277847448039477437923375)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2567062 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ec3c984510eb9 0x173c10e84bd02e6 0x13e2143c2870c2a 0x141425e81fb01a2) (w 0x23dc50d822b06bb 0xa1c36a87970e52 0x131c2758567043a 0x4400b847f033a)) (q (w 0x6a404a8546850f 0x8941148013029a 0x5bc439850311ba 0x1c943668b7e8353) (w 0xdce13c81dd0352 0x8ac02389af1299 0x1cc40fe816f185e 0x1c5c39d87370e7e))) (q (q (w 0x10642ce84eb0ace 0x6a60ee81a8870b 0xe2e390891b0e35 0x7ec137815f0455) (w 0x140c0a6838b03fa 0xdca0afc1dd02de 0x56c23f815f0f26 0x23dc13c88dc82bf)) (q (w 0x8741c2815f0e52 0x159c28a85170bd2 0x5c30a88bd09d6 0x674143815b023e) (w 0x276a00bc011098e 0x5c008815f892a 0x14a44b38c0e833b 0x2bd43494287819e)))) (q (q (q (w 0x12f45cc828706e7 0x14a2143c19d043a 0xa64067834512ce 0x1a421c2c7250e36) (w 0x6741c2838b95ea 0x2e420cec21d097a 0x40456683cb0a22 0x1dca080c4eb0ace)) (q (w 0x278c53380150296 0x19a45a78644870b 0x201c0808237070a 0x7f413784eb0ace) (w 0x2bd4080c615117a 0x87414384bd033a 0x177a0cec0170022 0xf3c4878121134e))) (q (q (w 0xe6e57a82879246 0x131c00b8011033a 0xf9e0bf819d8022 0x1c5c39481dd0675) (w 0xcee27585150e46 0x12f43a08aff1471 0x1cfc398816f0456 0x13ac2b3821d0e76)) (q (w 0x5cc25e43f183fa 0x22f4137821d02e7 0xf3c18c44118c2a 0x237411b8663082f) (w 0x7f41f8841111ee 0x8741f3803f0676 0x13ac2b3801708fe 0x442638011033a))))) (q (q (q (q (w 0x2ec06482fa8023 0x8dc0d8401782b6 0x27a45a286290c9e 0x49c1a98628807f) (w 0x220a0cec6910ce2 0x67438b41b18276 0xbee04a8228833b 0x4219dc02d051d)) (q (w 0x28ac2734011891e 0x1c6a1f3ca2d0992 0x2eb21f8c72516f6 0x1046354869d0766) (w 0x1cdc39a83b30a6d 0x2bd4208443f8e86 0x874008802b097a 0x1cfc1bb873088a3))) (q (q (w 0x19a21bbc7430e6e 0x1aa43ff83cb16a2 0x2bd4008802b043a 0x52c55a445188a2) (w 0x9bc275856711ba 0x115e0fe8615117a 0x34406483551441 0x7f427588c50ace)) (q (w 0x11440ad843d06ab 0x1a4410e86a90ffe 0x1146008802b0d12 0x8743ff835502b5) (w 0x11421aac6910d12 0x1ab408c445195ea 0xc66356831888c7 0x56a228c48f08a1)))) (q (q (q (w 0xb240fe88c50f76 0x1a4434986890d3e 0x87435487ff0d4a 0x1c5c560872888cf) (w 0x10fa23dc4510e5a 0xecc1bb84f311fe 0x1cfc39b87430e72 0x4421e821d097a)) (q (w 0x1e3458482e68903 0xac233821d088e 0x11442408ac10022 0x111e395861485cf) (w 0xb9c240c6dd0f36 0x7f4008843d08fe 0x118c32842e788f6 0x119c10e84bd11a6))) (q (q (w 0x11443a182e703fa 0x19cc008802b08f6 0x26fc56287808913 0xea452c86630dca) (w 0x874341811908c6 0x87425e8ac10472 0x44015845108ce 0x7f4240848905ce)) (q (w 0x4421e847f08f6 0x2ec023811c85cf 0xd9439883a30bde 0xfac1f482d305d6) (w 0x226c06480de8747 0x37e35b815b0e6a 0x11fc39b83b30746 0x16ac2ce873f02b6)))))) (q (q (q (q (q (w 0x47c30a88bd0832 0x7f446986510632 0x119c21e87170e86 0x56c008802b08a2) (w 0x9bc221431985ce 0x22f405d80c911ba 0x13ac30a88c50ace 0x2ea41d1c1fd02b6)) (q (w 0x44015845108ce 0x110e18c823905ce 0x1cb4231c2790745 0x119c17383190886) (w 0x123c22880110056 0xc661a6882485cf 0x110e068816d0455 0x440158af51545))) (q (q (w 0xfbc5c2445185ce 0x23fc39a8309103e 0x123c39f87390d6e 0x119e10e84bd0766) (w 0x35c1d28293073d 0x119c1bb447b8176 0x87425e848f0e6e 0x1b54614828088cf)) (q (w 0x1bd2140c2390592 0x1e346148901057a 0x87425e82c90502 0x123c21e84670472) (w 0x273a140c01108a2 0x77436e85170bd2 0x10f414087430f5a 0xbd40088451091e)))) (q (q (q (w 0xe62140c2e70022 0x10c40cf89c90326 0xc5c23d80f08327 0x106437785ab046a) (w 0x2a8c3a187370766 0x64c0ad811f0056 0xb6c2288431091e 0xb9c10e80110502)) (q (w 0x22fc0c88abc833f 0x1592075c0f101d6 0x8a44cf839f10fe 0x3ac05d80d301ae) (w 0x47c0158aa302d6 0x10c424781930502 0x87400882e708a2 0xaf600882e712ae))) (q (q (w 0x8e415e8a110ddd 0x67c173801105b6 0x564503837c85eb 0x34c06b80b5133e) (w 0xaf411a80f101e6 0x1e4434381310d4e 0x2a8c16d819f05ea 0x64c140811f0056)) (q (w 0x441738451091e 0xb9c00882f7043a 0x134c015c281023e 0xac1e6849714d6) (w 0x1bec50f40b58022 0x303c213871703fa 0x8740fa8693016a 0x87447f8152816b))))) (q (q (q (q (w 0x2d9a078c0b501af 0x35c41941538d8a 0x440fa8497079a 0x1c7a06bc21d0056) (w 0xc1c2b38c0900be 0xfec13084eb0a56 0x17e008843d043a 0xf3424b80d71066)) (q (w 0x874015801103ea 0x10f422b40d7816a 0x28b42e0823c833f 0x8dc32284d304c3) (w 0x24a40788691033e 0x874015801103ea 0x17c078c0d7016a 0x28b416b405f816a))) (q (q (w 0x5ec5cb85c0816b 0xfdc32284d3047a 0x10941b685f90b56 0x17c348869b097a) (w 0x440fa80d701e2 0xbf202fc21d0056 0x1e1c36487210966 0x1a745d5805f0d3a)) (q (w 0xeac1b3405f80be 0x1cc427987f90762 0x16f439c83dd11fe 0x10642ce85170bd2) (w 0x874008873f097a 0x7f430a88bd0556 0x2a6c1cc40d78e2e 0x28544ba40f1843a)))) (q (q (q (w 0xac47f80f108e6 0x2d432740f18022 0x1ca416488e7046a 0xc740bdc0110056) (w 0x145c30a8573117a 0x3c4213805f15ea 0x17c57a80d71252 0x3c61f984bc81af)) (q (w 0x87438b873503fa 0xa06620863c833f 0x1e02155c1dd0955 0xe6422e82ab07e6) (w 0xaf628b85e9043a 0x115422981910ff5 0x7f40bd42d788e6 0xb5c28b82bd0ae6))) (q (q (w 0x67c008802b092a 0x17c57a821d097a 0x7f44bc419f81ae 0x54a173c4270e2e) (w 0x10f423f81fd084a 0x14343cc853682a7 0x77417c876d05eb 0x1acc394871f02f6)) (q (w 0x17a445e81b302a6 0x10f428b86150ae6 0x12f401584d90022 0x35c0cf82e7043a) (w 0x111a02fc05f15ea 0x1c84364878703fa 0x4421e847f00be 0x1c61b405f891e))))))) (q (q (q (q (q (q (w 0x21dc42784d31006 0x47c57a8497035a 0x24bc2698bd881af 0x117428b85e9092e) (w 0xb5c06b88ff0732 0x4ac52940d7892a 0xf3424b84d314d6 0x103c254415395ea)) (q (w 0x11fc38b873f01be 0x145c2f48011087a 0x185445e84190b56 0xaac50d82bc81bf) (w 0xb5c1cc845d01be 0x145c2f4815b092a 0x54c0158011043a 0x44015821d01ae))) (q (q (w 0x24a413040d780be 0xb9c06b40df89a6 0x1a9c51685c082a7 0x4401581530262) (w 0x134c11e805f1252 0x2502098c02b01ae 0x185445e84bb1266 0x35c213813102a7)) (q (w 0x2b9206bc05f02b6 0x125416b84d3092e 0x4c606b80110056 0x1a9a06fc0df10ed) (w 0xe8c11a8237016a 0x44015892901be 0x35c39b872100be 0x1bec21240df8262)))) (q (q (q (w 0x1c8409880df0ef2 0x17c0ad801101ae 0xbac20e405f891e 0xb5c2698abd1726) (w 0x106a06bc495092e 0x2e4c22d82f3062a 0xb5c269800b157a 0x125c06b8495121e)) (q (w 0x134449d82908017 0x243c517841b0322 0x2c55d892908e6 0xac008805f09a6) (w 0x54c25e40d7892e 0x87402f800b084e 0x2e008802b01ae 0xa8a008c04d0e2d))) (q (q (w 0x1ca438d827303ba 0x42026c6b30e2e 0x2bd44d0405f9342 0x1704125839481af) (w 0x19c206fca2d1766 0x19ca098c19d0362 0xb8c1484153805a 0xaa0bdc0090992)) (q (w 0x12f2005c00b098e 0xae10e80030822 0x2f0a0cec00b0701 0x31dc39383eb05a6) (w 0xf2a0cfc00b0e46 0xd1c2df82350b86 0xac20d6c4eb0ace 0x94c3fd406b80d6))))) (q (q (q (q (w 0x170c02382350646 0x229c10e84bd13c6 0x2c6414881ad00d6 0x13ac2b38807108e) (w 0x87425e802b0016 0x122035c19f03fa 0x221c25d419f8016 0x22f40ce819f00a6)) (q (w 0x2c02f81fd0c2a 0x2bc3df405f80d6 0x12f2035c00b12fe 0x17c10e806b1026) (w 0x185445e8ba903fa 0x10a418e405f8016 0x17c2748abf01ae 0x17e0058615117a))) (q (q (w 0x17a035c2090f45 0x31dc1e2405f95ea 0x40425e419d8016 0x2c10e86a30006) (w 0x19fa080caf500be 0x115c11b865f168a 0x17c0808429033f 0x1d820d6c00b1206)) (q (w 0x197a11ec6a30966 0x115c33f82370286 0x7f4137823d0852 0x240c0a88615117a) (w 0x8dc32f41438016 0x4ec340842908ae 0x240c0d68143027a 0x185445e87b70976)))) (q (q (q (w 0x6740fe805f0016 0x6761c284bc8287 0x10a435084b30ebd 0x22f40fe826f02a2) (w 0xfc56a41518c2a 0x50c1c587290e2e 0x69c538403f80be 0xf4306803f0e36)) (q (w 0x1c7c39387250e46 0x9fa01fc00b0286 0x7f408081a78016 0x69c0cf80af007e) (w 0x40601f81fd00be 0x12ea0cfc6d10479 0x7f4137819f02a2 0xfc0808615117a))) (q (q (w 0x214425e41018016 0x185445e821d0efe 0x22f43e841518016 0x1ac0cfc1fd0c2a) (w 0x105c32f406b843a 0x1ac0cf8457046e 0x50c01f8ad902a2 0xfe080800b00be)) (q (w 0x2c38b81fd13b1 0x4c442282de80d7 0xa1c0014101823e 0x4040fe8af51026) (w 0x22f408f87b702b6 0x2ac2080c00b0c2a 0x1c6c14c80450446 0x1c94393871f068a)))))) (q (q (q (q (q (w 0x2bd440941318016 0x185445e815b0006 0x4c41cd81fd0016 0x185445e87b70202) (w 0xfc0ad811f00be 0x46c0ff84ba807f 0x5bc59781c70782 0x31dc39387170e52)) (q (w 0x13ac28a87230e4a 0xfc0058615117a 0x1cf4481835680bf 0x8740b987a48203) (w 0x40445e81fd04de 0xf4306803f00be 0x2372098c00b0c2a 0x50e0b78c7b04ee))) (q (q (w 0x8240a8c1dd139d 0x69422781430f3e 0x87402f81010262 0x159c28a85170bd2) (w 0x2c01e860d09d6 0x40438b405f807e 0xfc005803d0c1a 0x32408d81c682e7)) (q (w 0x1ca4194816f01a2 0x145410e87230e4a 0x5cc01f800b09d6 0x113c00b8c20833f) (w 0x4c40d281431242 0x56c0cf81fd04de 0x159c28a821d00be 0xfc30a88bd09d6)))) (q (q (q (w 0x41b9401782e6 0x278c00a80ec807f 0xdcc02fca67019e 0xafc4a240ed897a) (w 0x4c639f85170bd2 0x5c21e821d01d9 0x13ac2b388070e2e 0x1cd442380b481db)) (q (w 0x21dc2e183f3046a 0x56c27585670d26 0x25120b9c1fd15ea 0x299c0b5845508ba) (w 0x145c2f484370d26 0x56c39f84eb0ace 0x5cc3988af50e6e 0x1c5c076803f0736))) (q (q (w 0xe2a01fc0170016 0x1c7a076c0170002 0x1b8c380817392c2 0x1a4400880cf060e) (w 0x5c21e800b086e 0x87425e87210d66 0x5ca008c0ed15ea 0x10dc18386e317c6)) (q (w 0x16120b9c6b3087a 0x8dc2e1819f83fe 0x1c6c1288b2d1716 0x5c06789e302e6) (w 0x1acc2758567100e 0x87425e800b0e46 0xfc07680110716 0x457a8b7c8023))))) (q (q (q (q (w 0x3b621e8457043a 0x22f442388510d35 0x5ce10e84bd0c2a 0x5cc34b824d0f89) (w 0x1a9432280b505f2 0x12f402f86890d3a 0x201c28b85bd043a 0x7f413784eb0ace)) (q (w 0x8dc11a8615117a 0x44076843d08ae 0x5ce57a8017007e 0x106c02f83cf0c89) (w 0x10f410e86b9097a 0x139c3e48620834f 0x191434b83cf0a22 0x69c25e805f0d4a))) (q (q (w 0x201c28b85e9043a 0x134411b84eb0ace 0x115c11a80ed02e6 0x5c21e803f0022) (w 0x2014603401195ea 0xd54354403f81b6 0x2d6c00840018002 0x17c143800080bf)) (q (w 0x2bd40088017087a 0x4610e81f50003 0x1c7a02fc14d089d 0xc1c25e884705ea) (w 0x1c8c359843d009a 0xb4411a80b505f2 0x145c2b987291012 0x105c390404d8e2e)))) (q (q (q (w 0x1ca440482d1009a 0x193c38b85170ae6 0x1c5c3948ac111ce 0x145c2b98017043a) (w 0xada026c0110002 0x14dc17f843f00ca 0xd7c25e89eb0106 0x16f421e83071872)) (q (w 0x1cdc3a183090a2e 0xddc25e40db8e7e 0x4400b821d01b6 0x7f430a88bd04de) (w 0x3c439a40db809a 0x10dc10e86e312c2 0xd8c522831a81e3 0x1f143fc8131070e))) (q (q (w 0x1cdc06d80f10e62 0x183428b85bd002e 0x185445e826f007a 0x2c39e81a50e7e) (w 0x36e000804d03fa 0x4406d8b790ce5 0x1e940ee88ea81b7 0x12f43cc847a81e3)) (q (w 0x11c09b8907023a 0x224c2868881163a 0x15cc0ee8809102a 0x17c20c85ab0a2e) (w 0x4c610e84eb0a2a 0x1eb40fb8c4111f9 0x3c409881738d06 0x145c2b98437043a)))))))) (q (q (q (q (q (q (q (w 0x185445e81fd04de 0x7f41378b668263 0x145402f8615117a 0x17a40a841a789d6) (w 0x13ac28a805f0a2e 0xed453b866282a3 0x25843c08363103e 0xfa20d6c4370dc6)) (q (w 0xa02104c4d106fe 0x1a0c0d6876311f2 0x69c0d281510f1a 0x10f410e813109b2) (w 0x4c60fe84eb0a2a 0x7da0a8cac102a1 0x1a0c3d68b511612 0x155c1bc41a782a2))) (q (q (w 0x6c45a88781064e 0x5443418341121a 0x10f406d8131034e 0x420c859d002e) (w 0x4602680110016 0x40c1c780ad06fd 0x13613a801787d2 0x185445e88d30ca2)) (q (w 0x1d3c13340db83fa 0xfa44f782088207 0x1adc3a181030e6a 0x110c33980db0ce6) (w 0x13ac2b3871703fa 0x440ad811f0002 0x36c02f855481b7 0x40e00084eb0a2a)))) (q (q (q (w 0x22f4137842b1241 0x159c0fe84430c2a 0x17c081815b09d6 0x4275851501b6) (w 0x4626380018022 0x1a84354845f0871 0x10e43d440db8d26 0x2bd406d41038f06)) (q (w 0x2bd435240db8006 0x36c0a8c0030263 0x1d0c60b84bc81b7 0x69e10e873b0e6e) (w 0x2b0408181dd12d5 0x2c2758515034e 0x5cc39f410381b6 0x87406d8b9f0206))) (q (q (w 0x2df40f840db8006 0x56c34e86a11132 0x5ce53f87e08207 0x8740018af50205) (w 0x40e001813101b6 0x1d0c0b7845f0379 0x173c27585670e76 0xc0c4b541318c2a)) (q (w 0x87409881dd152a 0x6940ad84eb0a2a 0x36c5b08ba90206 0x9ec63d41318016) (w 0x40c098879f0e7e 0x13ac28a80db16c2 0xaa06dc00b1752 0xc9c0eb410395ea))))) (q (q (q (q (w 0xecc48083770106 0x1cdc3a181a5097a 0xac5d4821d0e7a 0xf43068419105e) (w 0x273a015c00b0206 0xac02f81dd1582 0x145c27585e90a2a 0xae06d843d0206)) (q (w 0x2e2435281e702a1 0xc10e802b0e7e 0x22645be84488057 0x20e0ad821d0d3a) (w 0x40e001802b15ea 0x1b9c14882e50ee1 0x1945838801105a 0x5ac1108b268263))) (q (q (w 0x11740988b0910a6 0x232c27084dd0ca2 0x16ac28b85fd099a 0xecc5b081a50832) (w 0x30b2098c15b0e6e 0x324316415183be 0x1bbc11d840c834f 0x1454098873102a2)) (q (w 0x1adc5b0808309d6 0x56c39b83b30e72 0x5a41ab40838ce6 0xc0c3c3850d0b96) (w 0x20c02f803d0c1a 0x13ac28a815b087a 0x2acc3c2408396c2 0x121c16983eb00b2)))) (q (q (q (w 0x14142e5851b02d2 0x16636e879b0a1a 0x71c099881502da 0x20c3a1879103ba) (w 0x14543068103034a 0xc5d484eb007a 0x2d8400080db087a 0x2312015c00b0056)) (q (w 0x20e3618505034e 0x1eb45c48c290ddd 0xae008821d0056 0xd2a06dc00306e5) (w 0xcc3344103859e 0x13340018af50ea6 0x4410e802b0002 0x18aa0b4c17f0263))) (q (q (w 0x1444398815182a2 0xe3432841a78d82 0x1cfc39e8743034e 0x2c0b481311752) (w 0x23e453441a78056 0x1b0428884931612 0x6b62758515043a 0x23f40d8c0330d05)) (q (w 0x6b418b88930592 0x14540d380f1034a 0x145c27585730bfa 0x2ea4000821d099a) (w 0x5a400581310056 0xac1cd81318022 0x2df40a386a882d3 0xac10e81311246)))))) (q (q (q (q (q (w 0x5a657a81690006 0x1084300835102a1 0xac5d48001099a 0x145439e873f023e) (w 0x2c0b4813109d6 0x69e019828e82a3 0x4fc18b81470d0d 0x69c10e85110066)) (q (w 0x2d1403e4033899a 0xba203ec28f0eca 0x19d209fc90d060a 0x4fe09f861f0a42) (w 0x1b040b1890d0801 0xc019807d027e 0x145c2f48001023e 0x4c401584eb0a2a))) (q (q (w 0x440b481510016 0x22e436085568023 0x6c42b58b090bd6 0x400584cd0022) (w 0x5a4098802b1752 0xf1c44a400182a2 0x129409e841f1062 0x104c1b187348023)) (q (w 0x19cc09b84bd002e 0x20bc0018693043a 0x1c5c0fe87430832 0x56c02686728057) (w 0x185445e802b023e 0x2cac39d402b8e2e 0xf0c0b5816f0dea 0xac18b865111ba)))) (q (q (q (w 0x1d0c38b821d086e 0x2c06d84eb0ace 0x18ac0238a808057 0x31ec03d854f03b2) (w 0x1152019c327034a 0x11bc456804d96ae 0x133c53580330e76 0x4dc25e8901064e)) (q (w 0x1d0c38b849d043a 0x13ac28a80030d26 0x1cf406d803d0c1a 0x1cdc015800b0002) (w 0x201449e88408067 0xce019867280f7 0x2bdc1a680251049 0x4d4297862d0e62))) (q (q (w 0x76402380790c56 0x5bc63d854f03f6 0x69434986b70e76 0x63a012c15b023e) (w 0xcfc5df849b1492 0x1e62678a6b099a 0x1cc418587570e69 0x69424e802500f2)) (q (w 0x183427585670a2a 0xc0718033007a 0x439e80db0e2e 0x9639b802b0016) (w 0x1cdc01287ab0ca1 0x10cc32840258e86 0x1a4c0128011062e 0x4001821d0e86))))) (q (q (q (q (w 0x2c07688a68023 0x2bd45d481fd0006 0x13c41d984bc804b 0x1aa4019c21d0057) (w 0xc10e869d16fa 0x68203ccaf50022 0x440018b7d07fe 0x410e8079004a)) (q (w 0x1f4c188402595ea 0xc57a86a9051e 0x9603c80250002 0xecc278407982fe) (w 0x4411c803280fb 0xcc62086348067 0x9411c844500f2 0xac33d40338022))) (q (q (w 0x4411c821d0066 0x76c62086408057 0x444b586870067 0x145401287a900f2) (w 0x36e005802b09d6 0x2ec08e80651649 0x2b3432087c302d6 0x13ac2b3844511ba)) (q (w 0x14ec3a7878481db 0x3b446b8137002e 0x10dc0fe84bd0886 0x1cb403c8011043a) (w 0x159c01286dd0f36 0x36c005802b09d6 0x4c61ac858281db 0x11140d0864103b2)))) (q (q (q (w 0x5ac3f58188826b 0x9dc266885313be 0x5402c413d826a 0x9dc02cc81510a6) (w 0x4d409e876711f2 0x44001821d01da 0x945f787a90e5a 0xf430684eb0a2a)) (q (w 0x10f4000800b0056 0xae015868701b6 0xfc431482930631 0x1c9463b813311be) (w 0x56c00083a30e42 0x1dbc41140db8016 0x1acc391872502de 0x3b627585670472))) (q (q (w 0xb1c1548c3f0b41 0xd3441289df0dce 0x206c556865f008e 0x133454a8c7b102a) (w 0x145408f821d04f6 0x36c07681a509d6 0x1e411c86150b9e 0xac5b080110002)) (q (w 0x20a09ac0250016 0x1b343c9875f002a 0x9ec63d881510a6 0x13ac28a823902b6) (w 0x19fa041cb61034a 0x20c09a827b18f6 0x14542e780db01da 0x2d8403c84eb0c2a))))))) (q (q (q (q (q (q (w 0x8e4012800b0056 0x30ac3e740838022 0x132076c6150022 0x214c4ef816b08da) (w 0xf4306827b099a 0x3b41d18b61034a 0x1e400882390106 0x94005802b0002)) (q (w 0x1454019896a809b 0x133c547403389d6 0x76402c408396ca 0xcc21e84630262) (w 0x2fbc4a586870266 0x1834026872d0f22 0x2d84275803d0a2a 0x4001800b0056))) (q (q (w 0xae03c80250022 0x111402d8b6d0c3d 0x40158079004a 0x2832012c0110472) (w 0x1a1c09d81190726 0x94000802b00f2 0x2db4096864e804b 0x107a019c6710fa6)) (q (w 0xac012811f028e 0x26a2008c0110472 0x1a1c20f87d30b1a 0xac012811f0022) (w 0x11a2008c00100f2 0x2d4502402593fe 0xe841ea849b0322 0x672015c46b08aa)))) (q (q (q (w 0x13ac2b38807043a 0x185445e81fd04de 0x13645d4849d18ae 0x131c57a80010022) (w 0x1834080404d8022 0x31040384059807a 0x18e433f81c30abe 0x11140d0816f02da)) (q (w 0x159c28a849d11ba 0x22f40fe826f09d6 0x402680590c2a 0x16e00580111752) (w 0x8740b78a670979 0x21203cc4eb0ace 0x3d45ae816d13c2 0x145403c879d034a))) (q (q (w 0xf430684eb0ace 0x1b441ae407983fa 0x8740b781430456 0x9bc27585670a2a) (w 0x21630a88bd03fa 0x1d3c06982090ef9 0x4dc0238015023a 0x19fc29d881510a6)) (q (w 0x1b3432f81a504ee 0x1e403880850f3a 0x9bc02c805b046e 0x145424e800b03fa) (w 0x2ea430a88bd09d6 0x131c02680110002 0xbb401540158022 0x2c10e804d002a))))) (q (q (q (q (w 0x7a200ac0110002 0x87421b802b07a2 0x44235849d0016 0x176406d404d8002) (w 0x35c4d08c770e4a 0x129435987230e2e 0x173c00584d90002 0x540088615117a)) (q (w 0x2c02c8af480b7 0x16c0fe85c300e2 0x540ad84eb0ace 0x1660008011093a) (w 0x1c402c80db15e9 0x159c000849d0b86 0x4430a85cf09d6 0x16c0fe801502b6))) (q (q (w 0x16413c827e80b3 0x54005805b03fa 0x1ac1d180328017 0x441438615117a) (w 0x47c000800b0a66 0x22f40358279002a 0x400585330c2a 0x442638015023e)) (q (w 0x600884c7009a 0x159c11d81030369 0x2e20c85ab09d6 0xc0008b710d1d) (w 0x289a00acaf50023 0x2dc4000868f11fe 0x83437e403395ea 0xcc0008a7d0002)))) (q (q (q (w 0xce00a84c716e2 0x10dc026c6e312c1 0x1a3c51388ff00b3 0x2dc40008033002a) (w 0x5600a84c715ea 0x4019cb711675 0x1ae000856e80b7 0x1a72038c2070d1d)) (q (w 0x8ba018c031085e 0x1e628b82c90bd2 0x1c4438a80858e1a 0x5400086ff1676) (w 0x1a4c03c86a081a7 0x9c400186a50d52 0xc203cc0d3002a 0x1aa434986a10306))) (q (q (w 0x145c2f480030d4a 0x34c13880d300f2 0x1914632824280f3 0xc34986a90fa6) (w 0xc1a486690a2e 0x35e247807881a7 0xc9c06dcaf112b9 0xf430682431202)) (q (w 0x1e4069869d085e 0x694000868f0d52 0x1a4400a80d70d46 0xc5c22240d78006) (w 0x47409c81370c4e 0x433780010dfe 0xe9425e40ed802a 0x27ac19383230526)))))) (q (q (q (q (q (w 0x10642d5871510f6 0x35c0768a750176 0x2444c540ed8002 0x1a431386b103b6) (w 0x1454076804700ca 0x1c2c37f80d709d6 0x19600a80010e1a 0x1a638a89010979)) (q (w 0x214c03483491239 0xc9c1a6862703b6 0x123c56f870f01b6 0x1bfc01e80650c1a) (w 0x9c403c80150002 0x84c018406581ae 0x47c03c80030d52 0x9c400080651676))) (q (q (w 0xc600080651676 0x19628682590ad9 0x185428a88bd1636 0xdec034c1dd09d6) (w 0x1a2434f847f1546 0x1a4c0008015087a 0x1e600180310d22 0x35e0ee8b8309d5)) (q (w 0x1a7c344843d0d4a 0x137206dc6a3034a 0x1294344843d07be 0x36c4f585170bfa) (w 0x54348869300f2 0x1aa40188c390002 0x34c34e40ed8006 0x5403c80db01da)))) (q (q (q (w 0x1a4c34880010062 0xc9c1b540d38006 0x306c01c845d011a 0x4a45ab851f08aa) (w 0xf4306811f10ee 0x71c023816b03ba 0x145434981a50d4a 0x7741db833b09d6)) (q (w 0x1a4c34880310d4a 0x1e435184eb0a2a 0x434780d3002a 0xa4c2ff408d8006) (w 0x2a4a06dc43707fa 0x1a6c06d8131099e 0x10642d5815b01ca 0xd3435184eb0a2a))) (q (q (w 0xc434e8c390252 0x5403c86910d52 0xc000868f01a6 0x47c0468213011a) (w 0xbfc250407981a6 0x1c1c18482dd06be 0x1c2c35786ff11fe 0x1c5438480150002)) (q (w 0x1e413880010e22 0x2754383408d891e 0xf4121860d0a6e 0x30e4385843d060e) (w 0x34e00087150062 0x1192072c8050919 0x1b4072870707de 0x1f8c2fe832705fe))))) (q (q (q (q (w 0x10f406b835f0a2e 0x1e438586af0dfe 0x5400087151872 0x2b7c387803101a6) (w 0x23400a80010e12 0x1b60ec8b1a8063 0x1ac03c82710061 0x1e4530807904e2)) (q (w 0x7d400a40318002 0x28b406a8a5a80f3 0x4943278ad50282 0x1f2c60882430d6a) (w 0x1f9c5af8629008e 0x1c8438f8aef046a 0x1c8c38b87290d22 0xc403c80230d66))) (q (q (w 0x23600a843511fe 0x2d7c069c09114bd 0x17c07c87810d8e 0x41a072c4eb0a2a) (w 0x164c0ee809104ba 0x6cc07286a50d42 0x8c608803d0bea 0x10d447f803100f2)) (q (w 0x7e00f808d002a 0x7c046c4c70061 0x3960898700803f 0x1a44390871f16be) (w 0xc1c35987230e52 0x19406b40ed802a 0x17d428a81b300be 0x11fc000803d09d6)))) (q (q (q (w 0x19600a88ff087a 0x1fca080c2490169 0x90c5d380ed00ca 0x19600f843d11fe) (w 0x2e4c177815712a9 0x25dc37184cb02f6 0x7c032843111fe 0xc403c8023002a)) (q (w 0xa4200fc03102be 0xec15988011496 0x35407480ad0792 0x47c0118c331386) (w 0x21dc1248129109e 0xc424a810080cb 0xc403c806510ee 0xb459940ad803e))) (q (q (w 0x2b4080c15301db 0x12400fc031003e 0x14410184ba8093 0xf45af85f5015b) (w 0x1c8c63b86b50122 0x5400f80010d66 0x1e401880230152 0xb143fd4103900a)) (q (w 0x2c1c19182e10522 0x24402041199002 0x46431d800f0c6e 0x11c025805f039e) (w 0xb244388515046a 0x2a40ee800109d6 0x1e400a88050046 0x40c018801f09a2))))))))) (q (q (q (q (q (q (q (q (w 0x2b0c348400f8092 0x7c01e800f0c1a 0x1065d3800f802a 0x2d7c2fa80f70159) (w 0x1a4463b871f007a 0x435987230e52 0x297a024c015003e 0x21c428b85e91092)) (q (w 0x3d4603801503ba 0x54275851500be 0x2a600780410092 0xf42fa82010a79) (w 0x1a8c0ee81a510a6 0x1a7c35286a1114a 0x7c02080490152 0x234020c00f002a))) (q (q (w 0x10dc0268ba68153 0x136018801f0152 0x8c026807b181d 0x1c7a03dc03100f2) (w 0x2d7c121896101ca 0xc1c39187290e42 0x13ac28a805f087a 0xc421b86e3002a)) (q (w 0x16602c803081cb 0x212407c8b2901ad 0x10f400a800103ba 0x16460285170bd2) (w 0x13ac28a805f01ca 0x2a403d808d002a 0x69406b4059803e 0x1a7c34986a50d46)))) (q (q (q (w 0x10f402c86910d12 0x5400f80010152 0x2bc00f8bea80b3 0x1242758515039e) (w 0x77400f8001001e 0xa42007c015009a 0x2d7c02386b914ae 0x1454424805f09a2)) (q (w 0x8428b84eb0bd2 0xc402681dd001e 0xfa007c059002a 0x16401880790046) (w 0x3e01884c7001e 0x1a7c344843d01ad 0x1a9434980010082 0x5400f86a3034a))) (q (q (w 0xc4263800f0d22 0x76214801c801f 0x774425804709f5 0x1564169801d0256) (w 0x69403c8023157e 0x5400f89a109d2 0x7600780310ad6 0x7437189610dad)) (q (w 0x7c21b89a10062 0xb401884c7001e 0x13ea00ec00f04d6 0x8c55f855905a6) (w 0x1a4435181a500f2 0x13ac28a83b7008e 0x77400f8031001e 0x7400a86930d4a))))) (q (q (q (q (w 0x103c06d85768043 0x11741b58961064e 0x5ac01086e308aa 0x13ac42985ab0a2a) (w 0x56c01884370832 0x1a4c35281dd001e 0x5400f86a3034a 0x131c00e869d0d22)) (q (w 0x7434980ed0062 0x123c007c031001e 0x90c5748896803b 0x7e1d4849b145a) (w 0x7c010c49b032d 0x7439087e3064e 0xc400781650752 0x30444b401f860e))) (q (q (w 0x126c51682430cc2 0x156432f402d8752 0x26ec44b82d30182 0xc9c24d8a2d0486) (w 0x3c0b283a90fc6 0x1e2201fc3070062 0xb40d2803f013a 0x5400e803d0c1a)) (q (w 0xc1c018800f02ca 0xc9c010401f803e 0x3c0b283a90fc6 0x745d583070062) (w 0x127455e401f803e 0x123c21b83f512ee 0x7c03c802189a6 0x7e0468031001e)))) (q (q (q (w 0x1a4400a801d06c1 0x131a00ec08d003e 0x1e4018801d0042 0x1f74039401d801e) (w 0x2040ae401f860e 0x7e010801e805b 0x22141808081072d 0x5941098475121e)) (q (w 0x7400f8349060e 0xc403c8023001e 0xc403c8021002a 0x270a00ec08d001e) (w 0x132c02e8247001a 0x69453d83e70992 0x8c55f806509d2 0x2e3c1a688770492))) (q (q (w 0x27941ca400d8252 0xd345c7800d1412 0x1e442781291342 0x47c018800f002a) (w 0xc400e8101003a 0x455286fc801b 0x41a007c00d0216 0x1c1c0ee825d01f6)) (q (w 0x1bfc38587110e1a 0x5447f800f0002 0x1c1a00ec00d04e2 0x1fc0b882d307d6) (w 0x2b7c38781dd10a6 0x437f871114fa 0x9c4006401f802a 0x3e007801d003e)))))) (q (q (q (q (q (w 0x23200ec00118bd 0x1054164400f801e 0x1bfc38880310672 0xc426380150002) (w 0x7e0068271001e 0x1c2c3888adf01ad 0x10f400086ff0d5e 0x9c400a801f001e)) (q (w 0xce4263400f801a 0x401883070222 0x3e0068271001e 0x3a00ac0010cdd) (w 0x36000800d14c2 0x1bfc34780530e11 0x340008b71001f 0x34000800e803f))) (q (q (w 0x860008070801f 0xae4011c3870635 0x13cc3a585131462 0x34398873907ba) (w 0x90a018c737181e 0x253439886930506 0x2534018403f801a 0x1cfc34987371886)) (q (w 0x1060ee868c8063 0x1cdc2b0803f0e7d 0x10400f403f801e 0x1a5c352869d065e) (w 0x34007803f0146 0x3c5b88020801f 0x340518030803f 0x8600f800f0042)))) (q (q (q (w 0x1a9434e832f13a5 0x7c01086930d2e 0x2bd4007c00d001e 0xb2448a836a803f) (w 0x3104337402183ba 0x1c5419c80208063 0x3400f8aa705ba 0x9c400087110dfe)) (q (w 0x9c40074021801e 0x841388708807f 0x1c52010c00f0002 0x340008aa705ba) (w 0x3c00f801d04e2 0x44488021098e 0xfc384400f801e 0x1aa2007c001001e))) (q (q (w 0x17a435286930d16 0xc35085170bfa 0x3c5b8806a803b 0x315463984ec803f) (w 0x3a010c5110d52 0xf84349403f80d6 0x21b40a688ed0e72 0x3400f8617109a)) (q (w 0x3415a86908083 0x2c24476804110e2 0x7400f800f06a6 0x89c334401d801a) (w 0x17c0ee88490cea 0x213400e86830ce6 0x7c00686171162 0x82a00ec03f04e2))))) (q (q (q (q (w 0x10f406b81a500d2 0x1a44349869f0d12 0x7c13880030002 0xc3f8801d007e) (w 0xd4c1f04041807e 0x1ce4349894d0ce6 0x7c020800f0d6e 0x17c4e74049801a)) (q (w 0x7421e804903ba 0x185c42688b109b2 0xfc138801f0082 0x1a0c1a98c6a803b) (w 0x3427586a517aa 0xfc020801d04e2 0x1882007c00f003e 0x10c030401d89b6))) (q (q (w 0x2cec06c8035004e 0xbc4539811f0002 0x21dc427812910ba 0x3c0008b3b0d3a) (w 0x7e001800d0d26 0x1a84349802102b5 0x7e00f800f0006 0x860008033001d)) (q (w 0x7c34b88ed0039 0x1a8422f802103ba 0x1aa4007815b036e 0x760018693001a) (w 0x145c2f4891b0041 0x1a7400686970d26 0x2d442ef401f8006 0x7e00f8511001e)))) (q (q (q (w 0x185c52e884d0e8d 0x2f1400e802111da 0x1a5c00f86210666 0x2cec138800d0006) (w 0x1fc200ec001001e 0x40078b3b0006 0xee44b6401d803a 0xd941f6401f877a)) (q (w 0xa640e885290aee 0xce0ad84190b56 0x2ec11980ff0421 0x47c472801f0066) (w 0x2afc427800d0806 0x459d88770492 0x15da00fc9c3086a 0x29c42ac8033938a))) (q (q (w 0x100c00f84e9034a 0x185c2f089a1001a 0x6ec4b6401f957e 0x8cc014817d157a) (w 0x36401a80270422 0x924427811f003e 0x40078b3b10ee 0x284119401f803a)) (q (w 0x2406a80e9077a 0x924427801f000a 0x40078b3b10ee 0x742638021003a) (w 0xfe1a980ee803f 0x7e007801d003e 0x47c0948a870241 0x10e007801d0083))))))) (q (q (q (q (q (q (w 0x253407c80330bdd 0x3420186930e6e 0xf244b440339342 0x2cec2308249023e) (w 0x21dc00e801f0002 0x126021800f109e 0x1a7407c8a070aed 0x77422e836b065e)) (q (w 0x124118803308b2 0x166c4d080211386 0x118415784030c2e 0x15ac00f80011676) (w 0x3443b8043003a 0x12640454033801e 0x1d41e48291060a 0x47c019800901aa))) (q (q (w 0x340108249109e 0x7c0008b3b08c2 0x3c43b8043003a 0x8cc01382108013) (w 0x140c380d9006a 0x160008b3b023e 0x10dc0d2818508b5 0x14157800909d2)) (q (w 0x7c30b884d08c2 0x344d0884f0086 0x2cec43b82490ad6 0x8400e8001001e) (w 0x10c01f801d098e 0x2982002c00f003a 0x3c00280098002 0x1a442478ac2800b)))) (q (q (q (w 0x1834000868f16e2 0xda007c005007a 0x23c5298a4107a6 0x3640138a93010e) (w 0x1f4c34e842f006a 0xc34786a9000a 0x2854079401d8002 0x904059846d0076)) (q (w 0x127421b8a5309aa 0x1a3c122800d091e 0x7400180050002 0x21340368130803f) (w 0x1a2400280010c2e 0x82c0d2843d0d3e 0x7400f8b710d22 0x7600080030d1e))) (q (q (w 0x1aa200fcb6f0009 0x1a743d780218dde 0x1a4c00e8c55003e 0x3154010401d8006) (w 0x51434e87af0d26 0x7600e81410006 0x28c436c83bf14a1 0xcc434f86890d52)) (q (w 0x188447686970d3a 0x111200fc003001a 0x4400f87d318aa 0x743108693000a) (w 0x144434e40118006 0xc0088668803b 0x1f4c288833c8023 0x4845b785de803f))))) (q (q (q (q (w 0x9e4224402190ee 0x1aa40ad869d0d26 0x1a4c002801f0006 0x4401080110006) (w 0x2dc437f4003800a 0x2ac38440118002 0x7e00680010146 0x92444740118022)) (q (w 0x143e98015802a 0x860018011079e 0x1e64262830d17f1 0x90c5878255065a) (w 0x28c4403859b0b56 0x1cec27586170832 0x1ce43988737129a 0x9e006801f0d6e))) (q (q (w 0x9c3e983cf0029 0x5600280030042 0x2dc403580110005 0x1cec43582428023) (w 0x1cc439b894d0ca2 0x4400a8003003e 0x34637401f801a 0x19d408481e08043)) (q (w 0x1a12013c003001a 0x85c59a887106a6 0x9c20c852b00ae 0x1064295802112de) (w 0x3400880150006 0x131a008c243003e 0x3e0018011001e 0x3c002800d022d)))) (q (q (q (w 0x3e00184c70006 0x2e04274401180b6 0x183455f848f1342 0x44002800f007a) (w 0x47c00180051696 0x7bc0014011801e 0x277a008c0050022 0x9241f384c90516)) (q (w 0x1040088b4b10ee 0xc007811f1676 0x2bd4001c0050002 0xc0008030801f) (w 0x8a008c00304e2 0x28c44f589ed07f2 0x145c02783310b7a 0x1c2438187150c4e))) (q (q (w 0x9c400680010e16 0x3c00183dd0022 0xcc424789d68023 0x19bc6208627009e) (w 0x1c0c38386170b36 0xc00680010e12 0x9c4008800f000a 0x9c4001400d8006)) (q (w 0x1942006c00d00d6 0xa008c735158a 0x62a004c00d0012 0x1bf430b85e1091e) (w 0x10da006c001000a 0xce4235825f091e 0x10f412780050002 0x2400784a5001a)))))) (q (q (q (q (q (w 0x9c40008339000a 0x131c00440018006 0xe12b80018002 0x1d0a002c5db0001) (w 0x2004c73f12a2 0x1f7c000400d8356 0x561318000801f 0x200fc2690001)) (q (w 0xc589402184da 0x9e00182648047 0x141a018c1af0001 0xc16040338006) (w 0xde5e08000806b 0x812000c20f0001 0xc1a1403f8006 0x10e00181148083))) (q (q (w 0xfaa001c0030159 0x29f425f404993e6 0x1360628095012e 0x21745be83b30775) (w 0x1a2434b86a10d52 0x31643d1404f8d4a 0x1a3c0fb869280a7 0x16e1d9881080b3)) (q (w 0x8aa030c0590d51 0xdb45dc40658ba2 0x12f40738aab10fa 0x227a034c4190b56) (w 0x73456488f70f7a 0x185c42688ed0f4e 0x1a4c43486fe80d7 0x1b625e894d1732)))) (q (q (q (w 0x1bfc1d980cf0881 0x12a2038c4bd0e86 0x1bfc451845f094e 0x212039c73b0e86) (w 0x71c1648af30472 0xc9203ac617109a 0x20ec02382930916 0x1bfc451816f0a9e)) (q (w 0x68c03a873b0e86 0x1e600286170fda 0x1e403dc6950e7d 0x22a03cc005173e) (w 0x291c0e48327008e 0x68c245807303ba 0x213428b85e9001a 0x47c00286170fda))) (q (q (w 0x2e2457d400d80f2 0x34039c6a511ee 0x143c03c815b1676 0x135a006c0050c2a) (w 0x17c01340798372 0x360068078810b 0x1ef45cf833b0251 0x214c42688f7113e)) (q (w 0x14584861700d6 0x752006c1a3001a 0x7740e381c90a06 0x1e62b888a280d7) (w 0x11c22585910951 0x1bfc2a7845f02de 0x17a403a873b0e86 0x1ec30b87ed0a2e))))) (q (q (q (q (w 0x14b203acb9f00f2 0x70400440418082 0x11fc39d86ff0082 0x53428b85e9173e) (w 0x9bc52f8b5e8013 0x40fc80910d2a 0x1d40a68009002a 0x2601e8b9f0bea)) (q (w 0x5203ac5f3045d 0x2400240798dee 0x1bc39e4009801a 0x21e39d87430dfe) (w 0x2045c0910b09 0x17c4248b5f01a6 0x145c2f4808703ba 0x1ec30b87ed109a))) (q (q (w 0x340028009173e 0x194428881728013 0x1d0c4ac80a70c56 0x145c2fe86930e76) (w 0x1ee00286150a1e 0xc5c5a185111101 0x4ac09180bd0352 0x23659d8005024e)) (q (w 0x1a8435487ff0351 0x2134287807b011a 0x56c00286170c2a 0x1e41f4408d9676) (w 0x2f9c49187c680f3 0x48c22080bd0752 0x1406781270256 0x1bc354408f82b6)))) (q (q (q (w 0x23403d808f0d42 0x18543f6850f00e6 0x56c59d80790c2e 0x2600680050012) (w 0x15a439b8995047d 0x2bec339850b06a6 0x14447f8735097a 0x136423f8041129a)) (q (w 0x1a4c30a850f0012 0x1bfc39d816f0d6e 0x33c25e400d800a 0x1cf453d830f00df) (w 0x25640b7862b001a 0x1a4c39d86ff0e72 0x2ed425e400d800a 0x140c03580bd11fe))) (q (q (w 0x203cc00503ba 0x23e0d1808b8116 0x12c42b988e700f2 0x13ac3a880510fce) (w 0x212430b884d00be 0x3428b85e903ba 0x31c3794079800a 0x21340e3853b0a7a)) (q (w 0x17a40ee88490c2e 0x1c1c25e808f0a2e 0x1e4386870311fe 0x13ac258875100a2) (w 0x213402f84190a56 0x340ee88490c2e 0x1e600285170bd2 0x5bc011c53f0045)))))))) (q (q (q (q (w 0x11fc03c86a10d1e 0x212430b884d00be 0x145c2f4800d03ba 0xec0444079800a) (w 0x134440289611002 0x18e420484bd02ea 0x140c035865f017a 0x11c3f384b10346)) (q (w 0x213402f84eb0ea2 0x17a40ee88490c2e 0x1428b857311ce 0x14403c80090116) (w 0x213402f84eb0ea2 0x17a40ee88490c2e 0xee002800d0a2e 0x1c1c0d180990219))) (q (q (w 0xc04880f70002 0x1d4401d8a7d0e1e 0x17c01e85f509d6 0x7744248617109a) (w 0x1428b85e9001a 0xf04045400380f2 0x1a8c28188730346 0x1e400186a10d1e)) (q (w 0x340ee805f1092 0x145c30b85e9109a 0x153a001c037000a 0x7e400a81a3021e) (w 0x143c0ad80cf0456 0xa1c55f816f0c2a 0xe405280e8801b 0x8d42a880150002)))) (q (q (q (w 0x1a4c0e381a90346 0x21342b5847f001a 0x4a430a850f0c2e 0x2afc0b7884f10ee) (w 0x11201ccb3b050e 0xe45b087ef0626 0x5c0b781b30aee 0xa1c4278877157e)) (q (w 0x17d459d815b023e 0x68c00a4039807a 0xe4002403b83f2 0x21da001c0090006) (w 0xa1c004c84f002e 0x123c0014039823e 0x134065811a808b 0x1cf40b78a7b061e))) (w 0x1a4c39d86ff0e72 0x35c615117a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,819754099637633139),(1,8855473083362519007347),(2,46),(3,98967590600839),(4,8265127721311807627297),(5,8522940745993075220505),(6,75264118484883553367891999),(7,98415552807026),(8,846816878936724302511395569686),(10,1458346),(11,986376289861705843),(12,3948067152569081389070),(14,711652863495634974),(15,183),(16,159),(17,91277810541034483285803042),(18,4427723038579629817890),(19,819234),(21,9187564043226314096687),(22,6530922113598871429167),(23,544997684231667760),(24,129207784521867),(25,513465336524455954),(26,282276625491972282262648782879),(27,1966192),(28,1121516714342637601),(29,417835),(30,416),(31,767557282543071790373212962831),(32,262474420197709230964245520398),(33,1072090532207275337998464704534),(34,8671005642625423491187),(36,14698528939),(38,916146359717950851494646571027),(39,337599989490908798379878976021858253201438),(41,9150639029324633497699),(42,3689758668148806246415),(44,6715326478095076294686),(45,20106906160968600185669815777079066655),(46,936862535705043083),(47,1360219033223684131),(48,9150404802556759113758),(49,299615645240526346702414938143),(50,31435871780642546117820438),(51,1116958680567398406),(52,614085967375047193722431782943),(53,579425458335512284627951018016),(54,569514684466311536511767928864),(55,100059249369111),(56,1042420474522706432971868995615),(57,51512615468527934496224508783198920751),(58,15938531877369284141113),(61,5030631862444421201985747091456055),(62,544988887064780856),(63,58830449360938),(65,614091105789508499502151958642),(66,1360219035572641839),(67,7261716727097430329837540723916847),(70,5030631862444421201986848348258337),(77,1085493960879374360),(79,819742003734683782),(88,99516541018259),(90,1121523314499977369),(91,123707139006610),(92,7140002453970639841746503871152160),(97,72544035498868365467181078),(110,123705595404402),(111,9187564043224837619865),(112,123708950913088),(115,846816880043695580120248672326),(117,614083548195174838264646516872),(120,6490985163972203157097127589830688),(126,127008761258150),(130,1058472921126355058),(136,136905372663886),(141,54978467217414),(144,86871620321313),(148,123155906691105),(151,222653386473478),(152,1085494515601645682),(170,98967590625448),(172,9150666051473898553478),(173,704545),(176,99515601338502),(177,123709085573234),(178,1121528812863610958),(187,1040430481513177223),(188,986344949082087438),(196,8892371093803075444918),(198,55497297290311987246705503494408912910),(199,127006882013353),(201,614090803705735640322612805679),(204,8486213926217247629345),(205,337599989511240738281074084756503936573585),(207,4243201527155926515718),(208,35737886392352),(217,203424281813093),(227,11142342363015744405542),(233,1540351474990243910),(241,1013423725343785031),(242,4132521067661337313296),(245,55011954648206590394097694),(246,1085480765128712223),(249,1085494517749325969),(251,544971292731113504),(265,132506252337312),(268,512562185968004596741265678358),(278,12618090910408166268950),(279,13577348635934461534265),(301,130869909538296972857040910),(321,34155733464320174276730894),(322,123705796829337),(323,136904298446881),(324,4198909434703780759713382784032790),(327,10604478497),(330,1260128232782483946473938960096592820500160526),(331,59485386977857125768486055215932629015),(336,23576710133417695477227543),(338,9187379368700469903414),(341,1657386792259166255),(356,508942495779250208),(357,8671010169867168497778),(358,8855450501034159759384),(362,1445722007819264055),(364,72846451641938078321229871),(365,9150643533480996839538),(366,36574175444396339576037408),(381,11437233557519047376915),(384,113813212414094),(391,2332724709052263382128670418395158),(392,711652312128872478),(395,136351656902713),(399,5030592233853803528976034066513952),(412,119309226369078),(423,23575307996200166655909894),(428,1085494517279621265),(429,1085487363003785247),(436,337594504640363670422709973786928938876960),(439,56826525286097205461726660409856114694),(442,2454453846526874765782938726744096),(449,2398324453952643661847),(452,36574175471421784959795225),(456,1072086299564918101250582765585),(458,9187564043223227007144),(462,9187564043226314375215),(463,8523413684433464639535),(467,1540278906820018198),(471,7600770162296986271766),(480,517972787932028935),(491,136354476007576),(493,7674777888648294653999),(497,3925095868224296973498571551654234572789637143),(498,1558296054712647754),(505,63228026216498),(513,1008919576832491553),(514,100066162573335),(515,355810211233259542),(517,710640149700285549333606301718),(524,428),(529,74962292966498035644768313),(534,194621209395299),(536,129208120270962),(539,15705333875),(544,1042420474522404676952757035030),(546,292764765259038737),(551,11142914320168420458531),(568,1008889883709939743),(571,1117005969499996217),(572,1085481323140030609),(574,1035907085977788447),(578,1072086298937728802744458010642),(585,614090802635603750486280626208),(591,8634112117636982112294),(600,55009039670789640770813983),(606,1491030),(611,2039922),(614,1745010),(615,1482866),(618,16174874805),(622,206716307046488),(625,1693419987324829752),(629,432),(631,4685778899052523256234309738971190),(632,66526359593016),(640,517972787999858726),(642,26039058466),(646,27448344610),(647,3449143),(648,15100747921),(650,3547439),(651,413),(656,1657386790581444625),(660,47834259308566),(661,3514655),(662,17594266599438),(669,27112800290),(670,463925740354986002),(673,986354845357891606),(674,8080218893171848306719),(679,463901001343385614),(681,72540862307588775084417062),(685,96718529974000387191210001),(686,3383607),(691,3547447),(693,131951999451169),(695,15100985398),(696,614090803521155609590000640032),(699,1008926173902356513),(700,19647110820264355939139598),(704,3318087),(706,54977863237638),(716,26599578134329822517215302),(718,3514703),(723,3449175),(725,3514711),(728,3514715),(740,14906635606648477761618),(745,198464130662406),(748,503677388429974213412066381604505143140386),(752,3481963),(758,16712081633),(774,3416427),(775,544983388365463574),(778,420),(779,424),(780,1085481322938507406),(805,1751930493898842135),(809,14942074387581001416719),(822,1053962173532463302),(827,93693817303194937204064271),(838,3204900521145245383452451831808030),(842,614090801749844775826272550943),(856,819735405792378934),(871,98968060395688),(877,203417369329699),(879,62871780053915484859654166),(881,1121523315976560841),(882,8855256894083166822423),(889,1002817873374779577945752330262),(896,19109721485375612037220243545558081558),(905,14698586226),(919,1085454381278830623),(932,247614305093061503704348508178),(934,2028466291749552971558727704526862),(936,1072086298937728802744458010638),(938,1080987066475348001),(954,247723820377620494),(983,9150296712870456139806),(984,1116992772810154000),(988,1072086300081431446061037387807),(997,1058459725644046478),(998,2941215),(1001,132506251927705),(1002,1058473471284658290),(1010,36573843430029008950460454),(1011,30225543778783187941187601),(1014,3481959),(1015,517972787932479526),(1019,66528037625944),(1022,977397681265098894),(1023,819742001720664094),(1026,14698537099),(1027,3547423),(1028,11806425149669892284448),(1031,114363101986887),(1036,12617969311018801094687),(1041,11437526296992653131814),(1046,1040445326866129038),(1050,8356649896469834682729152039370784),(1057,1040450824827379878),(1059,14698537165),(1060,202317723639856),(1062,3481903),(1063,123155906789409),(1065,26391433527334),(1066,1914056233065988110),(1070,8855364983771751915550),(1072,1697887849535553558),(1073,240186664156269352916145717279),(1074,10551830369978246414353),(1075,1116992773347090489),(1081,463901001410535438),(1083,123155906756641),(1084,8855148803294063091727),(1086,1117015865104736310),(1090,126458401448070),(1099,120402429534230),(1100,1117015863494377505),(1101,12618554794363924774934),(1106,8633787858466026315806),(1108,711630866820227102),(1109,14508844000472858901004302),(1111,132505715417264),(1112,3481969),(1113,1896081970556313655),(1118,3449203),(1122,30790016974870),(1123,15101141152),(1124,11437499269896189689875),(1127,1117021357562339383),(1130,132506252411087),(1131,1116976274834137143),(1135,13208332681418425950255),(1137,36574175444388092030746649),(1139,96718234826095207838384153),(1141,96723216208173269390852128),(1142,927828394320977935),(1144,450406147326279714),(1151,15772377295),(1152,544988887064903712),(1153,1053968764360220736),(1155,1855545175393804336),(1156,123155906723873),(1163,8596943934656338837640),(1164,614090803299299220424373952544),(1166,8486511180284925698087),(1167,9150593953745940783137),(1172,15772377293),(1173,124259109585010),(1176,6715263390866586460175),(1182,14698045554),(1190,927828388952268815),(1200,136903896195272),(1203,1794131),(1204,15772319944),(1208,13208413754460270772294),(1210,1121523315976634537),(1216,819754099772031030),(1217,12618090908207934595091),(1218,450390201588768791),(1226,436899197472727065),(1227,8634058125577939419334),(1228,16711778504),(1230,513468638348206114),(1236,136354006106264),(1242,16617195862012337906097615151594356742),(1244,203424885792850),(1248,14698512584),(1252,1058473471284396146),(1258,199026302345258),(1263,16174973128),(1264,6643924998),(1265,10551929453568162258958),(1268,123708950945937),(1283,15772377227),(1284,1121528813870252205),(1288,136354475475033),(1289,299615645461887276137289482254),(1298,517963990832963606),(1300,450409992798068742),(1304,436892599731879950),(1307,1945617168411000880),(1311,13577348635934461534255),(1321,810742502202261534),(1333,98967590600768),(1334,9150296712871999447073),(1340,1085491219483164848),(1341,63229100089386),(1342,8634112154473641828406),(1345,936862535235256395),(1350,123705595469969),(1356,229255355842602),(1361,1058472916629209118),(1363,8855364996965891448886),(1364,7600878300365559554063),(1372,202324166189104),(1374,98967590600871),(1375,1035951070201561121),(1376,4464621008333423632416),(1379,1085481323139833991),(1383,108203325485551235583762470),(1384,1053941280395296874),(1385,8486430115490425069607),(1390,1013397887693037601),(1394,1008905284121591904),(1395,15101288481),(1397,100065758928919),(1398,1035926881885814886),(1401,9150620988537844391975),(1405,11437373169657520111647),(1409,8265069173412978876431),(1410,23878056036510077672480790),(1422,1116992773615525945),(1424,1040445877024596103),(1426,1040455772562309263),(1437,12214255649),(1442,123708950945945),(1443,15100780697),(1444,129204830994486),(1452,108816532174566936611143718),(1453,15033679905),(1454,767614100285683728870908674079),(1455,279804674422274725315143262222),(1458,1085494517682217105),(1459,111829881542927794162778146),(1470,1116992773749678110),(1476,1117024661197946937),(1479,1121528812259319953),(1482,30830486416546750760370182),(1484,126457662201920),(1486,9150404794861318774800),(1487,74962256073004386170961950),(1499,12027736552154121953286),(1512,113643491624268673533354039),(1514,8855364983772758269967),(1523,108203104088588605979025455),(1524,8671010155020405497970),(1534,166029410197518),(1537,8855473096552094556231),(1547,544997684231807063),(1562,1035914782559707169),(1563,5829828728713110102049),(1569,1080977166776803392),(1579,1085462078800461854),(1584,12322906976431257542670),(1593,9150296712869919252510)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2567062 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x14b402689e10905 0x7dc3ce81c3037e 0x1784579816f02da 0x1430a88bd0c2e) (w 0x208c0ff865280f3 0x1b443d487950a76 0x1854287854f14f6 0x140421d811a8113)) (q (w 0x14b4020804d0196 0x22e0a68615117a 0x7dc3cd80530bb1 0x53404581c10342) (w 0x185c3f684a50112 0x732029c615117a 0x14ec065811b0ca6 0x8e4411822903fe))) (q (q (w 0x14c36687930f46 0x143c30b884d00f2 0x96a03cc0050c2a 0x46a044c1c5037e) (w 0x14b4026808f8036 0x113430a88bd0382 0x29f4275870b0112 0x25638686170fda)) (q (w 0x1d4438180470c31 0x113414980950962 0xe443138a7b0112 0x1c2c3868a7d0e1e) (w 0x1fb427580790d5e 0x89203cc0050c2e 0x1ffc0b78a7b0076 0x1a8434786a90d46)))) (q (q (q (w 0x1854287806b00f2 0x1e60028003008a 0x5bc53d8297061d 0x1adc39c873d1206) (w 0x1294349873b0dfe 0x1d8204ac6170fda 0x27631d8ad1171e 0x153c02b804b14f6)) (q (w 0x2f9c21d85d88143 0x70404e81a10852 0x53404580570096 0x1364252816f0142) (w 0x185445e86170fda 0x1d7c03784068117 0x2bb41c88639171e 0x127404586cd0f26))) (q (q (w 0xa742e9408b89d6 0x29ec0df87ef16b2 0x44420384b10126 0x1c3419c8a7d0e1e) (w 0x1364252808b0d5e 0x315a045c6170fda 0x123c04a808b093a 0xc002807909b2)) (q (w 0x22e4c2822880f3 0x185c4268bfd0081 0x55436780148083 0x1d7435e808a812b) (w 0x15c30a850f08ee 0x127c1a6880e8117 0x79204ec2390f62 0x286439827d0e72))))) (q (q (q (q (w 0x1cec61a81230135 0x1cbc03b80a08137 0x2745ac40a1894a 0x129446784770852) (w 0xc8c0038884813b 0xd345c7849d0222 0x175c39781ed013a 0x11c02b804b0ca6)) (q (w 0x8ac0a781ff0142 0x2cec067816f0452 0x143c30b87ed02b6 0x11404d80050c2a) (w 0x29ea003c0790006 0x1ffc11480c90236 0xa7c30a850f0d3e 0xaec012816f0fde))) (q (q (w 0x123c3518be70fde 0x1a840b786170fda 0x2cec00386890d3e 0x1294002807902b6) (w 0x17c03340038006 0x1ec560822b0132 0x14425e8073019e 0x185c426804102de)) (q (w 0x11fc00286150a1e 0x1cec56087a2800f 0x134c00280070f3e 0x77401140078006) (w 0x1a94349816f0047 0x1c344869f0d42 0x11fc0028617109a 0x962698714800f)))) (q (q (q (w 0x1c4437f8809045e 0x15cc00180070e1a 0x1e00285170bd2 0x2f9c3f782bb0541) (w 0x9dc1838849061e 0x202402f80f1038e 0x134c03585710d2a 0x213428b85e90ae6)) (q (w 0x1060b786170fda 0x202411c84d30f45 0x15cc020879f0e76 0x25c25f40418a2e) (w 0xf0408d81ff0456 0x1a4c0ee81c710e6 0x1a9435188a502de 0x2134020869f0d42))) (q (q (w 0x185445e850f0c2e 0xc9c541807e8083 0x25c401781c50526 0x11c30b87ed159e) (w 0x2d7c0ee8aa9004a 0x1c4453e870f0dfe 0x1abc385870d0d1e 0xc00280070082)) (q (w 0x960b78852800f 0x1a017c8550c2d 0x3144644041891e 0x19e325852c808b) (w 0x1e60e180450ca5 0x134c3d181f70e75 0x141403c806680f7 0x1e4c350807b0a76)))))) (q (q (q (q (q (w 0x185428780030d9a 0x7fc0474067800a 0x1fbc411822914f6 0x1a7c3518c5716fa) (w 0x5bc269806b00a6 0x1c001816700ce 0x1402086150a1e 0x14b4026853c80a7)) (q (w 0x22f430b884d0396 0x2243f740678c2a 0xc8c1698293090e 0x2aa4498834d0642) (w 0x17842758067008e 0x1a3c386870b0c2e 0x1132033c70f14fa 0x134097853d0036))) (q (q (w 0x22f430b87ed0a5a 0x70453d401b8c2a 0x1c3c033853b0036 0x1c2c386868f14fa) (w 0x1c02080530d5e 0x231c4844007800a 0x47c00184d50436 0x14440cc401b800e)) (q (w 0x1a8455f847d0e76 0xc10a80148083 0x56c0468072802b 0x143c003847f1676) (w 0x136002801b0c2a 0x1342b5800d1151 0x1400a81a3004a 0x1c020801b1676)))) (q (q (q (w 0x1aa4022812e801b 0x17c21d853b053e 0x21c5f387ef159e 0x134c0b78073011a) (w 0x21343f6850f0082 0x6c00686170c2a 0xc003815b1676 0x113c35b4003800a)) (q (w 0x21242c24007829a 0x3628b85e903ba 0x194c00687390a75 0x1c2b38051008a) (w 0xf200ac4eb0a2a 0x2ae436f40259532 0x92020c5170bd2 0x140e2805113c2))) (q (q (w 0x70c0e28040804b 0x560898005002a 0x1a0c38089e90f19 0x1b8c4b087810083) (w 0x5443c873f0d2a 0x15c21b843d097a 0x44c2758515000e 0x200ac0050006)) (q (w 0x1bcc04887590092 0x124c269853b0ca6 0x201c02b875d0e62 0x44c2758515000e) (w 0x2584514877e8003 0x1e5439e80f10dc6 0xc0038001002a 0x15cc0028051086e))))) (q (q (q (q (w 0x627585150a2e 0x25419182a709a9 0x11c3158b65069a 0x56002849d0096) (w 0x8a411c879b0a75 0x13ac2b38653004a 0x44c21b80050056 0x5c3c24025802a)) (q (w 0x8e446b8b9d0282 0x26407b88c5163a 0x12c0898015004a 0x5621b80050056) (w 0x5340a7814b16b9 0x159c28a8005002a 0x70c0fb401589d6 0x15c39887670116))) (q (q (w 0x23ac4678676804b 0xac01280150226 0x13ac2b985670002 0x10dc00180050a2e) (w 0x561c181ca8003 0x4022c06f0a59 0x144441a869c8003 0x2b0429086450c42)) (q (w 0x1434488e703ba 0x10f434985e90ae6 0x435285170006 0x1a6c10f83f28093) (w 0x77437189610396 0x1a643498b9f1012 0xc35280490d2e 0x145428b8573086e)))) (q (q (q (w 0x126002800109d6 0x115423784d514a5 0x72026c43702d6 0x2df434c840500fa) (w 0x156c31084370056 0x145c2b9849d18ae 0xc0008693000a 0x134114401d8092)) (q (w 0x2df42758567003a 0xac03081d906b2 0x315c2ad8621086e 0x1428b8573093a) (w 0x12400180010d26 0x894009819e803b 0x2df403081c30452 0x1a2421b80030056))) (q (q (w 0x427585670d3e 0x1a32024c01d000a 0x19142888b0310ba 0x15cc34988e703ba) (w 0x1447686a50a2e 0x4024801d0d2e 0x4c064800c809b 0xdb41808293074e)) (q (w 0x191411a869b016a 0x239c40486e312c2 0x13434c8693173e 0x7402380490d4a) (w 0x145c20c85730b56 0xc00280010d12 0x46c4ea4001886e 0x1444384805b0e0e))))))) (q (q (q (q (q (q (w 0x14b425e8aeb019a 0x1c2c35787e70c4e 0x14b43068093000a 0xac38a86ff007a) (w 0x1c3c34784370006 0x1bfa006c0050002 0x1438586af16be 0x1a3c00687110027)) (q (w 0x74c073400d8002 0x106c191887d0526 0x11c21b802b069a 0x10642d5868f1262) (w 0xc0068aa9097a 0x7600280010672 0x1444384805b06d1 0x1c2c357871510ce))) (q (q (w 0xae00282c903ba 0x1b8c4ba84d30549 0x1bfc00e87110056 0x11c5548931097a) (w 0x419c868f001a 0x60018005086e 0x87c5b3400d891e 0x185428a88bd0046)) (q (w 0x140ee81a109d6 0x1a7c344847f087a 0x1a9400180010d26 0xf6022801d801a) (w 0x96002801d004a 0x1bcc05a89290eb1 0x8d411b853b0caa 0x13ac16488070226)))) (q (q (q (w 0x1402b86bd0eba 0x9401e894d17aa 0xc0008005001a 0x78c39b400d803a) (w 0x1cd41b687010a52 0x11c02588ff0c56 0x10f400286b70a5a 0x2edc40c4025860e)) (q (w 0x160432983711306 0x17a400388490a76 0x13ac28b85ab0a2a 0xf602881dd0832) (w 0x33c183843d0081 0xf443c87810daa 0x123c012804511fe 0x10f400284bd019e))) (q (q (w 0xc1c00e80030002 0x4c5a4400d801a 0x1a3c00080051552 0x20b44cc4013801a) (w 0x2d7c02389310f96 0x4c18381650e22 0x1abc3478339000a 0x400686ff0e16)) (q (w 0x2d7c002401d8006 0x1bfc38586af0d1e 0x340008b49001a 0x24c40158b48804b) (w 0x4c25e8025008e 0x3434786ff003a 0xe72000c0050002 0xdb411683a91372))))) (q (q (q (q (w 0x1cdc1418732801b 0x4e39f8731129a 0x1e5a00ec25b0b89 0xc2012c43b0556) (w 0x7c000402b85de 0x1722018c0390003 0x22f4294829b025e 0x1cd430a836d01ee)) (q (w 0x33c39886b70062 0xe623f800102b6 0x2c0c1f9803b005d 0xc40ad82870aee) (w 0x15ac01c812b03ba 0x1421e80011676 0x213c00b8470805f 0x200bc001023e))) (q (q (w 0x5e00b803195ce 0x1d2201cc0710e6d 0x3dc3a685290656 0x110439a83ad06da) (w 0x253435b87430e7e 0x22f40d980cf0e62 0x2cec00b803b8c2a 0xbc002800102b6)) (q (w 0x47c0188008802f 0x145404240098002 0x145c2f4802509d6 0x5e0028017005f) (w 0xa1c39b840f18c1 0x253439e87351136 0x167459d80cf0e62 0x56c00b84190b56)))) (q (q (q (w 0x5e00480050002 0x5c0ad803b1675 0xbc00280010012 0x16ac0064017800a) (w 0x56c30a88bd0832 0xe45468010805f 0x16ac339802f0e86 0x1cbc1ad84190c2a)) (q (w 0x240ad80cf000a 0x460008b3b002e 0xf92006c00d0009 0x1d244da818d05fe) (w 0x1f4c343402f8536 0xbc1d6891f14da 0x3dc29481b3001a 0x16742d585b1117a))) (q (q (w 0x106430a836d144a 0x15c3ba800906b6 0x1400b801103da 0x40ad8b3b019e) (w 0x9a001c01f0006 0x145445e80070366 0x2400284eb0c2a 0x1740588160801b)) (q (w 0x2e3c50480df072a 0x2e52008c34d1642 0x8e457d80f702da 0x22f401c82b90db6) (w 0x18540348a250ace 0xdb444c830709d6 0x140ad8b3b019e 0x213c43b8011087a)))))) (q (q (q (q (q (w 0xd6c08f80030e5e 0x7c000800d0012 0x108400f800d0036 0x408f872f069a) (w 0x9a000c003001a 0x84000869f0d12 0x416581048003 0xa3c06e81208007)) (q (w 0x8dc38140098002 0xebc002400d8caa 0x5e20380048023 0x2a8c00280110926) (w 0x2fc00b40118002 0x194439886ff0d26 0x4263401b90ee 0x1c0c0068034805f))) (q (q (w 0x12f4202800d802e 0x6c43b80050002 0xe602184ea8063 0x1ebc278403b817e) (w 0x8dc00084c70d52 0x6c34e86450d1e 0x2bac00b401b8062 0x14000800d0e62)) (q (w 0x6c0048405097a 0x17b400586a8801b 0x2c0f586a08017 0x1a942f686a918e6) (w 0x1a5c00284bd0592 0x243478645046e 0x7c00d800d0d26 0x1b94061400b8042)))) (q (q (q (w 0x5dc1cf400d8592 0x125c4b482a701fa 0x1421884cf1256 0x2fa200bc001003e) (w 0x125c00786cf055a 0x10c400b84cf0056 0x5bc1c4400f8002 0x1bfc39f873b0e86)) (q (w 0xbc18b800d0ca2 0x7c00284bd001b 0x1cd200bc00b001e 0x1a4c3288737132a) (w 0x5e24780168037 0x194437f803b0e75 0x400f80050d26 0x1bfc10c87368057))) (q (q (w 0x1c52018c01f0d26 0x1934388870911c6 0xb24352403b800a 0x2844018803b006a) (w 0xc5c0028405097a 0x4005801f005e 0x24f401481588077 0x210c4cb83db0646)) (q (w 0x106c1ec828b054e 0xbc01d8163099a 0x5c0058001000a 0x7c25e8005001a) (w 0x7c2028030801b 0xa60178a110016 0x12018c8471381 0x1c2201dc001006a))))) (q (q (q (q (w 0xec3268707132a 0xc44354403d803e 0xc401ec03d0d1e 0x12f41eb81890052) (w 0x7c0178317001a 0x63c01640298016 0xa3415388af0ffa 0x84c20d849d1352)) (q (w 0x14017802902c6 0xa6006800b0002 0x7c20288970979 0x6a016c02f1422) (w 0xc5c25e802d007a 0x2da00dc01f005e 0xc8c0408149099e 0xf6453c893d0586))) (q (q (w 0x126c10988d5099a 0x2c000801b02c6 0x1c52006c00d005e 0x1aa2016c64d0c1e) (w 0xb401d86450c1e 0x3433682930056 0xbc18b801b02c6 0x5c25e84050052)) (q (w 0x2e000800b003e 0x84005800910ed 0x2e51883e28013 0x3600080390009) (w 0x1c5438880630e05 0xa4c00880cf0e12 0x3f455e81950faa 0x125c24a84cf1382)))) (q (q (q (w 0x42188aa3001e 0xb641484017897a 0x438980050922 0x5e00f802f002e) (w 0x2c0c3c681dd1155 0x6e34e8737123a 0x218c2bc805715a5 0x278c3e688de8053)) (q (w 0x1a945ea8c030f3e 0xae36a8797133a 0xb6002896700d9 0xae00280010055) (w 0x11dc11c8af31609 0x6c01681dd0052 0x6e25e8005019e 0xac00d804f0d39))) (q (q (w 0xf7423f8001097a 0x12f200dc02f002e 0x2aa40ee8aa71426 0x1c5438887030e1a) (w 0x1400d86ff0e12 0x123c47f802f002e 0x6e1c88626802f 0x23c200bc01f002d)) (q (w 0xec41d58025000e 0x8642f48907109a 0x33c0ee85170c2e 0xb6379853a8053) (w 0x142a6850f007d 0x42018c0cf0002 0x3c0008aa3019e 0x1c2c0134011897a)))))))) (q (q (q (q (q (q (w 0x4601780110d5e 0x1d0c39d816f06e9 0x439c86ff0e6e 0xbc008800508fe) (w 0x2bcc5828766804f 0x157456982288073 0x20242bc857300ae 0xe60ee80390472)) (q (w 0x2bcc45580310045 0x7743cd87a30dba 0x12f456080cf000a 0x9c017801108fe) (w 0x1ee451b4023800a 0x1abc0ee8703154e 0x1d42bc40318e16 0xb201dc1dd0ea2))) (q (q (w 0x11c25e887d0816 0x1c2c35780050076 0x1372016c7150e12 0x21f406384850c0e) (w 0x117c018802d097a 0x1c24383870d0e2a 0x77401186af0e16 0x440028017004e)) (q (w 0x117c16a4017805e 0x2df435086a91012 0xbc00b86930d1e 0x7c01b80050022) (w 0x33c0064011891e 0x10ec0a78032802f 0x8e0b788b31046 0x1cea001c00f0005)))) (q (q (q (w 0xaa00bc6ff002e 0x9e06780050072 0x1c4438183331425 0x9c38a870d0c4e) (w 0x123c16688ff11da 0x144425e8003002e 0x11fc00480e3000a 0x154a001c02f0022)) (q (w 0x1444247873f08be 0xbc3a180090e62 0xc082873b02de 0x1437f80110002) (w 0x5c0708008802f 0x123c01340178022 0xc082847f097a 0x5c01780110002))) (q (q (w 0x2bca013c0110ade 0x76c2bc88ab0472 0x12f4067861f0096 0x240028511168a) (w 0xc0178001020a 0x15bc01380170022 0xbc03040038022 0x144400bc62103b6)) (q (w 0xc34980110012 0x30da001c01f000a 0x281c0cd893d0302 0xbc094811f0012) (w 0x123c00084310006 0xa542bb4011801e 0x25343aa8a6b0022 0x125c26784031886))))) (q (q (q (q (w 0x4002800f091e 0x1ce435b800302b6 0x2e642cc40118e6e 0xd9416984031886) (w 0xfa41f5848f11fe 0x22640ad87370766 0x138a013c003005e 0x3dc019402b90c2)) (q (w 0x14342e5842d00ca 0x140b7845f0002 0x2afc0138577019e 0x11fc35b87390022) (w 0x1d54017889902b6 0x245a008c003091e 0x421889c9164a 0x3ac04f80f2804f))) (q (q (w 0x2b9401381810322 0xb6c0c98497099e 0x47c0048005001e 0xc247802f0252) (w 0x22c451f400f8002 0x2afc48e82290ac6 0x440958239001e 0x22640ad8b3b019e)) (q (w 0xc2478755005e 0xd3c0e5400f800a 0x34406482990a2a 0x2f4401587e50c0e) (w 0x7741d9816f08be 0x2a8c34e86a116fa 0x1d5400786890d26 0x140178899091e)))) (q (q (q (w 0x2cec09480770002 0x7c142800302b6 0x24001811f051e 0x2aa400c87028007) (w 0x1d0c2a284bc801f 0x124a00cc7370023 0xd42038b890052 0x400284bd019e)) (q (w 0x6600280191232 0x12f400980cf0511 0x1401787370e86 0x2d7c02a87848027) (w 0x145c2f480251582 0xdc30b884d000e 0xbc00c8013000a 0x2aa400e80b8800f))) (q (q (w 0x4e38881dd0e16 0x1f9c19384ef0f61 0x4c40282dd063e 0x1abc0028001097a) (w 0x1c5438486ff0e16 0x4e0038711005e 0x11c028880f06dd 0x21f430a8b5f0b4e)) (q (w 0x2a9c19b8335097a 0x4c38382dd064e 0x1bfc38487150e22 0xbc00386af0e16) (w 0x2c1d74007800a 0x1ce435b894d0e62 0x1cd410c85170b7a 0x12f406783b30022)))))) (q (q (q (q (w 0xbc00287370e86 0x11dc33b81f68017 0x143c203852d0ece 0x20c3d840118c2a) (w 0x400280350472 0x14b4008804b093a 0x1400584bd019e 0x108a008c007005e)) (q (w 0x1f9c19387b103e6 0x1c5425e890100fa 0x1abc38586ff0e12 0xbc00080050022) (w 0x343d14007800e 0x1e22008c0cf0a86 0x12f40678011001a 0x1c0a006c02f000e))) (q (q (w 0x1c340028aa902f2 0x4600684bd000e 0x13344ef8ac70d61 0x1fdc3138711127a) (w 0x21f400888050fce 0x1c2c37f87150e1a 0x14000800d0d5e 0x1e8a006c02f000e)) (q (w 0x33c01a80430472 0x400584eb097a 0x2e0178007000a 0x13344ef84791301) (w 0x3c388849d099e 0x1f9c31384bd182e 0x1c3c38a87070e1a 0x1abc38586ff0e12)))) (q (q (q (w 0xc00280010016 0xe006802f000e 0x143c00080230009 0x60008130800f) (w 0x5bc00382fb1045 0x143c31080010d42 0x16430a844503b2 0x1a3c5be86a9173e)) (q (w 0x1401780030d26 0x22000cb5b003e 0x1c2c00d4003968e 0x5443240078d5e) (w 0x213430f804b03b6 0x106429586730c2e 0x13ac3398007000a 0xc0048511000a))) (q (w 0x5c34940038002 0x2400285110006 0x47c56e40038002 0x7c00080090006) (w 0x42 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h6 h13 h20 h22 h26 h30 h55 h59 h61 h62 h95 h96 h97 h107 h110 h114 h126 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u13 (R u6 (R u1 Z199 1) 6) 13)
  have u70 := (R u6 Z247 6)
  have u77 := (R u13 Z618 13)
  have u14 := (R u30 (R u13 (R u6 Z679 6) 13) 30)
  have u18 := Z883
  have u82 := Z884
  have u94 := (R u30 Z1500 30)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u122 := (R (R u126 (R (R (R Z3226 u94 94) u110 110) u125 125) 126) u128 128)
  have u118 := (R (R u126 (R (R (R Z3227 u94 94) u110 110) u125 125) 126) u128 128)
  have u54 := (R u118 Z2753 118)
  have u58 := (R u122 Z2965 122)
  have good : Claims4 f s2567062 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z1254,(R u63 Z2398 63),Z3861⟩,⟨Z387,(R u34 (R u1 Z1663 1) 34),(R (R (R Z2721 u54 54) u55 55) u61 61),(R Z3956 u14 14)⟩,⟨(R (R (R Z719 u70 70) u77 77) u110 110),(R u98 Z1932 98),Z3321,Z4036⟩,⟨Z953,Z2117,Z3633,Z4129⟩⟩,⟨⟨(R u65 Z115 65),Z1349,(R (R (R Z2485 u110 110) u111 111) u128 128),Z3897⟩,⟨(R u65 Z440 65),Z1768,(R u126 (R u118 Z2799 118) 126),Z3975⟩,⟨Z782,(R (R Z2008 u111 111) u119 119),Z3432,Z4056⟩,⟨Z1021,Z2192,Z3704,Z4155⟩⟩,⟨⟨(R u65 Z232 65),Z1423,Z2598,Z3916⟩,⟨Z519,(R u98 Z1826 98),(R u122 Z2946 122),(R Z3995 u107 107)⟩,⟨Z814,Z2041,Z3500,(R Z4076 u96 96)⟩,⟨Z1132,Z2241,Z3762,Z1132⟩⟩,⟨⟨Z332,(R u95 Z1484 95),Z2653,Z3935⟩,⟨(R Z564 u107 107),Z1880,(R (R Z3094 u58 58) u59 59),Z4017⟩,⟨(R u82 Z903 82),Z2060,Z3575,Z4109⟩,⟨Z1202,(R u13 Z2283 13),Z3806,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1277,Z2435,Z3866⟩,⟨(R Z402 u70 70),(R u34 (R Z1729 u2 2) 34),(R u118 Z2732 118),Z3961⟩,⟨(R (R (R Z723 u70 70) u94 94) u110 110),Z1959,Z3325,Z4041⟩,⟨Z964,(R u34 Z2135 34),Z3642,Z4135⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1366 u31 31) u59 59),Z2499,Z3902⟩,⟨(R u65 Z452 65),Z1779,(R (R Z2880 u54 54) u55 55),Z3979⟩,⟨Z786,Z2013,Z3464,Z4061⟩,⟨(R (R Z1048 u5 5) u22 22),Z2223,Z3721,Z4160⟩⟩,⟨⟨Z305,Z1430,(R (R Z2616 u55 55) u59 59),Z3921⟩,⟨Z528,(R u98 Z1836 98),(R u122 Z2994 122),Z3999⟩,⟨(R Z824 u96 96),Z2045,Z3536,Z4083⟩,⟨(R (R Z1153 u31 31) u55 55),Z2265,Z3773,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z341,(R u127 (R u95 Z1592 95) 127),(R Z2673 u20 20),(R Z3940 u14 14)⟩,⟨Z612,Z1887,(R u63 Z3235 63),Z4022⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2067,Z3586,(R Z4114 u107 107)⟩,⟨Z1212,(R (R (R (R Z2325 u77 77) u110 110) u111 111) u125 125),Z3826,Z1212⟩⟩⟩,⟨⟨⟨Z88,Z1286,Z2456,Z3881⟩,⟨Z406,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u118 Z2782 118),Z3965⟩,⟨Z729,(R Z1983 u55 55),Z3335,Z4046⟩,⟨(R u82 Z998 82),(R u122 (R u98 Z2157 98) 122),Z3661,Z4139⟩⟩,⟨⟨(R u65 Z130 65),(R u95 Z1384 95),Z2525,(R Z3907 u107 107)⟩,⟨Z491,(R Z1795 u97 97),(R u118 Z2897 118),Z3984⟩,⟨Z796,Z2020,Z3473,(R Z4067 u96 96)⟩,⟨Z1070,Z2228,Z3739,Z1070⟩⟩,⟨⟨Z317,(R Z1442 u96 96),Z2630,(R Z3925 u96 96)⟩,⟨Z532,Z1850,(R u126 (R u122 Z3003 122) 126),Z4007⟩,⟨(R u18 (R u1 Z840 1) 18),Z2052,Z3542,Z4095⟩,⟨(R u95 Z1163 95),Z2269,Z3789,(R u95 Z1163 95)⟩⟩,⟨⟨Z346,(R u127 (R u95 Z1598 95) 127),Z2681,(R Z3945 u14 14)⟩,⟨Z616,Z1898,(R u63 Z3271 63),Z4026⟩,⟨Z936,Z2080,Z3613,(R Z4119 u107 107)⟩,⟨Z1224,Z2331,Z3831,Z1224⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u122 (R u82 Z1329 82) 122),Z2479,Z3885⟩,⟨(R u13 (R u1 Z423 1) 13),Z1763,(R u118 Z2789 118),(R Z3970 u107 107)⟩,⟨(R u95 Z758 95),Z1991,Z3349,Z4051⟩,⟨(R u82 Z1008 82),Z2174,Z3683,Z4147⟩⟩,⟨⟨Z184,Z1401,(R u34 (R u18 Z2551 18) 34),Z3912⟩,⟨(R Z511 u66 66),(R u34 Z1801 34),(R (R (R Z2933 u58 58) u59 59) u61 61),(R Z3988 u96 96)⟩,⟨Z805,Z2029,Z3493,(R Z4071 u96 96)⟩,⟨(R u118 (R u82 Z1109 82) 118),Z2233,Z3749,(R u118 (R u82 Z1109 82) 118)⟩⟩,⟨⟨(R Z322 u5 5),(R u30 Z1452 30),(R (R Z2645 u119 119) u123 123),Z3930⟩,⟨Z546,Z1860,Z3071,Z4011⟩,⟨(R u82 (R u65 Z866 65) 82),Z2056,Z3559,Z4104⟩,⟨Z1182,(R Z2273 u107 107),Z3800,Z1182⟩⟩,⟨⟨Z361,(R u30 Z1618 30),Z2692,(R Z3951 u14 14)⟩,⟨(R u13 Z634 13),Z1905,Z3317,Z4031⟩,⟨(R Z941 u20 20),Z2097,Z3618,Z4124⟩,⟨Z1235,(R u63 Z2390 63),Z3840,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1256 u26 26),(R u63 Z2399 63),Z3862⟩,⟨Z399,(R u34 (R u1 Z1666 1) 34),(R (R (R Z2722 u54 54) u55 55) u61 61),(R Z3957 u14 14)⟩,⟨(R (R (R Z720 u77 77) u94 94) u110 110),(R u118 (R u98 Z1937 98) 118),Z3322,Z4038⟩,⟨Z961,(R u34 Z2119 34),Z3635,Z4130⟩⟩,⟨⟨(R u65 Z117 65),Z1355,(R (R Z2486 u111 111) u128 128),Z3899⟩,⟨(R u65 Z441 65),Z1769,(R u118 (R Z2802 u114 114) 118),Z3976⟩,⟨Z783,(R (R Z2009 u111 111) u119 119),Z3446,Z4057⟩,⟨Z1023,(R Z2193 u59 59),Z3706,Z4156⟩⟩,⟨⟨(R u65 Z233 65),Z1424,Z2604,(R Z3918 u14 14)⟩,⟨Z522,(R u98 Z1827 98),(R u122 Z2948 122),(R Z3996 u107 107)⟩,⟨Z816,Z2042,Z3505,(R Z4077 u96 96)⟩,⟨Z1135,Z2242,Z3763,Z1135⟩⟩,⟨⟨Z333,(R (R (R Z1498 u77 77) u94 94) u125 125),Z2655,Z3936⟩,⟨Z565,Z1881,(R Z3096 u59 59),Z4018⟩,⟨(R u82 Z906 82),Z2063,Z3577,Z4110⟩,⟨(R (R Z1205 u20 20) u22 22),(R u13 Z2285 13),Z3808,(R (R Z1205 u20 20) u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1280,Z2446,Z3868⟩,⟨(R Z403 u70 70),(R u98 Z1735 98),(R u118 Z2736 118),Z3962⟩,⟨Z724,Z1965,Z3327,Z4042⟩,⟨Z966,(R u98 Z2145 98),Z3644,Z4136⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1367 u31 31) u59 59),Z2511,(R Z3903 u96 96)⟩,⟨(R Z455 u77 77),Z1782,(R (R Z2881 u54 54) u55 55),Z3981⟩,⟨Z787,Z2014,Z3465,Z4062⟩,⟨Z1058,Z2224,Z3722,Z4162⟩⟩,⟨⟨Z308,Z1436,(R (R Z2619 u55 55) u59 59),Z3922⟩,⟨Z529,(R u98 Z1837 98),(R u122 Z2995 122),Z4000⟩,⟨(R u18 (R u1 Z833 1) 18),Z2046,Z3538,Z4085⟩,⟨(R (R Z1154 u31 31) u55 55),Z2266,Z3774,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z343,(R u127 (R u95 Z1594 95) 127),Z2678,(R Z3941 u14 14)⟩,⟨Z613,Z1892,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4023 u107 107)⟩,⟨Z917,Z2070,Z3601,(R Z4115 u107 107)⟩,⟨Z1214,(R (R (R (R Z2326 u77 77) u110 110) u111 111) u125 125),Z3828,Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1322 82),Z2458,Z3882⟩,⟨(R u13 (R u1 Z417 1) 13),Z1746,(R u118 Z2783 118),(R Z3966 u96 96)⟩,⟨(R u13 Z735 13),(R Z1984 u55 55),Z3337,Z4047⟩,⟨(R u82 Z999 82),(R u98 Z2158 98),Z3668,Z4141⟩⟩,⟨⟨Z139,(R Z1391 u123 123),(R (R Z2537 u97 97) u114 114),Z3908⟩,⟨Z497,(R (R Z1796 u97 97) u107 107),(R u118 Z2898 118),Z3985⟩,⟨Z797,Z2021,Z3488,(R (R Z4068 u96 96) u107 107)⟩,⟨Z1072,Z2229,Z3743,Z1072⟩⟩,⟨⟨Z318,(R Z1443 u96 96),(R (R Z2641 u119 119) u123 123),Z3926⟩,⟨Z539,Z1852,(R u126 (R u122 Z3004 122) 126),Z4008⟩,⟨(R u82 (R u65 Z859 65) 82),Z2053,Z3543,Z4097⟩,⟨(R u95 Z1166 95),(R Z2270 u107 107),Z3793,(R u95 Z1166 95)⟩⟩,⟨⟨Z347,(R u127 (R u95 Z1599 95) 127),Z2682,(R (R Z3946 u14 14) u96 96)⟩,⟨Z617,(R Z1900 u97 97),(R u63 Z3272 63),Z4028⟩,⟨Z937,Z2086,Z3614,(R Z4120 u107 107)⟩,⟨Z1227,(R (R Z2354 u14 14) u62 62),Z3832,Z1227⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u122 (R u82 Z1334 82) 122),(R (R (R Z2482 u110 110) u111 111) u128 128),Z3886⟩,⟨(R u13 (R u1 Z424 1) 13),Z1764,(R u126 (R u118 Z2793 118) 126),Z3971⟩,⟨(R u95 Z767 95),Z1997,Z3382,Z4053⟩,⟨(R u82 Z1009 82),Z2175,Z3684,Z4149⟩⟩,⟨⟨Z185,Z1404,(R u34 (R u18 Z2557 18) 34),Z3913⟩,⟨Z512,(R u34 Z1802 34),(R (R (R Z2934 u58 58) u59 59) u61 61),Z3991⟩,⟨Z807,Z2031,Z3495,(R Z4073 u96 96)⟩,⟨(R u118 (R u82 Z1115 82) 118),Z2235,Z3756,(R u118 (R u82 Z1115 82) 118)⟩⟩,⟨⟨(R Z323 u5 5),(R u30 (R u13 Z1453 13) 30),(R (R Z2646 u119 119) u123 123),Z3931⟩,⟨Z550,Z1866,Z3091,Z4012⟩,⟨(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26),Z2057,Z3560,Z4105⟩,⟨Z1190,(R Z2274 u107 107),Z3801,Z1190⟩⟩,⟨⟨Z363,(R u30 Z1620 30),Z2693,(R Z3952 u14 14)⟩,⟨(R u13 Z637 13),(R u34 Z1906 34),Z3318,Z4032⟩,⟨Z950,Z2109,Z3619,Z4125⟩,⟨Z1247,(R u63 Z2392 63),Z3854,Z1247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1260 u26 26),(R u63 Z2401 63),Z3863⟩,⟨(R Z400 u70 70),(R u34 (R u1 Z1668 1) 34),(R (R (R Z2724 u54 54) u55 55) u61 61),(R Z3958 u14 14)⟩,⟨(R (R (R (R Z721 u70 70) u77 77) u94 94) u110 110),(R u118 (R u98 Z1943 98) 118),Z3323,(R Z4039 u107 107)⟩,⟨Z962,(R u34 Z2122 34),Z3639,Z4131⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1363 u31 31) u59 59),(R (R Z2487 u110 110) u128 128),Z3900⟩,⟨(R u65 Z446 65),Z1770,Z2859,Z3977⟩,⟨Z784,(R (R Z2010 u111 111) u119 119),Z3460,Z4059⟩,⟨Z1038,(R Z2195 u59 59),Z3716,Z4158⟩⟩,⟨⟨(R u65 Z239 65),Z1428,Z2610,Z3919⟩,⟨Z524,(R u98 Z1828 98),(R (R Z2964 u123 123) u125 125),Z3997⟩,⟨Z818,Z2043,Z3517,Z4079⟩,⟨Z1141,Z2261,Z3764,Z1141⟩⟩,⟨⟨Z335,(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62),(R Z2670 u20 20),Z3937⟩,⟨Z588,Z1882,(R u122 Z3111 122),(R Z4019 u96 96)⟩,⟨(R u82 Z907 82),Z2064,Z3578,Z4111⟩,⟨(R (R Z1208 u20 20) u22 22),(R Z2297 u61 61),Z3809,(R (R Z1208 u20 20) u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1282,Z2448,Z3875⟩,⟨Z404,(R u98 Z1736 98),(R (R Z2752 u119 119) u125 125),Z3963⟩,⟨(R u13 Z725 13),(R Z1979 u55 55),Z3328,Z4044⟩,⟨Z967,(R u122 (R u98 Z2151 98) 122),Z3649,Z4137⟩⟩,⟨⟨(R u65 Z128 65),(R u95 Z1372 95),Z2512,Z3904⟩,⟨Z486,Z1791,(R (R Z2883 u54 54) u55 55),Z3982⟩,⟨Z794,Z2016,Z3467,Z4063⟩,⟨Z1065,Z2226,Z3724,Z4163⟩⟩,⟨⟨Z309,Z1440,(R (R Z2620 u55 55) u59 59),Z3923⟩,⟨Z530,(R u98 Z1839 98),(R u126 (R u122 Z2997 122) 126),Z4005⟩,⟨(R u18 (R u1 Z836 1) 18),Z2047,Z3539,Z4091⟩,⟨(R (R Z1155 u31 31) u55 55),Z2267,Z3784,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z344,(R u127 (R u95 Z1595 95) 127),Z2679,(R Z3943 u14 14)⟩,⟨Z614,Z1893,(R u63 Z3269 63),Z4024⟩,⟨Z934,Z2076,Z3602,(R Z4116 u107 107)⟩,⟨Z1215,(R (R (R Z2328 u77 77) u111 111) u125 125),Z3829,Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u122 (R u82 Z1323 82) 122),Z2459,Z3883⟩,⟨(R u1 Z420 1),Z1751,(R u126 (R u118 Z2787 118) 126),Z3967⟩,⟨(R Z749 u31 31),Z1985,Z3339,Z4048⟩,⟨(R u82 Z1000 82),(R u122 (R u98 Z2163 98) 122),Z3670,Z4143⟩⟩,⟨⟨Z172,Z1394,(R (R Z2538 u97 97) u114 114),Z3909⟩,⟨Z498,Z1799,(R (R Z2910 u119 119) u128 128),Z3986⟩,⟨(R Z798 u14 14),Z2025,Z3489,(R Z4069 u96 96)⟩,⟨Z1074,Z2230,Z3745,Z1074⟩⟩,⟨⟨Z319,(R Z1445 u96 96),(R (R Z2642 u119 119) u123 123),Z3928⟩,⟨Z541,Z1854,(R u126 (R u122 Z3010 122) 126),Z4009⟩,⟨(R u82 (R u65 Z862 65) 82),Z2054,Z3546,Z4099⟩,⟨(R u95 Z1172 95),(R Z2271 u107 107),Z3794,(R u95 Z1172 95)⟩⟩,⟨⟨Z352,(R (R u95 Z1600 95) u96 96),Z2690,(R Z3949 u14 14)⟩,⟨(R u13 Z630 13),(R Z1901 u97 97),(R u63 Z3273 63),Z4029⟩,⟨(R Z938 u20 20),Z2089,Z3616,(R Z4121 u107 107)⟩,⟨(R Z1229 u96 96),(R u63 Z2385 63),Z3835,(R Z1229 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1341,(R (R Z2483 u110 110) u111 111),Z3895⟩,⟨(R u1 Z426 1),Z1765,(R u126 (R u118 Z2794 118) 126),Z3972⟩,⟨(R (R Z772 u77 77) u111 111),(R (R Z2005 u111 111) u119 119),Z3384,(R Z4054 u107 107)⟩,⟨(R u82 Z1011 82),Z2179,Z3686,Z4153⟩⟩,⟨⟨(R Z188 u66 66),Z1413,Z2594,Z3914⟩,⟨Z517,(R u34 Z1811 34),(R (R (R Z2935 u58 58) u59 59) u61 61),Z3993⟩,⟨Z810,Z2039,Z3496,(R Z4074 u96 96)⟩,⟨Z1129,Z2236,Z3758,Z1129⟩⟩,⟨⟨Z330,(R u30 (R u13 Z1455 13) 30),Z2647,Z3932⟩,⟨Z555,(R Z1875 u5 5),(R (R Z3092 u58 58) u59 59),Z4013⟩,⟨(R u82 Z901 82),Z2058,Z3572,Z4106⟩,⟨Z1191,Z2276,Z3803,Z1191⟩⟩,⟨⟨Z372,Z1623,(R Z2699 u114 114),(R Z3953 u14 14)⟩,⟨(R (R u13 (R Z643 u5 5) 13) u14 14),(R u34 Z1910 34),Z3319,Z4034⟩,⟨Z951,(R (R Z2112 u97 97) u107 107),Z3620,Z4127⟩,⟨Z1248,(R u63 Z2394 63),Z3858,Z1248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1274,(R u63 Z2402 63),Z3864⟩,⟨(R Z401 u70 70),(R u34 (R u1 Z1669 1) 34),(R (R Z2726 u55 55) u61 61),(R Z3959 u14 14)⟩,⟨(R (R (R (R Z722 u70 70) u77 77) u94 94) u110 110),Z1958,Z3324,Z4040⟩,⟨Z963,(R u34 Z2128 34),Z3641,Z4133⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1364 u31 31) u59 59),Z2488,Z3901⟩,⟨(R u65 Z447 65),Z1778,Z2878,Z3978⟩,⟨Z785,Z2011,Z3463,Z4060⟩,⟨(R (R Z1044 u5 5) u22 22),(R Z2196 u59 59),Z3719,Z4159⟩⟩,⟨⟨Z300,Z1429,(R (R Z2615 u55 55) u59 59),Z3920⟩,⟨Z525,(R u98 Z1829 98),(R u126 (R u122 Z2992 122) 126),Z3998⟩,⟨Z821,Z2044,Z3524,(R Z4081 u107 107)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2262,Z3765,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z336,(R (R u30 (R (R (R Z1526 u14 14) u22 22) u26 26) 30) u62 62),(R Z2671 u20 20),Z3938⟩,⟨Z608,Z1886,(R (R Z3122 u123 123) u128 128),Z4020⟩,⟨(R u82 Z910 82),Z2065,Z3579,Z4112⟩,⟨Z1211,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3823,Z1211⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1285,Z2453,Z3880⟩,⟨(R Z405 u70 70),(R u98 Z1739 98),(R u126 (R u118 Z2781 118) 126),Z3964⟩,⟨(R u13 Z726 13),(R Z1982 u55 55),Z3333,Z4045⟩,⟨(R u82 Z997 82),(R u98 Z2152 98),Z3651,Z4138⟩⟩,⟨⟨(R u65 Z129 65),(R u95 Z1378 95),Z2513,Z3906⟩,⟨Z489,(R (R Z1794 u97 97) u107 107),(R Z2884 u55 55),Z3983⟩,⟨Z795,Z2019,Z3469,(R Z4065 u96 96)⟩,⟨Z1069,Z2227,Z3735,Z4165⟩⟩,⟨⟨Z310,(R Z1441 u96 96),Z2624,Z3924⟩,⟨Z531,(R u98 Z1841 98),(R u126 (R u122 Z2998 122) 126),Z4006⟩,⟨(R u18 (R u1 Z838 1) 18),Z2051,Z3540,Z4093⟩,⟨(R u95 Z1160 95),Z2268,Z3787,(R u95 Z1160 95)⟩⟩,⟨⟨Z345,(R u127 (R u95 Z1597 95) 127),Z2680,(R Z3944 u14 14)⟩,⟨Z615,Z1894,(R u63 Z3270 63),Z4025⟩,⟨Z935,Z2077,Z3603,(R Z4118 u107 107)⟩,⟨Z1218,Z2330,Z3830,Z1218⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1328 82),Z2460,Z3884⟩,⟨(R u1 Z421 1),Z1754,(R u126 (R u118 Z2788 118) 126),Z3969⟩,⟨(R u95 Z756 95),Z1988,Z3341,(R Z4050 u96 96)⟩,⟨(R u82 Z1007 82),Z2172,Z3680,Z4145⟩⟩,⟨⟨Z175,Z1400,(R (R Z2539 u97 97) u114 114),Z3910⟩,⟨(R Z509 u66 66),(R u34 Z1800 34),Z2912,(R Z3987 u96 96)⟩,⟨Z804,Z2028,Z3491,(R Z4070 u96 96)⟩,⟨(R u82 Z1103 82),Z2232,Z3747,(R u82 Z1103 82)⟩⟩,⟨⟨Z320,Z1447,(R Z2643 u119 119),(R Z3929 u107 107)⟩,⟨Z543,Z1855,(R u122 (R Z3015 u114 114) 122),Z4010⟩,⟨(R u82 (R u65 Z864 65) 82),Z2055,Z3547,(R Z4103 u107 107)⟩,⟨(R Z1178 u119 119),(R Z2272 u107 107),Z3799,(R Z1178 u119 119)⟩⟩,⟨⟨Z353,(R u30 Z1617 30),Z2691,(R (R Z3950 u14 14) u107 107)⟩,⟨(R u13 Z631 13),(R Z1903 u97 97),(R u63 Z3274 63),Z4030⟩,⟨(R Z940 u20 20),Z2096,Z3617,(R Z4122 u107 107)⟩,⟨(R Z1230 u96 96),(R u63 Z2388 63),Z3837,(R Z1230 u96 96)⟩⟩⟩,⟨⟨⟨Z113,Z1343,(R (R (R Z2484 u110 110) u111 111) u128 128),(R Z3896 u14 14)⟩,⟨(R u65 Z434 65),Z1766,(R u118 Z2795 118),Z3973⟩,⟨Z777,(R Z2006 u111 111),Z3385,Z4055⟩,⟨(R u82 Z1012 82),(R Z2191 u59 59),Z3688,Z4154⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1420 u20 20) u26 26),Z2597,Z3915⟩,⟨Z518,(R u34 Z1813 34),(R (R Z2938 u59 59) u61 61),Z3994⟩,⟨Z812,Z2040,Z3498,(R Z4075 u96 96)⟩,⟨Z1130,Z2240,Z3760,Z1130⟩⟩,⟨⟨Z331,(R u13 Z1464 13),Z2652,Z3934⟩,⟨(R Z562 u107 107),(R Z1877 u5 5),(R (R Z3093 u58 58) u59 59),Z4014⟩,⟨(R u82 Z902 82),Z2059,Z3574,Z4108⟩,⟨Z1192,Z2281,Z3805,Z1192⟩⟩,⟨⟨Z384,(R Z1631 u31 31),Z2700,(R Z3955 u14 14)⟩,⟨(R (R (R Z718 u70 70) u77 77) u94 94),(R u34 Z1916 34),Z3320,(R Z4035 u96 96)⟩,⟨Z952,(R (R Z2114 u97 97) u107 107),Z3632,Z4128⟩,⟨Z1251,(R u63 Z2396 63),Z3860,Z1251⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

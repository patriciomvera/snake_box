import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2567298 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 83572547584016) (lf 141838208024582) (lf 141838208024582)) (lf 7046832169) (lf 7315529805) (lf 13577312604388730732592)) (node (node (lf 5301854215) (lf 126456320278586) (lf 5301854215) (lf 5301854215)) (lf 11812593830) (lf 16242082003) (lf 16712016057)) (node (lf 1253401) (lf 11437260579116744491030) (lf 8389369941) (lf 3309861)) (node (lf 34636831121431) (lf 4228341815) (lf 15503777959) (lf 3375457))) (node (node (node (lf 891803995751907463) (lf 102264782405656) (lf 891803995751907463) (lf 891803995751907463)) (lf 32438747488267) (lf 114363102478534) (lf 63228563054643)) (node (node (lf 936845490254913676) (lf 128656685744206) (lf 936845490254913676) (lf 936845490254913676)) (lf 1080961229026295952) (lf 14832803989) (lf 139104127525053)) (node (lf 7969822190145161576584) (lf 11511025036863824265240) (lf 1135030266232471756) (lf 3309875)) (node (lf 18144022437905) (lf 6912811079) (lf 132506789159081) (lf 3178857))) (node (node (node (lf 614411) (lf 126454307012636) (lf 614411) (lf 614411)) (lf 837765199746654346) (lf 62128917192777) (lf 13724936103172250435636)) (node (node (lf 14161240211) (lf 131957099724906) (lf 14161240211) (lf 14161240211)) (lf 133603213615283) (lf 6510288921) (lf 3187075)) (node (lf 87421711769739) (lf 32439015923739) (lf 123709890961617) (lf 3547567)) (node (lf 123705863938201) (lf 7047028807) (lf 129758144315562) (lf 3441009))) (node (node (node (lf 112710479126669) (lf 138549069316126) (lf 112710479126669) (lf 112710479126669)) (lf 12685025453) (lf 132506252353737) (lf 1990839)) (node (lf 2080563219) (lf 16443154611) (lf 136903761928345) (lf 3391773)) (node (lf 85837127663781805736280076) (lf 33539064504349) (lf 15705358563) (lf 3375445)) (node (lf 56628540137479) (lf 5302231115) (lf 139104127639725) (lf 3408249)))) (node (node (node (node (lf 9799024774) (lf 100065222246416) (lf 9799024774) (lf 9799024774)) (lf 11342766217) (lf 15906480331) (lf 132507057856689)) (node (node (lf 9961593105863934033926) (lf 136351925076026) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 62125695688745) (lf 5973385299) (lf 1121530463204868280)) (node (lf 48932092911641) (lf 12416639127) (lf 8389369885) (lf 3244331)) (node (lf 10551816850933027127318) (lf 4228309023) (lf 62129454243881) (lf 3514795))) (node (node (node (lf 110510650499207) (lf 126454038577176) (lf 110510650499207) (lf 110510650499207)) (lf 10994520702001000833034) (lf 13893189830) (lf 1666395090623021106)) (node (node (lf 3422740499) (lf 138552290541646) (lf 3422740499) (lf 3422740499)) (lf 63225610018867) (lf 5973270551) (lf 139104060407996)) (node (lf 2080612379) (lf 101717107875993) (lf 1135028616360984732) (lf 3473719)) (node (lf 53328528777241) (lf 6912794631) (lf 1117024664621220008) (lf 3359083))) (node (node (node (lf 10403029131) (lf 136349911810076) (lf 10403029131) (lf 10403029131)) (lf 1417261) (lf 123709085573325) (lf 139104933028053)) (node (node (lf 99516339658901) (lf 136355548954736) (lf 99516339658901) (lf 99516339658901)) (lf 837769598330101906) (lf 66526963769429) (lf 3293443)) (node (lf 102815008776339) (lf 11584834533905444192282) (lf 123709823844560) (lf 3260741)) (node (lf 1008894837821505688) (lf 14027399367) (lf 62129722712141) (lf 3359091))) (node (node (node (lf 918828892453707914) (lf 138550143057966) (lf 918828892453707914) (lf 918828892453707914)) (lf 15906349229) (lf 8265082710607389065360) (lf 66528306077785)) (node (lf 3691241495) (lf 12685058197) (lf 6241804315) (lf 3440927)) (node (lf 103914654638229) (lf 68723570860061) (lf 57731273482311) (lf 3473751)) (node (lf 127005338443943) (lf 7181262859) (lf 139104127393965) (lf 3219847)))) (node (node (node (node (lf 581639) (lf 123154966773776) (lf 581639) (lf 581639)) (lf 15637815465) (lf 15906480269) (lf 132506990739632)) (node (node (lf 5436088337) (lf 1884262) (lf 5436088337) (lf 5436088337)) (lf 97318524493969) (lf 7852499029) (lf 68727329235005)) (node (lf 119307817394327) (lf 12282290327) (lf 105181121531399715324264476) (lf 3359023)) (node (lf 87971601793174) (lf 178126521466952) (lf 66528037642281) (lf 3309923))) (node (node (node (lf 110512261243017) (lf 138548666662936) (lf 110512261243017) (lf 110512261243017)) (lf 96218878664843) (lf 44535523155985) (lf 2007157)) (node (node (lf 5570453523) (lf 133055940280416) (lf 5570453523) (lf 5570453523)) (lf 63225878470707) (lf 188022394503190) (lf 25636634686)) (node (lf 3959660571) (lf 136901614182553) (lf 53332555735073) (lf 3309881)) (node (lf 10625756950164884619280) (lf 127007083520135) (lf 1630362445917470794) (lf 3506539))) (node (node (node (lf 13624369291) (lf 1294366) (lf 13624369291) (lf 13624369291)) (lf 7315234859) (lf 132505178595529) (lf 1135043461982863540)) (node (node (lf 1237015) (lf 138555109113976) (lf 1237015) (lf 1237015)) (lf 3825639475) (lf 66526426767385) (lf 3482023)) (node (lf 837756402579759242) (lf 102816351084699) (lf 123709555343520) (lf 3342663)) (node (lf 1417385) (lf 14564335817) (lf 68727060930605) (lf 3506547))) (node (node (node (lf 5301739527) (lf 126456051843126) (lf 5301739527) (lf 5301739527)) (lf 3288719399) (lf 696403) (lf 13872528070710125199448)) (node (lf 87421443301511) (lf 34638441930803) (lf 190221686292506) (lf 3178785)) (node (lf 8117414157133615939732) (lf 139100906021045) (lf 1612345848116068390) (lf 3359067)) (node (lf 127005338427527) (lf 113263389532298) (lf 1974385) (lf 3441021)))) (node (node (node (node (lf 13355786375) (lf 138548129792016) (lf 13355786375) (lf 13355786375)) (lf 1400875) (lf 5436465223) (lf 1990771)) (node (node (lf 114910844690577) (lf 2031736) (lf 114910844690577) (lf 114910844690577)) (lf 132503030800529) (lf 14832836821) (lf 14020102025498287898684)) (node (lf 6789122479188201341064) (lf 66524279136297) (lf 123709890863261) (lf 3506479)) (node (lf 1318945) (lf 14228750536) (lf 132506789404873) (lf 3424615))) (node (node (node (lf 1138699) (lf 102265050841116) (lf 1138699) (lf 1138699)) (lf 102816082649227) (lf 53331750412305) (lf 68727329415253)) (node (node (lf 10403111059) (lf 131956831289446) (lf 10403111059) (lf 10403111059)) (lf 11289920815357093109778) (lf 8120901717) (lf 8658034801)) (node (lf 3959644179) (lf 1531963) (lf 12986944727638820388896) (lf 3506491)) (node (lf 88521357598865) (lf 126457260597382) (lf 130307900137643) (lf 3309933))) (node (node (node (lf 86321394720907) (lf 128653464518686) (lf 86321394720907) (lf 86321394720907)) (lf 90673421238059478307651596) (lf 132505178595473) (lf 2040051)) (node (lf 2080579607) (lf 7852204085) (lf 136903762026649) (lf 3211535)) (node (lf 33537319477275) (lf 103366643761306) (lf 194620672491619) (lf 3440975)) (node (lf 1368103) (lf 14564270217) (lf 139104396091627) (lf 3309941))) (node (node (node (lf 3154370571) (lf 138550679928886) (lf 3154370571) (lf 3154370571)) (lf 11142112670088899674150) (lf 942163) (lf 16712114409)) (node (lf 100615985488007) (lf 34638307581975) (lf 6510321749) (lf 3178789)) (node (lf 1302559) (lf 139100905971869) (lf 15638257831) (lf 3490139)) (node (lf 1384489) (lf 5436448843) (lf 70926084186193) (lf 3441023))))) (node (node (node (node (node (lf 1138823) (lf 85771570872336) (lf 1138823) (lf 1138823)) (lf 7046897705) (lf 7315628109) (lf 13577380161132188794928)) (node (node (lf 5301985287) (lf 128655343566906) (lf 5301985287) (lf 5301985287)) (lf 11745444006) (lf 14228807826) (lf 16711884985)) (node (lf 48929945346069) (lf 101717107957927) (lf 6241820701) (lf 3326245)) (node (lf 2080595991) (lf 4228341807) (lf 1044962122311188646) (lf 3408225))) (node (node (node (lf 13745036271623) (lf 1245208) (lf 13745036271623) (lf 13745036271623)) (lf 58827831894059) (lf 114363102478534) (lf 1666395641519816786)) (node (node (lf 936845490254913672) (lf 131955220676686) (lf 936845490254913672) (lf 936845490254913672)) (lf 1080961228892078224) (lf 9003002018649834406036) (lf 139104597410012)) (node (lf 7969822190145161560200) (lf 11511308765289616048152) (lf 1008927826794610844) (lf 3326259)) (node (lf 53328528793625) (lf 6912860231) (lf 136904835670185) (lf 3260777))) (node (node (node (lf 2885902347) (lf 128653330300956) (lf 2885902347) (lf 2885902347)) (lf 1053937981860438154) (lf 53331750363153) (lf 139104933028083)) (node (node (lf 7748434236364146507923) (lf 136355146301546) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 102816619585683) (lf 8120901705) (lf 3195139)) (node (lf 102815008792731) (lf 11584834534455804051498) (lf 123709890961569) (lf 3178821)) (node (lf 123705863938193) (lf 5973352521) (lf 129207784521898) (lf 3457393))) (node (node (node (lf 112711552966797) (lf 1425454) (lf 112711552966797) (lf 112711552966797)) (lf 11879686285) (lf 123709085524113) (lf 1892535)) (node (lf 3691175955) (lf 12685090997) (lf 1117015867454554312) (lf 3522845)) (node (lf 103914654638235) (lf 68723570860085) (lf 16242229475) (lf 3359063)) (node (lf 10847144907794660253702) (lf 7181279307) (lf 139104396091597) (lf 3424633)))) (node (node (node (node (lf 1105927) (lf 102264245534736) (lf 1105927) (lf 1105927)) (lf 15637749927) (lf 14832771277) (lf 132507057660081)) (node (node (lf 1187857) (lf 138550948364346) (lf 1187857) (lf 1187857)) (lf 62125695688721) (lf 6241820755) (lf 2072701)) (node (lf 84628054252200188107210772) (lf 100617327796375) (lf 68725987057749) (lf 3309867)) (node (lf 88521357615255) (lf 4228243487) (lf 66527500755017) (lf 3539297))) (node (node (node (lf 92919001325703) (lf 131951596797976) (lf 92919001325703) (lf 92919001325703)) (lf 10994736874783114616842) (lf 1712209) (lf 134706483716275)) (node (node (lf 5570224147) (lf 126458870415456) (lf 5570224147) (lf 5570224147)) (lf 63225878454323) (lf 5570617367) (lf 1139544861982818492)) (node (lf 32437539397651) (lf 136901614297257) (lf 1843297) (lf 3506487)) (node (lf 53328528777233) (lf 12027736546106405347334) (lf 1925227) (lf 3391851))) (node (node (node (lf 11476770955) (lf 138548935098396) (lf 11476770955) (lf 11476770955)) (lf 3288703019) (lf 132505178595533) (lf 139104933028021)) (node (node (lf 117108525703317) (lf 138554572243056) (lf 117108525703317) (lf 117108525703317)) (lf 1089971177462849682) (lf 66526426865689) (lf 3326211)) (node (lf 102815008776331) (lf 103916399648939) (lf 1013430876934635680) (lf 3293509)) (node (lf 1008894837821505680) (lf 14564270279) (lf 62129722712109) (lf 3391859))) (node (node (node (lf 2080514059) (lf 1490998) (lf 2080514059) (lf 2080514059)) (lf 15906218125) (lf 8855378520966094717072) (lf 66528306077753)) (node (lf 3691175943) (lf 16443220149) (lf 6241738779) (lf 3473695)) (node (lf 121508719763613) (lf 68723570810909) (lf 57731273252903) (lf 3490135)) (node (lf 100616656707719) (lf 12175328513094859710474) (lf 1080994218401956012) (lf 3375485)))) (node (node (node (node (lf 2617434119) (lf 126453501706256) (lf 2617434119) (lf 2617434119)) (lf 12416524425) (lf 1695823) (lf 132506990543024)) (node (node (lf 5436219409) (lf 1917034) (lf 5436219409) (lf 5436219409)) (lf 132503030849705) (lf 102762974726248130400632852) (lf 14020102025498824900700)) (node (lf 119307280490633) (lf 828762948696850582) (lf 139103322218709) (lf 3408175)) (node (lf 10738720922) (lf 1679561) (lf 13282160193960348811304) (lf 3342691))) (node (node (node (lf 900812294115631238) (lf 86871887822876) (lf 900812294115631238) (lf 900812294115631238)) (lf 129204361732267) (lf 53331750412361) (lf 68727597867123)) (node (node (lf 10134659219) (lf 136354475212896) (lf 10134659219) (lf 10134659219)) (lf 63225610002451) (lf 188021991850006) (lf 8658067577)) (node (lf 2080595987) (lf 833265998702641304) (lf 70925010280529) (lf 3359035)) (node (lf 88521357631641) (lf 127007486173319) (lf 1630362445917470762) (lf 3539307))) (node (node (node (lf 13624500363) (lf 113260301500446) (lf 13624500363) (lf 13624500363)) (lf 4094042157) (lf 114912858284177) (lf 1117027414004367540)) (node (lf 17044108140563) (lf 7852171315) (lf 103972048137830297449857048) (lf 3514795)) (node (lf 837755303000948874) (lf 846779546229620890) (lf 1013430876934635680) (lf 3162443)) (node (lf 1482921) (lf 15638077641) (lf 13429734148749316948012) (lf 3539315))) (node (node (node (lf 3154370577) (lf 128655075131446) (lf 3154370577) (lf 3154370577)) (lf 34637770743847) (lf 7718215763) (lf 13872528070710125199416)) (node (lf 100615985504407) (lf 31339772796951) (lf 190221686226970) (lf 3211553)) (node (lf 8117414157133615939724) (lf 103916399599773) (lf 1612345298024710182) (lf 3391835)) (node (lf 127005875298439) (lf 128656552321162) (lf 70926084186217) (lf 3359103)))) (node (node (node (node (lf 11208417415) (lf 85772107743256) (lf 11208417415) (lf 11208417415)) (lf 32438747504683) (lf 5302214727) (lf 64329148555347)) (node (node (lf 792721505079361672) (lf 2064508) (lf 792721505079361672) (lf 792721505079361672)) (lf 797232803100295312) (lf 16443449557) (lf 139104664527069)) (node (lf 7969714099905612644488) (lf 66524279136281) (lf 139103322218653) (lf 3522863)) (node (lf 18144022470681) (lf 1630279) (lf 132506789404841) (lf 3457383))) (node (node (node (lf 2885787659) (lf 1277980) (lf 2885787659) (lf 2885787659)) (lf 129205167055019) (lf 62127843434513) (lf 68727597867093)) (node (node (lf 12013723795) (lf 133056342933606) (lf 12013723795) (lf 12013723795)) (lf 102816619602099) (lf 5973385241) (lf 8658034785)) (node (lf 3959644171) (lf 33539064487979) (lf 12987084341976316444704) (lf 3522875)) (node (lf 123705863954585) (lf 1646665) (lf 129207851638955) (lf 3342701))) (node (node (node (lf 95117487743115) (lf 131951999451166) (lf 95117487743115) (lf 95117487743115)) (lf 11879686315) (lf 132506252353741) (lf 2040039)) (node (lf 1677910023) (lf 12416622771) (lf 136904298930377) (lf 3244303)) (node (lf 51129505521691) (lf 846779546229620890) (lf 194621209362531) (lf 3457359)) (node (lf 30239724216359) (lf 15638012041) (lf 132507057873101) (lf 3342709))) (node (node (node (lf 5301854219) (lf 1523770) (lf 5301854219) (lf 5301854219)) (lf 97318524510375) (lf 679955) (lf 16712114393)) (node (lf 711652314142883974) (lf 11437260579666835947558) (lf 6510321741) (lf 3195173)) (node (lf 18144022454295) (lf 139100905906333) (lf 128108608413863) (lf 3539291)) (node (lf 3825541159) (lf 6241755211) (lf 62129722499121) (lf 3473791))))) (node (node (node (node (node (lf 1204359) (lf 86871082516496) (lf 1204359) (lf 1204359)) (lf 11879653543) (lf 14027432139) (lf 13577380161131920359472)) (node (node (lf 5301985311) (lf 131953878499386) (lf 5301985311) (lf 5301985311)) (lf 1450033) (lf 16242073746) (lf 136905641238745)) (node (lf 31338296188951) (lf 12416639155) (lf 8389369933) (lf 3211559)) (node (lf 4228112411) (lf 4228341791) (lf 1908841) (lf 3440993))) (node (node (node (lf 40133852274697) (lf 113259898847256) (lf 40133852274697) (lf 40133852274697)) (lf 58827026554891) (lf 13960339658) (lf 1666395641519816754)) (node (node (lf 1204243) (lf 133054732320846) (lf 1204243) (lf 1204243)) (lf 1466419) (lf 5973368903) (lf 139104597409980)) (node (lf 1269787) (lf 101717107974297) (lf 1135030266232471708) (lf 3408183)) (node (lf 53328528793617) (lf 5302181895) (lf 1080992019110232232) (lf 3309929))) (node (node (node (lf 5033385995) (lf 131951865233436) (lf 5033385995) (lf 5033385995)) (lf 1053944578930204810) (lf 62128917192721) (lf 139104664576213)) (node (node (lf 86321931657363) (lf 138554169589866) (lf 86321931657363) (lf 86321931657363)) (lf 133603213631667) (lf 5973286937) (lf 3227907)) (node (lf 102814874558611) (lf 11584834534455804051482) (lf 123709890896033) (lf 3195205)) (node (lf 123705863905425) (lf 7047094345) (lf 1941613) (lf 3482023))) (node (node (node (lf 918820095555379338) (lf 131953073193006) (lf 918820095555379338) (lf 918820095555379338)) (lf 15906250925) (lf 132505178546321) (lf 136355684073654)) (node (lf 30238650327047) (lf 12416622741) (lf 1117012018828214424) (lf 3359007)) (node (lf 121506840682651) (lf 33539064438813) (lf 16242262243) (lf 3408215)) (node (lf 100617059377319) (lf 7181295691) (lf 139104396091565) (lf 3449251)))) (node (node (node (node (lf 188423) (lf 1179664) (lf 188423) (lf 188423)) (lf 12416589993) (lf 15906513101) (lf 132506789224625)) (node (node (lf 5435957261) (lf 1687630) (lf 5435957261) (lf 5435957261)) (lf 97318524526737) (lf 7852433491) (lf 68727329366109)) (node (lf 84628054252200188107210760) (lf 12282388647) (lf 68725987057741) (lf 3326251)) (node (lf 87971601793174) (lf 11732412989545260630046) (lf 66527500754985) (lf 3162467))) (node (node (node (lf 92919001391241) (lf 133051108442136) (lf 92919001391241) (lf 92919001391241)) (lf 10994736881380184383498) (lf 53331750412365) (lf 16309313715)) (node (node (lf 3422773267) (lf 128657893703776) (lf 3422773267) (lf 3422773267)) (lf 63225475784723) (lf 188022394601542) (lf 1139544861982818492)) (node (lf 1946378259) (lf 136901614297241) (lf 53332555800657) (lf 3522871)) (node (lf 53328528744465) (lf 127007486189767) (lf 59930565173323) (lf 3441003))) (node (node (node (lf 13624254603) (lf 100066161770526) (lf 13624254603) (lf 13624254603)) (lf 4094009387) (lf 114912858316945) (lf 139104664330421)) (node (node (lf 810733705035423890) (lf 136355683172466) (lf 810733705035423890) (lf 810733705035423890)) (lf 1089973376486105234) (lf 66526963769417) (lf 3350935)) (node (lf 711654513434574986) (lf 103916399648923) (lf 123709823844512) (lf 3342661)) (node (lf 1008894837687255184) (lf 15638012103) (lf 68726792478765) (lf 3424627))) (node (node (node (lf 5301739531) (lf 113261912113206) (lf 5301739531) (lf 5301739531)) (lf 8707709976289488486540) (lf 8855446076609772716176) (lf 66528305946681)) (node (lf 87421443301523) (lf 9002857885867424759956) (lf 5570650139) (lf 3490079)) (node (lf 6936696433977169445004) (lf 68723570745373) (lf 1612345848116297798) (lf 3539287)) (node (lf 100617059360903) (lf 129206509478091) (lf 1135037413930401964) (lf 3391869)))) (node (node (node (node (lf 4764917767) (lf 128652524994576) (lf 4764917767) (lf 4764917767)) (lf 15637881001) (lf 44535523139655) (lf 132506722107568)) (node (node (lf 114910844559501) (lf 1966192) (lf 114910844559501) (lf 114910844559501)) (lf 132503030849681) (lf 14564368595) (lf 14020102025498824900668)) (node (lf 101715631349897) (lf 1515577) (lf 123709890928797) (lf 3440943)) (node (lf 10738720918) (lf 1745097) (lf 13282196226605859799080) (lf 3359079))) (node (node (node (lf 900812294652502150) (lf 95667980976156) (lf 900812294652502150) (lf 900812294652502150)) (lf 102815948431499) (lf 44535523123217) (lf 66528306159701)) (node (node (lf 10403094675) (lf 138553498501216) (lf 10403094675) (lf 10403094675)) (lf 63225878437907) (lf 1777753) (lf 8658067569)) (node (lf 2080595979) (lf 1116994424628740264) (lf 53332287299617) (lf 3391803)) (node (lf 88521357631633) (lf 126457663258823) (lf 1630362445917274154) (lf 3178861))) (node (node (node (lf 909820593553113227) (lf 123155906297886) (lf 909820593553113227) (lf 909820593553113227)) (lf 7315267629) (lf 132506252353743) (lf 1135041812513849524)) (node (lf 1677910035) (lf 4094107701) (lf 136904298930389) (lf 3547567)) (node (lf 837756402512576650) (lf 103366643826858) (lf 1859683) (lf 3342667)) (node (lf 1482925) (lf 14027399305) (lf 13429788191944845393964) (lf 3178869))) (node (node (node (lf 5301854225) (lf 131953610063926) (lf 5301854225) (lf 5301854225)) (lf 3154468903) (lf 7718215763) (lf 13872528070710125068344)) (node (lf 100615582834823) (lf 34638307680295) (lf 190221015138330) (lf 3244321)) (node (lf 8117414155484147122316) (lf 139100906021037) (lf 15638257891) (lf 3440987)) (node (lf 1035923583082487942) (lf 128656686538890) (lf 62129722695761) (lf 3383707)))) (node (node (node (node (lf 13355901063) (lf 86871619387416) (lf 13355901063) (lf 13355901063)) (lf 58827026571307) (lf 1504246261309063238) (lf 64329148555315)) (node (node (lf 936836693155217544) (lf 123159127523406) (lf 936836693155217544) (lf 936836693155217544)) (lf 1080961229026328744) (lf 14564368533) (lf 139104664527037)) (node (lf 7969822190145161576596) (lf 66524279119897) (lf 139103053717661) (lf 3162419)) (node (lf 18144022470673) (lf 5302198343) (lf 136905372803273) (lf 3506535))) (node (node (node (lf 221195) (lf 113260167282716) (lf 221195) (lf 221195)) (lf 129204361715851) (lf 62128917192781) (lf 68727597867061)) (node (node (lf 14161207443) (lf 136354877866086) (lf 14161207443) (lf 14161207443)) (lf 100617462112403) (lf 6510288969) (lf 8657969249)) (node (lf 85231410240267290920763402) (lf 33539064487963) (lf 12987084341976316379168) (lf 3162431)) (node (lf 123705863954577) (lf 5436416071) (lf 129758144512202) (lf 3285391))) (node (node (node (lf 95118293049483) (lf 133051511095326) (lf 95118293049483) (lf 95118293049483)) (lf 12684992683) (lf 123709085556881) (lf 2039991)) (node (lf 3691192343) (lf 12685058227) (lf 123709622395033) (lf 3522841)) (node (lf 51131384602653) (lf 102816283967642) (lf 194621209395299) (lf 3490127)) (node (lf 30239724199943) (lf 8560262142083443769480) (lf 132507057873069) (lf 3252619))) (node (node (node (lf 5301985291) (lf 113262180548666) (lf 5301985291) (lf 5301985291)) (lf 96768768688294) (lf 7718199315) (lf 16712114361)) (node (lf 819738705199775878) (lf 11437260579666835947542) (lf 8389402717) (lf 3227941)) (node (lf 2214846491) (lf 851282596235411612) (lf 15504007335) (lf 3277149)) (node (lf 7046766631) (lf 7315497035) (lf 13577380161132188991568) (lf 3506559))))) (node (node (node (node (node (lf 1204363) (lf 95667175669776) (lf 1204363) (lf 1204363)) (lf 12416524455) (lf 14832738507) (lf 132507057856721)) (node (node (lf 9961593097067841011718) (lf 133053390143546) (lf 9961593097067841011718) (lf 9961593097067841011718)) (lf 62125695688749) (lf 1744981) (lf 136905641238713)) (node (lf 48932092846103) (lf 12416639143) (lf 6241755165) (lf 3162411)) (node (lf 4228112407) (lf 4228309039) (lf 66528037642343) (lf 3490145))) (node (node (node (lf 84122371432583) (lf 123155503644696) (lf 84122371432583) (lf 84122371432583)) (lf 58827831861259) (lf 13960339654) (lf 1666395641519685682)) (node (node (lf 3422724115) (lf 136353267253326) (lf 3422724115) (lf 3422724115)) (lf 32439284441139) (lf 5973368855) (lf 139104597278908)) (node (lf 32437673631771) (lf 136901614297269) (lf 1135030266232406172) (lf 3424567)) (node (lf 18143888220177) (lf 56630151012359) (lf 1117020816129196200) (lf 3342697))) (node (node (node (lf 5033517067) (lf 133051376877596) (lf 5033517067) (lf 5033517067)) (lf 1053944579064422538) (lf 101553901350691461298487368) (lf 139104664576181)) (node (node (lf 99516339626131) (lf 133057014022256) (lf 99516339626131) (lf 99516339626131)) (lf 133603213598867) (lf 8120901657) (lf 3260675)) (node (lf 102814874558603) (lf 11584834534455803985946) (lf 123709622460577) (lf 3227973)) (node (lf 725166411895472272) (lf 7047028745) (lf 68727060930667) (lf 3506545))) (node (node (node (lf 918828891648401546) (lf 133052584837166) (lf 918828891648401546) (lf 918828891648401546)) (lf 12684992653) (lf 132506252353681) (lf 2039929)) (node (lf 2080563207) (lf 16443187381) (lf 6241804363) (lf 3408159)) (node (lf 121506572230805) (lf 68723570860077) (lf 1892455) (lf 3424599)) (node (lf 96218610196615) (lf 5302214667) (lf 132507057627309) (lf 3187075)))) (node (node (node (node (lf 319495) (lf 113259361976336) (lf 319495) (lf 319495)) (lf 11879653513) (lf 15906611405) (lf 132506990739664)) (node (node (lf 3288604689) (lf 1835104) (lf 3288604689) (lf 3288604689)) (lf 132503030849709) (lf 6241853525) (lf 68727329366077)) (node (lf 101715631349911) (lf 12282388631) (lf 68725987057693) (lf 3457325)) (node (lf 87971601793174) (lf 696397) (lf 66528037642313) (lf 3260771))) (node (node (node (lf 110511187435657) (lf 136349643374616) (lf 110511187435657) (lf 110511187435657)) (lf 102816082665643) (lf 62127843434573) (lf 1099011914909499570)) (node (node (lf 5570256915) (lf 131956428636256) (lf 5570256915) (lf 5570256915)) (lf 32439284424723) (lf 188022394601494) (lf 1056831)) (node (lf 32437539397643) (lf 136901614280857) (lf 53332555800609) (lf 3211577)) (node (lf 10625473221738958618640) (lf 113812943986823) (lf 59930564976683) (lf 3457387))) (node (node (node (lf 11476885643) (lf 102265185058846) (lf 11476885643) (lf 11476885643)) (lf 3020251149) (lf 123709085573321) (lf 1135043461982863572)) (node (node (lf 954862087519248530) (lf 138554706460786) (lf 954862087519248530) (lf 954862087519248530)) (lf 1482805) (lf 66526963769369) (lf 3449251)) (node (lf 837756402579759250) (lf 103916399583387) (lf 123709823778976) (lf 3162439)) (node (lf 160532187676712) (lf 13490512009) (lf 68727060930637) (lf 3473779))) (node (node (node (lf 3154255879) (lf 123157516910646) (lf 3154255879) (lf 3154255879)) (lf 1433647) (lf 1728595) (lf 70926621024345)) (node (lf 100615582834835) (lf 1499191) (lf 190221686292554) (lf 3522847)) (node (lf 8117288054694580748428) (lf 103916399665309) (lf 1612345848116297766) (lf 3178841)) (node (lf 127005875364007) (lf 129206509461643) (lf 1135039063399170220) (lf 3416479)))) (node (node (node (node (lf 11208302727) (lf 136349106503696) (lf 11208302727) (lf 11208302727)) (lf 8560118009301034123400) (lf 5436465227) (lf 1085497268139327664)) (node (node (lf 97317584773257) (lf 1982578) (lf 97317584773257) (lf 97317584773257)) (lf 132503030833297) (lf 16443416787) (lf 14020102025498824769596)) (node (lf 119309428072601) (lf 66524279136309) (lf 139103322218701) (lf 3457327)) (node (lf 10671571094) (lf 1745101) (lf 136905372803303) (lf 3408231))) (node (node (node (lf 900812294652559497) (lf 100066027552796) (lf 900812294652559497) (lf 900812294652559497)) (lf 129205167038635) (lf 62128917192783) (lf 66528306159669)) (node (node (lf 12013707411) (lf 128658296356966) (lf 12013707411) (lf 12013707411)) (lf 11289668611578937106450) (lf 6510288981) (lf 8658067553)) (node (lf 3959676955) (lf 1116994424494424216) (lf 12987084341976316444752) (lf 3440955)) (node (lf 123705863954589) (lf 113263121064070) (lf 1630361895557480490) (lf 3244397))) (node (node (node (lf 42333143965709) (lf 126454441230366) (lf 42333143965709) (lf 42333143965709)) (lf 7315365933) (lf 123709085573265) (lf 1135043461982617780)) (node (lf 17044108140551) (lf 3825639445) (lf 123709622493337) (lf 3383707)) (node (lf 1286173) (lf 103366643826842) (lf 63229100089443) (lf 3408207)) (node (lf 12081004712) (lf 15638143177) (lf 13429788193594314162220) (lf 3277173))) (node (node (node (lf 5301985297) (lf 136351656640566) (lf 5301985297) (lf 5301985297)) (lf 4228243495) (lf 63227623530515) (lf 13872528070709319761976)) (node (lf 100615985488019) (lf 30239992635415) (lf 1810525) (lf 3277089)) (node (lf 8117414157133615890572) (lf 139100906021021) (lf 15638257863) (lf 3473755)) (node (lf 1035927981128999046) (lf 1679437) (lf 62129722695729) (lf 3408255)))) (node (node (node (node (lf 13356032135) (lf 100065759117336) (lf 13356032135) (lf 13356032135)) (lf 58827831877675) (lf 114363102478534) (lf 64329148424243)) (node (node (lf 936845489248239752) (lf 126457662455886) (lf 936845489248239752) (lf 936845489248239752)) (lf 1080961229026328720) (lf 16443482325) (lf 139104664395965)) (node (lf 7969822186296669536392) (lf 66524279021593) (lf 139103053652125) (lf 3277107)) (node (lf 53328528793629) (lf 56630151028807) (lf 136905372803241) (lf 3539303))) (node (node (node (lf 352267) (lf 123155772080156) (lf 352267) (lf 352267)) (lf 129205167022219) (lf 53331750395921) (lf 13724936101522781667380)) (node (node (lf 12013756563) (lf 138553901154406) (lf 12013756563) (lf 12013756563)) (lf 102816485367955) (lf 8120967257) (lf 3162371)) (node (lf 87421711769747) (lf 33539064422427) (lf 12987084341976047943712) (lf 3350935)) (node (lf 88521223381137) (lf 5973286983) (lf 129758144512170) (lf 3375473))) (node (node (node (lf 95118293082253) (lf 136350046027806) (lf 95118293082253) (lf 95118293082253)) (lf 15906218155) (lf 132505178579089) (lf 1990887)) (node (lf 30238650327059) (lf 12148170901) (lf 136904298930329) (lf 3244315)) (node (lf 85837127537679366701088780) (lf 1548349) (lf 133606435250403) (lf 3211601)) (node (lf 56628540203047) (lf 1663051) (lf 139104127639757) (lf 3375481))) (node (node (node (lf 3154370567) (lf 123157785346106) (lf 3154370567) (lf 3154370567)) (lf 11812593834) (lf 7718199315) (lf 16712016089)) (node (lf 819742003734659206) (lf 11437260579666835849238) (lf 6510321693) (lf 3260709)) (node (lf 2214846487) (lf 1135011022027194524) (lf 127008828350631) (lf 3318163)) (node (lf 3825606697) (lf 6241787981) (lf 13577380161132188991536) (lf 3539327))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x234e406828b10c5 0x109246ac3d10731 0x181246bc4290792 0x1fd43ca48d991a6) (w 0x1b963fa86e48f2b 0x236e45585871165 0x20aa46ec4cf1051 0x237e46488af099e)) (q (w 0x22aa470c44d0849 0x1f8a46ec8bd11ba 0x1f943e048e38fca 0x239e30288e58fc6) (w 0x1e12388c7f50e21 0x23ae3f188e98fca 0x1e02476c5870ce1 0x1fcc35846e58dca))) (q (q (w 0x1fd43c048ef8dae 0x23ce3fa87f291e3 0x14fc47ac6b10f02 0x15b43ca87de91ef) (w 0x1cca47cc58711da 0x1dfc38047338fea 0x23ee1c881cf0e96 0x15cc47ec6d10f35)) (q (w 0x23ce47987de91ff 0x240e47689018d62 0x2352482c39b0851 0x109a483c427080a) (w 0x1fd43df4909880a 0x1ac4302890b8fe6 0x11342298398921b 0x244636a86ee921f)))) (q (q (q (w 0x17543a387dd0f6d 0x8ec14145d58722 0x24560ef82789227 0x1ac2473c8e711d9) (w 0x1b543ff49178ffa 0x1bbe37789198d62 0x64a48dc39b084d 0x65248ec1950172)) (q (w 0xe0c431491f81e2 0x21ac1c488509243 0x241e48384289247 0x14fa46cc58711b1) (w 0x249e0cc8925897e 0x109a494c2c70011 0x6f40ca492b88ae 0x1c763f3871c925b))) (q (q (w 0x1acc31e83630d29 0xa242c885fe925f 0x19dc47285fe9263 0x1acc2e385871267) (w 0x24de147827e926b 0x24e612e825f0d49 0x183a49dc1c1111d 0x17642de493d8bb2)) (q (w 0x250626e8550927f 0x250e44d837710f5 0x25163f687ef0f05 0xd5a4a3c4550aa1) (w 0xca408c494986ee 0x25363c487869297 0x15423adc7c50eb5 0x1e243ae494f88c2))))) (q (q (q (q (w 0x1c9e36787268ebb 0x1e044a8c7f50ee1 0x1ce6369873892a7 0x1b9c39ac7ef0e69) (w 0x1ce639c877892ab 0x24ec4abc6b71135 0x5140a3800892b3 0x25764a887ea92b7)) (q (w 0x4fc4afc1410011 0x144c227839892c3 0x258e2a685510a2e 0x153a3fcc7f90d61) (w 0x135c1cc85170892 0x1cb24b2c96309ba 0x144c1cc49199232 0x1b4438b49678a2e))) (q (q (w 0x544003814e8e2f 0x5462248398829f 0x1b4c3954969911a 0x25b63f2876692d7) (w 0x25c6258896f8dd2 0x1f7c3b1c7f50ec5 0x25d61c2885092e7 0x1c6a07fc0b901fd)) (q (w 0x25b43ac471b8daa 0x8c6118827e92ef 0x25e643784bf10ed 0x1fb24bdc7630f01) (w 0x1b4c376497d8fde 0x1cbc3f486fa8da7 0x52c0c946ed839e 0x26063a1839092ff)))) (q (q (q (w 0x1c0a4c1c3110505 0xa0a366c1cf0d9a 0x22381c3550606 0x6424c2c87b12fe) (w 0x26260a4898781da 0x224c2c87b130a 0x524004498b8472 0x52c0cb498d8296)) (q (w 0x26461c38862931f 0x1c924c9c23b0b81 0x11844b349958e6a 0x26663f78772932f) (w 0x2676278899b8eca 0x15c24cfc6b31131 0x1ae444c49a18f32 0x259c22d854e9347))) (q (q (w 0x269644d88950732 0x22624d0c6cf1341 0x1da24d3c88f0d76 0x12c44d4c57111fa) (w 0x26b60f782829357 0x218a4d7c479112d 0x15c24d8c8510716 0x59c06749b38b0e)) (q (w 0x21620b3c0b50942 0x155c45649b58aae 0x26e6094883e936f 0x5d24ddc23904fd) (w 0x169a4dec51f06f6 0x26fe309861107a6 0x18523fec7890ff9 0x1f0a4e0c3d107ae)))))) (q (q (q (q (q (w 0x142445a47c38da2 0x10342f749c3907e 0x1ea63fa87a8938b 0x239433b49c78fbe) (w 0x272e1d984269393 0xd541ac80bf0595 0x273e3f287cc939b 0x10141f947378e6e)) (q (w 0x1f224e8c4270852 0x10342f647c98fea 0x6423fac6150c22 0x1f7c33b49d3827e) (w 0x1a5c36787f093ab 0xb8c1ab46cf8fc6 0x25f43f047e385b6 0x24161ef89048fe3))) (q (q (w 0xd5c1ae825d0485 0x27663f386be93af 0x276e0e780010df2 0x19d210ec21d044a) (w 0x1fbc3e549dd8c6a 0x1f2c3f7879693bf 0x27861ec80328f97 0x1afe36086bf0001)) (q (w 0x198c360c3c90771 0x224f1c429084a 0x109a4f2c0f901ee 0x18cc31349e7803a) (w 0x10a4360842493d3 0xa0412d82448d83 0xb7416549eb8506 0x27be228839893db)))) (q (q (q (w 0x1a5a36ac6d50e75 0x3440cb473b8c66 0x27ce07b819693e3 0x1faa4fac1df0ae5) (w 0x1b4439447338e66 0x13c02885c28da3 0x184c1e9846893ef 0xa2c30249f98c22)) (q (w 0x17642df49fb888a 0x27fe31886a293fb 0x9fa500c01f0501 0xdc40eb4a038476) (w 0x18c41af86a6940b 0x27264e48604940f 0x1a8a4cac99505f5 0x19744594a098bb2))) (q (q (w 0x13c0c94a0b90de 0x196c32c8562941b 0x28463318562941f 0x740044a138cc2) (w 0x285e24d8652942b 0x1a8a3d7c7c50f5d 0x9fa50cc6a905d6 0x9fa50dc25f04ca)) (q (w 0x9fa50ec25d04c2 0x6c0fb4a1f840a 0x288613f8283040a 0x288e4f5804f0505) (w 0x194a368c6d10f35 0x1e6e35486a305d6 0x16d2512c2b10689 0x1fbc3d54a278446))))) (q (q (q (q (w 0x109a514c7250f57 0xb841654a2b88a2 0x28be30585ea945b 0x16c43e687e50f59) (w 0x1b541a147cd8c46 0x28ce2cc860e9463 0x183a51ac1d90b05 0x127c3544a378b8a)) (q (w 0x28ee2c2856c9473 0x22a23a9c7e70ea5 0x11542a44a3d8c66 0x29064c68192947f) (w 0x2232521c5c70d31 0x171c44d4a458852 0x1aa417581d6948f 0xc6c44c4a498d46))) (q (q (w 0x2936354889a9497 0xeb42134a4f8b8a 0x294e03b880c94a3 0xdfa52ac5c70c05) (w 0x1f943cc4a5783a2 0x223422789688f33 0x25a61b4883a8fcb 0x15ca52cc4990731)) (q (w 0x13c13f4a5b8aae 0x297e03b886294bb 0x280a530c1d50545 0x1dc4464a63850a) (w 0x299e141886294cb 0x183c30982110b4d 0x29ae0db854e94d3 0xe62536c4db0731)))) (q (q (q (w 0x196c44c4a6f8796 0xcde0e8833694e3 0x21ea539c4251119 0x131c33a4a7586ae) (w 0xa840e8829e94ef 0xa862ab8892853f 0x1442124a799122 0x15c436882fe94f7)) (q (w 0x29f611e82828da3 0x109a53fc7af0b69 0x9a42f54a818796 0x2a163518a838d4e) (w 0x107a0a8c44f02a1 0x1fac34c4a8788aa 0x27643a146d78dae 0x276a3a1c3910002))) (q (q (w 0x195a4ecc2a7055e 0xe6232bc69f05d6 0x102c2a64a8988c2 0xe5c2728a8b8aa2) (w 0xb141ae4a8d8726 0x153c1e8854c951f 0x2a4e24d86a29523 0x149a54ac1bd0325)) (q (w 0x14fa292c525072e 0x1e243e34527888a 0x2a660dd8988952f 0x62254dc0731011) (w 0x15fc2b14a9d81b2 0x2a863f786e6953f 0x23ce35888f30ce9 0x23d429d4aa38c66))))))) (q (q (q (q (q (q (w 0x2a9e4cc87f6954b 0x13f4554c6b109de 0xf9c3a14aab8d6e 0x9a43514aad87c2) (w 0x2ac620785ec955f 0xd062db83410c51 0x1b5e27786d70ee1 0x18523b8c5c70b61)) (q (w 0x25ec29f4ab38b2e 0xe140c44ab58962 0x2a843b94ab7826e 0x11ec23887428ee7) (w 0x137426b83989543 0x2aee2c286149573 0x2a22536c4d514d9 0x4a42794a8988b6))) (q (q (w 0x9945584abd87ca 0xd52558c6150c1e 0x62255fc2e105d6 0x13ca1c2c385024e) (w 0x287c1414ac189fa 0x2b0e1ef8424943f 0x2b1627889530a75 0x1de431187890fa1)) (q (w 0x1b2c39f8754958f 0x16f2564c00107d6 0x652565c3ed0bbe 0x2a5c3c34acd8372) (w 0x2a5e0a181928f0f 0x63248cc91905f9 0x25ac3b5418d8372 0x2b3e377818892d7)))) (q (q (q (w 0x1d9e3b388e90a75 0x622474c4ff1549 0x10cc29f497192e2 0x2b4e27b8aa495a3) (w 0x1daa56ac20503e9 0x12c43fec6b10ffa 0x1bbe3778ab695af 0x1fbc3fbc7f70d61)) (q (w 0x2b6634987ed8fda 0xe4256dc4fd1549 0xe2456b474d8e9a 0x11542124add81d2) (w 0x17bc12f85c295bf 0x1fcc478853695c3 0x1dae3c4876a8fe7 0x1ffa478c1c50aa1))) (q (q (w 0x1ac41a48ae38daa 0x2b9e0cc819295cb 0x2462396c7410e59 0x109a574c0dd0636) (w 0x10ac20f4aeb88aa 0x2bbe1b4834495db 0x2bc60cb801d0851 0x14f2579c1bb123d)) (q (w 0x3a40c44af592a6 0x103c206854895ef 0x242e48586b095f3 0xe4257dc5870ad9) (w 0xfbc21247478e8e 0x2bfe32186a295fb 0xe640a883ed0849 0x108e1cd84229603))))) (q (q (q (q (w 0xe42581c13709e5 0x9542ea474b8e96 0x2c1647586708bab 0x10923fdc7fb0d61) (w 0x1652583c3ed0896 0x7f62b6857303fa 0x1ac2584cb070731 0x11c455647f38fe6)) (q (w 0x1e243bc4b0b88f6 0x1e2657186b08ef3 0xfc2571c0e905f9 0x2c362df85bd00a6) (w 0x65a587c0f30329 0x1e241a24b11824a 0x2c4e28986a28f13 0x23d429e4b158c8a))) (q (q (w 0x1ac455384f0962f 0x153c24c8550954f 0x2c6e4b386a29633 0x183a58ec3a30839) (w 0x7642b74b1f8b2e 0x195e24f86569643 0x26f2476c6b911d9 0x1ae4498406380c6)) (q (w 0x23e635c88f89263 0x2bda293c6bd0a4d 0x261449149bd8712 0x1b263648000930b) (w 0x2365c6cb0001 0x1b1400046c38d86 0x636380008d8b 0x73a363c6f9039d)))) (q (q (q (w 0x1bf40e746f98df6 0x1bf637f81ce8df7 0x9620e7c701039d 0x1cf41c642598e1e) (w 0x1bfe3a28390871b 0x124a1c8c7490721 0x1ffc35844938ec2 0x1b863f786e08d63)) (q (w 0x1b7212cc7c504b1 0x1d0437146dd8e82 0x1c063f3878c8dc7 0x1c1a387c7e70e9d) (w 0x1f9c1c647078fce 0x1b0e3f486c2871b 0x1bfa37cc7e90df1 0x1f7436246ff8fd2))) (q (q (w 0x1bee3ee86fa8d8b 0x1e3a39ec7dd0e8d 0x1ef43d147418f7a 0x63de80008e8b) (w 0xe4237ec7bd0df9 0x1dfc36443918f7a 0x1d1e3bf874a8d93 0x1c8a386c73f0e19)) (q (w 0x1cfc36547238e7e 0x1cfe2068a2e8d97 0x23623a4c6bb124d 0x1adc56d474b8d72) (w 0x130c25c87468e9f 0x13d40c184b28ec3 0x1fe43bfc99912da 0xf9458e478d8fee)))))) (q (q (q (q (q (w 0x1e8e4cc87568f1f 0x9940e885a70c29 0x4c457747bd8bda 0x1f764cc87f68f8b) (w 0x184a3f3c3e51551 0xf0c47d47e9881e 0x162c2c688fa8fdf 0x236648586028fff)) (q (w 0x12ba485c6c90e41 0x64a493c67512e6 0x11bc3174a2f824a 0x2bbe09489bc95b7) (w 0x13d257bc5e314d1 0x9942f64b1d9336 0x2c4a591c60f0c2a 0x25742794a839506))) (q (q (w 0xda428481310d32 0x2c9600e81949627 0x1092593c1410325 0x1b2c3c94b29880e) (w 0x2cb60e1854e9657 0x54a597c51908ba 0x4a454e4b31800a 0x2cd63ee84f29667)) (q (w 0xa6a46cc5c711b1 0x184c354859b04c2 0x1d6259bc5e30c1e 0x2ab259cc623139e) (w 0x1e8c2774b3b88fe 0x2cf64ae84f08f47 0x2cfe278899b095d 0x2d0623c84c701b2)))) (q (q (q (w 0x2d0e3e8877909e1 0x249a5a2c7ed0d2d 0x1de43ce492781ba 0xe8c2b684ef168f) (w 0x2cf434b4b4987ca 0x1a4a5a5c3690262 0x25f427786230b5a 0xc1dc8426969b)) (q (w 0x10945a8c3f3169f 0x1f1430f84f096a7 0x1f0c3a54b558d2e 0x2d661bb86a696af) (w 0x12ba570cae10b79 0x3440ca4b5b81ba 0x249e18d892696bb 0x1e92367c6cf0ce9))) (q (q (w 0x277c3114b5f8e8e 0x2d8e2ec8b0c96c3 0x174c3dcc7470f71 0x2cac2ac4b6584ae) (w 0x16c43d787689657 0xf941d18557095a 0x3e40ca4b6788f2 0x23b44e3877096d3)) (q (w 0x12c24e3c6330aae 0x2db64b68b6b9236 0x2a725b7c033023d 0x14245a54b718342) (w 0x17442e788fa9697 0x1b2c3a883aa96e7 0x2dd63248a848ea3 0x2d56284813116a9))))) (q (q (q (q (w 0x2dde094850909e1 0x1dd25bcc2eb0d51 0x2b1c2774b7b939e 0x2df62c2860e958f) (w 0x1fca5bfc4070b79 0x80c2c94b81886e 0x2e0e2ab85b08b27 0x2e1628e851f0731)) (q (w 0x4940c74b878d52 0x1eee36687ba9713 0x1e6c549c4991525 0x2e362e386929717) (w 0x28da2e9c7b70ba5 0xf243074a378b0a 0xf4c30843c9879a 0xf435f4b8f8c26))) (q (q (w 0x2e4e2af85bc9723 0x19c433b82d90c7d 0xffc1fd841c972b 0x19c42c98674972f) (w 0x2e6617982b68b27 0x17f430284030ba9 0xfec2d845d58b0e 0x18cc5c64b9b8806)) (q (w 0x2e764b98670971b 0x2e7e1ae83750485 0x183a5d0cb7d0ad9 0x101c5864ba38856) (w 0xd625c9c55f1726 0x2e9e1ae8ba593da 0x2ea61e883d71279 0x2eae39682a505f9)))) (q (q (q (w 0x8fc5d6c14706b1 0x2ec6544854e975f 0x2ab25d9c0811541 0xe8c2564bb581ce) (w 0x2ee62e785fc976f 0x16642b14bbb885e 0x2ef62ec893d161a 0x48409180b3019d)) (q (w 0x2efe1ba81d68167 0x2825e0c1b50325 0x178c3514bc384ce 0x2f1e2ed85bc978b) (w 0x14da5e4c59d0731 0xe625e5c50b096e 0x235226cc4e109b2 0x183a270c4990816))) (q (q (w 0x8340eb48d58bb6 0x17841ba86a8979b 0x192c1b886a6979f 0x1fe44e7862297a3) (w 0x2f562c2857097a7 0x652175c2eb0ca9 0xdec3544bd78332 0xb40904bd98bc2)) (q (w 0x2f76544893c97b7 0x13ca59dc4751675 0x2eda5efc53b12a6 0x2a2446a4be188f2) (w 0x2f8e3fe8be091ab 0x185a5f2c5030e85 0x17c04d4be7852e 0x2fa62f286a48137)))))))) (q (q (q (q (q (q (q (w 0x2d52211c3df0845 0x97c1204b5586d2 0x2fb62ab856c97d7 0xf7c2144bef8736) (w 0x26043a983ea97e3 0x18a416986408ea7 0x19241cc4bf38c46 0x2d6e2608b5a97eb)) (q (w 0x14f25bacb750731 0x47a5fbc4450356 0x2fe61dc801d0032 0x12bc25680150755) (w 0xe642ef879a8757 0x2ea454984e297f7 0xfb45e34bfd8bb2 0x23ae475853a978f))) (q (q (w 0x148a5ffcac30b61 0xf342134c01872a 0x30161cd856c9807 0x2382603c40714b1) (w 0x102430748e187da 0x27be22589ee9813 0x2ea4605ca930731 0xf2c4834c0d8bb2)) (q (w 0xe4c1cb84e2981f 0x10a402881929823 0x30560748ab69827 0x2c8a3dec4090f79) (w 0x1ef45344c099812 0xb1e163835c8f7b 0x2c8e21383cd1645 0xada60bc459084d)))) (q (q (q (w 0xa94314471f8e3e 0x306e3a387d89833 0x30762fe87870a7d 0x10a260fc3c50ad9) (w 0x4fc0614c218766 0x2c16582853e9847 0x1e6a612c76b0fa1 0xe62613c3970bc6)) (q (w 0xe5c2f54c29881a 0x30b61d784269857 0x111429387870c09 0x30be23c84ae8f0f) (w 0x1812618c4790959 0x240433b4c338b0e 0x30d649483569203 0x249a61bc0f70321))) (q (q (w 0x12ca61cc63308f2 0xd1a61dc4ef1336 0x259c5fd4c3d8e72 0x1c8e391874c97f7) (w 0x31061698c3f856e 0x15442a784db12cd 0x311633d86a29887 0x311e1f287a30f1d)) (q (w 0xd1a624c6070d45 0x103c3074c4b8daa 0x1a143514c4d8732 0x29b2627c5e30c1e) (w 0x1b243ec4c518892 0x314e13286a48fb3 0xada473c58711cd 0x188c312847705e2))))) (q (q (q (q (w 0x1b1c3c9871d0ab2 0x1b3a178cb730d9a 0x2dca367c6af0c66 0xbc238ec63d0c76) (w 0xdac1b485910b1e 0x19d433888ed06da 0x18cc34b8b8d0d26 0x25f43c087c90d5e)) (q (w 0xbc63c288e30f06 0xb2a1b6c13109e1 0x8e41ac4c558cb2 0x316611d835c98af) (w 0x1a6262dc04f0011 0x16445b94c5d86d2 0x8fc1ae458f8b1e 0x317e042886c96e7))) (q (q (w 0x318628c85150731 0x10042eb4c638a92 0xd6416e835c98cb 0x31a6319862298cf) (w 0x21b2635c4ff1589 0xa5413f4c6d80ea 0x31c611d835898df 0x8ec4c9860b04fd)) (q (w 0x15e4306828098e7 0x287c0fb82828af3 0x31de16e86a698eb 0x267661884791339) (w 0x2a7a63cc01f0505 0xfcc2124c7b8c32 0x135446a8a6c98fb 0x31fe14a828091ab)))) (q (q (q (w 0x32060a181b70325 0x320e2b0862f0cc9 0x13ba4eac76313a9 0x13fc4a9c53b12a6) (w 0x11e458e8be0990b 0x13d44cd84ac963b 0x16fc20483f0990f 0x306c5ca4c898b86)) (q (w 0x322e14a89c09837 0x2582646c4570a9d 0x101c5374c8f923e 0x25e2537c425084e) (w 0x16040fb4c918cb6 0x5cc05a81769927 0x98413286a8992b 0x326610581f6992f))) (q (q (w 0x9f264dc6690d25 0x2fc1aa4c9d83d2 0x9843094c9f86b2 0x5c413380669943) (w 0x23f45d0406782de 0x328e228841e9743 0x26fa652c7cb0c45 0x22d2653c1d1051e)) (q (w 0xb741bf4ca98ee2 0x22656c2611957 0x173434a4caf8176 0x32ce11c8ba69963) (w 0x63a65ac1ed13d5 0x26541a24cb78282 0x170c5f585bc932b 0x32e61e7811a97d7)))))) (q (q (q (q (q (w 0x189a65dc39b0ae5 0x17142e04cbd8562 0x16142b74cbf87be 0x330e4ef86269983) (w 0xbea662c71b04f1 0x1dc4084cc78562 0x16dc3d587969993 0x1a7c17547978ae6)) (q (w 0x332e13485ee85d7 0xd5a666c6330ce5 0x1c07e4b9f973e 0x27940cb4ccf8006) (w 0x1fc63f8869499a3 0x2c8a515c3af1455 0x11441dc4b2388a2 0x3356079819699a7))) (q (q (w 0xd0a55dc42b1575 0xa9e1c082a706c6 0x15342a8851502a1 0x3366078800899af) (w 0x111e37f875f088d 0x16ca2f4c5e90d51 0x310a37fc2230aae 0x29ba3afc96318a2)) (q (w 0xf341dc4a6f8932 0x33762e3869499b7 0xa0a66fc3cb0771 0x155c31245818b02) (w 0x338e2ce860e99c3 0x33962df84090b85 0x201603b80851009 0x20144298073101d)))) (q (q (q (w 0x203e1da8020900b 0x30724c8c99110d5 0x12ba60ec6bd086e 0x6944064ce781d2) (w 0x642674c88f10a2 0x49c41e4ceb8286 0x16fa676c87d10a6 0x5942944cef8bba)) (q (w 0x2232678c5490aa2 0x332c1ac4cf3886e 0x1ac2665cce50b7e 0x2144284a319462) (w 0x9dc4774cf5911a 0x9de1d187950ae2 0x1abc27f8af509e5 0x33de364870a95eb))) (q (q (w 0x12fc5624cf98452 0x33f623c8ac499f7 0xa0a67fc14b06b1 0x127c3294d0183da) (w 0x34163548d038d4a 0x1fc635787f10ce5 0x1c0c683c22f03ad 0x21ec4d883250652)) (q (w 0x2252381c92312ea 0x161c3f84d09926e 0xc1c13e47f18b8e 0x341c0eb870304c2) (w 0x248c192832910f6 0x2252381c9751362 0x225c31987f1137e 0x22641af88910cc2))))) (q (q (q (q (w 0xca40eb826904c2 0xa023f8c2e3062a 0xcd41068d0b840e 0x1fc617187f11322) (w 0x2644686ca1d03ad 0xb8c3f8832d0662 0x264468382828fe3 0x343e435838110f6)) (q (w 0x344610682811321 0x344e0768149032d 0x2bd268ac91f0e05 0x225a68bc3e50872) (w 0x12fc4ce8ac515b6 0x45444780210736 0x142468a81990376 0x1abc09281431076))) (q (q (w 0x3c417385ab0ac2 0x343c16d832f1132 0xe0443d87031a22 0x24078819710d6) (w 0x21ec38182830472 0x344c4c8886b0702 0x1c0c435838110f6 0x2b6e1618356822b)) (q (w 0x1b3a687c25f137d 0x223c1b4850f097e 0x288c43146cf9076 0x345643d83831a23) (w 0x11e42848b430c45 0x49468a81431076 0x6ec367887a9687 0x2d0c0c883570366)))) (q (q (q (w 0x198444b86330aae 0x226418280f30b56 0x1c0c18a8115065a 0x223208ac7f11122) (w 0x203444789d11a2e 0x6e40dd81251076 0x247c0cb81990366 0x7c07880030b56)) (q (w 0x81c38181f70d9f 0x23ac33a47f1822a 0x45418387f091d7 0x1fc60d58d16822b) (w 0x29d25a1ca1d06b1 0xcd41c082db05c6 0xc0c19a4a7590d6 0x2612181c20705b6))) (q (q (w 0x264443581f10702 0x26341c1887a930b 0x7ce0f781f310c6 0x7c41c0898d10f5) (w 0x7ce0f9899110d6 0x7cc4c2810f032d 0x7cc66a8703022a 0x225a4c2c1150e06)) (q (w 0x13c423c8cd58cbe 0x494287878112a2 0x248443d4d15832e 0x29ec4c689eb1a33) (w 0x345429e4d1b9396 0x22340cb8d1b0856 0x345628785ab0d5e 0x34540cb81251a2d))))))) (q (q (q (q (q (q (w 0x20ec0cc81b9101a 0x43c0dd888f0366 0x4564c281150e06 0xa0c1c0823910f5) (w 0x3b44c8886b0012 0x4540ca80f301e2 0xd5208ac703130a 0x284c18285bf04d2)) (q (w 0xca419281d7046e 0x2644431838310f6 0x22424c2c1151126 0x346e32f8d158746) (w 0x8cc50e835910f5 0xcc443581d70702 0x1c0a68ec32d065e 0xc944354d1f832e))) (q (q (w 0x348643d81d70702 0xa0411d8233041a 0x14242794d238506 0x1e7409f87791076) (w 0xf7c028856f0012 0x16fc2e085870aaa 0x75c1478265112a 0x454449832503da)) (q (w 0x224410381d9024a 0x9ec3818d1f03e6 0xd5443d4d1f930a 0xcd41c082e31a4b) (w 0x261413d8d1f10d6 0x347e1818899040e 0x348611d82331a41 0x994693ca0f0b7d)))) (q (q (q (w 0x9fc68f832f03ae 0x224c69182071a42 0x2d2a4c2c985022a 0x347453a4d1f88f2) (w 0x21ec103898d1a3b 0x264443583811a46 0x224c4c280f301e2 0x347208ac703022a)) (q (w 0xb2a4c2cd23040e 0x9941aa86a50c86 0x347619781d706ea 0xcd4694c2e306a9) (w 0x26140a48d1d0606 0x1c0c435838110f6 0x348413f81151136 0x348c1838d23040e))) (q (q (w 0x834103827c8607 0x17846818bce930b 0xd541628d0386ea 0x21ec0eb823706ea) (w 0xe0c192832d0652 0x226c18188631322 0x19843294303822a 0xcb435486a5093e)) (q (w 0x75c08a889b06ea 0xd5268ec3250652 0xdd468e825f060a 0xca40eb81151136) (w 0x1e542b74305864a 0xc0c51181969a3b 0xe0c431870301e6 0xc16183830510f6))))) (q (q (q (q (w 0x33ee357847919f5 0xb8c1ab8899024a 0xe0443d82db065e 0x13fc0cc830510d6) (w 0x6cc41d81bb111e 0x8346834d218e06 0x2732691c2830502 0x75c6838d2b86ea)) (q (w 0x3484696cd23040e 0x21ac1c0887b1322 0x225c08a889b060a 0x29d448f898c9a43) (w 0x21ec38181d3065e 0x3484182886b0702 0x264408a889b1a5a 0xc14435838110f6))) (q (q (w 0x190c629827e9a43 0x75c19a8d0706ea 0x31f219acd23040e 0x1a94446840f0e7e) (w 0x20344478d170d4e 0x65456681990376 0x3c441d86cf0502 0x8e4092898d0286)) (q (w 0xcbc171835514ea 0x74c0ea82db05ce 0x224c3818d21066a 0xe0443d89910606) (w 0x45444d830510d6 0xc0e51c8652822b 0xc16141823313d5 0x16fa19ac5e5194d)))) (q (q (q (w 0x2d0a367c2330bc2 0xb6c6944703845e 0xc0e18186509473 0x194621c84451145) (w 0x212e27e84ff1095 0x21f44058d171071 0x4940a58a759106 0x4940a48a749687)) (q (w 0x21fa53acb430012 0x6ec0ca4b43931a 0x2c4e1f28b1298a7 0x1852635c6af18d5) (w 0xe044354d179512 0x20e2694c87b1a43 0x1842696c87f09fe 0x1e4c2ad4d2f8bb2))) (q (q (w 0xf9420e4d318d9a 0x34d651181929a67 0x229269bccaf032d 0x1abc61c4a3d947a) (w 0x190c3524c39898e 0x34ee1d1886c9a73 0x21c23b3c767185d 0x247c4114d3d8aae)) (q (w 0x17ae20785ea9a7f 0xa0a6a0c1e70501 0x34fc4914d4383e2 0x351601680a29a7f) (w 0x34fe4918d3f1481 0x32226a3c1490325 0x1e3c4484c898476 0x22642a8865b0856)))))) (q (q (q (q (q (w 0x352669f84b5098e 0x30bc6a5cd1b112d 0x35244474d4d8962 0x1d6c4b68d4d0982) (w 0x34fc27987770eea 0x153a6a4c3e5024a 0x226c44786a90e7e 0x352427b850909fe)) (q (w 0xa0c446822f069e 0x7400d89d10502 0x3742d5814b032a 0x34fe4c8886b1a7e) (w 0x244c6a4c01b0329 0x20ec0048d3f1126 0x64c0a58a971322 0x353600d89129a7f))) (q (q (w 0x34fa641c65f1905 0xe542944d3f9a8e 0x212c4e14d478726 0x2a466a38a909387) (w 0x1a9a6a7c5c710b1 0xb9c2f5c6a50bd6 0x354e0f882809aa3 0xe6269fcd3f1245)) (q (w 0xa0222ec45d08c6 0xa3c0eb4d558036 0x259c2914d578526 0x356624f8b850816) (w 0x1fba6adc23319dd 0x94c0ff82d507fe 0x17fc34a86930bfa 0x83430847ef8d6a)))) (q (q (q (w 0x357e21b853c9abb 0x10726b0c5870bfd 0x2e626b1c4ad12ee 0x28225ccc2d10152) (w 0x1aa25bcc5d916f2 0x18426acc6a51ab2 0xdc43524d658b2e 0x2a242a44d678c96)) (q (w 0x35ae2ec86a49ad3 0x13ca6b6c64b0d45 0x11941cc4d6f87ca 0x3296652856c9ae3) (w 0x16a26b9c3790d4d 0x88c2d94d7587ae 0x249e26389269aef 0x5526bcc4f70d51))) (q (q (w 0x115c2124d7b80a2 0x255e4ab888e9afb 0x13fc59986e50a71 0x1ab2372c4c10d5e) (w 0x1fea6bfcb8506f6 0x30ea47fc55711fe 0x4c459a4d8188f2 0x45408e43838706)) (q (w 0x21dc263881e966b 0x208c26388989b07 0x361e23c836c9b0b 0x36146c4c65d10d5) (w 0xf4c2d443818702 0x12fc26388269b17 0x20bc26088b29b1b 0xf944624d8f9b1a))))) (q (q (q (q (w 0x364e3df85fc9b23 0x22626cac1e503ad 0x223c6cbc65d097e 0x314a6ccc3391a52) (w 0xce46cc8d2901e6 0x9fa1c0c9750702 0x2ae44a74d99847a 0x119c4024d9b8726)) (q (w 0x3094314480588aa 0xa02612c479185e 0x2c8a105c2110416 0xfcc46b4b238726) (w 0xe8c55a4d9d8726 0x36864c681969b3f 0xd5c1ac8239195d 0x1c3638687549b47))) (q (q (w 0x1d5643a843710d9 0x1b2a6d2c0c90245 0x20226d3c74d00f2 0x19341cc4c6d98da) (w 0x13641978da49b53 0x1cfe132873e9b4b 0x324a175c49f05d5 0x198c6484c93803e)) (q (w 0x295635a8a549923 0x1cea6d5c45119c5 0x1ad4521473b8d66 0x36b60788acc9487) (w 0x2a02599c19b1665 0x1af46af4daf87a2 0x340e0ea8d029abf 0x240a372c19b0dc9)))) (q (q (q (w 0x1acc55149038d72 0x2e0635e8b809547 0x2f2a582c6bb1609 0x1ad45dd4bcb8d6e) (w 0x2e3635c8b8c9777 0x2ef2659c0071965 0x1ae42ea4bbd8726 0x1b1436d80888bab)) (q (w 0x15f431685629b63 0x36ce02883f28c5b 0x31aa6dac2951a2d 0x4c467e4db788f2) (w 0x15ba67ec3810d5e 0xc5984db98aae 0x32626ddc1971663 0x206264cc01f0af6))) (q (q (w 0x20f26dec8a90872 0x9126dfc8030872 0x37062dc805304be 0xa022f6c3930bd9) (w 0xc440cb4d959b2a 0x37161d185709b87 0xfc26e3c0c1032d 0x31c6114dc9880a)) (q (w 0x31c68f883a818f 0x75c2ec889b0c66 0x1abc0f2830d137e 0x356c331897501ee) (w 0x225c19c8d191426 0x348432e88990cc2 0x371c19c8d190502 0x31e690897501ee))))))))) (q (q (q (q (q (q (q (q (w 0x9fc0f28d0f0489 0x3464331865d0502 0x31c69080070672 0x308e0cb8974818f) (w 0x343e2128cd30851 0x2402783111845 0x31c140827f03da 0x31e69083391a32)) (q (w 0x308e33080bf0599 0x347e45483a3117d 0x371e0e9866303e9 0x30da2f6c5ed0b4d) (w 0x36741dc4dcb827e 0x8cc6e7c9d11b9b 0x14c3604dd183ae 0x33f627f8cfc9ba7))) (q (q (w 0x226a6eac65d1a41 0x128c318864d1696 0x1abc3f285470a8a 0xe6c1ef8c869697) (w 0x22345a58427084a 0x11e40cc8c6b111e 0xe046908661112e 0xe8c4d48be09697)) (q (w 0x6545a58dd09353 0x7b40f2866312ea 0x223419c8d191a42 0x2d409f80c11076) (w 0x26a413f804f0012 0x4941c081d903da 0x225c4ba83391a32 0x198c44885870cc2)))) (q (q (q (w 0x226406388951a42 0xce468c82811baa 0x37460d4883a9353 0x3e407b8a5d0011) (w 0x34644ba8d211352 0xe8c52249a98672 0x22442c389ab0736 0x9fc0ec81ef00a6)) (q (w 0x3e407b80090502 0x25d4690838101a2 0x225444c83391a32 0x26a40cb8dd5018e) (w 0x275425840c792ea 0x26a635783a30b0e 0x275621b86af1b3d 0xc8637c872f0641))) (q (q (w 0x1cbe45f858711a1 0x642522c6611a41 0x14c1204d9f81e6 0x34826eac5bf0b7a) (w 0xaf41894dd78cc6 0x37661d08aa0857b 0x2f7a6edc3df0841 0x33f441d4bdf89fe)) (q (w 0x25d40ca8199036a 0x27946908661112e 0x65a67ec9751a42 0x377653d80531306) (w 0x2034446842519fa 0x33f64908d2112ea 0x33f26eecddd0849 0x33f62158445086e))))) (q (q (q (q (w 0x27401a83d90aa1 0x223421d880d0522 0x14402480f3084a 0xc2158193032a) (w 0x377e32e8898806b 0x22440ec89ab0b0e 0x65c4d6828301a2 0x109453d839b00a6)) (q (w 0x203421d888d084e 0xe044478035037a 0x33f421580c71a42 0x11e464340359242) (w 0x83416683129357 0x6540de82a303a6 0x240f680f9060a 0xf7c09289aa9bc3))) (q (q (w 0x109c21281970736 0x24b4406843b111a 0x223c44b8de101ee 0xe0419c8661006a) (w 0x17c449080c71a42 0xd64ba8cfd0856 0x17ba67ec3690e75 0x34d26f0c5bf19ca)) (q (w 0x23326f1c1950622 0x22466c8bb0b0e 0x378c07b80f913ee 0x378e50981950326) (w 0x6f46f2c53f111d 0x1f1c4a68de30332 0x226415185870c0a 0x1abc0e981d51122)))) (q (q (q (w 0x31c14283810672 0x25d401a85f11242 0x379e690865d0cc6 0x1a9a6c3c4f71b0d) (w 0x20ec6c38c9706fa 0x223c31981b71136 0x2534471853f11da 0x1efc3e387c112a2)) (q (w 0x225c44c85870c0a 0xe0419c86af1122 0x25d401a80c7050a 0x348432e86610cc6) (w 0xce46f18de70332 0x1f064ba89211a42 0x1abc44888e71131 0xd406382850702))) (q (q (w 0xd6690865d0cc6 0x1f1e0f680f90625 0xd63e086310069 0x1f0600183ef0d81) (w 0x13d2473cc2f1161 0xf942db4c9787ca 0x244f282bc9bcf 0x75c2e1827b047a)) (q (w 0x34840638293051e 0x158c01a88951242 0x379a15ecdd7148a 0x15cc0ec82830432) (w 0x12c43b488fd0f5e 0x155c1d189210702 0x224c4f88dd71122 0x22345228897057a)))))) (q (q (q (q (q (w 0x375c01a88951a1e 0xaf41848196857b 0x14c4c142bd9a42 0x348415e819713ca) (w 0x66457a42bd9242 0x223c09f81951076 0x10ac22a800913ca 0x10a421383df00a2)) (q (w 0x49401a88951a42 0x375c6694309857a 0xc261848035112a 0x20ea5efc6af17bd) (w 0x2d409f81951696 0x29ec00489e50182 0x75c690888d0612 0xd444a8293051e))) (q (q (w 0xaf409280c71242 0xc265bc889a8183 0xf9427b85091126 0x75c1c089ab133a) (w 0xd444a8293051e 0x225a1c0c0c71242 0xe8c1c089ab8cc2 0x3484004813f1076)) (q (w 0xaf40928dd71122 0xe8c1c04b4b8182 0x50441d8a45112e 0x4946eb88911696) (w 0x226a060c0c1057a 0x2de44478cfb09fa 0x4940cc8165036e 0x65c44b889902a6)))) (q (q (q (w 0x27ac330865d1bc6 0xc00281ed01f2 0xa3c14981d70182 0x31c6908339112a) (w 0xd64ba80351242 0x532060c22f126d 0x8cc13e40c78172 0x1a62088068857b)) (q (w 0xd5a1c0c14506ad 0xc7c47d44118172 0x2e40fa8312863f 0x179435448fb800a) (w 0x17941818be89243 0x4a42848b40926f 0x196032826c92eb 0x231a522c2bb03ad))) (q (q (w 0x1a225a0c8cb0c66 0x28042144b4b8b0a 0xd64028814c9403 0x327c62a4cd3993e) (w 0x151c2124c5586aa 0x375e50086c09a43 0x21ca6f1c5870ce5 0x37a62e285c71326)) (q (w 0x29125fbc6af17ed 0x37ae1ae835906e6 0x37b61b782bb06a5 0xa026f7c2f10a75) (w 0x7546a84df183da 0x37ce2638c2e9aa3 0x17ac6828c2b0ca5 0x37b60a38dec9857))))) (q (q (q (q (w 0x2cf62848b3d0e75 0x2cf26fac371177d 0x9946824b3d88f2 0x9942df4df79856) (w 0x11e45a44df99bc2 0x37f60f282809bf7 0x10922f6c5ed0fe9 0x1fb439d4dff80a6)) (q (w 0x251439d4e018d66 0x115430a473b8a76 0x380e3fe8c2e928b 0x1a22702c3a310a5) (w 0xbf2175c2eb0a86 0xdc41ab45438562 0x382660384249c0f 0x327a557caaf0d4d))) (q (q (w 0x155c6fd4e0b845e 0x38361f2889c9bf7 0x77c6bb8a2905f5 0x28a615883870aae) (w 0x16541fe848d16bd 0x18a431283c10402 0x9e42b785730b6e 0x1c5c2ab82231452)) (q (w 0x277c39487af11fa 0x77c15882fb0e4a 0x25ec29c4725870e 0x14e606e84c1185e) (w 0x1b42032c24700c9 0x3f40cb46d183be 0x28a635d8b1692f7 0x2d7e35d84cf1549)))) (q (q (q (w 0x2002707c87f1042 0x23da708c1ab0352 0xd46634e138d76 0x4c409b8832998f) (w 0x208406c884e9c2b 0x3a406c881e909f 0x331666286b09c2f 0xbfa70cc4590c29)) (q (w 0xd43c44e1b81d2 0x387611d8a1e8f13 0x65a70fc1ed1225 0xabc1804e2181e2) (w 0x38966fc827e9c47 0x389e4ab864b134d 0x1482327c49b0c9d 0x1860b8816d00c2))) (q (q (w 0x652290c4791979 0x234c44a4cbd81da 0x38ae2e38d769c53 0x28404e820f0539) (w 0x25060dd8940841f 0x13ca19bc1d5066d 0x257c0c94c3d987a 0x10f621e8bb89c5b)) (q (w 0x15c25dcc9e50329 0x9246f04e2f9236 0x1434285874c9c63 0x2b462668ad08a17) (w 0x244a719c2bf06ad 0x29ec1ac4e3583b2 0x326e64d85369c6f 0x1b3618c83170d99))))))) (q (q (q (q (q (q (w 0x2271cc5f50d25 0x1640b64e3b828a 0x261e09f89869c7b 0x14f271fc7af0b65) (w 0xa8c5004e4189fa 0x390e01a88ee9403 0x10922e9c6fb0ba5 0x312c3584e458b72)) (q (w 0x391e1e484269897 0x39262ed83ed0b81 0xe62725c4570aa1 0x145422e4e4d981e) (w 0x2ae4727c5510a9a 0x6ec2a84e51965e 0x7c4e84e5388aa 0xa0c63a80031cab))) (q (q (w 0x1a642d784f29caf 0x396e0f482809cb3 0x390635a84451c81 0x2ae272ec0e50d7d) (w 0x166c6974e5f8892 0x39860a885489a5f 0xdb2607cc0f09c9 0x12343204e6389fe)) (q (w 0xcc42cf86889ccb 0x345e2ce8d169ccf 0x1532734c45d0aa5 0x652735cbb109aa) (w 0xd45124e6d836e 0x153c26b845c944b 0x190c3534e6f8a9a 0x39c615887888c87)))) (q (q (q (w 0x378a1b2c3650d8d 0xe6c5ea4e738d72 0x15cc1e0859497ab 0x103c1cc45958ade) (w 0xbea73ac6131382 0xc0273bc31903b6 0xc644ed4e798306 0x397606f8e5c9cf7)) (q (w 0x28c601a82231461 0x15424cac0351329 0x14640a88e7d94da 0x14645364e7f8a2a) (w 0x1562740c54f0aa2 0x27ba741c6c70e02 0x39943144e858c92 0x18dc3124e658c4a))) (q (q (w 0x3a1e3c881cf0ab2 0x3a2603f80790d91 0x184a745c6450d4d 0x119c2a74e8d8bb2) (w 0x119c5964e8f837a 0x3a4628d86a8965b 0x1b1a73ac4991ce9 0x259c2a64e939cba)) (q (w 0x3a5e0cc8b0e9d2b 0x3a6612d82650b81 0x184c30a85e71791 0x2f2622f8d708bcf) (w 0x1a926b8c2230685 0x18a274dc2e705c6 0x11945194e9d8aae 0x1eee3dd85d69d3f))))) (q (q (q (q (w 0x2e1a486c5871219 0x1eac2db4b879d3e 0x3a862ab8e9f8fee 0x2d42513c3e5144d) (w 0x29b42a64ea39b5e 0x39be0e28e6e9d4b 0x3a9e28a8a891d01 0xae2754c74f1135)) (q (w 0xdcc0eb490b9216 0x11e43134eab86de 0x2eb611c8bac9d5b 0x1d4a757c07310a1) (w 0x10e44534eb1808a 0x3ace29d853d097e 0x218a75ac59b1c31 0x7641388eb78502))) (q (q (w 0x2b44854eb9850a 0x3aee27e86969217 0x27d275ec28d04fd 0xb408f4ebf8746) (w 0x9a41308d64823f 0x12f42198ab49d83 0x33d44314ec3873a 0x3b1e1a5827e9d8b)) (q (w 0x3acc29d84bf102d 0x21246df89249d67 0x23446de89249d93 0x24967598ec90a1e) (w 0xbc628782f117ed 0xa025fbc4c11045 0x13f45a24eb3841a 0x167c14c8614968b)))) (q (q (q (w 0x317c4264ec988b2 0x292e525882298bf 0x3b2e70b80dd1039 0x2032766c4191119) (w 0x21442e4a6594ca 0x2144304ecf914a 0x1cc4064ed19152 0x1de425384f09da7)) (q (w 0xe642f186a89dab 0x1fc6d34ed7970a 0x13cc23f848907f2 0x2a944cc83c309e2) (w 0x4a427f87f7162e 0x347668e87808913 0x2b3a474c4bf11d1 0x369e55289171daa))) (q (q (w 0x2b3c3b584e9095d 0x23da76ac917154a 0xdd44904ed9886e 0x3b7627e88189db7) (w 0x1ed276fc4fd10c1 0x4dc6d34ee18d7e 0x24861bd89209b4f 0x2d92771c1330e85)) (q (w 0x2d9634986970802 0x2c5c4cc83f909e5 0x5ca772c4fb0fee 0x140a64ee780be) (w 0x29147034ee98006 0x2b4c0b94eeb83ae 0x3bb63a7887895a7 0x48a773c37b1dcd)))))) (q (q (q (q (q (w 0x32c0b740338066 0x32606481188247 0x2f6a0b7c3f91d61 0xa6475a4bdb8652) (w 0xe0616183808533 0x47408c83d91709 0x8dc2ee826c9d6b 0x1b7c09e4eef80be)) (q (w 0x15542b9413d8d8a 0x37160ef8dc48dbf 0x23da778c37903ad 0x18a2779c4bd0866) (w 0x1d3277ac2b108f2 0x3be627d8ef789f2 0x20ea77dc4fd1189 0x18cc5e94efd9286))) (q (q (w 0x1bb637683229dff 0x12c2780c4730e85 0x20ea6ecc4af1bb2 0x1cdc1a44f03833e) (w 0x20ea782c6af0c52 0x13fc55e4f0789fe 0x30bc0bd84f0957b 0xfa427a417b88f2)) (q (w 0x1a4a785c1351e13 0x96c0eb495d92ba 0x36e2787c2111e1b 0x2f8445b4f1183be) (w 0x21442b4f139142 0x111622288f69e2b 0x3b5278bc1a31045 0x229a76ac4c101b2)))) (q (q (q (w 0x222278cc825099e 0x133c4004f1b899e 0x14f478c8439102e 0x6b440148018a76) (w 0x234240dce111036 0x2a92708c831099e 0x208278cc52b1386 0x33b454e4f1b9e36)) (q (w 0x143c4544ced904a 0x13f46de4f1d907a 0x211278fc53f0a76 0x3842422c8cb0a1e) (w 0x200678f880109fa 0x19c25b6cb6d0ff1 0x1fe44718ad90bea 0x3c8e042889e9e43))) (q (q (w 0xffc47184911835 0x1fe42c389030882 0x3752792ce13154a 0x127c32a4dd58bb2) (w 0x232c55188c68cab 0x14fc21b8f1c9e4f 0x3c9c4644f1d8a76 0x3ca611f85c29e4f)) (q (w 0xb32795c5871201 0x1a346c94f2d85c2 0x161c4818b8111de 0x166c3fa4b81886e) (w 0x3cbe14381ce9b27 0x245c4a68f210a6d 0x14fc13b87808a6f 0x13f439d4277886e))))) (q (q (q (q (w 0x18cc27e85369e43 0x20c4417882b105a 0x27ee2c389fa8a6f 0x231c4608b4119c1) (w 0x22dc3198cdc9183 0x231e45c88bf1176 0x33764538075102d 0x2a92145c28b0f0d)) (q (w 0x23bc3c08f1d108a 0x21162e38ad88f0f 0x36fa670c65d1a09 0x2a9447b8dbd0a1e) (w 0x206422288ca9b7b 0x20663198902888b 0x22226dfc0510d81 0x101c6d94e0f9c1e))) (q (q (w 0x1a613580689b67 0x3b2a135c26f1c51 0xd41a24e2985de 0xd1e01a8346868b) (w 0xd0a1a4c0350691 0xd41c64343806a 0x1f1601a87c4871b 0x261a6a8c2e31aa1)) (q (w 0x6d459349878366 0x104605d84109d97 0x358221ec6b50879 0xa5c7774d618d72) (w 0x27ee35c89fa9ddf 0x24da541c5131505 0x5244f9493783aa 0x23ee05f88fa9e3b)))) (q (q (q (w 0x345a61ec0351879 0x6fc7284d17872a 0x2b9601a8ae49ca3 0x2d12368c3870da1) (w 0xd46254b458d6e 0x2d5601a8b549897 0x39e253ac03514e9 0x1aec64d438b8716)) (q (w 0x386e1c48e1a9937 0x2b422a1c0350a85 0xe1c73b4ad18d76 0xe261c48ae29cef) (w 0x3bba571c6b71d75 0xd46b84e7986e6 0x2a0e3228a829ae3 0x122246cc6b511b1))) (q (q (w 0x28f44764489833e 0x22e2451c8a3113e 0x29da460c8c91182 0x20ae41588c91682) (w 0xa2a51ec25f03ad 0x4c44214b418b0e 0x3aee2e388ac9087 0x2d364cc89df1699)) (q (w 0x273c33885690c45 0x13c44ce877511c6 0x161430b4eef88f2 0x381670288569e63) (w 0x155c2d982730add 0x3cce06c838484e7 0x1e543d4827311dd 0x9ce2e38d610f7e)))))))) (q (q (q (q (q (q (q (w 0x9ca79acecb0011 0x2c6427242738b0e 0x371c1894f378aa2 0x2a8c3974dc785ba) (w 0x270c700472f9202 0x3ce645988b1116a 0x153479dc4d71761 0x15445408f369e7b)) (q (w 0x3cfe2e38d609503 0x38ac498892f1a61 0x9a46f0492f8b8e 0x358447288ec9263) (w 0x34c6161800891cb 0x111655284fd0889 0x1c7a6f0c4bf10fd 0x1cbc466471f8002))) (q (q (w 0x347c47f472f9202 0x26fa466c8c5117e 0x233446745ed8bda 0x1cbe3978f26919b) (w 0x20a44208f3310ad 0x12fc45a4e2b9102 0x3c5678a889e9e4f 0x214a67ec50919f9)) (q (w 0x17144724ced99da 0x37ba472c6310d52 0x6942934def8a1e 0x3ec05c8da2834b) (w 0x20b42c38ccc9e67 0x237470888df0fbe 0x1cbe39788ef099e 0x3b2c4258767112d)))) (q (q (q (w 0x65c06881930332 0xa7c00489b10296 0xdfc0e9829c905b 0x62c1ae835704b6) (w 0x3ec1878a41036a 0x3b64451429d853e 0x8fc02988c10d82 0x1fdc4ef88ef0fbe)) (q (w 0x226c13988969147 0x23041af88c71126 0x51c4518df906b2 0x23bc3f582850ac6) (w 0x1e1a139c7f713be 0x228c1398cad1c6e 0x363c709842b0012 0x2142139c2a50a56))) (q (q (w 0x23760cc8f171482 0x2b5414e831304e6 0x14ac6c7882d10c6 0x10ac5b68ec484e7) (w 0x214214ec9b11c26 0x3dc14e882d9e2e 0x9cc161831301a2 0x9ce2958d8f15aa)) (q (w 0x224444a8b411019 0x20ea46fc863053b 0x225444d88971bde 0x26c446f8ecb15ab) (w 0x244d8814b15ce 0x14ac6c784449683 0x33367658f1896db 0x28c04f80590391))))) (q (q (q (q (w 0x82610481f48393 0x206644d8819112d 0xd64460835f118e 0x23bc3f585631996) (w 0x1e1a460c7f713be 0x228c460814714f6 0x7241048313054a 0x333470980fb0856)) (q (w 0x2d041398b6d0012 0x20320e4c52b1b1e 0x23740e44209835a 0x7440da837e8393) (w 0x7d446f835703a6 0x52461b83130332 0x9ce16189b101ee 0x7d41ab81d314ad))) (q (q (w 0x52461b8313036a 0x3b7a0fac2c301ee 0x363c55285371daa 0x9cc22281f50a56) (w 0x9ce0e4852b1b1e 0x6644168149186d 0x22520e4c1c904e6 0x3464139c8911032)) (q (w 0xdfc0da88de888b 0x2b6c61b82e30332 0xcdc4d88b410292 0x11140e483150e5e) (w 0xd4a0e4c52b1b1e 0xa8c185833786e6 0x8e44dd8a1f0506 0x65c0c981cd0296)))) (q (q (q (w 0x72429580090296 0x64c0da8ad486e7 0xdcc4c6852b1b1e 0xf7c4e3889286e7) (w 0x51c44686c11996 0x2b5411c80d913aa 0x224444a889b112e 0xdcc42880091046)) (q (w 0x7242b1852b1b1e 0x1f7c3b18b6a8393 0x223458288ed0856 0x3644ea85870c66) (w 0x224444a889b112e 0x3c740e443739046 0x14ac6c7837310a2 0x14ac6c782728393))) (q (q (w 0x111611d8e2486e7 0x72646e81c906e5 0x7241b9c03510f5 0x7262958d8f04e6) (w 0x14de43d803504e5 0x30da0e4c6610391 0x3734213472f836a 0x2c14576888c8f0f)) (q (w 0x9944e24819983a 0xfbc13f85c1084a 0x18cc5a248a3847a 0x219417888669183) (w 0xa74403883510d2 0x6440c6829d8366 0xa72178c9b10296 0xbc4004898903ea)))))) (q (q (q (q (q (w 0x2f5c4d880f3022a 0x20620fac9b101e6 0x171c47c83df0736 0x161c31989c70aae) (w 0x224444d88971126 0x3c744c78008853b 0x111414e42f181e6 0x72444a81f50ac6)) (q (w 0xa76617889683eb 0x18cc33887df0ec6 0x224444d88970b0e 0x7d474b88510302) (w 0x9cc6cb81c9112a 0x12fc29b86611b2e 0x3b2c78341818cc2 0x34407b80090ece))) (q (q (w 0x7240cb89b08393 0x26c44c6889711be 0x12fc4d8898d15ce 0x287c0eb41f58cc2) (w 0x241b883750472 0x9ce4c680f71b46 0x14de1ac83751dd5 0x20ec403c4ff0ecd)) (q (w 0x3441398f3306ee 0x14429b427391ba 0x20664468a1f0d82 0x263c42880d913aa) (w 0xc4a41ac8910472 0x341a432c1e51d66 0x20ea433c35d1c0e 0x4940a288699b6e)))) (q (q (q (w 0xb0c43288c790ce 0x237413988350012 0x8e440c42739046 0x344077800913aa) (w 0x155c68e48199122 0x170c27f88930a76 0x14dc0a380511076 0xa0c11c81d903ca)) (q (w 0x79446348358472 0x20d400482c30626 0x206608a88911032 0xddc5d683810011) (w 0x161c40c82728703 0x67c42848199122 0x365c13988191d2e 0x158c44b83811076))) (q (q (w 0x21ec0c081f50cc2 0x225a0fac895006a 0x20ec3308273900e 0x34407b80091d96) (w 0x20d676a88509033 0x161c145880d1032 0x218c41184cf1122 0x20646d088349033)) (q (w 0x122441d48199046 0x2062432c147106b 0x164569481991ba 0x9cc41d8377037e) (w 0x2e6c220874c84e7 0x2a9470987ab0c6a 0x224c2ab87f71206 0x39c44686cb0f82))))) (q (q (q (q (w 0x2034139827701c2 0x225c44885870516 0x20d2139c0090072 0x9cc161835706ee) (w 0xbc44288661112e 0x51441a427390c6 0x225c13988650012 0x218c17888510cc2)) (q (w 0x47e194811e84e7 0x9de29b82351dd5 0x30aa139cd9704e5 0xb140048baf046a) (w 0xd641ab82c30576 0x21440cf883b06ee 0x20ea162c1991b3e 0x2634428819f12b6))) (q (q (w 0x206413982c505e3 0x1aaa139c1f50302 0x122445d42c58b8a 0x2172244c8571082) (w 0x34c41ab45379c06 0x9ce13988949033 0xa2c40681c91e49 0x1a2c43188910b0e)) (q (w 0x7d40c0852b1b1e 0x214207dc00701f6 0x3ec079887b0dde 0x3ee13981f501a2) (w 0x1b2c0e4c4411ded 0x133c069853f0a76 0x164773820e8517 0x13dc27f883b037e)))) (q (q (q (w 0x12fc29f853b0856 0x203403f828b1046 0x23bc0398ee50f02 0x21ec42881370dde) (w 0x3b9a145c03910c6 0x274107802f170a 0x7d40cb828a906b 0x3ee0c0827301f6)) (q (w 0x11345c281230731 0x33d402c883508a6 0x20b4428819f1076 0x1efc4fd880d0326) (w 0x664431889111de 0x3ee0fa818101f6 0x14fa091c9f30011 0x1b2c25f8da70392))) (q (q (w 0x3b943c0807f00f2 0x21440e4c13711de 0x29443d88630246 0x3bc40b841238012) (w 0xb40178b851dce 0x17c1bd816c8517 0x464192832903ae 0x67c41d80c50516)) (q (w 0x20b4674885101de 0x240918199186e 0x9cc0fa81810a56 0x6fc08c40fb81f6) (w 0x2fbc4494123818a 0x10ac4468afd0842 0x161c7098f251db2 0x1a2c6cb87f90f32))))))) (q (q (q (q (q (q (w 0x20ea0b6c0511122 0x72427f8851027e 0x246cb8aa5014a 0x5b643d886302da) (w 0x20ec07981a91045 0x6a60cc8141032a 0x9840178b850d55 0x1714050809d041e)) (q (w 0x1efc4868d610856 0xa1c19041c991de 0xb6431881c90512 0x161c17789011206) (w 0x1efc4fd880d0202 0x365c448886311de 0x21440cf883b0332 0x5b402481a9105a))) (q (q (w 0x225c23c8e62833f 0x21ec09f86611076 0x48c01688fa8393 0x2e40e4882d029e) (w 0x7267818850829f 0xc544fd814f1019 0x245c48087bf0ef2 0x67c0048d9711de)) (q (w 0x218c448858702da 0x6040fa827301f6 0x186c25640fb912a 0x2234213839b15f6) (w 0x3c947098ed90856 0x1e6448b876b1206 0x1a2c4488d970ff2 0xd720a7c1f50302)))) (q (q (q (w 0x2a920b6c23b0586 0xe040e4419f9e0e 0x722107c8dd1d2e 0xb7c0cc81931c7a) (w 0xa72139c2cd05ba 0x155c44b429d897e 0x1f04446444d9126 0x15c42b783a3089a)) (q (w 0xa72229c31303b2 0x9cc229861b81a2 0x64c330852b19d2 0x1e6448b876b0332) (w 0x3cac18a85870ff2 0x24448820f097e 0x9ce1bb8818841f 0x3cac18a828b0245))) (q (q (w 0x14ac67480c5097e 0x30dc41680ef0392 0x60410788910332 0x3ee0a780fb03ea) (w 0x237474b81470391 0x344330829c841f 0x5da41ac9170ed6 0xb3416e82df1d6a)) (q (w 0x20b4003819908a6 0xc5441a86610392 0x1e642c384bf1e56 0x325c44644538ff2) (w 0x114c44848359126 0x126024820f0352 0x83e08e89e10231 0x24229c0b90329))))) (q (q (q (q (w 0x53c07d80490332 0x3bc2420c18103ea 0x2a4c353844d0bc2 0x7642718b850ade) (w 0x474016802f0cc2 0xc5431881230626 0x1fe43cc8f2b1206 0x33a441681990b0e)) (q (w 0x12fc44881c90a56 0x2405f80b9016a 0x60407d80491082 0x222016c14f03ea) (w 0x1d3436d8ef30886 0x3407086cb0d8a 0x226401688948093 0x225c4f88806805b))) (q (q (w 0x13f44a183528113 0x3446128767054a 0xce4360819700a6 0x10e41f28d6281f7) (w 0x155c07d888d1a2a 0x3b2c40684791122 0xf7c27e86d681f7 0x170c2e2835f1286)) (q (w 0xce411f85bf175e 0x48c07d88928247 0x11e425f80891076 0x30c2044c563112e) (w 0x6cc6cf40fb9236 0x214433080888247 0x12fc0948db68113 0x20ea0a7c8971076)))) (q (q (q (w 0x19840a7818191d2 0x1b2c1d08ef883eb 0x39c0708c310a76 0x224444b84bf185e) (w 0x1d0a221c94d0ed6 0x30c407380e10742 0x110c48b444d985e 0x1b160bc80391362)) (q (w 0x155c44d87d118d1 0x224c1c0844308f2 0xe43628891112e 0x1d3c76844438cc2) (w 0x5e44d88863097e 0x1b14149827e8d8b 0x1f046778ded03ae 0x7d4221823f13fa))) (q (q (w 0x19842b18089005a 0x14ec5a687828113 0x226c25f84790c66 0x371a0fac8971126) (w 0x11e464244438fc6 0xf7c362c8971076 0x1b6e1bf85d90b7a 0xd7c44b8f211285)) (q (w 0x97412184430db6 0x3dc6cb881906ba 0xb44d880090586 0x1d3a221c5630672) (w 0x30fa36dc89b1b2e 0x2f4c31483bd0c6e 0x155c23c84ad014a 0x3bec46788bf0012)))))) (q (q (q (q (q (w 0x384c3a784f909f6 0x273c48b876b154a 0x11e474e47678ff2 0x60413986da8fa3) (w 0x7d20c0c0890886 0x22320fac89b09fa 0x1b141ef83e51a1e 0x6040fa88930702)) (q (w 0x220facd97005a 0x12fc3b3416d82da 0x6040b681f48703 0x2a8c44d40898112) (w 0x19840444181912e 0x3a84482888c8113 0x224c5f08c310446 0x1dac448887b112e))) (q (q (w 0xdcc4318917097e 0x113442941f58112 0xef4550444397c2 0x22ec25884af0752) (w 0x2f646ea444d985e 0x1b6e46788470d8b 0x110c68f86c50911 0x65c57e86db1862)) (q (w 0x34425f85630072 0x13fc27d842b089a 0x384c3b584f709f2 0xe448b874f154a) (w 0xdcc0fa84bf10c6 0x110a244c02d0112 0x216442e88ff1236 0x13e402446c58072)))) (q (q (q (w 0xa0a36dcaa509f6 0x1b1422181d91bfe 0x9bc01c86db10ba 0x13ec27c89170ed6) (w 0x215a362c42b154a 0x3440cb86c50092 0x1dac27c84fb089a 0xe448b8aa51c26)) (q (w 0x2241b984bf04de 0x23d478f46c58912 0x27f463784bf0f82 0xdcc24486c5047a) (w 0x1984044802d0ac6 0x1b1657b83988913 0x31023b3c2931bf9 0x30c43148bd3077a))) (q (q (w 0x273c48b876b08f2 0x1bbc29b47e38ff2 0x110c78588528a6f 0x210623c8be11e26) (w 0x1b04423cf151d9e 0x7d633081f490cb 0x30c41cd84271a3d 0x1d3c3b5842b119e)) (q (w 0x22ee25f891711ee 0x37544fe825d126d 0x34642b188bb118f 0x7d601681f50112) (w 0x7d2467c9ef1c8d 0x155c3f141f58cc2 0x244438883014a 0x27cc42040a59102))))) (q (q (q (q (w 0x30c41cd84271122 0x13ec00488970856 0x23dc3b5877909f2 0x12fc1b98917154a) (w 0x22ea3f1c0890912 0x75a420c08906e6 0x13dc45dcb790ece 0xf7c443847912a6)) (q (w 0x23762b185d90b7a 0x27cc4a88b0310b9 0x14ec4a9878108f2 0x2446e88bb09ee) (w 0xcd42ec85bd07be 0x22425f87e31082 0x158c01681f50912 0xe5c22586c48113))) (q (q (w 0x226330808883eb 0x122614981e504f9 0x1f8e4fe825d1ba9 0x31da420cc571031) (w 0x27bc21348bb85c2 0x237e68a888c91bb 0x26c442584bf1549 0x3c62474c14b028e)) (q (w 0x240a481451362 0x2244748089097e 0x346425f8ea891d3 0x53c42848e991d2) (w 0x31bc3608dbd029f 0x144027814b028e 0x23e601688e90112 0x240a48145029d)))) (q (q (q (w 0x23e419c838111f7 0xe0625f808905de 0x1b041b9874f1199 0xa0c0ec80510702) (w 0x12fc044804f11d2 0x10ac3c388cc91d3 0x7641b988f70e9e 0xdcc0c083150626)) (q (w 0x23a400480b9017e 0x60625f80890702 0x27dc00481451e31 0x27dc47d84bf0ac6) (w 0x60604485630302 0x12fc0c083731d51 0x53e0a7819e8303 0x224004814b028e))) (q (q (w 0x5240a2814e8703 0x53e25f80890702 0x1e0421487951975 0x155c29d8a7503b2) (w 0x220c6968c6f0506 0xd468c8881110e 0x67c02780510a56 0x53c016808902a6)) (q (w 0x227a1c0c08912be 0x3c4c22184f507ca 0x211c36d444388f2 0x13e4360844310ba) (w 0xe46bd8125089a 0x1de43b5808902aa 0x2a9447b83ff122e 0x12fc0a7838106e6)))))))))) (q (q (q (q (q (q (w 0x221c6db883882ab 0x49409f819f006a 0x53c0448155097e 0x122c1f98864833f) (w 0xe6c1dc84ad0726 0xdcc48b87790ed6 0x13e4423438187fe 0xffc48b87790ed6)) (q (w 0x2a944318381084e 0x12fc47b842b000e 0x53c0cf837302aa 0x225c5f1888c8703) (w 0x3c24221444d9122 0x122221c4791e26 0x110c42e88a500f6 0x13e405285370f0e))) (q (q (w 0x10ac48b87790ed6 0x9bc55288f707fe 0x1c09282ef0702 0x5540cf8373097e) (w 0xc4a024c14f0112 0x26fc13d81d71d36 0x2405f80b90ece 0x27f446389f7194e)) (q (w 0x158c04480490bb2 0x1260a7802d0302 0x225a044ca7b0011 0x224c448887b0dfe) (w 0x1263308048814b 0x2d3a0a7cae71361 0x113422c809d005e 0x20b467481c900b2)))) (q (q (q (w 0x664295861b0322 0x240a787f912da 0x53e02484bf005a 0x109c1dc83cb1971) (w 0x31425f844d08b2 0x33a40e489b101de 0x14ac0a78c37105a 0x53e0248199005a)) (q (w 0xd7c44b88c11135 0x14ac674819900c2 0x6a400440618392 0x1240aac19908a6) (w 0x2d408d4181829e 0x241dc83cb079e 0x34422c8dbf084e 0x66414e84bf089a))) (q (q (w 0x25b42958ce9105a 0x53c0c089b10ff2 0x53e3308049005a 0x22340c0c5571bcd) (w 0x6a644b8893033f 0x11643fb87ab0cc2 0x86411c80a106e6 0x66463780591b32)) (q (w 0x33a414a88910392 0x12541cc40598a56 0x3bc59a8c8b1822 0x226c2ab8efe8143) (w 0x11bc05088971126 0x5b416182730186 0x22442958ce90332 0x20b400480c501de))))) (q (q (q (q (w 0x1ffc33840a18392 0xd8c1b383fd097e 0x18cc7008ac115b2 0x18444d848709fa) (w 0x214443d8137112e 0x1fdc4cc88ef0fbe 0x11643c3406186e6 0x12fc08d844d17fa)) (q (w 0x14ac67481990516 0x20b400480c501de 0x18457383730392 0x7244168009018a) (w 0x2b9c44880590142 0x1660168049029e 0x162030c4591235 0x6ac40640598cc2))) (q (q (w 0xbc1dc40a19076 0x113422c84270146 0x33a414a882d0332 0x12fc33083730a56) (w 0x12402c815505e2 0x2264024c02d029e 0x53e23e8f0080b3 0x109c04e83cf169d)) (q (w 0x7d41f9415588b2 0xa2e07c819684e7 0x2e7a14ec8e50d4d 0xc3c1ae43638586) (w 0xe0611d886286e7 0x16fa1e7c7371449 0xc545a544438702 0x11245418150889b)))) (q (q (q (w 0x14de66985c288a7 0x65a30dc91f0011 0x171c2da46db999e 0x1cde0dd854c8dff) (w 0xd723c3c23918e9 0x292c435483993da 0x1ae435988ca908f 0x171c35a8b1290cb)) (q (w 0x20ec449888d1136 0x1ad44644883912a 0x4dc27848a58d66 0x232e55b87731183) (w 0x2032466ca2f1add 0x66c42848e5852a 0x20320cdc83b1046 0x23e642888e980ea))) (q (q (w 0x102c3f448fb911a 0x102c2078a688fd3 0x101c74c87e8920b 0x243635a88948fd3) (w 0x234248dcd4f10b5 0x3aec457486590ca 0x27162e38a2692bf 0x23c24e3c3e50ee1)) (q (w 0x268c44a48f188c6 0x211c48c886a9347 0x7260e4888e93ab 0x30024f0c5d9171d) (w 0x10dc42d49f18726 0x1af444a4a2790a6 0x267e4cf889a945f 0x341a432c8a510c9)))))) (w 0x7446c948a58582 0x14af 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(22,74962256289190918019350625),(25,4381495706021261492624337325392006),(26,516155),(36,74961887142613322904313953),(44,9150620989088540393569),(48,132505043869767),(49,9334975834338937225364),(50,321265438430319699119964784956359499186314),(51,544755278406032920444406988938),(52,130302598029450),(68,936862532349608070),(77,6494033124652764766344),(80,85771571437601),(82,109416715953224384858914863),(89,534854176828936409132123234440),(96,132503701938349),(99,711654513434615946),(100,55617266144289887205113992),(125,1540345435662475352),(127,819742004003135622),(138,12416393279),(143,65288746528713412862705809),(145,824246153520562329),(158,17530531315172179787726854),(167,4243124977508542398470),(168,123709286916303),(170,72846267066388407697637515),(179,121508115734677),(182,71031291808897980798419078),(183,32039633637626512138633243),(189,104584701487576381533724703),(192,13355960682153647923242),(198,716157013416132753),(205,86871888822305),(207,13356370514118053781546),(210,12987016787981636984849),(212,13356532709132224749610),(228,123155906789409),(231,222104838832168),(249,1040423333815083071),(250,76473708761179823164465352),(254,891425031574052344718489616454),(260,79171347030041),(261,15637799081),(263,455612715245090992391564951686),(270,32340684347767820887670790),(280,96768768712843),(300,128452353101016640017219596),(309,131951059410991),(313,5132063720829772909824635760607370),(315,9334894775043940892811),(325,100615985512583),(332,1085494517682217105),(334,626464157735001993102588837936),(335,131953275027600),(336,128650578813027),(339,11585118260682304167978),(350,1058442681200779430),(354,1139544860908814445),(355,1094477525197996179),(373,616567288136508743590943850657),(376,842258351462817825),(385,9150688575525389566132),(386,837765749569536138),(388,1085496717577986172),(399,299606879753503323454850826265),(400,2103172047373022330904),(410,9335169526511208620205),(411,6899884019420209848474),(416,7505387856700126030729720984199195),(417,1414163272303001642),(418,1414163272303001626),(419,1414163272302936090),(420,1414162721943142426),(433,626468388938756412872705859722),(434,14314948153214964662301),(438,1558296054108479517),(441,842273747041992855),(448,129205167022126),(449,4722780854721253335069),(450,10551803340134145040406),(452,1396146674501828639),(453,93693780387187691532574747),(454,1751934893287653406),(456,220457719136328),(469,103375185313602399072010312),(484,132506990485703),(487,13688002049638943612954),(520,103366643605651),(529,114363101438023),(542,13577366650333038387277),(545,1062978719843835950),(546,9298240006267967332527),(547,33853465102418673280843848),(550,1121530462130217017),(553,76473524289237686672826575),(558,123709286916241),(580,1085468127255675049),(585,124523639479311455545344020),(620,136903761952921),(624,14832836817),(645,1837537373954220104),(656,1666395641519497271),(658,138553499295900),(659,12987016787981636993041),(667,71032730677460326423969948),(668,34760196396646038300262425),(673,11437499272096421175318),(700,1085495618804785327),(704,127006949105834),(711,37783396483989687744757812),(713,7627077366491404415415201427030088),(714,891425031574052344718489354278),(745,33853944816841031007174696),(746,61147003124512628533347499552801423432),(755,9187564032779745624237),(756,1139531665762648237),(757,9335151511563211866284),(758,623996742093032377854448730280),(781,720663361822539914),(790,15235178663),(801,1139547611231649980),(807,1135043461982863577),(808,1080977166776803345),(810,1135041812513923252),(811,136355885326525),(856,28992077886),(863,213856219643910),(864,126457730384006),(865,216055242899462),(866,76473708761179823500034248),(867,213308745809960),(868,222652312666118),(869,224851335921670),(870,1842038771873669164),(871,1139539913509036205),(872,31435871654542306642878486),(873,3514655),(874,3547451),(875,38690238400125903772926012),(877,819742553691848843),(878,3547417),(879,1612413468081176614),(880,3416349),(881,3547421),(882,4759696864163464978457),(886,4427475311459307946008),(887,4722645738484282941462),(892,216057524879400),(893,218256548134952),(894,220455571390504),(895,13356005721448724906026),(896,3187043),(897,102816082665626),(899,3186987),(902,2711851),(903,3187015),(904,3383599),(907,3481903),(909,3547439),(910,37783396502006285545832488),(911,17531416866987303042629638),(913,168780672630856),(914,2434173912501107104681488659439663),(915,3449143),(918,3547447),(919,6752224489640446550161),(921,3121467),(922,3416379),(923,1013430876934234265),(924,2842939),(925,2596457950851484390713205973286944),(926,218258695880776),(927,130307833077937),(928,3285347),(929,3099395317538511470598),(930,3285353),(931,222656742391880),(932,1585355587641417808),(933,111227595520068409375907920),(934,224306009833544),(935,563003285641347104),(936,30830486416546749686562822),(937,32039633624114613744893962),(938,8855364996965891448886),(941,3481935),(942,3514703),(943,1139547610023583904),(944,222659225526348),(945,3383639),(947,132503433502889),(949,3514711),(952,13356005721448725102666),(953,2842911),(956,3514715),(959,15534036556192999325727),(963,8486344547104015343750),(964,576493741612089370),(966,4722735818725717950495),(967,1504261106326700111),(970,3383655),(971,32342566145363964701524006),(972,3449191),(973,9335169527061367455956),(977,184174372339786),(980,3383659),(981,3416427),(983,3481963),(988,200666509836360),(989,37480832969660159670714408),(990,623996742093032377856596467912),(992,129208052998283),(993,3481969),(994,1414199006430904349),(995,6789226075725204021383),(996,3383667),(997,3039591),(998,35063092006408789468790858),(1000,1666395091227172914),(1004,205060126621702),(1006,23287824446),(1009,76473450479738993235148974),(1010,123709286916174),(1011,4722848418612812308542),(1012,1085496717645291693),(1014,25569525822),(1015,63145794036037720617211347521329856569),(1016,32342344698860637201317905),(1017,4722803382616941264958),(1018,9298244509318241452204),(1019,27918336062),(1020,28186771518),(1021,28455206974),(1022,23019388990),(1023,36573880323514957748928556),(1024,7140032177226189380179675566579744),(1026,1085491219281461295),(1027,38689869415702631301750806),(1031,69520835587210740887519367),(1036,6936818045460759527558),(1037,702645114417979425),(1045,7626810007715158032248881940398136),(1046,86871619936289),(1050,1558374127755739162),(1052,73146985798218124566413458),(1056,6936818045462168944774),(1057,1053928081825685531),(1058,38690238436166247341850686),(1059,136351656902713),(1061,138548934877277),(1063,837756402310529047),(1074,138555110064257),(1075,9334894772295631700122),(1076,47152350153005037605093402),(1089,9298240005716869087291),(1105,9298240006266692165771),(1106,8965959891371196506280),(1117,139102986346675),(1120,1558296054108479519),(1123,626472622208528154501192302766),(1125,3394570237169742635030),(1126,12765867562365744808015),(1127,1085497266797142217),(1129,95667176218673),(1130,9187564045425740357849),(1131,13893189833),(1132,4612194984014522073136),(1133,9150621011627119288416),(1134,132505379922118),(1135,15436726343),(1136,129206509478033),(1137,3449209),(1138,132503030849552),(1139,12618662940678902448150),(1140,9664323615),(1141,316949224343182217754622492704),(1142,13872496542763753201752),(1143,27717009470),(1144,1013428676904296593),(1145,4722911482202137542712),(1146,23690477630),(1147,4722803380417380991008),(1148,10604380239),(1149,13825720464),(1150,3481959),(1151,38689869460746876463071270),(1152,4722911475605067776056),(1153,4464634545523806371902),(1154,9150670554528803823816),(1155,119311240388806),(1156,113813212455110),(1157,34456525915544701768908806),(1158,16107184253),(1159,116562259992721),(1160,3547423),(1161,129205167055014),(1162,91277699689437103546294314),(1163,28723642430),(1164,4722645736836559159318),(1165,8855491084563197567006),(1166,10738720915),(1167,87971601784967),(1168,1139543211641249949),(1169,12215107647),(1170,7140032177226189398194074076061728),(1171,4722911482201734832153),(1172,1094477525801844870),(1173,123708951281809),(1174,123705729663121),(1175,4237642543515028428393852329292736487647207468),(1176,76171182140359338062487722),(1177,316949224232551299505336025136),(1178,309521583996834513706558095408),(1179,9335169527061702738093),(1180,139104596893867),(1181,88521223381088),(1182,1139543212648366288),(1183,1139543212648317130),(1184,1013424278857834649),(1185,103914385932346),(1186,1085495068646301872),(1187,1085491219751624864),(1188,1139513522008596634),(1189,55314591967526261657600136),(1190,3514721),(1191,1085491219751575712),(1192,3383643),(1193,38689205310397982976852000),(1194,2580767),(1195,16913268865),(1196,1134995627320746113),(1197,102814874558598),(1198,12802616916633994494044),(1199,8855491120847081283680),(1200,87421711769734),(1201,1139534415280070816),(1202,1139534414675706009),(1203,139103322218696),(1204,85770296074299),(1205,2810167),(1206,3449175),(1207,2810143),(1208,26598950854932932344365078),(1209,3088727),(1210,4612231017206298943513),(1211,2810191),(1212,1117015865104736310),(1213,6715330999843625779334),(1214,3416445),(1215,102815075917963),(1216,213310893555784),(1217,100617059385495),(1218,101716571013289),(1219,87421711753363),(1220,842261101920067731),(1221,842269349062525062),(1222,102815008776326),(1223,102815008735371),(1224,12215238719),(1225,1062978718233223343),(1226,18136064262251954405949466),(1227,1139543211977187537),(1228,3416411),(1229,2842967),(1230,517964540588638234),(1231,16913465473),(1232,1896072624640409638),(1233,16644964481),(1234,8301989706252201984112),(1235,16644833409),(1236,299615645461891779186087362582),(1237,1499250),(1238,127005875364010),(1239,1982547),(1240,11678236735),(1241,13208413754460270542886),(1242,8633787858466026315806),(1243,8634085096041432768608),(1244,1008892084880662555),(1245,102816149790859),(1246,1288059732145463322),(1247,9150670557827942449320),(1248,132505715417264),(1249,138553498763357),(1250,109412398870107954765848623),(1251,13356005721448725102671),(1252,316949224232533276310196650032),(1253,127007553347719),(1254,8929070911221921120426),(1255,3449203),(1256,128656753606794),(1257,720663362091008147),(1258,74960116115567355374223382),(1259,8633918497494601515146),(1260,17833685210871661313736710),(1261,1918659564040838266886),(1262,113643749955256794804297784),(1263,3416435),(1264,1139543212648112304),(1265,113813010964614),(1266,100615985488010),(1267,114363102060679),(1268,13651153631026661179442),(1269,1053944579131490442),(1270,1089975025887764626),(1271,132505379938511),(1272,123160135016604),(1273,100615985512595),(1274,13208332681418425950255),(1275,129207784136843),(1276,72846488503903778604712080),(1277,111225640025575111036100625),(1278,1139543212648317098),(1279,139104060407925),(1280,594273788221420419294094819463),(1281,129205167063215),(1282,1139514622124327080),(1283,139102985822269),(1284,1139544862318485724),(1285,123153356161078),(1286,94018982895755),(1287,2040035),(1288,16242204855),(1289,1859767),(1290,109411541598346),(1291,1117027414004408500),(1292,139104060407989),(1293,15906234541),(1294,12685009069),(1295,11745444009),(1296,1035927981598785687),(1297,1053944579131490459),(1298,11585073225236054728730),(1299,8855364983771751915550),(1300,4464548965584470523936),(1301,132505044328583),(1302,1103514961828012178),(1303,16107184225),(1304,4722848401019082522671),(1305,1085497268072218825),(1306,1044962122311188519),(1307,132505110683753),(1308,102816753819818),(1309,1612416766616289350),(1310,130304208887976),(1311,1085491220020134095),(1312,102815075917958),(1313,14020088508102268911676),(1314,842273747646120104),(1315,138546049294443),(1316,1139540462862172328),(1317,136349642858551),(1318,129757137567868),(1319,120958896537709),(1320,127007553347785),(1321,9664323631),(1322,13577366650333239574576),(1323,9298244509318174343337),(1324,121510599164104),(1325,13208386729563971436582),(1326,96768768565387),(1327,11677589521),(1328,1080963428250878096),(1329,129205167054897),(1330,13825605679),(1331,11409866798),(1332,9150670557827942711496),(1333,1013430876397363357),(1334,136904298930380),(1335,121510599196879),(1336,1892472),(1337,13960298574),(1339,13872528070710124806169),(1340,128658296430691),(1341,114363102093451),(1342,129204361674891),(1343,1914089222441615402),(1344,9150598484839198097560),(1346,9335151511563212128460),(1347,1085491219147604166),(1348,132506252378321),(1349,123709555318944),(1350,1117016416404635800),(1351,1094477526070542490),(1352,1135030814645682332),(1353,139104060383445),(1354,123705729695889),(1355,102815075917981),(1356,1013412731167121555),(1357,819734300642893855),(1358,10551816850933027127321),(1359,133056142303399),(1360,373840555345526790),(1361,4612231017210124419128),(1362,4722803382616941117472),(1363,576511335341735962),(1364,576511335341834302),(1365,563003285238792254),(1366,3099408829990284967942),(1367,139104597278893),(1368,9298244509318241820880),(1369,1121528813870252208),(1370,38689205292379185615208470),(1371,1288061931168718870),(1372,123709622419609),(1373,132502963167313),(1374,12765628837498754162717),(1375,134702725243050),(1376,1558314197057093658),(1377,13960339531),(1378,38689205310397982976507930),(1379,4280162592940008030282),(1380,32039412254177976394006534),(1381,1139539913509298381),(1382,87421443293329),(1383,4722645723640808816662),(1384,12987052816778052313120),(1387,576509135513174038),(1388,4722929496601989447742),(1390,576509135513116703),(1391,132506252337354),(1392,9298240006267967471818),(1393,1711436585662947388),(1394,576493191252230170),(1395,10671570977),(1396,4722911452513108901913),(1397,132506252337350),(1399,1288059732145463325),(1400,932356184211669127),(1401,123705729687687),(1402,29319402938007560204296218),(1403,76473708761179823231574216),(1404,130307229155533),(1405,13208413754460270772294),(1407,1139547611231781084),(1408,1058469621718966472),(1409,1558296053571608607),(1410,36574286156395326617550880),(1411,132506923425997),(1412,1085496717041328328),(1413,373842204814802950),(1414,1062978719843991756),(1415,100616052662425),(1416,10671538203),(1418,1139544312227045589),(1419,4722803382616404246560),(1420,123709354016928),(1421,1139544861982859464),(1422,4243215056098629861402),(1423,1121528814205984976),(1424,1612380482799722594),(1425,1135039612953682121),(1426,109412145684615),(1427,87971601817739),(1428,121509995208909),(1429,3911169165215450349574),(1430,1085491220019650705),(1431,123708816728209),(1432,102265051635847),(1433,1288063580369035289),(1435,626470506182420868841535291536),(1436,1508769654561849426),(1437,4243124979158011674630),(1438,4612231017208245100570),(1439,414379549732847638),(1441,8264857502583775559738),(1442,563013731605790780),(1443,2941275),(1444,32342603061383305873735759),(1446,1032480683002443316612723081298),(1447,1035942277397676171),(1448,70730646886592248752464072),(1449,8634112168773467865288),(1450,940939013525417482116043071517),(1451,128454788449576875115470928),(1452,1139544860908806301),(1453,1540284404378034201),(1454,10738720791),(1455,4464548965583262318617),(1456,1878064824006230098),(1457,9335137998015013961932),(1458,63140926257732844179407098236942032968),(1459,4243237584543737905231),(1460,100616052662407),(1463,4381495706021261461097490666356870),(1464,10551816850382935760913),(1465,1058448728715903115),(1466,76473745650166570851860680),(1467,1558314196050108445),(1468,1139543212648267957),(1469,3039579),(1470,132506990542953),(1471,1062978719844114637),(1472,2596457950851410630761257678528574),(1473,13355960682703672369226),(1474,139103053611165),(1475,76473450484245341574242449),(1476,87971601760283),(1477,9335169527061367455961),(1478,114852565094406983399596124),(1480,213856823689222),(1481,8966180598543021744334),(1482,7627107077052457967525339046019156),(1483,1504253408134668358),(1484,1378133375638200343),(1485,1630361895557636173),(1486,12655042961845294792792),(1487,76473192009122789901680778),(1488,128457260727661745998151750),(1489,132506990739537),(1490,73146911988722182323912850),(1491,8929066404872709161106),(1492,1139543212648243401),(1493,15975686546254390026262),(1494,846779546028187787),(1495,1058449279075721355),(1496,1085491220020101280),(1497,3062515342392621785098),(1498,25390357135280415329935378),(1499,1540287703315791951),(1500,100616052662410),(1501,13577366650333038239821),(1502,76473487400253687496032457),(1503,1139514622124392616),(1504,87421711761553),(1505,7674696811761380884625),(1506,1139544862318362829),(1507,1085496717980852429),(1508,132505379938449),(1509,1585335794821406800),(1510,101716906614956),(1511,1139539913106481325),(1512,1139547609687875765),(1513,4722888963654916128830),(1514,1612416773058781222),(1515,10671538209),(1516,1139539913106366621),(1517,65288746528717261354746001),(1518,9335137998015416770772),(1519,29319698085912739557122074),(1520,1540294301392240719),(1521,4722884453457547878462),(1522,28110329535414449461084166),(1523,8892393620597372199057),(1524,1139544862318100653),(1525,8670987639222433071242),(1526,13208386729564038815814),(1528,13893156939),(1529,921139219441970303187357958226),(1530,1139547611365736648),(1531,10201342041),(1532,69521204522110359302250644),(1533,76473708765686172778922184),(1535,13356379571894910541922),(1537,128107064975561),(1538,1612398074985767010),(1539,121510599155912),(1540,9298244509318241714379),(1541,1139540462661107912),(1542,1139543212648243404),(1543,1117012018828271768),(1544,136354476007629),(1545,932353985255563403),(1546,1288061932712230943),(1547,132505044304017),(1548,1666430276136091730),(1549,62476312257366017395436919340032163912),(1551,13208332681419164295238),(1552,127007486197895),(1553,837770148085915803),(1554,517967839123357718),(1555,9335169527061703000269),(1556,130306356682952),(1557,626472622208523650349258932396),(1558,114363102470279),(1559,188024206589974),(1560,188024206590022),(1561,111225898316026437949849648),(1562,8965964399367460831366),(1564,4612231017208446640153),(1565,414376250661453846),(1566,3394534208924291514394),(1569,1139547610023592096),(1570,1139547610761887961),(1571,3948067153118501666895),(1572,9335151512112900833489),(1573,576493741612023834),(1574,8892375600151817486536),(1575,76473745654662473696542925),(1576,1121520016837714127),(1577,123705729687702),(1578,9187325328253854843050),(1580,1058448728716075162),(1581,94018647244934),(1582,114852675792881974466011165),(1583,927841589400092719),(1584,123709890822301),(1585,1013428677374443677),(1586,13429788193594314203180),(1587,102816485294234),(1589,29319698121941536576086042),(1590,927841588460568607),(1591,132502896590993),(1592,1058449279075868826),(1593,8892389104352958570671),(1594,1035927981598785670),(1596,109413152407687),(1597,124807925784691),(1598,1053956675907190922),(1599,132502896558225),(1600,123707608785053),(1601,74962403921718345498804402),(1603,396361852151971866),(1604,8670987641421523443850),(1606,1013430876330262673),(1607,720663362091049113),(1608,127008626122806),(1609,109413622153383),(1610,8117414157133615882380),(1611,1558304300445851674),(1612,128106460790951),(1613,7708187196958688130282974519984208),(1614,1040428282691272873),(1615,103366643761299),(1616,1085497266528559277),(1617,1085481323207401670),(1618,35063091988392191936053318),(1620,896344759033901351275193958474),(1621,1135011021960085660),(1622,1135011021960126620),(1623,98416425255046),(1624,114852675792886373519163437),(1625,8929066404873044705419),(1626,8633913996643820191879),(1627,720663362091008139),(1630,87971601784979),(1631,129204025663563),(1632,1612416766616289318),(1633,1878064824006098994),(1634,4722645732437975711782),(1635,11437499272096421175334),(1636,1008885487811289135),(1639,100065759912075),(1640,100615985512586),(1641,7490224873471770607772),(1642,1892466),(1643,1013428677307007133),(1644,716156463526068362),(1645,128108541304966),(1646,1117005966950203423),(1647,126458401448070),(1648,9335142502161846821044),(1649,1121528814205796553),(1650,129207784546474),(1651,1540279456575709215),(1652,123155906691105),(1653,842261101920100502),(1654,5801279234161443803774831137636384),(1655,1085496717980573866),(1656,76170628643448889009602715),(1657,113257281757265),(1658,13825720367),(1659,164378196393990),(1660,17531121683048928624328710),(1661,36574249231379231349669914),(1662,14020088512500852023325),(1663,846779545692659851),(1664,100617059385479),(1665,9335169527061300076717),(1666,9335169527061367193780),(1667,842272098110234792),(1668,96218878656624),(1669,101716638163113),(1670,103915929854120),(1672,1053944578527420462),(1673,102815008759955),(1674,15435685959),(1675,1121528813467541680),(1677,16308101191),(1680,1013429227063165089),(1681,842274847224881318),(1682,103366039781434),(1683,136905037275306),(1684,12483739711),(1685,76473487157030168680571050),(1687,9335137998015349260457),(1688,842273747645841542),(1689,1504261104783188038),(1690,8633913992245169881247),(1691,806231754809622662),(1692,1139547611231781052),(1693,927841585709244470),(1694,8486321992267675230262),(1695,102816552321087),(1696,96768768680071),(1697,127005338452103),(1698,7674638261117061898385),(1699,138553297805468),(1700,91819959640199),(1701,7651057735),(1702,1058448728514551943),(1704,1139542662825058485),(1705,127005405601927),(1706,96768768532615),(1707,132503232192687),(1708,1139540462124204220),(1709,1085496717980590253),(1710,1085497268139139241),(1711,12987016787981905813536),(1712,13577348635934797389872),(1713,3246996296128092782662),(1714,1121528814205984944),(1715,1139547610761617589),(1716,1085491220020134100),(1717,1139544862318485692),(1718,1139547610761887925),(1719,1558304301116940314),(1720,11585037196439035723823),(1721,1139544860908757149),(1722,1117024664621359272),(1723,13355929156955920621615),(1724,139104060145757),(1726,123708951314577),(1727,9335151509361906786461),(1728,517964539649114134),(1729,1116992773347287094),(1730,16644243545),(1731,1558366974823063581),(1732,2039862),(1733,1117024664621293736),(1734,123155503849561),(1735,136354475475033),(1736,1135035757279961163),(1738,824257699667894444),(1739,12281716825),(1740,129204428857483),(1741,1085491218744606873),(1742,128656753631370),(1744,102815008735366),(1746,75263159357832243644145800),(1748,1139545409590984885),(1749,1121528814205788361),(1750,87421443252359),(1751,14564319433),(1752,2877899250978227568646),(1753,128657693171867),(1754,8892375602350840471697),(1755,34760196378622292398415898),(1756,13208386729564038815782),(1757,837756952335532167),(1759,1035941724151701638),(1760,130305752514731),(1761,100616522424474),(1762,13208337187767436369967),(1764,114912791191690),(1765,824246703410618515),(1767,1053968770534555782),(1768,85768416796697),(1769,1035941725225443462),(1770,76473450479738993033724076),(1771,1035941727306121391),(1772,103366958002688528731947014),(1773,114363102445643),(1774,7674777880403098460299),(1775,1499256),(1776,1008908579233275962),(1777,113643749955257346237980728),(1778,12987516704582705741856),(1779,1630361895557521450),(1780,500184299868763656465291255862),(1781,6899906535768945041562),(1782,6899906541816393212043),(1784,100617126535303),(1785,1540297600731914262),(1786,139100906021032),(1787,626472622208523650349258932401),(1789,4243233079294843125839),(1791,114363102224523),(1792,4612231017210392854588),(1794,1035941174596657182),(1795,1139513522210095258),(1796,995414828620832968),(1797,846779546028318867),(1798,1008919573410086987),(1799,614085966194320428728758779936),(1802,86871888060443),(1803,100065758928919),(1804,1085495067438088337),(1805,1396146674501730335),(1806,129205167055017),(1807,1058448729051619463),(1808,87421510426759),(1809,93694038682141518159069203),(1811,134705208270977),(1812,86871619592215),(1813,708171222568765808353030750240),(1814,720663362090975366),(1815,13208805619304965660710),(1816,9298240006267967193133),(1817,846779546430816403),(1818,129205167054887),(1820,940873120095325175170542043217),(1821,842259452384067718),(1823,1914089222441812010),(1824,12987070839973862440977),(1825,27717009467),(1826,1067482318263410859),(1827,1085497266528706761),(1828,1085496716705767594),(1829,1013428677307007121),(1830,119311240388812),(1831,1013428674152865937),(1832,123705595469969),(1833,8892344072205310877849),(1834,1053956123466481799),(1835,8634112168222034092202),(1836,7708172342585058639872488351555610),(1837,127005405601961),(1838,1751930493697449994),(1839,1013429227197423769),(1840,1013430876934668495),(1842,921139219441970303187357696050),(1843,9187577559522083152025),(1844,8302025743848803926161),(1845,1121528813467697312),(1846,123705729720470),(1847,123709823328401),(1848,4722884429816101527578),(1849,13872496542763753201720),(1850,1085489020795486384),(1851,11437526291494759424041),(1852,8892389092256384262289),(1853,299598718729367594470465421318),(1854,1121520016233693344),(1855,9187491980133442781341),(1856,1121520016233332893),(1857,3911169165217732329512),(1858,9335174032310597722319),(1859,8195009592078595304595239553302568),(1860,222654258995218),(1861,1139544311153205436),(1862,1139543212648169648),(1863,1085491220019667089),(1864,1139540463197847709),(1865,16624648679265192862998538),(1866,1139534415280013472),(1868,129206173704365),(1869,139104060121269),(1871,4722848421910810181674),(1872,38689869460746876731506730),(1873,70730646927125195355947211),(1874,1121520017038999712),(1875,9187564039927443488925),(1876,1134960438317400096),(1877,103916399558813),(1878,203417436708914),(1879,10603585553),(1880,32039633624114613744893979),(1883,11812519982),(1884,401447),(1886,96218878656657),(1887,13208332681419029930031),(1888,1121528813870096557),(1889,4722803375469108658198),(1891,851283145924149423),(1892,1121528812259319953),(1894,13825089607),(1897,9664061471),(1898,4722803366120508350489),(1899,9335137985368885264541),(1900,38689795628726339617931296),(1901,1139543211641364653),(1902,1134986277444886544),(1903,1134993974026280990),(1904,200662080110598),(1905,25390246441282633933602822),(1906,4722803374368858832922),(1907,76472675437228434505547921),(1908,86871888846983),(1910,76169041687462014811029536),(1911,316949224343263288595497811994),(1914,1666395090622832695),(1918,103912170799132),(1919,38690238458685344386269246),(1922,319423290368873197568212156442),(1923,10469777501),(1925,1558304300445458443),(1926,98967926169768),(1927,128105185681579),(1928,108203104088588605979025455),(1931,83569393541151),(1933,9150422813660022513722),(1937,1035941170838364191),(1938,21270163250965454835942610632910028832),(1939,1135030259722166361),(1940,1058470170803527819),(1941,38690090848697359949873208),(1942,1103514962096447634),(1943,14905478146905801613352),(1944,1085497266528452713),(1946,716158662213771398),(1947,9150598484838728335512),(1948,623996742129880789318294290492),(1949,8892344074405005230233),(1950,1085491220019675289),(1951,111225787635561995961163824)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2567298,get4 s2567298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2567298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd5a53acbad1869 0x3502452c359114a 0x38ec53a4a838526 0x257c45a4a75975a) (w 0x2436486889a92bf 0x2b4e20784071325 0x2b5645c81df10e9 0x154256dc3e30e85)) (q (w 0x2162576c463037a 0x35645344afd87ca 0x167c3074b138bb2 0x33f439987c4966b) (w 0x2d0609284f48e67 0x10c403680711541 0x28840cb406d8f1e 0x1abc06c89709697))) (q (q (w 0x2dae13f886292e3 0x1dac2584b6d80ee 0x385c714884c971f 0x2fbe0db883a975b) (w 0x208a5fecc090849 0x3a406c886b065a 0x300632c8896865b 0x12ca60ec1311879)) (q (w 0xe8c259496f92de 0x30de3068550986b 0x30f622d86071619 0x14da61fc8d50d11) (w 0x39d42a845378476 0x10b427d853c9883 0x31a611e89ac98af 0x2be24580af0e85)))) (q (q (q (w 0x642245c5e51941 0x1fca63bc143036a 0x5da3f9c6bb097e 0x59c08d4095812a) (w 0x52c5b941678a9a 0x2dce51686a682ef 0x259a642c22315c9 0x6fc08d4a5194a2)) (q (w 0x4940a188689917 0x3e40ca81970332 0x21ec3578d970092 0x197444c8663006a) (w 0xf7c56f82a290d3 0xe6c3e38c87041a 0xa044e8822f06a2 0x26340f689130506))) (q (q (w 0x24b44c78197024a 0xa0a650c03510f6 0xc4407c89e51ba6 0x131c4114ca78cc6) (w 0x329c6298ca11973 0x226423c8869111e 0xc3c0bb48698cba 0x284c644898f061f)) (q (w 0x20ec27f888e9943 0x26640c28834994f 0x104c0c384b30eca 0x6f40da8ca6830b) (w 0x30ec0c288510326 0x266441a812507ca 0x104c1d184b30eca 0x4b45f241878b56))))) (q (q (q (q (w 0x1c44478c811076 0x61c4068439086a 0x34cc5cb8835007a 0x1da43b2875b1332) (w 0xd443d84b31876 0xf940c288510826 0xe32038c3a30b56 0x374262898114ca)) (q (w 0x314c0928823190e 0x61e42880d1032e 0x22c20985070a06 0x6dc675438d830a) (w 0xd443d838d1076 0xe36068818510a2 0x1eac10c86430351 0x12fc3ab83591132))) (q (q (w 0x358c3c783770286 0x13fc21c889b1076 0x21ec1c6888f09fa 0x6144288413006a) (w 0x1c41d185ab07ca 0x24b444741a989ee 0x203463b883b09fe 0x214401a887b0352)) (q (w 0x3441d185ab030a 0x2fdc44741a980e2 0x6540de81b9071b 0x3442d5818510a2) (w 0x1dd44b684ad00e2 0xe8c1f281a909de 0x61c25d88228a07 0x10c421c888f18a6)))) (q (q (q (w 0x25b42568503101a 0x6a42778c470eea 0x614428807101a2 0xe8c20985ab07ca) (w 0x57c046841c80e3 0x12cc06a8103155a 0x1dd4371875b12da 0x12ec278877b0eee)) (q (w 0x31cc2a440d5898a 0x287c13f82650546 0xf94449823b1326 0xc3c004410387be) (w 0x33ea0afc0f701f2 0x198444c889717ae 0x4940af84ff0cba 0x2f820c3c1431076))) (q (q (w 0x13c43ba896d01aa 0x223444888df08f2 0x6a62638a7081ab 0x2cfc06e866310d5) (w 0x66400580d50352 0x35644b8479024a 0x6ec44784390a79 0x22340cc80d51046)) (q (w 0x14001814d0d5e 0x13c44a8878102ae 0x356092889708f2 0x223c41184c11b6d) (w 0x35440681bd0372 0x5340928199112e 0x3560ab80050006 0x224c06e818710d5)))))) (q (q (q (q (q (w 0x2f7c58583e51d86 0x6f444784c1158a 0xd443d86af0332 0x19844914187824a) (w 0x61e00581870353 0x61c41181b90351 0x224449a889a830f 0xc5444986631aa2)) (q (w 0x131c1938899112a 0xa1414a83271132 0x244c49182811a46 0x21ec08a88231362) (w 0x26c414082a3006a 0x8c0538ada8353 0x16dc78589dd004a 0x26643ef810d0216))) (q (q (w 0x1d943b186dd0f5e 0x30bc612876d0ed2 0x68406c86af08f2 0xa0410c8295101a) (w 0x225c2ab81a90506 0x75419388990cc2 0xc54449892303a6 0x21ec4d889131122)) (q (w 0x214408a8823006a 0x26c401a887b1a46 0x22641938d228047 0xd443d8023098e) (w 0x45441189231362 0x961f2888c8047 0x29e16180b906b9 0x208a085c6631a29)))) (q (q (q (w 0x4a441d41a98342 0x42c48981848587 0x198444b847910a2 0x21ec49189b103ca) (w 0x287c4d8410b806a 0x61411c89d0830b 0xd443d810b111a 0x2bea187c39b1362)) (q (w 0xa9444c86290f96 0x742ab83130cba 0xa4c1dc8891112a 0xa046ce89d10cc6) (w 0x8e411d8893061e 0x11e4085888d030a 0x26c40f28661112e 0x42e01a887b1246))) (q (q (w 0x75a0c2c5571121 0x21ec6f68147066e 0x37d41aa430f806a 0x2cf219bc03510f6) (w 0xd7444c835f024a 0x197441d889b06aa 0xd443d830f066e 0x18a45bd84f4861f)) (q (w 0x224c2ab83e508f2 0x224409280510b86 0xc3c15286630ac6 0xd443d8239112e) (w 0x10c6491810b1362 0x2104522826700a9 0x8e444b830f0006 0xd443d810b1246))))) (q (q (q (q (w 0x1dc468440559362 0x1f3c3d7805507be 0x366444985571136 0xc4208cad148a) (w 0x9dc11c8deb061e 0x224401a887b0216 0x225c49189b10cc6 0x18943198dde80ab)) (q (w 0x3664449855700aa 0x37ac420889b195a 0x2244001843104ee 0x225c18782a50cc6) (w 0x42c49189b10472 0x248c330803510f6 0x99e23c807080ab 0x10c664482779126))) (q (q (w 0x21ec0f788910ac6 0x104c49189b1006a 0x224202ac89700aa 0x224c13384bb8cc6) (w 0x26c401a887b1226 0x198402a88971246 0x11546f240559246 0x10ac40682a30342)) (q (w 0x11646198894898b 0x131c4a687bf098a 0x16dc44c87b10f52 0xf7c44885570cba) (w 0x198c2158823050a 0x355410c822f0852 0xa0c00e89e701ea 0x42c42886af03da)))) (q (q (q (w 0x224c44b8055111a 0x21ec4d889230cc2 0x25d441d44c5806a 0x1974420889906de) (w 0x341c44d892310a2 0x42c01a887b1362 0xd443d8867112e 0x208c05389b10216)) (q (w 0x2465780b901de 0xd443d8661098a 0x340400444c59246 0x21ec262823b014e) (w 0x29e49189b1006a 0x21ec05382391305 0x29e49189b1006a 0x198444b830d061d))) (q (q (w 0x8e414189230216 0xc3e4d8803510f6 0x20ea262c30d0505 0x4940a2835f167a) (w 0xd540f680091136 0x1314189833706ba 0x225c32e88990216 0x26c4053830f0cc2)) (q (w 0x1316491803510f6 0x1e5c281c39b13a1 0x7640f686c107be 0x224c52285570626) (w 0x131410c823b045e 0x22441878661112e 0x15444680a70cc6 0x26c401a887b0216))))))) (q (q (q (q (q (q (w 0xc1c01140559246 0x8e02a89230cc6 0x21ea02ac97314ed 0x29e44680350862) (w 0x1566f9863300a9 0x373c085c23b18e9 0xd443d8891014e 0x14245f743079322)) (q (w 0x196c183430f911e 0x13bc6ce80248863 0x226c447899912ce 0x15423c88070eca) (w 0x66435788971be6 0x13dc01a887b1a7e 0x211c64184c71126 0x20ec41188990cae))) (q (q (w 0xd443d8d3f02d6 0x225c2b28430804b 0x96012865902d7 0x1964003800502d5) (w 0x2644011814918b2 0x22320b5c03510f6 0xe6c4e884319a36 0x19d43ef87630962)) (q (w 0x22643578c830c62 0xe5c2728af8898b 0xa4c54286a30726 0x7a44038281111e) (w 0x249c433883b0c62 0x11e4183889b1286 0x131444b856500aa 0x5ac44c8847098e)))) (q (q (q (w 0x21ac00380050d5e 0x316469f81991046 0x21ec01181491322 0x1c0028025006a) (w 0x8c0a4899118b2 0xc3a012c03510f6 0x941ab416b89fa 0x3dc05d80bd01da)) (q (w 0x8c01a887b0292 0x29c4448402581a2 0x2f644982671872 0x3de1f28d1b1875) (w 0x225416082931a0d 0x211c26389a9098a 0x19645108d551132 0x11bc32f8891060f))) (q (q (w 0x5ac05e889701ee 0x21ec69f886b01a2 0x3c44118893006a 0x2400e89d1111a) (w 0x2f64c88023004a 0x3c441180d1060d 0x2400e89d1111a 0x21ec4c88023004a)) (q (w 0xc1e32f8891006a 0x224c06880f708de 0x2400e89d1111a 0x37cc53840f7804a) (w 0x13bc448877512da 0x3dc44b847904ce 0xf94078882301a2 0x2400e89d1111a))))) (q (q (q (q (w 0x3de4498023004a 0x75c433837116e5 0x224438185830416 0x264444b856504ce) (w 0x99e01a887b1126 0xc1c448846f00e1 0x13dc13388930cbe 0x223405e889b01ee)) (q (w 0x2400d801d13a2 0xd443d8d3f0316 0x75a05ec0250046 0xd741608a1f0e06) (w 0x32cc01a887b0472 0x34fc0c58991017a 0x2f6011803510f6 0x75a07bc2951129))) (q (q (w 0x1c0c50f89ed0582 0x2f411d8c7118b2 0x21ec4c88d3f0316 0x2f60128023006a) (w 0x57c13b42678cc2 0x8c01a887b017a 0x99c44684bb112e 0x2f407c89e3017a)) (q (w 0x26341b9415f8046 0x57c029803510f6 0x8c05e80f90012 0x6f45324025804a) (w 0x18a417a8572817b 0x1c845cc862682bf 0x2ab436489dd0c6a 0x99e1f386af006a)))) (q (q (q (w 0x21ec0c88b691319 0x940c8c023006a 0x30c41ce826684ef 0x1e143b187c911c6) (w 0x36c4a9853b0f02 0x201c6db84ff025a 0x223c4118d8d1076 0x6640de81b9036a)) (q (w 0x36e23c80230d5e 0x21ec06d82771a7d 0x65401140db806a 0x29a133c025025b) (w 0x21ec4488563131e 0x18640128023006a 0x368213bc413014f 0x368443d42f583e2))) (q (q (w 0xc1e0128023006a 0x1ebc0b58a4f0b69 0x20d441d877701aa 0x65c0928143069e) (w 0x94011803510f6 0x86444984790c32 0xa0c44983e5060e 0x99c13b82f51226)) (q (w 0x104c06d8a6510c6 0x94011803510f6 0xecc48989d081b7 0x31aa133c98f05ea) (w 0x21a43324307897e 0x65c4c682670c32 0xd443d8023004a 0x940cb430f8cce)))))) (q (q (q (q (q (w 0xf7c27a46278046 0x1efc1a789510b86 0x9ac2c385ff053a 0x1abc2e285d9112a) (w 0x190e092803510f6 0x16fc50c834f1a09 0x199c01a887b0c86 0x10ac5ab87ce8c87)) (q (w 0x28fc2a48623112a 0x18643518b8b0c62 0x2c8418946578cce 0x1efc18a834d0f2a) (w 0x234c2ff8933053a 0x9cc56f429d8b0e 0x195c2e2829d112a 0x190c4498d9d0aae))) (q (q (w 0x218c33384790d5e 0x264433188911426 0x940ca81bd0296 0x26345798823098e) (w 0x21ec30c830f0c4e 0x8c06d888d006a 0x18cc0b58eee84e7 0x208c26382731136)) (q (w 0x4944c6819515e6 0x1abc33188910c4e 0x94011803510f6 0x36c446830f1322) (w 0x50c183883a81b7 0x6540cb8199024a 0x8c012803510f6 0x36e23c80db111e)))) (q (q (q (w 0x9da139c65d1321 0x296c44942778cb6 0x21ac6c0891305f2 0x19741cd801f07be) (w 0x14f42158427084a 0x65413381991122 0x23f43c08277111a 0x13fc278877712a2)) (q (w 0x4944c681431076 0x8c01a887b0d5e 0x9cc4478479004a 0x94011819704ef) (w 0x57a14ec0db1132 0x1da43b288fd13be 0x27442ab839b0966 0x944c784791126))) (q (q (w 0x57e011803510f6 0x286c5368a3f0545 0x16fc6728a03143e 0x21ac06e815f0476) (w 0x29c62988230cba 0x24b432d88910ac6 0x1864012803510f6 0x36c44c829d0046)) (q (w 0x1a9c0b5889a814f 0x2264053827282bf 0x1e5436f40a781b6 0x14f444987811912) (w 0x61c40684390fe2 0x4940a1883b09fe 0x8c01a887b0d5e 0x65c00181990826))))) (q (q (q (q (w 0xbd46d088911a2a 0x943308d3f03b2 0x36e01a887b0046 0x19da139c0a71801) (w 0x1f7c086806d078e 0x1da43b186dd0eb6 0xe8c03884b10eda 0x2242086c4c70d5e)) (q (w 0x374086829d8cbe 0x20340cc886b108e 0x8c0dd8823037a 0x15ca086c6611132) (w 0x12c43b488fd1c6a 0x15542af88911a2a 0x264406e898f1912 0x224c263866110d6))) (q (q (w 0x4b40dd810d1046 0xd443d80250046 0x244a086c8990826 0x264401a887b01b6) (w 0x434447866101b7 0x50c5ef883a85eb 0x8c01a887b024a 0x198469f86270332)) (q (w 0x12fc17a889307ca 0x9cc44c810d111e 0x29c44b803510f6 0x10ac2c58b0484e7) (w 0x320c2128aa10c62 0x11bc1ef83e907c6 0xbd625f830717be 0x120c24b815f167d)))) (q (q (q (w 0x131c06e84c508de 0x223c0dd8823108e 0xd4432c889905ea 0x274400f8283069e) (w 0x52409281991126 0x29c44b812d0296 0x21ac0a1883b0016 0x22344c882671122)) (q (w 0x8c012898d04e6 0x27220afc03510f6 0x22644238587098e 0x11544118659112a) (w 0x10ac57a888f0376 0x10a4213828507be 0x244c11d801f04fe 0x2644133889102be))) (q (q (w 0x263409281990d5e 0x225c139888d025a 0x50c41d8025014e 0x1984011803510f6) (w 0x8c0cb80a7112e 0x43444640a7804a 0x29c2a284270cb2 0xd443d86611a7e)) (q (w 0x2fa404c846c821b 0xb041a6842703ae 0x36c19b8645111a 0x223c29289f10a46) (w 0x9fc69f801f021a 0x2b4c3308913143e 0x50c4c680a70476 0xd443d80230c4e)))))))) (q (q (q (q (q (q (q (w 0x36c330899081b7 0x1e3c21a806c81b7 0x1c43bb880d0eb6 0x2234038cd6f030e) (w 0x7cc00f889113a2 0x52c09280a709ee 0x189c0a1883b131a 0x34fc06d88930046)) (q (w 0x43601a887b0cc2 0x49405384f700e1 0x189c0a1883b131a 0x34fc06d88930046) (w 0x1c601a887b0cc2 0x1cfc1a78d590a49 0x109414182810a8a 0x50c0a5888d1b3a))) (q (q (w 0x264405380db1b66 0xd443d86611a7e 0x36e08686270046 0x1c606d80710539) (w 0x104c06a81911a7d 0x263405384f7004a 0x21ec31381431076 0x3560388023006a)) (q (w 0x223c13b8cfb1131 0x225c09280a709ee 0x940ca819900e2 0x226206dc0230c4e) (w 0x12cc26380dd1b12 0x208c213839b1862 0x65406d85450376 0x1dd44b680d5111a)))) (q (q (q (w 0x1c444b847909e2 0x29c27b8627024a 0x109a011c023004a 0x11e455340258a8a) (w 0x4dc0948efc80e3 0x35623c84f4814f 0x1a9a06dc8e510c5 0xf3c290410d85c6)) (q (w 0x57e3b984f4825b 0x175a0c3c5571691 0x70c47c41919dc2 0x14242a7883b036e) (w 0x11e422d84ef09ee 0x22345f087651332 0x12d426d84d51602 0x226c46a85971122))) (q (q (w 0x267c536890d1802 0x5ac2a741f392ae 0xf7c2de426789ee 0x176c2cb856303e6) (w 0x29b4600861911aa 0x7ce4ab890d133e 0x30bc139c0dd1b11 0x300426f8823096a)) (q (w 0x29ca13bc957133e 0x266427783df07ca 0x116c13382770eca 0x7cc44d889314da) (w 0x267c4868c0108f2 0x2fb4448426792ae 0x30241cd85850b2e 0x1d44468425084e))))) (q (q (q (q (w 0x2ccc41d8b2f101a 0x1db43b4891111fa 0x99c42880d9185e 0x208c25a8c010d5e) (w 0x267c536845b09be 0x7cc4498957121a 0x83432a8c3e83e7 0x6f4428426783a6)) (q (w 0x360414180e90536 0x16e4213839b1926 0x21ac133842507be 0x183c55882650cba) (w 0x13dc22a8947128a 0x300430c81f3147e 0x9de4ab899f121a 0x208c1cd80d91b01))) (q (q (w 0x6f40e28851084e 0x13dc22a89471802 0x24344ab8a3f133e 0xcb45fc42f583e6) (w 0x318c4a38851038e 0x360420383990942 0x10941ef84f70736 0x196c22a82770b3a)) (q (w 0x7cc4ab8c01147e 0x208a13bc90d133e 0x360413b8e5304e6 0x10941ef84f70736) (w 0x11540f98c01147e 0x109c486899f12ae 0x115421283df05ea 0xfc2139c90d12ae)))) (q (q (q (w 0x6ec4284277880e 0x255c06e80e91046 0x1b545128d8885eb 0x4c41b683690ef6) (w 0x300423c889b1076 0x2f442842f9933e 0x7cc2a8819915de 0x244441d895704e6)) (q (w 0x21ac17a84b30eda 0x21ec64488630cba 0x158c27b855105f2 0x186432d88910746) (w 0x7cc2a48273111a 0x255c4cf8c0108f2 0xbe617c887a817b 0xbd46c083df1e52))) (q (q (w 0x2f46c4899f1802 0xe8c2b184f70aa2 0x18642a4865b1122 0x267c0f989571802) (w 0xf7205ec273111a 0x5e0fb80171926 0x5c465891310f5 0x99c70b84790536)) (q (w 0x345c428865d0bba 0x70c4ac859d19c6 0x66405e8c61036e 0x152432d84f70aa2) (w 0x7cc4ab8c010c32 0x224a00bc99f121a 0x2ac42c28479030e 0x224427b8273111a)))))) (q (q (q (q (q (w 0x255c60085490cb6 0x5c4cf890d03e6 0x9fc11d82f8802f 0x2c343058a6510c6) (w 0x13dc32d8c610ac6 0x9cc4cf8c010c32 0x5c230845b08ce 0x30fa05ec957121a)) (q (w 0x150c29083150c62 0x1db43b2872d13be 0x9cc61e84790966 0x186432d8563002e) (w 0x21ac17a890d1802 0x2f42a6899f0cba 0x218a05ec95703e6 0x2c343058a0314ca))) (q (q (w 0x5c22d846704e6 0x300430c865b0ac6 0x21ec4ab899f121a 0x196c44840bd817a) (w 0x267c133c3a303ef 0x2f605e8273111a 0x13dc2a682f51b11 0x26644b684ef0966)) (q (w 0xf9469987570eb2 0x255c4cf8c0108f2 0x10ac139888d03e6 0x99c05e8893002e) (w 0x5e139888d133e 0x223a05ec26103ad 0x1c9443541f3945e 0x99e4488893112e)))) (q (q (q (w 0xa6a139c39b120d 0x2efc35242f58916 0x259a17cc0171ace 0x268c51f84551c8e) (w 0x2242183c017134e 0x1ebc44988971706 0x37744288b030eee 0x367463a83df0cc2)) (q (w 0x268c4d38455084a 0x11e43178896861f 0x1984435432d88de 0x155c4288897182a) (w 0x19bc411856d1ca6 0x23f44b684ad098e 0x1dec3bb87751222 0x2264448883b06da))) (q (q (w 0x66428d84f71126 0x109c1d6839b128e 0x115400b8a3f12ce 0x218a19bc9a3134e) (w 0x1b541a48223061e 0x15c2187c1311126 0x3ac0f084b10cde 0x13cc1f483e31542)) (q (w 0xc3c3b6877b0f3e 0x225c098866110d6 0x224c44c88911076 0xcb415284790776) (w 0x146c27b83370ac2 0x109c1d683af0736 0x115400b8a3f12ce 0x5320f0c9a3134e))))) (q (q (q (q (w 0xd6464f898d14f6 0x21ec4d189a708aa 0x1a6c2e2851b03c2 0x176421383af0d42) (w 0x5c51f8967060e 0xc3e4d189a708aa 0x17641878dff1b39 0x115451f8967060e)) (q (w 0xc1e00b89a71346 0x1f94187cdff18f9 0x104c00b85130a2e 0x83474d81d6866f) (w 0x182c4f786490d12 0xc3a1e3c25b0c1a 0xcdc0f983c71652 0x19e45e243cf802e))) (q (q (w 0xc3c0f985e30c1e 0x5a21ac0170a92 0x19243f2446d878e 0xa8c105820d0d12) (w 0x10d423681f3053e 0x104c00b825b079e 0x1f940f94435860e 0x11b42898b7488db)) (q (w 0x5c0f9844f0892 0x192449c44838826 0xc6e94497802e 0xbe2292c245098b) (w 0x90a2afc6110b3e 0xfcc6eb44c5898a 0x125c29284c51376 0x10d44f7865b0896)))) (q (q (q (w 0x31f2241c3070906 0x125e3098dff0bc6 0x7cc2a48517061d 0x5c21a8483092e) (w 0xcc419781d6886b 0x21ac06e8c3a8907 0xe6c1ef84f71046 0x7cc0dd8427084a)) (q (w 0x21ac07488ca892f 0x125c27b885110f6 0x12ca24bc1990476 0x6ec1cd882301ba) (w 0x2bbc1ef8851083e 0x26644b686d309de 0x9e438987150e32 0x224441d886b03be))) (q (q (w 0x7cc28d84f70d5e 0x218c1358199002e 0x196444b8479092e 0x15242a8865b0cba) (w 0x7cc21a8219060e 0x26f44aa8342892f 0x250c42882b1026e 0x66400b868b036e)) (q (w 0x8ec469452586be 0x1f0c0e9860106fa 0x1a2437585850b4a 0x71c428848315de) (w 0x20ec44a865b0332 0x225c32e886b0a4a 0x7cc00b89390cb2 0x113430045978432))))))) (q (q (q (q (q (q (w 0x1c9c3df844d85fe 0x77c13c87150e22 0x1806357886311a6 0xdf436081d31401) (w 0x208c06e86010476 0x21ac29285970376 0x196444b88951122 0x17142dc865d0cb6)) (q (w 0x258c49c86a70d46 0x113c23686490a26 0x104c0f984970856 0x5c21a8219060e) (w 0xbe460e887a889f 0x208c24186890b3e 0x13bc3ba896d16b6 0x16f444b83df08f2))) (q (q (w 0x1974507865910d6 0x259c1af883b111e 0x282435284f7170a 0x5c2ec82191272) (w 0xbe43248b0885f3 0xbe600b85d91b56 0xc1a24bcdab1611 0xbe621a844f05f2)) (q (w 0x83474d80bd1ab1 0x5c39f860d0d12 0xac40988f04886b 0x218c111886b1076) (w 0x225c23c855704fe 0x224c448865d0cb2 0x21ec3518017170a 0xbe400b86490abe)))) (q (q (q (w 0xe6432484350cb6 0xc1c22880170896 0x206c27f8538889f 0x223c41d886b1046) (w 0x99c43d852586ee 0x75c4c2833110c6 0x197444b831505c6 0x179430386590d12)) (q (w 0x17c417c8667089e 0xe6432d86490856 0x5c18384510896 0x28e44e6444f88aa) (w 0x1964133887b0a73 0x99e18a86670cba 0x157e34486071ab1 0x157c2f8826716d5))) (q (q (w 0x192417c8435089e 0x114422583990cb6 0x265221ac017060e 0x283c4fe444f8262) (w 0xbe41838017086a 0x167c1068614886b 0x178c2ce8b528b2f 0x3a343098ab30c2a)) (q (w 0x190e17181d68c4f 0x1a9232ac0170916 0x195e31386090d0e 0x109c32e8c930505) (w 0x195c30785e50536 0x5c31382f90caa 0x195e18384350b2e 0xebc343c65d18e9))))) (q (q (q (q (w 0x77c43546dd8cb6 0x2943d9871b04f2 0x224414988630446 0x273443d81d71126) (w 0x197432d864b0d3a 0x17942ec86090d12 0x196414286af0b8a 0x122c0eb469d802e)) (q (w 0x5c3548a190dbf 0x27f41f984070dd7 0x10942b1859f169e 0x1a746d58b1f0c1e) (w 0x10d431386570cb2 0x10d617c8307002e 0x9b4032804d0849 0xf3434482eb0d36))) (q (q (w 0x145c2a8842712ce 0x19632c85490a36 0xa7c032865d1a55 0x196421a81f305f2) (w 0x259a032c017060e 0xbe403284270dba 0xc1c21a81f30a92 0x17846934065802e)) (q (w 0x5c18382f900ca 0x14845bd836c80cb 0x18c44e6886b10f6 0x168c344865d05d6) (w 0x1940eb883b12ce 0x146c27b855105f2 0xc1c32c889708f2 0x10d40f98549002e)))) (q (q (q (w 0x196c60185a480cb 0x1940e9864b0d12 0x19621a8017060e 0xe6c44b8ac31b01) (w 0x208c1ee865901ba 0xc1c1988213042a 0x5c4b3806509ee 0x84e21a81f30a92)) (q (w 0x196444b8d871a49 0x5c0f9851b1076 0x77c17f872b0ef2 0x1abc448827f10c6) (w 0x19418a82f9060e 0x21ac21a81f30a92 0xcbc41180dd0cb6 0x75c15182db05c6))) (q (q (w 0x194183886b0426 0xcac0eb4213886a 0x1941838213064e 0x85632e83068427) (w 0x13c416dc4791801 0x4a4175c6e71332 0xccc0dd885115de 0xc1c41d821510d6)) (q (w 0x5c2a4851b09ee 0x10d40f985510332 0x84c0e881d500ca 0x84e1ef80d480cb) (w 0x250c51289551379 0x21ac44b835f014e 0x214432e86590d4e 0xc1c324868b036e)))))) (q (q (q (q (q (w 0x5c4b181990a26 0x7cc209806508da 0x57c5774215886a 0x2ec4f6415f8252) (w 0x4c40cb887b06ba 0x77c226432b824a 0x75c50f886311a6 0x1f0c512887b17a2)) (q (w 0x1dec3bb872d0daa 0x208c06e832b09ea 0x11e40af88510376 0x17142f0835f07be) (w 0x21ac44885c3112e 0x196454286a30d4e 0x1abc32e865b141e 0xc1c324842b05f2))) (q (q (w 0x5c4b181990a26 0x104c032844908da 0x20ec21a889503e6 0x3342514065842a) (w 0x856197868882bf 0xbe64d184db03e5 0xc1e4d385970ca9 0x208a195cdaf00c9)) (q (w 0x2b7c4d3433392e2 0x4ec00a87d887bb 0x30bc6188bf30272 0x1b544b689cf068e) (w 0x29411187b30f5a 0x11e400b868b10f6 0x224444988970aae 0x12d400b8525086b)))) (q (q (q (w 0xd7c44b842b00ca 0x11246eb88628893 0x1a9c54985c50c16 0x303427086670cba) (w 0x126c243844b09b2 0x2b7c212865b13de 0x196400b806507ba 0x104c23643dd87ba)) (q (w 0x1940f984d5084a 0x15ba1eec3dd1346 0x16c42db85f304ea 0x155c3e788fd0f5e) (w 0x11244ff86228893 0x2bfc44b84790aae 0x7cc44a8a6d0812 0xf7460383df002e))) (q (q (w 0x1ab2224c32b00ca 0x183c342859f05ea 0x5c22585e30c4e 0x182c35142f580ca) (w 0x126c1f98b4f002e 0xcac60382f50732 0x10d2226c06507ba 0x113430885c50cb2)) (q (w 0xde41bd81d70b3e 0x5c0ba835f06ee 0x36fc0268667096a 0x127424383f30006) (w 0x301c13782f50732 0x5d603283dd0656 0x20ec372819310a1 0x223c2158175039a))))) (q (q (q (q (w 0x208c0018dbf169e 0xbd426c83f314da 0xf7460388910892 0x16ac137832b00ca) (w 0x7d422a8b5082eb 0x5d40fac9a71346 0xf7419580170b56 0x268c26a81f282eb)) (q (w 0x5c1f68c0d0732 0xbd61ee832b00ca 0x337c643801d1621 0x10d625a84270736) (w 0xe6c2b685f30b61 0x1da44e888fd0f5e 0x10d442880d9095e 0x2bfc44b84790aae))) (q (q (w 0x29b44118b4f0812 0x7cc44a84df18a2 0x22441ef84b5002e 0xcac03283dd180e) (w 0xfca21ac2f51126 0x301c00b8b4f189e 0xbd4195806507ba 0x14c3434449886a)) (q (w 0x112422583f30006 0x5d443183dd086a 0xbd40fa82f51126 0x5d61ee832b002e) (w 0x5d40fac65b134d 0x4dc5f78850886b 0x198c41c44498262 0x321a226c0170d4e)))) (q (q (q (w 0x113443d84790892 0x2c641cd8cd50c32 0x14c0288455084e 0xbd41f989a3000e) (w 0xe5c24d849909aa 0xf741ef8065096a 0x5a17ac43502ea 0x2922236c9a3166e)) (q (w 0x183c2cd846d051e 0x2ae460384090c26 0x5c4d184e508aa 0x5d41ee832b00ca) (w 0x210a032c2f5086a 0x196c03242f59ae2 0x9cc4b8406582ea 0x20ec42888230252))) (q (q (w 0x6642a484b509aa 0x153c0e281c3037a 0xe5c272417580ca 0x28cc60542738726) (w 0x109c1cd83328657 0x1a9c1b8887b026e 0x17940eb8e4d0936 0x214414c82730656)) (q (w 0x12d400b81751346 0x7140de81990a92 0xfca0bac0650a9e 0xe541cb8b4f181a) (w 0x15244d180171a42 0x152460781750a9e 0x5d6032854f038a 0x34842048aff135d))))))))) (q (q (q (q (q (q (q (w 0x1ba44b684af002e 0x4a43578199153a 0x13541cc81c31076 0x71441180d909b6) (w 0x12d403281bd10a2 0x5d62a4854f02ea 0x17642f18ea30849 0x3b2400b86eb0cb6)) (q (w 0x5d44d3806503e6 0x1a24304862684e7 0x389c353830704e6 0x3b2437585e503ae) (w 0x1940ba89a703e6 0x115c0f94175802e 0x1a22139c06508b2 0x1a8430483cf04ce))) (q (q (w 0xa5443185f10bb2 0xa5c0eb8e270cb6 0x3b2400b82730c4e 0x99e4d381f300ca) (w 0x158c1f9824113f9 0x109432c8b4f080e 0x196c1338dab1ace 0x189c14b829503ae)) (q (w 0x3b241398175002e 0x9064d3806503e6 0x126400b85e31c99 0x7cc13981750482) (w 0x99c6d58e0884cf 0x5d44d381f30482 0x78443d424184e6 0x176419b869b0b8a)))) (q (q (q (w 0x9044b38daf1c8e 0x78600b827302ea 0x214432e8e171b01 0x23c427b81e11802) (w 0x10941ef839b15da 0x9044b38daf084e 0x5c032827302ea 0x1a8419b842519a6)) (q (w 0x36bc5768e470bb2 0x90428d806512ce 0x78600b827302ea 0x13dc35782eb1539) (w 0x4a4133c8231346 0x23c4576819910a2 0xe6441d82f91886 0x145c28d81e11346))) (q (q (w 0x5c0ba82410a26 0x2234032c27300ca 0x17145d0876882eb 0x155c1d18b6717c2) (w 0x89c10f819083c3 0x2fcc24887cc8323 0x16c43d689cf09d2 0x7cc25a81e0844f)) (q (w 0x224c4d38c0102ea 0x19fc49e41e19122 0x7cc4d3801703c2 0x269a0f0c9a70cb6) (w 0x19453242418cb2 0x17145b381f684e7 0x30344498175096a 0x78432c889708be))))) (q (q (q (q (w 0x2a4c00b89a703e6 0x7cc00b81e11792 0x75a175c2730533 0x5c14782931ada) (w 0x2f12183c1f3134e 0x103418386110d0a 0xbac431829908d2 0x7cc0f084e107a2)) (q (w 0x7860328017134e 0x150400b8a931761 0x29b214cc1e10a8e 0x113a175c1e108b6) (w 0x21ac423883b0562 0x75c1b8837910f6 0xe6c2c181d903d2 0x198c00b84791ac6))) (q (q (w 0x18642b286a706be 0x150421584b5002e 0x1c033430783c2 0x19e16480bf06fa) (w 0x181c2f2830719a9 0x2ec41f2849b1572 0x5d417585410a8e 0xa6400b85d91126)) (q (w 0x19a05fc1e108b6 0x1a9c45d86611d8e 0x182c2f284670c5e 0x2ec424a849d0936) (w 0x78422d85410a8e 0xa642ec80bf0ac2 0x2d9c44b4067802e 0x224c05f889100ce)))) (q (q (q (w 0xa642e285d902ea 0x9ca033c4b5002e 0x784033886308ce 0x18bc5098c8280cf) (w 0x208c06e886a817f 0x21ac42382fc84e7 0x9cc258876d0e5a 0x197c33088910746)) (q (w 0x12d435780bf054a 0x5d426b84950936 0x135400b8397181a 0x141db429983c2) (w 0x1854102844d0b06 0x75c44882190b36 0x17941b88b670b6a 0x21ec5c586a70b8a))) (q (q (w 0x266427a81250892 0x12d43b487650f5e 0x19c58c849b072a 0x1594449817507ca) (w 0x303414c889708f2 0x5c0328499072e 0x9ca102c1e109aa 0x224426b8c2f0cc6)) (q (w 0x12d40ba820517c2 0x8160f08299112e 0xa6612b8251068d 0x26645c584f709dd) (w 0x2d9c23c87650b8a 0x5c44883e517c2 0x224c032888d096a 0xbae28b8c268593)))))) (q (q (q (q (q (w 0x1db439682ff10d5 0x7644238273185e 0xf5c1e585830cc6 0xb241cc8ab90aca) (w 0x5c35782eb181a 0x78444b8205096a 0xc1e0f08a6d0593 0x5c1838517189d)) (q (w 0xb260f082c900ce 0x81400b85670d89 0x19c16486191802 0x166c36f430787ae) (w 0x286403383071122 0x19c30780170d52 0x29947478cf4860f 0xcae0f0806510c6))) (q (q (w 0x7644f58a230db5 0x12b43b6872d05fe 0xe8c435884704e6 0x71c32f88910cc2) (w 0x2fc1b8837908de 0x75c32388bb0d4e 0xcac6da89c10526 0x178c55c839907ae)) (q (w 0x12d435783070bca 0x1944468017040a 0x153c16486191802 0x1aa2183c1e100ce) (w 0x3a345bc859b017a 0x2ea436285d9127a 0x5c1028067060e 0x2f616486191802)))) (q (q (q (w 0xcb2102c65f0591 0x12c461d876d1756 0x1984435884704e6 0x1a6c30743078d5e) (w 0x22441d183070657 0x224c1f282050ac2 0x259c26e8ba907ae 0x300444680bd09ee)) (q (w 0x5c03382c90c32 0x19e0f084b500ca 0x2f603386591345 0x19c102c65b1345) (w 0x19446f8d628593 0x33e2199c3e5096a 0xd04128800f015a 0x15cc01e8c250b6e))) (q (q (w 0x22e42ab83a316ce 0x277c3b487af11fa 0x12bc3b2899909ea 0x224219bc3e508f2) (w 0xccc19b85f916ce 0x11e413784b50592 0xb2603380bd112e 0x21440fb8b111639)) (q (w 0x225c16480d101b2 0x137c41184b5017a 0xf9403381e11346 0x6f422e854e817b) (w 0x145c0328a5319ea 0xbe44d184d50732 0x218c00b81e100ce 0x177c62240bd817a))))) (q (q (q (q (w 0x13541cc80170a2e 0x2f444982f91346 0x19e0f0806702ea 0x2f628d81c30a99) (w 0x259c478819b04cd 0x2f441d812902f2 0x78600b806703e6 0x237c32c89af0965)) (q (w 0x2ccc374896d040a 0x784737882301b2 0x5c35780bd1076 0x7cc4d1806700ca) (w 0x25dc25941e191d2 0x1e3c2ab8b38840b 0x2bb474a426788f2 0x99c44942c9837a))) (q (q (w 0x2be435185bd0c62 0x1944b3854908d6 0x283c44a880d0876 0x196444b865b1122) (w 0x7cc0f088510592 0xbe64d1801700ce 0x21ec09882b10691 0x218c2e181030432)) (q (w 0x10746998a651126 0x1db43b486d50eb6 0x6ec41d82730966 0x203421d854d036e) (w 0x19744358a0f112a 0x11e4032865b11be 0x21441648659112e 0x5c03381f303c2)))) (q (q (q (w 0x361c43d41039346 0x18043b2823b1332 0x22544d180670966 0x5c0f9851b1076) (w 0xf4c34443338432 0xccc13989410906 0x170c2e285e10d36 0x13dc62388930b7a)) (q (w 0x225c23c82f90206 0x1964435889111be 0x19432e865b141e 0xb24406843b1346) (w 0x19c0f981e110a2 0x1072081c895002e 0xbe61d184790f46 0x2144164880d0876))) (q (q (w 0xf7c44a806703c2 0x40c00b81f309ee 0x268c0fb89a31802 0x14432e86da83ef) (w 0x153420281bb07e2 0x214408181f70a92 0x268c033806503c2 0x141c3a1410383e6)) (q (w 0x33e067811a83c3 0x7ce28d81b70a99 0x35a20fbc94f1d29 0x192433c8a890656) (w 0x211c13986d08657 0x3614258433390d6 0x15542b6879d0ed6 0x191c35282dd065a))))))) (q (q (q (q (q (q (w 0x1b44431833503ae 0x211c13985850b42 0xe8c330860f10d6 0x35a44b38a331122) (w 0x6ec44b8b151512 0x269c00b806703ee 0xcb608184791802 0x35bc10c81251695)) (q (w 0x1cac3d787790b6a 0x320c15282fd0e52 0xf942e284f70d36 0x2dc45d80cc866f) (w 0x19142518c83019b 0x211c13983371ad2 0x1abc32f866110d6 0x19c0fb81bb03e6))) (q (q (w 0x40c2ec8893134e 0x33405f4337802e 0x33628986450946 0x1ca440b875b00d9) (w 0x211c19982fd0cde 0xc1c3308d83094e 0xf9435785670ac2 0x19c6b484f71126)) (q (w 0x2fc15289a70206 0x218c164829d08de 0xeec6b4869b066e 0x6ec2ec80cd0732) (w 0x269c44b81f303ee 0x5c19685e300ce 0x40c23784791802 0x1b623c88971a36)))) (q (q (q (w 0x1842066ca2110c5 0xf0c0fe429d84c2 0x2d9c1d1878f0e8a 0x13d427782270fae) (w 0x1ec43cc875d0ef2 0x1a2c2ab85b10f5a 0xf9433381030be2 0x5c4d38659112e)) (q (w 0x101c59a86ea83fb 0x5c2de8b63080a 0x3292183c9a700ca 0x75c1d182611e62) (w 0x1aa43518a190c62 0x224c2ab806d002e 0x224430c8563060e 0x40c4d38c0103ea))) (q (q (w 0x1a8c3188266865b 0x5c196842b04cf 0x158c18388931122 0x269c600861903ea) (w 0x99c00b432d8206 0x158c18388931122 0x269c600861903ea 0xcb42cf8ba30206)) (q (w 0x282a133c103134e 0x15cc314853305ee 0x23f44b689cf1862 0x1dd41d18c471876) (w 0x99c27b84ef0eee 0xc1c44983e50aae 0x158c448866700da 0x269c600861903ea))))) (q (q (q (q (w 0x7f444942678206 0x224413385c50bb2 0x1b4081801703ea 0x34cc1d38b9083eb) (w 0x13dc3ea85490856 0x13d427780ad044e 0x273c3ae87790c52 0x155c2d887ad0f62)) (q (w 0x22440fec3e50cce 0x300432d85c50d16 0x5c033806d03ea 0x5c08185d91126) (w 0x99e1f28ac6844f 0x7d4033832b0205 0xa745e64307802e 0x1a2474d86a50c22))) (q (q (w 0x40c0338017060e 0x2d1c27a429d844e 0x167458d43078ada 0x7d4113829d0cf2) (w 0x61a113c0170206 0x16c42e2860f0b0a 0x1ddc3d781030aae 0x61e03683e509de)) (q (w 0x12cc17f839b1469 0x1abc435884704e6 0x22442cc8663053b 0x1dd4396896d030e) (w 0x15941f284ef0ef6 0x259c2a28bbd1126 0x6ec036806509ee 0x5c033810303ee)))) (q (q (q (w 0x61e113861903ea 0xa76393896d0539 0x16d410c8b6d1019 0x1b4331829d0f5a) (w 0x89c0fb81bb0592 0x7d400b80670206 0x4f2199c3e5065b 0xe7c01e844903c2)) (q (w 0x13d427780ad074e 0x1d743bc8629083a 0x16c43d687b1139e 0xf9419988910aae) (w 0x121c44985650b8a 0x1a8c21586070c16 0x61c2a48d691412 0x7d40fb806d02f2))) (q (q (w 0x186400b80670206 0x1d6c215878e827b 0x188c27b87cf0a92 0x2d8c449855704ce) (w 0x19c03285670ac6 0x7d430c82eb00da 0x18c411380170206 0x297c4064187827a)) (q (w 0x166c308829303c3 0x112443d837503ae 0x19c08181f70592 0xa72133c1f5002e) (w 0x198c1ba81d70b36 0x4b43ba887b002e 0x35641af826709ea 0x19c0fb81bb00da)))))) (q (q (q (q (q (w 0x2244331886b0c62 0xf9430c8565030e 0x2a2432684611126 0x4f40fa82270206) (w 0x182c196412d802e 0x224409685c50c0e 0xf9430c8565030e 0x259a096c1031126)) (q (w 0x99e2a4869b1466 0x5dc1f8899303c1 0x150c17e887b054a 0x188c3e9872d04e6) (w 0x4b42ec8b630aaa 0x198c435884704ce 0x19435781871122 0x7dc0dd82c900da))) (q (q (w 0x89c30c82eb00ce 0x18c400b810303ea 0x4f666a812d827a 0x1e3c13983a30409) (w 0x1b42a4842b0cc2 0x19c08181f70376 0x4b444b81f5002e 0x61e09e88931122)) (q (w 0x30ec0f0c66104e5 0x61c27b83e50746 0x7dc0dd806d1126 0x7d400b80670206) (w 0x4f4448812d112e 0x1dac0f084b2830f 0x15541d1856d0f3a 0x2f7428b858516c6)))) (q (q (q (w 0x61c2ec8b151ad2 0x4b444b813d1122 0x7dc0dd806d00ca 0x7d400b80670206) (w 0x259c2a28bbc80db 0x1a4025827e825b 0x184c4b383db013e 0x2f414a85490c2a)) (q (w 0x1d4431880d08ce 0x5c4d38851010a 0x12e036810300ce 0x7f432d8aef10e1) (w 0x36d42e2865d1006 0x1a2c4b3859d19c6 0x5c28d851300ce 0x11e4277877b1222))) (q (q (w 0xf94081804b1802 0x218c2a2819909ee 0x338a034c08500ea 0x1a4428409f8bca) (w 0x1dfc3ac406980da 0xf941d1878f0eae 0x2f432d8812817b 0x119c428807508f2)) (q (w 0x19c03485490856 0x40c0258c0100da 0x20545fa8a0880d3 0x1184233885100ea) (w 0x205209ec54908b6 0x345c4b34187825a 0x1d44318187052a 0x4b442c4187810a))))) (q (q (q (q (w 0x5c034813d030e 0x1864036806700ca 0x7dc081804b1802 0x19e0818067002e) (w 0x225a034ca0f16c5 0x224c1f2865905f2 0x102c32d889100d2 0x12c03280170856)) (q (w 0x225a032c4f70206 0x161444986591bf6 0x2acc30a8e8d1122 0x12c00b84f700ca) (w 0xc1a032c103052a 0x4dc44b84790aae 0xf945e8887b0482 0x179444983a303ae))) (q (q (w 0x3a3444885850b3e 0x5c55986150c26 0x1b4428804b0206 0x224c16d80bc80d3) (w 0x192432d8a091122 0x194034842b1792 0x1d4431880d052a 0x5c0338851010a)) (q (w 0x5e025806d0206 0x1852025cd0b03ad 0x312434440658b3a 0x5e00b817480cf) (w 0x221a034c47909e1 0x25541a3406d9b02 0x66c0368137156e 0x2cc40cb8851175a)))) (q (q (q (w 0xe6c66d801d17f2 0x8640eb8d67084e 0xfcc1cc89fd0942 0x13dc5c2835f0916) (w 0x1a941ef8b4f080e 0x1a0430484250d46 0x19642ce859f0cf2 0x2f63138a0f0cba)) (q (w 0xa6c0aa81990ddd 0x5c1f9804d0506 0x2eb421283df00da 0xe6c2f2865910a2) (w 0xcbc21381d31926 0xc3c51c865d1a52 0x189c49e860f0bc6 0x1a2417186a709ee))) (w 0x26c64b017a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(11,129),(17,63),(18,1013431426086387873),(22,74962256289190918019350625),(25,4381495706021261492624337325392006),(26,516155),(36,74961887142613322904313953),(37,833264898922635436),(38,5132066196709703843582751123349662),(42,38690238458685341567229974),(44,9150620989088540393569),(48,132505043869767),(49,9334975834338937225364),(50,1121528812326690992),(51,626472924513770026206316077240),(52,190223229878298),(56,576523980396544026),(68,936862532349608070),(74,544756790596415182150296567953),(77,6494033124652764766344),(79,9335174030109359808685),(80,85771571437601),(82,109416715953224384858914863),(83,103912170577947),(87,28110587807869520008265734),(89,534854176828936409132123234440),(94,626472924403053538464597934287),(95,9150684072475383972018),(96,132503701938349),(99,711654513434615946),(100,55617266144289887205113992),(102,1035927981263085614),(103,4381525415372983356216728001593480),(106,190223229730842),(109,132503029792784),(123,97318524297328),(125,1540345435662475352),(127,819742004003135622),(133,8671005645374336917638),(134,1139544860908789941),(138,12416393279),(143,65288746528713412862705809),(145,824246153520562329),(167,4243124977508542398470),(168,123709286916303),(175,4949452702198146668784348896100498),(179,557138306314228841378277933192),(181,88521357369437),(182,71031291808897980798419078),(183,32039633637626512138633243),(187,1058448728715944075),(189,104584701487576381533724703),(192,13355960682153647923242),(194,126451555590243),(198,716157013416132753),(200,2515296122368783587787465577086982),(205,86871888822305),(207,13356370514118053781546),(210,12987016787981636984849),(212,83565098557457),(228,123155906789409),(231,222104838832168),(249,1139534415279677597),(251,1139543211977146528),(260,79171347030041),(261,15637799081),(263,455612715245090992391564951686),(265,190229135646746),(266,9187577554574280925337),(270,32340684347767820887670790),(280,96768768712843),(300,128452353101016640017219596),(309,131951059410991),(313,12215058455),(315,121509860958346),(325,100615985512583),(332,1414190210337841178),(335,131953275027600),(336,128650578813027),(339,11585118260682304167978),(350,1058442681200779430),(353,10469236763),(354,1139544860908814445),(355,1094477525197996179),(356,1139534415279677585),(365,2039891),(373,9335169527061703041229),(376,842258351462817825),(378,777497072587320667857341505563),(385,9150688575525389566132),(386,837765749569536138),(388,1085496717577986172),(391,1053956675907190955),(399,299606879753503323454850826265),(400,2103172047373022330904),(405,9335174032310597853400),(410,9335169526511208620205),(416,7505387856700126030729720984199195),(417,1414163272303001642),(418,1414163272303001626),(419,1414163272302936090),(420,1414162721943142426),(433,626468388938756412872705859722),(434,14314948153214964662301),(438,1558296054108479517),(441,842273747041992855),(448,129205167022126),(449,4722780854721253335069),(450,10551803340134145040406),(452,1396146674501828639),(453,93693780387187691532574747),(454,15033630809),(456,220457719136328),(469,103375185313602399072010312),(483,626472924402976965725456310443),(484,132506990485703),(520,103366643605651),(529,114363101438023),(536,16309141575),(542,13577366650333038387277),(545,1062978719843835950),(546,9298240006267967332527),(547,33853465102418673280843848),(553,76473524289237686672826575),(558,123709286916241),(580,1085468127255675049),(585,124523639479311455545344020),(587,9187564045975697391823),(605,1499238),(610,8634112168221497196715),(620,136903761952921),(624,14832836817),(641,128656753115207),(645,1837537373954220104),(656,1666395641519497271),(659,12987016787981636993041),(667,71032730677460326759514268),(668,8929070911222122463402),(673,11437499272096421175318),(687,5132066197616804036663893900624056),(700,1085495618804785327),(704,127006949105834),(711,37783396483989687744757812),(713,7627077366491404415415201427030088),(714,891425031574052344718489354278),(745,33853944816841031007174696),(746,61147003124512628533347499552801423432),(755,9187564032779745624237),(756,1139531665762648237),(757,9335151511563211866284),(758,623996742093032377854448730280),(781,720663361822539914),(790,15235178663),(801,103916265373864),(807,1135043461982863577),(808,1080977166776803345),(856,28992077886),(863,213856219643910),(864,126457730384006),(865,216055242899462),(867,213308745809960),(868,222652312666118),(869,224851335921670),(870,1842038771873669164),(871,1139539913509036205),(873,3514655),(874,3547451),(875,38690238400125903772926012),(877,819742553691848843),(880,3416349),(881,3547421),(886,4427475311459307946008),(887,4722645738484282941462),(892,216057524879400),(893,218256548134952),(894,220455571390504),(895,13356005721448724906026),(896,3187043),(899,3186987),(902,2711851),(903,3187015),(907,3481903),(909,3547439),(910,37783396502006285545832488),(911,17531416866987303042629638),(913,168780672630856),(915,3449143),(918,3547447),(919,6752224489640446550161),(921,4612231017208178163741),(922,3416379),(923,1013430876934234265),(924,2842939),(925,2596457950851484390713205973286944),(926,218258695880776),(927,130307833077937),(928,3285347),(929,3099395317538511470598),(931,222656742391880),(932,1585355587641417808),(933,111227595520068409375907920),(934,224306009833544),(935,563003285641347104),(936,30830486416546749686562822),(937,32039633624114613744893962),(938,8855364996965891448886),(941,3481935),(942,3514703),(943,1139547610023583904),(944,222659225526348),(945,3383639),(947,132503433502889),(949,3514711),(952,13356005721448725102666),(956,3514715),(963,8486344547104015343750),(964,576493741612089370),(966,4722735818725717950495),(967,1504261106326700111),(972,3449191),(973,9335169527061367455956),(981,3416427),(983,3481963),(988,200666509836360),(989,37480832969660159670714408),(990,623996742093032377856596467912),(992,129208052998283),(994,1414199006430904349),(995,6789226075725204021383),(996,3383667),(1000,1666395091227172914),(1006,23287824446),(1009,76473450479738993235148974),(1010,123709286916174),(1011,4722848418612812308542),(1012,1085496717645291693),(1014,25569525822),(1015,63145794036037720617211347521329856569),(1017,544988887400448062),(1018,9298244509318241452204),(1019,27918336062),(1020,28186771518),(1021,28455206974),(1022,23019388990),(1023,36573880323514957748928556),(1024,7140032177226189380179675566579744),(1026,1085491219281461295),(1031,69520835587210740887519367),(1036,6936818045460759527558),(1037,702645114417979425),(1045,7626810007715158032248881940398136),(1046,86871619936289),(1050,1558374127755739162),(1056,6936818045462168944774),(1058,38690238436166247341850686),(1059,136351656902713),(1061,138548934877277),(1063,837756402310529047),(1074,138555110064257),(1089,9298240005716869087291),(1105,9298240006266692165771),(1106,8965964399368870363290),(1117,139102986346675),(1120,1558296054108479519),(1123,626472622208528154501192302766),(1125,3394570237169742635030),(1126,12765867562365744808015),(1127,1085497266797142217),(1131,13893189833),(1132,4612194984014522073136),(1133,9150621011627119288416),(1134,132505379922118),(1135,15436726343),(1136,129206509478033),(1137,3449209),(1139,12618662940678902448150),(1141,316949224343182217754622492704),(1142,13872496542763753201752),(1143,27717009470),(1144,1013428676904296593),(1145,4722911482202137542712),(1146,23690477630),(1147,4722803380417380991008),(1148,10604380239),(1149,13825720464),(1150,3481959),(1151,38689869460746876463071270),(1152,4722911475605067776056),(1153,4464634545523806371902),(1154,9150670554528803823816),(1156,113813212455110),(1157,34456525915544701768908806),(1159,116562259992721),(1160,3547423),(1161,129205167055014),(1162,91277699689437103546294314),(1163,28723642430),(1164,4722645736836559159318),(1165,8855491084563197567006),(1166,10738720915),(1167,87971601784967),(1168,1139543211641249949),(1169,12215107647),(1170,7140032177226189398194074076061728),(1171,4722911482201734832153),(1172,1094477525801844870),(1173,123708951281809),(1174,123705729663121),(1175,4237642543515028428393852329292736487647207468),(1176,76171182140359338062487722),(1179,9335169527061702738093),(1181,88521223381088),(1182,1139543212648366288),(1183,1139543212648317130),(1184,1013424278857834649),(1187,1085491219751624864),(1188,1139513522008596634),(1189,55314591967526261657600136),(1190,3514721),(1192,3383643),(1197,102814874558598),(1198,12802616916633994494044),(1199,9298240005718076661856),(1200,87421711769734),(1202,1139534414675706009),(1203,139103322218696),(1204,85770296074299),(1205,2810167),(1206,3449175),(1207,157785422086166),(1212,1117015865104736310),(1213,6715330999843625779334),(1214,3416445),(1215,102815075917963),(1216,213310893555784),(1218,101716571013289),(1219,87421711753363),(1220,842261101920067731),(1221,842269349062525062),(1222,102815008776326),(1223,102815008735371),(1224,12215238719),(1227,1139543211977187537),(1228,3416411),(1229,2842967),(1230,517964540588638234),(1232,1896072624640409638),(1234,8301989706252201984112),(1237,1499250),(1238,127005875364010),(1239,1982547),(1241,13208413754460270542886),(1242,8633787858466026315806),(1243,8634085096041432768608),(1244,1008892084880662555),(1246,1288059732145463322),(1247,9150670557827942449320),(1249,138553498763357),(1250,109412398870107954765848623),(1251,13356005721448725102671),(1253,127007553347719),(1254,8929070911221921120426),(1255,3449203),(1256,128656753606794),(1257,720663362091008147),(1258,74960116115567355374223382),(1259,8633918497494601515146),(1260,17833685210871661313736710),(1261,1918659564040838266886),(1263,3416435),(1264,1139543212648112304),(1266,100615985488010),(1267,114363102060679),(1268,13651153631026661179442),(1271,132505379938511),(1272,123160135016604),(1273,100615985512595),(1274,13208332681418425950255),(1275,129207784136843),(1276,72846488503903778604712080),(1277,111225640025575111036100625),(1278,1139543212648317098),(1281,129205167063215),(1282,1139514622124327080),(1283,139102985822269),(1284,1139544862318485724),(1286,94018982895755),(1287,2040035),(1288,16242204855),(1289,1859767),(1290,109411541598346),(1291,1117027414004408500),(1293,15906234541),(1294,12685009069),(1295,11745444009),(1297,1053944579131490459),(1298,11585073225236054728730),(1299,8855364983771751915550),(1300,4464548965584470523936),(1301,132505044328583),(1302,1103514961828012178),(1304,4722848401019082522671),(1305,1085497268072218825),(1307,132505110683753),(1308,102816753819818),(1309,1612416766616289350),(1310,130304208887976),(1311,1085491220020134095),(1312,102815075917958),(1313,14020088508102268911676),(1314,842273747646120104),(1315,138546049294443),(1317,136349642858551),(1318,129757137567868),(1320,9335092956520846590159),(1322,13577366650333239574576),(1323,9298244509318174343337),(1324,121510599164104),(1326,96768768565387),(1327,11677589521),(1328,1080963428250878096),(1329,129205167054897),(1330,13825605679),(1331,11409866798),(1332,9150670557827942711496),(1333,1013430876397363357),(1334,136904298930380),(1335,121510599196879),(1336,1892472),(1337,13960298574),(1338,8965964399368870273158),(1339,13872528070710124806169),(1340,128658296430691),(1341,114363102093451),(1342,129204361674891),(1343,1914089222441615402),(1344,9150598484839198097560),(1345,132502896582791),(1346,9335151511563212128460),(1347,1085491219147604166),(1348,132506252378321),(1349,123709555318944),(1350,1117016416404635800),(1351,1094477526070542490),(1352,1135030814645682332),(1353,139104060383445),(1354,123705729695889),(1355,102815075917981),(1356,1013412731167121555),(1357,819734300642893855),(1358,10551816850933027127321),(1359,133056142303399),(1360,373840555345526790),(1361,4612231017210124419128),(1362,4722803382616941117472),(1363,576511335341735962),(1364,576511335341834302),(1365,563003285238792254),(1366,3099408829990284967942),(1367,139104597278893),(1368,9298244509318241820880),(1370,38689205292379185615208470),(1372,123709622419609),(1373,132502963167313),(1374,12765628837498754162717),(1375,134702725243050),(1376,1558314197057093658),(1377,13960339531),(1378,38689205310397982976507930),(1380,32039412254177976394006534),(1381,1139539913509298381),(1382,87421443293329),(1383,4722645723640808816662),(1384,12987052816778052313120),(1386,8855473083357954695207),(1387,576509135513174038),(1388,4722929496601989447742),(1390,576509135513116703),(1391,132506252337354),(1392,9298240006267967471818),(1393,1711436585662947388),(1394,576493191252230170),(1395,10671570977),(1396,4722911452513108901913),(1397,132506252337350),(1398,1013428676904345745),(1399,1288059732145463325),(1400,932356184211669127),(1401,123705729687687),(1403,76473708761179823231574216),(1405,13208413754460270772294),(1406,1053929179525505054),(1408,1058469621718966472),(1409,1558296053571608607),(1411,132506923425997),(1413,373842204814802950),(1414,1062978719843991756),(1415,100616052662425),(1417,76473708761182573486997692),(1418,1139544312227045589),(1419,4722803382616404246560),(1420,123709354016928),(1425,1135039612953682121),(1426,109412145684615),(1427,87971601817739),(1428,121509995208909),(1429,3911169165215450349574),(1430,1085491220019650705),(1431,123708816728209),(1432,102265051635847),(1437,4243124979158011674630),(1440,190225914150986),(1441,8264857502583775559738),(1442,563013731605790780),(1446,1032480683002443316612723081298),(1448,70730646886592248752464072),(1450,940939013525417482116043071517),(1452,1139544860908806301),(1453,1540284404378034201),(1454,10738720791),(1455,4464548965583262318617),(1456,1878064824006230098),(1457,9335137998015013961932),(1458,63140926257732844179407098236942032968),(1460,100616052662407),(1461,11812552750),(1463,4381495706021261461097490666356870),(1464,10551816850382935760913),(1466,76473745650166570851860680),(1467,1558314196050108445),(1468,1139543212648267957),(1470,132506990542953),(1471,1062978719844114637),(1472,2596457950851410630761257678528574),(1474,139103053611165),(1475,76473450484245341574242449),(1476,87971601760283),(1478,114852565094406983399596124),(1479,235851150311446),(1480,213856823689222),(1481,8966180598543021744334),(1482,7627107077052457967525339046019156),(1483,1504253408134668358),(1484,1378133375638200343),(1485,1630361895557636173),(1486,12655042961845294792792),(1487,76473192009122789901680778),(1489,132506990739537),(1490,73146911988722182323912850),(1491,8929066404872709161106),(1492,1139543212648243401),(1494,100066162573335),(1495,1058449279075721355),(1497,3062515342392621785098),(1498,25390357135280415329935378),(1499,1540287703315791951),(1500,100616052662410),(1501,13577366650333038239821),(1504,87421711761553),(1505,7674696811761380884625),(1506,1139544862318362829),(1507,1085496717980852429),(1509,1585335794821406800),(1510,101716906614956),(1511,1139539913106481325),(1512,1139547609687875765),(1513,4722888963654916128830),(1514,1612416773058781222),(1516,1139539913106366621),(1517,65288746528717261354746001),(1518,9335137998015416770772),(1521,4722884453457547878462),(1523,8892393620597372199057),(1524,1139544862318100653),(1525,8670987639222433071242),(1528,13893156939),(1533,76473708765686172778922184),(1534,9298244509318241714383),(1535,13356379571894910541922),(1536,2039922),(1538,1612398074985767010),(1539,121510599155912),(1540,9298244509318241714379),(1542,1139543212648243404),(1544,136354476007629),(1545,932353985255563403),(1547,132505044304017),(1548,1666430276136091730),(1549,62476312257366017395436919340032163912),(1551,13208332681419164295238),(1552,127007486197895),(1553,837770148085915803),(1556,130306356682952),(1557,626472622208523650349258932396),(1558,114363102470279),(1559,188024206589974),(1560,188024206590022),(1561,111225898316026437949849648),(1562,1540287702913114134),(1563,8892380105950736294048),(1568,8892344074954157195424),(1569,1139547610023592096),(1573,576493741612023834),(1574,8892375600151817486536),(1576,1121520016837714127),(1577,123705729687702),(1578,9187325328253854843050),(1579,12987084341975443939360),(1580,1058448728716075162),(1581,94018647244934),(1582,114852675792881974466011165),(1583,927841589400092719),(1584,123709890822301),(1586,13429788193594314203180),(1587,102816485294234),(1588,1058472918307430539),(1590,927841588460568607),(1591,132502896590993),(1594,1035927981598785670),(1596,109413152407687),(1597,124807925784691),(1599,132502896558225),(1600,123707608785053),(1602,4722848400468722704410),(1604,8670987641421523443850),(1605,65287787225962336526409864),(1606,1013430876330262673),(1607,720663362091049113),(1608,127008626122806),(1609,109413622153383),(1610,8117414157133615882380),(1611,1558304300445851674),(1612,128106460790951),(1613,7708187196958688130282974519984208),(1614,1040428282691272873),(1615,103366643761299),(1616,8670897558983347134623),(1617,1085481323207401670),(1620,896344759033901351275193958474),(1621,1135011021960085660),(1623,98416425255046),(1624,114852675792886373519163437),(1625,8929066404873044705419),(1626,8633913996643820191879),(1627,720663362091008139),(1628,10201538649),(1630,87971601784979),(1631,129204025663563),(1632,1612416766616289318),(1633,1878064824006098994),(1634,4722645732437975711782),(1635,11437499272096421175334),(1636,1008885487811289135),(1639,100065759912075),(1640,100615985512586),(1641,7490224873471770607772),(1642,1892466),(1643,1013428677307007133),(1644,716156463526068362),(1645,128108541304966),(1646,1117005966950203423),(1647,126458401448070),(1648,9335142502161846821044),(1650,129207784546474),(1651,1540279456575709215),(1652,123155906691105),(1654,5801279234161443803774831137636384),(1655,1085496717980573866),(1656,76170628643448889009602715),(1657,113257281757265),(1658,13825720367),(1659,164378196393990),(1660,17531121683048928624328710),(1662,14020088512500852023325),(1663,846779545692659851),(1665,9335169527061300076717),(1666,9335169527061367193780),(1670,103915929854120),(1672,1053944578527420462),(1673,102815008759955),(1684,12483739711),(1685,76473487157030168680571050),(1687,9335137998015349260457),(1688,842273747645841542),(1689,1504261104783188038),(1690,8633913992245169881247),(1691,806231754809622662),(1692,1139547611231781052),(1693,927841585709244470),(1694,8486321992267675230262),(1696,96768768680071),(1697,127005338452103),(1698,7674638261117061898385),(1699,138553297805468),(1700,91819959640199),(1701,7651057735),(1702,1058448728514551943),(1704,1139542662825058485),(1705,127005405601927),(1706,96768768532615),(1707,132503232192687),(1708,1139540462124204220),(1709,1085496717980590253),(1710,1085497268139139241),(1711,12987016787981905813536),(1712,13577348635934797389872),(1714,1121528814205984944),(1717,1139544862318485692),(1719,1558304301116940314),(1721,1139544860908757149),(1722,1117024664621359272),(1723,13355929156955920621615),(1724,139104060145757),(1726,123708951314577),(1727,9335151509361906786461),(1729,1116992773347287094),(1733,1117024664621293736),(1735,136354475475033),(1736,1135035757279961163),(1738,824257699667894444),(1739,12281716825),(1740,129204428857483),(1741,1085491218744606873),(1742,128656753631370),(1746,75263159357832243644145800),(1748,1139545409590984885),(1749,1121528814205788361),(1750,87421443252359),(1752,2877899250978227568646),(1753,128657693171867),(1756,13208386729564038815782),(1757,837756952335532167),(1759,1035941724151701638),(1760,130305752514731),(1761,100616522424474),(1762,13208337187767436369967),(1764,114912791191690),(1765,824246703410618515),(1767,1053968770534555782),(1768,85768416796697),(1770,76473450479738993033724076),(1772,103366958002688528731947014),(1773,114363102445643),(1775,1499256),(1776,1008908579233275962),(1777,113643749955257346237980728),(1779,1630361895557521450),(1780,500184299868763656465291255862),(1784,100617126535303),(1785,1540297600731914262),(1786,139100906021032),(1787,626472622208523650349258932401),(1791,114363102224523),(1792,4612231017210392854588),(1794,1035941174596657182),(1795,1139513522210095258),(1797,846779546028318867),(1798,1008919573410086987),(1799,614085966194320428728758779936),(1802,86871888060443),(1804,1085495067438088337),(1805,1396146674501730335),(1806,129205167055017),(1807,1058448729051619463),(1808,87421510426759),(1809,93694038682141518159069203),(1813,708171222568765808353030750240),(1814,720663362090975366),(1815,13208805619304965660710),(1816,9298240006267967193133),(1817,846779546430816403),(1820,940873120095325175170542043217),(1823,1914089222441812010),(1824,12987070839973862440977),(1825,27717009467),(1826,1067482318263410859),(1828,1085496716705767594),(1829,1013428677307007121),(1831,1013428674152865937),(1832,123705595469969),(1834,1053956123466481799),(1835,8634112168222034092202),(1836,7708172342585058639872488351555610),(1837,127005405601961),(1838,1751930493697449994),(1839,1013429227197423769),(1840,1013430876934668495),(1842,921139219441970303187357696050),(1843,9187577559522083152025),(1844,8302025743848803926161),(1845,1121528813467697312),(1846,123705729720470),(1847,123709823328401),(1848,4722884429816101527578),(1849,13872496542763753201720),(1850,1085489020795486384),(1851,11437526291494759424041),(1852,8892389092256384262289),(1853,299598718729367594470465421318),(1854,1121520016233693344),(1855,9187491980133442781341),(1856,1121520016233332893),(1857,3911169165217732329512),(1858,9335174032310597722319),(1859,8195009592078595304595239553302568),(1860,222654258995218),(1861,1139544311153205436),(1862,1139543212648169648),(1864,1139540463197847709),(1865,16624648679265192862998538),(1868,129206173704365),(1871,4722848421910810181674),(1872,38689869460746876731506730),(1874,1121520017038999712),(1875,9187564039927443488925),(1876,1134960438317400096),(1877,103916399558813),(1878,203417436708914),(1879,10603585553),(1880,32039633624114613744893979),(1883,11812519982),(1884,401447),(1886,96218878656657),(1887,13208332681419029930031),(1888,1121528813870096557),(1892,1121528812259319953),(1894,13825089607),(1897,9664061471),(1898,4722803366120508350489),(1899,9335137985368885264541),(1900,38689795628726339617931296),(1901,1139543211641364653),(1902,1134986277444886544),(1903,1134993974026280990),(1905,25390246441282633933602822),(1906,4722803374368858832922),(1907,76472675437228434505547921),(1908,86871888846983),(1910,76169041687462014811029536),(1914,1666395090622832695),(1919,38690238458685344386269246),(1923,10469777501),(1925,1558304300445458443),(1926,98967926169768),(1927,128105185681579),(1928,108203104088588605979025455),(1931,83569393541151),(1933,9150422813660022513722),(1937,1035941170838364191),(1938,21270163250965454835942610632910028832),(1939,1135030259722166361),(1940,1058470170803527819),(1941,38690090848697359949873208),(1942,1103514962096447634),(1943,14905478146905801613352),(1944,1085497266528452713),(1946,716158662213771398),(1947,9150598484838728335512),(1948,623996742129880789318294290492),(1949,8892344074405005230233),(1950,1085491220019675289),(1951,111225787635561995961163824)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2567298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10946d986db07e5 0xb8c19786a7009a 0x24f432e864b0d12 0x13605e860f0bc6) (w 0x292036c4790965 0x264443187f70f56 0x29ec63a82cb06ba 0x10941f98003000e)) (q (w 0x17142f1830f009a 0x5c05e893d0c1e 0x13632d865d0cb2 0x29600b8b17111d) (w 0x116422a8ce90856 0x208a05ec04d0046 0x23dc0eb84c10662 0x10ac557888f002e))) (q (q (w 0x8c22c845519d2 0x3a14353806705c6 0x2f602680bd09ee 0x40e2cf8d5d0d11) (w 0x10ac096c017162d 0x247c019413d9a52 0x116409e81991036 0xba41b8888f08a2)) (q (w 0x19740eb82e306f2 0x1a8434f810308aa 0x196473888b08067 0x21bc41f887f0262) (w 0x28458b4103802e 0xdec1ba8d290206 0x197400b835f0066 0xce215845908aa)))) (q (q (q (w 0xfcc004815315e1 0x64c0878cce8207 0x43e0018dbf032e 0xfcc08180050d81) (w 0x2e142af8539021e 0x197422584511d0a 0xcc32c856313fa 0x4f62ec8d588207)) (q (w 0x43c1038c9313a1 0x3a141e3855f0502 0x556228813d0cba 0x5547428be90989) (w 0x11440198103027a 0x40e74286a68067 0x5563608b250851 0x26441f980a50332))) (q (q (w 0x10ac22a844b04de 0x3a14033810f0cba 0x19a052c0330cba 0x43e32e8e85021e) (w 0x1a8c2f2860b0095 0x3a1403382e30cfa 0x2947428a088097 0xcc081804b10c6)) (q (w 0x12e1f986c08067 0x55425181690399 0x12c00283f3090a 0x27bc32c81d70662) (w 0x19c35182e30bca 0x40c0878e851412 0x115422c803309ee 0x130447b40338896))))) (q (q (q (q (w 0x13401980bc8097 0x101458640338cb6 0x974354404d8b7a 0x19e2f289fd0fd2) (w 0x29631289cf0ff1 0x12ba019c0331119 0x8aa05ec4c701b2 0x3af2081c3eb0e1a)) (q (w 0x1dac259410f8466 0x5a63f6869482ab 0x245a0bac3750bd1 0x330c3fb4187802e) (w 0x13d47858ee283c3 0xe744cc85050a02 0x1e343fb87e7074a 0x12ca0fac47907ca))) (q (q (w 0x184a0fec4f50836 0x15f4141420588b2 0x29fc3fd42278b7e 0x366c6308f3c8457) (w 0xac07a894a8483 0x99e27e853a8057 0xa760c486d3030d 0xb8e1af84f702e1)) (q (w 0x33e1ca83d1019d 0x5a62e386b502d1 0x23c2174c1bb12c9 0x39bc17cc96709ba) (w 0xc1e00b88ee85fb 0x13d2187c51b0a99 0x192c2f5432d8c42 0x2afc352432f83aa)))) (q (q (q (w 0x8ec4fe433386e2 0xe76304827e866f 0x245a120c1c10481 0xc6c479439f8eba) (w 0xede21588f6874b 0x2c5a115c3e50455 0x5c35843c789fa 0xf464d78834879f)) (q (w 0x21cc1edc479192d 0xf6c42e43dd90da 0x14821edc85310b2 0x3a467385430cda) (w 0x273c4b6877b0e5a 0x2d421f5c4790eea 0x22421f8c425080e 0x8642e0440595f6))) (q (q (w 0x3410f89da880f 0x1cd45678347007e 0x1d32206c0350fee 0x1e3a20dc4b7097a) (w 0x5c5524435873e 0x197c2b285828893 0x18341058d8a8897 0x31d2226c65b0b06)) (q (w 0x264151444f8b02 0x117e00b88f688b7 0xe8c56b4469806a 0x11b600b87f888d7) (w 0x18cc56c448392da 0x126e2ab8bd28917 0x1fda24ecd511855 0x153a251c0170046)))))) (q (q (q (q (q (w 0x301c646450794de 0x14966be8e4b09ba 0x2e92299cf17111d 0x373a0bbc177047e) (w 0x5c74f4539803a 0x157e00b87f68a8f 0x26fa2b0c0171461 0x2b920e8c1d10bca)) (q (w 0xec42c145818562 0x165e35a89168763 0x150a2cdc2931939 0x303401945a192d6) (w 0x125e2ed84968b47 0x16961f7823d0b85 0x2962283c507128d 0x46608c811d07b2))) (q (q (w 0x177e26b84dd17f5 0x25211fc23f19fd 0x138473a40958132 0x2962ab80a48bd3) (w 0x17ce416853310a9 0x3a922fcc9b71155 0x18066308b2f0386 0x5d2303c3a300d9)) (q (w 0x8c48b41758a2e 0x18be5c78627802e 0x23aa325cedf10a9 0xd437746558d76) (w 0xede1db84268caf 0x19b61de83c10bf9 0x1304337c0dd0961 0x5446168b008cf3)))) (q (q (q (w 0xee41ca8cf08cfb 0x31a43e0468199be 0xc6df468793ca 0x1a7630582a28d37) (w 0x1a7e02789ad1b7d 0x232a350c9090851 0x115428346af88f2 0xc5dc8ce88a0f)) (q (w 0x1f4444b46c58332 0x225a368c8931122 0x5c4498891014a 0x1b6e1498e5a814b) (w 0x23b236ec1d51a55 0x12fc29d46df897e 0x167e2cf86148dcb 0x65c375cd1319b1))) (q (q (w 0x7ac19483128ddf 0x10440cb470381ea 0x21440ce880c8e1b 0x404299419d9076) (w 0x8de11b8cee8a67 0x29aa388c13f0e5d 0xe1c48a47138a36 0x99e35b8266870f)) (q (w 0xd8a024c6bb0091 0x7142924363800e 0x149632e8c54838b 0x16238ac3931209) (w 0x1acc02a4059802e 0x33e1ea80ce80ab 0x3b522efc4df0bbd 0x219441541a38346))))) (q (q (q (q (w 0x1ad635a88448e33 0x5da392c6b30e75 0x8c0524177800e 0x1ca635e8b80814b) (w 0x122395c01713a9 0x1ae479540498cce 0x122e359848a8d73 0x3b6234fc0030d3d)) (q (w 0x8c67646b38d7a 0x1cae011872a8d7b 0x82397c1bb0325 0x12fc32a473b8796) (w 0x1d160748c348cab 0x114e51f84530a91 0x1d5e46b8c290849 0x26ca3acc3671961))) (q (q (w 0x22ec0eb47699d72 0x17be2f78b0c8edb 0x1343098f0f0c1d 0x29d22edcce50bb6) (w 0x192c58b477386ee 0x5f46b747759246 0x1dee168890a8eef 0x2d8a3bfce151895)) (q (w 0x1dd442a47858bb6 0x1e5600b88f48eeb 0x2ca2323c6471ae5 0x6d45b447978816) (w 0x1e7e1e68a688f3b 0x17645e384270b46 0x2aa23d1c413127a 0x2e7425647a988f2)))) (q (q (q (w 0x20ea1e2c4c3078a 0x13dc284854b1276 0x26cc5b2854b911e 0x1e4455685590026) (w 0x131c3b080a91046 0x30c425984b50972 0x2f4c3b587eb0f32 0x245c47787f903c2)) (q (w 0x10ac01183f907ca 0x5c23c8633078a 0x208c0e085528027 0x13dc44784b5098e) (w 0x2d822a9c5091076 0x12b45f187650ab2 0x14043a387910aa6 0x10ac01187a907fe))) (q (q (w 0x5c23c8633078a 0x1dac25640138026 0x4c3f389170aa6 0x11e42158023002e) (w 0x10044ae84ee8027 0x154c35a844707f2 0x8c3fe8c310972 0x11e431983c50856)) (q (w 0x2a9a3b2c013002e 0x1ea41fc8753008a 0x10ac01184b90aa6 0x5c23c8633078a) (w 0x12b2009c7650026 0x8c00983c58ffa 0xf12009c01708f2 0x8c00b8013097e))))))) (q (q (q (q (q (q (w 0x10042e9401388f2 0x1a4c101825705aa 0x1fac338867515c6 0xf1627e86330fbe) (w 0xfe402284151591 0x13c44f480a9002a 0x25443e484af09de 0x12fc27e84790ec6)) (q (w 0xf1471c8670802b 0x18cc00a87df0fd6 0x1fda00ac4bf09fa 0x18cc27e8015169a) (w 0x1614604401588f2 0x22343f08a870ce2 0x8c00b87e7169a 0x1162d586330d16))) (q (q (w 0x1e9447787df0b25 0x140422387470746 0x10ac44a804507fe 0xef41cd84790c66) (w 0x8c0098015111e 0x1d640e74045802e 0x19c43908b990b22 0x1f7c3f58747095e)) (q (w 0xffc28082d50ed6 0x245c47781e11546 0x5c02286b502d2 0xef423c86330046) (w 0x109c44640458026 0x1142a987e7078b 0x541cd84790856 0x11600b80230026)))) (q (q (q (w 0xb5419e80ad056d 0x1b340f080710e42 0x17443b0874d0ce6 0x1a5c5b285cf0bea) (w 0x23bc3ef87eb0d26 0x18cc21584b90aa6 0x4c00a83bd08f2 0x5602280170046)) (q (w 0x19c434985f516c9 0x18cc47787df0fd6 0x95c2e9433d877a 0x1a5c16b82030bea) (w 0x124c33886750d26 0xe3c31987df0fd6 0xb5e23c833d11de 0x19c45e985690ab1))) (q (q (w 0x1d1c3c888ef0fbe 0x5416b83ff0a02 0x11e400983bd008a 0x4e3198023002e) (w 0xc7a00acdcb1c59 0x11626584d1063a 0x152c27982c310a1 0x208c1ef81bb0382)) (q (w 0x174444980450b7a 0x14ac2e285c70b9e 0x122c28087ee808b 0x18cc4818de3008a) (w 0x1f7c3df85670ac6 0x1fdc4cc88ef0fd6 0x154401180170c32 0x13ca022c8990b0e))))) (q (q (q (q (w 0xba442881291586 0x8c00b87f71332 0x208c26380fa8587 0x13dc28d883b0586) (w 0x2264022889b0a92 0x8c00b87f912da 0x3ee22a8dfe808b 0xac427a87390691)) (q (w 0x6b447b42c388f2 0x1154406888f035b 0x131c35c889508b2 0x224432c8899108e) (w 0x21ec16188970cbe 0x208c14189130432 0x10ac00480f10036 0x10a42138c1307be))) (q (q (w 0x49448e8023002e 0x654343886b0326 0x31d42bf85c28037 0x24028804f14fa) (w 0x2474343801b003a 0x160200dc1950326 0x282444d42c3802e 0x5216bc4f709fa)) (q (w 0x20ec67481990d8a 0x56447880d0356 0x220d5c6191421 0xc764898149003e) (w 0x287c2e082650545 0x834611831284cb 0x8cc13d82a303a6 0x6540cb809904ca)))) (q (q (q (w 0x9fc6e08610841b 0x9ec22642339406 0x8cc30582270b76 0x89e21385790852) (w 0x8ce43880e910ad 0x99624c84e11899 0x2252050c0a1111d 0xa4c2cf427b99e6)) (q (w 0x339c69d823284ff 0x12b470284af095a 0x14fc219850a863f 0x38c4ed433d8a76) (w 0x75a1c7c31901d6 0x12b2146c28d0522 0x118c30044158736 0x3264213444d9d02))) (q (q (w 0x1fac4cc8e5888c7 0x385447787f70efe 0x12b615887328927 0x11e461881070965) (w 0x22446f188988997 0x5c47787df112a 0x2244619889889a3 0x1c2285c017112a)) (q (w 0x5c3fd454b802e 0xe0e00b83828ab3 0x225a2b4c9990abd 0x5c5e9457f9a72) (w 0xe8c2ab8afa8b03 0x484172811a8b23 0x5c3ee83d085cb 0x2b3c0748c6c87a3)))))) (q (q (q (q (q (w 0x167e1118c4a8b27 0x14822e0c07b1765 0x277c39a8a25140e 0x174623c87448b9f) (w 0x16c22e9c2931a5d 0x224c1f287fb0f5e 0x273c36845f5802e 0x8c00b86018ff2)) (q (w 0xdd412f8355054a 0xdd40ea8ce10cc6 0x97c32e8d0284bf 0x362c2a8425f8cc2) (w 0x131c40e46119aea 0xb9c086469390be 0x30bc4cd836c821b 0x38c71142e788f2))) (q (q (w 0x135426d8b0086db 0xfe420085b089b7 0x80c0fd856e87f3 0x125e1cb84968803) (w 0x223a34bc51d1d15 0x21ca35ac8231ba2 0x12fc47b47339a7a 0x1d1611183868e73)) (q (w 0x65a3acc023079d 0x3b462d476394f6 0x2b340c98c6f123e 0x66417881928ecb) (w 0x2dfc5b1477f90f6 0x12a417f47a98bb2 0x15743c986cd1202 0x1cb43fd88fd0ade)))) (q (q (q (w 0x115413547938d62 0x9040d447ad88ae 0x1f942a841a9901a 0x6844118ab900ea) (w 0x145428c8199101a 0x1fca28cc19d19d2 0x10e40d647b189fa 0x208c2f9804a835b)) (q (w 0x5e400b802301ea 0x29141ab404b911e 0x7ac43d81bf1dce 0x4dc05384f71e0e) (w 0x13d42778021024a 0x226c4118779004e 0x11e455581a3122e 0x223c1ef80170046))) (q (q (w 0x10ac22b88970096 0x12e0048429084e 0x1ebc2b68a370b61 0x5c2ab87fb11fa) (w 0x20ec0658c8a8347 0x12d406c81291046 0x1de461884b309ea 0x36623c89170ed6)) (q (w 0x68c44988e10732 0x5c22c842507be 0x68e0118891112e 0x8c21283df01b1) (w 0x30c206cc897002e 0x115c4478d970ffa 0x5c470839901b2 0x6400e8023112e))))) (q (q (q (q (w 0x377a06cc39b075e 0x155c3fd88fd15f6 0x68c44a80d91126 0xebc00c801d1122) (w 0x8c025839b0766 0x12e44b8009002e 0x225c1cd8f071339 0x36b441184c1024a)) (q (w 0x208c44784c1076e 0x36b40cb8199037a 0x214407c8b690f3a 0x2400b80230096) (w 0x6645b485f28097 0x12e330804a81b3 0x29520d1c5851809 0x23da0dfc89504d6))) (q (q (w 0x115444780151b2e 0xede21580170046 0x9ac3d9c65d0a15 0x1efc212842b076e) (w 0x1f0e00b802311de 0x1f0c3e5ccb510c5 0x61444b47c39842 0x88c74f86610cc6)) (q (w 0x8c1ef801710f6 0x243e187cb1126 0x4dc1458850830b 0x2b0452647c3824a) (w 0x10ac33187a28f97 0x149c29f889b112a 0x1f2c4a8878104ce 0x594411888f0982)))) (q (q (q (w 0x54c0d98163036e 0x3e45b481970332 0x16ec1ef880d002e 0x1f0c0f682830b72) (w 0x3c322ddc00910f6 0x3d43818313064a 0x2dc41a48823054a 0x1ac410c89110daa)) (q (w 0x1f0c2dd88510693 0x21ec40680170046 0x240f682830502 0x13f418445bb830a) (w 0x8c1a4430989ee 0xa0443d880d002e 0xd2600481ed0506 0x1304184899d112d))) (q (q (w 0x208c4478f0d0cc2 0x8340d981b70526 0x10940cb839b02a6 0xa0c07c8b690852) (w 0x83600481ed0502 0x614106834910a1 0x21ec00487c30b76 0x10ac1d987b2830b)) (q (w 0x13d41ef84250852 0x1de4330889708f2 0x9ac47789170f7e 0x21ec3e180170046) (w 0xf7c1db8424841b 0x5c48b877909ea 0x11e443d87c30046 0x218c1068661112e)))))))) (q (q (q (q (q (q (q (w 0x1120c2c009030a 0x171444d867d1526 0x3584009842b111e 0x197444c850b13f6) (w 0x225c406889504d6 0x5c44888ef0f7e 0x111a009c6610046 0x30c455585050786)) (q (w 0xf7c1cd889b09de 0x10ac21284270f46 0x245c3bc876b08f2 0x17c42098023002e) (w 0x22642a98c30808b 0x1974277839b1136 0x11541ef84270f46 0x225c23c888f15be))) (q (q (w 0x14fa106c6610ac6 0x83429580151b2e 0x2f1c1cc8487008a 0x1dac3bc80131456) (w 0x158c47789170f02 0x218c33088970cc6 0x12c00480170046 0x12c0c280091c3e)) (q (w 0x1a8c1cb87568027 0x223c44d8adf150a 0x13dc783850907be 0x50c03884f51076) (w 0x1cc428828b024a 0x225c23c80170046 0x11e45e986310cc2 0x1de433188910aae)))) (q (q (q (w 0x218c33088970c4e 0x203400480170046 0x4c449804b030a 0x1a34351889a808b) (w 0x2b42e2807109ee 0xfa43d7871f0b66 0x198c4488ea10ff6 0xbbc01188970c3a)) (q (w 0x224c19c800b002e 0x86433082d30c62 0x1802038c1ed0506 0x8c03886610cc6) (w 0x126c4484071802e 0x5c01188970cc6 0x225c23c80711126 0x61400980450cc2))) (q (q (w 0x32a2009c0090096 0x11645788ad0bf2 0x4a025c7bd15bd 0x6160018071800a) (w 0x83642b87d110b1 0x3c3452283250625 0xd263b584ae8613 0x252064c3250191)) (q (w 0x243c065811b0932 0x26c02f8261013a 0x26e33082cc812b 0x8406583af09c5) (w 0x75c0f5802b17b6 0x2da40e480c9012a 0x19740cc86c5004e 0x149c44a402b81ea))))) (q (q (q (q (w 0xc4a04ac88f101a 0xc65a409b8136 0xae01580d8813b 0x9f2064c0030f0d) (w 0x3660f6822f051e 0x66c0e481c50339 0x7ae0e98a608237 0x16fa13ec6310ca9)) (q (w 0x397c2a642cd9262 0x6d465b43af8a9e 0x8c35b83c6876f 0xfa6620854e878f) (w 0x13d2223c4f71199 0x1de40998acf0156 0x12fc2584487922e 0xf7c560449b8746))) (q (q (w 0x149e011829c89c7 0x356a2a9c31b05fd 0x15c08145b38afa 0xd1c279824f0076) (w 0x1b8439a899902c2 0x40e263866e8077 0x312a127c9e10279 0x5c57245bb802e)) (q (w 0x11ec07081fc8c03 0x10a402989d083fb 0x26c45d83128cdf 0x1ac600280f503da) (w 0xa040f681ef0091 0x1854231828083df 0x93e1278e8c88c7 0x1ade2148a9f0b85)))) (q (q (q (w 0x160a1d6c3ad1945 0xe4c57b46098c12 0x1b86263862e8d8b 0x18a2381c1311075) (w 0x1afc39e82ad08ee 0x175c3dd87b50f6e 0x4412a82010bee 0x36e466283c10082)) (q (w 0x1fdc4ef87fb11fa 0x8062ab8e9f07fa 0x34ca0b4c63302d1 0x298c4314255873e) (w 0xe7e2ab89c6855b 0x17645d48a9309c9 0x11de2b48d6e8783 0x12f429a8b0b0839))) (q (q (w 0x1d741d1846b0966 0x2602272c9170ed6 0x33a27cc4f909f6 0x1aec29f456981e2) (w 0x209c06e88e68a7f 0x7dc4b38f3a8baf 0xf3446e45f79b36 0x19921e6c5a7072a)) (q (w 0x9bc5f545a78c32 0x173e27b85ce8ccb 0x1aee6338d0d06b1 0x1a345e94757943e) (w 0x1fec3d785b10fce 0x1e1e00b83e50046 0xe9c39e8c1f04a9 0x3a7c1148cf90e12)))))) (q (q (q (q (q (w 0x5c3fc879907ca 0xb1e1638896874f 0x226c44981691129 0x13cc65f88928e13) (w 0x1fac284849318ba 0x8c3fb899911de 0x226c1b48c4b0432 0x7240cd819d05fa)) (q (w 0x5c41d8851024e 0x224c3bb888c824f 0x5c249c7f71332 0x21ec04282ac8e7b) (w 0x23bc3df81270a16 0x13dc215873d0cbe 0x19640118e6f0aa2 0x674725888d0336))) (q (q (w 0x214400b81990392 0x10c456e886a855b 0x290c44986611602 0x2a82218c017112a) (w 0x2b7433680110082 0x5c347866110d6 0x2b642c786708a17 0x13cc218836b0a16)) (q (w 0x238c3df87eb1332 0x1fe447787f708e2 0x22540948509154e 0x2ae444d83f71076) (w 0x1374428889905fa 0x8c15684b509ae 0x19640e4819b033a 0x8c24942ad802e)))) (q (q (q (w 0x2e4c38a436b802e 0x2ae420781c506d6 0x119c737855109be 0x20ec15681990a12) (w 0x66c0ce82fd1136 0x21ea156c8510392 0x11e477f4127824e 0x4cc0fe436b802e)) (q (w 0xfde202889483fb 0x225a15ec28f0579 0x186432942c18582 0x103e4948896880b) (w 0x225a218c6190ac9 0x186416544938c56 0x142e00b853a8597 0x19d229dc645112d))) (q (q (w 0x5c33b4565802e 0x18ae00b86708b1f 0x1202322c0170ce5 0x186424244818c32) (w 0x180e00b8602890b 0x1a622fec0170bf9 0x5c2ff4653802e 0x196600b86948bff)) (q (w 0x181229ec0170a79 0x18642b14605802e 0x197e30c8a168ac7 0x1b5a330c0171569) (w 0x5c48c466d802e 0x19ce00b8ae88ce3 0x2b1233acb15112d 0x5c56e4677802e))))) (q (q (q (q (w 0x1a6630c879a8d2b 0x23ca36bc0170f19 0x5c3f3473d802e 0x1e3600b8b948eef) (w 0x2d523cdc017124d 0x5c5f147a3802e 0x1ed600b8e428f67 0x306a3dbc6191965)) (q (w 0x186418147bd802e 0x1f0e00b88fe8607 0x34123e5c619126d 0x186461547cd8c32) (w 0x1f4e30c8df68f9f 0x1e223ecc01714ed 0x5c72c4789802e 0x1f8600b8ea08fbb))) (q (q (w 0x2d923f2c0171989 0x5c77247e7802e 0x1fb600b89248fd3 0x3c923f7c0171ce1) (w 0x186438c47f1802e 0x1fde30c8f388e33 0x24023fcc0171001 0x5c01647fb802e)) (q (w 0x1ff630c88c6805b 0x225a32bc0170cad 0x5c5534801914a 0xbae30c82ea9007) (w 0x225a403c01718ad 0x18644e64817951e 0x2fe05f88969037 0x103240ec6191459)))) (q (q (q (w 0x5c235440d802e 0x7d600b81f488d7 0xf6a115c0170455 0x18640bb43db8c32) (w 0x10d600b843482ef 0x2b5a372c0170dc9 0x18643684827802e 0x193e30c864e8da3)) (q (w 0x292229c453112d 0x18645d340a58c32 0x177e30c85de9057 0x1b720f0c01703c1) (w 0x5c2c946dd8c32 0xf4630c83d08b27 0x225a3b9c773112d 0x5c64246478c8e))) (q (q (w 0xe9600b83a4905b 0x1dd219ec0170679 0x1a5c44b4775802e 0x167e00b859e8d2f) (w 0x6b241ac6191e59 0x5c24341ad802e 0x1e4e00b8792890f 0x1ce235bc6190d6d)) (q (w 0x5c1004739802e 0x95600b82548403 0x127200bc01709c9 0x18642eb449d8c32) (w 0xab6156889689cb 0x22422ebc4ff1165 0x1866449819f833e 0x8c3fb48398f5e))))))) (q (q (q (q (q (q (w 0x8c28484768fef 0xc1c3c0809488ef 0xda43ee8346907f 0x4b21a3c1310a12) (w 0x8f463a47dd8872 0x1f7444648438006 0x21163d1883a8fbb 0x1aa435385e31b51)) (q (w 0x2176115886c8bc7 0x21962ac85571c7d 0x21ca30ec61d0cb1 0x161c6dc485d90ba) (w 0x21ac15880a490cf 0x224c788886a90d3 0xac441648879122 0x2fc318873c912f))) (q (q (w 0x22c628b8c10914b 0x211a45dc1310a95 0x1ec0a748c78376 0x23362418c2e9197) (w 0x462203c4070b75 0x39a2250c3970942 0xbc63080cb0226 0x247c4b08192805f)) (q (w 0x19614a80648197 0x3182089c1c31c9d 0x7041d78cd709ba 0x223c25f84488383) (w 0x28444c8023075f 0x1562469c4f7052e 0x10ac3f948d591fa 0x74666a81d091bb)))) (q (q (q (w 0x239e35488e584c2 0x2f9a474c28f14bd 0x378439e446588ca 0x222633882b11112) (w 0x1f2c34c837b13e1 0x78234cc3950bca 0x22246f084a70562 0x7dc01188990e7a)) (q (w 0x1fcc44744a78332 0x184c2158aaf09ee 0x35fc0508899052e 0x6640fb80230bca) (w 0x7dc34c84a70c62 0x9843e544a78332 0x22c41cc83d70c2e 0x2abc2f284e10932))) (q (q (w 0xf5e0ea84a70cbe 0x12660ea83750f99 0x33221ebc5e507ae 0x11b44718565097e) (w 0x129e14788630046 0x129c44688cf0731 0x1794352853b0c62 0x1aa428f889907ae)) (q (w 0x2841eb81d10bca 0x129c14b81d0894f 0x145c1cc44a787ae 0x154425a873c8733) (w 0x8c25388991512 0x179435286310a76 0x2f0a253c3d70332 0x2394253451784c2))))) (q (q (q (q (w 0x3c1c17343d787ae 0xedc3bf81af03a2 0x5e4080808b052e 0xe3c37a8cb70142) (w 0xc6418b84bf0df6 0x92400480391132 0x6641eb888f1496 0x3c1c1f283828073)) (q (w 0x9b402f88931076 0x93c4468863048e 0x179414b82050eca 0x292c4c4887b000e) (w 0x5c2045c19907ae 0x31409f80630232 0x292c18a808b0142 0x18e0cc83d7111e))) (q (q (w 0xf5c0cc891f1495 0x9b201cc0630072 0x179414b805b141a 0x13dc04887f280b7) (w 0x22640a0805d02e6 0x2402d880d0142 0x8c01c80f101da 0x6641eb888f1496)) (q (w 0xf942ad85468073 0x8642358701119a 0x9b444686c71126 0xc6418b84bf049e) (w 0x17c14b820501d2 0x72467488511132 0x223c01185e50492 0x292c2fb803907ae)))) (q (q (q (w 0x237201cc3d70332 0x223c05085171e0e 0xdec0cc85f71132 0xe41eb8a4b0046) (w 0x1fbc3f182f48073 0x21ec60085630562 0x31bc43183cf0daa 0x3b041af80230142)) (q (w 0xe41ba825d06f6 0x39ac4cb8c4280b7 0xe402d805d8332 0x224c22386a880b7) (w 0x157c4cc81c90332 0x93c102888d0046 0x179402d80a1052e 0x18e2ce846480bf))) (q (q (w 0x17940318b851241 0x5cc0a0861a80c7 0x36ac4fc408b992a 0x2e1426c803311d2) (w 0x824411880d0a3e 0xe42f2805f00c6 0x22c1318d648233 0x1ab45ec863110d2)) (q (w 0x82443d88230232 0x2a5c2f2857f05de 0x16c02f806319d2 0x17444781990072) (w 0x179474840398072 0x27c5c2405b86f6 0x1e3c455405d9242 0x1564096875b115a)))))) (q (q (q (q (q (w 0x17942bf85630f52 0xcc20984f706f6 0xe402e842b0cb6 0x176490805b0046) (w 0x11b4224896d09c9 0x147c02e84b509b2 0x8c02d892109ee 0xdec01c85e50afe)) (q (w 0x17623c81e080b7 0xeba02fc7451121 0x179435484f70a36 0x2264011803906f6) (w 0x23542b7405b80b6 0x22e074829c80c7 0x4b439c85d71091 0x2d8c20985a2813f))) (q (q (w 0x36ac132406780ce 0x86440d41198d0a 0x183a0a0c8931bce 0x16140a0803309c2) (w 0x155c0608863110e 0x21ec44983750d52 0x17940ea82ef00ce 0x1ebc23687990ac6)) (q (w 0x21ea0a0c0230ab2 0x1dda0b9c5e50932 0x46444f420988f2 0x1a9427b82090066) (w 0x220445b83750d52 0x17940b980670282 0x21a2033c5630046 0xd7c4fe86a50c62)))) (q (q (q (w 0x4c416187ef0432 0x19c2b185e505de 0x1f2a033c05b1076 0x1c0c51241198cb6) (w 0x19c02d811906be 0x21ec01183cf0daa 0x1794033865b0932 0x19c60081d100cf)) (q (w 0x102c66a8a688233 0x148c03389f10afe 0x98435486a5093e 0x50602d85e50232) (w 0x15c157806f1591 0xd1427988e90442 0x203402f838702c2 0x266441d87031122))) (q (q (w 0x157c38d86e30daa 0x8c02d8039079e 0x218c14b828509ee 0x19c66a8119051e) (w 0x19c60085e511ce 0x15e76d887a8073 0x238c02fcb7d0c89 0xdd4352863108da)) (q (w 0x2a24011803910f6 0x19c0a085e50cea 0x2504757880c80df 0x1bc08cca4b05fa) (w 0x259c519833510c6 0xe433a8a8900ae 0x17940a080671802 0xe60338c011132))))) (q (q (q (q (w 0x11b4471805f1131 0x127c54486310046 0xd7c2bf86a90d4a 0x46403385e50072) (w 0x2a24519833510c6 0x127c033857f12ce 0xe41af86a90d4a 0x234c30940578bca)) (q (w 0x1a9424f85230816 0x15fc02d86a900ae 0x19c2f2803906be 0x233428d838c8073) (w 0x66443d8b5d006a 0x2a5a01ac51b0be6 0x146c01a85f30332 0x8c3d984ba806b))) (q (q (w 0x9cc4664057878a 0x117425a83cb00ae 0x259c0d3880d15da 0x66c011883b1046) (w 0xd601a86b50a26 0xe644a085690011 0x25fc02bc5130332 0x28401a81991532)) (q (w 0xac4301888480b7 0x9ac18386710f7e 0x1a9453e85c510c6 0x344067405f8bd6) (w 0xdf4215800700be 0x3b40b3818e80bf 0x101402f805700cf 0x81c198811510d6)))) (q (q (q (w 0x2cc02d83150652 0x13744a08d9b0062 0xd40cc81d70732 0x20ea018c0a10a26) (w 0x8c27b887b1176 0x3b4004897f00af 0x25041ea82e501e2 0x664018839909ba)) (q (w 0xc60508513006a 0x1b74067823519b1 0x25040ea825f1532 0x754033800880b7) (w 0x19e002856880bf 0x1be33882b110f5 0x21aa08cc23110c5 0x33c06880f300de))) (q (q (w 0x16c033805f000e 0xf540598315022a 0x7541cc84dd1282 0x144c01a81990062) (w 0xd2018c19d0142 0x16e0e4803105f2 0x17e23984910b01 0x13e438784790755)) (q (w 0x1be09d82c280cf 0xb2a059c20b03ad 0xd5c0b882df016e 0x33e24a8480816f) (w 0x233208ac6330f35 0xbcc0f0414181ba 0x11e446686331546 0x58640f8831105e))))))))) (q (q (q (q (q (q (q (q (w 0x19da0b3ceed10dd 0x52c3db417189fe 0x11e45ad888e82e7 0x69e20c845e831f) (w 0x28140e8c1490e19 0x7a40f881730012 0x82648982078cc6 0xdc41ab82bf0011)) (q (w 0x1f6430f84148463 0x208c395844b098e 0x25b437780b3108e 0x65c23680d111c6) (w 0x196c0b98371069e 0xa0c10486630046 0xa4c0eb40b3840e 0x7430442478fa6))) (q (q (w 0xd5c17082310d4a 0xf42118c431032e 0x8c1188249824a 0xb8412483568463) (w 0x2cc12382310bd6 0x824140802302e6 0x226433182070cb6 0x8446c540b38cb6)) (q (w 0x272c1d985830c1a 0xe6c241806c8423 0x5240cb80d113a2 0xa0405982111316) (w 0x81c10484310506 0x198c0b9865b0046 0x11e408a40b390c6 0x21ac68988231136)))) (q (q (q (w 0x354c0f88210822b 0x196c21881150012 0x111208ac66302e6 0x350c227857d044e) (w 0x5ce331823b1226 0x4560b9811514e1 0x38020aac155030d 0x226c0b9c83b0a12)) (q (w 0x226c0b98898830f 0x81e6a1800882e7 0x8260a4814b069e 0x8c1af836f02e5) (w 0x363c36d883e82e7 0x32040da81b303ae 0x64c0cc817306fe 0x22620b9c0230412))) (q (q (w 0x74410342098e12 0x22103c23b047e 0x21ba0e8c1f103a2 0x1c9c3c083010fda) (w 0x6e4152846d060e 0x3440cc81b30376 0x52c0c98ccf06a6 0x7640e88239131e)) (q (w 0x363c46641d18046 0xa0c11c80230dd6 0x62c61b86108423 0x1b41cd858306ae) (w 0x12d46c18671054a 0x11b44b68847119a 0x3c40dd8a408317 0x10c401182110316))))) (q (q (q (q (w 0x62e14081d3040e 0x62a108c249032d 0x81c011821101a2 0x104450a418b83a2) (w 0x287c2c182390422 0x62c0eb81e90416 0x4540b982070862 0x196c059c0b30046)) (q (w 0x226a08ac8630cc6 0x1a440f0417392d2 0xac423c87ef0a96 0x7462e388648317) (w 0x552103c09d0091 0x3c9c46842118046 0x223c39c8898844f 0x5ce0b9887a8463))) (q (q (w 0x8c621580230461 0x8fe4088edd0a79 0x2262123c66f0505 0x176a124c8230dc2) (w 0x504435425d978e 0xd920a0c02302c2 0x4ac2b086bf06c2 0x77444b82b1025e)) (q (w 0x3742a9412b83b6 0x58610c85ba825f 0x15220edc3c914d1 0x2ebc40c426194a2) (w 0x9b61b78e3284c7 0x16ac0118a790a8d 0xb7e3ce8f34855f 0xf9411182af1355)))) (q (q (q (w 0xb7e38882de85c3 0x10d46e2842b1e61 0x17ec21a42e78046 0x11b43cc82e7112a) (w 0x1f94142822b0b8a 0x2244170886b03be 0x1aea170c2230046 0x1dea11dc23b1c3a)) (q (w 0x26f41808e1b007a 0x2142173c9110e5a 0x686411880d0342 0x20e041807d0d7d) (w 0x376a17ac1b513a5 0x1d4217cc4f30856 0x12f401e81330022 0x11e4466829d02aa))) (q (q (w 0x15b41df862a82ab 0x1ea45bc429d8b16 0xcc60d987ec8653 0x1d0a1a9c28f0bcd) (w 0x13bc27a803d172e 0x11e426184b9155a 0x13d45c8876e86c3 0x1e521b2caad09a6)) (q (w 0x8c031437b8046 0xdf625f853e80c7 0x1c92183c023060d 0x117a1bfc50f06d2) (w 0xefc12a43838046 0xe36011852d09f2 0x8ea1c7c3290f09 0x2aaa1ccc9bd024a)))))) (q (q (q (q (q (w 0xdec37243ab8046 0xf160118670875f 0x69e01181a7104d 0x8c3e182f70965) (w 0xf2e2738bb685ef 0x11221e7c1bb1979 0x8c2a543d58046 0x8c0ef812e87af)) (q (w 0x22e011808a825f 0x62213cc02304f1 0x8c17f41898046 0xbee01182fa85ff) (w 0x2a72180c0230601 0x8c55144058046 0x1046011874e8817 0x1b5a20ac0230ce5))) (q (q (w 0x8c39e44198046 0x1126011846c888f 0x1dda227c0230ab1 0x8c3d9445f8046) (w 0x11b601187c288cb 0x4b2239c0230b01 0x8c481412d8046 0x120e0118e008903)) (q (w 0x236224ac0231451 0x8c3f044998046 0x12e601187e4894f 0x1fa225dc0231689) (w 0x8c3f844d38046 0x137601186b889b3 0x1fea270c0230e51 0x8c35944e58046)))) (q (q (q (w 0x147e0118ea88a2f 0x1fca291c0231005 0x8c245452d8046 0x11ae011846a8917) (w 0x151a0fac02303e9 0x8c115453f8046 0x151e01185968457 0x78221ac0230869)) (q (w 0x8c2c941e18046 0xf4601183d08a97 0x17d2268c02309a1 0x8c1d245538046) (w 0xdb6011836c874b 0x1ec22acc0231c1d 0x8c0d6455b8046 0x121e0118486835b))) (q (q (w 0x5a2afc0230f25 0x8c10040178046 0xe9e01183a68403 0xdaa12ac02304a9) (w 0x8c39c436b8046 0x5a601181688acb 0x27a0c3c023030d 0x8c3ee409f8046)) (q (w 0x74601181d08ad3 0x22ea2bfc0231199 0x8c43245818046 0x164e01188a48b17) (w 0x8222cbc02310b9 0x8c0c542098046 0x17e011805e8317 0xb9a2ebc02316bd))))) (q (q (q (q (w 0x8c0b342e78046 0x176011805c82cf 0x128a011c02302a9 0x176e5bb81559332) (w 0x39aa2f2c1790235 0xc7411d45e79d4e 0xaf62d982bc863b 0x67228cc1790a31)) (q (w 0x21aa0d4cce90352 0x26f22d9c87b0fde 0x8422fac0e912de 0xacc18045f781d2) (w 0x16c41288cf88bf7 0x113a128c3e51bce 0x187c1a4460991fa 0x3741d283c50c4e))) (q (q (w 0xffc057431b8636 0x37c443140af877a 0xa045e6809a8693 0x226c3198e728137) (w 0x1f7c38c88911132 0x9c54643a5860e 0xe4c1da8021012e 0x26c0f580130bde)) (q (w 0xa040028003060a 0x244c509865d0cc6 0x2304349409783da 0x1b423c8465109e) (w 0x1de41cd8e2b0d7a 0x189c01089110ed6 0x370446b80290eb2 0x13dc4b380350a36)))) (q (q (q (w 0x25c17e876d0d4a 0x19744d5883505ba 0x24b40e982830626 0xc182809b03d6) (w 0x244c3318281000a 0x146c02b402183da 0xc9c4d583a5021a 0x198c0108315064a)) (q (w 0x244c00183050136 0x132010c00503da 0x1cea014c4550c16 0x65c47d403587b2) (w 0xe4c1ca803519e2 0x198c2b1802918fe 0x7b401089ab0502 0xd401b880e806b))) (q (q (w 0xc182809b03a6 0x14010866318fe 0x29a201ac1ed1226 0xde56f8a2b0b72) (w 0x31fc01a8c5311f5 0xa042b18029006e 0x844d586630cba 0xdc19481ed0506)) (q (w 0x26c14082830052 0x198c2b18003060a 0x1401089ab0cba 0x2032010c1ed1226) (w 0x1d441d84b50226 0x198c448838508d6 0x21ec009888d10a2 0x1d6448880050006))))))) (q (q (q (q (q (q (w 0x244c01080f901a2 0x237c124401383da 0x66c226892b0cc6 0x34400981990342) (w 0x8407a801d01f2 0xd0c02183448027 0xa66a480088043 0x8aa01ac0cf0185)) (q (w 0x8042c540378b8e 0x13606886068087 0x2ab202bc4ed1831 0x280c4314075896e) (w 0xde45c285e2812f 0x33e04086ca8187 0x218a069c0d30d91 0x4dc43d40f5821e))) (q (q (w 0xefc35f84f8821f 0x4cc275841d0022 0xa44674424980f6 0x331c08283008503) (w 0x8844ec41058562 0x1b541a285bb0436 0x3a0c31242838eb2 0x184c13542dd9cee)) (q (w 0x31bc4314325850a 0xca663f8862864f 0x218a146c28d10c5 0x128422e4385852a) (w 0x157c4d08448872b 0x14c41298652874b 0x1d1c2fe85ff039e 0x94e31d843d0e3a)))) (q (q (q (w 0x1104296868d0bf9 0xc6418b862b04a6 0x13944be87bf0fbe 0x94e25f84a3060e) (w 0x54a1dac0ed1599 0x2aec272415381da 0x13fc1ea43d98706 0x3c008846c87ff)) (q (w 0x11061588300887b 0x12860ff81fb04f1 0x218a298ce1d10c5 0x8bc431428f851e) (w 0x36606c8862845f 0x21c22afc5551475 0x30ba2f7c86d08ca 0xe6443145a18b42))) (q (q (w 0x8ee11d88628733 0x17fe446846b1121 0xe0a304c6091d7d 0xf400883d5015e) (w 0x189c3b584af0a4e 0x11ac3b5889d0962 0x69c45540af8c4e 0x36c2057c0af113e)) (q (w 0xef403340118022 0xf541c1876b1862 0x119442940678c4e 0x381431741a790ae) (w 0x3742bf40af815e 0x9fc43145ef8bde 0x10cc4658bb68c1b 0x39c4b6875b172e))))) (q (q (q (q (w 0x112422783d50706 0x1b0a307c3a308d6 0xc640f1870500f6 0x1cb415885430602) (w 0x25b461741e38eb2 0x9b60a2826c8c23 0x21b2220c0e90881 0x8a307c0e90c1e)) (q (w 0x22e2119c8570466 0x2bc307889f0a2e 0x216423c8786815f 0xf72307c9b510c2) (w 0x12fc26c43dd937a 0x21c426c88768c2f 0x94e2c3825289b3 0x230c30fc4370869))) (q (q (w 0x18be45388c9117a 0x33720e5c1cb041d 0x74c14d420f98fe 0x93c6b58b870606) (w 0x1c8214dc5d90f96 0x70c64643039d12 0x7040d041c38a36 0x197e074886a8c8b)) (q (w 0x19c643d86570cc6 0x21ac074808103c5 0x1de40fe80850cc6 0x159c44686270ed6) (w 0x12fc2bf41e390f6 0x62c44d4673911e 0x19cc6be81a112ca 0x3a41f580d507be)))) (q (q (q (w 0x6640f1866310d6 0x43c43d88990ce2 0x208a0f1ccd502f2 0x143429e43eb8206) (w 0x106c19e442d885a 0x70464681a0867b 0x121c0c846718332 0x195c006853f0b62)) (q (w 0x19ce2d88b030806 0x1efc26484cd0ba9 0x2b4426485d48cef 0x175621b85171abe) (w 0x7ba123c24710c5 0x1f9a0f7c863052a 0xf1c20884c9099a 0x133618387eb09fa))) (q (q (w 0x11841e4842704ed 0x8f42ec8b130d52 0x1aa427b8b028793 0x118649f83df0bb2) (w 0x1a161af810f0b75 0x158c4fe821908c2 0x78c313877910f6 0x162c19f840488c3)) (q (w 0x1a3412b87ba8d1b 0x21ec41185d71736 0x1eac31386d31132 0x11243cc84010946) (w 0x175e16a81e31122 0x9342938e930641 0x16c42c58047067e 0xb5422487990802)))))) (q (q (q (q (q (w 0xfe420184948643 0x40419082570f76 0x226443d82d50bae 0x1e6420084a30f56) (w 0x175e0f188910892 0x81c431810f0b3d 0x226443d81e3108e 0x1ac4024468d9126)) (q (w 0xebc27b810f0b66 0x1eac43d8d7710c6 0x224c53c83150946 0x21ec08782988d27) (w 0x18dc15580a48533 0xebc5cd82990f76 0x10042eb868d0d26 0x21ec2308a791126))) (q (q (w 0x17c444d88911132 0x1d6436a84490f32 0x175e0f184a30f56 0x24fc10c86850791) (w 0x78c2b187fd13fa 0x35c06943c990f6 0xcfc1268527039e 0x16c42c58321008e)) (q (w 0xb5422487990802 0x100c1fe8b0281a7 0xb5406982570f76 0x128c3d586270ef2) (w 0x34e22487990802 0x1e2405482ab0819 0x1004069810f0a4e 0x223c1e48a791126)))) (q (q (q (w 0x226c448887b0bae 0x78c22487990be2 0x163425f858e81a7 0x18dc05586c9039e) (w 0x149c0528629001a 0x11c19f824d0676 0x224443d85b10b16 0x11244e783070fbe)) (q (w 0x224c53c84a30f56 0x319426487b8808f 0x4b41ea83f90786 0x171412b8d7901af) (w 0x226c2f8835f008e 0x224c53c84a30f56 0x43c10385b2808f 0x1eac43d8d7710c6))) (q (q (w 0x81e4498a790946 0x1e2400682b50321 0x2e6c08785270b76 0x11c103829901ae) (w 0x1b542f8889910f6 0x34c25187ab0eb2 0x118444981e314f2 0x154c44640479136)) (q (w 0x1eac2d883df15be 0x34e4498a790946 0xf7c2d78adf033d 0x17c443d80d30ce6) (w 0x128c3d586270ef2 0x118444981e314f2 0x11e023888f1136 0xfdc1cd8231084d))))) (q (q (q (q (w 0x223422487991132 0x43c196860081a7 0x16f42df83df0432 0x35e313877910f6) (w 0x10ac213839b0ed1 0x35c2e28d610bfa 0x223c2ea888d01a6 0x226444a85870ac6)) (q (w 0xc1c3df87811122 0x78c02384490f32 0x109c76640d38b56 0x17f43b4842b0736) (w 0x226444a85871ac2 0x1e6418387bf1122 0x35e0f180470892 0x1041fe8b3b0ea5))) (q (q (w 0x148c58183bb08ea 0x226c35484f712ce 0x6462e286270ef2 0xd7c2dd82190b7d) (w 0x43c293800d0322 0x16ac06980d70b8a 0x34e0f1887b0ac6 0x299a06bcbf1055d)) (q (w 0x237c06b82190446 0x161c2b781d90736 0x224453c84490f32 0x29e41fb889310f6) (w 0x2254224879901a6 0x11e0f18899008e 0x226402386330999 0x208a069c5f10b56)))) (q (q (q (w 0x1e8c41d8241080a 0x1de418387eb10f6 0x189c36987590daa 0x11c069888f021e) (w 0xc1c3ef86de81a7 0x18cc0f18891112a 0x23ea06bc899008e 0x474090802f19ae)) (q (w 0x5e43d1883b1276 0x1de418387eb10f6 0x189c44787590daa 0x41c411852701a2) (w 0xc5406b810f0a4e 0x22542408e73096a 0x11c319889101a6 0x78c18387df1132))) (q (q (w 0xbc53c836a805f 0xbe0f18899008e 0x11e21b82491abd 0x34e2ec879f1279) (w 0x35e1c7855f1279 0x218a04ec09d10c5 0x2c8c025411d9b32 0xa54102404b88aa)) (q (w 0x11bc31880be8323 0x67e4d5886a817f 0x21ec32b89ab0cbd 0x19dc24a402f805e) (w 0xd82102c3070a2e 0xe8c0fe860701ce 0x1de43b5875d08ca 0x7140d442078c4e)))))))) (q (q (q (q (q (q (q (w 0x32fc329424982f2 0x130c550429589e6 0x5fc040807b08d6 0x130c5da429989ea) (w 0xa642738bb70422 0x1dac0fe85050a02 0x7f61d186270ef2 0x11c41f087610f19)) (q (w 0xc1c3ef852309e6 0x1f5c3c886270ef2 0x1d841e542ab8e82 0x1e441558b970532) (w 0x189c3bc876b0eba 0x2e5c14c42ab8746 0xa661d18d6f07ca 0xad628883910ef9))) (q (q (w 0x1294550800f1365 0x13b4259400f8986 0x5fe0bf846a8643 0x12d427983df14e6) (w 0x119c596855109ee 0x5e415681990352 0x1572196c6270ef2 0x1de43ae82990556)) (q (w 0x3c0bf42ab8c4e 0xc1c3df8bbb07ce 0x148c22487990b0e 0x3e313877909e6) (w 0x1620bfc4bf02fd 0x14b219dc88f0056 0x3dc30a42f985f2 0x1e444a886308b2)))) (q (q (q (w 0x1ef46ec85850b0e 0x11c417c84fd09f6 0x339c1cd83a10752 0x21ac07486110d2a) (w 0x1de40bf888d0676 0x189c22487df0ed6 0x78c448810f060e 0x223c25f817919d2)) (q (w 0x3a07bc02f1132 0xfdc2c382ab03fa 0x11241968799112a 0x224444c810f040e) (w 0xbc46f888d01ee 0x1914093400f83c6 0xbc07b800f02f2 0x7f627b8c8c82ff))) (q (q (w 0x115c21283df09e6 0x1de4007819902fe 0xbc07b810f0c4e 0x15fa017c65b001f) (w 0xf1c44540f781d2 0x9fc1a981d682ff 0xaae600800e84ff 0x27f46ea825b049d)) (q (w 0xe6c495425b8fc6 0xcb6237859285f3 0x31d219fc1df0881 0x5a1a9c42918f2) (w 0x116423140178102 0xe46271842486c3 0x1fc15982a90439 0xe8622487270602))))) (q (q (q (q (w 0x1fc180877b05fd 0x1cb40c4803d03be 0x181c43e43bb9222 0x1b0c36c43c99102) (w 0x2cac77a4087810e 0xa451143cb81d6 0x27d2014c193123a 0x18c416242018402)) (q (w 0x13a427581e10b6a 0x78625187ab09ee 0x186a049c0930e89 0x13c01442c5930e) (w 0x962027c1931cae 0x2364978367011a 0x96648e88430011 0x1d21f0c4bf0a2d))) (q (q (w 0x10441d580eb01c6 0x5fc44583c90866 0x11e4313876b10fa 0x5fe25f837e80eb) (w 0xdfe513864b0259 0x176158863300b9 0x34d2100c2011aed 0x6b21e4c86303b2)) (q (w 0x2084405887d1e36 0xf9e2b584e4835b 0xf5a18dc4c70635 0x12d423543f98b9e) (w 0x34e069842687fb 0x794431440388aa 0x8f611e886283cb 0x218a0f6c1ed10c5)))) (q (q (q (w 0x79c43141f183e2 0xa4e149886283cf 0x218a121c26f0485 0x7a443142398472) (w 0xa46148886283d3 0x1d2a14fc26f053d 0x286c431440584de 0x10ce50e8862881b)) (q (w 0x218a22bca7d10c5 0x15e44314461943e 0x11be63a886288c7 0x2e7a238c7b710c5) (w 0xcd4431448184de 0xc161828862866b 0x218a24ac98510c5 0x244c43144c39912))) (q (q (w 0x13366f488628993 0x218a271c7c710c5 0x26b443144e79aaa 0x82e105886289d3) (w 0x218a275cd4110c5 0x122443144f39c16 0x13ee45188628913 0x96a280c84110c5)) (q (w 0x1d9c431425b84de 0x5b60b688628a0b 0x275a288c80110c5 0x354c431455384de) (w 0x157e65088628abb 0x218a262c26f0989 0x297443145378a6e 0x163e62c88628af3)))))) (q (q (q (q (q (w 0x218a1b1c26f06c5 0xcdc43145938d9e 0x16be36d8862866f 0x218a2d2c5a510c5) (w 0x166c43145bd9506 0x173e6a188628b37 0x218a2eac69f10c5 0x1a1c43145d79b2a)) (q (w 0x6e00d88628c03 0x218a30dcd5710c5 0xaf4431431d863a 0x192e72b8862857b) (w 0x218a329c76510c5 0x111443140c98192 0x195e6a68862888b 0x218a1cec39d10c5))) (q (q (w 0x1dcc431465f8eae 0x19de4c588628ce7 0x218a060c0c110c5 0x210c431406580ca) (w 0x2ce05988628d0b 0x218a085c10b10c5 0xa04431409b8136 0x4e00988628503)) (q (w 0x218a2e9c5d310c5 0x9bc14d436186c2 0x83e107886284df 0x218a014c02910c5) (w 0xd4c431425984b2 0x13e02788628537 0x218a0c8c19110c5 0x6466d427f84fe)))) (q (q (q (w 0x3c46c740a38146 0x34405c800908d6 0x2e60cc8193032a 0x56e0ae815b0f11) (w 0xb7410d83670685 0x1cb436a89cf062e 0xac43ac84490816 0x20b40ac856082bb)) (q (w 0xb76007885082b3 0x32a1a9c2ef0b4d 0x66430b46878366 0x9e2346c8910036) (w 0xe9438d821b050e 0x9e60ef85870eb2 0x226444788950d1a 0xd4c34585ab1122))) (q (q (w 0x22321d2c87b05ba 0x223c44a827b040a 0xe9434585ab1122 0x2e605c888c840b) (w 0xe94102868d9122 0x226416e82ef0d0a 0x224413c8894840b 0x8141a985ab10f6)) (q (w 0x1c0c01d42059132 0xdf43c182d71076 0x16ac43d888f101a 0x14ec1af8a090a3a) (w 0x10ac4f784511ab2 0x1764209819101a6 0x3a3201dc353040a 0x11a4215843901b6))))) (q (q (q (q (w 0x21ec447888d097e 0x6a01dc2050076 0x1a1434640d38332 0xbbc16e803b01a6) (w 0x14ec16b403b9132 0x24f421589ef0a5a 0x34e44880630b0a 0x77c06986091119)) (q (w 0xd4c4488899111e 0x81401d825b0aaa 0x34e25f851e8077 0x226a06dc03b111e) (w 0x223c0c8c89504a6 0x6c05c42059122 0x22440cc82ef0d0a 0x1bcc21f81ae8173))) (q (q (w 0x1a443ff86f91936 0xa0c1b383690d1e 0x18f406880eb1712 0x111c17f858d0c76) (w 0x77c25f819909ca 0x4bc18387eb0f02 0x38ba129c7590e5a 0x156c25d842b0cd6)) (q (w 0x2244224879903be 0x1a443ff862a8507 0x2442968bcb0a1a 0xda437c86f3035e) (w 0x1f7c3c084bf06ce 0x86c1a14091860e 0x1f407582f313b6 0x244141888d08d6)))) (q (q (q (w 0xdb41298319062e 0x1d6439686d5025e 0x224444d80b903be 0xec16e800f10f6) (w 0x226444780db097e 0x153402d82ac8077 0x32e205cc199061e 0x4c420340db85d2)) (q (w 0x1a8c352827706be 0x223421d85fd0b8a 0xb2441d880d01b6 0x39cc25a863103e6) (w 0xc1c3ef87bf09ba 0xf3c00440db8b0e 0x211c463891f0263 0x1a14448889501b6))) (q (q (w 0x21ec16e803b05de 0x7cc12083c081b7 0x19d454480d68507 0x100c44683531a96) (w 0x1e6406d85d91122 0x10a206bc03b0892 0x740668a930b72 0x7cc3898e6d02a2)) (q (w 0x299a066c1b704b2 0x12a417f40db83b2 0x26cc3ac872d09ca 0x11243cc858703be) (w 0xba417e8a6485af 0x224444a82d7108e 0x33045ee430f85de 0x158c448867503be))))))) (q (q (q (q (q (w 0xc3c2ec825b0aaa 0xb7401d84490f32 0xb1465c40d781ae 0x58414a430f836e) (w 0xc1c3f587030a12 0x5cc41d86270ef2 0x21ec26e830f02c3 0xb140b042959136)) (q (w 0x226c14a8847118e 0x1a1401d887b1122 0x35c44a82ef05ba 0x6c46f83ea852b) (w 0x226c0b081b70482 0xa54313876b10f6 0xa5606b82dd0076 0xac44f484ab0601))) (q (q (w 0x26cc4e787590e5a 0x77c13c84490f32 0x16ac43d88911136 0x9ca13cc29501ae) (w 0xbfc0b0830f8482 0x21ec3ac872d05de 0x9040b043539136 0x226c0ef8353108e)) (q (w 0xec177887b1122 0x35c14a8279112a 0x2c6438a85288077 0x40a06bc4550a9e) (w 0xec44c41618ad6 0x9e608789bc8077 0x1d64488829590a2 0x93416a86ec86a7)))) (q (q (q (w 0x43c0fd85b30586 0xbbc60085430882 0x1d64396887b0cce 0xd4c29980e90076) (w 0x76475b410f90a2 0xb0e343882283f7 0xfe423c870316b6 0x1dac251887b111e)) (q (w 0x6cc16242d58c4e 0x43c16a8c0086cf 0x63c411410f8076 0x1afc3ea8640831f) (w 0x13bc24882d901d6 0xbec180836d0276 0x77c1fc84790a42 0x1a2c43d88910562))) (q (q (w 0x1de43ac872d0946 0xf7c22489cf0c4e 0x199c2b187c10cca 0x2a467b42d58076) (w 0xfc006824d045a 0xe1c66382fb05fe 0x300401d42fb83be 0x33438183f886d3)) (q (w 0x128c177887b052a 0x33608787591222 0xa5627b85811075 0x214426f873703e6) (w 0xbbc2a1838904e6 0x244413c437d8562 0xd9c14a42798eb2 0x208a14ac4df0e6e))))) (q (q (q (q (w 0x214434282950996 0x21ec46f837d04f2 0x1d64396810f05de 0x33401d86270ed6) (w 0x684597819a819b 0x2e605c84df14da 0x9cc411810908d5 0x2244446837d052a)) (q (w 0xbbc34281990ebe 0x1d64396887b0172 0x3004087803b019a 0xbf440640cd8076) (w 0xc0403b82730213 0xbbc448888d03be 0x21ec15887590e5a 0x3004066810f05aa))) (q (q (w 0x6d440640cd8076 0x6c3d18e411076 0x33444788951136 0xc1c3f5878106a6) (w 0x189c3bc87590daa 0x9ec1e3410f90f6 0x43c13cc88f1136 0x9c004410f819a)) (q (w 0xedc17a88230242 0xc540688107036a 0x331c180883b101a 0x77c3d184b51c82) (w 0x224444a889b0a3e 0x1e0443d80cd0562 0x1b5439683070fd6 0xd4c31387790eb2)))) (w 0x83c10f111e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(7,16644522015),(8,2878011856362208886794),(9,1058469619772219438),(10,123157584412705),(11,3800466171780946714646),(13,1058459722624262190),(16,1414163272303001611),(17,34760380886603672477491222),(18,1013431426086387873),(20,8633913983998362730542),(21,1008920128266493985),(22,9150666050926625734753),(23,15503671327),(24,9335047882586253582369),(25,1139547611097399374),(26,65590793448620689248641139),(27,563012083009577002),(28,139104395567159),(29,1117021915640709175),(33,307043890308155370335036063782),(34,7342856270845887814182767992504394),(35,7140235158587364096580438599131163),(36,1035928528602734689),(37,76171477306278366437712079),(38,1540314093406969935),(39,579425459257975625943077871662),(42,4612231017207976632342),(43,13651396822106863394843),(44,1117019163707097185),(45,9335047883686570516513),(46,563016481592795191),(47,63228496027733),(48,132505043869767),(49,57181517660198),(50,9187564030580252352558),(51,4243210557447408828448),(52,190223229878298),(54,188024206442518),(55,517946396431958027),(56,113811735527559),(58,5111736734804834638677270726107168),(65,213860313587730),(67,2877827193384189640710),(68,936862532349608070),(69,30238717501466),(70,174853943860758045621876286740250413507149857870457325592967987217),(72,170161290123233846566304090370533870518296),(73,747748126294438480562763456529),(74,12987588814957059964960),(75,129205167063086),(77,460569009612011408488095957038),(78,1053944579668107310),(79,9150593952644885774368),(80,123155772473377),(81,70428415431684191532875921),(82,1053968764427460658),(83,103912170577947),(87,326709292092749578782299840785132304990239),(89,614088081851533394453029871662),(91,544750443698991235197847158899),(92,1139547610023182369),(94,1540297598517370905),(95,9150639000737129840723),(96,132503701921838),(97,1139543210299138205),(99,711654513434615946),(100,1035930730847363118),(101,87971601817753),(102,1139539913777561655),(103,1842015680384352266),(105,138546586066976),(106,190223229730842),(107,623996742093014360709240455324),(108,8892172917275247042606),(109,11408883751),(122,129204227285038),(123,63227824627743),(125,1085491219147350155),(127,819742004003135622),(129,1540297597712261145),(130,93695994037013331371630617),(131,594282251735396073900817702944),(132,139103321661456),(133,8671005645374336581678),(134,139102986379445),(137,123709554925713),(138,8523238029752802369582),(140,96768634216494),(141,113810057953313),(142,129204428562478),(143,65288746528713412862705809),(145,824246153520562329),(147,102265185861665),(149,34760565182894980355907613),(150,53332488618016),(151,11437526317883374034969),(152,1013397337601556614),(158,9335137998013873062076),(160,9298276005922961514584),(167,4243124977508542398470),(168,123709286916303),(169,56220917379342460551094410),(170,347),(172,3947868971642803986461),(173,418867204294189085),(174,20771641892938202008934586470543843375),(175,4949452702198146668784348896100498),(176,103367622162051221562908697),(179,9298167919527609155616),(180,4612231017211802509372),(181,88521357369437),(182,71031291808886434852552750),(183,32039633637626512138633243),(184,3579064712148986077210),(185,138550948626493),(186,1139534414541709485),(187,71031291804385585078034547),(189,104584701487576381533724703),(191,37783396492990286842298397),(192,13355960682153647923242),(194,13893034119),(195,1134992876125446204),(196,1288047087694594070),(197,563013179299782682),(198,716157013416132753),(199,1540354228064510007),(200,76171181617869204861935649),(205,86871888822305),(206,86871888756769),(207,933942),(208,86871620321313),(209,1612416773058781282),(210,12987016787981636984849),(211,8486430102298768900126),(212,1085454381278830623),(213,15235211379),(214,74961001712418480406143034),(223,111230030490288337657135151),(224,123708950945945),(225,1139534414675681425),(226,123708950913169),(228,123155906789409),(229,37222116261340327874500438414266073222),(231,222104838832168),(232,4612203994514123972650),(237,9150670557827942711495),(240,626454483635157379914140041243),(241,136354945515551),(242,100616656707630),(243,92919940833326),(244,127004935774254),(245,131953543487632),(246,100616522227758),(247,8892154881982526660654),(248,127004801294382),(249,1139534415279677597),(250,563013182521204767),(251,1139543211977146528),(253,11811536935),(254,1013423726350442589),(256,4036922185888840249218562394648995687376961574),(258,76171182108828086309412897),(259,544998783743287327),(260,9298276037814301646908),(261,15637749806),(262,111834272426494478162214942),(263,74962293074583327592529951),(264,5503500310),(265,190229135646746),(266,9187577554574280925337),(270,32340684347767820887670790),(275,1135043460572610649),(277,59380809195562),(279,102815948431406),(280,136354475941920),(281,569507430025756489412015407136),(283,1085496717980688557),(284,102815813951534),(285,129205166882862),(286,129204093018158),(287,106394770293986003725320208),(288,132506251927705),(289,1053936882281431087),(291,1053956125547085870),(292,8892344067253883641887),(295,1139543212648005808),(296,7342497225311909192203862630547462),(297,216440357003577609081793375633442158682142),(298,58829241442374),(300,71032878224376474190790702),(301,9335137998015013797935),(302,1085496717980836020),(303,139100771770541),(304,9335092956520511045839),(305,71031328720404924974973062),(306,1085495068377948360),(307,1585335794821431328),(309,131951059410991),(310,102816485187731),(311,5132063720829809807805934358913071),(313,12215058455),(315,121509860958346),(316,1135039062526771232),(317,131955220553809),(318,9039449585005080543264),(319,9187564032779745656878),(320,8264938575075259826209),(321,76473708761182573151117469),(325,100615985512583),(326,98967925956654),(327,132503030833198),(328,97318121644078),(329,132503030800430),(332,7018540703383674711197882482155546),(333,8486434630092149047342),(334,113652235457531251960594505),(335,131953274781743),(336,128650578813027),(339,11585118260682304167978),(341,12483182623),(342,86871888511009),(343,1035891143395065898),(346,37480242601796606584487964),(350,1085496718316118062),(352,102816485367922),(353,10671595544),(354,720663362091032714),(355,842266599142613106),(356,1139534415279677585),(357,819754100241612915),(358,9298240006267967348906),(363,4464621029224211734575),(365,2039891),(366,16644522142),(367,100615985537169),(368,1035886743469383727),(369,5903665253400881897533),(370,7969808679346279465096),(371,8782565626241584057686447997763590),(372,1139534414675697817),(373,9335169526510873321587),(376,842258351462817825),(378,716158662482223249),(379,846785747436581176239911788595),(380,123708950847559),(381,51513710409124042249651836107134205999),(382,139103321661585),(383,1396146674501730326),(384,1396146124410372118),(385,168778189234194),(386,837764649587916846),(387,413),(388,3793263735438554786575352534868118),(391,1085491217469513751),(397,66528171450393),(398,8670866033784344625198),(399,103371644007166290231492690),(400,1540272308944592918),(402,1062963870932803631),(403,132502560841774),(404,132502292406318),(405,9335174032310597853400),(406,614088988213581960630267174968),(407,9335174029561348718773),(408,58491143595836943734540863309653745696),(409,1139540460647653546),(410,9335169526511208603694),(411,9335137998015013806126),(413,9150621011633428160545),(414,123323420671523352381849632),(415,93695994235173915140153375),(416,7505387856700126030729720984199195),(417,1414163272303001642),(418,1414163272303001626),(419,114860719424487788259008541),(420,100617126207534),(425,102265185034272),(432,8892262988718240047150),(433,76473192009125537338515503),(434,470970736185847307839425005938595204317190),(436,1058472368752443447),(437,68727597850722),(438,1396148323769171987),(441,842273747041992855),(445,353),(447,623994323614077709712686841886),(448,129205167022126),(449,53332220182560),(450,132503030603822),(452,1396146674501828639),(453,93693780387187691532574747),(454,14315155339691296497743),(455,1139543212648317134),(456,12766083761537345658906),(458,557139818541522605079736270993),(460,86446866914363999456067615),(462,1085497817961938990),(463,109412398879118454434881615),(464,2332742040212813377453618920415254),(467,145657968840491532117740717651911742996490),(469,68725986967626),(470,1085494517682487497),(471,66526963793952),(472,8560329705973458714759),(474,87421443268753),(477,8782565639842110285384908540207126),(482,30790016974870),(483,68725986951200),(484,8633913983998361976871),(485,7504776311600451315645035780915210),(486,9150670556178675261608),(487,123705729687699),(488,128656685817882),(490,53332488683552),(491,7718273050),(492,72844274430684240670031904),(493,104580717400720312056922138),(494,7018421895295710529935522547359770),(496,544997683829006368),(499,4464575984982607462439),(500,1085491219214500000),(504,8634112175920360579272),(507,13208949747138566045766),(510,119303924473878),(511,53332219789341),(512,1612345298024603689),(514,111226488611836796655501359),(517,563016481593032760),(518,15906218030),(519,842271545871089778),(520,68725987016736),(522,66524144877593),(524,45084943368223),(525,224306882355276),(529,114363101438023),(534,12987070831176561827872),(536,15705333875),(537,12684992558),(538,58830784954447),(542,63229100089351),(545,1062978719843835950),(546,9298240006267967332398),(548,420),(549,1053969871657287846),(550,1121520013012082833),(551,424),(553,76473192180282668304949362),(555,129203757473838),(557,8855378505021028368545),(558,123709286916241),(559,58830046773327),(560,11409891374),(561,1085495618804785198),(562,63228831531087),(565,56630755057686),(566,517972787932479526),(567,1035927981262946350),(568,6899902023371278147630),(569,63779392733266),(571,563008782595235866),(576,76473192009122788559372335),(577,563016481593065532),(578,14161166451),(579,40684077965331),(580,1085468126920122414),(581,563016481593196636),(585,134705409581170),(586,101716235460654),(587,1121528814138679501),(588,563012083009585200),(589,12618117938603604172822),(590,626472622134709627167687671923),(592,1360118426701742121),(593,416),(595,517972787932512298),(598,4612231017208178204701),(604,26391433527334),(609,8670987641421523140654),(610,8634112168221362970671),(612,129205166981166),(614,500184299868538469886584078382),(616,1117024664419205176),(617,53331481591834),(620,41210733274188887150868609200074178592),(621,1121525514932789455),(622,544997684231733304),(624,37783396483986388673036367),(625,6789226075724130082862),(626,66527433523256),(627,96767157788718),(628,127005875322926),(629,96768365748270),(633,846779545893888046),(636,213311766110280),(637,9298240006266691870766),(640,6936818045460759494702),(641,128656753115207),(642,132503433453614),(643,132506252337312),(645,1585320401323098144),(648,6936818037214422122542),(651,508960090113040416),(652,121505698816031),(655,138544975380512),(656,1666395641519497271),(657,6174687258),(658,1121499673859096746),(659,17594266632214),(662,66526963794000),(664,129205167005742),(665,123147517157401),(667,71032730677460325618647086),(668,8634112168223174746250),(670,1585320401323032608),(671,58830449360938),(673,11437499272096421175318),(675,28723617905),(677,7600878292667501633562),(681,8633918497493259206703),(684,74961665795205130460020768),(686,127005405274158),(687,8670897558983347003438),(688,481918149437308975),(689,15436898419),(690,66526963695648),(692,927794855726546961),(700,96767426256942),(703,7718240278),(704,63228093095965),(709,517973337956999210),(711,1058448728715903022),(712,108203325485551235583762511),(713,1139539913509019694),(714,891425031574052344718489354278),(715,8634004068082114805802),(717,1085494515199189038),(719,481918149437284378),(720,4243147486159757041686),(721,9335174030111171772494),(722,1058470171138678830),(723,136354878374003),(727,132506654679086),(733,32989308600346),(734,132502493650990),(736,373842204881911839),(743,127005002620974),(744,12618090917004631793695),(745,9335137998015349202990),(746,932345738582646830),(747,824257699667869742),(749,68724979916829),(751,9335110970919087186035),(753,9335137989766931775669),(754,113809922727967),(755,1121528813467205789),(756,132505983983792),(757,9335151511563211866284),(758,623996742093032377854448730280),(759,8486430115492908433433),(761,123155906756641),(762,3025581310300999901210),(763,45084674809887),(764,8634112177563386011744),(765,11437499269896189689875),(766,1657386792527921232),(767,126457662341142),(768,8670902060382340440110),(769,1657386792527724592),(770,1657386792259289136),(771,1540294301392166934),(774,1121528812326428718),(775,76170960423580104032641054),(776,231454915887126),(779,37481165033591828967596064),(780,13356496678136182628394),(781,132503232192558),(782,114852565067381536404766771),(783,508965588677959759),(787,428),(790,15235178663),(791,74962256307231159883858017),(801,103916265373864),(802,8301967165164119785505),(803,1139531664151781490),(805,8634112168222034051118),(807,1135043461982658675),(808,1080977166776803345),(809,8892051306889826410542),(810,4464634536726974890016),(811,1058448726903808046),(812,1711436585663037500),(815,102815746965550),(816,3579064711052024610838),(822,4612172457770182328380),(823,128656753606827),(824,8302025738897377697825),(825,9334894760748007702574),(827,842267148361449518),(828,1540284403572727833),(830,1058469621718966407),(832,623991301336431193782037471366),(834,1058472368484212782),(835,10671595673),(842,48383209693215),(843,1139527816330846322),(845,126457729998987),(846,8744698040578771058832),(848,13893214406),(855,4243165500556655714326),(858,123155772538913),(859,8670902070828439232627),(863,213856219643910),(864,126457730384006),(865,216055242899462),(866,9335169526511208890573),(868,222652312666118),(869,224851335921670),(870,1842038771873669164),(872,1666460520423514162),(873,3514655),(874,3547451),(878,9334894774494520754291),(879,13872496542763753201761),(882,1585333595798208544),(894,220455571390504),(895,13356005721448724906026),(897,10469466139),(899,3186987),(907,3481903),(909,3547439),(911,17531416866987303042629638),(913,168780672630856),(914,309521584070576447957808676896),(915,3449143),(917,1116992773346967574),(918,3547447),(919,123705729695897),(921,8634112154473641828406),(922,3416379),(923,1013430876934234265),(927,130307833077937),(930,91277847448039477437923375),(932,1585355587641417808),(934,224306009833544),(938,8855364996965891448886),(940,432),(942,3514703),(943,1139547610023583904),(945,936862532618076299),(949,3514711),(950,1139531664017686696),(952,13356005721448725102666),(954,76170591596808658854608926),(956,3514715),(963,4612203991214984937551),(971,14832754893),(972,3449191),(974,824246153520488583),(977,114860719424487788795879453),(981,3416427),(982,1013424829015400495),(983,3481963),(986,3383355),(992,129208052998283),(994,1414199006430904349),(996,3383667),(999,626472622134709627167352127603),(1000,1666395091227172914),(1014,871585959134056323021737304096),(1018,9298244509318241452204),(1019,76171477229674284100354108),(1020,871585959134056320822714048544),(1026,1085491219281461295),(1027,1585320400450592800),(1035,842273747041992818),(1037,6936818044912748806259),(1038,1103481976277581939),(1045,6899902032168378056819),(1046,481917599077490714),(1050,1103484175300837491),(1052,15680786431423586132010),(1058,114860719424504831897657403),(1059,136351656902713),(1061,138548934877277),(1075,108203325485551235583762470),(1089,9298240005716869087291),(1091,108207494967663784778072111),(1099,4243233054552609906714),(1123,9150598470542459920441),(1133,9150621011627119288416),(1135,15436726343),(1136,129206509478033),(1148,10604380239),(1149,13825720464),(1150,3481959),(1160,3547423),(1165,8855491084563197567006),(1167,87971601784967),(1174,123705729663121),(1188,1139513522008596634),(1190,3514721),(1197,102814874558598),(1199,9298240005718076661856),(1200,87421711769734),(1202,1139534414675706009),(1203,139103322218696),(1205,2810167),(1206,3449175),(1212,1117015865104736310),(1213,6715330999843625779334),(1214,3416445),(1215,102815075917963),(1222,102815008776326),(1223,102815008735371),(1228,3416411),(1234,8301989706252201984112),(1237,1499250),(1241,13208413754460270542886),(1242,8633787858466026315806),(1244,1008892084880662555),(1246,1288059732145463322),(1249,138553498763357),(1250,109412398870107954765848623),(1253,127007553347719),(1255,3449203),(1256,128656753606794),(1261,1918659564040838266886),(1263,3416435),(1266,100615985488010),(1267,114363102060679),(1273,100615985512595),(1274,13208332681418425950255),(1275,129207784136843),(1278,1139543212648317098),(1287,2040035),(1299,8855364983771751915550),(1301,132505044328583),(1308,102816753819818),(1310,130304208887976),(1311,1085491220020134095),(1314,842273747646120104),(1315,138546049294443),(1320,9335092956520846590159),(1323,9298244509318174343337),(1330,13825605679),(1331,11409866798),(1334,136904298930380),(1340,128658296430691),(1341,114363102093451),(1344,9150598484839198097560),(1349,123709555318944),(1352,1135030814645682332),(1354,123705729695889),(1355,102815075917981),(1357,819734300642893855),(1368,9298244509318241820880),(1372,123709622419609),(1374,12765628837498754162717),(1381,1139539913509298381),(1384,12987052816778052313120),(1386,8855473083357954695207),(1391,132506252337354),(1392,9298240006267967471818),(1395,10671570977),(1397,132506252337350),(1399,1288059732145463325),(1401,123705729687687),(1406,1053929179525505054),(1411,132506923425997),(1415,100616052662425),(1425,1135039612953682121),(1426,109412145684615),(1427,87971601817739),(1432,102265051635847),(1440,190225914150986),(1441,8264857502583775559738),(1452,1139544860908806301),(1460,100616052662407),(1461,11812552750),(1463,4381495706021261461097490666356870),(1466,76473745650166570851860680),(1467,1558314196050108445),(1468,1139543212648267957),(1474,139103053611165),(1476,87971601760283),(1478,114852565094406983399596124),(1485,1630361895557636173),(1489,132506990739537),(1494,100066162573335),(1499,1540287703315791951),(1504,87421711761553),(1506,1139544862318362829),(1511,1139539913106481325),(1512,1139547609687875765),(1514,1612416773058781222),(1528,13893156939),(1534,9298244509318241714383),(1535,13356379571894910541922),(1536,2039922),(1542,1139543212648243404),(1547,132505044304017),(1559,188024206589974),(1560,188024206590022),(1569,1139547610023592096),(1576,1121520016837714127),(1577,123705729687702),(1583,927841589400092719),(1587,102816485294234),(1597,124807925784691),(1600,123707608785053),(1607,720663362091049113),(1608,127008626122806),(1615,103366643761299),(1621,1135011021960085660),(1623,98416425255046),(1635,11437499272096421175334),(1639,100065759912075),(1640,100615985512586),(1641,7490224873471770607772),(1642,1892466),(1643,1013428677307007133),(1650,129207784546474),(1651,1540279456575709215),(1652,123155906691105),(1656,76170628643448889009602715),(1658,13825720367),(1660,17531121683048928624328710),(1662,14020088512500852023325),(1672,1053944578527420462),(1673,102815008759955),(1688,842273747645841542),(1691,806231754809622662),(1698,7674638261117061898385),(1699,138553297805468),(1708,1139540462124204220),(1712,13577348635934797389872),(1717,1139544862318485692),(1719,1558304301116940314),(1726,123708951314577),(1733,1117024664621293736),(1735,136354475475033),(1736,1135035757279961163),(1739,12281716825),(1741,1085491218744606873),(1742,128656753631370),(1746,75263159357832243644145800),(1750,87421443252359),(1752,2877899250978227568646),(1756,13208386729564038815782),(1757,837756952335532167),(1761,100616522424474),(1764,114912791191690),(1765,824246703410618515),(1767,1053968770534555782),(1785,1540297600731914262),(1786,139100906021032),(1791,114363102224523),(1794,1035941174596657182),(1795,1139513522210095258),(1798,1008919573410086987),(1804,1085495067438088337),(1805,1396146674501730335),(1808,87421510426759),(1814,720663362090975366),(1816,9298240006267967193133),(1826,1067482318263410859),(1828,1085496716705767594),(1832,123705595469969),(1834,1053956123466481799),(1838,1751930493697449994),(1840,1013430876934668495),(1842,921139219441970303187357696050),(1843,9187577559522083152025),(1847,123709823328401),(1851,11437526291494759424041),(1852,8892389092256384262289),(1853,299598718729367594470465421318),(1854,1121520016233693344),(1855,9187491980133442781341),(1856,1121520016233332893),(1859,8195009592078595304595239553302568),(1860,222654258995218),(1868,129206173704365),(1877,103916399558813),(1878,203417436708914),(1880,32039633624114613744893979),(1883,11812519982),(1884,401447),(1892,1121528812259319953),(1897,9664061471),(1899,9335137985368885264541),(1908,86871888846983),(1914,1666395090622832695),(1923,10469777501),(1937,1035941170838364191),(1940,1058470170803527819),(1943,14905478146905801613352),(1947,9150598484838728335512),(1951,111225787635561995961163824)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2567298 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x226c0c5813710a1 0x486066810f90f6 0x6540c982c502a5 0x151c3b586791046) (w 0x225444d801b11be 0xbbc34280cd111e 0x4de08381990242 0xc040688b890315)) (q (w 0x21ec158889103be 0x226c0a9c7590e5a 0x4dc0838199019a 0x6dc42241078242) (w 0x4de44d887b0036 0x20ec13981b70589 0x4dc44687a30c0e 0x21ec08382ef0d0a))) (q (q (w 0x22542a387790ed6 0x1fac066889b1122 0x4de3ac86d5060e 0x68447c81c11119) (w 0xd4c0cc8127089a 0x49e01d8107026e 0x4de0cc8e7f0ce1 0x6dc66b8c511d01)) (q (w 0x226c3e2883b052b 0x20341ca855085ab 0x1dc26f87370376 0x34416a888d04e6) (w 0x77c6638301062a 0x21ec15883531122 0x1cb408380cd05de 0xec09387590daa)))) (q (q (q (w 0x224419f8850862b 0x1d64396887b067f 0x1b0c3794367824e 0x1f403b80eb0362) (w 0x2234082836d0602 0x14ac44882d503be 0x5e43ac86d50e5a 0xc541b3887b0562)) (q (w 0xec0668107024e 0x3a400b40cd86d2 0x5ba00bc88f10a2 0x18e41e3818b097a) (w 0x148444d851f0756 0x16ac58385a308f2 0x33443d888f0826 0x41601d8449139e))) (q (q (w 0x41e2098acb0b45 0xda2037c22100dd 0x17143364105820a 0x49e2e185bf07be) (w 0x5be0cc801b19d1 0x5bc0c5c38506c1 0x226c0cc815282df 0x5bc2b18107021e)) (q (w 0xec17780cd020a 0x43e0138da4820b 0x41601d81051801 0x21ec42880e90d5d) (w 0x13dc22a8e7d0332 0x4145838a6d147e 0x36ea0a9c03b019a 0x109c6a383b913ce))))) (q (q (q (q (w 0x168c22a8153052a 0x104c5838a6d147e 0x300406681050076 0x6e432941058076) (w 0xe3c03a887e82a7 0x1d608280cd0ac6 0xe140ca84e712c1 0x20ec40681b51782)) (q (w 0x226c27e87a30ad2 0x1b5418387eb111e 0x1d431387790eb2 0x3342b18105071e) (w 0xb1405040758242 0x237c33c882302a6 0x189c3b58199111e 0xbbc090868500ea))) (q (q (w 0xec6008105019a 0x3ac365833c80eb 0x1f4180842d06da 0x223444d82b103be) (w 0x1e0443d8891111e 0x4143ac872d060e 0x1d4066856304b6 0x1bdc3e281ae8243)) (q (w 0xc041b680eb0002 0x1f403b81790cf2 0x226c46f82b103be 0x2244447888d067e) (w 0x1d6436a872d10f6 0x96c09086270ed6 0x41403a80cd0ac6 0x20ea000c03b1802)))) (q (q (q (w 0x226c3d18607061e 0x1b543b58779071e 0xc1c3ac86270fd6 0xbbc43d8891111a) (w 0x158c0008105019a 0x19a000c03b1802 0xee44c888f097e 0x1d620980010ace)) (q (w 0x223203ec2c31075 0x2264447889507c2 0x214203ac075019b 0x314a082c00103c6) (w 0x115c098412181a2 0x247c090830103b2 0x105439688230376 0x48644c82b10eb2))) (q (q (w 0x4c603a810510f6 0x208c0ad80cb1075 0x6c13d84150a5a 0x6e0cc8899111e) (w 0x14411e86b708ad 0x21ec158801a80a3 0x7ca00dc131020a 0x48408240cb8bbe)) (q (w 0x1cda00dc87b0036 0xc62ef82fd0062 0xde427b827d1ad5 0xe42e981d716f2) (w 0x18cc27e86548243 0x211a090c1211136 0x226417781210d0e 0xd7c38183448243)))))) (q (q (q (q (q (w 0x35ac3188eac8263 0x1e0436a87c90262 0x12fc27b850b0f16 0xe42e981d716f2) (w 0x226a098c2b10002 0x48441d813102fe 0x6c0008899111e 0x1caa090c10510f6)) (q (w 0xbbc343813184e6 0x2840a986b482df 0x48443d82b102de 0x208a090c1050036) (w 0x2264187889b00aa 0xbbc1418241108e 0x9cc26385a082df 0x6ec46382ef1046))) (q (q (w 0xbbc1758c0d03ee 0x20ec256889a82f3 0x21ec0b7817902ff 0x226400d81050242) (w 0x41602e889a8037 0x214420a88230196 0x21ec44c80750562 0x1602090c00103c6)) (q (w 0x5be2ef854d09ee 0x105441181bb02fe 0x214444c81211076 0x21ec158800103c6) (w 0x1bc1e5407580ea 0x572037cc2f01c6 0x12fc03741218c66 0x189c3b585ab111e)))) (q (q (q (w 0xc2037c449139e 0x208c03781050196 0x21ec44c82b1082a 0x78c00d88510ace) (w 0x226a018c0750002 0x90441d805d02de 0xc420a88230376 0x40f188511132)) (q (w 0xc02037c87b0562 0x3a1a03ac0eb03ba 0x1d436488991cee 0xd7c1a180210436) (w 0x189423e86311ad6 0x1cb436a89cf0c52 0x159c2d587590892 0x6c12d85550562))) (q (q (w 0x86000803110f6 0x223c44d84bf0241 0x21ec01088990b56 0x1bc00d80010ace) (w 0x860dc8cce8037 0x6c66a4031832e 0x4dc08d401b8002 0x432d801a80df)) (q (w 0x21ec2ab8ef48003 0x11244e788931122 0xfc1d3401b8002 0x18a4312848d08fe) (w 0x172c0c08449139e 0x1eac1f285b10b92 0xe7c44940cb8946 0x224444d8895111a))))) (q (q (q (q (w 0x4861698472820b 0x159c01dc4130075 0xba40984137819a 0x57638183d08263) (w 0x4c420a88230d0e 0x78c44c8851026e 0x21ec158801b05de 0x4c600d865b0002)) (q (w 0x1a1c41d815b0b01 0x226442884151046 0x196c43d82b103c6 0x2142098c01b0262) (w 0x5ca017c01b005e 0x226410484150586 0x6c32d81310002 0xbe43d82b1005e))) (q (q (w 0x185c44c41319802 0xbc3458891111e 0x34424d4137912a 0x21440278195111a) (w 0xbbc448888f1132 0x56e0cc800f0002 0x56a0b7c6df111d 0x4de09b86270ed6)) (q (w 0x18fc179848d095d 0x1b3401e87db105a 0xc5c14383a913b6 0x12fc4d9836d0632) (w 0x77c16b86df0e8a 0x1a2c448888f1132 0x1cb438d83070fbe 0x1e64313876b0eb2)))) (q (q (q (w 0x21ec09b802f0892 0x335444a80011126 0x4de0178c01005e 0x223c0bcc0d31131) (w 0x81444c417f826e 0xbc66a817f026e 0x107209bc02f1802 0x17f446f83f70b5a)) (q (w 0xbf4446880d0876 0x3354448858705d2 0x226444a800f10a2 0x211c26384dc82ff) (w 0x22440bf81b19046 0x2254177889919aa 0x1efc09b802f1126 0x1e64313875d060e))) (q (q (w 0x4c40bfc0010892 0x1a1c027888283bb 0x21ec00082ef0376 0x225444881b1026e) (w 0xbbc00788511132 0x4c40ee802f19aa 0x6dc5938028809f 0x6fc6b0808c8053)) (q (w 0x171c111826b101a 0x35f44e2888c811b 0x171c2da83df011a 0x4dc01788991136) (w 0x1eac3f587bf089e 0x224c11188950946 0x21ec000817f060e 0x65a017c131009e))))))) (q (q (q (q (q (q (w 0x13e0ec80d11a22 0xc02046ccc70a86 0x1cb40ca80d10792 0xeba098c0010eb2) (w 0x5fe44c81379e0e 0x13e395804f198d 0x1cb40bf8687108e 0x214400082ef0eb2)) (q (w 0x6c643d82b1001e 0x764180896b185d 0x64c25f80d11a22 0xac40d88199032a) (w 0x214444c887b0002 0x3c1a0d8c88f001e 0xbfa0dfc8510d0e 0x208c13984e502c2))) (q (q (w 0x56c1ea81bf108e 0x1d64313872d0ed6 0x6c466a8891097e 0x3c44c82ef111e) (w 0x904174815c82c3 0x1d64396804e82bb 0x57417788470562 0x21ec007885102c2)) (q (w 0x2692027c001005e 0x6ec0fb8d9b09ae 0x40a0aec68b0be2 0x9cc17f84c707ce) (w 0x1dac0ae88471046 0x22443ac86270e5a 0xbbc0b0804f19aa 0x3c4288899005e)))) (q (q (q (w 0xef41f1874c809f 0x13bc31a852d0d96 0x78409c813b1862 0x12fc03a84790a42) (w 0x1de43b582231132 0x273c3ac872d0c4e 0x15841af88970892 0x224c027887b0562)) (q (w 0x351440640758002 0x10ac3a28093050a 0x24c66a88908127 0x1b9427b864703ae) (w 0x21ec01c81b30aca 0x253400788511132 0x13c3ac871b0c4e 0x1d4000802f1126))) (q (q (w 0x3c1c3724093911e 0x189c4a688990126 0x28c2134093911e 0x2234051ce1908b2) (w 0x20340d786f10106 0x1d141b68285011e 0x33540cc889103be 0x1d64396871b02ae)) (q (w 0x2edc179832c8107 0xa14051888d08d6 0x224c44c88910e8a 0x20ec0ac8cd5054a) (w 0x66425f80830142 0x3c44c81010126 0x1c6c313876b10f6 0xbc449804f0eb2))))) (q (q (q (q (w 0x20e44780750002 0x1cb4049c12f1121 0x208c66a80a38eb2 0x226444780750106) (w 0x4ac41d4075809e 0xbbc2a18cc7061e 0x2262041c7590e5a 0x208c3ac872d0126)) (q (w 0x2144027807502ba 0x20c66a802f001e 0x13c03a815d108e 0xbbc43d889310a2) (w 0x13e017800f0002 0x43ac872d0119 0x88c0ef820080eb 0x1e64449889114f2))) (q (q (w 0x20e22484a30f56 0x20c43d807506a5 0x1d643d868b0002 0x87c2c582570685) (w 0x399420087d70dfa 0x2944488a7905b2 0x1e643ac86d51126 0x1d4046c449139e)) (q (w 0x1a2c000887b0562 0x13c600804f0cce 0x4c203ac04f0cb6 0x66434580010106) (w 0x21ec158838910a2 0x23403a87590e5a 0x199c345887b0562 0x13c6008001009e)))) (q (q (q (w 0x2f12027c04f0cb6 0x214203ac39304ca 0x3002041c01b0556 0xd1c03e408d8036) (w 0x1f644d851f099e 0x1d6436a83070fd6 0x20c43d86270ef2 0x24e02780011126)) (q (w 0x223c0498c011131 0xa441d40938036 0x1d6436a8893068e 0x1de444d83070fd6) (w 0xa6000804f0c4e 0x20e43d80830126 0x12a080c2e11119 0x224c0498101011a))) (q (q (w 0x21ec000804f005e 0xea404340838106 0xf4179849b0962 0x244047859f0ac2) (w 0x12fc153836d0632 0x1d140ef8253025e 0x56c44c88510446 0x1b54396871b001e)) (q (w 0x224c313876b0eb2 0x224443d80830002 0x3004447804f1136 0x179c007403d8036) (w 0x21ec01482ad10a2 0x20c0cc801b005e 0xe141f4401b807a 0x12c080402988ce)))))) (q (q (q (q (q (w 0x13c017887b1126 0x23400d803d0002 0x1fac03e888e8003 0x1de43ac86d5060e) (w 0x335200dc8990c4e 0x21ec44d889900ba 0x672017c04f0002 0x196c017403d8482)) (q (w 0x43404d40018002 0x2441a81ed09c6 0x58c0b2813f0d4e 0x162017c197032a) (w 0x352027c88f1662 0x1b041ef805d82aa 0x16942c9802f1662 0x18040cb81250ac6))) (q (q (w 0xbe16e800110d6 0x26a03ec00110d5 0x7b41a4830503d6 0x6540da813f0012) (w 0xb43fb4083832e 0x65c04181731662 0x214427d807d0c02 0x91a041c00f005e)) (q (w 0x21e2b681d90736 0x17e445688db10ce 0xb445788ab1166 0x11243cc807d013a) (w 0x40cf40838106 0x1f2041c083011b 0x20e041808f8cc6 0x20c048c65d00f9)))) (q (q (q (w 0x1de41a080d48107 0x1eac22489cf0c4e 0x175a049c4790946 0x197416e409b8232) (w 0x84c360410180fa 0x65c09280830026 0x1de4080807d0c02 0x20e03e89ab0c4e)) (q (w 0x155c3cc80871b71 0x215c42d84490b0e 0x20c007885f10b2 0x299a007c07d0cba) (w 0x14c0cb80878622 0x2743608dcf0d36 0x26ac041807d001e 0x76a007c08f00fa))) (q (q (w 0x109c1ef85b10b8a 0x22b2041c45515be 0x16443f85f90126 0x24e04e86c107be) (w 0xfcc07d80870ec5 0x24c22a8adf0d8a 0x40403e800f005e 0x2409f804e805f)) (q (w 0x404300819700a2 0x65c028807100fa 0x13e03e81010c02 0x2b7c21383ed0d01) (w 0x65c02784550026 0x40403e800f0c02 0x12c049404f805e 0x1f4007802f009e))))) (q (q (q (q (w 0x26a007c07d0cba 0xbe28281d7051e 0x198c03e800f1355 0xe6c575400f80fa) (w 0x65c3ce8b30809f 0x2d044f9405181f2 0x1b0423c800907be 0x1de40c280718f82)) (q (w 0x26ac16e807d0c4e 0x10ac211408780fa 0x108421584048127 0xfdc1ef839b1afa) (w 0x226453c8223094e 0x21ec44a88931122 0x1e6418387bf010e 0xb4447800f0892))) (q (q (w 0x61403e400f80fa 0x1f44d5800f010f 0xb7403889aa801f 0x1c603e86270ef2) (w 0x1eac0418a791355 0x223c03888930946 0x21c03e800f00b2 0x6840e1819a801f)) (q (w 0x3a038c19912ca 0x1ad2007c07d0cc6 0x66400a82df161e 0x3e048800e802b) (w 0x20e20984970b45 0x145a043cf0707ad 0x2254446886b1b2e 0x21e204dc00f0002)))) (q (q (q (w 0x26c447409d878e 0x181475c85708137 0x161c21d87bf11fa 0x203446f87b5089e) (w 0x21ec44688911132 0x13449640fb801e 0x3c446889101f6 0xb7404d86270ed6)) (q (w 0x26e0098008809b 0x234048804d1129 0xb2425a8464809b 0x223443d87a31136) (w 0xb7c41d89ab001e 0x1de439a897d101a 0x224431384a300ee 0x299203bc00f111a))) (q (q (w 0x23c0264119801e 0x2da4016888e809b 0x13443582dd0332 0xc4422b402d8002) (w 0x3442026c92d13ca 0x24b454a804d0622 0x443582dd005a 0x403b886a809b)) (q (w 0x3ec02682dd005a 0x2254000886b0cc6 0xb6000886b0cba 0xb2462184d508b9) (w 0x207c26783d8809b 0x44378877108e 0x16ec2ac4077805a 0x4941c789c302e6)))))))) (q (q (q (q (q (q (q (w 0x279400482f5032e 0x8642b1800f023a 0x54c03b81ed064e 0xb41c281011d6e) (w 0x9142bc8dc281f7 0x4760168eb7066a 0x1fda095c9611781 0x474095817300b2)) (q (w 0x3adc03b81ed01f6 0x4041938153070a 0x3c1c74077805a 0x1fb444740fb805a) (w 0x47600783070f02 0x48e0d98c8f0245 0x223a08ec07d023a 0xc1c00787810ff2))) (q (q (w 0x1dc2b180fb023a 0x10e42b240fb8202 0x47646188a1102a 0xc0f6824514cd) (w 0x4be02c888e8257 0x1f401683350256 0x6c0d6412b81f6 0x1e043f6811d0246)) (q (w 0x223c03e800f060e 0x40403b80fb0256 0x226414580488037 0x1f4028805880ef) (w 0x40400d888f0232 0x2da4716401b811e 0x4040db80519b96 0xe3c1e8401b8036)))) (q (q (q (w 0x20ec3818cfd1136 0x158c016800f10f6 0x1fac03e801b001f 0x226403e8663060e) (w 0xb66f988228037 0x404000805110d5 0x1fac00740018332 0x444c808f060e)) (q (w 0x20a2000c0910036 0x232007c8250c0e 0x6e19c80018002 0x2028c10b0001) (w 0x20742f5407d8476 0xe6c118841e811b 0x29e415783f707be 0x113c47e88931132))) (q (q (w 0x36c433408f8432 0x226444988951122 0x2342048c44f11fa 0x36e46488bd03a2) (w 0x3ee455895f0b15 0x22b2080c1d110c1 0xaec00040fb81f6 0x46615f80008217)) (q (w 0x2091c2c10001 0xdbc000412b86e2 0x4e61c080008263 0x209dc40f0001) (w 0xd44000413f8296 0x54e1a680008297 0x20a3c1470001 0x52400041438286))))) (q (q (q (q (w 0x5160a280008293 0x20acc3550001 0xd6c000415b86b2 0x5861ab800082bb) (w 0x20b1c3770001 0x6c116416586ba 0x67e00d82b882e7 0x8a20d6c01b056d)) (q (w 0x8bc00041af8036 0x6d611c80008363 0x20dfc34b0001 0xdd400041db846a) (w 0x7861a7800083bb 0x20f1c98d0001 0x2f4400041eb979e 0x806640800083e7))) (q (q (w 0x2102c2c70001 0x11c40004213993e 0x87e24080008437 0x2110c01b19f1) (w 0x6c5a1422392fe 0x8b668980008453 0x2117c4c30001 0x28e400042358992)) (q (w 0x8ee52280008473 0x211ec4cd0001 0x381c000424199a6 0x91e2798000848b) (w 0x2129cdf50001 0x256c00042579cf2 0x996755800084b7 0x213ec5010001)))) (q (q (q (w 0x263c000416d82da 0xa5617880008507 0x2153c5110001 0x154c00042ab952e) (w 0xac62af8000855f 0x215bcf290001 0x206c00042b9902e 0xafe29b80008577)) (q (w 0x2160c58f0001 0xd8c00042c386e6 0xb1e1998000858b 0x216ac4430001) (w 0x25c00042d7866e 0xb662988000812f 0x20bbc1770001 0x5d400042dd8a4a))) (q (q (w 0xb7e415800082eb 0x211bc2370001 0x97c00042e18dba 0xba618e800084bf) (w 0x2177cb590001 0x6c38f40c98192 0xbce222800085e3 0x217ac3090001)) (q (w 0x195c00040d981b2 0xc1632f800085fb 0x2184cc670001 0x19dc000430f8ce6) (w 0x2de05b80008623 0x2060c0c10001 0x45400040b38166 0xc566988000822b)))))) (q (q (q (q (q (w 0xb9a136c26d0001 0x98c00042e78036 0xc661cc800084c7 0x2128c01b04a1) (w 0x6c1dd40019292 0x6e00d80ca863b 0x180a065c46103ad 0x1efc2e5824b04f6)) (q (w 0x1ccc314424b860e 0x2a606f80a90156 0x882055c3df0535 0x1bfc4684221807e) (w 0xa44275429b9186 0x22640c88890865b 0x1274189419190d6 0x21ac4de88508667))) (q (q (w 0x186c5b543359222 0x30418480ca866f 0xcf609581d68673 0xcfe09283350eb1) (w 0x12c21a0c32719d1 0x22c435434391be 0xd1e1af8158868b 0x23a1a4c1190f9d)) (q (w 0x395475b408f80fa 0x58c5c280b68697 0x367404781990392 0x1f4048807d0436) (w 0x24610c8618811f 0x8bc05bc44f0f5e 0xc1410d8563011e 0x21c40e88878811f)))) (q (q (q (w 0x12fc2818c30869b 0x189c3b5889301b6 0xbcc10c80fb036a 0x1ebc0828563011e) (w 0x158c04782f3089e 0x1a5426c408f860a 0x2744428839b097e 0x4e444a80c90d16)) (q (w 0xcb415340db9132 0x724674830f02c6 0xd3c06d888e869f 0x79c0eb40db811e) (w 0x56c0048a6703ba 0x32406d82050612 0x187c44a408f811e 0x23c449888d1122))) (q (q (w 0x23e182888f0272 0x26f4074839b0641 0x34c43b829b13a2 0x8640648851112a) (w 0x189c3b587591222 0x4e4047844f0f5e 0xc14447808f0322 0x2763aa809c81a7)) (q (w 0x225444884e11119 0x4e431784bf1136 0x223c18280d3011e 0x34e1cd866e811f) (w 0x214425f81390d2a 0x23a06dc86b1132 0x39545334191867e 0x32a0f3c1590276))))) (q (q (q (q (w 0x3dc42842058246 0xa6e44c84bf10d6 0x58c07a820502b1 0x18a102c1c919d2) (w 0x224444a81d90b0e 0x8141798555046a 0x4c4146834a80c7 0x79c0e48ce9052a)) (q (w 0x22640c8829b00c6 0x18e04780c901b6 0x2142047c9f7045d 0x223425f83a30d2a) (w 0x36e43588991122 0xb92031c88f00c6 0x49402e4191896a 0x4e42e183df00fa))) (q (q (w 0x11e410841e78ac6 0x81607489d10736 0x4a41528001106d 0x32410288730fa2) (w 0xbc214dc449139e 0x1ccc23c87d10242 0x10407080e710e6 0xa6c02e8189137a)) (q (w 0x11244e787591222 0xbdc06981648243 0x21641068479054a 0x104c1198121109a) (w 0x11244e786270ed6 0x106c0d2412183ce 0x21d46d886cb09a6 0x26f402080e101ce)))) (q (q (q (w 0x1d64488805d0312 0x20ca070c3070f02 0x13dc27f863105de 0x26d423c83d708e6) (w 0x8cc090812501c2 0x39e2098c0103ce 0x486047821b045d 0x14fa0c4cc01141e)) (q (w 0x20f42ab800100ae 0x86422489cf1142 0x20f40b1815b113e 0x22e42e8887480af) (w 0xf740948057008e 0x1d743b58779015e 0xc1c31389110f02 0x300407381890eb2))) (q (q (w 0xfc12581ae808f 0xe343d781810e0e 0xe0c096844f1802 0x214c42b8a2710b2) (w 0x39c0c4804710b6 0x4941ee404780c6 0x1de43ac8911015f 0x172c110412d8c4e)) (q (w 0x14fc00d843d0162 0x21644da84f50b62 0x216c4298afd10ae 0x113c3bc87af025a) (w 0x49407381890c4e 0x6e03180471802 0x1c8a023c2190155 0x12dc16981ad07c6))))))) (q (q (q (q (q (q (w 0x1f443b88623097a 0x21cc399887902ce 0x11e4102813310ea 0x32420980e10466) (w 0x11244e7844f0f5e 0x2ffa055c56305e6 0x216448d89b50856 0x1ebc42b88610eea)) (q (w 0x2ac2b182f3089e 0x2ae0318c010036 0x1ec040848704a1 0x23144548d910aae) (w 0x1ebc2b182f3117e 0x105c00840b1889e 0x4cc09a84ef0966 0x19441ee847901d2))) (q (q (w 0x1de405883c709fa 0x189c04e89110ed6 0x158c1bf82f30eb2 0x18c00d80ab1802) (w 0x14408780ca8023 0x6e07a813911c2 0x33a400d80171119 0x18c44885f30392)) (q (w 0x276008886b0332 0x7414681910d29 0x27441a580270736 0x5c44680c91b9e) (w 0x27444885f319d2 0x440cc886b10a2 0x1d6448883188023 0x4442a886f002f)))) (q (q (q (w 0x26e41528000804f 0x30044de87d1024a 0x11c022409d90de 0x18c04e8c0101f6) (w 0x244445688ab10aa 0x11244e7844f0f5e 0x11600880270eb2 0x121c12885f91801)) (q (w 0x2274706807b0102 0x22b422787af008a 0x4442a8063004e 0x72400d8ce8804f) (w 0x9c0cc80630be6 0x84200dc0630312 0x3244e8839b05b6 0xf0c21785c0804f))) (q (q (w 0xe8c21a846b0832 0x22b4013889d1c1a 0x215445580e90036 0x18c008886f115e) (w 0x176416380ca8023 0x158c090401b8272 0x214400b886a804f 0x5e00881390682)) (q (w 0xa9a022c12b0195 0x373c2de81d70256 0x3b5a023c527024a 0x58c18786971456) (w 0x11e074804680c7 0x2ae41b897907fd 0x18c055804710a1 0x5c06080c90b4e))))) (q (q (q (q (w 0x3dc43540478022 0x21440198c01096a 0x11c44740638826 0x17b2023c01100c6) (w 0x5e2031c7f50416 0x68c5fe40ab808e 0x226c1e3842b13a2 0x113c47e889114f2)) (q (w 0x4400b80470192 0x33a444780ab1802 0x36c008c0110316 0x2ae23f8250808f) (w 0x106a023c047111d 0x15c403831f019e 0x11e409981350252 0x4943b583070f02))) (q (q (w 0x1de43ac891107ba 0x27445640578c4e 0x244442880571156 0x300422489cf0eb2) (w 0x204055878680af 0x223453c889300f6 0x300422787af1136 0x44023805710a2)) (q (w 0xa644594047802e 0x181c29a817d1802 0x1a543ae876b0ef2 0x21441d1862701d2) (w 0x224c448888d086a 0x5c008804710d6 0x5e0c280588023 0x5c117800300b1)))) (q (q (q (w 0xbcc16c8252808f 0x11e409340578ac6 0x15c16b88b51386 0xc5412d815906be) (w 0x440c285a502da 0x1f202bc5630272 0x158c0238057011e 0x11e00889ab0022)) (q (w 0x59202bc1851b9d 0xa9402b81b50baa 0x22ac22489cf0fa2 0x440238017115a) (w 0x22342c88898813b 0x23f444a88931122 0x11d422f40ab889e 0x1b2c35f874d09f2))) (q (q (w 0x201c03d8ad1090e 0x1e0408e888d07ca 0x12fc0d3407b860e 0x1240f7800b00f6) (w 0xc140f6825a8017 0x2af410c884914ce 0x22f445388c30302 0x1ebc313877910be)) (q (w 0x33a4005407b889e 0x44055807b03de 0x2272005c09d008e 0x215445588b3040e) (w 0x444d5809d0016 0x2ff40d184268017 0x77412340478aae 0x1974005407b83ae)))))) (q (q (q (q (q (w 0x13fc1eb400b8022 0x27445928dce8023 0xdec3a4409d8192 0x11bc17e81951132) (w 0xba4213842b0272 0x2ae447800b0d0a 0x178474c82770d55 0x564091849303ae)) (q (w 0x15cc45e40b184a6 0x113c25f84a511fa 0x223c44d84110a46 0xb640ec80b11386) (w 0x2ac0478555046a 0x1f4092814316d6 0x169c00581390d0a 0xfcc20486a88157))) (q (q (w 0x2c66ce842507e2 0x3674058873f1ab1 0x89a058cdcf0696 0xf5421587790722) (w 0x4944e1809f0c4e 0x65c0f080b10286 0x192c4e88dcf003a 0x223c00580ab0192)) (q (w 0x363c0688342819f 0x189c3b58e21032e 0x2254149861281b7 0x10ac11584370b8a) (w 0x1ec04f8893111a 0x4ec188830f048a 0x2ac06785a701b6 0xc140da82190016)))) (q (q (q (w 0x212427f8d6e80f7 0x50c09b88c3114e 0x189c3bc807b024a 0x223c00580ab019e) (w 0x8a203dc88f02f2 0x1ad40c9891f052a 0x33e0cc80ab8556 0x36e04e82fd04b1)) (q (w 0x1ee00580cf00f5 0x15fa06dc0db0329 0x65c06880f31b1e 0x6144d580170452) (w 0x46008883c802f 0x3adc0e6829305e9 0x225406c832914ce 0x26ac04f8011086e))) (q (q (w 0x2407c81ed16d2 0x4940a1813f0292 0x11ca008c01700ee 0x11e4232856d0cd2) (w 0x113c4d5855711fa 0xac445583a3115a 0x5c00888b3113a 0x1ec00a807b0016)) (q (w 0x14e44e840118016 0x56064819700fa 0x2a00bc4c10bdd 0xc4416f4077832e) (w 0x1dc068800f01da 0x54313876b002e 0x1de0088c010016 0x3004007c017001d))))) (q (q (q (q (w 0x1dac710819701a2 0x4400a862700ee 0x103434e40178016 0xb6409c85630b7e) (w 0x109c04c8c01012e 0x1de06d82e9012e 0x1ee005813f0161 0x1ec4e183d71801)) (q (w 0x4403b864b03c2 0x5c09f8143024a 0x9c60040778016 0x3a04cc0770022) (w 0xf42007c0d101e2 0x1dc04c80d9824a 0x5e0088c01002e 0x41c2c9845b084d))) (q (q (w 0x1de17482d9012e 0x1dc32581e100f5 0x5406d80c90022 0x270c1eb40778016) (w 0x50c092856300ee 0x44600800b002a 0xf0c02f83648017 0x1de407580dd01c6)) (q (w 0x17e4108825508be 0x11e423288ad0c4e 0x22741d1886f004e 0x5c0058c011156) (w 0x3342005c0110cce 0x19740054017836a 0x2eb41e2400b8022 0x20e42274011908e)))) (q (q (q (w 0x215c080885880bf 0x1ee1af820880ef 0xcd204cc23d0b2d 0x12d425888510306) (w 0x19bc4b3839b08a6 0x189c3ac876b1b3a 0x169c0058139036a 0x21ac577883a81bb)) (q (w 0x38631386d3061e 0x2142071c1230489 0x38c0eb84eb01c2 0x23ea070c1b10b4e) (w 0x75c06e80e10522 0x3760d885a701c6 0x16d2070c1b51b9d 0x26f410884ed148e))) (q (q (w 0x1ebc31386d301d2 0x21444498895089e 0x864337839b10d6 0x2232071c13901ba) (w 0x7ec07482e70102 0x26604c88788103 0x225404c80810eb1 0xfd406e82190b4e)) (q (w 0x2060da813901c6 0x2184429891b0455 0x3cfc44d409990b2 0x1efc44a88991122) (w 0x2041428893060e 0x86406e80e30132 0x12c47d40818272 0x20406e8063070a))))))))) (q (q (q (q (q (q (q (q (w 0xc1400581390362 0x21cc1a6887480c7 0x1de03b885a8103 0x21d204cc04502b1) (w 0x21dc439887902d2 0x3ba40e182a281bb 0x1460288461012e 0x12ca031c33f00c5)) (q (w 0x38e07484790a06 0x335c0e085411501 0xab4073c1990ce2 0x3ae2d3800b00c6) (w 0x664014803d0341 0x44c25a85fe8053 0x22441fe854c807b 0x3a401e888d0a32))) (q (q (w 0xf6156886b0332 0x6c4188832d03ad 0x169c01e885081e7 0xf6005806301d6) (w 0x18e42b860f10a5 0xbcc2f0805100f9 0x2c09c82d5004e 0xe5c73040518ac6)) (q (w 0x259c6188b75096a 0xf44e88d9d0736 0x144313876b0016 0x38c04040eb8192) (w 0x324313876b00ee 0x1dc10c830480ef 0x2da040c05101d6 0x1b42040c08100a2)))) (q (q (q (w 0x20405bc165054a 0x20602884a313be 0x3ac071c34507b5 0x49402884a31332) (w 0x86432540eb8102 0x49407580e300ee 0x14425189990102 0x19fc33d807480a3)) (q (w 0x399c0e3407594da 0x152417781d708ce 0x8540e3407783e6 0x1514032859d04fe) (w 0x1dc28d89670a26 0xf403a81f70656 0x19602880c10016 0xfca03bc1390671))) (q (q (w 0x115451f84250f2e 0x137c5d6857e8103 0xf40648081096a 0x902040c0510016) (w 0x145424f86890c86 0x1dc678839d147e 0x170c67282d509b6 0x115430680810272)) (q (w 0x3042b1800b007a 0xc12028c06500a2 0x1de25187ab0122 0xd140928051004e) (w 0x194028802700c6 0x1bc028c03d1802 0x412031c00b007a 0xa422787af0172))))) (q (q (q (q (w 0xf40288063004e 0x9e01e8c010016 0x562016c02d1131 0x7ac21982f30c5a) (w 0x109c01284550546 0xba411a82d9012e 0x842012c1bd0272 0x12c13984d1017e)) (q (w 0xe6c0a581e10162 0x231c01289d10c96 0x32406d80150376 0xf62d380270016) (w 0x208c44c88df0205 0x1cbc025c6270ed6 0x9c005886b007a 0x6ec48f81e280a3))) (q (q (w 0x196013800b00c7 0x144032804b10d5 0x9406d403d807a 0x1a14507807d011e) (w 0x96005803d004e 0x300403b8015004d 0x84200ac03d004a 0x6ec1cd847904e6)) (q (w 0x2c04e89d11802 0xf40128027027e 0x9400a80d9002a 0x20ec23b889a802b) (w 0x3002012c893111a 0xc4a00ac03d002a 0x31c0eb81e5092a 0x4e40ac81630256)))) (q (q (q (w 0x8e46a38b6e804f 0x5340eb8549016a 0x70455c81c5018e 0x71c06b403d88aa) (w 0x122401e832704ca 0x564134802705e6 0x33942d2831502da 0x26ac2b1865d05aa)) (q (w 0x4e400a800b0026 0x23c2b189aa8027 0x4e03e8013002a 0x1184013c18501c1) (w 0x4c12f812b03ae 0x82400a818504fa 0x4c0c2827d06be 0x5432e80151356))) (q (q (w 0x214407385e48097 0x9e013801480a3 0x1854147823b02c9 0x540138489079a) (w 0x52013c00b08aa 0x12c01380658cba 0x17c4d540278026 0x8640098027002a)) (q (w 0x12e0f68008804f 0xae422489cf016d 0x9e0098015004e 0x149a02fc10b066d) (w 0x15c00a400d801a 0x1ebc30c81b50026 0x26ac0098219089e 0x54c3e74077802a)))))) (q (q (q (q (q (w 0x1dc01380990216 0x26ac00a825f0026 0xd1c104407d802a 0x1f603b801300fa) (w 0x1f403b830d14cd 0x1f600a89ab002a 0x20612f833d02b1 0xc9c0a7806b1019)) (q (w 0x120c14e86231736 0x226c53c800d0c66 0x214444888931132 0xc1c3ef812506be) (w 0x273c22787af11fa 0x9c0ac89ab0892 0x1f401484890102 0x2c00a801300ee))) (q (q (w 0x5403b807d00be 0x5c00a400d80ca 0x5e0b28013801a 0xc54141830b14cd) (w 0x541458013002e 0xccc0124013801a 0x279418889ab030a 0x4e40d8814b03c2)) (q (w 0x5240258143024a 0x540068013027e 0x52409f809a804b 0x15e09f8056804f) (w 0x524025802514cd 0x3400a8013027e 0x42c01783148027 0x3400a828b002e)))) (q (q (q (w 0x15c06c40138026 0x26ac0068013004e 0x5432e80150016 0x25e423c85f68017) (w 0x36313876b1862 0x149a009c85101a6 0x21ac42880e9014e 0x561af82090d16)) (q (w 0x20ec4288aef10d5 0xb0400a8160802f 0xf4c10585a8802b 0x7c41d984270b06) (w 0x4079819c804b 0xd7c00a8209048a 0x226a013c2c102c2 0xbe449888d006e))) (q (q (w 0x22540b482e31719 0x226406280011136 0xb0444985f30392 0x39bc0ce40378332) (w 0x12e000805b0336 0x58402582c100f5 0x1fac0138015006e 0x5940058cd5060e)) (q (w 0x74c6c5844a802b 0xb2c0f883b31396 0x9e09c800b0622 0x42009c1390025) (w 0x1b4c00b886b0382 0x5415280130c4e 0x6fc0d8808c8023 0x6fc0d883490272))))) (q (q (q (q (w 0xbc44a40138272 0x8640088013002f 0x52008c139002a 0xa0475b40138026) (w 0x4640eb81e900a2 0x9e0d8800b004e 0x9c09c8219002d 0x335400a80110026)) (q (w 0x184437440118016 0x4600883048027 0xecc2c18463084d 0x12fc392401583e2) (w 0x5e44d888f1096 0x25e4437850f0e49 0x9e43b8879106e 0x212423c81290be9))) (q (q (w 0x2144337839b002e 0x16bc0eb826d004e 0x9e09c835f0362 0x1154337857717f9) (w 0x541888161004e 0x2c2d781d7048a 0x6c400881390862 0x75c00a83110232)) (q (w 0x6c4008800b0b5e 0x295a013c1390862 0x16bc0eb402f8526 0x229a01bc1b1048a) (w 0x61c46888c303ea 0x5841af88510262 0x9c01b802f03ae 0x6c400580110272)))) (q (q (q (w 0x224c0fa888c805f 0x16641d8403790a2 0x20ec09483d08097 0x1441d7885480a3) (w 0x144107885e80a3 0x7c402589670186 0x1db408c84f70622 0x4400585af03ae)) (q (w 0x9c09c84310362 0xdc44d402f805e 0x9e09c8027005e 0x16bc188826d03ad) (w 0x72467483850aba 0x2c0d880270052 0x2c66a83050022 0x21bc4bc80668023))) (q (q (w 0x4c4de40278116 0x98425a886b01d2 0x9c2f5864d02a2 0x4e42884130ace) (w 0x2184013c50907ad 0xde19f8010805f 0x226a025c0710391 0x12c013c83b004e)) (q (w 0x2c0128311028a 0xf4409c8431024a 0x4e40088125006e 0xde2a58850804b) (w 0x11e427884f70219 0x18444cc8d8f0396 0x26f407486e70dd2 0x21bc23c81708097))))))) (q (q (q (q (q (q (w 0x12e02588371922 0xfcc52883ad0bc5 0x5c2028c2eb08aa 0x20cc42a8479097e) (w 0x494028804b10be 0x75c0c581e1036a 0x51407f81b10b5e 0x10c400a8311016a)) (q (w 0x4400580250272 0x1b9c4cc80688097 0x1464e1886b137a 0x15e21385771561) (w 0x193c0e3811705d9 0x115402b8a3f0a9e 0x146028885080af 0x51405a804b00ae))) (q (q (w 0x16bc00a81d70622 0x6c4092800b0316 0x10c4008814b03c2 0xd1200ac0250272) (w 0xf6a025c011024a 0x44092804b02aa 0xc4200ac0150272 0x33a40a283850aba)) (q (w 0x9400a80290392 0x2c66a80110016 0x299c63d8428802b 0x112012c2bf0482) (w 0x96c012804585c2 0x54008800b0b9e 0xb342be8a668097 0x173c12d80250096)))) (q (q (q (w 0x12e00a80110016 0x15e047857d0469 0x12e00580110096 0x51c02dc5cf0011) (w 0x22c017405f828a 0xd7c02280dd1076 0xb8400987ce808b 0x54025805f008a)) (q (w 0x4e0058011024a 0x21e42e385090915 0xbc045887510e6 0x226402f80131076) (w 0x5400881250016 0x2bc00840138096 0x4c31387790da6 0x189c3bc83db0096))) (q (q (w 0x44092804b0026 0x6e170801a8027 0x3cda017c05f0015 0x29ec01e81c71522) (w 0xc9c2cd8455057a 0x5400585cf1c92 0x941af80170022 0x4444c801b005e)) (q (w 0x4402b80150026 0x182c04440178016 0x32c09582c70426 0x2c2e782e116d6) (w 0x109c2bd8bfc8037 0x96c028845514ce 0x4409285cf0036 0x5c00580150026))))) (q (q (q (q (w 0x2dac1c28036802f 0x540098011024a 0x96c08d4013802e 0x54008800b0b9e) (w 0x12c06c40178026 0x33a2008c011002e 0x4c00883270052 0x198c0058cd5002a)) (q (w 0x46005865b0016 0x6c4009c0b319a9 0x56a00ac0110016 0x4400a81150866) (w 0x560058cd50016 0x4fc00581b100b5 0x5400980110292 0xc02009c0110016))) (q (q (w 0x4a00ac86b04e6 0x13a2009c00b0cb6 0x4c00881150362 0x2e0058cd50016) (w 0x21ac25f80e90c21 0x33d400540119132 0x5e07483a08027 0x73c154838b00b9)) (q (w 0x1c9c25c8289050e 0x5ca00dc1df0892 0x1c2c00d82191c62 0x2b841ef84871d12) (w 0x203467a807911c2 0x16ac2b1889100e6 0x7442c480168037 0x226c449888703be)))) (q (q (q (w 0x5e22788fd1122 0x12e42508e891e5d 0x960ef844f0e2e 0x94014c21902c9) (w 0xc0415282b30552 0x1c9c44881df1c36 0xa2012c0e90892 0x944354029854a)) (q (w 0x9644a88510016 0x87415486370149 0x10c1d080a901ca 0x221c0ef858d08da) (w 0x224444c886b1126 0x273c22788fd10a2 0x2142d1402f8892 0xde005825d10a2))) (q (q (w 0x8942ca8e5d0f41 0x75c02181f90742 0x29e40ef803913ea 0x2144448886b1126) (w 0x113c47e868b0be2 0x204c7648f228073 0x10e0eb803d80e6 0x169c33380370071)) (q (w 0xde01285630016 0x203425f81c5111d 0x3a470d8611108e 0x77c224872719ea) (w 0x224444c800b00e6 0xaba01cc86b10a2 0x1044ed4045854a 0x162c29f843d0b9a)))))) (q (q (q (q (q (w 0x77c07483008083 0x12e00584490e4e 0x15bc2ca82031c35 0x116411f405183be) (w 0x2c213842b100a 0x8441cd8cf500af 0x3a243d280510c42 0x189c4a686670be2)) (q (w 0x3a402582b300e6 0x1124393844f11fa 0xdc00580430016 0x158c0128039046e) (w 0x184108404390a2 0x1442ab8621102a 0x12c1598e890f4a 0x23f433385f101d2))) (q (q (w 0x1cc2248727089e 0x874020405b8016 0xc0405682d10802 0x155c074852705fe) (w 0x21402d88a11152 0x113c47e81df00fe 0x10600584490e4e 0x184c1348a3d05b9)) (q (w 0x204c0eb8459052e 0x214039803d113e 0x1dd201ec00b0082 0x23f4023842b100a) (w 0x215c42c800b089e 0x215c4da89f51c0a 0x10c22788fd007a 0x9401c80370016)))) (q (q (q (w 0x20247648c5e807b 0x213411b81d700e6 0x10e22c80468083 0x1044398c5f1536) (w 0x21c4426844f11fa 0x2c01b8039007a 0x223201bc0250ac6 0x8441cd81a9182e)) (q (w 0x3a243d280510c42 0xacc2d38667010a 0x112447e87270602 0x17c400581df089e) (w 0x9401b886b01d2 0xc2201bc8511122 0xa9412240398432 0xf601b88910096))) (q (q (w 0x2c01e801b1129 0xba00dc86b10a2 0xf6345812b065e 0x214401e80171129) (w 0xdc005801b10d6 0x6e0ef84b8802f 0x1e9c028861d1135 0xacc0ae86cb06be)) (q (w 0x16fc2e2804b054a 0x1fac2b1801b0432 0x1c9c22788fd060e 0x2c03c807f0892) (w 0x2f5402b403d8cce 0x2c67a880d1c32 0x17c401e82850083 0x189c4a681df002e))))) (q (q (q (q (w 0x2244039844f11fa 0x121c73d403d8016 0x18cc32c824d05f6 0x1c5c18387eb1132) (w 0x1fc2248727089e 0x6c2d5889b00f2 0x170c2e283df0016 0x2c00d82190b7e)) (q (w 0x25340ef8040808f 0x1cc22788fd0c4e 0x5c01e8047050a 0x22442b18037059e) (w 0x37c2fd403d8016 0xe601c801a8083 0x6a01ec03d10a1 0x27f41278219050a))) (q (q (w 0x2c448803d0256 0x21ac00b80370ac6 0x9c40208e88807b 0x1e9c1508050808f) (w 0x17c4020807f0d96 0xfe01f866703be 0x33d444980431019 0x214422788fd00e6)) (q (w 0x2c448803d002e 0xbc01f88508083 0x1c9c22788fd0036 0xca01fc68b0892) (w 0x21440f980850bd2 0xfc01782850016 0xdc44880410d16 0xbe005803d002e)))) (q (q (q (w 0xe6c2db827508d9 0x1164212842707be 0x113c3d78c5f1536 0x21cc399884d10e2) (w 0x2c00b803d005e 0x2c01c8890802f 0xc8a017c03710d6 0x33d428387310a66)) (q (w 0x1c9c70d81ff008e 0x77c2d384490cce 0x21ac167800b1122 0x214401b80170332) (w 0x960128017805e 0x22a017c2cd0575 0x21ac4288025024a 0x84417c888e806f))) (q (q (w 0x1cc40684790046 0x3a420985670016 0x21ac0098851006e 0xde1138c2e8047) (w 0x8a01cc6630045 0x4ac197403d8cba 0x1061f782b6807f 0x2ddc03981091135)) (q (w 0x2f441181c11076 0x2c44c888f08f2 0x10e31387790ed6 0x11e459826711a1) (w 0xe40c280590085 0x21440118013007a 0x46008888e8047 0x189c3bc8bf109e9)))))))) (q (q (q (q (q (q (w 0x341cd817d0073 0x8c32d866308f2 0x11e42ed400d8026 0x4c038889b1076) (w 0x66466b403d8046 0x3a42248611096a 0xf4011801310d6 0xe2006c663001a)) (q (w 0xad201cc2110736 0xefc297848f07f6 0x494108806901aa 0x21ac01280e919ce) (w 0x3431387790ed6 0xe2021c02308f2 0x21ac01280e9024a 0x197423c800d0026))) (q (q (w 0x1a2c19d8042804b 0x7240ab800d0026 0x5ba021c023004a 0x2264021889b0c66) (w 0x1f7c4488895004a 0x5ea006c00d060e 0x66466b84b503fa 0x191431387790ed6)) (q (w 0x8c009800d007a 0x460088448801b 0x42012c16304dd 0xe2008c6630cb6) (w 0x5c074812508f2 0x34008801310d6 0x75c01a811e802f 0xc5409880ef018a)))) (q (q (q (w 0x1f0412b82630012 0x444d403584b6 0x17e43e8836b054a 0x12412d80351126) (w 0x11244e7865d1132 0x4444880170056 0x6a400981c90be6 0x66a000c023001a)) (q (w 0x4124806f01ce 0x2144009800d0046 0x3669b821e8003 0xc00282cb043d) (w 0x64c01880088023 0x4c003800c8027 0x2c00880010016 0x2994005400d81b2))) (q (q (w 0x9ec26086608023 0x223c46f882304e6 0x196c00483b50027 0x4a00bc00102ee) (w 0x400b80139b5a 0xfc00640178cb6 0x5c00981e2801b 0x4432d8001001a)) (q (w 0x840c9400d8cba 0x7541214013832e 0x5e15782df0596 0x1312006c00d04f1) (w 0x2416f817703b6 0x196c00680010016 0x189c3b5818e801b 0x8e116802190d6))))) (q (q (q (q (w 0x82006c001001a 0x4006819701e2 0x50c043888e801b 0x40068021824a) (w 0x64c000400d8cba 0x78a015c00d0332 0x50c05086b51b5a 0x3600680010056)) (q (w 0x63404a402b819a 0x15fc4a6882301a2 0x226425f86270636 0x34000888f10d6) (w 0x4ba018c0010042 0xa2c018800d0cc6 0xaa006c0310002 0x4fc0a48009030a))) (q (q (w 0x360008031001a 0x340cc80ab0001 0x240098a64801b 0x401180010016) (w 0x40bb80088027 0x1dac00781968057 0x4009865b0c4e 0x15d45d1809e801f)) (q (w 0x2c1c785d9004a 0x363c0a04025801a 0x36b419881928063 0x942b140318062) (w 0x189c4a68031071e 0x4c0068001001e 0x14001800b002e 0x162007c88f0026)))) (q (q (q (w 0xa2c007865d0cc6 0x3e447800f0002 0x12f425b843f1d61 0xf1c23c83d70756) (w 0x226c28f880d02d6 0x8c0154013911e 0x58c09e40238002 0x279c60b81cd0026)) (q (w 0x65c0c980f1003a 0x42d580231456 0x4e006800f0826 0x760058caf043d) (w 0x4446ff80330461 0x1c1118ccf05be 0x3c2098001003a 0x40cb8013001a))) (q (q (w 0x10ac29e888e803b 0x6cc1dc89c3084e 0x189c4a681931646 0x2ec157402381fa) (w 0x2c32d8023000e 0x3c009800d003a 0x3c01d80258002 0xac2b380228057)) (q (w 0x3c009800d003a 0x102c023400d8002 0x340768d8f108e 0x40688025006e) (w 0x74313894d0ed6 0x5a006c001032e 0x4c0068003000a 0x2794000400d8016)))))) (q (q (w 0x1b0402982c28027 0x3c009801d8cc6 0xa2c0008197001a 0x22006c001001a) (w 0x84006400f827e 0x3600080cf0002 0x2c5328001152a 0x8618d88988027)) (w 0x16fc01785dd1955 0x8e18481650576 0x12c2730059 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1294451),(5,46),(6,1835123),(7,87421577478278),(8,1687696),(9,13825687667),(10,1396215950243938342),(11,70728875755933253222948911),(13,463901001410535466),(14,7637776289920093085830),(16,136347159814169),(17,623992812530482087931029962867),(18,1540367424217612403),(19,138548935024666),(20,10335182891),(25,1139547611097399374),(31,1139547611030438069),(32,129207784562827),(34,1053926984461475887),(38,9335174021310045216913),(39,132506252337223),(42,4612231017207976632342),(49,123705729704089),(54,188024206442518),(58,1139547611097473241),(65,1139547611097555151),(73,113804889907271),(80,123155772473377),(81,1035894438440067097),(108,128656686145651),(159,10671579275),(161,10671595675),(164,10671579283),(175,4949452702198146668784348896100498),(186,139103322087597),(191,136349911621664),(194,13893034119),(207,1378164161628233746),(213,15235211379),(241,10671579270),(249,139104932823221),(256,15100797085),(264,5503500310),(273,10738720907),(309,131951059410991),(313,12215058455),(325,100615985512583),(335,131953274781743),(342,86871888511009),(354,9335106444225487724591),(356,1139534415279677585),(367,819748601005752435),(384,1396146124410372118),(385,168778189234194),(387,413),(398,1072090532207275337998464704534),(402,1062963870932803631),(487,123705729687699),(548,420),(578,14161166451),(588,563012083009585200),(604,26391433527334),(621,1121525514932789455),(689,15436898419),(703,7718240278),(770,1657386792259289136),(787,428),(830,1058469621718966407),(835,10671595673),(848,13893214406),(872,1666460520423514162),(915,3449143),(918,3547447),(919,123705729695897),(940,432),(943,1139547610023583904),(949,3514711),(956,3514715),(982,1013424829015400495),(1059,136351656902713),(1203,139103322218696),(1206,3449175),(1213,6715330999843625779334),(1237,1499250),(1255,3449203),(1267,114363102060679),(1273,100615985512595),(1349,123709555318944),(1354,123705729695889),(1386,8855473083357954695207),(1392,9298240006267967471818),(1395,10671570977),(1401,123705729687687),(1460,100616052662407),(1466,76473745650166570851860680),(1536,2039922),(1577,123705729687702),(1640,100615985512586),(1642,1892466),(1651,1540279456575709215),(1742,128656753631370),(1750,87421443252359),(1764,114912791191690),(1805,1396146674501730335),(1826,1067482318263410859),(1832,123705595469969),(1840,1013430876934668495),(1897,9664061471)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2567298 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x77c00d80290029 0x20c135886b1122 0x1dac39680250cb6 0x2a5400586270eb2) (w 0x9200ac001001a 0x96313876b0cb6 0x6e435801b1121 0x2c3d68e450649)) (q (w 0x8c10c801b0053 0x2c00a80250ac6 0x4c000800d152a 0x9cc02a8898802b) (w 0x6e42388231136 0x400682010029 0x33440d58040802b 0x560008013002a))) (q (q (w 0x1b42011c97b0001 0x11422489cf0cb6 0x5401180070016 0x21ac0108822800f) (w 0x13ba003c0070043 0x3443bc82110126 0x189c23c85090932 0x224c41d8895032e)) (q (w 0x740cb40239136 0x400582c50012 0x7600a8013000e 0x1b4027826b0045) (w 0x65c11180d1036e 0x74313876b0012 0x40068013152a 0x1c4f9800b002a)))) (q (q (q (w 0x15ac44840078002 0x2b5430284790966 0xc1c25c876b0f7e 0x279c21584550c4e) (w 0x4c0cb802901a2 0x2c32d82df0432 0x40038a95000a 0xc0058017001a)) (q (w 0xa2c0108007000a 0x32001c001000e 0xe00180010e5e 0x2b82002c00103c6) (w 0x154454584671b92 0x654068857f096a 0x4fc32d804d0ac6 0x400681bd0006))) (q (q (w 0xb2425a857e800f 0x340de819501a2 0x145b4801b0002 0x1c000800d037a) (w 0x1e00180d90022 0x40038af30009 0x7cc0af4007801a 0x78c33e85130c92)) (q (w 0x5240a184db090a 0x4003800d0006 0x78c0c280208013 0x400380030012) (w 0x1a0c33f82168013 0x39840eb8019003e 0x2dd41cb81750d42 0xfc14f8d9d12ce))))) (q (q (q (q (w 0x1d7c0de81e3027e 0xc004800d000e 0xca004c00b0002 0x1c209800d00ea) (w 0x12004c0210012 0x160038009030a 0xc0a18125004d 0x3403180050002)) (q (w 0x3004000c0030002 0x160008cd48007 0x2b9a003c31d0eb1 0x78c0c940098286) (w 0x3354051800a801b 0x26ac43588230002 0x4600188990002 0x3a400080070015))) (q (q (w 0x2144002886b1122 0xc5c181819e800f 0x22440ef8e1b0602 0x12fc673847b000a) (w 0xc44c8001111e 0x11244b6872701d2 0x26ac428886b0016 0x394400840038002)) (q (w 0x400382ad1da6 0x26ac428800b0006 0x36b400640038002 0x1600180110372) (w 0x223a003c6870021 0x40038c0102fe 0x2405040018006 0x600180050002)))) (w 0x314c0c980f1001d 0x400881bb079e 0x6 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h32 h55 h59 h61 h95 h96 h107 h109 h123 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u43 := (R (R (R Z4068 u32 32) u96 96) u107 107)
  have u45 := (R (R (R Z4069 u32 32) u96 96) u109 109)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have good : Claims4 f s2567298 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3895,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u18 Z983 18),(R u34 Z1917 34),(R Z2882 u55 55)⟩,⟨⟨(R u7 Z318 7),Z4059,(R u7 Z318 7),(R u7 Z318 7)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R (R Z2111 u97 97) u107 107) u109 109),(R u123 Z3106 123)⟩,⟨Z565,(R Z1367 u59 59),(R u45 Z2335 45),Z3495⟩,⟨Z730,(R u63 Z1566 63),(R u123 Z2640 123),Z3758⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3924,(R Z139 u71 71),(R Z139 u71 71)⟩,Z1037,(R (R Z2006 u71 71) u111 111),Z2932⟩,⟨⟨(R Z403 u71 71),Z4109,(R Z403 u71 71),(R Z403 u71 71)⟩,(R Z1233 u96 96),(R u98 Z2161 98),Z3223⟩,⟨Z616,(R Z1415 u32 32),(R Z2376 u109 109),Z3560⟩,⟨Z782,(R u43 Z1754 43),Z2692,Z3793⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3955,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R Z1070 u81 81),Z2028,(R Z2991 u50 50)⟩,⟨⟨(R u65 Z450 65),Z4158,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1268,(R u43 Z2230 43),Z3318⟩,⟨Z646,Z1464,Z2472,Z3620⟩,⟨Z816,(R u34 Z1802 34),(R (R Z2750 u119 119) u125 125),Z3828⟩⟩,⟨⟨⟨Z288,Z3980,Z288,Z288⟩,(R u82 Z1113 82),Z2054,(R u127 (R u123 Z3057 123) 127)⟩,⟨(R u43 Z525 43),(R u82 Z1323 82),Z2269,Z3452⟩,⟨Z695,Z1506,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3707⟩,⟨Z937,(R u45 Z1854 45),Z2788,Z3859⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3901,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z999 82),(R u98 Z1937 98),Z2898⟩,⟨⟨(R u7 Z323 7),Z4063,(R u7 Z323 7),(R u7 Z323 7)⟩,Z1189,(R u34 Z2119 34),(R Z3123 u128 128)⟩,⟨Z584,(R u123 Z1377 123),(R u45 Z2339 45),Z3521⟩,⟨(R Z747 u47 47),(R u63 Z1572 63),Z2654,Z3763⟩⟩,⟨⟨⟨Z174,Z3934,Z174,Z174⟩,(R Z1044 u17 17),(R (R (R Z2010 u71 71) u111 111) u119 119),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u1 Z420 1),Z4113,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1239,(R u43 Z2179 43),(R (R Z3227 u125 125) u128 128)⟩,⟨(R u45 Z622 45),Z1428,(R Z2380 u109 109),Z3577⟩,⟨Z790,(R u43 Z1766 43),(R Z2699 u114 114),Z3801⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3959,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1076,Z2039,Z3003⟩,⟨⟨Z497,Z4163,Z497,Z497⟩,(R Z1282 u81 81),Z2235,Z3325⟩,⟨Z656,(R Z1473 u61 61),(R (R Z2482 u111 111) u128 128),Z3637⟩,⟨(R Z826 u96 96),(R u98 Z1826 98),Z2756,Z3833⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4033,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1120 82),Z2059,Z3085⟩,⟨(R u43 Z531 43),(R u82 Z1331 82),(R u45 Z2283 45),Z3463⟩,⟨Z709,Z1510,Z2597,Z3721⟩,⟨Z950,(R u45 Z1872 45),Z2799,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3909,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u82 Z1009 82),(R u98 Z1950 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u7 Z362 7),(R (R Z4073 u32 32) u96 96),(R u7 Z362 7),(R u7 Z362 7)⟩,Z1214,(R u34 Z2134 34),Z3196⟩,⟨Z598,(R u123 Z1387 123),Z2355,Z3536⟩,⟨(R (R Z773 u95 95) u111 111),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2665,Z3773⟩⟩,⟨⟨⟨Z187,Z3939,Z187,Z187⟩,Z1052,Z2015,Z2965⟩,⟨⟨(R u1 Z426 1),Z4138,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1248,(R (R (R u43 Z2195 43) u47 47) u59 59),(R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨(R u45 Z628 45),Z1440,Z2450,Z3586⟩,⟨(R Z802 u32 32),Z1782,(R (R Z2721 u55 55) u61 61),Z3808⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z3966 u32 32) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1083 18),Z2043,(R Z3013 u114 114)⟩,⟨⟨Z512,Z4167,Z512,Z512⟩,(R u18 Z1290 18),Z2243,Z3335⟩,⟨(R Z668 u109 109),Z1490,(R (R Z2486 u111 111) u128 128),Z3651⟩,⟨(R u82 Z906 82),(R u98 Z1836 98),Z2768,Z3840⟩⟩,⟨⟨⟨(R u7 Z307 7),Z4044,(R u7 Z307 7),(R u7 Z307 7)⟩,(R u7 Z1135 7),(R u45 (R u43 Z2065 43) 45),(R Z3092 u59 59)⟩,⟨Z543,Z1342,(R (R (R u45 Z2299 45) u47 47) u61 61),Z3469⟩,⟨Z720,Z1533,(R (R Z2619 u55 55) u59 59),Z3733⟩,⟨Z962,(R (R Z1900 u97 97) u109 109),Z2859,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3917,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1023,(R u7 Z1965 7),Z2912⟩,⟨⟨Z399,(R (R Z4077 u32 32) u96 96),Z399,Z399⟩,Z1227,(R u98 Z2154 98),(R Z3201 u61 61)⟩,⟨Z612,Z1403,Z2370,Z3542⟩,⟨Z777,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2679,Z3787⟩⟩,⟨⟨⟨Z194,Z3945,Z194,Z194⟩,Z1063,Z2020,Z2971⟩,⟨⟨(R u65 Z443 65),Z4154,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1260 u17 17),(R u43 Z2226 43),(R u63 Z3269 63)⟩,⟨(R u45 Z637 45),Z1447,(R Z2457 u47 47),Z3595⟩,⟨Z808,(R (R Z1796 u97 97) u107 107),Z2736,Z3816⟩⟩,⟨⟨⟨Z275,Z3976,Z275,Z275⟩,Z1100,Z2047,(R u127 (R u123 Z3045 123) 127)⟩,⟨(R u43 Z519 43),(R u18 Z1303 18),Z2265,Z3384⟩,⟨Z674,(R (R Z1497 u95 95) u125 125),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3683⟩,⟨Z917,(R u98 Z1840 98),Z2781,Z3848⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4049,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1151 u55 55),(R u45 (R u43 Z2076 43) 45),(R u123 Z3099 123)⟩,⟨Z555,Z1358,(R u45 Z2330 45),Z3488⟩,⟨Z724,Z1545,(R u123 Z2629 123),Z3739⟩,⟨Z970,(R u34 Z1906 34),Z2873,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3896,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z985 18),(R u34 Z1922 34),(R Z2883 u55 55)⟩,⟨⟨(R u7 Z319 7),Z4060,(R u7 Z319 7),(R u7 Z319 7)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R (R Z2112 u97 97) u107 107) u109 109),(R u123 Z3107 123)⟩,⟨Z569,Z1369,(R u45 Z2336 45),Z3496⟩,⟨(R u7 Z735 7),(R u63 Z1568 63),(R Z2643 u119 119),Z3759⟩⟩,⟨⟨⟨Z146,(R (R Z3925 u32 32) u96 96),Z146,Z146⟩,Z1038,(R (R Z2007 u71 71) u119 119),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R Z404 u71 71),Z4110,(R Z404 u71 71),(R Z404 u71 71)⟩,(R Z1234 u96 96),Z2166,(R (R Z3224 u125 125) u128 128)⟩,⟨Z617,(R Z1420 u32 32),(R Z2377 u109 109),Z3561⟩,⟨Z784,(R u43 Z1763 43),Z2693,Z3797⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3956,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1072 u81 81),Z2029,Z2992⟩,⟨⟨Z455,Z4160,Z455,Z455⟩,Z1273,(R u43 Z2231 43),Z3319⟩,⟨Z647,(R Z1469 u61 61),Z2474,Z3632⟩,⟨Z818,(R u34 Z1810 34),(R (R Z2752 u119 119) u125 125),Z3829⟩⟩,⟨⟨⟨Z293,(R (R Z4019 u32 32) u96 96),Z293,Z293⟩,(R u82 Z1114 82),Z2055,(R u127 (R u123 Z3062 123) 127)⟩,⟨(R u43 Z528 43),(R u82 Z1325 82),(R Z2270 u107 107),Z3458⟩,⟨Z700,Z1507,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3716⟩,⟨(R Z940 u17 17),(R u45 Z1860 45),Z2793,Z3860⟩⟩⟩,⟨⟨⟨⟨Z88,Z3902,Z88,Z88⟩,(R u82 Z1000 82),(R u98 Z1942 98),Z2901⟩,⟨⟨Z353,Z4064,Z353,Z353⟩,Z1192,(R u34 Z2122 34),Z3177⟩,⟨Z588,Z1381,Z2341,Z3524⟩,⟨Z751,(R u63 Z1573 63),Z2655,Z3764⟩⟩,⟨⟨⟨Z175,Z3936,Z175,Z175⟩,(R Z1046 u17 17),Z2011,Z2947⟩,⟨⟨(R u1 Z421 1),Z4135,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1242,(R u43 Z2185 43),(R Z3228 u125 125)⟩,⟨Z624,Z1429,Z2435,Z3578⟩,⟨Z792,(R Z1769 u33 33),Z2700,Z3803⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3960,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1077 18),Z2040,Z3004⟩,⟨⟨Z498,Z4164,Z498,Z498⟩,(R Z1285 u81 81),Z2239,Z3327⟩,⟨Z658,Z1478,(R Z2483 u111 111),Z3639⟩,⟨(R Z827 u96 96),(R u98 Z1827 98),Z2757,Z3835⟩⟩,⟨⟨⟨(R u7 Z302 7),(R (R Z4035 u32 32) u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,(R u82 Z1121 82),Z2060,Z3086⟩,⟨(R u43 Z532 43),(R u82 Z1332 82),(R u45 Z2285 45),Z3464⟩,⟨Z713,Z1519,Z2604,Z3722⟩,⟨Z951,(R Z1875 u33 33),(R Z2802 u114 114),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3912,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1010 82),Z1958,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u7 Z363 7),(R (R Z4074 u32 32) u96 96),(R u7 Z363 7),(R u7 Z363 7)⟩,Z1215,Z2140,(R Z3198 u61 61)⟩,⟨Z606,(R Z1388 u95 95),Z2367,Z3538⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R u98 Z1735 98),(R Z2670 u50 50),Z3774⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3940,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1053,Z2016,Z2966⟩,⟨⟨(R u65 Z434 65),Z4139,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1251,(R (R (R u43 Z2196 43) u47 47) u59 59),(R u63 Z3265 63)⟩,⟨(R u45 Z631 45),(R Z1441 u96 96),Z2452,Z3589⟩,⟨Z804,Z1791,(R (R Z2722 u55 55) u61 61),Z3809⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3969,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1087 18),Z2044,(R Z3015 u114 114)⟩,⟨Z513,(R u18 Z1297 18),Z2249,Z3337⟩,⟨(R Z669 u109 109),(R Z1494 u95 95),(R Z2487 u128 128),Z3661⟩,⟨(R u82 Z907 82),(R u98 Z1837 98),(R Z2776 u50 50),Z3841⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4045,(R u7 Z308 7),(R u7 Z308 7)⟩,Z1140,(R u43 Z2067 43),(R Z3093 u59 59)⟩,⟨Z544,Z1344,(R (R (R u45 Z2300 45) u47 47) u61 61),Z3470⟩,⟨Z721,Z1534,(R (R Z2620 u55 55) u59 59),Z3735⟩,⟨Z963,(R (R Z1903 u97 97) u109 109),Z2870,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z3918,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1025,(R u7 Z1971 7),Z2920⟩,⟨⟨(R Z400 u71 71),(R (R Z4078 u32 32) u96 96),(R Z400 u71 71),(R Z400 u71 71)⟩,(R Z1229 u96 96),(R u98 Z2157 98),Z3220⟩,⟨Z613,Z1404,Z2371,Z3543⟩,⟨Z778,Z1746,Z2680,Z3789⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z3946 u32 32) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1064,Z2021,Z2977⟩,⟨⟨(R u65 Z446 65),Z4155,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1262,(R u43 Z2227 43),(R u63 Z3270 63)⟩,⟨(R u45 Z638 45),Z1452,(R Z2458 u47 47),Z3596⟩,⟨Z810,Z1799,Z2745,Z3817⟩⟩,⟨⟨⟨Z276,Z3977,Z276,Z276⟩,(R u82 Z1103 82),Z2051,(R u127 (R u123 Z3049 123) 127)⟩,⟨(R u43 Z521 43),(R u82 Z1316 82),Z2266,Z3385⟩,⟨Z675,(R Z1498 u125 125),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3684⟩,⟨Z922,(R u98 Z1841 98),Z2782,Z3849⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z4050 u32 32) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1156,(R u45 (R u43 Z2077 43) 45),(R u123 Z3100 123)⟩,⟨(R Z560 u107 107),(R Z1363 u59 59),(R u45 Z2331 45),Z3489⟩,⟨Z725,Z1546,Z2630,Z3741⟩,⟨(R u18 Z972 18),(R u34 Z1910 34),Z2875,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3897,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z997 82),(R u98 Z1932 98),(R Z2884 u55 55)⟩,⟨⟨(R u7 Z320 7),Z4061,(R u7 Z320 7),(R u7 Z320 7)⟩,Z1182,(R (R (R Z2116 u97 97) u107 107) u109 109),Z3111⟩,⟨Z571,(R u123 Z1371 123),(R u45 Z2337 45),Z3500⟩,⟨(R u7 Z738 7),(R u63 Z1569 63),Z2647,Z3760⟩⟩,⟨⟨⟨Z159,Z3928,Z159,Z159⟩,Z1039,(R (R (R Z2008 u71 71) u111 111) u119 119),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z406,Z4111,Z406,Z406⟩,Z1235,(R u43 Z2172 43),(R (R Z3225 u125 125) u128 128)⟩,⟨Z618,Z1423,(R Z2378 u109 109),Z3574⟩,⟨Z786,(R u43 Z1764 43),(R Z2696 u114 114),Z3799⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3957,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1074 u81 81),Z2031,Z2997⟩,⟨⟨Z486,Z4161,Z486,Z486⟩,Z1274,(R u43 Z2232 43),Z3321⟩,⟨Z650,(R Z1470 u61 61),Z2476,Z3633⟩,⟨Z821,(R u34 Z1811 34),Z2753,Z3830⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4030,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u82 Z1115 82),Z2056,(R u123 (R Z3068 u107 107) 123)⟩,⟨Z529,(R u82 Z1328 82),(R Z2273 u107 107),Z3460⟩,⟨Z701,Z1508,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3718⟩,⟨Z948,(R u45 Z1866 45),Z2794,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3903 u32 32) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u82 Z1007 82),(R u98 Z1943 98),Z2904⟩,⟨⟨(R u7 Z357 7),(R (R Z4067 u32 32) u96 96),(R u7 Z357 7),(R u7 Z357 7)⟩,Z1211,(R u34 Z2125 34),Z3194⟩,⟨Z590,(R u123 Z1382 123),Z2343,Z3525⟩,⟨(R (R Z771 u71 71) u95 95),(R Z1574 u32 32),Z2656,Z3765⟩⟩,⟨⟨⟨Z184,Z3937,Z184,Z184⟩,(R Z1048 u17 17),Z2013,(R u123 Z2953 123)⟩,⟨⟨(R u1 Z423 1),Z4136,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1245,(R (R (R u43 Z2191 43) u47 47) u59 59),(R Z3229 u128 128)⟩,⟨(R u45 Z625 45),Z1430,Z2446,Z3579⟩,⟨Z795,Z1778,Z2706,Z3805⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3964,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1081 18),Z2041,Z3010⟩,⟨⟨(R Z506 u66 66),Z4165,(R Z506 u66 66),(R Z506 u66 66)⟩,(R Z1286 u81 81),Z2240,Z3328⟩,⟨(R Z666 u109 109),Z1479,(R (R Z2484 u111 111) u128 128),Z3641⟩,⟨(R Z829 u96 96),(R u98 Z1828 98),Z2762,Z3837⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4038,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1126,Z2063,Z3087⟩,⟨Z539,Z1337,(R u45 Z2294 45),Z3465⟩,⟨Z718,Z1520,(R (R Z2615 u55 55) u59 59),Z3724⟩,⟨Z960,Z1881,(R Z2804 u114 114),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3913,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1011 82),Z1959,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z395,(R (R Z4075 u32 32) u96 96),Z395,Z395⟩,Z1218,(R u98 Z2145 98),(R Z3199 u61 61)⟩,⟨Z608,Z1394,Z2368,Z3539⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u98 Z1736 98),(R Z2673 u50 50),Z3784⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3943,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1057,Z2018,Z2968⟩,⟨⟨(R u65 Z437 65),Z4140,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1254,Z2223,(R u63 Z3266 63)⟩,⟨(R u45 Z633 45),(R Z1442 u96 96),Z2453,Z3591⟩,⟨Z805,(R (R Z1793 u97 97) u107 107),(R (R Z2724 u55 55) u61 61),Z3810⟩⟩,⟨⟨⟨(R Z244 u71 71),Z3972,(R Z244 u71 71),(R Z244 u71 71)⟩,(R u18 Z1089 18),Z2045,(R Z3016 u114 114)⟩,⟨(R u43 Z516 43),(R u18 Z1299 18),Z2261,Z3339⟩,⟨(R Z670 u109 109),(R (R Z1495 u95 95) u125 125),Z2488,Z3670⟩,⟨(R u82 Z910 82),(R u98 Z1838 98),(R Z2778 u50 50),Z3842⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4046,(R u7 Z309 7),(R u7 Z309 7)⟩,(R u7 Z1141 7),(R u45 Z2070 45),(R Z3094 u59 59)⟩,⟨Z546,Z1352,(R (R (R u45 Z2302 45) u47 47) u61 61),Z3471⟩,⟨Z722,Z1535,(R u123 Z2622 123),Z3737⟩,⟨(R Z966 u81 81),(R (R Z1904 u97 97) u109 109),Z2871,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z3919,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1027,(R (R Z1979 u47 47) u55 55),Z2921⟩,⟨⟨(R Z401 u71 71),Z4105,(R Z401 u71 71),(R Z401 u71 71)⟩,(R Z1230 u96 96),(R u98 Z2158 98),Z3221⟩,⟨Z614,Z1410,Z2374,Z3553⟩,⟨Z779,(R u43 Z1751 43),Z2690,Z3791⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3949,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1065,Z2025,Z2978⟩,⟨⟨(R u65 Z447 65),Z4156,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1264,(R u43 Z2228 43),(R u63 Z3272 63)⟩,⟨Z639,Z1453,(R Z2459 u47 47),Z3606⟩,⟨Z812,(R u34 Z1800 34),(R (R Z2747 u119 119) u125 125),Z3823⟩⟩,⟨⟨⟨Z281,Z3978,Z281,Z281⟩,(R u82 Z1107 82),Z2052,(R u127 (R u123 Z3051 123) 127)⟩,⟨(R u43 Z522 43),(R u82 Z1319 82),Z2267,Z3439⟩,⟨Z687,(R (R Z1499 u95 95) u125 125),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3686⟩,⟨Z934,Z1850,Z2783,Z3854⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4053,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1177 u95 95) u119 119),(R u43 Z2080 43),(R u123 Z3101 123)⟩,⟨(R Z562 u107 107),(R Z1364 u59 59),(R u45 Z2332 45),Z3491⟩,⟨(R u7 Z726 7),(R Z1547 u96 96),(R u123 Z2635 123),Z3746⟩,⟨(R u18 Z974 18),(R u34 Z1911 34),(R Z2880 u55 55),Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3900,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z998 82),(R u98 Z1936 98),Z2897⟩,⟨⟨(R u7 Z322 7),Z4062,(R u7 Z322 7),(R u7 Z322 7)⟩,Z1186,Z2117,Z3112⟩,⟨Z575,(R u123 Z1376 123),(R u45 Z2338 45),Z3517⟩,⟨(R u7 Z741 7),(R u63 Z1571 63),Z2652,Z3762⟩⟩,⟨⟨⟨Z172,Z3931,Z172,Z172⟩,Z1043,(R (R (R Z2009 u71 71) u111 111) u119 119),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u1 Z414 1),Z4112,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1236,(R u43 Z2174 43),(R (R Z3226 u125 125) u128 128)⟩,⟨Z621,Z1424,(R Z2379 u109 109),Z3575⟩,⟨Z788,Z1765,(R Z2697 u114 114),Z3800⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3958,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1075 u81 81),Z2032,Z2998⟩,⟨⟨Z491,Z4162,Z491,Z491⟩,Z1280,(R u43 Z2233 43),Z3323⟩,⟨Z652,(R Z1471 u61 61),Z2479,Z3635⟩,⟨(R Z824 u96 96),(R u34 Z1815 34),Z2755,Z3831⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4031,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1119 82),Z2057,Z3071⟩,⟨(R u43 Z530 43),(R u82 Z1329 82),(R u45 Z2281 45),Z3462⟩,⟨Z704,Z1509,Z2594,Z3719⟩,⟨Z949,(R u45 Z1867 45),Z2795,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3906,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u82 Z1008 82),(R u98 Z1948 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u7 Z361 7),(R (R Z4070 u32 32) u96 96),(R u7 Z361 7),(R u7 Z361 7)⟩,Z1212,(R u34 Z2128 34),Z3195⟩,⟨Z597,(R u123 Z1383 123),Z2345,Z3531⟩,⟨(R (R Z772 u71 71) u111 111),(R u34 Z1723 34),Z2664,Z3771⟩⟩,⟨⟨⟨Z185,Z3938,Z185,Z185⟩,Z1051,Z2014,(R Z2963 u125 125)⟩,⟨⟨(R u1 Z424 1),Z4137,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1247,(R (R (R u43 Z2193 43) u47 47) u59 59),(R u63 Z3236 63)⟩,⟨Z626,Z1436,Z2448,Z3582⟩,⟨(R Z798 u32 32),Z1779,Z2710,Z3806⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3965,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1082 18),Z2042,(R Z3012 u114 114)⟩,⟨⟨(R Z510 u66 66),Z4166,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1288,Z2242,Z3333⟩,⟨(R Z667 u109 109),Z1481,(R (R Z2485 u111 111) u128 128),Z3642⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1829 98),Z2767,Z3839⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4041,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1129,Z2064,Z3088⟩,⟨Z541,Z1341,(R (R (R u45 Z2297 45) u47 47) u61 61),Z3467⟩,⟨Z719,Z1532,(R (R Z2616 u55 55) u59 59),Z3725⟩,⟨Z961,Z1894,(R Z2805 u114 114),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3916,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1021,(R u7 Z1962 7),(R Z2911 u128 128)⟩,⟨⟨Z396,(R (R Z4076 u32 32) u96 96),Z396,Z396⟩,Z1224,(R u98 Z2151 98),(R Z3200 u61 61)⟩,⟨Z610,Z1398,Z2369,Z3540⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u98 Z1739 98),Z2678,Z3786⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3944,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1058,Z2019,Z2969⟩,⟨⟨(R u65 Z440 65),Z4153,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1256 u17 17),(R u43 Z2224 43),(R u63 Z3267 63)⟩,⟨(R u45 Z634 45),(R Z1446 u96 96),(R Z2456 u47 47),Z3593⟩,⟨Z807,(R (R Z1794 u97 97) u107 107),(R (R Z2726 u55 55) u61 61),Z3813⟩⟩,⟨⟨⟨Z262,Z3975,Z262,Z262⟩,(R u18 Z1094 18),Z2046,(R Z3017 u114 114)⟩,⟨Z517,(R u18 Z1302 18),Z2262,Z3341⟩,⟨Z671,(R (R Z1496 u95 95) u125 125),Z2499,Z3682⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1839 98),(R Z2779 u50 50),Z3847⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4048,(R u7 Z310 7),(R u7 Z310 7)⟩,(R u7 Z1146 7),Z2074,(R Z3096 u59 59)⟩,⟨Z550,Z1355,Z2329,Z3472⟩,⟨Z723,Z1536,(R u123 Z2628 123),Z3738⟩,⟨(R Z967 u81 81),Z1905,Z2872,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3923,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1032,(R (R Z2005 u111 111) u119 119),Z2922⟩,⟨⟨(R Z402 u71 71),Z4108,(R Z402 u71 71),(R Z402 u71 71)⟩,(R Z1232 u96 96),(R u98 Z2160 98),Z3222⟩,⟨Z615,Z1414,Z2375,Z3559⟩,⟨Z781,Z1752,Z2691,Z3792⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3952,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1069,Z2026,(R Z2990 u50 50)⟩,⟨⟨(R u65 Z449 65),Z4157,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1267,(R u43 Z2229 43),Z3317⟩,⟨Z645,Z1455,(R Z2460 u47 47),Z3613⟩,⟨Z814,(R u34 Z1801 34),(R (R Z2748 u119 119) u125 125),Z3826⟩⟩,⟨⟨⟨Z287,Z3979,Z287,Z287⟩,(R u82 Z1109 82),Z2053,(R u127 (R u123 Z3055 123) 127)⟩,⟨Z524,(R u82 Z1322 82),Z2268,Z3445⟩,⟨Z693,Z1500,Z2525,Z3690⟩,⟨Z935,Z1852,Z2787,Z3858⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4056,(R u7 Z317 7),(R u7 Z317 7)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),(R u45 Z2083 45),(R u123 Z3105 123)⟩,⟨(R Z564 u107 107),(R Z1366 u59 59),(R u45 Z2333 45),Z3493⟩,⟨(R u7 Z729 7),(R Z1552 u96 96),Z2636,Z3756⟩,⟨(R u18 Z981 18),(R u34 Z1916 34),(R Z2881 u55 55),Z3886⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

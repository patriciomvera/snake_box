import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2574520 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 138548666662936) (lf 141838208024582) (lf 141838208024582)) (lf 129204361715851) (lf 132505178595533) (lf 132506789224625)) (node (node (lf 43431850270727) (lf 138553498501216) (lf 43431850270727) (lf 43431850270727)) (lf 8855301943827497287824) (lf 8191327264458147414166) (lf 1121531562716496056)) (node (lf 954862087519248530) (lf 68723570860077) (lf 139103322218653) (lf 3162407)) (node (lf 14966513807) (lf 14027399305) (lf 66528037642313) (lf 3391851))) (node (node (node (lf 11208417415) (lf 131953073193006) (lf 11208417415) (lf 11208417415)) (lf 15906250925) (lf 8855378520966094717072) (lf 1108019665061036242)) (node (lf 11745222791) (lf 7852204085) (lf 53332287234073) (lf 778303)) (node (lf 31337759301641) (lf 96718788228421268288241712) (lf 15101321423) (lf 3473729)) (node (lf 53330676293649) (lf 128656686538890) (lf 1117020816129196200) (lf 3309941))) (node (node (node (lf 900812294652502150) (lf 128655343566906) (lf 900812294652502150) (lf 900812294652502150)) (lf 96768768688270) (lf 133055269986450) (lf 136905641320629)) (node (lf 7674638247921714299016) (lf 106115288703129) (lf 123709622395033) (lf 3227907)) (node (lf 972878684850651272) (lf 56630151028807) (lf 1013431976714764496) (lf 3457359)) (node (lf 126455515512999) (lf 14832738445) (lf 1941613) (lf 3383707))) (node (node (node (lf 13624500363) (lf 126457662455886) (lf 13624500363) (lf 13624500363)) (lf 106114751783081) (lf 48934106587207) (lf 1117028513516142806)) (node (lf 12013723795) (lf 11584834534455804051498) (lf 6510321741) (lf 3293461)) (node (lf 51129505521691) (lf 963883583378350214) (lf 1612345848116068390) (lf 3408225)) (node (lf 15637881001) (lf 999912930287337614) (lf 139104396091565) (lf 128652524994576)))) (node (node (node (node (lf 9799024774) (lf 113260167282716) (lf 9799024774) (lf 9799024774)) (lf 1053944578930204810) (lf 132506252353743) (lf 132506722107568)) (node (node (lf 9961593089371192508422) (lf 136354877866086) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 63225878437907) (lf 9076798001593970114710) (lf 14020102025498824900700)) (node (lf 1252013892092182534) (lf 35738221912093) (lf 1008927826794610844) (lf 3457327)) (node (lf 14899429518) (lf 1663051) (lf 13282196226605859799080) (lf 3309933))) (node (node (node (lf 1122313) (lf 1753174) (lf 1122313) (lf 1122313)) (lf 34637770711055) (lf 1728595) (lf 1108019114164240562)) (node (lf 7600842263877932630150) (lf 16443154611) (lf 136903762043093) (lf 8658067577)) (node (lf 84122774184073) (lf 96718788228420168508112928) (lf 1827023) (lf 3178821)) (node (lf 1482921) (lf 6241787981) (lf 1630362445917470794) (lf 3408249))) (node (node (node (lf 5033287691) (lf 138550948364346) (lf 5033287691) (lf 5033287691)) (lf 35737416622125) (lf 7852499029) (lf 139104933028021)) (node (lf 1204243) (lf 136902151184553) (lf 8265118743802991411352) (lf 3326211)) (node (lf 3959644171) (lf 56630151012359) (lf 123709823844560) (lf 3408215)) (node (lf 7046766631) (lf 44535523139655) (lf 68727060930637) (lf 3506559))) (node (node (node (lf 86321394720907) (lf 138552290541646) (lf 86321394720907) (lf 86321394720907)) (lf 132504104607919) (lf 12617996333166656798742) (lf 13872528070710125199448)) (node (lf 14161436819) (lf 102816351084699) (lf 6241820701) (lf 3375385)) (node (lf 85837127663781805736280076) (lf 5436416071) (lf 135805190037671) (lf 3514795)) (node (lf 58827026571307) (lf 53331750412361) (lf 1135037413930401964) (lf 138548129792016)))) (node (node (node (node (lf 2617434119) (lf 128653330300956) (lf 2617434119) (lf 2617434119)) (lf 7315234859) (lf 123709085556881) (lf 64329148424243)) (node (node (lf 9731956871) (lf 136355146301546) (lf 9731956871) (lf 9731956871)) (lf 133603213598867) (lf 53332287348809) (lf 139104664527069)) (node (lf 14429659287) (lf 4362592315) (lf 1826911) (lf 3359035)) (node (lf 35736342732825) (lf 7181262859) (lf 136904835915977) (lf 3408241))) (node (node (node (lf 9740205152083657170950) (lf 1966192) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 11142112670088899641358) (lf 5839151123) (lf 66528306159669)) (node (lf 82209907429036952849072136) (lf 1515577) (lf 123709622509721) (lf 8658034801)) (node (lf 119307280507017) (lf 12953518256) (lf 106390194929471084095537232) (lf 3342661)) (node (lf 56628003282983) (lf 14027432139) (lf 130307900334283) (lf 3187075))) (node (node (node (lf 10403029131) (lf 126456722931776) (lf 10403029131) (lf 10403029131)) (lf 62125695688721) (lf 14832836821) (lf 1135041812513849524)) (node (lf 3422773267) (lf 1116998273120764072) (lf 5570650139) (lf 3547567)) (node (lf 12550643867) (lf 113812943986823) (lf 194621209395299) (lf 3359067)) (node (lf 11879653543) (lf 12322848423588720623630) (lf 13429788193594314162220) (lf 95667175669776))) (node (node (node (lf 95118293082253) (lf 131955757547606) (lf 95118293082253) (lf 95118293082253)) (lf 132503030833297) (lf 119311441748119) (lf 136905775554793)) (node (lf 86321931657363) (lf 12550750362) (lf 68725987057749) (lf 3522845)) (node (lf 86321998758028) (lf 5973286921) (lf 1044962122311188646) (lf 3342691)) (node (lf 58827026554891) (lf 53331750412305) (lf 62129454063665) (lf 105563317338136)))) (node (node (node (node (lf 13355786375) (lf 138548935098396) (lf 13355786375) (lf 13355786375)) (lf 11879686315) (lf 132505178546321) (lf 1666395090623021106)) (node (node (lf 13892722831) (lf 138554572243056) (lf 13892722831) (lf 13892722831)) (lf 4094074931) (lf 66526426882073) (lf 16980476124)) (node (lf 963853893275631750) (lf 35738222010417) (lf 778327) (lf 3350935)) (node (lf 53330676293661) (lf 129206509461643) (lf 132506789159081) (lf 3506545))) (node (node (node (lf 92919001391241) (lf 105565599039546) (lf 92919001391241) (lf 92919001391241)) (lf 96218744414351) (lf 133605092909203) (lf 13724936101522781667380)) (node (lf 114910844559501) (lf 35737953443865) (lf 136904298930389) (lf 8657969217)) (node (lf 828746454143238280) (lf 1745101) (lf 123710025212121) (lf 3162443)) (node (lf 96218610196615) (lf 14832771277) (lf 129758144512202) (lf 3416479))) (node (node (node (lf 11476787339) (lf 136352327729216) (lf 11476787339) (lf 11476787339)) (lf 62126769446929) (lf 14832803989) (lf 16712130775)) (node (lf 10403094675) (lf 1531963) (lf 1558297154291318810) (lf 3375377)) (node (lf 12550627467) (lf 118211393151111) (lf 16242262243) (lf 3490139)) (node (lf 12416589993) (lf 113813078204559) (lf 139104127639757) (lf 113259361976336))) (node (node (node (lf 1171471) (lf 128657893703776) (lf 1171471) (lf 1171471)) (lf 132504104607889) (lf 118211661586583) (lf 136905641107641)) (node (lf 117108525703317) (lf 35738222026781) (lf 139103322218709) (lf 3227941)) (node (lf 120956816359564) (lf 15638012103) (lf 66528037642343) (lf 3178857)) (node (lf 102815948431499) (lf 62128917192777) (lf 13577380161131920359472) (lf 126454038577176))))) (node (node (node (node (node (lf 1138823) (lf 1277980) (lf 1138823) (lf 1138823)) (lf 129205167022219) (lf 123709085573321) (lf 132506990739664)) (node (node (lf 43433863553039) (lf 128658296356966) (lf 43433863553039) (lf 43433863553039)) (lf 8855301943827363070096) (lf 9076798002144061571222) (lf 1121530463204868280)) (node (lf 1237015) (lf 68723570860061) (lf 139103053717661) (lf 3326247)) (node (lf 10335993998) (lf 15638143177) (lf 66528037642281) (lf 3457387))) (node (node (node (lf 13355901063) (lf 1523770) (lf 13355901063) (lf 13355901063)) (lf 15906218125) (lf 8855446076609906966672) (lf 1108019665061036210)) (node (lf 13892706439) (lf 7852236853) (lf 66526963769369) (lf 210015311609918)) (node (lf 48932092846101) (lf 96718788228421268288241696) (lf 1843423) (lf 3506497)) (node (lf 10625756967207516209168) (lf 1679437) (lf 1117024664621220008) (lf 3342709))) (node (node (node (lf 900812294652559497) (lf 131953878499386) (lf 900812294652559497) (lf 900812294652559497)) (lf 96768768655502) (lf 1744981) (lf 139104664576213)) (node (lf 936845489248256140) (lf 136902151184565) (lf 136904298930329) (lf 3260675)) (node (lf 1269787) (lf 56630687899719) (lf 123709958095064) (lf 3490127)) (node (lf 126455112851590) (lf 15906480269) (lf 68727060930667) (lf 3408255))) (node (node (node (lf 7453250302387237781643) (lf 128656685744206) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 97318524493969) (lf 48934106587159) (lf 2039929)) (node (lf 14161207443) (lf 11584834534455804051482) (lf 8389402717) (lf 3162391)) (node (lf 51131384602653) (lf 1035941177416278150) (lf 1612345298024710182) (lf 3440993)) (node (lf 15637749897) (lf 1712209) (lf 132507057627309) (lf 131951059927056)))) (node (node (node (node (lf 1105927) (lf 117658213859356) (lf 1105927) (lf 1105927)) (lf 3288703019) (lf 123709085573265) (lf 1085497268139327664)) (node (node (lf 9731956875) (lf 138553901154406) (lf 9731956875) (lf 9731956875)) (lf 1378164161628233746) (lf 1777753) (lf 14020102025498824900668)) (node (lf 10268893331) (lf 68723839311917) (lf 1135030266232471708) (lf 3506479)) (node (lf 14899396750) (lf 5302231115) (lf 136905372803303) (lf 3342701))) (node (node (node (lf 13745036271623) (lf 1835104) (lf 13745036271623) (lf 13745036271623)) (lf 11142112670088899674150) (lf 5839167571) (lf 2007157)) (node (lf 1187857) (lf 12416622741) (lf 119311441764505) (lf 8658067569)) (node (lf 101715094462613) (lf 12953518256) (lf 1843297) (lf 3195205)) (node (lf 1482925) (lf 7315529805) (lf 1630362445917470762) (lf 3424633))) (node (node (node (lf 5033385995) (lf 113262583201856) (lf 5033385995) (lf 5033385995)) (lf 35737416622121) (lf 14564368595) (lf 136905641074869)) (node (lf 5570207763) (lf 136902151184537) (lf 9150562459341049888920) (lf 3350935)) (node (lf 10404224881745549475850) (lf 12027736546106405347334) (lf 1859683) (lf 3424599)) (node (lf 3825606697) (lf 44535523139599) (lf 68727060930605) (lf 3539327))) (node (node (node (lf 95117487743115) (lf 123159664394326) (lf 95117487743115) (lf 95117487743115)) (lf 132503030849681) (lf 12617996332616565440534) (lf 13872528070710125199416)) (node (lf 7748434236364146507923) (lf 102816283967642) (lf 8389369933) (lf 3244315)) (node (lf 86322065875085) (lf 5973352521) (lf 135805189808295) (lf 3539297)) (node (lf 58827831877675) (lf 62127843434569) (lf 1135039063399170220) (lf 85772107743256)))) (node (node (node (node (lf 4764917767) (lf 131951865233436) (lf 4764917767) (lf 4764917767)) (lf 3288702989) (lf 132505178579089) (lf 1666395641519816786)) (node (node (lf 96216999387271) (lf 138554169589866) (lf 96216999387271) (lf 96216999387271)) (lf 102266662445202) (lf 66526963769431) (lf 139104597410012)) (node (lf 118207768879239) (lf 4362592303) (lf 794719) (lf 3391803)) (node (lf 53328528777241) (lf 12175328513094859710474) (lf 136904835915945) (lf 3441009))) (node (node (node (lf 84122371432583) (lf 1982578) (lf 84122371432583) (lf 84122371432583)) (lf 97318524510375) (lf 7718199315) (lf 68727329415253)) (node (lf 114908697059469) (lf 35737953542169) (lf 136903762043081) (lf 8658034785)) (node (lf 119309428007063) (lf 178126521466952) (lf 106390194929471084095537184) (lf 3162439)) (node (lf 56628003266567) (lf 14832738507) (lf 130307900334251) (lf 3219847))) (node (node (node (lf 11476770955) (lf 128655746220096) (lf 11476770955) (lf 11476770955)) (lf 62126769446957) (lf 16443449557) (lf 1135043461982617780)) (node (lf 5570256915) (lf 1116998273120764056) (lf 1558297154291384394) (lf 3383707)) (node (lf 102814874558611) (lf 127008023060679) (lf 133606435250403) (lf 3391835)) (node (lf 12416524455) (lf 12322848423588720590862) (lf 139104396091627) (lf 1179664))) (node (node (node (lf 112710479126669) (lf 136353804124246) (lf 112710479126669) (lf 112710479126669)) (lf 106114751733905) (lf 135804250415303) (lf 136905775554745)) (node (lf 99516071190675) (lf 102816283967642) (lf 68725987057741) (lf 3178785)) (node (lf 990878240020267148) (lf 99135754527527676485877768) (lf 1108013067185733798) (lf 3359079)) (node (lf 102816082665643) (lf 62127843434513) (lf 13577380161132188991568) (lf 113259898847256)))) (node (node (node (node (lf 10134610055) (lf 1425454) (lf 10134610055) (lf 10134610055)) (lf 11611234445) (lf 132506252353681) (lf 135806129692899)) (node (node (lf 113811198713999) (lf 138554706460786) (lf 113811198713999) (lf 113811198713999)) (lf 7852171315) (lf 66526963769429) (lf 139104597410012)) (node (lf 1253401) (lf 35738222010401) (lf 778319) (lf 3375425)) (node (lf 35736342700049) (lf 128656686547147) (lf 136904835670185) (lf 3539313))) (node (node (node (lf 110511187435657) (lf 113262180548666) (lf 110511187435657) (lf 110511187435657)) (lf 792729753094504590) (lf 133055269994707) (lf 13724936103172250435636)) (node (lf 114910844559497) (lf 66524816023593) (lf 123709622493337) (lf 8657838145)) (node (lf 972861642219094152) (lf 14228750536) (lf 123710025212113) (lf 3359055)) (node (lf 127005338443943) (lf 15906513101) (lf 129758144512170) (lf 3473789))) (node (node (node (lf 13624270987) (lf 138551351017536) (lf 13624270987) (lf 13624270987)) (lf 106114751783085) (lf 16443416725) (lf 16577880295)) (node (lf 12013707411) (lf 33539064487979) (lf 1558297153620230170) (lf 3522833)) (node (lf 837755303000948874) (lf 127007486173319) (lf 1892455) (lf 3539291)) (node (lf 11879653513) (lf 999913480378728646) (lf 139104127639725) (lf 117657408552976))) (node (node (node (lf 25839664226315) (lf 131956428636256) (lf 25839664226315) (lf 25839664226315)) (lf 7084346957107568115856) (lf 135804116164759) (lf 1121531563521933528)) (node (lf 117110136316053) (lf 68723839311931) (lf 123709890928797) (lf 3260709)) (node (lf 10403111055) (lf 13490512009) (lf 62129454243881) (lf 3309929)) (node (lf 129205167038635) (lf 53331750363153) (lf 132507057856721) (lf 128653061865496))))) (node (node (node (node (node (lf 1204359) (lf 102265050841116) (lf 1204359) (lf 1204359)) (lf 837765199746654346) (lf 132505178595529) (lf 132506990739632)) (node (node (lf 43433863536651) (lf 131956831289446) (lf 43433863536651) (lf 43433863536651)) (lf 1466419) (lf 9076770979996205891734) (lf 2072701)) (node (lf 47830433718291) (lf 35738221977629) (lf 139103053652125) (lf 3359023)) (node (lf 122056126677134) (lf 14564270217) (lf 13282160193960348811304) (lf 3506539))) (node (node (node (lf 13356032135) (lf 1572928) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 8855446076609906933904) (lf 1108019665060905138)) (node (lf 113811198697607) (lf 12416622771) (lf 66526426767385) (lf 2023647)) (node (lf 84628054252200188107210772) (lf 96718788228421268288176160) (lf 14967038159) (lf 3522881)) (node (lf 160532187676712) (lf 5436448843) (lf 1925227) (lf 3252619))) (node (node (node (lf 1138699) (lf 133053390143546) (lf 1138699) (lf 1138699)) (lf 96218677297294) (lf 7852433491) (lf 139104664576181)) (node (lf 936845489248256136) (lf 136901614280857) (lf 136903761928345) (lf 3285391)) (node (lf 3959660571) (lf 56630687948871) (lf 123709958095056) (lf 3539279)) (node (lf 1384489) (lf 8707854109071898132620) (lf 62129722712141) (lf 3441023))) (node (node (node (lf 15944059559947) (lf 131955220676686) (lf 15944059559947) (lf 15944059559947)) (lf 132503030849705) (lf 12617996333166656897094) (lf 66528306077753)) (node (lf 12013756563) (lf 11584834534455803985946) (lf 6510321693) (lf 3277079)) (node (lf 85835946946058649289785356) (lf 1035945575462789254) (lf 135805324288227) (lf 3473761)) (node (lf 1400875) (lf 53331750412365) (lf 139104127393965) (lf 133050571571216)))) (node (node (node (node (lf 2617319431) (lf 123155772080156) (lf 2617319431) (lf 2617319431)) (lf 4094009387) (lf 132505178595473) (lf 1990771)) (node (node (lf 96216999387275) (lf 131957099724906) (lf 96216999387275) (lf 96216999387275)) (lf 102816485367955) (lf 53332287348821) (lf 14020102025498824769596)) (node (lf 118207768879251) (lf 68723839311901) (lf 1135030266232406172) (lf 3522863)) (node (lf 122056126677134) (lf 7181295691) (lf 132506789404873) (lf 3285391))) (node (node (node (lf 22541666230281) (lf 1884262) (lf 22541666230281) (lf 22541666230281)) (lf 11142049619144025096206) (lf 7718215763) (lf 68727597867123)) (node (lf 82208726765350394861289480) (lf 16443187381) (lf 123709622509769) (lf 8658067553)) (node (lf 119307280507029) (lf 1581240) (lf 53332555800657) (lf 3260741)) (node (lf 12081004712) (lf 5436448781) (lf 1630362445917274154) (lf 3449251))) (node (node (node (lf 5033517067) (lf 117660629778496) (lf 5033517067) (lf 5033517067)) (lf 35737416622097) (lf 14832804051) (lf 1135043461982863540)) (node (lf 1812127763) (lf 136901614182553) (lf 9150593986187708924056) (lf 3482023)) (node (lf 10537361555) (lf 118211393167559) (lf 63229100089443) (lf 3473751)) (node (lf 7046832169) (lf 44535523106831) (lf 13429734148749316948012) (lf 83572547584016))) (node (node (node (lf 112709673787531) (lf 126458199326806) (lf 112709673787531) (lf 112709673787531)) (lf 106114751766673) (lf 122610110882003) (lf 13872528070710125068344)) (node (lf 10182981059645284720658) (lf 12550815914) (lf 6241755165) (lf 3375389)) (node (lf 121506572230805) (lf 7047094345) (lf 1108013067185963206) (lf 3162467)) (node (lf 32438747488267) (lf 44535523123217) (lf 1974385) (lf 1245208)))) (node (node (node (node (lf 9597689991) (lf 133051376877596) (lf 9597689991) (lf 9597689991)) (lf 7315267629) (lf 132506252353737) (lf 1666395641519816754)) (node (node (lf 113809185431687) (lf 133057014022256) (lf 113809185431687) (lf 113809185431687)) (lf 133052988022930) (lf 53332287348761) (lf 16980541676)) (node (lf 14429642899) (lf 4228341807) (lf 6510338135) (lf 3522875)) (node (lf 35736342732817) (lf 129206509478091) (lf 136905372803273) (lf 3457393))) (node (node (node (lf 92919001325703) (lf 2031736) (lf 92919001325703) (lf 92919001325703)) (lf 97318524510351) (lf 133605092925651) (lf 68727597867093)) (node (lf 114908697059465) (lf 66524816023605) (lf 119311441666201) (lf 8658034753)) (node (lf 119309428007061) (lf 1679561) (lf 106390194929471084095471648) (lf 3211591)) (node (lf 1324083581899038726) (lf 15906480331) (lf 130307900137643) (lf 3375485))) (node (node (node (lf 13624254603) (lf 131954281152576) (lf 13624254603) (lf 13624254603)) (lf 35737416572945) (lf 14564368533) (lf 16712130803)) (node (lf 5570453523) (lf 1116994424494424216) (lf 12765570287955020955674) (lf 3293449)) (node (lf 102814874558603) (lf 118210990497927) (lf 15705358563) (lf 3440987)) (node (lf 11342766217) (lf 12322848423038629232654) (lf 132507057873101) (lf 102264245534736))) (node (node (node (lf 918828891648401546) (lf 138552827412566) (lf 918828891648401546) (lf 918828891648401546)) (lf 132504104607913) (lf 119311441649815) (lf 136905641238745)) (node (lf 99516339626131) (lf 35738222026805) (lf 68725987057693) (lf 3244321)) (node (lf 120956816408724) (lf 14027399367) (lf 1108012517094375590) (lf 3424615)) (node (lf 96218878664843) (lf 62128917192781) (lf 13577380161132188991536) (lf 117657945423896)))) (node (node (node (node (lf 11208351879) (lf 105564793733166) (lf 11208351879) (lf 11208351879)) (lf 15906218155) (lf 8855446076609906966728) (lf 134706483716275)) (node (node (lf 11745222795) (lf 138555109113976) (lf 11745222795) (lf 11745222795)) (lf 4094107701) (lf 53332287332377) (lf 1056863)) (node (lf 31337759301653) (lf 35738221944865) (lf 6376054863) (lf 3408193)) (node (lf 53328528744465) (lf 113263389532298) (lf 1117024664621465768) (lf 3391859))) (node (node (node (lf 110512261177481) (lf 117660227125306) (lf 110512261177481) (lf 110512261177481)) (lf 96768768688294) (lf 117661972979858) (lf 139104933028083)) (node (lf 792713258540826760) (lf 66524816023577) (lf 136903762026649) (lf 3162371)) (node (lf 972878684850667668) (lf 1630279) (lf 123710025179345) (lf 3408207)) (node (lf 127005338427527) (lf 14027432077) (lf 129758144315562) (lf 3539325))) (node (node (node (lf 11476885643) (lf 117661569302606) (lf 11476885643) (lf 11476885643)) (lf 97318524526737) (lf 9003002018649834406036) (lf 16577880279)) (node (lf 14161191059) (lf 33539064487963) (lf 1810525) (lf 3178773)) (node (lf 1286173) (lf 127008023044231) (lf 57731273482279) (lf 3318163)) (node (lf 15637815465) (lf 999913480378728590) (lf 130307900154029) (lf 123154966773776))) (node (node (node (lf 43431850270731) (lf 133055940280416) (lf 43431850270731) (lf 43431850270731)) (lf 8855234388183685070992) (lf 135804116066455) (lf 1121531563521933496)) (node (lf 117110136348821) (lf 33539064504349) (lf 139103322218701) (lf 3309861)) (node (lf 14966546583) (lf 14564335817) (lf 66527500755017) (lf 3342697)) (node (lf 102816082649227) (lf 62128917192721) (lf 132507057856689) (lf 131951596797976))))) (node (node (node (node (node (lf 1204363) (lf 105563585773596) (lf 1204363) (lf 1204363)) (lf 1053937981860438154) (lf 114912858284177) (lf 132506990543024)) (node (node (lf 43433863536647) (lf 133056342933606) (lf 43433863536647) (lf 43433863536647)) (lf 63225878454323) (lf 9076798002144061472918) (lf 68727329235005)) (node (lf 47830433718279) (lf 68723839311925) (lf 1135030266232471756) (lf 3408175)) (node (lf 14899429526) (lf 15638012041) (lf 13282196222757367775272) (lf 3244397))) (node (node (node (lf 7305658333200028598407) (lf 1687630) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 26941189316623) (lf 8855446076609772716176) (lf 1099011914909499570)) (node (lf 13892968591) (lf 12148170901) (lf 123709622509781) (lf 2015454)) (node (lf 84628054252200188107210760) (lf 96718788228421268019740704) (lf 1827031) (lf 3547567)) (node (lf 1417385) (lf 7315497035) (lf 59930564976683) (lf 3375481))) (node (node (node (lf 1812062219) (lf 136351925076026) (lf 1812062219) (lf 1812062219)) (lf 1450033) (lf 5973385237) (lf 139104933028053)) (node (lf 936845489248239752) (lf 106115288604825) (lf 9150593986187843240136) (lf 3293443)) (node (lf 3959644179) (lf 47834057990151) (lf 123709958062288) (lf 3359063)) (node (lf 3825541159) (lf 1695823) (lf 62129722712109) (lf 3473791))) (node (node (node (lf 24740957921293) (lf 136353267253326) (lf 24740957921293) (lf 24740957921293)) (lf 106114751783057) (lf 12617996333166656897046) (lf 66527500640313)) (node (lf 14161240211) (lf 11584834533905444192282) (lf 8389369941) (lf 3326231)) (node (lf 85837127663781805736280084) (lf 1646665) (lf 128108608643239) (lf 3490145)) (node (lf 32438747504683) (lf 62127843434573) (lf 1080994218401956012) (lf 136349106503696)))) (node (node (node (node (lf 2617368583) (lf 126454307012636) (lf 2617368583) (lf 2617368583)) (lf 3020251149) (lf 132506252353741) (lf 64329148555347)) (node (node (lf 113809185431691) (lf 133056611369066) (lf 113809185431691) (lf 113809185431691)) (lf 133603213615283) (lf 66526426882133) (lf 14020102025498287898684)) (node (lf 10268893319) (lf 95509714816837451367415836) (lf 1135028616360984732) (lf 3162419)) (node (lf 18143888220177) (lf 5302214667) (lf 132506789404841) (lf 3375473))) (node (node (node (lf 40133852274697) (lf 1917034) (lf 40133852274697) (lf 40133852274697)) (lf 11142112670088899674126) (lf 7718232147) (lf 66528306159701)) (node (lf 82209907429036952849072140) (lf 16443154581) (lf 136904298930391) (lf 8658067521)) (node (lf 101715094462601) (lf 1581232) (lf 53332555800609) (lf 3293509)) (node (lf 1368103) (lf 7315628109) (lf 1630361895557480490) (lf 3506553))) (node (node (node (lf 9597722763) (lf 123158187999296) (lf 9597722763) (lf 9597722763)) (lf 62126769446959) (lf 16443416787) (lf 1117027414004367540)) (node (lf 3422740499) (lf 864792845361676440) (lf 6241804363) (lf 3514795)) (node (lf 10537361547) (lf 127007486189767) (lf 194620672491619) (lf 3490135)) (node (lf 7046897705) (lf 12322848423588720623686) (lf 13429788191944845393964) (lf 85771570872336))) (node (node (node (lf 95118293049483) (lf 128657222615126) (lf 95118293049483) (lf 95118293049483)) (lf 132504104607917) (lf 135804250415315) (lf 13872528070709319761976)) (node (lf 10182981059645553156114) (lf 12550815898) (lf 8389369885) (lf 3490077)) (node (lf 121506572230797) (lf 7047159881) (lf 1108013067185963174) (lf 3309923)) (node (lf 58827831894059) (lf 62128917192783) (lf 62129722499121) (lf 102264782405656)))) (node (node (node (node (lf 11208302727) (lf 136349911810076) (lf 11208302727) (lf 11208302727)) (lf 7315365933) (lf 123709085524113) (lf 1666395641519685682)) (node (node (lf 11745239183) (lf 136355548954736) (lf 11745239183) (lf 11745239183)) (lf 1482805) (lf 66526426882121) (lf 16980541660)) (node (lf 14429642887) (lf 1581121) (lf 6510338127) (lf 3277117)) (node (lf 53328528777233) (lf 113813212455051) (lf 136905372803241) (lf 3482023))) (node (node (node (lf 110511187370119) (lf 2064508) (lf 110511187370119) (lf 110511187370119)) (lf 97318524477583) (lf 118211795902611) (lf 68727597867061)) (node (lf 97316510998665) (lf 66524279119897) (lf 136903762043033) (lf 8657969249)) (node (lf 119309428007049) (lf 1745097) (lf 106390194929471083827036192) (lf 3375433)) (node (lf 1324114368224616454) (lf 13758980237) (lf 129207851638955) (lf 3391869))) (node (node (node (lf 10403045515) (lf 133053792796736) (lf 10403045515) (lf 10403045515)) (lf 62126769446953) (lf 16443482325) (lf 16712130791)) (node (lf 10134659219) (lf 1116998273120665752) (lf 1558297154291384346) (lf 3293455)) (node (lf 12550627475) (lf 127008023109831) (lf 16242229475) (lf 3473755)) (node (lf 15637749927) (lf 114912858300559) (lf 132507057873069) (lf 105562780467216))) (node (node (node (lf 918828892453707914) (lf 126458870415456) (lf 918828892453707914) (lf 918828892453707914)) (lf 132503030800529) (lf 135804250415255) (lf 136905641238713)) (node (lf 99516339658901) (lf 35738222026797) (lf 68725718556701) (lf 3178789)) (node (lf 120956816408716) (lf 14564270279) (lf 1908841) (lf 3457383)) (node (lf 129204361732267) (lf 53331750395921) (lf 13577380161132188794928) (lf 123155503644696)))) (node (node (node (node (lf 13355835527) (lf 113261375242286) (lf 13355835527) (lf 13355835527)) (lf 11879686285) (lf 8265082710607389065360) (lf 135805995344051)) (node (lf 13892706443) (lf 3825639445) (lf 66526963769417) (lf 1056831)) (node (lf 31338296188951) (lf 35737953509409) (lf 15101321431) (lf 3440961)) (node (lf 53330676293657) (lf 128656552321162) (lf 1080992019110232232) (lf 3424627))) (node (node (node (lf 900812294115631238) (lf 123157785346106) (lf 900812294115631238) (lf 900812294115631238)) (lf 792729753094504590) (lf 133055135768722) (lf 136905641320661)) (node (lf 936828446616682632) (lf 66524279021593) (lf 136904298930377) (lf 3187075)) (node (lf 972878684850667656) (lf 47834058006599) (lf 123709890961617) (lf 3440975)) (node (lf 95668787273862) (lf 15906611405) (lf 129207784521898) (lf 3359103))) (node (node (node (lf 13624369291) (lf 123159127523406) (lf 13624369291) (lf 13624369291)) (lf 132503030849709) (lf 1761367) (lf 16577781975)) (node (lf 10403111059) (lf 33539064422427) (lf 6510321749) (lf 3277077)) (node (lf 33537319477275) (lf 1035945575865450695) (lf 1612345848116297798) (lf 3375457)) (node (lf 12416524425) (lf 999913480378695822) (lf 139104396091597) (lf 126453501706256))) (node (node (node (lf 25839664226311) (lf 136354475212896) (lf 25839664226311) (lf 25839664226311)) (lf 8855301943827497320592) (lf 9076798002144061571270) (lf 1121531563521802424)) (node (lf 954862087250813074) (lf 68723570860085) (lf 123709890863261) (lf 3326245)) (node (lf 14966546575) (lf 15638077641) (lf 66527500754985) (lf 3359083)) (node (lf 129205167055019) (lf 123709085573325) (lf 132507057660081) (lf 136349643374616))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x207612882591039 0x20743e8824f0fad 0xfbc28b83ce8fa3 0x227e1be833a903b) (w 0x1c6a3b9c7c10ee5 0x1b4439248a18f82 0x228e3d687aa8e4b 0x1eb43c9471f8e3e)) (q (w 0x96419347938f56 0x229e2a9856c914b 0x1c12454c4b50675 0xc4c40d47058f82) (w 0x1eac3d687629157 0x19a2456c5370f57 0x6c00448af8af2 0x1a8a459c0e11163))) (q (q (w 0x1d7a369c6d30f7e 0x1f043df48b58f82 0x22e6351875f116f 0x1f0438848bb8a6e) (w 0x22141fe87de8e23 0x1dde3668776917b 0x1a8c45bc8b70f4d 0x16445848bf915e)) (q (w 0x230e0eb85a29183 0xf7c462c3b1113d 0x23263e0878e918f 0x1b3c3d748cb8f7e) (w 0x1be43d287868f5f 0x9122e7c1a50b9e 0x1c143c7478783fe 0x233612783268e0b)))) (q (q (q (w 0x1a8a467c4e51025 0xbe440948d18f92 0xff40ce853691a7 0x44e089848691ab) (w 0xf8246bc3111045 0x7bc11748c7918e 0x199e33385f891b3 0x1d7c3c783270a6e)) (q (w 0xa4400448db8e36 0x1c3e3d8870e91bb 0x237e0d2828b0dee 0x194a470c2fb0641) (w 0x5c02048e3855a 0x19bc3c985f491cb 0x239e35485c30af2 0x175c120805b0b79))) (q (q (w 0xa4a474c1f704be 0x87434a48eb854a 0x23be388871a91db 0x692478c5230315) (w 0x1b7c37dc6c50df6 0x23ce2e986028dbf 0xcca47ac5d30b71 0x6b2362c6c50e5a)) (q (w 0xb1c12d872d8582 0x23e6261814091ef 0x2247dc4c10a8d 0x1ee43b048fd83fa) (w 0x10242a348ff8f6e 0x240e32f86a69203 0x20a2482c1110315 0x24260c389078222))))) (q (q (q (q (w 0x22485c0a70311 0x44409d490d813a 0x29c413490f8962 0x243440d49119036) (w 0x244e16381ac921b 0x245608884b50275 0x1d9a48bc3110649 0x246e39189198ed2)) (q (w 0x1e5c3a0491d8a6a 0x247e20a85468e83 0x1c723a1c7690e85 0x1d42490c7b70f72) (w 0x248e3af87518f82 0x1c4a492c50102f1 0x1d443da49278f72 0x24ae48e83249253))) (q (q (w 0x534496c14f0011 0x3b636f80ec925f 0x1bfc19986cb0e61 0x13e4201833a8dbf) (w 0x24c62a1854709fa 0x1a8a499c35707b5 0xffc2a247c58f8a 0x130425d833b09fa)) (q (w 0xcea49ac5211262 0xcba49bc4fd09f2 0x1cb249cc6990442 0x12ac454472d858e) (w 0x1c2636687088957 0x20a2454c3ff0675 0x12ec454493b8a32 0x24f62a185450982)))) (q (q (q (w 0x20aa3d7c7af0cd9 0x1eb43a5493f8a26 0x1d1e3e087468e97 0x1b4438649418f4e) (w 0x1ebe3d7874e8e1b 0xcba4a1c74b0e7d 0x124c41a494584b6 0x252641589479052)) (q (w 0x1eda4a5c7470ebd 0x75c0d6494d8f72 0x1b3c3b38534929f 0x254613081ac8d9f) (w 0x5644a9c09f0311 0x209c49a883692ab 0x256612d81ac92af 0x224adc0a70481))) (q (q (w 0x2554004495d82b2 0x1ca4199495f904e 0x69436586fe92c3 0xccc14f87310d97) (w 0x258e04e81888dff 0x55c4b2c10b030d 0x25a631e867e92cf 0x25624b5c9670011)) (q (w 0x19044a7495984c2 0xbb24a7c67f0d02 0x224b6c2ef00ba 0x208a4b7c15902ae) (w 0x246c192496b92d6 0x56404e818c92e3 0x2094189891092e7 0x25de0ff85bc92eb)))))) (q (q (q (q (q (w 0x16ea4bcc63d0c45 0x1f0439d497b8aa6 0xf4c4bfc75f12fb 0x260e20a89369303) (w 0x1d243a9c7b90ea5 0x22624c3c4d7130b 0x23e24c4c88b0b16 0x260c41848f98596)) (q (w 0x18f433d4983906e 0x1aa443f498b8caa 0x1adc43f498d8d5a 0x177c303498f8d62) (w 0x6ec2c785729323 0x20d4359882a9327 0x20ac35d8824932b 0x2666137832e932f))) (q (q (w 0x15141ed83b30675 0xbec17c88189337 0xc9445087be933b 0x267e18688a18d46) (w 0x36422c816d0201 0x268e15381009343 0x16824d2c1fd0481 0x269e303860506fe)) (q (w 0x225a3e4c7690f91 0x263e4c7887b0d66 0x26a61be83830c11 0x22024d5c6cd0f29) (w 0x17aa4d6c80d09de 0x76419749af8776 0x19cc16989b185aa 0x1f043bf49b3855a)))) (q (q (q (w 0x26d61ad83de8f83 0x26de18181ef05c9 0xb4e16b81a905a5 0xb5e0d381ab05a9) (w 0xa524dcc24d064d 0xbb44ddc2f101ca 0x1e7e3d6879e937b 0xf844dfc3b1073d)) (q (w 0x14c02c80bc9383 0x1dfe464877e9387 0x18144e2c3bb0bd1 0x168430449c78c12) (w 0x272e08881869393 0xd6401349cd8d4a 0x27464908322939f 0x19ba4e9c35907c1))) (q (q (w 0x1dfc2d649d58f4e 0x454004477f8bee 0x221a4ecc11713af 0xbba443c65f0cba) (w 0x25343d449db854a 0x25ba3d4c66b0d12 0x27760c58189022e 0x6b24efc6591051)) (q (w 0x1ec435e49e18432 0x69400086f713c7 0x1e763dc879c93cb 0x4024f3c60d0cc1) (w 0xe1401f49e988aa 0x4e409e81db13d7 0x27be32e883293db 0x1af400049f19052))))) (q (q (q (q (w 0xdd41b246bd8d7e 0xc00381188d7f 0x27d64a6879093e7 0x27de012856b0385) (w 0x185a4fcc02307bd 0x1afc1ee49fb8c5a 0x86410446bf87c2 0x1c1e3dc870693fb)) (q (w 0x27f412147138e26 0x23bc17249fd848a 0x273c1c0804291df 0x101419d41c18382) (w 0x27fe06f8008939f 0x1ed2368c6d10e29 0x28c0c547118e22 0x17402f85be8e2b))) (q (q (w 0x16402d85be9403 0x28162bc866e9407 0x1cea503c5d30b75 0x1b34390473b9192) (w 0x232612c887a8d9b 0x1e52504c1ff0481 0x18ac34b46cd8d9a 0x282e4ef88348f2b)) (q (w 0x622506c0a10011 0x155a507c05d00b2 0x193a508c6570caa 0x13743ca4a1388a6) (w 0x1e0e3cb8782942b 0x1e5e10e82210481 0x70a50bc1d10481 0x90412281d10042)))) (q (q (q (w 0x27f402e82449433 0x28760f785ac9437 0xf7a50fc7b90f01 0x42c0044a21880a) (w 0x170434c4a23821e 0x289e36882e0944b 0x8ba514c58d0c05 0x1c1c3c047058e0a)) (q (w 0x1e0622b86988e0f 0x61a39cc7b10e71 0x10242a04a2b8d4a 0x28b62bb866e8a83) (w 0x2292517c385018d 0x17da452c6a10d3a 0x9343f14a31848e 0x2086112824f1042))) (q (q (w 0xcea519c5c30d1d 0x1224241834d094e 0x12b41a68486946b 0x28e62e185f6946f) (w 0x201a3bac7ad0ee9 0x114419d47ad8606 0x28f60d582829477 0x180c30381dd0b41)) (q (w 0x2906229833a947f 0x290e25384ad0675 0xcea522c3590911 0xddc19d4a47897e) (w 0x292e2b886609493 0x19ec34082ad0ca1 0x293e24c866c949b 0x9fe14081a704fd))))))) (q (q (q (q (q (q (w 0xa0615885770d01 0x19ec33f81e10b3d 0x294e100824494a3 0x22a252ac7830b59) (w 0x29c1f048a98806 0x6ac13e832e94af 0x146c4134a598352 0x44f1872894b7)) (q (w 0x23ac19649e38666 0x297e0ec81ac94bb 0x76416a4a61855a 0xcea531c32f065a) (w 0x22c0c44415882a 0x151c1dc854294cb 0xcd419c84cb14cf 0x29ae2bb867c94d3))) (q (q (w 0x29b60c480df11e1 0x692537c4170675 0xdf42a146df8dbe 0x114c3494a718a8a) (w 0x29d61bf854694e7 0xd8201ec03d0675 0x25c42994a7786ee 0x142c19c850c92e3)) (q (w 0x14361fe85368a17 0x44a53cc7690f31 0x115c31041138956 0x15c00e800894f7) (w 0x25a632a896894fb 0x19fa53fc52312cd 0x1512540c67b03c2 0x22dc3364a838822)))) (q (q (q (w 0x2a1631688b78d46 0x1f0a45cc8b90a65 0x1a8c2698a878ea6 0x144c35684e31513) (w 0xb415f81269517 0x197432f8556951b 0xe2c1c789e2951f 0xdfc1ba85729523)) (q (w 0x1abc18683229527 0x149c2178828952b 0x2a6613a8604952f 0x10254dc5c30b51) (w 0x77c54ec01906f6 0x2a862c58608953f 0x2a8e234894b0a6d 0x278a552c2fb106d))) (q (q (w 0x19f24f1c4310856 0x12ec19d4aa78cae 0x15dc3044aa98982 0xaf4193866f048e) (w 0x291e25c8a469557 0x6b220ac40f0829 0x6f40dd800903ea 0x2abe15482ec955b)) (q (w 0x15e425188ad0cdd 0x30c00a8040915b 0x138c26c4ab1818e 0x285e50b82449567) (w 0x2ad602f805707b9 0x135c55bc9230a65 0xe542ec85b89573 0x1d9e53c87669577))))) (q (q (q (q (w 0x6fa53cc31d0d1d 0x2af62b6857503ae 0xf3a55fc08b0305 0x14da560c53712fe) (w 0x1f243a74ac387d2 0x1f0c35147c98d46 0x2b1e10e8204958b 0x22e2564c4f51171)) (q (w 0x1ee43e14acb89c6 0x1a243dbc6a30f6e 0x1cc639883328f73 0x19ea3e1c9210d1d) (w 0x22d429849218bf6 0x1da43a747bf8f7e 0x22d636887ca8e9f 0xf6a566c6a305ce))) (q (q (w 0xb8a567c3dd003e 0x8c1f04ad18606 0x7841984ad3831a 0x4ea56ac2750c12) (w 0x2b5e087818b002a 0x2b661ed8acf06c9 0x14d256dc3ef0bed 0xa8431c4add9246)) (q (w 0x232e46586a295bf 0x1ca2570c09112dd 0x1544199876d0f62 0x1db62bc855e8e53) (w 0x2b8e3b1874b08cd 0x164c2b781d30d01 0x17cc4fa868895cb 0x15bc012836095cf)))) (q (q (q (w 0x230c2ba4ae98ada 0x162c33d48c38ada 0x2bb61c485bc95d7 0x7742cf4aef83ca) (w 0x22a41ca8ad895e3 0x18ac3464af38676 0x11a44a5853095eb 0x1cbe397833295ef)) (q (w 0x162257cc4130c0d 0x16262af85630392 0x14d23dfc7bf0d45 0x2a4257dc3d112fe) (w 0x2bfe2188afd8856 0x1d624c0c9810a6d 0x22d435147598ed2 0x16e4030839c916b))) (q (q (w 0x22d41714b018b76 0x190c27c8692916b 0x2c1613781ac9607 0x2a1e3518a8709ad) (w 0x2c1e2a284510a8d 0x5441774b098d4a 0x2c361a283ce9617 0x1502587c5a315d1)) (q (w 0x38400445418a42 0x2c4e1ab847e9623 0x239258ac58b0c05 0x36c4d148e583aa) (w 0x24ce29289329347 0x2baa52bc52914ad 0x148c5334aeb8cae 0x22be35888ae962f)))))) (q (q (q (q (q (w 0x28da522c5251489 0x148c5324a378a3e 0x294e04e8a529633 0x2352559c5131565) (w 0xc4447048d58d6e 0x24c6290893091c3 0x6324a7c655129d 0x1adc2864b1b8a4e)) (q (w 0x2b9632b8ae48a1b 0x25c2551c5151545 0x145c56049718d76 0x2b2e2898aca9583) (w 0x2ae257bc51515ed 0x14844cd4ab98a26 0x2c76357899e9337 0x236a456c6b31159))) (q (q (w 0x1b1c00048db8d6a 0x1b2636480008d8f 0x2360c6c10001 0x1bdc0d240018d86) (w 0x1bde37c81a48d87 0xcca0d2c6fd0349 0x1cdc1b943338e56 0x1be63e586a286e7)) (q (w 0x1bba351c7c70d45 0x1c9c36d46ef8ed2 0x1bc639386f08db7 0x1b8a37ec7b10e65) (w 0x1ec438046e38f62 0xcce3d983328e03 0x1bda360c7a50d81 0x1e3400046f78f4a)))) (q (q (q (w 0x1b563ae86d48003 0x1b8236bc75d0dad 0x1d7436346e18eba 0x1c9e3ae872e8d8f) (w 0x1c0a373c7190dcd 0x1c6436447038e32 0x1c6635788e08d93 0x28d2395c315136d)) (q (w 0x1ab4565472f8a3e 0x125c24787268e67 0x1cde1c68b0c891f 0x27223aec7530e79) (w 0x28fc2f48221034e 0x1e360a28ad08ed3 0x1b7a3d2c2f90645 0x81a2bfc57d0afe))) (q (q (w 0x1b4c38d47b180ba 0x1f1e46585f68f67 0x9bc3e5c2750359 0x26de2ef8a3e91c3) (w 0x18a24e4c44d14f5 0x136a51ac623089e 0x16c1cf4a7b930a 0x1b2a565c3df07b6)) (q (w 0x24a426c430b8616 0xc0c27781450d1e 0x2c3631f8aea95a3 0x10f23e1c7c30649) (w 0x3a421e4b1f81c6 0x2c8e27f8a829643 0x1b2a592c059040d 0x1c7c33741cd839a))))) (q (q (q (q (w 0x91c2bb871f864e 0x1892593c6070c06 0xcfc4f14b298852 0x2cb62c981ac9657) (w 0x1f0a597c00502b5 0x180c30485c1048e 0x170c3e347c38b16 0x2cc6123832e8f8f)) (q (w 0xd26040834907a5 0xc8a219c4331521 0x24a426b4b338e4a 0x135c4c28466966b) (w 0x2ce63da868c966f 0x6b23ccc7590f31 0x1a3259dc2c30592 0x2cd61818145166a))) (q (q (w 0xca259ec74107a9 0xf7a194c7bd0e4a 0xe7c02d800306ca 0x135a59fcad90f7b) (w 0x1e36346878d0c22 0x1a5a308c6110d19 0x28c2530c32f14c2 0x8742f54a318b82)) (q (w 0x16e45a1c5bf1683 0x2d1e0458008968b 0xcfc5484b498122 0x2c025a6c3471697) (w 0x1c9c3c44b4f8ba6 0x1d322e6c2170b9a 0x2440c547898f06 0xcc412380b096a3)))) (q (q (q (w 0x2cd25a9c2b10242 0x4145484b3589de 0x172436f4b55867e 0x91c2fc45cb8b96) (w 0x19bc15886650662 0x1e9c334878f0f4e 0x2d6646585f296af 0x2ba25adc5c30be5)) (q (w 0x5143c64b5d8b16 0x1b342fc478d89de 0xd142af4b5f864e 0x5dc06c80fe96c3) (w 0x7c2444b6382f2 0x2d9e1d985b896cb 0x1efa544c38d1511 0x44424147bf87de))) (q (q (w 0x141419d4b698a4e 0x2db634c8b6b8a06 0x2dbe0a180790309 0x1e2a489c9130661) (w 0x11445394b718d96 0x2dce2e1868894e7 0x10fa5bac14d0011 0x2dde243847f01c6)) (q (w 0x180a5bcc279065d 0x18125bdc37906ea 0x18225bec60706fe 0x154c2dc4b7f84f2) (w 0x19a456f866e9703 0x2e0e322862295bf 0x153a5c2c0e30011 0x1b2c3be4b878ede)))))))) (q (q (q (q (q (q (q (w 0x1a3447f85328efb 0x2dce3168b729713 0xa4a5c5c2a90359 0xde42b74b8d8552) (w 0x2b8c2994b8f8aea 0x2e461f1860295c7 0x154c5c083b31601 0x197c1ae84869727)) (q (w 0xdf41c188f2972b 0x2e6638d8326972f 0x80c0aac15505e1 0x2e7620a85449737) (w 0x2e7e17d87b3122d 0x11925d0c025037d 0x196c3534ba3868a 0x229e32d88a6974b))) (q (q (w 0x172c15d82570641 0x1a3c34686370c6a 0x2e742538542974f 0x152c3094ba98a3e) (w 0xcdc1ba8b769757 0x197c1a98b76975b 0x2e5c48f4353866e 0x2c042c68556975f)) (q (w 0x4025d8c5d311e6 0x2ece09f814101ae 0xcc25dac795116d 0xefc5a04bb784f2) (w 0x2a9a5a0c5b90b7e 0xc8c34682b10c56 0x1dac3b08725129a 0x1f0e3e183e30a6a)))) (q (q (q (w 0x121a5dcc1171729 0x162c3e14bbb822e 0x1b3e36788d08f87 0x1a4a5dec0790311) (w 0x2e842b64bbf8bbe 0x122c33f4ba18ade 0x2f0619188b90562 0x2e825e1c6570d4d)) (q (w 0x165419d4bc595ca 0x12cc254833a978f 0x15b41bb8ae89793 0x131425e833a9797) (w 0x2f3e1658330979b 0x227a5e8c4571499 0x293244fc4510772 0x180a5e9c3370b2a))) (q (q (w 0x176c34c4bd58baa 0x2f6616681ac97af 0xc8a5edc58b1789 0xbec48b4bdd85f6) (w 0x2f86324869697bf 0x2f8e19b837f1499 0x2f963e2879f0c25 0x1a025f3c5770ad9)) (q (w 0x174c2cb860503b2 0x167c0d4865097d3 0x2fb620a88f297d7 0x1822216c42d0865) (w 0x10bc5d1443387c6 0x2f5620a8bd49747 0x181a3e4c7c91745 0x27443464bef87c6))))) (q (q (q (q (w 0x1f0e17d87c293a3 0x1e125f8c5c10d29 0xfbc5ad47859232 0x1904147862496b7) (w 0x2fd603880bc97e7 0x188a5fbc5e10d29 0x1e32590c6211642 0x2640c4478d8606)) (q (w 0x2fee2ea833a97f3 0x2ff61ed837715b1 0x2ffe19b864714a1 0x184c30c829b0c75) (w 0x3006323833a8537 0x622601c5db0d29 0x43c0044c05925a 0x30260ed803e980f))) (q (q (w 0xd2a605c7670bed 0xd2e23384650026 0xcec606c5d90d31 0xcdc1a68b76981f) (w 0x304e02c83dc9823 0x174c5cb8a73098d 0x305e316868c982b 0x1cd23d5c7ab0a65)) (q (w 0xcdc28443338666 0x94c12b86ca8e6b 0x95e165832c84a7 0x1cb260cc3b31475) (w 0x306e196832f04da 0x273a60ec63f0c41 0x10e424149cf8802 0x307e07088ea8873)))) (q (q (q (w 0x174c5cb8a730675 0x30860ec860894e7 0x308e19a8339098d 0x30961f0805f0311) (w 0xbca54cc58f1531 0x1a945ed4c278522 0x3006600867e97b7 0x14da614c7270f41)) (q (w 0x30b62f98c2b8ece 0x30be32b858b1741 0x6b2618c44b087d 0x177c34c4c33855a) (w 0x164c1668680986b 0x30a414d4c378cae 0x30e619c85e68537 0x14dc33785f1064d))) (q (q (w 0x1b4c48c88a30e36 0x119a2f8c8d10f8a 0x10bc2324c3b885e 0x30fe46e82ee987b) (w 0x2b2a607c937181d 0x2e5e19a8377172e 0xcb2608c6591821 0x192433f4c419676)) (q (w 0x1a4c44f867a9887 0x311e25f8936988b 0x1a5a624c5470a8a 0x1b441724c4b8c8a) (w 0xcec1df8602989b 0x31462f08b3a989f 0x180a629c3ff148d 0x19d62ef86930cea)))))) (q (q (q (q (q (w 0x1942349c2ad0d29 0x302c2864c5588a6 0x9b40d64c0b87fa 0x2ad44ff4c5784e6) (w 0x316604c818a93ff 0x316e1c181dd0b45 0x317631b86350b95 0x1a7c2c182bf0cdd)) (q (w 0x317e0a284d6857f 0x2e12630c5770bf1 0x45c4144b858042 0x3196310883298c7) (w 0x111c14f80cb01d9 0x135c0e582130246 0xc8c48b816902ce 0x1d7c39286f10ea2))) (q (q (w 0x1bfa065c2f90ed6 0x72c10983ad088e 0x2dd2076c16902ce 0x1894419412380ae) (w 0xc3427a897082d3 0xa7e15e88348427 0xbca1d6c1110fd9 0x24745ef444783fe)) (q (w 0x128c1d646f189c6 0xeb629588351292 0x1c625bac5530b7d 0xc3441b4c678f66) (w 0x31ae181868e98d3 0xd64243844b118d 0xba43144a45948a 0x16042c185ca98db)))) (q (q (q (w 0x1b363668a3898df 0xfbc3e9826b1061 0xad4183832298e3 0x92412586c298e7) (w 0xbec4778bde98eb 0x13fc27d833a91df 0xbd4159832298ef 0x2646209899098f3)) (q (w 0x31ee124824b0349 0x2a7454f81e30d01 0x13f46348802953f 0xfc43e94c6989fe) (w 0x31fe2728ab898fb 0x18825f3c54b17cd 0x16f2640c4530896 0x285c0d64c83846a))) (q (q (w 0x321e0498242990b 0xbc2644c26b0481 0x154c6404c8b83fe 0x159c3008242991b) (w 0x324612f8240991f 0x276632f89d90911 0x10f23cbc7970c09 0x70c1224c938896)) (q (w 0x325e1008c95942e 0x323264ccc811065 0x10bc4c34c8d8cb6 0x6ec0d64c9b987a) (w 0x327e29286a6993b 0x20da239c4730d4d 0x9ac1214ca18d32 0x32960dd856e9947))))) (q (q (q (q (w 0x622653c3b10739 0xf7a654c52302a2 0x2c7a655c6a5014e 0x18ac3d74b1f8896) (w 0x19841a2862708d2 0x19823d7c82d0aaa 0x2752656c5550c4e 0x15c423385770e8e)) (q (w 0x196c4198559085e 0xa3c13281ac995f 0x1a944e08caa9963 0x2e8c3c485ae9383) (w 0x195c419882d0a9a 0x1e261c6848b0caa 0x1eba655c6a50311 0x1e2441a82bd195e))) (q (q (w 0x7fc41789c1104e 0x1fb412281e505d2 0x2408780210046 0x122c655815901be) (w 0x22ac46b86a10d3e 0x1e2658f81031052 0x5ec3d7c0e105dd 0x235c3c480a1121a)) (q (w 0x20da3c4c8ab0626 0x55c0c349c18d2e 0x1a94657c0a1121a 0x1e24455831311ae) (w 0x10bc53d8ba29967 0x136c4c2846494f7 0x32de14782ec996b 0x1e243528cb30315)))) (q (q (q (w 0x137427789c08f13 0x16ec1da839c9383 0x25bc0c34cb38b7e 0x32ee352818a9973) (w 0x28465c4cbd88ee 0x22ac23b86a5197a 0x62a23bc78911ae 0x2b7a3c4c6a5195e)) (q (w 0x3844604adf9852 0x61c0c482ef05e2 0x30a620585449183 0xcb2657c2c70661) (w 0x9b41974cb98582 0x32fe14882ee997b 0xf741ef83b31491 0x54c0ba4a498d4a))) (q (q (w 0x195c32f89489983 0x30c0ed8a9c9987 0x12545054a9d817e 0x15e438f4a0b8946) (w 0x88434c471f849e 0x331e0eb81c2998b 0x2d0e5c085531685 0x332614786410c45)) (q (w 0xbb2665c1bb0479 0x28fa666c2f101ca 0x25c63e4ccf877e 0x209a63ec81b1222) (w 0xff41f787d30132 0x334e4c284d299a3 0x1caa66acba51065 0xfcc3e94cd7828a))))))) (q (q (q (q (q (q (w 0x330c3534cd99062 0x336e50885ba9987 0xc0c39587111465 0xd6404a83de8e23) (w 0x2f465e8867a812b 0x2fae5268beb14a1 0x11fe23f8b85090d 0x2e160d3825f134d)) (q (w 0x1c1266ec70d045d 0x121a382ca3903de 0x69c1044cdf9862 0x33864fe8c950386) (w 0x2e363148b8d0c41 0x338664a805d19c1 0x295c4dfc9bf07bd 0x338e1bb836294af))) (q (q (w 0x2f7a672c1fd05e1 0x3092366c2590d9a 0x45c0c54bdf813e 0x22960cd88a4984b) (w 0x93443d840d0fb9 0x2b1c2dc4ce7849e 0x1c1c2d64ac78b7e 0x33a608a81868e0f)) (q (w 0x15d2675c3830ae5 0xd5c55e4ced86ae 0x6cc0d889e4957b 0x33c61df850899df) (w 0x20ba679c6970d2a 0x17042de4cf583de 0x1e7430b4cf78712 0x33e6386822a8f3b)))) (q (q (q (w 0x1224241801f19c5 0x7400f857499c7 0x93417d832499f7 0xd461a88a2099fb) (w 0x22a2510c58b0add 0x3640c34cff89f6 0x340e60c85449a03 0x1a62682c5110d4d)) (q (w 0x26a45fd4d078bca 0x34261bc836497f7 0x2792685c37706c9 0x179a032c06500ce) (w 0x1a5c176821d09fa 0x165430140678d2a 0x34362ec869493cb 0x18f46868bc91641))) (q (q (w 0x6b2687c6551902 0x19fc54082a51806 0x195431e86231a1e 0x16ec1da85be9a1f) (w 0x1a9c2368b209a23 0x344e1f985f888db 0x30b268ac8ab1049 0x2032616c6b707de)) (q (w 0x5440c34d17861a 0x320423686209a33 0x175c2dd446d8caa 0x17c294839c9a37) (w 0x7ec68885bf05e2 0x23ac54082a5035a 0x11b431180e90cfe 0x195435386550c42))))) (q (q (q (q (w 0x3476127883088db 0x289e17d8a270df1 0x1a7c2728add09b1 0x99c42b4add8d42) (w 0x2840c54d1f8fca 0x181c4184d21821e 0xf42691c3e307e6 0x1d7635084d90eba)) (q (w 0x22692c4931571 0x7402b8d27999a 0xbc4694c241047a 0x8f2696c1f31a57) (w 0x206a53ec24114fa 0x34be18a872d04b6 0xcba698c38d15b9 0x13bc65048f791ee))) (q (q (w 0x16f44174ca189ba 0x20c3ae8389071a 0x1c5629487149a67 0x1c5441383f31a65) (w 0x25bc401810f1942 0x1f4c178814302a2 0x8844cc826d1062 0x23dc40d872d0432)) (q (w 0x23de1978d2f1046 0x10fa697c15905e1 0x1cec1e8443f889a 0x13bc1948a329a67) (w 0x193a194c30d032a 0x34d634c869508ae 0x29f269bc1f30359 0x23dc4124d3984be)))) (q (q (q (w 0xe341f88adc91ef 0x34f604e8a0c9a77 0x8f412181f51419 0x1eac3364a0d84be) (w 0xfc41c68afa8f57 0xd8257dc6a10d3e 0x154c2ba4d3f971e 0x21341a2884a9a83)) (q (w 0x8f26a1c5270a52 0x34926a2c1d903a6 0x25d2692c69f085e 0xbb26a3c07915f6) (w 0x13946a34d49852a 0x3536226843c9a97 0x1a9429386970c4a 0x1e063c0864e9a9f))) (q (q (w 0x354612281f713f9 0x16ea5c2c5e11709 0x7cc1784d538bb6 0x1f4c0d08afa9aab) (w 0x7fc03c8097105e 0x7640e9823d0486 0x209c18888231156 0x6b257dc8f70a52)) (q (w 0x276c4558afb1aaa 0x355e47b83111046 0xf0c0c1809700e9 0x7cc0fe869902ee) (w 0x139417888371006 0x22ac6ab84dd09c6 0x61c47b83111046 0x356629181869aaf)))))) (q (q (q (q (q (w 0x297a6abcd571056 0x7f412089db1aaa 0x22ac411890d0012 0xc446ab810f0216) (w 0xbb252fc8f70626 0x2bb44174d57854a 0x1f4c1f98d3b15ba 0x34e4110825d1062)) (q (w 0x50c53e8d57035a 0x14a441381571156 0x200c2728afb0332 0x297c188882302a2) (w 0x2bb6291882b11ee 0xb1426c8949156d 0x7cc41781ad071a 0x66457d8aed03fe))) (q (q (w 0x14a4415882709ca 0x1a8434f85270a46 0x54440188ab0286 0x23dc52f83111046) (w 0x7640e9823a956f 0x25bc55b8d2095db 0x23dc18888ab1046 0x1e0432648ab94be)) (q (w 0xfc41fe88648c9b 0x138c27288188f03 0x2ade4b7883e91ef 0x10bc215857d0e51) (w 0x1dd426b85610ac6 0xe2c39e873f0ea6 0xd14350875d07a6 0x2bee2eb89a68e53)))) (q (q (q (w 0x1faa69cc69f18fd 0x18226adc8170946 0xb40324d5d882a 0x1a7c1f88980805b) (w 0xff445649818d42 0x357e29386a6915b 0x235c4124d618cb2 0x20fc27288049ac7)) (q (w 0x359e27288029acb 0x70a6b4cd3d0481 0x17457682451206 0x62408a81170012) (w 0xc5440d85270316 0x17e41c68d3295db 0x2a3c6598579105e 0x1a8434f8ce3105a))) (q (q (w 0xac0324ce380f2 0x228c05780b1057e 0xf4c3a2873f0db6 0x2764241833d0916) (w 0x20c41f98ce30cbe 0xcbc1238269046a 0x20d46b186a1052e 0x27405380791ac2)) (q (w 0x63c07380c91222 0x4540c381231006 0x1fb40508527121a 0x2bb404b87d31156) (w 0x1812091c3151036 0x98419742bf8ba6 0x22ac6b1812305aa 0x48e18a881b1ac2))))) (q (q (q (q (w 0x8f405081d30385 0xe341e749d98482 0x338e1c683d095db 0x45c004805d1431) (w 0x149c0c58189022a 0x35ae32e86a69a67 0x9a42d18c5b14e9 0x33a253ac1e1065e)) (q (w 0xef40bc4c5b829a 0x208a6b6c4ff0a8a 0x149c4ee41238246 0x55c6744d6f8246) (w 0x34f46b74ce98a4e 0x34c26b7c12319d2 0x35841694d3187de 0x9740d642d39156))) (q (q (w 0x14cc3c285ae9ae3 0x1a8434f84e5071a 0x2cf659e87568f0b 0x203c3f588ad102d) (w 0x22b44334d73901a 0x217c43088651676 0x2b02456c2b10fe6 0x1a7c1f88d3b1ab6)) (q (w 0x34f44ee4ac1871a 0xcea4eecce90a4e 0x149c6b54437886e 0x219c1f887e69aeb) (w 0x224469d87e69aef 0x1f926bcc867102e 0x1eaa3f2c7e90c5a 0x1eae31686a10d3e)))) (q (q (q (w 0x5640c4805905e1 0x35ac156864c9af7 0x81c13e85d30d2a 0xb526b5c1d90432) (w 0x62c0488d6b1aae 0x7646bd8009022e 0x35bc29388ab065e 0x48c6748d6105a6)) (q (w 0x22ac6ab89b09ad7 0x35f60918d6105a6 0x200c505818f1a71 0x150c41587d30fda) (w 0x50c214846f087e 0x63c3d5446f8cba 0x200c41a883713e2 0x22ac15887d30fda))) (q (q (w 0x16845ea47ab91ee 0x20ac25384ad1486 0x11bc240848b0f56 0x117c45586a70cbe) (w 0x9f4103832f03b2 0x35f419781d90432 0x33a46b082d31ade 0x7c04880031ad6)) (q (w 0x45c0c381510316 0xbca169c1230a4e 0x11be32e89db052a 0x1eae2a18a670a1d) (w 0x62402c846f0d4d 0xb4c00481590a4e 0x2cda169c12319d2 0x189c419446f8d42))))))))) (q (q (q (q (q (q (q (q (w 0x2cde214842f14cf 0x157c26c857d1521 0x1d343a487770ea6 0x20b4413834508d2) (w 0x16dc4198b8107c2 0x10ac218854b0b66 0x27042378b37085e 0x1fb440188350932)) (q (w 0x40c41486a1040e 0x5ec0a8814313e6 0x37c08c80230016 0xab416189db05da) (w 0x22ac68a81ab054a 0x22cc175446f85a6 0x7644f042eb8312 0x22ce31e86948e93))) (q (q (w 0xa5459bc6550d4d 0x86417582ed01be 0xcbc0ec82d5035a 0x22ac4f98d1508de) (w 0x1d2417842eb85a6 0xbac0be832f13b6 0xd1441642eb9a2a 0x135c01789e288df)) (q (w 0x1cf436d87530162 0xf4c1c7838b0e8a 0x20c465083f30eba 0x91c350826f0442) (w 0x25f41b94745831e 0xfb4017857d07a6 0x2cf426c402f8d42 0x261c23243ed8d42)))) (q (q (q (w 0xfb41c7838b13c6 0x20d44e08499005e 0x1d140d68b3b055a 0x22ac3f686a1068a) (w 0x35221f6c1d90016 0x1d1659d82c30432 0x16140db87010ef1 0x228c116866f0392)) (q (w 0xcfc3ad87550e1a 0x79464d85ed09ae 0x355c24c827d1382 0xb5441a82d7055a) (w 0x2e94419842f0e8a 0x1a8434f83ed105a 0xb4c41482b11a2a 0x50c40d88ab0fda))) (q (q (w 0x200c4b7800b02ae 0x1f4c0ec824702a2 0x1c5403c8091104e 0x3454175832f0316) (w 0xef403b41c992de 0x61a116c0bd018a 0xbc20e4c1c905d6 0x2cec19782eb8432)) (q (w 0x34544ed89b11a2a 0x31b42df43ed9156 0x8a42b1882d0aa6 0xcfc3b883d30aa2) (w 0x2a4441786c907d2 0x13641c4838d071e 0x20cc4be87510ee6 0x10c4215842f0ebe))))) (q (q (q (q (w 0x139469c85330852 0x54400588030326 0x12541f6814312de 0x148c294882b104e) (w 0x1fb440d81c90d4a 0x20a445586a10d3e 0x1a7c57141c985a6 0xd1c59542298d42)) (q (w 0x16160c787d287db 0x4e23a2c0830fa5 0xd43bcc13f13d2 0x7241964987821e) (w 0xefc2f341c99a2a 0x1a5c34a81ff1363 0x27a61568d571383 0x8cc09c82a705d9))) (q (q (w 0x31c456e4ae3802e 0x1de256ec38d1a76 0x7fc122801715c6 0x22ac0028add105e) (w 0x1c5441381830286 0x20ac40188250332 0x724050810f11e2 0xabc53d816895c7)) (q (w 0x20b41c6848b1926 0x20bc0d6813f0272 0xba400b81b9037a 0x34a412181ff03e6) (w 0x209c414832d15c6 0x1c543c485270286 0x43c4558d210306 0x89435080a10fda)))) (q (q (q (w 0x20aa3c4c0050392 0x1f4c53f81951a96 0xcb44128097121a 0x724112896f14be) (w 0x42c47e824094f7 0x2b8e4b781c90306 0x4e409e8ccb13d5 0x309c65980db0aae)) (q (w 0x42c41781ff05e6 0x25c48680a714f6 0x25bc52f8ae3013a 0x243252fc1c9044a) (w 0x7241128235199a 0x42c672800894f7 0x1fb452f8a7b0306 0x1e240e4880312de))) (q (q (w 0x297e0ac8ce48f13 0x42c0c14a7b8392 0x36c4f64ae382ae 0x25424f6c23505e6) (w 0xcb41978d5513b6 0xd144c04b3d8392 0x1f4c414882d0342 0x7540f18573104a)) (q (w 0xcc401f882b12ea 0x27b41c2848b14ee 0x3c43528139027a 0x33a44b3810b14fe) (w 0x54403c87ed1156 0x29c04b80a10f12 0x26060e48d3d0392 0x5c40ba83c100e9)))))) (q (q (q (q (q (w 0x60c53d8c0693db 0x1fb44c0815115c6 0x350c55147898f12 0x1e042b9819d10a2) (w 0x98c13281dd0fae 0x260624a85290d4a 0x137461d842f19a5 0xa9c147817510ae)) (q (w 0xe341778981035a 0x544426884b092a 0x2a5c11449818a52 0x5d441984dd14f7) (w 0x54417782a7051e 0x2a8a5d2c789092a 0x1f4c3c0857308de 0x6b4131826503ba))) (q (q (w 0x20a44138495174a 0x7fc4178981033e 0x8c0108243048a 0x14a408181191aaa) (w 0x6240c1882b0d4a 0x1a7c4ee8d3d1952 0x1e2408d81c90d42 0x26060a88b3d02a2)) (q (w 0x20b44148737104d 0x14d42b9875f12fa 0x1a7c141878103ba 0x2ac29486a50d42) (w 0xa0e291882b033a 0x152c551c6291065 0x8a43c28429152e 0x1a944148827092a)))) (q (q (q (w 0x8a6291882b0a52 0x20a4419849514f5 0x8a23c2c5231056 0x29ee0d68785051e) (w 0xa0c3c28cb10451 0x148c415819d09ca 0x7fc41781e50486 0x29ea114cd3d048a)) (q (w 0x64c3e984e504c6 0x7fc41788030452 0x84121824503ca 0x4646aa882b0046) (w 0x6240c185230206 0x72459e89dd1a7a 0x8a64c087890236 0x154c0d785631059))) (q (q (w 0x7fc2df82450a96 0xe34548882f067e 0x1d443b984d90712 0x10c4215875f1066) (w 0x139455c8533152e 0x14a44158827092a 0x644350869f0a46 0x126461d4283904a)) (q (w 0x195c32d88351066 0x1d043a58737105a 0x151c3ab875507c6 0x2b741c6882b09b2) (w 0x295c1218477104e 0x6440ac86a10d4e 0x20bc0118103104a 0xa0c0c580210f0e))))) (q (q (q (q (w 0x50c4ee88290016 0x1dce0e4896f0f12 0x20ac2a184770d4d 0xa0c3b984dd09ca) (w 0x25bc41288290016 0x7244ee81430f12 0x26040e48d3d1006 0x355c19642838452)) (q (w 0x29f43b9c95908ef 0x1e14119832e8f0b 0xcb4156862493bb 0x91444782e912b2) (w 0x1a944ee832f0f0e 0x125455c8429085e 0x1e124eec1430326 0x29ee43c878583fe))) (q (q (w 0x21ba56ec7851021 0x13944ee47858f0a 0x5fc53d8add0f0a 0x1e1a3c2c5230a4e) (w 0x24050818b0042 0x2843b9823a90df 0x1dce32d8cac8477 0x20ba4eec62b1651)) (q (w 0x72434f878510de 0x8a40ac89810f12 0x1e6426c47858506 0x26b41c683f31472) (w 0x217c43d87dd1102 0x34ea3ccc6a10d3e 0xfcc3bf486f8326 0x15c23bfc69f071a)))) (q (q (q (w 0x239c430865b0ab2 0x219c53a806710d2 0x1a7c605877f10be 0x9a412385a50d42) (w 0x239e19682b10392 0x32d2525c5591495 0x32b44458429068a 0x220453a8a4b0cb6)) (q (w 0x21d4434838d1a76 0x17042e186951032 0x16940e486a111ce 0xcdc21048e7865a) (w 0x19c53485470f56 0x29ee2518d7880cf 0x19c5258b1f0ee5 0x99c3c4811b14ea))) (q (q (w 0x19e19681c904d2 0x204c432886f10f5 0x67453d88e690df 0x72413385a50f12) (w 0x1a542e0877e91cf 0x239c3bfc79910be 0x99c123878910de 0x34c2473c1c904d2)) (q (w 0x1f743ec87e30326 0x79403388e70f9e 0x8452b823b0d4e 0x26043c4818b0046) (w 0x169411481590286 0x9a413380a10f0a 0xa9412d8b3b05a6 0xa0c4ac832d055a))))))) (q (q (q (q (q (q (w 0x64c69240678392 0x1f3c3f387db1a3e 0x35cc69d88ac8477 0x46c350823b033a) (w 0x9a412d8267062e 0x21bc11d47db8562 0x18943cc88f70fb6 0x179c21e85730d2a)) (q (w 0x10c19a8337070e 0x169418b811b004e 0x9a412d8267048e 0x2b04413404384c2) (w 0x8ee3e9811b033a 0x8ec43d877f0fb9 0x7941198043067a 0x148c294817d08ee))) (q (q (w 0xa9415680670d4a 0x256419682d31676 0x8a40a189810f12 0x99c12380a10f0a) (w 0x724141826904b6 0x5640048283065e 0x1ebc0c140438452 0x8a6021815700cf)) (q (w 0x10c11dc15705dd 0xcd419b850e8507 0x1394660880288ef 0x322c4178d4709ba) (w 0x61c291882b033a 0x1f4c14180e101b6 0x25c02181570f12 0xcba141c1c90452)))) (q (q (q (w 0x179e0ab82f1046a 0x29c23bfc8f71359 0x179c0e4478588ee 0x10e14182290086) (w 0x1a9a0e4c2c90661 0x196c2aa42298a3e 0x3334313862503fe 0x1a5a141ccbf01ce)) (q (w 0x20ca2f3c6951362 0x27a419647898cb6 0x189c32e8d4c8f33 0x6e464347af8c46) (w 0x21be2088a6e8fb7 0xeec1bf85fb0839 0x6c0108242915b 0x260610e81ac91cf))) (q (q (w 0x9944d6c25f0359 0xee449b85089363 0x34b24f4c45716d6 0x7dc68d4a4b8442) (w 0xdc4006803094df 0x3436a81a4801b 0x3605780b1041e 0xc621183350849)) (q (w 0x14d2107c339083d 0x164104437187de 0x69c6a284238486 0x17d2212c1d903a6) (w 0xec09d46d58af2 0x11944a183ce94eb 0x29ee2e986989287 0x27a634a89e90d31))))) (q (q (q (q (w 0x1a52560c58b0c09 0x174c34a4add8c92 0x2ca61c684d8963f 0x2d6259ec4190675) (w 0x16aa5acc6ab0b86 0xddc4534ba583de 0x164c2b74c6d8706 0x326e0e88ba098e3)) (q (w 0x188c656c0e90525 0x154c6874cb18c42 0x330626e8698996b 0x2272669c5910675) (w 0x26364c688810d66 0xcb268dc6a50a8d 0x2094091c8290246 0x20d424c87ec9a3f))) (q (q (w 0xc4416c8d1f1a4b 0x846a88c409a3f 0x6244f980df0012 0x34a632c86a511e2) (w 0x1d2c081842f08d5 0x244403c83d30e7e 0x34c635083e3062a 0x534401842f18bd)) (q (w 0x1cf43a98d311456 0x34f4488834507a6 0xf8c26e8d2900f2 0x20cc4158d1b0a86) (w 0x20b441287ed1416 0x347c32b865513be 0xb6424586a51036 0x1cf618a83110d42)))) (q (q (q (w 0x48a515c5230d4d 0x2094515882b092a 0x168a091c2d90622 0x48c3f64d1f86fe) (w 0x12643fb41238e7a 0x125443f473d8926 0x1fd239ec73d0ffe 0x10823fac86b0946)) (q (w 0x21ca3ffc3370672 0x224a3fac73d0fea 0x125442e4873871a 0x16411e485d8fe6) (w 0x34c61968d629a53 0x48c69cc8ab05b2 0x34c64558d308247 0x90a69dcc6f0bed))) (q (q (w 0x2aa448f4d299a52 0x114c5fd4d43866a 0x2fee34089c70cfa 0x351e0ee81d70485) (w 0xbba6a4c597138d 0x1fd2146c157051a 0x15526a5c48b0d02 0x149c4844c9d993a)) (q (w 0x7fc5574d6b9052 0x137451285f69adf 0xfbc36987bf0f1e 0x20c41f78826944b) (w 0x15602a80769ae7 0xcea6bcc1e50b79 0x25ec4194d7d8c96 0x151425388a892f7)))))) (q (q (q (q (q (w 0x360652185469aff 0x360e20a886f04f9 0x50269dcd3b0bf1 0x229c4194d8581ee) (w 0xbe40cc892a914f 0x361e3a288269257 0x36265e682c51b09 0x206c6a8807502f1)) (q (w 0x13226c5c2d9062a 0x10fa6c6c3350672 0x19544bc443f81ce 0x2c4e2928b1292f3) (w 0x2fe26c7c5271209 0x1aac51c4bf98a52 0x25629280949473 0x28ca60bc6a9182d))) (q (q (w 0x146461d4a338d56 0x36460878b509877 0x2eb239bc51b0e6d 0x146c5d14bad86fa) (w 0x2e5e1be8b969747 0x31ca608c5251821 0xc4463c4c738d52 0x2f7e2948bde98f3)) (q (w 0xdc2616c5171859 0x1adc5ad43718d6e 0x1f2628d87c896b7 0x1c42477c31111dd) (w 0xc4c67e47118d56 0x1b3635c86cc99fb 0x1e62524c4511491 0x66410947998356)))) (q (q (q (w 0x2bee0d38afa8427 0x35224c3c1a9130d 0x1ac445f4d49834e 0x2a163548a84917f) (w 0x2b9a579c52115e5 0x1adc3df4ae78d56 0x274635789d08f7f 0x1bc25e2c6571789)) (q (w 0x1adc60546f18a26 0x295e2948a569817 0x289a5cfc311173d 0x1ae41944a278622) (w 0x250e28e89428653 0x1c7a017c341005d 0x47c5a943418626 0x1c7e3588b56823f))) (q (q (w 0x2aaa593c6b5164d 0xc443e14aab8d6a 0x32e09180ca8623 0x2c4a3e1c5171449) (w 0x19546644a258cbe 0x2d4e32f8cec9627 0x30425abc5191879 0x145c1b84c118966)) (q (w 0xa0e148828286e3 0x23ba5b9c6b116e5 0x1abc67e48ef8d5e 0x292644f8a48987b) (w 0x261a55ec65f1579 0x145c3df4987800a 0x2a2628d8a888f7f 0x1bc25d8c3351761))))) (q (q (q (q (w 0x29c52b46f18d76 0x2e7e3578b9e94af 0x289a522c5251489 0x197c6994a278d5e) (w 0xca612c83289993 0xd02017c4a5005d 0x1aac38243418d72 0xc4635d8310894b)) (q (w 0x1f0a065c1450195 0xbe445047058d6e 0xfc404183d28f87 0xe7a28ac515068a) (w 0x194c3114ced80be 0x6c5b24cfd946a 0x34ce18689d096cb 0x4226c9c5790e3d))) (q (q (w 0x44f186e5005e 0xe3426787290022 0x3240a1838f0716 0x1cfc3a5846508d2) (w 0x1a84091834507a6 0x195441a86a5030e 0x1cfc3a584690206 0x196c416834507a6)) (q (w 0x27c435081231066 0xa445581388003 0xbc2be83730fda 0x8244ec40298246) (w 0x20c413482bf0662 0xa456f85770af2 0x13bc27688371272 0x200c3ae842b09ba)))) (q (q (q (w 0x61c0a1892f01b2 0x1d2c4a184690206 0x20b441a873f068a 0x432d865507a2) (w 0x1a8434f883313e2 0x1e43d38d630246 0x2740508d3d1222 0xc5440d80970fa6)) (q (w 0x1cfc3a58b568053 0xcba017c6a107a6 0x206c6b1837384d2 0x2fc42fb457d862a) (w 0x18b441b832f048e 0x1a7c158866d0c56 0x1e9c2be88310f1e 0x48c29180291ac6))) (q (q (w 0xba2becd63065a 0x195c4ef882d068a 0x48c014857d106a 0xc5448880790a46) (w 0x1fb4455832c8053 0x1a7c29b819d005f 0x1f4c6b181230d42 0xb6418a881b012e)) (q (w 0x148c01486a68afb 0xb643af857d1056 0x9a46c988308053 0x17400480210486) (w 0x19544168a19106a 0x206c0918a2b0cb6 0x148c0c480df062a 0xa416c8d6311e2)))))))) (q (q (q (q (q (q (q (w 0x1a5431688368afb 0xcb415882ad0cda 0xb646b181230d3e 0xb0c19647298b82) (w 0x6b439488350e7f 0x91c12d82610bee 0x20cc3d3878f0d3e 0xc5440d8d630afa)) (q (w 0x8408c457d85b2 0x1ca619882431156 0x1ca4134857d1061 0x37c18a881b1992) (w 0x358c47885230312 0x1ca22bec02905b2 0x9a4394c33105a6 0x23c4291818901be))) (q (q (w 0x62406f87288ebb 0x1ca66b188f10a46 0x4640de80230ae5 0x20d42bc882d05a6) (w 0x15dc19688ab0586 0x96c13085f9035a 0x1d744188729048e 0x23c40c480df0afa)) (q (w 0xc5440d869f0a46 0xa416c8d630f1e 0x15f6133832e8053 0x14dc017819d0fa6) (w 0x1a7c3af80291056 0x206c6b181230d42 0x20da014c2d9062a 0x160c3368c5d0d2a)))) (q (q (q (w 0xab416188350b02 0x228c2fc832d0562 0x1d943b185c11356 0x1fb40ce88d51816) (w 0x1f4c41881ad1a72 0x99c134825b04c2 0x48c350869f048e 0xb6418a881b1ac6)) (q (w 0x19b6010818a805f 0xb646b1802f065d 0x320c40d402f9056 0x1a841e88389062a) (w 0x1d762e0802912fa 0x27b23b1c52314d9 0x3d600380f5029a 0x1d1c0918c3b0001))) (q (q (w 0xa44be86a107a2 0x608a88290206 0x2c4057802b0059 0x1d742fb879b0db6) (w 0x1a7c1e8838d105e 0x91c014897d0d42 0x32414b82691062 0x200c0c7802f0ec6)) (q (w 0x96c13081ad01ea 0xb646b182670fa6 0x1d8c03c83151036 0x1a4c196402d805e) (w 0x24945a1882c8163 0xe741a289fd1066 0x29a42348c3b00ea 0x8459d82ab1052))))) (q (q (q (q (w 0x24bc0a7832d022e 0x9a413381230d42 0x206c12d8261035a 0x148c0c483c7062a) (w 0xb646b188f10206 0x1b6e4f9815a8d3f 0x23c4291818908be 0x1fb40168d3d0d3e)) (q (w 0x206c0148747005e 0x1a9a34fc2d9062a 0x148c34f88291992 0xbc3f6802d1a7a) (w 0x6b2016c3151036 0x96c130869f8e7e 0xb646b183151036 0x3f427d8d8a8ebb))) (q (q (w 0x841ef88a902b6 0x4644f98a69067a 0x48c350845f08d2 0x96c13081ad04ce) (w 0x148c0c483151036 0x358c47881030ec6 0x325207ec75d05b2 0x245ef805d06ae)) (q (w 0x1d8c07e8829022e 0x209c48888f10312 0x1d1c18a881b005a 0x34c401785230052) (w 0x4353402d85b2 0x25c3e98d3d0a46 0xbc394891100f2 0xc5440d82d9005a)))) (q (q (q (w 0x2bf42748c5e8003 0x61c0a688031522 0xcfc1a380c90002 0x34f441483d307a2) (w 0x1ca416980791222 0xbc291802d0662 0xc5440d8d630d42 0xa43a8897d05b2)) (q (w 0xa62e988308003 0x1a9a016c5271205 0xc597402f8a52 0x346c524854481fb) (w 0x20c435383fd1056 0x90c13382690fa6 0x3362091c3e30a52 0x90c169c26704d2))) (q (q (w 0x206c6b18123104e 0x48e00082d9062a 0x358c394c2d3065d 0x416c83151036) (w 0x62c4ff81888ebb 0x209c29483df004a 0x41f181230eba 0x48c39489108247)) (q (w 0xb646b1881b0002 0xfc43f44001862a 0xfc4404412390d2 0x87410443158f9e) (w 0x2b42394c23d1a52 0x18435f475d871a 0x228e0c988068f37 0x168a46ac05d14f9)))))) (q (q (q (q (q (w 0x22722d1c56f171e 0x622481c88b0af2 0x1740c14925829e 0x2c824a1c09d0482) (w 0x18410249c99392 0x161a515c5bb0b72 0x28c1a845878efa 0xd0e1a189e286a3)) (q (w 0x1df63ee83f310bd 0x27e2524c0970315 0xc0c60b4a6d814a 0x16ec68885ea94fb) (w 0x2bf669f857495a3 0x2cbe00183990d7d 0x16ba435cc3b10d5 0x37c1774c0b871a))) (q (q (w 0x33262d986049907 0x2fda66cc5e10d31 0xbb2688c5e10c9a 0x13fc5214d31843a) (w 0x113e22786509a73 0x225644c862d1129 0x20d237dc6fb0e2d 0xb4c41347178c5a)) (q (w 0x362e69288289a7f 0x17042e18977105d 0x364e290882692ef 0x19fa6cac3fd0fa5) (w 0x27d451c4af595ea 0x28e64d58a3893eb 0x1cc26cbc0930489 0x126461d4d9984a6)))) (q (q (q (w 0x34d461c864e9b37 0x114433f4c398bce 0x8842dd4d9d8c8e 0x1edc60b4d9f95a2) (w 0x27743464da18d52 0x1b4c3ac87b509ae 0x1b4c59c49dd91a2 0x327e32e8c9e9673)) (q (w 0x164c5538c550d01 0x19a262ac2c90cae 0x1aa42e58c6f092e 0x7bc38388d8892f) (w 0x18f433e47078002 0x44114da38caa 0x369e13a81c89b4b 0x34a2628cc510659))) (q (q (w 0x2fda694c0090386 0x9bc19686050cee 0x208a33bcc511882 0x64c3e64c5199ea) (w 0x14403a4cf5832e 0x22ea03ac17902ea 0x8241204da98d66 0x20bc67188269b57)) (q (w 0x17041c485ac99c7 0x33e667c86f89b5b 0x1a8a6d7c40d0c11 0x22d26d8c0010d56) (w 0xa3c5c148b58002 0x354e0fd8d529707 0x17aa6d9c24f0649 0x1cc28343c38786))))) (q (q (q (q (w 0xfa6dac17502e2 0x215205ac381016a 0x20ba3e8c8210fa2 0x1abc633482191b2) (w 0x2f661628bd898cf 0xf4a6dbc0971911 0xfcc3e34db9868a 0x9e43034dbb8d56)) (q (w 0x8840614dbd8ba6 0x148c0c44dbf8446 0x28408781829b83 0x371627887269b87) (w 0x6b2183c3070615 0x1cc2185c25d04c6 0x2b0a278c4f309e2 0x13cc6e24ac3893e))) (q (q (w 0x161e0e785869b8b 0x8ac117800f036d 0x15bc6a385a2801f 0x371e0a88bf8836f) (w 0x1c744a684e31465 0x54c004471d864a 0x17d4332868a82a7 0x1b0c380800e9b93)) (q (w 0x372e04b81888d87 0x26926e6c2010481 0x1e0c2d5408d811a 0x373e67d8afc934b) (w 0x29926e8cd910011 0x162c5534a65829e 0x31c60dd8c709ba7 0x26946d84dd58aa6)))) (q (q (q (w 0x313437c4dd78b86 0x17541ca85bc989b 0x148420585469bb3 0x150c27d886e9bb7) (w 0x2aa46efc5471bbb 0x1940574de19646 0x378e12c8d12815f 0x3796085814d0305)) (q (w 0x379e3148a350879 0x37a634785a709b1 0x19fa6f5c4231995 0xd826f6c6410586) (w 0x21bc2a34def86ea 0x247648e83269be3 0x178434c8b7d16d5 0x37d62e08cc09be7))) (q (q (w 0x37de1c383810c11 0x317a6ccc3f51b31 0x111431d4df989ca 0x37ee03c8240888b) (w 0x177c2cb8bcd0d01 0x12e42a14dfd859a 0x34846024dff973a 0x11540bc4c059bca)) (q (w 0x151425d886e9c03 0x18f434b4e038a86 0x78415f84249c0b 0x427286ce857f) (w 0x1be43928bc09c0f 0x26a41df833a9783 0x14844804e098c0e 0x382e24f85309203))))))) (q (q (q (q (q (q (w 0x13fc4548a470a8d 0x13fc5234e0d89f6 0x273a707c5450a8e 0x111430c4e118c8e) (w 0x190c34b44458c2a 0x384e2e986068c2b 0x382270ac41b0a89 0x39c3d74e0988a2)) (q (w 0x24dc2a146278c4e 0x385e33c85428f5f 0x16f270cc55315f9 0x1c7270dc2190442) (w 0x1aec17d824f0002 0x18242f18bc68e3b 0x104c59e45e38c0e 0xb825e3c5e3167b))) (q (q (w 0x99415f42e183de 0x38762a68618857f 0x181c70fcb7d13d1 0x368c1c18af09c43) (w 0xe0c5b54af192d2 0x388e4b48da31c0a 0x1742514c4191451 0xe9c2e84b7196e2)) (q (w 0x163420c86088ba3 0x16365148b6c8833 0x15345628a1f0b5d 0x2db61278b9e9453) (w 0x1082712c0010da5 0xcea713c5d30bb2 0xe3450e45998b32 0x38a65238542943b)))) (q (q (q (w 0xb92715c417126d 0x1c4e0f788d90e26 0x1812390ca390e41 0x18b440c4a3997f6) (w 0x1ccc41b4bfb902a 0x5560fe81549c5b 0x20c2717c21d05e1 0x2f02718c1ad0b2e)) (q (w 0x1edc352868d0c56 0x2f0612687d28f6f 0xc9a719ccdd0df1 0x1bec187425584aa) (w 0x17762ee85bc861f 0x28e237dc30d1011 0x39c6494a398b2e 0x365e0ff8d969c6b))) (q (q (w 0x2f1a3edc2630fb5 0x2941224e3784e2 0x38e63568836814b 0x38ee416858b1061) (w 0xfa71ec2751471 0xfbc3f14387870e 0x38f271fc7810fb2 0x164c2b94e3d8d4a)) (q (w 0x390e14788329c83 0x1fc2722c6ab10f5 0x138c2994e47892a 0x11441c184c89c93) (w 0x2ce2725c67f0cfa 0x9dc3044b3989c6 0x902726c40d0b2e 0x1fb2727c1f304ba))))) (q (q (q (q (w 0x93c450429f853e 0x1924162867e9ca3 0x2c8272ac6a51ca7 0x33c44594e578c7a) (w 0x2a040d64cf19c0a 0x232c2fc4e598c7a 0x1f4c1fe88309cb7 0xa6014882e9cbb)) (q (w 0x26ee0d5821d1375 0x25b6176896d040d 0x397e2cb82770c09 0x1554730c5d91799) (w 0x368c25e85931642 0xa3c0d682cd1502 0x397a731c6a50c7a 0xc926fec6a51bfa))) (q (q (w 0x285445c4e5f9782 0x15dc2194a15916e 0x2b6e1278ada8867 0x1d9e56d876706e1) (w 0x399606c845b0201 0x268a733c4e30fd1 0xc3444c49a388b6 0x1f4448e4e699026)) (q (w 0x20a248ec81b1c7e 0x104c2844e6b8a4e 0x178466c84570c0e 0x1af2736c27117ee) (w 0xf2c26c84d301a6 0x1eda737c087010a 0x2674434880909ea 0x39ce14288b49ce3)))) (q (q (q (w 0x20da73acbcd1ca9 0x137c39346f18de2 0x387c7094e7789c2 0x39e62c586809c3f) (w 0x20bc29985d31981 0x173273dc9491062 0x1736344868d0756 0x6b273ecd310359)) (q (w 0x1a0273ece7d1376 0x39f434c4c6198c2 0xa3c4b64e7f9c0a 0x3a0e03980be9d03) (w 0x33c64b484bd19e1 0x1b3c3a983a509b1 0x2052742c4e1158a 0x1c40bb4e8789ca))) (q (q (w 0x3a2e07880089d13 0x2273fcbe11cfd 0x3a0c6c44e8d8066 0x19fa741c0090066) (w 0x2f3401d8d7d9afa 0x1cc6c4c6a51b12 0x3a3e07b82c502e2 0x19246c485050d2d)) (q (w 0x16543404e91858a 0x3a4e3528bcd0676 0x4e274ac5970d01 0x14146834e9781ee) (w 0x3a6e07b81749d33 0xe4a74ec0690179 0x15dc5c8404b8096 0x37ce6f98e6c8727)))))) (q (q (q (q (q (w 0x2fa70fc5d31c3d 0x1ae47284e6d80d2 0x79e0f3822e9ca3 0x1a940f081d30add) (w 0x3a7e5e58bda83c3 0x5445cd8c070305 0x6644cf4c0795c6 0x1bac0a5499f8d76)) (q (w 0x5641ce414b8d82 0x34e069814a8d83 0x267c54487591566 0xe3427186bb11a2) (w 0x52e41b8529104e 0x20bc603899f1005 0x20dc04280870296 0x1e42948313104e))) (q (q (w 0x20420a5c81b1046 0x278c26a46eb871a 0x14d424883e50796 0x1bac40444d58a66) (w 0xbc40a181511566 0x1d64386822f03ca 0x1aec46886f9133e 0x200a375c5290626)) (q (w 0x267c37589e3980e 0x79471946eb8626 0x1aec375817f05e2 0x20dc0a5881b0626) (w 0x1bae3528dce8297 0x19ea0a5c14b1045 0x17946df8bcd115a 0x18f44598d4f1cc6)))) (q (q (q (w 0x14c24cfcae30d4a 0xf3626e8469079a 0x301e56e8e611ca9 0x1f3a6dfc2cd130d) (w 0x24746e7c1990342 0x54467882b1133e 0x353c7318bf71c5e 0x206c18986bb15c6)) (q (w 0x1374459863d0a52 0x38bc731491d9c0a 0x22cc48e817f05de 0x66427284d4923b) (w 0x3a1a26ac6bb1022 0xe3426d84d9085e 0x13560a1815109aa 0x2f841df84bd0a11))) (q (q (w 0x26f40a88add1caa 0x5446df499f85e2 0x43c6038183035a 0x114409d4c0783f6) (w 0x26840d68509006a 0x1a5434b85db077e 0x56465980090c3a 0x3334147817d02a2)) (q (w 0x33c629482ed05e2 0xd42848c230275 0x16cc00481ad0d32 0x379c32286431cca) (w 0x1a940be82e91a9e 0x142667881fb0406 0x1a5434b85b31391 0xdc19d4d4f8d4a))))) (q (q (q (q (w 0x4e400483bf08a2 0x355c34a8697027a 0x5f40ac82a7155e 0xbb41788ccd137a) (w 0x13745f08294854f 0x20bc26a8a8905de 0x2a5c29488270d76 0x301c00444d59066)) (q (w 0x21c57184d50406 0x1c341178079010a 0x234437c87591232 0x1aec48e899f03ca) (w 0x14a441388290626 0x359c26c44d59036 0xf32603c14302a2 0x17040c186990206))) (q (q (w 0x79411785ad00f2 0x1c343c18c0705e2 0x1a8c3a787591232 0x209c1c688d10df2) (w 0x55c28443cd8a52 0x1d0c28a450982a2 0x8bc3e9882d0e16 0x2403c809119f6)) (q (w 0xbbc65f81830c3a 0x353c1018a230a12 0x20a43528cf103ca 0x278a284c529104e) (w 0x39ec117819900f2 0x794382870d1232 0x142415386f911a2 0x13544a483cd105e)))) (q (q (q (w 0x1aec4148529104e 0x52c411881b0626 0x13742978bb48297 0xf361f48e0a854f) (w 0x10b626c842d09ad 0x14c20a5c5270295 0x1e9c153866f0866 0x23443698a151232)) (q (w 0x1a941668e94854f 0xb14320867e8867 0x14262ea8af889ab 0xf8c2e08a790d9d) (w 0x1ed412386090c0a 0xbb2337c6bb0da6 0x18144e3821d1376 0x6b410e8bee8e17))) (q (q (w 0xbc439b8833051e 0x301c71d8a9705de 0x138c1c6866f1512 0x93c413882f106e) (w 0x1d643a182471a92 0xc4c35d852911a2 0x3a4a4ddcd1d1052 0x264473f8bd91b3a)) (q (w 0x1a943ec8dfd1be6 0x264473a81ac938f 0x26463f08dfd1be6 0x2a5c2d68df51511) (w 0x1a8c3c18833071a 0x79441889c71322 0x1aec4dd891d133e 0x93412782470626)))))))))) (q (q (q (q (q (w 0x52c411881b0a52 0x18ac1838b38923b 0xc7c51643078ee2 0x20d427187330cde) (w 0x1b4c3d388371292 0x347418987718d76 0x114422c813a9323 0x2b0c73b8c7a933f)) (q (w 0xa9c18f82b51172 0x91c4138949106a 0xc4c35d88d11232 0x14a4153c24f1062) (w 0x52c48e881b1322 0x1544183846c923b 0x18342d286bb0a96 0xbc436085bc860f))) (q (q (w 0x1b0629481fb0bae 0x1c9a337c4e30cdd 0x2e8c1f283e9091a 0xa5c4198db918f6) (w 0x15840d68307044e 0x165c1a286c10abe 0x142433785771c76 0x1ddc3e98827106e)) (q (w 0x234435187430e9e 0x93c12383130d76 0x14a468e824b049a 0x206c0a589911052) (w 0x387c68e4227923a 0x52c123881b044e 0x52e2938823123a 0x89e43185c310c9)))) (q (q (q (w 0xc4c35d81a11141 0x142644f8172860f 0x1edc2b0c1991005 0x1dde07c81408d83) (w 0x1efc3c7848b18c1 0x1ede1f786a50da6 0x219625e80f90279 0x302a48ec0f902f1)) (q (w 0x1184544499183de 0xac43db49bb95da 0x209c41b8c6709c6 0x52c29483130d76) (w 0x5f40b849c79036 0x9c45e380f910ca 0x534741486580e2 0x3a3c209817f029e))) (q (q (w 0x3a3409d44139b12 0x5c40be814f029a 0x278e5e384bd01f2 0x219433e84131c61) (w 0xc1c158862b0fa6 0x138c17d8c670d1a 0x1a944e388371062 0x206c18986d30f6a)) (q (w 0x22ea183c6bb0296 0x278a209c49107d2 0x2be46c4486580e2 0x1a3c71885c1058a) (w 0x138c33782fb10ca 0x93441b88310fa6 0x1ed41838247049e 0x206c18986bb0da6))))) (q (q (q (q (w 0x66440443078296 0x1c942b089168cdf 0x1aec189899d0df2 0x20240cc8e708ac3) (w 0xc4c36049178d76 0x104c37f46c18d76 0x3a140b3842b0646 0x20640a28c5f0332)) (q (w 0x92412589170d82 0x1bbc3ac87250ac2 0x267447b88d10df2 0x206c18986bb060e) (w 0x59e0a585291052 0x1cc473781e70d95 0xaec31a83e512c2 0x252441a8531079a))) (q (q (w 0x319c2718b390542 0x234448c875905f6 0x1aec18986f90e1a 0x14a40b38827106e) (w 0x34720f3c81b0296 0xc4c0b381e70ee2 0x6643e141679036 0x14a441341e78d76)) (q (w 0xc1e13888648543 0x6b43238e991d25 0x122c72a84330cfe 0x1a94158831b1172) (w 0x20c218dc3130d76 0x1aec158831b0f6e 0x2a5c5d5431b8626 0x3a6431588331602)))) (q (w 0x6b434a88b3105e 0x1c1416685c11376 0x14a43db83ef15b6 0x1b4c3c788d10e86) (w 0xc4c35d87c50f3e 0x827 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,516155),(6,3033022500816123363345640462213086264139325454),(7,747804643539526401888490962984),(20,139104126632042),(22,1892567),(23,2015439),(24,1080987069898670224),(30,954875282531164297),(33,1531967),(37,12175328513094859710491),(42,918845935957803149),(50,15717511525130361974661126),(51,102814673166478),(58,8117486221324723585168),(70,842269899086766219),(74,968388282986668167),(82,932341341542989959),(87,370240508544743051130977787889309098033158),(88,139104060186805),(90,941344690694856838),(101,7160007531152248079713206966419485),(105,3062420740409147867142),(118,386576056749472643801173466243810168381466),(122,815246101091344528),(126,102265051635847),(137,74357129229054504644845703),(143,673497714993779046120530518030),(145,9298086833846011830353),(165,4543811930510354952110716217729082),(169,842259452384067718),(170,102816082534539),(179,41875225679162010107607306607755247681),(180,1108019662846050418),(210,222104838832168),(219,614092617278932527195276755086),(224,313095504809186272934324138565507451306119),(228,136902151110825),(230,1842029975445053484),(240,1040455773703315625),(243,29319919406308679481688093),(263,8265100726655300206736),(265,309514329740854961845161033757),(275,8855491110951476633678),(276,16510623959),(278,53199082445646305766228104),(285,12550815891),(297,1842034374364004401),(298,792320313167227027617246085137),(299,16711688345),(319,1080969475564880016),(320,1121531561641844793),(321,1099011912291967123),(326,12550840467),(333,7504798598752878612143434870915144),(335,136349642924089),(336,1826894),(339,42041865958941492826543242228938448943),(351,9335137971074227364009),(361,869292046606278735),(363,136351858401432),(368,94904624722236330264117295),(373,102816216883354),(387,75264524606052029326106769),(389,98967926202513),(391,37478951172067865624117276),(392,41377110001486067257503549450413891616),(394,7600761199081552486428),(397,189339823199273614975140938850839046739795955799162927),(404,37783101309038718083112977),(409,179775788908616),(416,299615645461891771489036132384),(417,31133049962386081989083142),(420,100949106390483070995275783),(421,6937391252185562137352696987500616),(424,1085489569880154247),(425,8929264585249633525961),(440,12987016787981905813536),(441,16174817455),(451,1049431081818857606),(457,132506989699153),(470,136349576077401),(481,1135039063398908045),(486,871548477747684348347361648713),(502,3210107311030343884810),(521,1551071831648705917899960525315877362419520992666882277423),(522,132506252378321),(524,1085494517279621265),(529,70729023428980979902275750),(530,1053944579802652841),(534,856689267271199331277621903366),(537,9187564038827596390553),(539,968389932053233811),(540,74357904023837396048199827),(543,133055739748507),(546,921139219441970303187357696050),(547,1058448728716075162),(551,1135041812513841332),(566,1121530463943221474),(567,126449676312647),(569,122060355068103),(571,138553297805468),(575,74357129233564151586283658),(583,1824024375511933004),(587,62476251402708055010567876863376916520),(594,2535581007247054731934273276076046),(597,119311441690777),(618,9187586567820849619097),(632,1837537373954220104),(644,8006828266634064593036),(645,138553499295900),(646,106389641527148872540094481),(650,100949106403997718168330257),(672,1085491220020134095),(702,12953444497),(703,36573880323514957748928556),(706,79167052029977),(707,36271648864101102483046444),(708,891425031574052344718489616454),(710,9335137998565104918673),(716,1085495617529675945),(721,74962477695182193261084838),(741,37783101318056363772248104),(742,63140926257732844179407098236942032968),(743,37480722275684918531293224),(744,13429788193594314154028),(750,1058458625931321514),(753,9187564032779745624237),(755,1139544862251368620),(760,21270102383924464616588045829473239072),(776,940873120095320660024565923891),(778,139104530170069),(787,9003105606939358675099),(806,1117027414004564148),(819,911162559004888571988586995760),(822,122056999026823),(823,7600761173241754034209),(826,76473745654662473696542925),(827,139104932995265),(841,139104060121269),(847,136902151078056),(849,233105055793214),(862,213856219643910),(863,69521425946094037854437510),(865,6125540258811087567217190901202984),(866,220457719136328),(867,222652312666118),(868,224851335921670),(869,224853617901608),(870,309519165923712737481087778833),(871,38689205319407381120532512),(872,3547451),(873,227057741840446),(874,111225898316026438285582384),(875,3318031),(877,64684394240824845022716050),(879,3099395317540793450536),(880,3318037),(881,3186967),(883,3350807),(885,69823805015486530030190735),(887,3514653),(888,76165905664395645936861216),(891,218256548134952),(892,237503102304318),(893,7600761188634916823101),(894,3187015),(896,3186983),(897,3350823),(898,76468727491683501327499312),(899,32644945066125572801159182),(900,3481903),(901,76171255945349482056999088),(902,3547439),(903,3186995),(904,309519165923766777377276010522),(905,264937908971150433195214979086),(906,13892763783),(907,136347831410803),(908,11806479192865622130736),(910,309519165923789298674753200160),(911,124526480408516941180502096),(912,11843372707404541722672),(914,3547457),(915,222656742391880),(916,8744810635517526139046),(917,94905289007684416478355482),(918,106115288629401),(919,74357239909522246041436310),(920,224306009833544),(921,563003285641347104),(922,1008927826257715356),(923,12322906983028797079631),(924,3187019),(925,3023183),(926,1117015863091470423),(927,16711688373),(928,3481935),(929,3514703),(930,79170139185167),(931,3383639),(932,101716906614955),(933,3449175),(935,3514711),(936,3383643),(937,3416411),(940,3514715),(942,316950432973898964299625750557),(945,15100698766),(947,2596428236360868522527263526608928),(948,623996742093032377856596476104),(950,13208413754460270772294),(953,614092919658015431038439407794),(954,3449191),(955,7969952807728763314312),(956,55617229232785142051913864),(958,8265069165717538734161),(959,138553498763357),(960,1080977166776803345),(961,3481963),(962,1135030816055304348),(963,1058448728514674830),(964,16577781874),(966,63145348290971402350547985948245188637),(969,3088753),(970,16980344949),(971,8892375575410322546830),(972,9335133471323024957615),(973,569519521350402341061121892486),(974,1878064824006098994),(975,3449203),(978,792320313167227029267520159773),(980,316950433453554850310979813432),(981,9298172445126060310684),(982,7084252354570109820987),(983,1139534415682797768),(984,1053937981860438171),(985,176480206962750),(988,38690238436163497690366014),(990,4746653366775841286068112920764616),(991,4169401060405654708286),(992,3383659),(993,316941062212174279357734584349),(994,230906032537662),(995,316950433158366405036788400176),(996,38689869442724232757370942),(997,1085473625149415596),(1000,8855301942176215605295),(1005,96218610016391),(1010,9298248963432396005392),(1018,1117015867252736089),(1023,1080981022584717456),(1038,12322934001327489499206),(1040,91282532736386614472073230),(1070,7896134288640320413774),(1077,103371422682229364935557142),(1079,123709286916241),(1081,1135035757279961163),(1091,135804115370086),(1098,9298249016208954138736),(1103,14832836817),(1104,38689094508322055652769824),(1105,7084252339176946802713),(1106,96718234961208694821560337),(1107,1058473471284658290),(1108,123709286916303),(1109,12416393279),(1110,1067481219825541326),(1111,13872496542763753201752),(1112,83022926962826),(1113,139104933011692),(1114,4722789854223926706202),(1115,38690090862203211029659704),(1116,38689205319407381657403424),(1117,38689205319405182097276960),(1118,8855473062466563088465),(1119,36574286196931022201487422),(1120,14899699866),(1121,74962477695182193261347014),(1122,119311240405195),(1123,8191331766408306016398),(1124,8855446014478036377617),(1125,202868486029374),(1126,792320314938127972791786790944),(1127,1080949679992873053),(1128,235304079048766),(1129,8855139778499468304443),(1130,792729752087707787),(1131,12482781247),(1132,91277847263391892245962766),(1133,68457696234288978104637167672406442016),(1134,1094477525801844870),(1135,4206091864026900660242),(1136,132504104632497),(1137,1135043461982617785),(1138,109962371203209),(1139,96768768532615),(1140,1085496714558021771),(1141,102266997989522),(1142,139104596893867),(1143,37781330205425513064038426),(1144,15100723342),(1145,1139543212648366288),(1146,1139543212648317130),(1148,9187491964736656015496),(1149,1013431975909335193),(1150,842269349062525062),(1151,3121505),(1152,132506252411087),(1153,9298276032309361516649),(1154,122060220342414),(1155,10268893270),(1156,122056126701654),(1157,122059683651738),(1158,80273946492974),(1159,1013428123927216264),(1160,9597206574),(1161,869293695941574809),(1162,968384431072116872),(1164,3514721),(1165,2892097),(1166,990909026547212428),(1167,1085491220154351817),(1168,75264709168105747360973009),(1169,2892123),(1170,122056327938187),(1171,3416379),(1172,3121499),(1173,21269615559050743809766483858041471005),(1174,86322065850502),(1175,10537361542),(1176,139103322177743),(1177,1040449725382910154),(1178,139103322103961),(1179,139103322218696),(1180,139102986444973),(1181,1753183),(1182,1013431976714690713),(1183,1835103),(1184,3088727),(1185,96768768524427),(1186,12953444525),(1187,136353803935833),(1188,136354475982937),(1189,2892119),(1190,3416445),(1191,9187573042176412975271),(1192,869293696008708268),(1193,122059683479691),(1194,122059683750027),(1195,123705326796878),(1196,106114953126063),(1197,113811266068650),(1198,102814740267142),(1199,999901931412439118),(1200,213310893555784),(1201,122057535996043),(1202,122056126701715),(1203,122058341294227),(1204,1139547611231617208),(1205,999883239177895994),(1206,1053945129088696492),(1207,12550627462),(1208,1967626492090138453476072975892512),(1209,999901933358727307),(1210,105562713473087),(1211,7453326875124634099821),(1212,1139547611231699122),(1213,1062978720179241074),(1214,3383631),(1215,2892111),(1216,130304208887976),(1217,1013431426219999344),(1218,2842967),(1219,828755250638954631),(1220,9298280537558256320614),(1221,1139547611231748312),(1222,138555109933185),(1223,136355549806721),(1224,13355924648407215857711),(1225,9076883578782177681577),(1226,16644833409),(1227,15033958529),(1228,16174817453),(1229,8301989710653403234502),(1230,1134992872366907451),(1231,995412625906122888),(1232,121508115734677),(1233,134702188167317),(1234,1914089222441812010),(1235,9150670557827942449320),(1236,132505715417264),(1237,3481969),(1238,1085466478122492072),(1239,1135039063399211180),(1240,132503232192687),(1241,135806129217688),(1242,8523395675534191083655),(1243,76473708761179823231574216),(1244,792320313167227027617648738321),(1245,55497865237397086665982310392405811262),(1246,133053457793194),(1247,70730351734181270345859210),(1248,76473561182699992212930731),(1249,792727552393306248),(1250,1135037413930442924),(1252,9076897096180008984790),(1253,122060220350617),(1254,135804115697817),(1255,132505379938511),(1256,309520072064607570598071566368),(1257,8191322756459936202887),(1258,15200693644016407478328),(1259,118207634555014),(1260,1035929630933377194),(1261,102816753819802),(1262,40878689936665194671637539657418768410),(1263,16712130646),(1264,98967926169768),(1266,1121528814205796553),(1267,1117028512710705267),(1268,139104060317896),(1269,977373487780929670),(1270,6346387111169911554186),(1271,16577650802),(1272,16576823382),(1273,117657945956491),(1274,14056981996249687916592),(1275,135803042070695),(1276,8191291231259122057351),(1277,13651153631026661179442),(1278,8633913992245169733770),(1279,8191291231259390566534),(1280,129207784136843),(1281,129207784038539),(1282,113643749955255696299327544),(1283,1139543212648317098),(1284,1058448728581857422),(1285,135796196319257),(1286,1085463729074913426),(1287,14899568779),(1288,16712130787),(1289,1117027414004408500),(1291,96218677321870),(1292,1035924132972388494),(1293,8633913992245169840270),(1294,13355929156954645553199),(1295,3416427),(1296,9187586566722344992934),(1297,10268893322),(1298,1040450275608510671),(1299,4612109392530448465962),(1300,316947410622438425180424880170),(1301,8707921672960638042284),(1303,8006823787225169404044),(1304,13577871088677286715472),(1305,14020088508102268911676),(1306,1108019114164265138),(1307,9076811512392650924182),(1308,623997044508986222157462077609),(1309,121510599164104),(1310,8855301946026721869968),(1311,9150670557827942711496),(1312,134704738697416),(1313,123709622509772),(1314,9076766471994505019527),(1315,136904298930380),(1316,122057535963281),(1317,130304678682797),(1318,76171514222288910174322900),(1319,113643749955257344492765209),(1320,75264709168105197135397064),(1321,129204361674891),(1322,1914089222441615402),(1323,1053956125547159690),(1324,1080970025589129360),(1325,1687647),(1326,106115355795602),(1327,12550791307),(1328,1139531664957317292),(1329,136352395329688),(1330,122056327962763),(1331,1099002567986659442),(1332,9150598492536249622680),(1333,1121531563521540201),(1334,8191291231260732743815),(1335,1085496717980590253),(1336,123709958095049),(1337,1139543212648243404),(1338,7969898747490334834833),(1339,977398780709625990),(1341,139104396075228),(1342,114852565094406981989916701),(1343,123707608735891),(1344,1121531563521802409),(1345,1013431976714674321),(1346,37783396492988639521259576),(1347,4722789871817656352794),(1348,4722848418612812308542),(1349,563003285238792254),(1350,693282995252667918627511648273),(1351,16577749207),(1352,3099408829990284967942),(1353,1108012515953549478),(1354,96718677547956825762299933),(1355,14966218835),(1356,1085497268072095913),(1357,13356005721448725102666),(1358,7674741834561635860620),(1359,9187586552976301555849),(1360,1121528813870252208),(1361,1108009767241400434),(1362,138542827675707),(1363,1121530463204991160),(1364,123709622419609),(1365,62480206769714182103696266515259326489),(1366,8523206506205483950226),(1367,134702725243050),(1368,62871522110316104501043340),(1369,1558314197057093658),(1370,999913480378343563),(1371,1008891537675518010),(1372,38689205310397982976507930),(1373,1139539913509298381),(1374,8523413693780991524998),(1375,84672462856331),(1376,1121528814205984944),(1377,871548477747684348346489184288),(1378,228707009282110),(1379,8670987639222433071242),(1380,316950432568012044583183843357),(1381,8634076139976448901318),(1382,38689094494809606832078874),(1383,999913480378728583),(1384,9298240006267967209642),(1385,8191286724910916944007),(1386,132505111371945),(1387,999917874800918663),(1388,69521425946094587946287304),(1389,911162558709718153209076785199),(1390,139104932954293),(1391,62476312257366017395436919340032163912),(1392,102814740258959),(1393,102814606057614),(1394,1121523315976634537),(1395,37783212016548400826384464),(1396,74357498236005668575887560),(1397,1121530463808970968),(1398,12322906978080524984390),(1399,129758143275051),(1400,76473745663680668939780273),(1401,71032878418060948539039944),(1402,7707932217884106608949100592988220),(1403,316941969902780279295553617942),(1405,9150670557278186635437),(1406,74357461319992925412966534),(1407,3210107311030276784134),(1408,1062978719843991756),(1409,1139544312227045589),(1410,1085473625149415592),(1411,123709958037712),(1412,135804787269840),(1413,12550815901),(1414,9187573055923462799573),(1415,5030646720749015262805150339236008),(1416,98416425255046),(1417,1121529913046163637),(1418,1121528814205984976),(1419,15101264077),(1420,123705394077835),(1421,118207835979918),(1422,37782400143611082966302749),(1423,139104597450987),(1424,9076897096180008927444),(1425,1013431975707648145),(1426,1053937981860438159),(1427,4888645085047202400040100240490528),(1428,12765628835850359529498),(1429,26297199091960577104363526),(1430,1121524415823511724),(1431,71032878404550149320851595),(1432,1581105),(1433,130870942632534542473691168),(1434,38690238436155800303394845),(1435,16712098014),(1436,38690238436157450376167484),(1437,136902151184556),(1438,132505379938449),(1439,579425459811504063240736440520),(1440,9298240006267967611082),(1441,76171292834334579537576138),(1442,9298240006267967471818),(1443,80274080784518),(1444,9799082127),(1445,26297235985448174767718406),(1446,3210111814629904146450),(1447,9335137998015013961932),(1448,122055858200711),(1449,1040455773166624934),(1450,215426957192791447697619083270),(1451,1540294300385599558),(1452,37783101309060161110409278),(1453,111225787599529900205940815),(1454,616568497394396775895111680200),(1455,2596428235151315392007591835336736),(1456,13208337187768711700559),(1457,8117522254519789093004),(1458,9076798001593969664135),(1459,1062978719844114637),(1460,1108004270019068057),(1461,139103053611165),(1462,37783101250491923128770592),(1463,122055857233935),(1464,37480832969660159670714408),(1465,114852565094406983399596124),(1466,1094503917571096746),(1467,74357867130349248629604550),(1468,16174817425),(1469,132506990485703),(1470,132506990485680),(1471,1085495067505336465),(1472,1094504467595583690),(1473,9335160520411197169845),(1474,9335169526511208620205),(1475,222108463186019),(1476,2596457949339663019897467078934560),(1477,134702188298408),(1478,9076892583233458749586),(1479,1108012517094400166),(1480,132506990739537),(1481,8966180598543021744334),(1482,8523395679932774531207),(1483,9335137990867584409801),(1484,124524082079557739037982752),(1485,129205166907531),(1486,1085491220154384596),(1487,4612109392530448449568),(1488,9076843046387410387112),(1489,12618090917005236035663),(1490,13355929156955920621615),(1491,517282369436115811950656136786615233658940),(1492,132506252443863),(1494,9076888077435143856329),(1495,9335137998014946984137),(1496,76473487400253687496032457),(1497,65289816507438526236926088),(1498,626464155521392693811075334200),(1499,132504104665233),(1500,1040453574210543751),(1501,9076798002144061472903),(1502,14899429391),(1503,1139544862318362829),(1504,79169199677487),(1505,16711999710),(1506,9187523510829668040878),(1508,136903762043084),(1509,74357498236005668777279694),(1510,136903761952921),(1511,136902151110809),(1512,76171514222288910174363864),(1513,76171514222288910778302665),(1514,8892389116998885998797),(1515,139103993299117),(1516,136901614207129),(1517,75264524642109967832907950),(1518,792320315380849830561017430048),(1519,13893157003),(1520,139104932823221),(1521,76171514222288909100523721),(1522,38689906390261073732845630),(1523,1108012515214565475),(1524,76473745677192017913512105),(1525,5111783788617652277633345658716360),(1526,9335137998015416770772),(1528,16980541549),(1529,9187586567820447015093),(1530,6494033123002691993736),(1531,139104597450925),(1532,13892796561),(1533,9298248970029465772060),(1534,69521425959608685430431946),(1535,76473745677191467822153941),(1536,76473745677178271937659064),(1537,139104597401773),(1538,999895335081025678),(1540,900817241917956230),(1541,1630361895557521450),(1542,139103993299149),(1543,1139539913442230472),(1544,1121529362552316105),(1545,8191291231262544846987),(1546,76473708761182573084483798),(1547,14020088512500852293692),(1548,121510599155912),(1549,12953264273),(1550,9187586567821520969938),(1551,102266997989527),(1552,1085495067505270953),(1553,1117015867454570701),(1554,122060220252295),(1555,1094477525197996179),(1556,1013431976714690705),(1557,111528129662833257819537440),(1558,34156139369260888915304480),(1559,9187564043226314031272),(1560,133055471313042),(1561,134702590951592),(1562,139104395952333),(1563,1121523315305160857),(1564,76473708765688922161709228),(1565,1540294300385599510),(1566,96718677547955175890878481),(1567,1094477524124123270),(1568,16711688364),(1569,9335174032858675609781),(1570,76473745677193667248193745),(1571,1139547610023698649),(1572,1139547610023706832),(1573,139104530170037),(1574,38689094494810157191872538),(1575,8892375600151817486536),(1576,128655343083563),(1577,1121520016837714127),(1578,76171514204268461733347497),(1579,106114953126033),(1580,122059683446929),(1581,122060220375187),(1582,37783396502006285545832488),(1583,12765570287955020832797),(1585,10134544470),(1586,1108019663920054386),(1588,1013431425951080509),(1589,114852675792881974466011165),(1590,1094503917571219657),(1591,37783396483989687744757812),(1592,9187586561224450891945),(1593,96718677800160054565314592),(1594,1747432393037717551),(1595,123709890822301),(1596,96718788228419618550841369),(1597,1819489987075645487),(1598,78621591609390),(1599,38689205292380282576674842),(1600,1108019114164297941),(1601,102816283811987),(1602,810744151738237070),(1603,792729752825897095),(1604,1085463728873414798),(1605,129205167055002),(1606,1094503917571219669),(1607,72846377854976078946623630),(1608,1085463729074946190),(1609,119311374639250),(1610,1035924132972314758),(1611,8671005638774582501510),(1612,1108009767711449202),(1613,74357498236005666092597415),(1614,8634098642579275219111),(1615,16309215439),(1616,15838453789),(1617,1085463728604979342),(1618,9076843046387410395305),(1619,114912791191690),(1620,123707608768654),(1621,16577151118),(1622,116010960453811),(1623,106114684625049),(1624,9076897096180008698036),(1625,1058470171071824010),(1626,1139547611231772903),(1627,133603213615274),(1628,12953493657),(1629,16577118350),(1630,12953428113),(1631,133603213394067),(1632,16980475997),(1633,127008627212377),(1634,139102986313901),(1635,128108541042822),(1636,8892389116999019921579),(1637,1040428282691272873),(1638,12550750355),(1639,74962293182699961126068424),(1640,78622665482321),(1641,1121524415823773900),(1642,15503966322),(1643,11585118287070851620893),(1644,139104395952301),(1645,1121532112740901034),(1646,15975159617400802197518),(1647,609139647531816538974129930386),(1648,70730646787495461475434630),(1649,12323478996806791725070),(1650,102816082509963),(1651,67707557569739948162424879),(1652,14429937811),(1653,9076838535089524097190),(1654,128656552321179),(1655,31131758528153741401669642),(1657,1139544861177446556),(1658,684626314707345437),(1659,129204025663563),(1660,38689094494803559316799526),(1661,1108012517093924999),(1662,76171477328801312108085426),(1663,1013431426220679325),(1664,122055858233491),(1665,8302034751597546397896),(1666,2015327),(1667,139102986543277),(1668,1049465171377447046),(1669,1035947225669755014),(1670,139104597401805),(1671,1139547611231772898),(1672,9335169527061702672557),(1673,111225898279992691517685777),(1674,12886327359),(1675,8264843975289668640829),(1676,122058341326998),(1677,135804787294416),(1679,1117024664621293736),(1680,122057535987847),(1681,1062946274519146513),(1682,136349643120727),(1683,102815746834566),(1684,8486295003659353866374),(1685,102816149790890),(1686,102816149790893),(1687,12550750347),(1688,130304678707373),(1689,309520072064607570597802934301),(1690,1139547061408858292),(1691,842272098110234792),(1692,1013431426757615773),(1693,7464243684577268257338904820482096),(1694,11745247375),(1695,927847637990105169),(1696,9076892588182670459046),(1697,1085491220154228889),(1698,101716571013289),(1699,128104850071694),(1700,9298280541963685331113),(1701,74357498204473872100819033),(1702,121510397894802),(1703,76473561196237182595678379),(1704,6862977020473640075402),(1705,1139539913509134509),(1706,102816082665626),(1707,102816753819818),(1708,15100756118),(1709,9150287705671201398812),(1710,1085495068646342832),(1711,2015447),(1712,2040023),(1713,12886425663),(1714,1008908581582118970),(1715,10469777501),(1716,96768768688274),(1717,10336018518),(1718,1013431975707648148),(1719,1103511113872875695),(1720,810745251451175057),(1721,131955220553809),(1722,1990871),(1723,9150512881256066981969),(1724,129758144315435),(1725,14899699851),(1726,75264709041984614346195125),(1727,8302034753247417917647),(1728,1013431976379154636),(1729,68009899714159784504950952),(1730,7969822201690302128264),(1731,113259361722383),(1733,136353804386393),(1734,1008925627905581208),(1735,14429659278),(1736,122056059527303),(1737,15101321294),(1738,79172421296209),(1739,8670811983992216232071),(1740,279803768429039432424491483185),(1741,12618117945200002408470),(1743,9298240006267967250602),(1744,37783396492988639789695036),(1745,1139547611231748280),(1746,1523775),(1747,136905372475561),(1748,36573585135079581041541152),(1749,70729023428980979902038154),(1750,1630433370859986986),(1751,1085495067438088337),(1752,1909594969065898043),(1753,792320314938127972792055226400),(1754,76170591731916102886916241),(1755,132502896590993),(1756,100949106390486919353589774),(1757,309519165923775795572653817873),(1758,9335137998013805895825),(1760,15100756110),(1761,96217603448967),(1762,1824026575072108616),(1763,113812004118673),(1764,63145794043468081231188187460934246448),(1765,122057535996049),(1766,1058442681200525451),(1767,702640713217089569),(1768,999883239714857098),(1769,1121530463808970936),(1770,75264709163598848795730089),(1771,37783101309056862575353898),(1772,1085496716705767594),(1773,123709555335313),(1774,8302034751047857315985),(1775,1013431976445845649),(1776,1013431972486389905),(1777,111225898279992691517825041),(1778,86321931640974),(1779,9076892583233727119506),(1780,63145347830456800377844449368525332506),(1781,579425760714622238660811366566),(1782,9187586567820849717429),(1783,963885233048445062),(1784,1013431976446296209),(1786,16979435613),(1787,132504641470601),(1788,12765583799853414572061),(1789,96768768688143),(1790,76473745654664119742308497),(1791,1121528813467713756),(1792,990911229328597132),(1793,1013431976714248337),(1794,139104933011676),(1795,38689205319400782641233949),(1796,1085489020795486384),(1798,9187491980684138504349),(1799,1121520017173250205),(1800,9335174032310597722319),(1801,1139543212648169648),(1802,1085491220154384529),(1803,9187582054326020571321),(1804,609139950242958847791714320518),(1805,129206173704365),(1806,13651108587333000773682),(1807,139104396075184),(1808,139104396083376),(1809,1139547611231355037),(1810,227057741840443),(1811,76473302905777058850865296),(1812,1121520017173348556),(1813,1139534415615631505),(1814,1134960438317400096),(1818,119311374639259),(1819,1121528812594897041),(1820,16912490593),(1821,136904834941030),(1822,623997044324437721575413088425),(1823,1080977169931051089),(1824,9187586561222571794598),(1825,102816485367922),(1826,1080987064529297504),(1827,7084234324780115484736),(1828,106390195055573523063570464),(1829,616568497505045712391198146712),(1830,1121528812259319953),(1831,842269349196734606),(1832,34155622684767196247613472),(1833,9335174032858675585177),(1834,9335174020214291865753),(1835,76473745677193116821143764),(1836,76473745677193116149776556),(1837,38689795660254835611516976),(1838,131951059804241),(1839,792325151194808753520040599584),(1842,1103480875222524053),(1843,1134986277444886544),(1844,9298239962829606625341),(1845,1826902),(1846,7674552679528794251400),(1847,963221926115824780853767430159),(1849,6604510890821396422682),(1852,9187586566722344911032),(1854,1090001414502383784),(1856,8966171564952132108460),(1860,990887036314665105),(1861,707149264137044102),(1864,76473745573576235900149905),(1865,75264524606073472957218969),(1867,6789217056979600720008),(1868,139101979648157),(1869,990891434361176217),(1870,6493961058811382947976),(1871,41377211438325230011559924948060979374)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574520,get4 s2574520 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574520 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20c46fe83070359 0x6843e98e910826 0x1be4392831b064e 0xa2183c3130d76) (w 0x1aec2e08a1d15b6 0xc841588e928053 0x141420983071062 0x1a64324864709ba)) (q (w 0xa8440180290d2a 0x1be4392814b03ce 0x1a8c3c186d30f1e 0xc1e35d881b0626) (w 0x209c0148e211061 0x1e0c1838247049e 0x1aec36986a30f1e 0x14a40a5881b0626))) (q (q (w 0x14c2183c1671052 0x18ac26e86690726 0x1c1434a86991062 0x24644a488350052) (w 0x1b4c3d3878f11a2 0x1aec18986a30f06 0x59c18382a7104e 0xa60a5881b0a52)) (q (w 0x23aa0a5c4e31125 0x59e310862301d2 0x2ec2153c6a51961 0x149c01443078c8a) (w 0xc6e0a486c68053 0x3a7a014c0291055 0xc6a1c9c58b0d4a 0x190433e431b828e)))) (q (q (q (w 0xe4c25b8bda8827 0xa601488248727 0xd0e233834308d1 0x201a2b0c5c315cd) (w 0x177c58a462389ca 0x1bfe19680288d83 0x209a382c6771061 0x287c2a688231322)) (q (w 0x20cc417882d158a 0x1ede73e8d348ee3 0xb043db89950ee1 0xa437f82cb058e) (w 0x153460547b79036 0x21b6293886c90cb 0x15dc2bc870b1061 0x18b44de866b0432))) (q (q (w 0x1edc41a872d106e 0xac416587710582 0x1b4c3d380290dfe 0x124c436466b9036) (w 0x19ac444888b150a 0x1bfc15882cb0f6e 0x19ae41588330052 0x1edc3358e391055)) (q (w 0x5d407c864e8cd7 0x32e419682cb0d2e 0x37e426e81431006 0xe3454b8a8909b6) (w 0x2b143a98823104e 0x2a2a07cc029105e 0x209c41b838d152e 0x26f207cc0f9105e))))) (q (q (q (q (w 0xcb416382c113c2 0x20cc01480f9065e 0x1c1441a40f99056 0xa407c86b70d66) (w 0x26341c988988c9f 0x156432786ad0d6e 0x3e641580f90cd6 0xb041c9cb05065d)) (q (w 0x19ae196864f858e 0x26ec43347058052 0x38fc29884931122 0x6b449c826d09ba) (w 0x32e4196832f058e 0x1a8c3a086d30ebe 0x149c414870504ae 0x95c4c7470b8052))) (q (q (w 0x6ac2f347718cd6 0xa43b8870a8f6f 0x9bc74088e08e17 0x335c40b426f865e) (w 0x124c4238891113a 0x2b143af89270a62 0x149c414877f0da6 0x1c0548de48ee3)) (q (w 0x95c014486d800a 0x1adc35688989113 0x10f4226891c91d7 0x23de35282930c4a) (w 0x238c22d845702f1 0x9b410f886d11ee 0xcbc65c832d035a 0x10f4649877691c7)))) (q (q (q (w 0x116c22981408eef 0xa4c3bb86250ca6 0xb1c13981db10da 0x1a9465c832f11c6) (w 0x1dc460d8e3e8eef 0x3e440d80290eee 0x1c2c38288eb1112 0x1f2c48947718a4e)) (q (w 0x3e413780288eef 0x1cb419640f98ee2 0x1dfc4a4853084df 0x86471f82f102a2) (w 0x1b4c3af826f04da 0x23ac293832f04ae 0x1c2c07c87710052 0x6ac13e40f99056))) (q (q (w 0x10c6d2470b8352 0xa207cc0f90ee3 0x1d141e847cb865e 0x38fc3518741104e) (w 0x263c3b8881b1056 0xe2413682cb0e0a 0xb1c16081ad1c36 0x3e43e580290dfe)) (q (w 0x3e6163832c8053 0x2e92014c5290051 0x19142f346ff8a9a 0x392c34b47058356) (w 0x21b62e98a988f97 0x219e3f984a310cd 0xfc43f384a30f99 0x219e299853510ce)))))) (q (q (q (q (q (w 0x33d43f5819d0f9d 0x2004251889c9113 0x14cc271812291c7 0x138c47148f78a6e) (w 0x125443a491390ce 0x244c47b48759002 0x244e13981c891ef 0x204a48bc22710d1)) (q (w 0x3fa48ec7fd0326 0x3fe0b8817708b2 0x25a4640859b0991 0x112456f459b9b46) (w 0x263e0d58d10931b 0x22ea4c8c5d31455 0x1ac06049bb87de 0x133619c84cc80d7))) (q (q (w 0x27524e3c357090d 0x278e2bc89d58da6 0x2632463c357118d 0x22fc3d383f507f2) (w 0x15e43698da91172 0x8c23a8a76931b 0x2876110827c942b 0x232e12888cb1a25)) (q (w 0x15e41fe82510bf1 0x28b62bc8e5a9457 0x29e609184f50629 0x1ff63fe849510e1) (w 0x202a438c14f12a5 0x812405c7eb092a 0xe040204a0f941e 0x63254cc0bd0186)))) (q (q (q (w 0x5405a4adf813e 0x88e11183c2816b 0xa21e1c2af1cc9 0x14a41a840298a22) (w 0x1f4611287d086a3 0xb92171c00105c5 0x417342e58002 0x236600088d885cf)) (q (w 0x36e247dc52311f5 0x146c576451d8a3a 0x2bb62918e1495cf 0x30a257cc6b91bc5) (w 0x144c6fc4b058a42 0x2ec632b8dd49757 0x320a5e3c677131d 0x6ac07a4bdb81c2))) (q (q (w 0x2fbe0d48c5481eb 0x2b0a466c6b91199 0x1ac436a4ac38a2e 0x1c4e00087128dab) (w 0xf324dcc3131371 0x149446343cd8d66 0x28ae3588a2a918f 0x1292603c4f90d2d)) (q (w 0x456644a58002 0x24ae35d892a959b 0x3832410c0011041 0x1ab459c4c298a42) (w 0x31360008c4c9673 0x1f0a3c6c0010f19 0x69c69447c38002 0x318635688b898ab))))) (q (q (q (q (w 0x39ba633c6771c79 0x14641a14c818a36 0x320e3548d3a8687 0x29225d3c6b9174d) (w 0x19545f94cb18a46 0x233618988cc97e7 0xf32561c6b31585 0x146c59443cd8a2e)) (q (w 0xb8600082e08a2f 0x2f8a594c643180d 0x1ae456d4be386fa 0x24ae000892a95b7) (w 0x2ce23e3c6ab0f8d 0x1ae43b345138a26 0x10b628d842c8ecf 0x83a28dc3f107a1))) (q (q (w 0x7c66f420f866e 0x51463f4b3996ca 0x1f540ce87ee96cb 0x50c5de88d88fdf) (w 0x301e2e18878977b 0x31fe2a38b070995 0x2dca66bca690842 0x51440c49f593ea)) (q (w 0x2dce02b80a89033 0x337e27d8e010a85 0x21f4440877f1b41 0x2aa42a3487d90fe) (w 0x150c25d8b9c99e3 0x23c45b98d5899eb 0x344603c88f096e7 0x2ac2689c3f30a39)))) (q (q (q (w 0x237a517c547145e 0x22ba14cc2990862 0x20fa3c9c6d50f26 0xfa41ec83d0926) (w 0xff473348af9bee 0x34766ad880c9563 0x16f4694c23507b9 0x29f62778a7c9a77)) (q (w 0x151c2a282791c11 0x356e49b86989ab3 0x8f25f8cbf10da9 0x20f442344238846) (w 0x36261308330907b 0x13941b889230a2d 0x51428b4923828a 0x90410d8a989b3b))) (q (q (w 0x36fe15e83409b73 0x2b9a6eac19d0fad 0x5444604de387de 0x30ae61585f89be7) (w 0x4e26eacdd50fe1 0x1b2a4f5c13d13d6 0x1ecc4dc4df785ee 0x18460947b38626)) (q (w 0x37e62178e1c9827 0xcea12ac2bb04a9 0x263c4c849b7936e 0xce420089b69bfb) (w 0x382e15486969c03 0x383602f80570d7d 0x214441c86ff10ad 0x39c31446ff90a6))))))) (q (q (q (q (q (q (w 0x67c3e6485781ca 0x65c3eb4e158342 0x34da70ecdcf100e 0x3886121824503b2) (w 0x1cba59cc0051671 0x1aa21bca37086e 0xeec34c406b84e2 0x24fa397ca4304e3)) (q (w 0x28de49f84a71152 0x1f323d4c69d0f51 0x45c5a84e2f832a 0x6440cd87ce96a3) (w 0x38ce32e8d049c63 0x1f9444a8329111d 0x1ea2194cbfb0c5a 0x204440785c30af2))) (q (q (w 0xca44e8830d1cd2 0x11cc4cd43298d42 0x24fc2888547160e 0x45421c447394b6) (w 0x226427783288873 0x204c3f181951026 0x203e71787ea8f53 0x1f943f48d330f9d)) (q (w 0x45c240488f8d42 0x10da44ac51106b2 0x24ea21bc93f022a 0xc1cf447388e6) (w 0x274608787149337 0x24fc28884ad0a8d 0x1f9a239c93b08e6 0xc34519488f911e)))) (q (q (q (w 0x14441ac8bba97f7 0x200c39588229777 0x2be4418472b905e 0x27da699c8270fa6) (w 0x38be4fe8209034e 0x162c2b781d11a91 0x77c05a4e39985e 0x4446c7890f027a)) (q (w 0x243e239893f0a7e 0xf8c12c87211149 0x1ea444b472188e6 0x24fc52d840b0812) (w 0xca444847a988e6 0x9645af89030e42 0xa7c71887a9111e 0x10241f186a10d3a))) (q (q (w 0x11cc49f8a5b0816 0x28dc23943298236 0x24fc28885428d43 0x1ea620488308e43) (w 0x290c447cc770a85 0x24fc20183ff0a22 0x243c3f6489188e6 0x22a444884590652)) (q (w 0x1444350854309ba 0x1974239893f14b6 0x24fa194cd050cbe 0x11cc1ff8a431262) (w 0x296c194893f112f 0x24fc3d484728653 0x220c59889f48f53 0x13743d488871116))))) (q (q (q (q (w 0x1c84239865f07c6 0x35ec00448878d42 0x2534635884519d2 0x226c2e185f30f22) (w 0xf8c34e8511102a 0x33846e045f388e6 0x257234ec93f014e 0x29c34e8dc10ec6)) (q (w 0x1f942b0469d927e 0x158623983e30fd2 0x158412889f5106d 0x15e423983e30be6) (w 0x1ea42058887105e 0x225434e881b1122 0x1c8426e88a9089a 0x197419488250d42))) (q (q (w 0x24fc52d8d050cbe 0x24c2194c83508e6 0x296c1ff83291486 0xca649d8473127e) (w 0xca619486591a09 0x15863b1811911e1 0xca628c83291051 0x18922f9c6551379)) (q (w 0x1b34411469d8ee6 0x7240d646a18fa6 0x1c86719893a8d9b 0x1dce08b80a31635) (w 0x28941cc85571681 0x150c5dd844d0012 0x14444548a43086e 0x24fc20483ff0652)))) (q (q (q (w 0x275c0c5443788e6 0x2d0444a83d70732 0x14442a188a9089a 0x11cc49f84090652) (w 0x24fc23983ff1486 0x1c8452d8437151e 0x1c52194c5191052 0xaac08043d7822e)) (q (w 0x296a1ffc13b027e 0x20a449f8329112e 0x38c440743298a32 0x200c3888830886f) (w 0x21a2239c837105e 0xe6a288c8930a2e 0x514401439b8766 0x170c355875c8a33))) (q (q (w 0x201c429884b10b6 0x10e2388c32910aa 0x6843ec44398cba 0x1f82390c85f1096) (w 0x45ee475d8342 0x145c16f8a328f23 0x1e0c3ac87b50b5a 0x46d888d10da6)) (q (w 0x16b619485c30d56 0x1ea63f6819f1049 0x27723f2c91f18ed 0x201e19480011ce6) (w 0x141a114c65d0451 0x21e2283c335066e 0x1904575475d8eba 0x1fdc0cd87dc901f)))))) (q (q (q (q (q (w 0x369c0d648159c2a 0xac457a48458e7e 0x22465bc87d2910f 0x16b244ac3b9199d) (w 0x51440345ad871a 0x105c2a348078606 0x2d6c19e8be6912f 0x1f044d58ae70b52)) (q (w 0xfbc3da87bb12fa 0x1eee1c68a330b86 0x1f0651989290a2d 0x21ea44dc5271771) (w 0x50c0c348a5980e 0x243e1638d889207 0x24a665c8945035a 0x44a49dc38d1535))) (q (q (w 0x9ac20c411386aa 0x3c4086813a86ab 0x10660348008821b 0x1cd249fc5d316f9) (w 0x93c1904735866a 0x20546ea884e92bb 0x20c43588834902b 0x27d6256893693bb)) (q (w 0x204a337c66f1095 0x19bc3df88550332 0x2152337c3291172 0xa7c19348d391a6) (w 0x1bee37d8868946f 0x34da52dc3131b65 0x55461f4a9b851e 0x11c04080d295eb)))) (q (q (q (w 0x1d441e884d30a2e 0xfc429a875f12fa 0xbba040c329071a 0x321a069c2f11536) (w 0x149c4e54751837a 0x5540a98af49397 0x5561f7888c82a7 0x55254dc1bb1c81)) (q (w 0xca41ea83d3071a 0x2296452888082ab 0x23ae4758e451101 0x2bd6409819910f5) (w 0x2a1a52cca5914c5 0x27a451f4a878652 0x7645784b1b8ba6 0x24540b689cc95e3))) (q (q (w 0x31dc69c8352922b 0x11961948464939b 0x14ca29bc3290a6d 0xca426c45338652) (w 0x135e19484d689b3 0x14d2269c32909a5 0xca429845358652 0x11a619484688a63)) (q (w 0x119a235c32908d5 0xca426d44678652 0x236e19488da89b7 0xf4a1e8c32907a1) (w 0xca41e743d38652 0xf5619483d4879f 0x22e258ec3291639 0xca44b848b98652))))) (q (q (q (q (w 0x1436194850c92e3 0x1b4a542c3291509 0xca459a46d38652 0x22de19488b6966b) (w 0x1f1237cc3290df1 0xca456247c58652 0x234619488d0958b 0x2b32351c3290d45)) (q (w 0xca43c64acd8652 0xd2619483488f1b 0x32a188c3290621 0xca471240cb8652) (w 0xd2e194834a96b7 0x22ea5afc329173d 0xca451348bb8652 0x84e1948212944f))) (q (q (w 0x2d625bec32918bd 0xca45f24b598652 0x1f0e19487c2973f 0x1b3a495c3291255) (w 0xca445f46cf8652 0x2ee61948ce2917f 0x36823dcc3290f71 0xca445a4bbb8652)) (q (w 0x2f761948dba916b 0x36c25f2c3291b51 0xca46eb4be78652 0x30fe1948de8980f) (w 0x2db23e3c3290f8d 0xca44504b6d8652 0x317e1948e069143 0x3182514c3291451)))) (q (q (q (w 0xca467c4c618652 0x321e1948e4898d7 0x219a626c3291899 0xca447b48678652) (w 0x79e19481e691ef 0x2632667c3291ca1 0xca44f1498d8652 0x232e19488ca93c7)) (q (w 0x146a43ec32910f9 0xca44ea451b8652 0x2b261948ac893ab 0x1eca615c3291855) (w 0xca45c447b38652 0x26ee19489ba9713 0x28b22f8c3290be1 0xca45da4a2d8652))) (q (q (w 0x2ed63ac88d08653 0x181c56c83b50f79 0x19d452347bd8812 0x338e00e81c299c3) (w 0x33e641286af106d 0x6b2682c74f08d1 0x386c303480f901e 0xd142354d898bae)) (q (w 0x19ec2ca89369b43 0x36c632a8dec9b53 0x11aa59bcb371065 0xf4c4134db3885e) (w 0x375635588309b77 0x113a59cc01b1671 0x113e5758e79055a 0x127624e84a10e61)))))))) (q (q (q (q (q (q (q (w 0xf4a250c2ad059d 0x246c29b4dd7867a 0xb3c0ec8d5c9237 0x357615686770c8e) (w 0x15626f4c40f0d81 0x1d4411e8afd03ee 0x38242a34ded84ba 0x14d41d785f69c0f)) (q (w 0xebe1fa875f0f1e 0xfd61f284e10a69 0x8aa495c4e51255 0x191c575422b838e) (w 0x2c541108aa09c2b 0x246e48d89b89c4b 0x1b0a4e3c525138d 0x26a409d422b8456))) (q (q (w 0x234448c85308d87 0x31a718c6b30926 0x2fa719c13b113e 0x2e40bc416f82de) (w 0x390604e8c909c7b 0x39162a189a10275 0x2e9a724c4c1112d 0x1be436987250f6a)) (q (w 0x3946357800105f6 0x39b272dca651445 0x25345624e61811e 0x235600388d49cc7) (w 0x333a732c7250df1 0x7bc5664ccf8626 0x120432f8362959b 0x391c4274b6996d2)))) (q (q (q (w 0x26fe4df83e09c8f 0x366c3168941149d 0x7f46aa8c849283 0x321639d83d0949f) (w 0x356a736c42f150d 0x1a0249fc5d3127e 0x356e2cb867b1aba 0x356c29c853d19c1)) (q (w 0x163c4db453d8d4a 0xcd419c840f17aa 0x16662cc8bec936f 0x20c25eac42f09b5) (w 0x10ca5f6c8250d72 0x20d2219c53d0986 0x2f840d6453d8d6a 0x14ec4f2893699c3))) (q (q (w 0x1a446d4453b8d32 0x1a942198a4719c2 0x14f429d85df0bc2 0x1ae44188825132e) (w 0x2f2a219ccf9104a 0xe7229dc58b0cae 0x97c3cb46918766 0x279634981ac8f2f)) (q (w 0x81a29ec53d1049 0x864609839f1a52 0x1a0c0ec89e499c3 0x18042ff89cf0c8e) (w 0xc3cd49e58432 0x26f23cdc207164a 0x17ec4f44d299aae 0x165c6104d5b8d06))))) (q (q (q (q (w 0x177c2ca8b3e9843 0x384c3038aa10c12 0x2cfe1c48bd48b2b 0x1882610cc210d01) (w 0x266c5fe4d5d8caa 0x266e5658bc91a16 0x291a6d4c7590a2d 0x39be29e8997081e)) (q (w 0x84610b821105c9 0x30d2738c29f1049 0x291c29e4e7389fa 0x15344174e75932e) (w 0x39bc33a4e77905a 0x14f473a8cf909fa 0x151229ecbed132e 0x195472b4e6f90de))) (q (q (w 0x39d628085429caf 0x4ea73dc8970f5d 0x247c3d74e7d8202 0x14f45f689970f5f) (w 0x2c52219c43319f2 0x195c5ae453d882a 0x2b945f48558932f 0x2b962cb898b0cae)) (q (w 0x14f258ac65916ed 0x330429a453d9c2a 0x207c4dc87231232 0x1f6442f872104be) (w 0x38dc29e8ac107c6 0x212c0d685e11c4a 0x19245728e150866 0x195c73c82b115d6)))) (q (q (q (w 0x273c71281ac8a7b 0x385457286490a7a 0x1b4c5cc453d95d6 0x207e41088228e47) (w 0x135a410c529159d 0x17f434a49b9885e 0x1a9432c85950ce2 0x1c2440f4671805e)) (q (w 0x206c00486a3199a 0x25d4053809f0146 0x25d6123843300f2 0xf741cf8ab50311) (w 0x180c2ef8ce112ea 0x1a942ca867111e6 0x22ca017c02f0cb2 0x1b3a2cac98b0bf6))) (q (q (w 0x1bfc40f8ce71b9e 0x27c0518009199a 0x1be438683e300f2 0x17ee2198ac5143e) (w 0xe7c004815b15a5 0x38340c446718a52 0x1afa37fc5290006 0x1bfc1cf8671000a)) (q (w 0x248432c85fb1a52 0x2dac4f48d5b0b82 0x101468a881b1c22 0x14a420684090802) (w 0x16562ca8557140e 0x10144ad85ff13d1 0x174c4f445958b2a 0x74c4fb89be8bf7)))))) (q (q (q (q (q (w 0x27946ad82430dfe 0x1a9c05386591c22 0x19c620285fb0a52 0x2fdc49086590f35) (w 0x17ec3388e1113d2 0x101629484050b2a 0x10142cace110d2d 0x101426e8594880b)) (q (w 0x1eca017c53d005e 0xec458044058336 0x97c696453d8b72 0xbe01788268b2b) (w 0x39ea338cd570cfd 0xdd42b646bf8a46 0x17044f446ff95d2 0x24864d586a2903f))) (q (q (w 0x199a4adc2590bed 0x199e35187231356 0x15ba403c4ef100d 0x1a942d186eb1a8e) (w 0x1bae3a7846a8b47 0x1be23cec79d1589 0x2b540d649759666 0x24c01980c493cb)) (q (w 0x295652a86a293ef 0x33d2567c14d12c9 0xb42569cd4318ee 0x142256ac679055a) (w 0x163c30445098166 0x2407881729667 0xcdc1be8e7c96bb 0x7cc12d8d2a96ef)))) (q (q (q (w 0x104e16184129733 0x13225f4c01f06c1 0x12843404bed8052 0x1e0c35144a18cf6) (w 0x39e073843c97ef 0xa3c1778629146a 0x904671823c8c53 0x33865e68968946b)) (q (w 0x14d2671c5230051 0x392449b4ce787fa 0x22cc6944cf99c06 0x14da695c2190442) (w 0x139426c4d5b87de 0x383632485e69b9f 0xdd45f44e118356 0x6ec59982430ae2))) (q (q (w 0x1d0c4684be98b1e 0x39f629483de9cf7 0x174c3d84e7f8132 0x1ec63498d5713b6) (w 0xa0c1478d4d0d39 0x29561c68a549d03 0x1552073c44d01cd 0x2092741c2ed03fe)) (q (w 0xe3426d4d339a66 0x3a16413882f085e 0xc1c4704e879066 0x1a6449f89371306) (w 0x20dc41885d30d2a 0x181c05888e0860f 0x1aa441b86991306 0x265441a86b11062))))) (q (q (q (q (w 0x1ec4196493f8866 0x1f4c04187071046 0x238413482791036 0xe342f085c1048e) (w 0xddc68d4707865e 0x1c1c4138acb126e 0x265421986a51306 0x1aa441b85df105e)) (q (w 0x1c1e41a86b11062 0xcbc35285ff0a89 0x20d435888310e0e 0x17fe49f8433132a) (w 0x102449b8b971a35 0x17fc2e983070d32 0x20c435488370d4a 0x10cc4ca88350d62))) (q (q (w 0x17fe731868e860f 0x61a383c3b307b5 0x2814416493f9446 0x1cda502c8350d62) (w 0x1e9c55547379cf6 0xf9c3984aab8e36 0x195c41a4d1b87d6 0x1d241964e63905a)) (q (w 0x19dc41b4749865e 0x3a3635683071062 0x44ef83071171 0x1a944b781889d1f) (w 0x29c6554e91814e 0x18046a38d1e9d27 0x15c63528bc30ae2 0x1d6441b8cc109b1)))) (q (q (q (w 0x50c62688d105f6 0x208c412843303ca 0xc52b81ff0b6a 0x840528e930ee2) (w 0x1a9401183e10712 0x362c4f14cc1814e 0x20b41588835060e 0x15c4418832d0e7e)) (q (w 0x33042db826912b2 0x1dc405283e114ae 0x8401188e714da 0x29c3528117021e) (w 0x29c352818b0006 0x1ab427a86ce814b 0x32542b582448ae3 0x184717456b814e))) (q (q (w 0x1a941ef83dd0ad6 0x1744b145b7814e 0x29c352856b1c5e 0xe7a52bc0a51d22) (w 0x295c1f083b117be 0x3a4405386a50b6e 0x37c0c545b7814a 0xe640048e9314af)) (q (w 0x29c352856b07c2 0x295a2b5c5b7014a 0x80400480a70d4a 0x62405285b70ad6) (w 0x373a052c0a70d4a 0xbe4626456b828a 0x2ed474345b7828a 0x197c50083071052))))))) (q (q (q (q (q (q (w 0x28642b4865b0cae 0x23c40a1805d048a 0x29441180011b82 0x33922b4c7630012) (w 0x1d8c004856912de 0x23446508da88ad3 0x1e1c4178a550b82 0x294413843302b6)) (q (w 0x1dc40a180050006 0x8412281e51956 0x20da3b1c8030ad2 0x1e1c3cc882f0f8e) (w 0x34fc0ad88310ee2 0x91c3b1895904d2 0xc052802111ce 0x62c6558569000a))) (q (q (w 0x10cc45045698d4a 0x1d8e18b819505f2 0x17da50cc73f060d 0x1e3c5dc83d119ee) (w 0x286446886d30e86 0x34fc12d81ad1062 0x1d8c412826104d2 0x2944138247046a)) (q (w 0x25c3e980791006 0x27400481571046 0x28662b487710142 0x1d8c536c32f1049) (w 0x25c3e988030ee2 0x27400481571046 0x2f7e50c85690142 0x20da650c32f0865)))) (q (q (q (w 0x1e34418848b0f5e 0x277c4198d130f92 0x32ae3b886a50caa 0x33063d78e731485) (w 0x9645364ce58d4a 0x19863308ce51062 0xf8c3d78e090a89 0x27c4689851d1062)) (q (w 0x1d0c35286610c1a 0x1dc4413882d11a2 0x1704577882e8cc3 0x1a3c28b84d9189a) (w 0x198441b84ef0606 0x1d643da86d11956 0x234436986f90e86 0x1dc40a18827105a))) (q (q (w 0x2bbe3168b348cc3 0x15145388e270d31 0x1a947438b7d09ba 0x2ed459ac833085e) (w 0x20a42178aef106e 0x195c32f8833106a 0x32845ef86610cb6 0x55c41187711432)) (q (w 0x1e440180a50286 0x1f4c050809d0012 0x366a330c569012e 0x20d44198b35130a) (w 0x34144684985828a 0x20da59ac3451433 0x20cc4c2842f15de 0x209c59a882d0cb6))))) (q (q (q (q (w 0x40c18388350ee2 0x2ee24c2c6a5030e 0x17044688d230e86 0x79411a882f14aa) (w 0x261441182f3088e 0x29441383071b16 0x25c3e980791006 0x288c3f68b110ee2)) (q (w 0x1a940c381151052 0x28404e80090cc2 0xb4c65042f38ad2 0x1d04468851d0866) (w 0x209c3b8874d0e9e 0x20b41a28db3014a 0xbcc32a86571066 0x61c08181151052))) (q (q (w 0x1e405288270d4a 0x15a4050809d0012 0x2eec41a42d38cc2 0x9645af42f3948e) (w 0xbec17987e51062 0x13743b886a50336 0xbce280883709fe 0x72415889411069)) (q (w 0x6b41308ca10662 0xbcc412894501ea 0x372c3e98501106e 0x20a451187ed0206) (w 0x258c0048187022a 0xb4c35281890142 0xc1c6c58b3485e7 0x15a632d8655105a)))) (q (q (q (w 0x20a40ba82f31066 0x40c511811501ae 0x258c0c380a10012 0x29441386a50312) (w 0x35e41182d30ee2 0x398a179c5691051 0x10bc2358d9b068a 0x10cc620830688d7)) (q (w 0x20cc235874b0f8a 0x844148d5105e6 0x62c3f68103022e 0x53c49780a11a42) (w 0x29441386a501ae 0xb4c6f982d30ee2 0x9a441840d78d4a 0x20ac21986b71942))) (q (q (w 0x1d3c3b888d101ae 0x29441387ed08d6 0x10cc35b8e8c85a7 0x11ae497818685e7) (w 0x24bc40184e51cd9 0x258c49f45698286 0xbcc3528d210ad2 0x19863b880d71056)) (q (w 0x62c0c380a10ad1 0x1a9433082d30206 0x1dc406b882b05e6 0x208c0cb8c5e85a7) (w 0x25bc4018c7d0fa6 0x3484497818b1492 0x89435289090222 0x20a406b882b05e6)))))) (q (q (q (q (q (w 0x64c2728e8e8ad3 0x20ac2b487ed1416 0x454486456981ae 0x19863528189030e) (w 0x25bc40185691045 0x20a41128661125e 0x284612456985a6 0x20a435285690cc3)) (q (w 0x55c65f42d385a6 0x1da2b4c2d31066 0x16840608d19066a 0x240dc80170042) (w 0x9ac0fe82430c12 0x1f4c4188e4f1b6e 0xf8c63e83f107de 0x29441382250d4a))) (q (q (w 0x195432d80d71056 0x3062b482d31066 0x15a400480a11975 0x13946f988028ad3) (w 0x1d3617986a515ee 0x1d3408189730ad1 0x19544a4882b0d4a 0x20b41a280d70cba)) (q (w 0x29441388330cb6 0x30606082d313e2 0x441582f31669 0x19544a480c11046) (w 0x196c41680d70cba 0x27c405288271066 0x31f40c540a585a6 0x35c41582250d4a)))) (q (q (q (w 0x29222b4c0a50206 0x1d3605281030d4a 0x24ba484c0011175 0x61c0c588030142) (w 0x1d343e98909032e 0x208c05281030ad2 0x197432a89490182 0x20ac17982d31066)) (q (w 0x17fa052c6a501ae 0xfec4b040c185f6 0xddc60c40d787ee 0x16ba169c3dd07be) (w 0x195c73c42f397ee 0x17fe10182f08ad3 0x332a32ec6ab11a1 0x1e6438546ab84ca))) (q (q (w 0x16cc176470b865e 0x186c30f85550d2a 0x264482461f8cb6 0x13c03b474d8a4a) (w 0x17da482c0c5018e 0x7744794909990a 0x6e411f490d9c26 0x250632f89c6847f)) (q (w 0xbc419689db0e91 0x7443c3497382a2 0x28ea4c2c1ff0482 0x271e09c813d070a) (w 0x282e25d84c1181d 0x382251dc2031a5d 0xfbc3e34aef913e 0x14f64d7853c95ef))))) (q (q (q (q (w 0x38a24d7c4950f99 0x36ca5efcc771646 0xedc02a4bf7868a 0x24c46298c4880ab) (w 0x213661d884c876f 0x2092612c4fd1a0d 0x10cc4688c418626 0x32163fe887a98bf)) (q (w 0x213a655c4e50d9d 0x1df443d4cbb9a2e 0x14841db477d9c7e 0x1f3e18687ce876f) (w 0x2722672c1ff0b75 0xfbc44c49c98d4a 0x32141f7885c9a0b 0x374c25e82ce9a0f))) (q (q (w 0x6ac71b863f161a 0xfcc1e94b0d834e 0x364c4548e0e9a2f 0xdb42c34d1f904e) (w 0x26a420a84c89a47 0x374c2b48aa108a6 0x34be24a8c3a88a7 0x9040f98b3b0655)) (q (w 0x14a452b890a9677 0x309c4194a57814e 0x34fe05286a6984f 0x11d46854d518a52) (w 0xf841d883de88eb 0x15145cb893687bf 0x26f25cbc4091262 0x6f45c74d0b8356)))) (q (q (q (w 0x36ce24985329b27 0x6326e5c26b0c11 0x195c6384dcf8146 0x10e6293843898e3) (w 0x357254dc6571535 0x19dc0174d5d8c7a 0x242e294890a805f 0x1e424e4cd751391)) (q (w 0x1ae452d47918d5e 0x225e29188968d73 0x151252dc52915bd 0x7d47204adf8a02) (w 0x384e2918a709c13 0x321a673c6b719cd 0x14a46e74c878d5a 0x356e35b8d5a9b9f))) (q (q (w 0x113a089c3350225 0x1adc1d7444f8cae 0x18a63528628875f 0x9523d2c0010f49) (w 0x292c67242558d6a 0x2e5e2908b969497 0x79a633c2c918cd 0x1adc61541e78002)) (q (w 0x2e263568b889857 0x39ba44ac3351129 0x43b14ce58a46 0x360628f8d808ec7) (w 0x1ec2060c0010181 0xe045bb47b18356 0x1ab63568ac896ef 0x38e2516c6b11459))))))))) (q (q (q (q (q (q (q (q (w 0x4445b44e278cae 0x293e0ac8a4e96d3 0x2fa2189c3131cbd 0x19542cd4be984ca) (w 0x17c635d85f08b37 0x19ba35dc1a71b71 0x1ad4194466f8866 0x26429483dc8653)) (q (w 0x10cc19243dd8816 0x8c23a4325862e 0x1ad62918e7488eb 0x104a56fc52315bd) (w 0x69c63344138caa 0x278e35889e298cf 0x26ea060c6af0181 0x149c5b446af8d6e))) (q (q (w 0x2da62918dde9377 0x1aea527c09d149d 0x14fc39746bb84ba 0x1cbe27187ba8a7f) (w 0x27123ddc5210f79 0x1ef65608aa1161a 0x8fa2c9c5930aa9 0x187c312423f8142)) (q (w 0xbbc34b862701ce 0x1a5c1df88b281cf 0x187e31e85910676 0x11fa313c1b90011) (w 0x33ec1ab8003118e 0x204a23fcabd16a6 0x2032463c80d0d5e 0x201e440883f100e)))) (q (q (q (w 0x20fa4e2ce7b1a25 0x29e445c4b0d9176 0x307c3124a799176 0x307e24a87328c4b) (w 0x14dc29a84e310e9 0x382c0d64db988be 0x6b42c78ca49c53 0x329c2de4a6f94de)) (q (w 0x7dc474825f0c0e 0x17ac58048e98bae 0x280c6cf82408bd7 0x20bc6f188309407) (w 0x7746654de3904e 0x34c434c4e2f994a 0x6b40fb8a349a63 0x280e5018cb29c73))) (q (q (w 0x217c43c88a514a9 0xe341e848a591d6 0x1a64518832a91d7 0x34c669881ac9463) (w 0x37aa71fc4e310d1 0x37ae0d38555193a 0x390600b80150485 0x2674402830d1091)) (q (w 0xf2e1e584d8933b 0x245a72fc34508c9 0x245e2fc85f507de 0x16fe2dc89810b7d) (w 0x102c1ee8d031bb5 0x313a681c5290f0a 0x20b2627c451113e 0x6543ee4ddb9cbe))))) (q (q (q (q (w 0x387670e880d109e 0x398e42a83ef1095 0x9a737c64108d9 0x4ea013c10f0142) (w 0x1b5441a4e798066 0x13c2743c831105a 0xfa6299853707d2 0xcea076c36b01d9)) (q (w 0x5021b5cb6b186a 0x105c5ef44f188b2 0xcc5fa4bdf9c1e 0x290c6ee40938126) (w 0x29426eecb231b02 0x1cec2fc4a518caa 0x281239dc5790a3a 0x3a36158872d1b16))) (q (q (w 0x167a70bce170d35 0x26fa300c37f0c02 0x13e46694e8f8006 0x3a466628cd389fa) (w 0x1804749c5230a8d 0x20ca748c1a71d22 0x3a7e1108e959166 0x1e7c309854b1741)) (q (w 0x184e2178b7d0eaa 0x20c43e980831a25 0x2df43ab8741105a 0xedc4138613085e) (w 0x206c33d862b1006 0x184c33986948c27 0x331428084dd034e 0x9b433b82211d22)))) (q (q (q (w 0x184e74f832d04b6 0x6442a3886f0f99 0x209417c87631142 0x140425086a51006) (w 0x19ce219800109f2 0x1a942a383810675 0xc823aac6811766 0x91c3aa82b11cca)) (q (w 0x13f427c85010356 0xbe40008e91198a 0x3a443398433104a 0x200c12381a7198a) (w 0x184e3098cc50a02 0x88445982191a15 0x184e41486131046 0x2c5449b83750a8d))) (q (q (w 0x88445986130a3e 0x145a27cccc509f2 0x148c2a14613976a 0x1c146a782ec8ce7) (w 0xaac09d4755851e 0xf44824757827e 0x18f4540403d84e6 0x241624c8aaa8ec7)) (q (w 0x1662540c1ef1899 0x20c22ccc5d31606 0xfcc4ad4b158d72 0x2df612785f692b7) (w 0x1a5a1a9ca4306a5 0x139418a4ba1855a 0x2f4a5dac8b91176 0xa3c3a44bd38c1a)))))) (q (q (q (q (q (w 0x2bca662c2ef05e2 0x2bce25c84bf0cae 0x344e56083bb1541 0x18526a7c55310ad) (w 0x59c33f45038a06 0x64440641678caa 0x399624988ba8c2b 0x91464a80251d1d)) (q (w 0x1512012c529014e 0x1d0c1ea4e8f98ee 0x350632d8d409d23 0x2d3a74fc8dd088d) (w 0x30ba5a7c5d316ce 0x28865108ac103a2 0x7225b3c2570fd9 0x2bc665b81ad15e2))) (q (q (w 0x33844b48a471c95 0xe1a670c63d0caa 0x31b419d438783c6 0x17ec4794c6d991a) (w 0x32362718e308bf7 0x392e048810f0309 0x22ea750c06902ed 0x17e2751c3f1033a)) (q (w 0xe0c4804ea59242 0x1f822cec59d0b42 0x5c22d0c7df1bf2 0x6c4fc40b98172) (w 0x1f5c28688548fc3 0x93c615450d909e 0xe6460985bc93f3 0x1b460980629857)))) (q (q (q (w 0x1b60478ab5072e 0x151c70183c11551 0xe5e2918cf8811f 0x2d7c36785ef0181) (w 0x2ad63ac84d88bdf 0x28f2609c24f0e45 0x199c5f24a3d8352 0x199e12783171882)) (q (w 0x6da67cc5d70b79 0x2b420dbccfb037a 0x22c0c24a4b9496 0xf7c19d4cfb829e) (w 0x3a9e25785469bf3 0x18fc24186250cfd 0x81221ac527086a 0x17546c486071a76))) (q (q (w 0x8162008dd9072a 0x37e22cbc5971841 0x153c5cf462586ae 0x1b1c548876f0c66) (w 0x2bf21c7c38f071a 0x91401181fd13ae 0x285425041fd8aea 0x10c46b454f8ada)) (q (w 0x3f40c14633904a 0x56a07ec0a1021e 0x154c32d8d4f1402 0x235e2938c5a8cb7) (w 0x184e43c861310bd 0x22490c9211905 0x2d4453288d791ae 0x28560ff8a4a93af))))) (q (q (q (q (w 0x291a525c6a91591 0x1d22564c5431506 0xae43914c218e7e 0x128c48d4c5b8496) (w 0x151248dc19f057a 0x1bbc0764c839c0e 0x2344356857112ea 0xeac2e74d3b89ea)) (q (w 0x173e0a789628757 0x86010801b0f0d 0x7fc6ab8aaf0cf9 0xfbc2b849638d4a) (w 0x2abe290893c8ae3 0x353e29082d30a8d 0x75e0d381d70845 0x11726c4c1f31a15))) (q (q (w 0x133c1e7445d8c96 0x1aac2c78cc89bb3 0x162c37f458f97d2 0x9942c746ab9c4a) (w 0x32ae0cc8caa8b1f 0x365a645c1511915 0x2bbc3f24d97837a 0xaf424c83288fcb)) (q (w 0x10cc33289748933 0x57c60b4df9862e 0xc0c5dd415f82c2 0x75e0eb860882c3) (w 0x262a573ce7b15cd 0x2fc2669ce0519a6 0x221c3c84bf18632 0x2eb4210488785f6)))) (q (q (q (w 0x381e1dc86590a3e 0x39640b38c030aa9 0x334e6d88cd30c7a 0x22b64568c8f1601) (w 0x22b64568cc915d1 0x1cf2580c8e5018a 0x20ca664c48b0942 0x24bc0c14d419a82)) (q (w 0x14bc23184d69b63 0x137c270896088c7 0x37666ec853089af 0x270272cc14f1d41) (w 0x96c0d68cb70c8a 0x2706197826904c2 0x9a413087990359 0x1e664e08d89065e))) (q (q (w 0x1ade41886b71055 0x27060d587491a15 0xcb41978d2b14c5 0x43c5bb4cb78356) (w 0x33c40ab88dd126e 0x33143a48cb705da 0x30944b989391af6 0x2dde4e081ab0a46)) (q (w 0x190c2638ad711b9 0x268417686950e6a 0x33143a482cb0442 0x24e4196832f1af6) (w 0xa44e081ab12e6 0x237665b8b770f32 0x32d468785b315e1 0x237431e88b30bce))))))) (q (q (q (q (q (q (w 0x308417648b38cee 0x26863a489bc92e7 0x25cc4d082a50659 0x195c2b749739166) (w 0x191414780e68adf 0x30e415485e681cf 0x14a462c49a192da 0x298c3d8870a9383)) (q (w 0x1acc29b470b865a 0x25cc3cc870a8d67 0x1ac426e8e6c8e17 0x20c441981430d2e) (w 0x2de407389db055a 0x20a4021832d14c6 0x9bc3858973106a 0x105470740e791ba))) (q (q (w 0x148c66046b189f6 0x1e666ea88368e17 0x1aa641a86a9106d 0x10cc3d8c9991089) (w 0x237633b8994908b 0x148c33b83070d4d 0x130c51743078866 0x1aa24b9cdf110de)) (q (w 0x147441446a9908a 0xc1e18386a8908b 0xc1c21988dd0d51 0x1aa65e3896c860f) (w 0x277246ec42f09a5 0x326c2b74995860e 0x311c27c49dd8cae 0x76450e827d1c2e)))) (q (q (q (w 0x38ac56444f98a46 0xcb250ec5231892 0x1adc50e8ca109f2 0x265418382250866) (w 0xb8a27cc3070f32 0x24da171c2fd050e 0xbf62918a7b175e 0x1202517cb931065)) (q (w 0x20ca240c4850d4a 0x29440d44858c36 0x1ada27cc4f90c37 0x19dc27c86a70a46) (w 0x206a219c433132a 0xc1c3cc44f986e6 0x8c4df43078866 0x15840c581590042))) (q (q (w 0x1e1466b80a71216 0x99c19681ad0586 0x86291826104b6 0x20dc41a89211061) (w 0x31fc1f18d830886 0xa5c19682c30f0a 0x91c29181a90356 0xc1c021811b0042)) (q (w 0x209c62b87448043 0xb542f986a68087 0x8429181d90236 0x8416a8c2102ba) (w 0xcb40ec811b02ba 0x2a1c3da86108043 0x10ce18386d3116a 0x13522b0ce25101d))))) (q (q (q (q (w 0xc7c4ea44d58caa 0x1e3c2c083eb0bf2 0x372218fc3070da6 0xc8415a82bb0b96) (w 0x94e3988253060e 0x38122e5c1f71405 0xb3a2f9c63d1392 0x17946968ce10052)) (q (w 0x6b434b86950442 0xb3e29185271166 0x184629580290fd9 0x64c40181511989) (w 0x14ac01487a90c22 0x1f6c72781ac8c23 0x67c0ce80090fae 0x1ade3f68a4f1a7a))) (q (q (w 0x1b364ac89450d99 0x2e644a846b78d6e 0x35c470e4745979e 0xba40a88241142e) (w 0xba6295810f0306 0x34f41748a4f0011 0x184414886b70e8a 0x5444c3428f851e)) (q (w 0x914710818313c2 0x240de810f0486 0x8ec6f38d3d0aaa 0x1a941478527149e) (w 0x149c1418c928477 0x8ec3208bf309aa 0x25c1338b3a8477 0x8ec3d48b0b1112)))) (q (q (q (w 0xa43d4423b851e 0x32f44b642838a56 0x14ac0148b0b1112 0x8ee147823b0506) (w 0x1292141c2c90659 0x20bc41b88310086 0x1fbc3be832f048e 0xa0c0d68cbd1332)) (q (w 0x14ac01485290e7e 0xa43d4823b1036 0x1cfc36642838a56 0x26c2147c2830f52) (w 0x15546e98ac1058a 0x1f8c31585c10c42 0xbec28980c10852 0x1fa47338a890b5a))) (q (q (w 0x6843ae87210faa 0xa3c141852b062e 0x8ec3528da50a52 0x11842984291860e) (w 0x1b4c5458ae70ebe 0x1f5c1c684e307e2 0x14ac390885310b6 0x96c34f42e9860e)) (q (w 0xa441748bcf121e 0x149c41485291b4a 0xa4614782830476 0x6b2174c267179d) (w 0x1296320863f1c6e 0x59c214848b08cd 0x1f143a584a50c42 0x1a943de8d490aaa)))))) (q (q (q (q (q (w 0x16b442a4167860e 0x20e4425816709c6 0x59e6b1885310b6 0x210441d8af71085) (w 0x50c6da44a59092 0x135407b8517097a 0x21540d68af509c6 0x302289c52b15ee)) (q (w 0x144c113884b1c7e 0x9ac252825d04c6 0xba46b18529048e 0x8ec141828f0522) (w 0x190453589168183 0x1a940d68899058a 0x122c26a4227860e 0x52c0d6888d0f7e))) (q (q (w 0x1d4c060451390c6 0x2b143c782270a26 0x9ac131825d0da6 0xa441748d63048e) (w 0x14a411d8283051e 0x152c6f340c1860e 0x200c1428de51816 0x20dc4118827144e)) (q (w 0x20a40b38199105e 0x9040f286a50a4e 0x3043518783012e 0xa441748d630a52) (w 0xc1c11d8283051e 0x1dfc231853082cf 0x30c72083e3125e 0x2354104821b017a)))) (q (q (q (w 0x59c08181830286 0x1b4c468875f0eb2 0x358c04b80c10482 0xa0c147829105d2) (w 0x149c414852b0476 0x1c4441c40c1860e 0x89e183895c82cf 0x265c56085d70ab1)) (q (w 0xa3e1838ea48507 0x2e7a148c21f16c5 0xba6183842f0c5a 0xc1c27585c90f71) (w 0x144e5a683d088c7 0x10a16bc2d71d19 0x154c73745ad8356 0x20ac27a87be8b93))) (q (q (w 0x209c4188803106e 0x184632a88328baf 0x20ca310c6411065 0x154c41946418c8a) (w 0x191630686508aa7 0x20ca2acc60d0ab1 0xc1c193461d8c3a 0xc861838320864f)) (q (w 0x14da14ac60d0529 0xc1c2994537860e 0x18f631e88328a67 0x19a2321c6431065) (w 0x183421d4651860e 0x110630684408877 0x1a222fbc3070bed 0xc1c3474655860e))))) (q (q (q (q (w 0x17d618385f48cd3 0x14d2344c3070d15 0xc1c2984535860e 0x1a2e183868c8a63) (w 0xc8a31fc63f1065 0xc1c2fc4323860e 0x1a364a788328bf3 0x284a2abc60d0aad)) (q (w 0x1834526468f8c1a 0x1ade18388b88d3f 0x2ae2366cb031065 0x2ca44194745860e) (w 0x1b4e18386d28ebb 0x1be23ccc307116d 0xc1c3e246f9860e 0x1ee61838ac48f53))) (q (q (w 0x1a8a3dec30711a1 0xc1c54446a3860e 0x1e36183878c8f8b 0x2f8a3ebcb811065) (w 0x18345d647ef8c1a 0x214e5908832901f 0x32a3e4c3070f91 0xc1c5ad40cb860e)) (q (w 0x22263068c1090c7 0x20ca459c30718f1 0xc1c45d446d88da 0x22e65a18832916f) (w 0x20ca45dc60d17d5 0x18345e848d19626 0x1936306864c929f 0x20ca21fc60d087d)))) (q (q (q (w 0xc1c5cf4951997e 0x25764bc883292b3 0x1f0a4bcccfd1065 0xc1c36747c3860e) (w 0x261e306898e8d9f 0x30e24c7c60d1a69 0x18345f749958c1a 0x280e64f8832932f)) (q (w 0x20ca509cda31065 0x2e344194a2797e6 0x22d618388b4949b 0x30fa535cb831065) (w 0xc1c4504a89860e 0x2ae670288329143 0x20ca4b4c9691065 0x379c4194ac59c46))) (q (q (w 0x2bc665a883295af 0x28a257acb751065 0x2ec44194a29860e 0x2c0e1838c6a95ef) (w 0x31322e6c3070b99 0xc1c4334b13860e 0x26f630689bc90cf 0x2632153c2a71065)) (q (w 0xc1c465498d860e 0x21f6306887c9197 0x23da590c30716c9 0x166c41948f7860e) (w 0x275618389d48b37 0x37f23d9c3070f65 0x183459c4b298c1a 0x215e42b88329673)))))))) (q (q (q (q (q (q (q (w 0x28da59dcd751065 0x34c4194a37860e 0x2a1e1838a8681a7 0x20221cc4391065) (w 0x18342274081860e 0xfd618383f4889f 0x34a25a1c3071cd9 0xc1c3914b4d8c1a)) (q (w 0x2d6e72b88328e47 0x20ca5b2cd5d1065 0x262c419469d8d3a 0x101618384049317) (w 0x20ca5bac60d1bd9 0x18a441942298452 0x1e9618387a48c53 0x2cd2189c3070625))) (q (q (w 0xc1c4844b35860e 0x104e20988329213 0x20ca179c30705e5 0xc1c52a4b779d02) (w 0x1cde183873694ab 0x28625c0c3071b65 0xc1c6dc4a19860e 0x27264e488329707)) (q (w 0x30c230fc61f1065 0x201c4194b8d8c1a 0xc1c53c4807860e 0x2c361838b0c94f3) (w 0x27123cec3070f39 0x307441949c5860e 0x1d563aa88329727 0x20ca5cfc3071769)))) (q (q (q (w 0x1664419415382a6 0xd4e30683528b33 0x16da5d6cc4b1065 0xc1c4ba45b7860e) (w 0x1cee183873a92eb 0x2b324adc30712b5 0x1d8c4194acd860e 0xfa618383e88ec7)) (q (w 0x20ca48bc307122d 0xc1c5184a5194a2 0x140e28188329463 0x20ca5d8c30718b5) (w 0xc1c5404bb599c2 0x2f1e63688329503 0x246a32dc65b1065 0xc1c309491b860e))) (q (q (w 0x2f461838c128c27 0x199a2f7c3070bdd 0xc1c4904667860e 0x10d621a88329243) (w 0x2df25f1ce9f1065 0xc1c1c74b7d860e 0x2fae1838ea2871f 0x36225f7c3071a75)) (q (w 0xc1c6554bf38c1a 0x273630689cc9817 0x20ca608c3071cc9 0xc1c5734c139c32) (w 0x221e183888695cf 0x20ca60ec60d1c0d 0xc1c73d4c3199a6 0xc1e1838dd89873))))) (q (q (q (q (w 0x1aa24d0c60d1341 0x1c1441946a98c1a 0x15862b088328e0b 0x20ca26ac4d51065) (w 0xb3c41945f38be6 0x8ee11d8832859f 0xa0a060c0c11065 0x172441942838c1a)) (q (w 0x183646988428b93 0x121a419c1f71715 0x1e3440348d38a4e 0x1d4c493883f02ba) (w 0x22043b887b9129a 0x1e4e3c98830900f 0x357a61fc4e510fd 0x1dc443e4c47814a))) (q (q (w 0x238e471888090fb 0x1dc42778da90f79 0x312e2e086689893 0x21cc3f4851b1101) (w 0x1d7c286451b90d2 0x209a286c6d31142 0x2a2417240818102 0x21ce0a284ef0606)) (q (w 0x2a26001809d192d 0x294a626c29f0e45 0x90262cc5590ace 0x327456b4c5b955a) (w 0x37d43e24ad78526 0x14a454b882714aa 0x31ae417877103ca 0x1536351854d1349)))) (q (q (q (w 0x209c71d8c2d1055 0x20bc52a8826934b 0x2c84065853494ab 0x21fc42c881709ca) (w 0xa8c3ce40cb908e 0x1be4368828705c2 0x17dc69185f485c3 0x30b61fc8d98908f)) (q (w 0x27ba636c4dd0d6d 0x121e2408487087e 0x31e60d6894505a1 0xd8c05488970e69) (w 0x62c00f8057125e 0x120424180a50cbe 0x2d443e940578a4e 0x1dc439a8beb125e))) (q (q (w 0x12d43f6882b0a4e 0x1ada1b1c48b095a 0x36f44174c978326 0x20c428b88250fa6) (w 0x1efc3ac8199032e 0x20ac28587bd0d6e 0x122c26e88270286 0x39c264dc803113e)) (q (w 0x2a1464ec2b1065a 0x12c464fc835106e 0x122c3b884af09fa 0x24641e6842c9943) (w 0x1f4a1e6c7bd0eb2 0x2ce454e842d97d6 0x12dc32c87ed0912 0x24bc00583cd106a)))))) (q (q (q (q (q (w 0xf04650882b1936 0x209c0a187710676 0x227c245852709ba 0xd8c21f805708a2) (w 0x15e21f882700ae 0x1dc402b8b431051 0xcc202bc4dd0286 0x20943e982790266)) (q (w 0x6640cb88310fda 0x1dc435b87bf0326 0x2aa436d43638916 0xd8c41584fd13ea) (w 0x200c413805701be 0x5ec16940df89ba 0x183c45f417b8a52 0x38044188a870eda))) (q (q (w 0x137419e83770676 0x1dd441a84510916 0xf6a169c82d0f52 0x50c26e84d90712) (w 0x308a1b1c89f0a52 0xb4c19d893706ae 0x50c06f836306ee 0x208c0b0883708a2)) (q (w 0x1d6426e88351006 0x2d0a06fc7710f7a 0x35ac3f642d3828a 0x27d441586b70326) (w 0x20d406f8161106e 0x1dc422f848b09ba 0x20aa06fc8231006 0x12dc25787ed192e)))) (q (q (q (w 0x1dc424584dd01be 0x122c35b40df9006 0x12bc3f6882b0326 0xd5e40184dd096e) (w 0x27d4415848b18d9 0x209460d87d286c7 0x64c0cc81970fda 0xd8e4fa882b06c6)) (q (w 0x20921e6c1930d59 0xac4186860f865a 0xd8c41b8a851776 0x122c26e8357106a) (w 0x12c441543579006 0x122c54286ad053e 0xd8e41a87711006 0x1b6e24584e50d6d))) (q (q (w 0x6b23b6cbf30359 0x2a0c3e94b999732 0x39cc4d04c97831e 0x20c24d0cc0f184a) (w 0x20dc38b88bf173a 0x290c25684a71342 0x311c1ab848b0a3e 0x20b46b088350ee2)) (q (w 0x224441849a1805a 0x1c5c52588bf032e 0x20d43b888030916 0x17642f2896c9497) (w 0x91c53987928bcb 0x17940d5832b12da 0x1a3c15485c1055a 0x20dc34b86990c56))))) (q (q (q (q (w 0xcae41a848b1496 0x122c2558e710651 0x2fc22f2c825106a 0x22fc667878f0c56) (w 0x30d441883410da6 0x6641b188370bca 0x2684415832b104a 0x358441a802d105a)) (q (w 0x122c1ab8c471036 0x1ada195c7711006 0x1dc424581991ace 0x325c4ba43419006) (w 0x13f425887ed1ce2 0xd04415851f095e 0x200c17c83170ee2 0xd5e41b832b1046))) (q (q (w 0x20ac738819912e9 0x1dc45218bc90956 0x208c40182f9062e 0x6441b145e58656) (w 0x20ac25784b10fda 0x200c2f283570682 0x37e19580de8683 0x194427b82b718dd)) (q (w 0x1c5c0b08a850d12 0x1dc4401848b0606 0x218c3da87a7106a 0x14fc41b42b79046) (w 0x2e742a28831056e 0x12bc25887ed094e 0x37e28f80df0656 0x20c215bc3350999)))) (q (q (q (w 0x1dc436d43578d5e 0x200c06f882b0326 0x33445db883086c7 0x1f4c65e8d8f0e5a) (w 0x13942998531032e 0xd8c3f688630ebe 0xd0441280df1056 0x200c245832b1046)) (q (w 0xcae6cb800881bf 0x208c0cc80e71049 0x122c6b382d30d6e 0x37c41487711006) (w 0x2c142c287ec8683 0x1cc419f882712ae 0x2f54144804d0d92 0x13a40b188b505ca))) (q (q (w 0xb4c0a284dd09da 0x1d6434280e71046 0x20a437c86d10f7a 0x58e1cb87d2809b) (w 0x20940c881950fda 0xf6c413404d809a 0x17041dd83b512b6 0x1f4c73986991062)) (q (w 0x13045548397126e 0xcf4369878f0a46 0x122c3de874f16ae 0x37c1a0882b1052) (w 0x2bbc418433f8ee2 0x28dc24c824704b2 0x1fb4369871b106a 0x39dc315895886c7))))))) (q (q (q (q (q (q (w 0x37a4207890d177e 0x28a441744cd89fa 0x17640f28049108e 0x1a644de86c70b82) (w 0xc2403281a5015a 0x1c8c45082b30242 0x714266883104b2 0x13f46128be1035a)) (q (w 0x10bc1b18663148e 0x134369878f0db2 0xd044158b570026 0xcfc3f681051006) (w 0x1dc43de874f1876 0x2b606f88290916 0xae408e806502c9 0xbe40a287a51166))) (q (q (w 0x1bb438d80ad1046 0x2d5c009804d0da6 0x41440183411056 0x1d3c61d833f0fda) (w 0x20a424587710f7a 0x2bb4418406581be 0xb4c17c84dd199e 0x62c5708186815b)) (q (w 0x32c440d80ad1046 0x40c29180650fa6 0x2d5c61d8013009a 0x20a424587bd0e9e) (w 0x1dc406f83411056 0x2d5441340659006 0x4c7018b050fda 0x9442c180ae815b)))) (q (q (q (w 0x2e5c41a883113aa 0x2d2c4138911076e 0x151403c83e3023e 0x122c3f6810511e2) (w 0x4c08186d30db2 0x20a429180ad0fa6 0x24d45058e84815b 0x13a41718bd5015a)) (q (w 0x208c169814509ba 0x134032882501ce 0x1b4461d8b570026 0x1ef437c874f0eb2) (w 0x20a43b888030916 0x1361a0882b01be 0x1ef43a7848b1875 0x1963b880df1052))) (q (q (w 0x2f3c4e082790bad 0x6640cb88250fa6 0x20ac1e686ad0fda 0x2b641b88030916) (w 0x148c27789031685 0x200c0328103015a 0x37c414804d106e 0x125c41840658ee2)) (q (w 0x1a2426e84f7173a 0x209418682b5182e 0x148c64e84bb065a 0x73c15887b51006) (w 0x1c5c36987a70ca2 0x20d454280df1052 0x1dc4026883700ca 0x57c5a140ad8916))))) (q (q (q (q (w 0x200c24586ad09ea 0x13441b86d30f6a 0x20d406f88290ee2 0x2b4415406580ca) (w 0x1d3c61d406580ca 0x9c474740ad8f7a 0x148c2608c771552 0x139c36240af80ca)) (q (w 0x4241c786e509a6 0x2d5c4fd8013019e 0x20a408d842f1876 0x1d3c55483a30962) (w 0x1ea43cf87bd0eb2 0x130463b893d104e 0x1c5c3288581117e 0x1b4c3d380af106e))) (q (q (w 0x2b4c418848b0ee2 0x130c41a852300ca 0xcec1de8176815f 0x2d2c38a882681bf) (w 0x5d40a1892f17aa 0x119c0098103020a 0x10bc3a7875908ca 0x129c22a88290f7a)) (q (w 0x1fb43b8848b0886 0x20a208ec065015e 0x47e0818117015a 0x48659c8a8f0b71) (w 0x20b42bb86570ae5 0x20a426587c9051e 0x944389882f0242 0x28400e801f1036)))) (q (q (q (w 0x23141f188f100f2 0x1f4c709833b0776 0x209c5ce883119ca 0x148c2a2811d1152) (w 0x47c0a888230286 0x1943b880af125e 0x1a6c552411f8916 0xaac19682af104a)) (q (w 0x208c08f8d6d16c6 0xef41dd80af02a2 0x1514709811d0676 0x47406f852300ca) (w 0x1942918e130a8a 0x14047078c9e81bf 0x122c05780df113e 0x2be03287710a46))) (q (q (w 0xcb415887950f31 0x37dc19240df8916 0x4761fc8c2d0e62 0x1cc417b81cd0e45) (w 0x18bc3188df90cca 0x4860cf8a6c823f 0x6ec13180970485 0x59666a882c82bf)) (q (w 0x35aa0e2c75f0a6d 0x227c22f8375090e 0x2d46c741cd8222 0x11644cf813d03be) (w 0x227c08881cd0676 0x64c41541df8772 0x9c65b589371006 0x38c4497889b1051)))))) (q (q (q (q (q (w 0x13741f1889f0172 0xae629389d68173 0x1efc413834f1cfd 0x128c4f1882d0172) (w 0x20c439f82ab106a 0xcbc5bc82b118ae 0x20943e98803065a 0x1dc40cf819d0326)) (q (w 0xb5a05cc27109ba 0x1b4c19688a70f4e 0x2de40d688310e0a 0xddc4fa8383007a) (w 0x32f444b886f009a 0x63c41287d3143a 0x20ac28088030322 0x9c419a83370172))) (q (q (w 0x59201ec7710fda 0x20d412380b9945a 0xf8c5a18257065e 0x350c6788831028a) (w 0x20ac291893709fa 0x208c60d87d3032e 0xf426e877101ce 0x58c41542719052)) (q (w 0x36020b1c199032a 0x77c0cb882b09fa 0x9c460d85270fa6 0x77e01e8163104a) (w 0x44425a8b95125d 0x28b44148d6b105a 0x91c41883fd1c62 0xcbc41a89990052)))) (q (q (q (w 0xb2c163872d18f2 0x684412832d1972 0x2dac01e84dd0ee2 0x77c40185011056) (w 0x33ec089800884e3 0x44425a8915021a 0x29d2086c03b0a4e 0x2dac72d8cfb1d16)) (q (w 0x43c0b68a748227 0x44e5b581131c96 0xb1e725809102dd 0x2fc171c0691445) (w 0x22c49f4309830a 0x227c163892f0612 0x44e5b5803b0226 0x5bc05f82e30305))) (q (q (w 0x38c4729883482df 0x288c03480bd0616 0x25c35287710306 0x5b40be8a74858f) (w 0x5bc1f1889f058e 0x20a40898029012e 0x140441584dd021a 0x9c43e98b6b0076)) (q (w 0xf601e81df1006 0x22c048892f16b9 0x24ba059c1890166 0x2ce059810d9b22) (w 0x4e434b81d915a9 0x24bc0b58a231cf2 0x31405f830900d2 0x11aa059c0b31836))))) (q (q (q (q (w 0x2cc04580911446 0x3a2474d81ac8167 0x44e0198039125e 0x60c1858e9d1445) (w 0x6b20b5c0971d36 0x3a5a0b7c30b17ea 0x5f43ed816f1742 0xa404b816b125e)) (q (w 0xe5c01e81130166 0x58c60d882482d7 0x1d720b1c16b1006 0x20ac35f8ce5009a) (w 0x1fb401e88030326 0x2e8462b416b82c6 0x1d720b7c32d065e 0x148c73a8ce5015e))) (q (q (w 0x5bc412819f1056 0x5ac0b187ed007a 0xab409a8a6282c7 0x150c34b8d6d0cf2) (w 0x1fb449c872c82d7 0x20ac291816a82df 0x1f4c01e816f033a 0x1a5a0b5c32d02c6)) (q (w 0x148c53885431482 0x20ac0ce816e83bf 0xf4196816b03be 0x5920b5c1630fa6) (w 0x96405c416f8af2 0xf8c0578831106a 0x151435a8ad30986 0x66c41587ed0a46)))) (w 0x1dc40b588250342 0x2e60b187d3007a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,516155),(6,3033022500816123363345640462213086264139325454),(7,747804643539526401888490962984),(16,5111761499349051358450641967226905),(18,1053968770534858922),(19,7305698874393506152583),(20,123160269013145),(22,1892567),(23,1139547611097399374),(24,1080987069898670224),(30,16980353057),(33,7600927852064342925327),(37,12175328513094859710491),(38,139102784815219),(42,111611974221965),(43,995408777749643379),(50,14563901555),(51,102814673166478),(53,72845455256518530608226440),(54,8191291231262745960587),(58,8117486221324723585168),(64,510063638530334077942218588177),(70,842269899086766219),(71,8302034746646052610189),(73,53199193202678539496857735),(74,968388282986668167),(82,2023599),(86,517962341498208278),(87,15101272179),(88,139104060186805),(89,76472749435872262294216840),(90,114910240563337),(92,16979828769),(96,76171514168235261365592097),(101,5030592236878516348427211536728096),(105,842269348861263986),(107,1747449987371507729),(111,9335043412525019242558),(115,139102583791803),(118,47189460052425859396275059923991371802),(122,99516339609744),(124,12953395353),(126,837765748428578951),(127,6641535016349532831884),(134,999885439342157969),(137,990878239953133705),(142,3568273055513341338699270421380836861394878496),(143,20106946762928425965741424973086941216),(144,96763533074457),(145,9298086833846011830353),(165,1135035756072149085),(169,842269348122902642),(170,100954161428872561093558286),(175,127005338443921),(176,37783396492987538264776733),(177,16979730465),(178,14899101798),(179,623994323983012609884549251136),(180,1108019662846050418),(183,999865645381066857),(189,8154438276061863305367),(210,222104838832168),(219,74962477695182193261142151),(224,313095504809186272934324138565507451306119),(226,1855536378696826912),(228,136902151110825),(230,8191349782456217182361),(235,72846414644858892733243561),(240,1040455773703315625),(243,436884901942657053),(254,4990044759108370479032292644937870),(258,72846451601408981753872522),(263,1008923428546789520),(264,1414190210337841178),(265,37782510927659966860230685),(273,138554573168781),(275,96718234826099057001693231),(276,15101255794),(277,6125540258811272052672876463357994),(278,53199082445646305766228104),(285,75264266351642691087638561),(287,792729753094529159),(297,34714767659307675242682291773784567054398277517364),(298,96718529974004235079254033),(299,16711688345),(311,12953419929),(319,1080969475564880016),(320,1121531561641844793),(321,5050916748231563705915235689144435),(326,12550840467),(327,508963937866727472),(328,66498742309037108775592088),(330,98968060182643),(332,34457595966318064540418088),(333,7504798598752878612143434870915144),(335,136349642924089),(336,1826894),(339,9003029044094077141106),(347,1117015867454496920),(348,14429692049),(351,9335137971074227364009),(359,626472924513688943268665294962),(361,4243165515951831998493),(363,931005871429888224074912694385),(368,34760565286481620881547311),(370,1414163272302936090),(371,1414162721943142426),(372,4612231017210795712574),(373,102816216883354),(377,481939041164967978),(382,139104396075233),(387,871610736541910247767034945606),(389,98967926202513),(391,37478951172067865624117276),(392,5050916748228279694518374927654944),(393,11806564761258609205280),(394,7600761199081552486428),(397,222655064268806),(399,299615644908448921279753863201),(400,11806208975238779568176),(401,11806208975238779568160),(402,11806208975238779502624),(403,11806208975238511067168),(404,76472675203001665288912952),(405,71032915140390865211629706),(409,179775788908616),(417,846782119958073996655630303238),(420,12322888955985366491143),(421,846849518089030855946956030024),(424,132505044328583),(425,69823768117495332605599859),(426,1085494517279613073),(427,8854874052928253444128),(437,1139543211104600221),(440,12987016787981905813536),(441,16174817455),(451,128102769434758),(455,20771520163808284364663788433022533638),(457,132504104632488),(459,139103321661585),(461,128657693196491),(469,37480722275687667310362664),(470,136349576077401),(471,15200626076826045120544),(475,139104932864207),(481,134700644655253),(485,12765561274708250542095),(487,1504246261309063238),(488,1504246261309063182),(489,1504246261309030414),(490,1504245711217672206),(491,14430101639),(494,123708951314577),(495,999912930488664206),(500,123323420671523352985853984),(502,3210107311030343884810),(506,1585320400450592800),(511,65289816381322892860866696),(514,292764765258981393),(521,1121523863517569138),(522,132506252378321),(524,707145415577936006),(529,8633913992795529773222),(530,1053944579802652841),(534,5313099190776019533849),(537,37783175028459369512001562),(538,75264709041990662532579442),(539,702645114417717281),(540,118761685409906),(541,117661972979827),(543,121510196109427),(544,117661905338483),(546,921139219441970303187357696050),(547,1058448728716075162),(551,76171514199764863649734771),(553,75264524642103368145567896),(558,75263749811297729922900116),(561,563013732679655486),(562,1540279456911474758),(563,1540279456911474710),(564,1540279456911376406),(566,1121530463406276722),(567,126449676312647),(569,623994323982787374919075618842),(570,126458401448087),(571,138553297805468),(575,609136323133418078730930741422),(576,972895731106496662),(578,135806129561714),(583,1824024375511933004),(588,76472675203001115533099033),(590,1837521980254421017),(592,75264709114048804916887704),(594,5111761502068839273103695125364784),(597,119311441690777),(617,190221686292554),(618,1121515066619011186),(619,213311766110280),(620,190221686226970),(621,190221015138330),(632,8154433775209471484040),(636,16174817326),(641,139102516387954),(643,138553499295945),(644,65591937160266257146192015),(645,138553499295900),(646,4868332960047753152256779949047840),(648,104581381609634144050708506),(649,826970243478623977606033326094),(650,100949106403997718168330257),(651,1558304301116940314),(652,10469466139),(653,827020117203354891342584971278),(654,12322888959833724805134),(664,1585320401323098192),(665,1585320401323098144),(666,1585320401323032608),(667,1585320401054597152),(669,75264524642109967430238414),(670,76171182131347189864710316),(672,1085491220020134095),(678,4243237584543737692202),(679,41377211416042006888410646567422460055),(681,129208120270962),(683,15436898419),(684,15705333875),(688,75264524642104469267742834),(692,1121528813870317752),(693,1558298802350678045),(695,1121523866068074662),(696,37783101264010418793480221),(702,12953444497),(703,36573880323514957748928556),(707,36271648864101102483046444),(708,891425031574052344718489616454),(710,9335137998565104918673),(711,72846451641945226757922985),(713,1121524965713928361),(714,132503701938349),(715,9187586566721338212521),(716,76473450479738444485828722),(717,5132066192176010650078611258933362),(718,9150634525732053311656),(720,916146359717779714712564809744),(721,5030631862748276263157399928823974),(726,7600927850414807048207),(731,35738087669789),(735,1058470170803470504),(740,1121525515335147634),(741,76171182131347189663129773),(742,7707625169460437423097580949741640),(743,122057536020619),(744,13429788193594314154028),(750,1058458625931321514),(753,9187564032779745624237),(755,1139544862251368620),(757,76171182131347189663367340),(759,309519165554831899202626740256),(760,299615645240530842604924239904),(761,1139547610090823794),(762,1657386792527921200),(763,1657386792527724592),(764,1657386792259289136),(765,1139543212648366280),(767,129205166882955),(768,1049465171041722536),(774,8855301948774091194429),(775,1507392),(776,16712130674),(777,70730425516595134570414106),(778,8264843959344669401113),(781,2023470),(782,134705409581170),(783,9335174025712856891506),(784,136905640812658),(785,864776896872423488),(786,69823657405504043890573454),(787,788222854730760330),(788,8338932741693915963506),(793,1572927),(798,139104933027954),(799,136905641074802),(800,139104664068210),(801,139104664330354),(802,1135041810500321395),(806,1117027413601452147),(807,132504104673433),(810,1711436585663037532),(813,8671010148422463479922),(814,235303877877822),(816,122060220522631),(819,36574175444396339576037408),(820,1711436585126035516),(821,16174817433),(822,122056999026823),(823,594273485620945024532903297086),(824,75264709168092000109895850),(825,15101296856),(826,76473745654662473696542925),(827,139104932995265),(837,1711436585662906428),(838,9187451427393482580082),(839,1117027412326383731),(840,121509860958346),(841,139104060121269),(846,74962403881174953736159346),(847,76171514222283411542409331),(848,460557220555862572927285731360),(849,3473470),(852,626470506292979724547169566835),(853,616568497394396775895111680173),(855,4169401058206027333664),(856,9187564039927511097501),(857,12987052816778656350240),(858,139103322177693),(859,436899747295903776),(860,11806425149670160719904),(861,6457139632106493821062),(862,213856219643910),(863,139103322177681),(864,9335174030110903369933),(865,72845197015616696140071048),(869,224853617901608),(870,1139540463198052466),(871,436899746759032864),(872,3547451),(873,3383358),(874,13577348635934797389872),(875,3318031),(879,3099395317540793450536),(880,3318037),(881,3186967),(883,3350807),(885,1932092074401251350),(887,3514653),(888,76165905664395645936861216),(891,218256548134952),(892,3539006),(893,9298086840439994327101),(894,3187015),(895,74357498236005668575912142),(896,3186983),(897,3350823),(899,8191349778607792300230),(900,3481903),(901,139104395993303),(902,3547439),(903,3186995),(904,623994323983012609882535231547),(905,32340979549718945017839630),(906,13892763783),(907,136347831410803),(908,11806479192865622130736),(910,309519165923789298674753200160),(911,124526480408516941180502096),(912,8265069192107898028065),(913,292768064398032928),(914,3547457),(915,222656742391880),(916,8744810635517526139046),(917,94909310753730187271462938),(918,106115288629401),(919,609136319406684824100871462972),(920,224306009833544),(921,563003285641347104),(922,123160135016604),(923,3948067150369588371518),(924,3187019),(925,299615645461887276137289482254),(926,1117015863091470423),(927,16711688373),(928,3481935),(929,3514703),(930,3579082729849385910298),(931,3383639),(932,12953485483),(933,3449175),(934,118211392774289),(935,3514711),(936,1040428282691068039),(937,3416411),(938,626471413208840487236397342834),(939,972877035583225992),(940,3514715),(945,9335174032858675486834),(947,279807093454708262015361998880),(948,623996742093032377856596476104),(950,842272098110210163),(952,63),(953,118211392782471),(954,3449191),(955,1085473625149374617),(956,55617229232785142051913864),(958,1080987069696835665),(959,138553498763357),(960,1080977166776803345),(961,3481963),(962,1135030816055304348),(963,1058448728514674830),(964,16577781874),(966,114860719424487788795879453),(968,11806479192865622130720),(971,1085495065290580110),(972,544999332492329016),(973,579425459811504062688765771947),(974,522480784197009458),(975,3449203),(978,11806208973589243494429),(980,3440702),(981,9298172445126060310684),(982,7084252354570109820987),(983,1139543211977195736),(984,16712081601),(985,292764765259038737),(987,1139544862251368629),(988,3407934),(989,596757829582516449792287637680),(990,3506238),(991,4169401060405654708286),(992,37783101309053563033845786),(993,292766414593589277),(994,481935743167094846),(995,4612194984014522073136),(996,4243215056099166773310),(997,626472924587570515498925228184),(999,5756032738067560767504),(1000,1080969473349263407),(1003,1062978720179503218),(1005,96218610016391),(1008,999913480378310791),(1010,8892344075504785424541),(1015,9298280544710786883699),(1018,1117015867252736089),(1022,8855401009271242760281),(1023,1080981022584717456),(1027,9298267021815732502557),(1029,7895909108658951888924),(1031,9076798001593903030387),(1034,1008911879848984609),(1036,1134992876326314011),(1038,12322934001327489499206),(1039,139102248304749),(1040,114363102478471),(1049,9039963040448148496552),(1054,9150593984536695742522),(1058,12323388868188455952398),(1062,103371053648268698405306390),(1065,9076897086833354768498),(1067,1108009763550158962),(1070,7896134288640320413774),(1073,3383355),(1074,13355960682153647923242),(1075,871584748658467005220858331168),(1077,103371422682229364935557142),(1078,9335137998015349399721),(1079,123709286916241),(1080,122059683504267),(1081,114860719424487788259008541),(1082,9298122867041077305433),(1086,76171477229674284100354108),(1091,63144820787425168969048615455581233184),(1092,1121514518608420979),(1095,1013431976446197917),(1096,16174817296),(1098,1117025214175879373),(1103,14832836817),(1104,292768064666468384),(1105,7084252339176946802713),(1106,623994323983093682368382746666),(1107,1058473471284658290),(1108,123709286916303),(1109,12416393279),(1110,184101070714166200035903956477790650026966491612930190),(1111,8892123369431062618246),(1112,83022926962826),(1113,11806208973589042167833),(1114,32989308665882),(1115,436897547735777312),(1116,76171182131349938308202610),(1117,5111783788617578445613357696876659),(1118,8855473062466563088465),(1120,14899699866),(1121,74962477695182193261347014),(1122,119311240405195),(1123,594278924458661462384822190108),(1124,8855446014478036377617),(1125,4169432578454475628561),(1126,11806425149669892284448),(1127,1080949679992873053),(1128,1121520564580032626),(1129,1108004270018969750),(1130,96768768565387),(1131,118208037208198),(1132,11142315338119512449038),(1133,8356652372349728709480075435048992),(1134,1558308699163517002),(1135,4206091864026900660242),(1136,132504104632497),(1137,9298276029012705771609),(1138,109962371203209),(1139,96768768532615),(1140,1085496716638412973),(1141,1504261104783187982),(1142,139104596893867),(1143,37781330205425513064038426),(1144,15100723342),(1145,1139543212648366288),(1146,1139543212648317130),(1147,871585959134056320822714048544),(1148,9187491964736656015496),(1149,123709018415257),(1150,842269349062525062),(1151,3121505),(1152,132506252411087),(1153,14899396635),(1154,8356949506672030891834229574074393),(1155,10268893270),(1156,34156139261164601313984526),(1157,13892968602),(1159,106114617516185),(1160,9597206574),(1161,136902151053457),(1163,7464550728467797728579036809797680),(1164,3514721),(1165,36573585072016539659739153),(1166,8855139800492855271457),(1167,1085491220154351817),(1168,309521583996730918268999991344),(1169,34156102444237646553415709),(1170,122056327938187),(1171,3416379),(1172,12953444505),(1173,3579028674007930372125),(1174,86322065850502),(1175,10537361542),(1176,139103322177743),(1177,1040449725382910154),(1178,139103322103961),(1180,139102986444973),(1181,13356005721448725102671),(1182,1013431976714690713),(1184,1040450275608486038),(1185,96768768524427),(1186,12953444525),(1187,136353803935833),(1188,136354475982937),(1189,2892119),(1190,3416445),(1191,76171514222283411877986419),(1192,102814673166450),(1193,122059683479691),(1194,122059683750027),(1195,123705326796878),(1196,522480785270915134),(1197,13577312604387052888081),(1198,1139547610090455154),(1199,999901931412439118),(1200,213310893555784),(1201,75264303285683031262011567),(1202,122056126701715),(1203,122058341294227),(1204,1139547609419415666),(1205,999883239177895994),(1206,1053945129088696492),(1207,12550627462),(1208,240188176162134634838995894304),(1209,616562149832781928407183270028),(1210,292768064666533920),(1211,7453326875124634099821),(1212,76171477328791963172225138),(1213,1062978720179241074),(1214,3383631),(1215,2892111),(1216,130304208887976),(1217,1013431426219999344),(1218,1058448728514699406),(1219,1139547061341233267),(1220,9298280537558256320614),(1221,1139547610493419634),(1222,2515318406800869481697668424515616),(1223,1139547061005746291),(1224,76473450479738993033724076),(1225,9076883578782177681577),(1226,76473708756678420748140659),(1227,9298280536463375671411),(1228,16174817453),(1229,616564870211069025041126121676),(1230,1135009371148263485),(1231,995412625906122888),(1233,134702188167317),(1234,5050896939075019366194511887400992),(1235,9150670557827942449320),(1236,132505715417264),(1237,3481969),(1238,1085466478122492072),(1239,5608458770086332391440),(1240,132503232192687),(1241,135806129217688),(1242,8523395675534191083655),(1243,76473708761182573151494313),(1244,1558308699163516954),(1245,65289927305010855409819782),(1246,102816418185331),(1247,8634076139426088599690),(1248,13892763793),(1249,792727552393306248),(1250,34155954825249060804501518),(1251,8154379716068944035988),(1252,1099002568859426930),(1253,14429667481),(1254,69823768117498631878320243),(1255,132505379938511),(1256,13892788359),(1257,8191322756459936202887),(1258,544992735422562360),(1260,1035929630933377194),(1261,102816753819802),(1262,9187523510829667721390),(1263,16712130646),(1264,98967926169768),(1265,4464621029226359275576),(1266,1085481872359063724),(1267,1117028512710705267),(1268,139104060317896),(1269,55616786497414924738887814),(1270,6346387111169911554186),(1271,16577650802),(1272,16576823382),(1273,117657945956491),(1274,1139534415615697111),(1275,7674638264415126954119),(1276,279805884528870633537433624608),(1277,13651153631026661179442),(1278,8633913992245169733770),(1279,8191291231259390566534),(1280,129207784136843),(1281,14430101618),(1282,13873068562588591915064),(1283,1139543212648317098),(1284,1058448728581857422),(1285,1139539913442271385),(1286,1085463729074913426),(1287,999901383535984811),(1288,16712130787),(1289,1139547610493157490),(1290,9298240006267967332527),(1291,96218677321870),(1292,396364600662540310),(1293,8633913992245169840270),(1294,139104932864145),(1295,3416427),(1296,75264709154592199297220782),(1297,10268893322),(1298,1040450275608510671),(1299,1121511768487010418),(1300,4243233078743140909098),(1301,111225640025575111036100625),(1302,4464621029225822404656),(1303,8707921675711766184050),(1304,111230510447945214348632144),(1305,14020088508102268911676),(1306,1035924683063902376),(1308,623997044508986222157462077609),(1309,15772115083),(1310,1080969475833340048),(1311,9150670557827942711496),(1313,123709622509772),(1314,9076766471994505019527),(1315,136904298930380),(1316,122057535963281),(1318,9076816013242089488498),(1319,102816418226315),(1320,75264635363109005289914482),(1321,129204361674891),(1322,1053955569750622250),(1323,13892968595),(1324,9150666030585056788624),(1325,113809789468811),(1326,106115355795602),(1327,12550791307),(1328,1139531664957317292),(1329,136352395329688),(1330,122056327962763),(1331,1099002567986659442),(1332,9150598492536249622680),(1333,9335160511062731038834),(1334,1441856),(1335,74357830295416143441461423),(1337,1139543212648243404),(1339,977398780709625990),(1340,623984045235574534627597467680),(1341,139104396075228),(1342,14020088512500852023325),(1343,123707608735891),(1344,481918149437284378),(1345,1013431976714674321),(1346,4612231017210124419128),(1347,50583038312474),(1348,129208052736139),(1349,563003285238792254),(1350,693282995252667918627511648273),(1352,3099408829990284967942),(1353,1108012515953549478),(1354,96718677547956825762299933),(1355,14966218835),(1356,53198934853679317580349574),(1357,1121523314097250473),(1358,7674741834561635860620),(1359,9187586552976301555849),(1360,1121528813870252208),(1361,1108009767241400434),(1363,1121530463204991160),(1364,123709622419609),(1365,8356949506672030896337829201444889),(1366,8523206506205483950226),(1367,123709823770777),(1368,9297807593624872656977),(1369,1558314197057093658),(1370,235851418779674),(1371,1008891537675518010),(1372,139104932823154),(1373,1139539913509298381),(1374,8523413693780991524998),(1375,84672462856331),(1376,1121528814205984944),(1377,12987052816778052313120),(1378,1139547607271710834),(1379,8670987639222433071242),(1380,1121520017173348497),(1381,8634076139976448901318),(1382,481917599077490714),(1383,122056328028307),(1384,9298240006267967209642),(1385,1085491220153868441),(1386,1103501218603802792),(1387,40878507484127976089042199713307312242),(1388,69521425946094587946287304),(1389,111225344855148633803726895),(1390,139104932954293),(1391,139103322112157),(1393,102814606057614),(1394,9335174030110903435433),(1395,481929145895927870),(1396,74357498236005668575887560),(1397,1121530463808970968),(1398,132506252443793),(1400,1139547610694869106),(1401,75264746021052700698525903),(1402,1058472919582457970),(1403,9187537021625127215218),(1404,13577312602188029632529),(1405,9150670557278186635437),(1406,74357461319992925412966534),(1407,3210107311030276784134),(1408,12354813716811362391606273233828898603806628826199012133707918),(1409,279249568330498086),(1410,123709823770769),(1411,123709958037712),(1412,135804787269840),(1413,12550815901),(1414,67706708483575405571686432),(1415,5030646720749015262805150339236008),(1416,98416425255046),(1417,32989308600346),(1418,11806997106822836772896),(1419,15101264077),(1420,123705394077835),(1421,9335169526511544615112),(1422,4611978786491248934941),(1423,139104597450987),(1424,3579064712150798041117),(1425,1013431975707648145),(1426,1053937981860438159),(1427,4888645085047202400040100240490528),(1428,626472622171607639805522198643),(1429,26297199091960577104363526),(1430,1121524415823511724),(1431,71032878404550149320851595),(1432,1581105),(1433,1085494517749383337),(1434,3800425643785434152982),(1435,16711925874),(1437,1761394),(1438,132505379938449),(1439,1558357079218642970),(1440,9298240006267967611082),(1441,517964540521463834),(1442,9298240006267967471818),(1443,80274080784518),(1444,9799082127),(1446,102816753729651),(1447,9335137998015014084814),(1448,122060220276871),(1449,1040455773166624934),(1451,1540294300385599558),(1452,4612194984016132833342),(1453,9335174021863425343602),(1455,562985691509030944),(1456,13208337187768711700559),(1458,1139547610090717298),(1459,16711688216),(1460,123709554925713),(1461,139103053611165),(1462,4612194960923368480800),(1463,122055857233935),(1464,37480832969660159670714408),(1465,8301962670360115675270),(1466,4990044755481592966144110080696435),(1467,5030641767175100402922592176300146),(1468,16174817425),(1469,132506990485703),(1470,13577312604387119996975),(1471,1085495067505336465),(1472,12987052816778924843040),(1473,106394769969700992501547040),(1474,9335169526511208620205),(1475,222108463186019),(1476,37783211944482009621430304),(1477,134702188298408),(1478,119311172780147),(1479,1108012517094400166),(1480,132506990739537),(1481,9187586558474799693938),(1482,8523395679932774531207),(1483,139104395993295),(1484,869297544500732072),(1485,129205166907531),(1486,1085491220154384596),(1487,62265435742876078438858784),(1488,139102986379445),(1489,12618090917005236035663),(1490,13355929156955920621615),(1491,63144820480378256494233441151901745212),(1492,132506252443863),(1493,1558298802887548957),(1494,139102986346610),(1495,9335137998014946984137),(1496,2398355978600413659161),(1497,65289816507438526236926088),(1498,76473745564587181741637746),(1500,1504330932227276814),(1501,4612231017210392854588),(1502,91282090217190828674506779),(1504,79169199677487),(1505,16711999710),(1506,9187523510829668040878),(1507,1058472920589369458),(1508,136903762043084),(1509,74357498236005668777279694),(1510,136903761952921),(1512,4169256928722756689952),(1513,76171514222288359344644211),(1514,1558308698827866138),(1515,139103993299117),(1516,136901614207129),(1517,12550594707),(1518,37783101309046415067316241),(1519,1121520017172832401),(1520,139104932823221),(1521,71031291772857637833588850),(1522,4464548963385447268384),(1523,233104854622267),(1524,72846304045474638944657577),(1525,3579064710501731868689),(1526,67708074123674889355853998),(1527,2535541380471412402012518739058714),(1529,102816082665587),(1531,12618090917005168861206),(1532,13892796561),(1533,114852565058373786924490781),(1534,69521425959608685430431946),(1535,76473745677191467822153941),(1536,76473745677178271937659064),(1537,139104597401773),(1538,999895335081025678),(1539,4612194984015730008106),(1540,900817241917956230),(1541,436893148682633245),(1542,139103993299149),(1544,4464548962835691454496),(1545,609137532243669100349292068978),(1546,76473708761182573084483798),(1547,14020088512500852293692),(1548,121510599155912),(1550,5050914270538354700687120524247155),(1551,4612122915424159662105),(1552,16711688363),(1553,1117015867454570701),(1555,842266599142613106),(1556,1121520017106133149),(1557,8707921670763091452043),(1559,9187564043226314031272),(1560,626472924587484942706549407858),(1561,134702590951592),(1562,139104395952333),(1563,1121523315305160857),(1564,2744382),(1565,1540294300385599510),(1566,96718677547955175890878481),(1567,1117015860944019485),(1568,12885418031),(1569,9335174032858675609781),(1570,76473745677193667248193745),(1572,563008782595235866),(1573,1711498158918041660),(1574,9150269643441586962464),(1575,1085495068377948360),(1576,128655343083563),(1577,1121520016837714127),(1578,8486295003659689410694),(1579,106114953126033),(1580,8597223194668888580211),(1581,69822107703341123170877582),(1582,37783396502006285545832488),(1583,28724166703),(1584,4612122918174683807776),(1585,10134544470),(1586,1108019663920054386),(1587,1121528813333258409),(1588,1013431425951080509),(1589,1139539363551862899),(1590,995348849868914720),(1592,1121523315976298665),(1593,96718677800160054565314592),(1594,1747432393037717551),(1595,123709890822301),(1597,1819489987075645487),(1598,78621591609390),(1599,74961702850856957110714520),(1600,117580801518797395490889743),(1601,1085491220154286256),(1602,8855446079355061403737),(1603,1585335794821431328),(1604,1085463728873414798),(1605,129205167055005),(1606,4612231007314452807742),(1607,72846377854976078946623630),(1608,1085463729074946190),(1609,119311374639250),(1610,1035924132972314758),(1611,68010268698596238296326169),(1612,1108009767711449202),(1614,16644243513),(1617,1085463728604979342),(1618,9076843046387410395305),(1619,114912791191690),(1620,123707608768654),(1622,116010960453811),(1623,106114684625049),(1625,1058470171071824010),(1628,12953493657),(1629,8265006121920630620221),(1630,12953428113),(1633,127008627212377),(1635,128108541042822),(1636,609136625290950872262014345303),(1637,1040428282691272873),(1638,12550750355),(1639,508942496047685664),(1640,78622665482321),(1642,15503966322),(1644,139104395952301),(1645,1121532112740901034),(1646,15975159617400802197518),(1647,1013431976244519052),(1649,14966702233),(1650,123709823811729),(1651,12987016787981905428497),(1652,14429937811),(1653,9076838535089524097190),(1654,128656552321179),(1655,31131758528153741401669642),(1656,1013431975909359769),(1657,1139544861177446556),(1658,1085491220154384537),(1659,129204025663563),(1660,1085496716369961130),(1663,1013431426220679325),(1664,122055858233491),(1665,1135030815048302737),(1666,9298239945236414079055),(1667,594278926599015239825683587153),(1668,1049465171377447046),(1670,139104597401805),(1672,15100723215),(1673,1121528813870227632),(1674,12886327359),(1675,12322933991431280402446),(1676,122058341326998),(1677,1837530776011939919),(1678,9150593952648576835612),(1679,1121520016501743694),(1680,122057535987847),(1682,136349643120727),(1683,102815746834566),(1687,12618090913706633535510),(1688,9335043396031472877736),(1689,13577884615423382650984),(1691,842272098110234792),(1692,1013431426757615773),(1694,11745247375),(1695,1818799),(1696,1058472919313989746),(1698,101716571013289),(1699,128104850071694),(1700,9298280541963685331113),(1701,74357498204473872100819033),(1702,121510397894802),(1703,1013431426153570446),(1704,1695919),(1705,1139539913509134509),(1706,102816082665626),(1707,102816753819818),(1708,8892344075503913148561),(1709,12987016787981637378080),(1712,2040023),(1713,12886425663),(1714,1008908581582118970),(1715,10469777501),(1716,96768768688274),(1718,1013431975707648148),(1719,1103511113872875695),(1721,131955220553809),(1723,9150512881256066981969),(1724,129758144315435),(1726,75264709041984614346195125),(1727,8302034753247417917647),(1728,123709488234700),(1729,68009899714159784504950952),(1730,7969822201690302128264),(1731,113259361722383),(1733,136353804386393),(1734,1008925627905581208),(1735,14429659278),(1736,122056059527303),(1737,9076838540037326233735),(1738,79172421296209),(1741,12618117945200002408470),(1742,12765628834749975322653),(1743,9298240006267967250602),(1744,12618036865013211848726),(1746,1523775),(1747,136905372475561),(1749,70729023428980979902038154),(1750,1630433370859986986),(1751,1085495067438088337),(1752,86321730273414),(1754,76170591731916102886916241),(1755,132502896590993),(1757,1504315530608689166),(1759,299615645461891771488432029721),(1760,15100756110),(1761,96217603448967),(1762,1824026575072108616),(1763,113812004118673),(1765,1085495067505189009),(1766,1058442681200525451),(1767,113809789468807),(1768,999883239714857098),(1769,1121530463808970936),(1771,1504311682318065678),(1773,12618608822715979284559),(1774,1013431976378736785),(1775,1013431976445845649),(1776,1013431972486389905),(1777,12323506033805235068998),(1778,86321931640974),(1781,70730536107033769406750889),(1783,963885233048445062),(1785,14899699869),(1789,96768768688143),(1791,1121528813467713756),(1793,1013431976714248337),(1796,132502896615563),(1797,139102986346675),(1798,9335174029561348661420),(1799,1121520017173250205),(1800,1139547611030438069),(1801,15101296841),(1802,9335174030110903435477),(1805,129206173704365),(1806,1008911880117420065),(1807,139104396075184),(1810,1121528813870252205),(1811,76171514199766513923932334),(1812,1139531664017686696),(1814,1134960438317400096),(1815,9076838540035581362345),(1817,547222695745580433061920735368),(1818,119311374639259),(1820,8671005641525643567272),(1821,136904834941030),(1822,8117508742071639507089),(1823,1135020362305347662),(1824,96768768417927),(1825,102816485367922),(1826,557140121031213908621675118728),(1827,8265006119719191371840),(1828,1013431975439179921),(1830,1121528812259319953),(1831,842269349196734606),(1832,37783396483980339681173563),(1834,9335174020214291865753),(1836,120956816334987),(1837,999885439207923857),(1838,131951059804241),(1839,12618036865563303231567),(1840,7674777866107433869448),(1841,8855365002463449587776),(1843,1134986277444886544),(1844,9298239962829606625341),(1845,1826902),(1848,136352327991353),(1849,139104395993293),(1851,128658296430691),(1854,114363102445710),(1855,114363102445713),(1857,1035952721415782575),(1858,12766200854577230307354),(1859,13577920662914649129008),(1861,707149264137044102),(1863,1013431975909327005),(1864,1932087675817869326),(1865,15101264080),(1866,139104932954226),(1868,139101979648157),(1875,1121520017173307600)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574520 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x206c021873b02c9 0x6b4198890f048e 0x20a441a89390e5a 0x12c42618cb91062) (w 0x19cc67a83e3009a 0x2abc4ab85230a8a 0x6543f6882b104a 0x2e4401818f032e)) (q (w 0x1a1401e81630fa6 0x1dc40b78b58807b 0x1f5c417803d106e 0x1b4c38f8579105a) (w 0xec441884c3106a 0x2bc3f683e30776 0x325c2a28b9d0916 0xce43b88523162e))) (q (q (w 0x25140d6404d9006 0x58e2be80288173 0x20ac0c9826f0fd9 0x65c3e9816b997a) (w 0x136401804d1056 0x200a0b7c26d04dd 0x58a0b5ce0302d6 0x24820b5c16b0a46)) (q (w 0xcbc1238c57052e 0x110c41883e3106a 0x339457685451592 0x1fb40c9882b0a46) (w 0xf441b877102d6 0x2aa4339416b9006 0x63c0cb87ed1056 0x134401816b0fa6)))) (q (q (q (w 0x13401e850a809b 0x2ec396814082d7 0xcec22c832f04da 0x148c7248cf11552) (w 0xcc409b80c68327 0xee41e08b1702de 0x31e0b5804d0326 0x167c0a28a2f08e5)) (q (w 0x84209881b1046 0x9e41398c5704ce 0xefc19a87ed09ba 0x2c5c0578b3b14d2) (w 0x31c01e804d1a06 0x86401816b0a46 0x29a401081c912e5 0xf0458b80af1676))) (q (q (w 0x5ac291804d0672 0x304c5284021818e 0x31e41482d30c22 0x110c58383e31241) (w 0xf441b87710a1e 0x840b58523009a 0xa5c13c8831048e 0x1cfc41a832f18ae)) (q (w 0x2bd2010c32f18ae 0x28b4239882d1686 0x238412d88311036 0x137401e8771048e) (w 0x2d0c32d416f809a 0x1dc42108473165e 0x208c0a18829007a 0x2bd457d419382b2))))) (q (q (q (q (w 0x209c6248b43105e 0x90440d81931202 0xcb4160872d02de 0x1dc41f1889f0772) (w 0x20a441a852309ba 0x20dc0a182571b1e 0x564411805f00ba 0x1fb44788a2308ee)) (q (w 0x370401087d3031e 0x200c026803d02d6 0x20b4517882e82df 0x2bc4138b351892) (w 0x151c0bd83bf0916 0x40c0a1816f19e2 0x363c4788dc11052 0x148c01e88370ee2))) (q (q (w 0x843e9818f0fda 0x5be401804d02d6 0x40c23383ed08d1 0x27c04e8b73104e) (w 0x20c2022c003008a 0x1f5c4168895138a 0xecc26e8517105e 0x1f5c56c417b877e)) (q (w 0x24444e8896f0e56 0x61c0a1817b104e 0x1d6436880451446 0x20a43de86f90e9e) (w 0xefc24580af0962 0x151c47d83a30766 0xf441b877119e2 0x63c3f682570a46)))) (q (q (q (w 0x1340b580210fa6 0x1160b780791006 0x288c04f89990ffd 0x1cb401e87ab133e) (w 0x148c07c80b5065a 0x1fb4022889f02de 0x5ac01087d3031e 0x20b2010c803009a)) (q (w 0x35e458940458fae 0x13641b88230e56 0x38cc38d82470641 0x4d409b808f0da6) (w 0x380c3b8889f0266 0x1b4c38d40f98562 0xac43b882470642 0x209401e8837061a))) (q (q (w 0x2c6209bc8030042 0x288c04580bd00a2 0x3e43d58e03133e 0x20dc18681910fda) (w 0x6543e98523007a 0x8441281991056 0x23c2028c1371006 0x14401c80b5025e)) (q (w 0x20dc18680f90a8e 0xf40c887ed0a46 0x66441581950fa6 0x1464018021104a) (w 0x2f619c8459138d 0x31c4168a2d1069 0x6fc417824f19aa 0x2d0c3e088231036)))))) (q (q (q (q (q (w 0x1740a181590482 0x288c41488310312 0xf8c20d80bb016a 0x115c58380bd1376) (w 0xc343b88451089a 0x20dc70184dd1c92 0xf42918d03104e 0xe402881991056)) (q (w 0x1fb40ca87d30066 0x200c01088250322 0x50c4b7804c8177 0x29240c386d11036) (w 0xecc1df81310df2 0xcc05d850f0f56 0x148c701830d0ee2 0x6543e981991056))) (q (q (w 0x8441281910fda 0x13601e88371006 0x288c0048d010271 0x6443f6808b0122) (w 0x20ac29181950fa6 0x200c01088250332 0x21ba05dc04d00a2 0x2fa05ec89f09e2)) (q (w 0x13405d80bd011e 0x1f4c2918e0300a2 0x6440ca882b0fda 0x200c01088250332) (w 0x13651181388043 0x146010810d0311 0x144047c0f11691 0x144045804c8177)))) (q (q (q (w 0x1360108051011e 0xb0462b8e3302f1 0x22e09a81330042 0x23e09a814d02e1) (w 0x840478b490315 0x5d2047c04d0266 0x4d42288dd1029a 0x26a419d40bd8042)) (q (w 0x89c1238831017a 0xbec369871b0642 0x292468c881b1046 0x2094047807300d2) (w 0x8401e88370ee2 0x23e02681330562 0x23c39680710115 0x82026c04d0042))) (q (q (w 0x2ec09d40719cb6 0x136010804d00e2 0x845a4892f12c9 0x136028804d0066) (w 0x1cb40bc821f065d 0x112028c021065a 0x1f1c147882f0af2 0xf8c12c83bb106a)) (q (w 0x2aa425d88c50986 0x19cc2a28831015e 0x20940d0882b15a6 0xf441b877100a2) (w 0x11602687d30042 0x1462e1838d1211 0x1c6c38c8b9b1045 0x20c028882f0da6))))) (q (q (q (q (w 0x288c15885cf1036 0x4ec1f188270282 0x23ec201838104b2 0x2b4c63b88310982) (w 0x1dc441281a11056 0x1f4c010803d106e 0x2e1a038c045009a 0x20a41748463091e)) (q (w 0x229c1a98717150a 0x28b4028882d105e 0x251440d808304a2 0x23e4158872d106a) (w 0xdfc1ba83810282 0x1dc441880310842 0x1f4c038803d106e 0xee444f83e3009a))) (q (q (w 0x502018c827008a 0x2b4c20f83810c9e 0x1c402680210062 0xc602283b9113e) (w 0x109a045c9990eed 0x19ac1dc803d0a0e 0x134010803119fe 0x33c2018c071008a)) (q (w 0x254c004408f89fe 0x2b3c05dc9d1125e 0x13c0b840bd8042 0x13e010814f124a) (w 0xb2c02b8b3b098d 0x141c09c813b133e 0x240c3818b002a 0x2b3c05e804f1446)))) (q (q (q (w 0x1140388031011e 0x20a2018c021007a 0x20ac4168c8d172a 0x19cc418877d145a) (w 0x4d412388e1106a 0x1dc4196832f0596 0x3c400480f7009a 0x20dc0c3803102da)) (q (w 0x1160108a23007a 0x20a441a873b1059 0x12c426183e31a82 0x15144178831015e) (w 0x20ac3898ad30ce6 0x20940d0824d05f6 0x5b40a88823008a 0xf441b81870286))) (q (q (w 0x348440d80831446 0x7c413804d0fa6 0xc40788009003a 0x76511818b0042) (w 0x218c2e0878f12b5 0x20bc02c805b0b7a 0xf8c178882300a2 0x20ac56985471062)) (q (w 0xf441b81a1049a 0x206c02687d30106 0xc40c3812d0b9e 0x840a7818900b2) (w 0x53c0c3812b0c1e 0x209c0188021003a 0x1164e28164803b 0x72026cb4302d1))))))) (q (q (q (q (q (q (w 0x8401880f10176 0x240348170803b 0x1f4c04b8de5125e 0x24a4412882b0342) (w 0x8407b801d0052 0x324c0a1804c8063 0x4ec0c18ad5054a 0xc4019810f0272)) (q (w 0x20a4352877101ee 0xf441b84e30a4e 0x6843e980971bca 0xa449488251056) (w 0x3152018c021003a 0x90c026c241155a 0x13e0d6830b0126 0x1f4c04b8de50062))) (q (q (w 0x24a4412882b0342 0xc6010801d0052 0x285c13189c30011 0x379401880390fb6) (w 0x20940d087d3012e 0x8441580291252 0x7600e8523003a 0x206a018c5231d1d)) (q (w 0x2df45dc81e51bf6 0x20b462e88b914aa 0x1e643c787430b06 0x1b4c3de89d513c6) (w 0x39c472c839d063e 0xf441b8771104a 0xf8c057848b003a 0x20c420588270822)))) (q (q (q (w 0x148c5ef88350836 0x1512028c32f0042 0x384c01840578a46 0x38f2028c02100a2) (w 0x148c672854508aa 0x208a028c02100a2 0xf441b87191be6 0x1704305405b8042)) (q (w 0xc745d386691062 0x2094738805b048e 0x7401e88370ee2 0x1c6c3da8a63106a) (w 0xd9c1c184bf0da6 0x137463b889f0a72 0x74010877100a2 0x1f4c0cd8a6c80a3))) (q (q (w 0x1c600e87ed00d3 0x1f4c0cd8a631049 0x743f68051011f 0x206c02180448177) (w 0xa4468f81ad04c2 0x12e46298c771052 0x2ec25f8e0f095e 0x148c03888e11062)) (q (w 0x1443e9819b104a 0x1fb40108771015e 0x13ec3224043803a 0x1a0c35286110a86) (w 0x1160ec81dd0d02 0x14629187ef111d 0x253c2dd85910aad 0x336c028854918ee))))) (q (q (q (q (w 0x1c02f80fe80e3 0x15242908e1b0d22 0x271205dc21f0a8e 0x2514414881b0b5a) (w 0x1f4c6148b3b1a3e 0x2f7c2a18cdf0942 0x20b405d85230c02 0x1dc466d807112f6)) (q (w 0x87c11089e1003a 0x840218045035a 0x2f7468f4071807a 0x20dc3b88071105e) (w 0x87c2918cdf048e 0x1f4c01e8045035a 0x116021802116d2 0x150c02286b11061))) (q (q (w 0x11629180430042 0x840228b69011d 0x116021801d0fda 0x151c63b841700d1) (w 0x743f680210a86 0x10e02280430a46 0x3232022cb6900d1 0x315c090406987c6)) (q (w 0x67c412819d0fa6 0x743f680431056 0x7409087ec8087 0x20ac057804480e3) (w 0x743f6802100e2 0x20ac0578b68808b 0x840cd819f0fa6 0x2a12047c01d0fda)))) (q (q (q (w 0x360c052880f1b16 0x150c2a38c7709f6 0xf441b87710a46 0x1140d581a9003a) (w 0xcb416188350562 0x10c04788250042 0x128c5424045815e 0xb0c41a80451056)) (q (w 0x23c412832d0562 0x1fb401e88370ee2 0x1a2022c043003a 0x20a401e88370ee2) (w 0x8439f88350572 0x20940ce87d30086 0x1a600e87ed033e 0x6240c589b513fd))) (q (q (w 0x278c6688827105a 0x1dc42718c8d0f7e 0x1fd4414803d106e 0xac439f88350572) (w 0x20c40108043065a 0x20940ce87d304f2 0x1c400e87ed033e 0xa82034c82b00d2)) (q (w 0x1fd427180690f7e 0x9e415c873f1062 0x67403888250fa6 0x20dc3b8882b033e) (w 0x743f68021007a 0x7a441740698086 0x1c340078bc70dee 0x1be4380882d0b06)))))) (q (q (q (q (q (w 0x1bcc37a89e313aa 0x68c40d88311b16 0x99c13c82b916d2 0x740ae87710156) (w 0x91c2958045052e 0xac439f8835062e 0x10c19682ab1ada 0x3e03485230042)) (q (w 0x23e03485231a7d 0x15fc28e83a507a9 0x209c1808083068a 0x16c42e083db0cd2) (w 0x299c41686031046 0x18d434e88a71be6 0x1ef43cc87b50e86 0x20a46a689d50da6))) (q (q (w 0x3604245838306ee 0x206c52c8d83123e 0x137463b84fb011e 0x3c3e980f500ea) (w 0xa9415682ab1ada 0x1cfc19688350562 0x6a400e80210ee2 0x11402182970356)) (q (w 0xf441b80690a46 0x1b4c38d805a801f 0x66c3e98bdf1ce2 0x1dc4123800f104a) (w 0x148c00e87ed0042 0x1f94576400f80d2 0x13ac5d340458a46 0x114418858104a6)))) (q (q (q (w 0x1ed431a805b063a 0x1b4c3cc871b0f1e 0x362c41a8e7113aa 0x66c3e98ddd17be) (w 0x1fb40108771104a 0x148c0218297003a 0x3c01e883700d2 0x1422007c00f065e)) (q (w 0x21bc22a8ca902a2 0x39c200ec5231bbe 0x20b450285790e3e 0x1dc436987a7106a) (w 0xcf42a588c28043 0x2f1c4178ae71276 0x2f9c3c180210f12 0x20c40578771106e))) (q (q (w 0x742818823104e 0xdf420d886f0816 0x37846c58b2307c6 0x377c0578ddd17be) (w 0x2dbc26c401d8a46 0x40c0838a9107aa 0xd1459a842b0862 0x1d3c3a187ed1bb6)) (q (w 0x20b43b887bd0eb2 0x10c73f88268087 0x1164148d8b178e 0x20a46c58cd50085) (w 0x151426e8c7f06ce 0x37846ee8bdf003a 0x10e2918ddf015e 0x209c730839f07b9))))) (q (q (q (q (w 0xddc1c280450086 0x151463f84dd06ce 0x2c8c6ef80af003a 0x148c6f08ddd17be) (w 0x40c0568950803b 0x544051818712be 0x10e1e387711952 0x209473882fb0645)) (q (w 0x52445a4045801e 0x1b7438786bd0516 0x49431b802b01de 0x1ba40078799024e) (w 0xac4196402b8da6 0x492015c15d0056 0x69415886e101de 0xac17f8301065a))) (q (q (w 0x2a34233842b0862 0x1ba40ae800f015a 0xae3de874f0da6 0x40c0c38715125d) (w 0x1fb441a80450056 0x1b4c38d8d8b1052 0x140c45440458ee2 0x20dc35a8adf015e)) (q (w 0x1f4c0218823008a 0x10e6c58829003a 0x3c41b82fb12e9 0x35fc2a140459046) (w 0x13fc2018d8080b7 0x1a9a02dc05b18ee 0x16c021406993de 0x24bc0c240438a42)))) (q (q (q (w 0xce403484ca80b7 0x290c4224069815e 0x384c2a2806907c6 0x1a64168043104e) (w 0x397c03c8aff07a9 0x41c3a1874f0316 0xd1459a87bd0206 0x34e43b883671052)) (q (w 0x1d624587ed18ee 0x1a4047c7711871 0x2bc66a882d00ea 0x206a034c043104e) (w 0x1a403ac0831a7e 0x743e98043104e 0x394441240438a46 0x45c4148d8b0056))) (q (q (w 0x62c0c48103125e 0x1dc403c8ca91046 0x137441a801d0fa6 0x20c435a883706ce) (w 0x150c63b84fb082a 0xae3f685230a8e 0x229c2338105071d 0xd1c4e2802115fe)) (q (w 0x1d3c3f688291b16 0x1ef43a183d307a2 0x155c5a040218ee2 0xe240108b3b139a) (w 0x1ef43a18bb907a2 0xf8c00e87d30ee2 0x20dc1bf836706ea 0x13ec20a88310d6a)))))))) (q (q (q (q (q (q (q (w 0x150c63b8403104e 0x8601585230a8e 0x2ee44e288a71059 0x301440d402b904e) (w 0xe3a034c0790106 0x10bc5a189fb01a2 0xf4c4e2802b068e 0x734414806907a2)) (q (w 0x1ea401087430f3e 0xdfc41888270f7a 0xdd420a83670806 0x137463b84fb07c6) (w 0x1ad42a18547106e 0x743e987710a46 0x1f5c5dc4021906a 0x27143a1802b905a))) (q (q (w 0xeec41380690f7a 0x20a449e83e30762 0x12c427f80311062 0x10c55484c115a6) (w 0x1dc42918021015e 0xaa010c01d0fa6 0x2cac234402b938a 0x1f40c5810308ce)) (q (w 0x1d0c3a7802b00f2 0x24bc00587710f7a 0x347c41881771052 0xe8c20783bb077a) (w 0x12e444f8c53118a 0x1f4c24584af148e 0x8470783e3003a 0x148c66a400b8a46)))) (q (q (q (w 0xc603a89c48057 0x20a4018802b1059 0x13ec68f88311676 0x8400585430d62) (w 0x148c3b8801d0fa6 0x206c04189c48017 0x29468f8831105a 0x13ec35889df0cae)) (q (w 0x2bc35a854300a2 0x1f4c0108e0f0016 0x2e291801d0ee2 0x762bb858b1a65) (w 0x2852010c1d90941 0x1e3c2fa402b8aa6 0x20dc41785c30da6 0x10e27186ce8063))) (q (q (w 0x20e44028199107d 0x1a6217874480a3 0x1b3c6088c3f102d 0x69c0f98a3480eb) (w 0x2ae2c8898a80fb 0x185205dc37719d5 0x228c42740bd833e 0x1f5205ec7ed017a)) (q (w 0x373205fc805032e 0x240d481bf1a7a 0x3461e1813c818f 0x268c08080dd1545) (w 0x22da06ec45b055e 0x20ac245800f07c6 0x3c39940ef815e 0x3d6057882b0916))))) (q (q (q (q (w 0x156429d8ba31059 0xf1c1f7883114e6 0x20a4057882b0916 0x374a07cc8371792) (w 0xc9c0d682b10c92 0x156412389dd194a 0x2a84712858b104a 0x1c6c077867714e6)) (q (w 0x3c07a88370da6 0xcf473f40ff8cae 0xff43e9810196ae 0x20a407780ff1062) (w 0x3d407c88271792 0x20ac45b87a90e96 0x3fe007848b015e 0x2f2441480ef0201))) (q (q (w 0x1d2c07a80f9104e 0x2bc41588b70f52 0x266a080c00f0916 0x4043e941058a52) (w 0x122c00788b707fa 0x412080c0af1056 0x3fc080883114e6 0x3d441b80f9104e)) (q (w 0x122c00788b701de 0x1ea43a580af1056 0x3e6217834a81df 0x8dc04d86071cb9) (w 0x197c31283b508fe 0x20a4292893316a6 0xf8c2ad882701f2 0x20c204dc339066a)))) (q (q (q (w 0x4061f780ff986a 0x135c41b86fd0136 0x1d2c26e855909c6 0x20ac35b88b70f52) (w 0x26e007848b015e 0x41626b86fd01f1 0x2c2c34b8e0b0d1d 0xb9a083c4dd00ca)) (q (w 0x4240f58289028e 0x135c39386e3034a 0x29cc0098369105e 0x20a441880ad16ae) (w 0xaec15a84ab023a 0x137c45b8e71057a 0x249c3d4874b09c2 0x20d4369871b0f72))) (q (q (w 0x1ccc41b81071046 0x20ac3b886b701de 0x2094007848b015e 0x1e641b6811e821b) (w 0x22dc412810d13aa 0x41c411883509c2 0x1adc0778733106e 0x122c057882b0ee2)) (q (w 0x1adc26e80df001e 0x1ccc41b80ef106a 0x122c057882b0ee2 0xa7418740df801e) (w 0x1ae44fc8217039e 0x1c941f78adb119a 0x356c3b289ab0ed6 0x41e6f9806481df)))))) (q (q (q (q (q (w 0x185c45a82a30c75 0x1b8c0848289028e 0xda439389610f42 0x10bc5ab84df0026) (w 0x1d2c45b86b7015a 0x41c41187a90f3e 0x2fb4331811b0ee2 0x122c4148c230992)) (q (w 0xcd4057882b001e 0x4e06f83a30672 0x19428281130165 0x2ce06f80af056e) (w 0x2cc3e983fd01fd 0x122c15b88b70052 0x1414057882b001e 0xa6a07fc0df00ca))) (q (q (w 0xfec26f879f099e 0x22dc35b87a905e6 0x41e417800f1cee 0x20c29b897f1771) (w 0x41c23f882707e2 0x206c007855918a2 0x141460641079b4a 0x4342938106821b)) (q (w 0x198c41b83a30672 0x40441541078cb2 0x37c0328505015e 0x4362828c348203) (w 0x314404d8e7705e5 0x37c1c48395105e 0x153204dcda51036 0x17042ec882f18a2)))) (q (q (q (w 0x26c49983c5105a 0x209c086883107f2 0x1f4c03983e30202 0x369407f848b020e) (w 0x20dc03285050026 0x2bc41580df1036 0x3c2458da5116e 0x28c204dc0af1056)) (q (w 0x3bc3b288251356 0xb6400783ef1ab6 0x133c2d440ef906e 0x1adc3dc8a1f12b2) (w 0x20bc2e0862b001e 0x3bc41389331cee 0xdac41886970cf2 0x20ac40d83350672))) (q (q (w 0x4c245815d015e 0x1a642ec83bb076a 0x20dc03285050136 0x1f4a009c77101be) (w 0x22dc01483fd0166 0x20c400982b70ee2 0x3c245883706d6 0xcd4057882b00ca)) (q (w 0x1cca009c0df0672 0x3d4009409b8ee2 0x2ce2938b508027 0x344a009c7710025) (w 0x348449740ef84d6 0x308c15b85271396 0x3fe330801281eb 0x19407f85cf11ad))))) (q (q (q (q (w 0x288c02d40ff8026 0x22dc2e78d2118fa 0x3c24580ff0992 0xcd4057882b00ca) (w 0x1dc411280df0672 0x19d441b405b8026 0x1ccc41884dd07c6 0x209c35786b7116e)) (q (w 0x1dc407a805b0a52 0x2bc41580df0026 0x4e245800f00ca 0x9ac4fb84190185) (w 0x138c0d0885a80b7 0x5f46da40af9cce 0x3dc621864b027a 0x13c352867f0a46))) (q (q (w 0x1a0404b8d471bca 0x13e29180290d4a 0x42c32280dd0279 0x107419c8aad13d2) (w 0xa429485690ace 0x1a9433f86810a46 0x346068818281bb 0x116c09482af1765)) (q (w 0x331c06e80c281bf 0x904121821b1302 0x1a046a381ad0616 0x37c0a0803b021e) (w 0x148c014809701a2 0x1b3a06ec6a50cfe 0x14f4452807180e2 0x148c3bf852907c6)))) (q (q (q (w 0x16e410440f58ee2 0x30c02a80530446 0x25c0f2823301ea 0x1c440f3881280ab) (w 0x1b4c3c784a5122e 0x3fe403880c81eb 0x904568824701ea 0x331c2b4856700aa)) (q (w 0x15dc04b85230a52 0x1563b886a50d02 0x22ec57e8c590011 0x192c17780551946) (w 0x6ac31082a91886 0x37c0a0803b01ba 0x344085817d021e 0x14a429386810cfe))) (q (q (w 0x148c0b18029012e 0x1dc4452403b8d4a 0x3465cf882a80ab 0x200a06ecc6b0481) (w 0x208c54b882b1642 0x3d63b88a7881bf 0x4063678d070d6d 0x41e4878cb91731)) (q (w 0x20ec42180bf0ae1 0xa205fc849100a 0x148c415410d9252 0x209c1ab882a8227) (w 0x47e3fa811d801e 0x4860078e2d1055 0x307c41b41258fea 0x148c093c00f1056))))))) (q (q (q (q (q (q (w 0x4a63b885271052 0xe241978e1b0ff5 0x10bc2718a8b0f8a 0x1fdc3f98801035a) (w 0x4944cb873f0252 0x148c2948771021a 0xa2086c5271052 0x14ca094ca630172)) (q (w 0x1fdc3fa84dd007a 0x7640948cb91742 0x1d7c5b3832d065e 0x149c08685230da6) (w 0x78443685588253 0x125408e867705aa 0x148c294832d1056 0x20a4094811b021a))) (q (q (w 0xf435b412b8a4e 0x2e8441587f509ba 0x46c095832d0586 0x149c08685230252) (w 0x43626e8866807b 0x6b201ec7710079 0x4ae47481298b1e 0x401e80451049)) (q (w 0x97462d40458562 0x1a9404b8de516ea 0x148c01485290a4e 0x1160228822825f) (w 0x387c55085590dfd 0xb6c52a41318b16 0x18ac2e085db0f3a 0x10bc00086970d32)))) (q (q (q (w 0x41f780708267 0x21e42a585be80e3 0xb741c4861900e2 0x13743e28b4309a6) (w 0x1ea43cf842f0266 0x20c400087b90ea6 0x6843f140719052 0x21543068723025e)) (q (w 0x4be01e852310f6 0x149c29480710359 0x3c1b840718a46 0x1b4c097875f1056) (w 0x1a6426e80010a46 0xac403882470442 0xb140d682cd058a 0x3c4ba4071859a))) (q (q (w 0xac401e8071104a 0x26b409840718002 0xa416282cd00e2 0x14a429386a50fda) (w 0x1c602288230a46 0x40c00089491431 0x2f2c19e837b0eae 0x17f42ac856d15d2)) (q (w 0x6b41568693163e 0x14a429386a504be 0x4be0ec85230052 0x14a429389490239) (w 0x609785230002 0x332c21285b3131d 0xa401e82d103c2 0x16cc2d1412f8a46))))) (q (q (q (q (w 0x113421d4131847a 0x1cd42d98b0e8267 0x3ac0bf814d0482 0x148c29485270d4a) (w 0x4c40de80c70216 0xa429485270bce 0x31e0d581a90a46 0x3ac104817f0481)) (q (w 0x148c01480070216 0x5fc46a8daa81d7 0x4d611c81828263 0x4c46b485230052) (w 0x4c629180290356 0x3ac098818101b9 0x4cc0638e1f0e52 0xab415286930556))) (q (q (w 0x409781ab1742 0x149c41485230052 0x11441180710fda 0x1562000c529104e) (w 0x7640f08ccb03fe 0x13745d0877e808b 0x122c70e806880e3 0x15d400c86130eae)) (q (w 0x25bc0de81b71946 0x5fc0ff855900e2 0x20a40a1815102fa 0x1a9416289db1aae) (w 0xa401e85290a4e 0x2d32034c8ab0a46 0x148c01480451a6e 0x329c67c404580d2)))) (q (q (q (w 0x1aac2ac8a3b03f6 0x14a429386a51c4a 0x402287ec80d3 0x1163b886d28003) (w 0x2262038c5330ebe 0xf8c09189891b96 0x6b40af877c818f 0x14a43408bcd0d82)) (q (w 0xf8c35285230052 0x14dc0638be1165a 0x138c022875f1ab6 0x14a42ad807109ba) (w 0xa45f985230052 0x258c09440c78a46 0x15a42c5853b0ab2 0x1a6294852700d2))) (q (q (w 0x31e29180c71055 0xa3a01dc04f0075 0x2c2c311404f84b2 0x1b3c3ce8259050a) (w 0x19243b640dd851e 0x3ac021898881d7 0xa143248d308253 0x1b3c3ce8e6709ba)) (q (w 0x10bc315812901ba 0x15dc29185290efa 0x3763b885271052 0x1f74427804f10f5) (w 0xec3be877101ba 0x19fc3408c370aee 0x14a42ad80c70916 0xa403486a5007a)))))) (q (q (q (q (q (w 0x2844c2404f8a46 0x2a6c6388a770ab2 0xa42948527186e 0x3ac43440c78a46) (w 0x3763c087710086 0x37433f848b116d 0x21a206ec7710f02 0x3832075c7710e66)) (q (w 0x6b40758add0bb2 0xec727848b179a 0x31c06e87d9012e 0x1a94034804f10be) (w 0x13e29180290a52 0x1a62c7855917d1 0x4e409f80fb098d 0x6f46c985750032))) (q (q (w 0x156429386a5021e 0xbc2063c5230052 0x240ab810b026a 0x297c35280c715fa) (w 0x14a42918029009e 0x2832063c5590a4e 0x37600281ad037a 0x7cc648817f05e1)) (q (w 0xa403480c7035a 0x1a629385290a46 0x55c00481bd0f0d 0x1a40ff82f102fe) (w 0x1a6291802914be 0x6dc0de87870ab1 0x349a063c6a50142 0x3ae291802903fe)))) (q (q (q (w 0x148c01482391999 0x240ab810b0306 0x31c07585590b46 0x149c294804f00d2) (w 0x3c291802914be 0x2092027c0010fda 0x1d6c36882e505f2 0x32a034c1451756)) (q (w 0x2ec60440c79aee 0x34f4078813d0272 0x1a940508181046e 0x1aca075c5230052) (w 0x20d44a48c3b1296 0x1e3c00e40fb801e 0x40c07d86810da6 0x9140de892f0306))) (q (q (w 0xf46b186a501d6 0x4c293804f1052 0x1f4c294882707e2 0x46c00085230052) (w 0x24ac401401d8226 0x20943e983f1003a 0x91c01e8529104e 0x46c02788230226)) (q (w 0x2bf41008558803b 0xd44f040eb8012 0x3ac09e813f01ee 0x4c09e80d902b6) (w 0x14a4352818300ba 0x149c08d804f0002 0x148c01482350466 0x42c08780ea806b))))) (q (q (q (q (w 0x1a9400e8233006a 0x148c01485290a4e 0x6b407b8170803b 0x42c004805303ea) (w 0x90c0dd810f02fa 0x148c014801d0302 0x20ac0348802806b 0x16a034c1e5085e)) (q (w 0x252407d811d07c6 0x1a401a803b1056 0x20a401e8d630026 0x46c000804f0206) (w 0x149c294810b0302 0x212201ac5230052 0x122c41e8a8b1caa 0x80442080ad071a))) (q (q (w 0x20ec41f8009155a 0x42c08780eb006a 0x358c35285290206 0x10bc01e85230052) (w 0x149c08d804f1052 0x4fc7208386806b 0x1a9401d8681003a 0x46c00085230052)) (q (w 0x20ac24980c680d3 0x250c00480f11c3a 0xf4294801d027a 0x10bc00085230052) (w 0x149c08d804f1052 0x4fa063c03500d2 0x6f4121801d0066 0x429180290142)))) (q (q (q (w 0x24bc0ad40338236 0x60c09e805d01b2 0x3662918029012e 0x240788e1d01a1) (w 0x74063813d1286 0x148c0148d630a52 0x46c027803d0002 0xcc06c80350066)) (q (w 0xd408d8001009e 0xd604b81828067 0x912019c0130065 0x24b2063c0a1037a) (w 0x359c5a140d19bca 0x20ac0a180d99ac6 0x1b3a068c18301a2 0x210c0288d6507de))) (q (q (w 0x358c29180d90a32 0x209c41585271052 0x1ee206cc5230a52 0xe2426e84d30ea6) (w 0x2dc004806302e6 0x20a421780131b0a 0x148c01482410a4e 0x42c0be80d901ee)) (q (w 0x74185826b01a2 0xf40008d630482 0x149c08d804f1052 0x148c0148033018e) (w 0x27ac04e8e8a816f 0x148c01480970302 0x366590882a81a3 0x358c06c88c71011))))))))) (q (q (q (q (q (q (q (q (w 0x131c689833a81b3 0x208c06c89a901d7 0x20a4217848b08aa 0x2fc24980d881ef) (w 0x6b42ac8bd701fe 0x24065856d01e6 0xfc3be873506f6 0x1a409f8387115e)) (q (w 0x27ac0688e1d01ee 0x25c0c0801d1996 0xcc06380b7013a 0x13c4148d63085e) (w 0x148c08d80290002 0x1a942938529007a 0x202c27281008003 0x10bc6b180d91056))) (q (q (w 0x1a7a00ec8231052 0x2a84664820f15ca 0xce41487f50b16 0x352a01fc85d10bd) (w 0x2be439185770562 0x13e369878f04b2 0x1fc2034c9af0fb9 0x1a424a87fd009e)) (q (w 0x20a440a8033007e 0x209c21687ec8067 0x429486a50066 0xf431985270a46) (w 0xce00985231056 0xfdc26f833301f1 0x1adc3a783f107f6 0x20ac3e98c5f116e)))) (q (q (q (w 0x8205bc8150ab6 0x122c3fa85690b16 0x89413f8e6b016e 0xf400085270d4a) (w 0x2baa010c0330a46 0x99412f85691866 0x1a40278e46816f 0x2dc6428829102a)) (q (w 0x148c24587f5007e 0x1a942938529007a 0x8440d80330002 0x2054357882a8043) (w 0x42948831104e 0x860108523007a 0xac473880130ad1 0x440a88250e46))) (q (q (w 0x841238523007a 0x22010c7710066 0xcac2ac8e11036e 0x1a941858a5f051a) (w 0x72019c02104d6 0x9ac08f401d817a 0x14a429180010042 0x16cc063403f8a4e)) (q (w 0x2e3c5b5404f8012 0x1a540278cb30466 0xfc708864917c2 0x60c00e814f029a) (w 0x401e85230066 0x149c294830b0ee2 0x8413580970d4a 0x1cc54e85748067))))) (q (q (q (q (w 0x367c29e85eb0466 0xfe12e826b0d4a 0x209441b800f11dd 0xf400480c703ca) (w 0x5440a7814d1046 0x91c04b81830286 0x2032027c0330042 0x4044278881163a)) (q (w 0xcc02780bd0efe 0x148c294824704d6 0x149c0108001007a 0xa3400440338ee2) (w 0x740468e4f035a 0x25c29185290a4e 0x2de04b8db0809f 0x26045d08c4f0941))) (q (q (w 0x162c14188ad0bd2 0x3bc5508ac108a6 0x2fe1aa82410d4a 0x148c05e87f501bd) (w 0x840198751016e 0x2f601e85270002 0x2f40468e4f0459 0x13c1aa8041017e)) (q (w 0x148c0198751016e 0x149c0008529007a 0xce010815f012e 0x8b403b833511c9) (w 0x1d4412186bb1532 0x13e2ac81fc8083 0x74178823303fe 0xf4291804104d6)))) (q (q (q (w 0x57c04b86a50a52 0xcc4f9817d0042 0x13a00ec0010a4e 0x8404b85291916) (w 0x358c08f40418d4a 0x1fb424a811c809f 0x358c41480779056 0x23629385290a46)) (q (w 0x4019803d0082 0x106010826b003a 0x164405bc0130941 0x1a94324869716d6) (w 0x1a942b380b6817b 0x15dc0188830816f 0x2f405b803f0a9e 0x9ac352830b048e))) (q (q (w 0x8cc1788d63009e 0xf4291826b0082 0x840af80970a52 0x4293803302fa) (w 0x2f6c0464031803a 0x8401887510232 0xf400085270066 0x9041aa8b00807f)) (q (w 0x2f6c104803f0486 0x46435d8a9900e6 0x7401887510482 0x25c0af803313e6) (w 0x1a9429385290a46 0x1da00ec0210002 0x20a400085230a52 0xf400e8d150a4e)))))) (q (q (q (q (q (w 0x49c57284a08043 0x842c587ed0026 0x20a400085230d4a 0xf400e8d150a4e) (w 0x20d463684988043 0xc6412800f1056 0x49401880010fd9 0x7468a80210fea)) (q (w 0xf429185271052 0x10bc3ce40018002 0x26743d6885a803b 0xc627789b88043) (w 0x1532019c3e30e3d 0x27c458403d8b86 0x10637587bc807f 0x86010899d1071))) (q (q (w 0x1f4c4188ce71055 0x14a423d86a6809f 0x112c226867280e7 0x14a44aa40779152) (w 0x38c6498546811b 0x14a42388546816f 0x1dc29480b700ee 0x2de3a381c480ef)) (q (w 0x2da05ec0771055 0x1fd43f0846707c6 0x10a408188290232 0x2cdc03b852901c6) (w 0x2f429480e30882 0x2de19c843c80ef 0x1f4c40184e519cd 0x2f648c882b1062)))) (q (q (q (w 0x288a039c07300ed 0x335203bc0730732 0x14a40c440bf8a52 0x2dc1cf805f013e) (w 0x1dc07180730222 0xfe01f83e080bf 0xcdc1b28441017d 0x8c23c80e3087a)) (q (w 0x14a4071803e80e7 0xfe007805f00e6 0x17e3de87431b75 0x1ce37c8d8719b9) (w 0x1fd403bc7710241 0x2fe30f8554816f 0x2502065c51307a5 0x6b201fca25007e))) (q (q (w 0x7fc5358d531c5e 0xae2a987890056 0x214a068c2650485 0x122c44340d99932) (w 0x38e294887081bf 0x181a068c1bb01a1 0x138c68240ef967a 0x15445b86b71c7e)) (q (w 0x3ce048818c80ab 0x3de3c389850385 0x1ada07cce0b0529 0x80456b40fb8946) (w 0x37940dc88fd0012 0x149c3528243142e 0x20aa07fc1a70352 0xbec44041018182))))) (q (q (q (q (w 0x2c3445b850d109e 0x3dc0bf8be28237 0x13141af80270236 0x1df434087710916) (w 0x98c0ed81dd14a6 0x91c0e8826504c2 0xb3400785270d4a 0x3de0148af70a52)) (q (w 0x5fc08fcc270011 0x48650481ff0142 0x22dc42788c90fb9 0x8b208dc77d0236) (w 0x69c01c809701fe 0x78c0c0813e8073 0x1a9434686810486 0x46a092c2cd034e))) (q (q (w 0x2a2409080391472 0x3c0d386a50ee2 0x32bc57b8529059a 0xa407b81250916) (w 0x18f46868bcc81ef 0x3de35280f70ec6 0x284c25e80bf10a5 0x149c35287630c7a)) (q (w 0x47c08d40bf859a 0x8fc04b809d02fe 0x3c02a81e5142e 0x122c2948d490ee2) (w 0x3dc05f8caf024a 0x2043e9411f8052 0x209441784e30426 0x27f416c882b106e)))) (q (q (q (w 0x2a6c53b8003003e 0x20624587710a52 0xb640f28ab705e1 0x46c02a88b7004e) (w 0x122c262808106be 0x7743b8877d0d02 0x994130826303b6 0x2fc08f824703a2)) (q (w 0x149c352852901ee 0x9e01482cd001e 0x1ccc35b8ab11131 0x20ac369875f0a6e) (w 0x9e291802680ab 0x9cc6a5877100a9 0x3c35281c903ba 0x9c2918c670592))) (q (q (w 0x18f43e540558a4e 0x148c16486a500aa 0x284a02ac527004e 0x2ae2040c59b0b26) (w 0x2ec26480bf88a2 0x2040e986a50ec6 0x20629380270a46 0x149c3528c9916b5)) (q (w 0x2ec04085548177 0x1d8a040c6a50ec6 0x20c205fc6a5017e 0x46e62080f797a2) (w 0x3de62080f71049 0x206c6a285b30d29 0xe0c50982b101ee 0x20453980bf0992))))))) (q (q (q (q (q (q (w 0x1d8c31e8d8d0176 0x9c00785270d4a 0x36202ac0550a46 0x1fb2040c5270d4a) (w 0x15441b40bb892a 0x149c60f882880ab 0x3c01387710fda 0x9e291882b00aa)) (q (w 0x854127824b16e1 0x2fe5418a4280ab 0x3104369871b1629 0x380c634833a81b3) (w 0x3de221882b1c92 0x15e468d83ef1a66 0x83441686cb145a 0x8c411781c7106a))) (q (q (w 0xa7435187091356 0x209c1278ce301b2 0x89418b8bd11ce2 0xfac07b8726823f) (w 0x28b40d283e707de 0x20d441682170576 0x93c35189ab1d0e 0xc5c7388ce3053a)) (q (w 0x47c04187d3044a 0xc5c41380d917a2 0x21c04286bc81ef 0x21e07b8830810b) (w 0x15541c18c190bb9 0x284c4b488ed176a 0x3de31e8ab91392 0x281a08fcb4f14f5)))) (q (q (q (w 0x1cdc41641218406 0x1dc421787c50a5a 0x134c29683ce824b 0xd240678108824f) (w 0x1f4c373801d07e2 0x19fc01d87310c56 0x1d043af8bd907ea 0x10435186d303ee)) (q (w 0x20bc1a28a891966 0x3c4a487ed105a 0x10bc0008557024a 0x148c29486a50916) (w 0x20a424684950922 0x6d200ec7710a4e 0x158c2c4857b0022 0x1dbc3bd85510abe))) (q (q (w 0xd1439887270e06 0x1d04093838b071a 0x1a8c02087530eea 0x124424987b90f52) (w 0x8943b88345091a 0x4600e85271052 0x9143be80790195 0x38e44f0825f04ba)) (q (w 0x19ec34082ad035a 0x157c2b18577035e 0x148c29486a50a96 0x149c41483450ab6) (w 0x2a8c4198cb28077 0x1a94544803b08da 0xee013855b0a52 0x554020c3e30bc5))))) (q (q (q (q (w 0x70c4fe80790a3a 0x7d44f08a4d000a 0xaa45c9834503e6 0x15546328aa31716) (w 0x224a065c6a50ab6 0x9743be8ae70086 0x2e2c0658a351362 0x2a8c63280c10552)) (q (w 0x9c01d855516ca 0x156c29185290d4a 0x1d043d48775068a 0x1dc429388290d46) (w 0x442148431106a 0x20a424684930916 0x251a008c01d0a4e 0x1584446403b8a4e))) (q (q (w 0x2daa065c3e307de 0x4964c58ab90b22 0x1b3c60580c11022 0x1dc41c684cf0196) (w 0xf8c2b08de28253 0x14a42458129079e 0x149c4148461004e 0x4a63b886a30e82)) (q (w 0x355435e81471091 0x135402384d7035a 0x50c55c8b8311d6 0x1374297852d068e) (w 0x1f14545812709b6 0x9c248848b071a 0x1b4c3af87b90ea6 0x2ae40a541278ee2)))) (q (q (q (w 0x494060412f89ba 0x302c408812f0a6a 0x1b4c3af81270196 0x20a42458129011e) (w 0x20943b880270a4e 0x178a065c01d0076 0x20741f1888504be 0x10a42308b9315ce)) (q (w 0x23c1c681ad024e 0x1fe4441855509aa 0x1254352848b0196 0x9c00885271052) (w 0x32e3b8801d0076 0x172453785cb0359 0x14a43528af10aa6 0x10c4454125804e))) (q (q (w 0x3a543ef88bd0342 0x38e4474822104ba 0x21443fc84d5035a 0xec01380cb024a) (w 0x122c24a801d0022 0x1dc429388290a52 0x32444c086068023 0x44415401d84be)) (q (w 0x2ec08940118a46 0x149c414801119c6 0xe6c0bb40118542 0x1bc04e814f00c6) (w 0x1aca01dc02903ea 0x2640c240638926 0x233c48e853280df 0x8c2065c87b190a)))))) (q (q (q (q (q (w 0x1dc411741278ee2 0x4be3b883268253 0xc8a098c7710649 0x1dc446d41338ee2) (w 0x4de3b88970826b 0x2a5209dc7711515 0x1dc43cc41418ee2 0x52e3b886f88293)) (q (w 0x1ee20a6c7710f51 0x1dc43de414f8ee2 0x56e3b886a282ab 0x1f220aec771164d) (w 0x1dc463941638ee2 0x5a63b888b682cb 0x1b3a0b5c77116b1 0x1dc45dd416d8ee2))) (q (q (w 0x5c63b88be482df 0x28a20b9c7711141 0x1dc463041778ee2 0x5ee3b88b0282f3) (w 0x232a0c1c7711319 0x1dc44ea41858ee2 0x6463b885f0831f 0x19ba0c9c7710651)) (q (w 0x1dc454341958ee2 0x6663b88b42832f 0x1c8a0cdc7710455 0x1dc4555419d8ee2) (w 0x68e3b88254833f 0xbca0d7c7711669 0x1dc432e41b58ee2 0x6e63b88736836f)))) (q (q (q (w 0x2e7a0dec7711389 0x1dc44ba41c58ee2 0x7263b88bb0838f 0x2f420e6c7710c25) (w 0x1dc42f741d18ee2 0x7763b8828e83b7 0x2fba0efc77117d5 0x1dc424c41e18ee2)) (q (w 0x7a63b88c0a83c7 0x30420fac7710865 0x1dc448241f78ee2 0x1d63b8807483f7) (w 0x1ca0fec7711899 0x1dc402f40738ee2 0xf63b8803c80bf 0x2b20b0c77102c1))) (q (q (w 0x1dc402140ad8ee2 0x80e3b882d28087 0x2952109c7710a99 0x1dc4170421b8ee2) (w 0x4763b8811c843f 0x21a07dc77101f5 0x149c31440878ee2 0x88e2918bae8443)) (q (w 0x37aa113c5230f5d 0x1964579422b8352 0x8be32b8a20845b 0x27fa092c0010249) (w 0x19043aa42318fc2 0x8d63088c308467 0x4a211bc2891599 0x20c211cc13105be))))) (q (q (q (q (w 0x209441788370d42 0x9340418128847b 0x17546158204847f 0x15742fa42058802) (w 0x906022817b0f1e 0xcea125c66d0011 0x94608580f10d86 0x90c6f282010c4d)) (q (w 0x5ca100c265142e 0x5520f0c30d03c2 0x161a129c3451d22 0x4bc6ad829d06de) (w 0x4be38d875f0262 0x95632a88ff0a69 0x2cca0c9c4dd0325 0x85c097425b84ee))) (q (q (w 0x952097c5f90bee 0xf8c41b85c109c6 0x7642cb8ae51582 0x2bac2b484a10c56) (w 0x6b212ac8311c76 0x12a421a42619666 0xcb45d08a6284c7 0x1afc4fa80be84cf)) (q (w 0x24cc2ce40bf8a4e 0x12bc6278c1904ea 0x24045d48c83095a 0x155a136c5270812) (w 0x1222137c99110da 0x9c629388d3171a 0x21443ef81a110ed 0x9ce21b88248343)))) (q (q (q (w 0x52a057c0af0a61 0x149c75342758e4a 0x8e40238cee84ef 0x1c34022871b02f6) (w 0x2ec41540478296 0x19c211cc5231cd6 0x7fe35281ff1ade 0x8e40008a971bb5)) (q (w 0x149c41481550e9e 0x58c41642798542 0x64c0384163904e 0x1141f181fa8327) (w 0x1a1c0e341fb83ee 0x9fe15e80710292 0x64c0fd81911131 0x8e414f883504fe))) (q (q (w 0x298a0c8c5271052 0x1c444e84dd175a 0x9e411c88590136 0x474470860883f7) (w 0x18e2141c297104a 0x1e8429482830136 0x15dc1b684490e4e 0xf8c64e818f0292)) (q (w 0x8e403881690752 0x20ac0c881fb04f2 0x6463f68523001e 0x15542238e3503fd) (w 0x149c7218a2711a2 0x2d5c1b4810483f7 0x55403881690e9e 0x7fe04d8836820b)))))))) (q (q (q (q (w 0x8e455c84dd00e1 0x9e411c81ff0322 0x64600785231056 0x58a0ffcb6b17c1) (w 0x429388290022 0x14c10440018a52 0x75e13281d680a7 0x5a203ec25f00f9)) (q (w 0x24a4000420987f2 0x629181910052 0x64416286211ba5 0x60c41a42398002) (w 0x25244188183905a 0x2dac5e680aa84f3 0x40c88ab91d32 0x30c53d80528157))) (q (q (w 0x137404b8c8904d6 0x1d403881c507c6 0x149c41481910052 0x14e00881ab0a52) (w 0x14c061c77f00e1 0x3c41580538022 0xc2c00e82608507 0x7141f1815f012e)) (q (w 0x644014852900ea 0x4aa130c5271052 0x44130412b8a4e 0xd2130c82b0506) (w 0x2ab4647810b10ae 0x6b4651801d0f2e 0x38740af80971912 0x644014828304c2)))) (q (q (q (w 0x16a00ec6a50002 0xfc473380971bca 0x13741f18bad1c7e 0x14a4000807102d2) (w 0x16e00880358322 0x20ac0c8801d0052 0x8ac5f44261801e 0x27aa115c52704ca)) (q (w 0x42c6f280f1012e 0xb4406e8e090012 0x984095822b035a 0x14a40c88029003a) (w 0x19044e48696803b 0x14a408e422b8002 0x7600e801104c3 0x37943a8803b0011))) (q (q (w 0x57c04b830b035a 0xee29481910052 0x3f404b81c31945 0x6a40c880291c3a) (w 0x14e00e805301fb 0x644014800f00b5 0x3d2029c82b00a6 0x2a2470f80391c3a)) (q (w 0x23a40d682650022 0x14a40c880290002 0x1d202dc053003a 0x75c1f18b3d1c3a) (w 0x20a45c28643035a 0x64401482a70a4e 0x400e805b0aaa 0xf580a6)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1826931),(5,1843357),(6,3033022500816123363345640462213086264139325454),(7,33),(8,14966849625),(9,1777779),(14,9150625515234129346746),(16,1135012671697158205),(18,1053968770534858922),(19,136904164319346),(20,123160269013145),(21,8855495628299160641650),(22,1892567),(23,1139547611097399374),(24,12765709912188188336154),(25,124527071028590871707451480),(26,596754503228506379013688328224),(28,552174456714464264546436595826),(29,70730683852146784691527825),(30,4612203994514123972650),(31,127008090284239),(32,9187564032777598115921),(33,68725986951200),(34,413),(35,140207136345683326276755943755684906229778),(37,12175328513094859710491),(38,445711613335939583000269930630),(39,12987588814957059997728),(40,8265006138415385100321),(41,74962293155679461799575733),(42,37480722140570882396266543),(43,15101296848),(45,5030634339837206866544188093333601),(47,113255066943502),(49,12987052816778589241376),(50,14563901555),(51,102814673166478),(52,8264825971336050040848),(53,72845455256518530608226440),(54,8191291231262745960587),(55,999912927065718929),(56,53332488683552),(57,927820691297132586),(58,74961665660066904733777952),(59,16913268824),(62,1085493966584275117),(64,1099002568859394162),(66,1751943688910684175),(67,74962256289203557771894816),(69,132504104632473),(70,13893066891),(71,335),(73,53199193202678539496857735),(74,968388282986668167),(77,68725987016736),(82,2023599),(85,9335174024612808073373),(86,63227824889878),(87,871585957067741731150019297313),(88,139104060186805),(89,14429593735),(90,114910240563337),(91,1135043460573347992),(92,106114953109672),(93,83569393999959),(94,15828387402309136678944),(95,139103322169489),(96,76171514168235261365592097),(97,9298167905234562252832),(99,127005338452103),(101,106394327572166722704310384),(104,1085494515534733454),(105,842269348861263986),(107,1747449987371507729),(108,8855301882247194730528),(110,8892371074009718390919),(111,63144820787425165611592573603472171040),(113,13892821131),(115,139102583791803),(117,596756922666754781139208569008),(118,47189460052425859396275059923991371802),(119,1085497266796888209),(121,999883789739106439),(122,5132063720829403943409716699562081),(123,626472923997180124048473301106),(124,1139531664017473651),(125,544988887400054809),(126,4888630234606197858167244585140257),(127,552174456714464266745996755058),(128,76171514168235818436411425),(130,34760380886609173727002656),(131,106115422871705),(134,871584749212112526213223555104),(137,1826912),(141,8855301882246926295072),(142,131956429406296),(143,1139543212648317134),(144,9335137998015013806219),(145,9298086833846011830353),(146,1121525515335491759),(147,1360113478899384334),(148,1360113478899417102),(149,72846451641950174560288943),(151,4594454426482128090202614201080816715860148256),(152,1441187618913386528),(153,1441187618913452064),(154,1020099166546597742856454406176),(155,29319845722916825407553568),(157,68725986967626),(160,11806479192865420607517),(164,66528238829624),(165,432),(166,420),(167,416),(169,842269348122902642),(170,428),(173,424),(174,596758433233301074223644999712),(175,127005338443921),(176,4612231017210392829981),(177,1035941171711115351),(178,11806479223652350337056),(179,623994323983012609884549251136),(180,53332220182560),(181,563012083009781840),(182,53332488618016),(183,563016481593065532),(184,544988887132012576),(185,35738154827808),(187,517972787932512298),(188,563003285909995552),(189,26391433527334),(193,614087777295482460293917507616),(194,508963937799495697),(199,66527433523256),(200,1826968),(201,76469022639588679740751904),(202,72543150100213015690051672),(203,6174687258),(204,63228093325338),(205,747746613439932897057971732522),(206,35737886392352),(207,1020135437826175646525613670425),(208,8486511185785705512993),(209,11806461178465904492561),(210,222104838832168),(215,463919145969901590),(218,58830449360938),(219,28723617905),(220,481941790816600143),(222,4169428079254035374094),(224,313095504809186272934324138565507451306119),(226,7600761199081552543776),(227,35738154893344),(228,292759817054060569),(230,8634085146068742012954),(232,508942495779250208),(237,37783101264017565820608544),(238,62129386946608),(239,436897547668365329),(240,4612122903327518466074),(241,9335043359741347110937),(243,436884901942657053),(244,53331683188765),(250,4612203982966097403930),(251,544988887064903712),(253,75264118777690105908158578),(254,1116976274834063392),(255,1139547608345649309),(256,72846451389718905325035662),(257,517964540521439261),(258,8892389111500119843002),(260,508960090112991264),(263,1008923428546789520),(264,1414190210337841178),(265,517973337956999210),(269,128656685760554),(271,4243233067197262110767),(272,1017936123883069554),(273,1139543212648308937),(275,139104395993304),(276,15101255794),(277,139103389343925),(278,9187591067023034753231),(279,9187564045975429071022),(280,999913480378343575),(281,76473413532201053083574386),(282,76473745582602679024566386),(283,4243233054552072863763),(284,1121528813870375093),(285,75264266351642691087638561),(286,623994323982949556188411985952),(287,11142189240628413808657),(288,34156139364758386114945066),(293,999890936296226954),(296,596751179531057169777483210888),(297,463918595677175822),(298,41377211413561592083394495781196800032),(299,16711688345),(301,1085494517749325969),(304,131956429545560),(305,9187586552427485544562),(307,1139547059932111000),(310,1085491219684516033),(311,5132046387854321353888271600787571),(312,9076766467046702727283),(313,864776900563828769),(314,321),(315,136904298914000),(316,5030631862445970980695566952701984),(319,37783396411920546149957657),(320,1121531561641844793),(330,98968060182643),(332,34457595966318064540418088),(339,9003029044094077141106),(348,14429692049),(351,9335137971074227364009),(359,626472924513688943268665294962),(363,931005871429888224074912694385),(371,1414162721943142426),(373,102816216883354),(382,139104396075233),(387,871610736541910247767034945606),(389,98967926202513),(392,5050916748228279694518374927654944),(393,11806564761258609205280),(394,7600761199081552486428),(397,222655064268806),(417,846782119958073996655630303238),(424,132505044328583),(440,12987016787981905813536),(441,16174817455),(457,132504104632488),(459,139103321661585),(469,37480722275687667310362664),(470,136349576077401),(471,15200626076826045120544),(475,139104932864207),(485,12765561274708250542095),(488,1504246261309063182),(489,1504246261309030414),(490,1504245711217672206),(491,14430101639),(495,999912930488664206),(500,123323420671523352985853984),(511,65289816381322892860866696),(514,292764765258981393),(522,132506252378321),(529,8633913992795529773222),(540,118761685409906),(543,121510196109427),(546,921139219441970303187357696050),(551,76171514199764863649734771),(553,75264524642103368145567896),(558,75263749811297729922900116),(562,1540279456911474758),(564,1540279456911376406),(567,126449676312647),(570,126458401448087),(576,972895731106496662),(578,135806129561714),(590,1837521980254421017),(618,1121515066619011186),(619,213311766110280),(620,190221686226970),(636,16174817326),(645,138553499295900),(648,104581381609634144050708506),(650,100949106403997718168330257),(651,1558304301116940314),(653,827020117203354891342584971278),(654,12322888959833724805134),(665,1585320401323098144),(666,1585320401323032608),(672,1085491220020134095),(681,129208120270962),(683,15436898419),(684,15705333875),(692,1121528813870317752),(693,1558298802350678045),(695,1121523866068074662),(703,36573880323514957748928556),(710,9335137998565104918673),(714,132503701938349),(716,76473450479738444485828722),(720,916146359717779714712564809744),(721,5030631862748276263157399928823974),(731,35738087669789),(740,1121525515335147634),(742,7707625169460437423097580949741640),(744,13429788193594314154028),(755,1139544862251368620),(761,1139547610090823794),(762,1657386792527921200),(764,1657386792259289136),(765,1139543212648366280),(767,129205166882955),(776,16712130674),(781,2023470),(782,134705409581170),(784,136905640812658),(785,864776896872423488),(798,139104933027954),(799,136905641074802),(800,139104664068210),(806,1117027413601452147),(819,36574175444396339576037408),(820,1711436585126035516),(825,15101296856),(827,139104932995265),(837,1711436585662906428),(840,121509860958346),(852,626470506292979724547169566835),(863,139103322177681),(869,224853617901608),(870,1139540463198052466),(872,3547451),(874,13577348635934797389872),(875,3318031),(879,3099395317540793450536),(881,3186967),(887,3514653),(888,76165905664395645936861216),(893,9298086840439994327101),(895,74357498236005668575912142),(899,8191349778607792300230),(900,3481903),(901,139104395993303),(902,3547439),(906,13892763783),(910,309519165923789298674753200160),(912,8265069192107898028065),(914,3547457),(918,106115288629401),(919,609136319406684824100871462972),(920,224306009833544),(924,3187019),(926,1117015863091470423),(927,16711688373),(928,3481935),(929,3514703),(932,12953485483),(934,118211392774289),(935,3514711),(936,1040428282691068039),(940,3514715),(947,279807093454708262015361998880),(948,623996742093032377856596476104),(953,118211392782471),(954,3449191),(956,55617229232785142051913864),(958,1080987069696835665),(959,138553498763357),(961,3481963),(962,1135030816055304348),(966,114860719424487788795879453),(968,11806479192865622130720),(971,1085495065290580110),(973,579425459811504062688765771947),(975,3449203),(978,11806208973589243494429),(984,16712081601),(985,292764765259038737),(987,1139544862251368629),(989,596757829582516449792287637680),(993,292766414593589277),(999,5756032738067560767504),(1000,1080969473349263407),(1018,1117015867252736089),(1023,1080981022584717456),(1036,1134992876326314011),(1039,139102248304749),(1040,114363102478471),(1062,103371053648268698405306390),(1073,3383355),(1074,13355960682153647923242),(1075,871584748658467005220858331168),(1077,103371422682229364935557142),(1081,114860719424487788259008541),(1082,9298122867041077305433),(1086,76171477229674284100354108),(1092,1121514518608420979),(1096,16174817296),(1098,1117025214175879373),(1111,8892123369431062618246),(1113,11806208973589042167833),(1114,32989308665882),(1120,14899699866),(1127,1080949679992873053),(1129,1108004270018969750),(1132,11142315338119512449038),(1134,1558308699163517002),(1135,4206091864026900660242),(1137,9298276029012705771609),(1139,96768768532615),(1140,1085496716638412973),(1142,139104596893867),(1144,15100723342),(1145,1139543212648366288),(1146,1139543212648317130),(1147,871585959134056320822714048544),(1150,842269349062525062),(1152,132506252411087),(1153,14899396635),(1155,10268893270),(1157,13892968602),(1159,106114617516185),(1161,136902151053457),(1164,3514721),(1165,36573585072016539659739153),(1169,34156102444237646553415709),(1175,10537361542),(1176,139103322177743),(1178,139103322103961),(1180,139102986444973),(1188,136354475982937),(1190,3416445),(1197,13577312604387052888081),(1198,1139547610090455154),(1203,122058341294227),(1205,999883239177895994),(1206,1053945129088696492),(1207,12550627462),(1211,7453326875124634099821),(1212,76171477328791963172225138),(1214,3383631),(1217,1013431426219999344),(1219,1139547061341233267),(1223,1139547061005746291),(1224,76473450479738993033724076),(1225,9076883578782177681577),(1226,76473708756678420748140659),(1228,16174817453),(1234,5050896939075019366194511887400992),(1235,9150670557827942449320),(1236,132505715417264),(1241,135806129217688),(1242,8523395675534191083655),(1243,76473708761182573151494313),(1244,1558308699163516954),(1246,102816418185331),(1247,8634076139426088599690),(1248,13892763793),(1255,132505379938511),(1256,13892788359),(1257,8191322756459936202887),(1260,1035929630933377194),(1262,9187523510829667721390),(1263,16712130646),(1266,1085481872359063724),(1267,1117028512710705267),(1268,139104060317896),(1270,6346387111169911554186),(1271,16577650802),(1272,16576823382),(1278,8633913992245169733770),(1280,129207784136843),(1281,14430101618),(1283,1139543212648317098),(1285,1139539913442271385),(1287,999901383535984811),(1288,16712130787),(1289,1139547610493157490),(1293,8633913992245169840270),(1294,139104932864145),(1295,3416427),(1297,10268893322),(1299,1121511768487010418),(1301,111225640025575111036100625),(1305,14020088508102268911676),(1306,1035924683063902376),(1310,1080969475833340048),(1311,9150670557827942711496),(1314,9076766471994505019527),(1319,102816418226315),(1323,13892968595),(1324,9150666030585056788624),(1325,113809789468811),(1326,106115355795602),(1328,1139531664957317292),(1330,122056327962763),(1332,9150598492536249622680),(1341,139104396075228),(1342,14020088512500852023325),(1343,123707608735891),(1344,481918149437284378),(1348,129208052736139),(1353,1108012515953549478),(1359,9187586552976301555849),(1360,1121528813870252208),(1363,1121530463204991160),(1364,123709622419609),(1369,1558314197057093658),(1370,235851418779674),(1372,139104932823154),(1373,1139539913509298381),(1374,8523413693780991524998),(1375,84672462856331),(1377,12987052816778052313120),(1378,1139547607271710834),(1379,8670987639222433071242),(1381,8634076139976448901318),(1382,481917599077490714),(1383,122056328028307),(1393,102814606057614),(1394,9335174030110903435433),(1397,1121530463808970968),(1398,132506252443793),(1410,123709823770769),(1411,123709958037712),(1412,135804787269840),(1413,12550815901),(1416,98416425255046),(1419,15101264077),(1421,9335169526511544615112),(1423,139104597450987),(1426,1053937981860438159),(1428,626472622171607639805522198643),(1431,71032878404550149320851595),(1432,1581105),(1433,1085494517749383337),(1435,16711925874),(1437,1761394),(1438,132505379938449),(1439,1558357079218642970),(1442,9298240006267967471818),(1443,80274080784518),(1451,1540294300385599558),(1455,562985691509030944),(1456,13208337187768711700559),(1458,1139547610090717298),(1459,16711688216),(1462,4612194960923368480800),(1467,5030641767175100402922592176300146),(1468,16174817425),(1469,132506990485703),(1470,13577312604387119996975),(1471,1085495067505336465),(1472,12987052816778924843040),(1474,9335169526511208620205),(1476,37783211944482009621430304),(1480,132506990739537),(1483,139104395993295),(1490,13355929156955920621615),(1492,132506252443863),(1494,139102986346610),(1498,76473745564587181741637746),(1500,1504330932227276814),(1502,91282090217190828674506779),(1504,79169199677487),(1505,16711999710),(1506,9187523510829668040878),(1508,136903762043084),(1510,136903761952921),(1513,76171514222288359344644211),(1514,1558308698827866138),(1517,12550594707),(1520,139104932823221),(1531,12618090917005168861206),(1532,13892796561),(1533,114852565058373786924490781),(1534,69521425959608685430431946),(1535,76473745677191467822153941),(1536,76473745677178271937659064),(1537,139104597401773),(1539,4612194984015730008106),(1542,139103993299149),(1546,76473708761182573084483798),(1547,14020088512500852293692),(1550,5050914270538354700687120524247155),(1552,16711688363),(1555,842266599142613106),(1559,9187564043226314031272),(1563,1121523315305160857),(1566,96718677547955175890878481),(1567,1117015860944019485),(1570,76473745677193667248193745),(1573,1711498158918041660),(1576,128655343083563),(1583,28724166703),(1585,10134544470),(1594,1747432393037717551),(1597,1819489987075645487),(1599,74961702850856957110714520),(1600,117580801518797395490889743),(1601,1085491220154286256),(1603,1585335794821431328),(1608,1085463729074946190),(1609,119311374639250),(1610,1035924132972314758),(1619,114912791191690),(1622,116010960453811),(1625,1058470171071824010),(1628,12953493657),(1629,8265006121920630620221),(1630,12953428113),(1633,127008627212377),(1639,508942496047685664),(1642,15503966322),(1644,139104395952301),(1652,14429937811),(1654,128656552321179),(1655,31131758528153741401669642),(1657,1139544861177446556),(1659,129204025663563),(1665,1135030815048302737),(1668,1049465171377447046),(1672,15100723215),(1673,1121528813870227632),(1675,12322933991431280402446),(1678,9150593952648576835612),(1682,136349643120727),(1687,12618090913706633535510),(1695,1818799),(1703,1013431426153570446),(1704,1695919),(1708,8892344075503913148561),(1712,2040023),(1721,131955220553809),(1726,75264709041984614346195125),(1729,68009899714159784504950952),(1733,136353804386393),(1735,14429659278),(1736,122056059527303),(1738,79172421296209),(1741,12618117945200002408470),(1742,12765628834749975322653),(1744,12618036865013211848726),(1747,136905372475561),(1750,1630433370859986986),(1751,1085495067438088337),(1752,86321730273414),(1754,76170591731916102886916241),(1755,132502896590993),(1759,299615645461891771488432029721),(1761,96217603448967),(1762,1824026575072108616),(1763,113812004118673),(1767,113809789468807),(1771,1504311682318065678),(1778,86321931640974),(1783,963885233048445062),(1785,14899699869),(1791,1121528813467713756),(1796,132502896615563),(1800,1139547611030438069),(1802,9335174030110903435477),(1806,1008911880117420065),(1807,139104396075184),(1810,1121528813870252205),(1811,76171514199766513923932334),(1812,1139531664017686696),(1825,102816485367922),(1826,557140121031213908621675118728),(1830,1121528812259319953),(1839,12618036865563303231567),(1841,8855365002463449587776),(1843,1134986277444886544),(1844,9298239962829606625341),(1845,1826902),(1848,136352327991353),(1849,139104395993293),(1851,128658296430691),(1854,114363102445710),(1855,114363102445713),(1857,1035952721415782575),(1858,12766200854577230307354),(1865,15101264080),(1866,139104932954226)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574520 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a2c02888190a21 0x3d43bf802100e2 0x1d6400882a70c56 0x155402281550f6a) (w 0x74294800100b6 0x108a028c82b00a6 0x4e409e81d5182a 0x2740c0800901e2)) (q (w 0x99415f80ff0142 0x42938b85035a 0x27b202dc1910052 0x5fc04b800901e2) (w 0x6b410080a1013a 0x2760c8852911d2 0x39406d845702e9 0xa9c4bc86530526))) (q (q (w 0x14402d809d0aaa 0xa400086a500a6 0x44130801d0322 0xe61858038803b) (w 0x14672f8345060d 0xe600080390321 0x5a40d080510e41 0x1d0c022875f0efa)) (q (w 0x72028c1550e9e 0x243c05c81911972 0x760c8801d0052 0x84415813702cd) (w 0x38446da81010efe 0x27f450d8abf025a 0x108c1238a3d012e 0x12f455380810ace)))) (q (q (q (w 0xb142e482390022 0x40d584d50c42 0x7429481910052 0x1d7c4be851a80a7) (w 0x8408985331712 0x9443158e1d0efe 0x17845e6820f15d6 0x2d46898079012e)) (q (w 0x1e5c30280110012 0x382406e8e2504be 0x644014858b0256 0x9c02981ad0a52) (w 0x20c202dc001003a 0x209c41188031246 0x154c055882f001e 0x14c0d685290be6))) (q (q (w 0x16c000801d004e 0x209c3978830813b 0x1a94010882f106e 0x740c88029024a) (w 0x8604e852900b6 0x8401d877d0479 0x4029809d0182 0x740c88029024a)) (q (w 0x86415852900b6 0x137401dc0fd00e1 0x15540ff8c0d0b3e 0x442628bcd1426) (w 0x64426a82c50456 0x400e8021004e 0x97c12e805080a7 0x23b407b89d90022))))) (q (q (q (q (w 0xa431e8053035a 0x14a429388290322 0x84000801d004e 0x14c3bf803a80a7) (w 0xb1433e859f0022 0x135426286a50c42 0x400e80270322 0x2d84390403b8042)) (q (w 0x9ac077405b8342 0xd43ba805a813b 0x442948829029a 0xec2bb854b0a4e) (w 0x2042aa85d5013a 0xb1433e859f179a 0x8401384c50c42 0x400e84d5097a))) (q (q (w 0xd60c880290d4a 0xa9c0b4863f0081 0x97c2aa80c10022 0x14a40c8802911d2) (w 0xd40d680530042 0xee000801d004e 0x1063bf80110329 0x14e294803b00a6)) (q (w 0x24c1218de50099 0x4402880970616 0xd40d6803b00a6 0x149c41481910052) (w 0x400e80270a52 0x7412b882b0042 0x2ddc34b401d8322 0x149c11086410aa6)))) (q (q (q (w 0x2b8c47e40218002 0x25c6db826b0ea2 0x740c880291c3a 0x7401080c2806b) (w 0xd40c880290022 0x26a422a80ea806b 0x22bc0c0813f0272 0x7cc12f8db71922)) (q (w 0x149c16881ad01ba 0xee0c88029003a 0x264c59980a11bdd 0xee01d80d104ca) (w 0xa429386a5006a 0x10201ac5290322 0x740c880290042 0x309a010c0350a52))) (q (q (w 0x7cc063800902ae 0x1365278001035a 0x39ac70e877d00e9 0xd4010804d02be) (w 0x14a400e81910052 0x40d480d28043 0x149c352803a806b 0xee29481910052)) (q (w 0x4585861d0bcd 0x5a43af80ae80a3 0x440158051008a 0x57c0dd877d0b46) (w 0xd401d804d034e 0x149c294802102a2 0x740c880290002 0x9c31e82ce8043)))))) (q (q (q (q (q (w 0x25dc4d2402b8002 0x20c42bb88370742 0x324c553823b000e 0x188416282390466) (w 0x156c0008a2709aa 0x7409285290a4e 0x2fea01ac1910052 0x1d844018831129a)) (q (w 0x14cc412882f106e 0xac2ca877f0476 0x440928035035a 0xa40108001004e) (w 0x34a01ac191003a 0x84013803502a2 0x740c880290002 0x8847218e828043))) (q (q (w 0x5c3bc40358002 0x5fc0be8c95048a 0xb4451a82eb02ae 0xd40c881ad03e6) (w 0xe470e81c4802f 0x5c2948a4f0022 0xa400e8021006a 0x1f402040118322)) (q (w 0x7ec0d685290056 0xa40008011004e 0x46010801d0322 0x64200bc19d1049) (w 0x440a881531b86 0x740c880290002 0xa400e81071056 0x5b2000c5230322)))) (q (q (q (w 0x6a413d40118796 0x387c58f858d0c9a 0x335200ec5d3130e 0x1c1c56540218002) (w 0xff409a40278002 0xfc414402984b2 0x20a2015c48b0926 0xd641a81f71676)) (q (w 0x14d201cc1ef0335 0xfa201dc3e509e6 0xec15986cb093a 0x1065af88368077) (w 0x173201cc0391105 0x10c04d849b093e 0x13602287b509c6 0xb6c2d585d10369))) (q (q (w 0x1b2c3c587a3088a 0x5343cf82f505ee 0x7ac10a85aa80a3 0x17e410b83aa80a7) (w 0xad415d83190daa 0x26dc2cc405b8af2 0x1d64272801080fb 0xde451f401182aa)) (q (w 0x24e00086a68103 0x2062e9808111e5 0x25e26c8cf70cd1 0x23cc62286471679) (w 0x9ac617409d8ba6 0x3852050caa104b6 0x28459e86ff0952 0x387a050c58b0cae))))) (q (q (q (q (w 0x2ae50389910432 0x282057c4b317a5 0x162c32b809d0ab2 0x1e3c0978172813b) (w 0x45e140a1808a 0x162c5bf87d2816b 0x209c1f18d7307e2 0x30659b82788173)) (q (w 0x3562063c49f0411 0x2ff2068c0010836 0x15140138d4f07b2 0x4204826d1202) (w 0x295c1258a1a804f 0x34e000890b014e 0x2972026c62d0099 0x36e4ae8b6501d2))) (q (q (w 0x242c012805d01a5 0x7bc598817a804b 0x295c544800880bb 0x9a4473818a81a7) (w 0x29e00080a701a6 0x2fe40ec8c0304f9 0x24bc567832f1366 0xe242b58803065a)) (q (w 0x2944118ac70012 0x622052c0010d4e 0x34e000809f1402 0x20a43f681031a5d) (w 0x2941eb89d10e2a 0x302052c55701a6 0x20ac34280a51406 0x8c45fc40a58002)))) (q (q (q (w 0x10c02783e31382 0x20ac052883709c6 0x55448c87590e9e 0x1344173404f8002) (w 0x52c3688287043e 0x33bc18d8236814b 0xe4405280c1834a 0x39dc10985af0b8e)) (q (w 0x6cc0d8814f143e 0x27043e940d3905a 0x60c41a83ad1456 0x20b4418868501b6) (w 0x301c598824081b7 0x34c06d88370b86 0x9440d8c5100ba 0x1e3c027882f0aaa))) (q (q (w 0x20ac411882d008a 0x330c082404f9062 0x466a855b1056 0x3354009803f1052) (w 0x13e000804f078e 0x36e4a4849516cd 0x4c01f8829020a 0x3762ad882b078e)) (q (w 0x20dc02687b11069 0x16942f685570156 0x137453d883681cb 0x252448c8b810136) (w 0x27c43088155106a 0x29c07286a713de 0x29e000804f1056 0x40298bbd0421))))))) (q (q (q (q (q (q (w 0x287c1c880a50182 0x6c40d9870d0da2 0x1740a5814f036a 0x14e4168e770426) (w 0x13741f18bad13c9 0x20d44148b8100c6 0x18e33b89991676 0x2961eb84390011)) (q (w 0x38c05280db1051 0x26c439848b1006 0x1b443da8063106e 0x52c02287591232) (w 0x14c027882b02aa 0x20bc012881b18a2 0x374012c823014e 0x96000802519aa))) (q (q (w 0x283a00fc01f0901 0x13e00087490356 0x2c7a029c3f10085 0x4353811f090a) (w 0x2960008b3680c7 0xcb2053c0011a7d 0x5b426e893914c2 0x306012882b1ae6)) (q (w 0x35cc0608043106d 0x6b2060c0251056 0x18c053826f0162 0x392031c9990ba6) (w 0x10c41a80b906e6 0x20ac2f685a5009a 0x27bc4a4809a8163 0x20dc05886a7166e)))) (q (q (q (w 0x9441580c100c6 0x2f5463140638002 0x6240c58143125e 0xe345dc880300f2) (w 0x5543a187591246 0x20c441788271046 0x2c6000882b1ae6 0x1fb43e984a303bd)) (q (w 0x20d4196872d16f2 0x20ac05886771332 0x2c60128063104e 0x26c55983ad1205) (w 0x5543ac87b1071a 0x2c441b80c10002 0x18c41788271056 0x29401a4063804a))) (q (q (w 0x99a01ac82b1ae6 0xcb43968b79021a 0x19dc4cc81551232 0x2242058c0351056) (w 0x209c415804307e2 0x18c0588837006a 0x32b45b24025804a 0x41f0403592ba)) (q (w 0x2c6000818a80c7 0x120a05cc0010319 0x40c340c18002 0x376000818881b7) (w 0x25aa071c00112cd 0x453440e58002 0x3ae00089b481d3 0x2302077c0011b21))))) (q (q (q (q (w 0x43c240f18002 0x3de0008b2e81eb 0x31fa07ec001160d 0x453240ff8002) (w 0x41e0008df28203 0x3912086c0010f35 0x44df41138002 0x4ae00083de824b)) (q (w 0x37fa036c00100d9 0x4641412d8002 0x4d600089d2825f 0x1ba079c00101e5) (w 0x4102406f8002 0x19cc60e82348003 0x4de13b84af017e 0x102c58280991a9d))) (q (q (w 0x2c5c2108e928273 0x9dc60e8672827b 0xdc1ff4153895e 0x8940df4037821e) (w 0x2a611280a882bf 0x7020b3c225040d 0x8945e24175844a 0x5fe1128ac682fb)) (q (w 0x360a0c0c2251579 0x8946174187844a 0x62e1128b248313 0x2aa0c6c2251651) (w 0x89471340ab844a 0x436112810c8323 0x8ba0cacd511035 0x89452c419b844a)))) (q (q (q (w 0x69e11286a88343 0x25b20dac22513b9 0x29c40d41bb844a 0x13e112804e814f) (w 0x342200ec2250039 0x3da00cc0c50032 0x164460040c5813e 0x96007802481ef)) (q (w 0x6820dfc4dd00ad 0x29c01289350272 0x2fc16b832c8273 0x6143d387d3072e) (w 0x29c09c8827008a 0x20d4418882d0af2 0x13bc04b4139804a 0x1ed4053804f028a))) (q (q (w 0xc0c0db80450eb2 0x208c4188139106e 0x25e012800b1006 0x19cc41b84dd02c1) (w 0x200c4118065044e 0x269a0c2c0250016 0x88c3668a3f030e 0x1f64cc85d300fa)) (q (w 0x102407a80fd0675 0x6012800b0002 0x15c2de84dd1895 0x147412983e30712) (w 0x1d0c00088270106 0xc0c02281550f6a 0x27c4027807d106e 0x1f4c0c280930c36)))))) (q (q (q (q (q (w 0x200c411809701a2 0x20d441680250016 0x24c46ce88268003 0x19cc26e8161106e) (w 0x20bc005880300ca 0x28cc1f181be809f 0x4e441b830302d6 0x200c41188310af2)) (q (w 0x20d441680250016 0x402287b5105e 0x2a04108829880fb 0x51410d8e5f159a) (w 0x122c628805d0362 0x1c2c11384f91052 0x9400588031046 0x1b440aa874f105e))) (q (q (w 0x20da02ec8270296 0x1f4013805d10e6 0x1ed43ac86d1009e 0x20bc02281550296) (w 0x200c41188350002 0x641680250016 0x1f4c41480830379 0x28740538827026e)) (q (w 0x44168025076e 0x1b443c640279062 0x5540a587b50eb2 0x2c401882310c6) (w 0x2940138837004a 0x5140fa40278002 0x29441b84dd0606 0x208c0138677025a)))) (q (q (q (w 0x4012800b1006 0xb410188288003 0x19433984dd1006 0x4411800b0042) (w 0x20473e4001804a 0x9e2068099004b 0x143a027cd4f00ad 0x102402b80fd112a)) (q (w 0x176205804e80af 0xc4c123841b025d 0xcea032c2fb16be 0x19644448bc917fe) (w 0xac45628cf280fb 0x2ae2040c63d03a2 0x25e0e882b1176a 0x25e04b85d91d29))) (q (q (w 0x10a037c14300dd 0x26a021c85b1cc6 0x1ed438d84e301be 0x124c08240d1808a) (w 0x3f62068e7e81bf 0x195c5e680f70d01 0x4b612785f481ef 0xc42021c043109d)) (q (w 0x113c060413789c6 0x4e632b84b70222 0xd20b0c0011049 0x17043b340359c22) (w 0x5ae55c8e9509ba 0x20c1f985a707a1 0x39fa0c2c23f12b6 0x2646d7840d0032))))) (q (q (q (q (w 0x61e24981928033 0x74c07b8bc908a5 0x6240da85df15ca 0x3de2c5856f0336) (w 0x20ac41b84e303b5 0x441288231062 0x2bc5e48d7c8313 0x13e204804e815f)) (q (w 0x744022878f00b5 0x20d44168b6d01b2 0x2094411800f1062 0x16e2d281950002) (w 0x126c02481770305 0x31c01487310112 0x23642e286d71056 0x4b436581a5126a))) (q (q (w 0x20dc738878f0e1a 0x6cc0d882f505ee 0x5ec022814b0af2 0x3645b6824f03a2) (w 0x314441a882d105e 0x2094411800f1062 0x16c0ca8001078e 0x7a407685328053)) (q (w 0x79c3d284e5028a 0x55448c86ef05f2 0x20da024c0450e36 0x26c1f18025804a) (w 0x200c6d883ad02e2 0x441280290092 0x9202dc8351046 0x16c415840900ca)))) (q (q (q (w 0x208c00088250052 0x960ca80450e36 0xbe4540806f0625 0x44128db11006) (w 0x654022871b1046 0x1fb4234890680b7 0xf8c73e819f067a 0x11441a83ad02e2)) (q (w 0x1be08181550e9e 0x16c037804f1055 0x20940148025105e 0x7b467740258002) (w 0xbdc0648129024e 0xc4c004824d05ea 0x1e404c809f0fa6 0x52c38d870d004a))) (q (q (w 0x208c0008825008a 0x62012c195105a 0x9c15c8041048e 0x30f458d88368083) (w 0x2524061404f8fa6 0x106013852b0082 0x20dc02080651055 0x13c013840d012a)) (q (w 0x9e1a880450e36 0x1064108dad147d 0x1dcc1ac8ced00c5 0x28c41a81f71052) (w 0x13c204882a809f 0x20bc02083e30802 0x287c1a8802718a2 0x2094411814f004a)))))))) (q (q (q (q (q (q (q (w 0x3c01481950002 0xfc0828828804b 0xac2ad83c70026 0x20ac0108835004a) (w 0x91c0974025804a 0xa63e180278812 0x200c17c8ccf1062 0x441288230016)) (q (w 0x960078025032a 0x65404b82630101 0xbe4667402b804a 0xb7c0a38046807f) (w 0x3140bf838917aa 0xbd417b807d1052 0x5540b98abb0eb2 0x20c4416824f0312))) (q (q (w 0x208c0128001104a 0x5ea020c557032a 0x3144417824f01a6 0x65400088251062) (w 0x20c2020c8230082 0xae01286110056 0x208c4188b6d106d 0x6540b0802b008f)) (q (w 0x45c522402b8082 0xd441b404f8146 0x20ac418882f0e3a 0x65400088251046) (w 0xac2aa8041004a 0xac05a80248057 0xd632c804e8057 0x91c12680190fa5)))) (q (q (q (w 0x4c052401996be 0x10601283c7005e 0x13e41b865901a1 0x20dc02781370031) (w 0x2094411882b0082 0x9401581950002 0x11c1db80248033 0x960ca801902c2)) (q (w 0x20c4005803f1005 0xae00088251046 0x209441180291005 0x9400c800b0002) (w 0xa040ee4019801e 0x20d432c824f03a2 0x199c00088250026 0x209441880191ae6))) (q (q (w 0x1b7a012c0a70002 0xa740e782f7075e 0x774022848d0922 0x20a408e81d1199e) (w 0x20c46b9824f004a 0x29c00088251046 0x199c05040258032 0x20aa014c3ef049e)) (q (w 0x199c41a4025804a 0x29c0b080191ae6 0x35cc0b586f0807f 0x9400c8823104e) (w 0xfc0538161049e 0x29c015882b1062 0x371463d4025801e 0x2d7c0b282fb182e))))) (q (q (q (q (w 0x1e44124803a8057 0x3144432403b96be 0xac41b818d105e 0x1d7c3da87831586) (w 0x20d4431815b0e36 0x208c4158827105a 0x155c0128001104a 0x42201fc0a70032)) (q (w 0x67c3718bd5019a 0xf8c26b83470792 0x7dc5c08b57015a 0x209401288291292) (w 0x5543ac874f0002 0x208c431875f1586 0x20d400c88271056 0xfc400e8bb88083))) (q (q (w 0x10415c87d30106 0x200c561802b106e 0x1c6c3af87b50e82 0x20d4431815b0092) (w 0x2094411882b104e 0x9401f80190002 0x260c749402b814e 0x200c33987b514fa)) (q (w 0x2c41a801310c6 0xac01285ed1046 0x12540b1402b801e 0x1fcc5fb87f8807f) (w 0x20c1f88dd68083 0xae408887d311a6 0x209c415882913be 0x40451140478032)))) (q (q (q (w 0x11c28a87d301b6 0x24bc009800b1056 0xac0ad8741105a 0x13e0538019104e) (w 0x16bc1d3805502e5 0x20bc6288ba500a2 0xec41b80ab1cee 0x13c3f681c91166)) (q (w 0x56c38d875f0f06 0x198c2f68557008a 0x208c0008825001e 0x94015800b1056) (w 0x13e0538019104e 0x2a4c2fd813906c1 0x57c2ac8e250ae6 0x6461b817d035a))) (q (q (w 0x2bac15686570b16 0x95401280130ad2 0x4027855b0cae 0x20ac053800f0bda) (w 0x4c012802b0016 0x4c0478046809f 0x15a453d8038808f 0xbdc41b84dd0a2a)) (q (w 0x1c343a082b1053a 0x1ecc0b98b5f02da 0xfc4023814b02b6 0x3c07787d3049a) (w 0x20ac4118001104a 0x4c012802b0016 0x13c0538019104e 0x20c1f8805e8073)))))) (q (q (q (q (q (w 0x45c46987d3067a 0x20ac41489df0572 0x11e00c88270026 0x1f4c41b809d02c5) (w 0x77c38d875f0076 0x11c24a80450392 0x209c02780390fda 0x441288231056)) (q (w 0x94005800f0032 0x200a015c0a70056 0x3c411802b0092 0x3a4a01cc001104a) (w 0x1f4c01c882b0836 0x200c17c8173049a 0x2094411800f0026 0x29c01580250002))) (q (q (w 0x246c0068170804b 0xfc411f82f5024e 0xc4c041824d0346 0x1b6438d88350fa6) (w 0x360a5870d008a 0x10c4267808507a9 0xd145c0846509ae 0x3415c88291292)) (q (w 0x1d7c3a0874f1586 0x2094022815b02aa 0x6441388230002 0x36053882b106a) (w 0x208c00080491049 0x36415800d1006 0x33c06a8da11051 0x72c15a88df1676)))) (q (q (q (w 0x71c45a874f0416 0x16dc0a2815502e6 0x34005880305f2 0x208c4138835105a) (w 0x9400c8001104a 0x401280208003 0x940524001801e 0x3616c80018002)) (q (w 0x79441b803d1059 0x200cc82f1062 0x544000402582b2 0xe60ab80008057) (w 0x201dc2f10001 0x7e4000403d85de 0x1260718000808f 0x392027c96f0001))) (q (q (w 0x29fc000400d801a 0x156078800080a3 0x202dcce90001 0xbb4000405f97b6) (w 0x1be083800080cb 0x203ec9bd0001 0x19c00040818bfe 0x216073800080cf)) (q (w 0x2044c1a70001 0x371c000408f8376 0x2360468000812b 0x204a000c1210001) (w 0x215443d889903c2 0x20940f08802812f 0x32ec440409d906e 0x2ae4f380928143))))) (q (q (q (q (w 0x3164168865104d 0x200c4a484e500e1 0x3362728516818f 0x43c020c03f0081) (w 0x2f8403e40cf8206 0x3463be816d09ba 0x4c2062c0c5105d 0x2c4018837061a)) (q (w 0x1e0c06240d3904a 0xd6409240c582b6 0x52c39280d281ab 0x200a072c24701c7) (w 0x7f441240e78282 0x3c6742882881db 0x4064408cbb10f9 0x4164c7821d1329))) (q (q (w 0x6ac04782a90f6d 0x56c3848128811f 0x244c65e81ac820f 0x47603c81068213) (w 0xcec4e78b7b1cfa 0xecc3488457048e 0x79434c86951c3e 0x281c2e9800111ea)) (q (w 0x422000c557014e 0x366c40041098e7e 0xc140994121913a 0x10340354125856a) (w 0x21fc643889c80d7 0x36c00d80a88253 0x2d1c06e401b81ba 0x213c3118370825b)))) (q (q (q (w 0x45c079412f9096 0x4ce1ae82708263 0xf209bcd611051 0x1f209cc005052a) (w 0x4bc127810703ca 0xf458880b900f2 0x29c09680071062 0x4e403781551232)) (q (w 0x4e40a18e848273 0x2e209cc1550eb2 0x2a605380a91622 0x2407980cf1055) (w 0x4720a2c1550e9e 0x19e01d806703ca 0x20c4097811d849e 0x2040aa8919028a))) (q (q (w 0x1bc05a8137014e 0x4dc7088138825f 0xfc00887ea8273 0x93c083882b104e) (w 0x440f28cb28023 0x13c07780cb104a 0x50c01281551232 0x29c0378139025e)) (q (w 0x2d42ab813708be 0xec0f280728023 0x1cc0f280d0825f 0x29c00887d11056) (w 0xa540d581668023 0x14068c03d0076 0x2a6054803c826f 0x4e6418811d1049))))))) (q (q (q (q (q (q (w 0x2409881451051 0x2d405380810272 0x4400c803a828b 0xea00cc0b5028a) (w 0x1f44097414583ca 0x28200cc0a70032 0x246466786fb06e2 0x1dfc0218155012e)) (q (w 0x29c00c81430056 0x11c08640118022 0x1964004803b0102 0x2d400880a70126) (w 0x37200cc0a70272 0x4400c80438146 0x213c31181988033 0x101c40f8b7c808f))) (q (q (w 0x208204bc0a707c6 0x3bc0658097167e 0x1e3c0aa89190eb2 0x11e4148047008a) (w 0x11c04bc0bd02a9 0x24c32c804f0022 0x4600c81430056 0x44023c77f0331)) (q (w 0xac04986591052 0x22008c0190286 0x3c00840198102 0x209c014882a8023) (w 0x209441880870ab6 0x20c2014c011014e 0x47441840a183a2 0x29c412808d0012)))) (q (q (q (w 0x1d3c42640bd8052 0x1cf4738811b02aa 0x1dcc081810f1052 0x29c01480bd1b9e) (w 0x199c61f40298022 0x246441588030a6a 0x233c29a40bd82aa 0x55448c80bd10f6)) (q (w 0x20ac0778d94817b 0x2f4418824f03fa 0xa4015804f104a 0x460078011014e) (w 0xa605380f70321 0xa404081450189 0x4400480810ab2 0x2f618683148103))) (q (q (w 0x2d4415803f0fd9 0x2040248d611052 0x216407d87f0807f 0x1c44718d1d0282) (w 0x39c447b82b90efe 0x52c39281551232 0x2402c80dc8103 0x96c71440598076)) (q (w 0x2a41f184dd19b2 0x5a40388077007a 0x4402d87f5000e 0x2ac02c8049007e) (w 0x20ac02c803f00b6 0x209c02987d2800f 0x1d3c06780f3106e 0x2844414811f02aa))))) (q (q (q (q (w 0x4404980b50cb2 0x934412403f800e 0x2e403c81070fa6 0xec0f281170262) (w 0x15945c8807480a7 0x47c2e98093003a 0x6a00ec011014e 0x6e00180b701de)) (q (w 0x6c08f801d0aad 0x29c01f80531052 0x29c06880070022 0x20ac00380050006) (w 0x9340b787e6800b 0x1e0b681730246 0x213c42c804d10b5 0x6402f80da8037))) (q (q (w 0x2e201fc0050086 0x10e04c80fd08fa 0x296c030847d00c5 0x261c01d81670316) (w 0x117201dc0930cb2 0x1ac0d680af0556 0xcec3b48e4d153e 0x454004806d0a16)) (q (w 0x2e41a6847508f2 0x1d3420680fd0086 0x15640c080950132 0x399c07d4043814e) (w 0x1ecc3f387dd0f9a 0x4446b08e71104a 0x44053803b0086 0x19a026c005007e)))) (q (q (q (w 0x296c00488251782 0x29c01d8043009a 0xee01f8011000a 0x46406e809f0019) (w 0x34070803c801b 0x1682006c0050076 0xf40338285049a 0xa4412814d0f3e)) (q (w 0x242ac8011014e 0x3452d80b90132 0x1401f803b1052 0x20d467780de807b) (w 0x20ac14e820d03e2 0x20bc0ce8107024e 0xf441283131782 0x1e404c80090192))) (q (q (w 0x1c340068a5b0172 0xec414814b0e4a 0xfc00283c7014e 0x140018136800b) (w 0x21aa001c0a7007e 0x2d43fa80b7003a 0x5543a7810f0206 0xc02781171052)) (q (w 0x14020882a800b 0x43c41481550e9e 0xc0278103022e 0xe432f8132800b) (w 0x1c05e8122801b 0x6c29a808101de 0x34000877f0202 0x29c6b081551232)))))) (q (q (q (q (q (w 0xc027802b0bda 0x1600285a50022 0x14414801d1055 0x2740804007816a) (w 0xac0a180b5000e 0x402340078006 0x440028829000e 0x16001802b0286)) (q (w 0x20ba003c1170019 0x20ac4138803019a 0x50c00281550eb2 0xa002c0030056) (w 0x14d4080400d809e 0xf8c48c80010efe 0x18c73e8155073e 0x1c01a83590256))) (q (q (w 0xac012800d0146 0x3600880050006 0x42e989e901d5 0x18a000c0a306a2) (w 0x3ac1ad8401073e 0x279c009802e8037 0x9404980010036 0x13c02380a3078e)) (q (w 0xac0a180111052 0x3c00680050006 0xe02780548003 0x32cc0f28b3100e5) (w 0x1c0538557004a 0x400180b300aa 0x3584082807c800b 0x137428b400d811e)))) (q (q (q (w 0x3404480f9104e 0x360aa87590286 0x460608429032d 0x266400a872d027d) (w 0x4432c88671b1e 0x14440e681790916 0x20bc006877f012e 0x1d6448c80b3000a)) (q (w 0x4053811702aa 0x15401c802b0286 0x11c41440058006 0x50c0158005010a) (w 0x263a002c00100aa 0x552006c0650b6a 0xa54006877f156a 0x39f41c481750352))) (q (q (w 0xd640598d8f026a 0x13c0518007022e 0x50c00280a71ac2 0x1e02a80390056) (w 0x1c02780a301a9 0x1e0028055004a 0x20aa006c10b01b5 0x12c09d40118186)) (q (w 0x35c21789b90e72 0x5b443a848d07ee 0x1a441581550eb2 0x169441483c70022) (w 0x21400c800d0efe 0x1bc0028bf9000e 0x1d6446e40118002 0x1dfc031838902aa))))) (q (q (q (q (w 0x440518dcf0046 0x20a4042800500de 0x22008c001000e 0x660028009811a) (w 0x20ac41480bb00e1 0x1c042806f0efe 0x4dc0008019001a 0x140538011011a)) (q (w 0x50c0158046800b 0x1c0428829000a 0x13a000c00f0002 0x1ecc3e9400593a2) (w 0x1fa2003ce71104a 0x363d981c70f9e 0x34a008ce71104a 0x2f0403940198fa2))) (q (q (w 0x614418401b904a 0x106c6538b44803b 0x2b42458e93162e 0x2cc05888290206) (w 0x28742ab80030122 0x402a8025016a 0x1afc24580ac8047 0x2c408180b31052)) (q (w 0x362017c0010122 0x2c24287403b9cd2 0x2bb420d80e90126 0xbc41281d10076) (w 0x29c00180b31ce2 0x8c00080550056 0x9cc00c4023801e 0xbe26e81988033)))) (q (q (q (w 0x6a00cc7250031 0x2d42ab8cb303ca 0x8c02a8025014e 0xbf43e880168037) (w 0xac1398001014e 0x6c738802300aa 0xac1398010802f 0x29c011801b002e)) (q (w 0x2cc078401180aa 0x50c62f8759009e 0x5e0088055014e 0x317c3ac8d6101e1) (w 0x29c02a81430022 0x1f4c12680e28023 0x4400380a68037 0x154015801704e6))) (q (q (w 0x1ffc01b8420800f 0x89c58b8e930006 0xe401583971416 0x46000800700aa) (w 0x34189831901c5 0x52c3928825001b 0x4400180ef001e 0x1c02a802b014e)) (q (w 0x743e940118002 0x317c3a1882f104e 0x1143c7814b0e1a 0x89c7398aa8802f) (w 0x2092011c001003b 0xe5c0538011002e 0x4600380230002 0x3c0a587250019))))))))) (q (q (q (q (q (w 0xac412804f01de 0x405380070022 0x54c0d0400780aa 0x29c04280bf0e16) (w 0x1a006c001000e 0x4c09e40118212 0x369c1c9401781ea 0x1540158011002e)) (q (w 0x4003873f001a 0x5e01881208023 0x200c0aa874f0eb2 0x2cc47888290206) (w 0x340a180030122 0x4402a802b0002 0x114400f88f08047 0x45c21f88950a1e))) (q (q (w 0x154015802d1752 0x4c339401f8002 0x7c414819909ba 0x29c01180030342) (w 0x4003800d0286 0x44a006c01100aa 0x43c47880150026 0x1c0068cb9009e)) (q (w 0x2003c0550002 0x3b2006c007076e 0x28c02e82730fa2 0x29c0068b97009e) (w 0x1c00080550056 0x2e5c05f81a0801b 0x29c0068085076e 0x62006c0070002)))) (q (q (q (w 0xc051814b00ba 0x1c02a802b014e 0x1502008c001001a 0x35841168829005e) (w 0x15400081430126 0x1eea009c0070022 0xa41a8803501ca 0x346818273009e)) (q (w 0x400880550056 0x60098559000e 0x4610873f00f9 0x45c00b88288003) (w 0x1c543a787590206 0x4401800302aa 0x1540158143001a 0x1540038005000e))) (q (q (w 0x82001cb3b0003 0x2c07340058002 0x40524007906e 0xa8c2bf888a801b) (w 0x9241d484490d0e 0x7dc0a4818f1702 0x4a40e3819d1056 0x61c05380450ebe)) (q (w 0x3c41588350042 0x39c400188290fea 0x464128001001a 0x29c6df8b3b1b15) (w 0x20d43f6800f0002 0x1b3420a815c8027 0x9d400340158ba6 0x27c46928015000f))))) (q (q (q (q (w 0x20b400988310126 0x39c400788350042 0x444128001001a 0x2fc20287d28027) (w 0x39c405388250fda 0x31d200ac011001a 0x94c0dc84dd1902 0x20b41c681e3024a)) (q (w 0x20bc3f688351006 0x1c6c3ac800b104e 0x20a40228155033a 0x29c0098825002a) (w 0x4400080211ce2 0x39c44128007001a 0x1e007800d0022 0x209473880a1014d))) (q (q (w 0x9c415400b801a 0x2cec6c5819d0326 0x3473888350016 0x464128001000e) (w 0x9fc415802701c5 0x20d441b8a031b16 0x1c006800b0fda 0x3c00888250002)) (q (w 0x2e0008228800f 0x20a441b84950135 0x1fb44158003010a 0x2e0058003800e) (w 0x1d040818d1107a5 0x3fc0ad81af07c6 0x20a41a2808501ea 0x1bc413800d1b16)))) (q (q (q (w 0x1c005882d0006 0x1140194011800a 0x3d441880ff0af2 0x20b4001806f00ae) (w 0x20d40088085000a 0x2c003800d1b16 0x13c0964003801e 0x1e00180ef0092)) (q (w 0x459d80a5018d 0x2e007806f1056 0x14412801d010d 0x2c0538935001a) (w 0x11bc68b400d8006 0x1c00d88248023 0x3c006800b014e 0x264e88008801b))) (q (q (w 0xd0a007c0070fa5 0x1ec47888610206 0x20a403c808300fe 0xe8c24581550e9e) (w 0x21407a813d1552 0x459d800500de 0x34001800b000e 0x20c2003c00f014e)) (q (w 0x3c00388270022 0x5543a18829000a 0x32e404580011676 0x144004800d0006) (w 0x30016 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h27 h55 h59 h61 h79 h80 h91 h94 h95 h109 h119 h125 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u45 := (R (R (R Z4040 u27 27) u91 91) u109 109)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have good : Claims4 f s2574520 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3939,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1065,Z2040,Z2904⟩,⟨⟨Z307,Z4140,Z307,Z307⟩,Z1233,Z2218,(R Z3122 u128 128)⟩,⟨(R Z510 u66 66),Z1509,Z2371,Z3498⟩,⟨(R u79 Z768 79),(R u98 Z1838 98),Z2664,Z3803⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4030,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1115 82),Z2060,(R Z2959 u125 125)⟩,⟨(R u79 Z343 79),(R u18 Z1303 18),Z2241,(R u63 Z3246 63)⟩,⟨Z573,Z1628,(R u127 Z2416 127),Z3617⟩,⟨Z797,(R (R Z1904 u97 97) u109 109),(R Z2697 u114 114),Z3848⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4060,(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R Z1179 u95 95) u119 119),(R (R Z2116 u97 97) u109 109),Z2995⟩,⟨Z402,Z1432,Z2267,Z3321⟩,⟨(R Z617 u80 80),Z1752,(R Z2482 u128 128),Z3684⟩,⟨(R (R Z965 u81 81) u91 91),(R u98 Z1949 98),Z2753,Z3881⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4108,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1213,Z2172,(R Z3068 u91 91)⟩,⟨(R u65 Z446 65),(R Z1469 u61 61),(R u45 Z2331 45),Z3418⟩,⟨Z675,(R Z1794 u97 97),(R (R Z2619 u55 55) u59 59),Z3759⟩,⟨(R u82 Z1011 82),(R Z2010 u119 119),Z2794,Z3913⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3949,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R Z1074 u81 81),Z2045,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R Z322 u15 15),Z4156,(R Z322 u15 15),(R Z322 u15 15)⟩,Z1254,Z2222,(R Z3198 u61 61)⟩,⟨(R (R Z533 u15 15) u27 27),Z1514,(R Z2377 u109 109),Z3540⟩,⟨(R (R (R u79 Z774 79) u80 80) u95 95),Z1852,(R Z2673 u50 50),Z3816⟩⟩,⟨⟨⟨Z141,(R (R Z4039 u27 27) u91 91),Z141,Z141⟩,Z1146,Z2064,(R Z2964 u125 125)⟩,⟨Z349,(R u82 Z1323 82),Z2252,(R u63 Z3265 63)⟩,⟨Z593,Z1632,(R u127 (R u79 Z2428 79) 127),Z3632⟩,⟨(R u82 Z907 82),(R u34 Z1916 34),(R (R Z2721 u55 55) u61 61),Z3859⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4064,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1184,(R u34 Z2134 34),Z3004⟩,⟨Z406,Z1438,Z2271,Z3327⟩,⟨(R u45 Z638 45),Z1765,(R (R Z2487 u80 80) u128 128),Z3718⟩,⟨(R u18 Z974 18),Z1959,Z2767,Z3885⟩⟩,⟨⟨⟨Z275,Z4113,Z275,Z275⟩,Z1217,(R Z2195 u59 59),(R Z3092 u59 59)⟩,⟨(R u65 Z452 65),Z1490,(R u45 Z2336 45),Z3432⟩,⟨Z695,(R u34 Z1800 34),Z2635,Z3763⟩,⟨Z1027,Z2016,(R Z2804 u114 114),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3956,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1083 18),Z2052,Z2922⟩,⟨⟨(R u79 Z331 79),Z4160,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1280,Z2228,Z3220⟩,⟨(R u79 Z545 79),(R u63 Z1557 63),Z2382,Z3589⟩,⟨Z789,(R u45 Z1872 45),Z2681,Z3827⟩⟩,⟨⟨⟨(R Z165 u2 2),(R (R Z4046 u27 27) u91 91),(R Z165 u2 2),(R Z165 u2 2)⟩,(R Z1154 u55 55),(R u45 Z2077 45),Z2969⟩,⟨Z378,Z1394,Z2256,(R u63 Z3269 63)⟩,⟨Z600,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2456,Z3641⟩,⟨Z924,(R u98 Z1932 98),Z2732,Z3866⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4073,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1192,(R u98 Z2154 98),(R Z3016 u114 114)⟩,⟨(R u1 Z423 1),(R Z1442 u91 91),(R u45 Z2294 45),Z3339⟩,⟨(R u79 Z647 79),Z1779,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3733⟩,⟨(R u82 Z997 82),(R Z1982 u55 55),(R Z2779 u50 50),Z3900⟩⟩,⟨⟨⟨Z287,Z4120,Z287,Z287⟩,Z1224,Z2200,Z3099⟩,⟨Z486,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2341,Z3458⟩,⟨(R (R Z718 u80 80) u94 94),(R u34 Z1814 34),(R Z2643 u119 119),Z3774⟩,⟨Z1039,Z2020,Z2878,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3960,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1103 82),Z2056,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u79 Z335 79),Z4164,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u18 Z1293 18),Z2233,(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨(R Z562 u91 91),Z1617,(R u63 (R u45 Z2394 45) 63),Z3613⟩,⟨Z793,Z1894,Z2692,Z3831⟩⟩,⟨⟨⟨Z184,Z4050,Z184,Z184⟩,Z1167,Z2106,(R Z2990 u50 50)⟩,⟨Z395,Z1411,Z2261,(R u63 Z3273 63)⟩,⟨(R Z612 u80 80),(R u98 Z1739 98),Z2462,Z3661⟩,⟨Z949,(R u98 Z1942 98),(R (R Z2747 u119 119) u125 125),Z3875⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4077,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1202,(R u98 Z2161 98),(R u127 Z3050 127)⟩,⟨(R u65 Z437 65),Z1447,(R (R u45 Z2300 45) u61 61),Z3392⟩,⟨(R u79 Z658 79),Z1790,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3739⟩,⟨(R u82 Z1007 82),Z1997,Z2787,Z3906⟩⟩,⟨⟨⟨Z300,Z4136,Z300,Z300⟩,Z1228,Z2211,Z3113⟩,⟨Z498,Z1503,Z2367,Z3491⟩,⟨(R (R Z723 u80 80) u94 94),(R u98 Z1828 98),Z2652,Z3793⟩,⟨Z1057,Z2028,(R Z2884 u55 55),Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3944 u27 27) u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1069,Z2042,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z310,Z4153,Z310,Z310⟩,Z1234,Z2219,(R Z3123 u128 128)⟩,⟨Z512,Z1510,Z2374,Z3506⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u98 Z1839 98),Z2665,Z3806⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4034 u27 27) u91 91),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1121 82),Z2061,(R Z2960 u125 125)⟩,⟨(R u79 Z344 79),(R u18 Z1306 18),Z2242,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z581,Z1629,(R u127 (R u79 Z2418 79) 127),Z3618⟩,⟨(R Z801 u15 15),Z1905,(R Z2699 u114 114),Z3849⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4061,(R Z193 u66 66),(R Z193 u66 66)⟩,(R (R Z1180 u95 95) u119 119),Z2117,Z2997⟩,⟨(R Z403 u80 80),Z1433,Z2268,Z3323⟩,⟨Z618,Z1754,(R (R Z2484 u80 80) u128 128),Z3686⟩,⟨(R (R Z967 u81 81) u91 91),(R u98 Z1950 98),Z2755,Z3882⟩⟩,⟨⟨⟨Z244,Z4109,Z244,Z244⟩,Z1214,Z2174,Z3071⟩,⟨(R u65 Z447 65),(R Z1470 u61 61),(R u45 Z2332 45),Z3422⟩,⟨Z687,(R Z1795 u97 97),(R (R Z2620 u55 55) u59 59),Z3760⟩,⟨(R u82 Z1012 82),Z2011,Z2795,Z3914⟩⟩⟩,⟨⟨⟨⟨Z88,Z3950,Z88,Z88⟩,(R u18 Z1077 18),Z2046,(R Z2911 u128 128)⟩,⟨⟨(R u79 Z328 79),Z4157,(R u79 Z328 79),(R u79 Z328 79)⟩,(R (R Z1259 u17 17) u27 27),Z2223,(R Z3199 u61 61)⟩,⟨(R u79 Z539 79),Z1515,(R Z2378 u109 109),Z3542⟩,⟨(R (R (R u79 Z775 79) u80 80) u95 95),(R u45 Z1854 45),Z2678,Z3817⟩⟩,⟨⟨⟨Z146,(R (R Z4041 u27 27) u91 91),Z146,Z146⟩,(R Z1151 u55 55),(R u45 Z2065 45),Z2965⟩,⟨Z353,(R u82 Z1328 82),Z2253,(R u63 Z3266 63)⟩,⟨Z594,(R (R (R Z1654 u94 94) u95 95) u128 128),Z2435,Z3633⟩,⟨(R u82 Z910 82),(R u34 Z1917 34),(R (R Z2722 u55 55) u61 61),Z3860⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4067,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1187,(R u98 Z2145 98),Z3007⟩,⟨(R u1 Z415 1),Z1439,Z2273,Z3328⟩,⟨(R Z639 u15 15),(R Z1769 u33 33),Z2488,Z3719⟩,⟨(R u18 Z981 18),Z1962,Z2768,Z3886⟩⟩,⟨⟨⟨Z276,Z4115,Z276,Z276⟩,Z1218,(R Z2196 u59 59),(R Z3093 u59 59)⟩,⟨Z455,(R (R Z1494 u94 94) u95 95),(R u45 Z2337 45),Z3445⟩,⟨Z702,(R u34 Z1810 34),Z2640,Z3764⟩,⟨Z1032,Z2017,(R Z2805 u114 114),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3957,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1088 18),Z2053,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z332,Z4161,Z332,Z332⟩,(R (R Z1282 u81 81) u91 91),Z2229,(R (R Z3224 u125 125) u128 128)⟩,⟨Z547,(R u63 Z1562 63),(R u63 (R u45 Z2385 45) 63),Z3591⟩,⟨Z790,(R Z1875 u33 33),Z2682,Z3828⟩⟩,⟨⟨⟨Z172,(R (R Z4047 u27 27) u91 91),Z172,Z172⟩,Z1156,(R u45 Z2083 45),Z2971⟩,⟨Z383,Z1406,Z2257,(R u63 Z3270 63)⟩,⟨Z601,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2458,Z3642⟩,⟨Z936,(R u98 Z1936 98),Z2733,Z3868⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4074,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1197,(R u98 Z2157 98),(R Z3017 u114 114)⟩,⟨(R u1 Z424 1),(R Z1443 u91 91),(R (R u45 Z2297 45) u61 61),Z3341⟩,⟨Z650,Z1780,Z2525,Z3735⟩,⟨(R u82 Z998 82),(R Z1983 u55 55),Z2781,(R (R Z3901 u27 27) u91 91)⟩⟩,⟨⟨⟨Z288,Z4122,Z288,Z288⟩,Z1225,Z2204,Z3101⟩,⟨Z488,(R (R Z1499 u95 95) u125 125),Z2343,Z3469⟩,⟨(R Z719 u80 80),Z1824,(R Z2645 u119 119),Z3784⟩,⟨Z1051,Z2021,(R Z2880 u55 55),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),(R (R Z4017 u27 27) u91 91),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1108 82),Z2057,Z2940⟩,⟨⟨Z336,Z4166,Z336,Z336⟩,(R u18 Z1297 18),Z2235,(R (R Z3229 u94 94) u128 128)⟩,⟨Z565,Z1618,(R u63 (R u45 Z2396 45) 63),Z3614⟩,⟨Z794,(R (R Z1899 u97 97) u109 109),Z2693,Z3832⟩⟩,⟨⟨⟨Z185,Z4053,Z185,Z185⟩,(R Z1176 u95 95),(R (R Z2111 u97 97) u109 109),(R Z2991 u50 50)⟩,⟨Z398,Z1412,Z2262,(R u63 Z3274 63)⟩,⟨(R Z613 u80 80),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2463,Z3680⟩,⟨Z950,(R u98 Z1943 98),(R (R Z2748 u119 119) u125 125),Z3877⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4078,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1210,(R u98 Z2163 98),(R u127 Z3055 127)⟩,⟨(R u65 Z440 65),Z1452,(R (R u45 Z2302 45) u61 61),Z3399⟩,⟨(R Z669 u109 109),Z1791,Z2594,Z3741⟩,⟨(R u82 Z1008 82),(R Z2005 u119 119),Z2788,Z3907⟩⟩,⟨⟨⟨Z303,Z4137,Z303,Z303⟩,Z1229,Z2212,(R Z3118 u128 128)⟩,⟨Z501,Z1504,Z2368,Z3493⟩,⟨(R u79 Z761 79),(R u98 Z1829 98),Z2654,Z3799⟩,⟨Z1058,Z2029,Z2897,Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3945,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1070 u81 81),Z2043,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z316,Z4154,Z316,Z316⟩,Z1235,Z2220,Z3177⟩,⟨Z516,Z1512,Z2375,Z3536⟩,⟨(R (R u79 Z772 79) u80 80),(R u98 Z1840 98),(R Z2670 u50 50),Z3808⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4035 u27 27) u91 91),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,Z2062,(R Z2961 u125 125)⟩,⟨Z345,(R u82 Z1316 82),Z2243,(R u127 Z3258 127)⟩,⟨Z588,Z1630,(R u127 Z2425 127),Z3619⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1906 34),Z2700,Z3854⟩⟩,⟨⟨⟨Z194,Z4062,Z194,Z194⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2125 34),Z2998⟩,⟨(R Z404 u80 80),Z1436,Z2269,Z3324⟩,⟨(R u45 Z628 45),Z1763,(R (R Z2485 u80 80) u128 128),Z3688⟩,⟨Z970,Z1955,Z2756,Z3883⟩⟩,⟨⟨⟨Z249,Z4110,Z249,Z249⟩,Z1215,(R Z2191 u59 59),Z3086⟩,⟨(R u65 Z449 65),(R Z1471 u61 61),(R u45 Z2333 45),Z3427⟩,⟨Z692,(R Z1796 u97 97),Z2622,Z3761⟩,⟨Z1023,Z2013,Z2799,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3952,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1081 18),Z2047,Z2912⟩,⟨⟨Z329,Z4158,Z329,Z329⟩,Z1267,Z2224,(R Z3200 u61 61)⟩,⟨Z542,Z1516,(R Z2379 u109 109),Z3543⟩,⟨(R (R u79 Z776 79) u95 95),(R u45 Z1866 45),Z2679,Z3823⟩⟩,⟨⟨⟨Z158,(R (R Z4044 u27 27) u91 91),Z158,Z158⟩,(R Z1152 u55 55),(R u45 Z2070 45),Z2966⟩,⟨Z374,(R u82 Z1329 82),Z2254,(R u63 Z3267 63)⟩,⟨Z595,(R (R (R (R Z1655 u80 80) u94 94) u95 95) u128 128),Z2446,Z3637⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1918 34),(R (R Z2724 u55 55) u61 61),Z3861⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4068,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1190,(R u98 Z2148 98),(R Z3013 u114 114)⟩,⟨(R u1 Z417 1),Z1440,Z2275,Z3335⟩,⟨(R u79 Z645 79),Z1777,Z2499,Z3721⟩,⟨(R u18 Z983 18),Z1965,(R Z2776 u50 50),Z3895⟩⟩,⟨⟨⟨Z277,Z4118,Z277,Z277⟩,Z1222,Z2197,(R Z3094 u59 59)⟩,⟨(R Z483 u2 2),(R (R (R Z1495 u94 94) u95 95) u125 125),(R u45 Z2338 45),Z3451⟩,⟨Z704,(R u34 Z1811 34),(R Z2641 u119 119),Z3765⟩,⟨Z1037,Z2018,Z2859,(R (R Z3923 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3958,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1089 18),Z2054,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z333,Z4162,Z333,Z333⟩,(R (R Z1285 u81 81) u91 91),Z2230,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨(R u79 Z551 79),(R u63 Z1568 63),(R u63 Z2388 63),Z3596⟩,⟨Z791,Z1881,Z2690,Z3829⟩⟩,⟨⟨⟨Z175,(R (R Z4048 u27 27) u91 91),Z175,Z175⟩,Z1158,Z2093,Z2977⟩,⟨Z386,Z1407,Z2258,(R u63 Z3271 63)⟩,⟨Z607,(R u98 Z1735 98),Z2459,Z3644⟩,⟨(R (R Z938 u17 17) u27 27),(R u98 Z1937 98),Z2736,Z3873⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4075,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1199,(R u98 Z2158 98),(R u127 Z3045 127)⟩,⟨(R u1 Z426 1),(R Z1444 u91 91),(R u45 Z2298 45),Z3357⟩,⟨Z652,Z1781,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3737⟩,⟨(R u82 Z999 82),(R Z1984 u55 55),Z2782,Z3902⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4123,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1226,Z2205,Z3111⟩,⟨Z491,Z1501,Z2345,Z3471⟩,⟨(R (R Z720 u80 80) u94 94),(R u98 Z1826 98),(R Z2646 u119 119),Z3787⟩,⟨Z1052,Z2025,(R Z2881 u55 55),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4019,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1109 82),Z2058,Z2947⟩,⟨⟨(R u79 Z340 79),Z4167,(R u79 Z340 79),(R u79 Z340 79)⟩,(R u18 Z1299 18),Z2236,(R u63 Z3235 63)⟩,⟨Z568,Z1620,(R u63 Z2399 63),Z3615⟩,⟨Z795,(R (R Z1900 u97 97) u109 109),(R Z2695 u114 114),Z3835⟩⟩,⟨⟨⟨Z186,Z4054,Z186,Z186⟩,(R (R Z1177 u95 95) u119 119),(R (R Z2112 u97 97) u109 109),Z2992⟩,⟨(R Z400 u80 80),Z1413,Z2265,Z3317⟩,⟨(R Z614 u80 80),Z1746,Z2466,Z3682⟩,⟨Z962,(R u98 Z1944 98),(R (R Z2750 u119 119) u125 125),Z3879⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4103,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1211,Z2166,(R u127 Z3056 127)⟩,⟨(R u65 Z441 65),Z1453,Z2329,Z3412⟩,⟨Z671,Z1792,Z2598,Z3756⟩,⟨(R u82 Z1009 82),(R Z2008 u119 119),Z2789,Z3909⟩⟩,⟨⟨⟨Z304,Z4138,Z304,Z304⟩,Z1231,Z2216,(R Z3119 u128 128)⟩,⟨Z504,Z1506,Z2369,Z3495⟩,⟨(R u79 Z763 79),(R u98 Z1836 98),Z2655,Z3800⟩,⟨Z1063,Z2031,Z2898,Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3946,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1072 u81 81),Z2044,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z319,Z4155,Z319,Z319⟩,Z1242,Z2221,Z3196⟩,⟨Z521,Z1513,(R Z2376 u109 109),Z3538⟩,⟨(R (R (R u79 Z773 79) u80 80) u95 95),(R u98 Z1841 98),(R Z2671 u50 50),Z3813⟩⟩,⟨⟨⟨Z139,(R (R Z4038 u27 27) u91 91),Z139,Z139⟩,Z1135,Z2063,(R Z2963 u125 125)⟩,⟨(R u79 Z346 79),(R u82 Z1322 82),Z2250,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128)⟩,⟨Z590,Z1631,(R u127 (R u79 Z2427 79) 127),Z3620⟩,⟨(R u82 Z906 82),(R u34 Z1911 34),Z2710,Z3858⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4063,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1182,(R u34 Z2132 34),Z3003⟩,⟨(R Z405 u80 80),Z1437,Z2270,Z3325⟩,⟨(R u45 Z637 45),Z1764,(R (R Z2486 u80 80) u128 128),Z3716⟩,⟨(R u18 Z972 18),Z1958,Z2757,Z3884⟩⟩,⟨⟨⟨Z261,Z4112,Z261,Z261⟩,Z1216,(R Z2193 u59 59),Z3091⟩,⟨(R u65 Z450 65),(R Z1473 u61 61),(R u45 Z2335 45),Z3430⟩,⟨Z694,Z1799,Z2624,Z3762⟩,⟨Z1025,Z2014,(R Z2802 u114 114),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3955,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1082 18),Z2051,Z2920⟩,⟨⟨Z330,Z4159,Z330,Z330⟩,Z1268,Z2226,(R Z3201 u61 61)⟩,⟨(R u79 Z543 79),Z1525,(R Z2380 u109 109),Z3553⟩,⟨Z788,(R u45 Z1867 45),Z2680,Z3826⟩⟩,⟨⟨⟨Z159,(R (R Z4045 u27 27) u91 91),Z159,Z159⟩,(R Z1153 u55 55),(R u45 Z2076 45),Z2968⟩,⟨Z377,(R u82 Z1334 82),Z2255,(R u63 Z3268 63)⟩,⟨Z599,(R (R (R (R Z1656 u80 80) u94 94) u95 95) u128 128),Z2448,Z3639⟩,⟨Z917,(R u34 Z1922 34),(R (R Z2726 u55 55) u61 61),Z3863⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4070,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1191,(R u98 Z2151 98),(R Z3015 u114 114)⟩,⟨(R u1 Z420 1),(R Z1441 u91 91),(R u45 Z2281 45),Z3337⟩,⟨(R u79 Z646 79),Z1778,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3722⟩,⟨(R u18 Z985 18),(R Z1979 u55 55),(R Z2778 u50 50),Z3896⟩⟩,⟨⟨⟨Z281,Z4119,Z281,Z281⟩,Z1223,Z2199,(R Z3096 u59 59)⟩,⟨(R Z484 u2 2),(R (R (R Z1496 u94 94) u95 95) u125 125),(R u45 Z2339 45),Z3456⟩,⟨Z706,(R u34 Z1813 34),(R Z2642 u119 119),Z3773⟩,⟨Z1038,Z2019,Z2875,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3959,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1094 18),Z2055,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u79 Z334 79),Z4163,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1288,Z2231,(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨(R u79 Z556 79),Z1606,(R u63 Z2390 63),Z3602⟩,⟨Z792,Z1882,Z2691,Z3830⟩⟩,⟨⟨⟨Z176,(R (R Z4049 u27 27) u91 91),Z176,Z176⟩,Z1161,Z2094,Z2978⟩,⟨Z391,Z1410,Z2259,(R u63 Z3272 63)⟩,⟨Z611,(R u98 Z1736 98),Z2460,Z3652⟩,⟨(R (R Z941 u17 17) u27 27),(R u98 Z1938 98),Z2745,Z3874⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4076,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1200,(R u98 Z2160 98),(R u127 Z3049 127)⟩,⟨(R u65 Z434 65),(R Z1445 u91 91),(R (R u45 Z2299 45) u61 61),Z3388⟩,⟨(R u79 Z656 79),Z1789,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3738⟩,⟨(R u82 Z1000 82),Z1988,Z2783,Z3903⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4135,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1227,Z2206,Z3112⟩,⟨Z497,Z1502,Z2348,Z3488⟩,⟨(R (R Z721 u80 80) u94 94),(R u98 Z1827 98),Z2647,Z3789⟩,⟨Z1053,Z2026,(R Z2883 u55 55),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4022,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1114 82),Z2059,Z2953⟩,⟨(R u79 Z341 79),(R u18 Z1302 18),Z2240,(R u63 Z3236 63)⟩,⟨Z571,Z1623,(R u127 Z2414 127),Z3616⟩,⟨Z796,(R (R Z1903 u97 97) u109 109),(R Z2696 u114 114),Z3837⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4056,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1178 u119 119),(R (R Z2115 u97 97) u109 109),Z2994⟩,⟨(R Z401 u80 80),Z1414,Z2266,Z3318⟩,⟨(R Z616 u80 80),Z1751,Z2472,Z3683⟩,⟨(R (R Z964 u81 81) u91 91),(R u98 Z1948 98),(R (R Z2752 u119 119) u125 125),Z3880⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4105,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1212,Z2170,(R u127 Z3061 127)⟩,⟨(R u65 Z443 65),Z1455,(R u45 Z2330 45),Z3417⟩,⟨Z674,(R Z1793 u97 97),(R (R Z2615 u55 55) u59 59),Z3758⟩,⟨(R u82 Z1010 82),(R Z2009 u119 119),Z2793,Z3912⟩⟩,⟨⟨⟨Z306,Z4139,Z306,Z306⟩,Z1232,Z2217,(R Z3120 u128 128)⟩,⟨(R Z509 u66 66),Z1507,Z2370,Z3496⟩,⟨(R u79 Z765 79),(R u98 Z1837 98),Z2656,Z3801⟩,⟨Z1064,Z2039,Z2901,Z3938⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

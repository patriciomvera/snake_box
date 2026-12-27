import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s1968181 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 136355548954736) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1417261) (lf 62128917192777) (lf 3227941)) (node (lf 43432789811215) (lf 63225610018867) (lf 68725718605909) (lf 10200834072)) (node (lf 7969822186296669536392) (lf 136901614297241) (lf 9150666052579048063144) (lf 15436374118)) (node (lf 1876137) (lf 1876181) (lf 134156727894226) (lf 138551351017536))) (node (node (lf 10134560903) (lf 25841409253391) (lf 5973385299) (lf 3260741)) (node (lf 97316511015049) (lf 6863008549520194945170) (lf 106994141352965631956762658) (lf 133051108442136)) (node (lf 85772310036618) (lf 32989308665898) (lf 129207784521898) (lf 11677728814)) (node (lf 127004935774343) (lf 14564270279) (lf 139104664576213) (lf 16912449603))) (node (node (lf 900812294115631238) (lf 35737416622121) (lf 14564352151) (lf 3178861)) (node (lf 12013723795) (lf 31339772796967) (lf 57731273482279) (lf 1335326)) (node (lf 17044242358287) (lf 68723839311917) (lf 130307900154029) (lf 126456051843126)) (node (lf 11342766217) (lf 112163810721930) (lf 66527433523256) (lf 15704342618))) (node (node (lf 13624500363) (lf 132503030849681) (lf 14564270233) (lf 100065222246416)) (node (lf 10256524826167014998022) (lf 66524279136309) (lf 66527500755017) (lf 16643981342)) (node (lf 6509764625) (lf 680003) (lf 132507057660081) (lf 131953878499386)) (node (lf 90067113590792198824411146) (lf 8707854109071898132620) (lf 139104664527069) (lf 16107044965)))) (node (node (node (lf 1597575) (lf 4094042157) (lf 131955422757064) (lf 3211559)) (node (lf 25840603750407) (lf 63225610002451) (lf 139103053652125) (lf 102264782405656)) (node (lf 50029859676187) (lf 106115288604825) (lf 1925227) (lf 16107462768)) (node (lf 1026919682631073954) (lf 56630151012359) (lf 133605831098546) (lf 1597530))) (node (node (lf 11208351879) (lf 25841342136334) (lf 7852466261) (lf 3293511)) (node (lf 936845489248256140) (lf 4094074931) (lf 8929260084949279064226) (lf 10940022812)) (node (lf 1286173) (lf 102816351084699) (lf 68726792478797) (lf 128654538260526)) (node (lf 127005875298439) (lf 14027399305) (lf 139104933028021) (lf 827470))) (node (node (lf 2885804043) (lf 62126769446957) (lf 1728711) (lf 3285391)) (node (lf 14161436819) (lf 30790016974870) (lf 56631426072614) (lf 12885426206)) (node (lf 4362330141) (lf 4362575929) (lf 139104127393965) (lf 136351656640566)) (node (lf 15637815465) (lf 7315529805) (lf 136904835801273) (lf 16912449626))) (node (node (lf 95118293049483) (lf 106114751733905) (lf 1117012018828214424) (lf 13087408144)) (node (lf 100615582834823) (lf 66524279136297) (lf 108807456308923179341512744) (lf 12215148598)) (node (lf 352291) (lf 1728707) (lf 132506722107568) (lf 12885450816)) (node (lf 96218878664843) (lf 43985767317518) (lf 16980476124) (lf 16643981413)))) (node (node (node (lf 1335443) (lf 15906218155) (lf 1728595) (lf 3309873)) (node (lf 96216999387275) (lf 133602945179827) (lf 138553297830044) (lf 10201186328)) (node (lf 32437673615371) (lf 7084382990303170461848) (lf 59380809351210) (lf 16912769148)) (node (lf 30239724199943) (lf 15503777927) (lf 68727597867093) (lf 15436636262))) (node (node (lf 13356032135) (lf 96218744414351) (lf 14832836821) (lf 3277139)) (node (lf 1812127763) (lf 7852236853) (lf 893029) (lf 13087506460)) (node (lf 86321998758028) (lf 102816283967642) (lf 110016382146554406048989228) (lf 138550143057966)) (node (lf 8486322021408760414342) (lf 8560262142083443769480) (lf 9298276040562678857908) (lf 16107044942))) (node (node (lf 10403029131) (lf 106114751783085) (lf 118761350283414) (lf 3252619)) (node (lf 99516339658901) (lf 101717107957911) (lf 127008828350631) (lf 737310)) (node (lf 6509813785) (lf 12953518256) (lf 1974385) (lf 13087752250)) (node (lf 8560118009301034123400) (lf 15906480331) (lf 136904768684216) (lf 15704342624))) (node (node (lf 112711552868493) (lf 7084346957107568115856) (lf 50583642456090) (lf 15369109520)) (node (lf 12282159239) (lf 106115288719541) (lf 136904835915977) (lf 12886237248)) (node (lf 1400995) (lf 1646787) (lf 63228563054643) (lf 12885688384)) (node (lf 129204227498123) (lf 53331750412365) (lf 3227907) (lf 131956831289446)))) (node (node (node (lf 1543626759) (lf 1062946280693907596) (lf 16309199059) (lf 3350935)) (node (lf 95667176464518) (lf 102816619585683) (lf 53332488683600) (lf 15369175064)) (node (lf 50031738707979) (lf 9150449853405433495704) (lf 130307900137643) (lf 11677491246)) (node (lf 96218610196615) (lf 5973286983) (lf 112434676557187076642734132) (lf 16107724912))) (node (node (lf 92919001325703) (lf 96768768655502) (lf 14832803989) (lf 3309923)) (node (lf 5570453523) (lf 12416622741) (lf 1941733) (lf 15369207836)) (node (lf 990878240020267148) (lf 68723570860085) (lf 132507057873101) (lf 12214452278)) (node (lf 7046832169) (lf 50033081278475) (lf 66528305946681) (lf 786522))) (node (node (lf 11476787339) (lf 97318524493969) (lf 66526963769369) (lf 85771570872336)) (node (lf 1237015) (lf 101167352037526) (lf 127008761233574) (lf 15435874334)) (node (lf 4362313753) (lf 12953518256) (lf 62129655382064) (lf 12483076154)) (node (lf 32438747488267) (lf 14027432077) (lf 68727262249052) (lf 16912449632))) (node (node (lf 1171471) (lf 8855301943827497287824) (lf 53332555817045) (lf 136349106503696)) (node (lf 5972893719) (lf 106115288719513) (lf 136905372803241) (lf 737315)) (node (lf 1384611) (lf 1745097) (lf 134706483716307) (lf 128655746220096)) (node (lf 129205167022219) (lf 62128917192783) (lf 3162391) (lf 131957099724906))))) (node (node (node (node (node (lf 1138823) (lf 138554572243056) (lf 1138823) (lf 1138823)) (lf 3288703019) (lf 62128917192721) (lf 3260709)) (node (lf 43433863553039) (lf 63225878454323) (lf 68725718605901) (lf 10939990040)) (node (lf 972878684850667656) (lf 106115288703129) (lf 8855486620552901755048) (lf 15704342563)) (node (lf 1482925) (lf 1026937276964864194) (lf 134156727894194) (lf 639043))) (node (node (lf 11208302727) (lf 26391433527334) (lf 6241820755) (lf 3293509)) (node (lf 792713258540826760) (lf 8929043885775664726162) (lf 106994141370980030466244642) (lf 136349643374616)) (node (lf 102265051635858) (lf 32989308665882) (lf 1941613) (lf 11677769774)) (node (lf 100617059360903) (lf 15638012103) (lf 139104664576181) (lf 16913031292))) (node (node (lf 900812294652502150) (lf 35737416622097) (lf 1777863) (lf 3244397)) (node (lf 14161207443) (lf 31339772698647) (lf 57731273252903) (lf 11677319198)) (node (lf 17044175241230) (lf 95509714816837451367415836) (lf 139104396091597) (lf 128655075131446)) (node (lf 15637749927) (lf 128656485138570) (lf 136905641238745) (lf 16107044954))) (node (node (lf 7453250302387237781643) (lf 106114751766673) (lf 16711884953) (lf 102264245534736)) (node (lf 10256632912558071889926) (lf 35737953558569) (lf 66527500754985) (lf 16912449566)) (node (lf 6510092313) (lf 811075) (lf 132506990739664) (lf 133053390143546)) (node (lf 90068884478223274941366282) (lf 44535523139655) (lf 139104597410012) (lf 16108003440)))) (node (node (node (lf 1204363) (lf 7315267629) (lf 114912656949392) (lf 3309867)) (node (lf 43432789794823) (lf 92487031319405306755432466) (lf 138553297895628) (lf 105563317338136)) (node (lf 50031738724379) (lf 136902151184553) (lf 59930565173291) (lf 16241279011)) (node (lf 1368103) (lf 12027736542807803314182) (lf 2007157) (lf 786499))) (node (node (lf 13355835527) (lf 97318524510375) (lf 14564368595) (lf 3342663)) (node (lf 936845489248256136) (lf 7852171315) (lf 8929278099347788546210) (lf 95667980976156)) (node (lf 121506572230805) (lf 12550815914) (lf 68726792478765) (lf 131953073193006)) (node (lf 6715398561535624495238) (lf 15638143177) (lf 9298276040563618513076) (lf 1876046))) (node (node (lf 5033287691) (lf 62126769446953) (lf 1728663) (lf 3277173)) (node (lf 7748434236364146507923) (lf 30790016876566) (lf 128108608643271) (lf 548894)) (node (lf 6509813789) (lf 4362575921) (lf 8855504637150434525356) (lf 138550679928886)) (node (lf 12416524425) (lf 7315628109) (lf 136905574121688) (lf 827488))) (node (node (lf 112711552835723) (lf 132504104607913) (lf 51133398278219) (lf 9664315408)) (node (lf 10268893319) (lf 66524279136281) (lf 136905372803303) (lf 12482723875)) (node (lf 417827) (lf 1859779) (lf 1085497268139327664) (lf 13087801408)) (node (lf 129204361732267) (lf 43985767284750) (lf 3162371) (lf 16644874360)))) (node (node (node (lf 1597587) (lf 11879686285) (lf 63228026200147) (lf 3326257)) (node (lf 96216999387271) (lf 102816485367955) (lf 53332555800657) (lf 10201284632)) (node (lf 50029859659787) (lf 9150449853405433594024) (lf 59380809154602) (lf 100067235512366)) (node (lf 56628540203047) (lf 1035937878814244998) (lf 68727597867061) (lf 15704342595))) (node (node (lf 7305658333200028598407) (lf 96768768688294) (lf 16443449557) (lf 3342675)) (node (lf 5570224147) (lf 12416622771) (lf 958565) (lf 10469621788)) (node (lf 990878240020267148) (lf 35738222026805) (lf 110016824868412175078228012) (lf 102266795671606)) (node (lf 3288670247) (lf 1663051) (lf 2039929) (lf 16241279054))) (node (node (lf 11476770955) (lf 97318524526737) (lf 1777753) (lf 3187075)) (node (lf 117108525703317) (lf 100617327796375) (lf 127558852821190) (lf 786462)) (node (lf 4362330129) (lf 12953518256) (lf 62129722695729) (lf 12482887738)) (node (lf 1400875) (lf 13758980237) (lf 2072701) (lf 16107044960))) (node (node (lf 112711552966797) (lf 8855301943827497320616) (lf 50583642390554) (lf 128652524994576)) (node (lf 819738705199775878) (lf 101717107974297) (lf 136904835915945) (lf 1597603)) (node (lf 1466531) (lf 1679555) (lf 63779392733266) (lf 12885729344)) (node (lf 102816082649227) (lf 62127843434573) (lf 3293443) (lf 133056342933606)))) (node (node (node (lf 4764852231) (lf 1433647) (lf 14295916691) (lf 3178821)) (node (lf 95667109314694) (lf 133603213631667) (lf 1859683) (lf 126454038577176)) (node (lf 85231410240267290920763402) (lf 9150449853405299277976) (lf 129758144512202) (lf 13087653934)) (node (lf 127005338443943) (lf 7047028807) (lf 139104933028083) (lf 16241279043))) (node (node (lf 92919001391241) (lf 96218677297294) (lf 16443416725) (lf 3342691)) (node (lf 10403094675) (lf 16443187381) (lf 2007269) (lf 128653330300956)) (node (lf 120956816359564) (lf 68723570860077) (lf 132507057873069) (lf 12214550582)) (node (lf 7046897705) (lf 58829174300683) (lf 66528238960728) (lf 827482))) (node (node (lf 13624270987) (lf 132503030849705) (lf 16711885013) (lf 9663922192)) (node (lf 30238650343447) (lf 100617260679318) (lf 1908841) (lf 15704342558)) (node (lf 6509797401) (lf 12953518256) (lf 62129386946608) (lf 15369453626)) (node (lf 58827831894059) (lf 15906611405) (lf 68727262249020) (lf 15436914790))) (node (node (lf 43431850270731) (lf 8855301943827363070096) (lf 53332555817037) (lf 138548129792016)) (node (lf 828746454143238280) (lf 136902151184567) (lf 132506789159081) (lf 1335386)) (node (lf 1417379) (lf 1876169) (lf 134706483716275) (lf 131954281152576)) (node (lf 6862972516324592599178) (lf 53331750412305) (lf 3211543) (lf 133056611369066))))) (node (node (node (node (node (lf 1204359) (lf 138554706460786) (lf 1204359) (lf 1204359)) (lf 4094009387) (lf 132505178579089) (lf 3309861)) (node (lf 25840603750411) (lf 32439284424723) (lf 68725718605853) (lf 95667712540696)) (node (lf 972878684850651272) (lf 136902151184565) (lf 9150634525732254580904) (lf 15704809578)) (node (lf 1876141) (lf 1630279) (lf 134156727763122) (lf 1597518))) (node (node (lf 13355786375) (lf 26391433527310) (lf 7852433491) (lf 3342661)) (node (lf 936828446616682632) (lf 8929061900174174208146) (lf 133606435250403) (lf 138548666662936)) (node (lf 102265051635850) (lf 32989308600346) (lf 68727060930667) (lf 15369355310)) (node (lf 127005875364007) (lf 14564335817) (lf 134706483601589) (lf 737358))) (node (node (lf 1138699) (lf 62126769446959) (lf 1777815) (lf 3309933)) (node (lf 12013756563) (lf 30239992635415) (lf 57181517660230) (lf 12214255646)) (node (lf 2080612377) (lf 1581121) (lf 139104396091565) (lf 131953610063926)) (node (lf 12416589993) (lf 1679437) (lf 136905641238713) (lf 16241279066))) (node (node (lf 86321394720907) (lf 132504104607917) (lf 136903762026649) (lf 105562780467216)) (node (lf 100615582834835) (lf 35737953558553) (lf 66528037642313) (lf 11677319203)) (node (lf 6510092305) (lf 1630403) (lf 132506990739632) (lf 136351925076026)) (node (lf 90068884532266470469812234) (lf 43435743043599) (lf 16980541676) (lf 16241279077)))) (node (node (node (lf 1335435) (lf 11879686315) (lf 131955422757008) (lf 3326251)) (node (lf 43433863536647) (lf 102816619602099) (lf 121510263619740) (lf 10201096216)) (node (lf 32437673615379) (lf 136902151184537) (lf 59930564976683) (lf 16241680498)) (node (lf 30239724216359) (lf 15503794375) (lf 68727597867123) (lf 1597536))) (node (node (lf 11208417415) (lf 97318524510351) (lf 14832804051) (lf 3293515)) (node (lf 936845489248239752) (lf 4094107701) (lf 827491) (lf 102265050841116)) (node (lf 121506572230797) (lf 12550815898) (lf 68727060930637) (lf 133052584837166)) (node (lf 8486322024707362447522) (lf 14564270217) (lf 9150688575524852891828) (lf 15435874382))) (node (node (lf 2885902347) (lf 62126769446929) (lf 14161600663) (lf 3309941)) (node (lf 86321931657363) (lf 30239925518358) (lf 128108608643239) (lf 1597470)) (node (lf 2080579601) (lf 4362543153) (lf 9298226494919463764140) (lf 105565599039546)) (node (lf 15637881001) (lf 14027432139) (lf 136905574121656) (lf 1876064))) (node (node (lf 95118293082253) (lf 132503030800529) (lf 50033349713947) (lf 9664413712)) (node (lf 12282175639) (lf 66524816023593) (lf 132506789404873) (lf 12483584058)) (node (lf 811043) (lf 630857) (lf 1990771) (lf 12885540928)) (node (lf 102815948431499) (lf 43435675926542) (lf 3187075) (lf 16913309820)))) (node (node (node (lf 873787397950750854) (lf 15906250925) (lf 63228026183699) (lf 3309875)) (node (lf 79174434898054) (lf 133603213615283) (lf 6510321753) (lf 10201333784)) (node (lf 50031738740763) (lf 9150449853405433594008) (lf 58830449360938) (lf 102266258800686)) (node (lf 88858040197222780681601030) (lf 1646665) (lf 112434528969722038816768052) (lf 15705071722))) (node (node (lf 84122371432583) (lf 792729753094504590) (lf 14564368533) (lf 3318163)) (node (lf 3422773267) (lf 12148170901) (lf 1876195) (lf 10469720092)) (node (lf 120956816408724) (lf 35738222026797) (lf 110016824881924623227781164) (lf 105565330604086)) (node (lf 7046766631) (lf 50033081294923) (lf 66528306077785) (lf 16643981390))) (node (node (lf 13624254603) (lf 132503030849709) (lf 66526963769429) (lf 3219847)) (node (lf 954862087250813074) (lf 101167352135846) (lf 127558852821158) (lf 827422)) (node (lf 6509813777) (lf 1581240) (lf 62129655578704) (lf 12482986042)) (node (lf 32438747504683) (lf 14832771277) (lf 68727329366109) (lf 16241279072))) (node (node (lf 918828891648401546) (lf 8855234388183685070992) (lf 50033282596890) (lf 131951059927056)) (node (lf 1253401) (lf 136901614297269) (lf 128108608430249) (lf 639011)) (node (lf 1859747) (lf 1745091) (lf 63779392733234) (lf 15369502784)) (node (lf 129205167055019) (lf 53331750412361) (lf 3326211) (lf 136354877866086)))) (node (node (node (lf 4764917767) (lf 26941189349415) (lf 16309182611) (lf 3195205)) (node (lf 5435957263) (lf 133602945163411) (lf 63229100089443) (lf 128653061865496)) (node (lf 102814874558611) (lf 1531963) (lf 129758144512170) (lf 11677581358)) (node (lf 100616656707719) (lf 7047159881) (lf 136905641320661) (lf 16241942642))) (node (node (lf 110511187435657) (lf 1450033) (lf 9003002018649834406036) (lf 3211625)) (node (lf 12013707411) (lf 16443154581) (lf 1892455) (lf 131951865233436)) (node (lf 2080595983) (lf 68723570860061) (lf 139104127639757) (lf 12214599734)) (node (lf 11879653543) (lf 99740291233316286277107722) (lf 66528238960696) (lf 1876058))) (node (node (lf 11476885643) (lf 106114751783057) (lf 14564368537) (lf 10939924496)) (node (lf 30238650327059) (lf 1515577) (lf 66528037642343) (lf 16107044894)) (node (lf 6509797393) (lf 581699) (lf 132507057856721) (lf 126456320278586)) (node (lf 58827026554891) (lf 14832738445) (lf 68727262117948) (lf 15704342629))) (node (node (lf 43431850270727) (lf 1466419) (lf 68725987057755) (lf 85772107743256)) (node (lf 972861642219094152) (lf 101717107875993) (lf 136904835670185) (lf 786467)) (node (lf 1417385) (lf 1745101) (lf 134706483585203) (lf 133053792796736)) (node (lf 8633859947400709554314) (lf 62127843434513) (lf 3244315) (lf 136355146301546))))) (node (node (node (node (lf 1335431) (lf 7315234859) (lf 132505178546321) (lf 3326245)) (node (lf 43433863536651) (lf 63225878470707) (lf 139103053717661) (lf 100065759117336)) (node (lf 1269787) (lf 136901614280857) (lf 9150666052578913616040) (lf 16107044899)) (node (lf 1876149) (lf 56630151028807) (lf 1099011914909499570) (lf 737347))) (node (node (lf 10134610055) (lf 26391433494542) (lf 6241853525) (lf 3211591)) (node (lf 7674638247921714299016) (lf 1482805) (lf 8634112179769926238370) (lf 10469228572)) (node (lf 102264984453258) (lf 32438948806682) (lf 62129722712141) (lf 126455514972206)) (node (lf 127005338427527) (lf 15638077641) (lf 139104933028053) (lf 786510))) (node (node (lf 1812062219) (lf 62125695688721) (lf 14564253847) (lf 3342701)) (node (lf 14161240211) (lf 30790016974886) (lf 57181517660198) (lf 12482723870)) (node (lf 2080612369) (lf 35738222010417) (lf 132507057627309) (lf 133053121708086)) (node (lf 11879653513) (lf 5436448843) (lf 136905641107641) (lf 16643981402))) (node (node (lf 95117487743115) (lf 132503030833297) (lf 136903761928345) (lf 9664225296)) (node (lf 10268893331) (lf 66524816023607) (lf 66528037642281) (lf 11678277678)) (node (lf 319523) (lf 1663171) (lf 132506990543024) (lf 138550948364346)) (node (lf 102816082665643) (lf 43985767317574) (lf 16980541660) (lf 16242221170)))) (node (node (node (lf 1597579) (lf 11611234445) (lf 131955422724240) (lf 3211569)) (node (lf 43433863667727) (lf 100617462112403) (lf 138553297895580) (lf 13087473688)) (node (lf 50029859659795) (lf 136901614182553) (lf 59380809351242) (lf 16644333688)) (node (lf 56628540153895) (lf 13490512007) (lf 66528306159669) (lf 1876163))) (node (node (lf 13355901063) (lf 97318524477583) (lf 16443416787) (lf 3162451)) (node (lf 1204243) (lf 7852204085) (lf 860261) (lf 105563585773596)) (node (lf 121506572181645) (lf 12550750362) (lf 68727060930605) (lf 136351119769646)) (node (lf 8486285992611741450374) (lf 15638012041) (lf 9298262528114529304756) (lf 15704342606))) (node (node (lf 9597722763) (lf 91880723694654925561987088) (lf 1630359) (lf 3342709)) (node (lf 117108257235091) (lf 101717107957927) (lf 128108608413863) (lf 639006)) (node (lf 4362330137) (lf 35738154893360) (lf 9298240007367613317292) (lf 12482797626)) (node (lf 15637749897) (lf 14832738507) (lf 136905573990584) (lf 15435874400))) (node (node (lf 112710479126669) (lf 132504104607889) (lf 50583642456138) (lf 9664462864)) (node (lf 12282159251) (lf 66524816023577) (lf 132506789404841) (lf 12885426211)) (node (lf 1368227) (lf 11953940565911115726914) (lf 64329148555347) (lf 12885639232)) (node (lf 129205167038635) (lf 1712209) (lf 3195139) (lf 128658296356966)))) (node (node (node (lf 1105927) (lf 15906218125) (lf 12470512450370236071954) (lf 3277117)) (node (lf 95667176464522) (lf 133602810945683) (lf 6510288977) (lf 10201374744)) (node (lf 50031738707987) (lf 9150418326558640242840) (lf 130307900334251) (lf 105564793733166)) (node (lf 100617059377319) (lf 5436416071) (lf 112434676543674628493180980) (lf 16107044931))) (node (node (lf 110510650499207) (lf 96768768688270) (lf 16443482325) (lf 3162467)) (node (lf 5570256915) (lf 16443154611) (lf 1908965) (lf 10469769244)) (node (lf 120956816408716) (lf 68723839311931) (lf 139104396091627) (lf 13087719478)) (node (lf 3825606697) (lf 58829979639883) (lf 66528306077753) (lf 16912449614))) (node (node (lf 10403045515) (lf 106114751783081) (lf 66526963769417) (lf 83572547584016)) (node (lf 954862087519248530) (lf 101167352135830) (lf 127558852591782) (lf 1875998)) (node (lf 6510092319) (lf 1581232) (lf 62129655578672) (lf 12483035194)) (node (lf 58827026571307) (lf 15906513101) (lf 68727329366077) (lf 16643981408))) (node (node (lf 918828892453707914) (lf 8855301943827497320592) (lf 1810525) (lf 133050571571216)) (node (lf 3825410071) (lf 106115288719529) (lf 136905372803273) (lf 1335374)) (node (lf 10773348927599370633250) (lf 1679561) (lf 63228495937586) (lf 126456722931776)) (node (lf 129204361715851) (lf 62127843434569) (lf 3350935) (lf 138553901154406)))) (node (node (node (lf 9597689991) (lf 26941189316623) (lf 1744981) (lf 3227973)) (node (lf 97316511015053) (lf 133603213598867) (lf 106993846205060452603936802) (lf 131951596797976)) (node (lf 102814874558603) (lf 33539064422427) (lf 129758144315562) (lf 11677679662)) (node (lf 127005875314855) (lf 14027399367) (lf 136905641320629) (lf 16644595832))) (node (node (lf 110512261177481) (lf 35737416622125) (lf 1777875) (lf 3342697)) (node (lf 10403111059) (lf 1499191) (lf 57731273482311) (lf 286750)) (node (lf 2080563215) (lf 68723839311925) (lf 139104127639725) (lf 15369420854)) (node (lf 12416524455) (lf 129206375243915) (lf 66528238829624) (lf 15435874394))) (node (node (lf 13624369291) (lf 132504104607919) (lf 16711885001) (lf 95667175669776)) (node (lf 30238650327047) (lf 35737953558581) (lf 62129454243913) (lf 16241279006)) (node (lf 6510092317) (lf 614467) (lf 132507057856689) (lf 128655343566906)) (node (lf 58827831861259) (lf 15906480269) (lf 68726725247036) (lf 15705350250))) (node (node (lf 25840603766799) (lf 32439284441139) (lf 53332555816989) (lf 10200793112)) (node (lf 972878684850667668) (lf 136901614297257) (lf 9150666052579048063176) (lf 1335392)) (node (lf 1482921) (lf 1876173) (lf 133605898215603) (lf 136352327729216)) (node (lf 8633913990596238000266) (lf 62128917192781) (lf 3178789) (lf 138554169589866))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x936123824d0e2d 0x93432f82450cc9 0x201e1fc83e6849b 0x1f5a404c3a50705) (w 0x1a7a405c7cf09ba 0x203640087d308b2 0xe0a407c4a509a5 0x13742dd481188c2)) (q (w 0x188c31a86049027 0xb5a40ac36f02ee 0x70c2834817837e 0x206e1f083829033) (w 0x190a40ec0c50b11 0xdbc299861f0ca2 0x207e0fa823a8a67 0x41c410c1d3065d))) (q (q (w 0x3a40d182d89047 0x209e06c82d6904b 0x1b1c414c1db0449 0x54c337482b8d86) (w 0xa7c00a415382ae 0xb9c163482d82e6 0x20c619b834e905f 0x6ba419c2bb0b61)) (q (w 0xe4a41ac031071a 0xacc1504837873e 0x20ee10885e49073 0x135241ec5370ac5) (w 0x118c2e8483f834a 0x210e2cd85849083 0xd62422c3030311 0x1bec00a484784d6)))) (q (q (q (w 0x1e8c00a46fb8f12 0x1bc400a47a38e22 0x1e3400a46f18ed6 0x1bb400a48498dfe) (w 0x8541ab46ed8ea2 0x2112426c5e91097 0x117440848458612 0x213e0d282329023)) (q (w 0x48e092800b0245 0x178a092c27d0645 0x52428c4b90976 0x8da374c7370dd2) (w 0x9441ab473783d2 0x21560d282da90a7 0x1f5a42bc4630b9d 0x216639e877105ce))) (q (q (w 0xdba42dc2510311 0x5cc195485d8c36 0x12ec2f2485f82e2 0x2114431c4b910c3) (w 0x1c440c4485f90be 0xc2442f87118fda 0x17dc30348658606 0x15c11d45f782ee)) (q (w 0x219e2cd85ce8c0f 0xcaa42dc25710b5 0x2122434c32d00ba 0x8ca435c72103e6) (w 0x7d428f486d83ea 0x21c612f835290df 0x1472439c59b0b05 0x166c2e54875894a))))) (q (q (q (q (w 0x21e62a1856690ef 0x1f34390885b06ad 0x9941ab46ff8dfe 0x21ee0d284d690b7) (w 0x1dea43ec1a50475 0x136243fc77f09ba 0xcba440c36506d6 0x52303c1f30c0e)) (q (w 0x35a441c6e70e36 0x4ae05d84390256 0x1bde3c286f70029 0x221636f849d0db5) (w 0x35a443c49d0fa1 0x12ec2c04889856a 0x20dc2b4488b896a 0x6be0b781ae906f))) (q (q (w 0x1412446c1c30ad1 0x223e2b38565074e 0x1732448c28d0655 0xb5a449c4b70976) (w 0x15a244ac0e50532 0x153a44bc3a50756 0xc5244cc4b907ae 0xc5a18ac31902fe)) (q (w 0x159218cc17d0306 0x60c189489b8a46 0x6fc0d6489d82fa 0x74c13e832a913f) (w 0x228e25c854c9143 0x17aa452c2b30659 0x42ff88a78ca6 0x75c0ee88a982ee)))) (q (q (q (w 0x22b626d85bc9157 0x1b82457c4590b7d 0x76c11448b18b1a 0x22c645886e29167) (w 0x17ae2f685eb0001 0x1a8a2f6c20d03fd 0x6b245ac2e505ce 0xb9c38b41ad82de)) (q (w 0x64c11448b78e26 0x22ee29185de9173 0x12a245ec2eb115d 0x1db2254c175096a) (w 0x17c29048bf866e 0x16c29048c180ba 0x14dc28e48c380b2 0x231e0fa8236918b))) (q (q (w 0x179a464c2870ead 0x100c2ad48cb8b16 0x233e29b85e2919b 0x1e7a468c2e70d91) (w 0x232a469c76b05ce 0x13743fc48d588ee 0x23660de823691af 0x144a46dc2870645)) (q (w 0x162c2f248dd83b6 0xd4a470c52311bf 0x15842a548e385ee 0x239629185e88ac3) (w 0xb1a473c4ed0ac5 0x148c2b148e98326 0x23b621b85e891d7 0x18be30d86530c5d)))))) (q (q (q (q (q (w 0x91439582430ce9 0x14942ef48ef8436 0x23ce175877e91e3 0x6ba47ac5250ab1) (w 0x10c41c148f7902e 0x16342e5877e91f3 0x72428248fb8b16 0xc6a282c5630ace)) (q (w 0x147c3bc48fd82fa 0x2406216838291ff 0x172c2e882bb0b5d 0x9e40be82769207) (w 0x9e6159831084ef 0x172c2e781cd0a05 0x241e0e485d0920b 0x52484c8f705b5))) (q (q (w 0x186a341c68f0d06 0x186e1b78001114e 0x229e13f82851151 0xc5a0bcc1790029) (w 0x242e1ab8355038a 0x178a486c29b05b5 0x12d4253490f8866 0x60401f8382894f)) (q (w 0x123c1be8490807f 0x124614d832c891f 0x172a488c4370b01 0x173a27ec4fd08be) (w 0x1622489c5cb039a 0xa3c16b49158536 0x24662c685be922f 0x186a48dc47d08dd)))) (q (q (q (w 0x135a48ec3b50772 0x160248fc3a7073e 0xf6c2a64921894a 0x248e2c585ba8a9b) (w 0xfa2492c26b0ac9 0x1494287492787f2 0x24ae27585689253 0x11ca496c11508e5)) (q (w 0x1532497c3b70212 0x15362b48563042a 0x622498c3b70a29 0x69c0cd801503d2) (w 0x24d615b832a9267 0x2b4054801f0085 0x24e623e8472926f 0x160a46cc8d90475))) (q (q (w 0xd2c2ef493b8536 0x137c2008554927b 0x24fe29d85068803 0x25062d2859d0312) (w 0xb3c0c485cf127d 0x16042c1842b0522 0x24fe0e183831282 0x1c844a0c3f90aa9)) (q (w 0x6ac49f84ed0e56 0x134c26c84db0386 0x129438d87250dce 0x11f42ec493f8a46) (w 0x162c2d087311287 0xe342c087210706 0x1c7438f893f0892 0x148428e83bf0a46))))) (q (q (q (q (w 0x24fe252871b0e4a 0x16240fc85a50541 0x1b9c252893f0b02 0x9f416449458016) (w 0x55c1aa8716928f 0x21124a4c7210d86 0xacc2c2484b9096 0x212c189894b8576)) (q (w 0x1b9c4a481cb0086 0x16124a4c5b30e4a 0x36c2288433128e 0xbac00586c301e6) (w 0x1aaa389c7130d0a 0x251e0a5810501a6 0x251c42581570e2d 0x252439087250dce))) (q (q (w 0xe4c389845d0d86 0x622389c71b128a 0x244c48282b30a76 0x16742c2845b0b9e) (w 0x1cba4a4c7250dce 0x1c4e4a289490e26 0x1a14076845d08a1 0x1c4c38d839302a2)) (q (w 0x13524a2c7210d86 0x153c4a4c19f09de 0x7c42d285a10312 0x1b9c252893f0b02) (w 0x1c4c4a2837d0e4a 0x24fe0a886848e27 0x24fc22e80e708a1 0x5436183930e42)))) (q (q (q (w 0x24fe373871b0e26 0x1484416821103f5 0x129449f49458b12 0x1b9c38d8713128a) (w 0xdf438d87130782 0x24fe17e82d88e27 0x251a4a2c2f906a9 0x1c5c22e80351096)) (q (w 0x5540ab86850cbe 0x1b0c39286e702a2 0xdba389c7130e42 0x1c6c1e0484b8c4a) (w 0x253626e84c4928f 0x3b4342494f8e56 0x254e0fc882c92a3 0x2556150800b03f5))) (q (q (w 0x16f2422c84506b1 0xbfc2e8495785ba 0x256e1fc855892b3 0x16044aec58b0bb1) (w 0x114c24c495f8e62 0x15524b0c725120a 0x25844b1c72f09ba 0x257c2bd871d07f2)) (q (w 0x1cc423e87270e56 0xe0c29e85390a46 0x257e392871b0e26 0x11f44af895d0b09) (w 0xe0c29e87310a46 0x2576392871b0e26 0xb5c4afc02d035d 0x454193496185aa))))))) (q (q (q (q (q (q (w 0xb5c0bf895e92cb 0x2574390495f85aa 0x254c4aa495d8e3e 0x134c26a8031033e) (w 0xadc0c485b109e6 0x12942c085890a42 0xf4429e854112ba 0x1c9437387130706)) (q (w 0x10641c147138e36 0x24144b149558a72 0x1cc423e85d90b16 0x1c7c1c183f90a7a) (w 0x1c9420c843f0e3a 0x1c9c38985230e36 0xd5c38b495d8e56 0x18d4326496382ae))) (q (q (w 0xabc1b785970c46 0x15542dd85c107fe 0xb62200c4dd0802 0x25743904967838a) (w 0x1a14137884492bb 0x5540a887170cbe 0x211639286e702ae 0x1c9438d895512b9)) (q (w 0x6fc2e8495d8e26 0x25024b4c4f309aa 0x134c38e896b89b6 0x67c26a496d8892) (w 0xdba4b8c4f312df 0x148c4b6461f8c3e 0x1c4c395895d094a 0x206426c495d8e42)))) (q (q (q (w 0x13ac2e5481989a6 0x1c944aa895c92db 0x178a389c7130e36 0xecc28f49558b36) (w 0xc0416c495d83a6 0x25d6186835492e7 0x5440ab86850e2e 0x25e60a586aa92ef)) (q (w 0x25de39089770d85 0x140a4bdc0350149 0x162c2ee497d8386 0x2606311836e92ff) (w 0x16024c1c3f90931 0xadc2d849858936 0x178a4c3c5810b12 0x126440984770b16))) (q (q (w 0x14bc0d9824e9313 0x156c263815702aa 0x18d4308898b8aaa 0x115c22a836f0c46) (w 0x11f44c389830936 0x1c9439187190ba6 0xfe4361872f09ba 0x115410585328c23)) (q (w 0x26242aa855b08ae 0x1cc426e87230e32 0x1c9c1e2872b07f2 0x1c7438f86110a12) (w 0x1cac39783c50e42 0xe0c38989770e4e 0x159a308c7250e36 0x166c2f24623880a))))) (q (q (q (q (w 0xfec04083e89313 0x263e2f48730931b 0x264632f81550d85 0x25dc28284050e42) (w 0x1c9438d83830e26 0x18bc1b746118c22 0x1c5c137865e8c5f 0x1caa4c9c15702aa)) (q (w 0x253c39349959026 0x26564ca8726929f 0x10f24cbc52d0aa9 0x1841e0443d81a6) (w 0x25424ccc51d0a36 0x22de38b88b705de 0x11dc23e85e30e61 0x1894296836e92a3))) (q (q (w 0xe6430986190aaa 0x11f44a789831316 0x1c9c26e87230e32 0x1142309c72b07f2) (w 0x25e2312c38501b2 0x184c39885e3090e 0x5f44474979883e 0x262e39288451326)) (q (w 0x25e6361872f12f2 0x1cc44c586130d85 0x266424d89790b42 0x1c84361871d0e3e) (w 0xdf420f89770e5e 0x1846389871b0c22 0xd4a309c10b08e1 0x1844a34979839a)))) (q (q (q (w 0x129428d887506fa 0x17724a3c6110e26 0xd4c38a8717066e 0x17140c4820d03de) (w 0x162c39286e709e6 0xa740d54715856e 0xc4221801512d2 0x11f438a84d309aa)) (q (w 0x16042f48731130e 0x1b9c43a858900c2 0xe0c38f83cf0e42 0x146c392871b128e) (w 0x18463088713094a 0xfaa373c4eb0ac5 0xb416a4715870a 0xbec2e7494785ae))) (q (q (w 0x12a61b584a89317 0x129a444c0bd1111 0x5cc15244a782ea 0x6ae0b781aa854b) (w 0x16ba2d6c4bb0b59 0x5d425545af8976 0xa8e0b982a28957 0x7fa0fdc17103f5)) (q (w 0x5c40fe41ff82e2 0xf061b383c083fb 0xe4a0d8c16f0361 0x12ec2d5439386ca) (w 0xa860b982a08b57 0x16c2419c4bb1065 0x12e42a545b18976 0xf0e1b383c28a97)))))) (q (q (q (q (q (w 0x13fa280c4b70a01 0x12dc28144ff896e 0x141e25b85068a07 0x20e22a7c4b90a9d) (w 0x5bc44f483982e6 0x17b60b885ec913f 0x20d20f1c16903c5 0x12bc274483582de)) (q (w 0x165e259859689d3 0xef21c5c35d0715 0x5a40f243bd86be 0x1666259859883cb) (w 0xa2a2cac4b30b29 0x59c0ca428b82d6 0x656258853482cf 0x105a298c4b10a61))) (q (q (w 0x5a40f0441786c2 0x12860b684a083c3 0x128a24fc16d093d 0x12e42b044a382da) (w 0x15860b889328a6b 0x2472455c1691155 0xd9441b491d86be 0x17ce2f98000906f)) (q (w 0x22fac5f50001 0x17c400045ef8bde 0x17c62ff81768003 0x5da2ffc60102ed) (w 0x18140bb46018c06 0x180e30e836e82ef 0x18da1b7c62106dd 0x194c2fc46058ca6)))) (q (q (q (w 0x17be32a85ee8bf3 0x2301c6550c05 0x19442ff40018ca2 0x1876328861e8bff) (w 0xdba300c6490c01 0x18d4314436f8c92 0x188631a862c8c3f 0x26022f9c6350be5)) (q (w 0x186430646298c6a 0x17d630c85f48c1b 0x520b7c16f0029 0x5c400a417582ea) (w 0x5ce0b9801482e3 0x520bdc17b0029 0x1c0400a46198d82 0x18d638680148c5b))) (q (q (w 0x5231bc7090029 0x1c3c00a46498d52 0x194e38280148ca3 0x62200ac65d0029) (w 0x340c44007800e 0x460088188801b 0x12820c4c6f30311 0xd8c24f44a186c6)) (q (w 0x128e1b184a2893f 0x127a250c4ad0941 0x12b4251449f895a 0x19561b584a68947) (w 0x5d2255c4b50955 0x1e3c0c4417586d6 0x14d61eb85348313 0x18b230cc6cd0c31))))) (q (q (q (q (w 0x1e7431a462d8f22 0x18de3cc86368c6b 0x1942324c6b10c91 0x1e5432946518f3e) (w 0x5633480148ca7 0x20e232ec1a90541 0x1c0b9466985a2 0xedc23746a9801a)) (q (w 0x1b061ed85668d63 0x138627084e31029 0xb5a379c05d03f9 0x17cc30a44418882) (w 0x1c062a185048c2b 0x1622382c42d1221 0x228a384c583085e 0x1c362b18569042a))) (q (q (w 0x2062387c3410bed 0x16744b6478f870a 0x1e66242892e8f23 0x143a3cec4111309) (w 0x16c42c249118936 0x4400388829267 0x10442c24981801a 0xb5c0cf831a930b)) (q (w 0xff41f4499b921a 0x15324cfc081133b 0xe44441454d89d6 0x1f41c483ea9107) (w 0x268620a891c80fb 0x1c94182830b1301 0x1aac21d81349347 0x42608381090bce)))) (q (q (q (w 0x153a4d2c5230a35 0x26a629089a78422 0x209a4d5c02902dd 0x18a4322482784fa) (w 0x14b440a46458a62 0x8f42ad49ad8a5e 0x26c62928554935f 0x17424d9c53b0ac9)) (q (w 0x9f419649b585f6 0x26e623b85e6936f 0x1c6c39283830b42 0x1cac1fc872d0932) (w 0x180c313838a9377 0x201c1f484e50036 0x11e44dec3f90b76 0xf1439587190e46))) (q (q (w 0xedc3978995097a 0x1cac1fc84990e3e 0xefc44149bf9376 0x129420e851b1032) (w 0x26fc39487130c22 0x1cb43978725132a 0x12621dfc71d1376 0x220e39583f91372)) (q (w 0xefe38e83bf0b16 0x6524cac4770bd1 0x81e28a850f040e 0x11dc4ddc5430bd1) (w 0x16042918910937f 0xe0c2d0841912a2 0x2546392871b137e 0xe0c24d85a10b01)))))))) (q (q (q (q (q (q (q (w 0x158c29185430a1e 0x11bc24c841107de 0x1c6c2dd84db12a2 0x26024e0c3b70e4a) (w 0x150c2f249818e4a 0x18be31784169387 0x1cb24e2c5230a1d 0xf5446749c19382)) (q (w 0x233e25285790a0a 0x271e28d83cf0bd1 0x184420c8383119e 0x1c6c4e087290e26) (w 0x233e396872f0e4a 0x126c1db89c50bc9 0x106430885810e52 0x233c2c589c30706))) (q (q (w 0x1c74392871b077e 0xefe39687310e3e 0x201c467c01b0715 0x15ca4e0c3f907d2) (w 0xedc24f88d508d6 0x18a431386391382 0x155426e84e50c06 0x11e423d87190e46)) (q (w 0x2356472846b87f2 0x186a4e1c4770e5e 0xfb41fa80490116 0x136c269838507ce) (w 0x11d420a856f0b76 0x127439386c30212 0x150c28785130706 0x1c6439187250a46)))) (q (q (q (w 0x142425583b70dca 0x1ca4024c71b0ada 0x1cbc4ca861b8a6e 0x1cac23c847b08ee) (w 0x270e38e87211386 0x16fc2dd81bb09d1 0x190c103849d0ade 0x104c301861d0c7a)) (q (w 0x1b0a103c3b70d62 0x14dc2b3861d9326 0xfd41f882070e52 0x1c64391849907de) (w 0x1cbc4c1872b0e62 0x1cc438e87211386 0xedc24e850e8c7b 0x270e29185370e52))) (q (q (w 0x1c7c390863d077d 0xf9c24e88ce877f 0x1ca41db850f07d2 0x148c235872b0a6e) (w 0x180c313872f132a 0x1c64391847b0926 0x18f6397845508ae 0x271600d85f50c55)) (q (w 0xfa44e08415009a 0x1ac42898473100e 0x2712026c3f9076e 0xfa44e08415008e) (w 0xfe42378473100e 0xfac00e8142938b 0x11b448e86c30116 0x18e424f8573082a))))) (q (q (q (q (w 0x1344e283b50c52 0x1c8c2aa85b509ba 0x115422b86e50e32 0x12241c1404d87f2) (w 0x27162f4808b890e 0x1c9438d814b0d56 0x13429189c98d86 0x42424386aa9397)) (q (w 0xedc23986c3125e 0x150c29b83830e52 0x1cac4e487250e36 0x1c7431e871d1396) (w 0x1b0a084c72f0e3e 0x11cc1f4863d827a 0x1c4c39489cb876e 0xecc23749cd87f2))) (q (q (w 0x184425284110a36 0x1c7c4e689c8939f 0x2446488858093a3 0xe0c1db85a10832) (w 0x148c38985430e52 0x1c744e487250e36 0x1c7c38e89d10e56 0x274639881090e5a)) (q (w 0x270440384bf0aa9 0x1c4c39483b70a1e 0x1cac2f484570a46 0x189c24984770e5a) (w 0x1c64391847b0c06 0x10f24e0c45708aa 0xe0a4e9c5a10832 0x1aac4e089d3137e)))) (q (q (q (w 0x1cb44e8847708fe 0xefc22c86850212 0x1cbc39087250e36 0x426398871f0e3a) (w 0x1c841dfc4531305 0x11ac39046ab8e56 0x239438e872b0e5e 0x162c4de446b88ee)) (q (w 0x1c6439188830802 0x1ca41db872b0e62 0x1cb439785230e26 0x220e0cf893e8803) (w 0x11e423584010bd1 0x1c84355847708f6 0x100622987310e3a 0x10c424c83f10091))) (q (q (w 0x14dc1c18729083e 0x1cc4392871b0a86 0x16ea024c72f08a6 0xfbc2b184db11be) (w 0x243a235c7310932 0x12423546ab8862 0x126229872f0e42 0x168421583b71221)) (q (w 0x1c4c2a187290706 0x10ae392871b0a46 0x243e39289cf0a09 0x124396842b1391) (w 0x1004398871d0e42 0x17a2024c71f0212 0x186e229872f0c36 0x1cb438f842b0e39)))))) (q (q (q (q (q (w 0x11e430d85e90e62 0x1004024847708f6 0x1c7c38e87210212 0xfc410340498e62) (w 0x1762084c49907ea 0x148c389872d0b1a 0x156c0db85bc840f 0x137424f41b789ce)) (q (w 0xaa415685750b7a 0x18a431c81b702ee 0x17642ee852f0a5a 0x16344c1845708aa) (w 0xb8416442a987f2 0x24740bb80b1016a 0x14bc1c481b302ce 0x15542ad894f098e))) (q (q (w 0x182431c84dd0946 0x11c430186290e4e 0x115c22a83b5139e 0x81c1fc89831236) (w 0xaa439686110822 0x1c64372847d0e56 0x206205ac7290e46 0x2d439742078892)) (q (w 0x100629285d8816b 0xaa623e858d0552 0x1c64372872f0092 0xc0c2d6442b8e46) (w 0x55c38b83550bca 0x1cc42b6861b8d86 0x1cbc22c868506f2 0x1c6437282a90a46)))) (q (q (q (w 0x260c026842b0e46 0x11dc46a404d8e5e 0x1cbc1548731009a 0x13639187190dca) (w 0x12429b83790c35 0x1cbc22c86850e62 0xd6c26d89568553 0x55c4c987170aca)) (q (w 0x16342ec85230d86 0x1cac397856d0552 0x190c29842a98e52 0xe3427684d28857) (w 0xaa424b89ca8c37 0x14dc23542a9809a 0x136c475446b8e62 0x11ac2c685bb0bb2))) (q (q (w 0x5da235c49907de 0x177415681bb0a56 0x246431485bb0bb2 0x1ac408484130b1a) (w 0xfd41f8846b0e52 0x1c6439182a90932 0x134395872f0dca 0x6ee42286c28213)) (q (w 0xd5a154c41108e1 0x186c024446b84de 0x14dc4e184ab0e4e 0x263c398856d0e36) (w 0x1cac084847d08ee 0xe34269404d809a 0x1c9c321c4a50213 0x1ca42aa84db09ba))))) (q (q (q (q (w 0x2734422c3f91396 0x258c36148d58a46 0x1c9c26e855b047a 0xfe44e58729094a) (w 0x1241bb89990e56 0xfe438d89cb0e52 0x134396872b11aa 0xb842de48d58e5e)) (q (w 0x6cc0b381770b26 0x13741c484c70ab6 0x1b943918727129e 0x12944cc41678e56) (w 0x182431c84a302ce 0x14bc29686030c52 0x2d41bb88450a46 0x1c8c38d89cb0e52))) (q (q (w 0x1cb422a84570e32 0x1cac1fc872f009a 0xedc39440b591aa 0x43c318841682cf) (w 0xfc4239836f0d86 0x1c8c1db86b11396 0x129430d452d8e32 0x211605b84168c13)) (q (w 0x14b4394853b0375 0x158a46ac45708aa 0x2642488c3a3073e 0x243c20c8383080a) (w 0x1846392871b0c22 0x24fe2b383a70ac9 0x1ca439686110c3a 0x235422b84550a5a)))) (q (q (q (w 0x2d6397804d016a 0xb5a296c6090e25 0x2114237460985e6 0x233c1f346119272) (w 0x2d44c1461d87d2 0x233e1378568908b 0x138c0bb83410e2e 0x128c1f184c509b6)) (q (w 0x197c31886390c22 0xfc41fd836f0c52 0x12642c9859107de 0x1c9c1ca85d90bbe) (w 0x14dc29687130e62 0x1b9438c87230a12 0x1cc2308c5230e5a 0x10941c185d90a86))) (q (q (w 0x148c392871b083e 0x12fc31e83ec8c63 0x18c42dd861b0e4e 0xfd41f8862f084a) (w 0x143c24c80b70936 0x1ca41db86b108e6 0x1c6439185230c22 0x12641f7890e8c23)) (q (w 0x1cb439780b50c22 0x18c6422872b009a 0x197c49f82670375 0x1844318849907f6) (w 0x13405a88450e56 0x136c2b141bb8e5e 0xfc431784250b76 0x126405b83ef07ea))))))) (q (q (q (q (q (q (w 0x1ca41db86b108e6 0x1c6439186110376 0x1cac05a804d0e5e 0x129428d40b5908a) (w 0x184624a80b48377 0xedc39486430e25 0x139430186270c3a 0x1c8c291855509b6)) (q (w 0x201a318c7270e32 0x26641d983770f1e 0x18740b384a50a36 0x1c9438d87270c62) (w 0x189c39583f90e5e 0x59e38c87230c06 0x165e2e082af0b2d 0x192c0b384dd1026))) (q (q (w 0x1cac024839506de 0x11ec39787190e46 0x1cb405a847d08f2 0x1602024c611009a) (w 0x189e21981678832 0x143c24d861b12a1 0x148c2968729076e 0x11dc2f4847d0e62)) (q (w 0x134396847d0e62 0x59a296c0b50092 0x165c2dd46318b42 0x18f646585be8b2f) (w 0xf408146438e62 0x22dc177868508c2 0xd6a372c2dd0e2e 0xb74372871384de)))) (q (q (q (w 0xf9c1fd865f0c86 0xdbc3258597097e 0x143c3188383072a 0x150c39484a7076e) (w 0x1c9438d85230a6e 0x11dc39687190e46 0x11f4398847908f6 0x12429685e90e4e)) (q (w 0x11f439884770e5e 0x126308804d016a 0xef2026c5a30b05 0x12e1f583e70096) (w 0x1352024c0490e3d 0x257a05ac4d90746 0x26621b7c5b11066 0xef625281bb079e))) (q (q (w 0xcb4253c57b0bc9 0xe941d5883c897f 0x15e62bc85e48a5b 0x7e4308c11f065d) (w 0x15e62bc89988c87 0x192e12582ed1061 0x197e196820d0de5 0x26b4176824b069d)) (q (w 0x177c2ee85930b22 0x146c0f7854e8dcb 0xfcc4cb471b8a42 0x126024872087e7) (w 0x20f44cc84ed0951 0xa6c16a47238a6e 0x14841ed89a68e4b 0xd3416347278a36))))) (q (q (q (q (w 0x134c01881aa8e53 0xacc152472b89aa 0xe0a396c2db05b2 0x116c1c1472f89ee) (w 0x13c4084473188be 0x119c23283828213 0x1e3e186835888cb 0x13ac4b684371205)) (q (w 0x10c41ea8808907b 0x211629f85e89013 0x174245bc53d0705 0x16a42f348d5861a) (w 0xcbc06282a29207 0x26924a7c32b121f 0x133c22849518766 0x17442e782d9085e))) (q (q (w 0x173a217c30101da 0x1044228495785ea 0x1264bb804892bf 0x40a4b1c53d0bd1) (w 0x126c28e49778076 0x26461fc89b0931f 0x134a209c4131341 0x167c4ab49938886)) (q (w 0xa6c0f7832a92af 0x26864b4872a9333 0x16124d2c43f0b01 0x159a4d3c59f052a) (w 0x1b405149bd87aa 0x27062a285e4937f 0x4224e1c29b12c1 0x14e41c149c9894a)))) (q (q (q (w 0x273610881fa9397 0x273e27c84eb035d 0x4c24e8c53f0bc9 0xc044d049d580da) (w 0x4540a149d78ba2 0x276e2c685dc93b3 0x17da4eec3790919 0x131a124c2490496)) (q (w 0x16520c7c4e3031e 0x23e2125c6290c9a 0x10a41254595879e 0xb8c0bb44298562) (w 0x10642ce858093bf 0x177c21485d893c3 0xa6c47b890c8853 0x14b4355838291ef))) (q (q (w 0x13bc49246ab8a6e 0x24061e78900924b 0x19324f1c4eb13ad 0x77c28a464d8c52) (w 0x134c1d5881883bf 0x13cc18785d093cb 0x27a61be854a93cf 0x3f24f5c82d0659)) (q (w 0x9f416a49ed81ce 0x126024871c93df 0x173238ec5430e61 0x9ac4d189810b52) (w 0x20242e549f184ca 0x27d606d82c893e7 0x17924fbc30b0ba1 0x8f41a949f9842a)))))) (q (q (q (q (q (w 0x164c2c889ac93f7 0x27fe252881893fb 0x5ba500c8590b79 0x892061c02d0186) (w 0xbbc3a44a0383a6 0x281e2528520940b 0x139e27284e71359 0x282611f82410be1)) (q (w 0x282e08781130be5 0x21e20cac3c90329 0x9040bb43c9880a 0x343744879847e) (w 0x2836003873f0022 0xcba507c0930471 0x95411b4a1183ea 0x8e42f6823a9427))) (q (q (w 0x28560cd84d48bdb 0x148428e83d10781 0x165e3268596942f 0xd62326c73f1419) (w 0x2836134873f8612 0xd5a50cc30306a9 0xa7c1964a1b84c6 0x4dc05d813a943b)) (q (w 0x73c1d789368177 0x8542f44a1f815a 0x288e0e181b09443 0x26a60dd84a51351) (w 0x289614a859f0b05 0x24a2513c5b50bb1 0x66c1194a298f3a 0xcbc062832a9457)))) (q (q (q (w 0x28be1ed8504945b 0x28c618183090c99 0xb9442c84630d29 0x28ce0c5823a85cb) (w 0x15d251ac15d0d4d 0x148c2ac4a37850e 0x5f412a888e9473 0x28f61e6840a9477)) (q (w 0xa8251fc0c102e5 0x29062c48581056e 0xb6240ec41d1039 0x5bc11d4a43834a) (w 0x8442b24a4582e2 0x13640e181aa948f 0x58c3494a4989a6 0xb96172873c9497))) (q (q (w 0x273629089cd0a35 0x1232526c38d0705 0x293e2f385e507b6 0x147a528c2470cc5) (w 0xa1c1634a538a46 0xd8c25688a894ab 0x295e1328352895b 0x136252cc21d0641)) (q (w 0x27ba52dc0290056 0x27be11183210316 0xc8252ec1930f9d 0x17a252fc27f0672) (w 0x225c4e54a618a92 0x298e26781ae9397 0x24ea532c49d0ae9 0x14f42f24a678b36))))) (q (q (q (q (w 0x29a41b4873094d3 0x2622534c59b0b02 0x1aa2534ca690972 0x172c15984b713a2) (w 0x32453485cf1226 0x166c2c1858106d2 0x14741e8852094d3 0x20c047865a94d7)) (q (w 0x1b3c03f866a94db 0x64c113407f94da 0x297652e873c94df 0x1992538c47d08e1) (w 0x1dc43648a7382aa 0x29de29d851c94eb 0x29d253cc9e10705 0xf0253dc0ad02a6))) (q (q (w 0x29ac290832f00be 0x1aa441c81ef14fb 0x12dc48985cf0566 0xda406489a50b96) (w 0x1db24d2c5830b02 0x15542ab83f9048a 0x2a0619b832094ff 0x2a0e3b6808f0d91)) (q (w 0x19de33b825d0ef9 0x1f9c00680070c69 0x95c1288006950b 0x95c12886a8950f) (w 0x3400386ec9513 0x5bc1194a8b8eb6 0x624006800702e2 0x2a3e36b800c951b)))) (q (q (q (w 0x1862548c6d7000d 0x26aa547ca91151e 0x26ae11b823300ae 0x26aa545c0111515) (w 0x445464a91945a 0x2a46548832e951b 0x1b5c5468a9383ce 0x445474a958d9a)) (q (w 0x10dc2d64a8f8dae 0x2a662f48a978bca 0x1bc254dc0ed05b5 0x1dd4003800d0022) (w 0x2a7e12a89aa953b 0x20ce2c187091065 0x15942b483d71145 0x2a861db876e9147))) (q (q (w 0x6fc15982cf0625 0x2a9625284d49547 0x2a9e0e281bf0465 0x2a5e29f8a971089) (w 0x16b2554c38509b1 0x14fc28e48ed91da 0xcba556c1eb1557 0xacc1954aaf83ce)) (q (w 0x16ae47685aa9563 0x100e1fd84030f61 0x23b63e384590d25 0xf9a559c5370ac9) (w 0xedc1f44ab5876e 0x2ae61c283ec956f 0x1a55dc1a305b5 0x1da55ec3050616))))))))) (q (q (q (q (q (q (q (q (w 0xf6605180ab07b2 0x7d455fc3db0a95 0xaec55885e70bca 0x2b0e12b81889583) (w 0x2612562c1f5142d 0xc2c1ac49858b16 0x2b2629286da958f 0x2afe2f28abf0bcd)) (q (w 0x8e2560cac106a9 0x283a565ca5b034e 0x5c45478acd8332 0x2b3e36681e703e6) (w 0x24c568c09102dd 0x1b3456782370466 0x24c0488618959f 0x9c016823895a7))) (q (q (w 0x11f42f486e295ab 0x2b6656a8a3e95af 0x123256dc2d905aa 0x2b7621b808b07aa) (w 0x2b7e10885e91076 0x8540be81831529 0x2b860f58a76952b 0x17342e783ab12f9)) (q (w 0x10341bb840e92fb 0xedc0838474881b 0x2b8e1be840a881f 0x2b96371847d0da1) (w 0xadc49a805d0659 0x84410a823295cf 0x8e402c81fe95d3 0x6fc0be8aa715d7)))) (q (q (q (w 0x13742ab4aed838a 0x2a3a578c24515df 0x12a2579c26704da 0xf407e4af58af6) (w 0x6fc0de835a95ef 0x179456e85e886b7 0x2be6275856495bb 0x1b4c13281650d91)) (q (w 0x151449f84070cb6 0x2bf603c823695f7 0x1b5c3668afb15b9 0x16a42f24afb8a8a) (w 0xc140af86c895ff 0x4a424684310b9e 0x13dc04586a70da6 0x16a436b86cd0ad2))) (q (q (w 0x2c0657f890307b6 0x1b5c366855d13e5 0x19fc0b186c88abb 0x1734232830513e7) (w 0x16a436b86cd0b96 0x1574580855f0da6 0x16a44818aff07b6 0x240e0b1867e8abb)) (q (w 0x1744185830f13e5 0x15aa580c6d309f2 0x202427c81c50e3a 0x158a581c6cd0dae) (w 0x202458185cd0bc2 0x13e436b86cd1602 0x1b5c366871c9603 0xb6238ecb010bd2))))) (q (q (q (q (w 0x58c3694b01888a 0xc2c18786c90cfe 0x2a3c27c871d0ba2 0x594369455d8aba) (w 0x161e2c386de8e3b 0xe0a581c3b708e5 0xeac2834b05880e 0x14422e4c5c9039a)) (q (w 0xe844074b0783b6 0x201c3694b098756 0xa8400589cc9617 0x2a3c586c19f0336) (w 0x16042c4859f12a6 0x1a9a587c4a50d9a 0x2c3426a4b118272 0x8444a98a8f09de))) (q (q (w 0x1b340dd85211352 0xdf44c34b0d894a 0x3241de83c10bd2 0x146425286d70d9a) (w 0xe4430c4b1380c2 0x1862589c0611626 0x2c5e1c88b15883a 0x12940308b130b12)) (q (w 0x17642428b109627 0x1604371858b0876 0x15402f84190c62 0xe0c38286d10782) (w 0x14745358523071a 0x129436b86cd1626 0x16042d28b0c9623 0xdf438484190c62)))) (q (q (q (w 0x20cc16b4b0d894a 0x141c39582911627 0x73416c4b1982fe 0x160c150819f09aa) (w 0x113458c85b1151e 0xe0c29c853d130e 0x2c0fb81f9161a 0x84436b86cd0006)) (q (w 0x129458885210376 0x2c3445b8986889b 0x1b5c3668391162e 0x113458881bb094a) (w 0x1fc11e80a6889b 0x1b7245bc2290446 0x29b41f583fd0ad2 0x1132536c0a70cb6))) (q (q (w 0xc4587444d871a 0x84454784f309aa 0x2c3622684a50376 0x1b7436783851615) (w 0xecc1e683d10dce 0x1b341c18a6b161a 0x11342cf859d0dae 0xf4658b838d094a)) (q (w 0x12941e88b170b01 0x2c2e2528a6887a3 0x2c3625284490b01 0x13c405a82cf0ba1) (w 0x2c342ce83830742 0x25c454781f114d6 0xf4436b86cd0522 0x2a3a4b8c4a5089a)))))) (q (q (q (q (q (w 0x13c44b489a1152a 0x147453583830742 0x16742cf82a112a6 0xc25286d70d9a) (w 0x25c422683d10016 0x11342528971134a 0x6f40e08a6c8743 0x14c54788990d86)) (q (w 0x25c6367821103ee 0x1b5c3668a6b1499 0x268625283a10e12 0x6ec461838512e1) (w 0x2a3c27984d500c2 0x2c2c1e889a103e2 0x11341d085830b3e 0x225c4b44971894a))) (q (q (w 0x6f44b885390706 0x6ec54784f309aa 0x167c4d0806103e2 0xf441d085830e12) (w 0x129436b86cd089a 0x14e427683828743 0x141c1bb89a887a3 0x167c226c5a307a2)) (q (w 0x2a3c14885830e12 0x7dc0f881bb1492 0x1b5c366800300c2 0x203c25284d90386) (w 0x69c30c49718742 0x16042c181fb0192 0x7ea4d0c59f144a 0x32414a8619034e)))) (q (q (q (w 0x1132536c5810b06 0x2a3c4d08a6d0b4a 0x1b5c36682110a32 0x203c25284d90386) (w 0x16f2226c9710742 0x1b840d486c505d6 0xf341e988b68a33 0x1b5c36684ed0706)) (q (w 0x1464080867e916f 0x296c01188b713ca 0x203c26d86c31492 0x11340dd81d30316) (w 0x30c16b82bd0b16 0x168c36b85a5130e 0x29b415b82bb0d9a 0x13644b881831342))) (q (q (w 0x2c52061c4a50742 0x168c4c380c3034e 0x60c4d08a6d0b4a 0xe8425284d90dae) (w 0x197430c40c392e2 0x11ba32ec0c90a33 0x240436886d315ae 0x160c38485b109e2)) (q (w 0x1b5c36684110cba 0x11340dd83b312e2 0x30c54785d303de 0x203c25284d90386) (w 0xa74524465d8742 0x146626c8519000a 0x146445bc41d0b11 0x2a3c0f7897103d6))))) (q (q (q (q (w 0x129426c81c30186 0x159a4d0c3a1101e 0x91c1114a6d95f6 0x186452d80a70cb6) (w 0x141c4d083a7075e 0x1b8c2cd8a6d0dba 0x14642c185890cba 0x83c0f581ef0d86)) (q (w 0x11340618a8f041a 0x70c0c581d312e2 0xe8440784a509b2 0x19fc17582c68187) (w 0x86c524802d0202 0x113636284d90316 0x8f41fe80a70cb5 0x15436785570aaa))) (q (q (w 0x1b0c0d386191186 0xa4415982b5089a 0xebc2d1858304fa 0x141c4f28a8f074e) (w 0x14dc29f86e10dba 0x70c26d86d71616 0x14841d0880f09b2 0x1294061851d0a46)) (q (w 0x69454a82a080ab 0x91c113444d8306 0x230c053865b00fe 0xe8426c818b0a32) (w 0x155a28cc6c3094a 0x296c053865b048e 0x1b0c28c829b1492 0xebc2d88583089a)))) (q (q (q (w 0x136c2838379074e 0xe8440784d90386 0x8540c186dd0a46 0x154535854f042e) (w 0x15625280c30a3a 0x1b3402a84f114f1 0x29ac1d0880f0dae 0x59a02ac4a50186)) (q (w 0x29dc1e88a8f0b4a 0x70c36b86cd00aa 0x14741d0880f09b2 0x1c2202ac4a50186) (w 0x29dc1e88a8f052e 0x13640e186d70d9a 0x30c28e83a1101e 0x27fa0b3c055094a))) (q (q (w 0xe0a226c3790b3a 0x14fc226898709e2 0x32414b8581151e 0x13640e186d70d9a) (w 0x29ac28e83a1101e 0x59c02a84a50186 0x2a3c29f85b080ab 0x60c2d1854e889b)) (q (w 0x1c241c184f1089a 0x29ac0b380550b06 0x13640e180c30a3a 0x1b3425283a1101e) (w 0x17c09340558dae 0x98c0e48a8e8187 0xe8624e84c882cf 0x19fa226c10b08e5))))))) (q (q (q (q (q (q (w 0x95c471451988b2 0x15f406482a48b3b 0xedc3ff465d856e 0x268615b82d492e3) (w 0x8ca4ffc25106a5 0x304152405980b2 0x16f2152c2d905aa 0xe4c22848e191c2)) (q (w 0xe4075810294f3 0x16602c8238952b 0x17a402883df00e9 0x1b6a56bc1350276) (w 0x20ac11283e912ba 0x196c367807f07f6 0x994547495d8d86 0xc145474afb84d6))) (q (q (w 0x15436f4b0d8616 0x10cc4e54b0f8db2 0x10ce2e888a30b9a 0x272e0e481c30471) (w 0x28fa588c4f91145 0x2c56196832f03e6 0x54e0a9871d0cb5 0x11f42df83490bb9)) (q (w 0x11dc47285588e3b 0x193258bc3f91306 0x41258cc26b04ca 0xdac2554b1b81a2) (w 0x14d610a85348957 0x29d2518c2f91461 0xd9c2ca4a7582a6 0x24061b489008b2b)))) (q (q (q (w 0x284a354c0110d51 0x3c455d4b1d83d6 0x274e22e89d29577 0x12b2172c34505c9) (w 0x60c54b44ad82da 0xf4625c83d0952f 0x18ba4c3c88b130d 0x12cc125462f86c2)) (q (w 0x2b060c18ac08497 0x2c424bec89312f9 0x116c2174b1182fa 0x116e25889ac885f) (w 0x139a391c3710e45 0x12c44fe44e7895e 0x138625784e0935b 0x25e04b80030131))) (q (q (w 0x146c28e80610781 0x1aa60c486a88133 0x28ea4e9c48713a5 0xddc39149fd830a) (w 0x27c612f89f08e47 0x152a2bcc3690af1 0xc641a94a3b8422 0x2a2e3ad8a8a963f)) (q (w 0x2c8638485b10b05 0x7fa591c2f106a5 0x2c9611980590422 0x2c9e17b82f11519) (w 0x2ca600780130de1 0xdfc595c4b90131 0x1592597c4b5165b 0xb62598c4b70972))))) (q (q (q (q (w 0x7a40bd4b33804e 0x2ca4148829d153a 0x2cd602e89aa9653 0x2cde26a80b50a0d) (w 0x2a259cc0ef02e1 0x1840fd4b3b841e 0x7ea59ec51d0a36 0x21d40dd8061041a)) (q (w 0x2cfe0d1816e80c3 0x2d0633783fd0f4d 0x2d0e28e8a6b0a9d 0x2a1c00680111489) (w 0x2d1612882570312 0x1c00680110ca1 0xedc47f47eb8fd6 0xedc23a48ff8766))) (q (q (w 0x29b62a28a6c968f 0xcb25a4c0bf0241 0x1bcc1964b4b817e 0x22460c188910de7) (w 0xb5a5a6c26b11c5 0xa6c4194b4f81da 0x2d4e2a285e896a3 0x2d562a285ab1381)) (q (w 0x1c925abc2110655 0x2c9a4e1c9c3037a 0x2545a24b27896a 0x440ba4b5984ba) (w 0x2d6e25a8007001a 0x5ba5aec28d0d51 0x180430b4b5f8022 0x185e45886de8c03)))) (q (q (q (w 0xc2c5b0c25706a5 0xcbc02f812096c7 0x13742de405f945a 0x2d9e0fa8a9096cb) (w 0xdac1b383730e35 0x98c1348b5c8e37 0x2dae14d832a96d3 0xb5a5b6c0ef05ad)) (q (w 0x1c9614d8725005a 0x2afc54c89e90b59 0x19541c884d68b5b 0x2dbe1db86ce93d3) (w 0x1742599c0291665 0x16ba1d2c3a7074a 0x2db22d7c29b051a 0x85454c4b718532))) (q (q (w 0x14722d6c5ad16e7 0x11ca5bacb43042a 0x69416a4b6f96de 0xb640cf8b5c96ef) (w 0x113c26c4b7985ae 0x11c44c285dc96f7 0x22ee45d8566930b 0xb225bec0550db5)) (q (w 0xbfc5ad4b7f850e 0xc442e74b8185ea 0x3400886829707 0x2e1634c80070d32) (w 0x4400680070ca5 0x65c16c4b878fbe 0x79c5164b8985fa 0x4400381709717)))))) (q (q (q (q (q (w 0x2e3e5ad8b20971b 0x1bda5c8c2fb05ee 0x1eac008800d000e 0x1eb40c987389727) (w 0x2e5e0c984c6972b 0xd4c2f2855f0b99 0x2e6e24e8b069733 0x1caa5cec2d51631)) (q (w 0x29943164b9f89d6 0x2e7415f8287173e 0x9940c4816f16b6 0x23145c3832b0dda) (w 0x340038a8502e2 0x2d6c35481890022 0x162c25d859b0b52 0x99442388711732))) (q (q (w 0x76c1904a6586a6 0x17362cd85cc9733 0x2e763d383b70f71 0x268a5d0c3b71259) (w 0xcac5458a8d160e 0x157c275862d093a 0x2e1c0c481710a46 0x4400386350a6e)) (q (w 0x12e43548873001a 0xc14185854516b6 0x27c411949a394ca 0x1c0b8816f1302) (w 0x15140088189001a 0x299418583050972 0xcac54549f19346 0x86c395862d1736)))) (q (q (q (w 0x18d40b889a313e2 0x440038b8710e6 0x2d6c0c4800d0d52 0x12e429185370a8a) (w 0x299418582fb060a 0x27c60c98a549347 0x21cc542832b1516 0xb740b981710c5a)) (q (w 0x6245ad82fb0c9a 0x2e6e53283050616 0xc145cd8861000d 0x2e6e4d18a650616) (w 0x268c5cd88610019 0x2e6e53283050616 0x268c5cd88610021 0x2e7c532830b060a))) (q (q (w 0xc2c5ad82fb0436 0x2a32430ca65060a 0x21844c0825f1662 0x2186532830b060a) (w 0x26060c581d30465 0x29942b285c51381 0x21864d1886104ca 0x3400880071091)) (q (w 0x19240ae80149347 0x29960068011000e 0x4ec09a805100e9 0x64c06d869a9737) (w 0x5340a8866e9747 0x2e9e0068014974b 0x268a5d4c4590931 0x1c31649a38f9a))))) (q (q (q (q (w 0x1f6e3ed800d0022 0x2a125d5c1930445 0x6f411d4a858022 0x2ebe14a804c975b) (w 0x88a555c1ef1555 0xf7c2a74bb183a6 0x39c07581709767 0x27de27989f6976b)) (q (w 0x2ede3ec85a30fa9 0xb45738b4b02dd 0xadc15d82d505ae 0x2eee2cf87d49773) (w 0x27625dec08f0f4d 0x276636987b9011e 0x3645dc87570f4e 0xaec15b878d05ae))) (q (q (w 0x21641644bbf8e42 0x3644ec4bc18e7a 0x23c0a149d98e42 0x1d5c19681070da6) (w 0x36439082b713b2 0xaec1aa49d98f4e 0x2f161438bba9787 0x16fc2de839d09d1)) (q (w 0x10ca274c7d710b2 0x13a42d48af909d6 0x17dc3e987cf0c7e 0x6cc11f82450326) (w 0x1f341128229047a 0x60c3c686fd0f96 0x1c8415d858b054e 0x2efc39e8bc30ee2)))) (q (q (q (w 0xb345e2885889d3 0x2eea31fc73d0596 0xa1424f8bc10aea 0x5dc2fb85f30c76) (w 0x1e2c0ec81db03aa 0x162c15386fd0f96 0x18fc0c98191031a 0xa1c5404bbb8e7a)) (q (w 0x16a42cf87d90faa 0x2dfc4188bb69783 0x13a410f8bc110b2 0x1cf4390863f1776) (w 0x18fe5e18771177e 0x2ede34a814f0da5 0x21642df845301fe 0xaec15e858b0fae))) (q (q (w 0x2f0c3b889d9177e 0x17cc04286d29777 0x87c1a7834102ee 0xb2c144818d0322) (w 0x1bf43e5878b0592 0x17dc29785569783 0x135431d87d309b6 0x15d424d849f173e)) (q (w 0x62c0c982c10f9e 0x5fc37e87cb0446 0x2f1639e8721054e 0x176c32383cb0a61) (w 0x9141a385f70bba 0x2f041718bc5047e 0x167c3ec87d509d2 0x7f42848bbb0b52)))))))) (q (q (q (q (q (q (q (w 0x1d5c573893503a6 0x60c37e87cb0c7e 0x1cf4390858b054e 0xb8e5e18771177e) (w 0x1b4c06d80ff0d29 0x1f5c42c85bf08a6 0xaec15e858b0b3e 0x1cf41718bc313b2)) (q (w 0x6341134347977e 0xc8c2ba834b095a 0xa1c08a81d903aa 0x13a40e9832b0eae) (w 0x37406f87a7011e 0x1c8415b858b054e 0xb8c3dc8bc30ee2 0xd1c3ea8bbf0e7a))) (q (q (w 0x12dc2e542e38da6 0x9343bd43478976 0x64c3f7424d91de 0x13a611388290e86) (w 0x9ca298c00b0541 0x9ce05480a5038e 0x261a31fc25d06ad 0x191e1b5836906ea)) (q (w 0x23f2390c29b0b09 0xff447a48ef8306 0x24d60d28ae891fb 0x1c3a4ecc1990471) (w 0xffc4cb470f867e 0x265e149832c87ff 0x2b9e26a89cb166d 0x17da513ca270931)))) (q (q (q (w 0xcaa5ddc2e905c2 0xf2c2994bbf83e6 0x2f060fb82368797 0x17aa5e2cbbb1095) (w 0x17fc21541118222 0x2be410888a28857 0x176c26d889a8bff 0xf41c1489b8b7a)) (q (w 0x2f260de81b0978f 0x173a5e5c25f06ad 0x15a25e6c59f060a 0x37c2f54bcf873e) (w 0x2f4e159887097a3 0x15142f4893f0115 0xaa6154858497ab 0x16625ebc0291445))) (q (q (w 0x11942e84599884a 0x2f66187854309f2 0x128a5edc59b0bcd 0x7411484c903b6) (w 0x18142fc80e10032 0x295413f82851412 0x660c982c70596 0x159c44b83db0705)) (q (w 0xba40c682c681c3 0x8a40a082cc85d3 0x8a416281428283 0x17c40868110858b) (w 0x50419d8191031a 0x436193832114be 0x229a088c0dd17a1 0x7540ec8191031a))))) (q (q (q (q (w 0x2f4622b84988bf3 0x17725eec30506a9 0x6344544bdf88fa 0x15d42cc857697c3) (w 0x17dc302864f093e 0x8f411345998be2 0x22404285f28c9f 0x22606482a0810b)) (q (w 0x3825f1c5370acd 0x4442f840e18862 0x4544c24be583aa 0x2f9e08a812508fa) (w 0x2fa610682150a3d 0x159c2b485470e5d 0x1cbe2028b048a8f 0x16456c45478a8e))) (q (q (w 0x2b660d28a4305aa 0x2b6a582c2bb0bc9 0xeac0454adb80b2 0x2fae43385cd17b6) (w 0x1324b7c1cd12dd 0x239a026c4a50522 0xfe42ad48e7880e 0x13b4203856897db)) (q (w 0x239e47389c497df 0xc0427884670ba1 0x2fce1c384c497e3 0x24b25fac4fb0705) (w 0xedc46e4bf788ee 0x2fe602d83c091bb 0x2c6a5fdc1970549 0x10cc2b24bfd85e6)))) (q (q (q (w 0xa2e30a828a8867 0x89230ac0230201 0x7cc30848219042 0x340b782da8c23) (w 0x2d740c48011000e 0x3006108832e97ff 0x62c10f82390091 0x15a2601c23d00f2)) (q (w 0x18041a14c0589f2 0x18062528a6a8687 0x10ca603c5410a3d 0x9644ec443389f2) (w 0x301e0f78c069813 0x10ca285c50b0ae9 0xfe433a443384d6 0x2e5a201c4030cd6))) (q (q (w 0x70c16c4b978946 0x303627984d69817 0x303e0f38253046d 0x281645a8a050d0d) (w 0x22d645a88f30d15 0x2e32479c1ef14ed 0x173a53bc189001a 0x16a62d48b8d860e)) (q (w 0x21cc608c91316b5 0x340904c138b36 0x26ec1c14c158022 0xbf41798bfe9377) (w 0x2ee65dc85e4982f 0x268a60bcc1705ad 0x8444874c1985e6 0x1bcc195490f8306)))))) (q (q (q (q (q (w 0x13e413685648de7 0x2a163f38a849837 0x30765ad8a770a39 0x306a60fc53d08c9) (w 0x13ec2b44bd997b2 0x256e122895a9843 0x34611c16f05a9 0x12344284c25800e)) (q (w 0x19b2613c37f0702 0x1dba614c67b08fa 0x10ec4444c2b88fa 0x30be53b832a985b) (w 0x1aa41964c318d52 0x243c5ab4c15982a 0x159c202848c9867 0x27042a28b53086e))) (q (q (w 0x1ac43c949c184ce 0x6ba61ac3610f0e 0x118c21780d30c2a 0x210407682d90386) (w 0x129458946158602 0x62c1144c378536 0x30e65b5890d03a6 0xb6261dcb57182d)) (q (w 0x223617e826d111a 0x2d5261ecb5d182d 0x29b42ae4c3f8306 0x310611e82450dba) (w 0x9c2453c1d9114d 0x67c15242718392 0x12cc25785ba854b 0x304e3548c12895f)))) (q (q (q (w 0x2c2c19985990fa9 0x6342fc87cf0646 0x1bf43e5873d0326 0x1f640ea87d10f16) (w 0x3b44b945998b66 0x29da2ccc18b0b32 0x1aa24b9c32b16ae 0x243e4318973121e)) (q (w 0x25ce1b5836509a5 0x3074621c1ef129d 0x16a4622cb0b121e 0x1bca623c86313ce) (w 0x7b41974c49852a 0x31361f780a49897 0x313e00180050241 0x2222628c1ef0a39))) (q (q (w 0x10d608180fb086a 0x314e197820f0261 0x2e9e0038011174d 0x251c16c80230869) (w 0x14093443581d2 0x2e7c3164c558006 0x1c0088b5b001a 0x26ce13389b2973f)) (q (w 0x174262bc26717a9 0xa1c31a4c5989f2 0xf8405d80c28c6b 0x159c138856298b7) (w 0x317606880fa84e3 0xebc4b082d30205 0x173c2d3838317e2 0xc0444984650ba2))))) (q (q (q (q (w 0x317e2448a608b4f 0x308a612c6a91849 0xe5c1c54c2382e6 0xb1c450822898c3) (w 0x3196277856898c7 0x25da633cbd51381 0x22e41c5497785fa 0x17d4305862b03ca)) (q (w 0xd7408781131416 0x38e2fd80e2821f 0x1142089c29b182d 0x19740e1802314c6) (w 0x2d3c2e782d90206 0x26220f2c3011082 0x118c0f245fb8a7e 0xa445a741e581da))) (q (q (w 0x251c0b8460b85e6 0x21224a3c32b10d2 0x2582531c11f023a 0x25860bf828d05e6) (w 0x2082634c4e70ab5 0xb8c4d148218696 0x31b629b87d098d7 0x50c04289df0595)) (q (w 0x754142827f0bf2 0x21619b83250646 0x2bc213fc2e30b55 0x1f5c3e7880b11c2) (w 0xc8c4138142850b 0x86429d87d0904f 0xfb2470c1d303b6 0x4441dc83e918c2)))) (q (q (q (w 0x41c31589df8286 0xd04410870f0be2 0x5da2f8c08f067e 0x1f4c50585db0a5e) (w 0x173c27581430b16 0xb9416f82c31082 0x17c41a782dd10b2 0x1f2c1138191031a)) (q (w 0x1f643dc878b0dfa 0x1cf40478a6f0f9e 0xb7e0ab80490f4e 0x120424e82ab0495) (w 0x176c28782c70906 0x1f3c29181930bbe 0xfbc1cb892b0ace 0x1e2c5ce83e907da))) (q (q (w 0x92e2d987a70f72 0x279c4b689b318d5 0x64c63142ab89d6 0x92c3e882ab0f9e) (w 0x2042125c04908c6 0x23c63142ab880a 0x126c55442e58f4e 0x2e7428a83ed072f)) (q (w 0x14ec10c44818f4e 0x277a2f8c06d03de 0x21e4504861f1416 0x164c44d461f811e) (w 0xb940c881930c3e 0xd2c1a6824b0fae 0x91412187d30cde 0x1f2c3ec82df047a))))))) (q (q (q (q (q (q (w 0x23c3dc878b0dfa 0x55c39e80490f4e 0x1f5c23184508497 0xac415185bd0afe) (w 0x136c1028343054e 0xb0c26b84d9069e 0x298c0a180eb0722 0xcbc516832b020e)) (q (w 0x89c0e9818b031a 0x1f2c53787cf044a 0x1d5c3d3808f0dfa 0x174c0a486b70e7a) (w 0x16a463389a28547 0xac63c687cd17b2 0x1f3c473848118d9 0x1adc0c58193043a))) (q (q (w 0xac442c814905ca 0x1f4c33783c91022 0xa8c11e82450486 0x1e343e6873d0496) (w 0x1d5c02487a7011e 0x13543e7424b82ae 0x15d426d849b0982 0xc043eb858d0b7a)) (q (w 0xb643ea827d05ba 0x89c0c5890d05b6 0x173c2d78b4e8547 0xac623183010c2a) (w 0x1e9c04782a30fb1 0xa8e076804902ae 0x29ec161c3ef156d 0x14fc10a82170fa2)))) (q (q (q (w 0xbf401a8a991346 0xb641468a630602 0x62c5b5832b065e 0x23c112822703a6) (w 0xa8c0a481530d6e 0x1d5c02487a70f72 0xa8e0ab824b01da 0xac416c8435139d)) (q (w 0xb7e07683011082 0x3b44bb82ab1119 0x7c08f809a8557 0x159c05680a91802) (w 0x1f4416182e580da 0x1ee40a486b70be2 0x30f411e87a7011e 0x1f4c121866f0556))) (q (q (w 0x1e3402482a3048a 0x1d5c12587cd01da 0xf0428f424b82ae 0xa8e62f81ef0a7e) (w 0xb0e0e681bf09a9 0xef41e68c5b026d 0xe0c2a080730376 0x279c4f082e31346)) (q (w 0x1f3423189c9134a 0x20c2171c4a50f1a 0x52435b434390b2 0xd0c46d87d505c6) (w 0xc7439e8a6f0f9e 0x1f6419b88290fa2 0x92c08a87a7011e 0xb8e0ab80490f72))))) (q (q (q (q (w 0xcdc41882dd104d 0x4543d3808f0fb2 0x55c17180490f72 0x37c45342e38496) (w 0x2141a1c3250646 0xcdc3c586fd0f96 0x223a042c241047e 0x23843e8821710ea)) (q (w 0x268c19281d303b6 0x176a21ac7cd0c16 0x120c0ed82830856 0x16344ed83250646) (w 0xa0c21a87d48507 0x1cf40f282ab0fae 0x9043e9866f010a 0x8f4122823f0486))) (q (q (w 0x1f2c3ec833705c6 0x1243c687cd0dfa 0x1ee41258115063a 0x20a43e8408582ae) (w 0x7645f042839616 0x37406f83350666 0x50c1a78225044e 0x1e2c37e87cb10b2)) (q (w 0x166411341d98e7a 0x1f54143832703b6 0x29bc3e781d90506 0x1ee408a87a7011e) (w 0x1f4a0ecc73d0ba6 0xbf414289a318ae 0x1adc0c582d905ba 0x1f340a48153044e)))) (q (q (q (w 0x20a2141c08f0f1a 0x2d2142c7a7011e 0x14f44d18383033e 0xb8e3c687cd0a7e) (w 0xb8c199c3bd0bd1 0x182c14184a50c62 0xa0e07687a70f1a 0x33406289d50021)) (q (w 0xb6439682fd05e6 0x89c35b818b05b6 0x1f44141814902a6 0x1e9c04787cd050a) (w 0x7640f280ed063a 0x55c125831d0092 0xd2c1a141d9810a 0x8fc08a808f0286))) (q (q (w 0x1e2c37e87cb0482 0x209c5ea8c18847f 0xaac0a4834b0d6e 0x1e9c047823f0e7a) (w 0x9143e987b9022a 0x1e34121866f047a 0x92c04281d90f9a 0x23d2042c04902ae)) (q (w 0x17f408d41d987f2 0x46e05b80018002 0x11f40af86b11272 0x9060ee823f876e) (w 0x92e57f8c1f0b51 0xa0e54c82b70bc9 0x11dc287879d0d61 0x166c4c48bdb0a46)))))) (q (q (q (q (q (w 0x16a46084285876e 0x29a429f853d08ca 0x88a15bc59b1312 0x39430c42e38316) (w 0xa6c0fc8c1701d2 0x2a62074cb6b1332 0x266408943359772 0x90404682268227)) (q (w 0x11c11243438446 0x644120823f1272 0x1afc37183b70686 0x1b1436886cf0d96) (w 0x2b7c1068b3a808f 0x1b644f38109151e 0x8940c9807900fe 0x12ac4a781d30446))) (q (q (w 0x1b3423182850b52 0x1b6c36786c50dae 0x125431e423f8da2 0x234000424188ee) (w 0x41c05b8821010e 0x57c12086b108e6 0x8fc37082e7069e 0x1b1436586bf0d8e)) (q (w 0x1b3c36886db076e 0x263a023c6db008e 0x64c11184c703a6 0x13ac5f686dc847f) (w 0x1764291823f0db2 0x21042e784db0b16 0x118c36786e315ca 0xb1c0c986d8847f)))) (q (q (q (w 0xcac4a7827d00aa 0xc1c1878a8f03de 0x8fe362823f05ba 0xa1641788a10445) (w 0x115c24b84130c39 0x127c2c689190ae6 0x15431d862b0dbe 0x64c0c686d90e1e)) (q (w 0xb9c1a782850322 0x1b5435f823f0dc2 0x1b8c28486c50d9e 0x74c5d5423f8da2) (w 0x92c623894f0db2 0x1b5c3668463056e 0xfd45e8424b8d8a 0x11cc2098470886b))) (q (q (w 0xb2405880008903 0xcb4410827d010e 0x1b7c21a8481020e 0x64c1a786d900aa) (w 0xa140af82410322 0x1b5436586bf0d8e 0x8fc12586e105ce 0x1b4436386c5008e)) (q (w 0x6d425640478d9e 0xcfc1a08087011a 0x276c41085bd0aea 0xb7408380b70b1a) (w 0x11cc37086df04fa 0xb7c48682db05b2 0xd0c35886dd0316 0x1b2c35f86c703b2))))) (w 0x1b3c36883b701da 0x58c6e315ca 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1338782645162543749576811622776838),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,140212951839876676484306725434290480594968),(31,7822338328240803946633),(35,450656419291439795793704640542),(36,1425454),(37,99740291233318485568880710),(38,9335147005214604058805),(42,133606435250206),(44,96768768655499),(47,111612980969628),(48,73450951463264431780536494),(62,463914747386011655),(63,9664061455),(66,864786796234940447),(68,950361788171845811),(69,9335079443521531822237),(75,11678122127),(76,129758144512204),(88,343035035476227664151430894816162040111134),(90,127008761258150),(93,120956816351372),(97,111612913737874),(112,72846193342493847952310448),(113,14462490561363849658374),(116,73450914538226897512505374),(132,136904701657289),(134,20771215838525594552040946039781605407),(135,9683463129236884724661165120370812242668602638342),(136,117570471175457090184601610),(137,73450914538226897512505494),(141,1683603422718953213516427619811334),(145,12483526811),(146,98410317701146),(149,121508115734677),(160,16624574905800796888358939),(169,1179713),(179,8597052032044659515422),(183,873790146729820294),(184,873792345753075846),(185,873796743799586950),(186,124804368777350),(187,14905419600110310195234),(188,873791246241448070),(189,873793445264703622),(196,107214464712872),(199,544992186337779753),(202,13429788193594314203180),(213,819750800968704134),(214,1035927981531660455),(215,1035923583082487942),(216,1035927981128999046),(219,544999334170198057),(221,1094504467595583690),(236,4612194984015663063088),(239,481939041164943371),(240,10994520702001000833034),(241,10994736874783114616842),(242,1121498574078984345),(253,837765199746654346),(254,1053937981860438154),(255,1053944578930204810),(259,74962256293719262833041608),(292,123616834470152191827386402),(294,8855301942176215605295),(312,72846488431838485972091024),(313,594274090083935937876026572940),(315,1080969475564880016),(316,7084382990303103352984),(319,9150688575525389451360),(321,1139547061408858291),(325,2312358120432819174024336059219974),(336,837769598330101906),(337,9335110950025413501066),(338,73148535320217816925634729),(340,9003105580542421852186),(341,72846193220877963698053265),(344,76171513956544092673646745),(347,76473745663677920026575001),(353,127008761127081),(354,16624611799288943837659150),(369,91812442529834),(370,596749969978048265989374845073),(372,544965794837422121),(394,1116998273120780440),(396,1116994424628682904),(409,9335147005764628701378),(410,76473708765686720454156471),(419,16711983320),(429,12953395367),(439,623996742240588306150480822446),(453,1468229558448218118),(457,126457260597382),(459,127004733890631),(464,517972787932479526),(466,136903225057464),(478,8966180598543021744322),(479,977343248056680527),(480,13691871370),(481,15705137290),(484,1139543210634641553),(485,2515288693821595332952751874785324),(488,72846525446946367144100034),(492,53199082445646305766228104),(505,563012082808250445),(511,563012082808397901),(512,563013732679901276),(513,131951059804241),(518,16107839632),(519,698116772222091343),(521,2332724719933924086383570313297926),(523,1522279351851835410),(532,20771621605574722358532351492748804162),(533,2271899778577775211286597128749090),(535,1121523315103948953),(537,5111783787105978287095069350920361),(538,544988887400439881),(542,73752592536779443454320793),(544,977397129965658290),(550,414381198463688733),(557,2535581007851665260734022372622370),(562,9187505488733100589209),(565,16174817425),(576,2332724720236450689190755142156294),(583,16913244316),(584,133603213631642),(592,194621209362531),(593,194621209395299),(595,1139544312227061939),(596,16242229475),(597,16242262243),(599,8121000024),(607,9335147005764091469978),(624,2454431560583041301546289728946210),(627,2535600816102142132265419658395682),(628,70730646769417284110114830),(638,136905573867689),(639,1117024664621465800),(640,1117024664621465768),(641,1080992019110232232),(642,74962293209726508034818248),(643,1117024664621220008),(645,4280162598988328353835),(652,684613670324084766),(662,1139543212648243401),(664,837769598330101899),(665,2515288693821595292415957181939756),(666,130307833077937),(675,616566985757421325704538464401),(677,1080994218401956012),(678,623997044324487282064988283088),(679,1135039063399170220),(686,1139547611097038878),(688,571997214079711165617330774162),(700,9335147005764628537548),(707,9003029036946714148894),(714,1026942225639629000),(715,20605488388510002600252167781001789506),(718,106115154436265),(723,5132066185525811697936642151342233),(724,1139547609419391129),(725,1117027414004564148),(726,76473708765688922161709233),(728,1135043461982617780),(740,131957033476281),(742,1139547611231748280),(757,14351864145614343323654),(758,8633913992245169733770),(759,14499438098204019736582),(761,14942159955973048975366),(762,15089733908562725388294),(763,15089887040847405711394),(764,2028404386284037923464322595741730),(765,1139547611231772845),(767,623997044324487282614945054891),(768,1094503917571121322),(769,14499591248083033849922),(770,3187043),(771,102816082608267),(772,824258249557745814),(773,133602945179801),(774,3350827),(776,102816082534539),(777,414381199000559645),(779,1135043461780512798),(780,80273610948638),(781,132506655146185),(782,12027736547206386761800),(784,3318091),(785,1085497266327126161),(786,118761349242903),(787,133605831155925),(788,14942313105852063088706),(790,1035908187906162790),(791,34458075586179676921987090),(792,139104530219221),(794,73145399157525008074858547),(795,1080944184179867760),(799,12953444497),(801,129205166907531),(802,2271899778577775247328590166507564),(803,138555110088899),(804,702641815480746012),(805,4612231016109069262889),(806,819754099772031030),(807,97309933486094),(808,1116972981198831736),(809,1053922586415644778),(810,15705358563),(814,134704335896755),(815,8633918497494803005611),(820,837771247530205330),(827,8929021365024385925136),(833,684627416971264024),(852,1026919683100868776),(853,76473450479740094625972418),(856,481935743771099215),(864,1085489020191482032),(882,20771641885506027784754795814830178338),(883,1121528814205984976),(884,819735405792378934),(886,837749804301860922),(888,864771402066083904),(889,1053945129088696492),(891,80273610948686),(893,80273610948698),(895,106114952462382),(896,626472622171585122908373622984),(898,133605831188693),(900,133605831123122),(902,9298244509318241714380),(904,1135006073687965820),(905,132504104665233),(906,109406776320014),(909,1135039063264878779),(910,37783396497493888617611329),(912,1099011913835569335),(913,9335142504913780211913),(914,1094477526137757831),(915,9298240006267967611082),(916,292764215704690726),(917,8560329705972183711912),(918,8929061901822569136274),(919,8892357580805304238225),(920,1121521666105114818),(923,792729753295634571),(927,106114684625049),(967,136902151110809),(968,9187573055923462799573),(972,4612167953620597465117),(977,1134987379708313724),(1005,1035926881885814886),(1013,1116991675178483832),(1027,508960089509019718),(1028,1026942225639678146),(1029,1117019159009239136),(1030,1117024659184681049),(1031,1094503917638443206),(1032,1026940025743884441),(1033,544999334170386520),(1034,2028448957264014187371642338213922),(1035,824256599686439062),(1036,74962256293719262832951494),(1037,4787213233618450788608549353701516),(1038,133605830647955),(1039,1058448728514674830),(1041,12549709851),(1042,828762948495417479),(1044,481917598943272974),(1045,6862972480582209224718),(1046,8965991420966902775942),(1048,562985691509096496),(1049,9298276039463032791218),(1050,905332938186752167),(1051,8892375605098747134086),(1052,837771247731761298),(1053,139104596893867),(1054,623997044361412295409798979800),(1055,1044962122311065775),(1056,136904768422041),(1057,1139547611231568050),(1058,139103993299117),(1059,132504104665257),(1060,80273610948704),(1061,15052993570294320398402),(1062,139102986444973),(1063,1040432131049119914),(1064,16980418780),(1065,12953444525),(1066,1040432131183337622),(1067,136905573728409),(1068,1116998272918749241),(1069,16174817453),(1070,14315123807345938333762),(1071,9334921798841869369497),(1072,139104932995265),(1073,2072805),(1074,7121285487298574753916),(1075,1139547611231617208),(1076,12550815883),(1077,6899852479376994861102),(1078,1058448728581857446),(1079,1062978718233223343),(1080,132504104665263),(1081,1139547611231699122),(1082,1094504467595583658),(1083,1139547611231748312),(1085,1044962120432017583),(1086,1040432130981970062),(1087,9150666030030670061632),(1088,15503745190),(1089,1040432130579177622),(1090,1089999759597133854),(1091,1053905541636317280),(1092,116560246309013),(1093,16309330130),(1095,74962293209726508034556072),(1096,8633918500243850543278),(1097,16711983288),(1098,842274297670213779),(1099,132505715417264),(1100,1135039063399211180),(1102,1116998273120780461),(1103,1035929631336022183),(1105,9298244509318241452204),(1106,102816753819802),(1108,2028404384168011861222355525255174),(1109,2170465435547780508135207559380998),(1110,128101225758776),(1111,544999333096259609),(1112,1135043453391888414),(1113,481917598876090382),(1114,1116998270905163831),(1115,133605830836371),(1116,463901001343385614),(1117,8892267489015909548092),(1118,544999333096251417),(1119,864759853166862395),(1120,129207784136843),(1121,129207784038539),(1122,1139543212648317098),(1123,1058448728581857422),(1124,837732759052410931),(1125,16980344949),(1126,508963939007463441),(1127,1085495067505336465),(1128,864757652734271518),(1129,1116999922856960055),(1130,1121523865061171353),(1131,8855491064220957352039),(1132,96218677321870),(1133,517946946456313882),(1134,3984978655114472939567),(1135,16980476021),(1137,106115154444457),(1138,16980344941),(1140,463901551636135983),(1141,132506722107501),(1142,1116976276981891161),(1143,1116998273120706712),(1144,563012083009683516),(1145,1085496717980688557),(1146,563012083009585200),(1147,73450729886136376067539078),(1148,8412710712439907877058),(1149,70125667395848190443806784),(1150,4612194984014454849553),(1151,71333707672649395509747776),(1152,1026942225236975816),(1153,83569393803294),(1154,75264635363109006095352008),(1155,1121515066820534441),(1156,8486326530506415587462),(1157,1116998822675251352),(1158,1094477526070509718),(1159,76473487382212898962440360),(1160,132506990485703),(1161,136905573990569),(1162,1094498968359362743),(1163,828762948898046099),(1164,563016481593032760),(1165,563003285842837578),(1166,2028466290842674116885172300431366),(1167,127007620407462),(1168,1099011915513651410),(1169,134698295427160),(1170,1085497268072095913),(1171,508960089509019662),(1172,563012083009732682),(1173,1121528813870252208),(1174,414381198463688735),(1175,3948017612972643049501),(1176,481939042305957930),(1177,76171477315273469722001586),(1178,1067480117562171565),(1179,62871522110316104501043340),(1180,563003285842771994),(1181,1099011914909311159),(1182,563009333223759921),(1183,132506990485680),(1184,508966138500882511),(1185,563013732344275035),(1186,12953510041),(1187,7158178974896976445586),(1188,1085494518957400233),(1189,133604757151925),(1190,544997684231815238),(1191,1089973926376145066),(1192,129207783759947),(1193,73450914385104509913620614),(1194,1139547611231781084),(1195,1121529912375042229),(1196,1121523865061089449),(1197,4169450602749730758703),(1198,71333486329764047770484766),(1199,118760544583763),(1200,8486344547654174097561),(1201,139103993299149),(1202,409860005039521823),(1203,824256049930616982),(1204,1121523315976634537),(1205,1049400842832846927),(1206,1121530463808970968),(1207,1040455771153162409),(1208,9298212923638247186507),(1209,15571148995),(1210,16711688345),(1211,7969817691493336531089),(1212,128106058088617),(1213,7674534665130284777607),(1214,9187577558973266985127),(1215,134698563764284),(1216,96768767647783),(1217,508960090381549647),(1218,73448811145479500027363354),(1219,9298276039463033012434),(1220,139104933011692),(1221,1121530462130938039),(1222,436892599530545169),(1224,4612194984016132972623),(1225,127558852821209),(1226,16980475997),(1227,102816485163155),(1228,1094503914618151085),(1229,41210997066852412905024768521708699798),(1230,508950193568358414),(1231,508950193568473105),(1232,1103483076057931942),(1233,98967590600800),(1234,9187577560622870315190),(1235,1121529911972421813),(1236,76171292834334579537576138),(1237,7158129430352400441490),(1238,2535600817311215543840439949131810),(1239,97314363211856),(1240,563012083009781840),(1241,1085496718383227025),(1242,1121523865061171383),(1243,12550619187),(1244,16980541533),(1245,76473450448210498852290754),(1246,1085497267401105584),(1247,6494033123002691993736),(1248,1139543208486994065),(1249,73450729886136926427553966),(1250,9335115476166841483421),(1251,1139540463869247693),(1253,128104850071694),(1254,8670987639222433071242),(1256,139104597401773),(1257,1139544310682984601),(1259,75264192600716640590872729),(1260,792729753027199111),(1261,563016481593065532),(1262,121509726724252),(1264,136905506963669),(1265,75264524642109967362801817),(1266,74962256293719262833090758),(1267,1121523315305160857),(1268,1053969871388590215),(1269,8965991420965225054342),(1270,972861642084868232),(1271,55617339480852336189235242),(1272,4243215040154167599151),(1273,105563317608478),(1274,252231819058208793),(1275,1121523315305357481),(1276,139104596926637),(1277,12953518129),(1278,9150670557827942441133),(1279,106115221545133),(1280,74960485185552973719994464),(1281,94011465785358),(1282,1116992773347090489),(1283,1094503917571096746),(1284,117269494144196338226946082),(1286,106114214731921),(1287,792729752825897095),(1288,129205167055002),(1289,1085463729074946190),(1290,1044962122311000233),(1291,129207784259722),(1292,12953493657),(1293,12953428113),(1294,133603213394067),(1295,8597119583838369095820),(1296,139102986313901),(1297,1049465169229701254),(1298,1121529913046163637),(1299,37783396461469490047844432),(1300,73753440677124285508771914),(1301,1040428282691272873),(1302,12550750355),(1303,614091105752709613889171071176),(1304,869296444452053046),(1305,96218677100583),(1306,85768416772113),(1307,522480785270726711),(1308,130299711848496),(1309,1080994218401956011),(1310,114912589840528),(1311,873796744135131270),(1312,8966135548799832473746),(1313,1040432681274695830),(1314,7158124910807975280774),(1315,1085495065357689003),(1316,8523413684433464967302),(1317,83569394008129),(1318,8523422699330777702594),(1319,139104597213340),(1320,6862837375892594237487),(1321,129206173646957),(1322,517946396499173414),(1323,132504104665261),(1324,2213875028714240466983),(1325,127008760782983),(1326,1035927976296177703),(1327,562982392705753130),(1328,139102986543277),(1329,842259452384034912),(1330,68915413320611903751454817),(1331,9335174031210079281335),(1332,1139547611231772898),(1333,129207784546474),(1334,1139543208688459806),(1335,463901001410535438),(1336,563003285842837530),(1337,864770299802419231),(1338,1573008),(1339,1026919682631098536),(1340,8486475166888049688710),(1341,7674710322558048206879),(1342,129207784399018),(1343,7084058690442968703023),(1344,562985691509047338),(1345,105557411618831),(1346,1089970077414260850),(1347,8412584591307564245127),(1348,564559297937638673671957897362),(1349,837768498281513018),(1350,8412526042313250930856),(1351,98967590600734),(1352,873801143859667114),(1353,873801143859667117),(1354,972878685924434055),(1355,1139547061408850093),(1356,1139547061408858292),(1357,100617260679321),(1358,864790096045736000),(1359,72844938756707061037490322),(1360,864749957629435968),(1361,1116998273120755879),(1362,1094503917638443174),(1363,101716571013289),(1365,1139539913509134509),(1366,1139539913509036205),(1367,102816082665626),(1368,102816753819818),(1369,1139543212648366256),(1370,481935193277063238),(1371,481935193277063182),(1372,109406709170190),(1373,100617260753031),(1374,9187505475537685807239),(1375,1139544862251368620),(1376,9335133471323024957615),(1377,7195099482442733838508),(1378,1058470169796796554),(1379,136902151110825),(1380,1053911039865626654),(1381,1040455770549117063),(1382,792729753027223687),(1383,56523923687580200839815198),(1384,58639359363916725167972486),(1385,788210208870621214),(1386,96768768532615),(1387,9335043387783591919760),(1388,8523269561548874842287),(1389,7158165463547868733606),(1390,9335115476167445512386),(1392,1085496717980590253),(1393,117112015749264),(1394,138544975421470),(1395,74962256293718159898493070),(1396,130303873360038),(1397,70729023428980979902275750),(1398,1053944579802652841),(1399,544997684567400496),(1401,1085466478122246174),(1402,134705611301043),(1403,7969898747490334834833),(1404,1121528814205984944),(1405,1085473625149415454),(1406,96768768688143),(1408,119309361143974),(1409,481935743771074586),(1410,139104060121269),(1411,486447590205251631),(1412,1094503917571219657),(1414,1121502422503882782),(1415,129200267509790),(1416,9298280541963685331113),(1417,76171477315281164491440278),(1418,7158178969947227742342),(1419,9334561461387146158128),(1420,8892199938323725557814),(1421,7969822201690302128264),(1422,1085496714558021774),(1423,9150454355355390812312),(1424,9298276039463032750258),(1425,106115154485424),(1426,8744810635517526139046),(1427,68613661539609205741576364),(1428,4929100957977402469016370397888576),(1429,129207986045132),(1430,15772459234),(1431,1925349),(1432,16175112368),(1433,101167351849095),(1434,7158129430351393734795),(1435,9150666051479267508390),(1436,7158160953349493571718),(1438,8707921672960638042284),(1439,7158160955549590634634),(1440,79172421288017),(1441,9298240006267967209642),(1442,8412584591307564245134),(1443,481935193411280922),(1444,85772310077578),(1445,102816283811987),(1446,132504104657065),(1447,101167352135833),(1448,76171477315281164759933111),(1449,139104395952301),(1450,9335169527061702672557),(1451,130304678707373),(1452,68915892971991566296105094),(1453,124806650757288),(1454,8412557571359201657000),(1455,564559297457987292910505246854),(1456,106115221545129),(1457,136902151102633),(1458,544999334170386488),(1459,1058452577610760367),(1460,68915893003520062491336849),(1461,133603213631658),(1462,101167352135827),(1463,481935743770673178),(1464,102816686727315),(1465,9335169527057609007277),(1466,9298240006267967250602),(1467,1040432681274720431),(1468,69823878640316744065187990),(1469,127008760971415),(1470,133606165790750),(1471,517946396499173398),(1472,1121521114201645228),(1473,616567892008974100318041473176),(1474,810742502202212376),(1475,1053941280395296874),(1476,824254950418882710),(1477,102816082665619),(1478,1121530462130839705),(1479,76171477315255875388407976),(1480,623995229164649726271867469996),(1481,98967590600782),(1482,1035927975088218151),(1483,106994141370982229757845551),(1484,481918149437308975),(1485,8117486221324723585168),(1486,7181434955),(1487,5050916747323688632475662165540966),(1488,3948017612972643278879),(1489,69518842685763405895426071),(1490,9663930393),(1491,8412526040113757683728),(1492,544988887400448025),(1494,797233352721899662),(1495,1139544311555645621),(1496,94011465785382),(1497,1135039063398908045),(1498,873792346222944394),(1499,10201333825),(1500,9335115457474271305909),(1501,123617129618052973334986786),(1502,52779712503823),(1503,102816284008587),(1504,1058442681200525451),(1505,16443252917),(1506,20106601885204116591857456178595725346),(1507,68916594056362102688456841),(1508,1035927981732978822),(1509,16174817455),(1510,1121529912375124149),(1511,1085495067035623600),(1513,1085473625216540847),(1514,76473450448196202784989341),(1515,1049465169229701263),(1517,139104933011676),(1518,16711688373),(1519,563013731606028348),(1521,1139543212648169648),(1522,1115127104275570415033066199727847730701328394),(1523,73446855664506345412321311),(1524,129206173704365),(1525,76473745663674069454094493),(1527,1085494517279621265),(1528,1121523314298642585),(1529,468430992672677961),(1530,72846377841457033391915177),(1531,995345550394482719),(1532,13691871375),(1533,73146875104243433854066857),(1534,7969817698090674757768),(1535,68915671624575129729958038),(1537,3288653839),(1538,1121528812326486185),(1539,1058458625931436205),(1540,788222853254332551),(1541,1049439880529387670),(1542,1121523314097201318),(1543,842269349196734606),(1544,9187577551825501847724),(1545,626472924476817989062301679784),(1546,8412557569709464420508),(1549,1121528814205477009),(1550,8707921674059747000488),(1552,1085481872895901865),(1553,7158165463545855164550),(1554,564559297605610791693488291986),(1555,16980418716),(1556,1134986277444886544),(1557,864759854442192960),(1558,134702188167317),(1559,8412557569709867106472),(1560,1026923531458674856),(1561,1090001414502400173),(1562,128649035112515),(1563,623996742166823858299408408726),(1564,8965959893568541024270),(1565,71637267369738137735733398),(1566,68915671624570731414888598),(1567,1139547061408899245),(1568,9335173933341664993310),(1569,8929282580404407533741),(1570,5132066194896352061680603759018152),(1572,8966171564952132108460),(1573,102815948292235),(1574,653100020690649169),(1575,10470252679),(1576,1062978719843836077),(1577,842268248611438740),(1578,12483518599),(1580,1121528812863422633),(1582,6789217056979600720008),(1583,139101979648157),(1586,1085494517749383337),(1587,76473450448196202784989329),(1588,20771641885508747572737052347266891810)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1968181,get4 s1968181 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1968181 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x173c07f8c2d169d 0x3b423183010562 0x169c62f8a8e836b 0x40c16c8c2d0382) (w 0x16a42e780ff169e 0x3b436684630602 0x24340e982e2847f 0x25245ff424196d6)) (q (w 0x1b744428b550db2 0x30ec4ad850f051a 0x90425583350a46 0x8fc36d86d70d9a) (w 0x1b1c36d83b70162 0x2c607686cf0da2 0x15d4547849b18a1 0xb6413e828d05fa))) (q (q (w 0x41c240424185b6 0x89c0e9808d065e 0x148c120818b0446 0x1b8438e85d908ae) (w 0x2b9437181b51162 0x3b436786d50d7e 0x1b4436b80e90dbe 0x14dc4ad86dc8483)) (q (w 0x90411f83350a46 0x1b3c02380b101d2 0x1b0c36386cd0dae 0xc3c62c4047810a) (w 0x8fe2cf85ce8163 0x24f2120c5390c45 0x92e11e85650a46 0xa162b28c331145)))) (q (q (q (w 0xac6218843901f9 0x2b72125c47d0495 0x2acc5f18537074e 0xfa4601872885bf) (w 0x144c291856707de 0xcb4197827d03a6 0xedc11e8939020e 0x1b1436886cf0db6)) (q (w 0x162c5c642e38dc6 0x148c29d85d9151e 0x64c263849b0132 0x136c27584f90db2) (w 0x18145cb86d8866b 0x164c36f8a0900aa 0x1b8417385bd1162 0x204412584db066a))) (q (q (w 0x2b9417185090482 0x1afc366823d0dc6 0x91436e86d70daa 0x1b1436882430cb6) (w 0xfb41cb86d885c7 0x87410f81930a2a 0xedc13e82c70316 0xb9c16f86db0de6)) (q (w 0xb8c6208c670dc2 0x1b5c366823d0d8a 0x90c32d82450dba 0x1b7a10ec6d10d9e) (w 0x16f42c588b10e42 0xd3435884db0822 0x87e37086e30496 0x1b6c2de80e90c2d))))) (q (q (q (q (w 0x92c1a6821f09b6 0x1b8c57281b50dc2 0x3b41558c3d14da 0x196c36786d1043a) (w 0x1b1c36686d70dba 0x11c11e82450486 0x1ec2023c0850d86 0x1922074c7af0a4a)) (q (w 0x87600680070022 0x18da10fc1db1261 0xb7e00680070022 0x1eec37c87871029) (w 0x1f843cb881485c7 0x2bd44be43418e0e 0x177c1f8842a8687 0x11f43e0434d8932))) (q (q (w 0x296452a43978ffe 0x32441c442b850e 0x160a24fc5810b06 0x2c3a044c5810112) (w 0x1afc17380190856 0x22c24640198daa 0x17942f4893f086e 0x14dc46e86da8857)) (q (w 0x196c1e4842b0a46 0x8f412282430dba 0xf2636886d70d9a 0x105c37084550b75) (w 0x127426086331312 0x2dc36c85f5110a 0x22c3588473016a 0x17a424d858b08ee)))) (q (q (q (w 0x148c28a818b0bca 0xedc1118087011a 0x1b6c0ed882b11ba 0x1b2c35f86cd063a) (w 0x99c4ae44178dae 0x1b342ae853717aa 0x126c04c442b8dae 0x17a42c584890aea)) (q (w 0x1b744ad85230bca 0xadc36f82870856 0x1b3418e81e50d8a 0x1c8a15bc6cf0dae) (w 0x24fc2038af30b46 0x17942f4895d0116 0x10ae36b86cd0a6e 0xf42d582bb1635))) (q (q (w 0x17a436c808b00aa 0x114c0a984dd0bca 0x256c58b855b0a46 0x1b8421586dd07f2) (w 0x57c3538417056e 0x1b5c366831d0792 0x161a15bc6cf0da2 0x10442b7827d0936)) (q (w 0xedc3588b990a2a 0x1b121e4c58b03b6 0x1b3440881e5066a 0xaac44743358dae) (w 0x6436f86c500aa 0x101419a86e11162 0x1b7432d824b0ace 0x3d411e82450486)))))) (q (q (q (q (q (w 0x148c36b86cd063a 0x2f7c1e486db0bbe 0x1b4457286e3066e 0x7544f740198d9e) (w 0xbb4372834d0d8a 0x1b8421a85b905ce 0x20c416e82af10ae 0x2f7c2c583c90032)) (q (w 0xadc3718ae5066e 0x1b2c36a86cf0da2 0x11c04286c30d7e 0x11e08c85f28033) (w 0x17920eac3a515b9 0x129c195424384fe 0x1e3419982428497 0x21400c86d28487))) (q (q (w 0x11e08b80468033 0x28f2042c9c70131 0x62c4d98be9123e 0xb741878a55173e) (w 0x2be427584bd03aa 0x8a20eac5370dce 0x9fe0c981db1506 0x2ebc3188bf51539)) (q (w 0x1514287849d0efa 0x159c2b485230a86 0xfa411e877b07de 0x1dbc1db8a6f124e) (w 0x1dac3ba876d1506 0x24e2157c27f0e9a 0x1dbc1db82291046 0xabc3c0876d1506)))) (q (q (q (w 0x1c5c0c9827f0e9a 0x9fe3bb86550ef2 0x23141d989270ef5 0x118c43b42af8a42) (w 0xadc559887e856f 0x126c25484c709b6 0xade3b68777055e 0x24b41fa8389021d)) (q (w 0x11f449c83e907da 0x1264513842885cf 0x13242b6839b07c6 0x126c2548523098e) (w 0xecc1da85210a3e 0xadc3c0847d05ce 0x8a411e81d30406 0x1db4541876f14de))) (q (q (w 0x1dc43b486ef0ee6 0x1cd43bb81930d92 0x41c25f42e78a12 0xb9c13f42ed8286) (w 0x6439a87170ee2 0x159c133866484ff 0x2aa173c3ef07f6 0x296c011818b0c9e)) (q (w 0xbb2199ca4909b2 0x6543a686410222 0x76c0eb81dd0a46 0x126c25585150a1e) (w 0xfec1c286650666 0x249c1f483ed07de 0x1cd43b486ef076e 0x4462e987170ef2))))) (q (q (q (q (w 0xfbc1fd83330cc9 0x4443b74195870a 0x1db413f86c90ee2 0x44600c87171506) (w 0x1c5c1f6819507d1 0x9fc3b88aa1032b 0x6438b8a830eda 0xa542778a9c83af)) (q (w 0x74c198856305ce 0xfbc083874d0a46 0x24b428785150ef6 0x11f449383e91272) (w 0x1db43648771076e 0x12ac3b7849b1506 0x9fc088878103ae 0x44600c87170ef2))) (q (q (w 0x1c5c0ca895114fd 0x136c3bd81d78eda 0x1dc423189d713c6 0x1c5c541811104fe) (w 0x7543a642ed8032 0x1cd43b58775188a 0x162c51b874c83ab 0xecc28f883b03de)) (q (w 0x14fc0ea877b124e 0x1db43b885a9153a 0x1d320eac9e70e6a 0xc1c1438a9d1886) (w 0x1df447d88410aea 0x43a19ac4630e6a 0x8a40c88481022a 0x148c297851f03a6)))) (q (q (q (w 0x29fc1f583b30732 0x1dec1fc89271306 0x11f419a84db09d6 0x118c4f381d50f02) (w 0x1b243b886ef0ee6 0x1c5c541876d0a12 0xbb4252877d0936 0x6439a811104fe)) (q (w 0x177a087c0190ede 0xa9c0bb82091856 0x1e0420f8a9d0c52 0xfd429b83d109de) (w 0x75c1f5877b07e2 0x135426c84db070a 0x894114818b031a 0x146c0e985230422))) (q (q (w 0x1dcc0ca83b30a42 0x1dac38b87690dde 0x15d20c8c76d0e6a 0x15d20cac28711be) (w 0x162c08381d3058a 0xa0c2f2832d0656 0x1df436481950e9a 0x163c5f241958a6e)) (q (w 0xba42ba83270286 0x15da0eac287022a 0x50c083846d136e 0x1d3438b8a830d92) (w 0xe6c49189b883af 0x18ac1c58457086a 0x75c06e80df0bea 0x1bbc3b983b903aa))))))) (q (q (q (q (q (q (w 0x1db436487710ed2 0xfac3b787171506 0x6543bd83f9124e 0x2a0c3b684bd0ee2) (w 0x3763be877f0e2e 0x41c0a180df0901 0x1dbc23e8435065a 0x15d413e82870e9a)) (q (w 0x1df406e87810b1a 0x1dcc0c8849b094a 0x1b2439a87710dde 0x1dfc38b8a830eda) (w 0x44413f8019021e 0x37e541871681bb 0x1d3417382ab1879 0x1dec0ed85230cca))) (q (q (w 0x249c28a850f07f6 0x3b43b783b7156e 0x1dac3ba849d1506 0x1d32087c76d0e2e) (w 0x148c10888dd16d6 0x19941558a9d05ce 0xfa449383fb0ef6 0x1dd4305876f076e)) (q (w 0x37c3b687170ed6 0x1de43b8810f0efa 0x37e00c80dd0eee 0x22540e78aab1849) (w 0x21040818961036a 0xc0423180ed03ca 0x37c06e876b0eea 0x250a087c4a90032)))) (q (q (q (w 0x14743c085230b1a 0x25943a64111855e 0xbf417986a903de 0x62c16d82d904fa) (w 0x1dbc08881d30452 0x1dfc07686c91506 0x1dd43be84a9021e 0x37c38b80dd0ee2)) (q (w 0x6d2087c0190eda 0xc0423181e510ce 0x16442ec419181ba 0x2cc28f862f0a46) (w 0x10d423883b3076a 0xadc3c0847d1272 0x45411e81d30286 0x62c3a682270452))) (q (q (w 0x1dcc5a782d90536 0x1dbc36480ed0ada 0x114441a82da832b 0x20442bc83830af6) (w 0x274c62f80850bca 0x16fa0eac0ed0a7e 0x2cc31784210b22 0x24e421a8471076a)) (q (w 0x1abc0ea878108fa 0x1dd408a81430296 0x15b43b6876b0ee6 0x182c54e876f0d92) (w 0x7544cc874c83ab 0x65416e82fd153a 0x2a0c305876d0e2e 0x1dc408781910efe))))) (q (q (q (q (w 0x37c00c80dd0e2e 0x43e0a586ae81bf 0x35a0c8c1db12c9 0x3fc5bc889518be) (w 0x3b40f283830b52 0x2fc4180842f08c6 0x1dac3ba81e5036a 0x65606f80dd0032)) (q (w 0x1d345bc82e51381 0x1dec1138191047a 0xfbc1fd83f90cca 0x1db43b88775156e) (w 0x1dbc38b8a830d92 0x2d3c13e82d90316 0x6406e80ed01be 0x1dec2a282e6836b))) (q (q (w 0x11fc49741d587f2 0x2a740ea8ab683af 0x1dbc0da82fd05e6 0x1de406e87711506) (w 0x6d600c876d0e2e 0x16342ec850b0451 0x1d320eac77f0efa 0x62c0ea829b0322)) (q (w 0x3b45a782d904fa 0x257a0eac76f0d92 0x246448d838508a6 0x7963bf877d07da) (w 0x7944968c390e99 0xedc23e81d505ba 0x3b43648a830ede 0x1c5c0ca80dd0ee2)))) (q (q (q (w 0x1de40da87810eda 0x165428f41b58032 0x2044230853d0bd2 0x10442c684510f02) (w 0x126c26885770aea 0x62c11481d30222 0x1dd45a782d904fa 0x1dbc3bf80ed0ed6)) (q (w 0x154c50141118efa 0xed429186450a3e 0x11542de85d90766 0x24642c681e5086a) (w 0x80454b878108fa 0xb7417e82f3153a 0x3b4541876f0222 0x1dc43b487730efa))) (q (q (w 0x1dfc06f80dd0e2e 0x1db40da8509032a 0x14fc04241118032 0x136252804d153a) (w 0x21650383b31271 0x45404281d3064d 0x30dc589874d04fa 0x1dbc441804d0f02)) (q (w 0x44425280ed0d92 0x65406f80dd0ee2 0x1bc200cc019036a 0x18d40c8404d823e) (w 0x345c38011151e 0x2163268a8b000e 0x72406ec20d14ed 0x446143819081bf)))))) (q (q (q (q (q (w 0x1fec04781931165 0x1b7c3a387f30f66 0xd5400c41958ec6 0x75604784e8836b) (w 0x1d7c3a189f10fdd 0xedc455851483cb 0x1d643b2801d09c6 0xd7414482810ea6)) (q (w 0xb1c52a82cb098e 0x82624e81930742 0x824399821f0e71 0x4443a04209893a) (w 0x794104875d0db2 0x29543aa4111832a 0x6543df873b0326 0x243c54c41118222))) (q (q (w 0xc3418483030222 0x12400c81b505ba 0x7962368576832b 0x76c14383270a2a) (w 0x87e04782288413 0x9fe35d814b0db5 0xa06367814b0d65 0x163442d88d70b79)) (q (w 0x1ff43f787ff170e 0xd5c32f894e8507 0xa260c982c704fa 0xb7418683030222) (w 0xaae00c8049036a 0x136c26e82850e89 0x16344a785bd041a 0xaac3a48a310e96)))) (q (q (q (w 0xc340888303032a 0x12400c81b505ba 0xfbc47587f0850b 0x11f455b89270bb2) (w 0x1b643df808f076e 0x1fdc2c685bd09b6 0xa0c14287f50f5a 0xc341818309032a)) (q (w 0x6402481b505ba 0x1d1c14487f2832b 0xc341818111032a 0x12400c81b505ba) (w 0x74c50c894e8223 0x2e7410485150eae 0x1f543e7849d0f72 0x6408887d10e7a))) (q (q (w 0x98c04241118092 0x19cc1ab8a1904d2 0x1f043ef86db02aa 0x12dc5b98084832b) (w 0xd5c18683090e56 0x2162558a1906aa 0x1a9c363847f0899 0x12404280188413)) (q (w 0x59a141c111010b 0x1d520b3c07f011e 0x8f439581671052 0x28641aa83570612) (w 0x640ca81110956 0xa0c3d280490506 0x9a41318b8682cf 0x1b6c0aa867306ae))))) (q (q (q (q (w 0x22b439541959432 0xc3418486e11162 0xa1c1aa819105ba 0xccc33142838092) (w 0xfa41c283ef07f6 0x1241db808f07da 0x6414186c70ea6 0x11f449686c48507)) (q (w 0x1ccc39c874b076e 0x12ac00c81950506 0x16f20cac1670222 0xd5a141c6e11162) (w 0x23c4148285847a 0xc2439584db0506 0x1241aa82dd061a 0x432141c0190eaa))) (q (q (w 0x1b3c3db81db050e 0x1d4c3c186f50f52 0x59c0ca87c10506 0x1cec02484ab0222) (w 0x12dc06e410d832a 0xc24181872b129e 0x640b3c35706aa 0x4362558111021a)) (q (w 0x11c0c6808d0451 0x297c49c852b0bee 0x18e431d8085100a 0xedc46e85150942) (w 0x1e6c3f28747097a 0x1fec3b181db0e16 0x1ecc08887c50092 0x12ac00c8167021a)))) (q (q (q (w 0x64436940478222 0x1d5c3dc87d5050e 0x11c39e80490fa2 0x444255801902ce) (w 0x2161db899e808f 0x119c044817f0a05 0x2184433859b0b9a 0x1fc274410d861a)) (q (w 0x8f4132826f1516 0x28641aa83570612 0x9941378a648223 0xd54184830306ae) (w 0x52c35a4167984e 0x2d943fe41958da2 0x105a141c7ef0ff2 0x1d920eac04903aa))) (q (q (w 0xa263ae876116ca 0x2e5404781d50da1 0xa240ed84e90446 0xb742c5823d0506) (w 0x28641aa808906ae 0x43632a810d0092 0x23c0eb89270d79 0x65414083b70412)) (q (w 0x11c088810d04fe 0x2712086c0190092 0x1cac0c484ed0abe 0xd5c18484bb04ca) (w 0x59c50c83550112 0x44600c8047021a 0xc24181885b16b5 0x44600c811106aa)))))))) (q (q (q (q (q (q (q (w 0x1c131807f044d 0x2cdc25d818b0356 0xc24181849f047a 0x641aa8357061a) (w 0x44408680470092 0x198c0ed8672821b 0x1fc4ae822502aa 0x8f45ad8263042a)) (q (w 0xd541ab83090606 0x43600c8049021a 0x4460a581550cb1 0x1efa0b3c183157d) (w 0xb1c5ca81931606 0x1ce4581873a83ab 0x3f20eac28303aa 0x141c0d583af005a))) (q (q (w 0x7543958b370b92 0x4ac13e858b0af6 0x11dc19585e5020e 0x21341068215065e) (w 0xc24181886510b6 0xd541ab82dd061a 0x1bca095c5d30092 0x75613582650d52)) (q (w 0x64086812b008d 0x112c21f80fe821b 0x127c25d86a88257 0x216c0ebcb5b1066) (w 0x25d40da83090606 0x82608680470032 0x1eba111c9750031 0x1fe213fc7531052)))) (q (q (q (w 0x1fba140c76103b6 0x143426d84c309ae 0xe1414085590ab6 0x8940c583e907d6) (w 0x1fc13fc22704fe 0xc240eb82630806 0x28641ab823d06aa 0x11c02480190446)) (q (w 0x1c320ebc10d0412 0xdec1bf84b70816 0xd5c0ea826f0413 0x2e3a111c0191432) (w 0xd6418482ab8d52 0x82435442af9662 0x9ac1378b5b1642 0x4341114209855e))) (q (q (w 0x7643f141d783ae 0x2e4c5c387110556 0x8f450c83550612 0x4340eb897506ae) (w 0x1b72111c019008e 0x1b3c36d86e303b2 0x19ec0ec8674855f 0xabc0aa866b0ce6)) (q (w 0xabe229845083b3 0x8f4111826303b1 0x4340eb801906ae 0x99450c89a2821b) (w 0x20a20ebc35704d6 0x8f4137866f0106 0x9fa0ecc75706ae 0x88e3378b410106))))) (q (q (q (q (w 0x8f43e987a704d2 0x98c111427f86ae 0x8f450c827f1346 0x7643e987a706ae) (w 0x1f443d380490032 0x2e741f441d9821a 0x98c3378b410106 0x75c3e9835510ca)) (q (w 0x75e3d385d306ae 0x8244d1826b0f1d 0xd52104ca1910b6 0x9fe00c82238612) (w 0x8f413188fd0cdd 0x1f4c13f89a306ae 0x28640eb87d90412 0x1e9c02380490032))) (q (q (w 0x11e0ec810d0fa2 0x4360c480111849 0x11e00c8945008d 0x4460888a350cb5) (w 0x75e3a9808f0d8d 0x18b20ecca510ec1 0x1c008800d0e56 0x82625c855f14de)) (q (w 0x15643a28a6f0fe1 0x74c26b851f0a46 0xfac11283b3070a 0xd5c00c427f87d2) (w 0x2d6c1048b3c856f 0xadc11e82651632 0xc24024846b00fe 0x6402381b50606)))) (q (q (q (w 0x29dc0068a168413 0x98c5ad8b3d0972 0x1b3c0aa866a858b 0x100c03f827f05cb) (w 0x129444f850105cf 0x147411e85e50b56 0xb1413a8215041a 0xc341848303056e)) (q (w 0x640238049036a 0x26b42ba42e98412 0x156c03084e50f66 0x2e540c685f90ab2) (w 0x1ce43d887b50f6e 0x5a43a987830f52 0x124112822707d2 0x140413f4061847a))) (q (q (w 0x1f4c1218b41113e 0x1fc11e82e90f4e 0xc0c1628275042a 0x8240238049061a) (w 0x6d400c82b70612 0x1fc2018060831b 0x2d0403042438092 0x1fc0c682430fa6)) (q (w 0x147424d8be90766 0xb1413a8215041a 0x824024830d0606 0xadc00c81b50612) (w 0x2cb460a4061808e 0x2cb453b418d96b6 0x190c104cb5b142e 0x9940da8303031a)))))) (q (q (q (q (q (w 0x64023835704d6 0xc0c104424380c2 0x1f4c5a0827e84eb 0x227c28082e70f4e) (w 0x98c4a7887500fe 0x8f413a81ef042a 0xc34181864306ae 0x1240308243036a)) (q (w 0x632121c019008e 0x2fa41ab418d8606 0x6340f7805f04eb 0x6402381b50486) (w 0x11e00c822300c2 0x11a02fc1470d6d 0x2afa00cc019128a 0x482023c1830b46))) (q (q (w 0x1a2a030c32d10d2 0x240a0a3c15702a2 0x264c4b4418d82ae 0x3400386fa836b) (w 0x98c5c242438022 0x9fe0aa81510cae 0xade0a8814b0cf9 0xadc33f815b0d4d)) (q (w 0xb163f182de82b7 0x1d92121c7bd0485 0xbdc13f42df88b2 0x641aa835705e2) (w 0x98c54742e78436 0xd5c32d82f105ee 0xb9c33f816106aa 0x1b22173c21b0032)))) (q (q (q (w 0x6417382e9828e 0x2d7461742ed8436 0x19c45d3433390c6 0x281c10881ba866b) (w 0xb7e16f86888377 0xd621a6c269158d 0x58433f437b84d2 0x54432b416182aa)) (q (w 0xdec0b0c1610cb6 0x1e94041866c8717 0x1edc07485de8733 0x4dc21c80d48737) (w 0x98c1a843a18262 0x1d9c08a87c884c7 0xf261ea848a874b 0x5d21e8c2f11721))) (q (q (w 0xa921f8c0ef01e2 0xa3444842a582fe 0x101625b84d287eb 0x105e35480071211) (w 0x340c4800716bd 0x10ae4fc8abe8313 0x2d72217c4dd0b81 0xd4c16b82d9037a)) (q (w 0xbdc20b445790c6 0x260c2ea8554882f 0x119e1fc84dd1026 0x5f413584ef1145) (w 0x19c450c8ba688db 0x39448b447f82aa 0x129e63485588903 0x19cc33a852515dd))))) (q (q (q (q (w 0x72426a44ad8cf6 0x1ae410e44bf833e 0x13060fc8c22843b 0x10a261c8f10f85) (w 0xea605180a90752 0x932271c2171765 0x47c625424d8436 0x6d627981b489cb)) (q (w 0xa8a285c0c11695 0x9fc0a342a389ca 0x1436598888e84ff 0xf2a295c4b10c89) (w 0x6142a343cb8962 0x151e0c28bd48a7b 0x165a219c8610865 0x2cc407044af895e))) (q (q (w 0x14f6133853c81c3 0xfa2219c1810865 0xde4571455387f6 0x130638d84c08adf) (w 0x154a2b9c21114ed 0x15d633187530106 0x238a2bbc20d03f9 0xbc41aa457984d2)) (q (w 0x218c20b845685e3 0x115e29287d0882f 0x19ca2c3c3690b01 0x91e0ed8281048e) (w 0x2dac1ab820d0665 0x69459b428185e2 0x7d438d8a908667 0x6944408ad88b1f)))) (q (q (q (w 0x19bc02f86d28b2f 0x51435b405f8222 0x19541fa8b208223 0x5fc5fd43f58536) (w 0x169e42987da8b33 0x160a2d5c705130d 0x17945ad84b90d52 0x2bac11945af93a2)) (q (w 0x17364ff86a88b93 0xd542d682f70501 0x29da17bc2f106ae 0x233425645ad83ce) (w 0x65c02c44ad89ba 0x17ce14e8b6c8be3 0x1a0a2fbc0911781 0x27ca2fcc6f105de))) (q (q (w 0x47402645fd828e 0x136364814b0d5e 0x1b2230ac0cd01f5 0x10642c2410f821e) (w 0x57c0ab86a68c2f 0x55c367410f821e 0x55c36c461f8eda 0x2d1c3b646238eee)) (q (w 0x1862314c7790ede 0x13408e862d82ae 0x18b4378404d821e 0x29601e80a48c5b) (w 0x17c2319c7010705 0x65c11945f184b6 0x14ec4fe463584b6 0x13ec01f83b08c73))))))) (q (q (q (q (q (q (w 0x18f65b786da807f 0x132320c1571539 0x24c2026c10f023e 0x1c14245449d893a) (w 0x24e41e384e08c8b 0x17042c985910932 0x1dd21e3c47d0b7e 0x2f9a2e0c6d702ae)) (q (w 0x71413d464f866e 0x8ec0e285ac8caf 0x168430b45ad8472 0x2d1439b800c8b43) (w 0x196614e88b68c2f 0xe4a32fc8ef05b1 0x10144f246b38746 0xdc41b28818880b))) (q (q (w 0xa964b782a48d6b 0x1c9a2abc9fb0aad 0x1aee38289871202 0x173c48982790b05) (w 0xda40098a4084f3 0x2af41aa46bd86d6 0x1bee29b80988dcf 0x1f22380c8b50e69)) (q (w 0x1c1e3ff87b71606 0x1b6a261c4c30f81 0x1c2e36886cf0d62 0x1ac2386c11508e1) (w 0x15bc1e4470f8822 0x2e7449686d28adf 0x2e94369471d8fa2 0x29ba0b0c1610d2a)))) (q (q (q (w 0x1d0c3f78723811e 0x187c3d347298db6 0x1f440ab87788c3f 0x1cde0ab876e8e57) (w 0x1d063b8814f0d29 0x1b423a2c71d0f71 0x1cac36d47378e6e 0x1a2c0a286c88e8f)) (q (w 0x53c33e46af8d5e 0x2c0c18f88f08cfb 0xc7e1db85250a26 0x130e3b783370985) (w 0xcdc0ab88f10db9 0x1d2c4c1877a8e97 0x2e8436e474b8e8e 0x1ec00047638f86))) (q (q (w 0x1ee1fd855300fa 0x2caa03ec1251309 0xde42454125896a 0x104448d455386ee) (w 0x45419b807c8f37 0x1ece08a807c8f3b 0x1f163648ba10ef1 0x18ba3e5c4771175)) (q (w 0x45c28784350a52 0x126c370807d0e16 0x122c20f87050f22 0x15b423b87cb07aa) (w 0x1b6c1db86d50da6 0x1b4c2fe801904c2 0x1f2e19b861f14ea 0x1f8623b8ba10e55))))) (q (q (q (q (w 0x159c3f1c2610031 0x1c1424583d507b6 0x1b4c3e585fd0caa 0x1f1430f8a750fc2) (w 0x1ee23e2c61f08ee 0x1f163e287cb8e6e 0xef425283db0c89 0x1aa40498b1c8c8b)) (q (w 0x1614489829d02e6 0x17dc245842d086e 0x1f864ab82610482 0xe2410581b31151) (w 0x126c262834f098e 0x126404c85b50b72 0x148c28283ef07aa 0x46408b85930bbe))) (q (q (w 0x11dc370807d17be 0x1afc36586d5066e 0x8d22dcc6d90dae 0x7ac0c5851f17f2) (w 0x159c54784c707aa 0x148c18384db0936 0x173c2e58913134a 0x1f845ef858b0bbe)) (q (w 0x1b6436b86d308ee 0x16e43f180190c8a 0x19142a986d30bfa 0x187c53a83370f8a) (w 0x8d623b83370f66 0x2e430681e3064d 0x122c20f862f1096 0x6410d82610482)))) (q (q (q (w 0x1c3421a83b9076a 0x11dc03e833b125a 0x16e608a85090ada 0x131405783870c5d) (w 0x161424d84db1072 0x10dc38285cf0b96 0x1f84120848b083e 0xed4208801904c2)) (q (w 0x15b423b892d0e1a 0x17f42dc877f063a 0x1dc4364877714ea 0x1dd43b9876d0ed2) (w 0x8d63e28645046a 0x1f2a120c3d50d81 0x16dc4184235846a 0x14ac1c4820b098a))) (q (q (w 0x16442ef8435123a 0x1f45ef891b022e 0x1afc36786e10db2 0x1c3436986d50d96) (w 0x126c2d5452b866e 0x16de50c81608b57 0x11b442d846b0556 0x10444c345b98dae)) (q (w 0x16e432a870b0e0a 0x1e441e445b988ee 0x2c3411f43c98a9a 0x122c120826515f6) (w 0x16e41e486550e0a 0x1f4211fc2350dae 0x19aa2dcc7a71606 0x11ac33946c188d6)))))) (q (q (q (q (q (w 0x1b0408a84771606 0x45423b85b902aa 0x1f16208870c8d83 0x8fe11a86c1047d) (w 0x2bea360c3d5145d 0xd5c1aa81610606 0x50a3f0c23508d6 0xe141f2845101b2)) (q (w 0x24b41da84e1098a 0x1c1419c833b0936 0x122c03e841f085a 0x1e9c3eb87cf0d82) (w 0x11dc3e6878b0dfa 0x21c21f2c1150aa6 0x9042458705164e 0xb9c024825f0c72))) (q (q (w 0x584184847e898b 0xf9442d846b06aa 0x1f8411f8645046a 0xf3c5f48240847f) (w 0xd54186816087cb 0x8fe11f823508d6 0x138600280c114f1 0x1ee40aa846b0cd9)) (q (w 0x1e3c50f47e18da2 0xf6c1ea826f0ad6 0x8fc3f0456b87ba 0x13e44ac4235846a) (w 0x13e60ab8780847f 0x8d43c7c6e30fb2 0x1c1e23b87068fc7 0x1c4c3f2c4e11071)))) (q (q (q (w 0x10dc0aa85850cf6 0x1314360848b085a 0x1f642a987070c8a 0x1f2437181150fda) (w 0x1c4e18e87e3046a 0x16144c587e50b9d 0x19ea3f2c42d086e 0x1f94245856b02aa)) (q (w 0x1f8c38987070c8a 0x1f643e486e3022a 0x8d618e8553046a 0xe6e3b683370735) (w 0x1f458183370ef1 0x1dec18f87788e0f 0x1b7418f86da8e27 0x1f438388be8fc7))) (q (q (w 0x1ff421a86e48e0f 0x12c43e887030ff2 0x149436e47038bbe 0x1c4c19b85df0e06) (w 0x1c1c08a839b186a 0x8d423b84c308ee 0xcf4085807c8e07 0xcf6386870a8217)) (q (w 0x1240aa863f0cd5 0x10442c0849b160e 0x17642c586cf0e1a 0x19ae3d380e90f5e) (w 0x78a18fc31f0ec5 0x18341938143011e 0x18bc42580b90166 0x11541dc83b50676))))) (q (q (q (q (w 0x454496870d17ce 0x1ff436d8983086a 0xc7c3e887dd0ff2 0x11dc2b6866b186a) (w 0x26c2059c703046a 0xfe44c184010b6a 0x1f1c3e087b903c7 0x2cc3d2831f8f86)) (q (w 0x2532059c23508ee 0x10d44d645b58936 0x1b3c36986cb0d7e 0x192c364466b822a) (w 0x177408a86dd0cd6 0x6da335c07d0bbe 0x250422a845b0bae 0x13741fc8983086a))) (q (q (w 0x1da43bd87770ee2 0xcdc19c86ef0eda 0x193c37043398cd6 0xce42ebc7d70efe) (w 0x2cc11a84770c8a 0x19ae20e82a08673 0x1c0e1ab825d0031 0x5540a886750d3e)) (q (w 0x2d6a389c7d30dba 0xd545f481c51296 0x10441d9872706ae 0x1c9e23b847108e6) (w 0x212c4a683890be9 0x1aec22a83ff0936 0x1b5c233843509ba 0x1b6436786cb0d7e)))) (q (q (q (w 0x45408b86d30daa 0x1a421ffc4770232 0x1ebe36785f582a2 0xffc39347dd8f4e) (w 0x19142a983390e26 0x1a8a1ffc2350166 0x5540a886790e06 0xce41ff87d70dc2)) (q (w 0xbc42ce85a68673 0xffe3e782e70092 0x1efc31083870095 0x14bc2c983bd02ee) (w 0x17741b683f70a46 0x11dc32586e50bbe 0x1be43dd87870a12 0x1f1c3e183370f4a))) (q (q (w 0x177415685bc8097 0x131c0d989ad08b6 0x115442e86050946 0x119c4a084350ab6) (w 0x11dc1f987b907f2 0x1eec3c385090ada 0x1efc26e87a50df2 0x8d43e180b30c8a)) (q (w 0xe6a059c3390f8e 0x11dc38381150fc6 0x6ce3228177846a 0xab63b6879d0d9d) (w 0x2fca19cc58b1209 0xce45ef436d873a 0x1b2436986d7066e 0x154c23b84110e1a))))))))) (q (q (q (q (q (q (q (q (w 0x2e41b6862e8673 0x1c344c183270842 0x1dc424d81d3022a 0x147c3bd86c90eee) (w 0xcdc1e283cf0a36 0x177424585230962 0x24142c584370bb2 0x154c15683391116)) (q (w 0x15b423b81b302ee 0x19a20bbc0b3046a 0xc045a741b38182 0xce61a38904855b) (w 0xdb62e584cb0b01 0x2d6c1cdca1b02c1 0x173c182830d093e 0xfde4fb831d1316))) (q (q (w 0x1b72074c0e90bb1 0x2c0c5c344219592 0x128e00c816088b7 0x116c258ca1b10a6) (w 0x167c07487e3022a 0x27dc32283f70b16 0x2cc0bb823508ee 0x160c182866a87ef)) (q (w 0x164e4c585cf0b02 0x16761858907158d 0x12411e8ba10e51 0x45422d885306ae) (w 0x167428187e3136a 0x3a619c858b01d2 0xd1c2ce82751839 0x167c1ed83cf01d2)))) (q (q (q (w 0x154c19c87e50706 0x8d418e847707ee 0x3a60598177068e 0x8d423b86450985) (w 0x25fc19c417781d2 0x1dbc19b81770aa6 0x8d407480b308ee 0xc14186827e82ef)) (q (w 0x27dc1ab83550da2 0x3a43dc80b302ee 0xfde0a8869284eb 0x1b442ce850311aa) (w 0x5dc2a987b904ea 0x2ce11a80b301d2 0x3a63ec81570dc5 0x1c420bbc0b30f1d))) (q (q (w 0x8d650d8a0d1432 0x5540a8867b0d4a 0x5dc3ec82758dc6 0x52433e40b38166) (w 0x116e3a5874482ef 0x1b3a22bc4570fa5 0x1ecc36944c38c9e 0x1b24317852a8b4f)) (q (w 0x45c2598591086a 0x169c03e8bdf022a 0xb04264407d8ada 0x12645a783e30e6a) (w 0xc9c16e827d125a 0x1b243bb8115078e 0xcec37787690ee2 0x126c0e9807d066e))))) (q (q (q (q (w 0x14242a8851b0a3e 0xcdc2d3407d8bae 0x193c36e42c18ee2 0xb0431184670ef6) (w 0x1db203ec5d700fa 0xb063d387a50986 0x23c054825d0091 0x36c5d2814300f2)) (q (w 0x1b7219dc1150e7a 0xf1e4c1869f02a2 0x116c070826114e9 0x202422984770582) (w 0x154c23480191116 0x116e0598431087e 0x2d6c24cc30916c1 0x1dba259ca1910a6))) (q (q (w 0x1914360807d0096 0x6425982c108b6 0x114c23b8469130e 0x154c21f888b0b2a) (w 0x10c424583db078a 0x170c2c0404b8166 0x15342b1865500fb 0x1d8c3fc445b9116)) (q (w 0x13261db89288987 0x116c3ee83c70e89 0x2024218848b07b6 0x11dc229843f1116) (w 0x116e059804b08c6 0x1b22295ca810ee1 0x17f42954551822a 0x158c2e1858504fa)))) (q (q (q (w 0x147c0e9888b1012 0x16465db87708a57 0x11dc160852b078e 0x116c025846308a6) (w 0x154c21f888b0b2a 0x2cc218848b07b6 0x14ae03f82248583 0x38411e825f0092)) (q (w 0xd0c16b45a78ad6 0x1b4a1a1c2fb05b2 0x1ee43d386950676 0x175e1e387ae8677) (w 0xb042d383430676 0x191428d851f03a6 0xf74025846308b6 0x122c404859507b6))) (q (q (w 0x10fc222888b0aa6 0x2cc218845308ee 0xb0638789868097 0x1ffc1db892d0dc5) (w 0x200a19dc7c90f6e 0xcec32289830a0a 0x20243db845308ee 0xf6c3f685530fb2)) (q (w 0x12c05984310916 0x1a940a886e28677 0x1f6419d846308b7 0x1a42025c0b30096) (w 0x292c3dc40b382c6 0x524369433b8ede 0x52608787710d6e 0x169e52080c10b11)))))) (q (q (q (q (q (w 0xb6c2bd89350bc9 0x2e240d2833316b6 0x15ee00c860b01da 0x134a2ecc26117dd) (w 0x12d425b888b0892 0x9640238b5a8bbb 0x19404880a304a6 0x39c0758a410c5a)) (q (w 0x15ec19e841108a2 0x52418e838d0bb2 0x1c742fe803d0032 0x3344f645d994ea) (w 0x94c02c817a8bbf 0x11443548aa3071e 0x290407689770206 0x16042c485a30bbe))) (q (q (w 0x176432a833d0822 0x17f40458019007a 0x12c23b871d0b82 0x1f2c0a48a75063a) (w 0x181629b893e8bb3 0x12941ed86310919 0x1f144904621877a 0x12c23b83bd0bc2)) (q (w 0x193e1bb89dc8c97 0x19a636783f90db9 0x141629b8add0a09 0x1812335c5a316b5) (w 0x184c35b467984c2 0x19f6048862c8c27 0x24b410583b50a65 0x137422a89410ab6)))) (q (q (q (w 0x1dfc3bd83f91306 0x82e3b987690d92 0xe3c049818b0065 0x7dc0b884c7176a) (w 0xf404c851f0936 0x16041f185b4876b 0xed429185e10aaa 0xecc33c87d31016)) (q (w 0x177c386892d0822 0x1f3c34a8019007a 0x1dc4369864b029e 0x187c23b87b90fae) (w 0x1764092838314ea 0x12c0a48489090e 0x127c58d808887c7 0xef4252857b0bc2))) (q (q (w 0xed42fb83c0877b 0x25042ad8523047a 0x1b8436e866909ba 0xef4311820b02ae) (w 0x6401e85df0cf2 0xe541f187370bfa 0x122424381250706 0x142430f8a750292)) (q (w 0x174c18e84770bb2 0x1c34369420b8096 0x6cc42143b58f72 0x10b452741b38896) (w 0xdb61b68450877b 0x219c0d9859b077a 0x18c452743bd863a 0xef62cd83bd0caa))))) (q (q (q (q (w 0x127c18085fd0e89 0xef404584f10caa 0x219c1a3831d08ee 0x12c105859b0b96) (w 0xce429b8988877b 0xf8e2cd864f0c42 0x304c2d485fd0769 0xe8c22884110bf6)) (q (w 0x6cc1de83e30116 0x219c1a385cb1226 0xc7423b820b0b36 0x2c942b2420b8096) (w 0x30422884cb09a2 0x1c142d08bd30542 0xed612f8241091a 0x6541dec15b0e39))) (q (q (w 0x11dc1da80190e8a 0x13842c443b5863a 0xc741da86551482 0x9bc02f43b58c9e) (w 0xed4216848d0482 0xa821dac04b0416 0x188428243e389c2 0x193c0258c27076a)) (q (w 0x131e5068a8c876b 0x17c50c885304ba 0x1ee2268cc27077a 0x641de4195832a) (w 0x1a521dec19509a2 0x134635b86d3028a 0x214c263450582b6 0x156c02f823d1432)))) (q (q (q (w 0x1b64369866909ba 0x188461386e10dba 0x286437f44c78096 0x214c506821c8a13) (w 0x142402f814b1432 0x11dc1de8505098e 0x1b4210ec21b0096 0x6428244c787ee)) (q (w 0xed610583b5043a 0x1612284cbcb0415 0x6ac06089250bc2 0x114426b802d01e6) (w 0x14ce00c84ed071a 0x1784060891108a1 0x19542c08a410b12 0x14ce445808b0a66))) (q (q (w 0x142429984110679 0xed4105804b08ee 0x142610587e1063a 0x1aa2299c63f02c1) (w 0xd5442985890612 0x104444585330966 0x64485433d867a 0x19b22aac047067a)) (q (w 0x23b40aa80190c7e 0x1ee43e186d11306 0x11dc28485550f4a 0x19aa284c04b0416) (w 0x2642f2826b04ca 0x127a132c5370c0a 0x12cc1aa80990bc2 0x12c244831d0a66))))))) (q (q (q (q (q (q (w 0x23c06d8142893f 0x1cf43698695022a 0x8f451c8b048aab 0x20341ab83551216) (w 0x1f742aa83c7092e 0x11dc24f80490032 0x1224092808b04ca 0xc24121449f8096)) (q (w 0x14cc1aa8a1910a6 0x16d600c83f68aab 0x127c3dc86d10aaa 0xed610583b50a12) (w 0xb5a284c2e70f71 0xbe43058b890b9a 0x309c28282f981da 0x1556025820b076a))) (q (q (w 0x12400c82ed09a1 0x82c1da83450aaa 0x2cc42a38a8c89a3 0x151e5a6825f1646) (w 0x11dc2aac2ed0e39 0xed42a38049068a 0x1736025820b09a2 0x122409282650115)) (q (w 0x9942e6850884cb 0x82c02585470092 0xcf2132c4d1076a 0x994105804708ee) (w 0x1554024433d8096 0x82c1a28477067a 0x2514299433d876a 0x50c07c842e89a3)))) (q (q (q (w 0x192c1ff835505ba 0x1b4c34a8115011e 0xbb43eb87a70fa6 0xd1419e84d10092) (w 0x99410583b5128a 0x1f0c476898281f3 0x99407c87a50f72 0x82c23b83b5128a)) (q (w 0x10b40d9845081f3 0xf6c27884cb0706 0x2d6c4e889890caa 0x172c4898593060a) (w 0x3e42cd8867068e 0x3e6025831d0416 0x82e32786210d81 0x1f7a059c0b30ed9))) (q (q (w 0x9963d5888b0e1e 0x2c243e9842f0f9d 0x1a54177871d0a5a 0x17f422987d70ee2) (w 0x52404584891022 0x12c07c843f1116 0x1224408833b08ee 0x12c21f888b0292)) (q (w 0x11dc38e42ef81f2 0x1aac244820a8677 0x12bc24d8bf2867b 0x204c2c584250b02) (w 0x1f3c40583c50822 0x11dc310848d0c26 0x10c422985d30ada 0xcf43e9878b0fae))))) (q (q (q (q (w 0x3e419d87a70f9a 0x148c2ab43b58096 0x10bc2c582dd0bca 0x2c243e7880b1026) (w 0xcf43e983b50116 0x114c19d87cd0fae 0xcee02582ef01f2 0xbbc02584770779)) (q (w 0xed62358160867b 0x204440488cf02c1 0x218c04583ab0912 0x3e419e804b05de) (w 0x122443188110bae 0x3e42298477067a 0x6219ec33b0096 0x11a41bf820b043a))) (q (q (w 0x10c4025864f091a 0x82e19e82ef01f2 0x127c17684d10091 0xd1419d833d0416) (w 0x6560ca820b85de 0x6542448811098d 0x12c07c87bd0f72 0x10c452741958416)) (q (w 0x3e40ca804b0b36 0x22c13287bc8417 0x117c02584770416 0x22a10ec0f9032a) (w 0x8741058489024a 0x12c07c819508be 0xdcc1ba848a8097 0x146c581879481f3)))) (q (q (q (w 0x1b3408a80f90bc2 0xd9c3c487850b02 0x11dc025836b06d2 0x24ec14d836e8097) (w 0x19fc0ac86a6832b 0x28a20acc6af02ee 0xedc20086b10b16 0x1b6c36e86cf02ef)) (q (w 0x87604788b88417 0x1cd2041c0831171 0xbbe54187771172 0x11a4245837f0a99) (w 0x1aa219dc5530862 0x27aa19ec29503ce 0xd1c1e443738c22 0x2ce05987a68757))) (q (q (w 0x1d5c1dec1570d8d 0xffe02583c98e9a 0xcf6197833d0659 0x283a212c373159a) (w 0x5c44d5442f834e 0xdcc22fc11f023a 0xffc53a8261085e 0x64059449f891e)) (q (w 0x6a4078890c895f 0x17408e81708997 0x132c284cb6b0922 0x122c1ea833a8a5b) (w 0xcee1d5843108c6 0x1b4c0a780190d29 0x642fe43ab8ee2 0x127c1d5c3ab0a8f)))))) (q (q (q (q (q (w 0x153635887d0893f 0x154c245837f0d81 0x127c2aac6550e0a 0x9840b286628aaf) (w 0x1d3424587570482 0x127c32a87050096 0x3404a8a4482cb 0x95413080070022)) (q (w 0x122c1bf824104b6 0x19543828165144a 0x1b4a0b2c557093e 0x164e3e7873d0e46) (w 0x306c29e85fd1345 0x28940b28a750032 0x155c1ff848b07b6 0x59624f86550e0a))) (q (q (w 0x2f4c23688530555 0x10c42c286550f22 0x122c21684370e0a 0x127e12f8b310482) (w 0x18bc24d85290a1d 0x904245841f0e0a 0x10d42ba80b704de 0x11dc3ab891b1606)) (q (w 0x127c02487590ada 0x1d4c3af83b702ca 0x12c3b2804b0ece 0x1bcc14a82aa8a1f) (w 0x11b42ee885b0a53 0x127c287855508db 0x15ac2ba450f82ca 0x1241db87570916)))) (q (q (q (w 0x90229ec7530ebe 0x756245837f03aa 0x1954382853d144a 0x12c24f850f0676) (w 0x2f2c236449f82ca 0x97c120848a88db 0x9bc1cc8a6e8a1f 0xf541ed8567047a)) (q (w 0x1c7c1fa873b0916 0x19543df87050a1e 0x12c24f875508da 0x143c0ea439982ca) (w 0xcec32a8705144a 0x59424f87550732 0x16ac26441658096 0x1d9c3b086b10822))) (q (q (w 0x75623b87530ebe 0x18441b9811d02e9 0xe660498a748677 0x69c4f485071396) (w 0x261a0eac1d50676 0x17740ea8705040e 0x1f440bb87d283ab 0x6425785fd0fb2)) (q (w 0xfd6225890c840f 0x154c0ea8477040d 0x756025848f02ca 0x128431d824911e9) (w 0x23c41fc833f1252 0x1d343b08757076e 0x1d4c3af87590ece 0x1f4a124c4bd0dd6))))) (q (q (q (q (w 0x11b63ec87d10992 0x13cc11d81e716b5 0x69c22884d7004e 0x127e4d3833b0722) (w 0xcb4257c10708e1 0x11dc24f84110afe 0x13261298a74893f 0x13cc5ad81e70432)) (q (w 0xcee19d81a713d2 0xcea287c19b1819 0x10fc1ed83dd134e 0x92425a849f0e62) (w 0x136219dc4770ada 0xcaa24fc391034e 0x14f6416811d02e2 0x127c1b9c61106e6))) (q (q (w 0x15b423b82490676 0x123c0ea81650096 0xcee210895a8493 0x12ba210c1510d39) (w 0x115c3ec44af88ee 0x936126852a88af 0x108658184210c79 0x6405985fd08d9)) (q (w 0x11b60b282490936 0x1d5c024852512b5 0x1d7c3b3874d0ec2 0x47c29e452b8ea6) (w 0x1396272800c823f 0xcb229ec11f13d5 0x10442be84af895e 0x136413c802d08a2)))) (q (q (q (w 0x14f429583910996 0xdfc00c81b509ca 0x134a295c52b144a 0x14ac21f844300fa) (w 0x92423687050916 0x594247804b03aa 0x69c4b584d680fb 0x1f0429283730722)) (q (w 0x256c38f41d58f86 0x1f0c29287b903aa 0x1f243aa876f0f82 0x123c025807d0f4a) (w 0x5dc3b0407d82ca 0x7563a9875f0ece 0x22940f682650019 0x71408f89eb065e))) (q (q (w 0x7820f6c35706aa 0x107430686ed008a 0x1c144c3849f0c76 0x144c24d84a1040a) (w 0xedc29288f11252 0x1d4c3af87670ec2 0x86c25e856d08ee 0x141c12b8978808b)) (q (w 0xdcc1c881a709ae 0x7b40ea4045808a 0x1f423b804b02ca 0xc6429441e1891e) (w 0x17741ab8355038a 0x7540f084cb0032 0x12c23b8553008a 0x11603e8165091e)))))))) (q (q (q (q (q (w 0x7563d2831f0f91 0x1160b28477008a 0x1b1c31f898d0cc5 0x75c49341e1876e) (w 0xedc0f080490ea6 0x1d4c3af87610eae 0x177442986e683af 0xa541d041e186e6)) (q (w 0xcbc50e832d00a6 0x7b64ba811f0a7a 0x2af2102c9750fb9 0x25d43e683550736) (w 0x41c2bb832e8493 0x81412483570842 0x25d423b81ed0006 0x75e0eb81e103db))) (q (q (w 0x7863dc8975098d 0x12c03e804503ae 0x1d7a022c165091e 0x11dc3a9807d8d62) (w 0x1ca412287f883af 0x29d4049897a840b 0x2cc2fe854c8493 0x75c23b83730492)) (q (w 0x12c24789870822 0x1c1424583dd07aa 0x11dc10380450caa 0x1cfc1d0420782ca) (w 0xcb419e82951512 0x1ce2124c471020e 0x1d0a0a0cb950282 0x1ac404787ef1172)))) (q (q (q (w 0xcb40e9827d0282 0x1242388107065e 0x81c12481950e16 0x75c245837f07ba) (w 0x1044247804b08ee 0x19543828987083a 0x59423b81d5008a 0x1d7c23b81768283)) (q (w 0x6563b387610ea6 0x5c20eac2050ef1 0x96421241d783e6 0x26340838675067a) (w 0x5dc10587d31272 0xdfc3c78747076e 0x1954382848b0c3e 0x594022804b032a))) (q (q (w 0x1a7a102c477091e 0x5dc10587d302a2 0x12400c878f03aa 0x11423b861f040a) (w 0x1044257417782ca 0x6540bb829b122a 0x11432a804b02ca 0xdcc543835682ef)) (q (w 0x122c1bf817703da 0x123c0258195144a 0x11432a870502ca 0x137c21441778282) (w 0x1eec3c389831362 0x1ee41e283f90a4a 0x1c142b684770916 0x1f043e487a50b66))))) (q (q (q (q (w 0x5dc3df81650f86 0x11602286550282 0x13142c28bd307c5 0x1d5c21684370862) (w 0x90424585530c8a 0x11402583ff04be 0x14bc307824e8283 0xb7c23341658c06)) (q (w 0x1d5c35d875d0966 0x1d841ff85530c8a 0x1d4c3ad80450282 0x50602587670eca) (w 0x640bbc1510d11 0x5043ab86c7032b 0xf3c43741418096 0x15bc2b441d587b6))) (q (q (w 0x6640b78a230122 0x1aa412d8233046e 0x55c36e41ed8c72 0x81e3bd87d3040b) (w 0x21644a686250591 0x2b3a105c7cf0e7a 0x55c53a84dd135e 0x92630f83f90c46)) (q (w 0xfcc4a081650ab5 0xfe426e818f02aa 0x1ddc39a86c9086a 0x1e043b9876d0ed2) (w 0x59610d820b0492 0x1dfc3eb81570dc1 0x5961038165031f 0x7b40b28a891521)))) (q (q (q (w 0x126c13e8295053e 0x1c1421887210b0a 0x49420f842d086e 0x7d432281d50916) (w 0x5960a0804508ee 0xb1c0c98ba30db1 0x58c34341ed8592 0x7b650281ed0e7a)) (q (w 0x1ddc39a870111d1 0x161413e81ed83da 0x1b04245842d086e 0x154c0b280490032) (w 0x242a103c0450c8a 0x10dc2c2820b852a 0x1b0400c848b085a 0x154c0b28141040e))) (q (q (w 0xa2a103c0450c8a 0x5c1b080b90772 0x41c08f847108e6 0x5ac2b6833f065a) (w 0x17f43e940b984fa 0x281405c834f048a 0x2e417487708173 0x6405981ed0f1e)) (w 0x123c02584770092 0x11432281650282 0xb9840e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782645162543749576811622776838),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,1425561),(31,40047374898444427758836872034806734993),(34,1135040712465424578),(35,1139544312495554741),(36,1425454),(37,16309264443),(38,864793943195304033),(42,133606435250206),(44,96768768655499),(47,1278096),(48,102816283852946),(61,1148620420410319936025243613493869766250741777),(62,70729023050632425674235962),(63,9664061455),(65,3800385093794454126609),(66,4169446095851568226321),(68,9003105606937009897652),(69,9335079443521531822237),(75,11678122127),(76,129758144512204),(82,7674750842310646415500),(88,1121528812863299737),(89,12886147150),(90,127008761258150),(92,5111781311830362747739574371795035),(93,120956816351372),(97,111612913737874),(110,1026919682966642856),(111,1049464069583937707),(112,8892326058356624605360),(113,14462490561363849658374),(116,16912449601),(124,16913244355),(132,136904701657289),(133,8965680620359905665053),(134,8412544060560386654376),(135,12886179937),(136,85768349671449),(137,73450914538226897512505494),(141,1683603422718953213516427619811334),(145,12483526811),(146,15772459212),(149,116010826014868),(160,9298276039462697320634),(163,105563317608479),(164,1573020),(169,1179713),(172,12886179992),(173,10470228065),(176,1245328),(178,9298276039462697320623),(179,1139544862251368629),(183,873790146729820294),(184,873792345753075846),(185,873796743799586950),(186,124804368777350),(187,837753100084658207),(188,873791246241448070),(189,873793445264703622),(196,1026919682631073959),(198,10201342017),(199,16644571256),(200,3948013091778883608607),(202,837765194712563743),(213,819750800968704134),(214,1035927981531660455),(215,1035923583082487942),(216,1035927981128999046),(217,9335174031207394910359),(218,136904701657257),(219,544999334170198057),(221,1094503917571096749),(234,1058467422225785007),(235,7158178969948368552070),(236,8855274904080005603375),(239,481939041164943371),(240,16711688282),(241,37783396483988587696324687),(242,4243192539749491818523),(253,837765199746654346),(254,1053937981860438154),(255,1053944578930204810),(258,131948912320577),(260,1058444880022667402),(261,74962366803024376308850840),(270,3800385093794454126623),(271,355810211904405535),(273,12953395353),(282,1135013219238289532),(287,1121528812863414441),(288,132505983885488),(289,98967590600794),(291,594281947880267333963476230187),(293,9335147005764091469994),(294,1080969473349247018),(305,106115221528721),(312,72846488431838485972091024),(313,594274090083935937876026572940),(314,138551418126433),(315,1080969475564880016),(316,616567893005251421378190950552),(319,6641625096038661234719),(320,9335146982121907085480),(321,74962256307231153843945528),(322,1581105),(324,74962256289192566078259256),(336,837769598330101906),(337,1139539910891774109),(338,8929264587446643253417),(340,9003105580542421852186),(341,76171477315282263801692328),(342,136901480038553),(343,115462009700441),(344,995412625906122888),(347,85772108308511),(352,5111781311830288920183047419813967),(353,127008761127081),(354,1080962878159519856),(369,27203930336646697224339496),(370,9664471118),(371,106115153797167),(374,100611824025647),(375,8486367065094702358570),(376,12953510069),(379,76473708756678421620678839),(380,8966144546653036994713),(394,1116998273120780440),(396,1116994424628682904),(409,74962256293718160435437736),(410,810742502202146832),(412,9187577558973267247304),(413,4868357698597887723726412093710366),(416,594245071879327059109264850984),(417,75264487744118768528711830),(419,16711983320),(422,136902151053457),(429,12953395367),(438,75264635376620353927921814),(439,623996742240588306150480822446),(441,8965991420966634496134),(445,106115221495953),(453,869295894494904417),(457,126457260597382),(459,1135035756072149085),(460,105564861489287),(461,12953428120),(466,1135009369000501275),(468,53198934853679317580349574),(469,1573038),(474,16174817432),(478,102261091475514),(479,977343248056680527),(480,13691871370),(481,15705137290),(483,8855121755856433774671),(484,12886425658),(485,307042076882487431396084695084),(488,76171292622637906039029932),(492,53199082445646305766228104),(498,1085496717645291693),(504,124806851911818),(506,1094490720478617766),(507,83569394008095),(511,133605495406778),(512,563013732679901276),(513,131951059804241),(514,9150666051479267909830),(518,16107839632),(519,698116772222091343),(521,2332724719933924086383570313297926),(523,5132019140479514595132232758034582),(533,1139544862251368625),(535,1040428282691068039),(537,75264524475458637060735145),(542,73752592536779443454320793),(544,977397129965658290),(550,414381198463688733),(555,1135039063197065312),(557,138548666663009),(559,58639802126322834567553158),(562,9187505488733100589209),(565,16174817425),(575,58337017233056073467568159),(576,828762948898070675),(583,16913244316),(584,133603213631642),(588,106114617516185),(590,4243233078744281899050),(591,127008761045127),(593,1425552),(595,2535600816101219682461846952345634),(596,16242229475),(597,16242262243),(598,5111761502066551584113378206687280),(600,1581229),(601,124807523197081),(607,1040455771018895529),(608,5111761502370369742772638516920454),(609,8855491059272215289915),(612,105564995969197),(613,1094501715594895495),(616,12953510063),(624,8486475166888049926291),(625,138554573168781),(626,8412557569709195894923),(627,2535600816102142132265419658395682),(628,70730646769417284110114830),(636,1135012667535925279),(638,136905573867689),(639,1117024664621465800),(640,1117024664621465768),(641,1080992019110232232),(642,1278104),(644,8965991420967171367046),(645,12550594707),(646,9150670557827942449320),(647,1121523314097250473),(652,684613670324084766),(662,8966158058001943421085),(664,837769598330101899),(665,12953444504),(666,130307833077937),(675,12886327393),(677,1080994218401956012),(679,1135039063399170220),(680,864741160529649691),(681,16913244361),(686,1139547611097038878),(688,571997214079711165617330774162),(693,9187564037727346761873),(697,1067478468093370536),(700,106115154387089),(701,76473708770192521587777689),(707,134156727894211),(711,9298240006265349996719),(712,12886147168),(713,8486321981820435300399),(714,1026942225639629000),(715,1040432681274704047),(716,8929061902373466005673),(718,136903694753961),(720,139104530112690),(723,8966135548799832473751),(724,1139547609419391129),(726,68915671633582329186009230),(727,9335151513212546351272),(728,1135043461982617780),(730,95664021913631),(731,12953493648),(732,1053895095537590298),(736,15369502817),(740,8633913992795529773222),(750,16309346533),(751,972863841443668104),(757,14351864145614343323654),(758,8633913992245169733770),(759,14499438098204019736582),(760,1085468127255666827),(761,133603012305043),(762,83569393909791),(763,1058442681200550027),(764,58034047809302028981575737),(765,1139547611231772845),(766,12886147169),(767,623997044324487282614945054891),(768,1094503917571121322),(771,102816082608267),(772,824258249557745814),(773,133602945179801),(776,102816082534539),(778,6789108968389319221384),(779,68915892971990466314748043),(780,80273610948638),(781,132506655146185),(782,12027736547206386761800),(783,1572942),(784,76473524266718038999974044),(785,126456722931809),(787,133605831155925),(788,1053947871424413722),(790,864771402066083937),(791,34458075586179676921987090),(792,139104530219221),(793,5132063720829625326867595944067266),(794,1085468127255675049),(795,1080944184179867760),(798,1053892896446726170),(799,12953444497),(800,7084360466806669582367),(801,129205166907531),(802,9298253517067185266882),(803,138555110088899),(804,702641815480746012),(806,819754099772031030),(807,14832705692),(808,1116972981198831736),(809,1053922586415644778),(810,15705358563),(811,8855301948225745158288),(812,133605830877331),(814,134704335896755),(815,74960485190085164005523606),(820,131947905556510),(827,8929021365024385925136),(830,58034896359533268515733601),(833,684627416971264024),(852,1026919683100868776),(856,481935743771099215),(857,128108541304966),(858,9150666051479402201283),(861,5111781311830805532666432163913928),(862,133603750527158),(864,74962293182703810289180872),(884,819735405792378934),(888,864771402066083904),(891,80273610948686),(893,1139543212648317132),(896,9150449851754151936057),(897,12953264273),(898,133605831188693),(900,133605831123122),(901,128649035137054),(902,414381199000559647),(903,950318351422021711),(904,1135006073687965820),(906,109406776320014),(909,1135039063264878779),(912,1099011913835569335),(914,1094477526137757831),(917,128655746220063),(918,8929061901822569136274),(919,8892357580805304238225),(920,1121521666105114818),(923,12885696602),(927,106114684625049),(928,105563317600287),(931,15705047146),(972,4612167953620597465117),(973,950328247362216010),(977,1134987379708313724),(997,1572954),(1005,1035926881885814886),(1006,1245262),(1010,5050921699689747691992854635749562),(1013,1116991675178483832),(1027,508960089509019718),(1028,1026942225639678146),(1029,1117019159009239136),(1031,1094503917638443206),(1032,1026940025743884441),(1033,544999334170386520),(1035,824256599686439062),(1036,74962256293719262832951494),(1037,4787213233618450788608549353701516),(1038,133605830647955),(1039,1058448728514674830),(1042,828762948495417479),(1046,8965991420966902775942),(1048,562985691509096496),(1051,8892375605098747134086),(1054,623997044361412295409798979800),(1055,1044962122311065775),(1056,136904768422041),(1058,139103993299117),(1059,132504104665257),(1060,80273610948704),(1063,1040432131049119914),(1064,16980418780),(1065,12953444525),(1066,1040432131183337622),(1067,136905573728409),(1068,1116998272918749241),(1069,16174817453),(1070,14315123807345938333762),(1071,9334921798841869369497),(1072,139104932995265),(1073,2072805),(1074,7121285487298574753916),(1075,1139547611231617208),(1076,12550815883),(1077,6899852479376994861102),(1078,1058448728581857446),(1080,132504104665263),(1081,1139547611231699122),(1082,1094504467595583658),(1085,1044962120432017583),(1086,1040432130981970062),(1088,15503745190),(1089,1040432130579177622),(1091,1053905541636317280),(1092,116560246309013),(1093,16309330130),(1097,16711983288),(1099,132505715417264),(1100,1135039063399211180),(1102,1116998273120780461),(1105,9298244509318241452204),(1106,102816753819802),(1111,544999333096259609),(1112,1135043453391888414),(1115,133605830836371),(1116,463901001343385614),(1118,544999333096251417),(1120,129207784136843),(1121,129207784038539),(1123,1058448728581857422),(1124,837732759052410931),(1125,16980344949),(1128,864757652734271518),(1129,1116999922856960055),(1130,1121523865061171353),(1132,96218677321870),(1133,517946946456313882),(1134,3984978655114472939567),(1138,16980344941),(1140,463901551636135983),(1143,1116998273120706712),(1145,1085496717980688557),(1146,563012083009585200),(1147,73450729886136376067539078),(1148,8412710712439907877058),(1151,71333707672649395509747776),(1157,1116998822675251352),(1158,1094477526070509718),(1161,136905573990569),(1162,1094498968359362743),(1164,563016481593032760),(1165,563003285842837578),(1171,508960089509019662),(1172,563012083009732682),(1173,1121528813870252208),(1174,414381198463688735),(1175,3948017612972643049501),(1176,481939042305957930),(1177,76171477315273469722001586),(1179,62871522110316104501043340),(1180,563003285842771994),(1181,1099011914909311159),(1184,508966138500882511),(1185,563013732344275035),(1187,7158178974896976445586),(1191,1089973926376145066),(1193,73450914385104509913620614),(1194,1139547611231781084),(1195,1121529912375042229),(1201,139103993299149),(1203,824256049930616982),(1206,1121530463808970968),(1207,1040455771153162409),(1208,9298212923638247186507),(1209,15571148995),(1210,16711688345),(1216,96768767647783),(1217,508960090381549647),(1218,73448811145479500027363354),(1219,9298276039463033012434),(1220,139104933011692),(1221,1121530462130938039),(1222,436892599530545169),(1224,4612194984016132972623),(1226,16980475997),(1227,102816485163155),(1228,1094503914618151085),(1229,41210997066852412905024768521708699798),(1230,508950193568358414),(1232,1103483076057931942),(1233,98967590600800),(1234,9187577560622870315190),(1235,1121529911972421813),(1236,76171292834334579537576138),(1237,7158129430352400441490),(1239,97314363211856),(1240,563012083009781840),(1245,76473450448210498852290754),(1246,1085497267401105584),(1247,6494033123002691993736),(1249,73450729886136926427553966),(1254,8670987639222433071242),(1260,792729753027199111),(1261,563016481593065532),(1264,136905506963669),(1268,1053969871388590215),(1269,8965991420965225054342),(1274,252231819058208793),(1279,106115221545133),(1280,74960485185552973719994464),(1282,1116992773347090489),(1286,106114214731921),(1288,129205167055002),(1289,1085463729074946190),(1290,1044962122311000233),(1291,129207784259722),(1292,12953493657),(1293,12953428113),(1296,139102986313901),(1299,37783396461469490047844432),(1301,1040428282691272873),(1302,12550750355),(1305,96218677100583),(1309,1080994218401956011),(1311,873796744135131270),(1312,8966135548799832473746),(1313,1040432681274695830),(1315,1085495065357689003),(1316,8523413684433464967302),(1318,8523422699330777702594),(1319,139104597213340),(1321,129206173646957),(1322,517946396499173414),(1323,132504104665261),(1326,1035927976296177703),(1328,139102986543277),(1329,842259452384034912),(1331,9335174031210079281335),(1332,1139547611231772898),(1333,129207784546474),(1335,463901001410535438),(1336,563003285842837530),(1337,864770299802419231),(1338,1573008),(1339,1026919682631098536),(1340,8486475166888049688710),(1341,7674710322558048206879),(1342,129207784399018),(1344,562985691509047338),(1346,1089970077414260850),(1348,564559297937638673671957897362),(1349,837768498281513018),(1350,8412526042313250930856),(1351,98967590600734),(1352,873801143859667114),(1353,873801143859667117),(1354,972878685924434055),(1357,100617260679321),(1358,864790096045736000),(1359,72844938756707061037490322),(1360,864749957629435968),(1361,1116998273120755879),(1362,1094503917638443174),(1363,101716571013289),(1365,1139539913509134509),(1366,1139539913509036205),(1367,102816082665626),(1368,102816753819818),(1370,481935193277063238),(1372,109406709170190),(1373,100617260753031),(1375,1139544862251368620),(1376,9335133471323024957615),(1377,7195099482442733838508),(1378,1058470169796796554),(1379,136902151110825),(1381,1040455770549117063),(1382,792729753027223687),(1383,56523923687580200839815198),(1384,58639359363916725167972486),(1385,788210208870621214),(1386,96768768532615),(1387,9335043387783591919760),(1389,7158165463547868733606),(1392,1085496717980590253),(1394,138544975421470),(1395,74962256293718159898493070),(1396,130303873360038),(1398,1053944579802652841),(1399,544997684567400496),(1401,1085466478122246174),(1403,7969898747490334834833),(1404,1121528814205984944),(1405,1085473625149415454),(1406,96768768688143),(1408,119309361143974),(1409,481935743771074586),(1410,139104060121269),(1414,1121502422503882782),(1416,9298280541963685331113),(1418,7158178969947227742342),(1421,7969822201690302128264),(1423,9150454355355390812312),(1424,9298276039463032750258),(1426,8744810635517526139046),(1428,4929100957977402469016370397888576),(1431,1925349),(1432,16175112368),(1433,101167351849095),(1434,7158129430351393734795),(1435,9150666051479267508390),(1436,7158160953349493571718),(1439,7158160955549590634634),(1441,9298240006267967209642),(1442,8412584591307564245134),(1443,481935193411280922),(1444,85772310077578),(1446,132504104657065),(1448,76171477315281164759933111),(1449,139104395952301),(1451,130304678707373),(1452,68915892971991566296105094),(1453,124806650757288),(1454,8412557571359201657000),(1456,106115221545129),(1457,136902151102633),(1458,544999334170386488),(1459,1058452577610760367),(1460,68915893003520062491336849),(1461,133603213631658),(1464,102816686727315),(1466,9298240006267967250602),(1467,1040432681274720431),(1469,127008760971415),(1470,133606165790750),(1471,517946396499173398),(1472,1121521114201645228),(1473,616567892008974100318041473176),(1474,810742502202212376),(1475,1053941280395296874),(1476,824254950418882710),(1477,102816082665619),(1481,98967590600782),(1485,8117486221324723585168),(1486,7181434955),(1490,9663930393),(1492,544988887400448025),(1494,797233352721899662),(1495,1139544311555645621),(1496,94011465785382),(1498,873792346222944394),(1499,10201333825),(1500,9335115457474271305909),(1501,123617129618052973334986786),(1502,52779712503823),(1503,102816284008587),(1505,16443252917),(1506,20106601885204116591857456178595725346),(1507,68916594056362102688456841),(1508,1035927981732978822),(1509,16174817455),(1510,1121529912375124149),(1511,1085495067035623600),(1515,1049465169229701263),(1517,139104933011676),(1518,16711688373),(1524,129206173704365),(1525,76473745663674069454094493),(1531,995345550394482719),(1534,7969817698090674757768),(1537,3288653839),(1538,1121528812326486185),(1539,1058458625931436205),(1540,788222853254332551),(1541,1049439880529387670),(1543,842269349196734606),(1544,9187577551825501847724),(1546,8412557569709464420508),(1549,1121528814205477009),(1550,8707921674059747000488),(1552,1085481872895901865),(1553,7158165463545855164550),(1555,16980418716),(1556,1134986277444886544),(1558,134702188167317),(1560,1026923531458674856),(1566,68915671624570731414888598),(1567,1139547061408899245),(1572,8966171564952132108460),(1574,653100020690649169),(1575,10470252679),(1577,842268248611438740),(1578,12483518599),(1582,6789217056979600720008),(1586,1085494517749383337)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1968181 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd5408382bb0551 0x82c23b832d1216 0x5940a080b90032 0xdfc1c0848a8173) (w 0x10b421b8720823f 0xa41398a7482d7 0x301c22588f7121a 0xf5408f85530d82)) (q (w 0x1c8424583cf07ba 0x114322816b06de 0xf444a341ed8536 0x1c8420e81ed1332) (w 0x2e414d816b06de 0x5040b28645023e 0x8f45d840b9808a 0xf3c1ed82410a3e))) (q (q (w 0xf1c14285928283 0x2a7c62941658fba 0x1614489829f16b6 0x10e421b8705134e) (w 0x7542458731085a 0x1a6a0f6c11f03ea 0x5060a0819302c6 0x10dc4d389131705)) (q (w 0x23c3624207885a 0x90411e82250282 0xf6c1e7851f03a6 0xf3c28f81d305de) (w 0x1644103848b07b6 0x306c53b40b38166 0xf6c4d382710a3e 0x1cc4404843f180e)))) (q (q (q (w 0x6402480b30b2a 0x47c2a9848f03da 0x11405c86450792 0x10dc19c40b38096) (w 0x47c2a9848b0e62 0x7b60c685908283 0x1240e9824985de 0xf3c0ea851f0032)) (q (w 0xf24059814107b6 0x11432280b90096 0x122c39887e48167 0x11432285530172) (w 0x122127c0b3023e 0x15ac12f86630106 0x140c46a40838482 0x114c0a8859d0d12))) (q (q (w 0x74c04187611306 0x93c1ed83cf0a3e 0x1d7439987570d8e 0x2e402584770ea6) (w 0x2cc02286450aa6 0x9ac5ee8b5a8107 0xf3c120851b180e 0x269c608424f87b6)) (q (w 0x122c21684370e0a 0x9ac60e424f849e 0x10fc07083db134e 0x216c12787311012) (w 0x16745ad411f823e 0x59422983390b3e 0x75428d8c070092 0x47c0a083db079e))))) (q (q (q (q (w 0x11dc059808312ea 0x11432285530172 0x146c5c089c28107 0xf3c1ed824107ca) (w 0x2dc426040b383aa 0x147c6038b810e4a 0xf6c1e780b30a36 0x2e41ff816b0916)) (q (w 0x2ce04180450c8a 0x147c1a181f707e1 0x5041ed83cf0a36 0x1d5c173804910e2) (w 0xa6c4a3411f85f6 0x2cc17d85f3023e 0x12c05c86450106 0x2ce3e58083808a))) (q (q (w 0xd4c34982dd13e9 0xa54354826b0e7e 0x10b421b858504fa 0x1ef4360885b0916) (w 0x2e632285530e76 0x1aec2da84b30a65 0x1b442a987b90172 0x1d543de80450166)) (q (w 0x2ca05cc0830096 0x2e604180b903c2 0x75438f82e70165 0x2e40b587b90916) (w 0x12c02280830eaa 0x20e49786c6808b 0x2ce3ab815f0d59 0x2e6331863f0329)))) (q (q (q (w 0x2e208fc3bd0e99 0x1d5c1ff86c702aa 0x16441640b98096 0x57e31080448283) (w 0x59639e81570d89 0x1c0f38ae90495 0x27a427684f5008e 0x218c1b981a7093e)) (q (w 0x2ebc6048006832b 0x6540498655181e 0x2eda0cac86306e6 0x6540c6c019031a) (w 0x2e4431808b14ea 0x29d20f0c0450292 0xa54354824b84b2 0x6340fa8a910656))) (q (q (w 0x2e443181e10546 0x151a0c6c0450292 0xedc4c68665032a 0x1b243b8876d0ef2) (w 0x1aa412c8a72832b 0x7d4548832b052a 0x1b240ca82a30a8e 0x22c0c6876f0ee2)) (q (w 0x11405c814910c6 0x2afc2158b1e831b 0x242c12f8c48832b 0x7861aa831906ae) (w 0x6340f080471215 0x30520f0c0450172 0x217a127c25104ae 0x7841aa801910a6)))))) (q (q (q (q (q (w 0x786022818d0172 0xcac5488295049d 0x29e2127c86303ea 0x11a4627841d0a16) (w 0x1862d0832d00c2 0x12341e783db0a35 0x82c03042658c62 0x57c12780190c9e)) (q (w 0x78402280b9031a 0xa5412b86a880c3 0x218c0fa832b1522 0x2ebc28b8b0482bf) (w 0xcac1aa890b049f 0x2e40c681e10416 0xa8c0af8019008a 0x2e402281e100c2))) (q (q (w 0x2143694061831a 0x1ee43e887d30cde 0x293c2188206810b 0x854548415f8b36) (w 0x244c60a81e71312 0x57c23185a90032 0x1842cd80b9184e 0x313c079415f808a)) (q (w 0x293c19c842d06da 0x15cc1978a2d0c9e 0x219c4898305061a 0x179443183db0e62) (w 0x166c05c815f10c2 0x620afc04500c2 0x28ec32a82791522 0x172c27884f70856)))) (q (q (q (w 0x6362cd88630e62 0x14fc28b8ab116b5 0x2fac27e818d14d2 0x218c045859b0912) (w 0x16bc2158356831b 0x172c27b818d060a 0x22c3988beb09fa 0x57c244898910c6)) (q (w 0x11405c80610b36 0x124402e8b6a80c3 0x2ddc5828c148173 0x17cc0bd415f84aa) (w 0x2ee460a88690636 0x132c277815f0032 0xa6c12086330ac6 0x57e1ed83d502d6))) (q (q (w 0x4820c6c29b1335 0x2e44f5818d01de 0xf6c265857b1772 0x4820c6c16b091a) (w 0x195432c84910172 0x193c246815f031a 0xffc0b58045184e 0x64477415f80c2)) (q (w 0x2e455d872503fa 0xa6c0af850916d6 0x23da0afc06107fe 0x30541f8890d033a) (w 0x75428f8bb903f2 0x188424683db079e 0x26640b58c2704ca 0xc6a0b5c04500c2))))) (q (q (q (q (w 0x2434089819d049e 0x14245b580f10e4a 0xffc0b58489024a 0x44e030804502be) (w 0xbb402482f902ed 0x1d5c363875b068a 0x49602580610226 0x44c17b8b4d0501)) (q (w 0x57e0308125008a 0x142417880f1082d 0x26640fa816b0a5a 0x49414d832b02be) (w 0x44e03080450226 0x1142041c0830ea5 0x172c0d983a30e1e 0x1224045873110ce))) (q (q (w 0x11dc3af80830d5a 0x1d6c02281130b36 0x20e02587530eaa 0x1cc427e89571515) (w 0x166c24485fb0116 0x1d3404180b30eb6 0x11408980610096 0x132c05c81748107)) (q (w 0x166c390841d14ce 0x2e0422088668167 0x1c8405986551332 0x2ce2cd8a670536) (w 0x262c39883db1311 0x166c059875b0106 0x12c02280610226 0x16fc06c82ae808b)))) (q (q (q (w 0xd9446980618592 0x3c00989150dd2 0x162c2c4827d0012 0x1e7c1b583690b02) (w 0x2ce16e83548107 0x166c3cf808300c2 0x1604374827d0b16 0x1d4407c89150b12)) (q (w 0xda41b2800f0026 0x12c022836b0012 0xb6c55d8b38808b 0x5cc013823a8097) (w 0x122041c29905a6 0x8dc02440b98b5a 0x44e1b5858681f3 0x25542cd85430706))) (q (q (w 0x1214226412590a2 0x5ae01481b082bf 0x5de1198bd7046d 0xf2a0c6c2bb0621) (w 0x26842e741b388f2 0xf3420441d585ea 0x75622381d483c3 0x2042103c1c50b31)) (q (w 0x1cbc052420b80de 0x2a12052c4870116 0x93e1ac83090606 0x95e07e88090159) (w 0x2cd2132c1070285 0x10bc22f42718016 0xa060fa88d884f3 0x1bc2142c091181d))))))) (q (q (q (q (q (q (w 0x7cc02540f181e2 0xa6617687708517 0xbfc11f81bd1601 0x1e404780b8847f) (w 0x2c623280b08173 0xf02151c55d0dc1 0x291c50942a9879e 0xc1c53b42af84aa)) (q (w 0x2ac44a742df861e 0xbb613e832685d3 0x1c02177c4eb12e5 0x29bc39942f7940a) (w 0x26217cc4e90eba 0x2a4a17dc51b079a 0x1c343a9431984aa 0x1214085431f8f4a))) (q (q (w 0x5a40b685148217 0x24c01a80aa82db 0xcfe01380fc867b 0x2a421a1c0791899) (w 0x17421a2c1e704a2 0x176a0c6c5cb031a 0x1c5426b434f8a4a 0x2aac10a858e86db)) (q (w 0x8dc0b5823286ff 0x8544c482e882d7 0x13744d843a1841a 0xee61db85128747) (w 0x7621dec72f0ad1 0x7661138229048e 0xd54114c1c501b9 0x129450b424786ae)))) (q (q (q (w 0x1a7c381877a878b 0x5540a881570cea 0x109c1a043c78fa6 0x16f42df81b9073a) (w 0x8ec02b80828373 0x51c3b8408385a6 0xb741a98858828f 0xf2614383268683)) (q (w 0x1da1e5c25b1455 0x21941aa404f809e 0x3fc1d688f8879b 0x47409843cf81f6) (w 0xf7604783ec87a3 0xf8e3ec89270f6d 0x1aa2070c80901c1 0x18d411983e584aa))) (q (q (w 0x226417d428d851a 0x1f3c0a8869a87e3 0x2da41ac43f38db2 0x51e0a7814687ff) (w 0xffc20bc5fd0b21 0x221c3e743ff82c2 0x224c07683fe883f 0x6406a43ff85a2)) (q (w 0x12ac5bd44218272 0x109e57286d2884b 0x782214c5c10f99 0xcec37141e1874e) (w 0x1b7436786d30d92 0xe9e0518a748677 0x7e60fc88c1065d 0x19e00180670751))))) (q (q (q (q (w 0x14721d4c0190735 0x97c598442b83ea 0x146c1d9815e84bf 0xbb60e982ec82bf) (w 0x1a5221ac1150645 0x15e40b041118222 0x6417383a91346 0xb9e17884d10092)) (q (w 0x23d2178c3fd07d5 0x65c2e443a98806 0xffc16c4441951a 0x5d41b4891487ff) (w 0x96406e444782e2 0xbfc1ff82d4889b 0x12e42b9419d833a 0xffe2cd858085ab))) (q (q (w 0x12020a3c0f5028d 0x3c138445f85e6 0x2c60c080b084e3 0xc621bfc37f0855) (w 0x2cc407042ef85de 0x19e0be806681c3 0x138218cc30b0865 0xca404140c98192)) (q (w 0xfe1bc803e8107 0xc621bfc8f306fd 0x101c01f431982fa 0xc241818006807f) (w 0x10ae1bb84fe880f 0x3f2219c8d10d89 0xb62232c06f1022 0x15c44984467889e)))) (q (q (q (w 0x1142f1446d88ea 0x11ce25d84b90fce 0x8261048b2f0019 0x19a240c2511585) (w 0xb9c0a4406780ae 0x4460ad8110890b 0xa02246c15b0da5 0x69426c42819186)) (q (w 0xa061408ac4891f 0x2b8410484ef1429 0xf142988b208943 0xccc0f5837f155a) (w 0xcce25284a10412 0x262257c1f91589 0x2dd411b44b38a9e 0x37c2b144b99186))) (q (q (w 0x29ac29c82fb0ace 0x1e9c4a187b68983 0x23c1f544c58f4a 0xe1463283ef098a) (w 0x13bc552880f037a 0x128429d80490412 0x10642c0858b0c62 0x1541be80990a46)) (q (w 0x4e400c81108943 0xf040be88c10666 0x12844d4854f09c6 0x18c44f0804500aa) (w 0x26420c85810876 0x10c53d405586fa 0xa8400c82e7091a 0x23040fc82370272)))))) (q (q (q (q (q (w 0x84450b80031186 0x1024271817d042a 0x10ec31880450a9e 0xdf404c84190b02) (w 0xde438480550192 0x640f643338c4e 0x7b6173821b0532 0x5c4168802b08a1)) (q (w 0x65c2f8823915b6 0x7b4024825b0c6a 0x154064841906ea 0x82431383790e12) (w 0xdf404c83330a76 0x56609a815883db 0x9ac1ab43c18652 0xa0400c8a7d0782))) (q (q (w 0x290404c853b0412 0x154064833303da 0x189c1be8379008a 0x10642c0843b0e12) (w 0x1f5c17589f480ab 0x16b408041ed8d2a 0x1144012802b0062 0x2f24548402581d6)) (q (w 0x5cc199c1f30c0e 0x960648019004a 0x17f20f6c1ed0da5 0x7b439e437d9216) (w 0x2904012837d0813 0x278413e83750702 0x32420c85810876 0x9631383790e12)))) (q (q (q (w 0x1d5c3b883370869 0x32636987d90f72 0xac01880030bd9 0x6407684510726) (w 0xb9c14d80c90bfa 0x9f43138379004a 0x18c402a84190e12 0x2cdc12a82aa804b)) (q (w 0x6940b9888300b2 0xdd41c0865901da 0x127c4f087090c62 0xc4a21ac0250032) (w 0xc4e26a80ff039a 0x3041898aa301fd 0x1c2431384351482 0x10642c0843b13c2))) (q (q (w 0x1b409c4313804a 0xc4e18985fc886b 0x49c09180510275 0xaac57683588247) (w 0xe045ac81611436 0xe2e161838a8943 0xc5c0d58a57166d 0xe04250838b0556)) (q (w 0x18c4012805513c2 0xb9c520800b000a 0x621c5c4190626 0x7fc51544a190a6) (w 0x645ac84a10556 0x2904002800b0716 0x18c41c0831305ce 0x9402a841913c2))))) (q (q (q (q (w 0x42c09a86b68557 0x1d5c1738a41103a 0x1dc419b83228217 0x1ee43ab81150216) (w 0x11415586d30fb2 0x160421d870904fa 0x1ada085c6310832 0x6424f879906e6)) (q (w 0x1ee43d3873d03da 0xdd436987d90fa2 0x9402a89e104fa 0x18c4384810b0536) (w 0xdcc544814880ab 0x20b40f9829f1522 0x941ba8381093e 0xdf2012c7090216))) (q (q (w 0xa6c02a80250032 0x9638489e10216 0x50202ac29b06f9 0x66c50a81c91102) (w 0xe3420284508217 0x1142f383830afa 0xbac2df41418bba 0xaae2e1845083db)) (q (w 0xda41b289730226 0xaae15585808627 0xc4c41684e502b5 0x17740798055036a) (w 0x3f202ac29f0536 0x30b414283138082 0x134c416844f09ca 0x118c084801912e6)))) (q (q (q (w 0xdd62ee81b50d52 0xa1461680410209 0x106354801909ca 0x1bdc3d189910c6d) (w 0x136c2e280410ca6 0xa7c2c083ff06ea 0xbbc1bf84630212 0x642ee81b50d52)) (q (w 0x2224189404180aa 0x112c41684e5050a 0x118c354804106d2 0x177401281b50212) (w 0x2a4a020c0550032 0x4ac4c385e9042a 0x181c1a288891546 0x94022800f09ca))) (q (q (w 0x2062095c6a90032 0xdc41b2864716a6 0x114354812b105a 0x42c02080550bba) (w 0x28aa020c0550032 0x21202aca150392 0x4ac1bf82ef050a 0x640f980550d52)) (q (w 0x10442487a70bba 0x13940884085853e 0x21414f88490bba 0xb22085c0410da6) (w 0x42c0da87d705d6 0x1cf4042869501b6 0xa6c13e80410da6 0x58450d81468083)))))))) (q (q (q (q (q (q (q (w 0x582042c6d30d2a 0x1140ad813b00da 0x21414f802501aa 0x13642ee81a10d52) (w 0x10424f80190722 0xb1c07b82cc8083 0x1b445a38b7c81ef 0x103c196410b8d9e)) (q (w 0x1f244c887c28257 0x11c2095c4db0256 0x41c09587c1072e 0x29c43db412b865a) (w 0x2d5c2f441a18f4a 0x41c09581a0850b 0x134c2758411065a 0x11414285890892))) (q (q (w 0x23040f783c48257 0x1e9c5a387d085d7 0x4ac189c7b905df 0x41c14285b105d6) (w 0x13640e18189065a 0x160c208844909a6 0x9402280410b12 0x10341f040418bba)) (q (w 0x1444d58253042a 0x30c0938a4903d2 0x132411b405198aa 0x1d4a061c05b0c2e) (w 0x4ae36787a5022a 0x8bc048835314e9 0x1ac52480c300c6 0x134c0e181890006)))) (q (q (q (w 0x4cc0ad406389b2 0x23c0ec807100d7 0x21cc275810b0342 0x45423e807c80e3) (w 0x26c203ec3a507ee 0x2df437186dd0cd2 0x30c03e80708187 0x1f626d887309d6)) (q (w 0x127c2b0806302f5 0x160c2e282d700a2 0x9408483830896 0x134c0e1818909d6) (w 0x107422484d90bba 0x114020858906d2 0x1c403e812a80c7 0x18c00c804901aa))) (q (q (w 0xb5c028818b0822 0xe0c22585830b8a 0x62427580250212 0x13642ee84d30386) (w 0x16241b4841d0892 0x17f2031c0450082 0x83400c807186a6 0x1714031860103d6)) (q (w 0x9408483830b06 0x177426981c30312 0x16241b4844909b2 0x7ac21086b680c7) (w 0x18042a0815f07a6 0x2e7423a407d8376 0x45403e82ee8187 0x1b4c3dc87570fb2))))) (q (q (q (q (w 0xe0c16b805100c6 0x42443984eb0b8a 0xda40208025008a 0x160c20e844b0822) (w 0x177426981c30312 0x1462c4844909b2 0x215416b80190635 0x454061406385ce)) (q (w 0x1b4c3dc87570fa2 0x30e08a8b4680fb 0xb8422a852705c5 0x16ec1fc81b71282) (w 0x1f1c39d87c30b7a 0x6cc4a0410b8186 0x1e4c3e087f90e1a 0x11e45e2410b8216))) (q (q (w 0xc7c095c5bd08f6 0x1ea437a87390f6a 0x42e08587830f4a 0x1b14370812b0e15) (w 0x1b2c35f86d50da2 0x18745dd862a8257 0x1d841db85bd07f2 0x1d643af87650e66)) (q (w 0x42c3a987550dd6 0x12f41ca84ed0256 0x29841c1410b89b6 0x1f42e982010216) (w 0x136426981c30312 0x18c1b484110892 0x112426984d90386 0x14459088450896)))) (q (q (q (w 0x134c26c81c30312 0x16242c184490b16 0x1042ee8025008a 0x18e460815880a3) (w 0x121403480450275 0x584033813480fb 0x9406a807c80cf 0xda40d482cf1846)) (q (w 0x642ee819f0d52 0x107415084d9034a 0x1f602080510892 0x2cdc16986b50281) (w 0x5f42ee85450a92 0x42e022859b0bd2 0x135426c85c508cd 0x110c26785d08257))) (q (q (w 0x57e15584d28267 0x4ac16982cf0266 0x2dec16c412b8b02 0x42c35482c3033e) (w 0x1774012812b0b62 0x42e03e858100a2 0x404038c0710811 0x9f435481c9039e)) (q (w 0xe0c53084d50b36 0x1aa2080c6bd016a 0x110c08081cd14c2 0x2d426a84d90706) (w 0x1af42ee8025008a 0x42c52080c1017a 0x1f42c080510082 0x40630d89ba816b)))))) (q (q (q (q (q (w 0x6f40cd801900e1 0x29840a040718586 0x2d408080710d52 0x177401280450b36) (w 0x30435e858104fa 0x10403e810b1482 0x214c188407180a2 0x1cc09c40b58356)) (q (w 0x2d446a814900e7 0x7ac1e240b5808a 0x133c05a81328203 0x91c0ac40b58886) (w 0x25412980ff0466 0x4ae2ee80450bda 0x4ac00c80730a09 0x2ac126412b808a))) (q (q (w 0x12404d83530086 0x7840e9820d0032 0x4ac0dd83c50202 0x2d426a84eb0b8a) (w 0x1aa41c1815f0886 0x1c44c381b50212 0x2c40e80bd0182 0x42c35e8a41000a)) (q (w 0x104028807d0b02 0xe9a020c0250bba 0x85c1a98a171186 0xebc04c821505aa) (w 0x1460be850306ee 0x1642038cac70bf9 0x1cf2038c071158e 0x1b4c3d387cf043a)))) (q (q (q (w 0x8240e4807080fb 0x1714020801900a2 0x7ac0b54051934a 0x30603880b58412) (w 0x584060844d16e9 0x37c5ba4101965e 0x30b445b80d681bf 0x4260ab877a81af)) (q (w 0x1040808bb50205 0x2d0c02c84af0d7a 0x2d40be81c3039e 0x170c2e2805101be) (w 0x1464d28b2f0082 0x37e1ef83d30a35 0x2dd2080c25902c1 0x2d14125410b8452))) (q (q (w 0x2cbc5ba80dd045a 0x4ce42080c08257 0x2d4099830f0181 0x1c2095c0410256) (w 0x7ea085cb2f0216 0x35403541338a62 0x4cc14f832900d7 0x42c2e8843f0b12)) (q (w 0x12cc0e980df00fa 0x94022817d1686 0x4ac02480190082 0x1462a806a8217) (w 0x1ae00c8025008a 0x26c02180a702c1 0xbec04c837700d6 0x7c4107821100fa))))) (q (q (q (q (w 0x1040e981ef041a 0x10e10480490032 0x3c39883570319 0x10c50b8a6b16ea) (w 0x14409580190216 0xdf403e4043965e 0x6402481d300a3 0x2240fc84af142e)) (q (w 0x10401280430b62 0x7bc0ce8a768087 0x24ec50b817106de 0x2cbc0fc871b0536) (w 0x230c139824c80d7 0xfc425981fb01be 0x196403582e70092 0x74c01280410086))) (q (q (w 0xddc49b824c80d7 0x83c10882fb0132 0x74c035817d041a 0x10c00c82e70092) (w 0x1ac0318a1680d7 0x94022801901aa 0x18e02182e70cb2 0x562035c8c1024d)) (q (w 0x1ac012804501aa 0xb9c03184af0cb2 0x12e450b406b8086 0x3b45c4820903d6) (w 0x10e021806300d6 0x24ec223819d0b61 0xc6412440638cb2 0x12400c80410012)))) (q (q (q (w 0x285c0fd806303a6 0x26429d8209004a 0x1ae0218b2f0982 0x186403ec1510d05) (w 0xa7c2c440a79092 0x1ac02840df883a 0x74c03180df014e 0x1040128a1703f6)) (q (w 0x130404c853b0412 0x10c0248019165e 0x114173815880a3 0x6400580d51182) (w 0x582031c051004a 0x6421f8449007e 0x824012800f0706 0x2cbc26080990a76))) (q (q (w 0x20da035c0510086 0x1cc42e88451038a 0x18c079806b130e 0x3c005838309f6) (w 0x9400c80510006 0x26429d82090082 0x1460218b2f0982 0x2242d880b10181)) (q (w 0x96c02080250d7a 0x14ec10480510502 0x10c59784c10132 0xbf4049816080c7) (w 0x18d432c8adb02e2 0x18c0cb82390be2 0x14ec104805104b6 0x10c59784c10132))))))) (q (q (q (q (q (q (w 0x1e340ab876a8087 0xb9c02180518d9a 0x8fc588404380c6 0x1ae0de896680c7) (w 0x1ac45181cd1815 0x5f403189870896 0x112c038898680c7 0x29e01282d901da)) (q (w 0x2c8413e85fd0191 0xb9c17e82ff16a2 0x306047861e8163 0x562084c1090fa5) (w 0x914113410b8246 0xa6419d80c10212 0x62c0cb82e70092 0x18e012804300c6))) (q (q (w 0x29a060c3f51229 0x261c16885d10392 0x94222844b0b12 0x2c416c40a780c6) (w 0x4ea031c063014e 0x29e1b2817b00d2 0x31541c780730705 0x9406a8045014e)) (q (w 0x52422883650cb2 0x261c35485c70602 0xb9c012888b0b02 0xb6416d80c100c6) (w 0x49c09a848480e7 0x1212053c04500b2 0x31540198097086a 0x19c2424097808a)))) (q (q (q (w 0x1aa4053809702f6 0xc041a383af01aa 0x9402285cb0672 0xb6403186590082) (w 0x1974224843f06d2 0x19e16d80c100e6 0x61404bc3b11035 0x7fc107801f081a)) (q (w 0x2c941e181730126 0x6402c82390466 0x1124033831b0a02 0x1140398369087e) (w 0xb9c0218041004a 0xb6c06080630cb2 0x2c9400c401f85b2 0x4d2033c31b0a1a))) (q (q (w 0x35424280738246 0x11400f80670602 0x19640218041004a 0xb64060806305ce) (w 0x84c09d8484803f 0x17044d14067808a 0x35403340a78d52 0x42a033c2550032)) (q (w 0x2c6173804501aa 0x62084c057024d 0x7c05380b10992 0x1964173802505b6) (w 0x42a00fc0c100c6 0x49c09a40b185ce 0x114058406980d2 0x9432c80d50182))))) (q (q (q (q (w 0x8ea00fc01f01da 0x1622058c5ed03d2 0x2a2a060c2d30896 0x7a459487111502) (w 0x4ae13e82e703a6 0x11f43df83a30f85 0x8dc26480a68267 0x29c0488a74814f)) (q (w 0x44c2c1816f0256 0x68c03182e70cb2 0x1142053c01f0032 0x118c420857d0d66) (w 0x29c2d88301055a 0x10401280190346 0x2122053c01f0182 0x222a089c0910c5a))) (q (q (w 0x4ea095c347087e 0x4ac0c4806980d2 0x121400f8063008a 0x196401280a701aa) (w 0x2e140b18a9c8283 0x2c8413e80c900d2 0x121405380d50282 0xb9c32c8025008a)) (q (w 0x87c0d0406980c6 0x1242b2833b0626 0x68c0e98211041a 0xb9c272816f16d6) (w 0x6ba053c1890316 0x29c0908c4f177e 0xda420881070b8a 0x124425d85b105ae)))) (q (q (q (w 0x1a449d829b122a 0x1964031801f0182 0x7e0218041004a 0x18e1a28c0f14e9) (w 0x854129840d012d 0x1032034c1850426 0x84410780970146 0x114157806902d6)) (q (w 0xe9a034c18502fa 0x17144ff816b041e 0x14520843f00d2 0xf0c03180890b62) (w 0x8c01480310006 0x5f40d681b10012 0x940208043003e 0x1a42e289ff0992))) (q (q (w 0x16c40028a41087e 0xc1e180630112 0x10c00480230062 0x6b40d88029004a) (w 0x8e0be8041003e 0x27fa014c81d0211 0x1414018c019061a 0x7c04485b10292)) (q (w 0xc41cd4063804a 0x9400f80890b62 0x1400580948063 0x4e405e858880d3) (w 0x1b40498113083a 0x2c453a8029008a 0xc403180230086 0x35405e88b68063)))))) (q (q (q (q (q (w 0x4d440e8122812f 0x6404b8063008a 0x1412018c0250062 0x9404b803118a6) (w 0x584131814680c7 0x1a5406d81430172 0x61436987a70e7a 0x29e1cd85fc8147)) (q (w 0xc4011801f0146 0x1f22011c063020e 0x109c31e406392e2 0x94426440a38da2) (w 0x640f3816b0173 0x1040be80310046 0x12b43f54023803e 0xc63ed89a3058a))) (q (q (w 0xc40e281c70205 0x944c3843f0896 0x8f401180430082 0x210446a86568063) (w 0xea416240bd88c6 0x7245c387111346 0x10c11e8031017a 0xb7c54a40318046)) (q (w 0x640958463151a 0x1f4422b83b8817b 0xf8a060c7b90f4e 0x18e3db880300c6) (w 0x1f1c3e1813303c5 0x19ca064c3e9076e 0x32406ac6db02aa 0x304201806305ca)))) (q (q (q (w 0x1e40e98095017a 0xc411c823300b2 0x6401180430082 0xedc09e83e88063) (w 0x554614866d1606 0x2dc0ae807a80c7 0x28c32d83b70d62 0x1afc36886d9084e)) (q (w 0x18e06a80630d96 0x19b412d8c050581 0xfbc1fd83351852 0x1ee17280d500c6) (w 0xd0435885d50b79 0x261c3eb83b90822 0x8cc58884db03a6 0x1f643e8825b1146))) (q (q (w 0x1ec3dc87a71346 0x10c02080250062 0x6418e8023003e 0x8cc049886a8063) (w 0x86c4d182590472 0x164049862c80f7 0x6412c8a0d0472 0x222c3548588812b)) (q (w 0x2e4c1db891b0822 0x2545c387110486 0x10c00c803100f6 0x2e12018c0df0046) (w 0x1f203dca8f02a2 0x8e402c8acf0126 0x2c444c3407d84b2 0x246c49384110d3e))))) (q (q (q (q (w 0x1a44349869d076e 0xfb41c48000812b 0x7743858129016e 0x109c24680a3076e) (w 0x1b2c36786d10db6 0x8f40b4809502a2 0x46a000ca6f1172 0x234043870b0252)) (q (w 0x1b3c213848d0146 0x17d2043c6cb0d7e 0xfcc0008087011e 0x544343400188b6) (w 0x1f402480010d8a 0x1ec06f831d004a 0x10c00f80230062 0x601881610082))) (q (q (w 0x5840a3834d1215 0x436989a30d2a 0x6011801f0062 0x640cc8ad1046d) (w 0xd640a38a750d2a 0x6fc0de86d30f1a 0x6f445180c103a6 0x1702018c9a30386)) (q (w 0x1ee0d6818904be 0x1ec0e181bd1145 0x1f61e386dc80f7 0x18c56783550a8d) (w 0x2a3c33481bd037e 0x18e03d831d0d9e 0x210423e81e30efd 0x187c39587370f02)))) (q (q (q (w 0x6f40df83590bfa 0xcd2043c1570386 0x21c0d68a9d0c7e 0x1f4031815702aa) (w 0x37c000803100f6 0x8c00f80430082 0x6fc42080708003 0xc60c481c3037a)) (q (w 0x8e42ef8a950225 0x6401d830f08c6 0x2b1c0388a750292 0x5841bd85fc80c7) (w 0x18c0e481c51082 0xb1423e840080c7 0x1c65c387110486 0xc6038803100c5))) (q (q (w 0xcdc0248b630ee1 0x1f4c1dc834f03b6 0x1f643e8875708ae 0xc43dc87a71346) (w 0x96c13684a28063 0xbe2031c9a31622 0x96c136804900fe 0x2902038cb11047a)) (q (w 0x1c445c983b70f36 0x12ec0388b870022 0x18c03882430112 0x162c25d85b10062) (w 0x7c01180010112 0x602080250086 0x2a2c52084110185 0x441218a8f1726))))))))) (q (q (q (q (q (q (q (q (w 0x6c2f5401f970e 0x124c42e8ab507d2 0x10cc2de85bf073a 0x19fc00c8aed06aa) (w 0x1b5415186c5117a 0x45408b81190d96 0xedc0b6847b08f2 0xd540ab874c8037)) (q (w 0x22f4344801915da 0x6c36387330eca 0x6e1db86b108ea 0x8dc0bb83bd00d1) (w 0x239446e402384b6 0x1ccc45e87648063 0x6402480310d12 0x290400581ff0046))) (q (q (w 0x6e35e801b0822 0x6457683550c3d 0x1ce43da88bd0d22 0xd54395401b8036) (w 0x2c0ff80228063 0x6457680308047 0x1d0c3fe88bd0d3a 0x40a00dc01b0db6)) (q (w 0x7fc02c80318382 0x8ca021c25b15da 0x10fc22580430062 0x2bb412d80231482) (w 0x1f1c45e86930032 0x11cc022801b0e76 0x11d200dc6bd0ada 0x1af40118a410822)))) (q (q (q (w 0x29740ed821e8047 0x4541db80230092 0x1ee43d387d10eae 0x9400f801b0da6) (w 0x2242cd856d08e6 0x1145a980410002 0x2554286401b8002 0x1140be854500ce)) (q (w 0x19640008041004a 0xe0c3978c20803f 0x3c2fc879e8047 0xb7408680230012) (w 0xc6c086403185ce 0x2e6c242404385ce 0x22bc3cf4063808a 0xc4011878d0d1e))) (q (q (w 0x17a42a1804300c6 0x1142208019012e 0x15b40008473004a 0x8e00d801f0cb2) (w 0x3b404b8ad70909 0x94022806b04da 0x10a018c01f0002 0x18e0c486a91536)) (q (w 0x423980230062 0x8e00d801f0ada 0x166c09284fd0d51 0x6c00f802310e6) (w 0x42398025008a 0x402288cb0ada 0x402285e68037 0x640768b88803f))))) (q (q (q (q (w 0x1964022810a8047 0x94011809705ce 0x19e09b81488063 0x25c62a81390909) (w 0x9411b8019035e 0x85410b82d50082 0x1145ed80630bd2 0x15b400084730062)) (q (w 0xb9c014806680d3 0x2f6c03185e9042e 0x42b684730062 0x6432f4029808a) (w 0xb9c014823700d2 0x18c2f4821505aa 0x11cc018804517b6 0x42a014c56d0002))) (q (q (w 0x196401480ed012e 0xa6012804505ce 0x2802018c44b0b4d 0x18e3e987d71016) (w 0x16fc5b284950985 0x125449640698512 0x1dec3a683b71026 0x1a421981570e56)) (q (w 0x187c3118737031e 0x2bc520406b80c6 0x10cc37040718c5e 0x1b645b286e080f7) (w 0x1eb45b287b480fb 0x1042c5806a80ff 0x401480890b36 0x2d943eb406b8036)))) (q (q (q (w 0x125458140878f9e 0x16fc5b287bf022a 0xe1c23d8070811b 0x2ad458184110846) (w 0x1fa43e381150186 0x21c1fc808d0fea 0x1c62b6807d00fe 0x1ec43f880691001)) (q (w 0xa0c14480710fa6 0x166c020806b0166 0x6c01480890b16 0x2ab4104401b8002) (w 0xd5448580190612 0x1f2014c0010036 0x40a034c6dd00f6 0xec5b2845305ba))) (q (q (w 0x21143bd82091026 0x17f40c7862302ae 0x114014806914ea 0x104018801b0002) (w 0x18a014c0890b16 0x1f4c3eb8b650166 0x162c02080290f9e 0x130437d40298112)) (q (w 0x17f417385908063 0x14fc10480638046 0xa44b182e70132 0x11cc00d8031008a) (w 0x6c53480010ada 0x1145ed401b8002 0x2eb44d540298002 0xc6198812100ae)))))) (q (q (q (q (q (w 0x7cc0bc803901f9 0x37c01280d70062 0x15f422583690036 0x54a018c019003e) (w 0x41c01986290126 0xdcc19681990072 0x112c20883690062 0x6c00c82810892)) (q (w 0xc6111801f0afa 0x2e6a02bc37d0e81 0x5f42a18383007e 0xdf402b86d2807f) (w 0xc601480311216 0x15f401888171219 0x7e00d844b003e 0x150c397839f0815))) (q (q (w 0xc61b285650ad2 0xe4c1bb81f90a95 0xd5c18a40578006 0x20b401585ad0032) (w 0x941b2803100ae 0xa42b684730082 0x400d89150b12 0x3ac485831480d3)) (q (w 0x1144014801b122a 0xb24374406b80d2 0x162413e80df00d6 0x36416e801b122a) (w 0x3ca035c06908a2 0x1ac00186070032 0x7342f4806908a2 0x402281c5037e)))) (q (q (q (w 0x7c48a817d01be 0x12041a940698036 0x1944374806111a6 0x245401480df105a) (w 0x162c2c4827d0036 0x3c199406b8b02 0x10400c80eb00d6 0x1a400d801f122a)) (q (w 0x10ac2a54071889e 0x7f41978b49007e 0xf0453e403f82fa 0x7442f4803f00fb) (w 0x11cc02283530472 0xa42c4856d0002 0x25c22780690082 0xb40048003004a))) (q (q (w 0x1c40798021004e 0x6c06f801f122a 0x25c03e801a805b 0x9da01fc045004a) (w 0xe0c31983df04e6 0x9401f85350762 0x104014856d08e6 0x242c02280010bd2)) (q (w 0x24227802902fa 0x1c40798021004e 0x72400d80df122a 0x40400f8589005a) (w 0x2762010c071005a 0x15c416802b0202 0xae2f4836502fa 0x96c1c184fb0061))))) (q (q (q (q (w 0xac016c3650a86 0x423980450bd2 0x10400d85890ada 0x9400f802108a2) (w 0x1a6c47486868057 0xfe45787488063 0x27d436c819301ed 0x102417b8031007e)) (q (w 0xac024890b0063 0x16042c5858904fa 0x104014801b122a 0x2a54416402b803e) (w 0x1142f4802d00ae 0xac00c804102fa 0x1a4010845106ca 0x11cc00d801f0b12))) (q (q (w 0x7e012856d0002 0x194437482dd00c1 0x110c01480df00d6 0x162413e801b122a) (w 0x8621f85810b16 0xae0be886516c1 0xe40cc83990065 0xac0a486110042)) (q (w 0x7c22184450ba6 0x225a010c01b0002 0x11a41bb854b04b6 0x6c01282810042) (w 0x17a400f817d0052 0x562010c0450002 0x29f4194890b0032 0x24540be88970a96)))) (q (q (q (w 0x11400085e90036 0xddc04b843f0b12 0x94010801908d2 0x892015c01f0052) (w 0x74c4a9803300f2 0x1240be854b14fa 0xc2016c1bd047a 0xeb4015802d04d6)) (q (w 0x124234837106ee 0x162c2f480210032 0x16242c0891504fa 0x7c21f84450886) (w 0x40208025008a 0xcaa00fc0290036 0x2884354402181ba 0x162c01840218042))) (q (q (w 0xc5c02483530bce 0x1932012c27d0536 0x1fac0218b85117a 0x160c142858b1346) (w 0x8600c8021004a 0xa6c2f4821502d5 0x84618828503ce 0x11cc00d8029003e)) (q (w 0x1142b680410002 0x2a4c1a284c88003 0x6e0008b5b06d6 0x6c00c80a70109) (w 0x24ca00dc00116b6 0x2d200fc43f08ba 0x12c45ad4021894a 0x9c40ba40258002))))))) (q (q (q (q (q (q (w 0x10bc03680bb026e 0x19540228a750292 0x2d6c01280190992 0x132401040298002) (w 0x45ad80190052 0x860128417004a 0x1324119820f00cd 0x2154058829d0212)) (q (w 0x6402284a5034a 0xde453c402981da 0x161415685b1003e 0xa4076841d053a) (w 0x6c0128021082e 0x17da00fc00116b6 0x9453a402b84a6 0xac59f8232805b))) (q (q (w 0xdac14e802d04a6 0x64014865503d6 0x845ad8025082e 0xb2018c01b0002) (w 0x2aec00f81750056 0xa432a80190062 0x6c0128021082e 0x1954422800116b6)) (q (w 0x9401084170052 0x40228b5b0036 0x7e12c8acc8037 0x177a010c0e70c29) (w 0x105c01d80bb0416 0x5e425a80450292 0x17dc000836b003e 0x177a012c01b04b2)))) (q (q (q (w 0x9453a40299022 0xae5de86d2804b 0x6a012c0250755 0x110c2e8402d80c6) (w 0x5c2018c4f30a1e 0xec02c8a2b0042 0x52420b8259085e 0x6c1b5819b14ea)) (q (w 0x8600080250caa 0x110c0ba85df0291 0xc5402c84d713d2 0x840e281cd0396) (w 0x195400d819b005a 0x105a010c001004a 0x9432a8031061e 0xeac00080210036))) (q (q (w 0x4111801a8003 0x58413483568043 0x600d80010042 0xac00dc2650269) (w 0x18fc1aa80490572 0x2e9435b84170da6 0x1b4c34a80db028a 0x1d5c0fa80c08043)) (q (w 0x8ec418826103a6 0x1f6403c8c030472 0x524068801b0316 0x1dc436982cb14ea) (w 0x4ec01a84648037 0x640c3804506e6 0x6e2012c00101a2 0x13342c589291146))))) (q (q (q (q (w 0x16242c283b70936 0x120c1e2841d0fa2 0x261421780910226 0x9f40b58233046e) (w 0x8f419181d30406 0x20c419b8115064a 0x60c0bf80250eae 0x1e9c369878d054e)) (q (w 0x6400d80d90ee2 0x114000873d0042 0x29d43ec87b90292 0x8450c87d710b2) (w 0x6e00080450e7a 0x430582e7082d 0x168c2f3401b8036 0x4022801b0043))) (q (q (w 0x173c18384168037 0x167c2c2843f179a 0x1dc2016c01b0002 0x215c34a8355029e) (w 0x6c2cf802d0566 0x9d200dc0010da6 0x2f0c00d80450bce 0x544351402d8002)) (q (w 0x8f425340318dc2 0xfe44c1835708aa 0x1a04153846b0d3e 0x544349847d0d1a) (w 0xe62fa81610062 0xed422c89830db9 0xe436784270cfe 0x45ee85d30062)))) (q (q (q (w 0x450c802d0036 0x3ec22281048037 0x10fc2258102805b 0xb415e82b50b0a) (w 0x39c065402d8002 0xfe18388568073 0x1ca020c01b0291 0x10414a82b5052e)) (q (w 0xfa021c0450002 0xb201fc0010b3e 0x169415d806f178e 0x10c0c385850276) (w 0xfc32380d114ea 0x104010801b082e 0x1ca016c0450002 0xb4225841d004a))) (q (q (w 0x105c068803f0c8e 0x6c020802114ea 0xf92000c001008a 0x2094611401b84b6) (w 0x29d2010c2f308be 0x2a3a012c1610932 0x105a016c25304b2 0x97420b403f86ae)) (q (w 0xd44df403f807e 0xae407e40418126 0x13c05540438206 0x1e404780f8808b) (w 0x15e173890a809f 0x30f2030c2bb0bcd 0xd9c29040639712 0x24aa034c1f506d6)))))) (q (q (q (q (q (w 0x1bc2035caf907ae 0x2d72038c0e701d6 0x12dc16c82db039a 0x1fe1798c5c80fb) (w 0x21626a81cd166d 0x21e03c822f06d9 0x1f52044cbdd048d 0x6436f86a102a2)) (q (w 0x19dc429824e811b 0x55c0aa86a10efa 0x1b7c3ea808d02a2 0x25627585fe811b) (w 0x9545bb8ab11539 0xb9c3ba828d0796 0x199204bc1a50466 0x2fa412983b3133a))) (q (q (w 0x1e43ba81c516ba 0x6943b68233103e 0xb9c0fa80970ef6 0x290c0418a10812f) (w 0xcac173876b012e 0x113c43d408383ea 0x147c5f4827b0abe 0x694119885505ce)) (q (w 0x16c0488b77154e 0x136c043405b90fa 0xb9c02d86f0810f 0x12a02dc85501de) (w 0x6943b5805b03ee 0x156a02dcabb05ce 0x21e11e83fd010e 0x8cc56581cd1651)))) (q (q (q (w 0x25e0d282e70b2e 0x37454e821510e9 0x129414880970392 0x6941738775154a) (w 0x534332409780b6 0x28fc07680910d16 0xacc3968b330d92 0x1dd43b586a9051e)) (q (w 0x20c04b805b034a 0x21c3b6409985ce 0x954129877b0cca 0x81c173887d0132) (w 0x1cb2043c083012e 0x7dc06e828f01e2 0xb9c3ba8207010e 0x25c02d8083034a))) (q (q (w 0xc9c0f283ec810f 0x126c43d83850ede 0x1aa44b781cd0eda 0xacc0e981eb00f2) (w 0x21c2cb82330472 0x16c13e8097011a 0x6943ba80830e9a 0xfb202dc2e70e2e)) (q (w 0x16c3bc876d1542 0xb9c38b848f070a 0x20e02d84ab00f2 0x12ac24781a503a9) (w 0x21e173871700b6 0x25e364814d0d15 0x2cdc130866501da 0x374005872d010e))))) (q (q (q (q (w 0xa9404182390bda 0x16c25581a50eea 0x2b52041c2e70e2e 0x2d7403e8b15097e) (w 0x1dac04181e70652 0x12ac41f81a50eea 0x1f6173871700b6 0x20e173876b0515)) (q (w 0x7fc0bd80e511dd 0x25c332408785ce 0x16406e826105e6 0x1dd43b58085010e) (w 0x2ddc017896f0106 0x12ac247807d10aa 0xb9c38b81a500b6 0x37402c804a805f))) (q (q (w 0x6943ba876b05ea 0x12ac03e8b7712de 0xbc173871700b6 0x69402d8424805f) (w 0x199202cc2e70e2e 0x94c3bd876d05e2 0x21541598a9d0036 0x15403c80591486)) (q (w 0xe14017887d0466 0x6943ba84ab091e 0x4173805b0e2e 0x29544c083208037) (w 0xaec134827e805f 0x289a02ac35506ae 0x125c24a845509ce 0x1662c689190b7a)))) (q (q (q (w 0xd3450d8bdd1709 0x156401b834280b7 0x22c09682250d06 0x190c0e9811d0a46) (w 0x8f44528b050bce 0x1a1455f869f1562 0xd5c02d805700aa 0x14cc50d846b06aa)) (q (w 0x1a3c34c82b702c2 0xe8448540378d2a 0x60c173835506ae 0x6000808c80ab) (w 0xd5201fc03f02c1 0x12c402d8151161a 0x1904016405b82c2 0x1b1a016c25304b2))) (q (q (w 0x1f636486e31062 0xb32041c2bb02cd 0x21e1e482870442 0x12aa04bc5190dc1) (w 0x15b425440998ada 0x29e2b6883c8147 0xba2057c56d187d 0x15b44a740b18ada)) (q (w 0x11e023808c8167 0x2b02046c3b708d9 0x1acc5e740b59796 0x4da05bc4510726) (w 0x1b1205dc0bb024e 0x2f6343873d02a2 0x32639e81550d89 0x19840b287030e69)))))))) (q (q (q (q (q (w 0x305205ec0bd0192 0x3265068a1b1432 0x1e32057c0af0001 0x16dc53a40cb8c5a) (w 0x2400780ca81ab 0xa600980288197 0x4c0458489007a 0x35e20b8a750852)) (q (w 0x376133806d0159 0xf3c18183090021 0x2fc43180df8026 0x58403a80cd0262) (w 0x35c43080af08d6 0x1ae205fc00b0912 0x35e3e686d70296 0x1cbc1c1803d0159))) (q (q (w 0x33c06f40e584de 0x1dc067c0e501ce 0x26f206fc00b0026 0x442077c26f0a86) (w 0x17c07780d701be 0x2fc0a48861015e 0x1b4c067815a81bf 0x35c077807701be)) (q (w 0x52402f8861015e 0x2fe009800b017e 0x33e20380350209 0x3618183090019) (w 0x33c30c80df86a2 0x112067c4310872 0x1cbc1c180e5007a 0x1b34369815b019e)))) (q (q (q (w 0x3bc13780d7017e 0x52443080af00be 0x21240a58648808b 0xac401383d8819f) (w 0x33c004803501ca 0x11408880df00ee 0x218413780ef015e 0x2fc0a4805f01ae)) (q (w 0x21240aa80148013 0x101c4238006802b 0x1d409880d1002a 0x122405f812708d6) (w 0x2bc2e98009079a 0x341aa401590c2 0xed443080af002a 0x9c2308af6801b))) (q (q (w 0x2ac09780650c5a 0xf400480bf14f6 0x105a00aca75082e 0x64c311402788c2) (w 0x157c1d882cb071a 0xb74022cb0501b2 0x2ff408280fd017a 0x12454e80d1004e)) (q (w 0x55c00a826104da 0x29d420b803d01ba 0x3ac42440158012 0x4bc03280fd00eb) (w 0x3ac531810880ef 0x268c06880430262 0x1dc53d80a504da 0x5420b803d01ba))))) (q (q (q (q (w 0x32c1c18a750e5e 0x242438489017e 0x32c1c18461001a 0x121c05f800d082e) (w 0xe0a006c0090912 0x121c3668489004e 0x26a00ac00d0012 0x4bc0328ad3067e)) (q (w 0x112013c0ad0156 0x10c58d80bd00f6 0x984579804917fa 0x3742ae8015004e) (w 0x29d420b872f007a 0x1b341c186d3017e 0x242438489001a 0x5650c8afa8013))) (q (q (w 0x37c1a884070c31 0x21841da80af002a 0x218c05f800d0012 0x3624c8a8e8013) (w 0x18fc06a88530a66 0xd6c0d540158d86 0x19fc5d486e0804f 0x641aa8b0d0cd2)) (q (w 0x11610d84770962 0x5203bc5170109 0x292200ac009008a 0xe001800f149a) (w 0xe00182a91399 0xa013c2e7004d 0x104c348400385ce 0x1a7c1fc89ae808b)))) (q (q (q (w 0x6434884db06ae 0x544013838d09ae 0x24b400b8044804f 0xe5408a8471004e) (w 0x1a5404586930a66 0x1a2400484170222 0xdac23b86810d2e 0x21c0a14017896a)) (q (w 0x1d5c08a85330092 0x652013c4170f72 0xaec0c58a5d00ee 0x268c1658089160a) (w 0xd540e282dd0162 0x544013805506ae 0x2f4431800901b6 0x105c17385330092))) (q (q (w 0x121c00b8002804f 0x64434e88630912 0xdc3448693050e 0xb9c2998049017a) (w 0xe0138111082e 0x74c00180a30a41 0x6441e483b30d3a 0x1a241438115125a)) (w 0x11dc0138693006e 0xb9c2998049017a 0x3882e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,114),(1,1139532211961094175),(3,1026919682631073927),(4,16980517085),(6,7121253956603625021470),(8,1026919682631073939),(10,1139532214712410142),(12,1425561),(13,127005874454574),(15,96218610016391),(16,7158160958848662446218),(17,12282306713),(18,11745435792),(20,8412634118257470759048),(21,6442835983),(22,7084360469555918807137),(23,435807788576083382161075789874),(24,136349643374689),(28,7748434236364347834515),(31,1433752),(32,53199193202678539496857735),(33,972877035583225992),(35,1139542662825025650),(36,1425454),(37,58639654561377445085495434),(38,864793943195304033),(39,792726998207422479),(40,1597632),(43,136352395329688),(44,2535600816706752579986630627459106),(45,136902150914145),(47,1278096),(48,139102986379445),(49,68915671624572380950765718),(51,120959165218956),(52,129205704024239),(53,1121528813870227632),(56,864775251229229120),(57,990894183140196498),(58,689133765914607712),(62,9298023806536409022494),(63,6752323568832181616776),(65,1139542662825058485),(69,9335079443521531822237),(70,34760565327023362839756826),(74,76171514199766513923522731),(75,1116976276981882910),(76,15705333875),(81,15436898419),(83,623997044324473769616368926835),(88,842274847359058035),(89,842273197957398643),(90,1139516821147656367),(91,72846267106948294215123078),(92,11879702701),(93,990894183140130954),(94,1490998),(96,1135039063196958762),(97,3948013104425213583391),(100,8412584595154445475985),(101,13087801490),(106,1482896),(112,1085489020795371696),(113,14462490561363849658374),(116,16912449601),(135,12886179937),(143,105565599309882),(164,1573020),(176,1245328),(199,16644571256),(235,7158178969948368552070),(239,481939041164943371),(246,544999332492271641),(258,131948912320577),(282,1135013219238289532),(288,132505983885488),(291,125357279051947),(299,37887480772766443021092091777892057224),(312,96768768565387),(316,571986937951972009837962944657),(332,105565397712943),(371,1581239),(374,98417766785050),(414,7674638264415126954119),(457,126457260597382),(467,864787895008985224),(476,486447589735653418),(479,977343248056680527),(484,517946396431958042),(487,564567458592812495182448738452),(488,842259451914379404),(494,355825057190502431),(516,1116992773347344434),(523,1573016),(527,1053968764360220768),(531,16912195614),(532,1876160),(535,1040428282691068039),(542,73752592536779443454320793),(555,1135039063197065312),(559,100617461899411),(565,16174817425),(575,58337017233056073467568159),(578,1499292),(588,106114617516185),(590,4243233078744281899050),(636,1135012667535925279),(680,864741160529649691),(732,1053895095537590298),(759,14499438098204019736582),(763,1058442681200550027),(766,12886147169),(772,824258249557745814),(776,102816082534539),(780,80273610948638),(783,1572942),(790,864771402066083937),(799,12953444497),(830,58034896359533268515733601),(852,1026919683100868776),(920,1121521666105114818),(923,12885696602),(931,15705047146),(1027,508960089509019718),(1032,1026940025743884441),(1060,80273610948704),(1063,1040432131049119914),(1065,12953444525),(1066,1040432131183337622),(1068,1116998272918749241),(1078,1058448728581857446),(1102,1116998273120780461),(1106,102816753819802),(1112,1135043453391888414),(1118,544999333096251417),(1123,1058448728581857422),(1124,837732759052410931),(1133,517946946456313882),(1151,71333707672649395509747776),(1171,508960089509019662),(1174,414381198463688735),(1180,563003285842771994),(1206,1121530463808970968),(1216,96768767647783),(1217,508960090381549647),(1226,16980475997),(1227,102816485163155),(1233,98967590600800),(1261,563016481593065532),(1291,129207784259722),(1292,12953493657),(1293,12953428113),(1302,12550750355),(1305,96218677100583),(1321,129206173646957),(1329,842259452384034912),(1338,1573008),(1339,1026919682631098536),(1350,8412526042313250930856),(1351,98967590600734),(1352,873801143859667114),(1353,873801143859667117),(1367,102816082665626),(1372,109406709170190),(1395,74962256293718159898493070),(1399,544997684567400496),(1403,7969898747490334834833),(1406,96768768688143),(1410,139104060121269),(1459,1058452577610760367),(1471,517946396499173398),(1477,102816082665619),(1509,16174817455),(1531,995345550394482719),(1566,68915671624570731414888598)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1968181 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x105c00180150da5 0x74c51982c68007 0xa1c46d83c90692 0x5e143802e802b) (w 0x2d9a00dc2990035 0x6434c402780d2 0x10a454781510c7e 0xbe0c381850302)) (q (w 0xbc33881550dad 0xde1c1802f8f9a 0x42022c02f1021 0xbc0034011805e) (w 0x15601780a6800f 0x22a034c02f0e61 0xbc3544077805e 0x2160178a8c80f7))) (q (q (w 0x29da043c02f1879 0xbc12b4089805e 0x26e01782468117 0x18a052c02f079d) (w 0xbc0644063805e 0xa60178028814f 0xc2c017c8531345 0x2322055c355060a)) (q (w 0xb9c39e8047016a 0x8cc12e8160808f 0x2bbc57387ce815b 0x1f5c3e9823d045a) (w 0x74c288849b06ae 0x62c0238457015a 0x1a5406d84090596 0x1f44369873d0606)))) (q (q (q (w 0xbc16e80ab05ce 0xbc0e28356805f 0x32017cbcb06aa 0xfb2006c8531432) (w 0xd7428a81d315fa 0xf9a023c36306be 0xd7c1ae83ed013a 0x11e02382610cce)) (q (w 0xd7c1ae83dd0d95 0x11e3c180470092 0x17a423b846f0f0d 0x2761b0835f0a6e) (w 0xd7c3c381151271 0x11c3c9809d0f42 0x9840aa8666813b 0x1e4c04e874f004e))) (q (q (w 0x1c62013c78b008e 0xd743c1802707ba 0x1e2a013c6cb06be 0xd7c1ae8783100e) (w 0x4c2013c0270f2e 0x2da023c05d00a6 0x22f4362405381c2 0x1b2400182e71162)) (q (w 0xe370867f02c6 0x2abc0eb899700f5 0x17ba02ec32d065e 0x9c02c407b804e) (w 0x166102877a804f 0x1e0200dc2e70035 0x55c33d86a5046a 0x1f64371815502a2))))) (q (q (q (q (w 0x2ae1dd81de813b 0x1b8a056c0930cf9 0xc0407f40af89f2 0x63c05e846301da) (w 0x34c00089db11b6 0x2bc23e810f0bfa 0x4fc1f540b5823e 0xb7400d80bd16fe)) (q (w 0x114407f83850726 0x4073845d0836 0x47c05a83370d92 0x43c2fe80d306f2) (w 0x2d600280af07f2 0x10b400882930071 0x4741e8813500da 0x43c2fe80d314ea))) (q (q (w 0x2d419b85508073 0x1cdc0578039023e 0xf244c082c68073 0x98405e80af850e) (w 0xe4c16e80190036 0x106c228800101fe 0x1453a80e708ba 0xde439b86c9022a)) (q (w 0x6e08785fd01a6 0x2a419e80650c59 0x29d4056810f0bfa 0xb9c028804a816f) (w 0x17a4213404b817a 0x1a44b6405188ee 0x1ec071406980d6 0x1ee083899680d7)))) (q (q (q (w 0x17a442c80950181 0x16e40468477058e 0x74c3e883b90a46 0x268c03d873d0f72) (w 0x107c217819b1092 0xbc3e883b70a2a 0x74c0f381f30316 0x13c11c88c70cde)) (q (w 0xbe3dc80790102 0x1760cd81a700b9 0x1f4426c83b71571 0x1e3402e886d0132) (w 0x454452875680bb 0xac0a18355020e 0x97413480491346 0x2f406d83570da6))) (q (q (w 0x1a540b082e71436 0x2ba015c6d3082e 0x1b4c08a88db0692 0xac1ab87710032) (w 0x17203cc0010f72 0xbc28a841f04f2 0x2d9c0e98747076e 0x1e9c369878d1522)) (q (w 0x43dc802b0032 0x1e43ab8a750292 0x1aa017c2bf06ae 0x13c0a183ed003a) (w 0x107c24e80ab03a6 0xedc08a86fd0f9e 0x213c1768854803b 0x30c20a801c809f)))))) (q (q (q (q (q (w 0x1cf417386d30e8e 0x840f589a2803b 0x28c00e85f7142e 0x3d43d3878d009e) (w 0x29d4000802b0032 0x1ee408a873d05ce 0x2a4c031401d8da6 0x3b4011801d0eae)) (q (w 0x643c6802f0e7a 0x3a200ec7b90056 0xf41918077066e 0x1fc08a827d00e6) (w 0x1d5c22f860901a2 0x29d412980871346 0x121407680230ee2 0x64369878d05ce))) (q (q (w 0x8e00e87b90056 0x10c05d846100ed 0x28404f80910fb2 0x1dc40a48015066e) (w 0x643c680d504ba 0x236c18e801d0056 0x1ee408a8023017a 0x92017c0010da6)) (q (w 0xd245bf402584b2 0x2f446d802f01b2 0x35412e87710046 0x6405c80251346) (w 0x45400e80010056 0x1d2017c6d30f72 0x8ac019404f81ce 0x3ec02180b10886)))) (q (q (q (w 0x3440118093006a 0xbc3ab8611009e 0x268c06a825d0292 0x7400c80b9004a) (w 0x8e00087b90056 0x8c53189971091 0x52401787570c22 0x944d180d504ba)) (q (w 0xac00c801d0172 0x134196401d8f72 0x8e0028a190526 0x3341e8806f0051) (w 0x2240a48a750076 0x28b45c580230136 0x1a011c019003a 0x18b4016801f0082))) (q (q (w 0x1e00c814914ea 0x1c173809b0165 0x1bc11583a6803f 0x2c422180450066) (w 0xd401080fb0086 0x18b406580d101d6 0x35450c80ad0292 0x6400e8001003e)) (q (w 0x29c02f401f8046 0x6400f86110292 0x2e423f800c803f 0x3624c835704ba) (w 0x8e07580350085 0x3fc16e8b0500f9 0x114c011861901ce 0x156429180511306))))) (q (q (q (q (w 0xb4068823d003e 0x98402c83f90292 0x64006861f14ea 0xefc07f4025803a) (w 0x5436280ed05e6 0x1cc0988477020e 0x9400580650122 0x7c08f80010d92)) (q (w 0x1640a4802d01a2 0x3430f8a7504c2 0x2fda00ac01d0032 0x2c023807311fe) (w 0x24b44ca809c804b 0xf240e988ff1272 0x148c0128021017a 0x55c08a876b0ab2))) (q (q (w 0x16406883f9002a 0x411e8261005a 0x29d40a4861f0e6e 0x7400c800d023e) (w 0x11407f4015803e 0x2ec04e806f00c2 0x1cdc00f847708fa 0x1dac0a480d114ea)) (q (w 0x7400c800d00e2 0xaec21e8036804b 0x31c02280ff15ee 0x1cc09a806f0057) (w 0x34453a801f0176 0x34038876b0292 0x162016c01d0032 0x6e08f80390036)))) (q (q (q (w 0xdc120802700b1 0x63c04e83230036 0x18b416e830700ee 0x187c01180ff15ee) (w 0xa9c0bf801514ea 0x1cdc08a814901a2 0x2f414380710dde 0x47c000876b0042)) (q (w 0xb400f8019001a 0x16200dc01d02ae 0x6c22980e11306 0x55c3b58025005a) (w 0x7400c800d0c3e 0x276c0c7401b802a 0x10dc073805300d2 0x122c19b86190836))) (q (q (w 0x384120809d0046 0x47c53a80010012 0x1b243668015003e 0x7400c800d0036) (w 0xd2c03e400988ee 0x2bdc16e8077002e 0x8c30c80e701fe 0x2402c898308a6)) (q (w 0x47c53a861f08ee 0x5240688015003e 0x2f400e800d0d92 0x6c00c86cd0042) (w 0x39c01540098002 0x2ec039813500de 0x34400d86cd0012 0x3453a8149003e))))))) (q (q (q (q (w 0xa2004c01d0032 0x1b403780850076 0x1c00a8a750292 0x7400c800d0012) (w 0x215402a889c802f 0x114405a839300b2 0x4022848b014a 0x41c002861f0e6e)) (q (w 0x4409880c5018e 0x22c01e80770076 0x29d4066801501ce 0x4c00f80170176) (w 0x340a48009000e 0x12a002c01d0032 0x2a40e982310792 0x141ed83d50432))) (q (q (w 0x41c062803b0022 0x5c09880bb0116 0x1c00980e7019a 0x29d40a480010012) (w 0x7400c800d023e 0xda002c015003e 0x19c1ea803d01a6 0x9c405b83a70262)) (q (w 0x3c00580650122 0x52453a8015000a 0x1600c801d001a 0x294c0414007807e) (w 0x74c2ac83b3013a 0x8941fc8927004e 0x8f434f82dd054e 0xd5c235835500ae)))) (q (q (w 0x5840038049011e 0x105c02d80310002 0x740a886810d22 0x179c4584007800a) (w 0x25c0f680030b16 0x2f401880070cfe 0x1420b805b05ce 0x1003a)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h16 h31 h55 h59 h61 h64 h94 h95 h107 h111 h123 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u107 Z2414 107) 111) 127)
  have u109 := (R u127 (R u111 (R u107 Z2420 107) 111) 127)
  have u103 := (R u127 (R u111 (R u107 Z2425 107) 111) 127)
  have u79 := (R u127 (R u111 (R u107 Z2427 107) 111) 127)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s1968181 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4163,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1076,Z2028,Z3491⟩,⟨Z309,Z1239,Z2335,Z3920⟩,⟨Z615,Z1430,Z2695,Z4006⟩,⟨(R u82 Z909 82),(R u98 Z1742 98),(R (R Z2959 u123 123) u125 125),Z4078⟩⟩,⟨⟨(R u65 Z116 65),Z1141,(R u34 Z2119 34),Z3637⟩,⟨Z385,Z1282,Z2512,Z3937⟩,⟨(R (R Z666 u79 79) u109 109),(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R Z2752 u119 119) u125 125),(R Z4025 u112 112)⟩,⟨Z953,(R u98 Z1827 98),Z2997,Z4101⟩⟩,⟨⟨(R Z190 u66 66),Z1187,(R u107 Z2200 107),Z3810⟩,⟨(R u65 Z446 65),Z1343,Z2598,(R Z3962 u79 79)⟩,⟨Z735,Z1515,Z2789,Z4044⟩,⟨(R u82 Z999 82),(R (R Z1900 u103 103) u109 109),(R (R (R Z3096 u59 59) u64 64) u188 188),(R Z4128 u109 109)⟩⟩,⟨⟨(R u65 Z239 65),Z1218,(R u107 Z2258 107),Z3901⟩,⟨(R Z534 u43 43),Z1398,Z2655,(R Z3979 u79 79)⟩,⟨(R u16 Z795 16),(R u34 (R u1 Z1668 1) 34),Z2901,Z4061⟩,⟨Z1044,Z1955,Z3220,Z4145⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u18 Z1087 18),(R (R Z2058 u103 103) u112 112),Z3500⟩,⟨Z317,Z1251,Z2375,Z3924⟩,⟨Z622,Z1437,Z2700,Z4010⟩,⟨(R u82 (R Z916 u66 66) 82),Z1765,(R (R Z2964 u123 123) u125 125),(R Z4084 u109 109)⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1155 u31 31) u55 55) u151 151),(R u34 Z2131 34),Z3649⟩,⟨(R Z403 u80 80),(R u18 Z1293 18),Z2538,Z3942⟩,⟨Z671,Z1490,Z2761,Z4029⟩,⟨Z963,(R u98 Z1838 98),Z3004,(R Z4106 u103 103)⟩⟩,⟨⟨(R u1 Z206 1),Z1197,(R u111 (R u107 Z2207 107) 111),Z3823⟩,⟨(R u65 Z452 65),(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R (R Z2620 u55 55) u59 59) u179 179),(R Z3966 u79 79)⟩,⟨(R u16 Z780 16),(R u16 Z1618 16),Z2799,Z4048⟩,⟨(R u82 Z1009 82),(R u34 Z1917 34),Z3117,(R Z4132 u109 109)⟩⟩,⟨⟨Z281,Z1225,(R Z2275 u112 112),Z3905⟩,⟨Z546,Z1403,Z2670,Z3984⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 (R u65 Z1694 65) 98),(R (R Z2910 u119 119) u128 128),Z4065⟩,⟨Z1052,(R (R (R Z1982 u47 47) u55 55) u167 167),(R (R (R Z3227 u94 94) u125 125) u128 128),Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1109 82),Z2064,Z3550⟩,⟨Z329,Z1265,(R (R Z2379 u109 109) u112 112),(R Z3928 u103 103)⟩,⟨Z632,Z1441,(R (R (R Z2722 u55 55) u61 61) u181 181),Z4016⟩,⟨Z934,(R u107 Z1792 107),Z2977,Z4092⟩⟩,⟨⟨(R u65 Z130 65),Z1167,(R u98 Z2154 98),Z3703⟩,⟨(R u1 Z417 1),(R u18 Z1306 18),(R u34 (R u18 Z2560 18) 34),Z3948⟩,⟨(R (R Z718 u80 80) u94 94),(R (R Z1499 u95 95) u125 125),Z2776,Z4033⟩,⟨Z967,Z1850,Z3017,(R Z4110 u103 103)⟩⟩,⟨⟨(R u65 Z225 65),Z1210,(R (R u107 Z2220 107) u123 123),Z3854⟩,⟨Z497,Z1370,Z2636,(R (R Z3971 u79 79) u109 109)⟩,⟨(R u16 Z784 16),(R (R (R Z1653 u80 80) u94 94) u95 95),Z2859,Z4052⟩,⟨Z1021,(R u98 Z1937 98),(R (R Z3122 u123 123) u128 128),(R Z4136 u112 112)⟩⟩,⟨⟨Z289,Z1229,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3911⟩,⟨(R u107 Z558 107),Z1421,Z2681,Z3988⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1730 98),Z2932,(R Z4070 u112 112)⟩,⟨Z1059,Z2013,Z3321,Z4154⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1126 u94 94),(R u107 Z2093 107),Z3613⟩,⟨(R (R Z351 u79 79) u103 103),Z1273,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3933⟩,⟨Z638,Z1445,Z2736,Z4020⟩,⟨Z949,(R u34 Z1801 34),Z2991,Z4096⟩⟩,⟨⟨Z175,(R (R Z1180 u95 95) u119 119),(R u98 Z2161 98),Z3773⟩,⟨(R u1 Z426 1),(R u82 Z1328 82),(R u98 (R u82 Z2586 82) 98),Z3954⟩,⟨(R Z722 u94 94),Z1507,Z2782,(R Z4038 u103 103)⟩,⟨(R u18 Z983 18),Z1867,Z3087,(R (R Z4124 u109 109) u112 112)⟩⟩,⟨⟨(R u65 Z232 65),Z1214,Z2242,Z3896⟩,⟨Z512,(R (R Z1392 u95 95) u123 123),(R (R Z2646 u119 119) u123 123),(R Z3975 u79 79)⟩,⟨(R u16 Z789 16),(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R Z2883 u55 55) u64 64) u184 184),Z4057⟩,⟨Z1037,(R u98 Z1944 98),(R (R (R Z3198 u61 61) u64 64) u190 190),(R Z4140 u112 112)⟩⟩,⟨⟨Z300,Z1233,Z2330,Z3916⟩,⟨(R u16 Z572 16),Z1426,Z2691,(R Z3997 u109 109)⟩,⟨(R u82 Z901 82),(R u98 Z1736 98),Z2946,Z4074⟩,⟨Z1069,Z2019,Z3422,Z4158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4164,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1077 18),Z2031,Z3493⟩,⟨Z310,Z1242,Z2337,Z3921⟩,⟨(R Z616 u80 80),Z1432,Z2696,Z4007⟩,⟨(R u82 Z910 82),(R u98 (R Z1745 u66 66) 98),(R (R Z2960 u123 123) u125 125),(R Z4079 u103 103)⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1151 u31 31) u55 55) u151 151),(R u34 Z2122 34),Z3639⟩,⟨(R Z400 u80 80),Z1285,Z2513,Z3938⟩,⟨(R (R Z667 u79 79) u109 109),(R (R (R Z1470 u31 31) u61 61) u157 157),Z2753,Z4026⟩,⟨Z960,(R u98 Z1828 98),Z2998,Z4102⟩⟩,⟨⟨(R Z191 u66 66),Z1190,(R u111 (R u107 Z2201 107) 111),Z3813⟩,⟨(R u65 Z447 65),Z1349,Z2604,(R Z3963 u79 79)⟩,⟨(R (R (R Z750 u31 31) u47 47) u143 143),Z1525,Z2793,Z4045⟩,⟨(R u82 Z1000 82),(R (R Z1904 u103 103) u109 109),Z3111,(R Z4129 u109 109)⟩⟩,⟨⟨Z244,Z1222,(R u107 Z2259 107),Z3902⟩,⟨(R Z536 u43 43),Z1399,Z2656,(R Z3980 u79 79)⟩,⟨(R u16 Z796 16),(R u34 (R u1 Z1669 1) 34),(R (R Z2906 u119 119) u128 128),Z4062⟩,⟨Z1046,Z1959,(R (R Z3224 u125 125) u128 128),Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1089 18),(R (R Z2059 u103 103) u112 112),Z3524⟩,⟨Z318,Z1260,(R (R Z2376 u109 109) u112 112),Z3925⟩,⟨Z628,Z1438,Z2707,Z4011⟩,⟨Z917,(R Z1770 u43 43),Z2965,(R Z4085 u112 112)⟩⟩,⟨⟨(R u65 Z127 65),Z1156,(R u98 Z2145 98),Z3651⟩,⟨(R Z404 u80 80),(R u18 Z1297 18),Z2539,Z3943⟩,⟨Z704,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2762,Z4030⟩,⟨Z964,(R u98 Z1839 98),Z3013,(R Z4107 u103 103)⟩⟩,⟨⟨(R u1 Z207 1),Z1200,(R u111 (R u107 Z2209 107) 111),Z3847⟩,⟨Z455,(R (R (R Z1366 u31 31) u59 59) u155 155),Z2623,(R Z3967 u79 79)⟩,⟨(R u16 Z781 16),(R u16 Z1620 16),Z2802,Z4049⟩,⟨(R u82 Z1010 82),(R u34 Z1922 34),(R (R Z3118 u123 123) u128 128),(R Z4133 u112 112)⟩⟩,⟨⟨Z283,Z1226,Z2281,(R Z3906 u103 103)⟩,⟨(R u107 Z547 107),Z1404,Z2678,Z3985⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 (R u65 Z1695 65) 98),(R Z2911 u128 128),Z4066⟩,⟨Z1053,(R (R (R Z1983 u47 47) u55 55) u167 167),Z3317,Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u82 Z1114 82),Z2070,Z3551⟩,⟨Z332,Z1267,Z2446,(R Z3930 u109 109)⟩,⟨Z633,Z1442,(R (R (R Z2724 u55 55) u61 61) u181 181),Z4017⟩,⟨Z935,(R Z1795 u103 103),Z2978,Z4093⟩⟩,⟨⟨Z139,(R (R Z1177 u95 95) u119 119),(R u98 Z2157 98),Z3706⟩,⟨(R u1 Z421 1),(R u82 Z1316 82),(R u34 (R u18 Z2561 18) 34),(R Z3949 u103 103)⟩,⟨(R Z719 u80 80),Z1501,Z2778,Z4034⟩,⟨(R u18 Z971 18),Z1852,Z3071,(R Z4111 u103 103)⟩⟩,⟨⟨(R u65 Z226 65),Z1211,Z2223,Z3866⟩,⟨Z498,Z1381,(R (R Z2641 u119 119) u123 123),(R (R Z3972 u79 79) u112 112)⟩,⟨(R u16 Z785 16),(R (R (R Z1654 u94 94) u95 95) u128 128),Z2872,(R Z4053 u103 103)⟩,⟨Z1023,(R u98 Z1938 98),Z3177,(R Z4137 u112 112)⟩⟩,⟨⟨Z293,Z1230,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3913⟩,⟨(R Z559 u79 79),Z1423,Z2682,Z3992⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1731 98),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4071⟩,⟨Z1063,Z2014,Z3325,Z4155⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1129,(R u107 Z2094 107),Z3632⟩,⟨(R (R Z352 u79 79) u103 103),Z1274,Z2488,Z3934⟩,⟨Z639,Z1446,(R (R Z2747 u119 119) u125 125),Z4021⟩,⟨Z950,(R u34 Z1802 34),Z2992,Z4097⟩⟩,⟨⟨Z184,(R (R Z1181 u95 95) u119 119),(R u98 Z2163 98),Z3774⟩,⟨(R u65 Z437 65),(R u82 Z1329 82),(R u98 (R u82 Z2587 82) 98),Z3956⟩,⟨(R (R Z723 u80 80) u94 94),Z1509,Z2783,(R Z4040 u109 109)⟩,⟨(R u18 Z985 18),Z1868,(R (R (R Z3092 u59 59) u64 64) u188 188),(R Z4125 u109 109)⟩⟩,⟨⟨(R u65 Z233 65),Z1215,(R u107 Z2252 107),(R Z3897 u79 79)⟩,⟨Z518,(R (R Z1393 u95 95) u123 123),Z2647,(R Z3976 u79 79)⟩,⟨(R u16 Z790 16),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z2884 u55 55) u64 64) u184 184),Z4058⟩,⟨Z1038,(R u98 Z1948 98),(R (R (R Z3199 u61 61) u64 64) u190 190),Z4142⟩⟩,⟨⟨Z304,Z1234,Z2331,Z3917⟩,⟨(R Z612 u80 80),Z1427,Z2692,(R Z3998 u109 109)⟩,⟨(R u82 Z902 82),(R u98 Z1737 98),Z2947,Z4075⟩,⟨Z1070,Z2020,Z3424,Z4159⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4166,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1081 18),Z2053,Z3495⟩,⟨Z314,Z1247,Z2339,Z3922⟩,⟨(R Z617 u80 80),Z1433,Z2697,Z4008⟩,⟨(R u82 Z912 82),Z1746,(R (R Z2961 u123 123) u125 125),(R Z4080 u103 103)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1153 u31 31) u55 55) u151 151),(R u34 Z2125 34),Z3641⟩,⟨(R Z401 u80 80),Z1286,Z2525,Z3939⟩,⟨(R (R Z668 u79 79) u109 109),(R (R (R Z1471 u31 31) u61 61) u157 157),Z2755,Z4027⟩,⟨Z961,(R u98 Z1836 98),Z3001,(R (R Z4104 u103 103) u109 109)⟩⟩,⟨⟨Z194,Z1191,(R u111 (R u107 Z2203 107) 111),Z3816⟩,⟨(R u65 Z449 65),Z1355,(R (R (R Z2615 u55 55) u59 59) u179 179),(R Z3964 u79 79)⟩,⟨(R u16 Z778 16),Z1606,Z2794,Z4046⟩,⟨(R u82 Z1007 82),Z1905,Z3112,(R Z4130 u109 109)⟩⟩,⟨⟨Z275,Z1223,Z2265,Z3903⟩,⟨Z541,Z1400,Z2664,Z3981⟩,⟨(R u16 Z797 16),(R u98 (R u65 Z1689 65) 98),(R (R Z2907 u119 119) u128 128),Z4063⟩,⟨Z1048,Z1971,(R (R (R Z3225 u94 94) u125 125) u128 128),Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1103 82),(R (R Z2061 u103 103) u112 112),Z3525⟩,⟨Z319,Z1262,(R (R Z2377 u109 109) u112 112),Z3926⟩,⟨Z630,Z1439,Z2710,Z4012⟩,⟨Z922,(R u107 Z1780 107),Z2966,(R Z4086 u112 112)⟩⟩,⟨⟨(R u65 Z128 65),Z1158,(R u98 Z2148 98),Z3668⟩,⟨(R Z405 u80 80),(R u18 Z1299 18),(R u34 (R u18 Z2551 18) 34),Z3945⟩,⟨Z706,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2767,Z4031⟩,⟨Z965,(R u98 Z1840 98),Z3015,(R Z4108 u103 103)⟩⟩,⟨⟨(R u1 Z211 1),Z1202,(R u107 Z2211 107),Z3848⟩,⟨Z486,(R (R (R Z1367 u31 31) u59 59) u155 155),Z2624,(R Z3968 u79 79)⟩,⟨(R u16 Z782 16),(R u16 Z1623 16),Z2804,Z4050⟩,⟨(R u82 Z1011 82),(R u98 Z1932 98),(R (R Z3119 u123 123) u128 128),(R Z4134 u112 112)⟩⟩,⟨⟨Z287,Z1227,Z2294,(R Z3908 u109 109)⟩,⟨(R u107 Z548 107),Z1412,Z2679,Z3986⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1719 34),Z2912,(R Z4067 u103 103)⟩,⟨Z1057,(R (R (R Z1984 u47 47) u55 55) u167 167),Z3318,Z4152⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u82 Z1115 82),Z2083,Z3560⟩,⟨(R (R Z348 u79 79) u103 103),Z1268,(R u16 Z2448 16),(R Z3931 u112 112)⟩,⟨Z634,Z1443,(R (R (R Z2726 u55 55) u61 61) u181 181),Z4018⟩,⟨Z938,Z1799,Z2989,Z4094⟩⟩,⟨⟨Z172,(R Z1178 u119 119),(R u98 Z2158 98),Z3756⟩,⟨(R u1 Z423 1),(R u82 Z1322 82),(R u98 (R u82 Z2577 82) 98),(R Z3951 u109 109)⟩,⟨(R (R Z720 u80 80) u94 94),Z1502,Z2779,Z4035⟩,⟨(R u18 Z974 18),Z1854,Z3085,(R Z4112 u103 103)⟩⟩,⟨⟨(R u65 Z227 65),Z1212,Z2235,Z3868⟩,⟨(R Z509 u66 66),(R (R Z1389 u95 95) u123 123),(R (R Z2642 u119 119) u123 123),(R Z3973 u79 79)⟩,⟨(R u16 Z786 16),(R (R (R (R Z1655 u80 80) u94 94) u95 95) u128 128),(R (R (R Z2880 u55 55) u64 64) u184 184),(R Z4055 u109 109)⟩,⟨Z1025,(R u98 Z1942 98),Z3194,(R Z4138 u112 112)⟩⟩,⟨⟨(R Z296 u66 66),Z1231,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3914⟩,⟨Z565,Z1424,Z2683,(R Z3993 u103 103)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1732 98),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4072⟩,⟨Z1064,Z2016,Z3327,Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1130,(R u107 Z2106 107),Z3633⟩,⟨(R u16 Z362 16),Z1277,Z2499,Z3935⟩,⟨Z650,Z1447,(R (R Z2748 u119 119) u125 125),(R Z4022 u103 103)⟩,⟨Z951,(R u34 Z1813 34),Z2994,Z4098⟩⟩,⟨⟨Z185,Z1182,Z2166,Z3794⟩,⟨(R u65 Z440 65),(R u82 Z1334 82),Z2594,Z3957⟩,⟨(R u16 Z726 16),Z1510,Z2787,(R Z4041 u112 112)⟩,⟨(R u82 Z997 82),Z1877,(R (R (R Z3093 u59 59) u64 64) u188 188),(R Z4126 u109 109)⟩⟩,⟨⟨(R u65 Z237 65),Z1216,(R u107 Z2253 107),Z3899⟩,⟨Z524,Z1394,Z2652,(R Z3977 u79 79)⟩,⟨(R u16 Z792 16),(R u34 (R u1 Z1663 1) 34),Z2897,Z4059⟩,⟨Z1039,(R u98 Z1949 98),(R (R (R Z3200 u61 61) u64 64) u190 190),Z4143⟩⟩,⟨⟨Z307,Z1235,Z2332,Z3918⟩,⟨(R Z613 u80 80),Z1428,Z2693,(R Z3999 u112 112)⟩,⟨(R u82 Z906 82),(R u98 Z1739 98),Z2948,Z4076⟩,⟨Z1072,Z2021,Z3445,Z4160⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u18 Z1083 18),Z2056,Z3496⟩,⟨Z316,Z1248,Z2374,Z3923⟩,⟨Z618,Z1436,Z2699,Z4009⟩,⟨(R u82 Z914 82),Z1752,(R Z2963 u125 125),(R Z4083 u109 109)⟩⟩,⟨⟨(R u65 Z125 65),(R (R (R Z1154 u31 31) u55 55) u151 151),(R u34 Z2128 34),Z3644⟩,⟨Z402,Z1288,Z2537,(R Z3940 u79 79)⟩,⟨(R (R Z670 u79 79) u109 109),(R (R (R Z1473 u31 31) u61 61) u157 157),Z2756,Z4028⟩,⟨Z962,(R u98 Z1837 98),Z3003,(R (R Z4105 u103 103) u112 112)⟩⟩,⟨⟨(R u1 Z205 1),Z1192,(R u107 Z2205 107),Z3817⟩,⟨(R u65 Z450 65),(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R (R Z2616 u55 55) u59 59) u179 179),(R Z3965 u79 79)⟩,⟨(R u16 Z779 16),Z1617,Z2795,Z4047⟩,⟨(R u82 Z1008 82),(R u34 Z1906 34),Z3113,(R Z4131 u109 109)⟩⟩,⟨⟨Z276,Z1224,Z2269,Z3904⟩,⟨(R u107 Z542 107),Z1401,Z2665,Z3982⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 (R u65 Z1692 65) 98),(R (R Z2909 u119 119) u128 128),Z4064⟩,⟨Z1051,(R (R (R Z1979 u47 47) u55 55) u167 167),(R (R (R Z3226 u94 94) u125 125) u128 128),Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u82 Z1108 82),(R (R Z2062 u103 103) u112 112),Z3546⟩,⟨Z320,Z1264,(R (R Z2378 u109 109) u112 112),Z3927⟩,⟨Z631,Z1440,(R (R (R Z2721 u55 55) u61 61) u181 181),Z4014⟩,⟨Z926,(R u107 Z1781 107),Z2969,Z4090⟩⟩,⟨⟨(R u65 Z129 65),Z1161,(R u98 Z2151 98),Z3697⟩,⟨Z406,(R u18 Z1303 18),(R u34 (R u18 Z2557 18) 34),Z3946⟩,⟨Z715,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2768,Z4032⟩,⟨Z966,(R u98 Z1841 98),Z3016,(R Z4109 u103 103)⟩⟩,⟨⟨(R u65 Z221 65),Z1203,(R u111 (R u107 Z2214 107) 111),Z3849⟩,⟨Z489,Z1369,Z2630,(R (R Z3969 u79 79) u103 103)⟩,⟨(R u16 Z783 16),(R (R (R Z1628 u31 31) u64 64) u160 160),Z2805,Z4051⟩,⟨(R u82 Z1012 82),(R u98 Z1936 98),(R (R Z3120 u123 123) u128 128),(R Z4135 u112 112)⟩⟩,⟨⟨Z288,Z1228,(R (R (R Z2297 u47 47) u61 61) u173 173),(R Z3909 u112 112)⟩,⟨(R u107 Z554 107),Z1413,Z2680,Z3987⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R Z1729 u2 2) 34),Z2920,(R Z4069 u109 109)⟩,⟨Z1058,Z2011,Z3319,Z4153⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1121 82),(R Z2088 u43 43),Z3602⟩,⟨(R (R Z350 u79 79) u103 103),Z1271,(R u16 Z2453 16),Z3932⟩,⟨Z637,Z1444,Z2733,Z4019⟩,⟨Z948,(R u34 Z1800 34),Z2990,Z4095⟩⟩,⟨⟨Z174,(R (R Z1179 u95 95) u119 119),(R u98 Z2160 98),Z3765⟩,⟨(R u1 Z424 1),(R u82 Z1323 82),(R u98 (R u82 Z2583 82) 98),(R Z3952 u112 112)⟩,⟨(R (R Z721 u80 80) u94 94),Z1504,Z2781,Z4037⟩,⟨(R u18 Z981 18),Z1866,Z3086,(R Z4113 u103 103)⟩⟩,⟨⟨(R u65 Z231 65),Z1213,Z2240,Z3895⟩,⟨(R Z510 u66 66),(R (R Z1390 u95 95) u123 123),(R (R Z2645 u119 119) u123 123),(R Z3974 u79 79)⟩,⟨(R u16 Z787 16),(R (R (R (R Z1656 u80 80) u94 94) u95 95) u128 128),(R (R (R Z2881 u55 55) u64 64) u184 184),(R Z4056 u112 112)⟩,⟨Z1027,(R u98 Z1943 98),Z3195,(R Z4139 u112 112)⟩⟩,⟨⟨(R Z298 u66 66),Z1232,Z2329,Z3915⟩,⟨(R u16 Z571 16),Z1425,Z2690,(R Z3994 u103 103)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1735 98),(R (R (R Z2938 u59 59) u61 61) u185 185),Z4073⟩,⟨Z1065,Z2017,Z3328,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1135,Z2117,Z3635⟩,⟨Z382,Z1280,Z2511,Z3936⟩,⟨Z652,Z1455,(R (R Z2750 u119 119) u125 125),(R Z4024 u109 109)⟩,⟨Z952,(R u98 Z1826 98),Z2995,Z4100⟩⟩,⟨⟨Z186,Z1184,(R u111 (R u107 Z2197 107) 111),Z3800⟩,⟨(R u65 Z443 65),Z1341,Z2597,(R Z3961 u79 79)⟩,⟨(R u16 Z729 16),Z1513,Z2788,Z4043⟩,⟨(R u82 Z998 82),Z1888,(R (R (R Z3094 u59 59) u64 64) u188 188),(R Z4127 u109 109)⟩⟩,⟨⟨(R u65 Z238 65),Z1217,(R u107 Z2257 107),Z3900⟩,⟨Z529,Z1395,Z2653,(R Z3978 u79 79)⟩,⟨(R u16 Z793 16),(R u34 (R u1 Z1666 1) 34),Z2898,Z4060⟩,⟨Z1043,(R u98 Z1950 98),(R (R (R Z3201 u61 61) u64 64) u190 190),Z4144⟩⟩,⟨⟨Z308,Z1236,Z2333,(R Z3919 u79 79)⟩,⟨(R Z614 u80 80),Z1429,Z2694,(R Z4000 u112 112)⟩,⟨(R u82 Z907 82),(R u98 Z1740 98),Z2958,Z4077⟩,⟨Z1074,Z2025,Z3488,Z4161⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

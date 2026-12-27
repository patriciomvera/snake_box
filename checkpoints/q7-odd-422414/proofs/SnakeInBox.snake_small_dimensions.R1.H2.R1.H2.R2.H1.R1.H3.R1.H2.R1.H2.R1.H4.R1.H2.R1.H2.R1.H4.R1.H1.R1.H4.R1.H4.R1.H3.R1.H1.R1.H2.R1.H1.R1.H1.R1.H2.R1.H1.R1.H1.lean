import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 62126769446929) (lf 8389369947) (lf 10940022812)) (node (lf 6420178585566483398790) (lf 103916399648939) (lf 4501501008774590709802) (lf 16912859260)) (node (lf 50031738724379) (lf 1035945575462789254) (lf 112434676557187076642734132) (lf 983141)) (node (lf 1417379) (lf 114912858284177) (lf 3162407) (lf 1417379))) (node (node (lf 11208351879) (lf 1466419) (lf 6376087583) (lf 102265185058846)) (node (lf 10403094675) (lf 139100906021021) (lf 139104127639725) (lf 113262180548666)) (node (lf 103914386137229) (lf 1663051) (lf 8255332459) (lf 16912449656)) (node (lf 3288670247) (lf 1744981) (lf 3162467) (lf 3288670247))) (node (node (lf 13624254603) (lf 12685090997) (lf 133056343859362) (lf 12483584058)) (node (lf 1237015) (lf 105565599940766) (lf 62129856913457) (lf 131954281152576)) (node (lf 1318945) (lf 14832771277) (lf 139104060407996) (lf 1318945)) (node (lf 129204227498123) (lf 423386749323493398) (lf 85771570872336) (lf 129204227498123))) (node (node (lf 43432789811215) (lf 66524279136281) (lf 127008761233574) (lf 1335416)) (node (lf 3246879176145877778452) (lf 14228750536) (lf 64329148424243) (lf 126458199326806)) (node (lf 88521357598865) (lf 114363102478534) (lf 8657969217) (lf 88521357598865)) (node (lf 15906250925) (lf 8120901657) (lf 85772107743256) (lf 15906250925)))) (node (node (node (lf 1204363) (lf 132503030849705) (lf 8389369933) (lf 105563585773596)) (node (lf 97316511015049) (lf 35738222026805) (lf 129758144512202) (lf 13825065014)) (node (lf 87421711769747) (lf 7047028745) (lf 139104664330421) (lf 133056342933606)) (node (lf 1482925) (lf 1080978823360118984) (lf 3277107) (lf 1482925))) (node (node (lf 13356032135) (lf 133602810945683) (lf 6241853521) (lf 117658348077086)) (node (lf 12013723795) (lf 139101174472877) (lf 1135039063399415980) (lf 126456320278586)) (node (lf 8117288054694580748428) (lf 113813212455051) (lf 8255266875) (lf 8117288054694580748428)) (node (lf 11879653543) (lf 14832804051) (lf 3211625) (lf 11879653543))) (node (node (lf 11476885643) (lf 16443220149) (lf 893029) (lf 13825761358)) (node (lf 30238650327059) (lf 576496490458251296) (lf 4722875450107657584688) (lf 14362001475)) (node (lf 35736342749209) (lf 15906480269) (lf 1056879) (lf 35736342749209)) (node (lf 6862972516324592599178) (lf 119311441649815) (lf 9664118800) (lf 6862972516324592599178))) (node (node (lf 113809185431691) (lf 106115288703129) (lf 66527500754985) (lf 12483674170)) (node (lf 101715094446217) (lf 118211393167559) (lf 549502383035138098) (lf 14362280022)) (node (lf 106113677861009) (lf 113813011087502) (lf 3285391) (lf 106113677861009)) (node (lf 8707709976289488486540) (lf 119311240331416) (lf 102264782405656) (lf 8707709976289488486540)))) (node (node (node (lf 2617319431) (lf 106114751766673) (lf 121510263619740) (lf 126454307012636)) (node (lf 6493974569610265067656) (lf 68723570860077) (lf 1941613) (lf 15435874358)) (node (lf 837756402579759250) (lf 13490512009) (lf 576527280542384216) (lf 133056611369066)) (node (lf 10847144904496058220550) (lf 63228026200147) (lf 3195205) (lf 10847144904496058220550))) (node (node (lf 110511187435657) (lf 8929061900174174208146) (lf 576512435524599840) (lf 131951999451166)) (node (lf 14161436819) (lf 7084401006900703232156) (lf 7584211051) (lf 12483231802)) (node (lf 8117414157133615890572) (lf 128656552321162) (lf 4722929499901061201980) (lf 8117414157133615890572)) (node (lf 11879653513) (lf 16443449557) (lf 3244399) (lf 11879653513))) (node (node (lf 42333143965709) (lf 30790016876566) (lf 128108608643271) (lf 1335386)) (node (lf 118207768879251) (lf 581699) (lf 132506990739664) (lf 126457662455886)) (node (lf 4362346527) (lf 61028331806735) (lf 8658067577) (lf 4362346527)) (node (lf 3020251149) (lf 118761685827734) (lf 117657408552976) (lf 3020251149))) (node (node (lf 113811198713999) (lf 67624059232307) (lf 128108608430249) (lf 14362722390)) (node (lf 7969714099905612644488) (lf 118210990497927) (lf 133605898215603) (lf 15704342618)) (node (lf 417827) (lf 7583965263) (lf 3277077) (lf 417827)) (node (lf 11879702695) (lf 4501428942933745877066) (lf 10201284632) (lf 11879702695)))) (node (node (node (lf 10134560903) (lf 132503030800529) (lf 778319) (lf 138548935098396)) (node (lf 7674638256168252850312) (lf 106115557187741) (lf 139104396091627) (lf 983094)) (node (lf 33537319477275) (lf 15638143177) (lf 8389615731) (lf 16107110512)) (node (lf 127005338427527) (lf 133604958691475) (lf 3342661) (lf 127005338427527))) (node (node (lf 2885902347) (lf 12416622771) (lf 106994141352965631956762658) (lf 1425443)) (node (lf 117108257235091) (lf 1581215) (lf 7449960527) (lf 12885639232)) (node (lf 423355959239426062) (lf 14027432139) (lf 139104127525053) (lf 423355959239426062)) (node (lf 1400875) (lf 9003002018649834406036) (lf 3252619) (lf 1400875))) (node (node (lf 918828891648401546) (lf 35737953558569) (lf 127558852821190) (lf 15704809578)) (node (lf 118208171532423) (lf 11953940565911115726914) (lf 132506722107568) (lf 13825409102)) (node (lf 2214797329) (lf 4058707078566841499662) (lf 8658034801) (lf 2214797329)) (node (lf 12684992683) (lf 5973401625) (lf 131951059927056) (lf 12684992683))) (node (node (lf 96217938911367) (lf 549472143847800858) (lf 131957033337000) (lf 15704899690)) (node (lf 7969822190145161560200) (lf 127007486173319) (lf 133605831098546) (lf 16912449626)) (node (lf 1466531) (lf 7583965201) (lf 3227941) (lf 1466531)) (node (lf 792729753094504590) (lf 4501428942383386017818) (lf 133051108442136) (lf 792729753094504590))))) (node (node (node (node (lf 1138823) (lf 97318524526737) (lf 6241869853) (lf 11678220316)) (node (lf 7600842271574514024582) (lf 12550824107) (lf 130307900334283) (lf 12482723894)) (node (lf 50029859659795) (lf 1646665) (lf 139104664576213) (lf 16912449637)) (node (lf 1482915) (lf 132505178595473) (lf 3244331) (lf 1482915))) (node (node (lf 13355835527) (lf 63225878470707) (lf 6376054863) (lf 105563719991326)) (node (lf 12013707411) (lf 106115557138589) (lf 139104396091597) (lf 117660227125306)) (node (lf 121506572181645) (lf 58829979639883) (lf 8255332443) (lf 121506572181645)) (node (lf 3825606697) (lf 7852433491) (lf 3195235) (lf 3825606697))) (node (node (lf 10403045515) (lf 12416622741) (lf 133056612294818) (lf 12885426211)) (node (lf 30238650343447) (lf 1581121) (lf 62129856716849) (lf 133053792796736)) (node (lf 18144022470681) (lf 15906513101) (lf 1139544861982818492) (lf 18144022470681)) (node (lf 129205167055019) (lf 423386199232135190) (lf 86871082516496) (lf 129205167055019))) (node (node (lf 43432789794827) (lf 66524816023605) (lf 1908841) (lf 16912449571)) (node (lf 3246879176145877778440) (lf 1630279) (lf 549502933931933778) (lf 128657222615126)) (node (lf 88521223381137) (lf 936862535504150670) (lf 1056833) (lf 88521223381137)) (node (lf 12684992653) (lf 119311441764505) (lf 86871619387416) (lf 12684992653)))) (node (node (node (lf 1335435) (lf 106114751783057) (lf 139103053717661) (lf 113260167282716)) (node (lf 114910844559503) (lf 35738222026797) (lf 129758144512170) (lf 14362001462)) (node (lf 87421711769739) (lf 14027399367) (lf 138554908754100) (lf 15436021862)) (node (lf 98967590600866) (lf 941365585509941392) (lf 3309875) (lf 98967590600866))) (node (node (lf 7305658333200028598407) (lf 133603213598867) (lf 6241853473) (lf 10603937822)) (node (lf 14161207443) (lf 139101174472861) (lf 1080994218401956012) (lf 128655343566906)) (node (lf 8117414157133615939732) (lf 129206375243915) (lf 8255135803) (lf 8117414157133615939732)) (node (lf 12416524455) (lf 16443416787) (lf 3244397) (lf 12416524455))) (node (node (lf 13624369291) (lf 16443154581) (lf 958565) (lf 14362001443)) (node (lf 30238650327047) (lf 576496490189815840) (lf 132507057856721) (lf 737347)) (node (lf 2214846489) (lf 8707854109071898132620) (lf 1007727) (lf 2214846489)) (node (lf 8633913990596238000266) (lf 118211661586583) (lf 102264245534736) (lf 8633913990596238000266))) (node (node (lf 96216999387271) (lf 106115288604825) (lf 108807456308923179341512744) (lf 12886327360)) (node (lf 119307280490633) (lf 127007486189767) (lf 134706483716307) (lf 138552827412566)) (node (lf 864779649745617040) (lf 1712209) (lf 3293443) (lf 864779649745617040)) (node (lf 97318524510375) (lf 51133398278171) (lf 105563317338136) (lf 97318524510375)))) (node (node (node (lf 4764852231) (lf 132504104607917) (lf 138553297830044) (lf 128653330300956)) (node (lf 7674566190327676371080) (lf 68723570860061) (lf 68727060930667) (lf 15704342582)) (node (lf 837756402579759242) (lf 14564335817) (lf 576527280542384184) (lf 15704457322)) (node (lf 96218610196615) (lf 63228026216531) (lf 3227973) (lf 96218610196615))) (node (node (lf 900812294115631238) (lf 1089973376418857106) (lf 576512435256164384) (lf 133051511095326)) (node (lf 10182981059645553156114) (lf 9298023808194401697964) (lf 7584211047) (lf 138550948364346)) (node (lf 1302559) (lf 1679437) (lf 4722929499900524331068) (lf 1302559)) (node (lf 15637815465) (lf 16443482325) (lf 3285391) (lf 15637815465))) (node (node (lf 86321394720907) (lf 1515577) (lf 128108608643239) (lf 15435874339)) (node (lf 118208171548823) (lf 614467) (lf 132506990739632) (lf 128656685744206)) (node (lf 2214830105) (lf 43435743043599) (lf 8658067569) (lf 2214830105)) (node (lf 7315267629) (lf 118211594469526) (lf 9664413712) (lf 7315267629))) (node (node (lf 96217938911371) (lf 67624059232283) (lf 132506789159081) (lf 1425498)) (node (lf 7969822190145161576596) (lf 127007083520135) (lf 134156727894226) (lf 16107044954)) (node (lf 811043) (lf 5436465169) (lf 3293461) (lf 811043)) (node (lf 97318524477583) (lf 3468402267056396386330) (lf 126454038577176) (lf 97318524477583)))) (node (node (node (lf 11208302727) (lf 132504104607889) (lf 778271) (lf 10940039198)) (node (lf 7674638256168252833928) (lf 139101174472891) (lf 132507057873101) (lf 16912449590)) (node (lf 3394471143134332141580) (lf 14564270217) (lf 8389615723) (lf 138554572243056)) (node (lf 783718705347707014) (lf 133605092909203) (lf 3162439) (lf 783718705347707014))) (node (node (lf 9597722763) (lf 12685058227) (lf 106994141370980030466244642) (lf 1425571)) (node (lf 99516339658901) (lf 1532079) (lf 7449927759) (lf 12885729344)) (node (lf 423355409148067854) (lf 14832738507) (lf 139104597410012) (lf 423355409148067854)) (node (lf 10994736873683535806474) (lf 1761367) (lf 3187075) (lf 10994736873683535806474))) (node (node (lf 918828892453707914) (lf 35737953558553) (lf 127558852821158) (lf 16107462768)) (node (lf 711652314142883974) (lf 1679561) (lf 1085497268139327664) (lf 138552290541646)) (node (lf 4362346521) (lf 114912858300615) (lf 1056889) (lf 4362346521)) (node (lf 11611234445) (lf 66526426882073) (lf 133050571571216) (lf 11611234445))) (node (node (lf 113810124955783) (lf 549471593488007194) (lf 1925227) (lf 16107552880)) (node (lf 1269787) (lf 127008023044231) (lf 2007157) (lf 15435874405)) (node (lf 1859747) (lf 132505178595533) (lf 3260709) (lf 1859747)) (node (lf 1450033) (lf 1810525) (lf 10201530392) (lf 1450033))))) (node (node (node (node (lf 1204359) (lf 132503030849709) (lf 68725718605853) (lf 10469425180)) (node (lf 79724190736521) (lf 846779546229620890) (lf 130307900334251) (lf 12885426230)) (node (lf 50029859659787) (lf 5973286983) (lf 139104664576181) (lf 128658296356966)) (node (lf 1417385) (lf 132505178579089) (lf 3326251) (lf 1417385))) (node (node (lf 11208417415) (lf 92487031319405306755432466) (lf 6376054815) (lf 10603749406)) (node (lf 14161191059) (lf 139101174472885) (lf 139104396091565) (lf 12482986042)) (node (lf 121508719730837) (lf 99740291179273090748661770) (lf 8255332411) (lf 121508719730837)) (node (lf 7046832169) (lf 7852433429) (lf 3228003) (lf 7046832169))) (node (node (lf 11476787339) (lf 16443187381) (lf 827491) (lf 12886237248)) (node (lf 47830836387863) (lf 35738222010417) (lf 4722875450107926216784) (lf 12885884992)) (node (lf 35736342749213) (lf 14027432077) (lf 1139544861982818492) (lf 35736342749213)) (node (lf 129204361715851) (lf 119311441748167) (lf 10939924496) (lf 129204361715851))) (node (node (lf 87420906365067) (lf 66524816023593) (lf 66528037642343) (lf 16912769148)) (node (lf 84122774184073) (lf 56630687948871) (lf 549502933931933746) (lf 131955757547606)) (node (lf 106113677893785) (lf 114363102478478) (lf 3162371) (lf 106113677893785)) (node (lf 15906349229) (lf 119311441666201) (lf 11678187544) (lf 15906349229)))) (node (node (node (lf 1335443) (lf 132504104607919) (lf 139103053652125) (lf 117658213859356)) (node (lf 114910844559501) (lf 35738222026781) (lf 129758144315562) (lf 737334)) (node (lf 102814874558611) (lf 14564270279) (lf 134706416484532) (lf 138553901154406)) (node (lf 1368103) (lf 1080978823225868432) (lf 3350935) (lf 1368103))) (node (node (lf 84122371432583) (lf 837768498751226002) (lf 576512435524665424) (lf 126454441230366)) (node (lf 12013756563) (lf 139100905971869) (lf 1135037413930401964) (lf 131953878499386)) (node (lf 8117414157133615939724) (lf 129206509461643) (lf 2072701) (lf 8117414157133615939724)) (node (lf 15637749927) (lf 14295916693) (lf 3309933) (lf 15637749927))) (node (node (lf 13624500363) (lf 30790016974886) (lf 1892455) (lf 14362632278)) (node (lf 47832447049751) (lf 12953460897) (lf 132507057660081) (lf 13825163342)) (node (lf 35736342749201) (lf 1695823) (lf 909407) (lf 35736342749201)) (node (lf 1417261) (lf 118761685926086) (lf 105562780467216) (lf 1417261))) (node (node (lf 113809185431687) (lf 105565532881064) (lf 132506789404873) (lf 1425475)) (node (lf 119309428007049) (lf 113812943986823) (lf 134706483716275) (lf 827482)) (node (lf 319523) (lf 5436465229) (lf 3350935) (lf 319523)) (node (lf 11879702699) (lf 51133398212635) (lf 113259898847256) (lf 11879702699)))) (node (node (node (lf 2617434119) (lf 132503030833297) (lf 778331) (lf 131951865233436)) (node (lf 7674638247921714299016) (lf 68723839311925) (lf 110016382146554406048989228) (lf 16107044918)) (node (lf 837756402512576650) (lf 15638077641) (lf 576527280542253112) (lf 138554169589866)) (node (lf 127005338443943) (lf 133605092925651) (lf 3260741) (lf 127005338443943))) (node (node (lf 2885787659) (lf 4094074931) (lf 1859683) (lf 10604183582)) (node (lf 86321931657363) (lf 1581243) (lf 7584211023) (lf 113262583201856)) (node (lf 423355959239458838) (lf 7315529805) (lf 139104664527069) (lf 423355959239458838)) (node (lf 15637881001) (lf 14832803989) (lf 3309941) (lf 15637881001))) (node (node (lf 95118293082253) (lf 35737953558581) (lf 128108608413863) (lf 15436374118)) (node (lf 118207768879239) (lf 680003) (lf 1085497268139327664) (lf 131955220676686)) (node (lf 2214830097) (lf 61028197556239) (lf 1056893) (lf 2214830097)) (node (lf 7315365933) (lf 1777753) (lf 126453501706256) (lf 7315365933))) (node (node (lf 113810124955787) (lf 549472143847866410) (lf 131957033582760) (lf 1425509)) (node (lf 7969822186296669536392) (lf 127008023109831) (lf 134156727894194) (lf 16241279066)) (node (lf 1368227) (lf 7583965261) (lf 3178789) (lf 1368227)) (node (lf 11879702671) (lf 4501428942933745877018) (lf 128653061865496) (lf 11879702671)))) (node (node (node (lf 13355786375) (lf 7084346957107568115856) (lf 6376087639) (lf 11678236702)) (node (lf 3422724115) (lf 139100906021045) (lf 132507057873069) (lf 105565599039546)) (node (lf 86322065875085) (lf 15638012041) (lf 8389615707) (lf 16241328242)) (node (lf 1035920284480454790) (lf 117661972979858) (lf 3342667) (lf 1035920284480454790))) (node (node (lf 10403029131) (lf 12148170901) (lf 133606435250403) (lf 1335350)) (node (lf 117108525703317) (lf 1532063) (lf 13503521126143666995278) (lf 126456722931776)) (node (lf 10671546511) (lf 15906480331) (lf 139104597409980) (lf 10671546511)) (node (lf 129204361732267) (lf 423386749323591750) (lf 3219847) (lf 129204361732267))) (node (node (lf 1171471) (lf 66524816023607) (lf 1044962122311188646) (lf 16241680498)) (node (lf 963857191810515078) (lf 1745097) (lf 1990771) (lf 14362034262)) (node (lf 4362346513) (lf 114912858300559) (lf 8658034753) (lf 4362346513)) (node (lf 15906218155) (lf 8120901717) (lf 9664659472) (lf 15906218155))) (node (node (lf 113811198697607) (lf 12685107379) (lf 61030076604459) (lf 16241770610)) (node (lf 32437673631771) (lf 963883583378350214) (lf 68727597867123) (lf 15704342629)) (node (lf 10773348927599370633250) (lf 114912858316945) (lf 3309861) (lf 10773348927599370633250)) (node (lf 35737416572945) (lf 6241869909) (lf 138548666662936) (lf 35737416572945))))) (node (node (node (node (lf 1335431) (lf 97318524493969) (lf 8389369941) (lf 102265050841116)) (node (lf 97316511015053) (lf 1548349) (lf 130307900137643) (lf 548918)) (node (lf 50031738740763) (lf 5973352521) (lf 134706483601589) (lf 131956831289446)) (node (lf 1482921) (lf 132505178546321) (lf 3162419) (lf 1482921))) (node (node (lf 13355901063) (lf 133603213615283) (lf 6375989279) (lf 113260301500446)) (node (lf 10403111059) (lf 106115557073053) (lf 1135039063399416012) (lf 12483076154)) (node (lf 6936696433977169445004) (lf 129206509478091) (lf 8255266907) (lf 6936696433977169445004)) (node (lf 7046897705) (lf 14564368595) (lf 3309923) (lf 7046897705))) (node (node (lf 13624270987) (lf 12685058197) (lf 860261) (lf 13825064995)) (node (lf 47832447000599) (lf 576496490458316832) (lf 4722875450107926020144) (lf 138551351017536)) (node (lf 2214846493) (lf 15906611405) (lf 1056891) (lf 2214846493)) (node (lf 129205167022219) (lf 119311441748119) (lf 11678122000) (lf 129205167022219))) (node (node (lf 96216999387275) (lf 66524816023577) (lf 66527500755017) (lf 1425462)) (node (lf 119307280507017) (lf 98531217785703672605851654) (lf 549502933931802674) (lf 133055269191766)) (node (lf 106113677893777) (lf 114363102445710) (lf 3187075) (lf 106113677893777)) (node (lf 15906218125) (lf 119311374647496) (lf 10200989720) (lf 15906218125)))) (node (node (node (lf 89070240874630) (lf 132503030849681) (lf 138553297895628) (lf 10469720092)) (node (lf 114910844690577) (lf 68723839311931) (lf 129207784521898) (lf 827446)) (node (lf 102814874558603) (lf 15638012103) (lf 138554908508340) (lf 131957099724906)) (node (lf 56628540153895) (lf 1728595) (lf 3178821) (lf 56628540153895))) (node (node (lf 92919001391241) (lf 1089973376486105250) (lf 576512435524665376) (lf 128653464518686)) (node (lf 14161240211) (lf 139100905906333) (lf 1135039063399170220) (lf 133053390143546)) (node (lf 8117414155484147122316) (lf 113263389532298) (lf 4722929499901061333084) (lf 8117414155484147122316)) (node (lf 12416589993) (lf 14832836821) (lf 3211631) (lf 12416589993))) (node (node (lf 7453250302387237781643) (lf 30790016974870) (lf 495453140528414790) (lf 737315)) (node (lf 87421443301523) (lf 869298094524989600) (lf 132506789224625) (lf 13825253454)) (node (lf 2214846481) (lf 61028331806795) (lf 70376932360286) (lf 2214846481)) (node (lf 3288703019) (lf 118761685926038) (lf 113259361976336) (lf 3288703019))) (node (node (lf 113810124972175) (lf 1531963) (lf 132506789404841) (lf 13825851470)) (node (lf 6789122479188201341064) (lf 127008023060679) (lf 134706483585203) (lf 15435874394)) (node (lf 352291) (lf 5436465225) (lf 3178773) (lf 352291)) (node (lf 97318524510351) (lf 67626206978075) (lf 117657945423896) (lf 97318524510351)))) (node (node (node (lf 4764917767) (lf 106114751733905) (lf 778327) (lf 10469965852)) (node (lf 7674638256168252850316) (lf 68723839311917) (lf 110016824868412175078228012) (lf 16241279030)) (node (lf 1286173) (lf 14027399305) (lf 576527279736946744) (lf 133057014022256)) (node (lf 127004935774343) (lf 118211795902611) (lf 3293509) (lf 127004935774343))) (node (node (lf 2885804043) (lf 7852171315) (lf 106993846205060452603936802) (lf 138549069316126)) (node (lf 99516071190675) (lf 1581231) (lf 7449960551) (lf 117660629778496)) (node (lf 423355959239458830) (lf 7315628109) (lf 139104664395965) (lf 423355959239458830)) (node (lf 15637749897) (lf 16443416725) (lf 3342709) (lf 15637749897))) (node (node (lf 112710479126669) (lf 66524279136309) (lf 127008828350631) (lf 15704342563)) (node (lf 118208171532435) (lf 811075) (lf 132506990543024) (lf 133054732320846)) (node (lf 4362346525) (lf 4058707078566841499718) (lf 8658067521) (lf 4362346525)) (node (lf 11879686315) (lf 8120901719) (lf 128652524994576) (lf 11879686315))) (node (node (lf 113811198697611) (lf 549472143847866394) (lf 128108541313192) (lf 15436464230)) (node (lf 7969822190145161576584) (lf 118211393151111) (lf 134156727763122) (lf 983130)) (node (lf 1400995) (lf 7583965257) (lf 3195173) (lf 1400995)) (node (lf 11745452175) (lf 4501428942933745811482) (lf 131951596797976) (lf 11745452175)))) (node (node (node (lf 10134610055) (lf 8855301943827497320616) (lf 6376087631) (lf 10603642910)) (node (lf 3422773267) (lf 139100906021037) (lf 139104127639757) (lf 12482797626)) (node (lf 103914654638221) (lf 8560262142083443769480) (lf 8389615675) (lf 138554706460786)) (node (lf 1035923583015338118) (lf 133055135768722) (lf 3318163) (lf 1035923583015338118))) (node (node (lf 11476770955) (lf 16443154611) (lf 128658297348258) (lf 12482723875)) (node (lf 954862087519248530) (lf 1433759) (lf 1974385) (lf 128655746220096)) (node (lf 720663361889681550) (lf 13758980237) (lf 139104597278908) (lf 720663361889681550)) (node (lf 129205167038635) (lf 423386749323591702) (lf 83572547584016) (lf 129205167038635))) (node (node (lf 17043571204107) (lf 66524279136297) (lf 127558852591782) (lf 983075)) (node (lf 1253401) (lf 1745101) (lf 67627817787443) (lf 14362124374)) (node (lf 88521357631633) (lf 114912858267791) (lf 1056881) (lf 88521357631633)) (node (lf 12685025453) (lf 8120901705) (lf 138548129792016) (lf 12685025453))) (node (node (lf 113811198828687) (lf 12685107371) (lf 4501501009324950700106) (lf 1425528)) (node (lf 50029859676187) (lf 1035941177416278150) (lf 112434676543674628493180980) (lf 16107044965)) (node (lf 1384611) (lf 132505178595529) (lf 3326245) (lf 1384611)) (node (lf 62126769446953) (lf 6241869901) (lf 86871887822876) (lf 62126769446953))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c8e2e382010cd5 0x1b42392c41906ad 0xb82393c4b3096a 0xc2c1b247298626) (w 0x1c8c264472b86d2 0x19dc259867a8e47 0x1cbe1f085f28e5b 0x544398c1070269)) (q (w 0x1bdc31a86b1082a 0x1c641f085f68e67 0x1cde02280808e6b 0x1c439cc37d06c9) (w 0x1cbe397870a8e77 0x116239ec25d0a25 0xf94170473f887a 0x1d0e23285108e83))) (q (q (w 0x1d160a8841b0865 0x153a3a3c52b0a9d 0x97412647498966 0x1d360d684788e97) (w 0x1ca23a7c01f06cd 0x1d4e1b387518672 0xb823aac15d0865 0xb823abc37d0702)) (q (w 0xb8c1de47598652 0x164c2dc85aa8eb7 0x10ca24bc2d9092e 0x334398475d86d6) (w 0x18523afc41702a2 0x70c3104615851a 0xe041b347618c3a 0xde40ac84328ec7)))) (q (q (q (w 0x1d9e06a83d08ecb 0x1da629385290d49 0x1dae25884b70e0d 0xda23b6c107026d) (w 0x119439147538ea6 0x105420d862a8e47 0x174417a85d48edf 0x5e4115800e8bab)) (q (w 0x161e2dd85868ee3 0xf423b9c2450a1d 0xb823bac30b0626 0x1dde18582ff06f6) (w 0x1de60a580c30271 0x13423bdc28f058d 0xe9c3a8477d8932 0x1dfe24c84888ea3))) (q (q (w 0x1e0615c82b70c39 0x1e0e333807f0d11 0x1aca3c2c41d0c55 0x3a3c3c6a50a3a) (w 0x199400746518ca2 0x1916322800e8f13 0x1662320c641001d 0x16662bf82d90ada)) (q (w 0x1d023c5c2f506c1 0x105c338474187c6 0x44c00481108f1b 0x44e11082768223) (w 0x3a3c7c0a701b9 0x974374463d8c7a 0x1a623c8c6b70d16 0x14c23c9c68b07ae))))) (q (q (q (q (w 0x15a42c447958a32 0x62a2b4c57b044a 0x163c16c457b8c9a 0x163e332818a8b13) (w 0x193631884b50c4d 0x15b60be856d0afd 0x122a0e1c1c30919 0xba41b3457f887a)) (q (w 0x1e5e25184d68ccb 0x1e662b1855b0d89 0x1e6e0ca846f08bd 0x91c1da8125017d) (w 0x91e09c861c817f 0xd9c1b080470101 0x1aac29586f08f3b 0x1e1431447698ed2))) (q (q (w 0x109421086dc8f0b 0x12c431747858f0a 0x12ec313479f8c62 0x12e431747a18c5a) (w 0xa3430847a38c4e 0x18ec00747a58d52 0x1926324800e8f4f 0xf3a3bbc77709b1)) (q (w 0x13623d4c3e3072e 0x11da3d5c1a9035a 0x1eb626b84d3062a 0x1ebe25b84b30e1d) (w 0x1ec6189831909b1 0xda418983390719 0x12c433c47b386ce 0xf5c33f47b58cf6)))) (q (q (q (w 0x11b418f47b78ce2 0x79424647b986fe 0xb7c1c647bb83b2 0xbe41b347bd85ba) (w 0x1f0611182768f7f 0x9b23e1c4650989 0x14523e2c1850312 0x6d418f47c787c2)) (q (w 0x36406b800e8f93 0x1f3627e86348f97 0x18da3e7c1fb09ad 0x159400047cd8f9a) (w 0xc2c18045658ace 0x1f1e13087c68acf 0x139a3e8c02706cd 0x159c1b247d389fa))) (q (q (w 0x6e413c456786d2 0x1f5e0c682508fab 0x17ea3ecc1fb0595 0x19aa3edc25b04ba) (w 0x14523eec66704ba 0xdfc17047df84c2 0x11060bd84408fc3 0x1f8e024804b091d)) (q (w 0x122a3f2c25d0595 0xa3416347e78932 0x1fae111824c8fd3 0x188a3f6c4990a75) (w 0xec428647ef84ba 0x1fce061824e8fe3 0x88c12747f584c2 0x1504124853a8fef)))))) (q (q (q (q (q (w 0x1fee26684aa8ff3 0xb223fec46d09a1 0xecc2a047ff850e 0x1ec03f87a69003) (w 0x200e175836680f7 0xda2263c493098d 0x10c1b2480585ea 0x202617482e0900f)) (q (w 0xb82405c4650a25 0x1dd41e7880d875e 0x1fc1b2480f8682 0x204e17483609023) (w 0xf3a40ac4fd0d89 0x206617f8817861a 0x11da3a8c75107a1 0x206e26884d70366))) (q (q (w 0xf4a40ec3b105c1 0x1244297481f85ee 0x208e1d482e09043 0x11fa412c22309cd) (w 0x4f41b34827886a 0x20ae124850e9053 0x5fc00745378a6e 0x16662cc817c82ff)) (q (w 0x14ca416c3b10a75 0x1064337482f880a 0x15542b186c69063 0x20d618682fc9067) (w 0x1d9a41bc3790865 0xecc27947678e82 0x151e2a382c69073 0x93a40bc81707a5)))) (q (q (q (w 0x14fc340483b8fba 0x15a62b4817c907b 0x9da41fc52b0de5 0x15542a74841851e) (w 0xe4c1fa4843882a 0xc2c22f48458a56 0x10f42794847862a 0x212e0f2853a9093)) (q (w 0xee2426c55d058d 0x1442427c3cb0792 0x41c1fb485189f6 0x2156030813690a7) (w 0xf4a42bc0fd0269 0x10041fb485985ea 0x12c403485b8a3a 0x2176396854e900f))) (q (q (w 0x217e193849f0911 0x20da430c06f06cd 0x218e33585c702ba 0x4e2432c3710989) (w 0x3341e0486780c2 0x180c201842e90d3 0x21b6066813490d7 0x116a437c51d0d01)) (q (w 0x1004217487188de 0x21d60a585e490e7 0x153a43bc4010a5d 0x21ee33b88798976) (w 0x21f630e87310cd1 0x1a0443fc2a10c05 0x20f4440c4010806 0x21dc340483d8802))))) (q (q (q (q (w 0x140c43784fb0a06 0x20f61fd883c90df 0x62c257819710e1 0x220e3a1867a90e3) (w 0x1cb4442c465089d 0x124443b48878cf6 0x140c340851d09f6 0x221e44386769113)) (q (w 0x222e147815b058d 0x222c446c7810cd5 0x1fcc30e82bd0cd2 0xb8c44384990d02) (w 0x223e130822107a6 0x3c06d807506d1 0x179444780a90792 0x13dc333863b07c6))) (q (q (w 0x223e44484f3086a 0x20ee15a883b0ccd 0x102c1b28383095d 0x171c30183b900d2) (w 0x53c0a38189047a 0x187441d887d045a 0x105411082df0c76 0x19ac44586689077)) (q (w 0x126434082b9057a 0x34c2f28261110e 0xf3417186671076 0x20ee1e780a90182) (w 0x3a43ec36b0861 0x223c1e780a91076 0x222427b84f3086a 0x20ee339863b0cfe)))) (q (q (q (w 0x1a04447c4010859 0x19ec39687c29123 0x10ba3e1c36b0cee 0xa3c3344893829e) (w 0x126444848958cd6 0x19fc1b584910f86 0x1e3418083610f6e 0x21923e1c6731076)) (q (w 0x153a41dc4bb08ca 0x1264340851d083e 0x12ec248883b0cf6 0x225e33b88918cfe) (w 0x19a244cc51d0a9d 0x71c3b8489b8e8e 0x1f0c44b866e913b 0xcb400747c38ce6))) (q (q (w 0xf341e782ff0152 0x120c44484f2912f 0x227e15e861c9113 0x19ca450c8790cdd) (w 0x19da3e1c7c31112 0x40413b48899106 0x1872452c2931147 0x9c1e748a781fe)) (q (w 0x105444c48a9879a 0x2102455c6731133 0x8c1b048ad820e 0xdac21648af86ca) (w 0x22ce12985129163 0xbdc45ac01f06d1 0xaf444a48b7903e 0x223a44ac61d0f02))))))) (q (q (q (q (q (q (w 0x22bc1b588b70f6e 0x22ac2a684bb0cde 0x22ae33987c30cee 0xda417188850cfd) (w 0xb7c457838d00da 0x1264396867b0cee 0xe34448866e871b 0x140c27984350cee)) (q (w 0x19cc45586810f86 0x147427d8876871b 0x21bc27947c38d02 0x1244339838d0906) (w 0x22161ed87de871b 0xb8c2d3843b110d 0x1b42cb83670b3e 0xde41ba85c705b2))) (q (q (w 0x18e4336836b06ee 0xdac26243758cea 0x22463ee85168c73 0x13cc248886f0ce5) (w 0x19ea1c6c38d087a 0x1554340486f8abe 0xe34437c86f0932 0x22a417f83cc871b)) (q (w 0x22e627d852e9157 0x1cb433d85530a9d 0x171c037861c9177 0xd844578300917b) (w 0x23060a78430917f 0x1a430e85c706f2 0xd94457800f00ea 0x22ea457c4150c76)))) (q (q (q (w 0x1a0424d84150a3a 0x22ee1c682e1093e 0x722461c3d50859 0x19ca462c045113a) (w 0x154c43248bb9176 0x13e411f850e918f 0x232e21e88c989e6 0xe34170849f1176)) (q (w 0x22fc1cd88ae871b 0x41c1fa48af8abe 0x23360a8861c9177 0x100445788c70cdd) (w 0x124424f83430d02 0x19fc232872d071a 0x2192457c6770cf6 0x18e445f48658abe))) (q (q (w 0xb841ca88650cde 0x157c33f8465115e 0xe34248867b0e5a 0x105445846398cee) (w 0x180a457c4010aaa 0xa1c07d81190256 0xb941de41198282 0x1edc45788bf0cde)) (q (w 0x1a0417083950ce2 0xe3c31c84990936 0x18e620a8677071a 0x19ea463c41507e1) (w 0xcb400784c506ea 0x19fc23288650cde 0x18ec33d872d0abe 0xe84248847b09ba))))) (q (q (q (q (w 0xe3419e82e10732 0x53c30e43758cee 0x10041f843a18b8e 0x1264340851d10cb) (w 0x105431c832106ea 0xdd6339838d071e 0xfc231cc3db0779 0x1edc21748cf8642)) (q (w 0x234e1b8842c91a3 0x72424748d58cde 0x164e2c982d891af 0x2c41ce878b11a9) (w 0x10f420a87c309ea 0x66a3e1c6810802 0x11e422c845b05f6 0x18ec141822c91ab))) (q (q (w 0x236e44e822c91b3 0x13d446a818711b1 0x1f0c3db839b1172 0x123c340851d0802) (w 0xb8419e849f0686 0x10f41c684910c76 0x66a3e1c67b06ea 0x11e422c845b05f2)) (q (w 0x116417c88da9173 0x118246ac187087a 0x22e446a81ad0eb6 0x10f424784150c76) (w 0x116c01482fc91ab 0x118c46dc45911b3 0x19bc25a8371098a 0x237e17c846091bb)))) (q (q (q (w 0x2354196800f032e 0xe3c24888dd1172 0x13d43db86710cf6 0x1f0c1cc83950756) (w 0x18ec1ba843d071a 0x11643a684608f87 0x1f0e3e186728e9b 0xcb424788c506c9)) (q (w 0xd9a45cc43d001e 0x22e417c84610042 0xcbc46b48b9887a 0xbf40cd8460918b) (w 0x62c11388c50006 0x231621e88db08de 0x18ec45c87b7115d 0x231424c8681093a))) (q (q (w 0xe541d5867309ea 0x127424d82e10732 0x10f41c6863b0f86 0x230a1bac86f06ea) (w 0x4d430e438d86e2 0x21be1fd842c8f87 0x34443ac8750c39 0x1f2e31d800f0f96)) (q (w 0x22be0a7815d1119 0x19a445cc10704f5 0x23564298668918b 0x171a46bc15d0b8d) (w 0xb404948dd915e 0x238e19388be91c3 0x19cc33f85591131 0x165e2cb82d89133)))))) (q (q (q (q (q (w 0x19ea472c4010ce5 0x20244cc72d1132 0xfa41be804501a6 0xf341e9836106d2) (w 0x122421a844f05c6 0xdd419388b7091a 0x2144279444f85c2 0x19dc2328559086a)) (q (w 0x71c24648518cf6 0xcac2a7852b0cd2 0xf4c06a80d1001e 0xfa4428888705c6) (w 0x105422788ab07aa 0x1cb417083750c76 0x19ec33f84650ab2 0x53c435444f8cee))) (q (q (w 0x218c2a087810556 0x22fc1be83410b8e 0x221a431c559064e 0x218c33782e510a2) (w 0x19ec33b83750f6e 0x1e3433886730cfe 0x156428842e58d02 0x113c172478d88ca)) (q (w 0xb9617088990ce6 0x15020e9c1d3092d 0x56c446444f90de 0x179421784978296) (w 0x5440ae88bc90a3 0xf3c06885e490c7 0x206a435c3d507c2 0xb841ba886f86f6)))) (q (q (q (w 0x147420a88a105ca 0x226633b867f0aa2 0x12ec13f855b1135 0x19bc24688310a82) (w 0x206c1bd83390682 0xdd444c86810cfe 0x9fe17282e10cee 0x41c07f887f0cd1)) (q (w 0x20c62ad842c85cb 0x19ca43fc3d5085d 0xb24335427f84fe 0x19ac10d85c69133) (w 0x10c245bc151029e 0xdac1c185c7115e 0x19a429588a2917b 0x102c143827d0c06))) (q (q (w 0x33412748a38a7a 0x227e44f866891cf 0xfda429c52b10a5 0x1222474c52b0202) (w 0x220a475c8a9112e 0x7240c281d70f5a 0x1224245832d0506 0x228433b867f0c76)) (q (w 0x18ec27688eb0f6e 0xec427d867706ea 0x9fc28186810a3a 0x171c20088c09107) (w 0x199c3e385e49143 0xe0c450861d01a6 0xb8c443881b06d6 0x228633f83cf079a))))) (q (q (q (q (w 0x2224460c8b11035 0x19fc1ba88a10f6e 0x1a0420083b109f6 0x13e421a827f0a06) (w 0x206c33d48839106 0x1edc418874306d6 0xdd420088831156 0xec427d867f0cee)) (q (w 0x19cc13f85030d02 0x220e20a86728e87 0xa0c46247438e86 0x2172444c2210372) (w 0x225413a48a18a3a 0x6e414188890cd2 0x2282141c51d0442 0x22261ba84011182))) (q (q (w 0x14ec34083d50ce6 0x9fc3a18375075e 0x3fc080889e9143 0x230605e83b8913f) (w 0x14ea444c7b71111 0xdd444486811146 0x1d0c27b822104fe 0x87416681269113)) (q (w 0xee429e83830826 0x8f411d88870f5a 0x7041168365030e 0x71c0248045007e) (w 0xb8c44b800f091a 0xf3445488ab0152 0xdd431d8889079e 0x13dc33f827f05be)))) (q (q (q (w 0x22843a184f3086a 0xcba01fc8830ce6 0x122c24481c1809a 0x216c08c853084ff) (w 0x466200851d085e 0x1a02166c2e3110d 0x104e1fd84010a76 0x33433347439062)) (q (w 0x19fc2ad803e9107 0x206c1b58742807f 0xa040ec81c88e87 0x70616f81c09113) (w 0x13cc27d87b70231 0xbd41e64119882a 0x7043398119112f 0x140c1db83b30d02))) (q (q (w 0xc84279857f0762 0xfc1ba843d0912 0x150414186808233 0x464170833b0ce6) (w 0x13e4244804d1112 0xdd401f857f087a 0x156c33f403f8c76 0x10fa01fc03f0233)) (q (w 0x5e411841c182f6 0x66e0ba819a8463 0x110a0cfc175033d 0x5dc0e4428382f6) (w 0x72e0bb81ca8393 0x8ca0cec1750339 0x5e4117423382f2 0x8b60bc822c845f)))))))) (q (q (q (q (q (q (q (w 0x14da03ac07500f5 0x5e4444407b8766 0x6ee0b781ba887f 0x13fa221c44708d5) (w 0x158c3a2446b8896 0xc96169832489ff 0x892225c44b0a01 0x112424a422582e2)) (q (w 0x5b60b68190892b 0x10e20c8c2d105cd 0x5cc21b42d182e6 0x5ce0b9843a85cf) (w 0x1ea221bc41b0ef1 0xbac3dc443981a2 0x14062ad87c68877 0x216a29bc4210e61))) (q (q (w 0x157c3b2463b882a 0x1d162af88368e63 0x1c8a3b2c51d1085 0x105c1e047238966) (w 0x1de628e83f0882f 0x21523d4c563085d 0x10544394427884e 0x1f1e20d81348f73)) (q (w 0xfd241bc55f1075 0x1c438483b882a 0x113e2ad844e9087 0x2418c3d71061) (w 0x15d40be40018ad6 0x15d62bb817c8ad7 0x5f22bbc57902f9 0x164416c417d8afa)))) (q (q (q (w 0xb662ca82d88af3 0x12f22bec5b10979 0x16ec2d044bd8b5e 0x16562dd859a8b23) (w 0x168a2c0c5bb0b01 0x16f42ba459b8b7a 0x15e62de85788aeb 0x15da2d0c5b90b49)) (q (w 0x16e42c945778b72 0xb662d982d88b27 0x22b9c59f0ae5 0x167c2cb40018b3e) (w 0x16162c685848b2f 0x3a0bac175001d 0x5ec00741838306 0x5de0bb800e82f7))) (q (q (w 0x3a0bcc179001d 0x186c00741818302 0x167e32a800e8b1b 0x3a2d1c65d001d) (w 0x180400745a58cb6 0x16c6330800e8b5f 0x3a2d9c659001d 0x1c0c5400f8b8a)) (q (w 0x2e005818a800f 0xb42006c00d0315 0xb5c173418b85ae 0x5ce16b817285a3) (w 0xb420c5c4450315 0x11140b942d1888a 0xb5e1a187fa82e7 0x214a173c42510d9))))) (q (q (q (q (w 0x156439144458842 0x109e0a784268b73 0x21a22ddc5550f71 0x107442245bd884a) (w 0x108e21188308b8b 0x18061b280450f4d 0xe7230dc2e306c1 0x1956058817905f6)) (q (w 0x136232cc4b70a9d 0x12b40f0818508ee 0x19760e084f28cb7 0x1986005800702f1) (w 0x135a391c5270a9d 0x2c427a47b9868e 0x128c40d47fb873a 0x119c23485989063))) (q (q (w 0x11a614782c888cf 0x162a2ccc10704ed 0xea441c40018002 0x13d41d584f89073) (w 0x214e25c8722908b 0x153a42ac7b50a9d 0x11c198485b8972 0x21b61b3836110d3)) (q (w 0x134426c81e10959 0x222613382c690e3 0x1ed4450c7230cf1 0xa4e149882e9147) (w 0x225a417c85b0cf1 0x227c1fb48c5872a 0x1f663ec84d6913f 0x2c00680070f4d)))) (q (q (q (w 0x23b61c784f691d7 0x2222477c0fb07f1 0x33409c4889851e 0x220e441878091e3) (w 0x153a479c2fb0f4d 0x229c1fb48f58a46 0x23de25a854e914f 0x4041fa48f98cde)) (q (w 0xc180836691f7 0xb1c33548fd808e 0x240624884c491ff 0x240e24781dd095d) (w 0x241621a84fb09c5 0x16b2483c49904fd 0x7542d6c4950b2e 0x15d42d484429213))) (q (q (w 0x242e02387a68aeb 0x19ea486c38f0779 0x23dc33d48f991f2 0x2446292854e921f) (w 0xd5e25c832306ad 0x23da489c28f1099 0x9242a049158a46 0x2466124850c922f)) (q (w 0x150248dc52307e1 0x187248cc53b1232 0x122248ec66b09fe 0x235c164491f8676) (w 0x134c26881fb070a 0x2486417866e91af 0x220415781c90915 0x104c2a0860309d6)))))) (q (q (q (q (q (w 0x1d0a491c3fb0806 0xdd433f843d09d6 0x248c4674743807e 0x1d0c13f84890656) (w 0x24841ba803f071e 0x233e340867d0ce6 0x19ac475846f11ad 0x141414382ab055e)) (q (w 0xfec25184130a82 0x1ea246bc4030c06 0xa94335892182ae 0x180c23781df11d6) (w 0xd0420684d109ae 0x248e251853b0a7a 0x1fb2492c1df11d5 0x10f4275881b0682))) (q (q (w 0x233e46788f8924f 0x22061fd88810a81 0x10f40e388f30e99 0xfc1cd83750afe) (w 0x24a6469867a91e7 0x1fb4237850511d5 0xcec0df881b09a2 0x9fc244848b0672)) (q (w 0x208c3f641bf86ea 0x24a40df84eb124e 0x19e41ba803f1102 0x233c29585270cd2) (w 0x19f434086730cde 0x23e629188f8919f 0xe2a495c499105d 0x11bc26984d10432)))) (q (q (q (w 0x153c25d8677125b 0x142416f82af11d6 0x104c48c85410c06 0x24ac26e83fb0806) (w 0x10b2209c66f0a46 0x153c497c3f1069e 0xe4c47c84131263 0x104e291866f0ce2)) (q (w 0xb7c157892d11d5 0x24642a0892d8a12 0x19dc33c84990fda 0x19ec47a84bb0972) (w 0xfec2018603122a 0x110a499c4dd0cde 0x148c49741a7834e 0xf3c06985e48887))) (q (q (w 0x86c30e866b02b6 0xdcc26b85c7116e 0xe3c216842f06d6 0x12e433c84990886) (w 0x24cc47b867b11ea 0x148c340866f0826 0x23fa209c673119e 0x150414382ab0fba)) (q (w 0x100c30183fb0cfe 0x12e433d86790932 0x110e21588f5096a 0xb82467c0d3079d) (w 0x150447fc40b081a 0x180c33582ab125f 0xb2a499c14702a2 0x7ec10d866b0fba))))) (q (q (q (q (w 0xdac1b984d70b8e 0x22c26949358862 0x122409f845109a2 0xfc41fa832101f6) (w 0x1e04335815d0b8e 0x34c46783d1071e 0x19cc29189330c3a 0x24bc301408b8932)) (q (w 0x24d2172c0ff05ca 0x19ec33c84990116 0x12ec25a84b90cee 0x19cc337844311ea) (w 0x19fc1f085e50f6e 0x110e1c783f08117 0xfca413c82709e5 0xb9409b888706a6))) (q (q (w 0x23cc15e861d1266 0xdd4340866f0cfe 0xb9633c803f071e 0x5cc1728927037d) (w 0xb8419985970b4e 0x19e41ba803f072a 0x153c29585270cd2 0x1edc339866d0cea)) (q (w 0x19f433f83dd07be 0x1502172c6810116 0xcec0e484d703be 0x122c244832b0672) (w 0x10f41ba827f037e 0x12e433b867b0cf2 0xd4e33784bb096a 0x226a1f9c3751141)))) (q (q (q (w 0x19f41f988a19102 0x140c1ca88c087e7 0xd4c1f982e49183 0x19cc209808b0cfa) (w 0xe3433d408b8d02 0x19e4293890e85cb 0x23da1c6c67d06ea 0xe3444086690a56)) (q (w 0x19bc33d82e511f2 0x24ac34042e58d02 0xebc416438d8a46 0x104e152889087e7) (w 0x104c227834f113d 0x75c231846f11d6 0x180c24684d709a2 0x2464206833b0682))) (q (q (w 0x19dc33c83f305c2 0xe3447a84bb0972 0x1a0433f84dd0a46 0xe9c413438d87aa) (w 0xb8429383230a06 0x12441ba84a30cf2 0x113e10a88ea8827 0x19e40df8927007d)) (q (w 0x153c29585270cd2 0xd4c20983f305c2 0x1a04337838d0cfa 0xe36339808b05ca) (w 0x126433c84b911e9 0x20b61f98918904f 0x19ba413c4dd104e 0x19f41a986730826))))))) (q (q (q (q (q (q (w 0x19f41a988a10d02 0xb941c683fb104e 0x1a04339866f0116 0xb9627e852e8117) (w 0xf441e680ab073d 0x1104209c2ef071b 0x126416d82dd04fe 0x1edc1ea86810116)) (q (w 0xb3c23188b2904f 0x54445b866b09a6 0x1e540ea84949123 0x11b422c41d58a5e) (w 0xd34413449585de 0x227e0a08430904f 0x12e433c84dd104e 0x5844538602904f))) (q (q (w 0x171c236808b02c6 0xdac1a7837309a2 0xd343408499104e 0x12ec33b89150cf6) (w 0x179447a84b90cf2 0x22520b0c67f07c2 0x124414384fd1122 0x209e27e852f0f2a)) (q (w 0x10c2448c38f07e9 0x16ac0ea4827904e 0x19b433a836d0b26 0x227c41348958972) (w 0x19ec0b084fd112a 0x23d41ee83df122a 0x11b404541618cfe 0x10bc1b5814109a2)))) (q (q (q (w 0xd343408499085a 0x12ec33b89150cf6 0x58447a84b90cf2 0x164c1c883f08117) (w 0xdbc1b681d50b56 0x10b427e84b9069e 0x19fc33686750116 0x22e0b088f5122a)) (q (w 0x14ec2a082dd1259 0x19dc33c84991232 0x180c47a84bb0972 0xfec20084030d02) (w 0x137448a867b0116 0xbbc1e8408b869a 0x75616d827e82c3 0x21ec1b6c43d0929))) (q (q (w 0x216c33c867d06ea 0xc3c18584d086df 0xd4c1b686768b27 0xd34340854f0976) (w 0x1edc42d8679121e 0x134a1a9c08b0cfa 0xf422d5c4d7062a 0x92c07a482781a6)) (q (w 0x6c11384f50ee6 0x11bc23081c911d6 0x134417d80d503ae 0xce41cd87a709ae) (w 0x9fc01f832b05be 0x15fc21e836d0912 0x14b42a784bb0cee 0x216c33c836f06a6))))) (q (q (q (q (w 0x19f43db83d5069a 0x19fc1f085e50116 0xdb64698353921e 0x21ea1b7c21b09b1) (w 0x12641ba82dd1196 0xdb433d808b0cfa 0x20bc1a98931071e 0x21e421e867686db)) (q (w 0xd3401f82db04fe 0x20bc498838f0cfa 0xd4e1a9808b06da 0x13ca1b6c43d0911) (w 0x241a417c503072a 0x153c25c8679087a 0x19f41a6867711ae 0x1a0404588f70cf6))) (q (q (w 0x22e43c83530802 0x22321a9c50509e9 0x145242dc14702ae 0x15e42d48511034e) (w 0x15e61c784f2834f 0x24a2d4c0d507a5 0x35443a4879867e 0x1f0a3e5c7cb01b2)) (q (w 0x74a3e1c0c101a6 0x119426284c9066e 0x22e045867283a7 0x1f7219bc46f089d) (w 0x144428a846306de 0x940cd444f8b8e 0x21d617783cc898b 0xfa43dc151058d)))) (q (q (q (w 0xf32446c8cb05ba 0xfc177873f0632 0x227e0d4819a912b 0x2472450c23f0459) (w 0x116a453c2b5057a 0x10ca459c461061e 0x11cc49248d386e2 0x1df42a085ab0a0a)) (q (w 0xdc433d84990fda 0x1264440842306d6 0x1d0c0df48f98ce6 0x19c433f834d11f2) (w 0x19f429586690f6e 0x19e428e86810a46 0x1d0e04586730a4e 0xdc429588a70cd1))) (q (q (w 0x1edc33987430cf6 0x7540df47438116 0x229e24c87ed09d6 0x18741b581510fb1) (w 0xaf433587dd0846 0x19fc4948499056a 0x14ac33487b70ce2 0x149c33c851d0d02)) (q (w 0x1d0c1fd808b0ce6 0xdb419d827e8847 0xbec1e84743887a 0x243e2c983cc91f3) (w 0x245618983190ef9 0x74a487c499121e 0xb1a48ec42d07fa 0x180c33587dd028e)))))) (q (q (q (q (q (w 0x150414382a10536 0x187441b84910537 0xf541f085e5119e 0x19dc33d8371123a) (w 0xfc44a8303121e 0x1a04339866d0cea 0x10b23eec67d0cf2 0x1a0429586691102)) (q (w 0x187248ec3710a3a 0xf4214dc0d30536 0x169c0b9829b059a 0xf741f085970bca) (w 0xccc48e83d507be 0x19d4479837505c2 0x229c33d83950cda 0x19fc2a584230fba))) (q (q (w 0x147434085270cf2 0x14ac33485230cfa 0xa6e1a6808b0ce6 0x23ac282822709e9) (w 0x1cfc13f84710942 0xb3616d843d05de 0x124429d84eb04fd 0xb6c1668677106e)) (q (w 0x1f74453867b0536 0x108c2a5867f069a 0x148c33e852b0cd2 0x149c33c851d0d02) (w 0xb8214dc08b0ce6 0xfc0df8395124e 0x13ac29e41bf8932 0x104413f82a108e3)))) (q (q (q (w 0x6fc16d82dd121e 0x51c3e141bf8932 0x1794069861d01fe 0xf541f0860307a2) (w 0xe54170842d081a 0x19e4340867f007e 0x9fa3e1c3fb0cfa 0x43c14284f11202)) (q (w 0xe6c3b387a7038e 0xf541f083cd0bca 0x19dc1508465085a 0xb6c16e82cd0822) (w 0xfec339867f0f86 0x1a0433c81bf0cf6 0x5cc44344f18cfa 0xf7419985970b4e))) (q (q (w 0xe5449482e107be 0x19b433a803f11e6 0x19e429586690cfe 0x5ce291867d0a4e) (w 0xa1429e84ed04fd 0x43e15081c7021e 0x43c3d3839b10d5 0x19dc49488370922)) (q (w 0xb7416682f10822 0x13c4171817305b6 0xd340df867b06e2 0x14ac334854b0cfe) (w 0x149c33c851d0d02 0x22c33985230cfa 0x22e14d83fb0846 0x43e06a80d10f4d))))) (q (q (q (q (w 0xe720b9c47104fd 0xe320dfc32f0012 0x104a142c2dd0616 0x11b4438429b85ba) (w 0xb4427142cd85b6 0x104e25189188667 0x108e2bb85830375 0x10c206cc0d911f1)) (q (w 0xa40cd447186e2 0x1222271c45b08b2 0xf5427f44f18936 0xebc1a087288aef) (w 0x169e24f82e08b07 0x150214ec29d0a7d 0x1f0e2508729855e 0x12223eec3211235))) (q (q (w 0xabc475483788a2 0x1f0c3014887855a 0x1ea2453c3fb0806 0xc4c16647a982b6) (w 0x14fc4438602859b 0x18ea479c3fb0806 0x3043e3463b820e 0x246e252853c9203)) (q (w 0x186a3fdc7fb09e5 0x13c4396461b8642 0x2476193878b0882 0x186e1de861b07e1) (w 0x1162492c49b05c1 0xe4c1de492785ea 0x24ae19382e09253 0xf42496c1dd0391)))) (q (q (q (w 0xda23a7c2f70e9e 0x1a43d3493180d2 0x218c335493580da 0x24e62908658926f) (w 0x1e2c3a7890b06cd 0x148c42e493b85ea 0x24fe32c8678927b 0xc9c428c74110a1)) (q (w 0xf54045866f0f16 0xef400b81909283 0xe4c30d4017877e 0xf544a086710323) (w 0x19f4291808b0cde 0x24ec05583d09287 0x64249dc89705ea 0x250c49d86710f6e))) (q (q (w 0x19f4291808b0cde 0x4f609e82468323 0xda2123c36b1185 0x1ef41cb89350fba) (w 0x225c17a838f071a 0x10b23eec6730cfa 0xdac12387dd0f6e 0x19cc045866f0322)) (q (w 0x91e47a867c8323 0x19cc33e81911279 0xf5445889408323 0x12f42cd83328fbb) (w 0x1fb434084fd11ea 0xe341c783a90756 0x113417a87dd112e 0x148c045866f08f6))))))))) (q (q (q (q (q (q (q (q (w 0xcce25f867d0ce6 0x22c41ea891d10a1 0x22c33783d5048e 0xb74174838c848f) (w 0x1160228364897b 0x10ba2cdc32d091e 0xe5c1e7886b0f96 0x126c170859b0f4e)) (q (w 0x19bc33f874f1036 0x22f412384410116 0x19fc1998247097a 0x91e339808b0cde) (w 0x1edc1c988b10c35 0x148c0c882470ce2 0x22c337867d0ce6 0x91e28c82e48323))) (q (q (w 0xe341cb89350f79 0x1792172c2f5112e 0xf541f083d1021e 0x13c619384f08667) (w 0x1f762cd874f0f4d 0x6b41b380210335 0x249c17a846110d7 0x19bc0c888bd8506)) (q (w 0x66a461c8b10116 0x6b446183330006 0x19fc17a892708c2 0x22c33781910506) (w 0x19e4290861a9187 0x19cc1c9808b0cde 0x21ac22c491d9162 0x2474338486b88c2)))) (q (q (q (w 0x13f43ca491d8cfa 0x230c3db891c8f2b 0xe3c1e948c38322 0xc8402383f10f96) (w 0x19da1f8c36106ce 0x148446187cb8cb2 0x64633e81910cf2 0xfa461c2dd0821)) (q (w 0xe64170491d85d2 0xbe417587a7007e 0xaf4466866a9283 0xcec40648cd856a) (w 0x19bc3ad83669287 0xc643ee49458116 0x1cfc3a6839b062a 0x1f7617a843d112a))) (q (q (w 0x19e43da87230ce5 0xc9c24448958fba 0x21ac175894106ea 0x10f4216836b0b36) (w 0x19cc451808b0cde 0x233444d486b8322 0x19cc396842f1137 0xcb41b2486b90d6)) (q (w 0x252649a87a7128f 0xdac1bc874f0b8e 0x247648e83cc9297 0xe041b382ed1291) (w 0x33c0784949926a 0x19bc44a87b6819f 0xc9c39c48958116 0x252449a82e10e73))))) (q (q (q (q (w 0x14ac33482b50b72 0xe6c339894b0a9e 0x22c337891d072a 0x149c44a885c8b73) (w 0x1cb42dc86790ce6 0x19fc3db88950cee 0x64433d886b07aa 0x21ae19e84d08b73)) (q (w 0xc9c01f83c506c1 0x252e1d3803e912b 0x1cfc27882eb05c2 0xdec3f0494d887a) (w 0xdec3a786008fc3 0xe541ba82e1091a 0x204a300c91d0736 0x146c32c481386fe))) (q (q (w 0xb6c47146598cf2 0x147430d867091c7 0x7043fd461b8ce6 0x238e16f892311c6) (w 0x126448a83f305c1 0x1e9c01084609247 0x1e2c4348366929f 0x110c42c486985ea)) (q (w 0xc84194810f0ce6 0xfc4339410f8f16 0x704464842f078a 0xfa433c851b021e) (w 0x64416d82df112a 0x1a041ea808b0cde 0xb841ca803e821f 0xf54087885087e3)))) (q (q (q (w 0xf9a087c3d51162 0x14da221c2db05be 0xc641f34851819a 0x2236446894d074e) (w 0xe9c279845110d9 0xb341f348958762 0x110c4468871112a 0x22364a583e6859b)) (q (w 0x218c335836f11b9 0x2256186831906ce 0x22341d883a70cb9 0x21fc166889507ce) (w 0x16e40c8808b0cde 0x43e1ea88b1021e 0x225c49d83950fc1 0xb6c174886c859b))) (q (q (w 0x180419383f08cbb 0xd9c485836087e3 0xfc41bf82e90e9e 0x19dc32c891d0736) (w 0xfc6045866f059a 0x1a02300c33d0cb5 0x253c1b343f187e2 0x166c17089410732)) (q (w 0xe6601f843d09e2 0xfc1c787b70c35 0x1edc045866f1162 0x196611d822c8c37) (w 0x86c26b833d10d9 0xd9c1b088630cd6 0xb8c44183c08cb7 0x113e457844e90ff)))))) (q (q (q (q (q (w 0x13cc228886b10e1 0x218c1b2844f09f6 0xb8c486887f0cd6 0x10bc45785c70cb6) (w 0x1edc338808b0cde 0x206a227c6810c36 0x19bc22788bf0c02 0x22c4340861b0116)) (q (w 0xfc4468444f8f6e 0xad428e88d48c03 0xc84335861d0ce6 0xd9c1b0886300de) (w 0x33a30dc8af0b8e 0x864475861d016e 0x164c3bb849d116e 0x2524002861b061e))) (q (q (w 0x10ec0a0837f05ba 0x171c24b85e50062 0xc3c43640b7915e 0xb6c34080b710e2) (w 0xfc4227860106fe 0x19bc2dc8191021e 0x10ba05bc67f0116 0xd9c1b080470666)) (q (w 0x43e045866f019f 0x128c0e0882f05c1 0xbd440d837507e3 0x21f4045866f021e) (w 0x12641cc881a821f 0x113e205853e8733 0xf4a087c10f11a1 0xd9c49a839b01a2)))) (q (q (q (w 0xbd41f8881a8c03 0xfc61c183990c02 0x21b430e84a31265 0x186e1c1836700de) (w 0x135c40d8505066d 0xe0c25188e309a2 0x8ec22743378f6e 0x86442d88eb0c06)) (q (w 0x114426884d9094a 0x70428184f709e6 0xb84281890d09e6 0x1edc30d82e3066e) (w 0xe0c1cc83f10ce2 0x125c45785e50b8e 0x43e045866f021e 0x43c1bf82e9019d))) (q (q (w 0x33e468808b0cde 0x86c19bc4990b55 0xd9c431866b10da 0x25121ccc37f05b6) (w 0x23ac43185050af2 0x12940e082190cd6 0x1edc3be877706de 0xc3c17685930ce2)) (q (w 0xc421d839905d2 0x225445785e50b8e 0xb741bf80cf092e 0x16e433f80b7021e) (w 0x2de0c8808b0cde 0x1a02067c4fd0a21 0xe7a087c0b711ca 0x1e9c00f8859074e))))) (q (q (q (q (w 0x1e2c49d8367008e 0x10dc333419185ea 0xf44055889685db 0xbb42f2439985ea) (w 0xc9c02e861d0e82 0x1e2c49d836700de 0x10cc3a2836b0b8e 0x19bc33882f50cf6)) (q (w 0x19f429188550116 0x6a422f42ed8ce6 0x1504443846f09a6 0xec444b41a98932) (w 0x132c17085450756 0x6b444388bd06f6 0xa0c2308459092a 0x43c1fd82ed0352))) (q (q (w 0x2dc33984030c06 0x19c4045866f05ea 0x2bc053885885db 0x122c19681c887e3) (w 0x126445388810912 0x110449e893f086f 0x19f429182ed0cee 0x19bc05b810f0ce6)) (q (w 0xcb419942ed8116 0x6a417283690cfe 0x6a61ea82f51276 0x74e21483df03a5) (w 0xb96220843710b9 0x180c33e85230352 0x2dc1fd86730806 0x13120d4c08b0cde)))) (q (q (q (w 0x118422c83d1035a 0xa0c3e583d505ea 0x19c417681a90cf2 0x148c087808b0cde) (w 0x1d320d4c6730cfa 0x5a176c4590632 0x19d400bc5890b2a 0xcce1c9808b0cda)) (q (w 0xffc19983770865 0x6a433d844d07fa 0xcce05b867d0ce6 0x10a614382ab1131) (w 0x5e2198377002d 0xccc21b89050fd9 0xe4c05b852307f6 0x19bc339867d0352))) (q (q (w 0x19bc172810f0116 0x2dc291810f0116 0x104a172c6730cfa 0x1d6c436433385be) (w 0x148c42a83fb0666 0x19cc1c982e5016e 0x19bc08781a90cfa 0x129447542e58116)) (q (w 0x23cc17085410a12 0xfec237846d110e 0xb921bbc4030c06 0x6a41dd87b70eba) (w 0xb961a182e08353 0x8fc22c81ad11d5 0x13e427982eb1166 0x5a209c43d007e))))))) (q (q (q (q (q (q (w 0x1f743388413071e 0x113421e84370cf6 0x22c337866d0cea 0x2dc45383fd07fe) (w 0x5e08781a90ce6 0x126433f878d0cf5 0x19a441e888109f6 0x19dc08780b70a56)) (q (w 0x11cc1bf877c889f 0x15042758887007e 0xfec21b84990fda 0x217201fc4030c06) (w 0x19cc01f8017089e 0x19bc05b810f0352 0x10a429f40178116 0xbac0fd82e10a06))) (q (q (w 0x22c337886d09b2 0xddc201860307f6 0x6a400b88a311ae 0x1d7405b810f0ce6) (w 0x10de41882e08853 0x704417844f8cba 0x23f416f8330898b 0x15e626288bf086e)) (q (w 0x19e429384290f95 0x120200bc673002e 0x1f743db418b8316 0x14ec0c284aa8853) (w 0x211c49384eb0336 0xcc41708003062a 0x4f2240c3950672 0x304240836900ba)))) (q (q (q (w 0xbd449d889707a2 0x6a400b842907aa 0x19bc05b83fb021e 0xf543db82cd0116) (w 0x22c33780170352 0x1cb439181d2827b 0x19dc087852d0cf6 0x2dc1fe86750cda)) (q (w 0xfc3f084c483a7 0x4f42f288c103a6 0x19bc33f87b707c2 0x6a408783fb0116) (w 0x2dc33984030c06 0xe8200bc01707aa 0xefa03ac93500ea 0xe4c3ad413d8726))) (q (q (w 0x64403a867106ce 0x19f433980b70856 0x646045866f002e 0xb8c17a89290ce1) (w 0x9a43f841a986ce 0x29c04280f101de 0x179405a812b0262 0x1874155814b0a7e)) (q (w 0x6a4431806f0cd6 0xfec045866f0322 0x43c00b842b0282 0x2dc33984030c06) (w 0x64600b88dd0cfa 0x4ac09880530229 0x179433580bd0556 0x504099814b02a2))))) (q (q (q (q (w 0xbd43a088268353 0x4fc19088ee83a7 0xefc17180c106d2 0x74c3388393077a) (w 0x23342f281a90c3a 0x10ac0a08075092e 0xb841fd867d0a46 0x180c0c8837d0702)) (q (w 0x43c05b86730806 0x1d6045866f002e 0x220c1608109027d 0x220c49b81098182) (w 0x10e43388393077e 0x1d424b88cd0bca 0xb8433e842b0282 0x180c0c8837d0702))) (q (q (w 0x5c05b86730806 0x5c46e808b0cde 0x24c0d8888680eb 0x14c0968191812e) (w 0x6442a041a9900e 0x10e4170833d067e 0x19c417482f70f4e 0xd9c17181a91252)) (q (w 0x1d442e419186ca 0x1d6339867d0a46 0xe043a088c105c1 0x74e17a860106fa) (w 0xbe43d381090781 0x5041b381a905c6 0x74c33888cd0856 0x43c00b84970bca)))) (q (q (q (w 0x22c33780b707f6 0xdd415784aa8213 0xb84281853b0a7e 0x12aa0e9c37d0702) (w 0x2bc1a481e70826 0xaac2a0812b0262 0x218c49a866b016a 0x50424b85e50212)) (q (w 0x100c30181d3002e 0x19bc05b83fb021e 0x1cb444d41098116 0x1d446e80170212) (w 0x64203ac673002e 0x125c2f2842b0282 0x180c03a83830cfa 0xfec08786730806))) (q (q (w 0x5c045866f016e 0x9a43f880f08213 0x4ac1678085014e 0xaac10d853f0262) (w 0x218c49a866b016a 0xfec045866f0212 0x19cc20186030282 0x43c24b85e5016e)) (q (w 0x15e2042c075002e 0x19cc01f82db11ae 0xd940d483308213 0xc3c1bb85788323) (w 0x644431866b06de 0x21401f810910da 0x1d445785c70706 0x19bc33984030c06)))))) (q (q (q (q (q (w 0x5c0a083fb0116 0xf3200bc10f016e 0x21b201fc2e90736 0x1d616d830d122a) (w 0x5a042c5050a79 0x10f43a640178232 0x9405581748117 0x1a4c25c8688816f)) (q (w 0x43e25a87828213 0x123a08cc2670d31 0xd9c3444191887a 0xda41be83308353) (w 0xf441d3875283a7 0x131a166c81f05ee 0xa54163433f8962 0x100c490426384c6))) (q (q (w 0xdde1c2879686eb 0x18f21d0c3270e75 0x6a21e0c00d0016 0x1722087c4b5021e) (w 0x1ec4107842d06e6 0x199c2a6854907aa 0x69a0d4c4b50d2a 0x12ec2a48409080e)) (q (w 0xf543478687096a 0x1a6427e81a90606 0x12d434a877d0d36 0x1a4c39f86970626) (w 0xc3425d86910972 0x100434641a78632 0x1a440f8845e8353 0x1a4c3d884b70cce)))) (q (q (q (w 0xc4c18683190efa 0x17240a787448607 0x15343c180710c3e 0x1a241b386670d12) (w 0x6a434d83030d2a 0x69c189830d07aa 0x840f9889e8353 0x187c44985c883e7)) (q (w 0xf543a9878300e2 0xc3416e854d0a92 0x199c0d481a70d12 0x6a616f886c834f) (w 0xcf4181c1f509ad 0xd841b381a905c2 0x12c434a8667034e 0x6a634984b90d12))) (q (q (w 0x1a6c2a6854910e5 0x102600383c0880f 0x21da209c1ed0ccd 0x1a6c27e854b0a92) (w 0x1a5c0d484910932 0x15241ea80ce8853 0x1344067c4630d2e 0x1232215c6990852)) (q (w 0x248c199833b0826 0x10a426b842b0d36 0x104e34681a90d32 0x10a61d883a709e5) (w 0x13cc0fa848309ad 0xc9c17083b1074e 0x104c0d3836106ce 0x199c25d86890352))))) (q (q (q (q (w 0x7ac333442b8d22 0xb8424d84d70afe 0x10ac21e84610852 0x6a60d481a70826) (w 0x1a14341814d0ed9 0x1a342a682b70576 0x199c03885c900ba 0x43c30f84b50d12)) (q (w 0x1a5425a868906ce 0xafc30f410f8352 0x15342a4888e829b 0x1a1427f861e8353) (w 0x199c0f5c2b7057e 0x43e087836b07aa 0x199a209c88f0d35 0x10f4214442b857e))) (q (q (w 0x125e29b86828903 0x1a5a255c07706d1 0x196429f44c59252 0x15241ea8412898f) (w 0x7aa209c68d0a9a 0x1dc1b2836b07aa 0x13fe21484c483d7 0x21c22bcc23b0a7d)) (q (w 0xa0c27b82bb098e 0xf5427f44c788a2 0x131c08782e30a9a 0xec41d78009021e) (w 0x1a540d382e1074e 0x1a4c25b86910962 0x12dc34882f50d16 0xca4196868d0d26)))) (q (q (q (w 0x7ae08781eb06b6 0x1a5c194c9290d19 0x7ae0f58666898f 0x43c17183d51251) (w 0x135a27fc68b0a9a 0xdec24d848d03da 0x1a4425986950cce 0x7dc1b24595864e)) (q (w 0x1a5c194868a8b73 0xca617a82e3087a 0x153419485b9091d 0xf542ca8667064e) (w 0xdb42634329821e 0xbd434583290686 0x15341ea83270b2a 0x1a32194c10f05c6))) (q (q (w 0x1a0a263c69709fe 0xaec34d86851112 0x1a543338923056e 0x179c34c84b30296) (w 0x131c17a87410d22 0x131e194810f0a92 0x131e263842b0c3d 0x1a1434182211159)) (q (w 0xadc15d84f70c3e 0xe9c1d8854b057e 0x248c34d81a705c2 0x1a4425986950cce) (w 0xb8434684c70902 0xf9a194c1a70652 0x1a4417a81a7075e 0x43c1948693096e)))))))) (q (q (q (q (q (q (q (w 0x1a4417a8442898f 0x43c1948693096e 0x1656156853e89ff 0x1a6c30284a50782) (w 0x11bc21784010806 0xb240fd83c189b2 0x1a542a6854907aa 0x12dc34882f90962)) (q (w 0x1a3408783290d26 0xb243e783b1098e 0x1a4c25886950a92 0x16e60d382e10652) (w 0x15342a483d50781 0x1a4417c84b10d2a 0x43c1948693096e 0xf061d884c70d1a))) (q (q (w 0xf04102853f0959 0x69c17083b1098e 0x1a4c33384b10d2a 0x151420343c18652) (w 0xf542dc82870782 0xb841d884c70d1a 0x199c15b8685034e 0x187c15b868502a2)) (q (w 0x7ac27f83311022 0x104a1e0c3290cce 0x72c0fc440786d6 0x129421482bb08ae) (w 0x13141d8853b099a 0xd7c1bd82e1080e 0xb8c0d3854d07aa 0x12c434a866703d6)))) (q (q (q (w 0x12dc34882f50d16 0x1a3408783290d26 0x1d520f5c3c1098e 0x83c34285c906e6) (w 0xf5426c820d841a 0x12d434a854d0a92 0xca60f586890cce 0x1a121b9c36b0aed)) (q (w 0x199c1948373056e 0xdce0ca845a8653 0x53633383290299 0x12ec3488849019d) (w 0x1a6c0a683a70d32 0xb841d783b10fda 0x1a4c25a8695034e 0x33e0f586890972))) (q (q (w 0x1a540a6c49b09ad 0x83425c8693096a 0x1a54333854d0a92 0x20dc26941a7896a) (w 0x43c0d38339041a 0x1a5433380cf0936 0x1a4c25d8691096a 0x15340f586890972)) (q (w 0xcc2067c3d50a92 0x158c2a7410f8672 0x4b40508130834f 0x6760d6819c8143) (w 0x7ae1b6843d1205 0x162106c1df09ad 0xca6094812b03c6 0x11aa1e0c32307ed))))) (q (q (q (q (w 0x162c2da82250a3e 0x5542ff4407846e 0xbdc03683668827 0xf3405b83d085ef) (w 0x12b63eb846088d7 0x13160c282050f59 0x13ca263c0a902f1 0xd9a266c4f91142)) (q (w 0x1d441b3410f821e 0x153618682fe89ff 0x1dba2bbc81907a5 0x6b40cd458b857e) (w 0x19ca2dac45908c2 0x56c2f8458b8b16 0x171e05a80f28b73 0x180646783ad01e5))) (q (q (w 0x16d22c5c4150b15 0x24b4244460385de 0xbd4230461b891e 0x19763c882ca8cb7) (w 0x2162334c2f50b69 0x13fe17a880509fe 0xf161d383c50ea5 0x19be18c830f07a1)) (q (w 0xf4c1e780230a99 0xc0618683008a9b 0x19d6245833d091d 0x173233bc55f11a5) (w 0x122a33cc623029e 0x54433c467b893a 0x190233fc1410136 0x1a06006800b000e)))) (q (q (q (w 0x1632343c3a9073d 0x1a3e00680070016 0x1c005800d0c89 0x1016202852e8e47) (w 0x1d4627a88450ee5 0x1d560d5823904d9 0x116a3adc43d08c1 0x2004286475d887a)) (q (w 0x1dde25284c48edf 0x142a3c1c38f1075 0xf842f8450b8ede 0xf84398476f8dee) (w 0x1e5e24c84d28e63 0xb822bbc39b0aed 0xd1402d47a7872e 0x23b23dbc0910132))) (q (q (w 0x19c2c647cb89f6 0x132c1c447cf80d6 0x1a3a18ac343062a 0x10423ebc209040a) (w 0x1f761d988ff0682 0x19ea400c49d0919 0x1b42c64807837a 0x864347481180d2)) (q (w 0xc40784819842a 0x209e2b182ca903f 0x18aa418c84505c1 0x245c3f648378a3a) (w 0x141414e483d8932 0x148429486330c42 0x20dc31b883d0c5e 0x14f43ee8540853b)))))) (q (q (q (q (q (w 0x20de252820c8fbb 0x1ea242ac52b11f5 0x158c16347a98b16 0x217624c853c90b7) (w 0x18aa431c38705c1 0x154428a486b8802 0x2164316426784ce 0x21c6318864d0966)) (q (w 0x21ce18c830d0e7d 0x65411680090c35 0x147420285fe90ef 0x1016057862b025e) (w 0x10122cdc59b0b19 0x1fec27d850f0492 0x18dc464859b014a 0xd1c1a48343093e))) (q (q (w 0x18c41b685590922 0x10f416f84f1064e 0xf5c1de44058c6a 0xef6314838f0f0a) (w 0x1a3c237887708b5 0x123c0f581dd113a 0x17fa2cdc43d06da 0x10fc0ed812f114a)) (q (w 0x188428e82210392 0x1a3c23784d483b7 0x121c0ed88070fae 0x76c410848a83b7) (w 0xcb428e85510802 0x79409785fe83b7 0x1244257829303ce 0x138a21fc6370a3a)))) (q (q (q (w 0x6140de84d588f2 0x188c1f082668faf 0x6dc07a82b70bc6 0x7240ca845b036a) (w 0x10fc2bf87d70d1e 0x131c056862103b6 0xd6c196858d0ee2 0x18ac31b85510b36)) (q (w 0x13ec28383b70a06 0x120442283bd09e6 0x18d420282e11072 0x10f417a82f905d6) (w 0x107c3a341db85c6 0x15640ed862704cf 0x18c4438862b0c6a 0x116c459846f05fa))) (q (q (w 0x10f434781c9032a 0xef6310804d03b6 0xcbc2a082df1191 0x2a41de81d90e86) (w 0x10f400280b10452 0xef6026848703b6 0x23243fd85050459 0xbec19782df0caa)) (q (w 0x76c02683bd0b1a 0x150446443bd887a 0x1d0c19782df0caa 0x76c21e83bd0502) (w 0xe72140c04d090e 0x16321dec2fd000a 0xef2202c2fb0736 0x13e4422840503aa))))) (q (q (q (q (w 0x10f4243804d0502 0x65430e41d583b6 0x8fc250868f0503 0x6fc27984f91192) (w 0x76c16e82ef1166 0x10f40ea86750916 0x188415d84e2837f 0x1a3c33d8479087e)) (q (w 0x19d417088390916 0x18d431b8551087a 0x11bc140845a887f 0xedc21f8185095e) (w 0xe5441784f30a0e 0xcbc001804b05fa 0x19d40df82e10c56 0x76c21e81d50916))) (q (q (w 0x13cc283859a837f 0xb7c4228395105e 0x61c26a41d5887a 0x143c11684f48503) (w 0xb8424d849f0502 0x7140e382fd03aa 0xdb40ed80030012 0xa0621e81bf091e)) (q (w 0x10140ea85a71191 0x6fc1b6843d05f6 0xef424f88c883ab 0x188a1dec43d05c2) (w 0x178c15b82611116 0x18840e4861f01ea 0x15441138239047a 0xdb40ee86371086)))) (q (q (q (w 0x211424082df091e 0x18e42f14405887a 0x6d41c783ad01ea 0x1264281847909e6) (w 0x9c1de8481080a 0x18a446d82fd003a 0x18ac20f828103aa 0x76c31382e3087a)) (q (w 0x7560df836d0c6a 0x6fc24781c50c39 0x22142f141db887a 0x13e405b80a501ea) (w 0x65430f861b0456 0x18c434785590356 0xdb40ee84990a0a 0xa0627d843d091e))) (q (q (w 0x178c1ed87df0c3d 0x154405b80a501ea 0xa0431b88c90ee6 0x76c2c687fb09f6) (w 0xbcc18888b30c52 0x75416e830d05de 0x6fe21e8635037e 0x75624d846d05c1)) (q (w 0x75423c82db03d5 0x7142da41db8a0a 0x7ae0df843d0006 0x89c2c681990391) (w 0xa0627984f50162 0x1a3c140850703b5 0x11840d681dd090e 0x7ac0df873f087a))))))) (q (q (q (q (q (w 0xad439e862283b7 0x13ec39f84630392 0x187c31a86370aa2 0x7ac0c482810a0a) (w 0xbce21e81bf08c2 0x18ac3c2851f10c9 0x6643b0858d0736 0x232431b838f05e6)) (q (w 0x62414085070a0a 0x7ac0df843d08c2 0x76e0ed836d0642 0x7ae27a88450a1d) (w 0x76c34781bd0c39 0x1cfc21e8461035a 0x193413341db837e 0x1634196862b0c4e))) (q (q (w 0x89c310861d0332 0x1a3c2ac850509ea 0x126425086350c62 0x6fc39f8461035a) (w 0x10f40ed848b091e 0x62415d822c84cf 0xb7428784f50c3a 0x1cfc23081ad08f2)) (q (w 0x19d42578189037e 0x10f40ed848b04ce 0x98406384ac8503 0x9400d80f50bc6) (w 0x18a430f84610b6a 0x104025812e81eb 0x17fc07a81990b1a 0x18841ca862b0526)))) (q (q (q (w 0x8ec11c823d09e6 0x141c2a8829d044e 0x1a3c41c8481108a 0xa0433d81d50c6a) (w 0x11840d682670c6e 0x124424781bf0e7e 0x3d621e81db0916 0x75434782291089)) (q (w 0x1cfc23081ad0cf6 0x10f40ed848b037e 0xb7404541d581ea 0x8a434784a11192) (w 0x1cfc23081ad0162 0x10f40ed848b037e 0x143a045c1d501ea 0x12ba07ac68f0942))) (q (q (w 0x211407a81890a0a 0x19d40ea808b09ea 0x11840d681db0916 0x22e21e81bf0e7e) (w 0x18da07ac04b0229 0x1c820dfc6210a3e 0x15120eac5550ab6 0x17ea0edc8ff055e)) (q (w 0x17ba113c3d707b2 0x2c4118423b87c2 0x1ba2118c23f09de 0x2152113c2270476) (w 0xd2402c423b8806 0x99e045863284c3 0xa0616d83310e55 0x170a149c5850b39))))) (q (q (w 0x165214ec15102ba 0x127c2a042f38a0a 0xc4605d80f885fb 0x165207ac0a101e9) (w 0x162c2a743498a12 0xf6628482e0877b 0x20721edc2b70ccd 0x160c3ee853f0686)) (w 0xc7407c44058626 0x21fc4770632 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11326598117525976858630),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(11,1425502),(31,8966090515553747280019),(34,936862535503929483),(58,9335137988118201360585),(61,16443482301),(66,1139544312226742453),(69,1094503917570736158),(80,8117414157133615882380),(91,116009685147786),(95,121508719665298),(103,14563532854),(108,1040450275608092807),(122,4462632773285693789005807826985100),(132,128656685785142),(135,8634008583232654786698),(136,102265185861787),(137,806211407535628314),(140,35737953550361),(158,4243174525351855054870),(166,1085496716772876464),(176,1040450275608436886),(182,1324114368224616454),(185,626471110829865672536963514556),(186,91819019944070),(187,94018043199622),(188,98416089710726),(189,124804368777350),(190,14905419600110310195234),(191,92918531571846),(192,95117554827398),(193,99515601338502),(197,876498424257900584413914808362),(200,1094503917571096746),(205,95668787273862),(206,128108541042822),(207,126455515504774),(211,67077592039489),(212,563010982424281168),(221,1342130966025822218),(223,1135009371282956318),(224,15705358563),(225,1062978718233223343),(228,837765199746654346),(229,1053944578930204810),(233,70729872118832601561677962),(234,2064513),(237,9335151509361906786461),(245,1135040711928217778),(249,11879637135),(262,1085497266528559277),(274,11289920815357093109778),(275,14362542169),(278,102266662445202),(279,133053390684339),(280,134704335896755),(281,133053390676114),(285,423388398255300637),(291,4722929499351238410332),(304,1067447679351627914),(305,4722929499347882516512),(307,1058472916629209118),(319,1062978719843991756),(320,1053956125748215946),(321,16242262243),(322,1089989871509577929),(329,2711851),(333,1089998117913944265),(334,86871082803233),(358,968387729405624455),(360,194620672491619),(363,1067481768574460076),(364,14794739153262386675778),(370,130306356682952),(371,391843406298734618),(374,1080990919330308294),(377,1139544311152943261),(379,968388282986668167),(382,1139539913106628796),(384,1035947225669755014),(385,1085497266528444559),(392,65288783476248604570755208),(394,130307765969102),(402,12175328513094859710474),(404,544755278406032920444406988938),(409,1139543762806735053),(411,1139543212648112304),(415,4722929494952654798896),(420,1139531666299461789),(425,1139544311555596466),(427,3948026620171965292614),(438,1094504467595583690),(439,1085495067505336465),(441,1044962122311000233),(442,423388398658002973),(443,1139543210634641553),(454,1089989871509602502),(460,1040450275608486035),(464,1058459725644292241),(478,8590934126),(480,36876185524866912287842330),(482,977399330801049742),(492,1139545409590984885),(493,1581110),(504,1040449725315375251),(505,139104060383445),(514,139102785249468),(515,122106046207103513397714962),(516,98967590600758),(521,711654505246343185),(523,48384350666774),(529,262473513392650549699564290058),(531,43432789884945),(532,133605831155925),(533,1302582),(539,9335137995265295384776),(540,118211795427475),(541,8892371093803075444872),(543,70428415323580756971954324),(544,16242229475),(545,14564376781),(546,414381198463688735),(549,13724936103172250435636),(551,626470506293146373128827044047),(563,20106703344301110340738612848971055138),(564,4722929468561154244640),(565,972895730300936330),(568,4722875441310759247904),(576,1094503917571219669),(586,1085494518957662409),(587,6862598652675005603862),(597,932356186829086859),(598,8523413684425008275478),(606,1089989871509561545),(610,1085497268004839597),(611,98416425255046),(614,1094498968359354514),(625,1044962122310992040),(632,1085496717980852429),(639,1040449725315334286),(640,66528238559257),(645,1103514965451964596),(667,409860003831472150),(675,553978492321464352),(678,8486470663288824971407),(690,14351864145614343323654),(691,8486466158039661658246),(692,2312442300355490579888528234397714),(693,14315123789751604543522),(694,15089887040847405711394),(697,3318037),(698,2271889873848535090615370251567138),(699,73450730012249808406995078),(700,1139544860908757171),(701,963869287847886934),(702,14610325770566240092238),(703,1094504467595583658),(704,3186983),(705,14832836817),(707,3186995),(708,14315123807345938333762),(709,95),(710,711649014735487006),(711,1135006073687965820),(712,3187043),(713,132506990485703),(714,1139544860908757149),(715,14942313105852063088706),(716,4501415414540529975327),(719,1035908187906162790),(720,3252579),(721,1089951383434608754),(722,1080944184179867760),(724,968389381894381703),(725,132506990485680),(726,2271899778577775247328590166507564),(727,702641815480746012),(728,80273610948728),(729,1053922586415644778),(730,1040455772025503878),(732,83568924041249),(733,68725584363552),(734,396364600662482975),(738,4243165518152532975642),(739,65288783381671362860073107),(746,7637848342013284106256),(768,534855084593230290777869066390),(769,8523413693780588871814),(778,8855139778499468304443),(797,562999986166915103),(798,80273610948662),(800,837749804301860922),(802,864771402066083904),(804,927821796849270862),(806,1080977170870689822),(808,80273610948698),(812,103916332540050),(813,1040455773166624934),(814,64684615475615000980488224),(816,810746350761476242),(818,968388282987126926),(820,8523413693780991524998),(823,128107534688406),(826,129207784546474),(827,508958440845598752),(828,864777999537930273),(831,515041091276025256220249301023),(832,837768498281513018),(835,133055739748498),(839,810742502202261534),(913,864790096045736000),(914,495439944778072134),(915,126457662546031),(916,1139540462862180509),(918,131956831797359),(919,126454038577241),(920,544997683627237393),(921,837756400163102742),(922,131951596798041),(923,6420237140058287759494),(924,1058459725644046478),(925,932357836364963985),(927,1094503917638443206),(928,119311441690777),(929,8966180598543021744334),(930,508958440845213713),(931,576521231751929915),(932,576527830096863326),(933,544971292731129894),(934,1080990919330169030),(935,972895730972352647),(936,1135040711928258738),(937,977397681265098894),(938,105565532872871),(939,116562259992721),(940,954876934080757899),(941,1094503917571063974),(942,1094503917638443174),(943,3357699270320807403551),(945,932355637073027214),(946,8389509211),(947,968386083359498375),(948,15704998011),(949,131956831281259),(950,3468397745861227175950),(951,10201284697),(954,118211527385238),(955,1139543212312354989),(956,4612109407376003186762),(957,4722929468561154310176),(958,1139543212648366288),(959,1139543212648317130),(960,1581086),(961,950326597759229978),(962,14362591327),(963,138550948356154),(964,1134987379708313724),(965,1040449725382910154),(966,544999334170386520),(967,963857192078991494),(968,117660629778489),(969,14362026038),(970,4722929499351238279228),(971,1139543212648366256),(972,1572993),(973,1085494517078286505),(974,62871780463815627174445190),(975,1080992564033478686),(976,1035941174596984862),(977,1053955573106466846),(978,8486340029205837258813),(979,968389932053233811),(980,50583440990233),(981,132505111175335),(982,1085497268004847784),(983,131957099716711),(984,132505715417264),(985,8855414550312466382990),(986,131957100232815),(987,435806883542358030672054009992),(988,1085489020191482032),(989,129206173802669),(990,131955691233424),(991,1040445877024571527),(992,4501523500931586908186),(993,1139539913106366621),(994,12886417581),(995,17594266632214),(996,65289669010057027776749704),(997,133602609111123),(998,1134993975368638494),(999,6457072074813548388382),(1000,936862532081139847),(1001,4612235524110098776114),(1002,770182610516664346),(1003,72544220187048166131343531),(1004,72846488431803294284185632),(1005,83567246254135),(1006,1139540462124204220),(1008,132505379938511),(1009,129207784136843),(1010,4722911454162376327200),(1011,1139543212648317098),(1012,4722659249284775673885),(1013,517946396499173414),(1014,1139544862318485724),(1015,7084261359569871495198),(1016,134706416525492),(1017,252231819058208793),(1018,544965794837291033),(1019,517946396499173398),(1020,139104060407989),(1022,1085497268072218825),(1023,851250702679670816),(1024,1085496716369961130),(1025,1040445877025054862),(1026,1040449725315760270),(1027,1085496717980590253),(1028,968390482010407111),(1029,4722911482203815600184),(1030,121510599164104),(1031,995413729243439254),(1032,7637663695530959691806),(1033,1085485721589465289),(1034,864759855784550464),(1035,118211594494102),(1036,8892141388778314014750),(1037,1085497268005109960),(1039,65289410570967669760229521),(1041,121510196510920),(1042,4501528034769327579191),(1043,35737886392352),(1044,936862535235395735),(1045,138554908508349),(1046,1139543762471190745),(1047,1139544311555875029),(1048,1094498967956816050),(1049,16913006721),(1050,977398780709625990),(1051,1139543210836074669),(1052,133605831188693),(1053,549489738181656602),(1054,1139543212648267957),(1055,131949650640955),(1056,4612235493320014839834),(1058,133605831123122),(1059,127007620407462),(1060,1099011915513651410),(1061,1139544860908822701),(1062,544971293066723360),(1063,73752592532275843088703636),(1064,3357699267022003896351),(1065,576519582484488271),(1067,3468253615829677219862),(1068,1040449725517127830),(1069,35738154893344),(1070,1139544862318485692),(1071,1139539913509298381),(1072,936862535235395729),(1073,1085484072456257681),(1075,3468343687822224572433),(1076,8634116676221453066444),(1077,86869807964190),(1078,1053956675907190982),(1079,8892393619497793724616),(1081,1094503917571219657),(1082,1040450275608510665),(1084,62871706699349633019265160),(1085,576496490458316831),(1096,7785075489943191248922),(1099,1040450275608510671),(1108,118761685926023),(1109,8486475169637500305608),(1113,127008761258150),(1114,932356186828890247),(1116,4501415413990170116127),(1117,36875705900513246224801823),(1120,626471110239484295984830455961),(1121,121509726724252),(1122,8966158070098450620623),(1123,549489738181656650),(1125,9298253517067185193170),(1132,70126220951341723301773511),(1133,8560329705974331457736),(1135,1040455772629418119),(1136,62870046267194771252543623),(1139,391843957598208031),(1140,3468402267055859392541),(1144,3468379729263694438414),(1146,576523981604765787),(1147,576527830096789583),(1148,1040450275608019079),(1151,139103053611165),(1152,83015275634714),(1155,9335137998015013961932),(1156,2271899778577775247328590166507581),(1159,9335137998014275797193),(1160,576523981604765755),(1161,4612230989720387518496),(1162,1139543212648243401),(1164,1139543762471190740),(1165,1139544862318100653),(1167,1062978719844114637),(1169,1139543212648243404),(1170,1085497818096500936),(1171,1044962122311327951),(1172,4243174525351855054918),(1173,1058462474557808840),(1175,1139540461520126109),(1176,932356186828841099),(1178,932340790176391311),(1180,576523981403512926),(1185,121510599155912),(1187,1058460275534053515)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a1a16bc1e105ad 0x1c449a44d5815e 0xa7614e867889df 0x11a22c2c06f1021) (w 0x154c19f44698aae 0x154e0068660867f 0x1e52203c4df080d 0x107409e44df8aa2)) (q (w 0x166e0de8800827b 0xa122cec3e31181 0x10843b642858626 0x1d618980748843) (w 0x98a2d3c58b002d 0x109447842638aa2 0x69e20d81a6884b 0x19fa20dc55f08e1))) (q (q (w 0x15442a744718266 0x18762af88f68c37 0xfe231cc5570a61 0x111c2334655883a) (w 0x19862ad843288cf 0x10ba333c55d0fb1 0x102c2ce4679882a 0x107620e89288b3b)) (q (w 0xdd220dc4190835 0x106433b4375882a 0x186e28c861a8cef 0x214a20cc4190c39) (w 0x12c198461d883e 0x18660a386188cf7 0x19fe39f843d11b1 0xa601484550339)))) (q (q (q (w 0x6761b283210ca9 0x11e232ac1530c11 0x722343c45b1166 0x1cae2458489009a) (w 0x1cf603e80770b19 0x12be2458675095d 0x1c005800d0b61 0x1d861d583ce8b63)) (q (w 0x246a3b6c48509a5 0x5ea3b8c4a50a16 0x1dce003800b001a 0x14f20bac00d02e9) (w 0x224427b47958a16 0xfd43e585308fb3 0x1f2e259862c87eb 0x14fa3efc51909c9))) (q (q (w 0x1c2d947fb9096 0x5da400c00d0016 0x1922408c00d000e 0x1926006800b000e) (w 0x1f0240ec0fd0c1d 0x41c40e47c18a4a 0x20861918444903b 0x1aaa411c8231151)) (q (w 0x17ba421c5250a42 0x153a425c0cd0186 0x41c2ff48538ab6 0x3fc30341018202) (w 0x179c062868a90ab 0xe0c26c40c59096 0x219606682509097 0xb1a438c4c7079d))))) (q (q (q (q (w 0x5da0a4c25b0292 0x209243bc0d101aa 0x6bc10f48258726 0x79c0f08096843f) (w 0x21fe02e842090fb 0x5b2440c19911bd 0x1741b34883802a 0x1efe03687be910b)) (q (w 0x5b62b5858102d9 0x21320dec1bd0afd 0xb1a2bfc6e90f22 0x21ea443c28f0aae) (w 0x1adc14785570f22 0xc9c24645578c52 0x147c1de487b8936 0x222e2cc86dc9113))) (q (q (w 0xe722abc5570d45 0x221a446c4f9108a 0xafc2ab488f84ba 0x32c2b24557856e) (w 0x224e29b86dc9123 0x23fa44ac46f0f2d 0x226625285410b56 0x1b8c37084a10379)) (q (w 0x226437284b10966 0x158c0fd865c837b 0x10f4459465d8d6e 0x202c44dc6e1032a) (w 0x153a44ec49f05c2 0x1f9244fc6b70ac2 0x158c16447e58aba 0x22862ae854e8593)))) (q (q (q (w 0x1b943cb84b70dc5 0x6540d686e10966 0x152416386b69147 0x211c37048a58f22) (w 0x1b8c23984b709b2 0x1b86251849905c2 0x1b8c44d82fd05c1 0x1b8437284b10966)) (q (w 0x140c282857b1146 0x262370c53f0a82 0x226c37148a38062 0x16ac37284b10966) (w 0x226e28285350af6 0x41c44d878309ed 0x1b841fd88ff0dba 0x152c4528287037a))) (q (q (w 0x1adc143885a837b 0x41c3c146e18f22 0x1b9444e857a8f07 0x14a437184990f86) (w 0x1e442ae858b1142 0x13ec28185050dd2 0x15ee35b853f0a82 0x14d42d5889f0dc9)) (q (w 0x1e1429581070fb2 0x15ec1fd88ff0dba 0x1a8c32e81bd0dc2 0x6f62ab86eb0c52) (w 0x224a2b0c5610595 0xa342bf457b818a 0x1adc35181bd0c1a 0x15fe2bf86b6837b)))))) (q (q (q (q (q (w 0x15aa1d1c3a30895 0x2444373444b8b02 0x88c292888a8b03 0x1976351868b0dce) (w 0x1e4416584c10a25 0x13062a486b70dd2 0x1fdc00a81a102d9 0xa2414582230e96)) (q (w 0x1b9424c86e3096e 0x1ba43c884c10596 0x1a2c373864b0dbe 0x13ec2a086b70a92) (w 0x1a8c32e82870a7e 0x160200ac5570dd6 0x1a8c2c580150ac6 0x560de86290d6e))) (q (q (w 0x9820b6c52504ed 0x4ac097854502c6 0x2b40518189047e 0x8ce119822f0012) (w 0x4bc0b181e704c1 0x2405680a30256 0x15042768231099a 0xa3430682330a7e)) (q (w 0x1a8c00a857f050e 0x5635b85570dd6 0x88411181bd0dcd 0x93a0dec68b0d46) (w 0x1a2c31480c504b6 0x6f400a86b70bde 0x1b742958598802b 0xdc13d40c58c52)))) (q (q (q (w 0x4dc06480cb0aca 0x4d6083852b026a 0x1b7c36482590ad6 0x79e35b868b0c96) (w 0x1b940b183871145 0x15ac0fe81ff0ba2 0x1b2409b813500ba 0x7ec083864b0dbe)) (q (w 0x1b742b181e70596 0xa34144860d11fe 0x1adc34580c50516 0x542bd858b0c52) (w 0x155c37586a3037a 0x1adc31481510c52 0x13ec3f64015857e 0x5615b8014818b))) (q (q (w 0xb8209ac32706c9 0x6f626b87b1068e 0xef2064c0c91121 0xe8c27441e78ac6) (w 0x16442db82d109ca 0x1ff2118c56b0ada 0x543384233908e 0x986281853e802b)) (q (w 0x6f21d1c49909ad 0xa1c3e041bd875e 0x100408383f48983 0x147c08381130a3e) (w 0x75c0f0848c8227 0x13961c2886287eb 0x25a276c0c10a6d 0x90429e454580aa))))) (q (q (q (q (w 0xe1c3fe4557848a 0x11b41c384d88adb 0x15ee2b6892e870f 0x24a2bfc92509ad) (w 0x1ebc382458181ce 0x97416345998ed6 0x1c4425c86d68b6f 0x146c28e86f08ba3)) (q (w 0x17be12e86048a37 0x1bda000c0010449 0x4f2325c7210802 0x27c000465d8182) (w 0x7f4165400182e2 0x18c404587ca813f 0xb9c34d41718f3e 0x1e8c04587a08d17))) (q (q (w 0x1b7e25886f28d93 0x1b8625c84b10da9 0x179a0d3c4b9034d 0x204208cc7db0232) (w 0x149c38845e78016 0x9742e446e38a46 0x11cc26c46e58bba 0x18ba375c2e10dd3)) (q (w 0x21ac31b476b8c3a 0x187c2db86348f0b 0x1f2e14685b68f23 0xb9a3ecc51f0df1) (w 0x33434647db82a2 0xcd448446dd8dba 0x1512298c52f0a62 0x148437a4545842a)))) (q (q (q (w 0x4b2290c6e30de2 0x41c34146e380aa 0x204602b81288ffb 0xd2a371c2af0dc5) (w 0x2ec07740f581ea 0x2ec156812a90c7 0x1f6629587d890d7 0x212a445c46f09b1)) (q (w 0x4b2448c21908e6 0x5742e040f581ea 0x149c38a489382ae 0x3c228dc51b0df2) (w 0x1bca44dc3af076a 0x185a44ec71b0a3a 0x97436c45ef8bde 0x9742d8489f8d12))) (q (q (w 0x342d748a18812 0x1a02451c00b000e 0x13a2452c2af055a 0x22b611188a78726) (w 0x1bc2457c10b0b65 0x4a2458c7150802 0x18220f1c2b303c6 0x100c30448b7828e)) (q (w 0x22fe292869c917b 0x6cc0ebc1d70bcd 0x232615487709183 0x1aa4356880b0d61) (w 0x18bc29486209017 0x51c0a785c0919b 0x1a1e0cd86868b83 0xf9a446c5531119))))))) (q (q (q (q (q (q (w 0x186431b43e7874e 0x1acc21086368c33 0x170420985c2919f 0x170629286328827) (w 0x153c3c3c7d90f0d 0x1884295862a8fb3 0x149428f871e91a3 0x1acc28c86ae91a7)) (q (w 0x14ac357451991a6 0x52c2f548d38a46 0x149437a48d582a2 0x178a469c8d30d4a) (w 0x17a246bc15102b6 0x1a0a46cc5f10a56 0x223246ec68d0a56 0x1942446c00d0ee6))) (q (q (w 0x237e006800b000e 0x238e0a581470bc1 0x238c2f181530bfd 0x17b41f086d882a7) (w 0xf0629383c091c7 0x178a472c41b0de5 0x16fa475c14f02b2 0x170e47585c30296)) (q (w 0x59e0b38211059d 0x23ae35985370df1 0x1be2464c1891191 0xa9c0b348cf919e) (w 0x1acc08386f882cf 0x1e2c19e84d691db 0xb7c1f448ef90d2 0x23c6196893087d3)))) (q (q (q (w 0xbd4176829b0e99 0x23de17a83d091e7 0x5d20e3c1c7091d 0x1b320bac00b000e) (w 0x1ab247dc6a10a56 0xc7c170483f907e 0x1fc43b0850c91fb 0x9c1e488348ec3)) (q (w 0x240e07f86a4906b 0x241642b85370c1d 0x12a4253834310f9 0x19ee19d867a894f) (w 0x229239ec07f0e79 0x107c1ab487d8542 0x8ee20a823a86af 0x16b23b8c1890ee1))) (q (q (w 0x148c41244498892 0x148e29188ac8b5b 0x44a28ac55b0a29 0x107c1e04113882a) (w 0x105615788988783 0x179a089c5550225 0x14ac2e9441f83ba 0xf5c35148258b96)) (q (w 0x1c1c25d86d48d47 0xf5c09e47278e4e 0x1c4425b87089133 0x1c5425b870c8e23) (w 0x22b625d86da914b 0x242635584b70d51 0x184630884b70c25 0x242e37784b70de1))))) (q (q (q (q (w 0x7be24681ef06c9 0x1b4243ac87505c1 0x22b438646d18972 0x1aa429586ee915b) (w 0x1ab425986a8921b 0x17062e08620922f 0x1ac248ec5250d59 0x100c37b46a38d46)) (q (w 0x1c64259870a9243 0x12be0bb84ae924b 0x235646a88d70c45 0x2520acc1590b99) (w 0x17a204ac099023e 0x167a08fc69d02b6 0x1ae2494c5a50966 0x1a44a3492d8a4e))) (q (q (w 0x5660ac85ea925f 0x24c6320852b0ca1 0x24ce05a816301dd 0x1b8c09582ad0019) (w 0x2d4017803111fe 0x22de45b8622926b 0x13da49bc02f0015 0x58c093493b872a)) (q (w 0x10cc26182ca927b 0x1a7429586b88987 0x22f645e86b8927f 0x17fa261c4c30a9d) (w 0x22dc4a0c15702a2 0x1ad40a88626916f 0x1af40a8862c928b 0x19140a8858c928f)))) (q (q (q (w 0x252e0a8893e9293 0x253635e84b70d7d 0x16ca022c04d0089 0x27a2cfc59f096e) (w 0x1f84227409f84ca 0x5e43f381ea84cb 0x5e60bd81770306 0x206a227c49b10dd)) (q (w 0x21b41b082db067a 0x253e2dd86b290df 0x10de16f837b086d 0x100427e828f0c71) (w 0x254e24e84c492a3 0x255635484bb0d41 0x15e24abc16301e5 0x1b44382423f847e))) (q (q (w 0x1b463f083608af3 0x15e425b84bb0da5 0x18b425b862e8af3 0x2b405784f892b3) (w 0x25761ae832e92b7 0x16fe0ae815b0b7d 0x23424afc1510e45 0x20e4207494b9296)) (q (w 0x25861d382e09073 0x224c30481550b99 0x1826147811282ab 0xd9a449c5031275) (w 0x5ec32d493b808e 0xe6617a839908d6 0x66a3e9c2230fa5 0xc7c3d581f10036)))))) (q (q (q (q (q (w 0x6e23684d908be 0x66e3c5833b10d1 0x6060bd8181095d 0x1c3a18fc30b0799) (w 0xf42257c6e1096a 0x24123d5c023003e 0x208437c48698b16 0x208631b87150db6)) (q (w 0x1dae315876b0c4d 0xb1a45dc58b1175 0x54435f4905913e 0x25960a886b892c7) (w 0x174e2e9815d0d71 0x18ba4b3c9650c55 0x162c474496992c6 0x16e62dc86b891d3))) (q (q (w 0x106a4b5c58b085d 0xafc00b496d82a2 0xb74207496f8b16 0x12e435f497185b6) (w 0x12e436649738d6a 0x18244b949758de2 0x1e1c1de49778d92 0x25ee419897984de)) (q (w 0x25bc4bd897712e9 0x10f41a3883892ef 0xd043dc48398e86 0x1ad425d86bc8f73) (w 0x1b3425d86ee92fb 0x25ec3d0897d0c12 0x18264b789771072 0x206a4bbc2b7002d)))) (q (q (q (w 0x1ee24bdc341068e 0x25da3dcc33b07ea 0x25ec20749778b16 0x18264bb860892ff) (w 0x25e2410c3fb1041 0x208441c870d0976 0x18244b786db1066 0x1e0c43a460992ee)) (q (w 0x1b8425786d28f07 0x97c0c78250895f 0x208603285b28dc3 0x1c9a419c7ab11c1) (w 0xef243ac54f1036 0x238636686f10972 0xef24bcc8d5085d 0x1da42a749818976))) (q (q (w 0x1d9a4c1c58b04de 0x1e644c1498585e2 0x261e3cc83bc9307 0x182c4a2828d1209) (w 0x1a4a482c7990d6a 0x1c4c4b1828d0b6e 0x25cc36484b90c26 0x25bc3cc89051306)) (q (w 0x15e43c186c88b6f 0x9bc3b483fb1306 0x16dc205840d12de 0x9bc3b488e10c12) (w 0x83c1c345b78f32 0x2d406880f08f07 0xafc30182e091c3 0x10f406c8347105e))))) (q (q (q (q (w 0x13b41e840d98e86 0x1d1a045c08b05de 0x22c17044ed8b16 0x1d0c21e8347105e) (w 0x20bc208408b8c12 0x180e3a1843d068e 0x10441a0834710e9 0x14ac3cc88ab0752)) (q (w 0xb6c46148758b16 0x183c3e5868c9187 0x1e6443a86f70d72 0x18242db86031186) (w 0x1f1410f809a8f97 0x1b3210fc0f70246 0x1d0c045849911ca 0x1dca045c60907f6))) (q (q (w 0x8240b9827f055a 0x1264487833712a6 0x1f162c58727002e 0xcdc0b981fb0ffd) (w 0x1ae44728499121e 0x23fc3e284ed0d9a 0x1824206879907f6 0x16dc3e5896f0116)) (q (w 0x1f160c382b08117 0x22da3e5c52b1175 0x21d604587ff92de 0x86407c85bf02b1) (w 0xabc3b981af0362 0xcdc0b982ad024a 0x126413f82e1121e 0x496205840d0282)))) (q (q (q (w 0x1d542a980310621 0xa7446a873f035a 0x1184250853509ea 0x1d0c21e80d905de) (w 0x1e643a340d98282 0x49447f80d90e4e 0x16dc304808b10ea 0x19c4a440d98b16)) (q (w 0x1dd410f80f082b3 0x259c0698031057e 0x23fc06c85b90ba6 0x16dc3048875024a) (w 0x22e4bb808b0282 0x12640b9890f05c1 0x49606187c681b3 0x162c45b8799085d))) (q (q (w 0x5c1ea83fb057e 0x25ea0b9c58b0116 0x25e20d6c8c30c06 0xf541fd874112de) (w 0x18242c58799081a 0x1b02045c1730116 0x25dc04541738c2a 0x6c62c587488117)) (q (w 0x18820a1c1430249 0x1a7428d82bf034e 0xaec04586a10d56 0x4de2c58136834f) (w 0x87e350861d0d55 0x1d920d3c1a70b4d 0x1acc35086ab0972 0x10be0d382b50116)))))))) (q (q (q (q (q (q (q (w 0x22c21782b50d49 0x66423041a7834e 0x65c22f442f85f6 0x162c218419785f6) (w 0x1ac42a887d888bf 0x69c41c89550d66 0x70a250c58b0116 0x18da0e1c3470676)) (q (w 0x22aa27ac6c712da 0x25fc28dc3a9075e 0x14d60d3883912e2 0x162c39381d50a9d) (w 0x227427a86da83ab 0xfec15e81d50a3a 0x14d40d388390942 0x1ab20eac4a1056a))) (q (q (w 0x70c33944a18836 0x146c20741c38d4a 0x69c4b888390386 0x1a920d3c1d50116) (w 0x22c358855b043e 0xfec0d684a08387 0x69c30381570d42 0x146c20841ad8116)) (q (w 0x69c4618603035a 0x6b6045869d0386 0xcdc160820910f9 0x18840a884a101b2) (w 0xfec4b7869d0d42 0x69c20688ff0816 0x25dc04581c3035a 0x3662c588668117)))) (q (q (q (w 0x1b640d3c58b10a5 0x5e15d8016835b 0x5a045c58b0116 0x54431a40178b16) (w 0x7560a8861e8387 0x87e36c84b90e25 0x103e36d84b90e29 0xfdc2c5834f0861)) (q (w 0x162c09c44318b16 0x10ce2c584328273 0xfda09dc58b0275 0x162c21643f78b16) (w 0xf0e2c583c2885b 0xfe21dfc58b077d 0x162c1ac43f98b16 0x12862c5877886b3))) (q (q (w 0x186a27ac58b0e89 0x162c42b451b8b16 0x153e2c588f48a6b 0x24e22adc58b1221) (w 0x162c33045b78b16 0x16fe2c587308b73 0xfe2261c58b0985 0x3f409b458b81f6)) (q (w 0x12741fa84d681fb 0x1f1c29b885487eb 0x174e3d58398893b 0x4e2301c0530251) (w 0xc84250460980ba 0x171e0b185c68943 0x24a30ac1e50259 0xafc33e461b89ca))))) (q (q (q (q (w 0x186a330c1510c66 0x1b0a30dc0e5017a 0x3e2339c67d056e 0x19ca361c1290b06) (w 0x17409d46618cc2 0x23604681308e2b 0x1cc636b84b50779 0x257239fc18708f1)) (q (w 0xe4c1e147438672 0x1d1608783688787 0x1a123a3c36b0b71 0x31c342474990a2) (w 0x1f0434247558bd6 0x1f6612d87f68ef3 0x20e61e683ab0fd9 0x1a92394c4a50e51))) (q (q (w 0x1f7224ec869093a 0xce413f48538932 0x7642a0427f8912 0x1ee625287e70f72) (w 0x215646d830b08b1 0x6ea42bc89f0d69 0x135a0ddc3250526 0xb404c42938706)) (q (w 0xaf4314432580d6 0x52314c151002a 0x18a631486b7056a 0x3c235bc05d026d) (w 0x26408e8867803e 0x26a08ec02d0136 0x117a434c057070a 0x8d42b4487586f2)))) (q (q (q (w 0x5415d8670846b 0x6960d285748ad3 0xd9a2bac25d1099 0x2bc1ce41f383e6) (w 0x100c47446718752 0x21f641e869a909b 0xd941b3830d1285 0x5160a287e8861b)) (q (w 0x107420b86dd0c55 0x1ac412e869c883b 0x18cc3308424913b 0x41c35644258d2e) (w 0x12943d6489f8de6 0x121c0e548bb830a 0x72e0fc804503ba 0x25aa0eec4e50afd))) (q (q (w 0x13fc373448787ae 0x2144060805d0aff 0x18cc33085370842 0x1e6439848db92de) (w 0x236c34b47318586 0x13b435784b30e12 0x1e6435787310dea 0x41c37a47318586)) (q (w 0x23a64b7863311cb 0xd941b380290395 0x83c038884b0526 0x97438e40298706) (w 0x304066857e8397 0x1c4446d86f48aff 0x1c46357869703ce 0x1c7619681c5091d)))))) (q (q (q (q (q (w 0xba417084390b46 0xb34278874107a2 0x15fc37385f90882 0x1f1c17380c10186) (w 0x1a5c4b786330cc2 0x1c5c38888e90cfa 0x12322bfc6af0e62 0x168e24c83a306ba)) (q (w 0x168c38f81cb0ef5 0x169c0fa81f70d2e 0x1abc33087110afe 0x1cc438b82c30f32) (w 0x15fe0e5869683ef 0x1e64330871f0ef6 0x72c16345a38586 0xcdc1d18853050e))) (q (q (w 0x19840fa85a3058f 0x168e34b82c30f32 0x72e0fd81cb0595 0xb0c3cc86610f2e) (w 0x114c0e581f88597 0x19843f384410596 0x72e34b82c30f32 0x19840e581ed058d)) (q (w 0x168c34b82c30f32 0x18cc47282788397 0x1bd20f6c1b912de 0x18cc33080610842) (w 0xc8431d42c792de 0xf4422b848f0dea 0x30406185f90e82 0x63443282510dce)))) (q (q (q (w 0x83c0ee81f905be 0x7b42bf82c70bb6 0x168c34b896f0c66 0x1c240e5871f051e) (w 0xb0c3cc83bd0976 0x1d0400d41cb8dae 0x1b9c3ba85f905de 0x36421280c10186)) (q (w 0xb6c3c185db00c2 0xef425d87090396 0x25bc31986610d2e 0x1b5c38b82c30f32) (w 0x17441de41cb8b4e 0x1e6439881f70396 0x234c33986af0586 0x77601d805a8397))) (q (q (w 0x207a0f6c33910f1 0x6cc3be41f782c6 0xb6c4c241b38746 0xe8c19b8852858f) (w 0xe8e00b88d28597 0x3bc079831b1019 0x109602387428637 0x232086c10d024d)) (q (w 0x1d5c401408d811e 0x15fe0b4809a811f 0xef20dec5830379 0xeac1cf45a38746) (w 0xda419c83668757 0x85c13582ce8ba3 0x259c29389688bb7 0x1da415a8769057a))))) (q (q (q (q (w 0x5a60b485da857b 0x27a293c55f10e9 0x5bc211409f8aba 0x69622381a482df) (w 0x23a08ec1630239 0xeec20e408f85ba 0x107616e83888777 0x10c2211c5630985)) (q (w 0x58c30d44318a92 0x130e49483bc888f 0x6c22a4c55d0779 0x154412345598ab2) (w 0x107616f841c848f 0x15761358269000d 0x187a2afc92d0d7d 0x8042b045638fde))) (q (q (w 0x17e600b87688bb7 0x240a30dc75705ed 0x3fc2184633903a 0xadc4b1463b8a96) (w 0x41c15d86aa8cc3 0x12e44ba854b0862 0x105430946738b4e 0x198433988b10806)) (q (w 0x25d425785a7040a 0x230426846618972 0x19d424d827f09ae 0x44401e81308ce7) (w 0x78c095403d822a 0x1b3408386a08223 0x1f8c08a41e38c4e 0xe6c11584f88c4f)))) (q (q (q (w 0x1a5e02181148457 0x4b60a0812d116d 0x18d20e1c1c30d89 0x227434146af8ac6) (w 0x1b0412e87188daf 0x19cc48346e78d2a 0x1394185838a8ce7 0xe2e26984d90946)) (q (w 0x1bd636c86770e31 0x24ca384c3b10a1d 0x1d04470471181a2 0x1cc61ea85ba8e2f) (w 0x1c2a01ec03d0255 0x123a3a1c6d90976 0x1af220fc489083e 0x1c7a3bac6c10966))) (q (q (w 0x9e413d828f0446 0x1a44066862c8e3f 0x1e0e15788c28ef7 0x23623f7c2b70539) (w 0x13da401c93f02b6 0x2036282823f12c2 0x20342a987731061 0x1ac429586f68aa7)) (q (w 0x1c0068930901b 0x73c0b7481f8016 0xe613b82750072 0xba43f0893b1025) (w 0xb842518540839f 0x81c347427791fe 0xadc46a48138406 0x43605a810c9063))))))) (q (q (q (q (q (q (w 0x1aaa425c5210779 0xef2429c6ad0962 0x90c07848658abe 0x12e4309424381ee) (w 0x3fc080860690eb 0x26207fc81d0d4a 0x21d4305410183ba 0x182c14686b483bb)) (q (w 0x21d621a8522903b 0x24fc36085590d79 0x17c412d86b890f3 0x2306023834a913b) (w 0x1a32469c4b91001 0x82444a47fd8ffa 0x21963cc886491b7 0x1e2c1b380470731))) (q (q (w 0xba449540478e9e 0x15de002857691cb 0xf3a474c43d12b5 0x240e1ca88f587c6) (w 0xe54422842910e1 0x98620582608853 0x1952297c5550a5d 0x55c2f545558f52)) (q (w 0x56c45e45e18bc2 0x1b422aac5e10aaa 0x17863a083e3064e 0x113a32ac8f705ea) (w 0x1ad432a874107ca 0x34406a8644889f 0x1ea61eb83be8cab 0x169a335c2bf0cd5)))) (q (q (q (w 0xaec34e407980f2 0x173435a8427020e 0x1e4311806b00fa 0x4e203cc5a70d72) (w 0x1954311805d11aa 0x30403c864501ae 0x1ae4083871481af 0x30c34246558d3a)) (q (w 0x21e232ac5eb0caa 0xf3c32a86c5089e 0xe6c06b854d069a 0x169a227c0790c8a) (w 0x1534227862300fe 0x1e4322839b01ae 0x109c35a4079802e 0x1ae434e81070b9a))) (q (q (w 0x1cc03382bb0c46 0x1ce2d3807900ee 0x1e61a6897d10c9 0x1fe24c891f120d) (w 0x12aa06bc3930f95 0xe6417a844f865a 0x120443982e08a9b 0x19161eb87468903)) (q (w 0xfe232ac51d034d 0xf5c2dc4715820e 0x1d1e20082468b73 0x1f423e5c1510c61) (w 0x1f8443747d1803e 0xcb4022848c90cb 0x21be295860e808b 0x1ee32c807b09ed))))) (q (q (q (q (w 0x1960858065027d 0x249c32d84cf03e5 0x1744170410b85ea 0x7ce43f8366827f) (w 0x11c0cd88731285 0x66e04582f506c2 0x66c3f085831189 0x7bc0e4419b8116)) (q (w 0xc9c24d83f509ae 0x22aa0e4c37b10f6 0x57c03241ef863e 0x4fe17a813e80cb) (w 0x57e15182a70019 0xc7e1fd883d0c95 0x72e33e82bb0395 0x74401a80510375))) (q (q (w 0xd608d827907ee 0x14616187990291 0x46e27e85510a21 0x11a0a4c2dd039d) (w 0xfac27341bb85ea 0x13f411184df0f82 0xafc2f241cf8a3e 0x9e63ad81ca83a3)) (q (w 0xb0e1fe83ff0b11 0x21820e8c1d111ad 0xfae3ab82e105d2 0x1722089c1130395) (w 0x13e40e543f589ea 0xb74187886487ef 0x16ac3ee430f88ee 0x125c346447789ae)))) (q (q (q (w 0x133e4bb8798892f 0x15dc0e543bd877a 0x139e267888889bf 0x1d5227ac1b501f1) (w 0x17aa063c0c703a2 0x257c40941d183a2 0x132227cc203040e 0x1f02264c4cf096a)) (q (w 0x141c424451f851e 0x95401c45079196 0x156a01cc1a30446 0x8a40e541a3899e) (w 0x95628281ca8453 0x72a279c4f30395 0x10f40e544f789ee 0x141626e850c887b))) (q (q (w 0x72a141c4dd0505 0x13741cf44eb89d6 0x10ce2678432873f 0x72a286c4cf12d5) (w 0x133c28b45038a06 0x144626785108a2f 0x72a289c4cf0a25 0xe6c0e54395872a)) (q (w 0x14ce26785328737 0x10b222fc4cf08bd 0x1374117442d899e 0x110626e8440845f) (w 0x72a2a8c4dd0fe1 0x137448c455b9196 0xe3626e838c8aef 0x72a2c4c82f0395)))))) (q (q (q (q (q (w 0x133c30e459d8b3a 0x179642281ca8ba3 0x72a2a7c4cf0a9d 0x137414d436d86da) (w 0xa1626e82848537 0x20b225ec4dd0979 0x1374199461d89ba 0xfe01f81ca8667)) (q (w 0x142a33cc4cf0cf1 0x137426a450b89ba 0x13b626784ec89ab 0x72a2dbc4cf0b6d) (w 0x1d440e5467d90e6 0x7ae0f581ca8ea3 0x1dc233fc67f0395 0xd4c0e5475589ba))) (q (q (w 0x1d6e26e879486a7 0x72a266c4cd0395 0x1b240e541918322 0x5c60b881ca8d93) (w 0x14c23b8c4cf0f21 0x133c4054531899e 0x1e5626e88f28f23 0x72a3b0c4dd0ec1)) (q (w 0x133c26147999092 0x146626e85188987 0x72a3eec4dd1191 0x5e40e547f19126) (w 0x170626e85c082f3 0x1daa045c08b0395 0x22340e5476b899e 0x51626781449017)))) (q (q (q (w 0x72a3f4c4cf0fd1 0x133c4c0475d8eba 0x121e26784869027 0x14821d1c4dd0745) (w 0x13741d5452189ba 0xbce17981ca8757 0x168a38fc4dd0e3d 0x72a2d1c4cf09ba)) (q (w 0x154c0e5422b8456 0x66e0cd81ca8aa7 0x72a130c2610395 0x12040e5482d91d2) (w 0x1ee03d81ca8903 0x72a0d8c4cf0361 0x240c0e544298852 0x1ce03981ca905f))) (q (q (w 0x133e26e84cf1095 0x72a042c0850395 0x1b942e641cb8a0e 0x237412e880c89bb) (w 0x17362bc83bc8a0f 0x2a372c4b90779 0xef2101c2070406 0xdac22f420792fa)) (q (w 0x1a8425c86aa908b 0x14fc25183d89093 0xf5c37b43d98a82 0x1aac2db86a89097) (w 0x1b7e36f86f08b6f 0x218634984b10d29 0x18ba432c5990779 0xef2309c613028e))))) (q (q (q (q (w 0x33c1de48718f6a 0xfa616d83e890e7 0x21ca43cc0eb0125 0xfec22f48738746) (w 0x7541ed868490f7 0xed418d41d58856 0x2b427b43db85be 0x22260ef82b28857)) (q (w 0x8b2446c2870595 0x8fe11f853f04fa 0x7764ba840303b9 0x2122102c2050b4d) (w 0xa4c1de89750b5a 0x3e400c8033042a 0x9b41d1856901e6 0x1fda00cc1850312))) (q (q (w 0x50400c811f018e 0x8142d540198ad2 0x1f742528019094a 0x1d543c185768033) (w 0x135a019c2dd094a 0x76c0aa8385042a 0x12940c4850505c2 0x55c30b40c78fba)) (q (w 0x76c3ff411f8d8a 0xcc06383b703b7 0x663ee84a50032 0x13ec3ee84a503b5) (w 0x1d5200cc0330032 0xb8418c84db03be 0x12942c183af0886 0x62400c85510ff6)))) (q (q (q (w 0x62414f875a8033 0x114c0fc85a68067 0x1e5c45d848b084a 0x77c0ec87bb106e) (w 0x129401980190eaa 0xce11385548033 0x31e49f815d1049 0x76e10284a508ed)) (q (w 0x84e252821308ed 0x13dc05483db0065 0x140c29d83a900f6 0x9b40aa820d09ca) (w 0x76c14f82af0552 0x12940c281890032 0xf842aa40198282 0x1d04300403383a2))) (q (q (w 0xcc27280d30282 0x22dc1068385023e 0x9b415784a502aa 0xce0c281890552) (w 0x134433785931051 0x8543f0881b053a 0x11dc045819b0a06 0x12943aa85410a7a)) (q (w 0x64019821300f7 0x4f4191818a8033 0x1afc0dc88130b22 0x190c2b5855f12e6) (w 0xb2c0f488570d76 0x33412f825707ae 0x15410a829302a2 0xa7435781c312ce))))))))) (q (q (q (q (q (q (q (q (w 0x15a425281cd116e 0x25bc109801900f6 0x22dc12e866a8067 0x6415482af023e) (w 0x55c30340198066 0x9743fb40338d3a 0x47e102841480f7 0x145a0aac2a90425)) (q (w 0x24241de418988c6 0x73612e85128317 0x117a0edc7690779 0x7a61b586171242) (w 0x7a40e688bd08bd 0x118c0aa811f0032 0x129426b836b09a6 0x6443d411f840a))) (q (q (w 0x246c0ef84d706d6 0x47c27d84a50a76 0x93c441824c823f 0x18a41ea865c82ab) (w 0x21438883111266 0xab401881410aae 0x1dac2e88962810b 0x259c0428499128a)) (q (w 0x21646a829d11fe 0x159c187808709b1 0x90c21d80a7024e 0x14e4198800d00ea) (w 0x240028499094a 0x1c5c05a840b09ca 0x23fc448840d0062 0x10fc2ab800c810f)))) (q (q (q (w 0x15b414984d1042a 0x23fc0a08891010e 0x2d4205829d09ca 0x26a042c08511aa) (w 0x1ba2043c21500aa 0x214043800d0432 0x235447f84e50062 0x2162058141053a)) (q (w 0xc7418780830131 0x13941c3836f08e6 0x86c15b82cb04ee 0x21e1558009000a) (w 0xc6c134826b0019 0x2d409380a703d3 0x6404385c300b2 0x103404282ab03aa))) (q (q (w 0x16600481410816 0x139417080310afd 0x35c27b40858436 0x2ac30682b50c0e) (w 0x2400284c701a2 0x21c05c81e8810f 0x16c04283b30c1e 0xdda043c00907f6)) (q (w 0x51c04340d78436 0x50420980d702a6 0x16445b81d50032 0xf5c09e84f6810f) (w 0x30426380d10c52 0xea41d981e90c56 0x18d40a980850172 0x6406b805b010e))))) (q (q (q (q (w 0x16445b841303aa 0x1660a080050012 0x21e2ae802d01f1 0x2e6134826b0015) (w 0xb3c07c82a5126d 0xed4043858d0172 0xc408041e9875e 0x7a427282e1010a)) (q (w 0x35c10d805902a6 0x75400c81410826 0x6dc07c4101916e 0xa940de84d30016) (w 0x2e41678539017e 0x2fe0a385ae8173 0x21444d801f0f6d 0x2e402d80bf005a))) (q (q (w 0x75400c810102a6 0x22dc209821b01ae 0x3a00cc0590282 0x1e44a2400f829e) (w 0x264029894900da 0x5041c3833708e2 0x2354018801900b2 0x169a02dc151053a)) (q (w 0xa7402d8079841e 0x25dc14e82e109ca 0x16e00c840d0816 0xb843d880790539) (w 0x21600c840b081a 0x16143e788670105 0x26c04c812300a6 0x1394018808500f2)))) (q (q (q (w 0x1640a0829d11aa 0x102c206805b05c2 0xef200cc9770032 0x25dc46a405991a2) (w 0x235202dc7810266 0x16c0e8815b0cd6 0x20e1b5843280b7 0xe4c463834f0351)) (q (w 0x2e61eb821e810b 0xef205fc89d0fed 0x234c32440d78962 0xef2080c4af0412) (w 0x94c28b4123896e 0x6a608387c082b7 0x9740f4c3d70845 0x5243ac86d0840b))) (q (q (w 0x1040258128841b 0x89e30483688427 0x1bba126c1630c05 0x14dc12bc6f30966) (w 0x1ea439986c484bf 0x169c06082bb056e 0x1f42136c569071e 0x1a8c1df4277908a)) (q (w 0x1d5c277836684fb 0x9b41ca83cb0156 0x11d41ae88fc853f 0x5ec0bc848f0cea) (w 0xef2152c17702fe 0x1dc2d342a98f0e 0xa961ca82a5056b 0xc3e2a6843d0b69)))))) (q (q (q (q (q (w 0xcb418b82e50919 0x206040879d0e6e 0x24a415d84ed0c81 0x2ac03b865102f2) (w 0x1dc04082a480ef 0xc3c14f83950156 0x9b41e383cb01aa 0x13b400b864080ef)) (q (w 0xcb43f086511252 0xc3c03b836906ce 0xf2c1e380ab01aa 0x9da03bc26d072a) (w 0x16fc41f40818802 0x261c46c8825101a 0xe543a787e1056e 0xaec13683c7053e))) (q (q (w 0x2ac03b80db0b4e 0x5c412f8916854b 0x1f842d382bb054a 0x170c012874f04f2) (w 0xe5414f807701b6 0xf2c1e380ab0182 0x3fc3e3407784da 0x178c3ec862084bf)) (q (w 0xca412f86230c3e 0xaec08a82b702d6 0x36c00185c30182 0x1e1413b416b8156) (w 0xb7c0b585a684ef 0x1dc1c683a9075a 0x5ae13683c70796 0x19020b2c1650251)))) (q (q (q (w 0x5c2d3844f0a6e 0x19441968226853f 0x21141b04227853e 0x89c3c2858d065a) (w 0x10c01d8164844f 0x163201dc32d06d2 0xa74209803b001e 0x17409c873c8077)) (q (w 0x1fb43de83670f3a 0x5ac06a803b044e 0xeb405583ab0182 0xf2c03b838d0752) (w 0x130a01dc26d078e 0x123a0b5c3a30fda 0x5ac3c484010942 0x21dc0bd83990ca2))) (q (q (w 0x2ac1d5838f01aa 0xf2c03b838d0752 0x1aca0b5c26d078e 0x30429b8081002e) (w 0xadc05f86a48103 0x20434685a70576 0x36c03b80c104ee 0x14ea040c0ab02d6)) (q (w 0x12cc397865b0906 0x10cc39a83bd06d2 0xe0c04083a3003e 0x5ac06d82f706d6) (w 0xe341d480ab0756 0x9b41e383cb00ee 0x17a2040c0b70076 0x1e0205fc6210296))))) (q (q (q (q (w 0x17c20d4c8d50352 0xf2113c62b0296 0x50413781a9050e 0x4aa0d4c22702a6) (w 0x6a405f82990b16 0xeb41d18153044e 0xda419088d50282 0xea40b580db003e)) (q (w 0xe3404081d50156 0x9b403b83c70796 0xf2c01d88f1071e 0x1484432403b84da) (w 0x2062cf83bc80ef 0xec2fc89590779 0x174c423813e817f 0xf2c1e38047016e))) (q (q (w 0x1f843cf83bc8257 0x11c01d85f9072a 0x9b405f83cb078e 0x188435787f6808f) (w 0x9433482bb0f02 0x2fc02382830cb6 0xec13680c10c3e 0x1bdc03d86b8808f)) (q (w 0x13f4289407b8a6e 0x125c03d86b10dae 0xadc29d829d11d6 0x19a423184cb0576) (w 0x1ee1c1828308b2 0x14dc48581e70d71 0xadc3f780bf8316 0xe0c03d819f0576)))) (q (q (q (w 0xe3416f886d0bf2 0x54e334819e80f7 0x22da0b5c0250576 0x54c0b5825f056e) (w 0x1a41b4804b049a 0x36c436807b0f7a 0x11c060846b004a 0xec14180ab0756)) (q (w 0xe341d483ad05be 0x9613683c70796 0x1a60a08213116d 0x169c25582b7017e) (w 0xeb402385f90182 0xf1c1e5838d0752 0xa0c13680250cb6 0x22d4040407b8076))) (q (q (w 0xa0c012865b0bf2 0xf2c1c682df0662 0x1ec01d826d078e 0x1ed2012c0170156) (w 0xec2fc83bd0576 0x9b41e58395041a 0x14dc429407b804a 0x6ec43240bf8dbe)) (q (w 0x83405f83bc82a7 0x30403d85f9072a 0xf2c01280470076 0xadc438407b84da) (w 0xec2fc8757053a 0xf2c0128395041a 0xf1c0a9807b04da 0xe54106803b0bf2))))))) (q (q (q (q (q (q (w 0x1ee13683cb004a 0x3e00780d50b85 0x3c09c805d0e89 0xec1e580ab0182) (w 0x186c136807b008e 0x2041368025072a 0x4ac01d85f90156 0x9b4012839500f6)) (q (w 0x1dc4311400f92de 0xf241f18752804b 0x11e1cf808a8077 0x11a03dc0670b4d) (w 0x1004297404785be 0x2fe11c87508103 0x3e44b800f11ed 0x2232095c2bf0c49))) (q (q (w 0x974413857503f6 0x23fc06281cc82a7 0x1264269833708c6 0x10f42788480818b) (w 0x62e15d869e82d7 0x67e16a82d30e29 0x6a600784990c39 0x203a0cfc52b033d)) (q (w 0x67c09541bb9202 0x67e03e82cc8257 0x62c336812b0d95 0x160c3c5412b8cda) (w 0x61c271418b801e 0x4da0e6c22d087a 0x5da106c063020a 0x57429342138736)))) (q (q (q (w 0xbd42de856882bb 0x52c31b422785c6 0xb8424081608473 0xf3c47c821282c3) (w 0x10f421785a68427 0x1cac0ca85e684bf 0x9b622a877d0fae 0x9de16d87b90fad)) (q (w 0x3bc0a085110de9 0x179c23781b7036a 0x9b43ae846304ee 0x1e6411480a309f6) (w 0xe6c11583f707a6 0x84c0bb83e907aa 0xdb419c83270656 0x58416d8675093e))) (q (q (w 0x28e12f843d0b12 0x241cd84290ab5 0x1cfc0e641b7887a 0x61c34341cd845a) (w 0x19d40e281cd03d6 0x13341ca816105b6 0x97c0db8181087a 0x7ae1ca83ce839b)) (q (w 0x7320b0c48102c2 0x126c0c0833d038e 0x97c0db8161087a 0x6dc0bb804d06da) (w 0x10f40b0867504be 0xfbc286404d8146 0x586066813c8147 0x1e6203fc07f1079))))) (q (q (q (q (w 0x19ca0c0c1cb04aa 0xf540c4407f80fe 0x72e3ab892e838f 0xbb2087c10f1009) (w 0xdac21641cd85ea 0x8ae3e586c08427 0x4e609c83510865 0x1ab2136c7af0779)) (q (w 0x23fc28742778fee 0x1f6c360429f8766 0x4ac16c42a58d2a 0xb360958596856f) (w 0x119a169c12b0ac9 0x4ac22442d58256 0x32609580c885b3 0x216dc12b0a61))) (q (q (w 0x4ac16140018256 0xe6c15a85a48257 0x5215ac4ff10b2 0xaec014426f84de) (w 0x45e08b86328053 0x36207fc13301fd 0x51c31d40d9829e 0xb0e25c847e828f)) (q (w 0x1a72172c34d0cc1 0x160c1b142ed8ef2 0x1e4c28643018602 0x5444bb86c6861f) (w 0x157443143118c6e 0x24410b82110b1e 0x177c363802d00ae 0x50430c814f02a2)))) (q (q (q (w 0xb1c17083178c6e 0x8e42fe882f0f12 0x594415842a8633 0xc320b2c0b50262) (w 0x15c0b2808b0682 0x53c0a885df0d8e 0x205c1e782e10c32 0x18dc0a083190736)) (q (w 0xc3611c85fd105e 0x22c19d873b0b4d 0x177c363805702ca 0xb8430c814f02a2) (w 0x18dc0a0839b102e 0x59611c85fd105e 0x177c18cc06b0b4d 0xc340b28789029e))) (q (q (w 0x86c0a641658c6e 0x57c050414d870a 0xc5c0488789005e 0x17f40a886c70282) (w 0x53c2ef80570296 0x1c6a186c6190c6e 0x544363814d0832 0xe8c31b814f0bbe)) (q (w 0xd04186414d82ca 0x177c02b8141012e 0xc3630c8637029e 0x1b6c0a6840f099d) (w 0x82c2d3414d82ca 0x13541e743178d8e 0x284167812701da 0xbc3c480b502be)))))) (q (q (q (q (q (w 0xc5c186809b00da 0xb7c0b281410eae 0x18640a886c700ae 0x53c2ef814b0bfa) (w 0x1e22036c14d0c6e 0x2f405282e105e2 0x7421c8788814b 0x2940fb80f105c2)) (q (w 0x50430c83d1079e 0x8e42fe806d0e82 0x740a785de803b 0x1140e4401d8c6e) (w 0xef2022c37b0936 0x1e841de406d8c9a 0x96c0618276814b 0x30427f8014829b))) (q (q (w 0x227c13b82e7029f 0xde01b816e82bf 0x79a0b2c26d0e0d 0xa0c0b28795095e) (w 0x227c1738015123a 0xffc270883a82cb 0xadc2038225020a 0x15c42b9858705a6)) (q (w 0x2741d280b30ade 0x38c07083090022 0x145c12882370296 0xf8406187f30a02) (w 0x37c15f88308023 0x25bc14e409d8b4e 0xbac00d40b392ee 0x10d4291843c8037)))) (q (q (q (w 0x38621e84cc81bf 0x354314887508c1 0x6640ea802b12ce 0x2740e882f9005a) (w 0x169c15d862104ce 0x189a071c96f0166 0x13c31481d501be 0x14c19682f512ce)) (q (w 0x38c2c6844f038a 0x169c45b82bb0c42 0x64206fc0b312de 0xcb406689670786) (w 0xbd44a48629038a 0x38e4b782e305f2 0x10d411188a70c51 0xac230869d01aa))) (q (q (w 0xb40cc82bb04f2 0x38c227894912ce 0x152c06f815103aa 0x2cc2d3809d03a2) (w 0x37e05984ef12de 0x1f7a071c06b02b1 0x1a743638223102a 0x10f421a81d502a2)) (q (w 0x7e422987970576 0x8ac10780e3038a 0x37c4a285a7096a 0x21020a5c96f0166) (w 0x188c31086370446 0x120c02780fb0296 0x10f422984d30f2e 0x7540fc82bb0a96))))) (q (q (q (q (w 0x38c45b8053038a 0x8ac05985a7041e 0x25bc06f8945096a 0x9fc18a8458809f) (w 0x22dc0298097009e 0x8ac10780e30282 0x37c4a285a7096a 0xc42027c0b312de)) (q (w 0x12441fd82870a66 0x9fc483824d024e 0x2f402784570fc6 0x7e404b838509ca) (w 0x5044a481c500a6 0x22dc04e81d10a96 0x12d4115820f01c6 0x37c4a285a70166))) (q (q (w 0xf5c0ad404f92de 0x9c0e1846301de 0x10bc230845b0c52 0xc9427280bd005a) (w 0x22dc04e81d10282 0x8ac107804f0332 0x25142d380b3096a 0x259a013c96f01be)) (q (w 0x3041eb814b827a 0x70c3b3802b0c52 0x10f424284d308a2 0x66443481f9004e) (w 0x83c071804f005a 0x251425a85a70456 0x744059814101be 0x9e4b788b7013a)))) (q (q (q (w 0xae34e81510c41 0x13e2a584010109 0x21631b81510d8d 0x23206fc20f0f2d) (w 0x23645b84f9055a 0xec427b814b0c51 0x131c05b83d50076 0x3bc07c80530182)) (q (w 0xbc0c981ab0122 0x2f4038814102ea 0x2de45b87c311aa 0x179428184850a75) (w 0x9d20a5c2210446 0x121414385e50a4a 0x52c0dc853b0a7e 0x75415d82bf0056))) (q (q (w 0x21dc2d686288297 0x259c2f3802f01e2 0x13ec28183b10a12 0x22dc46a80bd0282) (w 0x2c411784f282b3 0x14ec0a58485047e 0x7540e281590b2a 0x22dc3e182bb0056)) (q (w 0xd2405b40b1857e 0x2f404680b103f2 0x235445b875711fe 0x2361c08071057e) (w 0x2522058c6550385 0x1dcc20f40b780a6 0xee41fd82468297 0x6dc0798397048a)))))))) (q (q (q (q (q (q (q (w 0x12440e2887702ee 0x1224247842f010a 0x70c05e81410efe 0x52c45b88d507c6) (w 0x115c1e641598b36 0x3540c181c503f2 0x1d920adc3e311ea 0x259c41e8085004e)) (q (w 0x10e4071815b0752 0x166c107814b02b2 0x7e20a5c29d11aa 0x65c071817f038a) (w 0xbc0ca846f0e2e 0x22dc46a81410296 0x52e14e820f05be 0x7e4014876d10a9))) (q (q (w 0x11bc0ca82090132 0x2514027896682b3 0xf5c28d815900e2 0x11bc31480850eba) (w 0x70c0a58195112a 0x235414e8209005e 0x2c44b3404f8282 0x8243cb80850163)) (q (w 0xa7403889450976 0x442027c04f128e 0xebc491878f0576 0x44605e80f91266) (w 0x38c08881b5009d 0xbc434818700d6 0xa7410488b711aa 0x12ec273404f8282)))) (q (q (q (w 0x248c27a879680d7 0xe0c03589448223 0x21415d80990056 0x22dc43480bd0222) (w 0x50446a829d005e 0xcbc027406b8412 0xbc434807100ce 0x235414e8209116e)) (q (w 0x1ac4a3404f8282 0xbc0a0804f02b2 0x242027c8d5053a 0x3c407180d5016e) (w 0x2f402783e30e2e 0x22dc46a802f10d2 0x13e0a0829d0412 0x21a402784e50dd5))) (q (q (w 0xa7446a88b7005e 0x2262027c1410412 0x12d4379406b819a 0x88c3fa40b78d9a) (w 0x446064812a81c7 0x52e41381a50a25 0x56615688ff07b1 0x1a720adc2191115)) (q (w 0x4aa0b7c6b9020e 0xd64009830505a6 0x83408183ed0e4a 0x35401682428027) (w 0x5fe3e081d482ef 0x3a0c1c4650991 0x24201dc4ff0076 0x17e20c9c099068a))))) (q (q (q (q (w 0x6661d18197809a 0xb8400382f10f91 0x20ca0d2c05700aa 0x25bc4bb829d0282) (w 0x6ae4b7897711aa 0x3dc07880bd0349 0x35414e802d02ee 0x25dc0a081ab00b6)) (q (w 0x25bc4bb88b712de 0xb418c809280b7 0x22dc3a080570282 0x25bc02d8977053a) (w 0x16e4b7897711aa 0x23520d2c9770539 0x25bc4bb80b3005a 0x6d624689688357))) (q (q (w 0xc2a0801d067e 0x7ec1a181ed06d6 0x6bc00381df03ae 0xb840c9817701ee) (w 0x139411587ab058e 0x6ac06a80f1017a 0xa7402d88b711aa 0x11c4b7814112ee)) (q (w 0x1416388a905c2 0x35407880bd0eae 0x22dc46a81ab0282 0x16c4bb896f053a) (w 0x251c0fd8182800f 0x50401182fb0326 0x1d040e181ab06d6 0x13941158757128a)))) (q (q (q (w 0xa7446a800707c6 0x8e4bb896f00b6 0x25dc4b785a911a9 0x70c3c38558808f) (w 0x1c1f184e50456 0x25bc02d829d11aa 0xc8c4b340f192ee 0x11e422e84350586)) (q (w 0xacc0c981850042 0x25a405d84931112 0xe7c08a804d0252 0xc4c45b81ab0282) (w 0x8ac3ab8945068a 0x7414e83e309ca 0x3c44a381990006 0x16c2c183430a76))) (q (q (w 0x1d040118047000a 0x25bc46a80d5000e 0x6641de400592ee 0x139411584b501aa) (w 0x1c1f18757128a 0x25dc02d829d11aa 0x13ec3c6894712de 0x8ac0e183d5000a)) (q (w 0x235400383e309ca 0x25dc4b7805b053a 0x139420c822a800b 0xa743ab89450043) (w 0x235402d800707c6 0x259c28e896f12ee 0xc00282a1003a 0x25bc46a80d5116e)))))) (q (q (q (q (q (w 0x2c400e400592ee 0xd0c06a80030a82 0x2514272822b096a 0x1414e83e30eae) (w 0x1c02d87410b06 0x164bb896f11aa 0x73a003c3d5001d 0xab4005401d851e)) (q (w 0xd5c4b44023855e 0x16e25a854e808f 0xd5c4b481cf0099 0x25141b588350386) (w 0xc2c00282ff05c6 0x1f4a058c977010a 0x3561e7804d071e 0x3441e5801d01c1))) (q (q (w 0x259c01588d501aa 0x25dc4b7808503aa 0xc2c00282ff0386 0x754042828f0162) (w 0x25bc4bb802b12ce 0x25144b3836b008e 0x76171896f12ee 0x15dc16080df0839)) (q (w 0x25a413f843d08a2 0xdac17188ff06ae 0x1417f8967128a 0x25dc45b829d0616) (w 0x12641c4404792de 0xd5c4b480470686 0x259c4a2836b05c6 0xc2c00e897712de)))) (q (q (q (w 0x2514010829c803b 0x25bc46a83e30043 0x9c4b4404792ee 0x251425d84b9128e) (w 0xf32058c97712de 0x2c41de40d5872a 0x2c406883d08163 0x25bc46a801d008e)) (q (w 0x25bc010401d92ee 0x25dc103402192ee 0xa1c4bb82ec808f 0x188c0b78141007a) (w 0x2c64bb896f116e 0xf044b480270a9d 0x5bc4b380b107f6 0x2c64b789770c46))) (q (q (w 0x2c206fc02712e5 0x2f44a280470872 0x25bc4bb88b711aa 0x22ac06f8764808f) (w 0x16741ca8439010a 0x8416e83e3008e 0x235445b8967003a 0x8aa00ec96f12ee)) (q (w 0x25dc00789470362 0xa741be83830e82 0x744b7897711aa 0x8603885a6803b) (w 0x8ac023c0290b4d 0x251c0d283bd0966 0x137a058c97712de 0x204c4a340e181a2))))) (q (q (q (q (w 0x25bc058894512ee 0x2bc40840b192ee 0x2d421c83cf05c2 0x17440da40f181a2) (w 0x49c120800d03b2 0xf3c079802f015e 0x2d4068814111c2 0x25bc4bb894512ce)) (q (w 0x136c2318510801b 0x1064115820f07aa 0x21427e818b128a 0x2be2d389770386) (w 0xcec0c5808b001a 0x23fc1708057068e 0x2c421c801d12de 0x4561f281f6801b))) (q (q (w 0x251441686e512d1 0xfc4143802b02fe 0x15c094813101f6 0x50408a82e1001a) (w 0x10e4068896f12ee 0x25dc14e80b50162 0x25bc4bb88b712de 0x259c083817e801b)) (q (w 0x23fc042802b051e 0x2c4007808b0536 0x4564bb896f116e 0x4543b280270f45) (w 0x23fc042800d12ce 0x2c4007808b0536 0x4564bb896f116e 0x3408a80df0779)))) (q (q (q (w 0x37e058800f12ee 0x251208ac4f90b4d 0x2c400789770832 0x25bc4bb822b12de) (w 0x135c34b8614824f 0x13020bbc2150a8a 0x5fe094803d01f6 0x5fc05d815b0015)) (q (w 0x740a0812702ee 0x344a480530056 0x25bc14e88b7000a 0x75405880df12ee) (w 0x35642780d4824f 0xb841a58079094d 0x92412080f301aa 0xc40ef80230016))) (q (q (w 0x24c04b8191005e 0x1a401e86970092 0x2c400e81410252 0x14006894900a6) (w 0x25dc4b7829d116e 0x169a024c12701be 0x504072809b0406 0x344a48053003a)) (q (w 0x12405d829d000a 0x3564b78977116e 0xbc04d81af01ed 0x794460809681cb) (w 0x394011800b1112 0x3541e882ef05c2 0x14c058801d0282 0xa74002800d1292))))))) (q (q (q (q (q (q (w 0x12405e80bb01be 0x3564b78977116e 0x2c17081e101e9 0x24c04b802f0062) (w 0x2f406a812d0d2e 0x14c06f80490176 0x50445b829d1292 0x744b7800512ee)) (q (w 0x1a5c43c400b801a 0x22dc0a0812d0262 0x2bc14e4049853a 0x250c1f182e1068e) (w 0x25dc45b83e511fe 0x1244a1818b0116 0x14c1f280b1003a 0x22dc002800d1292))) (q (q (w 0x25dc4b7800b053a 0x3403d89488093 0x25dc4b7829d000a 0xd2c03c84a880f7) (w 0x14c045804d00d2 0x1e64bb829d116e 0xd2a06ac4910e8d 0xa7445b805300d2)) (q (w 0x1a44a180ae80d3 0x8c042807901aa 0xbc07380eb03be 0x1ec09f8093012e) (w 0xb840e180530092 0x22dc14e89671292 0x3400583e307ca 0x25bc00289770282)))) (q (q (q (w 0x25bc46a80b1003a 0x25dc401400b92ee 0x1ce41f5400d8016 0x21bc019401d80de) (w 0x74070893100ca 0x17e449f8157018e 0x144bb882f032e 0xe8c00680d30016)) (q (w 0x25dc005894b0016 0xa140454005802e 0x2e1a0875705c2 0x361e883c507a5) (w 0xc3df82f903a5 0x764b789688007 0x2d449980a70d85 0x7c41080dc8047))) (q (q (w 0x1b4c20c870e803f 0x2f4019c75709ca 0x26c011801f01de 0xbc00282bd0122) (w 0xa8c400826b042e 0x8e0a0801d054e 0x12627b813d0de1 0x25418982e1074e)) (q (w 0x143148659003e 0xa8c40082170532 0x3041ea801d054e 0x2a4055804880cb) (w 0xf54060870900ca 0x48402b80f901de 0x2004135802f0046 0x50415582a3054e))))) (q (q (q (q (w 0x8e00e80050c52 0xb3c105821b10e1 0x50402a880104d2 0x740118169057a) (w 0x7e00f85808093 0x18bc180822706cd 0x3bc15c802d0112 0x7e33d8693003e)) (q (w 0x21c07988af01b9 0x1064369405582ce 0x1541ea8583003e 0x2ec387893d0262) (w 0x59c16788010436 0x5a400282bd0282 0x7e024801d0046 0x1562c180ed0afd))) (q (q (w 0x25c08e80430b65 0x4c41fd80550426 0xf5c0248141127a 0x84400286290e26) (w 0x5a400f82691002 0x26a021c01d0046 0x10c05e80e90066 0x7c13488010422)) (q (w 0x8c0b482bd0282 0xa7a00fc049003a 0x84402a84f703ee 0x5a413485c51002) (w 0x24f407d867107f6 0xc6c22180f28067 0x2b405386f10066 0x434050893d0d56)))) (q (q (q (w 0x8c024801f016a 0x7400286290282 0x7c04e85f4803f 0xae400e401f8166) (w 0xea00fc01f0c26 0x62426c402390fe 0x10cc1b5882703f6 0x1afc00f84230e1e)) (q (w 0x1be2019c52112ee 0x10f403f40439226 0xfec17981dc8093 0x196152817080ab) (w 0x242a034c6c90779 0xb1401c406f8a6e 0x1a8c09c86a08073 0xfec43e4079819a))) (q (q (w 0xf5c34686790b76 0x1e4c428884a80f7 0x1ec34c408584de 0x223c0a986f880f7) (w 0x4f437b86b9010f 0x1a3a044c26f019a 0x11f413d4091907a 0x256351894e8127)) (q (w 0x188c35784230c61 0x26e48b83bc812f 0x27638584b70e25 0x334050c4b70d25) (w 0x1be03789590ef6 0x29e34a84b30d21 0x183c37b825d0289 0x214c1de40a98d1a)))))) (q (q (q (q (w 0x2be4258416815b 0x92058c7750779 0x1a42012c623051a 0xab442e40b38976) (w 0xa3c3b840c784aa 0x112c0aa40d38c46 0x142c0c3821c81ab 0x1d54165885d0af6)) (q (w 0x1fe43b940df8932 0x1240ed40e18e52 0x39615485a3069a 0x39e4a581a70385) (w 0x1b1434c851f0e41 0x152c325843081d3 0x3b6458843081d7 0x3be25c81530d55))) (q (q (w 0xa5414b83df0295 0x13f420086390a2a 0x1a0c36b80ef0d66 0x113431f869d0d62) (w 0x16c2077c54b097e 0x10c446d811f063e 0x152c1a6821f0d32 0x47c30240f58b4e)) (q (w 0x100c41e80e11146 0x12642a5843107f6 0x169c1a6807f11b6 0x18c21040e1820e) (w 0xcc1ef812b0192 0x10c4111825d049e 0x38432b86fd0212 0x41c25c854b069a)))) (w 0x1c3 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,34456525915544701768908806),(1,8634116671819178164359),(2,1761313),(3,127008023109721),(5,995413729377656977),(6,968387732626915470),(7,127008090284239),(8,20106601902529836385319151595296096281),(9,149740858681649660500602734775714600706075),(10,14362820694),(11,187),(12,1139543211708235809),(13,8892371093803142602953),(14,128655746220065),(15,15704342561),(16,13892722831),(17,571993285550291120612016652319),(18,7084261325483333107741),(19,8671010151720326914081),(20,132505044115601),(21,864793393640194081),(25,8633621225280014843960),(26,166075409194569132504813759587516560916497),(27,32040223802813787805122575),(28,2474738729894763290553621693259825),(29,1040449725315358862),(30,544750443661998666759114227858),(31,7969961827575354515570),(33,76166791153147180269109280),(34,1085496716705767610),(35,16174932113),(36,9335137998015349506162),(38,1058472920454709362),(39,72846451466283398330564641),(40,292766964819157017),(42,76473192094692828062277725),(44,102265185484830),(45,63229502644303),(50,594269253126008633381805023258),(52,927828392845131806),(53,4464630029828477083679),(54,1080977170870779934),(55,579425457449856884513907671071),(57,71032878373012853006155840),(58,1139543211440201929),(59,131957100691571),(60,4340945742696789228507647468371999),(61,8892389088952077172768),(63,1139543212648317134),(64,563017031416119387),(65,14026473504),(66,963819252484407327),(67,596758127791973077507654475808),(68,40047760269173818310408561311898402847),(69,121510464962674),(70,626468691981976152061290618913),(71,1040445326866129038),(72,626470506329994801637519245342),(73,36876333157356949123514394),(74,9298122885730560065568),(75,72542633438237872189866014),(77,1080990366889361466),(78,128658296471663),(79,544971291791458321),(80,128650310377526),(81,553992787851477019),(82,1035941174597074974),(83,131956831281206),(84,702611024255606815),(86,1080992565912617018),(87,49483862294550),(88,1080990367292014656),(89,126451286925366),(91,131955220668506),(92,1053955569952170071),(95,1135031363327926386),(98,626470506329796635004422856759),(99,9335137998011993661554),(100,14351814606019314769930),(103,14563532854),(105,7084261361769028780062),(106,2069053384507318309965187319660578),(107,8188207211),(108,43432789852177),(111,5132046387855723333467168006447219),(112,2821372338199748446694294821625319148247842847),(113,4464630012234143359001),(114,1085494516272447567),(115,864793393640620065),(116,9298023770256484818970),(117,76166754354248920017928218),(118,5111746612934939657665507045408794),(119,40047679085064228586544311868796125216),(120,4462664967887481000125215976611985),(122,5132046386642701971823272803958810),(126,265729972281516046),(127,102265050619931),(128,70729761316759426506784879),(133,8892371099301170503857),(135,70730683811605593160007818),(136,2028471244718193098221957549318154),(137,4612199478816714219551),(138,7084360469554777956385),(139,102256661995547),(140,10201079865),(141,563016481593163864),(143,139104395567159),(145,8188158055),(146,247715573772009497),(149,1747451637243011144),(154,1058460275534569614),(155,17594266632206),(157,17044175241230),(158,517963990832963606),(161,247715023881977881),(162,292766415130451997),(163,4095591565562319462429),(164,1085485721589457035),(166,594267438150850188057484976153),(167,8523328109440790085655),(169,76473450479681260552118304),(172,1139543210299138205),(174,62128581517329),(175,326709457901398558942289511672943749627935),(176,4243161012903638130719),(178,4868357717034080327372099004137503),(181,8892389116448593272946),(182,517946946456272922),(183,864793387331739675),(185,8855301932278463569979),(186,98967590600871),(188,8892389069714046894194),(189,124804368777350),(190,14905419600110310195234),(192,1058472920119418994),(197,1040453024387555530),(205,1085494518622118002),(206,515045623493308057539496787994),(207,968387731083411591),(209,7718420539),(212,626470506330044367624853905523),(214,113257885843534),(216,8188207207),(217,1139543212648169641),(221,66801084579530779870355482),(222,132505983983792),(223,1135009371282956318),(224,15705358563),(225,105563720450081),(227,128107668250680),(229,1058462474557333643),(230,8855477611153885683919),(231,37783396492986988374745143),(234,442401),(241,927843788423544859),(243,8188182593),(244,36876702119266618551238688),(245,972895731307430002),(247,8486475169637500330190),(249,62871780463769990797197343),(258,36876702119266618551230496),(259,1035941176878776384),(275,8523328116583991533599),(276,99517816004722),(278,102266662445202),(280,1382812280044708729097662321852305690207780898),(281,1085497268072161446),(282,2312442301262406305528384630046738),(285,50033282474013),(289,7969808679346279465096),(294,66496713050082214595928203),(299,131956831281242),(303,1058472920454586482),(304,1139527816330846322),(305,563016478237302816),(306,76473450475237594376077519),(307,1058472916629209118),(315,72542411883648703992881174),(318,7896044180912638214166),(320,1053956125748215946),(321,15705333875),(329,1085497266461343889),(333,1040450275608436851),(334,105563720646689),(338,8855301908087529791514),(340,16912957550),(346,594281042256097556076757401712),(356,35738154827808),(357,1139543212648005808),(358,1824012830304206920),(360,194620672491619),(362,299613227610234533879222730786),(363,130307833077937),(364,33853944816845430664527916),(365,20771662175346898966231294447360548936),(370,1053937428010229791),(371,391843406298734618),(377,1139531664151781490),(379,968388282986668167),(382,1139539913106628796),(385,1085497266528444559),(391,117653918629920),(409,1139543211641512051),(411,1139543212648112304),(425,1139534962686836850),(441,1044962122311000233),(442,50033685176349),(453,76473450466220498912600240),(458,118211795902578),(463,116562393710707),(464,1058459725644292241),(465,1007731),(477,711631968949428294),(478,999534),(499,119311374639304),(505,139104060383445),(506,648580474654343200),(508,549489187821797402),(514,139102785249468),(516,98967590600758),(524,8188207183),(525,62128581632032),(528,409860003831472142),(529,4501514509125897617440),(531,43432789884945),(536,36876333089811752148008986),(537,5906235424),(539,9335137995264959815880),(540,118211795427475),(542,129208120270962),(544,15436898419),(546,414381198463688735),(547,596734554919356978718689050764),(559,6174670880),(564,562985691509030944),(579,66526628208672),(586,1085494518957662409),(590,837755294745616406),(598,8523413684425008275478),(599,131957100494959),(606,972895730905194611),(610,1085497268004839597),(615,15704416366),(622,105562780409872),(629,134705409843314),(630,7382720571),(632,1085496717980852429),(639,1040449725315334286),(641,139104664330354),(642,134704402956403),(643,102262836305977),(646,6174736416),(650,66528238829624),(651,66527433523256),(652,138550948356211),(655,4612203968122623287322),(656,15704481907),(666,265729972281516054),(667,409860003831472150),(675,553978492321464352),(676,67078330368065),(679,7718420571),(681,626464158805286995980201558130),(685,9298217486069867888754),(688,508942495779258400),(689,864777997994369054),(692,1753174),(693,14315123789751604543522),(698,544971293066715168),(700,128658297176175),(702,14610325770566240092238),(708,1139534964968824946),(716,131957100691567),(718,9335020892325443477618),(720,3252579),(721,942190),(723,174),(728,98967590600824),(731,1053968769125081146),(732,66526292607008),(733,68725584363552),(736,837756400364838942),(739,65288783368158364753354897),(742,128658297176186),(746,7637848342013284106256),(749,508942495779127313),(752,72846451578895381797847193),(759,85766269509660),(776,1053968767111782428),(781,968390482009923719),(788,14362001441),(798,80273610948662),(800,837749804301860922),(802,114907085987872),(804,927840490828922958),(806,1080977170870689822),(813,1040455773166624934),(818,968388282987126926),(819,72846488431799445993488416),(827,62128313196576),(828,50583642505248),(830,1058472920589344882),(831,71032952232058840738758770),(832,837768498281513018),(837,9297717507334311501850),(839,810742502202261534),(849,117660227149882),(855,105563719933982),(859,78617229123610),(868,927828392308236318),(875,105565598990393),(878,117653784223767),(879,131957099716698),(880,544992183451983894),(881,76472675437228434505547921),(883,131954281152569),(907,64987289796530653948436616),(910,1058470171138973835),(911,623958656280373808107247452186),(913,864790096045736000),(915,131956832059503),(916,1139543211641249949),(918,131956831797359),(920,119305400967200),(924,1058459725644046478),(928,119311441690777),(929,126457662603375),(932,58031797040771971437297695),(933,544971292731129894),(934,1080990919330169030),(939,116562259992721),(943,3357699270320807403551),(944,1103500118286581875),(945,932355637073027214),(948,15704998011),(951,10201284697),(953,124806650757288),(954,1080990367291924544),(955,1139543212312354989),(959,1139543212648317130),(963,16912957563),(968,8855473085557246476344),(969,14362026038),(973,1085494517078286505),(976,1035941174596984862),(977,1053955573106466846),(978,8486340029205837258813),(979,968389932053233811),(982,1085497268004847784),(985,8855414550312466382990),(992,517946946456313882),(993,1139539913106366621),(994,7084401006900166336668),(995,17594266632214),(998,1134993975368638494),(1002,770182610516664346),(1008,132505379938511),(1010,544971292731113504),(1011,1139543212648317098),(1012,292766415130460189),(1013,517946396499173414),(1014,1139544862318485724),(1016,1139528917520367730),(1019,517946396499173398),(1020,139104060407989),(1022,102258205515803),(1024,1053941280395296874),(1027,1085496717980590253),(1028,968390482010407111),(1029,963869287847886962),(1030,12483256440),(1032,66498483964537087903039633),(1036,8892141388778314014750),(1037,1085497268005109960),(1038,7600923335263932358715),(1039,837768498281513083),(1041,8154433776310325674119),(1042,102264246067216),(1043,35737886392352),(1047,968391028141899890),(1052,626470506329994825829929623750),(1053,549489738181656602),(1054,1139543212648267957),(1055,131953878589552),(1057,128655343706227),(1061,6040526935),(1062,50032745603101),(1064,3357699267022003896351),(1067,113262583201849),(1068,1040449725517127830),(1069,35738154893344),(1071,1139539913509298381),(1072,131957099716662),(1074,131957100691578),(1077,76472675473257231524511897),(1078,1053956675907190982),(1081,14563565622),(1087,644064778452729887),(1088,1040455772629491847),(1090,114363102445583),(1091,562985691509096480),(1093,1085494517749383337),(1095,4612230989720387510304),(1100,544998782938046486),(1103,1080966172666748955),(1104,810742502201499705),(1106,1135035764393869423),(1110,1135033563760001135),(1113,127008761258150),(1115,105563720744993),(1116,4501415413990170116127),(1119,864793391291850816),(1121,14832705692),(1126,1053944577990287390),(1127,9297996769550045282318),(1128,102265185591326),(1130,105563720712225),(1133,9335137998015349252265),(1134,12483256374),(1135,98967590600794),(1137,113259898937422),(1138,8670938105125499658439),(1139,391843957598208031),(1142,1135009369000501275),(1143,72846414748457629229113520),(1149,113262180917326),(1151,139103053611165),(1152,83015275634714),(1156,1053968769125048378),(1157,128658296397914),(1158,126456320450662),(1161,4612230989720387518496),(1162,1139543212648243401),(1163,1080990366889271354),(1169,1139543212648243404),(1170,131956831354991),(1171,1044962122311327951),(1172,8855473063568490938479),(1175,1058460275534078091),(1176,837749804301860987),(1178,626446022704158281875865084041),(1183,105565599522880),(1184,86871888109601),(1185,121510599155912),(1186,927847086958428193),(1190,1053968769527701568),(1192,37783433413509929778028603),(1193,1085496718249025709),(1194,1035941176476033082),(1195,65288783368158364753363089),(1196,1053968767246000158),(1202,105559156334623),(1204,1053947876525031457),(1207,159),(1209,1053955575388168256),(1210,128656685785178),(1211,193),(1214,1035941176878686272)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x236c39183fb0ff1 0x25cc08f84310932 0xd3407a80e10d0a 0x3bc08385a70a96) (w 0x68406a40e181ca 0xa2c14488270fd6 0x1a6c111825d0f82 0x10c420086630e06)) (q (w 0x10c206ac1070a96 0x35436380f78802 0x3bc08380e101d6 0x386072854b089a) (w 0x3341fc83550275 0xac1c9810703aa 0x4cc07080050c52 0x3a2070c0e50a96))) (q (q (w 0x1e400a40e9820e 0x934029844680f3 0x3640bc85cb00ce 0x13412f80c101a2) (w 0x442f480790116 0x10c40a380fb01fe 0x1b5c02486b30802 0x18fc35886ab0d06)) (q (w 0x169c25c854b0d4e 0x14e1a680e501c2 0x542fa80c1105d 0x10cc05c83e10f8e) (w 0x1e6c445838b06d6 0x154400810108de 0x12407a82e50862 0x3842d384b90a96)))) (q (q (q (w 0x14c083834d01ca 0x152c07b869a80ab 0x1e609285fc80cf 0x304066804d0029) (w 0x41c06cc7c70173 0x12e42a580ec81d7 0x41c02a806701d6 0x14e07280e100a6)) (q (w 0x90a00ec0490039 0xe741b981750156 0x11b445980310ab6 0x10f440382dd0cfa) (w 0xb405580dc8063 0x2fc1f380f901e6 0x11bc40581810176 0x10f440380310cfe))) (q (q (w 0x140a088d512d2 0x14c14e801d116e 0x12e41a6813301c2 0x1be200ec0e50b4e) (w 0x21c346402d911e 0x1a32018c6f70d4a 0xc2029c28f0aea 0x7435c897512ca)) (q (w 0x62a00ec34d01ca 0x3c0d489151286 0x156398800e8063 0x1b6a003c0070029) (w 0x1a8436c8689111e 0x8cc47f40678d6a 0x31406f854103e2 0x5643b040878932))))) (q (q (q (q (w 0xa0c24a88ff0a7e 0x207400a80c1010e 0x1f04173824f050e 0x1b6434488570446) (w 0x4cc35a86a103c6 0x54c3414087803a 0x1a7405dc6b10157 0xfec3e18604817f)) (q (w 0x1ec33c823b0812 0xb4427482230f26 0x113446d857d0b42 0xe4c23d83a3097e) (w 0x5405f80310b4e 0x168c043801d0062 0xdec3a085e880f7 0x42c25688ef0186))) (q (q (w 0x376341800f05ea 0xe4c00a80cd04f9 0x1a0c36b80dd002a 0x37e03d8283010e) (w 0x1f1c3a080c30bf5 0x5d40de87f881c3 0x23bc237811f0996 0x42c32d8927019e)) (q (w 0x1a62072c283001e 0x672076c6c50ebe 0x41c210805d0c8a 0x5407680ef8726) (w 0x21c03d80df01ca 0x1a2203dc5a30746 0x78c36d828f0f82 0x21e09986b50d42)))) (q (q (q (w 0x1acc02a86a30b75 0x15600e807b010e 0x17f206fc05d029d 0x17842f540e58bc2) (w 0x33c07180e50a3e 0x52072c00f05ea 0x46c36340ed81de 0x249c0c684630e96)) (q (w 0x33c14182230cb6 0x3b400780e507aa 0x21c02a810701d2 0x741d185a300f6) (w 0x7447d81ac80ab 0x21e0a2860a80f7 0xe2c219859d11c5 0x222c237879b06d6))) (q (q (w 0x21c17981010c92 0x22c08f80490b4e 0x21e42880148093 0x1ec34488570092) (w 0x15400e86b50d42 0x1ca417986808093 0x154c25187f880f7 0x1e6c08f80dd0ee6)) (q (w 0x1d416086830dae 0x3c17a819b02d6 0x37602480550266 0x23fc3f080750035) (w 0x1a8c041401b8816 0x1ec237820909b2 0x1a0c066849d0036 0x4cc06e80150582)))))) (q (q (q (q (q (w 0xfca03dc04900aa 0x1f84202855303ca 0x7d4477408386f6 0x5ac3cd808306ce) (w 0x3c17a819b00ea 0x5e4114835280eb 0x201c38e88811016 0x20e03a843d11b6)) (q (w 0x1ec1fd8851061d 0x4cc1608075002a 0xc0a06ec0550092 0x39643683670946) (w 0x21443c983750c09 0x82444540ef802a 0x1d4077807a81e7 0x15402481330582))) (q (q (w 0x564394880a81eb 0x39417580f301ea 0xb04041807501ba 0x37602a80490266) (w 0x1e6c1af87d503f1 0x202c14382d7032a 0x56439482610a76 0x1f8428180ef0036)) (q (w 0x41c29580dd06fe 0xb04041807500f6 0x1d2402a80490266 0x1ec1608075002a) (w 0x12602a81330092 0x1ee024801d00cd 0x1aca041c2f503e5 0x240442c40dd8e62)))) (q (q (q (w 0x41c04187e1072a 0x12402a800f01ba 0x12404a405580f6 0x20e428869880f7) (w 0x20c44787930b75 0x1243a481070d16 0x12602a807b002a 0xc4044884b0029)) (q (w 0x1a34352801d0d9a 0x71c49340318092 0x239c00a4055801e 0x1b34018828300aa) (w 0x1ae437b825d003a 0x124352868d0446 0x1a3412e86a50086 0xc602486b90dee))) (q (q (w 0x237c3cd82e3015d 0x1b74054801b05e6 0x47c1608075002a 0x1a9400e86cd0266) (w 0xc4024868d0d72 0x1ae437b868d005a 0x2512016c0490d4a 0x221409d40318266)) (q (w 0x70c08383d7044e 0xe0c0ea80cd0056 0x18a414e89650062 0x4cc00e802d000a) (w 0x1a8420c86ac803b 0xc6064856a805b 0xf2021c4190e31 0xa6c078839f075a))))) (q (q (q (q (w 0x141201ec163079e 0x15c2a181310496 0xf43a083e3093e 0xfec21385d902c6) (w 0x30400a83bd0862 0xb9c2fb828702e6 0x5343e0816504ee 0x41c09986950dce)) (q (w 0x12602d801d0746 0x10c02480d50a9d 0x10e1d1801d089a 0x4dc0ae805f0221) (w 0xa6c47f803d0b9e 0x1b6c1ea83df0182 0x17b4143881d002a 0x81428f8423049e))) (q (q (w 0x215c11180e30f82 0x1b3c32386d90d12 0x41c09980430daa 0xb600e83a3005a) (w 0x7401680b70779 0x3c351402d8746 0x3c00a403d87aa 0x57a021c3d507ae)) (q (w 0x1a5435686e710fe 0x108a024c02d003a 0x8c202bc03d0dae 0x37c09b405b8446) (w 0x16c12c82e7049e 0x804164828b0512 0x16e1118107089a 0x1a6400a808502c1)))) (q (q (q (w 0x1d4070800e80eb 0x16c2ee80710e72 0x1a6407487130a5a 0x169c25887010cbe) (w 0x12402b81070b46 0x5202dc3a3005a 0x21cc1bc800f0b72 0x108a03ac25d09ba)) (q (w 0x17241028007800e 0x255a03ac0750bb6 0x3043ab8605017a 0xe4c09e819d0476) (w 0x21cc01d80150f26 0x41c129825d0232 0x21cc06087f680f7 0x52041c00f09fe))) (q (q (w 0x1c403d808303d2 0x169c02b805b00ea 0x12601683a30092 0x1e102825d000d) (w 0x12437b86f30d1a 0x54401683a3003a 0x12620c86b4805b 0x1adc01d405b8746)) (q (w 0x38c2f5806b002a 0x1a740b786b90d0a 0x2264314405b80b6 0x18a40ea80cd000a) (w 0x1b14360805b000a 0xb600e802d0d72 0x1a5427680eb095d 0xb400e86f30d5a))))))) (q (q (q (q (q (q (w 0x106c009867680b7 0x10643b480b90f8e 0x1a9c31f868306e2 0x12d427684b5005a) (w 0x13b4350401380b6 0x16c06c84ae80b7 0x4cc00981e30d12 0x1f1a009c01d005a)) (q (w 0x2e402dc57504e6 0x1bdc34683bd0ed2 0x7400980b70d4a 0x7340074013805a) (w 0x43c00480da80eb 0x1c400184ff0076 0x2e405187c68007 0x1a0c356803d00ae))) (q (q (w 0x260168013003a 0xb400e80eb0d29 0x344026403b8012 0xb40758698807b) (w 0x171c302404d8012 0x14dc06083f506ea 0xf43c984ed019e 0x94c12e81190c7a)) (q (w 0x2204026803b0012 0xb421e80130e3a 0x1363c98422807b 0x15e083852b01b2) (w 0x1d402b803d0b4d 0x7421e80090076 0x2b2004c013005a 0xee0048769003a)))) (q (q (q (w 0x1ecc060807d0569 0x3c17a80030a6e 0x52001c5a70266 0xb400e8003054a) (w 0xec08380090026 0xf625884ec8007 0x8c08c40578e26 0x8e00783d50846)) (q (w 0x1ee12e886109d9 0x5403d82050099 0x7400180570046 0xec00487690026) (w 0x5402d82048007 0x1a9421e80b900ea 0x79a004c6f70de6 0x1a3400487690dbe))) (q (q (w 0xb400e80130006 0x1ae401680ea8007 0x2600186850d3a 0x1b04004803d0d7d) (w 0x7400186b90d3a 0x122004c1510007 0x2400e86c1127e 0x1743b1874c8027)) (q (w 0x754066813b044e 0x4cc21e829d07ae 0x1b1400e816f005a 0xc00286290012) (w 0x35c35f40038026 0x24fc36080030027 0xef2001c01d0012 0x121c00a40098a32))))) (q (q (q (q (w 0x21cc12e8054803b 0x12c438c4023801e 0x8f4116402d8e26 0xc2e6403b8772) (w 0x110403f403d8a42 0x20e201ec03d0006 0x206c17088ff06b6 0x1264491877f097a)) (q (w 0x1814076844109e2 0xc8434c868d109a 0x126220877f0746 0xe8c3f381b91171) (w 0x1bda026c2230882 0x2fc024804d02a6 0x16da024c03d0006 0x13b202ac0490006))) (q (q (w 0x15e00186f7013a 0xc34881230d25 0x4da02dc0490a42 0xf7c09580c900be) (w 0xe0c22285d70066 0x974127887f06ca 0x41c32b86fd0446 0x9ec0c780368067)) (q (w 0x2f409740378e96 0xcc417080410096 0xa02020c43711fe 0x21fc020c0410292) (w 0xa1c07185f50066 0x15aa019c1070f82 0x175402f80c9013e 0x1741b283690706)))) (q (q (q (w 0x194c210805d0082 0xcc25b85f30df6 0x97412780e300d6 0xa2c14482870446) (w 0x41c3e0828d0c22 0xdc21040339216 0x148437e8705006f 0x1f0414582890446)) (q (w 0x540198093020e 0x133c485810700d6 0x148401e800300ae 0x15402d82230092) (w 0xf605086908067 0xe8c01980030135 0xf3c3d389288083 0x1cb4393819f097a))) (q (q (w 0x1bfc01b87068093 0xa2c14483a308f6 0x88c12b81070f82 0x108c1ea8048806f) (w 0x93c00a80c1006e 0x29c111825d00d6 0x95c396871d0746 0x2494220872710be)) (q (w 0xcc00180410b46 0xce001803300ee 0x15d434840098012 0x1d0c033828f0976) (w 0xc0048955115a 0xe434c40098066 0x1ac4390888708d2 0xde23d85190e02)))))) (q (q (q (q (q (w 0xf7425f82db08bd 0x1b5c200851507be 0x1acc35284fd0d4e 0xcc01b847b0a32) (w 0x123c0dc871e8073 0x177a020c4450642 0xb340be81fd0052 0xff416a851707be)) (q (w 0xa2c3f2804107fe 0x1a6c12e87c10512 0x23b438186630b4e 0xc22086f90e1a) (w 0xcc00480370a32 0x254402940098072 0xcc01b85190012 0x146404d40098072))) (q (q (w 0x1c340d8871a8053 0x24941de40378a32 0x254412b83bc8073 0xa401b80030072) (w 0x2401985190006 0x2445284ce8013 0x133a014c0030066 0xde0018009013a)) (q (w 0xdc1de888f0079 0x242db85190052 0xef2004c0030066 0x1a12014c009117e) (w 0xa44a686b9009a 0x24363869d0006 0xc00488bf0162 0xde004816e8067)))) (q (q (q (w 0x143419a830705b1 0xa441c8808108be 0x1a14111816d1076 0x13f445f869d0802) (w 0x1ae435e84b3096e 0xa43628033006e 0x1d2a004c0030012 0x82440f4029831e)) (q (w 0x1a0c160811f018a 0x1da4063880d0266 0x24c2019c0090f0e 0xbdc0e583e5007e) (w 0x1da404588ff0016 0x1c5a005c7870b3a 0x72c32080b51022 0xbc20d86a10c36))) (q (q (w 0x2c43586e3103e 0x17a4412859d02c6 0x1a0c36b801102ba 0x1e1c3b480fb0012) (w 0x227c31f86a7022e 0x3fc35283ef0066 0x203400e83bd101a 0x761de86a507de)) (q (w 0x7413985070a8d 0x13ec3c8401d877a 0x52017c08b0a7e 0xa1c017803385ce) (w 0x1ac434186b30aea 0x17a40a18010805f 0x46358863f0d4e 0x208c0dd892f02f5))))) (q (q (q (q (w 0x230c2c483950872 0x1d043b4800b0822 0x1d5c33282e08017 0x1fc421c803a806f) (w 0x2c01b83950a06 0x1da41d080710e82 0x2e2ed88250b4e 0x1a0c35280110066)) (q (w 0x1da405586ad005e 0x2400e86d70d62 0xbe00183bd0d66 0xde0e0858904c9) (w 0xba449181eb05c1 0xe601b800d008a 0xb2c3d680c50f89 0xee08f8499041e))) (q (q (w 0xa2c0ff8031049d 0x15d42b082710512 0x20fc29586ed0c9e 0x18c2d388250076) (w 0x1e1c3b488fb00c2 0x23742838137101a 0x7401783bd0006 0x2c3b785168063)) (q (w 0x1194283852b0f0e 0x1f1c36e890d101a 0x23740188153107e 0x1da43c3880d0a56) (w 0x24001802f077a 0x44c37b400b803a 0xaa200ec28f0012 0x93a005c00b0a5a)))) (q (q (q (w 0x15aa017c6e1046a 0x32c06480010052 0x60828103005e 0xc48480bb122d) (w 0xa5c00040298016 0x1a9c352885b04c6 0x1ac435486830c7e 0x3447283648003)) (q (w 0x20bc3f0813700ba 0xcc00887c70182 0x242436b80010d06 0xa4359891712aa) (w 0x1a9400180090016 0x30402e80388003 0xa629a80fd0023 0x16742d887e10365))) (q (q (w 0xa601485ef018e 0x1f8447f85030fd9 0xbe10481b3066e 0x52018c0c70b62) (w 0x1442fd80290ebe 0x51437b8699051a 0x169c4a980310c2e 0x1c84492809d0e86)) (q (w 0x31406781ee8053 0x13ac15882090366 0x20f43f685410ee6 0x1fc2d384990116) (w 0x2cc42b40318af2 0x1914333403384ba 0xc400a80330073 0x15e424c85a7098a)))))))) (q (q (q (q (q (q (w 0xa3420180348063 0x31410488de8067 0x41c07f87fd018e 0x17240198604806b) (w 0x1f1c00881368067 0x40188037006a 0xc3bb80090016 0xde10782928023)) (q (w 0xcc063802f1141 0x11ec1a6825d0d1a 0xd401c8499006e 0x4018854b0932) (w 0xc3bb80090016 0x540378011002a 0x2c00081330022 0x4609982c10006))) (q (q (w 0xbe0b984b30f49 0xba417088ff05f9 0x4dc060805d001a 0x166439382610f8e) (w 0x41c42d8287005e 0x192017c0a704ba 0x4cc0178015040a 0x29c00480290a96)) (q (w 0x4083800b0006 0x4014801104ae 0x4600180090016 0x304006882f1011) (w 0x4cc46787c700ba 0xdec1b2402991da 0x233c014805d064e 0x1c34259871b0266)))) (q (q (q (w 0x52014c8ad114a 0x23b403c80290d16 0x2400580110d36 0x4d4170400b8006) (w 0x400e800a8023 0x974089868c802b 0x4200ec887051e 0x4641782e90fc2)) (q (w 0x4005801d0029 0x442f540018012 0x14dc06080c3001a 0x81c342808700e6) (w 0xc49f86b90d3a 0x24fc05880090002 0x13b2004c0030002 0x1a7435c8009129a))) (q (q (w 0x39a000c0030002 0x2004c0010266 0x11c14e400b82a2 0x243ba897d001b) (w 0x4cc00180010016 0x2604685a68003 0x169a005c04f0b4d 0xdc2d3401181e6)) (q (w 0x160028628802b 0x18b431888d10361 0x54a00ec9770002 0x12643118015053a) (w 0x543d081a2802b 0x25dc00086350c42 0x20641494015803a 0x188c4a0829d018e))))) (q (q (q (q (w 0x25dc31181530932 0xa43d080588053 0x431a801d002a 0x6fc0d8401592ee) (w 0xa3c0e7862a803b 0x1abc44340298c6e 0x18dc00680d2805f 0x25dc00086310c42)) (q (w 0x540df801d014a 0x25bc4bb80010c5a 0x564b78620801b 0x188a00ec9770006) (w 0xf5c04b403192de 0xce2b4896f0c6a 0x3c1ea896f012d 0x742928032801f))) (q (q (w 0x3c4bb800d0006 0x34001801d0a4a 0xc036400f92ee 0x25bc2928977001a) (w 0x3e006800f003a 0x26200ec0290c69 0x3ec4358935022a 0x23c00488ff033a)) (q (w 0x843158393003a 0x22dc1de864d004e 0x140a0829d11aa 0x17043118621001e) (w 0x25bc4bb800d0006 0x244c0a986368013 0x17fa007c6350ac6 0x3c311401d8fd2)))) (q (q (q (w 0x47c00c8090801f 0x643e685148033 0x3c002800b07ae 0xc31086350ac6) (w 0x25bc0048977001a 0x25dc4b7802a800b 0xc4b782668013 0xe002800d12ee)) (q (w 0x1600188430779 0x52005c0130d81 0x2192006c9770002 0x25bc466400f8006) (w 0x4001800f0027 0xc005400f92ee 0x1c016400b92ee 0xc00583bd095e))) (q (q (w 0x25bc3184007801e 0x1c4bb80010017 0x1c06b801e800f 0x25dc000800b0006) (w 0xc4bb80010026 0x25dc0008030800f 0xdac171886c8017 0x6c21983330776)) (q (w 0x8c2b48043000e 0x18d400580030506 0x1e8c4ac89770002 0x17fc4bb80010006) (w 0x1e8c023829d004a 0x1c4bb8001000a 0x164b7800d0006 0x42007c5490c69)))))) (q (q (q (w 0xbcc219868f06d6 0x10c00e801b023e 0x233400786c912b2 0xc31086af0c6a) (w 0x1c00589770002 0x1a2007c96f000a 0x14a44b7829d008e 0xc0078009003e)) (q (w 0x1400389770002 0xef40018768800b 0x3e4b786368013 0x25bc14e80470f45) (w 0x4002800e8023 0x4017400592ee 0x2c006800512ee 0x1c001801112de))) (w 0x187c4bb80010012 0x5c4b789770002 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h48 h59 h91 h95 h97 h109 h112 h114 h124 h136
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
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
  have u206 := (R u136 Z3392 136)
  have u208 := (R u136 Z3393 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3436 u212 212)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1202,(R u48 Z2332 48),Z3942⟩,⟨Z347,Z1478,(R Z2726 u181 181),(R Z4033 u23 23)⟩,⟨Z628,(R Z1796 u97 97),Z2991,(R Z4149 u124 124)⟩,⟨(R u82 Z902 82),Z2044,Z3498,(R u82 Z902 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1235,(R u63 Z2398 63),Z3965⟩,⟨(R u65 Z437 65),Z1536,Z2788,Z4053⟩,⟨Z714,Z1852,(R u63 Z3135 63),(R Z4167 u124 124)⟩,⟨(R u18 Z971 18),Z2117,Z3765,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1325 82),(R (R Z2538 u97 97) u114 114),Z3986⟩,⟨Z512,(R u95 (R Z1600 u91 91) 95),Z2866,Z4075⟩,⟨Z777,(R u98 Z1942 98),(R (R Z3227 u125 125) u128 128),Z777⟩,⟨Z1059,(R (R Z2195 u59 59) u171 171),Z3896,Z1059⟩⟩,⟨⟨Z309,Z1404,(R (R Z2646 u119 119) u123 123),(R Z4014 u124 124)⟩,⟨(R Z588 u140 140),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2922,Z4118⟩,⟨Z808,(R (R Z2005 u111 111) u119 119),(R u63 Z3273 63),Z808⟩,⟨(R u82 Z1115 82),(R u48 Z2242 48),Z3918,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1215,(R u48 Z2343 48),Z3946⟩,⟨Z385,Z1501,(R (R Z2747 u119 119) u125 125),(R Z4038 u91 91)⟩,⟨Z645,(R u34 Z1815 34),Z3010,Z4155⟩,⟨(R u82 Z910 82),(R Z2058 u112 112),Z3559,(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1271,(R u48 Z2446 48),Z3970⟩,⟨(R u65 Z446 65),Z1541,(R Z2801 u114 114),Z4059⟩,⟨Z719,Z1882,(R u63 Z3139 63),Z719⟩,⟨(R u82 Z997 82),(R u98 Z2148 98),Z3794,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1332 82),(R u34 (R u18 Z2560 18) 34),Z3994⟩,⟨Z524,(R (R Z1630 u31 31) u160 160),(R Z2884 u184 184),Z4081⟩,⟨Z783,(R u98 Z1950 98),(R u63 Z3234 63),Z783⟩,⟨Z1070,Z2205,(R Z3901 u91 91),Z1070⟩⟩,⟨⟨Z330,Z1432,Z2656,(R Z4018 u23 23)⟩,⟨Z605,Z1777,(R (R Z2938 u59 59) u185 185),(R Z4122 u124 124)⟩,⟨Z820,(R (R Z2010 u111 111) u119 119),Z3324,Z820⟩,⟨Z1126,(R (R Z2275 u112 112) u124 124),Z3924,Z1126⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1222,(R (R Z2377 u109 109) u112 112),Z3955⟩,⟨Z400,Z1509,Z2753,(R Z4044 u91 91)⟩,⟨(R Z667 u109 109),(R u98 Z1829 98),(R (R Z3092 u59 59) u188 188),Z4159⟩,⟨(R Z940 u23 23),Z2070,Z3633,(R Z940 u23 23)⟩⟩,⟨⟨Z185,Z1286,(R (R u48 Z2459 48) u176 176),Z3977⟩,⟨(R u65 Z452 65),Z1547,(R u63 Z2808 63),(R Z4063 u124 124)⟩,⟨Z723,(R (R Z1903 u97 97) u109 109),(R Z3200 u190 190),Z723⟩,⟨(R u82 Z1008 82),(R u98 Z2157 98),Z3821,(R u82 Z1008 82)⟩⟩,⟨⟨Z262,(R (R (R Z1366 u31 31) u59 59) u155 155),Z2623,(R Z3998 u109 109)⟩,⟨Z542,(R u34 (R u1 Z1663 1) 34),(R (R Z2906 u119 119) u128 128),Z4108⟩,⟨(R u48 Z787 48),Z1968,(R u63 Z3265 63),(R u48 Z787 48)⟩,⟨(R u18 Z1082 18),(R (R Z2221 u111 111) u123 123),Z3907,(R u18 Z1082 18)⟩⟩,⟨⟨Z336,Z1454,Z2683,(R Z4023 u23 23)⟩,⟨Z613,Z1781,Z2958,(R Z4128 u109 109)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u48 Z2019 48),Z3417,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u95 Z1160 95),(R Z2297 u173 173),(R Z3930 u109 109),(R u95 Z1160 95)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1227,(R u63 (R u48 Z2390 48) 63),Z3960⟩,⟨Z404,Z1529,Z2781,(R (R Z4048 u91 91) u124 124)⟩,⟨Z674,(R u98 Z1839 98),(R u63 Z3125 63),(R Z4163 u124 124)⟩,⟨Z962,Z2100,Z3641,Z962⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1316 82),Z2512,(R Z3981 u23 23)⟩,⟨Z489,(R u127 (R u95 Z1589 95) 127),(R u63 Z2820 63),(R Z4069 u109 109)⟩,⟨(R (R Z749 u31 31) u143 143),(R u98 Z1932 98),Z3223,(R (R Z749 u31 31) u143 143)⟩,⟨Z1023,Z2166,Z3854,Z1023⟩⟩,⟨⟨(R Z296 u66 66),Z1399,(R (R Z2641 u119 119) u123 123),Z4008⟩,⟨Z556,(R u34 (R Z1729 u2 2) 34),(R (R Z2910 u119 119) u128 128),(R Z4112 u124 124)⟩,⟨(R u48 Z795 48),(R Z1982 u167 167),(R u63 Z3269 63),(R u48 Z795 48)⟩,⟨(R u82 Z1107 82),(R u48 Z2230 48),Z3914,(R u82 Z1107 82)⟩⟩,⟨⟨Z343,(R (R Z1471 u31 31) u157 157),(R (R Z2699 u114 114) u124 124),(R Z4029 u23 23)⟩,⟨Z617,Z1791,(R (R Z2964 u123 123) u125 125),(R Z4132 u109 109)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u48 Z2031 48),Z3491,(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1178 u119 119),(R Z2302 u173 173),Z3937,(R Z1178 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1211,(R u48 Z2333 48),(R Z3943 u23 23)⟩,⟨Z352,(R u95 Z1484 95),Z2732,(R Z4034 u91 91)⟩,⟨Z631,Z1799,Z2997,Z4151⟩,⟨(R u82 Z903 82),Z2047,Z3521,(R u82 Z903 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1248,(R u63 Z2399 63),Z3966⟩,⟨(R u65 Z440 65),Z1538,Z2793,Z4054⟩,⟨Z715,Z1866,(R u63 Z3136 63),Z715⟩,⟨(R u18 Z981 18),(R u34 Z2125 34),Z3767,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1328 82),(R (R Z2539 u97 97) u114 114),Z3987⟩,⟨Z518,Z1606,Z2869,Z4076⟩,⟨Z778,(R u98 Z1943 98),(R Z3228 u125 125),Z778⟩,⟨Z1064,(R (R Z2196 u59 59) u171 171),Z3897,Z1064⟩⟩,⟨⟨Z315,Z1407,Z2647,Z4015⟩,⟨(R Z590 u140 140),Z1746,(R (R Z2933 u59 59) u185 185),Z4119⟩,⟨Z814,(R Z2006 u111 111),(R u63 (R u48 Z3274 48) 63),Z814⟩,⟨(R u82 Z1119 82),Z2253,Z3919,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1216,Z2374,Z3949⟩,⟨Z389,Z1502,(R (R Z2748 u119 119) u125 125),(R Z4039 u91 91)⟩,⟨Z646,(R u98 Z1826 98),(R (R Z3013 u114 114) u124 124),(R Z4156 u124 124)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R Z2059 u112 112),Z3560,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩⟩,⟨⟨Z139,Z1280,(R u48 Z2448 48),(R Z3971 u109 109)⟩,⟨(R u65 Z447 65),Z1542,(R Z2802 u114 114),Z4060⟩,⟨Z720,Z1888,(R u63 Z3140 63),Z720⟩,⟨(R u82 Z998 82),(R u98 Z2151 98),Z3813,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1334 82),(R u34 (R u18 Z2561 18) 34),Z3995⟩,⟨Z529,(R (R Z1631 u31 31) u160 160),Z2897,(R Z4083 u109 109)⟩,⟨(R u48 Z784 48),Z1955,(R u63 Z3238 63),(R u48 Z784 48)⟩,⟨Z1074,Z2211,Z3902,Z1074⟩⟩,⟨⟨Z332,Z1437,Z2670,(R Z4019 u23 23)⟩,⟨Z606,Z1778,Z2946,Z4123⟩,⟨(R Z828 u112 112),Z2011,Z3325,(R Z828 u112 112)⟩,⟨Z1156,Z2283,Z3925,Z1156⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1223,(R (R Z2379 u109 109) u112 112),Z3956⟩,⟨Z401,Z1510,Z2755,(R Z4045 u91 91)⟩,⟨(R Z668 u109 109),(R u98 Z1836 98),(R (R Z3093 u59 59) u188 188),(R Z4160 u124 124)⟩,⟨Z949,Z2076,Z3635,Z949⟩⟩,⟨⟨(R Z190 u66 66),(R Z1287 u91 91),(R (R u48 Z2460 48) u176 176),Z3978⟩,⟨(R Z484 u2 2),Z1548,(R u63 Z2811 63),Z4064⟩,⟨Z724,Z1905,(R Z3201 u190 190),Z724⟩,⟨(R u82 Z1009 82),(R u98 Z2160 98),Z3823,(R u82 Z1009 82)⟩⟩,⟨⟨Z275,Z1394,Z2624,Z4005⟩,⟨Z545,(R u34 (R u1 Z1666 1) 34),(R (R Z2907 u119 119) u128 128),Z4109⟩,⟨(R u48 Z790 48),Z1971,(R u63 Z3266 63),(R u48 Z790 48)⟩,⟨(R u18 Z1089 18),(R (R Z2222 u111 111) u123 123),(R Z3908 u109 109),(R u18 Z1089 18)⟩⟩,⟨⟨Z340,Z1457,Z2692,(R (R Z4024 u23 23) u109 109)⟩,⟨Z614,Z1782,(R (R Z2959 u123 123) u125 125),(R Z4129 u109 109)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u48 Z2020 48),Z3418,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1161,(R Z2298 u173 173),Z3934,Z1161⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1228,(R u63 (R u48 Z2392 48) 63),Z3962⟩,⟨Z405,Z1530,Z2782,(R Z4049 u91 91)⟩,⟨(R Z695 u142 142),(R u98 Z1840 98),(R u63 Z3126 63),Z4164⟩,⟨(R Z964 u91 91),Z2106,Z3642,(R Z964 u91 91)⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1319 82),Z2513,(R Z3982 u23 23)⟩,⟨Z497,(R u127 (R u95 Z1594 95) 127),(R u63 Z2823 63),Z4071⟩,⟨(R (R Z750 u31 31) u143 143),(R u98 Z1936 98),(R (R Z3224 u125 125) u128 128),(R (R Z750 u31 31) u143 143)⟩,⟨(R Z1046 u23 23),Z2170,Z3866,(R Z1046 u23 23)⟩⟩,⟨⟨(R Z298 u66 66),Z1400,(R (R Z2642 u119 119) u123 123),Z4010⟩,⟨(R Z559 u91 91),(R u98 Z1735 98),(R Z2911 u128 128),Z4113⟩,⟨(R u48 Z796 48),Z1985,(R u63 (R u48 Z3270 48) 63),(R u48 Z796 48)⟩,⟨(R u82 Z1108 82),Z2233,Z3915,(R u82 Z1108 82)⟩⟩,⟨⟨Z344,(R (R Z1473 u31 31) u157 157),Z2700,(R Z4030 u23 23)⟩,⟨Z618,Z1792,Z2965,Z4141⟩,⟨(R u82 (R u65 Z866 65) 82),Z2040,Z3493,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1182,Z2329,(R Z3938 u124 124),Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1212,Z2339,(R Z3944 u91 91)⟩,⟨Z380,(R Z1498 u125 125),Z2733,(R Z4035 u91 91)⟩,⟨Z633,(R u34 Z1801 34),Z2998,Z4153⟩,⟨(R u82 Z906 82),Z2053,Z3525,(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1260,(R u63 Z2401 63),Z3967⟩,⟨(R u65 Z441 65),Z1539,Z2794,(R Z4055 u109 109)⟩,⟨Z716,Z1875,(R u63 Z3137 63),Z716⟩,⟨(R u18 Z983 18),(R u34 Z2137 34),Z3769,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1329 82),(R u34 (R u18 Z2551 18) 34),Z3988⟩,⟨Z519,Z1617,(R Z2880 u184 184),(R Z4077 u124 124)⟩,⟨Z780,(R u98 Z1944 98),(R Z3229 u128 128),Z780⟩,⟨Z1065,Z2198,Z3899,Z1065⟩⟩,⟨⟨Z328,Z1412,Z2652,Z4016⟩,⟨Z593,Z1763,(R (R Z2934 u59 59) u185 185),Z4120⟩,⟨Z815,(R (R Z2008 u111 111) u119 119),Z3317,Z815⟩,⟨(R u82 Z1120 82),Z2258,(R Z3922 u23 23),(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1217,Z2375,Z3950⟩,⟨Z395,Z1503,(R (R Z2750 u119 119) u125 125),(R (R Z4040 u91 91) u109 109)⟩,⟨Z650,(R u98 Z1827 98),(R (R Z3015 u114 114) u124 124),Z4157⟩,⟨Z917,(R Z2063 u112 112),Z3613,Z917⟩⟩,⟨⟨Z172,(R Z1282 u91 91),(R (R u48 Z2456 48) u176 176),Z3975⟩,⟨(R u65 Z449 65),Z1545,(R Z2804 u114 114),Z4061⟩,⟨Z721,Z1894,Z3177,Z721⟩,⟨(R u82 Z1000 82),(R u98 Z2152 98),Z3816,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2594,Z3996⟩,⟨Z531,(R u95 Z1640 95),Z2901,(R Z4104 u109 109)⟩,⟨Z785,Z1958,(R u63 Z3244 63),Z785⟩,⟨Z1076,(R (R Z2217 u111 111) u123 123),Z3903,Z1076⟩⟩,⟨⟨Z333,(R (R Z1442 u91 91) u124 124),Z2679,(R Z4020 u23 23)⟩,⟨Z611,Z1779,Z2947,(R Z4125 u109 109)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u48 Z2013 48),Z3328,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u95 Z1157 95),Z2285,Z3928,(R u95 Z1157 95)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1224,(R u63 (R u48 Z2385 48) 63),Z3957⟩,⟨Z402,Z1513,Z2776,(R Z4046 u91 91)⟩,⟨(R Z670 u109 109),(R u98 Z1837 98),(R (R Z3094 u59 59) u188 188),Z4161⟩,⟨Z950,Z2093,Z3637,Z950⟩⟩,⟨⟨(R u1 Z200 1),(R u18 Z1293 18),Z2488,(R Z3979 u124 124)⟩,⟨Z486,(R u127 (R u95 Z1583 95) 127),(R u63 Z2814 63),Z4067⟩,⟨(R (R Z747 u31 31) u143 143),(R u34 Z1917 34),Z3220,(R (R Z747 u31 31) u143 143)⟩,⟨(R u82 Z1011 82),(R u98 Z2161 98),Z3848,(R u82 Z1011 82)⟩⟩,⟨⟨Z287,Z1395,Z2630,Z4006⟩,⟨Z547,(R u34 (R u1 Z1668 1) 34),(R Z2908 u119 119),Z4110⟩,⟨(R u48 Z792 48),Z1974,(R u63 (R u48 Z3267 48) 63),(R u48 Z792 48)⟩,⟨(R u18 Z1094 18),Z2223,Z3912,(R u18 Z1094 18)⟩⟩,⟨⟨Z341,(R (R Z1469 u31 31) u157 157),(R (R Z2695 u114 114) u124 124),(R Z4026 u23 23)⟩,⟨Z615,Z1789,(R (R Z2960 u123 123) u125 125),(R Z4130 u109 109)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u48 Z2025 48),Z3488,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u95 Z1163 95),(R Z2299 u173 173),Z3935,(R u95 Z1163 95)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1229,(R u63 Z2394 63),(R Z3963 u23 23)⟩,⟨(R u1 Z414 1),Z1533,Z2783,Z4050⟩,⟨Z702,(R u98 Z1841 98),(R u63 Z3127 63),(R Z4165 u124 124)⟩,⟨(R Z967 u91 91),(R (R Z2112 u97 97) u109 109),Z3670,(R Z967 u91 91)⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1322 82),Z2525,(R Z3984 u91 91)⟩,⟨Z498,(R u127 (R u95 Z1595 95) 127),(R Z2829 u23 23),Z4073⟩,⟨(R u95 Z767 95),(R u98 Z1937 98),(R (R Z3225 u125 125) u128 128),(R u95 Z767 95)⟩,⟨Z1053,(R (R Z2191 u59 59) u171 171),Z3868,Z1053⟩⟩,⟨⟨Z300,Z1401,(R Z2644 u123 123),Z4012⟩,⟨(R Z564 u91 91),(R u98 Z1736 98),Z2912,(R Z4114 u109 109)⟩,⟨(R u48 Z797 48),Z1988,(R u63 Z3271 63),(R u48 Z797 48)⟩,⟨(R u82 Z1109 82),(R u48 Z2235 48),(R Z3916 u124 124),(R u82 Z1109 82)⟩⟩,⟨⟨Z345,(R u95 Z1474 95),Z2716,(R Z4031 u23 23)⟩,⟨Z621,(R Z1794 u97 97),Z2966,Z4143⟩,⟨(R u18 (R Z900 u2 2) 18),Z2041,Z3495,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1199,(R u48 Z2330 48),Z3939,Z1199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1214,(R u48 Z2341 48),Z3945⟩,⟨Z382,Z1500,Z2736,(R Z4036 u91 91)⟩,⟨Z634,(R u34 Z1810 34),Z3001,Z4154⟩,⟨(R u82 Z907 82),Z2056,Z3553,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1268,(R u63 Z2402 63),Z3969⟩,⟨(R u65 Z443 65),Z1540,(R Z2800 u114 114),Z4057⟩,⟨Z718,Z1881,(R u63 Z3138 63),Z718⟩,⟨(R u18 Z985 18),(R u98 Z2145 98),Z3773,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1331 82),(R u34 (R u18 Z2557 18) 34),Z3993⟩,⟨Z522,(R (R Z1629 u31 31) u160 160),(R Z2883 u184 184),Z4078⟩,⟨(R u48 Z781 48),(R u98 Z1948 98),(R u63 Z3232 63),(R u48 Z781 48)⟩,⟨Z1069,Z2200,(R Z3900 u23 23),Z1069⟩⟩,⟨⟨Z329,Z1413,Z2655,(R (R Z4017 u23 23) u91 91)⟩,⟨Z600,Z1769,(R (R Z2935 u59 59) u185 185),Z4121⟩,⟨Z817,(R (R Z2009 u111 111) u119 119),Z3318,Z817⟩,⟨(R u82 Z1121 82),(R (R Z2270 u112 112) u124 124),(R Z3923 u91 91),(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1218,(R (R Z2376 u109 109) u112 112),(R Z3951 u109 109)⟩,⟨Z399,Z1504,(R (R Z2752 u119 119) u125 125),(R Z4042 u91 91)⟩,⟨Z652,(R u98 Z1828 98),(R (R Z3017 u114 114) u124 124),Z4158⟩,⟨Z926,Z2064,Z3632,Z926⟩⟩,⟨⟨Z184,(R Z1283 u91 91),(R (R u48 Z2458 48) u176 176),Z3976⟩,⟨(R u65 Z450 65),Z1546,(R Z2805 u114 114),Z4062⟩,⟨Z722,(R (R Z1900 u97 97) u109 109),(R Z3198 u190 190),Z722⟩,⟨(R u82 Z1007 82),(R u98 Z2154 98),Z3820,(R u82 Z1007 82)⟩⟩,⟨⟨Z244,(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R Z2615 u59 59) u179 179),(R Z3997 u109 109)⟩,⟨Z539,(R Z1658 u128 128),Z2904,Z4106⟩,⟨(R u48 Z786 48),Z1961,(R (R u63 (R (R Z3247 u31 31) u59 59) 63) u191 191),(R u48 Z786 48)⟩,⟨(R u18 Z1077 18),(R (R Z2219 u111 111) u123 123),Z3906,(R u18 Z1077 18)⟩⟩,⟨⟨Z335,Z1447,Z2680,(R Z4022 u23 23)⟩,⟨Z612,Z1780,Z2948,(R Z4127 u109 109)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u48 Z2016 48),Z3412,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1158,Z2286,Z3929,Z1158⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1225,(R u63 (R u48 Z2388 48) 63),(R Z3959 u124 124)⟩,⟨Z403,Z1515,Z2778,(R Z4047 u91 91)⟩,⟨Z671,(R u98 Z1838 98),(R (R Z3096 u59 59) u188 188),Z4162⟩,⟨Z953,Z2094,Z3639,Z953⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1297 18),Z2511,Z3980⟩,⟨Z488,(R u127 (R u95 Z1588 95) 127),(R u63 Z2817 63),Z4068⟩,⟨(R (R Z748 u31 31) u143 143),(R u34 Z1922 34),Z3222,(R (R Z748 u31 31) u143 143)⟩,⟨(R u82 Z1012 82),(R u98 Z2163 98),Z3849,(R u82 Z1012 82)⟩⟩,⟨⟨Z288,Z1398,Z2636,Z4007⟩,⟨Z551,(R u34 (R u1 Z1669 1) 34),(R (R Z2909 u119 119) u128 128),Z4111⟩,⟨(R u48 Z793 48),(R Z1979 u167 167),(R u63 Z3268 63),(R u48 Z793 48)⟩,⟨(R u82 Z1103 82),(R u48 Z2229 48),Z3913,(R u82 Z1103 82)⟩⟩,⟨⟨Z342,(R (R Z1470 u31 31) u157 157),(R (R Z2697 u114 114) u124 124),(R Z4028 u23 23)⟩,⟨Z616,Z1790,(R (R Z2961 u123 123) u125 125),(R (R Z4131 u109 109) u124 124)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u48 Z2028 48),Z3489,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u95 Z1169 95),(R Z2300 u173 173),Z3936,(R u95 Z1169 95)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1230,(R u63 Z2396 63),(R Z3964 u91 91)⟩,⟨(R u1 Z423 1),Z1535,Z2787,Z4051⟩,⟨Z711,Z1850,(R u63 Z3128 63),Z4166⟩,⟨(R Z969 u91 91),(R (R Z2115 u97 97) u109 109),Z3756,(R Z969 u91 91)⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1323 82),(R (R Z2537 u97 97) u114 114),Z3985⟩,⟨(R Z510 u66 66),(R u127 (R u95 Z1599 95) 127),Z2859,Z4074⟩,⟨(R Z772 u111 111),(R u98 Z1938 98),(R (R Z3226 u125 125) u128 128),(R Z772 u111 111)⟩,⟨Z1058,(R (R Z2193 u59 59) u171 171),Z3895,Z1058⟩⟩,⟨⟨Z302,Z1403,(R (R Z2645 u119 119) u123 123),(R Z4013 u124 124)⟩,⟨Z565,(R u98 Z1739 98),Z2919,Z4116⟩,⟨Z805,Z1991,(R u63 (R u48 Z3272 48) 63),Z805⟩,⟨(R u82 Z1113 82),(R u48 Z2240 48),Z3917,(R u82 Z1113 82)⟩⟩,⟨⟨Z346,(R u95 Z1475 95),(R Z2721 u181 181),(R (R Z4032 u23 23) u124 124)⟩,⟨Z622,(R Z1795 u97 97),Z2990,Z4145⟩,⟨(R u82 Z901 82),Z2043,Z3496,(R u82 Z901 82)⟩,⟨Z1200,(R u48 Z2331 48),Z3940,Z1200⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

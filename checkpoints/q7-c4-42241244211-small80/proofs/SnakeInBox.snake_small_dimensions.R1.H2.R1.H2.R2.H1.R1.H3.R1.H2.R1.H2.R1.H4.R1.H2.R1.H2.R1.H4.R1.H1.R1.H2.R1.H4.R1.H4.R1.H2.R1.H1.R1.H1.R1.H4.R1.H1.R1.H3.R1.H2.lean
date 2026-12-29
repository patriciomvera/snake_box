import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2082588 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 811075) (lf 3219847) (lf 9518817198302440800262)) (node (lf 119307817394327) (lf 1540279456911474758) (lf 1335374) (lf 119307817394327)) (node (lf 6715398561535624495238) (lf 1941613) (lf 639043) (lf 6715398561535624495238)) (node (lf 16443154611) (lf 3326235) (lf 16443154611) (lf 16443154611))) (node (node (lf 92919001391241) (lf 109964519030918) (lf 136349106503696) (lf 92919001391241)) (node (lf 2080595991) (lf 1663131) (lf 11677646894) (lf 2080595991)) (node (lf 783720904639398026) (lf 1990771) (lf 704590) (lf 783720904639398026)) (node (lf 66524279136297) (lf 3375425) (lf 66524279136297) (lf 66524279136297))) (node (node (lf 936845489248239752) (lf 14027432139) (lf 105563585773596) (lf 936845489248239752)) (node (lf 53328528744465) (lf 1876195) (lf 12214640694) (lf 53328528744465)) (node (lf 35737416622097) (lf 16712114357) (lf 1876064) (lf 35737416622097)) (node (lf 7084382990303170461848) (lf 3539279) (lf 7084382990303170461848) (lf 7084382990303170461848))) (node (node (lf 1237015) (lf 131955422757064) (lf 704542) (lf 1237015)) (node (lf 1876137) (lf 108807751456828358694338600) (lf 12483117114) (lf 1876137)) (node (lf 8855301943827497320616) (lf 2007261) (lf 16643981418) (lf 8855301943827497320616)) (node (lf 1581237) (lf 3309929) (lf 1581237) (lf 1581237)))) (node (node (node (lf 1597575) (lf 1859779) (lf 9663922192) (lf 1597575)) (node (lf 1269787) (lf 1777753) (lf 868387) (lf 1269787)) (node (lf 11879653543) (lf 1080994217999302828) (lf 786499) (lf 11879653543)) (node (lf 1396146674501730326) (lf 3522847) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 13624254603) (lf 15638012103) (lf 100065759117336) (lf 13624254603)) (node (lf 35736342749213) (lf 53332555702301) (lf 126455514972206) (lf 35736342749213)) (node (lf 1450157) (lf 134706483716275) (lf 868430) (lf 1450157)) (node (lf 136901614297269) (lf 3522881) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 1812111379) (lf 15906480269) (lf 15369207836) (lf 1812111379)) (node (lf 106113677861009) (lf 1892455) (lf 131953610063926) (lf 106113677861009)) (node (lf 62126769446929) (lf 1693419988130136120) (lf 16241279072) (lf 62126769446929)) (node (lf 12550824107) (lf 3424599) (lf 12550824107) (lf 12550824107))) (node (node (lf 47832447000599) (lf 12470512450370236071954) (lf 868382) (lf 47832447000599)) (node (lf 1368103) (lf 136904835915977) (lf 12885450816) (lf 1368103)) (node (lf 133602945179827) (lf 3187075) (lf 133602945179827) (lf 133602945179827)) (node (lf 1482909) (lf 3506545) (lf 1482909) (lf 1482909)))) (node (node (node (lf 1335443) (lf 1876181) (lf 105562780467216) (lf 1335443)) (node (lf 10404224881745549475850) (lf 66526426882073) (lf 16643981347) (lf 10404224881745549475850)) (node (lf 11879653513) (lf 1657386792527724592) (lf 15436636262) (lf 11879653513)) (node (lf 101167352135830) (lf 3359023) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 5301985297) (lf 14564270217) (lf 10201333784) (lf 5301985297)) (node (lf 53328528793617) (lf 1585320401323098192) (lf 136351119769646) (lf 53328528793617)) (node (lf 1360113478899417126) (lf 1099011914909499570) (lf 786518) (lf 1360113478899417126)) (node (lf 136901614297241) (lf 3260741) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 12013707411) (lf 53331750412365) (lf 1335326) (lf 12013707411)) (node (lf 1368227) (lf 127558852821190) (lf 12482797626) (lf 1368227)) (node (lf 97318524493969) (lf 136905574121688) (lf 16241279077) (lf 97318524493969)) (node (lf 12953542837) (lf 3318163) (lf 12953542837) (lf 12953542837))) (node (node (lf 100615582834835) (lf 6241820755) (lf 11677319203) (lf 100615582834835)) (node (lf 96218610196615) (lf 136905372803241) (lf 12885688384) (lf 96218610196615)) (node (lf 133603213598867) (lf 3449251) (lf 133603213598867) (lf 133603213598867)) (node (lf 175926222913568) (lf 3342709) (lf 175926222913568) (lf 175926222913568)))) (node (node (node (lf 319495) (lf 56630687948871) (lf 9664462864) (lf 319495)) (node (lf 12550627475) (lf 136903761928345) (lf 105564793733166) (lf 12550627475)) (node (lf 1400875) (lf 132506990739632) (lf 16241279043) (lf 1400875)) (node (lf 35737953558581) (lf 3424567) (lf 35737953558581) (lf 35737953558581))) (node (node (lf 5301854215) (lf 12175328511995280900106) (lf 10469228572) (lf 5301854215)) (node (lf 35736342732817) (lf 1035953273856082082) (lf 13087719478) (lf 35736342732817)) (node (lf 11745444006) (lf 16712114419) (lf 868438) (lf 11745444006)) (node (lf 106115288604825) (lf 3162443) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 14161436819) (lf 62128917192781) (lf 12885426206) (lf 14161436819)) (node (lf 434217) (lf 1908841) (lf 12483035194) (lf 434217)) (node (lf 132503030833297) (lf 942187) (lf 15435907174) (lf 132503030833297)) (node (lf 1532085) (lf 3514795) (lf 1532085) (lf 1532085))) (node (node (lf 84628054252200188107210772) (lf 14564368595) (lf 12483584058) (lf 84628054252200188107210772)) (node (lf 100617059360903) (lf 9150634525732254580904) (lf 12885770304) (lf 100617059360903)) (node (lf 7852171285) (lf 3424537) (lf 7852171285) (lf 7852171285)) (node (lf 106115221553312) (lf 3449251) (lf 106115221553312) (lf 106115221553312))))) (node (node (node (node (lf 1138823) (lf 1630403) (lf 3383707) (lf 1138823)) (node (lf 119307817394313) (lf 1540279456911474710) (lf 704547) (lf 119307817394313)) (node (lf 8486322024707295297670) (lf 16175177933) (lf 1597518) (lf 8486322024707295297670)) (node (lf 1515701) (lf 3359007) (lf 1515701) (lf 1515701))) (node (node (lf 221195) (lf 4899528713) (lf 85772107743256) (lf 221195)) (node (lf 1288047087694594070) (lf 120960373571738) (lf 11677728814) (lf 1288047087694594070)) (node (lf 837764100167843978) (lf 7852679219) (lf 786510) (lf 837764100167843978)) (node (lf 66524279136281) (lf 3440961) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 936845490254913676) (lf 15906480331) (lf 13087506460) (lf 936845490254913676)) (node (lf 53330676293657) (lf 1908965) (lf 15369420854) (lf 53330676293657)) (node (lf 62126769446959) (lf 2039929) (lf 15435874400) (lf 62126769446959)) (node (lf 9150449853405299277976) (lf 3162451) (lf 9150449853405299277976) (lf 9150449853405299277976))) (node (node (lf 17044108140563) (lf 1728595) (lf 786462) (lf 17044108140563)) (node (lf 1876141) (lf 136905372803303) (lf 131953878499386) (lf 1876141)) (node (lf 1466419) (lf 1941725) (lf 133057014022256) (lf 1466419)) (node (lf 12953428125) (lf 3285391) (lf 12953428125) (lf 12953428125)))) (node (node (node (lf 1204363) (lf 11953940565911115726914) (lf 95667175669776) (lf 1204363)) (node (lf 17044376608787) (lf 53332287348809) (lf 1335402) (lf 17044376608787)) (node (lf 12416524455) (lf 1974385) (lf 1597536) (lf 12416524455)) (node (lf 1396146124410372118) (lf 3178789) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 13624500363) (lf 14564335817) (lf 102264782405656) (lf 13624500363)) (node (lf 53328528793629) (lf 1810645) (lf 11677810734) (lf 53328528793629)) (node (lf 1417357) (lf 134156727894226) (lf 16107044942) (lf 1417357)) (node (lf 136902151184567) (lf 3547567) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 3422724115) (lf 5436465223) (lf 10469851164) (lf 3422724115)) (node (lf 105563922071696) (lf 57731273252903) (lf 133053121708086) (lf 105563922071696)) (node (lf 97318524526737) (lf 1693419987324829752) (lf 16643981408) (lf 97318524526737)) (node (lf 12550824091) (lf 3473751) (lf 12550824091) (lf 12550824091))) (node (node (lf 30238650327059) (lf 16309199059) (lf 16107044894) (lf 30238650327059)) (node (lf 56628540203047) (lf 136904835915945) (lf 13087801408) (lf 56628540203047)) (node (lf 133603213615283) (lf 3227907) (lf 133603213615283) (lf 133603213615283)) (node (lf 1417373) (lf 3539313) (lf 1417373) (lf 1417373)))) (node (node (node (lf 1597587) (lf 1026937276964864194) (lf 9664225296) (lf 1597587)) (node (lf 10537361555) (lf 66526963769417) (lf 16644333688) (lf 10537361555)) (node (lf 15637815465) (lf 1657386792259289136) (lf 868419) (lf 15637815465)) (node (lf 101167352037526) (lf 3309875) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 3154370571) (lf 15638012041) (lf 10201415704) (lf 3154370571)) (node (lf 53330676293663) (lf 1585320401323098144) (lf 102266795671606) (lf 53330676293663)) (node (lf 96768768688294) (lf 133605831098546) (lf 827478) (lf 96768768688294)) (node (lf 106115288703129) (lf 3293509) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 10403111059) (lf 53331750412361) (lf 11677319198) (lf 10403111059)) (node (lf 1400995) (lf 127558852821158) (lf 13087752250) (lf 1400995)) (node (lf 132503030849705) (lf 136905574121656) (lf 16242221170) (lf 132503030849705)) (node (lf 12953542829) (lf 3375457) (lf 12953542829) (lf 12953542829))) (node (node (lf 100615582834823) (lf 6241853525) (lf 11678277678) (lf 100615582834823)) (node (lf 127005338443943) (lf 132506789159081) (lf 12885729344) (lf 127005338443943)) (node (lf 6863008549520194945170) (lf 3482023) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1441187618644951072) (lf 3252619) (lf 1441187618644951072) (lf 1441187618644951072)))) (node (node (node (lf 581639) (lf 47834057990151) (lf 126453501706256) (lf 581639)) (node (lf 12550627467) (lf 119311240331416) (lf 11677491246) (lf 12550627467)) (node (lf 102816082665643) (lf 132506990543024) (lf 16241942642) (lf 102816082665643)) (node (lf 66524279136309) (lf 3506487) (lf 66524279136309) (lf 66524279136309))) (node (node (lf 5301985311) (lf 13758980235) (lf 10940022812) (lf 5301985311)) (node (lf 53328528777233) (lf 1089996469384528034) (lf 12214452278) (lf 53328528777233)) (node (lf 1450033) (lf 16443662549) (lf 16107044950) (lf 1450033)) (node (lf 136902151184553) (lf 3359055) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 29139004497941) (lf 62128917192721) (lf 548894) (lf 29139004497941)) (node (lf 10773348927599370633250) (lf 66528037642343) (lf 12483076154) (lf 10773348927599370633250)) (node (lf 106114751733905) (lf 942139) (lf 133056342933606) (lf 106114751733905)) (node (lf 1532077) (lf 3539297) (lf 1532077) (lf 1532077))) (node (node (lf 84628054252200188107210760) (lf 16443416787) (lf 12885426211) (lf 84628054252200188107210760)) (node (lf 127005875364007) (lf 9150666052578913616040) (lf 131954281152576) (lf 127005875364007)) (node (lf 12416622771) (lf 3490073) (lf 12416622771) (lf 12416622771)) (node (lf 581699) (lf 3506553) (lf 581699) (lf 581699))))) (node (node (node (node (lf 1204359) (lf 1663171) (lf 83572547584016) (lf 1204359)) (node (lf 119309428072601) (lf 1540279456911376406) (lf 1335382) (lf 119309428072601)) (node (lf 1384489) (lf 16175177901) (lf 704579) (lf 1384489)) (node (lf 1499191) (lf 3440927) (lf 1499191) (lf 1499191))) (node (node (lf 614411) (lf 7047028745) (lf 10200793112) (lf 614411)) (node (lf 1318945) (lf 1810525) (lf 11677769774) (lf 1318945)) (node (lf 11879686315) (lf 7718199347) (lf 1876046) (lf 11879686315)) (node (lf 66524816023577) (lf 3473729) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 936845490254913672) (lf 14832771277) (lf 10469687324) (lf 936845490254913672)) (node (lf 53330676293649) (lf 1941733) (lf 126456051843126) (lf 53330676293649)) (node (lf 62126769446957) (lf 1693419988130267224) (lf 868448) (lf 62126769446957)) (node (lf 1531963) (lf 3342675) (lf 1531963) (lf 1531963))) (node (node (lf 30238650343447) (lf 63227757764691) (lf 1875998) (lf 30238650343447)) (node (lf 1876149) (lf 132506789404873) (lf 133053390143546) (lf 1876149)) (node (lf 92487031319405306755432466) (lf 16376496348) (lf 136355548954736) (lf 92487031319405306755432466)) (node (lf 1581229) (lf 3457393) (lf 1581229) (lf 1581229)))) (node (node (node (lf 1335435) (lf 1679561) (lf 100065222246416) (lf 1335435)) (node (lf 17044376608779) (lf 66526963769431) (lf 16241279011) (lf 17044376608779)) (node (lf 15637749927) (lf 1657386792527921232) (lf 1876163) (lf 15637749927)) (node (lf 101717107859607) (lf 3309861) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 3154370577) (lf 15638077641) (lf 105563317338136) (lf 3154370577)) (node (lf 35736342749209) (lf 1810637) (lf 131953073193006) (lf 35736342749209)) (node (lf 1941677) (lf 134156727894194) (lf 16241279054) (lf 1941677)) (node (lf 101717107875993) (lf 3178821) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 3422773267) (lf 1504246261309063238) (lf 133051376877596) (lf 3422773267)) (node (lf 319523) (lf 1612345848116297798) (lf 136351656640566) (lf 319523)) (node (lf 132503030849709) (lf 136905641238745) (lf 868453) (lf 132503030849709)) (node (lf 12550758555) (lf 3490135) (lf 12550758555) (lf 12550758555))) (node (node (lf 30238650327047) (lf 16309182611) (lf 16241279006) (lf 30238650327047)) (node (lf 88859811084653856798556166) (lf 128108608430249) (lf 12885540928) (lf 88859811084653856798556166)) (node (lf 102816619585683) (lf 3293443) (lf 102816619585683) (lf 102816619585683)) (node (lf 864793395117523100) (lf 3277173) (lf 864793395117523100) (lf 864793395117523100)))) (node (node (node (lf 873787397950750854) (lf 1630279) (lf 9664315408) (lf 873787397950750854)) (node (lf 10537361547) (lf 66526963769369) (lf 100067235512366) (lf 10537361547)) (node (lf 15637881001) (lf 132507057856721) (lf 1597546) (lf 15637881001)) (node (lf 100617260679318) (lf 3326259) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 5301854219) (lf 1663051) (lf 133051108442136) (lf 5301854219)) (node (lf 35736342732825) (lf 1585320401323032608) (lf 105565330604086) (lf 35736342732825)) (node (lf 11812593834) (lf 2007157) (lf 1876054) (lf 11812593834)) (node (lf 136902151184565) (lf 3342661) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 12013723795) (lf 62128917192783) (lf 12214255646) (lf 12013723795)) (node (lf 1466531) (lf 127558852591782) (lf 12482887738) (lf 1466531)) (node (lf 106114751783057) (lf 136905573990584) (lf 16643981413) (lf 106114751783057)) (node (lf 12953542813) (lf 3440993) (lf 12953542813) (lf 12953542813))) (node (node (lf 83573018345606) (lf 7852499029) (lf 12215148598) (lf 83573018345606)) (node (lf 100616656707719) (lf 136904835670185) (lf 15369502784) (lf 100616656707719)) (node (lf 8929043885775664726162) (lf 3514795) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12953526449) (lf 3375481) (lf 12953526449) (lf 12953526449)))) (node (node (node (lf 11208417415) (lf 98531217821732469624815622) (lf 9664544784) (lf 11208417415)) (node (lf 51129237069845) (lf 1810643) (lf 13087653934) (lf 51129237069845)) (node (lf 96218878664843) (lf 132506722107568) (lf 16643981379) (lf 96218878664843)) (node (lf 35737953558553) (lf 3522871) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 792721505079361672) (lf 112163810721930) (lf 95667980976156) (lf 792721505079361672)) (node (lf 53330676293661) (lf 860261) (lf 12214517814) (lf 53330676293661)) (node (lf 35737416622125) (lf 16443662517) (lf 16241279062) (lf 35737416622125)) (node (lf 136902151184537) (lf 3440975) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 46731190542357) (lf 132505178579089) (lf 1597470) (lf 46731190542357)) (node (lf 1417379) (lf 66528037642313) (lf 15369453626) (lf 1417379)) (node (lf 132503030800529) (lf 876603) (lf 16107044970) (lf 132503030800529)) (node (lf 1532061) (lf 3457383) (lf 1532061) (lf 1532061))) (node (node (lf 88520954929289) (lf 14832836821) (lf 12886237248) (lf 88520954929289)) (node (lf 127005338427527) (lf 7315742795) (lf 133053792796736) (lf 127005338427527)) (node (lf 1482931) (lf 3522841) (lf 1482931) (lf 1482931)) (node (lf 614467) (lf 3539321) (lf 614467) (lf 614467))))) (node (node (node (node (lf 1335431) (lf 1728707) (lf 85771570872336) (lf 1335431)) (node (lf 7969822186296669536392) (lf 1540278906820018198) (lf 1335392) (lf 7969822186296669536392)) (node (lf 7046897705) (lf 15906480301) (lf 1597526) (lf 7046897705)) (node (lf 1396146674501828630) (lf 3490079) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 11476770955) (lf 14564270279) (lf 95667712540696) (lf 11476770955)) (node (lf 18144022470681) (lf 53332555767837) (lf 15369355310) (lf 18144022470681)) (node (lf 1417387) (lf 134706483716307) (lf 15435874382) (lf 1417387)) (node (lf 101717107974297) (lf 3506497) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 7674638256168252833928) (lf 15906513101) (lf 10469769244) (lf 7674638256168252833928)) (node (lf 88521223381137) (lf 2007269) (lf 12214681654) (lf 88521223381137)) (node (lf 62126769446953) (lf 1693419988130267192) (lf 16107044960) (lf 62126769446953)) (node (lf 3959840795) (lf 3359063) (lf 3959840795) (lf 3959840795))) (node (node (lf 47830836387863) (lf 63227757748243) (lf 15435874334) (lf 47830836387863)) (node (lf 1026919682631073954) (lf 132506789404841) (lf 136351925076026) (lf 1026919682631073954)) (node (lf 102816619602099) (lf 3162371) (lf 136355683172466) (lf 102816619602099)) (node (lf 1581213) (lf 3482023) (lf 1581213) (lf 1581213)))) (node (node (node (lf 1597579) (lf 1876169) (lf 102264245534736) (lf 1597579)) (node (lf 32437673631771) (lf 53332287348761) (lf 16241680498) (lf 32437673631771)) (node (lf 12416589993) (lf 1657386792527921200) (lf 15435874371) (lf 12416589993)) (node (lf 101167352135846) (lf 3309863) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 5301854225) (lf 15638143177) (lf 10201251864) (lf 5301854225)) (node (lf 53328528793625) (lf 1810589) (lf 133052584837166) (lf 53328528793625)) (node (lf 3288719399) (lf 134156727763122) (lf 16643981390) (lf 3288719399)) (node (lf 136901614297257) (lf 3195205) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 5570256915) (lf 1712209) (lf 136349911810076) (lf 5570256915)) (node (lf 417827) (lf 128108608643239) (lf 105565599039546) (lf 417827)) (node (lf 106114751783081) (lf 136904835801273) (lf 1876074) (lf 106114751783081)) (node (lf 102816283967642) (lf 3539287) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 47832447049751) (lf 5973385299) (lf 16643981342) (lf 47832447049751)) (node (lf 100617059377319) (lf 136905372803273) (lf 12885606464) (lf 100617059377319)) (node (lf 133603213631667) (lf 3326211) (lf 133603213631667) (lf 133603213631667)) (node (lf 175926222979104) (lf 3309941) (lf 175926222979104) (lf 175926222979104)))) (node (node (node (lf 4764803079) (lf 47834058006599) (lf 9664380944) (lf 4764803079)) (node (lf 12550643867) (lf 136903762026649) (lf 102266258800686) (lf 12550643867)) (node (lf 8560118009301034123400) (lf 132506990739664) (lf 16107044931) (lf 8560118009301034123400)) (node (lf 1515577) (lf 3359031) (lf 1515577) (lf 1515577))) (node (node (lf 3154370567) (lf 58829174300683) (lf 136349643374616) (lf 3154370567)) (node (lf 53328528777241) (lf 1585320401054597152) (lf 12214362166) (lf 53328528777241)) (node (lf 11812593830) (lf 13724904574675183108148) (lf 15435874390) (lf 11812593830)) (node (lf 136901614280857) (lf 3162439) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 14161207443) (lf 53331750412305) (lf 12482723870) (lf 14161207443)) (node (lf 1859747) (lf 127008761233574) (lf 12482953274) (lf 1859747)) (node (lf 132503030849681) (lf 136904768684216) (lf 16644874360) (lf 132503030849681)) (node (lf 1581243) (lf 3490145) (lf 1581243) (lf 1581243))) (node (node (lf 1253401) (lf 7852433429) (lf 12482723875) (lf 1253401)) (node (lf 127005875314855) (lf 8855486620552901755048) (lf 126456722931776) (lf 127005875314855)) (node (lf 7852171315) (lf 3547567) (lf 7852171315) (lf 7852171315)) (node (lf 12953526433) (lf 3424633) (lf 12953526433) (lf 12953526433)))) (node (node (node (lf 13356032135) (lf 127007083520135) (lf 133050571571216) (lf 13356032135)) (node (lf 8117288054694580748428) (lf 1728667) (lf 11677581358) (lf 8117288054694580748428)) (node (lf 102816082649227) (lf 1085497268139327664) (lf 16644595832) (lf 102816082649227)) (node (lf 66524816023607) (lf 3350935) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 936836693155217544) (lf 6241787981) (lf 102265050841116) (lf 936836693155217544)) (node (lf 35736342700049) (lf 958565) (lf 12214599734) (lf 35736342700049)) (node (lf 35737416622121) (lf 16712114389) (lf 16643981398) (lf 35737416622121)) (node (lf 136901614182553) (lf 3457359) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 954862087519248530) (lf 132505178546321) (lf 639006) (lf 954862087519248530)) (node (lf 1417385) (lf 108807456308923179341512744) (lf 126456320278586) (lf 1417385)) (node (lf 132504104607889) (lf 2007277) (lf 16241279082) (lf 132504104607889)) (node (lf 12953493661) (lf 3211625) (lf 12953493661) (lf 12953493661))) (node (node (lf 101715631349911) (lf 16443449557) (lf 1597603) (lf 101715631349911)) (node (lf 127005875298439) (lf 7181459531) (lf 136352327729216) (lf 127005875298439)) (node (lf 12148170901) (lf 3244315) (lf 12148170901) (lf 12148170901)) (node (lf 680003) (lf 3187075) (lf 680003) (lf 680003))))))
set_option maxRecDepth 65536 in
private def p2082588 : Prog := (q (q (q (q (q (q (q (q (q (w 0x84a2b4c2550499 0x100c1c1456b8456 0x15b605183a10707 0x15be2a182db0a95) (w 0x7cc1d4c3770751 0x15ce1fc83f68ae3 0x100c1c845758746 0xfdc1fc83d48723)) (q (w 0x15de1a482b707ef 0xf4a2bcc0b3056d 0x100c1fa457b8706 0xf761b983dc8afb) (w 0xbea2bec57d072d 0x9042b5457f821a 0xfee1ba83fa8b03 0x7ca1bbc3770711))) (q (q (w 0x5c400a43898286 0x5ec0b9417181aa 0x161619c832e8b07 0x133a0d9c1b301cd) (w 0xf5a2c3c1e703ba 0x162e1d3858987b2 0xf9c1df458d856a 0xdc61b88398877f)) (q (w 0x521ccc57b0569 0x134c23c8093012a 0x11f400a4093812e 0x142c00a43e789d6) (w 0x11e400a447d890e 0x6e40d9447989a6 0xe5e20183968367 0xd22243c57d0311)))) (q (q (q (w 0x15d41a443fb87f6 0x16461cb83a08b1f 0x164e16282c706c9 0xe141e4c3f90791) (w 0xf1a2cbc2850b2b 0xdc41c243c78806 0x12e423a80148b33 0xfee1fd83cc88eb)) (q (w 0x14fa1dec3c90779 0x166e27784bd033e 0x84a2cec0fb0329 0xa34266459f855a) (w 0xf4a2d0c4bf097a 0xdd41c345a3878e 0x13c40cf854a86eb 0x12140734387897e))) (q (q (w 0xeb410544858a6a 0x169e19c83548b4b 0xb042d4c2c70659 0x16b62c581f08b57) (w 0x4da2d7c3390659 0x100c1dd45b181f6 0xd42201c3d30777 0xb9c16a45b38672)) (q (w 0x127400a45b581e6 0x120400a45b788e6 0x5fc02f44818a06 0xb04163832a82ff) (w 0x16ee08f81348b73 0xc6c18c822d05f1 0x3bc0a781368b7b 0xb0c16383528b7f))))) (q (q (q (q (w 0x1c40b681908b83 0x17161b983e48b87 0x171e250828d0961 0x4d201ec0270079) (w 0xffc1b345c98236 0x173616c83468b97 0xd9e1b483670001 0xda60c4857d0695)) (q (w 0x10da091c1250245 0x1262092c19d033e 0xd222bec495033e 0xdcc1d245cf8346) (w 0x67c22c437387ca 0x13ac0cf851e87cb 0x167e155859e8ba3 0x174e0f78591030d))) (q (q (w 0x4da2eac1290269 0xffc1e145d782a2 0xee22ecc3ad0787 0x68c27f43b987fe) (w 0x121e24383468bb7 0xc5c18d811305f1 0x1776148834885f3 0xeb22efc18303f1)) (q (w 0xeb610580010b96 0x5ca2e5c32f0a59 0x5bc0ca45e182fa 0x17960b781ce8bc7) (w 0x88215cc2c10571 0x16b415945e7844e 0x17ae1ec83e88bd3 0xd522f6c28f0565)))) (q (q (q (w 0x7ca08ac351022a 0x12c42be81870b22 0xa0a2c8c4950932 0xc222cac0a30b2a) (w 0x17be1b28243025a 0xd922f8c16f0665 0x163c0f745f3825a 0xa142d182b68b1f)) (q (w 0x15ee2bd82b68beb 0xf5a2fbc08f0145 0x5bc19643d78bd6 0xadc201824c8bd7) (w 0x17e60b181868807 0x28c2ccc599030d 0x15ee2bd80a28bf7 0xada2cbc5970145))) (q (q (w 0x56c0fc45fd84a6 0x180612a84ac8bff 0x64a301c0ab0879 0x82a07ac0f5035a) (w 0x180c05143b5876a 0x17d2302c089012e 0xf32303c0690186 0x6cc0fc43cd87b2)) (q (w 0xe761d5839c8367 0x182618683d70561 0x28a305c2550621 0x27c21e460d80de) (w 0xfba04fc0a50156 0x82c19b83b307a2 0x109c0af81b287df 0x2c405784990816)))))) (q (q (q (q (q (w 0x129c23980a50166 0xf541e4828282bf 0xb4c00f82208367 0x15fc16b401f85a2) (w 0xce41b2447385a2 0x82a307c59f0aff 0xfdc1a243b38766 0x9a42ec820a8c23)) (q (w 0x184e0f284988bb3 0xd9230ac06f030d 0x93c15b46178556 0x64400e818e8c33) (w 0x146028817e8c37 0x4020bfc0d70571 0x344081410181a2 0xae606b82ba8207))) (q (q (w 0x5d2110c2030441 0x34c090417581aa 0x5ce06a81728243 0x8f215dc2c50611) (w 0x8142c0423d840a 0xbde16182f6840b 0x160a17dc2c305f5 0x34c091430981aa)) (q (w 0x160610185e68247 0xcda16fc2bd05bd 0x7ec10e42bf857e 0x8e60fe8238843b) (w 0x592170c2bd05c1 0x7fc1344165819e 0x33606680ec84d3 0x1782076c07301e9)))) (q (q (q (w 0xa3c30340f581aa 0xdb61b68000866f 0x21b7c36f0001 0xe2c06d400186d6) (w 0x36e1c680da86d7 0x82a1c5c3af0415 0xfe41bc420b8762 0xdee1ec837a86f3)) (q (w 0xeda1bec3ab06f9 0x10041c5438d87fe 0x61f980008717 0xdb2105c3e30415) (w 0xf441d9436d87a2 0xe061cf83808757 0xdba1cac39f0729 0x34400a436f873e))) (q (q (w 0x35e06b801481a3 0x52069c0d30029 0x37400a40d581aa 0xe7e228801481bb) (w 0x521d7c48f0029 0x124c00a43b18876 0x5624580148767 0x39a003c00701cd)) (q (w 0x44073400d801a 0x39e23f80e68023 0xae21dbc20902fd 0x82406b42b98582) (w 0x39e28680e681af 0xeba1cfc45d073d 0x110c1d843af8a36 0xece28f83b28763))))) (q (q (q (q (w 0x35200ac5150029 0x48206ac00d000e 0x7c21e8c1cf024e 0xdb41c943d98752) (w 0xcb413d83328727 0xf8e09682ba84f7 0xb640f985750695 0xfce18d83170276)) (q (w 0x3400880070b6d 0x58c131832e87f3 0xb3e167818e87ff 0x26c0c780ff0b6d) (w 0xcd42c7440182de 0x110e03385948877 0xfe2228c3a903dd 0x11fe25381b50376))) (q (q (w 0xa0a239c4730951 0xc04186448b80d2 0xeac1f0448f86ca 0xf8622883ce8757) (w 0x11ca249c3590955 0x11ce25382150432 0x12ba1f1c3e306c9 0xcfc1b244938926)) (q (w 0x7cc1b98312895f 0x14360f3849886e7 0x8721fcc4a707f1 0x41c16f421d8036) (w 0xb7e286843c820f 0x114a286c0ab0166 0x2dc16f415f82be 0x8b418c45758186)))) (q (q (q (w 0x87412645838636 0x178619e832c843b 0xf7c1a281070691 0x56c1fc41078716) (w 0x102c0f281f903c2 0x29405e80bb0932 0x93401282388717 0x8e62c582b2804b)) (q (w 0x11441ed43df83de 0x179e1c780cc8b17 0xadc2bc80ab05bd 0xb5c11482d285bf) (w 0xa8615083d08453 0xff403083770145 0x65c07f83490bc6 0x22404c84010b6e))) (q (q (w 0xcbc19a82a10546 0x1006229816f0a1a 0xc6c0eb813b0b21 0xa8412081630a1a) (w 0x906229823d0486 0x41c19a81cb065d 0xacc129825104e2 0x15cc1e985950af6)) (q (w 0x10f41c283830156 0xa8c04480970c0a 0x100424a806f0482 0x125c164849b094a) (w 0x124c22984ab06ba 0xc2c25884a10b8e 0x15f403785d2820f 0x75c24a815f0932))))))) (q (q (q (q (q (q (w 0x73c0b1816f03b6 0x41c04d82a30056 0x114c255835d092e 0x41e25884a10926) (w 0xca428684730805 0x8f415085ef041a 0x171c25084a7046a 0x57e256825508a6)) (q (w 0x22404b86030af5 0x1254037815f0546 0x12ac1ae84970802 0x12842e3849308a6) (w 0x41c25682550962 0x15f404f858e82bf 0x7740eb805f0932 0xcd419d833d02de))) (q (q (w 0xac01485ef039e 0x57c005809b0546 0x12c42538453020e 0xd7424b84930b8e) (w 0x2cc1f040298956 0x75c02fc4990afa 0x41e0378283013f 0x178c0c781ad00e9)) (q (w 0x4841fc800301ee 0x5bc0e781db03b2 0x57c083849482bf 0x98c136829f08a6) (w 0x171c25084b10052 0x12ac1ae84970926 0x41e015823c8053 0x179a0afc361065d)))) (q (q (q (w 0x22c0d0803906da 0x18340c3818b011a 0x58c0b7849500de 0xf6c1bb839d02be) (w 0x126c22980ab0566 0x171c25084b108e2 0xd7424b84930592 0xa4157843d054a)) (q (w 0xa6014829d0956 0x8d624b835d0955 0x8d424e817f0be1 0xa1211ec4930052) (w 0x8f424a806f013e 0x171c258823508a6 0x128401484a90432 0xbe41798316813f))) (q (q (w 0x7641af824f07f2 0x143419682b703b6 0xb7c30084a702de 0xd7424b81d700be) (w 0x127422984ab02fe 0xf241ea84930962 0x171c04f82630502 0x128401484a90432)) (q (w 0x17e1cc80a28053 0xcb204fc39d0bf1 0xa0211ac33d02d6 0x5bc0c7423d8432) (w 0xa860ed83f88483 0x128a083c107039d 0xee42d240298052 0xeac1704025804a))))) (q (q (q (q (w 0xb86181836485bf 0x7a17cc0bd0c25 0x84a00fc2d1044e 0x15aa1ccc299052e) (w 0xfe2122c27d048a 0xd3424743ab8306 0x5b40ca43b985b2 0x109c03484948803)) (q (w 0xfe2201c1af037e 0xcca238c1e903d6 0xbe421e447384da 0xbe60c1847107f2) (w 0x15fc12a83010c11 0x8bc171859f095a 0xa24253849d05b2 0xe2c2c482b6891f))) (q (q (w 0x9541dc843d07d2 0xb8c17584ad08e2 0xa821a7c289069e 0x5bc24a81870806) (w 0x5ee0cb816302f6 0x15fc0ec830707f1 0x129c24e859f0426 0x109c03384528543)) (q (w 0xa0c20182a10532 0x5ec197826304f2 0xf6c1e9839d078e 0xa8625083390512) (w 0xc140ae81b707f1 0x15d418b831d084e 0x95412b84ad0816 0xa8415882b3049e)))) (q (q (q (w 0x123c1a9835d092e 0x124c19c82890946 0xa0a150c4ab0052 0xe5c1e3818707fe) (w 0x125406181ef0742 0x6fc20181af084e 0x60c23f83f90932 0x4b41a78353032e)) (q (w 0x128c15082a50afe 0x124c25083390512 0x15a425642a18052 0x84c17f857f0606) (w 0xb6411782cd0b3e 0xd7424b817b06a6 0xf2c1ce83bf07ba 0x98c13c8281079e))) (q (q (w 0x5fc10c832b065a 0x12ac25082a10952 0x129c24e82890672 0x5ee25180290926) (w 0x60c0f7861307f1 0xac41ed83a905f2 0x16340f742a1832e 0x6f424c819705f2)) (q (w 0x1284150828f084e 0xd5408a84a304aa 0xa4249817b0672 0x84c181857e8543) (w 0x5fc195826b0b3e 0xa8425682e305de 0xce41a884a7093a 0x5fe014849302f6)))))) (q (q (q (q (q (w 0xa942bf812d0755 0xce408a835502fe 0xa6014849302f6 0x122a0bdc11305ed) (w 0x12bc109417f851e 0xfdc15942a18b3e 0xbde10a82848563 0xbe618683d7056d)) (q (w 0xd5a17fc611056d 0xe2e175834f837e 0xd42014c029093d 0x342122c365048a) (w 0x13321d5c01d00ae 0xec22a43b9834a 0x4f409f80da87af 0x4f6017840c81b7))) (q (q (w 0x130c008800d08e9 0x9e4195413f800e 0xbc25d427f84fe 0xfde07982d487d3) (w 0x48e09b81230271 0x7e209fc4c3027d 0x11ca1fcc15b0372 0x12e423a83ff82e2)) (q (w 0x102e094831a8807 0xb5c16c80e906d1 0x5342de436985a2 0x6040b9442781be) (w 0x4e20c0c3330656 0x40221ec0d301a2 0x40616882d7021a 0x155a022c15d0089)))) (q (q (q (w 0xec20444718b82 0xb420a40318062 0xbe2018c03108be 0xec23142f984aa) (w 0x11ce0378282882b 0x13b223fc10f06a5 0xc3418782550286 0x13b401d8458861b)) (q (w 0x3400383ae8917 0x1c23c448f8aa6 0x4ca23cc4dd001a 0x3400380d301a2) (w 0x73409a449381ce 0x11e60088478892b 0xe7a249c0110925 0x442328007001a))) (q (q (w 0x441f3449788ca 0x46c08f80070933 0x3424c449b89ea 0x65224cc4f5000e) (w 0xd2207cc0f900e6 0x49c0e742b18562 0x127e1148220893b 0x128e27b821909dd)) (q (w 0x4da213c305084d 0x1a252c10f0216 0x12ea253c1b50376 0x3c409b44a98432) (w 0x12b607e81368957 0x91c116831504c1 0xc56018845284c3 0x125a257c2550569))))) (q (q (q (q (w 0xada258c15902ba 0x53418a44f78b5a 0xc56182858304be 0xc422981270269) (w 0xa3423044538252 0x11bc18c82d905fe 0xa841558365066a 0x9742318213017a)) (q (w 0x79421c845908a6 0x93c18a81eb0252 0xaae182846508ba 0x11a419c835908d9) (w 0x11a2229c115062b 0x93c18e450d86b2 0x7bc1d38589056e 0x43c22c84250186))) (q (q (w 0xd4c0cb81bb037e 0x11b22b5c28905e2 0xc542b5450d8a1a 0x76424b845308c6) (w 0x114e1ae8468862b 0xc5618a856b88ae 0x84a2bac1bb06a5 0x4ec2b8457d84be)) (q (w 0x163617582d28ae3 0x11ba155c2ab0635 0x1646144828d06ae 0x16b627382910855) (w 0x16de14682910861 0x16dc21b828f0a95 0x14c414a842e8b6f 0x10ca2dbc5b70a7e)))) (q (q (q (w 0x15222dec545051e 0x4da2e3c435051e 0x522f3c113021a 0x153c253800d0022) (w 0x17d2253c1bb036a 0x3cc24945ef8432 0xd422fcc2c1076e 0x84610882c30536)) (q (w 0xb7a300c20f058e 0xaf615e81fb042e 0xada16fc3e90819 0x82415c43e984aa) (w 0xeae10383aa8573 0x185a301c0c907f1 0x4406a46058676 0x109e071842681ab))) (q (q (w 0x35215ec2190579 0x137423c40d581ce 0xb4c11482fa88f3 0x34008843c8453) (w 0x3400883b285f7 0xb5a26ec557000e 0xc14155449f893e 0x3400880d68557)) (q (w 0x352303c2c1000e 0x44068416782ce 0x1846073800d0c13 0xdbe046808b06dd) (w 0x5bc120801d0321 0x184e0778136803b 0x117a30bc0fb031d 0x6d4303461d8432)))))))) (q (q (q (q (q (q (q (w 0x181a2bac3530aea 0x520d4c1a9035e 0x153c008800d000e 0x6b40778192802b) (w 0x4400380d28c3f 0x3400384808c43 0x14a2311c5250022 0x189e26a862586ba)) (q (w 0x18a623c835d0029 0x11e2315c3590029 0x123c0eb862d86b6 0x4430380d50b5e) (w 0x7840f2834308e2 0x18c619c83528c5f 0xd6e1ae835b0abd 0xd6c270835909c9))) (q (q (w 0x18c4272c1d706b7 0xeba2afc62f05e2 0x18ae00880070c56 0x16bc2478359094d) (w 0x181c0d581d70612 0x6ae2af81b50376 0xb1c0de820f0421 0x6d40dd81ab0022)) (q (w 0x19421741ab8abe 0x7940d541b580de 0x44003847c8357 0x2dc2024211801a) (w 0x19c25e43098176 0x8420dac1b50852 0x4424742118a82 0x123e037818888fb)))) (q (q (q (w 0x148a253c03b0a45 0x50c0f84415882a 0x67405681ee8abf 0xe561ca83f08c5f) (w 0xb0e16382c306a1 0x10c01f811102c1 0x6dc0df8622807f 0x4460b7832e8087)) (q (w 0x5860a581510909 0x8a21a8c2930bf9 0x1182169c2d30bce 0xd4a1f8c5210076) (w 0x3cc2c642e385c6 0x54c0a684848b1b 0x18ce07981368bfb 0x14e2036c06d06cd))) (q (q (w 0x4da31ac4d706ba 0xe641ab46378bf2 0x18e60df830305e2 0xce41aa82ad0731) (w 0x18f617586308c77 0x1b231fc5730b99 0xfb415f406b80d6 0xfb6175857480db)) (q (w 0xce01b803306d9 0x118201bc05902e5 0x9b40b94641836a 0x9742be41738656) (w 0x18c4117817a84bb 0xb641ab417b8b4e 0x5a42f0457d8512 0xb9412f831c8c87))))) (q (q (q (q (w 0xa94180857e84bf 0xa2416c85e9061e 0x36a187c5a70c62 0x67c0f740338066) (w 0xe4e1c9816481b7 0x1c00680d10329 0x19160b380e70022 0xe5c323c3a103dd)) (q (w 0x17260a585c88c93 0x6000837f0121 0x4421bfc09b039d 0xe041e2411184c6) (w 0x24602782690122 0x7fe0fd81ff050d 0x3a409781370051 0x1341c9412f8276))) (q (q (w 0x16643064381819e 0xddc306439380de 0x166601d8028878b 0x12aa1b5c19906d5) (w 0x94c2fa464b82a2 0xa210bc2170516 0xbc20f42538916 0x1a42e9464d8a5a)) (q (w 0x8bc14d464f833a 0x9f61aa835304fa 0x10a2328c03b0a55 0x10b21dcc1250772) (w 0x1092092c1250bb6 0x18822edc1b500d2 0xd52310c0e7001a 0x21a0dbc341036e)))) (q (q (q (w 0xcfc0ba805100aa 0x840df81150b4e 0xb0c0db80d5036e 0x16bc08a860680a3) (w 0x76c00640558672 0x76c0ec8210810f 0x5640ae80d48423 0xcfe0bb838082b3)) (q (w 0x7ce1d4812f03e5 0x6440d681a70c89 0x194e2dc85528683 0x10232ac1dd0195) (w 0xbc408982bb0492 0x20c042835304c2 0x5ac0ed805101aa 0x98616280c70672))) (q (q (w 0x5d412180590545 0x7640e583630576 0xd641d7424383b6 0x2400780130a2a) (w 0xc0c18280510732 0xb1406382610486 0xcac10483988013 0xa7415680510b72)) (q (w 0x3e19c857f03b6 0x90e29483590a59 0x4ec32884f704aa 0xae40808103022e) (w 0x81418b80050052 0x167c1b282a3069a 0x2142c085c101aa 0xa2414c82970106)))))) (q (q (q (q (q (w 0x26402c81db00a2 0x3c0ba80050026 0x31c052800903b2 0x18f41db40058caa) (w 0x76402a8607010a 0xd4a004c1db0b5e 0xc3412a82d90086 0x7c41d285c50622)) (q (w 0xbc4073400f8286 0x1461aa83530732 0x1440df80870c55 0xd7c00786510606) (w 0xc04162802903b2 0x14052800903b6 0xbc40ae83188013 0x1462a9847c801f))) (q (q (w 0xec311405586b2 0xbda02cc651001e 0xe2c17582d50512 0x4c407480eb0a4e) (w 0x183404481cf0232 0xec25d862300de 0xe841c18391078e 0x14aa041c14303e2)) (q (w 0x162042c623001e 0x240ec81db0106 0xa432a80a5000a 0xa425380290916) (w 0x50c12a84f6800b 0xadc16c85908013 0x17142c480598626 0x9540f883a5074e)))) (q (q (q (w 0x125c23581bf0286 0x117c0ec81db062a 0x294002846308b2 0x18e400740058052) (w 0x10840cf840c8107 0xc9419a85ca810f 0xff4239834904c6 0x61c0f98163079e)) (q (w 0x67c14686490312 0x117c25d852f00de 0x3ae01d846a818f 0x11ba004c28d0012) (w 0xec25841018076 0xadc16c824f063a 0xe9c2b985890696 0xa340cf81ef0746))) (q (q (w 0x45e0ec83d70207 0x4660f782a50471 0x4c606380090201 0x4c406381170201) (w 0xa42458029014a 0x140ee80cb082a 0xec28640058052 0x45e0a1860a8203)) (q (w 0x2040c9810d0c89 0x7641af835506a6 0x2060d885c103b6 0xe942e2830f0485) (w 0x6c4042814303e2 0x15f415b408583b2 0xe9c2e285890626 0x50c12a81f1074a))))) (q (q (q (q (w 0x34068818e8263 0x59c0738175800e 0x21409880eb001e 0x29404081d903b6) (w 0xa40d885c30b82 0x32c20a80290916 0x3e014800503ba 0x186c1cf803b0901)) (q (w 0x6ca040c09b0396 0x93c2f882b704c6 0x3dc0138041076e 0x188c240828d0212) (w 0x93c2f740858a5e 0x42407b804108ce 0xe7c24b828d004e 0x1f4042803b08de))) (q (q (w 0x740c881cf00c2 0x170c052816f0482 0x1061ac854e804f 0x9c03ec1010485) (w 0xa40ed81d90102 0x3c0ee80cb0b86 0x9e0148415000a 0x12642c9828d0231)) (q (w 0x76c108864509ba 0x65c03f81ad034e 0x294002800f004e 0x35431081ce800b) (w 0xa400283f0801f 0xaa415383b4800b 0x1fe0b38340804f 0x115a042c0310051)))) (q (q (q (w 0x1892065c4d50076 0xaac18a40eb8076 0x3de09d814308d6 0xa406580eb08a5) (w 0x67c1ef4005800a 0xec26a40cb851a 0x46625380288203 0xa4075c0eb0201)) (q (w 0x59e01784188203 0x64e104820305a1 0x9241818247007d 0xa641cc860f060e) (w 0x149428182430b4e 0x10a01fc005010a 0x1484063803f03b6 0x76c03f403f8166))) (q (q (w 0x10e292807301da 0x1fe04d80990901 0x9040e781090079 0x84121803d82de) (w 0x12040ed81d90c46 0xfc021807f0b86 0x188a021c005010a 0x10c0d681a703b6)) (q (w 0x3a01fc599007e 0xd5a007c1d903b6 0x3540ba404385e2 0xfe01f810080ff) (w 0x462022c0210089 0x314203403f807e 0x3fc06b4085817a 0x6fc02140c7876e))))))) (q (q (q (q (q (q (w 0x12ec0cf852e8087 0x16240df805881ff 0xe941d3846f0b8a 0x2f412a81f10012) (w 0x125c21c846b08be 0x76c0ee81d908c2 0x1660ed83148013 0x11bc05e81030061)) (q (w 0x118422a843908be 0xa400480590207 0x260ee81d9007e 0x40a02cc14308d5) (w 0x774004805901ee 0x115c01f802903b2 0xbac1a94009807e 0x11ac098845e80b3))) (q (q (w 0x2f424b81ad062a 0x11423540f78872 0x93c12b82550812 0xe9c2c4845f056e) (w 0x11621c80bd03e2 0x84040803d0a19 0xa3402281410812 0x170c1cf80f708de)) (q (w 0x118424b81ad01da 0xa40ed81dd03b2 0x160048005007e 0x260f581e908f1) (w 0x1601f800508ad 0x16002803f08a5 0x8619580370659 0x94c002803f08c5)))) (q (q (q (w 0xf613283ac800b 0x13f201fc0ab0881 0xc2022c4f906b2 0xd6429c40818192) (w 0x78430340ed8a7a 0x78431440f783ca 0xd742b0410383ca 0x5f42f0411989ce)) (q (w 0x12cc1ae84c68263 0x5d61ae84d88283 0x75c00241b38a8a 0x40c1fc80308397) (w 0x39c008807e8063 0xa404080308023 0x10b2002c1cb000a 0x1092018c0b3015e))) (q (q (w 0x16203fc0b30186 0x2ac2114059835e 0x2dc21c4081815e 0x3aa040c081084a) (w 0x75c2b540eb83ae 0x30420340eb81d6 0x16ba060c3090846 0x78407b81cb81aa)) (q (w 0xa6a07bc3390be6 0x18c42d3827f05ea 0x15741ae84e283e7 0x40e0eb8102840b) (w 0x8e626f835d0ab1 0x3407380070c11 0x92612a8626801b 0x10ca129c62d00a1))))) (q (q (q (q (w 0x1082130c42b06ba 0x3242ff4265805e 0xaae2de853884ff 0x2215dc1850bb5) (w 0x384041400983ba 0xb161db81f28107 0x119a17ac35d0a89 0x81c19542f78c3a)) (q (w 0xc262d684d6860f 0x10ca0ffc1ff0a09 0x8a2186c5390522 0xa3426c422981f6) (w 0x29c223430f89ae 0x14ec1468546862b 0xc3c27343178aca 0x4641ae830c861f))) (q (q (w 0x46c31043098612 0xc403f8458861b 0x73c0ec849a8683 0xd5608f837e869b) (w 0xd960b6805307a1 0xdfe21a83590865 0xe2e2ad83590ab1 0x13e2020c0410aa5)) (q (w 0x11621c8c4cf06ba 0xd7420e403f807e 0x92612482b6875b 0xb1c20080ef0c41) (w 0x15e2f885eb00ae 0xfc05e80b30871 0xebe0a98612807f 0x10121dac4a309d9)))) (q (q (q (w 0x1042061c0c50186 0x21604284410176 0xc3201ec2670079 0x2ee09b8139021e) (w 0x602062c2bb0c81 0x60610482070026 0x21a092c1250969 0x2cc27c4267805e)) (q (w 0xc3623482bb8a8a 0x110421680a708b1 0xf5e0568422814f 0xf7e31780650ad9) (w 0x10621fcc02f0821 0x2fe0618431017e 0xf5a061c1570b61 0x2a423143d78152))) (q (q (w 0xfe01f84f1088e 0x100622f825508d5 0x10e2099c1330009 0x29c1eb8425016a) (w 0xbee00382fa814f 0xe8a1ebc1510c65 0x181c0e5437986f2 0xbe616c82f88397)) (q (w 0x84c183c209060d 0x164c2bf83390606 0x6d40628454880b 0x101e326846c818b) (w 0x1056001800b00e9 0xde61c4837900f1 0x28a205c3050815 0x12603180790092)))))) (q (q (q (q (q (w 0xfba031c3830c8d 0xb7413a817904b2 0xd2c1a482b70566 0xe8c1d385730b12) (w 0x5e60d2838906f2 0x59615f839502c9 0x171c14681b70acd 0x1420dbc5490512)) (q (w 0x544203425983b2 0x76c12c80ef026e 0x14c0e7425986b6 0xcd4088405382da) (w 0x6420b6c2830223 0x11fc18e4275834e 0x23c1c942bf85e2 0x10e1cc804285bb))) (q (q (w 0x11e094812b008d 0x4ae31a81d90909 0x622092c3b90249 0x15400a4379825e) (w 0x15e4147837f037e 0x3b40f783a70b12 0x13c202ac197008a 0xf7a05fc0c1017e)) (q (w 0x3fc27640c1815a 0xa4403382828713 0xe5605684508727 0x18d21ccc2b50a61) (w 0x2dc29841d183a2 0x7540dc8445085e 0x744242815b03f2 0x2de052863503a6)))) (q (q (q (w 0x13bc29880b308c1 0x2c423040b7816e 0x2de05b84170a62 0xc720adc5c90009) (w 0xa2430c41d185ce 0xce409585b3057e 0x18d2095c0b703b6 0x76c24241d383b2)) (q (w 0x3cc05d863083ab 0x18d429a81d505d6 0x37c0ea42bf83a6 0x75617585b281bf) (w 0x14c208bc1170a61 0xc042bf82a50bd2 0xe942e28521022e 0x75c27781430abe))) (q (q (w 0x37c24281d50512 0x18d405b82bf0942 0x75c31a40df83a6 0x1ac1bc8310822f) (w 0xe3410e823705fa 0xd4415482a70b4a 0x16242988255095e 0xe9c1cb83bb0b8a)) (q (w 0x7bc22283a1074a 0x120c299852103ba 0x18d425e80b70a0a 0x13bc29c853f0592) (w 0x118406f81170b36 0x4dc0ec816081bf 0x50e1cb818901d2 0xb6c1b9825b0a61))))) (q (q (q (q (w 0x13bc05b853f0b36 0x53c087841702f6 0x14dc185813b02c2 0x5ee255843c82c3) (w 0x12ac08f83ff0879 0x4c40b08507026a 0x17520b0c63501be 0x4c40b084850236)) (q (w 0x37e06f83b70c6a 0x3b208dc3f10941 0xe8a06fc11b01be 0x162c09541618c7e) (w 0xbc431881970a62 0x50a095c4ef016e 0xbc01a841700d6 0xa4c2d284610a42))) (q (q (w 0xad415b82a9054e 0x2dc28284830a66 0x84c0e4827a80d7 0x7441798135076e) (w 0x1ac2984143863a 0x12f42838143049e 0x77422280ed0a6a 0x14ec31a81d90bfa)) (q (w 0x16241d0853f01be 0x2dc2cd81ef074e 0x4ac170811709de 0x18d406f853b01da) (w 0x93c1cc406b822e 0x1ac15283630636 0x166c0f783a70b12 0x13bc07680b70256)))) (q (q (q (w 0x18d40ec85fd022e 0x7ba035c0df0a76 0x14fc2cd831902c2 0x1ac19a833906be) (w 0x18d40ec84850bfa 0x3b406f853b016e 0x76c08d811709de 0x15b40f7406b8c6a)) (q (w 0xc601884f0816f 0xa14143826f04d1 0x45e1e3817e81bf 0xc208dc14d01a9) (w 0xd042188463015a 0x4ae0ed80068063 0xcaa03ac00500e9 0x16fc3034143853a))) (q (q (w 0x7840f283610286 0x124c0fa801082c3 0x164c0b082528023 0x16fc0f281e10022) (w 0x5a413a401183ae 0x44075802882c3 0x42c0c186208023 0xa3c034828481d7)) (q (w 0x75630385a883a7 0x5bc2f2812701d6 0x17c2075c1830216 0x7d606980d7040e) (w 0x7bc27f85dd0859 0xe141c185730742 0x6440758194843b 0x4441c940eb82de))))))))) (q (q (q (q (q (q (q (q (w 0x1f603e8028832b 0x864021833706fd 0xc641c5824f048e 0x54c2c682f1063a) (w 0x3b42a484cb00a2 0x764121825903b6 0x10415c81ab008a 0xa12020c51b06b6)) (q (w 0x67c10c804387c2 0x132c146838b00de 0x96407686330a1a 0x54c02085670486) (w 0x113405e81db00a2 0xd6c0eb804503ba 0x1f41ad81d90a92 0xd9c1b5848e8083))) (q (q (w 0x11cc01a812f009e 0xf4c10d839d078e 0xadc2fa857b07b6 0x2cc2a88519091a) (w 0x179c1ab404f80de 0x1724028812f837e 0xa240a4841f06b6 0xa342b385c7036e)) (q (w 0x132c0a38145009e 0x1394022807d04b2 0x1434020856304aa 0x13e2a480ed0486) (w 0x139402280b307b1 0x146027850d0a92 0x159c1ab81db00a9 0xa240db828d05b2)))) (q (q (q (w 0xf6c1f582b70626 0x114059804f00a2 0x14342a4825509ca 0x1042b1824301da) (w 0xaf4012404186b6 0xc4c13982a90516 0xf0412a84af056e 0x112c2a283eb07b6)) (q (w 0x144c2a6835b03ba 0x15741a1804106b2 0xaaa012c04106b2 0x13e1788289069e) (w 0x95c20e815d0639 0xd6402782b7049e 0x151417883db0082 0xd6400a8105004a))) (q (q (w 0x76c1ad40258082 0x13c0ec8024809f 0x55c18e402586b6 0x92c01e8280809f) (w 0xadc12880350072 0x15342a28351051a 0xf6c1e785130912 0x1041ac80250ac2)) (q (w 0x4ec09b402587b2 0x3b4286803f004a 0x77403e80ef0486 0x76c00a81d7008a) (w 0xd6c0ec804106b2 0xc941558282804b 0x1dc076864f00d2 0x6740f783a1078e))))) (q (q (q (q (w 0x112c05a8025098e 0x114020835903ba 0x1aa01ac35b03ae 0x163c19185d300de) (w 0x67c0ee844b0152 0x1041ac8025098e 0x14341ad81d7008a 0xf602083590ac2)) (q (w 0x95c2ae80830839 0x1bc10c85f504aa 0x90c2c6850d0716 0x5428a82b901da) (w 0x9426381d903b6 0x2f401e80350866 0x1041ac81dd0896 0x141ad81d7008a))) (q (q (w 0x1041ac80350866 0xf602083590a8a 0x7640ed812f0029 0xf414480350866) (w 0x116020835906b6 0x1142b0828d00d5 0x1041ac803d004a 0x1402083590a8a)) (q (w 0x1041ac80350866 0x35c07d8364804b 0x941d585f1076e 0x47c0058074806b) (w 0x740c88241006a 0x26c2f2400b804a 0x9040c880350016 0x2da005c025003a)))) (q (q (q (w 0xec40eb83e70152 0x714049809b073e 0x65427f401d8112 0x10b427781af043a) (w 0xf241d081ef0932 0x65c05183850706 0x15cc0b68348806b 0xe841d18291078e)) (q (w 0x11640d781ef08de 0xd4212849708c2 0x65c0eb81db014e 0x1cc04b800b004a) (w 0x60c0298089003a 0x2c0cb80250bca 0x75405d401d80c2 0x73400e4035821e))) (q (q (w 0x49c01a8136807b 0xc01e818307a2 0x74005818d004a 0x15c16080ba806b) (w 0x60c0c6811f03ea 0x9401a81270016 0x10541e84035803a 0xd600e81cd006a)) (q (w 0xd201ec1d50c41 0x60c093803d035a 0x760058025003a 0x81c163812b01a1) (w 0x31c2f8832d046a 0x42c075809b0132 0x2c012801d0bc6 0xa3417a830e8017)))))) (q (q (q (q (q (w 0xa0a00ec3430c6a 0x19c056803587c2 0xce42c78118807b 0xf4131832f066a) (w 0x2c2b580ad004a 0x9841c886350083 0x167a022c1970016 0x8241db85f305d2)) (q (w 0xce40d485b30586 0x11414483090b5e 0x11600580250022 0x18c42d782cf076d) (w 0x116022802500a3 0x18d418481a50081 0x441c8811904c2 0x142020c00b008a))) (q (q (w 0x11602080250362 0xedc02086170009 0xaec059817480a3 0xeb420740538722) (w 0x37408e813880ab 0x3ec2ce80f900e2 0x6b40d38629000a 0x10410483b700a2)) (q (w 0x53418e40518016 0x81416c83af0c22 0xfa41a2818f049e 0xf4c1fa8197056e) (w 0xb1c19a83c707c2 0x46400e81b3065a 0x10400280f9008a 0x190c00883910c4e)))) (q (q (q (w 0x15e005802500a2 0x18410c859d0471 0x189c02b82830502 0x4640208005003a) (w 0x18d41998263008a 0x106005802500a2 0x15ac020801100a5 0xd74225400b8016)) (q (w 0x2ac0f38041887e 0x1160d9856b00a6 0x1140ee81d7007d 0x14e19c832a80a3) (w 0xbea00fc193003d 0xa540bc405781ce 0xd2400c833e80e3 0x66011848f0c2a))) (q (q (w 0x1662000c0230001 0x12c0b2407382a2 0x1e40c3817704ee 0xa4403481a30b9e) (w 0xfd41e7839d06fa 0x162c1f44075878e 0x98c21d832e80ef 0x14401283e10506)) (q (w 0x15341ae84da80fb 0xa340cf80348107 0x25e1ae84d08127 0x17cc1f640a78a26) (w 0x16bc19c80f7076e 0x1762054c593004a 0x61c0e982230096 0xe741e3807b00f2))))) (q (q (q (q (w 0x9c41fe83f506fa 0x15dc1588349047e 0x46419781a3066a 0x20c02880250642) (w 0x2c0a08069014e 0x18ea025c263051e 0x6f405481810b56 0x40a034c00b004a)) (q (w 0xe7430a40ad8372 0x110c1e78075038e 0x94190804b08e6 0x15ac005814100a2) (w 0x2b413040758686 0x2b60cb81b300ea 0x2b2059c1bb0205 0x6cc0598119051a))) (q (q (w 0x2a4034827c815b 0x402034c0250672 0x15ac0fc8103029e 0x1d60d180748167) (w 0x2b60eb80ad0165 0x2b2059c28d0561 0xb406640b583ee 0x62c1a280550596)) (q (w 0xe0419a80c9071e 0x684197826106da 0x98c025801b0336 0x234045801908ee) (w 0x18342fb8473050a 0xddc1ce83c70ae6 0xacc1ed83d307aa 0x2d40348119051a)))) (q (q (q (w 0xa9415781b30082 0x2b402880250642 0x5042b5806f014e 0x189a00dc00b03ae) (w 0xb60648055005e 0xa3400580750281 0x75c00d80a90232 0x6c01682608037)) (q (w 0x6cc0eb856b015a 0xa4401e401b83ae 0x98c04981b2805b 0x5042b5806f00a2) (w 0xf600d83910016 0xcbc19a801d0b1d 0x144012819f007a 0x2c0a0801b0722))) (q (q (w 0x6cc1248204807b 0xf4c0f7819705c6 0xa0c1e783c70752 0x106012833900de) (w 0x183c0c1812d0c51 0x169c2d9811505d2 0xedc13180410512 0xce40c085ab065e)) (q (w 0xe4401e81190b5e 0x2c01281410ad6 0x181a01ec01b00a2 0x454020c1db03b2) (w 0xf401285af0672 0xbc2eb84208097 0x155c14f800f01e2 0x14bc13683550766))))))) (q (q (q (q (q (q (w 0x1a42cc852e80d3 0x94144804b08de 0xcc0144075807a 0x7c40f7819900d2) (w 0xea40ee844f0116 0x1bc2398595079e 0x13fc28e84910aaa 0x2c012846f099a)) (q (w 0x98c01e801b00a2 0xf84239403380ea 0x1d6175804080d3 0x6fc16a82270535) (w 0x1d431880410216 0x16bc02583b704f2 0xce01e80250066 0x140f8813b0929))) (q (q (w 0x3041c184370742 0x482025c0890c1a 0x1084039823b0c6e 0x12c15181cf005e) (w 0xf402881db0082 0x2c266801b09fe 0x14bc197833d08de 0x167c01280330b0a)) (q (w 0xcec28f85570426 0xcc1998585065e 0x41c1514073804a 0x1441b0804b00eb) (w 0x2c266846f007a 0x1614197801b09fe 0x1cc10680250066 0xb5424e85f88067)))) (q (q (q (w 0x12b423a82210132 0xea416c81f10276 0xfa412a83db05fe 0xcf419a80510016) (w 0x9419983b7065e 0xf41aa8033051a 0xb9c0a983188097 0x1ce18181db0c0e)) (q (w 0x67c2cc804b0992 0xe1c1048213076e 0xcf419d83330036 0x9401e832f058e) (w 0x12e01983430016 0x22410a83f70699 0xbfc2bd85f505b2 0xa3403984fb04aa))) (q (q (w 0x12d4039c06f0b32 0xedc19a80510096 0x6c1c382090426 0xb1c19e833b0666) (w 0x2c012803d065e 0x1152025c0330686 0x2c025808d87ca 0x13c2025c0330036)) (q (w 0x181a039c4b500e6 0xbc20c85c907ae 0xec014858f051a 0x2a618183f28127) (w 0x1002039c09300e5 0xa342bb824f0152 0x12c039845908c6 0x6c028800b0426))))) (q (q (q (q (w 0xccc1db8209066a 0xcbc163833d0676 0x12e012803d0066 0x1164231828d0b1d) (w 0x1ce019801b00a2 0xcbc19a80510b1d 0xb52049c033004a 0xe1407e85730b9a)) (q (w 0x16842db860d000a 0xf1425a40a98686 0x2a41a4809307fa 0x6c028800b00e6) (w 0x224019832f066a 0x26c04c80d7043e 0xedc01e820d00ea 0x1ce02580250666))) (q (q (w 0x3f416a82ed0081 0x87c0398125000a 0x1d404d809901ae 0x6c005804b041a) (w 0xedc0198343007a 0x940af80250666 0x13c2039c29d0097 0xfd400c4075851a)) (q (w 0x16541e783c7073a 0xc8427480750506 0x1d603781c5004a 0xa1c1c782190199) (w 0xf1c1b680d9091e 0x33c0268381072e 0xe40f785d30742 0x71401d860d0046)))) (q (q (q (w 0x1424031804d80de 0xc8403a8069051a 0xcc01e801b00a2 0x18e012804b04c6) (w 0xfcc19a824f0aed 0x1dc26482e10606 0xd0c2d084bf096a 0x2c03184c30426)) (q (w 0x81c019801b00a2 0x1cc012804b04d6 0x1dc2da84c880c7 0xa7c00284bf001e) (w 0xa0410a8219098a 0x14401a83e1036a 0x83c0258263007a 0x6c00584b500c6))) (q (q (w 0xcc1a1800b0b42 0xb4c2b78316806b 0xfd4247834701d2 0xf3c1e38029073a) (w 0x98c1a182870076 0xa3401a806f0096 0xb442b740758066 0xb641468343062e)) (q (w 0x1342514093842a 0xff4074837705ae 0x8540498347090e 0xcd4193807503f6) (w 0x144012832107c6 0x98c019803d0036 0x18c10680730096 0xa2031c03500de)))))) (q (q (q (q (q (w 0x150c01d82110b6a 0x132039c2150432 0x142414383cf06ee 0xc8403184f100e6) (w 0x98c01e801b00a2 0xd403780250096 0x13a2026c033051a 0xe741fa801900d2)) (q (w 0x11cc2ca83cf078e 0xc8401a806f009a 0x71400d8051004a 0x12c1318033007a) (w 0x11ac03b84628033 0x574020403588b2 0x84c172825f05a2 0x81c12e83f30606))) (q (q (w 0x95c2c582b6809b 0xd4231804d0812 0xf1c140821505ee 0x119413582630c8e) (w 0xa34231403588b2 0x6c0288019006a 0x940258033007a 0xd61a182668033)) (q (w 0xd54007864b01a5 0x9b414f8005039e 0x9401e808d006a 0x6c1a181250986) (w 0x640cf804b040e 0x5ea007c00b0066 0x13ec1aa834d02ae 0xf4c01d83e90052)))) (q (q (q (w 0x11cc2ca83c70112 0xfe403784f1051a 0x64046800f096a 0x12c103826304da) (w 0x6c028800b004a 0x13b2007c033007a 0x148a00cc00f0036 0x6e0078033051a)) (q (w 0x3fc037807d0065 0xcc1a1800b0976 0x117c00d8019001e 0x2e005806b001e) (w 0x3e04083150861 0x35200cc1530c65 0x6e2d7857f025a 0x46a019c12d0afd))) (q (q (w 0x12ac0b8403582a6 0x13140378466807b 0x11c40de81ec8097 0x167c07280e30c02) (w 0xce41838343055e 0xabc0f6404d804a 0x60c01281cb0376 0x162415981b280a3)) (q (w 0xe42031c289074e 0x18e0cb806303de 0x11e0528047017d 0x1440f581e500c6) (w 0xa9414c822b0462 0x6ca028c04d041e 0x7bc1d385890bda 0xa9402382610722))))) (q (q (q (q (w 0x7ac119822d032e 0xce408a81cb03ca 0x13431a820f0306 0x11e01280510b66) (w 0x9400583b702e5 0x13c405c841880c7 0x18a034c085088e 0x16cc17480470362)) (q (w 0x1340c1833900a2 0x8bc2d34047804a 0x9402680470c62 0x13ec12a84ec808f) (w 0x1460be800a809b 0xbac32785750721 0xce403181410042 0xcc02881cb0c6a))) (q (q (w 0x11401280470b26 0xb12010c00b02c6 0x98401081af00b2 0xcc02881cb0672) (w 0x8601280470b26 0x101431882f90409 0x8414c8297037e 0xa2402286270366)) (q (w 0xcc02881cb022a 0x15fc18085930672 0x12a010c047004a 0xa0c14084730952) (w 0x8f2023c28105ee 0x452025c3e90b46 0x58c00540598672 0x1ce10d80de80c7)))) (q (q (q (w 0x1d6012816b0015 0x16416181830395 0x3202cc0330b4e 0x2c0128075007a) (w 0xf62dd85c9026e 0x164a03bc05909fd 0x38c314407d854a 0x15c409b408581c2)) (q (w 0x86414682848113 0x16c40b48034811b 0x405140938c2e 0x1fe03f84308003) (w 0x13401481590079 0x12d4037805f0916 0xe4403a800b02de 0x13ac22c802f0822))) (q (q (w 0x1262026c4ed09ea 0x10442e4803d02a2 0x1d4245802f0052 0x13b427a84eb08b2) (w 0x1164026808f099e 0xdbc10b8026809b 0xdba01cc0390142 0x1da02fc08b00e6)) (q (w 0x352039c289051a 0xed40ed815903a2 0x165c27d8411049e 0x17c1f4802f056e) (w 0xe141c183c907a6 0x13bc27a84e908f6 0xe4306405f89da 0x16941e1807300be)))))))) (q (q (q (q (q (q (q (w 0x12d40378217004e 0xe4403a800b02de 0x13415282a70552 0x116401f832109da) (w 0x13cc274847b0882 0x82013c4f109de 0xbac00f403983b6 0x50c2c980590036)) (q (w 0x7e01080750672 0x122c16a82150085 0x3140e080310216 0xa240358029000a) (w 0x2ea021c353032e 0x75c021804101e6 0x840b7807506a6 0x2c00f83290582))) (q (q (w 0xe601c86068083 0x8403a804105d6 0x2740484041803e 0x10408a80388087) (w 0x7c194802100ea 0x434099401f8016 0x65c09d863103e6 0xf3c1d481ef03e2)) (q (w 0xa24013803f008e 0x16400d81dd0392 0x14c0a182630b26 0x5bc03581d70672) (w 0x8403a801f076e 0x52c02b401b8016 0x4442ee401f82a2 0xe541e783fd0726)))) (q (q (q (w 0x5a40124039804a 0x11e19580248083 0x92026c32f0049 0xc9c01240538662) (w 0x16619c802480af 0x9202fc16f0049 0x100c01240738c0a 0x22e2f5802480ef)) (q (w 0x92047c6430049 0x60401240918262 0x26e18380248133 0x9204ec3210049) (w 0xcc01240a18b56 0x24e04980248067 0x92051c1610049 0x6c0124027804e))) (q (q (w 0x112c05584688037 0x2961318046804b 0x167c18281290b05 0x76c07a40a981c6) (w 0x4c103820900a6 0x14541ae84d28027 0x174401f80b280a7 0x4c19a805303ae)) (q (w 0x2a428f850b00d6 0x4e0c282a5055e 0x4640d9801d05fd 0x97416c806900a7) (w 0x2642058319049e 0x17cc0f28129066a 0x61400981eb03b6 0x4e182807301c6))))) (q (q (q (q (w 0xa841778245063d 0x164156809b0252 0xc1407180130066 0xce04084628027) (w 0x112405e807d0195 0x153c1ae85410012 0x12642ab84c3090a 0x39400d80850116)) (q (w 0x38407182c1058e 0x28401b86528013 0x440eb862d01ca 0x38407280e30012) (w 0xde03181868013 0x124a003c009000d 0x2431040598012 0x1a6004825c80c7))) (q (q (w 0xd2006c0090019 0x2401e40358012 0x7e004801e807b 0x7fa004c0090125) (w 0x16203ec50500de 0x1d401a80130c66 0x116a009c0a70016 0x4c040c0290076)) (q (w 0x13c20940138a02 0xb34017824f05b2 0xf2c1df83dd049a 0x7f40fd806f03fe) (w 0x4c28785050402 0x1402009c50108b6 0x116a009c0130102 0xef42b4404f80fa)))) (q (q (q (w 0x7f40fd8509009e 0x4e28080130a2e 0x25c027c05f0015 0x4e2898013096e) (w 0x18a034c0690635 0x18e09a85df024e 0x15aa01bc371006d 0x1563138055005e)) (q (w 0x1f6005805f0409 0x1c2040c0130415 0x4c00040718026 0xf6c04f804c8003) (w 0x3c0194013866a 0xce07d8088801f 0x29201bc03707a9 0x5c000404d866a))) (q (q (w 0xf3403d8049050a 0x18541cd837b06ea 0x1942fd400180ca 0x942a240178346) (w 0x77c3018014804b 0x2bc20e843303c6 0xc3423480250162 0x42408982d4804b)) (q (w 0x7840f280148093 0x6e413f8054802b 0x2ca00ac1d7002a 0x112a009c2b30026) (w 0x2c0b182dd03ce 0x138400d85610346 0x9429c846903ae 0x542198011098e)))))) (q (q (q (q (q (w 0x8fc040806c802b 0xd2c02e805b044a 0x1ec15b82b30b9e 0xdec2c483f500f2) (w 0x58c0c3839b072e 0xa540d1800b013a 0xf6c1d480da804b 0x6c2db405b856e)) (q (w 0xe60d2803880bb 0x18d2032c04f0231 0x12940e1406d809e 0x166402080110012) (w 0xf6c01980288013 0x2410283e900e2 0x17c04181a500ba 0xfea004c0670016))) (q (q (w 0x8e4023808d066a 0xb41318009076e 0x17c2b5862700ce 0x2602e81a50016) (w 0x9c27c835d0b0d 0x274032806d0012 0xe40d940098022 0x13c42a5853108c6)) (q (w 0x4401880110012 0xf4c13181168013 0x174a008c2b30026 0x12d2009c00b02c6) (w 0x240a0402d83ae 0x3141dc80128067 0x2009c0090066 0x540b1835d08ee)))) (q (q (q (w 0x15ac0058083004a 0x46400981a30722 0x314035805d0066 0xf416f40018012) (w 0x12e401d8029006a 0x7c01e40138976 0x1c42068029002b 0x7e25c84c1005e)) (q (w 0xb400f80130991 0x115425d80750016 0x24062809d099a 0x193c27f40138002) (w 0x1ac00581d702c6 0x173c13b8042803f 0xf341fa807902fe 0x8c1cd839706f6))) (q (q (w 0x2c0b18017030e 0x17400f81a30022 0x24062806b013a 0x460098001038a) (w 0x75c0c3864908b1 0x11bc0d1800b02c6 0x31400080130022 0x1d400a40018012)) (q (w 0x59c01d80290366 0x423185230a16 0xc40f3800e8003 0x3142e940018002) (w 0x58c02f8429024a 0x10b403f82610016 0x75c13040098002 0x600d80010012))))) (q (q (q (q (w 0x2604480e90311 0x1e003800d093d 0x1a2004c39d0011 0x52c09b400d82ae) (w 0x3ec06182290c0e 0xc14039800c801f 0x55c02c8001000a 0x1a006c001000a)) (q (w 0xdc1f440078c0e 0x740a0806f033e 0x15ac08c8627040a 0x140078099001a) (w 0xfc00080550c6a 0x360108051004e 0x3e00083d70009 0x154007800d0365))) (q (q (w 0x1a007c1e9001b 0x1e006800f03d6 0xa8c106805707c5 0xc04a802b0442) (w 0x3415781230272 0x4dc024801905a6 0x1c000800501e6 0xa3402d40038042)) (q (w 0x1e22c846f08aa 0x1f41d784270c51 0x86404785f504aa 0x4643138239051a) (w 0xedc31a8001000a 0x12c0268052801b 0x109c102825505b6 0x189c11c8629051a)))) (q (q (q (w 0x18430f80a30232 0x18d40008005001a 0x1140d98003076e 0x241e7808c801b) (w 0x5040cf806f001f 0xe4408c86270472 0xc31a8001000a 0x1140d9856b001a)) (q (w 0x5413240038042 0x4002828d0a3e 0x3603a804f00d6 0x58c20880870ba5) (w 0x13c09e802f0016 0x12e400a40118006 0x5e28f80148027 0x82410185d106d1))) (q (q (w 0x440098017002a 0x13c0008005001a 0x174a006c00300ea 0x3427684bb0712) (w 0xc0058163009e 0x1bc00982de8017 0x400280750016 0x2e001804f00d6)) (q (w 0x542048257000d 0x1e22e845f00ea 0x1ac00080050016 0x59a005c003009e) (w 0x118c2918075002a 0x14005800d8a16 0x2005c0030002 0x6c005401182b6))))))) (q (q (q (w 0x192c2dd80768017 0xedc048813f02a2 0x400282df0022 0x460058003009e) (w 0x106c2088087001d 0x1ac0378265005e 0x14442e8800e8027 0x4c00b801509d6)) (q (w 0x4403783b70122 0x2c0358001000a 0xd22007c003009e 0xf3c1fe8283009a) (w 0xa340378009076e 0x13b429784bb0712 0x1ac0008005001e 0x1c001804f0016))) (q (w 0x13c0358001000a 0x4002800d0006 0xfa003c01b0006 0xe001800703ba) (w 0x55430180c900c5 0xc000800500aa 0x303ae 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2082588 : (runProg 5 (evenMask 217) (s2082588,get4 s2082588 0) p2082588).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h7 h59 h61 h94 h95 h109 h111 h117 h123 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u47 := (R u111 Z2382 111)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have good : Claims4 f s2082588 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u34 (R u1 Z1669 1) 34),Z3868,(R (R u1 Z18 1) u2 2)⟩,⟨Z598,(R (R Z2191 u47 47) u59 59),(R Z3994 u103 103),Z598⟩,⟨Z964,Z2753,(R Z4079 u103 103),Z964⟩,⟨(R u82 Z1323 82),Z3449,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z184,(R (R Z1794 u103 103) u107 107),Z3916,Z184⟩,⟨(R u7 Z735 7),(R u111 (R u109 Z2317 109) 111),(R Z4023 u107 107),(R u7 Z735 7)⟩,⟨(R Z1072 u117 117),Z2912,(R (R Z4103 u103 103) u107 107),(R Z1072 u117 117)⟩,⟨Z1403,Z3614,Z1403,Z1403⟩⟩,⟨⟨(R Z402 u71 71),(R u98 Z1932 98),Z3946,(R Z402 u71 71)⟩,⟨Z795,(R u98 (R u82 Z2577 82) 98),Z4042,Z795⟩,⟨Z1190,(R u126 Z3004 126),(R Z4134 u112 112),Z1190⟩,⟨Z1441,Z3688,Z1441,Z1441⟩⟩,⟨⟨Z512,(R (R Z2058 u103 103) u112 112),(R (R Z3970 u79 79) u107 107),Z512⟩,⟨(R u82 Z909 82),Z2671,(R Z4060 u117 117),(R u82 Z909 82)⟩,⟨Z1230,(R u126 (R u94 Z3222 94) 126),(R Z4160 u117 117),Z1230⟩,⟨(R u126 (R u94 Z1539 94) 126),Z3799,(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u98 (R u65 Z1695 65) 98),(R Z3897 u79 79),(R u65 Z27 65)⟩,⟨Z618,Z2223,(R Z4007 u117 117),Z618⟩,⟨(R u82 Z997 82),(R Z2802 u117 117),(R Z4085 u112 112),(R u82 Z997 82)⟩,⟨(R (R Z1366 u31 31) u59 59),Z3467,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z1828 98),Z3923,(R u65 Z227 65)⟩,⟨Z780,Z2344,Z4028,Z780⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2947,(R (R Z4109 u103 103) u117 117),(R u94 (R u82 Z1113 82) 94)⟩,⟨Z1424,Z3619,Z1424,Z1424⟩⟩,⟨⟨(R u1 Z411 1),(R u98 Z1950 98),Z3954,(R u1 Z411 1)⟩,⟨Z820,Z2594,Z4046,Z820⟩,⟨Z1202,(R (R Z3094 u59 59) u64 64),(R Z4138 u112 112),Z1202⟩,⟨(R u94 Z1478 94),Z3719,(R u94 Z1478 94),(R u94 Z1478 94)⟩⟩,⟨⟨Z522,(R Z2089 u45 45),(R (R Z3976 u79 79) u117 117),Z522⟩,⟨Z917,Z2681,Z4065,Z917⟩,⟨Z1265,Z3318,Z1265,Z1265⟩,⟨(R u126 (R u94 Z1545 94) 126),Z3831,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z1742 98),Z3903,(R u65 Z31 65)⟩,⟨(R Z643 u45 45),Z2233,Z4013,(R Z643 u45 45)⟩,⟨(R u82 Z1008 82),(R (R Z2883 u55 55) u64 64),Z4092,(R u82 Z1008 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3536,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u7 Z310 7),(R u98 Z1840 98),(R Z3931 u112 112),(R u7 Z310 7)⟩,⟨Z786,(R (R Z2456 u47 47) u64 64),Z4032,Z786⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2963 u125 125),(R (R Z4115 u107 107) u112 112),(R (R Z1151 u31 31) u55 55)⟩,⟨Z1430,Z3637,Z1430,Z1430⟩⟩,⟨⟨(R u65 Z440 65),Z2013,(R Z3962 u79 79),(R u65 Z440 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2641 u119 119) u123 123),Z4051,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1214,(R (R Z3118 u123 123) u128 128),Z4147,Z1214⟩,⟨(R u94 Z1527 94),Z3756,(R u94 Z1527 94),(R u94 Z1527 94)⟩⟩,⟨⟨Z541,(R u34 Z2122 34),Z3981,Z541⟩,⟨Z949,Z2691,(R Z4070 u112 112),Z949⟩,⟨Z1280,Z3333,Z1280,Z1280⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),Z3849,(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1763,(R Z3909 u112 112),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u109 Z663 109),Z2269,Z4019,(R u109 Z663 109)⟩,⟨Z1023,(R (R Z2907 u119 119) u128 128),Z4097,Z1023⟩,⟨Z1395,Z3575,Z1395,Z1395⟩⟩,⟨⟨(R u7 Z318 7),(R Z1877 u45 45),(R Z3940 u79 79),(R u7 Z318 7)⟩,⟨Z791,(R Z2537 u117 117),Z4037,Z791⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R u126 Z2992 126),(R (R Z4119 u107 107) u117 117),(R (R (R Z1181 u71 71) u95 95) u119 119)⟩,⟨Z1437,Z3661,Z1437,Z1437⟩⟩,⟨⟨(R u65 Z452 65),Z2025,(R Z3966 u79 79),(R u65 Z452 65)⟩,⟨(R u18 Z891 18),Z2647,(R Z4056 u112 112),(R u18 Z891 18)⟩,⟨Z1224,(R u63 (R u61 Z3135 61) 63),(R Z4153 u117 117),Z1224⟩,⟨(R u126 (R u94 Z1533 94) 126),Z3763,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩⟩,⟨⟨Z588,(R u98 Z2145 98),Z3986,Z588⟩,⟨Z960,Z2697,(R Z4074 u117 117),Z960⟩,⟨(R u18 Z1308 18),Z3434,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R (R Z1657 u95 95) u128 128),Z3861,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 (R u65 Z1689 65) 98),Z3881,(R u65 Z24 65)⟩,⟨Z609,(R (R Z2193 u47 47) u59 59),(R Z3995 u107 107),Z609⟩,⟨Z969,(R u126 Z2793 126),(R Z4080 u103 103),Z969⟩,⟨(R u94 (R u82 Z1325 82) 94),Z3460,(R u94 (R u82 Z1325 82) 94),(R u94 (R u82 Z1325 82) 94)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u34 Z1803 34),Z3918,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z747 u31 31) u47 47),(R (R u109 Z2327 109) u125 125),(R Z4025 u112 112),(R (R Z747 u31 31) u47 47)⟩,⟨(R Z1074 u117 117),(R u61 Z2919 61),(R (R Z4105 u103 103) u112 112),(R Z1074 u117 117)⟩,⟨Z1404,Z3616,Z1404,Z1404⟩⟩,⟨⟨(R Z403 u71 71),(R u98 Z1937 98),Z3948,(R Z403 u71 71)⟩,⟨Z796,(R u98 (R u82 Z2583 82) 98),Z4043,Z796⟩,⟨Z1191,Z3071,(R Z4135 u112 112),Z1191⟩,⟨Z1446,Z3697,Z1446,Z1446⟩⟩,⟨⟨Z513,Z2064,(R (R Z3972 u79 79) u112 112),Z513⟩,⟨(R u82 Z912 82),Z2678,Z4061,(R u82 Z912 82)⟩,⟨Z1235,(R u126 (R u94 Z3223 94) 126),Z4162,Z1235⟩,⟨(R u94 Z1540 94),Z3823,(R u94 Z1540 94),(R u94 Z1540 94)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u34 (R Z1729 u2 2) 34),Z3900,(R u65 Z28 65)⟩,⟨Z619,Z2228,(R Z4008 u117 117),Z619⟩,⟨(R u82 Z998 82),Z2859,(R Z4086 u112 112),(R u82 Z998 82)⟩,⟨(R (R Z1367 u31 31) u59 59),Z3488,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1836 98),Z3924,(R u65 Z239 65)⟩,⟨Z781,(R u126 (R u109 Z2361 109) 126),(R Z4029 u117 117),Z781⟩,⟨(R u94 (R u82 Z1119 82) 94),(R (R Z2959 u123 123) u125 125),(R Z4110 u103 103),(R u94 (R u82 Z1119 82) 94)⟩,⟨Z1427,Z3620,Z1427,Z1427⟩⟩,⟨⟨(R u1 Z414 1),(R u7 Z1965 7),(R Z3956 u117 117),(R u1 Z414 1)⟩,⟨(R (R Z827 u79 79) u112 112),Z2604,Z4047,(R (R Z827 u79 79) u112 112)⟩,⟨Z1211,(R (R Z3096 u59 59) u64 64),(R Z4139 u112 112),Z1211⟩,⟨(R u94 Z1479 94),Z3721,(R u94 Z1479 94),(R u94 Z1479 94)⟩⟩,⟨⟨Z524,(R u109 Z2096 109),(R Z3977 u79 79),Z524⟩,⟨Z935,Z2682,Z4066,Z935⟩,⟨Z1268,Z3321,Z1268,Z1268⟩,⟨(R u126 (R u94 Z1546 94) 126),Z3832,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u98 (R Z1745 u66 66) 98),Z3904,(R u65 Z32 65)⟩,⟨(R u109 Z651 109),Z2240,Z4014,(R u109 Z651 109)⟩,⟨(R u82 Z1009 82),(R (R Z2884 u55 55) u64 64),(R Z4093 u117 117),(R u82 Z1009 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3560,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u7 Z314 7),(R u98 Z1841 98),(R Z3935 u117 117),(R u7 Z314 7)⟩,⟨Z787,(R (R Z2458 u47 47) u64 64),Z4034,Z787⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2964 u123 123) u125 125),(R Z4116 u107 107),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1432,Z3639,Z1432,Z1432⟩⟩,⟨⟨(R u65 Z443 65),Z2016,(R Z3963 u79 79),(R u65 Z443 65)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2642 u119 119) u123 123),Z4052,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1215,(R (R Z3119 u123 123) u128 128),Z4148,Z1215⟩,⟨(R u94 Z1528 94),Z3758,(R u94 Z1528 94),(R u94 Z1528 94)⟩⟩,⟨⟨Z546,(R u34 Z2128 34),Z3982,Z546⟩,⟨Z950,Z2692,Z4071,Z950⟩,⟨Z1282,Z3335,Z1282,Z1282⟩,⟨(R (R Z1631 u31 31) u64 64),Z3854,(R (R Z1631 u31 31) u64 64),(R (R Z1631 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1764,Z3912,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u109 Z664 109),(R (R Z2271 u107 107) u112 112),Z4020,(R u109 Z664 109)⟩,⟨Z1051,(R (R Z2909 u119 119) u128 128),Z4098,Z1051⟩,⟨Z1398,Z3578,Z1398,Z1398⟩⟩,⟨⟨(R u7 Z320 7),(R u109 Z1887 109),Z3942,(R u7 Z320 7)⟩,⟨Z792,(R Z2539 u117 117),(R Z4038 u103 103),Z792⟩,⟨Z1182,(R u126 Z2997 126),(R Z4120 u107 107),Z1182⟩,⟨Z1438,Z3680,Z1438,Z1438⟩⟩,⟨⟨Z471,Z2031,(R Z3967 u79 79),Z471⟩,⟨(R u18 (R Z900 u2 2) 18),Z2652,Z4057,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1225,(R u63 (R u61 Z3137 61) 63),Z4155,Z1225⟩,⟨(R u126 (R u94 Z1535 94) 126),Z3764,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩⟩,⟨⟨Z590,(R u98 Z2151 98),Z3987,Z590⟩,⟨Z961,Z2699,Z4075,Z961⟩,⟨(R u82 Z1316 82),Z3437,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3863,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 (R u65 Z1692 65) 98),Z3895,(R u65 Z25 65)⟩,⟨Z610,(R (R Z2195 u47 47) u59 59),(R Z3996 u107 107),Z610⟩,⟨Z970,(R u126 Z2794 126),(R Z4081 u107 107),Z970⟩,⟨Z1341,Z3463,Z1341,Z1341⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u34 Z1815 34),(R Z3919 u79 79),(R u7 (R u1 Z207 1) 7)⟩,⟨Z777,Z2329,Z4026,Z777⟩,⟨(R u82 Z1103 82),(R u61 Z2931 61),(R Z4107 u103 103),(R u82 Z1103 82)⟩,⟨Z1413,Z3617,Z1413,Z1413⟩⟩,⟨⟨(R Z404 u71 71),(R u98 Z1942 98),(R Z3950 u107 107),(R Z404 u71 71)⟩,⟨Z797,(R u98 (R u82 Z2586 82) 98),Z4044,Z797⟩,⟨Z1197,(R (R Z3092 u59 59) u64 64),(R (R Z4136 u112 112) u117 117),Z1197⟩,⟨Z1447,Z3706,Z1447,Z1447⟩⟩,⟨⟨Z518,Z2067,(R Z3974 u79 79),Z518⟩,⟨(R u82 Z914 82),Z2679,Z4062,(R u82 Z914 82)⟩,⟨Z1260,(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4163,Z1260⟩,⟨(R u126 (R u94 Z1541 94) 126),Z3829,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u98 Z1735 98),Z3901,(R u65 Z29 65)⟩,⟨Z620,Z2229,Z4011,Z620⟩,⟨(R u82 Z1000 82),(R (R Z2880 u55 55) u64 64),Z4090,(R u82 Z1000 82)⟩,⟨Z1375,Z3495,Z1375,Z1375⟩⟩,⟨⟨(R u7 Z308 7),(R u98 Z1837 98),Z3925,(R u7 Z308 7)⟩,⟨Z783,(R u126 (R u109 Z2363 109) 126),Z4030,Z783⟩,⟨(R u94 (R u82 Z1120 82) 94),(R (R Z2960 u123 123) u125 125),(R Z4111 u103 103),(R u94 (R u82 Z1120 82) 94)⟩,⟨Z1428,Z3632,Z1428,Z1428⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1979 u47 47) u55 55),Z3958,(R u1 Z423 1)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2615 u55 55) u59 59),Z4048,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1212,Z3111,(R Z4143 u117 117),Z1212⟩,⟨(R u94 Z1481 94),Z3722,(R u94 Z1481 94),(R u94 Z1481 94)⟩⟩,⟨⟨Z529,(R u109 Z2109 109),(R Z3978 u79 79),Z529⟩,⟨Z940,Z2683,(R Z4067 u103 103),Z940⟩,⟨Z1273,Z3325,Z1273,Z1273⟩,⟨(R u94 Z1547 94),Z3847,(R u94 Z1547 94),(R u94 Z1547 94)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1746,(R Z3906 u103 103),(R (R u65 Z34 65) u66 66)⟩,⟨(R u109 Z653 109),Z2242,Z4017,(R u109 Z653 109)⟩,⟨(R u82 Z1011 82),Z2897,(R Z4094 u117 117),(R u82 Z1011 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3561,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u7 Z315 7),Z1852,Z3937,(R u7 Z315 7)⟩,⟨Z789,(R (R Z2459 u47 47) u64 64),Z4035,Z789⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2965,(R Z4117 u107 107),(R (R (R Z1179 u71 71) u95 95) u119 119)⟩,⟨Z1433,Z3641,Z1433,Z1433⟩⟩,⟨⟨(R u65 Z446 65),Z2019,(R Z3964 u79 79),(R u65 Z446 65)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2645 u119 119) u123 123),(R Z4053 u103 103),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1216,(R (R Z3120 u123 123) u128 128),Z4149,Z1216⟩,⟨(R u94 Z1529 94),Z3760,(R u94 Z1529 94),(R u94 Z1529 94)⟩⟩,⟨⟨(R (R Z560 u79 79) u107 107),(R u34 Z2134 34),Z3984,(R (R Z560 u79 79) u107 107)⟩,⟨Z951,Z2693,Z4072,Z951⟩,⟨Z1285,Z3337,Z1285,Z1285⟩,⟨(R u94 Z1643 94),Z3858,(R u94 Z1643 94),(R u94 Z1643 94)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1770,(R Z3913 u117 117),(R u65 Z128 65)⟩,⟨Z678,(R u111 (R u109 Z2303 109) 111),Z4021,Z678⟩,⟨Z1052,(R (R Z2910 u119 119) u128 128),Z4099,Z1052⟩,⟨Z1400,Z3579,Z1400,Z1400⟩⟩,⟨⟨(R Z400 u71 71),(R (R Z1901 u103 103) u117 117),Z3943,(R Z400 u71 71)⟩,⟨Z793,(R u34 (R u18 Z2557 18) 34),(R Z4039 u107 107),Z793⟩,⟨Z1184,(R u126 Z2998 126),(R Z4121 u107 107),Z1184⟩,⟨Z1439,Z3683,Z1439,Z1439⟩⟩,⟨⟨Z472,Z2053,(R Z3968 u79 79),Z472⟩,⟨(R u82 Z902 82),Z2664,Z4058,(R u82 Z902 82)⟩,⟨Z1227,(R u63 (R u61 Z3139 61) 63),(R Z4158 u117 117),Z1227⟩,⟨(R u126 (R u94 Z1536 94) 126),Z3789,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩⟩,⟨⟨Z596,(R u98 Z2154 98),Z3988,Z596⟩,⟨Z962,(R u61 Z2708 61),Z4076,Z962⟩,⟨(R u94 (R u82 Z1319 82) 94),Z3439,(R u94 (R u82 Z1319 82) 94),(R u94 (R u82 Z1319 82) 94)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3864,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u98 (R u65 Z1694 65) 98),Z3896,(R u65 Z26 65)⟩,⟨Z615,(R (R Z2196 u47 47) u59 59),(R Z4000 u112 112),Z615⟩,⟨(R u18 Z985 18),(R u126 Z2799 126),(R Z4082 u107 107),(R u18 Z985 18)⟩,⟨(R (R Z1364 u31 31) u59 59),Z3465,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z226 65),(R u98 Z1827 98),Z3922,(R u65 Z226 65)⟩,⟨Z778,Z2342,Z4027,Z778⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2946,(R Z4108 u103 103),(R u94 (R u82 Z1107 82) 94)⟩,⟨Z1423,Z3618,Z1423,Z1423⟩⟩,⟨⟨Z405,(R u98 Z1943 98),(R Z3952 u112 112),Z405⟩,⟨Z814,(R u98 (R u82 Z2587 82) 98),(R Z4045 u117 117),Z814⟩,⟨Z1200,(R (R Z3093 u59 59) u64 64),(R Z4137 u112 112),Z1200⟩,⟨(R u61 Z1466 61),Z3716,(R u61 Z1466 61),(R u61 Z1466 61)⟩⟩,⟨⟨Z519,Z2080,(R Z3975 u79 79),Z519⟩,⟨(R u82 (R Z916 u66 66) 82),Z2680,Z4063,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1262,Z3317,Z4165,Z1262⟩,⟨(R u126 (R u94 Z1542 94) 126),Z3830,(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u98 Z1737 98),Z3902,(R u65 Z30 65)⟩,⟨Z621,Z2230,Z4012,Z621⟩,⟨(R u82 Z1007 82),(R (R Z2881 u55 55) u64 64),Z4091,(R u82 Z1007 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3505,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u7 Z309 7),(R u98 Z1839 98),(R Z3929 u107 107),(R u7 Z309 7)⟩,⟨Z784,(R u126 (R u109 Z2365 109) 126),Z4031,Z784⟩,⟨(R u7 Z1135 7),(R (R Z2961 u123 123) u125 125),(R Z4112 u103 103),(R u7 Z1135 7)⟩,⟨Z1429,Z3633,Z1429,Z1429⟩⟩,⟨⟨(R u1 Z424 1),Z2011,Z3959,(R u1 Z424 1)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2624,Z4050,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1213,Z3117,(R Z4144 u117 117),Z1213⟩,⟨(R (R Z1499 u95 95) u125 125),Z3724,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z531,(R u34 Z2119 34),(R Z3979 u79 79),Z531⟩,⟨Z948,Z2690,(R Z4068 u107 107),Z948⟩,⟨Z1274,Z3327,Z1274,Z1274⟩,⟨(R (R (R Z1629 u30 30) u31 31) u64 64),Z3848,(R (R (R Z1629 u30 30) u31 31) u64 64),(R (R (R Z1629 u30 30) u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1751,(R Z3907 u107 107),(R u1 Z92 1)⟩,⟨(R u109 Z654 109),Z2265,Z4018,(R u109 Z654 109)⟩,⟨Z1021,(R (R Z2906 u119 119) u128 128),Z4095,Z1021⟩,⟨Z1394,Z3572,Z1394,Z1394⟩⟩,⟨⟨(R u7 Z317 7),Z1868,Z3938,(R u7 Z317 7)⟩,⟨Z790,(R (R Z2460 u47 47) u64 64),Z4036,Z790⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R Z2990 u62 62),(R Z4118 u107 107),(R (R (R Z1180 u71 71) u95 95) u119 119)⟩,⟨Z1436,Z3642,Z1436,Z1436⟩⟩,⟨⟨(R u65 Z447 65),Z2020,(R Z3965 u79 79),(R u65 Z447 65)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2646 u119 119) u123 123),(R Z4054 u107 107),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1218,(R (R Z3122 u123 123) u128 128),Z4150,Z1218⟩,⟨(R u126 (R u94 Z1530 94) 126),Z3762,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩⟩,⟨⟨Z565,(R u34 Z2137 34),Z3985,Z565⟩,⟨Z952,Z2696,Z4073,Z952⟩,⟨(R u18 Z1297 18),Z3339,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u94 Z1644 94),Z3860,(R u94 Z1644 94),(R u94 Z1644 94)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1782,Z3915,(R u65 Z130 65)⟩,⟨Z719,(R u111 (R u109 Z2315 109) 111),(R Z4022 u103 103),Z719⟩,⟨Z1063,(R Z2911 u128 128),Z4100,Z1063⟩,⟨Z1401,Z3613,Z1401,Z1401⟩⟩,⟨⟨(R Z401 u71 71),(R u34 Z1916 34),Z3945,(R Z401 u71 71)⟩,⟨Z794,(R u34 (R u18 Z2561 18) 34),(R Z4041 u112 112),Z794⟩,⟨Z1187,(R u126 Z3003 126),(R Z4122 u107 107),Z1187⟩,⟨Z1440,Z3684,Z1440,Z1440⟩⟩,⟨⟨(R Z510 u66 66),Z2056,(R (R Z3969 u79 79) u103 103),(R Z510 u66 66)⟩,⟨(R u82 Z906 82),Z2670,Z4059,(R u82 Z906 82)⟩,⟨Z1228,(R u126 (R u94 Z3221 94) 126),(R Z4159 u117 117),Z1228⟩,⟨(R u94 Z1538 94),Z3794,(R u94 Z1538 94),(R u94 Z1538 94)⟩⟩,⟨⟨Z597,(R u98 Z2157 98),Z3992,Z597⟩,⟨Z963,(R u61 Z2717 61),Z4077,Z963⟩,⟨(R u82 Z1322 82),Z3445,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3866,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2082588 ok2082588)

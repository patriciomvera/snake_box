import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2527455 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 126458467762266) (lf 141838208024582) (lf 141838208024582)) (lf 66524816023605) (lf 136904298930329) (lf 8657838145)) (node (lf 1515673) (lf 4362592315) (lf 194620672491619) (lf 3293509)) (node (lf 32438747504683) (lf 120410282221707) (lf 68727060930637) (lf 3309941)) (node (lf 132504104607913) (lf 133605361361107) (lf 139104933028021) (lf 136349911810076))) (node (node (node (lf 5033385995) (lf 138553901154406) (lf 5033385995) (lf 5033385995)) (lf 136902151184553) (lf 1810525) (lf 3391773)) (node (lf 1581213) (lf 12953559225) (lf 127558852821158) (lf 3211609)) (node (lf 1053937981860438154) (lf 14832738507) (lf 1974385) (lf 3383707)) (node (lf 11289920813158069854226) (lf 14295916693) (lf 136904835801273) (lf 117659958689846))) (node (node (lf 5570256915) (lf 103916399648939) (lf 121510733455517) (lf 3457327)) (node (lf 1368103) (lf 12027736550504451858438) (lf 132506789404873) (lf 3342691)) (node (lf 15906250925) (lf 114912858300615) (lf 132506722107568) (lf 1884262)) (node (lf 3825639445) (lf 14564384967) (lf 1794235) (lf 131953878499386))) (node (node (lf 1253523) (lf 68723570745373) (lf 6376087631) (lf 3440955)) (node (lf 1035923583082487942) (lf 7047159881) (lf 1630362445917274154) (lf 3244397)) (node (lf 11812593830) (lf 132506252353743) (lf 16309313715) (lf 128653061865496)) (node (lf 1396149973103861810) (lf 66526963769417) (lf 139104664527069) (lf 123159127523406)))) (node (node (node (node (lf 9799024774) (lf 136354072559706) (lf 9799024774) (lf 9799024774)) (lf 94300641405253634983526424) (lf 1794139) (lf 3293443)) (node (lf 50029725442067) (lf 4228341807) (lf 16242262243) (lf 3162443)) (node (lf 58827831894059) (lf 1053962173398221003) (lf 13429788193594314162220) (lf 3408249)) (node (lf 1080969475564880040) (lf 1089990970819895442) (lf 1135041812513849524) (lf 105564793733166))) (node (node (node (lf 111062084059275) (lf 138554169589866) (lf 111062084059275) (lf 111062084059275)) (lf 9150449853405433594008) (lf 53332555816989) (lf 3195173)) (node (lf 1843393) (lf 178126521466952) (lf 1908841) (lf 3473755)) (node (lf 3288703019) (lf 15906513101) (lf 13577380161132188991568) (lf 3506559)) (node (lf 102816485367955) (lf 16443482325) (lf 1121530463204868280) (lf 128655075131446))) (node (node (lf 1466515) (lf 103366643826858) (lf 139103322218653) (lf 3162419)) (node (lf 30239724199943) (lf 127008023109831) (lf 136905372803273) (lf 3457383)) (node (lf 1433647) (lf 13960339654) (lf 64329148555315) (lf 2031736)) (node (lf 12685058227) (lf 53332287348821) (lf 68727329366077) (lf 113262583201856))) (node (node (lf 14429905049) (lf 103916399665309) (lf 106390194929471084095537232) (lf 3350935)) (node (lf 3825541159) (lf 14564335817) (lf 15906726059) (lf 3375473)) (node (lf 35737416622121) (lf 1080978823360118984) (lf 66528306159669) (lf 138548666662936)) (node (lf 12416639155) (lf 123709622509781) (lf 1056831) (lf 133054732320846)))) (node (node (node (node (lf 1368199) (lf 131956428636256) (lf 1368199) (lf 1368199)) (lf 106115288719513) (lf 12765570287955625001034) (lf 3482023)) (node (lf 50031738707979) (lf 35738222010417) (lf 1612345848116297766) (lf 3490127)) (node (lf 102816082665643) (lf 5436448843) (lf 139104396091597) (lf 3187075)) (node (lf 63225610018867) (lf 7852433491) (lf 66528305946681) (lf 126455514972206))) (node (node (node (lf 112161729912970) (lf 136355683172466) (lf 112161729912970) (lf 112161729912970)) (lf 1531963) (lf 53332555767837) (lf 3326245)) (node (lf 123158188490904) (lf 14228750536) (lf 66527500755017) (lf 3375457)) (node (lf 3288702989) (lf 1695823) (lf 132507057856721) (lf 1425454)) (node (lf 1089971177462849682) (lf 1761367) (lf 2072811) (lf 138550679928886))) (node (node (lf 99516339626131) (lf 35738222026781) (lf 8265136760400524181660) (lf 3424567)) (node (lf 10847144912192706764806) (lf 1035941177416278150) (lf 1117020816129196200) (lf 3309929)) (node (lf 11142112670088899674150) (lf 53331750412361) (lf 1666395641519816754) (lf 100065759117336)) (node (lf 16443187381) (lf 66526963769431) (lf 14020102025498824900668) (lf 126456722931776))) (node (node (lf 1499271) (lf 106115557073053) (lf 12987084341976450662480) (lf 3473729)) (node (lf 7046897705) (lf 58829979623499) (lf 15772246187) (lf 3482023)) (node (lf 11215908654132681343016) (lf 63227623530515) (lf 13724918087124272185396) (lf 113260167282716)) (node (lf 1515577) (lf 123709622509721) (lf 8658067569) (lf 123159664394326)))) (node (node (node (node (lf 1812062219) (lf 128658296356966) (lf 1812062219) (lf 1812062219)) (lf 106115288703129) (lf 14832853203) (lf 3211535)) (node (lf 10478164998020038606868) (lf 11806492703664705601584) (lf 128108608643239) (lf 3424599)) (node (lf 102816082649227) (lf 7315529805) (lf 1135039063399415980) (lf 3416479)) (node (lf 63225878470707) (lf 7852499029) (lf 13872528070710125068344) (lf 138550143057966))) (node (node (lf 1215997189164187654) (lf 11584834534455804051498) (lf 68725718556701) (lf 3309867)) (node (lf 1417385) (lf 56630687948871) (lf 13282160193960348811304) (lf 3490145)) (node (lf 12684992683) (lf 12322848423588720623686) (lf 132506990739664) (lf 1687630)) (node (lf 3825639475) (lf 1540282755513507910) (lf 1990875) (lf 119859250413626))) (node (node (lf 117110136348821) (lf 68723839311925) (lf 6510338139) (lf 3211577)) (node (lf 100617059360903) (lf 5973286983) (lf 59930565173291) (lf 3441003)) (node (lf 97318524510375) (lf 123709085573325) (lf 16443662547) (lf 117657945423896)) (node (lf 34638441930803) (lf 66526426882073) (lf 16980549853) (lf 136352327729216))) (node (node (lf 963870386017157254) (lf 9298023808194401697964) (lf 15101272273) (lf 3178821)) (node (lf 12416589993) (lf 12175328519691929477130) (lf 62129722712141) (lf 3424627)) (node (lf 106114751783081) (lf 12470404365078758055954) (lf 136905641320661) (lf 126454307012636)) (node (lf 35737953558553) (lf 123709622493337) (lf 8658034785) (lf 133055269191766))))) (node (node (node (node (node (lf 1138823) (lf 128657491050586) (lf 1138823) (lf 1138823)) (lf 35737953443865) (lf 136903761928345) (lf 3162371)) (node (lf 1777817) (lf 4362592311) (lf 133606435250403) (lf 3342661)) (node (lf 58827026571307) (lf 129207314800843) (lf 68727060930605) (lf 3342709)) (node (lf 864788446912544936) (lf 1089990970954121427) (lf 136905641074869) (lf 138548935098396))) (node (node (node (lf 11476770955) (lf 131957099724906) (lf 11476770955) (lf 11476770955)) (lf 136902151184537) (lf 53332555817045) (lf 3490077)) (node (lf 1843357) (lf 12953559217) (lf 1044962122311188646) (lf 3359067)) (node (lf 1053944578930204810) (lf 15906480331) (lf 62129722695729) (lf 3408255)) (node (lf 102816619602099) (lf 14832836821) (lf 136905574121688) (lf 119858981978166))) (node (node (lf 5570453523) (lf 12685107379) (lf 121510733389981) (lf 3506479)) (node (lf 30239724216359) (lf 118211393167559) (lf 132506789404841) (lf 3359079)) (node (lf 15906349229) (lf 114363102478534) (lf 1085497268139327664) (lf 1917034)) (node (lf 7852204085) (lf 14430134471) (lf 1135040162709586106) (lf 133053390143546))) (node (node (lf 1253511) (lf 106115557187765) (lf 6376054863) (lf 3473723)) (node (lf 1035927981128999046) (lf 14027399367) (lf 1630361895557480490) (lf 3309933)) (node (lf 11745444006) (lf 132506252353741) (lf 1099011914909499570) (lf 131951596797976)) (node (lf 1396146674501828646) (lf 53332287234073) (lf 139104664527037) (lf 126457662455886)))) (node (node (node (node (lf 2617368583) (lf 138553095848026) (lf 2617368583) (lf 2617368583)) (lf 106115288719541) (lf 52233044189267) (lf 3326211)) (node (lf 50029725442059) (lf 4228309039) (lf 1892455) (lf 3359055)) (node (lf 58827026554891) (lf 1053955576194228362) (lf 139104396091627) (lf 3424633)) (node (lf 1080969475564863656) (lf 1089990970954113170) (lf 1135043461982617780) (lf 117659421818926))) (node (node (node (lf 1155085) (lf 133057014022256) (lf 1155085) (lf 1155085)) (lf 9150418326558640242840) (lf 68725718605909) (lf 3227941)) (node (lf 12953297049) (lf 1679561) (lf 66528037642343) (lf 3490139)) (node (lf 4094009387) (lf 15906611405) (lf 13577380161132188991536) (lf 3539327)) (node (lf 102816619585683) (lf 14832803989) (lf 136904768684216) (lf 131953610063926))) (node (node (lf 1728659) (lf 1548349) (lf 139103053717661) (lf 3326259)) (node (lf 56628540203047) (lf 118211393151111) (lf 136905372803241) (lf 3506535)) (node (lf 26941189349415) (lf 13893189830) (lf 64329148424243) (lf 2064508)) (node (lf 16443154611) (lf 66526426882133) (lf 68727329235005) (lf 117660629778496))) (node (node (lf 1499283) (lf 103916399599773) (lf 12986944728738600517712) (lf 3375425)) (node (lf 7046766631) (lf 15638077641) (lf 130307900137643) (lf 3408241)) (node (lf 62126769446959) (lf 1080987069898653896) (lf 68727329415221) (lf 100066027552796)) (node (lf 12416639143) (lf 136903762043093) (lf 778303) (lf 136353267253326)))) (node (node (node (node (lf 1630343) (lf 133055940280416) (lf 1630343) (lf 1630343)) (lf 136902151184567) (lf 12765570287955625000986) (lf 3514795)) (node (lf 10404368996933625331722) (lf 11806208975238779568176) (lf 1612345848116068390) (lf 3162451)) (node (lf 96218878664843) (lf 6241755211) (lf 139104396091565) (lf 3219847)) (node (lf 63225878454323) (lf 6241853525) (lf 66527500640313) (lf 128654538260526))) (node (node (node (lf 112161730035853) (lf 138554706460786) (lf 112161730035853) (lf 112161730035853)) (lf 33539064487979) (lf 68725987057741) (lf 3162407)) (node (lf 368681) (lf 1630279) (lf 66527500754985) (lf 3408225)) (node (lf 7315267629) (lf 44535523139599) (lf 132507057856689) (lf 1490998)) (node (lf 1089973376486105234) (lf 12617996333166656897094) (lf 2072795) (lf 105565599039546))) (node (node (lf 99516339658901) (lf 68723839311931) (lf 9298167940976811344028) (lf 3473719)) (node (lf 100617059377319) (lf 1035945575462789254) (lf 1117024664621220008) (lf 3342697)) (node (lf 11142112670088899674126) (lf 62128917192783) (lf 1666395641519685682) (lf 102264782405656)) (node (lf 16443220149) (lf 53332287348761) (lf 14020102025498824769596) (lf 128655746220096))) (node (node (lf 1761415) (lf 139101174472877) (lf 12987084341976316444752) (lf 3506497)) (node (lf 11879653543) (lf 58829979639883) (lf 1062978719843958954) (lf 3506545)) (node (lf 11216124826914795126824) (lf 63228026216531) (lf 13724936101522781667380) (lf 117658213859356)) (node (lf 35737953558581) (lf 136903762043081) (lf 8658067553) (lf 126458199326806)))) (node (node (node (node (lf 2885804043) (lf 131956831289446) (lf 2885804043) (lf 2885804043)) (lf 136902151184565) (lf 14832853195) (lf 3277077)) (node (lf 10478164998020038606860) (lf 11806492703664705568816) (lf 128108608413863) (lf 3473751)) (node (lf 129205167055019) (lf 5436448781) (lf 1080994218401956012) (lf 3441021)) (node (lf 63225610002451) (lf 14564368595) (lf 13872528070709319761976) (lf 102266795671606))) (node (node (lf 1204243) (lf 11584834534455804051482) (lf 123709890978005) (lf 3359023)) (node (lf 1482921) (lf 56630151012359) (lf 13282196222757367775272) (lf 3514795)) (node (lf 15906218155) (lf 12322848423588720623630) (lf 132506990739632) (lf 1753174)) (node (lf 4094074931) (lf 1540282755446358086) (lf 1990843) (lf 123157785346106))) (node (node (lf 810733705035423890) (lf 68723839311917) (lf 6510338135) (lf 3326265)) (node (lf 127005875364007) (lf 7047028807) (lf 59930564976683) (lf 3457387)) (node (lf 96768768688294) (lf 132505178595533) (lf 16443662515) (lf 119856968712216)) (node (lf 31339772796967) (lf 66526963769429) (lf 16980549821) (lf 138551351017536))) (node (node (lf 1253401) (lf 9298023808194401697948) (lf 123709823844560) (lf 3195205)) (node (lf 15637815465) (lf 120410416455883) (lf 62129722712109) (lf 3506547)) (node (lf 132503030849705) (lf 12470512451469814947858) (lf 136905641320629) (lf 128653330300956)) (node (lf 66524816023607) (lf 136903762026649) (lf 8658034753) (lf 136353804124246))))) (node (node (node (node (node (lf 1204359) (lf 131956025983066) (lf 1204359) (lf 1204359)) (lf 66524816023593) (lf 8265118743802991411352) (lf 3187075)) (node (lf 14563877013) (lf 4362592303) (lf 15705358563) (lf 3162439)) (node (lf 58827831877675) (lf 120410416439435) (lf 13429734148749316948012) (lf 3252619)) (node (lf 1080961229026328744) (lf 981902380739747986) (lf 1135043461982863572) (lf 100067235512366))) (node (node (node (lf 13624254603) (lf 133056611369066) (lf 13624254603) (lf 13624254603)) (lf 136901614182553) (lf 53332555817037) (lf 3522845)) (node (lf 1581209) (lf 12953526449) (lf 127558852591782) (lf 3391835)) (node (lf 1053944579064422538) (lf 13758980237) (lf 62129722499121) (lf 3441023)) (node (lf 100617462112403) (lf 16443449557) (lf 136905574121656) (lf 123157516910646))) (node (node (lf 1220755) (lf 12685107371) (lf 139103322218709) (lf 3522863)) (node (lf 56628003282983) (lf 127007486189767) (lf 136904835915977) (lf 3408231)) (node (lf 15906218125) (lf 114363102478534) (lf 1990771) (lf 1966192)) (node (lf 7852236853) (lf 118761685926086) (lf 2072701) (lf 136351925076026))) (node (node (lf 1499289) (lf 106115557187757) (lf 1843297) (lf 3506491)) (node (lf 1035927981531652230) (lf 14564270279) (lf 15906726115) (lf 3342701)) (node (lf 1450033) (lf 132506252353737) (lf 2007157) (lf 133051108442136)) (node (lf 1396149973103861798) (lf 66526963769369) (lf 1139544861982818492) (lf 128656685744206)))) (node (node (node (node (lf 4764852231) (lf 126458870415456) (lf 4764852231) (lf 4764852231)) (lf 136901614297269) (lf 52233044189259) (lf 3350935)) (node (lf 50031738724379) (lf 1581121) (lf 57731273482279) (lf 3440975)) (node (lf 10994520702001000833034) (lf 1053962173263995018) (lf 132507057873101) (lf 3449251)) (node (lf 1466419) (lf 1744981) (lf 2039929) (lf 119858445107246))) (node (node (node (lf 95118293049483) (lf 136355548954736) (lf 95118293049483) (lf 95118293049483)) (lf 9150449853405433495704) (lf 68725718605853) (lf 3260709)) (node (lf 15100780697) (lf 1745097) (lf 62129454243913) (lf 3539291)) (node (lf 7315234859) (lf 14832738445) (lf 13577380161132188794928) (lf 1245208)) (node (lf 133603213631667) (lf 16443416725) (lf 1121530463204868280) (lf 133053121708086))) (node (node (lf 1220629) (lf 35738222026805) (lf 139103053652125) (lf 3359031)) (node (lf 56628003266567) (lf 127007486173319) (lf 136904835670185) (lf 3539303)) (node (lf 26941189349391) (lf 1712209) (lf 63228563054643) (lf 85772107743256)) (node (lf 12685090997) (lf 48934106603545) (lf 68726792364093) (lf 119859653066816))) (node (node (lf 1761427) (lf 106115557138589) (lf 12987084341976450695256) (lf 3408193)) (node (lf 3825606697) (lf 15638143177) (lf 15772442827) (lf 3441009)) (node (lf 62126769446957) (lf 1728595) (lf 68727597867093) (lf 102265050841116)) (node (lf 12282388647) (lf 123709622509769) (lf 210015311609918) (lf 138552290541646)))) (node (node (node (node (lf 13356032135) (lf 136354475212896) (lf 13356032135) (lf 13356032135)) (lf 136901614297257) (lf 12765570287955624935450) (lf 3547567)) (node (lf 1286173) (lf 96718788228421268288241712) (lf 1612345298024710182) (lf 3359063)) (node (lf 129204361732267) (lf 7315497035) (lf 132507057627309) (lf 3375485)) (node (lf 63225475784723) (lf 7852466261) (lf 13872528070710125199448) (lf 133052584837166))) (node (node (node (lf 43433863536651) (lf 138555109113976) (lf 43433863536651) (lf 43433863536651)) (lf 34638576115755) (lf 53332555702301) (lf 3211559)) (node (lf 434221) (lf 56630151028807) (lf 66528037642313) (lf 3440993)) (node (lf 7315365933) (lf 44535523106831) (lf 132507057660081) (lf 1523770)) (node (lf 1089973376620322962) (lf 1540282755513507922) (lf 2072763) (lf 113262180548666))) (node (node (lf 117108525703317) (lf 33539064438813) (lf 9298167940976811278492) (lf 3506487)) (node (lf 127005338443943) (lf 1646665) (lf 1925227) (lf 3359083)) (node (lf 11142112670088899641358) (lf 62128917192781) (lf 1666395090623021106) (lf 105563317338136)) (node (lf 9002857885867424759956) (lf 66526426882121) (lf 14020102025498287898684) (lf 131954281152576))) (node (node (lf 1761463) (lf 139100905971869) (lf 15101305049) (lf 3522881)) (node (lf 12416524455) (lf 58829979607051) (lf 1941613) (lf 3359091)) (node (lf 106114751783085) (lf 50033618214931) (lf 13724936103172250435636) (lf 119857237147676)) (node (lf 66524279136309) (lf 136903762043033) (lf 8658067521) (lf 128657222615126)))) (node (node (node (node (lf 5033287691) (lf 133056342933606) (lf 5033287691) (lf 5033287691)) (lf 136901614280857) (lf 14698569931) (lf 3375385)) (node (lf 990895282651824268) (lf 11806492703664571351088) (lf 127008828350631) (lf 3490135)) (node (lf 129204361715851) (lf 7315628109) (lf 1135037413930401964) (lf 3539325)) (node (lf 63225878437907) (lf 14832804051) (lf 136905641238745) (lf 105565330604086))) (node (node (lf 5570207763) (lf 11584834534455803985946) (lf 123709890977997) (lf 3408175)) (node (lf 1482925) (lf 56630687883271) (lf 13282196226605859799080) (lf 3539297)) (node (lf 12685025453) (lf 12322848423588720590862) (lf 1085497268139327664) (lf 1785946)) (node (lf 7852171315) (lf 119311441748167) (lf 1925339) (lf 126456320278586))) (node (node (lf 954848893111279762) (lf 68723839311901) (lf 6510338127) (lf 3359035)) (node (lf 127005338427527) (lf 5973352521) (lf 1630362445917470794) (lf 3506539)) (node (lf 96768768688294) (lf 123709085573321) (lf 134706483716307) (lf 123155503644696)) (node (lf 34638441930791) (lf 53332287332377) (lf 16980484317) (lf 117661569302606))) (node (node (lf 48932092846101) (lf 9298023808194401632412) (lf 1859683) (lf 3227973)) (node (lf 15637881001) (lf 129206509478091) (lf 68726792478797) (lf 3539315)) (node (lf 132504104607919) (lf 120410953392339) (lf 134706483601589) (lf 131951865233436)) (node (lf 66524279136281) (lf 136904298930377) (lf 8657969249) (lf 138552827412566))))) (node (node (node (node (node (lf 1204363) (lf 133055537627226) (lf 1204363) (lf 1204363)) (lf 66524816023577) (lf 9150562459341049888920) (lf 3195139)) (node (lf 32437539397651) (lf 4228341815) (lf 16242229475) (lf 3211591)) (node (lf 32438747488267) (lf 129206509461643) (lf 13429788191944845393964) (lf 3375481)) (node (lf 1080969475564880044) (lf 1089988771796639890) (lf 1117027414004367540) (lf 102266258800686))) (node (node (node (lf 13624500363) (lf 136355146301546) (lf 13624500363) (lf 13624500363)) (lf 7084382990303170461848) (lf 68725987057755) (lf 3178789)) (node (lf 1843353) (lf 106115490054320) (lf 127008761233574) (lf 3440987)) (node (lf 1417261) (lf 14832771277) (lf 62129454063665) (lf 3473791)) (node (lf 133602945179827) (lf 14564368533) (lf 136905573990584) (lf 126456051843126))) (node (node (lf 14161191059) (lf 12550824107) (lf 139103322218701) (lf 3211569)) (node (lf 56628540153895) (lf 127008023060679) (lf 136904835915945) (lf 3424615)) (node (lf 8707709976289488486540) (lf 13960339658) (lf 64329148555347) (lf 1982578)) (node (lf 12416622771) (lf 1777753) (lf 68727329366109) (lf 138550948364346))) (node (node (lf 1761433) (lf 139101174472891) (lf 53332555800657) (lf 3522875)) (node (lf 3288670247) (lf 15638012103) (lf 15906726091) (lf 3285391)) (node (lf 35737416622125) (lf 1008921229322191048) (lf 68727597867123) (lf 136349643374616)) (node (lf 1396149973036711974) (lf 103972048106303450790821912) (lf 1056863) (lf 131955220676686)))) (node (node (node (node (lf 4765048839) (lf 128657893703776) (lf 4765048839) (lf 4765048839)) (lf 106115288719529) (lf 50033349713947) (lf 3449251)) (node (lf 50031738707987) (lf 35738356260921) (lf 1612345848116297798) (lf 3457359)) (node (lf 10994736874783114616842) (lf 1679437) (lf 132507057873069) (lf 3506553)) (node (lf 32439284441139) (lf 5973385299) (lf 66528306077753) (lf 123156980039726))) (node (node (node (lf 112160656171146) (lf 138554572243056) (lf 112160656171146) (lf 112160656171146)) (lf 9150449853405299277976) (lf 68725987057749) (lf 3309861)) (node (lf 15101075613) (lf 1745101) (lf 62129454243881) (lf 3318163)) (node (lf 4094042157) (lf 15906480269) (lf 13577380161131920359472) (lf 1277980)) (node (lf 837769598330101906) (lf 9003002018649834406036) (lf 2072819) (lf 136351656640566))) (node (node (lf 10182981059645284720658) (lf 35738222026797) (lf 9298167940976811344076) (lf 3408183)) (node (lf 10846928735012546469894) (lf 963883583378350214) (lf 1080992019110232232) (lf 3211625)) (node (lf 26941189316623) (lf 53331750412365) (lf 1666395641519816786) (lf 95667712540696)) (node (lf 12416622741) (lf 53332287348809) (lf 14020102025498824900700) (lf 123158187999296))) (node (node (lf 14429905043) (lf 139101174472885) (lf 12987084341976450695248) (lf 3440961)) (node (lf 7046832169) (lf 1663051) (lf 15772442795) (lf 3457393)) (node (lf 62126769446953) (lf 50033618231379) (lf 68727597867061) (lf 105563585773596)) (node (lf 101167352135846) (lf 136904298930391) (lf 8658067577) (lf 119861129461846)))) (node (node (node (node (lf 1138699) (lf 138553498501216) (lf 1138699) (lf 1138699)) (lf 136901614297241) (lf 12765570287405265141786) (lf 3383707)) (node (lf 51131384569883) (lf 11806492703664705601592) (lf 128108608643271) (lf 3408215)) (node (lf 102815948431499) (lf 6241787981) (lf 1135039063399416012) (lf 3391869)) (node (lf 32439284424723) (lf 5973385237) (lf 13872528070710125199416) (lf 136351119769646))) (node (node (lf 43433863536647) (lf 32439015923739) (lf 68725987057693) (lf 3244331)) (node (lf 160532187676712) (lf 56630687899719) (lf 66528037642281) (lf 3473761)) (node (lf 11879686315) (lf 43435743043599) (lf 132506789224625) (lf 1572928)) (node (lf 1482805) (lf 1540279456911474758) (lf 1990891) (lf 117660227125306))) (node (node (lf 117110136316053) (lf 68723570860061) (lf 9298154428528259072156) (lf 3522871)) (node (lf 127005875314855) (lf 5436416071) (lf 59930565173323) (lf 3391851)) (node (lf 11142112669538808283150) (lf 62128917192777) (lf 16443662563) (lf 113259898847256)) (node (lf 1499191) (lf 48934106505241) (lf 16980549869) (lf 133053792796736))) (node (node (lf 14429905031) (lf 139100905906333) (lf 15101305041) (lf 3547567)) (node (lf 15637749927) (lf 12175328513094859710474) (lf 68727060930667) (lf 3391859)) (node (lf 132503030849709) (lf 63228026183699) (lf 139104933028083) (lf 123155772080156)) (node (lf 35737953558569) (lf 136904298930389) (lf 8658034801) (lf 131955757547606)))) (node (node (node (node (lf 2885902347) (lf 136354877866086) (lf 2885902347) (lf 2885902347)) (lf 106115288604825) (lf 120960977617098) (lf 3162395)) (node (lf 1286297) (lf 106115557171377) (lf 127558852821190) (lf 3539287)) (node (lf 1053944579064430763) (lf 14027432139) (lf 1135039063399170220) (lf 3359103)) (node (lf 11289668611578937106450) (lf 16443416787) (lf 136905641238713) (lf 113261912113206))) (node (node (lf 3422773267) (lf 11584834533905444192282) (lf 139103322218715) (lf 3440943)) (node (lf 12081004712) (lf 12027664488512367419398) (lf 136905372803303) (lf 3162467)) (node (lf 11879686285) (lf 12322848423038629232654) (lf 132506990543024) (lf 1835104)) (node (lf 4094107701) (lf 14564384979) (lf 1925307) (lf 128655343566906))) (node (node (lf 954862087250813074) (lf 68723570810909) (lf 6376087639) (lf 3391803)) (node (lf 819750800968704134) (lf 7047094345) (lf 1630362445917470762) (lf 3178861)) (node (lf 11812593834) (lf 132505178595529) (lf 16309313747) (lf 126454038577176)) (node (lf 11437260579666835947558) (lf 66526426865689) (lf 16980484285) (lf 119860592590926))) (node (node (lf 1261056277933662228) (lf 9298010295745849426076) (lf 63229100089443) (lf 3260741)) (node (lf 1400875) (lf 113813212455051) (lf 68726792478765) (lf 3277173)) (node (lf 132504104607917) (lf 133605092925651) (lf 139104933028053) (lf 133051376877596)) (node (lf 35737953542169) (lf 123709622395033) (lf 8657969217) (lf 123159932829786))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20de398816b0e6d 0x20e61a9845d0671 0xd1a41dc2e90561 0xf1241ec34b05c6) (w 0x20dc297483f8566 0x210e39086c29083 0x1b1c422c70d0c7d 0x2052424c151108f)) (q (w 0x1d7a425c80d0956 0x1c84335484d87ca 0x20441f28762909f 0x185433a4851905a) (w 0x214e1f2872c8ceb 0x213640f884d1019 0x19bc42ac70d0e15 0x216614d859710af))) (q (q (w 0x1bb2429c8530e91 0x18ea42dc70b0e1a 0xa0c3c2485d8e42 0x1c3435a485f850a) (w 0x166423888618e16 0x2196255859490c7 0x219e30b871f0bd9 0x1c2c2cc48698e0e)) (q (w 0x1c84358470b8c1e 0x1ac4390871e90d7 0x21be238886d8bda 0x1b2232ec7210cb9) (w 0x21ce24a88718c22 0x18ea43ac86910c9 0xbac269463b909e 0x21e607b84d290ef)))) (q (q (q (w 0xd2443dc31f1075 0x21fe39086e890fb 0xbfc15848818e3e 0x221638286e09107) (w 0x19f2443c5070c56 0x22161548507110a 0x542444c11b02c5 0x2174374488b8196)) (q (w 0x5ac14d488d82a2 0x2014214877c911f 0x21a643485989123 0x1df2449c7290bd9) (w 0xacc1a4489584a2 0x58c07980e2912f 0xa243c4489982be 0xa04141879a9137))) (q (q (w 0x21f643e834a913b 0x54a420c4ab1081 0xa043c3489f8212 0x164c29748a1850a) (w 0x1cec16487408b27 0x1fbc16488009147 0x19263888648914b 0x229e05b81a10c4e)) (q (w 0x1342454c1fb03bd 0xd0a455c2e70936 0xa52456c35b05fe 0x7442c548af84a6) (w 0x1504194853a8b17 0x14a443f86c29163 0x17bc27b84ab0926 0xb441ad82b08d87))))) (q (q (q (q (w 0x71c0d7487f85c6 0x22d632e866a9167 0x12fc45bc0db0941 0x1f543c4879d0fa2) (w 0xfd42d548b98fb2 0x22f610c80be9177 0x22fe38b87190d65 0xa6230bc6170e29)) (q (w 0x1aec35c48c18502 0x11bc462c6731187 0x1a3e378868e918f 0x1a422d6c4010b59) (w 0x9bc05f46918d76 0x183e30786509193 0x232e38b87190cd9 0x1c8435148cd8532))) (q (q (w 0x1992467c6b10d47 0x1c6432f48d18c26 0x234646886aa8cbf 0x234e3d986010f75) (w 0x1f3246ac5f5102d 0x1c5246bc7ff0c02 0x1b9c31648d98d46 0x13e02780b70c36)) (q (w 0x18c4154860d0d05 0x236e16483428c37 0xac2392c7250bd9 0x1fba46ec447088a) (w 0x190246fc46108c6 0xd6415848e18c22 0x2396390864c91c7 0x19aa473c8570b31)))) (q (q (q (w 0x23ae0f288e991ca 0x1a62476c6130ca9 0x1c8434a46998e1a 0x1c9a478c70711df) (w 0x19062f686410de2 0x185432248f382aa 0x1e840fd87fa8c8b 0xf443d748f58f96)) (q (w 0x1ac247bc7a50f42 0x1c6438b48f991de 0x23f607b80be91f7 0x205234ac84f0d29) (w 0x23fe3d287cf03f6 0x2dc32c87130c51 0x184c35c846e8cb3 0x98c0bc80be8c27))) (q (q (w 0x240621d82b08d73 0xaa2481c175017d 0x183431849058cf2 0x704341860d816e) (w 0x15dc2d346318552 0x24260bc8902920f 0x169c2d5857b11f9 0x242e1e1834a91fb)) (q (w 0x1eda486c8c50531 0x22487c7bb08b6 0xa2c3c449118232 0x244e0be82a68f13) (w 0x193a443c887016d 0xc1400449158cbe 0x1a2e390868a922f 0x1a9248cc36511b9)))))) (q (q (q (q (q (w 0x247634b891b8e32 0x247e2fa85ef0fb1 0x2374158836308f5 0x16ac490c57f0992) (w 0x17ec3fd49238b4e 0x1fb41b0882e924b 0x20b40be8796924f 0x20ba494c5f10bde)) (q (w 0x168a495c79902fa 0x17fc3ec492d8aee 0x12fc3f9492f8bee 0x17bc40a49318fee) (w 0x17e43ec49338be6 0x17ec40a49358f9e 0x1eba49ac9350c02 0x1a6a49bc7a50bf2))) (q (q (w 0x24ee249893990e2 0x2114328493d8772 0x21160f885a68ca3 0x58a49fc0db0949) (w 0xb4c013894181b6 0x20024a1c349068e 0x1e0a4a2c81d06e6 0x1c7a4a3c25304a2)) (q (w 0x1c7e2f68299109e 0x9443bc484f84ba 0x4640b149498f7a 0x1f341b987d69297) (w 0x253e2e085bb129b 0x25463bd825d1051 0x5dc29f813b02b9 0x16dc4a6495386c2)))) (q (q (q (w 0x12ac24949558b7a 0x196632c820892af 0x207a4acc47f101d 0x57a4adc80d0bf2) (w 0xbac268495d8232 0x6ca4afc53f0a76 0x5822adc1cb0ab6 0x1ca24b0c0d302f2)) (q (w 0xbb42a047298d76 0xc7c1b5496385d2 0x25961a4834b05d2 0x1ffa4b3c6110ddd) (w 0x25a63bb8817085a 0xdaa4b5c3290a3d 0x1b524b6c2ad055e 0x25be38386d58e42))) (q (q (w 0x14a442dc85b0b35 0x25ce22d873e92e3 0x25d612b81090479 0x8a611680bb0451) (w 0x8b605c80bd0455 0xc324bbc70d0df1 0x1c8437a4979863e 0x25ee27a853a8e43)) (q (w 0x150429d83290a39 0x15024bfc0fd12fb 0xaac194898189a2 0x60a4c1c95f0a3a) (w 0x116439e498581f2 0x25ce4b9873a930f 0x174c4c4c8cb052d 0x1e8c06588009317))))) (q (q (q (q (w 0x263e39086e8931b 0x1bdc4c8c7190c9d 0x174c30b86f49327 0x179c0cc82570aa2) (w 0x1bd6383859a8c2f 0x1cc4cac06d0011 0x13dc2558970932f 0x23ec38449718bce)) (q (w 0x2fa384c5970b9e 0x22d411d4999826e 0x1c44301499b852e 0x2dc0008627133b) (w 0x42e081810b133f 0x78237bc7190ded 0x26862f585511326 0x24d1c10902ad))) (q (q (w 0xb4a301c6050c06 0x1ac004460585c6 0x1c6a4d3c071134b 0xf94239470b8e16) (w 0x26a632f86c488e7 0x17544d5c8fb0dd5 0x26be0098348935b 0xd1a4d8c5670aa5)) (q (w 0xc14302c34b0c0a 0x26d609b81229367 0x5824dbc17b017d 0x1d9a4dcc163136a) (w 0x8f24ddc1f903f6 0x179c1298297116a 0x9fc15349bd8bd6 0x2e405d89bf8302)))) (q (q (q (w 0x1f1408487969383 0x27161af82b09387 0x175230ac6150ccd 0x159c2e9466789ea) (w 0x10dc12b85d2938f 0x272e06584949393 0x1d724e6c6110ca5 0x75c47f81fd014a)) (q (w 0xc0c1a549cf902a 0x274e0fd829a93a3 0x19c24eac4ab0b35 0x261c39f46118c22) (w 0x179c128899a930f 0x1844377499b8bd6 0x1bbe42d852e8c23 0x266a42dc91503bd))) (q (q (w 0x3cc070499b8332 0x1ce422e873e93af 0x276e1d2858693b3 0x277614b88e903c1) (w 0x57a36dc6f10db5 0x57a378c139027a 0x273436449df81e6 0x27360cc823a8d93)) (q (w 0x193c36bc7190dad 0x7f4052875893c3 0xe1a47ac1d711ea 0x83c15349e3873e) (w 0x279e0e581b093cb 0x224f4c5350a35 0x27b603189eb80c2 0x1b624f7c47f09c5))))))) (q (q (q (q (q (q (w 0x138c37cc6f90e1a 0x27ce30a823893e3 0x1a4a4fac4f50a71 0x27de33c86938e22) (w 0x1cb2344c7110d11 0x159c3f649f9814e 0x27f613980be93f7 0x1cf24ffc36108f5)) (q (w 0x5ac3a24a0188be 0x281641b87449407 0x17524eac5e713a9 0x7f43ec4a0789ee) (w 0x282e27b852c9413 0xd2a363c70d0d8d 0x10f4158470d8592 0x283e12b876e941b))) (q (q (w 0x62a508c3a30561 0x3ec2684a13817a 0xac250ac5390a7e 0xfb41584a17874a) (w 0xff41584a1987d2 0x1a964c886a487fb 0xac24c8c1090f65 0x7442c44a1b873a)) (q (w 0x283250ec5a30b56 0xf642cc4a1f8876 0x62405c81869443 0x62609c815a830f) (w 0x1f4a485c90b083d 0x89a511c7d108fe 0x1b240f24a2581f2 0x15942d146c98926)))) (q (q (q (w 0x3f42674a278952 0x16aa514c5a30b4e 0x44c0c580f901f6 0x58a515c16102c6) (w 0x1b6c2704a2d823a 0x28c61ae88e2945f 0x1cf2519c3610685 0x19e251ac73908c2)) (q (w 0x19e61548001133a 0x63e0c78197133d 0x1f724cec3650561 0x237e46f87df08be) (w 0x2da51bc4630e71 0x28dc39d461b8c36 0x1f9423187f4946f 0x1fdc23187e69473))) (q (q (w 0x1fbc04687729477 0x13dc21685d4947b 0x18043ed4a3f8bce 0xb941674a418be6) (w 0x2436486846c9487 0x114e22982af08a9 0x169a22ac3030685 0xa6a522c5a301fa)) (q (w 0x22523c1e111d2 0x242203bc06f00ee 0x159c4344a498416 0x21b6436846c9497) (w 0x1044526c91b0e45 0x17cc2138a4f8bda 0x1a940f04a5188b2 0xa1c1b981990826))))) (q (q (q (q (w 0xbac17184a48d4b 0x17d412e829694a7 0x17ec473829694ab 0xab41b4847a91cf) (w 0xcac28e4a57855e 0x138c11b855494b3 0x296e0c0853a846f 0x150252ec4f709b9)) (q (w 0x23e42384a5f897e 0xdbc33c4a618772 0xfe4158436f86ea 0x12a42a0437587fe) (w 0x166c1ffc16507f3 0xff233cc2070536 0xd8c4ce43fd87ee 0x14e40a08a58933b))) (q (q (w 0x44c05f4a638a82 0x37406a800914cb 0x14ec28a82b094cf 0x277c0b14a6992c6) (w 0x104c467846c93bf 0x12b41ab852894d7 0x23b6476869c94db 0x88405f4a6f83c2)) (q (w 0x35c26184a094e3 0x29d61a8847094e7 0x1a7253bc3e508d9 0x17b2394c5ed0e52) (w 0x10dc4364a798e46 0x29f6213886c94f7 0x17b438b87190e45 0xaa2391c5cf0e2f)))) (q (q (q (w 0x1c542e846838d06 0x1936435864c94ff 0x168a435c8cb0ba9 0x1aec34e48cb8a62) (w 0x2a0630a872a8d3b 0x22541c5ed047e 0x19dc32b4a85860e 0x17b40f0872b0caf)) (q (w 0x2a2600983c4950f 0xd1a545c2570475 0xb441e24a8d86c2 0xf1c1e24a8f9512) (w 0x2a4e1f78a289523 0x38254ac3ef08f5 0x11ba54bc1ef0022 0xca423d4a99919e))) (q (q (w 0x232c23d4a9b8656 0x220644085ec953b 0x123a54fc215017d 0x1a641da4aa18956) (w 0x3d42d54aa38d6a 0x1282552c4c70942 0x2aa62638aa781ae 0x2fa33ec67d0551)) (q (w 0x541674aab843a 0x129a556c49f0942 0x21e42534aaf859a 0x12fc2d14879893e) (w 0x2ace07d84ce9563 0x174a55ac0f7099d 0x7417c4ab78aca 0xee447c846885f3)))))) (q (q (q (q (q (w 0x1a0634082a89573 0x1652442c1331109 0x1c042b84abb90c2 0x125407584bc957b) (w 0xfbc54740eb891e 0x2b0626580be957f 0x169a4fbc9f70551 0x1aec3554ac387f6)) (q (w 0x2a0654085ec8d57 0xda2562c4a9091d 0x2a0411d4369855e 0x2b1e0bf80be9503) (w 0x29362f68a4d0825 0x20e2564c2b90671 0x12400448398572 0x2b3616483c49597))) (q (q (w 0x239a567c4bf0a71 0x7e414d4ad1840e 0x2b5610985a695a7 0x2812494c929123d) (w 0x17dc4324a05851a 0x22be14088ae90cb 0x1fea454c2831151 0x116c53048f591ea)) (q (w 0x2436300890c95af 0x2ae253ec45914f9 0x11645354ab988b6 0x213e2fa884e94d7) (w 0x2530c3d314c1 0x182c00046098c12 0x630380008c17 0x2da303c627016d)))) (q (q (q (w 0x18ac05b46278c52 0x18ae31680b68c53 0xaa205bc62f016d 0x19fc154462d8cf6) (w 0x18be39585ec8553 0x18822f6c7270bd9 0x1aec31146218e32 0x189633b86248c47)) (q (w 0x1a1233bc7110d7d 0x1c4430f467b8e22 0x18ce38886328c3f 0x189a000c7130001) (w 0x1c4c31646278e26 0x18a638286288c5b 0x18aa33ec7050cf9 0x1b9c154462b8dce))) (q (q (w 0x182635786088553 0x192a33fc6af0d01 0x19a432d464b8cd2 0x182e334860a8cb7) (w 0x27a2334c0f71155 0x17d445746818652 0x1abe14489748d0b 0x250a35dc5f71081)) (q (w 0x17cc53e46bf8006 0x1a9622f86a48dcf 0xf2e1ea83cb0cfd 0x2b221eac34d0d75) (w 0x2e44c046bb85e6 0x2854382c51d0282 0x1c4e0468a8a8e23 0x14ac2e882910b2d))))) (q (q (q (q (w 0x219c4b388fb0e0e 0xa5a38cc5ed14f2 0xcac29f472784a2 0x210616e861a8e57) (w 0x22ae25884b30c35 0x14b2457c8670cd5 0x23c41da49439102 0xbec1a348f18b32)) (q (w 0x26062888a1492eb 0x14724f4c513017d 0x29f629c85410282 0x1832545c6db0bd9) (w 0x236420a4ac984b6 0x95c216808d0baa 0x2b6e2bc8ab095b3 0x2b7612986111181))) (q (q (w 0xa6256fc91b14f1 0x12c1c24ae190d6 0x2b96457829a95c7 0x12a414d88570b35) (w 0x2b9e29f853902ca 0x2b82574c4bf14c5 0x14e42a084f502ca 0x13dc4a14ae1897e)) (q (w 0x2bae09e81829287 0x2b6a576c0f303dd 0x25dc3464aef87ee 0x23ec362468d8a9e) (w 0x236646c841295e3 0x2bce209891d0769 0x1b2a57ac7150ba5 0xae424784110d56)))) (q (q (q (w 0x86c5384af785e6 0x2be6457829694e3 0x95c04688d90ba5 0x1c7433a829c91b3) (w 0x2bee1698348853b 0x2bfe1868afd8006 0x152c2094b01868e 0x174a581c5d30e26)) (q (w 0x159c216825d119a 0x23c60fe88f0919b 0x1b42582c5650a9d 0x19fc3714b078cfe) (w 0x4d4282c5051613 0x189c36784b89617 0x137436d869a961b 0xbcc15c847f0766))) (q (q (w 0x25bc52e4b0f86e6 0x25be2b3847f10ca 0x5ce313864702e5 0x2fa46cc42d11b1) (w 0x140430d4b1184da 0x220429445038a06 0x2c5627b85289627 0x2ab258bc1cd017d)) (q (w 0x15942d34b19897e 0x2c0a58ec1f11637 0x14ba581c42d011a 0x14e2308c29b0c22) (w 0x27dc1bd4b1f8952 0x27de1798a4e86f7 0x12e2160c00d0581 0x113415844b981e2)))))))) (q (q (q (q (q (q (q (w 0x1834372444b8896 0x2c8627b85ce949f 0x2c8e159836d0789 0x2c961e2804b0711) (w 0xb1c593c4c1093d 0x2cae163849e9653 0x2cb617382e30a71 0x2cbe29f82eb0a75)) (q (w 0xb0619d82c10671 0x16542cd81c30ae5 0xc2e191830a8ae7 0x1662598c1a7017d) (w 0x2225cc5950972 0x10c1bc4b338096 0xce21bcc5510a9e 0x221217cc33d05f2))) (q (q (w 0x12ac294852f063a 0xc7418984dc867b 0x2cd630686d2910b 0x2cde2e988bf08d9) (w 0x231614b88c508d9 0x1282590c5671641 0x11b259cc4a705ce 0x2c7c2474aa39546)) (q (w 0x2cee335829a963f 0x2cf612988af1181 0x174a59fc2b90765 0xb8c5924b418b22) (w 0xb1c5924b43855a 0x130453e42c7855a 0x6b40f744c18556 0x110c22082b0968b)))) (q (q (q (w 0x2d1e2b285a48887 0x23ec14b85d303e2 0x11bc35e86b30cea 0x43a570cae1069a) (w 0x43e09486290c6e 0x2c2314c4bf15c1 0x1a2448246378886 0x184c44942f985f2)) (q (w 0x2b8610982a68c27 0x37a5a4c8bf0ba9 0x2d2e250849f002a 0x7c45a6c3c70b4d) (w 0x2d460f885a4969f 0xac25a9c4c90561 0x127a5aac3f307d6 0x13145954b57898a))) (q (q (w 0x127c1728aac9657 0x100c1fd82b096b3 0x2d6e1d48a1c8807 0x20ea5aec4bf1562) (w 0x287241dc3a3064e 0x14e25afc2ad0992 0x16242d34b618a1a 0x2d96129829696c7)) (q (w 0x16925b3c2531181 0x28725b4c581041a 0x153a5b5c2ad05d6 0x124a5b6c72512ee) (w 0x8342d34b6f8952 0x2dce10a85aa96e3 0x132c29d80f90b55 0x160405f4b758a16))))) (q (q (q (q (w 0xc7c1908a9496ef 0x2b7656e852e96f3 0x2dee26780bb0b11 0x24325bec1ab0011) (w 0x68c05f490d84a6 0x11b4467841496ff 0x2e0e0098a429703 0x2d8259fc373167d)) (q (w 0x1ca459f4b61933a 0x2dc62bd8b708e53 0x13025c2c2530c51 0x9c45884b8785d2) (w 0x2c461a98b1484e3 0x2caa58ac265054d 0x95c5814b898906 0x2e2e28682b09607))) (q (q (w 0x169a5c6c2c9093d 0xb2c1a44b8f8b06 0x2e4e2bf8a289723 0x2e5605f81270c19) (w 0xac25c9c2ad1725 0x1a2417b4b97873e 0x12fc07042f7920a 0x6f42ba46898996)) (q (w 0xac25ccc54f0aaa 0xf4c1da4b9b8afe 0x15940f885a8973b 0x2e861b983b4973f) (w 0x2e8e15682c31649 0x11b25d2c8bf0ba5 0x1a1c15f486190c2 0xafe248862d001e)))) (q (q (q (w 0x1832343c2731191 0x1242464c16d02de 0x229a259c4b3018e 0xacc24748a78372) (w 0x2af633f8abc974f 0x1052508c3211421 0x2af25d4c8930d56 0xd0a5d5c1c5072a)) (q (w 0xc1c1a34bad85ce 0x17545d585ce975f 0x2ec619185389757 0x2ece1ad84bf11b6) (w 0x29f24e2c35b1389 0x2ed6158835f0992 0x15025dbc2fd068d 0xb241a44bb981f2))) (q (q (w 0x14f627a853c9777 0x29f2382c3230e09 0x1c1450a4bb19762 0xd241738a7c8e0b) (w 0xd7c15585b7177b 0x1ac44778ba0977f 0x29145554bc188da 0x169a5e1c5650b4e)) (q (w 0x19fc3804bc59736 0x2f1e0cc89dc8e03 0x2b325e4c39b0711 0xbb443c4bcb8096) (w 0x2aec2384bcd893e 0x2f3e0e880be9577 0x16aa5e8c69d0df5 0x2d5a112c4c7044a)))))) (q (q (q (q (q (w 0xca41584b57858a 0x131c10a85a497a7 0x166c293829a97ab 0x230c42a866b08e2) (w 0x149e449872510ce 0x14ba5ebc3730765 0x159c4734bd98956 0x104448e83ba97b7)) (q (w 0x28ce1598a3297bb 0x7ba5efc8d10479 0xb941a44be1831a 0x2f962c085a697c7) (w 0x8f25f3c3a90561 0xcac29c4be98c2a 0x144c5384beb8562 0x167457585e497db))) (q (q (w 0x127a575c53901f6 0xd641fe4bef897e 0x2fce11085aa97e3 0xa9a5fac59d0a71) (w 0x5c25fbc24b02ca 0x11b20b8c6270c8e 0x2d2621b86479692 0x16225fcc263017d)) (q (w 0x2ff62d28bfb874a 0x61259bc437166d 0x67a5ffc0bb017a 0x153c2a8837103b2) (w 0x181c36086490902 0x174a0cfc5030c1a 0x15b428141d98e16 0xc9401845038ade)))) (q (q (q (w 0x12dc25a819e8063 0x2194130825f04ae 0x2c842e785990b2a 0x1c842f485670ba6) (w 0x215435988fb0d62 0x234209419f8d6a 0x9861e9878a84bf 0x2432192c0111665)) (q (w 0xf402744b7884e 0x4c403e83970382 0x26c04c841301da 0x189435182971182) (w 0x94435e86b10cea 0xc6c1cb8630807b 0x26c04c80ed0262 0x1f610387ae809f))) (q (q (w 0x1b9a04cc0670ea1 0x231c5b3413187ca 0xf9404c41c1884e 0x26623287af11ee) (w 0x231218dc2570ba9 0xa5a1cbc3e5040e 0x181a2b6c20104b2 0xa5a2b7c16702d2)) (q (w 0x2da0ffc24d03fe 0x29aa318c16702d2 0x5dc0af46498852 0x23161cd83848e17) (w 0x2e92463c3a31419 0x2d841fe490d8ace 0x3542504a0d87ee 0x2e96274853e94d7))))) (q (q (q (q (w 0x2b8a600c8550b29 0x24741d94ae38736 0x1c042b9491d882e 0x300e07b80e28ae7) (w 0x14fa602c26517f1 0x2343574c07827a 0x302e16282b09813 0x7e447f83f50eb9)) (q (w 0x2c7e4388b1e981b 0x168a607c6c70921 0x2dec5144b5b96b6 0x263c2944b7b943a) (w 0x153c4c981e4931f 0x168c2d5856503e2 0x304619283c49327 0x304e05c817712bd))) (q (q (w 0x30562b381fd1341 0x194c2d188711589 0x17ac4d081e10aca 0x174c12b87769343) (w 0x137a220c4210882 0x1b6c29584910296 0x305e2f3896710e2 0x277260cca5d102d)) (q (w 0x9442f585e703f2 0x291e0fc8a4693bb 0xd2260dc8eb0535 0x2fa4bcc34b12f2) (w 0x23ac14b4c1d8276 0x307e095899e91d7 0x30860ba817916ed 0x291e2f585e7148d)))) (q (q (q (w 0xdac1c38327083d 0x1224250853712da 0x36c2de85b902c2 0xd2c1a382e305a6) (w 0x1ac0388009060a 0x18da611c9d900ea 0x107c193836b02fa 0x5844b980670786)) (q (w 0xc141a5834705c6 0x26ec475463793b2 0x25c2475c5eb0bce 0x1d443d387ab040e) (w 0x1ec43d780990f52 0x1f1436187c08133 0x251c4a487bf0f8e 0xa9c39b809911d6))) (q (q (w 0x110c5ad853b04fe 0x2ec07a85b314b2 0x107c08e811302b2 0x226460180e30b82) (w 0x16e416483c30782 0xb8c1a682b300ce 0x304182834b068e 0x251c2b3898a8133)) (q (w 0x1ff421b87fb11ea 0x1cdc2d5890f0ff2 0x17042dc85b30ee6 0x29404180810936) (w 0x1e8403c82d3013e 0xd1c17186370132 0x179c00383050696 0x276439f845b0bd6))))))) (q (q (q (q (q (q (w 0x26544b940999846 0x1cc39d40998132 0x26639f845b0132 0x38a31bc17d0161) (w 0x57c07a80270e1a 0x9c44c46c382c2 0x23ae1a483470592 0x1cfc22c80990e79)) (q (w 0x23d60fc8c1a8133 0x127c25380f701bd 0x25c660687a4921f 0x8ea4b9c84b1021) (w 0xb24253485b90b6 0x308e26785a4981b 0x1252612c2c9121d 0x3144cf49a99352))) (q (q (w 0x11fc2a74c27819a 0x30ae0cc85529853 0xb0c616c32706d5 0x154a617c34b068e) (w 0x19140a84c318dee 0x30d60cc81de9867 0x2b4a61bc9170e19 0x18ec0a84ad382d6)) (q (w 0x30e617784e28c77 0x30be4c38c2f1215 0x11fc0cc89a90471 0x209c41889c304ae) (w 0x159c22049a9906a 0x23ec23988171026 0x79432a864f1186 0x10842f585e703fa)))) (q (q (q (w 0x26a64d4881e8883 0x95c08481990471 0x1e444108819103a 0x193c438865f0926) (w 0x7c425481e50ca6 0x26a64d485a70b46 0x26862d381f11341 0x1dec3c0847f0332)) (q (w 0x11044d487790efe 0x11061d480990bd6 0x11cc0f885a70f89 0x1b2c32b88c303ca) (w 0x1efc23f84950d9a 0x11043dd87bd0f86 0x179c43f84430752 0xd3415984210bd6))) (q (q (w 0x26a42b386168883 0x1da43b0874d08fe 0x11043af87530eca 0x30dc03385eb185e) (w 0x2642de806d00e6 0x10842d985b90b82 0xea422183c10566 0xb0c1a383270562)) (q (w 0x1ccc4c3890b0696 0x13fc4cf444180ea 0x8e426f803f0326 0x1b1430a86d70d5e) (w 0x95c08485eb0d9a 0x1ebc48684728c2f 0x185c24784a916b6 0x334062847f04ae))))) (q (q (q (q (w 0x1e6c3d687b10ed6 0x1e143d387510f52 0x108404c85e70f4a 0x30544d087968c2f) (w 0x1e543cc847f0332 0x1abe065874f0f26 0x11cc0f08845103d 0x199433088c30c1e)) (q (w 0x4240cc82570472 0x208440c881d0ef2 0x1abc40687910ebe 0x11ce04c85eb0bce) (w 0x11cc3c380cb0f79 0xac41d484410c2e 0x30dc03380170886 0x16f403a806d00e6))) (q (q (w 0x16cc2dc85c10132 0xf0416182b30842 0xd1c193834d0696 0x1cc00489871216) (w 0x1b4039891700da 0x89a04cc9d9130e 0x169c52281cd0542 0x11ce2b385968883)) (q (w 0x1cd230bc47f0e8d 0x26439d46af928e 0x1c03c409988b6 0x95c4d646cd8006) (w 0x1ff427b8a0b086e 0x1e1e2de85b30fea 0x2f8204cc0990e7d 0x18540a882390182)))) (q (q (q (w 0x1c456547998c8a 0x32c406487f83de 0x24361af8bbc9217 0x5424c3c4bf0941) (w 0x13d44af499f8182 0x26a61af82d29343 0x7662b383e503b1 0x16921fcc34d07f1)) (q (w 0x11fc26f49ad874a 0x2ef616288dc93b3 0x27725c5c9631715 0xc8418649dd8332) (w 0x305617382d297c3 0xff2617c4f70ba1 0xb4a61bc34705fe 0x11fc2a84c3b85ca))) (q (q (w 0x30fe2648538987b 0x1e72320c64102ad 0x1f323c4c85f0f12 0x242c3d2485f8dce) (w 0x310614587329217 0x11b2621c28b0e61 0x2ec6114c45886e 0x311e2ff882e9847)) (q (w 0x16a2624c5f10a51 0x18ba625c2e905d6 0x313612989f393e6 0x17a42148a990829) (w 0x182431c4a998bd6 0x16ec0d8410d821a 0x310439846398492 0x313e122815c9883)))))) (q (q (q (q (q (w 0x31461b9856711b1 0x1662629c17702c1 0x226c3d94c5590c2 0x315e59c82ce9137) (w 0x31663e882b90f95 0x57262dc37311b1 0x129a62ec0f901ea 0x210c2484c5f8566)) (q (w 0xe741c24c6188fe 0x58c08a89b898c7 0x319e142873098cb 0x1cca609c5131825) (w 0x10a43c14c698506 0x3640b14c6b884e 0x31be088873098db 0x2fa638c96d068d))) (q (q (w 0xf943a64c738416 0xf943ad4c758f02 0xa243984c779012 0x226e450889a98f3) (w 0x271a450c99d0a81 0x2a439b429d853a 0x1ecc143879c98f7 0xa1c3994c7d913a)) (q (w 0x31fe03a8735050f 0x32063dd84290ed9 0x922641c2f30671 0xa9411381c7039a) (w 0x2408c8c5d02be 0x31fc040807300ea 0x31a6634873698bb 0x89a62ec06d18b9)))) (q (q (q (w 0x319c39b4c7f948a 0x1cda643cc5d190b 0x86c05f4c89850a 0x321c1098c409917) (w 0x1d41164c8d98ba 0x1e8a646cc8d0102 0x31ca647c78d0516 0x31746204c91841e)) (q (w 0x321e6438c8d1922 0x31ac3ba84371015 0x27ee4fd87e898d7 0x32363a585670e8d) (w 0x31562f585e918a9 0x2662579c5eb15e5 0x12431c4c9381f2 0x11fc3d34c958492))) (q (q (w 0x17ac2f48aa2992f 0x199e47d86669547 0x92264cc11114e1 0xdcc5514c9b8352) (w 0x1e8c14187cc993b 0x1f6c14187b0993f 0x328e14187369943 0x329615582ad08ad)) (q (w 0x5824b4cc6b12d1 0x440b04ca781ba 0x32ae0bb80be9953 0x16dc2434cad82f6) (w 0xbb455a4caf89e6 0x16aa658c5a50b4e 0x16241d282ad156a 0xc5c4204cb39962))))) (q (q (q (q (w 0x14a409780ed037e 0x17c429585d10b9e 0x32d615783669083 0x11ba65bc15903dd) (w 0x3d40b04cb986a6 0x12ac2954cbb81f2 0x32fe13382a6997b 0x1306156899d0981)) (q (w 0x21b2660c4bf0a75 0x119404c86010506 0x33164ce847a9987 0x2a7646e8a9d0bc9) (w 0xb42663c2f30829 0xb461c48b25000a 0x2c4e2f884f71625 0x12de2328099096d))) (q (q (w 0x1282664c10909bd 0xf644784ccb898e 0x333626282b091e3 0x9ee13d80bd04f9) (w 0x20d213ec2131629 0x24ce49988170bf2 0x235652088d50f9d 0x333e22582770bc9)) (q (w 0x334630081f915c9 0x334e23f88730bd9 0x2ea266ac37317b9 0x1d4a5d4c289011a) (w 0x304266bc7c507b2 0x50c4af4cd9802a 0x337610985aa99b7 0x337e1e883d90eb9)))) (q (q (q (w 0x337c3b383d31029 0x1fc41f2875899c3 0x133c29b815e99c7 0xa0439b4ce585d6) (w 0xda6156836899cf 0x17ac1b9868d0d75 0x338c3fd468d88fe 0x33ae1098ce999c2)) (q (w 0x1f72676c2f31051 0x7ba677c75707a6 0x1bc0044cf18396 0x10f4180841e99e7) (w 0x30e661c841e8603 0x33d61e282e7151d 0x11fc2e98af10921 0x1ff43fc843704ae))) (q (q (w 0x1fc43b987f50fe6 0xf4c3b04af18bd2 0x27243b44cf7901e 0x30e24e4c3d30e9a) (w 0x15442a7823506da 0x95c2e9842108fe 0x27243bb88171026 0x17a436b86f711f6)) (q (w 0x1d941e98812846b 0x1d7c63087149873 0x27262f483d31392 0x8d423f86c50921) (w 0x33dc61c89c9101a 0x16cc2dc85bd15e2 0x33742548ad50aca 0x36c1e3828719d2))))))))) (q (q (q (q (q (q (q (q (w 0xa1c03a80a10182 0x156a11acce70152 0x2b5411a81ef00d6 0x2a4118807519d2) (w 0x84c1e3828719ce 0xa1c054807519d2 0x3174675423599ce 0xa8c0c4827e9393)) (q (w 0x62448482a68313 0x7b40e581b30aee 0x5d437882a68313 0x1bc405f4af191fa) (w 0x335262eccb31226 0x33bc3ad875f0572 0x205a630c5eb07a6 0x31843ff877718b6))) (q (q (w 0x25a42f585e91872 0xd2401482ef0e76 0xaac5b580090066 0x244c1538ab502b2) (w 0x159462e80bd03a6 0x1c466e8c1501a6 0x6240f780db15e2 0x2b5403582310142)) (q (w 0x2a44e4807519d2 0xf1c6738235050e 0x176c48182a6846b 0x7bc06982350b02) (w 0x284118806b0312 0x272403a8ce915aa 0xf1c1438ce70152 0x5d413982a6846b)))) (q (q (q (w 0x7bc02481b29207 0x111428d85e49393 0x8d43984ab5855e 0x19463e42358512) (w 0x8d611a8231014a 0x25f42d283a51715 0x24e42484af18b56 0x272412181ee9717)) (q (w 0x2e845e8855498b7 0x3dc0b04c5d86e6 0xd22675c0fb18c3 0x2432672cc1519ca) (w 0xc3441e490d8556 0x132c4be4cf98556 0x33f615c8ad699f7 0x33fe1e385ab19d1))) (q (q (w 0x1012680c5830561 0x34161558d03855e 0x2b8a340c1410d01 0x940184ae3877e) (w 0x337e66f8ce28063 0x282a5b3c5f516cd 0xd7c61f4a0b8be2 0x271e2f789c699c7)) (q (w 0x2e82503c5f1140d 0x118435d4ba188be 0x2d0e1748b428d77 0x2f8a59fc461167d) (w 0x17bc2b64be385d2 0x7fe14081fe8adb 0x32e24b8c28d12e1 0x180414b4cb98bfa))))) (q (q (q (q (w 0x298622d8a609a0f 0x1ca2588c5fd1621 0xc361472988c2 0x23ae00188ea8d87) (w 0x33ea569c28315a5 0x17dc43a4cfb8172 0x292e2f78a4a90eb 0x262a466c5ef1199)) (q (w 0x17c456e498b8bea 0x70622c81c095bb 0x24721cbc5f9072d 0x117c5ee491d88be) (w 0x34261408b3c97bb 0x313247ac28311e9 0x17e455d4c4d8502 0x33461418cd09577))) (q (q (w 0x1c6257bc46315ed 0x17ec57347198bde 0x1e66144879895cf 0x2e1233cc5fb0cf1) (w 0x8d401e4b858502 0x342e22c8bc0807b 0x2e72536c5fd14d9 0x117c5eb4b9d88b6)) (q (w 0x2e8e1f98ba297af 0x298265cc45d1971 0x17dc5904d0d8c02 0x2b4e2ff8ad29643) (w 0x7024fbc46113ed 0x17d468441c18c02 0x31362fa8c4c9a13 0x33520ecc5ef03b1)))) (q (q (q (w 0x118c5874cd588be 0x1e1e2fe8786961f 0xcf2672c9df19c9 0x18045c2433d8bee) (w 0x18a63008628970b 0x1c7a01ec08d0079 0x4ec28d4d0f84a2 0x344612e898a8a37)) (q (w 0x2fa689c2c91131 0x9bc29d8d1599d6 0x124268bc6f10bbe 0x13e430d4d1988fe) (w 0x347611682a69a37 0x347e00a849b1805 0x2d262f585e91691 0x3486105826f054d))) (q (q (w 0x144c4b08d23817e 0x9c09d81229a4b 0x101456a4d2789d6 0xaac15784d100ea) (w 0x2692694c13b0a3a 0xa9c0e98d29023a 0x36409d80bf0416 0x5840af8ceb01b6)) (q (w 0xdb420f4d2b850e 0x31e46928d2a9a5b 0x29405485410a7e 0xa9a692c34d050e) (w 0xff456a4d2b8416 0x11546528cc49a5f 0x34966928ce688ab 0x22698c2b90925)))))) (q (q (q (q (q (w 0x5840af80d9023a 0x34d6278815e9a67 0x25f269bc06b050d 0x124c3e684a90b66) (w 0x1a6c34788710d76 0x8d42f582b90772 0x30469987d31a4a 0x1f2c08980db0fa2)) (q (w 0x58406c800900ea 0x226c69b828702be 0xd2a692c2810462 0x1f224d4c3471352) (w 0x9c03a89a91a4a 0x57c06d80d90012 0x8c444d8d3702c2 0xd9a692c2870502))) (q (q (w 0x14fc59785a71a06 0x74c4be8d2912be 0xa9c05480bf1a2e 0x34944b081eb00ca) (w 0x474143816101b6 0xa1c03a815f0226 0xd9e63c8287134e 0x340e0d9800501c1)) (q (w 0x26a268bc1c918b6 0x1ac03a8009004e 0x58406c80db02be 0xd9e143836718f2) (w 0x26a63f682b91041 0x2cde2f585e9166d 0x28439886f104fd 0x8c42bb81d30e6e)))) (q (q (q (w 0x2a7a692c2810512 0x23ec5034a9f841a 0x34ce06d8cb09a53 0x339c109873102c2) (w 0xa1c1b382891a4a 0x34945708ce69a4b 0x33e41694d25850e 0x9c3024d3792f2)) (q (w 0x34ee5b480be9a73 0x32ca69ec15f0e61 0x36c06981d313fa 0x2b8463c81611a66) (w 0xd9c6928ce70426 0x17ac49e49fd850e 0x34962778488927b 0x134e2508b3909a5))) (q (q (w 0x33f269fc3670e89 0x35061a98cfd8bd2 0x350e41084ab1069 0xa1c0b080db0e81) (w 0x351e054873e9a8b 0x10a439e4d4999ce 0x57c01389a49a97 0x35241a98739068e)) (q (w 0xd34143816101b2 0xb4a1b3c3670e8a 0x35361a5883d00ea 0x57c4d28d4f804e) (w 0xa1c0b080db01b2 0x24f615c893c9aa3 0x5c26a9c4ab0e81 0x166c09980ed0386))))) (q (q (q (q (w 0x259c42a852f0a52 0x11c455d86b70d6a 0x8d414485eb0bd2 0x1fc20b8c4ab0502) (w 0x5c43a44abb80ea 0xa1c4fe8abb1a8a 0x34fc1b38ce70152 0x1fac67e881482e3)) (q (w 0xa1c06d8235103e 0x1fa42a383b49577 0x255c43284910572 0x210c47785eb0956) (w 0x1d0435a88550d62 0x8d42f585e908e2 0x1cfc14380db0182 0x5844fe81711576))) (q (q (w 0x2a46a88d3f06ce 0x24f43f0417199ce 0x1fb249ec84b101a 0xae407685030b5e) (w 0x14bc294859b056e 0x17a4255895710ca 0x210c4b388550e82 0x11c435886b70d6a)) (q (w 0x8d42f585e9127a 0x5c469f83670182 0x36c67389fd0152 0x1d2414381611aa2) (w 0x1d4143417193fa 0xa2439881710e76 0x33e31a80ce82e3 0xdba144cb350975)))) (q (q (q (w 0x36400442b7856e 0x10a45c0436790fe 0xc14397873d011a 0x17a403583670142) (w 0x1ce414382350bd6 0xd1c15282ef18f2 0x5c41a98ce70e72 0x31ec39f4503869a)) (q (w 0x18d603583668a53 0x1692281c5031a91 0x69c244493d83a6 0x27f612b89c692af) (w 0x7ba55dc1a703dd 0x2e060d3857b1a66 0x20c2376cc010dd9 0x14ba600c81d0956))) (q (q (w 0x59411a85e90dda 0x1bba376c50302e2 0x5c40b282350bd2 0x315c25346ef8a06) (w 0xa04524873698af 0xa0663c8171050e 0x292600183070c09 0x125269fcaa90315)) (q (w 0x21c4296833909ae 0xee434d89670d1e 0x17ac2f481630182 0x31e40b88165046a) (w 0xca26bc2b90a06 0x3516014841f065a 0x8d426b8cfd101d 0x1e1c3f844d78a06))))))) (q (q (q (q (q (q (w 0xc146a247878ee6 0x34cc26b89e30e72 0x1c4a081630e82 0x5e40ba80bf1702) (w 0x1e1c2de85210502 0x1d467380a90142 0x5942818c79050e 0x31c462b44d782e2)) (q (w 0x169417684cf080a 0x9c0f7818915aa 0x16f424484d702b2 0x1d400380030462) (w 0x2e0405080a900ca 0xa040bc8175017e 0x31e4290817119ce 0x26cc3f54189850e))) (q (q (w 0x12a449f881f19fa 0xacc35b89670a5e 0x1fec40a8ad708e2 0xc03a80a90312) (w 0xa1c11a85eb0bd2 0x140c63c817102ca 0xa04143863519ce 0x18d4143418998f2)) (q (w 0x101226bcc790502 0x33742d283a50152 0x1fc231ac07500ca 0x204c3c3c7ff1742) (w 0x230c05484711a8b 0x14bc37486f311de 0x17ac2f486350952 0x6242818165046a)))) (q (q (q (w 0x5d405f8b8100ea 0x339c140817102f2 0x18d61438c790a42 0xaf4280836f0fbd) (w 0xee44a289a90572 0x1fba280c5eb076a 0x14043b98a3d1532 0x564014896505de)) (q (w 0xb940e5893f03de 0x12a466e85a516d2 0x23bc4b3852f0a5a 0x17a423886b10d6e) (w 0x140c0b282350bd6 0x2e0403a80170312 0xcc16a82870a42 0x2fc05086350556))) (q (q (w 0x5d4140817909ae 0x339c054817118f2 0x25a42548b6889af 0xdcc4b38af30a5e) (w 0x1ddc3f8869b011a 0x135c4098d450ffe 0x59411a85e90152 0x2e0403a81890a06)) (q (w 0x2fc05082870a42 0x5c463c817902ea 0x6263a48ce70502 0x1d1a140c2f3082d) (w 0x11f42a384d78ac6 0xa1c0f680c10922 0x23bc1da836d1086 0x159411a85eb0dd2))))) (q (q (q (q (w 0x36c3a081890dda 0x6246a9828718f2 0x14061438c7901b6 0x17a42808d530a5d) (w 0x36c0c4850302ca 0x1cec1438c7902e2 0x1ff2280c28700ea 0x1fa231ac7f90ace)) (q (w 0x207415c81631a9e 0x353c0b14a3d8012 0x28f42b380091352 0x8d42f586350772) (w 0x1d4038806b18f2 0x6243768501050e 0x59429786e911de 0x18d62f4850302e2))) (q (q (w 0x2a423885b31a89 0x8d42f581a70c6a 0x1ba44778ce700ea 0x59429786f31186) (w 0x7bc2f4850302e2 0xa1c0c486ef03e2 0x5e40ba80bf0a02 0x8d60b88c7919ce)) (q (w 0xd9c5168957017d 0x1634290823509a6 0x339c0bc817500d6 0x7c40f7817118f2) (w 0x140414381890dde 0x122211ac1891aa6 0x2fc516820b1576 0x140411a84d30012)))) (q (q (q (w 0x1c4673817502f2 0x14840c4858d00d6 0x62663c8171050e 0xd1a11ac96d0809) (w 0x128462b82878a6e 0x140e17984e28a03 0x158a2bec57d0ac5 0x5f43a246358aca)) (q (w 0x62463c817119ce 0x6261f28c5482e3 0x572376c8610b35 0x92c48946ef822a) (w 0x255e0b8873490c3 0x279251ec17f04f9 0x10dc62a49e58302 0xbc0a34abb87ca))) (q (q (w 0x2bce0ba8b14805f 0x20aa5c0c39f0b11 0x202263cc82f0ace 0x752673c781085a) (w 0xe7c0ea4d4980ba 0x159c3d74d4f8742 0x2dea6a9c7ad1aa3 0xbac5d64b7b8752)) (q (w 0x12ac2cb4bad899e 0x2ade55b85a69aab 0x26ae50389ab1415 0x355e13481a30491) (w 0x12226acc8c90d05 0x32a40044d5b8b7e 0x17ac2f48a769abb 0x357e1ec8ba094ef)))))) (q (q (q (q (q (w 0x35862bf83a30b4d 0x358e17582e90b55 0x16225e8cbd10aa5 0x2fa6b2c1ad0346) (w 0xdcc57b4d6781ae 0x35a606d81ee95ef 0x1c5e2f78717138d 0x22fe23688bf138d)) (q (w 0x132c4e3cbfd19b9 0x2bd64338af49ad7 0x16946b6cbfb0b55 0x35c611084c71adf) (w 0x14026b9c2210b49 0x25040b089b9004e 0x1406244807101b6 0x322a6bac19903c1))) (q (q (w 0x22645c5a51ae6 0x179c60d4bcb9796 0x32c3cf4c1b8bd6 0x6041534d738fc6) (w 0x54408487349aef 0x185e30b84909af3 0x4240cc808d047d 0x185c3de8779103a)) (q (w 0x18f431f865f0d8e 0x124230bc28b1af2 0x5c423f8d79108e 0x185c3cd87ad0f4e) (w 0x1ccc06587408c2f 0x7ba30bc617108f 0x212424841a5834a 0x1e8c23f81090196)))) (q (q (q (w 0x323c40387b91002 0x17230bc7430c2e 0x1cc2042c1d5010a 0x1a240d246178c2e) (w 0x2bda424c005017e 0x4443f4af788fe 0x59430b88490012 0x12a42d985b10b5e)) (q (w 0x1694264844b097e 0xa9c2f28d7702fe 0x101230bc9130b6a 0x35e6041884980ea) (w 0x2fc6bc81b50109 0x11d42258617000e 0x35842d285a70992 0x5fc2da85af0bca))) (q (q (w 0x1692042cd77054e 0x21615380850a66 0x11fc66486f90aa1 0x12fc5a546178332) (w 0x35dc5bb80848df3 0x1a1c042c2a702fe 0x16942f18a5a8d0f 0x21634380850996)) (q (w 0x20022bbc5770b49 0xbcc3ff45e388fe 0xa2c3cd46878fc2 0x2fb40424d6182e2) (w 0x35de150808497db 0x167c26485a11539 0x35e4152853a9af3 0x33126bbc0851aee))))) (q (q (q (q (w 0xff42d1857f0bc2 0x2a726bccd770a22 0x35e42cf84c90542 0x2146bb851107fa) (w 0x33244f081de953b 0x664145847f0196 0xc541c88b0693c3 0x154416d80ef097a)) (q (w 0x124424a84e30aaa 0x11fc08489e102a2 0x194c36d887111c2 0x6640ef864f0dee) (w 0x212327c28b0196 0x38c0b04b0794e2 0x1a745ce87769aef 0x35d43528655011a))) (q (q (w 0x35da352c17106e6 0x23e42354d779952 0x2a226bcc3d31742 0x35dc3984a1b9436) (w 0x884109853b097e 0x2fb4583817f010a 0xbe092802e9513 0x2643528d790f75)) (q (w 0x1edc32787f2824b 0x193c3a946a58fea 0x20026bbc7610ebe 0x49440187b90c9e) (w 0x1b22092c6a51aee 0x1eb440e86a58196 0xf8c58485088d93 0x105423584df05e2)))) (q (q (q (w 0x1b1435588c30dae 0x11fc046848f0d96 0x1e8c3b587a50ea2 0x264352879b0f52) (w 0x245411f46c59ac2 0x1de40cc808d03c2 0x1b143de87a71002 0xacc362cd610d92)) (q (w 0x20640928109078a 0x4963de87a7103a 0x1b263cd81090f51 0x1a966b086c50d4a) (w 0x1a92362c3c500f1 0xc00386c50566 0x10840a48127005e 0x11441ce838d069a))) (q (q (w 0xe341ce8125064e 0xd341938ccf08a2 0x14fc25484bf0b42 0x16cc2ec853b165e) (w 0x171421085b50b62 0x84c0f8858d0a42 0x49c54e80850446 0x2c1c13985af02fe)) (q (w 0x14ea017ca8917da 0x9cc01785e50b3e 0x2145f68b0702fe 0x17940bf8bce805f) (w 0x207a042ca5b0a76 0x2d2c092c7af0c9e 0x1f1441380bf0416 0x7c424485211062)))))))) (q (q (q (q (q (q (q (w 0x332449b8a8a8447 0x114623f809913c2 0x1a962fc83e510d9 0x1b1604c87bb0ea6) (w 0x2034426895b10d9 0x1a943b249158132 0x1d824adc0991026 0x256c228880f0d4a)) (q (w 0x358404c86c5122a 0x7c42448b4b117a 0x1a9663987310446 0x1dfc3bd84510ef1) (w 0x22f66b08c810852 0x1ee440089e10f45 0x2032544c803100e 0x203c40987a513c2))) (q (q (w 0x2d2c5448c81117a 0x7c424480bf0416 0x17e443748bd8e62 0x204c228880c9513) (w 0x1d42228c7bb101e 0x1d843a9876513c2 0x1a9405088bc93c3 0x209c32787ae8d4b)) (q (w 0x27841f288310f8a 0x49441348bd909a 0x22f454488310f8a 0x3d46b084a108a2) (w 0x1cc4352821f041e 0x2640f884890a42 0x10a40508780824b 0x77c32a88c308d6)))) (q (q (q (w 0x1f143d781710332 0x30d210fc8311012 0x5c4437445182e2 0x1edc6408d7888d7) (w 0x1ee44378c870142 0x17e404c846b0ea6 0x1a9423587c28d4b 0x2640f8821f0bf2)) (q (w 0x114432b862e843f 0x1d4c3b2875102e2 0x1faa235c5f907ca 0x127c5c682b31906) (w 0x22f60018cd88d4b 0x194c34786a501c6 0x1f1441387af08a2 0x33a423588311012))) (q (q (w 0x7c4244821f078e 0xce210fc0c10132 0x2e3415987e10d0e 0x22f40718339893e) (w 0x11ae04c83c719d2 0x57a19cc0990671 0x1fc2352c0030246 0x127c19c82b317ae)) (q (w 0x1a7423586a501c6 0x114432986550d1e 0x203c40987ff0f4a 0x30410c821f0f76) (w 0x324465d8161017e 0x13d40f88489024a 0xa942a0834d0152 0x16c401780850a26))))) (q (q (q (q (w 0x2162d785b30b6a 0xa7c092c5df0a75 0xf942fc8468843f 0x14ec0bf8c908673) (w 0x11a610f80850bba 0x1d443af80cb08a1 0x230c19c87530eca 0x17e431788930cae)) (q (w 0x2643988d610446 0x1142111c1f108ca 0x42406581510ca2 0x1e943dd880f101a) (w 0x24643c78d611026 0x2d2c05f82190446 0x5f40bf834d08d2 0x296c29d853902ca))) (q (q (w 0x87c04284210bba 0x12242da802f03e2 0xa9a042c5af0b62 0x1f7210fc085024a) (w 0x181467f87e91742 0x1284038806500ea 0x105406082ef05e6 0x238434e86ab02a2)) (q (w 0x5c404c86630cca 0xee43fd42238212 0x1a64461846d0bf2 0x544159863f0c86) (w 0x1d4060849f19fe 0x6340f78a9700ca 0x119404c8223047e 0x7ba111c10902e2)))) (q (q (q (w 0x18bc0c68645133e 0x10a43c085f91506 0x5c423280990446 0x357c3a642238212) (w 0x1a6403a80a50ee6 0x1e043bf85f90e4a 0x119404c8223011a 0x30cc317422382e2)) (q (w 0x1de42fc80cb0673 0x119404c87810ed6 0x17e40cc883088d3 0x197c2f6823f126e) (w 0x119404c863d11c2 0x32c40f446b82e2 0x27644ad463d8f5e 0x1b8c0528509122a))) (q (q (w 0x8f402182550c12 0x1b5c17882f50826 0x2ea454186ab0cbe 0x18f42fc889314f2) (w 0x11ac44f81510016 0x2d2c2348429011a 0x26429081090446 0x17143a1817108ca)) (q (w 0x16bc2d88489005e 0x351c398818102ca 0x214050821f02fa 0x16cc39e85b50e6a) (w 0x5c42f885ec8087 0x54400d8c1e810b 0x5c4540401b82aa 0x88e0b58298843f)))))) (q (q (q (q (q (w 0x7ba12ac32f0a3d 0x160449a42f18426 0xdcc615446991aa 0x15c4325870288d7) (w 0x2d320d0c1bd0342 0x20dc3ea451f8aca 0x1a143e9463f9406 0x311c14a46439052)) (q (w 0x17d4435464b8d0a 0x17ec41646518d0a 0x7ec57246538bfe 0x198e5ef84148cab) (w 0x19fa41bc6571151 0x81c683486b885e 0x238612c8ac8917b 0x1a0a48ac8c90e05))) (q (q (w 0x15c2217c433085e 0x17422b8c1c3122a 0xf8453a491591c2 0x21ae219886a9233) (w 0x2aba49bc5451391 0x12d4341495b81ba 0xa260788288896b 0x5440a9800b01a1)) (q (w 0x128467584d281a3 0x267e020837a82a7 0x346303863301a1 0x21b2319c6db09bd) (w 0x10bc43387151682 0x15b414b89190c1a 0x219c33588670d62 0xc96182832493b3)))) (q (q (q (w 0x16924f0c305068d 0x10042d34a5b897e 0x2a0606a8cca94eb 0x2a2e660813b12f9) (w 0x21627b86330109 0x25ea54ecbe90c5d 0x10844ff497b8952 0x28541738538955f)) (q (w 0x175426d84149593 0x2b96577899c89b7 0x2da583c35912e9 0x86c2d34b0990d6) (w 0x71c4894b418af6 0x5c44334ba98392 0x2fa6214825e97bf 0x22822bac3910ae9))) (q (q (w 0x5c44e64bed8992 0x307e335865d139b 0xd1a615c5e10b45 0x184a616c83d185a) (w 0x12f2619c1710852 0x30d6248849505b6 0x41c06480c3031d 0x4244f940c38202)) (q (w 0x5c442d410782e2 0x216e2bf89c4831f 0x15d62a885750aa9 0x183433b87030902) (w 0xb7c25d46078c0e 0x4bc09a852d0a56 0x19de285853e8977 0x15024f9c3c708f5))))) (q (q (q (q (w 0x21ac3184c4786c2 0x2fc0db8abc98e7 0x18b435083e69923 0x150428a8b5287cf) (w 0x42411c45158a7e 0x2d40de85050d43 0x174c18c8395157a 0xb7432e88fb0baa)) (q (w 0x70425b866b0cda 0x94c30081711182 0xfc45340b5884e 0xfe0b8823d0472) (w 0x5820deca6502bd 0x11fc2aa439581b6 0x229e210886c8a0b 0x241c2bb82ed1565))) (q (q (w 0x133c17685a694cb 0x2a9a559cb690b02 0x293c28440fd81fa 0x2a9e18a8508949f) (w 0x138a55ec2ef0689 0x2d4e23f8a790dae 0x332e30686d31869 0x33660e481cd03dd)) (q (w 0x1742683c16b1a11 0x34c4e44a27944e 0x2bc6578853a9ac3 0x1daa42fc85f0fb5) (w 0x109c4044d7783f6 0x1b9c39e4d7b906a 0x19fc18c85d49afb 0x1cc26bfc1f30c62)))) (q (q (q (w 0x3040a78d8182c2 0x109c39e414f82ca 0x36160ae87309b07 0x1dc26c3c0230139) (w 0x4f46604d8984ba 0x9743974d8b8286 0x11b41e887489b1b 0x1cbc21b874a9b1f)) (q (w 0x1eaa6c7cd8f1b23 0x1d126c9c7a7097e 0x12926cac73906a6 0xea46b24d97898e) (w 0x366e48887309b33 0x10126cec5f11021 0x169c2d283a305da 0x36860fc872c9b3f))) (q (q (w 0x109c5e04da38e66 0x369e2138af49b4b 0x1f64dd807d0ea1 0x28264dd8a090ea9) (w 0x1cc26d4c3d30e59 0xa143a74dab9282 0x5ac38f474f8eaa 0x160410e85a69b5b)) (q (w 0x2206440852e9b5f 0x36c639f86010e6d 0x2d2a479c0cb11e5 0x7ec3a44db381e6) (w 0x36de1598bd69b6b 0x36e606582b919a5 0x1cca6ddcd950c25 0xa5c6dec74903f6))))))) (q (q (q (q (q (q (w 0x9c275830a9b7f 0x1f4c35d87d08617 0x1e3a275c7c90f9a 0x1d2a3c7c7cf050a) (w 0x9744174d839b06 0x10c43414dc18efa 0x18043e54431886a 0x1043014dc38fe2)) (q (w 0xd419984150822 0x7c42d54041806e 0x3716300873e8667 0x11b26e3c2530e95) (w 0x9443974dc99b06 0x1f7c04687709b97 0x373e06b89c89b9b 0x2c2a6e8c4bf0b55))) (q (q (w 0x2c2e2e785d30632 0x184c48d83110829 0x2a5a6e9c42514f2 0x92c0a34b7f96fe) (w 0x375e68085a69bab 0x16aa6ecc57f0b4d 0x209a6edc2b10992 0x5ac32a49c39386)) (q (w 0x17fc6d64ddd8bf6 0x377e6b285a69b5b 0x18626f0c199043d 0xbcc3bd40018002) (w 0x34c26f1c7710c33 0x2b142d54d318196 0x1f9427b87e6958b 0x35de6bb87809bcb)))) (q (q (q (w 0x379e3cf81fb0fd5 0x37a60cc83730aa9 0x1d1a6f5c6011a1d 0x50c4be4ded8b5e) (w 0x109c4014def8a76 0x15ec52d4df19052 0x23c04886089be7 0xed415b83b8811f)) (q (w 0x1826214876e856f 0x2b3a6dbc3c71b6d 0x50c29d4df58a22 0x37e60658d189bef) (w 0x37ee3e28109104d 0x1cba6fecdcd0f69 0x20ba6ffc74b14f6 0x208a700c5fd0be6))) (q (q (w 0x14fa701c7c10212 0x17f43a246678cce 0x381e0bf82a69c0b 0x38263ab83e50fd5) (w 0x11b2705c3e50f89 0x8345f2485390a6 0x352e6a5872e9c1b 0x20d2707c4091b91)) (q (w 0x1d4a708c76907ca 0x10dc3c04e0b9c16 0x1dc421b87ec9c27 0x20bc21b877c9c2b) (w 0x214c2138e109c2f 0x1da41e987fc9c33 0x384e70988349c37 0x1d2a70cce191c1d))))) (q (q (q (q (w 0x2d144e34d7d9afa 0x83c05d80f301f6 0x38761e9875e968b 0x201a70fccd91391) (w 0x1dd44058805033e 0x160c202419f9012 0x388e2dd87469c43 0xc5c42a83990ae5)) (q (w 0x1c94255887506ae 0x20aa18bca8910da 0x15ce41788051b4a 0x214a6d2c35310dd) (w 0x37dc1534e259b06 0xf0c2534df782fe 0xc9c2274e2783d6 0x38ae016809c9c53))) (q (q (w 0x20aa716c1090671 0x20a2717c82f1496 0x236a718c7c70212 0x21dc56682c7064a) (w 0xb245c68bcd10f2 0x2ec6e742c789a6 0x373e2b385d0864b 0x2dfe1098a3d16fd)) (q (w 0x2d8a717ce2f1059 0x271c26782ad05da 0x2d8e1098a970346 0x1d043a28c8d10c9) (w 0x219c3838e338e92 0x83c05d8d6a9c6b 0x38de6ab80be9ad7 0xb24566839f1649)))) (q (q (q (w 0x381e1398e069c73 0x12ac37ac8670de9 0x2a5c07982a69c77 0xb2443e4e3d83de) (w 0x320664087b89c7f 0x2dfa720c4c312f9 0xf045214e439ad6 0x12fc66e4a438026)) (q (w 0x391e1e8873a9c8b 0x39265ff81d315c1 0x1cea725ccb31391 0x393643386b11b1e) (w 0x2722440c4ab1101 0x30ba681ca971a06 0x208440e88190ace 0xf1c4534c2f9036))) (q (q (w 0x393e27b8722914f 0x394606b80fb0941 0x391e2c68e471c69 0x26fa726c0751c99) (w 0xf0420249bf8172 0x2fbc5c38e53874a 0x39562448e4514b6 0x395e708843718e9)) (q (w 0x219c3588dff10a6 0x1d8c1e987f69cb3 0x397650388049cb7 0x1eda72fccf70fe9) (w 0x3962730c75307a6 0x95c57a4e5992ae 0x1dca57ac4670e5e 0x10dc731c74d07a6)))))) (q (q (q (q (q (w 0x169c2b28af50c26 0x37fc1e38e1b1cc2 0x28472680a100ea 0x39242d24af592ae) (w 0x159c43a4e4d938e 0x2bd60528af49ccb 0x84405082131cb1 0x159c55d4af595ea)) (q (w 0x1f1c3e187c50eda 0x395255dc1710ea6 0x390e1098e430b7e 0x1cf43a38bc10e75) (w 0x25a40528e4319d2 0x2bd42dd85c10142 0x2f0603a814908ca 0x2efa0a2c14504a9))) (q (q (w 0x52431f42558b5e 0x8ee0b8823a8c7f 0x8fa11ec1710479 0x5c411c423f82e2) (w 0x1c4e0b887128473 0x320a44fc171113d 0x11645f44bbf88c2 0x320e05d8d7097d3)) (q (w 0x2462447c5ff111d 0x17dc65e445d88ba 0x32f60178d6a9233 0x198a25bc171096d) (w 0x5c4325466382e2 0x2fb61568bec8c97 0x3772479c28b11e5 0x5c45414d6b8516)))) (q (q (q (w 0x218e2fc88629507 0x19526b8c45b1af1 0x2cc25d46558506 0x12ee2f98da68167) (w 0x36e254ec1711539 0x84c4e34d7988c6 0x2c0e0b88b02938f 0x21b2687c1711a1d)) (q (w 0x116c6c74da78be6 0x106230804088b7 0x35d215bc45f056d 0xa144474d7582e2) (w 0x11762fc845c911f 0x1a82230c461198d 0xba45b546a182e2 0x1946129865096d7))) (q (q (w 0x195222fc45f18b9 0x17c44a146558bf6 0x116622c84ba9287 0x35fa25dc28b1af1) (w 0xab465a4c5d8bea 0x15ce2b987f6996b 0x11b435a88551c65 0xdcc3a34cc799d2)) (q (w 0x11944b48cc69af3 0x3dc62d8ae0998f 0x39345b180bb168a 0x16ec05280a1198e) (w 0x2bd42e081491782 0x98c6b38c5a968b 0x7b41244b6384ca 0x6142698137198f))))) (q (q (q (q (w 0x12245b182a71ca2 0x1d0a5b1c5bf0b76 0x35fe2958d6789ee 0x1d2c35b89670ae6) (w 0x359c2e7457388da 0x15946bf86eb11f6 0xf1c70d8e5b15aa 0x16fc2dd80a50ae6)) (q (w 0x2bd42e089691782 0x2b822b9c4650142 0x59458a86eb97f2 0x16fc2448aa90ae6) (w 0x2d145b18e4d0952 0x5245e08af50b76 0x2c564b683488ae7 0x1d1c3a48b210e85))) (q (q (w 0x31e45104b458e96 0x2d143b1882d0fee 0x1acc35a88fb10aa 0x16fc2e089691b92) (w 0x15cc0f8821319d2 0x119405080a50b76 0x15ce03a8bc115ea 0x15ca57acd4b10d9)) (q (w 0x2343244b458b6a 0x16cc4ab8af48c93 0x1ac44778ba096c7 0x1ee46408a771783) (w 0x1edc3e187c50ea6 0x29de2328ce902e2 0x11940528ce916c5 0x2fe62b98b450142)))) (q (q (q (w 0x15ca57ac5b315e9 0x2d8e0508b4516c6 0x32c407985db15c1 0x84c05d83251392) (w 0x38b472f4d67805e 0x5945b18e6102e2 0x30405f8273054e 0x29410984651392)) (q (w 0x15cc5a28bf91ace 0x9bc5ff8d2a84e7 0x2d142d88272968b 0x15cc5fc802f0292) (w 0x1dea139c5730b5e 0x1cf4083821f011a 0x9ce03a82728ae7 0x351a5a2c4f7101d))) (q (q (w 0xae43da4b6384e6 0x359e21f847a97f3 0x1eda6bfc47f08bd 0x5c456f4cd799ae) (w 0x36e604687829b1f 0x1f141b98d8f04bd 0x1e0441a880919ce 0x363e1cd841e99cf)) (q (w 0x350e37a8a4b1a85 0x372605d80fb138d 0xee45d082b91001 0x38b62da89569bbb) (w 0x1d82719c4f71231 0x2002721c7f507b2 0x1cc2726c779011a 0x9040ad4e5582f2)))))))))) (q (q (q (q (q (q (w 0x1cc406989c903de 0x2d8c72a82a70176 0x28413f4241841e 0x395608c89a684ff) (w 0x331e72a8cc702c5 0x5c46638a770f75 0x33a471a80a50142 0x4440af4a77814a)) (q (w 0x2d8c53b8730998f 0x39662e0873494ef 0x1ba47194e6782e2 0x205c408880f101a) (w 0x39640b88e4710ce 0x1d24153816514ee 0x33a47338e349c67 0x84653b8e330422))) (q (q (w 0x84453bc0db09a5 0x2d8c39882410912 0x2044732880c8423 0x255c72388171026) (w 0xf443dd4e3399d2 0x31443bb4e598f6e 0x1fc440987ff0f76 0x2ac628ce47102e)) (q (w 0x1d242de89571c66 0x2502719c2110b7e 0x38cc06d84d309de 0x9045b187310422) (w 0x1bd46a18c008423 0x1fcc1ec875e9803 0x84605482109a87 0x1db41e884f71691)))) (q (q (q (w 0x1edc3e387c10f76 0x165a719c1710f7e 0x10e443a88419082 0x212c38b856709ee) (w 0x204c4088777101e 0x1c546178e47102e 0x38cc43386e90e0e 0x1d241258c0504e2)) (q (w 0xf442b38b368873 0x1f1c3e187bb0eda 0x92c0b88c050f6e 0x21d42de8c5090eb) (w 0x16f4673487584e2 0x21d413887fb1062 0x316a138c4390b7e 0x9c421cc0db19b2))) (q (q (w 0xa841208b630e62 0xe5439842118422 0x84605482108483 0x257c05f813b02bd) (w 0x2794489817d0416 0x9c61088b630e62 0x5823fdc9130e61 0x9c439880db02fa)) (q (w 0x3012138c21116c6 0x9c45b1873112c2 0x1eec5a4876c90eb 0x204a4f2c1710f8e) (w 0x37fc38a88171b9e 0x191a59bc4f510ce 0x2cdc40a88351c26 0x257c27a89e509ea))))) (q (q (q (q (w 0x270467482a30496 0x84413882a110ea 0x2d8c39884390142 0x2a405282710542) (w 0x9c66008e2e8423 0x16e44b4886d0e7d 0x8442dd8ce912ae 0x84605280a90142)) (q (w 0xa8640b83d10ff9 0x260a21cccdb1305 0x1eea323c97d18c2 0x842376c7c50dda) (w 0x15ac30d421180ea 0xc6c2e888850732 0x2a43dd487584ae 0x2cde63a877693cb))) (q (q (w 0xb1a5a4c0bb1ac1 0xb1e5c68c0d01ee 0xe525b1c20f0649 0x11fc3a14c0182f2) (w 0x27f621689fc985f 0x10ec21e84c10561 0x83c4df44c18b7a 0x83c5a449bf8176)) (q (w 0x316e2da821098a3 0x1cfa576caed152d 0x294674895715ea 0x316c10880a10152) (w 0x2bd607f82388423 0x2fa62dce590f89 0x10a44044c5198a2 0x84603a821099b7)))) (q (q (q (w 0x10a465c88cf08c1 0x16bc6284ce7811a 0x3586069816098a3 0x1c1c3b284ab08e5) (w 0xf944268e1110a2 0x38d2138c27110ce 0x1f5a239c46519d2 0x11ca6e7c7db1cca)) (q (w 0x1f52239c211190a 0x9226e7c7d11b9e 0x58c0c581ed04d6 0x2c408c895d13be) (w 0x11cc23282110012 0x159c432447380d6 0x1d8c3b4875f0eca 0x11cc4ab48658e0e))) (q (q (w 0x219c103886488e7 0x373c2328ce904e2 0x8442328ce908e6 0x1ee2239c5bb04e3) (w 0x12ac37684270b72 0x1f043de8753040e 0x11940b887b30f8e 0x16e46c146ed8422)) (q (w 0x9c423986ed10da 0x9c603a846519d2 0x32bc1a3814112d5 0x11ce08e830702be) (w 0x1f343ad82071c75 0x19413846ed9002 0x2384318871e84e3 0x2196436842f10d6)))))) (q (q (q (w 0x1a43aa44b18962 0x25ae1e883e50f96 0x373e4ab85b504e1 0xa626ffc2070e59) (w 0xd243f1463b8c76 0xee45d082b3062e 0x2a246d2869d069a 0x16cc37643179126)) (q (w 0x33a439d85c5062e 0x1194108807500ca 0x1f32138cdcf04e2 0xa043e443178c12) (w 0x1d12140c7d30f9a 0x93c455427184e2 0x81c45e81ff0dea 0x1d22304c8670cd6))) (q (q (w 0x6e46ac427184e2 0x374c10f8357071e 0x30cc5f4829710da 0x9442148deb011a) (w 0x224c35588670cd6 0x19405841b982e2 0xe3e2328211043f 0x272376c89717ad)) (q (w 0x16d470743ad875a 0x22f663388670d62 0x25746ab89df1955 0x27c67488bd0232) (w 0x9c41088737071e 0xae43f4438f88ca 0x1d41c7873c917b 0x71f))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,148985033605126),(13,50179614501320403205255507223513284614),(23,139104932995265),(24,13624508557),(30,7160007531152248088733600763568157),(31,6368958884011645846577117779017768),(32,963221926042033300959301853199),(33,139104396050625),(39,47189460052425859839010432891090083866),(59,14429905034),(62,1116992773347090489),(66,37783101309056862575353898),(71,1824007880823758854),(76,1835103),(89,911232676960712175905661231149),(90,20771621605575931173666984884758249519),(91,222104838832168),(97,2176963526717933445159),(103,14462490573459618586630),(104,50180425800181033961131493015947657256),(117,891425031574052344718489616454),(126,1040455771153162409),(131,38689574254271261716135983),(133,32340684347767820887670790),(134,17531121683048928624328710),(135,32038452901873012317683722),(146,1139543212446687408),(152,4612231007314721095705),(162,138554573168781),(167,3288653839),(169,9150666051479267565734),(184,516155),(185,4132304886632685076520),(195,131954281685166),(196,36574286124867378768969753),(199,18136064262251954405949466),(207,480520577804869152488502464714038332555327),(208,36272091640008663909163026),(210,828762948898177171),(220,316946805790553202345128714269),(222,810744701695361163),(224,37782510941179012280967216),(236,309521584070576447955929595929),(255,11806492703664504217625),(264,1116998822741934174),(271,123158188712092),(273,96718788444595699803717679),(274,1121523315305160857),(276,1116998273120780440),(278,1116994424628682904),(282,72543814295621553272455320),(283,7505387856700126030729720984199195),(284,1414163272303001642),(285,1414163272303001626),(286,1414163272302936090),(287,1414162721943142426),(288,127005875372078),(298,133606837706953),(303,104575551798932480008347677),(304,7895990143215137570841),(312,614090803521052000414520320094),(313,7121267441558950232111),(317,1135012671898730652),(318,9187347846252058771629),(319,9298028311794029068460),(320,7018293144695921616952871096942618),(323,1085495617194115249),(324,36271648864101102483046444),(334,2596457950851484368180362550378544),(336,9298167937122211668057),(340,220457719136328),(347,846782120068758970748452814854),(351,59485062437019035034756677438475403335),(352,6775131975356348764950071230414920),(355,74962330121229603585056975),(360,4908912642396202648349303235002568),(376,1121502422369714342),(379,32039633624114613744893962),(380,55497418992198156086805039802011418694),(384,1013430326776144011),(389,130305953980587),(395,8043645193034236928064),(397,114852675792881974466011165),(402,8929264565456276480169),(409,136904768684089),(412,38689094494803559316799526),(414,61147003124512628533347499552801423432),(435,828762948495360138),(436,131955691233486),(439,27506272503542194532073478),(442,123709622419609),(444,916177787583101432530488442964),(445,34457559077345613054541842),(455,41210733363339613106842715508192321630),(458,127005875372207),(459,299610809426589934044477620249),(470,9039895505146307911820),(485,1824024375511933004),(490,111228887008355488753393767),(499,36271058496239748084465688),(508,132502963167313),(510,136904298930380),(511,132505110650929),(513,136903761952921),(535,1837537373954220104),(536,1837521980522823709),(540,623996742093032377855321178280),(544,9187577545776375971992),(545,121510733349021),(549,139103053611165),(552,11437499272096421175334),(553,1135030266232520860),(554,343044673616602386927390417769985681703068),(556,4612208489316584243260),(557,106394770402078995073736791),(558,1585333595798102089),(559,4243192539750364536882),(560,12765628834750780792858),(564,1103505066894467201),(565,111829918476942290041921591),(569,76171182131349388753494155),(600,11693407059936245306083095937974575253203506815016),(601,13208413748962376736809),(602,15053088161831360036940),(603,37782510941183410327478320),(604,7627077366491404415415201427030088),(605,316947410622438421332469669935),(608,9298244507668504617179),(617,9150666051479267508390),(619,1099002567986659442),(621,517286689427102108695301729244003095109658),(629,6774904233079321815671431823491136),(640,599235825428872510129172832431),(641,13355924648408021327914),(642,13651108587333000773682),(650,9187564032779745624237),(653,1080994218401956011),(655,136901546647641),(659,2596448044912654372142095438168120),(660,786496),(670,1085495067505197165),(685,134702658117778),(694,11806479223652350410805),(695,1747432393037717551),(696,297140974715081595626671513649),(697,4746623636264449059828274559336495),(698,921139219441970303187357696050),(699,1139547611231748280),(702,8966135550450710519986),(709,1135043461982617785),(713,911162559004888571988586995760),(726,9187577554574884929689),(753,8486484121854260568154),(758,233105055793214),(769,213856219643910),(770,1035945575932575878),(771,61479310120983581885907971940762877992),(772,1427412406487327687496275171505458112734126105),(773,224851335921670),(774,224853617901608),(775,3449143),(776,316946806048744554688426737712),(777,4722803383716721328190),(778,3547451),(779,287236849716500806075570118703),(780,8633778838071021232156),(781,3099395317540793450536),(783,3186971),(784,3416349),(785,3514653),(786,3547421),(787,216057524879400),(788,41377110001486067257503549450413916220),(789,220455571390504),(790,216059672625224),(791,237503102304318),(792,1819489987075645487),(793,1914089222441812010),(794,1094498968359288949),(795,8892339547163059257496),(796,6936818044912748806290),(797,316932297389292595607324934182),(798,9150620988537844391975),(799,131954280636463),(800,38689094494803009225408526),(801,792357796103220073476047437872),(802,3547439),(803,623996742093032377854448754860),(804,38689205305894383349358621),(805,792357796324009019919118565424),(806,2892087),(807,2434173912501107104681488659439663),(808,37782916774043986778587184),(809,136355549028417),(810,544987236320862256),(811,3547447),(812,36269877760486248263516184),(813,3350841),(814,3383611),(815,3416379),(817,232760536037143348928926007322),(819,1032514838219277169248369868860),(820,136355079839911),(826,3547457),(827,1139543212648169648),(828,7626978365443625745080110658600985),(829,3187015),(830,218258695880776),(831,222656742391880),(832,130307833077937),(833,224306009833544),(834,11806479192865622130736),(835,8265123242997524987979),(836,9187564044322335940742),(837,3383631),(838,2353044272575195520487022754652223),(839,3481935),(840,3514703),(841,3187027),(842,2810177),(844,3449175),(846,3514711),(848,11585037196439035723823),(849,3383643),(850,8633913992795529773191),(853,3514715),(855,1135009371148263485),(860,7121294495597676847276),(861,100949254004974105169363023),(863,64685206127272410331078795),(865,64987400589598832329089163),(866,67706708771828323725066298),(867,3449191),(868,8633913996085943459883),(870,117659959230603),(874,3383659),(875,3416427),(877,3481963),(883,563003285842886718),(885,75262753556496865457176744),(886,103370832354893808502767703),(887,1058442681200779430),(888,12685009069),(890,38690090808160015501213752),(891,3416435),(892,75264524642109965081100456),(896,205064556347464),(898,623996742093032377856596467912),(900,316950433453554850310979813432),(901,132502896615594),(902,127008023109834),(904,623996742093032377856596476104),(905,11585118278274758623261),(907,37783396492988639789695036),(908,2535600817008984084450777093382206),(911,4722789856972907184176),(912,3383667),(913,38690238436163497690366014),(914,230906032537662),(915,96718788228421268221132829),(916,316947410474810426097557692478),(917,1085489020191482032),(935,864786796167815192),(963,103371422700298190545748056),(964,105565331505215),(967,1008911881324986431),(972,1072111691360620170398830813226),(1021,1085473625686343726),(1051,15975425339125202829350),(1052,100949475365906288218857546),(1053,14832836817),(1054,13893189833),(1055,118761685925959),(1056,4237653433547751752397817062144158583019479124),(1057,3383655),(1058,136905573990457),(1059,126456051392551),(1060,8265118742702674337944),(1061,9150621011627119288416),(1062,9150621011629736509529),(1063,4612109392530649776157),(1064,9150666047626010296409),(1065,106394622395765445926568028),(1066,3449209),(1067,3088705),(1068,316949224343213728106862280752),(1069,9335174032310597722319),(1070,3383599),(1071,76170370280882236046180414),(1072,1085473625417834557),(1073,36574286124868479958515768),(1074,174245343018581123484384259041466763305000),(1075,227057741840446),(1076,38690090862203211029659704),(1077,1824026575072108616),(1078,4722803383716721393726),(1079,4722803383716452892734),(1080,3481959),(1081,1914086473058533414),(1082,34714700495735221733825297156590293775344506044445),(1083,1117024664621293736),(1084,9150666051479267770566),(1085,119311240405195),(1086,119311240388806),(1087,101167352037514),(1088,316949224232528776009104212016),(1089,954876934080757899),(1090,1630361895557636173),(1091,37480722275684918531293224),(1092,129205167055014),(1093,91277699689437103546294314),(1094,13613976375965979590694),(1095,1441214007528063023),(1096,8855419025868775497821),(1097,235304079048766),(1098,8855139778499468304443),(1099,13960339527),(1100,1035927981598785670),(1101,105565599940671),(1102,102266795728959),(1103,11142315338119512449038),(1104,1085495068646342832),(1105,113812808974422),(1106,8043712770668483002454),(1107,8154438232074015719486),(1108,11437526296992653131814),(1109,36573880323514957748928556),(1110,1085481323408703627),(1111,176480206962750),(1112,132506722082992),(1113,837771247731761298),(1114,2629947),(1115,1044962122311065775),(1116,559606930624056423382736355374),(1117,1121523864993988761),(1118,8929151935877737013319),(1119,2596457950851484390714305753579580),(1120,11806492703664571375664),(1121,3514721),(1122,981904030141407378),(1123,1013431426891849928),(1124,1842034374364004401),(1125,9187577559523492823249),(1126,309521584070549411514892550173),(1127,2892123),(1128,2842939),(1129,1008911882130563130),(1130,138553499058305),(1131,1008926176184377434),(1132,316950433268988321034756644893),(1133,1040449725382910154),(1134,139103322218696),(1135,119861130412127),(1136,1842040971433844776),(1137,1013426478418354376),(1138,3383607),(1139,36574286084320138648584248),(1140,2629943),(1141,7933036814229268979851),(1142,2810167),(1143,3383639),(1144,316949224343168704206558650393),(1145,38689426680315922522431502),(1146,4722659247085215596569),(1147,9150593984536427307062),(1148,2892119),(1149,3416445),(1150,9187573042176412975271),(1151,9150593972441799458873),(1152,1013431426891743432),(1153,1139516820946280621),(1154,213310893555784),(1155,1139547611231617208),(1156,106114953126063),(1157,8486511180284925698087),(1158,1135039612953682121),(1159,8523413684433464967302),(1160,842269349062525062),(1161,1085473625686343855),(1162,1012749804811233951241069928488),(1163,986402131471908998),(1164,13577348635934797389872),(1165,3416411),(1166,27506309415048039130251290),(1167,136352327803005),(1168,76473745672688418151997656),(1169,9335174030110500782264),(1170,1117010363989803073),(1171,9298172437973059895374),(1172,1116990023025008686),(1173,9298028305192797995054),(1174,1139547611231748312),(1175,136352327802993),(1176,9187528005075795230806),(1177,138555109933185),(1178,136354475802753),(1179,6863017558368784269427),(1180,2941271),(1181,1544791853705510950),(1182,1121523863249158325),(1183,1044962120432017583),(1184,127005875364010),(1185,37783101309054662612598832),(1186,8929260079443331440723),(1187,1134992872366907451),(1188,8486340029205837258813),(1189,102816082608267),(1190,8929206021953145167936),(1191,864793938631483456),(1192,9298212941231439749181),(1193,8892344067255361183910),(1194,1058451471387484224),(1195,1523775),(1196,8634085096041432768608),(1197,1040455772629491847),(1198,102816149790859),(1199,9150670557827942449320),(1200,106115154436265),(1201,132505715417264),(1202,1080987070435549382),(1203,3481969),(1204,1135030266030686301),(1205,7084373949563240390720),(1206,131956429463761),(1207,309521584070648513799190675530),(1208,67707852753721205614714937),(1209,9150666050929376960608),(1210,120410483581133),(1211,3449203),(1212,1053962173465280650),(1213,132502963200105),(1214,9298244509318241452204),(1215,76171219020309195453202601),(1216,76473708761179823231574216),(1217,623996742093032377854448730280),(1218,864792845160399020),(1219,1121528813870399654),(1220,14056995480657270898744),(1221,37783211921949166332772408),(1222,8486484158686758821927),(1223,13688060625574446301264),(1224,7084387452663326171179),(1225,5050894460773731803735195015110694),(1226,14429536390),(1227,1761418),(1228,98967926169768),(1229,284754923422195783419971215386),(1230,132506252378321),(1231,34457559077345613054541851),(1232,9150670554525783621741),(1233,91277847263391892178780174),(1234,12282052742),(1235,1499274),(1236,9298194954321929101383),(1237,37783101309053563100954672),(1238,1121523865128444088),(1239,13960339591),(1240,13651153631026661179442),(1241,8486488679886424727686),(1242,1053944579265749130),(1243,1085466478122492076),(1244,1053944579131490442),(1245,1116976274834137143),(1246,37782437037097581654917146),(1247,76171218835662160956563612),(1248,76171218835662161023672476),(1249,9150639005139001606187),(1250,132505379938511),(1251,76171514204269011489185972),(1252,8929061902373466046630),(1253,13208332681418425950255),(1254,11585073225236054728730),(1255,1117015859333111863),(1256,129207314800838),(1257,96718788480624496822640688),(1258,113643491664804369251631160),(1259,1035925232752582790),(1260,174245343505366383425907045336826421542952),(1261,1117027414004408500),(1262,34760122488061008650936345),(1263,11745444009),(1264,120410483581067),(1265,1103514963975757970),(1266,106115355115578),(1267,1103514961828012178),(1268,1139543212782157992),(1269,10268786822),(1270,1253514),(1271,13355960682153647882282),(1272,1670894292203814954),(1273,123709823778905),(1274,132506722107501),(1275,38689574245281106435366974),(1276,1843224),(1277,9298248997517256466510),(1278,114852565094406981922807837),(1279,1085491220020134095),(1280,14630510679),(1281,131945757810735),(1282,131953072807985),(1283,14020088508102268911676),(1284,1116998270905163831),(1285,13577366650333239574576),(1286,9187564045425740357849),(1287,7084252354570109820987),(1288,121510599155912),(1289,1080969475833340072),(1290,9150670557827942711496),(1291,134704738697416),(1292,123709622509772),(1293,8154433776310325674119),(1294,9298280542513307254996),(1295,123709890977992),(1296,113643749955257344492765209),(1297,8634112159971199967296),(1298,7084382990303170535576),(1299,940909693458729988911014944828),(1300,9187577558973267247304),(1301,75264487681049131083939979),(1302,129204361674891),(1303,1914089222441615402),(1304,123709286916303),(1305,1085491219147604039),(1306,14631419999),(1307,14362984543),(1308,1053959974374162527),(1309,1080981572138434655),(1310,9187564022332975931565),(1311,940872212958198064136441004061),(1312,138551351058529),(1313,14564311239),(1314,136905573990569),(1315,3505174138220519489561),(1316,1058472370632253579),(1317,37783396492988639521259576),(1318,38689094629935189986885658),(1319,37480832969660159670714408),(1320,4612122917624525439038),(1321,127007620407462),(1322,11806479192865823457309),(1323,8855450586257519452366),(1324,1135037413930541228),(1325,1121530463808970936),(1326,13356005721448725102666),(1327,1121528813870252208),(1328,4722803379867625242649),(1329,9298244509318241820880),(1330,76473745663680668939780273),(1331,8523206506205483950226),(1332,8892375597952793968813),(1333,1044962122311000233),(1334,13577312604388663763017),(1335,1544768760807088178),(1336,136902151184556),(1337,1085494518957400233),(1338,1121530462734844057),(1339,74962256293718160435437736),(1340,228707009282110),(1341,38690238350587407786033181),(1342,9298244509318241714380),(1343,15200693646216236204092),(1344,1121523315976298665),(1345,4722789853673566847002),(1346,1058459725509836934),(1347,4722789855323237048370),(1348,4464548966684519170110),(1349,623997044324487282614945054891),(1350,132506252337354),(1351,8486475169637500305608),(1352,118211594469465),(1353,75264635363109005894017224),(1354,1121520017039089872),(1355,8486331036855090659496),(1356,29319808793404828972982298),(1357,130307229155533),(1358,4722789854223926640666),(1359,136901614297260),(1360,13208413754460270772294),(1361,3579082729849721864255),(1362,1121523315976634537),(1363,13429788193594314154028),(1364,1121523315976364201),(1365,1121498023584923801),(1366,8560329705974331457736),(1367,1085491219751624797),(1368,1121530463808970968),(1369,626472924366146514227314466984),(1370,626471413208890032881357258924),(1371,940909693458982192140555878460),(1372,38689205310397983312445510),(1373,5111781311526581473576653576200248),(1374,114363102445643),(1375,75264118786712700272099528),(1376,1121528814004240556),(1377,1121530461929537689),(1378,108208048306936699987705926),(1379,1085473625149415592),(1380,9150670557827942711495),(1381,12013617286),(1382,1040450275608510671),(1383,1121528814205984976),(1384,36574286084320138648584217),(1385,11806425149669825175577),(1386,1121530462130938039),(1387,4722803380417850900550),(1388,316950432973840415854866948125),(1389,9187573055923462799573),(1390,37783101295536166142435376),(1391,190773858123838),(1392,1121502422705299632),(1393,14631510227),(1394,9187573055923462873297),(1395,596758433233301074223645048888),(1396,76171514199766513923891408),(1397,42041886283447707422973804683059404974),(1398,8486331036855090684078),(1399,9187573055923462873301),(1400,76171514199765411257778348),(1401,869297544769167533),(1402,1414224295265525810),(1403,284758551638698843234070356047),(1404,4722789856972907184184),(1405,8486466158589753491590),(1406,8486466158589753491595),(1407,4746653365566915466453483746058440),(1408,579425459663930110651060027592),(1409,63145348290971402350547985950191345693),(1410,1666466560019808338),(1411,123709756661965),(1412,37782510950181812616658984),(1413,63140926257732844179407098236942032968),(1414,33853797224871843798024232),(1415,284758853980834210783664201807),(1416,111225787599529900205940815),(1417,37783101309060161110409278),(1418,1080987070167113926),(1419,103916265373864),(1420,75264524642109967228846280),(1421,136903694680181),(1422,136903694131257),(1423,128457260727661745998151750),(1424,114852565094406983399596124),(1425,118761684885575),(1426,8929206035155875692742),(1427,1085494518957547718),(1428,1085494518957662409),(1429,1121523315976626377),(1430,132506990485703),(1431,132506990485680),(1432,1094475326778867880),(1433,14161100934),(1434,198465338834984),(1435,9150593952648576835612),(1436,127008761258150),(1437,15200693613227263066160),(1438,38690238337060664240463920),(1439,103367400792108542938767439),(1440,1121529912375124149),(1441,1089990971021205705),(1442,8634085101539662078048),(1443,136904768422005),(1444,8929061902373466005673),(1445,8560329705972183711912),(1446,136905573728345),(1447,136905572950073),(1448,136905574121529),(1449,316947410622438425180424880170),(1450,136903762043084),(1451,1121523315976560841),(1452,8560329705974532849870),(1453,9298280542513307295960),(1454,76171514204273961841959128),(1455,9298280542513911234761),(1456,8892389116998885998797),(1457,8929264569304701395113),(1458,96718788498638895332155448),(1459,1441220604597854256),(1460,1139547610493149365),(1461,1135044011537080521),(1462,38689906390261073732845630),(1463,1612416766616059942),(1464,1121529912375042229),(1465,1121523865061089449),(1466,9335174030111171870889),(1467,1139547611365474472),(1468,1121520016703463627),(1469,5111783788315420822729688700616904),(1470,842273747645841542),(1471,616566985831122729758635704488),(1472,1135041812513841332),(1473,119311374598343),(1474,5050916748228279694519476251271227),(1475,9298244509318174679241),(1476,9187573052624927908041),(1477,1544791853705740326),(1478,1044962122311327951),(1479,1121515068766748853),(1480,118211460325511),(1481,9335174029561080512725),(1482,1842071214915747880),(1483,134704336044232),(1484,921139219441970303187357958226),(1485,1139547611365736648),(1486,1540284404713799705),(1487,1121523865060548665),(1488,1540294300586934359),(1489,9187568539678377894089),(1490,1085496716772638891),(1491,1612398074985767010),(1492,1085473625216540847),(1493,63140926257734053179022696360545189960),(1494,8855486620551492485288),(1495,129206576603275),(1496,9298244509318241714379),(1497,9187564043225576104141),(1498,76171514199766512648708300),(1499,129206576603341),(1500,1085495067505270953),(1501,127008023118031),(1502,9335092956520846581959),(1503,12322906976431257542726),(1504,1589833896488009815),(1505,1121515066015031413),(1506,9335174016365196017848),(1507,316947409072727256711395999799),(1508,1089990971155439762),(1509,8523368657784717525126),(1510,9150666051479267909830),(1511,134702590951592),(1512,1544798451580682290),(1513,130306356682952),(1514,1121530463137489065),(1515,12618090910408166268998),(1516,111225898316026437949849648),(1517,309521584070535900716010537016),(1518,3394610784962907553862),(1519,227057741840443),(1520,1053963823470960778),(1521,14564319433),(1522,1139547609419415733),(1523,134705007132872),(1524,12765583798204147130397),(1525,8892375600151817486536),(1526,1121528813467541680),(1527,1121528813870399686),(1528,1121520016837714127),(1529,1121523865061171369),(1530,9187582063123053093072),(1531,106115220611121),(1532,7600896284529714061370),(1533,1135041812513890484),(1534,76171514204269013099806900),(1535,131953543487662),(1536,1040437629077020841),(1537,1049465169229701254),(1538,106115557187752),(1539,1085497266528559277),(1540,94905289007702009469853725),(1541,1040448076048335047),(1542,1040455773166624934),(1543,1896072624640639014),(1544,972895730300936330),(1545,9335169526511208620205),(1546,1049465171377447046),(1547,8620303888645783627377463232553007),(1548,896344759033901351275193958474),(1549,3505174138770610847782),(1550,130304208887976),(1551,11843327642267988451354),(1552,9335174032307376234671),(1553,75264635363109004216041653),(1554,69823804979453883109982342),(1555,31131758528153741401669642),(1556,13651113095330943262802),(1557,9335174027911947329752),(1558,1080987070703984842),(1559,128650578813027),(1560,1878064824006098994),(1561,38689205319406831364694045),(1562,891425031574052344718489354278),(1563,9187491977934487019659),(1564,8929233021562488823895),(1565,1035947225669755014),(1566,13651113095330943262770),(1567,1121528814205796553),(1568,12215238719),(1569,11677458487),(1570,106390195055573523063570461),(1571,1085495068646301872),(1572,13577366650333306880080),(1573,1121530461661241528),(1574,4612109392530448465962),(1575,851283145722814630),(1576,76471679371607895272972460),(1577,132502896615590),(1578,36574286124867380446748728),(1579,8523413693231168536710),(1580,8486466149785069477952),(1581,9150593984536695742522),(1582,4237311744192104740624806865147942091033550895),(1583,127008760971335),(1584,128104917229737),(1585,995415378779332754),(1586,837765749569536138),(1588,12886392895),(1589,1135026963334570077),(1590,100617059385479),(1591,102815948431406),(1592,1080987070167113930),(1593,309514329703889416103032922159),(1594,9150287705671201398812),(1595,9150566928848098377817),(1596,9298249016208954138736),(1597,1843264),(1598,105565600006207),(1599,616567892008974101967443230872),(1600,8265123232005697019962),(1601,9298280542513239957673),(1602,12886327359),(1603,14429921343),(1604,12885418031),(1605,1121530463204679852),(1606,138554706436213),(1607,981884786002575423),(1608,425902152826340190515131678792),(1609,101716906614955),(1610,846779546498138282),(1611,8486321992267675230262),(1612,9187347846252192981163),(1613,846779546430947475),(1614,34760196396652087829258303),(1615,981890284097585215),(1616,1135012671428460607),(1617,12885418039),(1618,1135028616763613340),(1619,127005405601927),(1620,11812593799),(1621,1085466478122492072),(1622,132503232192687),(1623,1062978720112394410),(1624,9187577558973266985127),(1625,623997044361407791257462669479),(1626,123159598211278),(1627,6789226075725338370219),(1628,1585329197751697487),(1629,12416573609),(1630,9187568552321285021865),(1631,1139516821147680944),(1632,1121528814205984944),(1633,436899747295928375),(1634,1085491220020134100),(1635,102816149790893),(1636,13355929156955920621615),(1637,7261399777570449922909246547361830),(1638,1121524415823773900),(1639,9335151509361906786461),(1640,3579091724402445123609),(1641,316947410622438425180156444710),(1642,4243165518152533098566),(1643,9150548933144977547322),(1644,103916131229862),(1645,9150566911255912357917),(1646,1121523865061171383),(1647,1008923974476701785),(1648,1117015863091470423),(1649,1121528814205788361),(1650,70428415458710187276583046),(1651,34156102444244244965580829),(1652,1117015867252736089),(1653,15637799081),(1654,9298212923638247186507),(1655,7896134288640320413774),(1656,1103483076057931942),(1657,118209782038662),(1658,8597218685024632193230),(1659,8634085116382599127127),(1660,1053962173465305226),(1661,9298280541963685331113),(1662,31133418919791602235465791),(1663,8560298174177856389209),(1664,1121531011081502901),(1665,599232499111769452597506064552),(1666,1008925627905581208),(1667,4612194976866689835055),(1668,563001634830377008),(1669,38689869415704834284912727),(1670,3579060207452397510681),(1671,4722789856972705759261),(1672,37783211921949166332739613),(1673,64987400652649227045126278),(1674,128105185665196),(1675,4908912633630383511871285630451880),(1676,13208386729564038815782),(1677,279807396055062014500664606760),(1678,74960522106096258035064984),(1679,128106460790951),(1680,1139516820879220912),(1681,9334921796642242134184),(1682,16242204843),(1683,130305752514731),(1684,15385147569556775731260),(1685,869298094457921712),(1686,120960977551443),(1687,9187577550725185020087),(1688,108202698242195238399959087),(1689,75264635363083714307678375),(1690,129206240805039),(1691,70730646931632093517660294),(1692,8486466158037581258886),(1693,9335174025159879524520),(1694,11812552750),(1695,616566683636709935785243451564),(1696,34155954870290006558761023),(1697,8486466127797655748697),(1698,103372086810108647520862296),(1699,1581152),(1700,4949432886693967323635782427803794),(1701,119857237205085),(1702,1035941727306178694),(1703,7859263338288086687922),(1704,9150404784419448447030),(1705,9150675031733708955702),(1706,113643749955257346237980728),(1707,842273747780321437),(1709,16242204859),(1710,96768768491658),(1711,12618117945200271351833),(1712,100617126535337),(1713,136903225057464),(1714,9298262511619103187123),(1715,1139534415481471184),(1716,1040432681274720431),(1717,4464621024277013389359),(1718,76171514217785310546690228),(1719,9298280542513306992820),(1720,34760196396652087762092057),(1721,8486430115490425069607),(1722,1396179110363332663),(1723,9150404801458388541468),(1724,133047014580307),(1725,9298276025712023183453),(1726,1135026959375073342),(1727,34760565381073157921366066),(1728,11812519982),(1729,138553095626845),(1730,96768433111086),(1731,8117414163180929843339),(1732,7600761188634916823101),(1733,1121528813870096557),(1734,85770296107069),(1735,990912329109119178),(1736,138548934877277),(1737,9187527987483609186358),(1738,131955220553809),(1739,1121523314097201318),(1740,9298262516566905512115),(1741,842267148361449518),(1742,1080987064529297504),(1743,75264635291046463315312792),(1744,83567246254135),(1745,100065759207481),(1746,38689795628729638756933694),(1747,4612122919274464084030),(1748,83569393999959),(1749,127005875322926),(1750,4169387534761620635695),(1751,1139547609419391129),(1752,15033958529),(1753,70126220951324129169359015),(1754,136343804387383),(1755,12618550336945597931607),(1756,9297861642867312123931),(1757,72543149811950203743993918),(1758,136351656190009),(1759,96723215973956399202287676),(1760,9298239962829606625341),(1761,1008923977161121878),(1762,15033442369),(1763,138542827675707),(1764,76171514204247570341306537),(1765,85766269542459),(1766,8043708243427744768027),(1768,1121528813870317752),(1770,8707655931444491026493),(1771,9187451438390478045365),(1772,1139547609419653304),(1773,9187564034979037544632),(1774,846820508149126330986011484239),(1775,623997043402050974995499638963),(1776,38689869402176441069002778),(1777,8634004053787322966044),(1778,8855491110951476633678),(1779,9150512902143969075257),(1780,111829881506892948957519927),(1781,29319919406308679481688093),(1782,2072690),(1783,9298244509318241558704),(1784,9298212975316300472413),(1785,9187573055923462537397),(1786,9335174030110903369933),(1787,1085495066498629805),(1788,108203104088588605979025455),(1789,9150639005135377129515),(1790,8043708259925653831707),(1791,83571004416057),(1792,138554572284001),(1793,8855491099955487432747),(1794,16107184225),(1795,1139543209829400749),(1796,9150512885652569923662),(1797,9150422813660022513722),(1798,1139547609419407541),(1800,9298275989428407902297),(1802,9298086840441269624910),(1803,9298239962829606887517),(1804,871585959133813113245542367323),(1805,9298122867041077305433),(1806,8486186877131357364311),(1807,8929075414271926919334),(1808,616568194535689516738900566168),(1809,1532018),(1810,871585959134110364017168752734),(1811,8523413693781260050615),(1812,9298167940976811344081),(1813,8117414164280441471115),(1814,2072639),(1816,9298212957725321977899),(1819,6899906536868590977181),(1820,74055635715979087561023695),(1822,69520355917831526730317998),(1823,1040450825364340943),(1824,76171219020334484220641449),(1825,8634040080387332194393),(1826,9187564043225643098295),(1828,75264672256576809529155758),(1829,5111783787408652625982233968566452),(1830,8486484144393913065499),(1831,316950433269073898224575283262),(1832,1040455771018895529),(1833,9039913521744646299800),(1834,102816619552939),(1835,76171476923427309207920729),(1836,8265105217604838694970),(1837,8855401009271242760281),(1838,940906973449409311594649436220),(1839,8634085150470546735193),(1840,7896044216647773003834),(1841,7895909108658951888924),(1843,1794111)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2527455,get4 s2527455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2527455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd1a633c35b0065 0x3044394d59804e 0x14161b9850490e7 0x12c21c7c38f1349) (w 0x292c2b68595040a 0x19ac39288550ace 0x22f440e44b190ce 0xdba45ecba10772)) (q (w 0xee41da82bd05ae 0x1a742128ba1103a 0x5c449886d1512 0x255c03a873b07a2) (w 0x27c3b442d7871e 0x18264b4860906df 0xf4423287db0f8e 0x1b9c2d784250846))) (q (q (w 0x1cec1e8889b10da 0x373c2d788209b9f 0x226c39d83d10dce 0xe3c16b80750422) (w 0x26064c082b09b9f 0x7b40b08c53136d 0xdb42b28563034e 0x1d4c55182070312)) (q (w 0x1d4032873b18b6 0x316a0c4c7b308ca 0x62437386c500d2 0x119410887c7084e) (w 0x1b9a0c4c5af090a 0x109430449b782e2 0x20843ed886d0846 0x5c423283d1136e)))) (q (q (q (w 0x26de03a873a8c13 0x16bc10881890c12 0xb5c1c782711b9e 0x35820c4c2d70b6e) (w 0x6244d242d782f6 0xe3e1e889b68313 0x2602147c28f18a9 0x572304c2af06b6)) (q (w 0x1cf2551c17b01a6 0xf8463941898312 0x12c4684856d0e2e 0x5c4433866b04a6) (w 0x1fe425887fc98a7 0x27ea258c3b50fe6 0x12a429e49d993b2 0x62229ec5950ba2))) (q (q (w 0x27d426f4c558b82 0x11fc084834d0952 0x25ac3e9886f0b2a 0x29e438386d70b7a) (w 0x1f5c3ed8bdf0ace 0x226c39887d10f66 0x314e629876493eb 0x20cc71889ef1051)) (q (w 0x1d425849ef9042 0x1a74398841f06da 0x12c643684211126 0x1c1410282d510c9) (w 0x15b45d884a90dea 0xd3425882ef13de 0x19ac13889f510de 0x16f453c86d710ce))))) (q (q (q (q (w 0x315444d87310312 0x314c70844b18422 0x1cec0348e0b109a 0x27d425883d107ca) (w 0x9c423282110e62 0x107a034cc550312 0x16541b684a91762 0x1c1c210834d16da)) (q (w 0x219c436886f08fe 0x5c43e885bd0fa6 0x25ac3ed85670f66 0xa3c45f44b18fae) (w 0xd245fc428f8ace 0x1cec2548c15091e 0xdb420f80751762 0xd3442187210a9e))) (q (q (w 0x81c2cc88630e0e 0x10dc3b6809f0ea6 0x159c147847f0842 0x1ef43e187c70f7e) (w 0xa3e2de84b102e2 0x14e421784f51229 0x165410284a905be 0xd3438a85671496)) (q (w 0x2762432c8670e0e 0x49c0b086690686 0x81432385410a7a 0x94c684829702ca) (w 0x1c5433588650f86 0x1c1c437834d10da 0x414306453d90ce 0x1f0c412842f09c2)))) (q (q (q (w 0x8142e3856705aa 0x12a437a85950e0a 0x15b429e82ef1762 0x19ac38386d7069a) (w 0x219c53c886d10de 0x1a414785bd0962 0x844138818918aa 0x622034c38f0e96)) (q (w 0x1f22034c0690b66 0x16e4034428f98b2 0x27141a140698312 0xe3e03487488313) (w 0x305a258c8b50475 0x19b433888fb144e 0x179c12e84f70532 0x14f623f816b0bd6))) (q (q (w 0xff22b6ca010e75 0x22d411e467185f6 0x36606c89b8904b 0x1db2432c25d17b5) (w 0x1d2c5ed825304ba 0x129a45ac5eb0e8e 0x251c35049158912 0xa6c34a83b692d7)) (q (w 0x17ac2f3820707b2 0x1a5603a856c876f 0x276625582070c21 0x15f20dec9090379) (w 0x179c4ec457d834e 0x15e454949d98bd6 0x27d646e847a93df 0x17c04e4a278132)))))) (q (q (q (q (q (w 0xa5c6e5873497f3 0x1ba438a8840982f 0xf7c36c86d510aa 0x12ac2f3896f14ba) (w 0x2a421efc47f09ee 0x30a42ca82b306da 0x210c39088551542 0x11fc2f387150e36)) (q (w 0x21062b38b210956 0x179c27b898f1851 0x1ac4d9800892df 0x1d451b807500e2) (w 0x2a404c498f8ada 0x263e03a898e9367 0x2a462f585e7182d 0x1c42590c5d90b45))) (q (q (w 0xd241618a150656 0x1c141768bb08e23 0x239a50ac3470606 0x12c1c34c1784ba) (w 0xc1420f4c298736 0xd1a614cc29134a 0x30a423d4c538ce2 0x30a62dc80710132)) (q (w 0x263c20d8c0b0685 0x30a404c843b087a 0x14aa605ca370ada 0x1d46054c2982d6) (w 0xb1c71385a69817 0x22345054c55959a 0xdfc566488d8bd6 0x28da62cca311432)))) (q (q (q (w 0x11e46054c7380ea 0xedc3b14dcb8132 0xedc3a94dcf905a 0x223644681091386) (w 0xede41383b70ec1 0x18ea07ec0fd0649 0x22343e38e31128e 0x373c1db84d30182)) (q (w 0x1cc44c7834d0bd6 0x2641b08a050bce 0x18443a243259816 0x168c2d384a903e2) (w 0x17ac2f38a05064a 0x2646058361069a 0x263c639848901fa 0x28ac53b432586da))) (q (q (w 0xacc4f1832501b6 0xd84182834b083e 0x29c05185b31816 0x372c054873b0e6e) (w 0x122407e80750132 0x263c63985c10b7a 0x240403580710012 0x302c639835906ba)) (q (w 0x16e403a856d0132 0x179c5e343258d2a 0x26242e843b78bd6 0x286231dc5eb0bce) (w 0x32c60d469585f6 0x27643d3488d83f6 0x240619287ab0ea2 0x28624c4c2d90c35))))) (q (q (q (q (w 0x143450c498f85fa 0x165c0c686349387 0x18d62f585e703c2 0x1e9c3d4853d0f09) (w 0x1ec43d687af0ed6 0x1c4229ec3250f56 0xb0c46e47119776 0x1c262f387088f0b)) (q (w 0x20824eccb7b1451 0x219640e877910ca 0x32343a58c170e5d 0x2a439b80a30bd6) (w 0x239a4f1c7490132 0x28c2f58c791b82 0x239e04c80a90e6e 0x2a439b80a31169))) (q (q (w 0x1ccc50487490132 0xfc41e383250b82 0x22d62d980990152 0x239c4ea88571521) (w 0x26405487370146 0x1de44cd87bc91cf 0x2a439b80a3103a 0x16e445a4b7b8132)) (q (w 0x270c57348b5946a 0x270e1e380990bd6 0x17ac4e188e710c9 0x2a439b80a3078e) (w 0x11ec04c49c38132 0x22d604c8a1f116a 0x2625e3ca1f08f5 0x22d451a4c0b9ace)))) (q (q (q (w 0x118c3f648b5946e 0xf643ab4c178e76 0x22d4190834698e7 0x2814523873298f3) (w 0x158c565818d11d6 0xe741d487111436 0x31e45dd8457090a 0x28c05384750e5a)) (q (w 0x286e45a83250132 0x286c523c9b30e6d 0x29c03e8a549437 0x31e619280990bd6) (w 0x974503871d0cea 0x26446e8a1a9acf 0x372e19183469437 0x1f41e385eb15ce))) (q (q (w 0xc941f880a90e6e 0x22d450d847b1432 0x28fc40c4dcf8132 0x21543a289d51002) (w 0x31e4336866f11f6 0x264054873704ba 0xfa41e38e3f0e5e 0x2a439b807d0146)) (q (w 0x373c04c832507e2 0x26450d847b116a 0x27562d787490e96 0x1de427b84ab0e11) (w 0x262c12e8dc10ef6 0xb1c3a585eb191a 0x28c24484210e22 0x29c054873700fa))))))) (q (q (q (q (q (q (w 0x278a384c3250132 0x2a439b807d13aa 0xf1c1928099014e 0x22d404c870908f6) (w 0xd22384c74913aa 0x1c2445a8a270782 0x2ebc5c889948e13 0x1d2c688872e8e23)) (q (w 0x10844eac5eb191a 0x26cc39b807d0146 0x26423d80a7064a 0x1d2451387090b6e) (w 0x16c42df89c29437 0x22d44c788db0b6e 0xc9404c83f100fa 0x286c04c8c7b0e92))) (q (q (w 0x2f1c04c47098e12 0xef420f48db8e12 0x26434a88c70686 0x15b446d8709116a) (w 0x26423d8a1f077b 0x1c26001830c8d2b 0x1ec2463c5b90779 0x128406081e51aa6)) (q (w 0x21542cc859b0952 0x2a44335866f11ca 0x28c2f585e70b82 0xc94054873700fa) (w 0x29c46385bd0912 0x1a541e38099077a 0x21942e088e691b7 0xf1c2f588db142a)))) (q (q (q (w 0x1cdc03e86950146 0x231c19280a70152 0x1a5604c83bd116a 0x1e044ee85c10f89) (w 0x1a543d788310ece 0x29c0548737118e 0xef419280990146 0x8f21dec3bd0b66)) (q (w 0xb0c1a446959b9a 0x1cec1de8a3510cb 0x18f460d48b59402 0x18f619287af0f2e) (w 0x1e5e41589dd0f81 0x302c2dc89d50e91 0x26cc39b807d0146 0x11ec0538421064a))) (q (q (w 0xef445a809907da 0x236e05189d4918f 0x1dce3b984630ee1 0x19b2463c8c7146d) (w 0x1fa2473ca3b1a52 0x22d24c7c7f908c6 0x106c1a149c38b72 0x231c1de8a6305ce)) (q (w 0xef645a8099087e 0x2a439b807d11b5 0x231e1928099014e 0x1e044138d671059) (w 0x16f41de88c7106a 0x28c45a8421087e 0x270c04c80a90e6e 0xf1c2d989e2877b))))) (q (q (q (q (w 0x22d44e183bd08f6 0x29c054873700fa 0x18ea1dec3250132 0x15944c5463b84ba) (w 0x22d62d585a303e2 0xc943d084630f3d 0x1d5c23187588f43 0x231e2dc8a348eb3)) (q (w 0xdfc2d388b30ac5 0x2de41a348b38af2 0x28c19288b308ae 0x231c5dd848500da) (w 0x22ce04c8475077a 0x16ec4598baf0011 0x1cec03688c71722 0x2a5439d48b39402))) (q (q (w 0xef404c8a011166 0x33d2459c5af0b72 0x2d6c50f84c50832 0x26423a8a35087e) (w 0x2d7c4738296918f 0x28e450f825d03f2 0x231c3b98c170f42 0x1cdc05185eb0bce)) (q (w 0x10fc39684750842 0x26405380a9146a 0x236e0fc8732918f 0xef451a85bd118d) (w 0x12fc5ac48c79166 0x118c4ee87b491cf 0x263c2e087a10e76 0x2a5446f87730eb2)))) (q (q (q (w 0x29c05183bd118e 0x22cc04c80a90e6e 0x23ac5bc830c88c7 0xef41928099068e) (w 0x2f44c2853e8eb3 0x169c2ea822709ea 0x262c336856511f6 0x17ac2f3825d14aa)) (q (w 0x1cdc05383bd064a 0x26423a84210152 0x132c051872f0e96 0x11d445983bd16b6) (w 0x1cdc3ac88db0132 0x22cc5d18a270e5a 0xef405380a908c6 0x1c4404c8475064a))) (q (q (w 0x2eec4ec475988c6 0x22cc5d18a270eb2 0xef404c847508c6 0x2eb23acca010e76) (w 0x287c26284cd0836 0x2ed423a88b316b6 0x10fc21e843b0b7a 0xef423180990eb2)) (q (w 0x10f454a856c887b 0x33ea266c099077a 0x1be425f84a101e6 0x11ec62984628eb3) (w 0x133404c83bd087a 0x10f62f58d10877b 0x2afa231c0a70131 0x13361f78adb06fe)))))) (q (q (q (q (q (w 0x12fc2c182270b55 0x17923b9cab1154a 0xea42b147a19196 0xd843a248b3873a) (w 0x231e1de8099146a 0x2641de835918b1 0x1d04255863491b7 0x239442a87330e92)) (q (w 0x1d14548866b0cde 0x28d41b080a30b76 0x1f424283bd0132 0x2a439b832500f6) (w 0x2641de8a3106fe 0x1cb203dca3511b6 0xf7a03dc07b00ce 0x32343a08841081a))) (q (q (w 0x1d0c39e874b0e8e 0x1ec24482c70e92 0xef404c8a3506c2 0x102c4b743df918e) (w 0x1d9425585671082 0x1da43af875b0ec2 0x1224163834d0ece 0xf7c1de809906c2)) (q (w 0x231c0538a3500f6 0x2345bd407b8132 0x28c40087790f7a 0x277439a43df8132) (w 0x26405187470e5e 0x266a205c3250e66 0x1d443b2874d011a 0x16d420587530eb6)))) (q (q (q (w 0x1ec231807d0b5e 0x291c04c80a3064a 0x1e5a03dca010e76 0x1c340e380270492) (w 0x1104549822711b6 0x10f42b285a7148a 0x1d8c39b842d03f2 0x28c05380a90efa)) (q (w 0x2419287ab06ba 0x1cc1de806d06c2 0x1e5a205c09907de 0x1df449385af0b6a) (w 0x1eac40287630816 0x1cdc2318331064a 0xef41b080a31366 0x102e04c807b146a))) (q (q (w 0x12a40f881650c21 0x309424f85a70d86 0x236c5e584891c72 0xc942f585e70592) (w 0x26cc39b8073069a 0x2641f78a35077a 0x18ea206c40b00f6 0x1cb439784f703f2)) (q (w 0x1cdc23187430e96 0x159420580a31366 0xfbc1ae840d1452 0x1ec1de8a3506c2) (w 0x46444c440b8132 0x102c29e8009087b 0x1cc2c683250b86 0x28c4d9873700da))))) (q (q (q (q (w 0xd841ae840d13de 0x1ec04c83ef1462 0x10345c983bd146a 0x28d41b083ef1462) (w 0x1ee04c807b077a 0xd2a205c0a30131 0x1ec2b6440d861a 0x7e412983b680f7)) (q (w 0x1d1c399872d0e6a 0x1cdc23183250b82 0x1d2c03d85b91366 0x16f403dc07b0b66) (w 0x11c02f43b7946a 0x14f62db807a808f 0x1ec16384ed0e19 0x13b61de809906c2))) (q (q (w 0x18f4480888d07bd 0xd342398731140a 0xef41db836100f6 0x2a439b807d0a7a) (w 0x1b400483250132 0x14f41db807309da 0xf7a276ca010e76 0x2344de43df8196)) (q (w 0x1ec43d1879b0ed6 0x2174192815107be 0x17ac2f3829b0cd6 0xa40a28cae87bf) (w 0x1eac56e879a828b 0xef41a683250f62 0x1d4c56e8762864b 0x12a419281f90ed2)))) (q (q (q (w 0x3fc1ef81f10b56 0x11cc3988a05028a 0x1cdc00483070e1a 0x1cc036840b1366) (w 0x280439d84ed07de 0xedc1b0807b069a 0x16f429e83bd0132 0x16fc03d409980f6)) (q (w 0x1ea04cc4630132 0x1f1a03dc0990b62 0xa4c14d89471252 0x51603d88668133) (w 0x15cc30780c303c9 0x30e03d8725153a 0x1ccc06185ef0e95 0x28243ce40c38e92))) (q (q (w 0x1fb4230880a864b 0x3fc41243b79052 0x14fc01481650132 0x11dc54d832d0642) (w 0x12c404c43bd928e 0x22cc0b0818d02ca 0xe741e284970cd2 0x33ac26883bd08ae)) (q (w 0x298c65285bb0292 0x16bc4a384770b6e 0x26406187308133 0x2662db85af128e) (w 0x1f1c230891f15bd 0x2643dc87b50f7e 0x31f42db85af0842 0x202a04cc07b0b76)))))))) (q (q (q (q (q (q (q (w 0x63457a40c39b72 0xc841dec1d50052 0x1c22b805d065a 0xc2401983bc87bf) (w 0x2fc1ef82af0756 0xc22019cceb02ee 0x4dc01443098642 0x3ec0198183027e)) (q (w 0x23ec2ea84f50a7e 0x1594335866d0cba 0x30c48f898b052e 0x298c1848421128e) (w 0x247c4578a548067 0x26401987c70eda 0x9ec23b85b700fa 0x8a42dd8c7d0b5e))) (q (q (w 0x2b7c230403380f6 0x1f243ed85ef011a 0x1ecc3e6876f0fa6 0x26603d8c7d0fb2) (w 0x1ec329894715f1 0x26403e80330e6a 0x16bc210807518fa 0x2a405385bb0b6e)) (q (w 0x8f468480c28067 0x251c149866b0cba 0x213c3b6409980f6 0x59407f80990f8e) (w 0x169c29f802903e2 0x115c2ac8a9b065a 0xc2457484cd151e 0x11dc2d78ca50b6e)))) (q (q (q (w 0x16ec63e89970066 0x62a04cc07b0152 0xa40af89df027e 0xedc2fa82968527) (w 0x199432e86ab0cd6 0x3974401432d847a 0x10440468618877b 0x19b435188fb077a)) (q (w 0x17d41b682970cd6 0x126c6e680c3078a 0x38c2bd85a3065a 0x44c47e80f5044e) (w 0xc515829301fe 0x26a149c07b128e 0xa43bd802b8056 0x251c19680ff0212))) (q (q (w 0x1dec503877c8137 0x26c06183bd011a 0x192c336862111f6 0x251c1498731140a) (w 0x1ccc6d08c7d0e6a 0xc242dd84210132 0x2a405385af0b6e 0xa2019c9970066)) (q (w 0x1ab407f86250056 0x95c17984610cc6 0x1f4c3e487db011a 0xcc3d987cd0ede) (w 0xc242dd85af0842 0x1ec05489970b6e 0x3242015c0a300ea 0x1cc41f183dd02ee))))) (q (q (q (q (w 0x262c0b280b5096e 0xc9c19581f10a7e 0x156422785a7061e 0x2e142658cf5073a) (w 0x94c1cb87eb116a 0x1f843ef87c90eae 0xac2d785450842 0xce03d852102e2)) (q (w 0x1f643aa81310f9d 0x1e9432a88148133 0x2d9c33988c31c4a 0x199c336409b80f6) (w 0x1f404d829702ca 0x23540b8809904a6 0x1f3463b8cc28133 0x1d404c87ff0f46))) (q (q (w 0x5c44fb40998b5e 0x2cf43e6409b8e86 0xcac29f81650136 0x2a3c1b6839d089e) (w 0x298c04c8ae90992 0x23540b885b70842 0x114c050809f0066 0xce03d85af0056)) (q (w 0xac0198cb51c51 0xce2d7874b0b5e 0x36ea04cc17116c9 0x1ec0b8873f0be6) (w 0xac019874b0842 0xae2dd87350b5e 0xaa019c07b1a11 0x2d639f809b88ea)))) (q (q (q (w 0x4c60b2867516cd 0x198a149c07b15bd 0xbcc03d808d04ae 0x26c05084528613) (w 0x5c4453409b8b5e 0x2d4015807b1482 0x16ec39a809b0b5e 0x26e0bb87308057)) (q (w 0x190205ac57b1561 0x2ada195c07b0196 0xc9c395432d83e2 0xf7e2f9873e872f) (w 0x2f7a205c4cb16e5 0x2d14408445380f6 0x1f7c1a9880488af 0x11d61798a5c88c7))) (q (q (w 0x11de3e485fb0fd5 0x12c640485fb0f99 0x12de49786530fa9 0x1ec3ff8c7710d9) (w 0x13b608e8730899b 0x14f62fe86010fa9 0xa6a2acc8950fa9 0x1ec38f456d80fa)) (q (w 0x179e6c487ec8ae7 0x88a2f5c56d0e6d 0x17d43a54223850a 0x132c5bf46118e6e) (w 0x2e4720461999ba 0x189606a8d968c43 0x8aa31ac457102d 0xe8c547463b8156)))))) (q (q (q (q (q (w 0x32e43e0463d873a 0x206c06587aa8c83 0x38046ce88168c97 0x198e03d87248ca7) (w 0x199e39b85fb0e91 0x2932337c1450d61 0x3e453246c380f6 0x2a3c31e82d08e3f)) (q (w 0x27ec3f5402b8056 0xece03d83b28c7b 0x11b2238c07b08e1 0x1ec20a446d80f6) (w 0x104e03d8412882b 0x11ba208c07b0821 0x1ec1dc446f80f6 0xeee03d83ba8773))) (q (q (w 0x105a1dac07b0769 0x1ec19d441780f6 0xcfe03d833e8677 0x21b2392c07b109d) (w 0x1ec525472b80f6 0x1e5e03d8a868ea3 0x21a2412c07b11b1 0x1ec38c484180f6)) (q (w 0x18be03d862e8e33 0x224a427c07b14f1 0x1ec2f6485d80f6 0xb0603d82c08bdb) (w 0x2a0a433c07b11e1 0x1ec581486980f6 0x223603d8ad890db 0x18a2449c07b1709)))) (q (q (q (w 0x1ec17c462980f6 0xf603d803c85f3 0x3132437c07b10dd 0x1ec12f489580f6) (w 0x229e03d8b1284bf 0x2db2457c07b19a5 0x1ec43148b380f6 0x22d603d8cd090c7)) (q (w 0x184a463c07b1a1d 0x1ec391461380f6 0x1c5e03d87168e47 0x2a2232ac07b0ca9) (w 0x1ec04248d580f6 0x136e03d84da810b 0x250a083c07b020d 0x1ec68348d980f6))) (q (q (w 0x237e03d8c3291b7 0x369a478c07b16a5 0x1ec19c48fd80f6 0x23ce03d88f28673) (w 0x214a480c07b1539 0x1ec70c485380f6 0x249e03d8dea923f 0x36b2494c07b1ad5)) (q (w 0x1ec6f0492f80f6 0x9ce03d82729287 0x37724a3c07b1c9d 0x1ec622496f80f6) (w 0x263e03d8e249317 0x29ea37ac07b0de9 0x1ec108499b80f6 0x22fe03d88be8423))))) (q (q (q (q (w 0xa02034c07b00d1 0x1ec45e428180f6 0x9c603d8270917b 0x149a4d9c07b1b49) (w 0x1ec440452780f6 0x6e603d81b89103 0x35b203dc07b071d 0x330452d84bf0a26)) (q (w 0x20ac0178832871f 0x58a4dec5fd0be6 0xaa4e1c9a71a3e 0x132c5f9402b943e) (w 0x276610d8b8e93ab 0x132c1108bfd13a9 0xee2110c02f0176 0xd8462949dd8d3a))) (q (q (w 0x17a453783b493c7 0x24ee49d83b293df 0x14fa500c0a30edd 0x5fc57084790286) (w 0x158e5718562942b 0x16942658a151662 0x1cc250ac5b90426 0x2a43084a1b82fa)) (q (w 0x2d405f4a278b5e 0x28d65138746816b 0x2f82512ca250a85 0x28de57d83470006) (w 0x28e63bc82570f79 0x28ee5bf8d17152d 0x2fb44f18a1f13fd 0x2906468825e947f)))) (q (q (q (w 0x20043f78d310f45 0xf741f18682948f 0x29360e882269497 0x90252ac3631be9) (w 0xa64111824182ca 0x4dc6928d3e94df 0x83467885a694f3 0x31b46ad8c5694f7)) (q (w 0x36c1ca89c9026e 0x58453c89409507 0x2d546eb4a7981b6 0x11bc18e852c950f) (w 0xc761aa86b10dd2 0x16ac2d384c9172d 0xd3c212846e9513 0x2a4e07c8b489523))) (q (q (w 0x2a761068cf114b5 0x2ec255bc0e902a1 0x144c6034ad98b6a 0x2b7e2bf8ab095bb) (w 0x2ba6567814114bd 0x141a57ac50f1981 0x34257cc10916ce 0xacc1dc4ab7956e)) (q (w 0x2c4e66e82109607 0x24ba59ec8fb109d 0x424434492f850a 0x2d4e12e8222968b) (w 0x2d5c07a89ad0561 0x20c24d6c4c70942 0xed24dec5f9137a 0x2e843e64b6591de))))))) (q (q (q (q (q (q (w 0x2dce03487d896db 0x2dee1a38c670051 0x28025c2c8ef0771 0x2e3e21387cf085a) (w 0xee25cbc9df017d 0x17a41e9898b11f2 0x2eb606d84a69317 0x28825dac36115d1)) (q (w 0xdcc3614a218ace 0x2f2e1b984168d87 0x2f7e25f8a0d1561 0xd221b3c3670e61) (w 0x4543854be186c6 0x23ac3984bf3817e 0x27fc43288dc97fb 0x11a405f486586c2))) (q (q (w 0x36c2234c5130b46 0x301e308886590ca 0x14f440885ff0f9d 0x14f451883488a7b) (w 0x14f4518847b0f0a 0x2ad23c2c611180e 0x31541138441017a 0x2b341bf8a450912)) (q (w 0x14f42bf85a70102 0x16c425b86111726 0x193c3ce4ab58c22 0x37143e887d30fae) (w 0x1e144328ab4980f 0x193c3d247858c22 0x193e406880f1026 0x21963c283ef1b61)))) (q (q (q (w 0x179255ac5b50c21 0x16bc05e8add13b6 0x38fc4c04c0b8306 0x12dc1b083e907da) (w 0x18443c28865126a 0x1f142fd87b28f0b 0x1f5c2fd883090cb 0x305e2bf85a29063)) (q (w 0x306e6ac85b50245 0x30ce09180031a71 0x311640686010fa1 0x313628981390bc9) (w 0x20ae41585ff0fad 0x18425decbbd0691 0x2edc1584c538b62 0x1f4a62acce3138a))) (q (q (w 0x361262cc80f0c02 0x8f424881090182 0x1ab4354861510e2 0xdcc23f808d17d2) (w 0x1aa63e787d70ede 0x1ab639b83611b89 0x2c02633c4cb1771 0x297c2a085110992)) (q (w 0x2c5a33bc6770a7e 0x28da580c61115ba 0x14cc2cf85e50b62 0x28de33b84c9097e) (w 0x2c0451b84690a71 0x1ab463386110f0a 0x132461544698cce 0x11a44ff88dd19c6))))) (q (q (q (q (w 0x16aa234c6110cce 0x293c30b4b178a66 0x204c3d281f703e6 0x27c46f446178c02) (w 0x185c3eb879d08fe 0x1cc46818c070212 0x160405f812702ee 0x16d42d388d30aca)) (q (w 0x370c46b8c59188a 0xc34187832108f6 0x132c1778afd0b62 0x338c5678539068e) (w 0x19dc2348907162e 0x18442e285210d5a 0xc86333858d0f0a 0x11a60b2815f1409))) (q (q (w 0xc8430bc5ff0e89 0x16cc30843218e6e 0x204c30087d68d5b 0xc86356832093e3) (w 0x2c5e41385fb0fa5 0x2c0649a8c671601 0x1cc2636cbe30641 0x2a3449a4c7982c6)) (q (w 0x32362d7848898f7 0x1842648c4bf093e 0x180445c4caf8b5e 0x1be422881490f4a) (w 0x18442da820d11a6 0x7c4245858d0a42 0x144c6c585e49987 0x1a7c32b8cc3017e)))) (q (q (q (w 0x26b42508bd70182 0xacc657848913e2 0xf1c25f8a5b1922 0x1ab446b87851b86) (w 0x18441ad85b11076 0x26b619089c5074a 0x301c648c1f90f49 0x1d740af87311a06)) (q (w 0x12a42d086a90c02 0x92c09e88d30a76 0x31342f28ccf156a 0x184405e80b90a26) (w 0x370c2c6852118da 0xe9435688d70f0a 0x31366228c590642 0x1cc454b8c910c9d))) (q (q (w 0x1aa4300875d02be 0x72413a88d31866 0x2fc2f28ab50496 0x12a426585310a6e) (w 0x163429086110b4a 0x193e6228c591b86 0x73405f80f90249 0x2a7c60340f98c22)) (q (w 0x234c619815f0e62 0x3e42f285350b6a 0x313432781f10b42 0x1ab446b858d0a42) (w 0xd6c20185b11076 0xd1c4d689c5074a 0x18443c28321151a 0x49630885af18f6)))))) (q (q (q (q (q (w 0xfdc1a388e30a79 0x14f463684b70642 0x2bac33b4125824a 0x1e14308835b0a22) (w 0x30ea29ac6ad0642 0x2bfa354c3490026 0x12dc1b08c530c12 0x31b43c28611126a)) (q (w 0xd22304c1250d5a 0x14e42da89b51386 0x2bf435686770a6a 0x314c6368a110f0a) (w 0xc841fe83230c22 0x17fc3a281250c12 0xc841fb88e30e6e 0x2e82191c60918da))) (q (q (w 0x168407c45358d32 0x137427a85e50c9e 0x313423f85350db2 0xe941fd85af13e2) (w 0xbbc1e3861110f6 0x1e146e1853d0c12 0x284462286ad11ae 0x203c6368321024a)) (q (w 0xc8c39b860118a6 0x3e619087850d52 0x296c580809d0161 0xac420183a5074e) (w 0x2ba450885110062 0x24d429e89ad159e 0x49463683210c22 0x17ec3b7403181f2)))) (q (q (q (w 0xc8e04680a30f02 0x1cec4328373123a 0x16bc4184535956a 0xd841a482b30a6a) (w 0x18441fb84b70962 0x1ab419083c70f0a 0x14d6018812505de 0x130c3088c0b0a7d)) (q (w 0x25e225bc4b70a72 0xdcc191891d0566 0x16bc39d88651062 0xdd462982ff0b6a) (w 0x1e1430884b1080e 0x1ab46368321078e 0x14d4018812505de 0x1f042ff87b286eb))) (q (q (w 0x1df42ff876e880f 0xdcc046891c8a7b 0x1f342ff88048b43 0x1684051853c8c13) (w 0x101c43e82b30c12 0xf1c1fe8a551056 0x49417786ad0642 0x16bc1ba853501f2)) (q (w 0x1e1430885b50e76 0x24943e540318062 0x30ec384834681f3 0x1a6a092c34916aa) (w 0x2c3c59f84f5163e 0x2c5a190c47f0572 0x11da1bacdb107fa 0x101e6d8803107fa))))) (q (q (q (q (w 0x1f442fd83fd103d 0x11e46d845359b62 0xc8c2da88648a7b 0xbcc34b891b082e) (w 0x1d1c1b98375080e 0x12c41f480f9195e 0x184415785b10b66 0x1d1c5d08db107ee)) (q (w 0x3e42d984b1195e 0xf1c30883e907ee 0x52425b43239b62 0x74467843758a7a) (w 0x74606d8cd90bca 0x1ccc39b86550e91 0xc9603e832487d3 0x5dc05f81d107d1))) (q (q (w 0x59407d83750e62 0x14f4308853f0a72 0x28641768b5883a3 0x14440e843758562) (w 0x36c40188375088e 0x3e20e8c6110646 0xaac1f685350642 0x122425881d11302)) (q (w 0x18442d885b3162e 0x1d1c191853d078e 0x3e601884771b62 0x22f20e8cdb107fa) (w 0x393420b86a70d32 0x1ef44a282f304ea 0x1f8c05f88011032 0x1ea2191c0310c22)))) (q (q (q (w 0x30430a8cd9139a 0x1dec49d869f011a 0xc841b98b3f0f7e 0x1b2a190c2b90496) (w 0x200c23f848f13ba 0x184413a82b90642 0x124449c88bc84eb 0x27ba190ccd90182)) (q (w 0xc843cf81f90332 0x1d5c3da837308fe 0x9d43e487df0fca 0x2b7419180bf0062) (w 0x12a407d859d0bca 0x111c288853f0a72 0x1cec24481d111ce 0x10042da85b10b66))) (q (q (w 0x18443a380f907de 0x14f46d883c70062 0x1cda07ccdb1144e 0x3e607c81d18c2e) (w 0x1cc20c7c199031d 0x17845124275916e 0xc8e67a85a28643 0x2674662859f0641)) (q (w 0x15fc2c080f91246 0x18444918c7f0c22 0x32b4398432181f2 0xb46168838286eb) (w 0xe0e264853113e9 0x7441c18c2b1989 0x305c6d8861101f2 0x3e40e88db10706))))))))) (q (q (q (q (q (q (q (q (w 0x305c66243838c22 0x3e40e88db10bb2 0xfa607c85a30c22 0x1d402d838b075d) (w 0x1a4435d873c80b7 0x11fc15c848f0d96 0x1bc39d87430e82 0x16cc0e6832100b6)) (q (w 0x16c42f280a7069a 0x169c46e847b198a 0x132425485450146 0xe0c1f48921097e) (w 0x3e40e88db1146a 0x122202dc6670c22 0x132c4968aa516ea 0x74665d873081f3))) (q (q (w 0xc602d80310e71 0x1ce44e28ae9017d 0x2ac456f80f90b02 0xc860a28b3a80b7) (w 0x168c2898c6716ed 0x27a21c1c5390b56 0xe0a1d7c3830996 0x19c11343e99582)) (q (w 0x1d4158857f0b4e 0x241a38afd05fe 0xfb61c184c90996 0xfb41a4806d1829) (w 0x11fc3d643ed8706 0x1d04249848f0196 0x1b1c1a482b30e86 0x1e24203c7310cc6)))) (q (q (q (w 0x5dc1c184a90062 0xfa42d7853f0b62 0x28dc5764477875e 0x2e440bb8add0b66) (w 0x16d40d944938a7e 0xfb400284770926 0xe0c1d783e90b5e 0xfa61b98412875f)) (q (w 0x12a40188161080d 0x16d4285853318fa 0x169c10684cb01c6 0xfb61c183af0b02) (w 0x16c40c188eb1371 0x2e4407183ed0a7e 0x83405e84cb146e 0x16042d381cd0b66))) (q (q (w 0x16bc2da8383075e 0x1f0c66a87b88707 0xfb61b983ba875f 0x1cfa02dc05b0705) (w 0xa5c33988c308de 0x1dda1c1c0310e6e 0xc43e787bb0e4e 0x1e82209c613080f)) (q (w 0xd7c4e2844b0afe 0xa5c0a2866a88ef 0x101c14b83168927 0x2fc13b83830062) (w 0xc463e81450cd6 0x16cc1a681cd0496 0x104a18bc1f10b6a 0xc5c3d084770842))))) (q (q (q (q (w 0x19ac2d38a4503e2 0xd34018814510b6 0xc5e2da8c7d06c2 0x2c21c1c00312f1) (w 0x1032203c0bf199e 0x104e34480150006 0x85c106840b080d 0x232c1af83610b4e)) (q (w 0x16e02d885b062e 0x81c3ab43178e72 0x2ab4171849e880f 0x12c64b385ec88ef) (w 0x164a25bcde70f91 0x142e2f6832112ce 0xc8229ac69d0775 0x30c4427453d82d6))) (q (q (w 0x16865c185aa8b27 0x11b22ecca2f0bd9 0x73449e45e1884e 0x168c52685aa8c13) (w 0x185e10d82a68c23 0x29fa327c6db0bd9 0x199e27b85f1028a 0x11c234bc403120d)) (q (w 0x10a420a46a786a6 0x1ab606e81628d53 0x2c32384c0bb1425 0x76c61a478581de) (w 0x20ae348885c8f5b 0x14e40b284a910b1 0x2fec6e848318a7e 0xbcc2ec485994b6)))) (q (q (q (w 0x219610c89128bb3 0x1752140c94d0501 0x2a843e8487b967a 0xf241e786829197) (w 0x1aee41586ba91a7 0x235e33587070cf1 0x238e1e98bc108e1 0x241e2f984370c25)) (q (w 0x2092354c08d0d51 0x277442e48258ace 0x21ea48ec2b91237 0x159c391487b84a6) (w 0x2a541f7802a9243 0xb1616283488057 0x2b12492c18b02c1 0x10b43bd4935878e))) (q (q (w 0x193c271493b9052 0x1f140fd87b28c9f 0x2536013815e927b 0x23ac5c6870d0a6e) (w 0x144c4af498180ea 0xa9c47f495f8172 0x66443449ad83e2 0x26d60b5815090d3)) (q (w 0x270e39681fd0e91 0x23a66ba88e90131 0x292467281191865 0x2f44d3800300ea) (w 0x1d4c47187c293bb 0xc324f4c7b90f76 0x133a4f7c5b30b62 0x392c2d280bb05da)))))) (q (q (q (q (q (w 0x28462868c5493e3 0x2b5a509c1f903c9 0x198a50cc34d0566 0x365439f4a25981e) (w 0xab41768dde944f 0x68c0d68d6f099e 0x2a8c655815c945f 0x295c6b2415d8346)) (q (w 0x2a0c1f785a71b32 0x68c0d680bf145e 0x7b408c81e902ba 0x28de1a988d8946b) (w 0x1cfa526ccbd16fd 0x14143ee4a5584e6 0x1f7c3f487e50fc6 0x25664ac880c8fd3))) (q (q (w 0x1ffa52bcd991b3d 0x117e40987f108be 0x2e041c3839b0b4d 0x2a0e1e9899a94ff) (w 0x2e82552c16b1415 0x9ca55ac80b1c36 0x2b06398873f1c0a 0xfb2562cba10e79)) (q (w 0x2fc45c94add8572 0x2db43e54adf9462 0x14ba3ebc7d715d7 0x2bfe3a284b18962) (w 0x572580c07116f9 0x30f43a0415d8232 0x2c3e61e8802961b 0xeb46b24807900e)))) (q (q (q (w 0xe9c04e43ad9b32 0xb4051840514ae 0x2c04032807504d6 0x35bc26580bf0992) (w 0x295e0d181e9035a 0x198c34c872b1a89 0x1e2c64e878c962f 0x1cdc3c782850f2a)) (q (w 0x5742e08969162e 0x6b4018807503da 0x7b40ae8a4d07ee 0x7a40d188591602) (w 0x295e52b83c7035a 0x1e4c3c88d7f0f19 0x1cea3c5c7950f16 0x1fa43c8c741123a))) (q (q (w 0x1e2c644866312ee 0x10141808be10f27 0x295c1e380310562 0x6ac53f8065031a) (w 0x7b40ae8a4d0992 0x16fc03a8003182a 0x68c42c8d6f1602 0x154a0d5c1ad03d2)) (q (w 0x32241304301928a 0x205a130c74f0f1e 0x293410f474f9c36 0x216458081ed02ba) (w 0x87e0f481ad0346 0xeb6135802d0759 0xae44038d790775 0x1e3c180881c8f1f))))) (q (q (q (q (w 0x1fe461e87f48603 0x25dc3f483011262 0x32242e086630d32 0xeb410f89ff0e62) (w 0x6ac2d385651b32 0x293405f80310b7e 0x6346b788590996 0x57429081a3035a)) (q (w 0x2c0403a81ed03d2 0x6ae018879282bb 0x25920aec5b502b9 0x117a10fc34908f2) (w 0x206a180c81312b2 0x1fdc41188051afe 0xc0413989bd0bfa 0x57410f43ad8152))) (q (q (w 0x1d458080031876 0x11e6329827288bf 0xeb60d6818d0759 0x1e3e15983b90e75) (w 0x16d4254852f1b81 0x15cc6a280a30b56 0xd241a6863f10de 0x1a6437487d70f1e)) (q (w 0xc46448663028a 0x117c0ae81e9075a 0x2c044a580750f16 0xeb60c681ad03da) (w 0x217222fc5b508f1 0x295223cc0311912 0x57405485b50ca6 0x204431a8c288f17)))) (q (q (q (w 0x386c3c7c0310f9e 0x1e5672d88108f27 0x15442a9847f1289 0x198c4bb873b1872) (w 0x2c6c72f80311912 0x1c943be47d7878e 0x2b7c297882f0faa 0x12a460a8349069a)) (q (w 0x1f5c05185ab0c7e 0xc464481450dd2 0xc0f4818d0f16 0x1d40ae8b0100ca) (w 0x1cc41d683c7035a 0xeb60f68b011296 0x14bc4a78dc10ae5 0x51434e86e90776))) (q (q (w 0x1cec644803108f2 0x1cc423d863f069a 0x5740f485a71b32 0x2fc461b478b8952) (w 0x1d405180a90f16 0x16d425382b31296 0xeb40d684890942 0x1fc23c5cb0103da)) (q (w 0x25a43ff881319aa 0x61c050873108be 0x9417f8517028e 0x2c20a3c11705de) (w 0xb609f802d04fa 0xa42da826b028d 0x51a22fc117005a 0xa422f80b104ca))))))) (q (q (q (q (q (q (w 0x2fc08b878b005a 0x129c55482b30b6a 0x7b40d1894b075a 0x2c04032807502ba) (w 0x28ba014c1ad0912 0x7b40f485b518ae 0x2c0403a815d0006 0x372412182a6805b)) (q (w 0x6b4244802d03d2 0x2c443c7402d8b6a 0x12a43ca8e5f0f26 0x1ba43f48cff0b6a) (w 0x1cc4331814512ee 0x122462b81ab04c2 0x19403a80030062 0x2c040ae8029005a))) (q (q (w 0x6340d681e903da 0x51e58081ed1296 0x1a6c4388c2f091d 0x1f920d5c96f0572) (w 0x1d1c0d587df1afe 0xdcc40341ab8e82 0x25bc3ef42618aa6 0x1bec34e88bd075b)) (q (w 0x2e8222fc74704c2 0x2074400894517a2 0x1594252873b08be 0x16ac2d285a1078e) (w 0x3ec2da8a3488bf 0x2c040f6811902b6 0x1bdc4278c890e62 0x117c018856504c2)))) (q (q (q (w 0x1d40148147005a 0x6b40c681e903da 0x169c1e381aa805b 0x117c2548741005a) (w 0x7a401481ed00ea 0x6b43a3818d035a 0xa4244800318ae 0x6b40f68b0100ea)) (q (w 0x17042df80750e76 0xb621486128053 0x28ba0a3c39f0711 0x35bc4a0815b01f6) (w 0x7b40f481a3035a 0x576580811902ba 0x6ae3ea8dc10531 0x6b6417816b0fb5))) (q (q (w 0x7a65e481470b4d 0x12221c4c3f71bb1 0x117e606870d060e 0x1cf2252c3c105a5) (w 0x36343a5451786e6 0x1e541a98cee8aa7 0x1ed46a087b68b43 0x1e2e43781710f82)) (q (w 0x27223c7c107101d 0x1eea38fc0f30e3e 0x1cc23c7c2730f1e 0x2b94574479394aa) (w 0x1f5e16f82888f6f 0x2dc23fbc20d1be5 0x1fe60d3857b0ac6 0x31922b1c59d0ac5))))) (q (q (q (q (w 0x201e06d8c570006 0xe944b1899d0809 0x207652d8dd114be 0x216644c8119132d) (w 0x1cea165c2c90596 0x1ffc3ad82cb14c2 0x5c43dc80a9014a 0xa0c39b81d70bd2)) (q (w 0xd1c1a6834b0566 0x12a42d58aba8597 0x125424783c103ba 0xb2442187bd08fe) (w 0x11bc39d86b1190e 0x1eec3a984371316 0xacc2f480a9014a 0x1efc1a3834d0696))) (q (q (w 0x1db42d987c70b7a 0x1f0c14187370142 0x7762e081710b72 0x4c08c8d130d99) (w 0xdcc47783ba9087 0x16ec2378c390d62 0x1cec56b8e630852 0x4c421800900da)) (q (w 0x2a405082b30bd2 0xa0c39b81d7014a 0xb2c1a3834d0696 0x29c415341dd83ba) (w 0x57c60281110597 0x2a40ee873e8223 0x776141873712ae 0xdaa294c2830a51)))) (q (q (q (w 0x23ac2dd817d1686 0x1e44ae830505fe 0x17044bc48438012 0xc00985bf11d7) (w 0x210e05280a91086 0x202a498c95d1ab9 0x26f63ba875b1316 0x1d94419898b0efd)) (q (w 0x25a415989bd19aa 0x16ec2da85c112f2 0x1cdc05280a90142 0x1cec00385bf0506) (w 0x9140af476580da 0x14a43b288429067 0xa0c39b81d705de 0x27ea0eec1dd12ae))) (q (q (w 0x1ce2141c5bb0b6a 0x35ba0eecc4303ba 0x98c05f80f70b76 0x844109826704ca) (w 0xe9452d42678bd2 0x35640c28e45138a 0x38f4153811701ae 0x1f8400482670492)) (q (w 0x279401481ef0152 0x84c0b8807100d6 0x17a413985e90422 0x77439887331912) (w 0x7760ee873281af 0x99e12486f10315 0x278465282e508f5 0x171403a89a70d7e)))))) (q (q (q (q (q (w 0x250204ac349012a 0x1d44d38a49023a 0x277c0f68266823b 0x99e49881191296) (w 0xd844d380070e6a 0x35c0ee8171012a 0x99e0038266812b 0x25041b0890d15f9)) (q (w 0x28c3b6811904ce 0x5c403a89a7023a 0x77405480950b8a 0x29e4269409581ae) (w 0x357a172c0db01fa 0x16aa294c4ab1716 0x14a43e2876587fa 0x33943dc80c103d6))) (q (q (w 0x9c18282ff02c6 0xb943de860508fe 0x1d4c4d380710f82 0x1efc03a873b00ca) (w 0x47424481710f86 0x2f8c55783ae85cb 0x278435f82ef0566 0xb941b083470692)) (q (w 0x5c43e3873b0b5e 0x2dea172c9a700ea 0x2504672836115b2 0x257408c826702ee) (w 0x269c08e82e50146 0x2a404a807100ea 0x2c204ac0d703ba 0x99c0bb89df1c6e)))) (q (q (q (w 0x19404a895d0232 0x99e06b81dd134e 0x169461d83a510f9 0x7ac03d85ab05cb) (w 0x9c0b1894119ca 0x269c03a80710bd2 0xd2c50c8346875f 0x1cec73083af0bd2)) (q (w 0x1d403282670f76 0x25406b81dd02e2 0x27741728b1284cf 0x84410989a70006) (w 0x2a7441e823485cb 0x36c0138d5914f6 0x1d403282e51282 0x258410889a7037a))) (q (q (w 0x7742f4809504ce 0x1cc204ac73901ae 0xf0461d40d781b6 0x56e0f6815a83bb) (w 0xbc469985650ccd 0x4e42db87e502b6 0xa9c72587ed0496 0x2f40ba8903072a)) (q (w 0x1f9c1088213012a 0x1f84541877082b7 0x2a405087dd0eae 0x16043f6807500ca) (w 0x2540698d33017e 0x99e0ad82110426 0x133c2538d251281 0x72c52185a505da))))) (q (q (q (q (w 0x5e44848b3114f6 0xebe10882f10426 0x336470f85af04fd 0x56c13383af054e) (w 0x2fa0adc2110426 0x4e40af42679ac2 0x12143fc826704ff 0xa9c1ca85b70b72)) (q (w 0x392a1d7c2110426 0x387c69985db03a6 0x84c1ca82a7075e 0x1d417243af8422) (w 0x84410980db1c96 0x3564054823485cb 0x87c00982c90012 0xbb410fc08302c6))) (q (q (w 0x29ec0e585a513e2 0xb9417889c90092 0x133a11ac2110426 0x29ec5b482ed043e) (w 0x84c17889c90092 0x3084699421f8422 0x8441098235043e 0x15ec484421f82f2)) (q (w 0x87c59882f11a66 0x56c1d7817902ea 0xd220adc2110426 0x351a10fc34b063e) (w 0x56e0ad873104e6 0x7541d3804500b9 0x8d62c0826f17ca 0x9be3a285fd1a8d)))) (q (q (q (w 0x12941a4415b82b6 0xf7c3a542e580e2 0x1e3a1d7c0a9063f 0x15845708a150496) (w 0x2fc0d9817f0b6e 0x1242ad8ad5031a 0x14dc17243df8422 0x13241ef8cd915c2)) (q (w 0x156c52d8ad50b4a 0x84410982f10092 0x1012172c15b075e 0x2403a8baf121a) (w 0x1ac4e280830152 0x447228a5b0b06 0xebe10981ed15da 0x7240e98a5b152d))) (q (q (w 0x72610983af15c2 0x16dc2dc835b0825 0x362c0a18a3b0a7e 0x84c57080bf1bee) (w 0x24ca0e4c1c9158e 0xb940e482110152 0x8420e4c15b0e62 0x16dc67d42e59266)) (q (w 0x60405782e50442 0x6060ad81c9137e 0x7263a485f90e7d 0x60401783af8422) (w 0x60639c80a902b6 0x311c4a986690691 0x83c05f821306c2 0x257a1efc17d0416)))))))) (q (q (q (q (q (q (w 0x2fc1ef8933072a 0x82c109820f0422 0x240c691420b82fa 0x244c4ee8608841f) (w 0xb940be820b072a 0x84413f80be8423 0x5f41058913041e 0x99a108c17d1ac2)) (q (w 0x11521efc17d0176 0x1344156896305ce 0x14fc623850d1a5e 0x158c2e1441386c2) (w 0x12144c18a3f15aa 0x2fc5d481d30826 0x14fc0a183df041e 0x8441b08c47015e))) (q (q (w 0x1ce41058913072a 0x2be0ad818102fa 0x3dc4e3415b8b6a 0x90c13180bf03de) (w 0x16ec172821304ca 0x61409b82488303 0x6040148ae11b92 0x2bc0ad82e50b76)) (q (w 0x34ac0ac82488303 0x7bc06980bf04c6 0x604105caf30052 0x2bc0ad82e50426) (w 0x16ec057415b8152 0x2a40418e528303 0x391452d8bef170e 0x16fc4898aed0912)))) (q (q (q (w 0x32f405f82631a56 0xbc51e80290302 0x56e0ad80af0426 0x56c05785b505c9) (w 0xf4423640af8152 0x60601481ee82b7 0x16a0f7c4cb0a81 0x380a02dc33116aa)) (q (w 0xabc5b0420f82d6 0x90e01783168423 0xb12172c0a90061 0x17d404c42c586ba) (w 0x88e2ff82228133 0x222a1efc1130e15 0x17cc2f044138516 0x12962fe86a688ab))) (q (q (w 0xc22034c5f900d1 0xfdc60b4309885a 0x14a62ff8b528a1b 0xc722adc5ef1441) (w 0x5c4393431d8bfa 0x176e14289b48ac7 0x2522f0c5ef1049 0x33f404a45f98d1a)) (q (w 0x1a360b889268cd3 0x1862260c43f0981 0xc45b946199c8a 0x1c9e0b8887a8d4f) (w 0x251a3c7c5f511d1 0x17cc4cd45f18be2 0x210e2f788be904b 0x29ba2fbc5f71101))))) (q (q (q (q (w 0xa146df45ff8bfe 0x6ae01881aa90f7 0x2be2293c6010a4d 0x86c11a412d825a) (w 0x17ee2fd8830846b 0xa62418c29118b9 0x57a14cc28d0062 0x4c0ee48818236)) (q (w 0x1a62c6806883bb 0xe3a195c28b0655 0x17bc490438f817a 0x17d62fa87268bdf) (w 0x26ca393c20d1565 0x18040dc488b8bfa 0x180625f8af08373 0xb240018e3f1821))) (q (q (w 0xd1a45fcc25181a 0xf12474c83d17a6 0xf9442149218aba 0x15342814927886e) (w 0x2a41d7454d882e 0xebc109871e875f 0x17f439f471f8176 0x24c606987308bfb)) (q (w 0x84c263857716c5 0x129a263c71f075e 0x240c62845779a4a 0x245238fc3af0426) (w 0x2f9439381a71486 0xbc405783310176 0x1baa48ac3af0426 0x340a13ec3af04fa)))) (q (q (q (w 0x131c39380bf1206 0x1bae1d7821314ca 0x36c05f85b11229 0x2a456049039206) (w 0x348465f871f122b 0x240a38fc3af0426 0x1bac26383af0426 0x2a413787930e3e)) (q (w 0x39843c544c78b6a 0x241c73146eb8f7a 0x5c438fc86f1c36 0x9bc6ca80a50dd6) (w 0x1d40578331098e 0x1bae05080a90e7e 0x34c12482a304f9 0x604263811902ba))) (q (q (w 0x5764d383af0426 0x57472485bb1965 0x84c37581811962 0x12220aec4c7075e) (w 0x29ec52184a7145a 0x30040ba89091662 0xcc41788915072a 0x5744d383af015e)) (q (w 0x9f406d879284fb 0x576054826f02ba 0x2e1c28e8aed0a85 0xbc10982ab1ac6) (w 0x82a137c3af02ba 0x2122105c3af0426 0x20c2d2826f074a 0xa410586190d12)))))) (q (q (q (q (q (w 0x60451e80110b7e 0x82e0ae83af0426 0xebc0ae802f0e95 0x9f66c5860084df) (w 0x9bc39f85f304e5 0x2e9428e853e84df 0x1d420282af196a 0x18240e984c915aa)) (q (w 0xcc40af86f1017e 0x27040528913015e 0x9bc398817d0142 0xebc109802f0416) (w 0x2892057c0a902ba 0x576406881312b2 0x2512105cd910e55 0x84e2c986f704c2))) (q (q (w 0xf4c70d84270eb5 0x9861d8847108de 0x1f12137c66f123d 0x1882139c753040e) (w 0x2102178c0df01e6 0x70439e43a583fa 0x365439a87370e96 0x33b440543af8e7e)) (q (w 0x203c31a85d8898f 0x180632987ff0fc2 0x20b2304c93d0f35 0x18663d587d503f6) (w 0x1fac40a888b1059 0x194e0fd80988c43 0x20ba337c4270fd9 0x1f7a375c76911ae)))) (q (q (q (w 0xc4417b466f8cde 0xc461b08d5885ef 0x11ea3c5c8d90fb5 0x2f7c50682c517ce) (w 0x84625f83610422 0xb161d1883b17d5 0x1e4e3ea83530f91 0x7ba424c3530f81)) (q (w 0xc4c17c41ef82f6 0xc4e502857285f3 0x11b42388351085d 0x8e400f810e9207) (w 0xb74027401f8476 0x43e4e28348809f 0x278c5e342c38586 0x14e42ee8a6285bb))) (q (q (w 0x12fc1628b5c9213 0x35a40d38cac922b 0x23444e64395872a 0x219e1b9886691a3) (w 0x24f61758537099d 0x167c2f2829f0315 0x2f9405f429f81f6 0x12fc07d88dd053e)) (q (w 0xc457f429f898a 0x167e63e86110952 0x2e449e8075100d 0x1f0c2fc87bc900f) (w 0x17e60b887bf0f72 0x17b4190868f09d5 0x2afc275c73b0bf2 0x16ac45b81f105a2))))) (q (q (q (q (w 0x61c053859f100e 0x16d405c81650062 0xd3424485b30aca 0x179415785870556) (w 0x11ec1ac80bd0b5e 0x2a409e81410b62 0xbac5cd88768b3f 0x29c2f545f98172)) (q (w 0x19d40188331012a 0x5940ba80310c5e 0x17942cf85f90a1a 0x11ec1b48331012a) (w 0x61a0bac13d0282 0x209a0bac1750152 0x1f0e3e987a913a6 0x1d9415280a7044d))) (q (q (w 0x2e405e81750b0e 0x11ec2cf85f90b5e 0x5d609e81410bca 0x1d945a181f109d5) (w 0x2f42c382b11462 0x13ae018834d0aca 0x1f543e88d550fb1 0xc40a287070642)) (q (w 0x1f445ec87d8900f 0x209a4a2c0310faa 0x12ac25784ad1a36 0x12d24a3c52f0a5a) (w 0x206440f860d09f2 0x14bc296894701e2 0x25142b981bf0e8a 0x2542f68967100e)))) (q (q (w 0xe341b4850d0662 0xc40c388b709d6 0x167c2fc8175015e 0x15942da812702ca) (w 0x16c424485b30bca 0x50423d834d0b5e 0x340c2f54141827a 0x18bc33a80a7045e)) (q (w 0xc444d80b9017a 0x2ab403a8b4a82eb 0xd941b0850d02ea 0x331429b817702fe) (w 0x16d405c81650282 0x11ec2d785b10912 0x111c2228ccc8283 0x1758282))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,148985033605126),(13,50179614501320403205255507223513284614),(15,6368939076971017257972522568499240),(20,136901748514995),(21,75264118786712700137881800),(22,4722803382066648432669),(23,139104932995265),(24,1572993),(25,68723839295536),(30,874024356756316928273650507805),(31,6368958884011645846577117779017768),(32,963221926042033300959301853199),(33,139104396050625),(35,954879131560116373),(39,5760432135305891039584357900853274),(45,76473745654659724246352064),(52,1035928528602734689),(59,14429905034),(61,9150620989088540393569),(62,1116992773347090489),(66,4612194984015730008106),(71,1824007880823758854),(74,639039),(76,1441220604597854264),(77,132503030833198),(87,1581239),(89,911232676960712175905661231149),(90,75264598474125007253766312),(91,222104838832168),(97,9298140883638609731611),(103,14462490573459618586630),(104,50180425800181033961131493015947657256),(107,127005875298350),(108,8633913996643820191879),(117,891425031574052344718489616454),(124,9335174030110903435433),(126,8929264587446643253417),(131,4722848401019082522671),(133,32340684347767820887670790),(134,17531121683048928624328710),(135,132505379922118),(136,9187347846251589001384),(142,129206509297839),(146,616564870211051010642616639692),(150,7383589410300383460056998363914283),(152,1950155953819623483),(160,9335065932173967499437),(162,27717009470),(163,1103514964244193426),(167,3288653839),(169,9150666051479267565734),(173,12987084355170791555159),(174,4908922549543589146268020377108518),(184,516155),(185,4132304886632685076520),(186,626472924107896623337211044013),(192,1121499123901980838),(196,1085484072322023622),(199,34758831188952601950732314),(207,480520577804869152488502464714038332555327),(208,36272091640008663909163026),(210,828762948898177171),(213,792357796324581029851909570608),(214,9298239982621621100591),(220,4169401059854355226653),(222,869293695874433163),(224,37782510941179012280967216),(228,16644833409),(232,12416524334),(236,309521584070576447955929595929),(238,15436816583),(244,9187568539678109270162),(247,1121528812326477993),(255,11806492703664504217625),(261,9297861645066738270270),(263,72544183090809514660061227),(264,9187564045425673248975),(265,567631201917651216325806397450817454456882),(271,13893214406),(272,1121529364297031849),(273,1441214007528095791),(274,1121523315305160857),(276,1116998273120780440),(278,1116994424628682904),(282,76473745438468248488345752),(283,7505387856700126030729720984199195),(284,1414163272303001642),(285,1414163272303001626),(286,1414163272302936090),(287,1414162721943142426),(288,127005874331694),(289,1139547611097399374),(298,133606837706953),(303,12765561280206010277917),(304,871585958027008468822969213008),(307,824257699667894444),(311,76171476905399716558889022),(312,74962256289190918019350625),(313,9150422813657874776121),(314,1044962122311065646),(317,1135012671898730652),(318,76171514199764861837574320),(319,103915661418669),(320,7018312956572696246457826399485978),(321,927844335696650318),(323,1085495617194115249),(324,36271648864101102483046444),(327,8486466157489234174016),(329,23287824446),(332,1441187619047702576),(334,2596457950851484368180362550378544),(335,5132066195198657317092247775617196),(336,9298167937122211668057),(340,220457719136328),(347,846782120068758970748452814854),(351,59485062437019035034756677438475403335),(352,827042477460455760500823244872),(353,1085485721925050569),(354,1085495068377948360),(355,74962330121229603585056975),(357,1121502422705242284),(360,599232500292505204447992463560),(363,132503433502889),(366,75264524615084520771281096),(370,1843329),(376,623994626214580098034163835014),(379,32039633637626512138633226),(380,55497418989722276008234279252146061382),(384,4908922549543589551652459980193842),(388,37782879876059936313393181),(389,130305953980587),(392,1085491219147350155),(393,8855220852088854003772),(395,9335174030109896605774),(397,114852675792881974466011165),(398,1855545175393804336),(399,16913268865),(400,576496490592534576),(401,75264635318065312367788238),(402,1116998272919207993),(405,4722830383870988599310),(406,940909693458729988909940834361),(409,136904768684089),(412,4722645732437975711782),(413,1504246261309063182),(414,61147003124512628533347499552801423432),(415,1504245711217672206),(435,828762946549137454),(439,138549002207256),(442,132503232192558),(444,916177787583101432530488442964),(445,34457559077345613054541842),(449,1053962173465280647),(452,1139547610023633080),(455,75264561580636857687212205),(458,8966203114338980913327),(459,132505983885488),(466,38690090862199910749888537),(470,846820508149536170097108516951),(471,623994323614131779302870958128),(473,1540279456911474758),(474,188022394642514),(475,856730678146176996341057290266),(476,188022394642502),(477,188022327492678),(478,940906974040123966614305194044),(485,1824024375511933004),(490,111228887008355488753393767),(495,132502896615563),(499,36271058496239748084465688),(500,12765664863547799822362),(502,1540294300586926150),(508,132502963167313),(510,136904298930380),(511,132505110650929),(513,136903761952921),(515,7600743172037384085561),(517,1121528812863414441),(518,8634058125027982229642),(520,1558296054712647754),(521,11142297321521979711530),(522,1558296054712582170),(523,1558295504352788506),(535,1837537373954220104),(536,1837521980522823709),(540,623996742093032377855321178280),(542,8486344547104015343750),(544,9187577545776375971992),(545,121510733349021),(549,139103053611165),(552,11437499272096421175334),(553,27717009467),(554,1585335794821455960),(555,8855491120847081283680),(556,4612208489316584243260),(557,106394770402078995073736791),(558,1585333595798102089),(559,8929264581400738447499),(560,12765628834750780792858),(561,8855419053355559501905),(564,131952804372529),(565,111829918476942290041921591),(566,1585337444088905816),(567,1585337444088905808),(568,1585337444088873040),(569,76171182131349388753494155),(570,109412398870107956041179215),(571,8560329705974331482318),(572,28724166703),(585,576496490592567352),(594,1585329197751664719),(600,4722875446807511941168),(601,13208413748962376736809),(603,9150512907648506642489),(604,7627077366491404415415201427030088),(605,316947410622438421332469669935),(608,1085494518890602715),(611,9298212975317508284491),(614,614085967374912069239392911422),(617,9150666051479267508390),(619,1099002567986659442),(621,63145347830456800377835441619514777626),(630,129204093018158),(640,599235825428872510129172832431),(641,13355924648408021327914),(642,111829881547431942942285874),(645,316949224232465717916732997680),(650,9187564032779745624237),(651,119854485659731),(653,1080994218401956011),(655,136901546647641),(659,36574175444400737622671416),(660,11806479219254303776797),(666,235851083300934),(670,4722875425365827190831),(678,60154584807748857885839356254906302490),(681,138548934615101),(684,8855301932278463569979),(685,113643639274792352479641625),(689,11806492703664504242205),(694,792356585258758943291015151664),(695,1747432393037717551),(696,297140974715081595626671513649),(697,576496490592567344),(698,921139219441970303187357696050),(699,1089998116705624230),(702,8966135550450710536373),(709,1135043461982617785),(713,4722888963653842223154),(720,594278926599015239825683587153),(726,9187577554574884929689),(748,38689611206323248063561770),(749,11142342363015744405542),(752,37783396492986989851140125),(753,8486484121854260568154),(755,9298086840439994327101),(758,28455206974),(759,4612231017211466842174),(760,4612208498113751253054),(762,563009333223759931),(763,4464621029225822404656),(765,596758433233301089616807837752),(766,15033442417),(767,96722588789153246367694908),(768,5111761502069503500065462410526762),(769,213856219643910),(770,1035945575932575878),(771,61479310120983581885907971940762877992),(772,9150449853955188408377),(773,224851335921670),(774,224853617901608),(775,3449143),(776,75264192533143952200892568),(777,576514084792041534),(778,3547451),(779,1121502422705283248),(780,9150666030035837517881),(781,3099395317540793450536),(783,3186971),(784,74962256262181963698995262),(785,3514653),(786,1121523314097250473),(787,216057524879400),(788,5050916748228279694518374927679548),(789,220455571390504),(790,216059672625224),(791,28992077886),(792,1819489987075645487),(793,1914089222441812010),(794,9298240005718076661856),(795,8892339547163059257496),(796,6936818044912748806290),(797,74960522092585459421347997),(798,9298276038911934242894),(799,131954280636463),(800,106394327400965611138441274),(801,792357796103220073476047437872),(802,3547439),(803,623996742093032377854448754860),(804,38689205305894383349358621),(805,8855473083357954695207),(806,2892087),(807,4722848421910810181674),(808,37782916774043986778587184),(809,11806479223652350386231),(810,66524816007216),(811,3547447),(812,36269877760486248263516184),(813,3350841),(814,3383611),(815,3416379),(817,28186771518),(819,4612208498113751007292),(820,3800466176732373319743),(823,9298140911124588765262),(824,9187491979034602627275),(826,3547457),(827,626472924402985975673557475504),(828,7626978365443625745080110658600985),(829,3187015),(830,218258695880776),(831,222656742391880),(832,130307833077937),(833,224306009833544),(834,11806479192865622130736),(835,8265123242997524987979),(836,9187564044322335940742),(837,3383631),(838,436884901942657053),(839,3481935),(840,3514703),(841,3187027),(842,777492238729148972721857060906),(843,9335174031208602861721),(844,3449175),(846,3514711),(848,11585037196439035723823),(849,3383643),(850,8633913992795529773191),(851,74961887183172657987985472),(852,12765583798203610259485),(853,3514715),(854,127005338452103),(855,1135009371148263485),(860,7121294495597676847276),(861,316944992623171196288982704190),(863,64685206127272410331078795),(865,38689869393186286123597850),(866,67706708771828323725066298),(867,3449191),(868,8633913996085943459883),(870,117659959230603),(874,3383659),(875,3416427),(877,3481963),(883,563003285842886718),(885,68460353465172287774693975991874232382),(886,103370832354893808502767703),(887,1058442681200779430),(888,12685009069),(890,4722911475605067776056),(891,3416435),(892,75264524642109965081100456),(896,205064556347464),(898,623996742093032377856596467912),(900,131954281717937),(901,132502896615594),(902,127008023109834),(904,129207046373583),(905,11585118278274758623261),(907,4612231017210392854588),(908,309521584107542002496432513086),(911,623986463087249809726000201790),(912,3383667),(913,4722929496601989447742),(914,562985691710357533),(915,76473745650164369345388712),(916,316947410474810426097557692478),(917,576514084792107070),(935,9298167937124090740825),(936,4612231017210124419128),(940,623997044324487282064853745838),(946,1121523865665241272),(953,5050916748232006472816148891484312),(962,33853797224871843798065196),(963,103371422700298190545748056),(964,105565331505215),(965,623979812408619250552792399920),(967,4612203968122623295543),(968,8486466114601301434430),(969,8855365002463449587776),(970,8855446079355061403737),(971,576494840922431538),(972,1072111691360620170398830813226),(976,626472924513770026206316077244),(982,59822521210098784730594229708680224808),(987,9187573055923462873261),(993,6490985162157264901185089604927536),(1003,36271648864106050285371436),(1012,7505090787060779112545627602010162),(1019,9187573055923462529205),(1020,9187573047676252905653),(1021,1085473625686343726),(1038,75264524642103368145567896),(1042,563003285641347101),(1045,22482518078),(1048,517249968773450285720801619279105248075823),(1049,103916399624367),(1051,15975425339125202829350),(1052,100949475365906288218857546),(1053,14832836817),(1054,13893189833),(1055,118761685925959),(1056,4722911482202137542712),(1057,37783396492990289057349692),(1058,136905573990457),(1059,126456051392551),(1060,8855274878243026100282),(1061,9150621011627119288416),(1062,9150621011629736509529),(1063,27918336062),(1064,9150666047626010296409),(1065,12987624804170586660956),(1066,3449209),(1067,3088705),(1068,8486470650642830844038),(1069,9335174032310597722319),(1070,28723642430),(1071,76170370280882236046180414),(1072,1085473625417834557),(1073,4464634536726706651192),(1074,8892199941622327533721),(1075,316949224343263281998092230681),(1076,4722884429266077171738),(1077,1824026575072108616),(1078,7708172398800220013494626989596701),(1079,576514084523606078),(1080,3481959),(1081,1914121657766395974),(1082,34714700495735221733825297156590293775344506044445),(1083,1117024664621293736),(1084,9150666051479267770566),(1085,96723215973956399202271279),(1086,119311240388806),(1087,101167352037514),(1088,129205167063215),(1089,954876934080757899),(1090,1630361895557636173),(1091,37480722275684918531293224),(1092,129205167055014),(1093,508960090113040446),(1094,38690238400125353480118301),(1095,1441214007528063023),(1096,8855419025868775497821),(1097,616566985867709923647262564411),(1098,562985691509047338),(1099,13960339527),(1100,1035927981598785670),(1102,102266795728959),(1103,11142315338119512449038),(1104,1085495068646342832),(1105,113812808974422),(1106,8043712770668483002454),(1107,4612194984016132833342),(1108,11437526296992653131814),(1109,36573880323514957748928556),(1110,1085481323408703627),(1111,38689869460746876463071270),(1112,132506722082992),(1113,4722888963654916128830),(1114,436884901674221593),(1115,1044962122311065775),(1116,559606930624056423382736355374),(1117,1121523864993988761),(1118,103372086837123639960862807),(1119,69823804979456633566838958),(1120,11806492703664571375664),(1121,3514721),(1122,981904030141407378),(1123,576496490391142429),(1124,1842034374364004401),(1125,886434588447054839993682411584),(1126,309521584070549411514892550173),(1127,2892123),(1128,12802558334100885135386),(1129,1837521980254511180),(1130,544988887132012606),(1131,1020135437826175646525613916185),(1132,4612194984014522073136),(1133,563012080190840879),(1134,139103322218696),(1135,4722803382066648408093),(1136,1842040971433844776),(1137,38689869415704284260597785),(1138,3383607),(1139,75264524642109967430238414),(1140,130306356666570),(1141,1053956125547257994),(1142,2810167),(1143,3383639),(1144,38689869460746876731506730),(1145,4722830383871055749134),(1146,4722659247085215596569),(1147,9150593984536427307062),(1148,2892119),(1149,3416445),(1150,563003285909995582),(1151,9150593972441799458873),(1152,576493741612023834),(1153,123323420685049545634807887),(1154,213310893555784),(1155,563003285104476189),(1156,1085496168627806416),(1157,8486511180284925698087),(1158,1135039612953682121),(1159,8523413684433464967302),(1160,842269349062525062),(1161,1085473625686343855),(1162,76171514204273961841959112),(1163,986402131471908998),(1164,13577348635934797389872),(1165,576509136654090302),(1166,4722830402015615115326),(1167,106394770402076796050481243),(1168,9039999095636198351046),(1169,9335174030110500782264),(1170,8855301942727851442342),(1171,37783396492990286909382681),(1172,544997681681326127),(1173,9298028305192797995054),(1174,1139547611231748312),(1175,62126769537071),(1176,100616656707630),(1177,138555109933185),(1178,108208048162776981355307078),(1179,6863017558368784269427),(1180,2941271),(1181,9298212941231439978587),(1182,1049465171041722536),(1183,1044962120432017583),(1184,127005875364010),(1185,4722884429816101527578),(1186,911198831170329078187952701488),(1188,8486340029205837258813),(1189,102816082608267),(1190,111612242813067),(1191,864793938631483456),(1192,9298212941231439749181),(1194,1058451471387484224),(1195,1523775),(1196,8634112177563386011744),(1197,1040455772629491847),(1198,102816149790859),(1199,9335169526511208628397),(1202,1080987070435549382),(1203,3481969),(1204,1135030266030686301),(1205,777502512753720606170252984367),(1206,131956429463761),(1207,103371644061172647422779471),(1208,67707852753721205614714937),(1209,9150666050929376960608),(1210,120410483581133),(1211,3449203),(1212,1053962173465280650),(1213,132502963200105),(1214,9298244509318241452204),(1215,76171219020309195453202601),(1216,72846304045475188767580299),(1217,623996742093032377854448730280),(1218,864792845160399020),(1219,1121528813870399654),(1220,26901698881742490174849064),(1222,8486484158686758821927),(1223,106394770402113081545064545),(1224,7084387452663326171179),(1225,5050894460773731803735195015110694),(1226,14429536390),(1227,1761418),(1228,98967926169768),(1230,132506252378321),(1231,34457559077345613054541851),(1232,9150670554525783621741),(1233,91277847263391892178780174),(1234,12282052742),(1235,1499274),(1236,9298194954321929101383),(1237,37783101309053563100954672),(1238,74961665804228828026634297),(1239,13960339591),(1240,13651153631026661179442),(1243,1499222),(1244,1053944579131490442),(1245,1116976274834137143),(1248,76171218835662161023672476),(1249,136349642858551),(1250,132505379938511),(1253,13208332681418425950255),(1255,1117015859333111863),(1256,129207314800838),(1258,1121528812863496361),(1259,1035925232752582790),(1260,1121515068766822581),(1261,1117027414004408500),(1263,11745444009),(1264,120410483581067),(1265,9187564039927309738191),(1267,1103514961828012178),(1268,4908897787114624135368617537175610),(1269,10268786822),(1270,1253514),(1271,139101912785034),(1273,123709823778905),(1274,1139534415280079048),(1275,38689574245281106435366974),(1276,1843224),(1278,114852565094406981922807837),(1279,1085491220020134095),(1280,123707943551004),(1281,131945757810735),(1282,131953072807985),(1283,14020088508102268911676),(1284,1116998270905163831),(1285,13577366650333239574576),(1287,7084252354570109820987),(1288,9187564045424398033101),(1289,11437274093764252844057),(1291,134704738697416),(1293,132504104607790),(1294,9298280542513307254996),(1295,123709890977992),(1297,8634112159971199967296),(1299,131956429406289),(1300,9187577558973267247304),(1301,75264487681049131083939979),(1302,129204361674891),(1304,123709286916303),(1305,1085491219147604039),(1307,37783101309056311812931632),(1308,8486340029207381065789),(1312,11621863147636018077725),(1313,14564311239),(1314,136905573990569),(1315,7261672156419722481872720093634607),(1316,1058472370632253579),(1317,1837521980254421017),(1319,37480832969660159670714408),(1320,4612122917624525439038),(1321,127007620407462),(1324,1135037413930541228),(1325,1121530463808970936),(1326,13356005721448725102666),(1327,1121528813870252208),(1331,8523206506205483950226),(1332,8892375597952793968813),(1333,1044962122311000233),(1334,13577312604388663763017),(1336,136902151184556),(1337,1085494518957400233),(1338,1121530462734844057),(1339,74962256293718160435437736),(1341,1121515066753458342),(1342,9298244509318241714380),(1344,1121523315976298665),(1346,1058459725509836934),(1347,9187446934790850674869),(1348,9187564034978970435768),(1349,623997044324487282614945054891),(1350,132506252337354),(1351,8486475169637500305608),(1352,12987084341976249262157),(1353,8929061901823307538601),(1354,1121520017039089872),(1355,8486331036855090659496),(1356,29319808793404828972982298),(1357,130307229155533),(1358,9187564043223428407462),(1359,136901614297260),(1360,13208413754460270772294),(1361,1085468127255675049),(1362,111225787599529898595065903),(1363,13429788193594314154028),(1364,1121523315976364201),(1365,1121498023584923801),(1366,8560329705974331457736),(1368,1121530463808970968),(1370,6937208072123024176724667607556183),(1371,50180425800181940729301195231133532202),(1372,38689205310397983312445510),(1374,114363102445643),(1377,1121530461929537689),(1378,1540350927046377559),(1380,9150670557827942711495),(1381,12013617286),(1382,1040450275608510671),(1383,1121528814205984976),(1384,36574286084320138648584217),(1385,11806425149669825175577),(1389,9187573055923462799573),(1390,12618090917005437362255),(1391,76473745650164372164190415),(1393,14631510227),(1395,596758433233301074223645048888),(1396,1121528813870252205),(1397,103371201321342812893675584),(1399,9187573055923462873301),(1400,76171514199765411257778348),(1402,9187564045425672847533),(1403,284758551638698843234070356047),(1405,8486466158589753491590),(1406,8486466158589753491595),(1409,188029843734615),(1410,1666466560019808338),(1411,123709756661965),(1412,37782510950181812616658984),(1413,63140926257732844179407098236942032968),(1414,13651626506238756216882),(1415,916146359274931756155043266610),(1416,111225787599529900205940815),(1418,1080987070167113926),(1420,75264524642109967228846280),(1422,136903694131257),(1424,1139547610493460696),(1425,118761684885575),(1426,8929206035155875692742),(1427,1085494518957547718),(1428,1085494518957662409),(1429,1121523315976626377),(1430,132506990485703),(1431,132506990485680),(1433,14161100934),(1434,198465338834984),(1435,9150593952648576835612),(1436,127008761258150),(1440,1121529912375124149),(1441,1089990971021205705),(1442,4722848400468722704410),(1443,136904768422005),(1444,8929061902373466005673),(1445,8560329705972183711912),(1446,136905573728345),(1447,136905572950073),(1448,136905574121529),(1450,136903762043084),(1451,1121523315976560841),(1453,9298280542513307295960),(1455,9298280542513911234761),(1458,227055057428562),(1459,1441220604597854256),(1460,1139547610493149365),(1461,1135044011537080521),(1463,1612416766616059942),(1468,1121520016703463627),(1469,72845418493649617669030027),(1470,842273747645841542),(1474,227055057428550),(1475,9298244509318174679241),(1476,9187573052624927908041),(1478,1044962122311327951),(1479,864759854173741120),(1481,9335174029561080512725),(1482,1842071214915747880),(1483,98967791960234),(1484,921139219441970303187357958226),(1486,1540284404713799705),(1487,1121523865060548665),(1488,1540294300586934359),(1489,9187568539678377894089),(1491,1612398074985767010),(1492,1085473625216540847),(1493,63140926257734053179022696360545189960),(1494,1040455772025577647),(1495,129206576603275),(1496,9298244509318241714379),(1497,9187564043225576104141),(1498,9187564043226247192749),(1499,129206576603341),(1500,1085495067505270953),(1501,127008023118031),(1502,9335092956520846590159),(1503,12322906976431257542726),(1505,1121515066015031413),(1506,9335174016365196017848),(1509,12765664862997775466522),(1510,9150666051479267909830),(1511,134702590951592),(1514,1121530463137489065),(1515,12618090910408166268998),(1517,309521584070535900716010537016),(1518,3394610784962907553862),(1521,14564319433),(1522,1139547609419415733),(1524,12765583798204147130397),(1526,1121528813467541680),(1527,1121528813870399686),(1529,1085496714893582504),(1530,9187582063123053093072),(1531,106115220611121),(1532,544757697290793402271456706700),(1534,7933036814229268684846),(1535,131953543487662),(1537,1049465169229701254),(1538,106115557187752),(1540,94905289007702009469853725),(1542,1040455773166624934),(1545,9335169526511208620205),(1548,896344759033901351275193958474),(1549,9335106457972940046507),(1550,130304208887976),(1551,11843327642267988451354),(1553,75264635363109004216041653),(1554,69823804979453883109982342),(1555,31131758528153741401669642),(1558,1080987070703984842),(1561,70730646913613845308473515),(1565,1035947225669755014),(1567,1121528814205796553),(1568,12215238719),(1571,1085495068646301872),(1572,13577366650333306880080),(1573,1121530461661241528),(1575,851283145722814630),(1579,8523413693231168536710),(1581,9150593984536695742522),(1583,127008760971335),(1584,128104917229737),(1585,995415378779332754),(1588,12886392895),(1589,1135026963334570077),(1591,102815948431406),(1592,1080987070167113930),(1593,7600743172038122463310),(1594,9150287705671201398812),(1595,9150566928848098377817),(1596,11409866798),(1598,105565600006207),(1600,8265123232005697019962),(1601,9298280542513239957673),(1602,12886327359),(1603,14429921343),(1604,12885418031),(1605,1121530463204679852),(1606,16980459747),(1607,981884786002575423),(1609,101716906614955),(1610,846779546498138282),(1611,8486321992267675230262),(1612,9187347846252192981163),(1613,846779546430947475),(1615,981890284097585215),(1616,1135012671428460607),(1617,12885418039),(1619,127005405601927),(1620,11812593799),(1624,9187577558973266985127),(1626,123159598211278),(1627,6789226075725338370219),(1628,1585329197751697487),(1629,12416573609),(1632,1121528814205984944),(1634,1085491220020134100),(1635,102816149790893),(1636,13355929156955920621615),(1637,7261399777570449922909246547361830),(1639,9335151509361906786461),(1643,9150548933144977547322),(1645,9150566911255912357917),(1647,1008923974476701785),(1648,1117015863091470423),(1649,1121528814205788361),(1650,70428415458710187276583046),(1651,34156102444244244965580829),(1652,1117015867252736089),(1653,15637799081),(1655,7896134288640320413774),(1657,118209782038662),(1659,8634085116382599127127),(1660,1053962173465305226),(1661,9298280541963685331113),(1663,8560298174177856389209),(1664,1121531011081502901),(1665,599232499111769452597506064552),(1666,1008925627905581208),(1669,38689869415704834284912727),(1670,3579060207452397510681),(1674,128105185665196),(1676,13208386729564038815782),(1678,74960522106096258035064984),(1679,128106460790951),(1682,16242204843),(1683,130305752514731),(1686,120960977551443),(1690,129206240805039),(1691,70730646931632093517660294),(1693,9335174025159879524520),(1694,11812552750),(1697,8486466127797655748697),(1700,4949432886693967323635782427803794),(1701,119857237205085),(1702,1035941727306178694),(1703,7859263338288086687922),(1704,9150404784419448447030),(1707,842273747780321437),(1708,114363102224523),(1711,12618117945200271351833),(1716,1040432681274720431),(1719,9298280542513306992820),(1720,34760196396652087762092057),(1721,8486430115490425069607),(1722,1396179110363332663),(1723,9150404801458388541468),(1724,133047014580307),(1725,9298276025712023183453),(1726,1135026959375073342),(1728,11812519982),(1729,138553095626845),(1731,8117414163180929843339),(1733,1121528813870096557),(1735,990912329109119178),(1737,9187527987483609186358),(1741,842267148361449518),(1744,83567246254135),(1745,100065759207481),(1748,83569393999959),(1749,127005875322926),(1751,1139547609419391129),(1753,70126220951324129169359015),(1754,136343804387383),(1755,12618550336945597931607),(1758,136351656190009),(1763,138542827675707),(1765,130306088231117),(1768,1121528813870317752),(1770,8707655931444491026493),(1773,9187564034979037544632),(1777,8634004053787322966044),(1778,8855491110951476633678),(1779,9150512902143969075257),(1780,111829881506892948957519927),(1782,2072690),(1783,9298244509318241558704),(1784,9298212975316300472413),(1788,108203104088588605979025455),(1789,9150639005135377129515),(1790,8043708259925653831707),(1791,83571004416057),(1793,8855491099955487432747),(1795,1139543209829400749),(1796,9150512885652569923662),(1797,9150422813660022513722),(1798,1139547609419407541),(1800,9298275989428407902297),(1802,9298086840441269624910),(1803,9298239962829606887517),(1805,9298122867041077305433),(1806,8486186877131357364311),(1808,616568194535689516738900566168),(1809,1532018),(1813,8117414164280441471115),(1814,2072639),(1816,9298212957725321977899),(1825,8634040080387332194393),(1830,8486484144393913065499),(1832,1040455771018895529),(1834,102816619552939),(1835,76171476923427309207920729),(1836,8265105217604838694970),(1837,8855401009271242760281),(1839,8634085150470546735193),(1840,7896044216647773003834),(1841,7895909108658951888924),(1843,1794111)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2527455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b0c2da83491bf9 0x112421082e5012a 0x1d020c3c141087e 0x24f4254818715ee) (w 0x10840ba88dd05ce 0x1cf43a181410172 0x5d66f68141087e 0xb9c0ba8b250e75)) (q (w 0x10fc2d7844511ba 0x50459085b10282 0x5d6179833a8283 0x61e15c847f1541) (w 0x1f22117c4f71891 0x1f921b2c77104a2 0xa4c14043698212 0xf6446b42818062))) (q (q (w 0x111e0848900871b 0x12d63ad81f90f99 0x13ae39e85d90e85 0xc414b82230c31) (w 0xafe15f848e89f3 0x81c3b580af0edd 0x944480450d83fa 0x352c395459f811a)) (q (w 0x1436286874c8b5f 0x297a2f5c2d90d05 0x24143a480411436 0xd441ee83e50d56) (w 0x1cac42e834d069e 0x432020c72d0c26 0x22c0448129029a 0x11842708a0b001a)))) (q (q (q (w 0x1a8c36a8967177e 0x32e435886b70d16 0xcc43a28a2709ee 0x436179873f086e) (w 0x224075847f06f5 0x21c431684610d9e 0xf741e983e50d56 0x17b41a78351066a)) (q (w 0x184c3958a5110ba 0x43429080410e82 0x1cfc21b85f30462 0x2d7a020c72d05e6) (w 0x20fc19f40eb8a8a 0xf1c1e986910e76 0x1cd4020872b10ba 0x17cc20886a906da))) (q (q (w 0x1cb4179873f086e 0x10639f85f30526 0x1ac4086868b02e9 0x1d145138cb919ce) (w 0x43639f84370662 0xe2020c0a50081 0xcec5df800d0002 0x22c04486b10d16)) (q (w 0x61798a9908de 0x173c01cc5471c45 0x1b5447d841109ba 0xbcc35886b30d46) (w 0x1cec64389128113 0x11b40f783d3180a 0x14fc27a8089123e 0x2943968001069a))))) (q (q (q (q (w 0xa2c620873502fa 0x2bc399804102e2 0x1cfc21b85f30b8a 0xe452e4001821a) (w 0x605480008073 0x10607880e90921 0x226660832914bd 0x1a12045c2af1421)) (q (w 0x41c19c866b03b6 0x4361298109028a 0x1ef2094c5f30e45 0x1ea2118c7bf08fe) (w 0xf444374293992e 0x226400a8382866b 0x424209401582c6 0x330407986f88677))) (q (q (w 0xd8431f433f930e 0xe0e2558df886f7 0x1cda230c3070695 0x12a45d34547815e) (w 0x18661e38bd68bf3 0x204440789591831 0x208412e87788c5b 0x1b3e0b283208d17)) (q (w 0xc82109c213109d 0x236c40b46d5940a 0xed2391c7bb1022 0x5946ea48078d3a) (w 0x18ba41fc29b052e 0x2bc0188331012a 0x36600180d89137 0x10f246eccdf15a1)))) (q (q (q (w 0xbfc0c4443d8006 0x24061e28a89073e 0x2bc40018c0302c1 0x5f40af81390246) (w 0x14942fa41399226 0x1cc2292c0330c26 0x142c46a491f9952 0x24f60b5828d1912)) (q (w 0x2f2a4a3c5bb0d5d 0x2ca24a9c2f3011a 0x29f415882e31242 0x2ac449682b11712) (w 0x12fc0448b5515b6 0x30340088c2485c7 0x24b610f82b09243 0x132e2658bb90b55))) (q (q (w 0x1042496c2c91259 0xdfc49648cf919e 0x4c62b4961959a 0x15de692857712c7) (w 0x2eb24c5ce1d1019 0x1d44b1c0db12c6 0x315a4cdc0950662 0x4c08c89b3932a)) (q (w 0xa724dac4a702c6 0x266a14ec7af00fa 0x16fc2dd899b8912 0x26f66348c8512ae) (w 0x16fc674807b0601 0x2e5a180c18d0052 0x27c180824904d6 0x4640518d570b76)))))) (q (q (q (q (q (w 0x269c03a85e90006 0x31a420489bd12ae 0x17a64de87408603 0x16ec1798d7917b9) (w 0x2542f482b9085a 0x1a6a4dec5bf0e86 0xeec08c816310e6 0x1dfc1b9847f134e)) (q (w 0x25415c89bd0ef6 0x17a42df85bb0602 0x32144ab8c69136e 0x17a60578c408603) (w 0x1b3234dc5bf12ad 0x43a1477f990e 0x1cbc180869b012a 0x25f2000c3010142))) (q (q (w 0x219405f4301998e 0x1714137469b980a 0x16ec409426f8002 0x198c42a85970ace) (w 0x9bc3d28815139e 0x12a405780011266 0x9be05285c50602 0x30140af8c991225)) (q (w 0x9be2e2826f19f6 0xc062f984270c25 0x1240e581810365 0x374454b85a701c2) (w 0x108c1a886828093 0x2a44525872b10de 0xc820d9c85d1186 0x221a2ddc1690406)))) (q (q (q (w 0x18dc0b045f38632 0x9be0be826e8c6f 0x241a409c15912f9 0x8740ea487386a6) (w 0x24ce0d48008910f 0x26f657484bf08ed 0x26fe1a5802712f1 0xb4c302802719f1)) (q (w 0x199c0e18492938f 0x2a2a0e1c8c911c2 0xb7c3c249c9897e 0x58468f83488f0b) (w 0x1a0414f49cd8a82 0xb1c1f783490282 0xa7e24482c9171a 0x12fc52f8c4708ed))) (q (q (w 0x274e6c58278939f 0x15524eec08d0edd 0x180c33e819506e2 0x142452786df0dc2) (w 0x3409980ef0a46 0x55c19c82db003a 0x21c431786451a32 0xc5442786f70bda)) (q (w 0x1d6a00ec47f0c9e 0x17040cac7690002 0xdc60b887530b6a 0x199a284c9b90e61) (w 0x7d4455467d8ace 0x37bc68e897c8dbf 0xb0a370c0af02fa 0xd845dd42c3855a))))) (q (q (q (q (w 0x20ae4158bbe8def 0xcb6129832d0131 0x241223ac47f08e9 0x22524f2c423084a) (w 0x17f43a249f18332 0x20144488d708bfb 0x1d6c1ec880893f7 0x28361dc83bb06e6)) (q (w 0x1872508cd4b08d9 0xb9418f461d91ca 0x72601781c8863f 0x381a50ac2b31579) (w 0x2bc05e80b90c76 0x72418f463b805e 0xd22018c2e50062 0x72626882e706be))) (q (q (w 0x1282173c5b90e8d 0xc42fe431f9b66 0x2d7c158403185ca 0xb960178b4113b2) (w 0xd7e40b8d711015 0xf1c1f78ba10e75 0x17f610d8be48b73 0x127c1a4853710ed)) (q (w 0x20d4000880890ef 0x27dc2e388b29433 0x42f686db09ba 0x1f522e3c03105e6) (w 0x28863ed87d30cfa 0x12c205acae90169 0x232c3ea44b18062 0x6640f9801e9197)))) (q (q (q (w 0x5dc3774a2581da 0xc14221841e8ddf 0x28d62d8874a945f 0x16aa0c2c1490309) (w 0x12245a54a3b96de 0x69c3a34a3d8b62 0x15ee2bd8746834f 0x1d1a2dbc5b70e8d)) (q (w 0x15142c244838906 0x161e2a285868b0b 0x12222c4c5450b11 0x157c3a344898a8a) (w 0x15862b087468abf 0x1d1a2abc5570e8d 0xc414d455d8aba 0xa5601882948537))) (q (q (w 0x11c20d8c5450361 0xc423644718062 0x1666018859888db 0x16522cdc0310b35) (w 0xc42cb45958062 0xdfe1bf87468b2f 0xe1a1c0c3810e8d 0x15141c543878a8a)) (q (w 0x14b6018852c8717 0x17522e7c0310b9d 0xc429545d58062 0x174601885d08a57) (w 0x174a237c03108dd 0x15142e145d38062 0x6d62a281b48b87 0xa5a2bcc5790e8d))))))) (q (q (q (q (q (q (w 0xc429742978062 0x230601888c08a5f 0x276a243c545090d 0x151450e49db8a8a) (w 0x1cae018872a943b 0x2ae23cbc0310f2d 0x15145924a3f8062 0x293656d87469497)) (q (w 0x51252acaef0e8d 0xc442041458062 0x12e601884b89083 0x198a317c0310c5d) (w 0xc442746638062 0x2176018885c909f 0x27da2f6c0310bd9 0xc443649f78062))) (q (q (w 0x2236018888c90db 0x2daa52bc0311755 0x15145a14a618a8a 0x1ca6018872894c7) (w 0x114a01ec0310079 0x15145d144538062 0x7fe01881fe94cb 0x342a12ac2550e8d)) (q (w 0xc44374a6f8062 0x23d601888f490df 0x22ba53cc54516b5 0xc445948af8062) (w 0x231e01888c69167 0x1402309c0310c25 0x151464145018a8a 0x136e01884da94ff)))) (q (q (q (w 0x15ca083c031020d 0xc446f45738062 0x2ce01880b291bf 0xce2478c03111e1) (w 0xc447943398062 0x2a0e0188b0a91e7 0x12ea22dc03108b5 0xc442944bb8062)) (q (w 0x67e2a2819e90a7 0x21d24a1c0311285 0x151416348758062 0x2a2e2a28d02858f) (w 0x263a324c0310c91 0xc437a498f8062 0xc6e018831a8deb 0x22f254cc5451691))) (q (q (w 0xc413848bd8a8a 0x1ee018807a84e3 0x1d1a07ec54501f9 0xc4195457d8afa) (w 0x133601884cc8657 0x18f22b6c0310ad9 0x1514110463d8a8a 0xe3e2a2838e8443)) (q (w 0x1b0a548c0311521 0x151454946c38062 0xc8601883209527 0x1d1a168c54505a1) (w 0x15144f34aaf9682 0x1a5e34b874693cf 0x27a2434c03110d1 0x158a4f4c0310a8a))))) (q (q (q (q (w 0xc443d45638062 0x238e01888e290f7 0x2472285c0310a15 0xc4327491d8062) (w 0x176601885d88c9f 0x56a35dc0310d75 0xc448d415b8062 0x1e4601887909237)) (q (w 0x1d1a130c03104c1 0x15146b747f78fee 0x7a62a281e89567 0x1d1a3f4c5450fd1) (w 0xc438f47b78f6e 0xc42a2815c8e3f 0x82e018820a82bb 0x117a2c9c0310b25))) (q (q (w 0x15140a3445f8a8a 0x1fe63fc8746828f 0x16ba275c03109d5 0x151414045af8062) (w 0xc4e01883128503 0x124a2cfc0310b3d 0xc45a244938062 0xe9601883a49573)) (q (w 0x219a481c0311205 0xc43e148678062 0x1b3e01886ce8f87 0x16ea4a3c9470e8d) (w 0x151448a45bb8062 0x111e0188446922b 0x14f24cdc5451335 0xc436a453d8062)))) (q (q (q (w 0x149601885248dab 0x24f214ec0310539 0xc4109493d8062 0xc40d942138a8a) (w 0x25864b087468367 0x20fa024c5450091 0xb8c3a3483f8062 0x436018810c85c7)) (q (w 0xb22bbc5450aed 0xc40e1402d8062 0xa7e2a2829e8387 0xcd21cac3950e8d) (w 0xc400e43358062 0x20ae018882a803b 0x2842196c0310659 0x2d43a340318062))) (q (q (w 0x15162a28a3c816b 0x1f3a3a3cdbd0e6d 0x4242ed47238e46 0x28463dc88051006) (w 0xbc0be827d1225 0x1eec36d803884fb 0x22342f889f70bda 0x1f8440786350d0e)) (q (w 0x205c3ff80011022 0x28f630786628073 0x46504abb83ce 0x440b4abd993e) (w 0x336c40a4abf8ffe 0x2b1e23f85029583 0x2b463e887cd0f92 0x313a2a6c2f30a99)))))) (q (q (q (q (q (w 0x5f46028def01ee 0x2e44bf4ad58b7e 0x2b5e6638a7092ff 0x214c40b4ad982fa) (w 0x13340a286b104de 0x321c56c85c112d2 0x2a40528ad51226 0x9be2da85bf0142)) (q (w 0x2b563d180010f61 0x216256cc6870c59 0x2b6e057885980e6 0x6340f181fd1431) (w 0x26d415180c10492 0x195c4cb811912ba 0x2b540ca898f0d7a 0x170405780a5157e))) (q (q (w 0x16fc2448adb058e 0x78e2da8e2304de 0xe630980390eed 0x289c2e0896903c6) (w 0x388c2448adb058e 0x16d413785bf0142 0x25a401c41e38152 0xef45fb8a0a8073)) (q (w 0x321c3a58001100a 0x1acc47d86b712ce 0x16fc01c8abf08de 0x289c05085c112d2) (w 0xef613785b50152 0x1ace40180011051 0x16fc2e08039077a 0x16d40548a270142)))) (q (q (q (w 0x184c40b403984de 0x1ade0a28714877b 0x24b44b289d90379 0x2cac53f82c90012) (w 0x2164054806d0912 0x16d40f180391c46 0x16fc057807304de 0x6f60fc84928073)) (q (w 0x1cda0f1c1450e0d 0x762137c1650ae6 0x7663aa87d9064a 0x169c3b783c71049) (w 0x1bc405f81d304d2 0x7940c681f10492 0x2e3c0ec8a3d03ce 0x15cc3e687db0f9e))) (q (q (w 0x2af471189df00ce 0x170403a80390b6a 0x58c060895d02ca 0x1eaa0ecc9970232) (w 0xa7447d8629140e 0x1e9414c84270cda 0x1e743d487a30f62 0x16fc711806703b2)) (q (w 0x2af403981191132 0x170403a80390b6a 0x7664cb895d02ca 0xfbc5038d930c21) (w 0x10b433687af11f6 0x1ec43b58299119a 0x2af43ce87a90f46 0x347c0f483c4853b))))) (q (q (q (q (w 0xfbc0f2861103e2 0x1f62336c0c1147a 0x1f6c5c7866d0e2e 0x1cb414e88f50f9a) (w 0x19c00381d90146 0x2af471185bf13be 0x5942e080390b6a 0x1d444c848b12ba)) (q (w 0x4640b180c100e6 0x1d439941d9932e 0x92c124818d1576 0x58c55e80c103b2) (w 0x46403a85c10b6a 0x8f201cc039132e 0x234216825709b6 0xa76520871283b3))) (q (q (w 0x2226dca3d08a1 0x792336c70d129a 0x21660608ca3147a 0xc14531829f06d5) (w 0x87c3368981060e 0xc164870d0692 0x1b3c0b0429f800e 0xc8242ccca310b2)) (q (w 0x19c6d048cd80fa 0x15da42cc28d10b2 0x11fc319457781b6 0x1f8c3f286338bda) (w 0x178c26f48f5812a 0x178e2f686db0bb2 0x244c3dd8c810c81 0x1d463e80a10152)))) (q (q (q (w 0x230c56e873b190e 0x140c36c86dd0d32 0x1ee43de82310bbe 0x13a407f811f0b86) (w 0x24aa320c1710276 0x2b5415380010516 0xe403a8789191e 0x2b723c4c5b5190e)) (q (w 0x20843fe86d90d32 0x24ae179800109c2 0x25363ff83d11011 0xf1c2548a9b143a) (w 0x1a64363896f091e 0xae423f84df0db2 0x178c49587ef1002 0x14843c482af09ea))) (q (q (w 0x16d4122851d0a32 0x3fc27a85e30c82 0x260a320c13b09d2 0x28409c89c102fa) (w 0x4e6643807518fa 0x5f40b08c0312f9 0x174236cc003015e 0x1f4444a82530a92)) (q (w 0x11fc11888210db2 0x17b438a86db09be 0xabc1c38139028a 0x147428c8007083e) (w 0x16cc091811f14b2 0x3fc27a86410b82 0x23d4185813b09d2 0x4e627a80ff09d2)))))))) (q (q (q (q (q (q (q (w 0xf1c168c2d1151d 0xae015880f0dce 0x81c2cb46419006 0x203c05688ab0e5a) (w 0x24ec215825b04b2 0x159c2f785d1084e 0x2bc3e98641104e 0x200c414881909ea)) (q (w 0x51438a866310aa 0x10ae2e085b50d66 0x1cb423d83c70749 0x109c49d880f015a) (w 0x20a435985670bde 0x17be2e088030b6a 0x1ea42f7802b104d 0x1acc52c84f50856))) (q (q (w 0x4e42e088031052 0xca418782af0556 0x13a409d85b50a3a 0x4a45e188268057) (w 0x397c4078df107a2 0x1fd439483c71536 0x1acc41488030056 0x4ec2da85c10a3a)) (q (w 0x206427a80ff11ea 0x200a015c4e90272 0xabc1c3412995ba 0x16cc52c851d083e) (w 0x10ae003813b09d2 0x4ec091873b0252 0x1efc0b8885d0d3a 0x1d43d4412989d2)))) (q (q (q (w 0x1b643e988950332 0x47c2d985191052 0x4a43df813b0246 0x3fc47a88190056) (w 0x13a409c830b09ea 0x1dec05087d28c83 0x21a46ba808d03f2 0x1d403387a90ec2)) (q (w 0x195c09486411006 0xac3df81710c5e 0x13d447a81391032 0xae18584e901fe) (w 0x30742998a7b14ed 0x2eb407e81610782 0x47c24480db116e 0x13aa094c4e90276))) (q (q (w 0x13d42da87bf02e2 0x4e627487e501fe 0x1ea43ac85ef104d 0x1d462b44eb8912) (w 0xf2c2ca45ef8912 0xce42b388550c62 0x2ab441384a90cc6 0x30403a87f51632)) (q (w 0x1f4c60e81b70bde 0x1cc427580af14e6 0x464155830f0652 0x147428c86b31052) (w 0xc09c85c314b2 0x122409d80ff09ea 0x15da09cc4e90056 0x14404e407780ee))))) (q (q (q (q (w 0x14cc65389b280a3 0x16d428c84890942 0x4e409d81210246 0x1f4a1e5c4e90056) (w 0x165c0f881fb1226 0x24ec2e7871b10aa 0x209c254856700a2 0x244e4897d183a)) (q (w 0xf2c0ac80d501ba 0x20a419780770f52 0x91452c851d0a32 0x4e409181210b6a) (w 0xac09d84f51006 0x7c4430413989d2 0x185422882390797 0x26c437e84eb8cae))) (q (q (w 0x5844e480c1104e 0x66441480ff02fa 0x15dc44a87d28aef 0x4a41b687a90332) (w 0x1464414842b083e 0x48c08f87bf14b2 0x3fc09c85c10b66 0xac185813b09d2)) (q (w 0x261c0ac89c88273 0x1f144f887ae8aef 0x78e0f185968b9f 0x94c0a287150ba1) (w 0xa3644e828d0c12 0x78a2f7c8130941 0x22742e78567051a 0x66441b862e83c7)))) (q (q (q (w 0x78c3e387b1106a 0x13ac31741e3913a 0x1ec43ed81710332 0x21843ec428d8f8e) (w 0x11444d8823903e2 0xf2c2e844eb8332 0x1ebc3ce83cb8b2e 0x25dc38a84eb1aa2)) (q (w 0x51432b861510aa 0xf2a275c62f0cc6 0x5142b388550e2a 0x13ac3e287b30cc6) (w 0xdc412589268797 0x294489876d0f76 0x31f43e280a10152 0xa341e58171190e))) (q (q (w 0x14cc0b080c103c6 0xdb42bb85ef0952 0x1464215841f0252 0x3fc27a85c314b2) (w 0x47c01584890616 0x1dfa0f1c4e90276 0x1ecc2ec891310ca 0x1cca146c7b50f72)) (q (w 0x47c48981f109b6 0x78c2ef84e90276 0x17643e4430b82e2 0xa340b8830b0f9a) (w 0x3fc27a80c114ce 0x177c2d980070272 0x47c015854703c6 0x12820b8c4e90276)))))) (q (q (q (q (q (w 0x1142146c1610a66 0x20243d1865703f6 0x272185c5d90c5e 0x379c26d405980b2) (w 0x1ee21e5c30b0f3e 0xf2c215c7b50bb2 0x3fc27a8171113a 0x3040f185b30272)) (q (w 0x47c244828d01b6 0x5c601584e90276 0x297c5588b5508ed 0xa340ac8171097e) (w 0x47c01584890a22 0x78c2eb84e90276 0xf2e0cc81e682e3 0x1e8c26dc5d90f3d))) (q (q (w 0x18bc32b83cb09d7 0xb2c63e43cb8856 0x30406d81590796 0x4e401580ff09ea) (w 0x177c2d9813b023e 0x8d2165c4e903c6 0x8d663e80a1014a 0x289c1e3886f0e7d)) (q (w 0xca42ee8a950bfa 0x6d411a81710a36 0xb2c62b8129000e 0x12245408c1d0006) (w 0x4ec08f81e30056 0xc843e443cb89d2 0x7c419087cd0bb2 0x8d41e583c10b4e)))) (q (q (q (w 0x315c0b28129036a 0x30741658161094e 0x122407f84f51502 0x47c00181390056) (w 0x16cc27485d70276 0x1f32094c00703c6 0x114211ac7df0616 0x8d42ec879f096e)) (q (w 0x7c422884ea846b 0x18bc32b8235054e 0x321c15342358856 0x564167823518fa) (w 0x54c43c80c101b6 0x5c428d82ab0252 0xac24480ff09ea 0x4ec08f80030272))) (q (q (w 0x78c2ef85b309d2 0x5c605186868253 0x2c20f1c3f108f5 0x8a46a4423580ce) (w 0x78e2c2823503c6 0x11ec1e386f50e91 0x14c192898f0d0e 0x17042da81e3013a)) (q (w 0x1b6c270885d1186 0x2a434341e38bda 0x78c1538219131e 0x17b446186db09c2) (w 0x14cc3c48c1d10ba 0x128462b84a90986 0x3fc27a875905e2 0xc09c802b0912))))) (q (q (q (q (w 0x9142e08023000e 0xabc52c8119048e 0x1464290851d0652 0x4ec27481290b6a) (w 0x315a10cc06503c7 0x75403a848903d6 0x12211ac5b50b0a 0x29cc5f7820d1486)) (q (w 0x86402e82348093 0x1c1578247048a 0x78c5398c1d0092 0x4ec2da85190a3a) (w 0xac00181290232 0x1e1a02ec4e90912 0x33a434e88c3131e 0x254179878c8433))) (q (q (w 0x1b7442e847909c2 0x13844c78170846b 0x8d446185ed0db6 0x16d42e087311912) (w 0x12402e809d00a6 0x78c0578a73183a 0x91408c8a590a32 0xc01181290b6a)) (q (w 0x122409d80ff09ea 0x12609c802b09d2 0x91c114804503a9 0xabc2c28061048a) (w 0x329c00480770aee 0x17bc2618c1d0a66 0x146401584890242 0x12409185b50a3a)))) (q (q (q (w 0x131a029c13b09d2 0x16d42cb82830ace 0x1764404405d8b82 0x138402e87eb0253) (w 0x198c2f688550db6 0x13d402982a703e2 0x15dc2e0813901fe 0x4842f785330952)) (q (w 0x16d428c802b0912 0x13a40248123048a 0x21542ad40538276 0x29bc35a880b1012) (w 0x33a455f845b03e2 0x1cec153837112d2 0x1e2455e80a50152 0x329c004805100a6))) (q (q (w 0x1dc2618533183a 0xcbc29085770bde 0x91452c851d0a32 0x48c09085b50b82) (w 0x13a4244802b0092 0x10ac3df402b8276 0x25a4521847a8093 0x5942998651127e)) (q (w 0x13d406d854702c2 0x1f24184876e80a3 0x17643b840538fa6 0x1de216893b00bb) (w 0x175438e8675052d 0x12402986af00ee 0x73452c81cf1b0e 0x37b44ab8cbb183a))))))) (q (q (q (q (q (q (w 0xb9c09d8123023e 0x3fc274802b1c46 0x378c208405389ea 0x1743bd412184be) (w 0x48435187150636 0x58424c84d706da 0x5f443286e100ee 0x13d402480530db2)) (q (w 0xb9c4ab851901fe 0x71c28e82af0b16 0x37b452c81cf1b0e 0x32ec60e81cd0246) (w 0x388c274813b023e 0x17643f640538056 0x3fc27a80531052 0x388c2748ded12ae))) (q (q (w 0x1b3c4c140538056 0x146405780510f9a 0x202c4ab851d0652 0x73c6c380530f72) (w 0x7340918ded14b2 0x4ec08f8cbb183a 0xac1738e2309d2 0x29c054822880a3)) (q (w 0x51438a85d512d2 0x1ee43ba825700a2 0x73c6c380531016 0x13d465d8c1d039a) (w 0x13a40918a59023e 0xb9c6f689570276 0x32da028c02b1c46 0xe5460e8983034e)))) (q (q (q (w 0x1464711811f05ae 0x14e09d84e91bda 0x1f3434281650c8d 0x1763dc880b0db2) (w 0x17414680c103c9 0x195c36d84df08fa 0x51431785ed0cd6 0x3fc27a88030f46)) (q (w 0x4ec28c811f0246 0xb9c6f6895709d2 0xac02880531c46 0x1de26d87a880bb) (w 0x255c317865703ca 0x14cc0b080c11c46 0x146408f80ff09ea 0x13a409d8ded1c46))) (q (q (w 0x174015805100a6 0x1fb434287c880a3 0x255c02486430bb2 0x25f40b2817d0093) (w 0x3fc27a866b00a2 0x1464711811f05ce 0xac09d84e91bda 0x388c4ab814500ba)) (q (w 0x17643e940518056 0x176434a405d896e 0x24ec09041398856 0x135c1b681390f7e) (w 0x12645d481d304da 0x25f46308c03183a 0x47c07f84f502c2 0x13a409180030a32))))) (q (q (q (q (w 0x18bc30a824b0276 0x37b44ab885d0d56 0x5f40158e2305ce 0x1dc0fd805d1226) (w 0x146408f80ff09ea 0x37b44ab84e90276 0x1440f880531c46 0x2943ad405d8056)) (q (w 0x1e8c0fd81fd0f9a 0x1440f8805300ba 0x209a028c02b05ce 0x13d402887eb0252) (w 0xb9c4ab84e901fe 0x1fe2028c02b1c46 0x19aa029c7f7090a 0x5940f88049028a))) (q (q (w 0x12fc4e48a5b1916 0x47c0f78c1d0af6 0x1464028851d0652 0xb9c6f689570276) (w 0x3fc274802b1c46 0x2d44024405d89ea 0x58433a81650a66 0x17436c80e30c5e)) (q (w 0x48c00180ff09ea 0x3074029857b12ae 0xca4711811f03de 0x37b428c80510a3a) (w 0x13a401582e70276 0x14cc5a882948093 0x1f340b0825302ca 0x11f42bb86d901c6)))) (q (q (q (w 0x17b433a86db09be 0x200c40587b90c5e 0x30742bd80530092 0xca44ab805103de) (w 0x47c28e85190006 0x388c1738ded0246 0x13a407f84f50056 0xd6c6e5402b8276)) (q (w 0xac09d84e90a3a 0x221c45488088093 0x1d6c33080570c1e 0x9440cc8d0d0472) (w 0x1dd43ff87cd0f46 0xf423740518f72 0x1f643c084290c92 0x2f5a01ec7c5102a))) (q (q (w 0x10a41e8815b11f2 0x234128818e80af 0x1eec4d687cf0f4a 0x23b45eb405780ae) (w 0x1dbc0cc83d11152 0x15c3b6876b0eee 0x114201ec373007a 0x1ccc34f89e90cae)) (q (w 0xf1c20181f117ae 0x14401e824314b6 0x299c39d81b500b2 0xcc407f870d01b6) (w 0x17742ef85b31bda 0x8c00385110bae 0xacc1a688e90622 0x14c40218d270696)))))) (q (q (q (q (q (w 0x356434081610182 0x16d408f81230056 0xf6274813b0092 0x1463dd859f0eed) (w 0xb43bd88af0ef1 0x1fa028c73700a2 0x7941f280578c3a 0x209c3d4880f0ec2)) (q (w 0x213402b81e480bb 0x17445787a70ebe 0x99c0268055064a 0x2292026c059013a) (w 0x1340288803115e 0xf430283b100b6 0xacc02181610182 0x23a41a685310d02))) (q (q (w 0x8c6ac83110696 0x48c08f8d270006 0x16cc2ef85dd0a22 0x3fc02485b51bda) (w 0xcc404a813b09d2 0xca460d403d8056 0xac01e851b0a32 0x1cf201ec4e90276)) (q (w 0x7142c940438b66 0x18bc30a81930d42 0x1362558d188093 0x36c3e68a110e61) (w 0x14aa028c0c1015e 0x1c9a02bc52d0fae 0x20ec2f240598176 0x1ef46fc879a80bb)))) (q (q (q (w 0x37e43ce40778f7e 0x1eec640872a80ff 0x48637f8574823f 0x1fe3e8807f0fa5) (w 0x1f043dd888b0f69 0x4e60cc8ab88253 0x198a09dc08d0d85 0x63e5d081718d32)) (q (w 0x11c20d3cbf50bc9 0x4f413c41c58d62 0x381c052822a839f 0x1cdc0f8883e83c7) (w 0x150c4cc813f0b56 0x2e405e8613069a 0x7be31786750992 0x144c2a183330d9d))) (q (q (w 0x24242f2422b8992 0x333c13b82ed05d2 0x8d605e89db0a26 0x15fc4ce81a71989) (w 0x9dc28984490bca 0x203c19d880c848f 0x18bc43786450f76 0x5940bb87310a8a)) (q (w 0x16740d38a69069a 0x328c05c81d7078e 0x16d42f2857f005e 0xb420d3c5131bda) (w 0x1aec3de425f94c6 0x84c0cc87bf0f72 0xd34198825f0e76 0x33040bb86f884bf))))) (q (q (q (q (w 0x11ac03b426d8172 0x12a439d8731148e 0x1b1c4bb82d102ee 0x198c61f853f0a72) (w 0x90c198826d04be 0x15942bf8489034e 0x75c2da85e50b62 0x144c6f6802f1946)) (q (w 0x9e612385b304ee 0x144c11581ef0f9d 0xbc651844b005e 0x7be13c8421048e) (w 0x1084115c6130e7d 0xbc65181ef069a 0x1e1a0f7c279048e 0x198c39582838d32))) (q (q (w 0x11340f783c716aa 0x328c12382790842 0x7be2d9802f1bda 0x8d60f785b10469) (w 0x12242258b2d164d 0x2822123c5130b62 0x9e6651879700ce 0xd34415428d8332)) (q (w 0x18243df87b50bf6 0x328c0eb828d0f66 0x7ec3cb428d959a 0xa343dc87cd0332) (w 0x316c431428d9946 0x17ec056834d0f76 0x2b63d986090ea6 0x219c05681990b25)))) (q (q (q (w 0x328c2da81d706e6 0x17940f785650c76 0xec42898277048e 0xa32056c5b30e7a) (w 0x2b439d83c50566 0x18ec2d885b50b66 0x161c1cf8565046a 0x91c2f281ef017a)) (q (w 0x164a056c51304ee 0x66413c873b06e6 0x159405688090f8a 0x16d42d982470bca) (w 0x9dc31d8ca30a26 0xcec40f40ad83de 0xcec3e842358f8a 0x1f0c11a86550f66))) (q (q (w 0x59431786750c8a 0x2b4609895f0e62 0x16d42d8863b1946 0x1cfa056c1ef03ae) (w 0x37b20f7c34d08de 0xbc0f140ad815a 0x78e05c80bd03ae 0x35d43e28e59023d)) (q (w 0x29c651862f0cae 0x16d40f180ad0b66 0x78c3a380671bda 0x2b043c0423583ae) (w 0x124a123c613066a 0x1f243b887b504a2 0x1ecc046813884ef 0x233439887cd0ede))))))))) (q (q (q (q (q (q (q (q (w 0x328c0eb816502ee 0xc840a7817484f3 0x35d40f287b30f72 0x17b4347862f0cae) (w 0xd340eb83251946 0x9dc1b080b0829f 0x144c13c853f029e 0x16d465180ad0b66)) (q (w 0x75c11a83251bda 0x94460f414f83c6 0x1f4c3df808d0ac6 0xc940a788030ef6) (w 0x2b42d981d7046a 0x16c46f685b503c6 0x5d6089815e829f 0x1efc04682511285))) (q (q (w 0x16cc401877b0fa6 0x37b42da81e3015a 0x159412f42358b62 0xe5c0d385e50486) (w 0x328c2d982af06c6 0x53c13685b503c6 0x75c2d88ded0912 0x1dd20d3c5130a7e)) (q (w 0x2b4423f82510a06 0x185436d8e4d0472 0xcc431785ed10d2 0x17212fc1991946) (w 0x3fc12f82430b3a 0x2b42d9815f04fe 0x12240a7826d03c6 0x8d40eb85b11bda)))) (q (q (q (w 0x176289853b0a7e 0x198c72686c71bf1 0x12a402e87310272 0x328c05685b30a76) (w 0x12240a7826d03c6 0x75c28985b11bda 0x32c19c405d846a 0x1cc409c81091c9a)) (q (w 0x16cc02e816502ee 0x9b40f18ca3015a 0x16c46f68489029e 0x17611a81d70a26) (w 0x1bfc36987ad0ae9 0x7cc0fb862b0c1a 0x11141fe87a0846b 0xb415887bb0afe))) (q (q (w 0x14fc125834d034e 0x8d43678493165e 0x8c433186c712ee 0x1ecc3b687b90f7a) (w 0x53c2c6826d00ba 0x16d46f685b10912 0x49c0eb85c50a42 0x328c05685b30a26)) (q (w 0x5a4665405d83c6 0x49e0b28cc0815b 0x20220a7c9dd0f99 0x184a0d3c781011a) (w 0x230c23741e3869a 0x205414d867304bf 0xddc08542798fb2 0xa3634e8ac484ff))))) (q (q (q (q (w 0x2a0a14ac8c310b9 0x11bc2368cb907ba 0x12e2165c6b10e2a 0x1ebc4358d510da2) (w 0x8be254822e859f 0x289c55e86130c01 0x2afc30042e992d2 0x198c2d7828285db)) (q (w 0xa2e1458ad48507 0x202c40481fd0ea1 0x63c3ad4309831e 0xc2c18487328617) (w 0x1d4c214813a8613 0x4ee3a6875d0eb6 0x1222185c11b0911 0x97c37d43299112))) (q (q (w 0xcbe127860684bf 0x4a2199c8d117d1 0x1f821b1c7bb1cc2 0x36a439f437199de) (w 0x37445e78ab086ef 0xf060bd8177072f 0x1a74461846d0f0d 0xfc61b98b9c8797)) (q (w 0x22215cd7b1029 0xa5a08dc11b0d5a 0x19d42b6444583f6 0x24441dd80610d3e) (w 0x202415982cd06e6 0x5c4506444992f2 0x11220b8c9790566 0x62c25f87d90b82)))) (q (q (q (w 0x584250816501f6 0xcc404a894b02c6 0xf1c48d40fb8912 0x2172224c0d50c22) (w 0x184224444b8a6a 0x126c1598331012a 0x20c04085aa8893 0x1d2422480090d9a)) (q (w 0x3ec244895b0936 0x257429b870881f7 0x127c68a88eb0692 0x3ee2df848901f6) (w 0x36c224c94b134d 0x2542e08170889b 0x163403081718662 0x1cec07d80070b7e))) (q (q (w 0xc2c4ad4499889a 0x126c53e430b8d5a 0x2dec43b82ff0682 0x16fc04f84890316) (w 0x252c4ae89df0d9a 0x126418580091222 0x113439d80fb0b1a 0xd0605286cc81f7)) (q (w 0x1cec1538a7102e1 0x17c43a741718682 0x159448d8e5f0f2a 0x5f415280bf03aa) (w 0x26fc159817102f2 0x1cec1988095048a 0x16fc0228acb00c2 0x2a405085c112d2)))))) (q (q (q (q (q (w 0x11341a0830b0012 0xa8c124417181f6 0xc2c565817102be 0x3ee22680fb0682) (w 0x16fc24480dd1369 0x56464d807882e3 0x5e40578c57017e 0x16fc0b88489014a)) (q (w 0x5662da80fb0d72 0x4446b883d3033d 0x984635871f032a 0x289c2e082ed0142) (w 0x1cec0b080d50152 0x294440815f01fe 0x29bc404411181f6 0x7c43878abf0b36))) (q (q (w 0x244c10c89690506 0x25f460284a90b82 0x1a6c05480a119d2 0x57c06a81111392) (w 0x16d40ac81611102 0x16fc24441118e76 0x5c604f82e882b3 0x1c5a0bcc9330491)) (q (w 0x1f6c3e6876f085a 0x8664f58324833f 0x1c5c21685c10f99 0x15cc3ed87d90ede) (w 0x92c134883302ca 0x9bc0b0424598d2 0x92c12280bf01aa 0x28843ec40d598d2)))) (q (q (q (w 0x165c0f287ae848b 0x12a433188550c1e 0x15942c282ad155a 0x6a4022822903aa) (w 0x31a410c800900c2 0x37406085bf0912 0x79c22d87a4808b 0x198c0a2860f0d62)) (q (w 0x92404f80a7031a 0x30402281190d9a 0x2022022cc690e76 0x128c25486f50b82) (w 0x33a40c7891b0566 0x31a439d89ed064a 0x58c08c85bf0912 0x170462f8a0c8353))) (q (q (w 0x29c39d86630d32 0x16fc2448c690352 0x33ac5354045808a 0x16fc2448045017e) (w 0x16d408880fb01aa 0x5844c3818a808b 0x27da06ac4891502 0x1f4c4a787cd171e)) (q (w 0x27da0d4c7c90fb6 0x79210cc5d90b9a 0xdc2114c7a3096a 0x33da134c5e70146) (w 0x1da2137c9510146 0x9ba141c7b11426 0xdcc0c782690432 0x183c0d482290506))))) (q (q (q (q (w 0x866060873b0cc6 0x5c610c80a702e1 0x5c410e80831ba1 0x5c663485c10432) (w 0x3740b880ff02f1 0x20c6e8818a82e3 0x5e64ae86cd043a 0x86658c88e701d5)) (q (w 0xeec09983931311 0xdcc0c785d10ba6 0x18418782290506 0x1a6430780090562) (w 0x30442788fb0cc6 0x3b42d385650b06 0x6a42b9849303e2 0x63c11441a9836e))) (q (q (w 0x198c30783c70106 0x5c612581708107 0x6a415684c51439 0x5e42e0808302e2) (w 0x2fc06a80c101ba 0x31a439d84891502 0x16d402285bf01f6 0xca44b140838222)) (q (w 0x16d407d808301b6 0x283c3ed40838e62 0x10b41f440d58d5e 0x1b0c2e5859281bb) (w 0x3ee0cc83731286 0x149a088c6b7140d 0xe2a0b8c1fb07a2 0x11ba0bcce230b82)))) (q (q (q (w 0x220c0c441a9919e 0x294c4b041898586 0x14f43d941b788be 0xe0415842698f82) (w 0x26bc10f848914a6 0x1cea137c4a713a2 0x281414c42a38776 0xa861508834854b)) (q (w 0xa9e3e783350fb1 0x514153866b10f5 0x1abc3d942a78e62 0x360c23740d581aa) (w 0xba635882c38e7e 0xd2c1a682ef0351 0xd2a0d4c013135e 0x109c0d442ed950a))) (q (q (w 0xc2e4df81628353 0x122444c829f0b85 0x241a58461004e 0x1cc01c83c306fa) (w 0x26e214fca310096 0x1b342de80110b82 0xa7c1c580a700f2 0x1ba44a2429f8096)) (q (w 0xd2c27889788653 0x1b34008801302c6 0xdfc1c080a700f2 0xa7e518804b053e) (w 0x29c36685b70819 0x28c41c0837f06b2 0xdc6159844a86b3 0xdb4198809506b2))))))) (q (q (q (q (q (q (w 0xd66518837f0e76 0x28a446681450651 0xcc404a8079184a 0xbb2194c4890096) (w 0x16f41c580730786 0x2512176c3590096 0x441378a29119a 0x1ba4025838b0026)) (q (w 0xcc404a8073028a 0xd3405382ed0652 0xdec1cf836106ba 0x1cc4518839b0152) (w 0x1e2137c359053e 0xd2214fc04b014e 0x9bc4d7829f0786 0x11ec20c8c6284df))) (q (q (w 0xa7e13780750096 0xe6c176c38705cd 0x1d4025829f118a 0x251c189429f84de) (w 0x352194c38b1bda 0x25418985b302f2 0x25419480af0662 0xe2a194c0a30662)) (q (w 0x26aa1acc5b70b7a 0x37b406a87db171e 0x1f4c051838b0f9a 0x10c3c543818faa) (w 0x1f540bc83810812 0x1cc41bd83290fa6 0xd340578331012a 0x36c619432986c2)))) (q (q (q (w 0x594234816102ea 0x37b406a857286f7 0x25430283050716 0x5e405180af0662) (w 0x2a4c2af43818012 0x584515818b02a6 0xe044a080db0226 0x240bc854706f6)) (q (w 0xd841cd83590652 0x1c403a829f1462 0x5e6025826f015e 0x712137c2ed0709) (w 0x25b413741c591de 0xa7e03a81790096 0x26dc1b683710691 0xa7e14f8331012a))) (q (q (w 0xddc2388b650d61 0x11b2176c36d069a 0xecc47786b11b06 0xe7c57e8ab119c2) (w 0xe141598ded055a 0x27841a48ae30716 0x5e4025836d05da 0xa7c4db807500ca)) (q (w 0xa7e0bc873f134e 0x712156c1790e7d 0x33a44d783b5069a 0x12c1b6873b00f2) (w 0x31d20e2c29f02f2 0x92c63b8429013a 0x1ac414b847108de 0xc3401281450cd6))))) (q (q (q (q (w 0xd6c1d0839d06fa 0xcc404a834d138a 0x7160e283c30692 0x73404e89690c25) (w 0x29141868227004a 0xe7c1ce837d1512 0xd344e2835b0742 0xefc1e182430692)) (q (w 0xa7c0bc8331012a 0x26ba0e2c2ad038a 0x73639d807905da 0xa7c0bc804b038a) (w 0x107418641c5855a 0x1b34009821f05db 0x87e14f804b00f2 0xf0c2d389010011))) (q (q (w 0xc9410f8073077e 0xa7c02581c503e2 0x12c0e641c58e6e 0x736156829f02f2) (w 0x7160e28307132e 0x37b210fc0731665 0x1f6a194c04b03d2 0xc9452883290506)) (q (w 0xdb40f2822903e2 0x1d7c56987d08453 0x8a611480cb0c96 0x7c419283290f61) (w 0x1e8c3d5853d14a2 0x183c1b682290f3a 0x8a60a2866b0cc6 0x8a4141c8990e61)))) (q (q (q (w 0x1cc14f8331012a 0x2e34175836a8453 0x794326846e85d7 0x312c04e8a090842) (w 0x1ccc11380470de2 0x277c384818b0162 0xd3419880950cda 0x15b439b404786fe)) (q (w 0x51407a866b1896 0x11c39880df0c7e 0xbac244855d12c2 0x8a45dd81b70182) (w 0x5e40258331012a 0x87c1df8073053e 0xc1c17f8025004e 0xab4177821f060a))) (q (q (w 0x1b341764047838a 0xe1206fc29f008e 0x1d6a0dbc2af05f6 0xed45ce8e1b0352) (w 0x37b413086b111de 0xc0c1a4838b069a 0x1e400981b701be 0xdb415680470e76)) (q (w 0x245a023c29f0096 0x6a603980df8096 0x1ddc3dd808d082d 0x22343bb41c58ffe) (w 0x205c0c484570142 0x5e43ff89970f76 0xf0c5258e231bda 0x78c1a44189877e)))))) (q (q (q (q (q (w 0x25a41e18331012a 0x5e46f681890142 0xefc1e18a4b05de 0x62602381cd0352) (w 0x11042e181b10491 0x13320d8c02f13b2 0x10a459b421f8822 0x16d40e2886f18ee)) (q (w 0xd340d8821f12d2 0x25442e86ab0692 0x9c0508b150662 0xabc1cf837f061a) (w 0x12c1b681a90312 0x11c177829f02f2 0x11e0e683c3077e 0x7340238307132d))) (q (q (w 0x119c34b8246808f 0xed41a481e312d2 0x112c39f869d0566 0xdb4198809510ba) (w 0x1cec0bc809f0102 0x11c03381b70716 0x11c03180df0096 0xacc1e182a2808f)) (q (w 0x217434e834b06da 0x11e0238331012a 0x135a025c8470671 0xc2206fc5b7090a) (w 0x272407141798516 0x626057802f19f6 0x260a0d4c2ef068d 0xe642b841b192fe)))) (q (q (q (w 0x199c08884930ae6 0x7160238acc836f 0x78e5d981cd96aa 0x5f413e8af514e1) (w 0x8a61f781c4843f 0xcb2123cbbd08f5 0x15945a7428b878e 0x5660ac8e22853f)) (q (w 0x1caa140c2810f95 0xddc6be42a387ca 0xbae1aa8a56855b 0x4cc0b58169149d) (w 0x59c0dd860c82d3 0x6cc3cb84930b76 0x13e20ddc1f9116a 0xbb664481450cd6))) (q (q (w 0xd601b80350c05 0x183201bca030ca9 0xa1614281b30b76 0x255c489817d1065) (w 0xbec2df897e85f7 0xbee4ab85b502fa 0x8b40d880451c45 0x244c56b85bf0072)) (q (w 0x255c2da82fb180a 0x3104057817d014a 0xe42f44045815e 0x8bc24f41b192ae) (w 0xacc2df84890d66 0x19a451f88010de6 0x238c4fd83cb06be 0x65455f8c6b07a6))))) (q (q (q (q (w 0x2a40508a271cce 0x1cec7168957014a 0x11404a83310362 0x1cc2022c9571c46) (w 0x11464241959ad2 0x266c516811a8363 0x255c0d8806b01b6 0x1cc208dc9571c46)) (q (w 0xe4642422d8072 0x2b7201cc957008a 0x208423f84951272 0xcc400087fd1352) (w 0x2d345064001812a 0x1254365869d0772 0x20043f7847f0572 0x1bc405f81d30002))) (q (q (w 0x170471182490d66 0x16fc4d381190b6a 0xe408d8957012a 0x6c406980c100ca) (w 0x6c44ab844903da 0x6c472a89568003 0xe40b181b08073 0x31a2000c00103d6)) (q (w 0x116a000c001008a 0x262c3f94039813e 0x41bb820a808b 0x419a87ea812b) (w 0x46e000885c81a7 0x28720d8c0010c5d 0x11c20e9ca5f196a 0x95c421422f87a6)))) (q (q (q (w 0x443742fb886e 0x279416c882a8607 0x24da16cc00108ce 0xb245e641a5834a) (w 0xa5c076803e8613 0x433a86151182 0x6f600081bc861b 0xa12194c47f1045)) (q (w 0x40aa435983fe 0x546000815082ab 0xa6a0abc00102ad 0x414c429b8002) (w 0x78600081e08533 0xa5a0f2c00103c9 0x40ef42978002 0x79e00081e683bf))) (q (q (w 0x1caa1afc0010e49 0x4528436b8002 0xdee000875086e3 0x1e5a1c0c0010dcd) (w 0x433c43858002 0x5160008144870f 0x1c621c5c0011081 0x4331439b8002)) (q (w 0xe86000884e873b 0x27da1d9c0010bd9 0x457343bf8002 0xf2e00086288787) (w 0x2f6a1f4c0010e51 0x44c9440d8002 0x105e00088a68823 0x22ca20cc001115d)))))))) (q (q (q (q (q (q (q (w 0x4309441d8002 0x6e000801a8893 0x1c5a226c0010d89 0x446a44578002) (w 0x117e00088d888b7 0x23c2230c0010ae5 0x447e44678002 0xce6000833888d3)) (q (w 0x34222cc00108b1 0x437a40d18002 0x12660008824892b 0x149a24dc0011115) (w 0x42fb449f8002 0x12de000885e8947 0x1b0a25cc0010ad9 0x455b44c38002))) (q (q (w 0x132600085fe898f 0x235a190c0010641 0x428544cd8002 0x136e000891c89af) (w 0x193a270c0010ccd 0x448344e98002 0x13e600086ba89d7 0x572281c0010f21)) (q (w 0x4105415d8002 0x6ae00081aa8417 0x1882285c0010b5d 0x437545198002) (w 0xc4e00083128a37 0xe92249c0010925 0x429e43a58002 0x149e00086d48a3b)))) (q (q (q (w 0x84a292c0010a49 0x40d942138002 0x12c600084b08367 0x2372298c001107d) (w 0x408645338002 0x14d60008872821b 0x28da016c0010059 0x400e453b8002)) (q (w 0x70e00081c2803b 0xcd229ec0011055 0x433e43358002 0xe36000838c8a87) (w 0x12a0cfc001033d 0x413b404b8002 0xd8e000836284ef 0x11120b8c00102e1))) (q (q (w 0x422544458002 0x63e000818e8897 0xa9a08fc001023d 0x411542a78002) (w 0x9e600082788457 0xc02094c0010251 0x408843018002 0x4ee000813a8223)) (q (w 0x178a2a2c0010c65 0x44d1455b8002 0x12600080488abb 0xa92122c0010489) (w 0x41de42a58002 0x3ee00080fa877b 0xa52134c00104d1 0x40db42958002))))) (q (q (q (q (w 0xa060008280836f 0x35f2151c0010545 0x4156455f8002 0x600081ba855b) (w 0x192c0d8865703c9 0xc5a0ddc7ab0e62 0xbc02d4317815e 0x15b61b08ade80b7)) (q (w 0xa6a072c2f101c9 0x67455c42f183e2 0x15c606a892e833b 0x36c45b828702c1) (w 0x18c41e7886a850f 0xd3446084490606 0x2a341a388a30e7e 0x41c33581930696))) (q (q (w 0x1d2c3a18253028a 0x1cc424580af0e6e 0xc141738489050e 0x1812143c5c10e6a) (w 0x26dc18280030762 0x1d12143c5bd050e 0x118439b4573925e 0xd1c1a6845e8aef)) (q (w 0x18fc49787db0fa6 0x249222fc0af01aa 0x36c0a98aa90226 0x62a0a9c0af1282) (w 0x35322bfc0af1526 0x1224182800302a6 0x1f520a9c2e70b7a 0x54c398845f0626)))) (q (q (q (w 0x2bc06a8287060a 0xc30241538b7a 0x11c5174287860a 0x54c182883d0627) (w 0x38a0a9c5b30b82 0x115c1de445f8172 0x29e40ea81f104f2 0x108441d83a90756)) (q (w 0x28bc20f80d504f6 0x14dc36c837d017e 0xd3441e89c502f6 0x16f400381b5068e) (w 0x44c2d9843d05ce 0xc1438681531132 0x30b20bdc1650006 0x11c20f41b5860a))) (q (q (w 0xc140bd81b503ab 0x28c41be841e82f7 0xc141a3883d143e 0x347c4be8c70836b) (w 0x44c2d9834b02c2 0x6d40bd80031132 0x54c182870d0b7a 0x19d46de829682f7)) (q (w 0xc9c0ea41b58362 0xd1c41e817b0562 0x9bc20f417b860a 0xd1c003896d185a) (w 0x25f2137c17b060a 0x2dea13cc1611a3e 0x9e429b85ef0626 0x12242d981530696)))))) (q (q (q (q (q (w 0x18141a385bd05ce 0xc14001883d02f6 0x20ec6c7417b87be 0x9bc50f81d484f3) (w 0x5ee182883d02f6 0x9be182843b03a9 0xc141378a31068d 0x11c616841e84df)) (q (w 0xa9a189c26f060a 0x20439d82871ba2 0x5ec0a980b100ce 0x271413c834d04de) (w 0x20f422180d5068e 0xc1418985b30b82 0x1efc329882682a7 0x5ee41487a90fa6))) (q (q (w 0x54e182815303a9 0x11c20f84210455 0x54c1a3834d0152 0xd342244153860a) (w 0x1ddc18d87ba83ab 0x2702137c635102e 0x10643a0427992fe 0x2a72143c743108e)) (q (w 0x21c41d942a781b6 0x152c40343139a32 0x7f41d283850236 0x16642a581e0864f) (w 0xf040e9437d83f6 0x25dc11a41d3897e 0xc8423f824f10e2 0xcc23083b3073a)))) (q (q (q (w 0x1f4a1d2c8230caa 0x109c53743a99322 0xef600e85448757 0x48e091845f1371) (w 0x6fc170c2e10511 0x1ac414c829b094a 0x12342a8443b8cd6 0x12fc1c78af08887)) (q (w 0x7c406081de871f 0x66c30581b288bf 0x152e2a6823e891b 0x14bc29681350875) (w 0x93c07381728a5b 0x111432a88a9049a 0x6c432b81e68a9b 0x79a2c2c90b0b07))) (q (q (w 0x324c0b145878182 0xf1c0e2416382c2 0x59429f863e8b17 0xdfc2bc80de8b27) (w 0x514335835886ff 0x16660fc81e486b3 0xfe618183f90929 0xf140f882b31475)) (q (w 0x7822cdc04703ca 0x3420c459d8cae 0x3a40a8400d8016 0x7c424940e981da) (w 0x16be312873082a3 0x20222ddc2530379 0x93c26345cd9742 0x175e12788c08b9f))))) (q (q (q (q (w 0xdac1c585cb0925 0xdf41da45d9840e 0xdf642a860f0d32 0x1f1a1dac2530991) (w 0x37421d5c7b90756 0x297a2efca5b1c42 0xc0a2f1c34d02ca 0x63c1d645e9944e)) (q (w 0x1eea1d6c39d0d32 0x1c2c39843ab8756 0x17be1488a248bdb 0xdf634c837d0b99) (w 0xbe22e6c0fd14ed 0x32e41a983c9079e 0x1f1a17cc8390572 0x17c63dc8c5b0702))) (q (q (w 0xe021fcc16507f1 0x5dc66345f787a2 0x1f8c24d881a82ef 0xd5e1ab83028bf7) (w 0x171a2fecadd0e79 0x17bc04c45ff86e6 0x197c0a2866b0066 0x180e46d86018742)) (q (w 0x9ba303c3730bc1 0x94c0db426f92d2 0xede06183b6836f 0x207c413835309f1) (w 0x182e3f58809105a 0x184e65c815b0fd5 0x6c430ec1670619 0x188612980330212)))) (q (q (q (w 0x55e0ab820f02a9 0x124a107c2070ac5 0xe546f681f101aa 0x6642a646258a8e) (w 0x31dc103840c8a9b 0x1cea314c8090eb6 0xdec3e3458b8b16 0x2502317c7c50c12)) (q (w 0xd841a44631937e 0x2d9c42b85948c67 0x14fc29c81650952 0xffc2ca463b8ace) (w 0x1c6c33a885516ce 0x18ec27a85d10e3a 0x18c21ffc56704a6 0x187401942c98592))) (q (q (w 0x71439d45d18362 0x14ba318c3c707a2 0x2efa21dc3530876 0xc240e2463b9646) (w 0x1e9447b849e8613 0xd3c219846e8c83 0x35421b84568867 0xc8222bc7c70eda)) (q (w 0x19543d846438e8e 0x1ba421d46478066 0x17362e687308877 0x10ee33585d70875) (w 0x175e0ad86131059 0x184e4a080271371 0x240a2a6c54d0f61 0x10cc22e868307b6))))))) (q (q (q (q (w 0x192608282388867 0xb3e16782df0b29 0x36e06d81a50011 0x6960b381090619) (w 0x187216fc8db0fd9 0x380c186c03304a6 0x16560d887c1105e 0x1efc3e085430f8d)) (q (w 0x156c47a45438f8a 0x15602a809c8ab7 0x32e422e83db0679 0x78219ec3530936) (w 0x1e9c0f0c19903f6 0x2a0a307c39d0c1e 0xc041c083db07c2 0xf6e0a28715084e))) (q (q (w 0x137a30ec1530011 0x5ca27fc10509fe 0x2a9c274417383e6 0x1c0c2ba823309be) (w 0x934127860d0dca 0x137a325c39d12ee 0xc4a099c1050266 0xc8432580ef01ce)) (q (w 0x17ca073c47f0926 0xa4448c852f026a 0x4d62558201040a 0x189c550800f019d) (w 0x11fc026813302d6 0x3e3b087630ebe 0x1472067c9f307fd 0xa5a09ac92f026a)))) (w 0x36439844df83e2 0x24343828a8c81b3 0x52f86c2 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,29319808788896281006563353),(6,517972787932028935),(7,2219321452503057332320988767531185117473547949477011456024),(10,70730646931628243549544618),(13,6125438744705404038538038238920710),(14,2515303550009019421672902249234470),(15,6368939076971017257972522568499240),(20,136901748514995),(21,15906488491),(22,53332421509149),(23,139104932995265),(24,1585386926071619672),(25,68723839295536),(26,1751943688910684175),(27,1080930435384926255),(28,12987642871347331997783),(30,1941675),(31,6368958884011645846577117779017768),(32,1612345298024603689),(33,2072666),(34,8486511197880870289497),(35,1728719),(36,4243233067197262110767),(37,1035927973074952234),(38,108203325485551235583762470),(39,5760432135305891039584357900853274),(40,6125881982252345275668867631603802),(41,75264524655616365983866994),(42,8117526762517462982796),(43,7464223873909382567510261274902572),(44,9335174029561080242357),(45,9335174030109829619916),(46,139104395567159),(52,1035928528602734689),(59,7261682063565781206096727329161263),(61,1117019163707097185),(62,1116992773347090489),(63,7261682063566002567025611843829807),(65,8523359635189950996526),(66,4612194984015730008106),(68,1121528813870227632),(69,1121528814138679501),(71,1824007880823758854),(74,9298167905238253314135),(76,1441220604597854264),(77,132503030833198),(86,487304290122605574295806762269036482232358),(87,1581239),(89,111234457600773039487164461),(90,75264524642104469267742834),(91,222104838832168),(97,9298140883638609731611),(103,4888617853996325480650741540986939),(104,6125540256393235927987932551790632),(105,9150512855415328997454),(106,1135012671697158205),(107,127005875298350),(108,1053944579668107310),(109,571984519989683841333472575603),(110,104576695600647841765367834),(111,1099004767009914994),(114,76171219020307546051502214),(115,60150082125198666234387639801687269432),(116,1360118426701742121),(117,9298280541962477576307),(124,9335174030110903435433),(125,37783175023969513712836634),(126,8523413677836462268531),(131,481918149437308975),(133,32340684347767820887670790),(134,37782879758955350617096239),(135,132505379922118),(136,563012083009683516),(141,428),(142,129206509297839),(143,8265123232005696979002),(144,990463861641951598581708652594),(145,579425458483194356601214550150),(146,616564870211051010642616639692),(147,1121528814205984817),(148,8855446074959296397370),(150,7383589410300383460056998363914283),(152,1950155953819623483),(153,13355924648405873598509),(154,911161350079068966706804695087),(156,4243233054552609906714),(157,554663030919910800977254080536),(160,9335174021313803460781),(162,413),(163,1103501769634365555),(167,8043645193032022056987),(168,12415672380),(169,14698537099),(170,1360113478899384334),(171,747788327911460495553596801038),(172,1859771),(173,1585333595798208599),(174,70730646958599258543751206),(177,101716906598566),(180,37480722140570882396266543),(184,4464621025927757307959),(185,277318215947670468625009311784),(186,96768768712843),(187,132503701938349),(188,5111781304272878963901548773171247),(189,792357796619918106011788296298),(192,1121499123901980838),(194,1080961228892078127),(195,886401642377635721902182555727),(196,616566985978696676300192800902),(199,63228026224727),(202,1040432681274720302),(206,4243233054552072863763),(207,623987673341253008213689237564),(208,36272091640008663909163026),(210,8782565641051294381941166331797551),(211,9150566931048664883227),(212,13960339531),(213,96723363809152957745594416),(214,9298239982621621100591),(216,432),(217,1837521980388663321),(218,136351656190012),(219,37783359595007339110342715),(220,4169401059854355226653),(221,8855473083362115977272),(222,35738154885145),(224,37782510941179012280967216),(225,123617277250579846629040168),(226,127008090284239),(228,9150670556178675261608),(230,1121523315238363340),(231,9298023808194401697969),(232,12416524334),(233,5111783787106089102680146289483891),(234,14026547292),(236,940939013525403961419945697309),(238,15436816583),(239,1396146674501828646),(240,11437526324481114988599),(241,1121528813870309583),(242,170428060852262),(243,170427993702438),(244,9187460449436949430387),(247,193529080586332),(255,1441187618846318617),(261,138548934877272),(263,11806461178467112427545),(264,9187564045425673248975),(265,70730646931578211273465906),(268,623997044324473768516387455091),(271,9187564045425672986799),(272,1121528811319795827),(273,1441214007528095791),(274,1121523315305160857),(276,1121523315909517519),(277,15033139280),(278,14429937710),(279,1585320400987488281),(280,8634112156672665083962),(282,4126125166683064173642484422395012804478689324),(283,7505387856700126030729720984199195),(284,1414163272303001642),(285,1414163272303001626),(286,1414163272302936090),(287,1414162721943142426),(288,127005874331694),(289,1139547611097399374),(290,623996742056138868812214173756),(291,9335092956520511045839),(298,132505044328562),(303,203965917266000),(304,106394770266968805148909648),(307,824257699667894444),(308,8855301948767514066991),(310,75264524664630714949877933),(311,7707939643711617854788926981767264),(312,9150666050926625734753),(313,9150422813657874776121),(314,1044962122311065646),(315,7600923351761841406008),(316,623994626214408963447481245852),(317,1135012671898730652),(318,9187564043224099520687),(319,2332742051094473960094833853136902),(320,579421832738861276574572347418),(321,1035927981262946350),(322,240187873598638332356499701785),(323,8634112154473641590831),(324,36271648864101102483046444),(325,940931153109499728501597020219),(326,1932164094627610711),(327,8486466157489234174016),(329,8634112154473641828406),(330,353),(331,175926223011896),(332,175926223011888),(333,175926222979120),(334,37782326473739374294351901),(335,136897050124345),(336,9298276029016866521177),(337,66526963793945),(338,1441283833831366716),(339,9187564043223428407471),(340,220457719136328),(342,9298167939323113775191),(347,846782120068758970748452814854),(351,7261360160768925175141195976376392),(352,827042477460455760500823244872),(353,1585405622333685840),(354,1085495068377948360),(355,74962256293718162583183475),(356,70730683825120790692946095),(357,8356662276777069475202611494322201),(359,281379258510763385941133587263205122780148179197894710),(360,569518312498405754068088193139),(363,132503433502889),(364,117269752542751101043810383),(366,75264524615084520771281096),(367,76169927203229649550663727),(368,36271648864110448331882540),(369,9187564043225575850098),(370,9187564034978500583605),(371,1794162),(372,1855621599975915600),(373,517249969341432040698140380590894528208968),(374,74962256118053577792389167),(376,175934276116528),(379,32039633637626512138633226),(380,58492806419150407278871016666615701583),(381,37783396492990288788676637),(384,68725987041360),(385,6510280784),(388,9150666051479267893455),(389,8634058125027579388070),(390,1072093857159152690445125279786),(392,1085491219147350155),(393,517972787999858726),(395,9335174030109896532046),(397,14020088505352482938909),(398,1855545175393804336),(399,8560329705972183736494),(400,4362534960),(401,75264635318065312367788238),(402,1116998272919207993),(403,4464630028179209642009),(404,8855491060922825105507),(405,463901001343385614),(406,940931153109909574209830920251),(407,4125806661722910743014262085153365794906062888),(409,2332717292293651395036583345496090),(410,66526963753040),(412,26391433527334),(413,91277847448039477437923375),(414,7464798281412636652810498506235983),(415,75264524664630714949877934),(416,117660697673867),(427,62128917250121),(428,240187873598638336204790399001),(431,68723839205405),(433,72543814282106354799935546),(434,7600923335263932358715),(435,828762946549137454),(436,8634004010904221769771),(437,6510313560),(439,138549002207256),(440,563003285842837578),(442,132503232192558),(443,123155503587415),(444,916177787583101432530488442964),(445,563016481593032760),(446,1042420474522404676952757116983),(447,9187514494833447551090),(448,68725987041368),(449,886401642377635721902182293551),(450,3758546994),(451,931027632500442595834974445593),(452,1139547610023633080),(453,66528238829624),(454,124528251687765581784162329),(455,76171514199764861501964403),(458,8892371076209278574706),(459,9187564043225642926248),(461,37783396497502685851615297),(462,420),(464,416),(466,4868357695575536308215592518082608),(468,8633941019883402027051),(469,623989487689348226678822461498),(470,8486484171882576412759),(471,623994323614131779302870958128),(473,424),(474,96722588789159846658711611),(475,7018337715373481954043535655927867),(476,188022394642502),(477,188022327492678),(478,307043890308155370335036063782),(479,481935743771099215),(480,9187564043225642967215),(481,72846488431799447537066040),(485,616566985867709923647262564412),(490,111228887008355488753393767),(493,37783396497502135961526363),(495,132502896615563),(499,36271058496239748084465688),(500,4243215057748501389391),(502,1540294300586926150),(504,12618090913706902478873),(508,8891875632415135694897),(510,136904298930380),(511,596749967690404270428587040827),(513,136903761952921),(515,7600743172037384085561),(517,1121528812863414441),(518,37783396492985339442855992),(520,616564265231168433073143865382),(521,11142297321521979711530),(522,1558296054712582170),(523,563012083009781840),(524,517972787932479526),(526,63779392733266),(533,9298276029017134923869),(535,1837537373954220104),(536,1837521980522823709),(537,15054128499943426236495),(540,623996742093032377855321178280),(541,8356649896469834682729153180426288),(542,1035930730847658123),(544,9187577545776375971992),(545,111829918476949987696984103),(546,1441218405574606903),(547,481918149437284378),(548,6510313552),(549,5839142982),(550,8264979098123574673466),(552,11437499272096421175334),(553,3383355),(554,1585335794821455960),(555,623979815102064584239539298362),(556,563013731606028348),(557,66526963761232),(558,1585333595798102089),(559,1396217600518053938),(560,4362567728),(561,8855419053355559501905),(563,517972787932512298),(564,68725987049560),(565,111829918476942290041921591),(566,193520556802136),(567,193520556802128),(568,193520556769360),(569,76171182131349388753494155),(570,896306371617738378730550288463),(571,8560329705974331482318),(572,28724166703),(577,129208120270962),(579,15436898419),(580,15705333875),(582,2332717292293540692049742891401222),(585,4362567736),(586,66527433523256),(588,68725987016733),(589,62128917250127),(591,4464621025927824416824),(593,544997684231667760),(594,1585329197751664719),(600,62129386946608),(601,13208413748962376736809),(602,8043645190834743615543),(603,9298140903428007329856),(604,11807033199947460124720),(605,34760565381070958293868591),(608,1085494518890602715),(609,517964540790104090),(611,6125540257300004097690147737665578),(612,11806956639300933394492),(613,1121528812863619241),(614,124528251687765581851271193),(617,9150666051479267508390),(619,4464621021529241034800),(621,56630755123279),(623,175934276116540),(624,563013732679901244),(628,58830449360938),(629,68725986951197),(630,129204093018158),(636,3948067152569081397327),(639,13356005718149585920045),(640,596757829619360382949032058995),(641,126458199212111),(642,111829881547431942942285874),(644,1053944578527281198),(645,119857237205080),(646,702645112874147868),(650,9187564032779745624237),(651,119854485659731),(652,9150666047629634240600),(653,8356976741354039034996823241195585),(654,62126769504303),(655,136901546647641),(658,4612194978517769265211),(659,131953072807992),(660,11806479219254303776797),(661,1657386792527921200),(662,560846487607681651636061303842873134260272),(663,76171477306278366437712079),(664,96722773211589328304087096),(665,554661820739554943554306932761),(666,563012082338488349),(669,4612194984015663063088),(670,481935193277063238),(673,623996742056138865513679257658),(674,517973337956999210),(675,1499200),(677,60154585300451411963409791226657194010),(678,435612942355255766498880383385896068014126),(681,138548934615101),(683,16443531378),(684,8855301932278463569979),(685,579425459663894030720105799722),(686,11142315338119445266446),(687,138553095626840),(688,15235178610),(689,1441187618846343197),(694,9335174024063186772175),(695,1747432393037717551),(696,76169411023201242656022575),(697,131945757900847),(698,921139219441970303187357696050),(699,12885393456),(700,136905641074802),(701,136905640812658),(702,8338887703498350567538),(703,72542412189929220768890995),(705,3691397158),(706,69521499588894111855689775),(707,170435509936178),(708,1135041810500321395),(709,127007485272150),(713,1062963874154029103),(714,5111761502068101079089820111126575),(715,1693419988130267192),(716,1396151622304055321),(717,7261870236195257180381788319965222),(718,238048025960498),(719,409863304178384925),(720,594278926599015239825683587153),(726,9187577554574884929689),(727,1121523314097201198),(731,1925234),(732,12618694466434170249307),(733,562985691509088281),(737,1135035763589070963),(739,37783175096033157212422223),(742,614090803558139171936909811758),(743,411078048215947592297046454630857218318378),(744,309519466605551063655361404970),(745,1711436585662906428),(746,1711436585126035516),(747,106394622792125094088638551),(748,4612231007314519793689),(749,11142342363015744405542),(751,5050916748231932676825507436077208),(752,37783396492986989851140125),(753,1121528813869211697),(755,9298086840439994327101),(756,1080987069696450648),(757,1837517581872365639),(758,132502762373166),(759,6368961373794592712843636861444142),(760,623996741465771012958863499322),(762,563009333223759931),(763,563016480385097815),(764,1612416773058781282),(765,8855473096551423549528),(766,12618554794364931596367),(767,37783175096033157212463183),(768,37783175091511413495488558),(769,37783175123059151278137399),(770,1035945575932575878),(771,37783396492986990186684445),(772,9150449853955188408377),(773,5030631863655118179298559530901591),(774,224853617901608),(775,69519949787682791498457147),(776,75264192533143952200892568),(777,70730683757550851753107622),(778,3547451),(779,1121502422705283248),(780,12618550290764498919494),(781,3099395317540793450536),(782,120410415972486),(783,3186971),(784,37783138202526865703747631),(785,3514653),(786,596756921486023531788435161202),(788,5030577369506536040280399865716796),(789,220455571390504),(790,7342856270845887814182767992504394),(791,623996740285035259456425492538),(792,1040445321497026649),(793,132506252337350),(794,9298240005718076661856),(795,8892339546062943649944),(796,6936818044912748806290),(797,827009236169475100496634708047),(798,9298276019114752237646),(799,131954280636463),(800,5030592243527460624725245931487286),(801,1116998272918495280),(802,3547439),(803,9297978734806611484720),(804,11585037196439035723821),(805,492749472769627473792103522737424108576808),(809,11806479223652350386231),(810,66524816007216),(811,3547447),(812,36269877760486248263516184),(813,3350841),(814,3383611),(823,9298140911124588765262),(824,9187491979034602627275),(826,3547457),(827,626472924402985975673557475504),(829,3187015),(831,222656742391880),(836,9187564044322335940742),(837,9298194926832661831741),(838,436884901942657053),(840,3514703),(841,3187027),(844,3449175),(846,3514711),(850,8633913992795529773191),(851,74961887183172657987985472),(852,12765583798203610259485),(853,3514715),(863,64685206127272410331078795),(867,3449191),(868,8633913996085943459883),(870,117659959230603),(875,3416427),(877,3481963),(879,299613227610234533879558365228),(880,623996742093032378955101233304),(886,103370832354893808502767703),(887,1085496714558021798),(888,12685009069),(891,1085494518890553551),(892,75264524642109965081100456),(896,205064556347464),(900,131954281717937),(902,127008023109834),(904,129207046373583),(905,11585118278274758623261),(912,3383667),(913,76171182081788900721557551),(940,623997044324487282064853745838),(946,1121523865665241272),(953,5050916748232006472816148891484312),(962,33853797224876791600390188),(963,103371422700298190545748056),(967,4612203968122623295543),(969,8855365002463449587776),(970,8855446079355061403737),(972,1072111691360620170398830813226),(987,9187564043226246914162),(1012,7505070978810781986970028349177906),(1020,9187496482082192269426),(1021,1085473625686343726),(1038,75264524642103368145567896),(1048,517249968773450285720801619279105248075823),(1058,136905573990457),(1059,126456051392551),(1060,8855274878243026100282),(1061,9150621011627119288416),(1062,9150621011629736509529),(1064,9150666047626010296409),(1065,1585403418477600860),(1068,118209244569655),(1069,9335174032310597722319),(1078,940939013525403965817992208413),(1080,3481959),(1082,4237634337359640094458002761658449904707895325),(1084,9150666051479267770566),(1085,11807033199941621612591),(1086,119311240388806),(1087,101167352037514),(1090,1630361895557636173),(1095,1441214007528063023),(1096,8855419025868775497821),(1097,616566985867709923647262564411),(1098,562985691509047338),(1099,13960339527),(1101,28992725175),(1103,11142315338119512449038),(1104,1085495068646342832),(1105,113812808974422),(1110,1085481323408703627),(1112,132506722082992),(1114,436884901674221593),(1116,559606930624056423382736355374),(1117,1121523864993988761),(1118,103371644007129452095668311),(1119,69823804979456633566838958),(1121,3514721),(1123,35738087718941),(1124,1842034374364004401),(1125,886437612163876186140134916160),(1129,1837521980254511180),(1133,563012080190840879),(1135,436899197003194397),(1136,1842040971433844776),(1138,3383607),(1139,75264524642109967430238414),(1140,130306356666570),(1143,3383639),(1145,463901001410535438),(1147,9150593984536427307062),(1151,9150593972441799458873),(1154,213310893555784),(1157,8486511180284925698087),(1158,1135039612953682121),(1159,8523413684433464967302),(1161,1085473625686343855),(1162,76171514199764863985188979),(1167,11812266030),(1168,8523413693780991590574),(1169,9335174030110500782264),(1172,544997681681326127),(1174,1040449725651345608),(1175,62126769537071),(1176,100616656707630),(1178,108208048162776981355307078),(1179,6863017558368784269427),(1182,4464621025927287545903),(1188,8486340029205837258813),(1190,9150593986729276547159),(1192,9298212941231439749181),(1193,856689267750810177992959418397),(1194,1058451471387484224),(1196,8634112177563386011744),(1197,1040455772629491847),(1198,102816149790859),(1201,8523413693231168676015),(1204,1135030266030686301),(1205,777502512753720606170252984367),(1206,131956429463761),(1207,103371644061172647422779471),(1208,67707852753721205614714937),(1209,9150666050929376960608),(1210,120410483581133),(1211,3449203),(1212,1053962173465280650),(1213,132502963200105),(1214,9298244509318241452204),(1217,623996742093032377854448730280),(1218,864792845160399020),(1219,1121528813870399654),(1221,8486511163792654278743),(1222,8486484158686758821927),(1223,12987642871351694524513),(1226,14429536390),(1227,1761418),(1228,98967926169768),(1230,132506252378321),(1231,34457559077345613054541851),(1232,9150670554525783621741),(1234,12282052742),(1235,1499274),(1243,1499222),(1245,1116976274834137143),(1246,75264524642109967228846253),(1247,1053962173465280683),(1249,136349642858551),(1250,132505379938511),(1251,579425459663930110100767072390),(1253,13208332681418425950255),(1254,8892267506062165672111),(1255,75264524642109967967109296),(1257,623997044324473749823011897524),(1258,1121528812863496361),(1259,1035925232752582790),(1260,1121515068766822581),(1265,9187564039927309738191),(1267,1103481976277581939),(1271,139101912785034),(1274,1139534415280079048),(1276,1843224),(1278,114852565094406981922807837),(1279,1085491220020134095),(1280,123707943551004),(1281,131945757810735),(1283,14020088508102268911676),(1286,103372308143979643743690822),(1290,114363101438023),(1291,134704738697416),(1293,132504104607790),(1294,9298280537014675341427),(1295,123709890977992),(1297,8634112159971199967296),(1299,131956429406289),(1300,9187577558973267247304),(1301,75264487681049131083939979),(1304,123709286916303),(1305,1085491219147604039),(1306,1925244),(1308,8486340029207381065789),(1316,1058472370632253579),(1317,8043753311868605218931),(1318,9187564043225643262066),(1322,9187564043226247241842),(1325,1121530463808970936),(1326,13356005721448725102666),(1327,1121528813870252208),(1328,1135044009322422387),(1330,9187460451637516640371),(1334,13577312604388663763017),(1335,4243188036700694315095),(1336,136902151184556),(1337,1085494518957400233),(1338,1121530462734844057),(1343,9298280536463375671411),(1344,1121523315976298665),(1347,9187446934790850674869),(1349,569508639911113083534869594227),(1350,132506252337354),(1351,8486475169637500305608),(1352,1585320401255915597),(1355,8486331036855090659496),(1356,6863017558368448749683),(1359,136901614297260),(1360,13208413754460270772294),(1361,1085468127255675049),(1362,111225787599529898595065903),(1364,1121523315976364201),(1365,1121498023584923801),(1367,1121515067424546930),(1369,9298280537012527595635),(1370,6937208072123024176724667607556183),(1372,481917599077490714),(1377,1121530461929537689),(1379,109412029908202684592807978),(1380,9150670557827942711495),(1383,1121528814205984976),(1384,7342801794834034060705374474338346),(1385,11806425149669825175577),(1388,492770742851743850281249112283767907377248),(1390,12618090917005437362255),(1396,1121528813870252205),(1397,103371201321342812893675584),(1402,9187564045425672847533),(1405,8486466158589753491590),(1406,8486466158589753491595),(1409,188029843734615),(1410,1666466560019808338),(1411,123709756661965),(1412,37782510950181812616658984),(1414,13651626506238756216882),(1415,916146359274931756155043266610),(1416,111225787599529900205940815),(1422,136903694131257),(1434,198465338834984),(1435,9150593952648576835612),(1436,127008761258150),(1443,136904768422005),(1445,8560329705972183711912),(1450,136903762043084),(1451,1121523315976560841),(1459,1441220604597854256),(1460,1139547610493149365),(1463,1612416766616059942),(1468,1121520016703463627),(1470,842273747645841542),(1474,227055057428550),(1475,9298244509318174679241),(1479,864759854173741120),(1481,9335174029561080512725),(1482,1842071214915747880),(1484,921139219441970303187357958226),(1486,1540284404713799705),(1487,1121523865060548665),(1488,1540294300586934359),(1495,129206576603275),(1496,9298244509318241714379),(1498,9187564043226247192749),(1499,129206576603341),(1501,127008023118031),(1503,12322906976431257542726),(1506,9335174016365196017848),(1509,12765664862997775466522),(1514,1121530463137489065),(1515,12618090910408166268998),(1521,14564319433),(1526,1121528813467541680),(1529,1085496714893582504),(1532,544757697290793402271456706700),(1534,7933036814229268684846),(1535,131953543487662),(1537,1049465169229701254),(1538,106115557187752),(1540,94905289007702009469853725),(1542,1040455773166624934),(1553,75264635363109004216041653),(1554,69823804979453883109982342),(1555,31131758528153741401669642),(1558,1080987070703984842),(1565,1035947225669755014),(1579,8523413693231168536710),(1581,9150593984536695742522),(1589,1135026963334570077),(1591,102815948431406),(1593,7600743172038122463310),(1594,9150287705671201398812),(1595,9150566928848098377817),(1596,11409866798),(1606,16980459747),(1610,846779546498138282),(1619,127005405601927),(1620,11812593799),(1624,9187577558973266985127),(1626,123159598211278),(1628,1585329197751697487),(1629,12416573609),(1632,1121528814205984944),(1636,13355929156955920621615),(1637,7261399777570449922909246547361830),(1643,9150548933144977547322),(1647,1008923974476701785),(1648,1117015863091470423),(1649,1121528814205788361),(1650,70428415458710187276583046),(1651,34156102444244244965580829),(1652,1117015867252736089),(1655,7896134288640320413774),(1657,118209782038662),(1661,9298280541963685331113),(1663,8560298174177856389209),(1664,1121531011081502901),(1666,1008925627905581208),(1676,13208386729564038815782),(1679,128106460790951),(1686,120960977551443),(1690,129206240805039),(1691,70730646931632093517660294),(1693,9335174025159879524520),(1694,11812552750),(1697,8486466127797655748697),(1703,7859263338288086687922),(1704,9150404784419448447030),(1708,114363102224523),(1711,12618117945200271351833),(1721,8486430115490425069607),(1722,1396179110363332663),(1723,9150404801458388541468),(1725,9298276025712023183453),(1728,11812519982),(1729,138553095626845),(1733,1121528813870096557),(1741,842267148361449518),(1745,100065759207481),(1749,127005875322926),(1751,1139547609419391129),(1754,136343804387383),(1755,12618550336945597931607),(1763,138542827675707),(1765,130306088231117),(1768,1121528813870317752),(1773,9187564034979037544632),(1778,8855491110951476633678),(1780,111829881506892948957519927),(1782,2072690),(1788,108203104088588605979025455),(1789,9150639005135377129515),(1791,83571004416057),(1793,8855491099955487432747),(1796,9150512885652569923662),(1797,9150422813660022513722),(1798,1139547609419407541),(1800,9298275989428407902297),(1802,9298086840441269624910),(1803,9298239962829606887517),(1805,9298122867041077305433),(1809,1532018),(1813,8117414164280441471115),(1816,9298212957725321977899),(1825,8634040080387332194393),(1832,1040455771018895529),(1835,76171476923427309207920729),(1837,8855401009271242760281),(1839,8634085150470546735193),(1840,7896044216647773003834),(1841,7895909108658951888924)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2527455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17ce39682070925 0x189e40f8add1011 0x297c6e883c11309 0x12fc23b89bd11ce) (w 0x2d626580b488ef 0x1f1a326c16f0535 0x1ed2327c7b90602 0x7dc32646519092)) (q (w 0x197e5c98a4a8c9b 0x138404c84a9173d 0x14fa330c253082e 0x122423b403d807a) (w 0x7c41c746638b62 0x199e5b3809902ca 0x2a621f9c3f301d5 0x199c3a54669842a))) (q (q (w 0x8d2336c1450cd6 0x19e623f80e70266 0x11fc27f80ed02e5 0x180441441738132) (w 0x1a0644a88208cfb 0x514374852d08c1 0x28a41b68b048a5b 0x19e41d24683951e)) (q (w 0x1a16084877a8cf3 0x118a343ca270585 0x17a2347c47108aa 0xfac49645e9878e) (w 0x15e45614695838a 0x1a6e63987ea8d2f 0x1ec214ec42d0539 0x1ea43d586c9010a)))) (q (q (q (w 0xf841ab40858526 0x7f60fe81e486af 0x162a1f0ca391041 0x46c461836b02b6) (w 0x7600e89ca8b17 0xdc21edc56707b5 0xab439d46a186e6 0xacc5d883428d47)) (q (w 0x1dc3de89cb0952 0x103c11f43438462 0x6c430a81930092 0x309c047819c8093) (w 0x13ec17a8049016e 0x1b5c149854509c6 0x1e9c06680c50742 0x64e5138448818b))) (q (q (w 0x193a0cece0b0251 0x230c4c7423f8ca2 0x2c740f242f58236 0xe0406582cb078e) (w 0x1ef43a98351084e 0x5143da864f0f8e 0x20ba165c1b10cae 0x10ac1e8868f0936)) (q (w 0xafa1a8c5d70cde 0x12ac212842306ae 0x1f7c3f387eb08fe 0xafe1ce86c70fc6) (w 0xdb425484171731 0xd5e2c683230b46 0x159420e863b06f1 0xaa434986ff06ae))))) (q (q (q (q (w 0x221434182d5120a 0x194465c83c70726 0x1a443e082310252 0xe744bb811b1186) (w 0x4a61d883a10dae 0xb0200ec01d1991 0x289c06942a98cf6 0x20bc513830081a7)) (q (w 0x19bc0ad42c1900a 0x7643be42d58fd6 0x32e43288463105e 0x230c3558c6b0892) (w 0x1c540d886150236 0x382c08f4357828a 0x1cec1e9813a86f3 0x1d2c389873c8277))) (q (q (w 0x1cbc39a81990763 0x2132207c1b10c2a 0x1a52212c3c7038a 0x16c4207442b94ca) (w 0xc6a231c0a10b7a 0xd340d444e3886e 0x31dc63a88df0d52 0xde608d86ab06f2)) (q (w 0x71451485651619 0x4ec1ce897714ca 0xf1c1bc87350332 0x46c46185b30062) (w 0x28405284630e86 0x7164ad80088277 0x138e3a584f709c5 0x126227dc153132d)))) (q (q (q (w 0x1cbc271882f1cb6 0x1c54207873509f6 0x118c3a181450276 0x4ee39f80a1014a) (w 0x103e39785351c21 0x38244288ce70085 0x284052819d18ea 0x289c23183030e86)) (q (w 0x237c021419d8276 0x289c05087b50ee2 0x4a41b144fb8276 0x2efc159865e8253) (w 0xd8e1e387751cc6 0x15542b2836d0645 0x8bc23f8b0f0e76 0xd8c673875b1002))) (q (q (w 0x1a4409481990b66 0xe744bb811b1186 0xaa2094c303078e 0xbcc16c822f07c6) (w 0x230c34887750e9a 0xaa618184490236 0x16cc1548ce70e79 0x294094848b0e6a)) (q (w 0x289c23187430142 0x4a627d819d0276 0x28409485b31121 0x4a609d8a270892) (w 0x16ac25484170e95 0x385c2078d7503e2 0xf1c09487351c2a 0x28405284490606)))))) (q (q (q (q (q (w 0x6c432b8743144e 0x4a639f84630276 0x147c2e9413b8b6e 0x1c5421b82570932) (w 0x4a46f6419d828a 0x51438a84e28553 0xb9c40242d98e5e 0xb643be882f03b2)) (q (w 0x185438a80a10e6a 0x46c0d881450d56 0x4a409d87430552 0x16f44b441298e7e) (w 0x4ee08d88c308da 0xaa61058e5710a5 0x29416cc11b1186 0x1c421b1c5b10142))) (q (q (w 0x1db473084eb069a 0x21b43ad440f8f8e 0xec439744178e9a 0x6640d886150b7a) (w 0x284052813b081e 0xfc4405413b8b62 0xb2c4c643b18ed2 0x7c439881e51aea)) (q (w 0xe7c4ec85a717e6 0x195c1e38a8f05a2 0x135405781b10416 0x16f411080a1014a) (w 0x16c4094836307e6 0x25439d413b8276 0x16c405080a50276 0x754567413b8b6e)))) (q (q (q (w 0x16f45a58c6b09ca 0xd8c25f821f14fe 0x28409d85b70b62 0x57a09dc129015e) (w 0x5f44e6415f82fa 0xde4018421f815e 0x29408d88c30b66 0xb2e094802f0142)) (q (w 0x104c4e183f90e91 0xb460d886450212 0xd341a1821f0e61 0x2bc3e3876d09d6) (w 0x134210fc39d0d8e 0x5f43708279121a 0x15442e48e108687 0x25dc23f82d10a8a))) (q (q (w 0x6640838109073a 0xd0c398810707c2 0x6221b1c21f0332 0x5f431b815f1952) (w 0x25ea0c4c0a1014a 0xcec6fc854502ca 0x41c1f083798212 0x6641b181890e62)) (q (w 0x2940948743043e 0x1b1c0d886450142 0x62609d82cb073a 0x1f1c3b68e0b0931) (w 0x10dc4d0831a843f 0x5947088c7504f2 0x6c4322833b05a2 0x87e10f81450e2a))))) (q (q (q (q (w 0x1de442684991041 0x1d0c1a18731043e 0xb2c05080a50252 0x6bc1bf421f8276) (w 0x2fc036817f0a2a 0x275455780af1cc2 0x76439e417f878e 0x5fc0d7c74b0e5e)) (q (w 0x31ac1b58449069a 0x1c540c4821f05ce 0x6c40a286ab0c2a 0x29409487430236) (w 0x5fe09d82cb0142 0x1d2418984350dbd 0x213463a8393020a 0xd3412583030472))) (q (q (w 0x114465d85411226 0x1a9406080e31806 0x1d0c057817d02c2 0x185432b805d0142) (w 0x46c46188530362 0x4a401787350332 0x1de2071c13b014a 0x4e40838379012e)) (q (w 0x2843a180e30e62 0xe7436381b10c8a 0x66408d88c310a6 0x294094802f0e6a) (w 0x2a3a04bcded0276 0x11fc1f9855506da 0x38e1e387791cc6 0x185411c82570e95)))) (q (q (q (w 0x1cc2082c1990362 0x57e07f810902be 0x82c0cc810501c5 0x6ba071c39d12ee) (w 0x51438a81b10c2a 0x38c17381058e6a 0x230c39a82a902be 0x28404b811b0d56)) (q (w 0x1d0c094817f014a 0x109467440978276 0x57e2d98c7681c7 0x10a40af85b30a15) (w 0x46c461872f10a6 0x4a405080a5005e 0x261c22f827c82bf 0x2bc24481990eb2))) (q (q (w 0x1aac32b810505ce 0xb6408d81b10e6a 0x25c094815f0e86 0x25e05080a50276) (w 0x159c22884430b2d 0x25c39f41058332 0x4a61ec8326812f 0x1f1441a886d1011)) (q (w 0x57e0d787428277 0x60a08ac1150e61 0x46439841618292 0x44e08987308233) (w 0x1cc2070c14901c1 0x5244c2417d8d7e 0x60e378873082ff 0xf520c4ca2b0e61))))))) (q (q (q (q (q (q (w 0x52448741af8292 0x82e0a48c2483b3 0x1cc210fc1490d11 0x3394398425792ba) (w 0x9f6280873084f3 0x1be2154c149152d 0x5245ff42cb8292 0xb660a48a8a85a3)) (q (w 0x1cc2189caa30e61 0x34d4398431b88e6 0xb5e16b8730864f 0x1d621a1c14913ad) (w 0x2a0439843638292 0xdfe5f9873086f3 0x1cc21c9c3df0e61 0x52445f426784ce))) (q (q (w 0x47608e8730873f 0xcfa072c14901c9 0x524490433f8292 0xf7e0a4852687ab) (w 0x1cc21f0cca70e61 0x258c3984015802a 0xfe621e873087e3 0x1cc218fc149063d)) (q (w 0x1bbc3984395872a 0xa960a482a4881f 0x1cc21e0c3c10e61 0x5dc398443590b2) (w 0x5d60ba873082ef 0x6ea21bc57f0e61 0x74c39841498292 0x74e15387308377)))) (q (q (q (w 0x1cc20b1c1630e61 0x189439841238246 0x10f63348730854f 0x1cc2185c30b0e61) (w 0x36c39844438c26 0x7160e2873081b7 0x2f12164c2c90e61 0x37a4241445f898a)) (q (w 0x25c399446388fa 0x1da204bc0a9015e 0x23c05b4417882e 0x120e04b873688e7) (w 0xc8406081651b01 0x12660d8865708a2 0x124a268c34d0601 0x75c0da44e384a6))) (q (q (w 0x1d2c2718734836b 0x138e24181fb0b62 0x51433581d70a99 0x124a27dc1b10cae) (w 0x138c3a445019b8e 0x1456129887a89c7 0x35228fc0cb03cd 0x7e43b48461013e)) (q (w 0x149e24c86010bde 0x16c426a80970e6e 0x1d2a29ac1b10c2a 0x32c2c145418c02) (w 0x236c2bfc8210a9b 0x94c2b945838332 0x1cd22d1c82f0b2f 0x120c2d884d50a82))))) (q (q (q (q (w 0x3540de872c8a83 0x172604b80a3014e 0x1f32152c0d50549 0x175e3ed87930602) (w 0x6c430a80970a4d 0x15fe0cc857e8a4f 0x24e3ff819d0125 0x19ac213828b0701)) (q (w 0x79a0cec1450e2a 0x15fc01988950296 0xa2e1ad8bb68297 0x1eec39d8e610755) (w 0x1a7c0fc859c8757 0xcca2bfc3b10ed2 0x27c06a87830186 0x205c40583730afe))) (q (q (w 0xcce0cc80970fb6 0x1d542cec3d314dd 0x1f1a309c76f013e 0x1a5c6ed43338666) (w 0x1a843dc46258806 0x1f2231bc7bb0f8e 0x1e3a31dc7ed0c02 0x31c306464f83f2)) (q (w 0x6f40ff8451049e 0x51433581b303f2 0x16da0d9c1b10cae 0x22d43b445418a82) (w 0x16f425b465f8066 0x1f440cc851e8cd3 0x6c432b80970f66 0x6640a5451f8a82)))) (q (q (q (w 0x147c0d886570e6a 0x1cf20a5c5410b62 0x52c2db451f833a 0x1da406a81bc8297) (w 0x150604b80a70146 0x1f341e8c3d1031d 0x1d52337c7d90f9e 0x6641c2467b813e)) (q (w 0x1a4e418846e8d13 0xa6234bc0c903cd 0x19ac35887150d26 0x8ec08084728d27) (w 0x239432e86970472 0x100c22f85aa8203 0x16bc6db82248477 0x11ce0b5852a88bf))) (q (q (w 0xdcc0f88b470839 0x10763e087b90a3a 0x25c3d984630f99 0x125c1e2452b8296) (w 0x7c42b2836d0b52 0x6646ba85510aaa 0x25dc0d8865708fa 0x5ac2964497873a)) (q (w 0x1ecc3e087b50ca2 0xb7e16f87e68b53 0xe5a262c4c51a01 0x13142d34397844a) (w 0x117c05f821d0b56 0xdcc5ce87530806 0x1eec3dc81cd0e76 0x1a742de814b09c6)))))) (q (q (q (q (q (w 0x205a22fc11b0a6a 0x8fc3dd44c58afe 0x14d62eb87ce847f 0x202a24bcb55092d) (w 0x1cec1b9852b0c02 0x135423e8555092e 0xe744bb85b10296 0x1cda24bc4e30332)) (q (w 0x161c62b457f886a 0xde42bf818b07c2 0x25c0d88657092e 0x8fc0cc814b09c6) (w 0xf8622f85b10b7a 0x117e3e78b8f0c25 0x199450e869d0c31 0x3fc6c082391a3e))) (q (q (w 0xacc1bc84f30316 0x13bc24e8c78892f 0xa7422f8253092e 0x1cec199873d06e6) (w 0x6641a5842b11d2 0x138c0eb80970e6a 0xbf415785bd0b62 0x20ba14ec14b07c2)) (q (w 0x18042f788170876 0x6c431d86890c2a 0x18542f742fd828a 0x122c17e873687c3) (w 0x52c26a8097047e 0x8fe2d884e30b1a 0xdcc0a78b9d0cf5 0x1f3c3ed87cd01f6)))) (q (q (q (w 0x16f414e823e81f7 0x19340f9832e853b 0x20bc17ec51d125e 0x1cdc2cb832f8332) (w 0x5141ce866b12ee 0x117e2c6848b09aa 0x7cc0fb81010d25 0x29bc1e4878f079e)) (q (w 0x40621382530332 0x52c04b845f0e69 0xa7422fc5b109c6 0xe5e2018396853b) (w 0x22c2de85b10756 0x52c271829d03c6 0x149c34e80fa892f 0x16c426a80970236))) (q (q (w 0x78c39d85bd092e 0x3ee0a5829d09c6 0x1ee41c083c70375 0x16f42d887bb0f8e) (w 0x3ec0a584e3053a 0x13be2138892893b 0x25a4327809f0eb5 0x6ea279c89309de)) (q (w 0x3fc63c41bb87ea 0x19740ef82390182 0x7e414b866b11ca 0x94c0cc81bb0eba) (w 0x330409886fc8377 0x1cec10c84e508c6 0x28d427987ff0376 0x52c04b849d0e6e))))) (q (q (q (q (w 0x138c14e85bd0b62 0x13143ed40fb81f6 0x1d54213859c8263 0x1d720ddc7cf0f9a) (w 0x6ec327875b0202 0x1cec0cc83970262 0x25c0f1808b092e 0x138c14e85bd0b62)) (q (w 0xd62080c0fb0296 0x4c63b4865f02ce 0x19c39d84630431 0x202c1ce89770262) (w 0x1f1c3ed88170fda 0x16c4271814b012e 0x40407d829d0b7a 0x2fc10e86108263))) (q (q (w 0xd341e384cb1ba2 0x1f3c3e683010702 0x2aac3a941bb897e 0xf1c14284cb1ba2) (w 0xdac12c825b069a 0x1ed421383cb0892 0x199a10ec7bb0f72 0x874142c1450cd6)) (q (w 0x25c08081310376 0x16c4271814b03ae 0x3ee07d829d0b7a 0x16f4271842b0295) (w 0x19ac47281e68203 0x31e40b280c116ce 0x40439d83331a7a 0x16f424187350332)))) (q (q (q (w 0x40607d85b1022a 0x19ac4bb88db065d 0x4560a2839d0e8a 0x14c2080c45f0201) (w 0x374435e81f10cea 0xeac213840308de 0x1ecc3dd87c70f72 0x143c2d885bd012e)) (q (w 0x2ba41a681e30116 0x40457a8137027e 0x4c607d814b09c6 0x1f34295842704bd) (w 0x4de04b87cf0fb6 0x1bf46e8867505e1 0x202c26284630806 0x1544b441bb8332))) (q (q (w 0x15644984ef0eb6 0x1c8402a8de90ffd 0x6ec3278b670cd6 0x245423e8131026e) (w 0x9b40b2813f0e76 0x22c1a68a61138a 0x143c57a8d8b03c6 0x75c08085bd15d2)) (q (w 0x3ec2d8814b09c6 0x16f422f823e80ab 0xc8409b410180aa 0x7c411383f50e76) (w 0x16f450e858914b6 0xd341368165196a 0x12fc574850f15ea 0x75c04b80550202)))))))) (q (q (q (q (q (q (q (w 0x2f42d8814b09c6 0x118202ac0fb0172 0x2e60d8868907c2 0x94c07dc0a70ed1) (w 0x135434480b903f2 0x13542418735022a 0x16c40a5858d0916 0x1cd202ac4e300aa)) (q (w 0x16c402a84e30cda 0x16a202ac4830296 0x1542db40b9812e 0x4065368b0880ab) (w 0x4560a985870a11 0x66402a81b10cae 0x19c0c483248263 0x79c4e381230182))) (q (q (w 0x26fc0ee80131aea 0x75c04b8131002a 0x66402a81b10cae 0x1f9419e8818826f) (w 0x1ac44078823104e 0x207a09fc1450dd2 0xad429e414b8c1e 0x16440fc880907ce)) (q (w 0xafc25283530d12 0x15541c881450d62 0x6641ce89770aa2 0x11fc1d086d7110a) (w 0x182a0c4c1d70296 0x186a0b8c18902e2 0x12cc2b4845d0266 0x5c441683a50fce)))) (q (q (q (w 0x5143588193110a 0xe441d086d70d8e 0x52c23f85510aaa 0x6641ce897703ae) (w 0x4cc47f86888267 0x1dea099c1d7027e 0x6cc0dc8761013e 0x208c3f288191006)) (q (w 0x17a4191413f901e 0x5c61ce89770fd2 0x1cec2ba83cf0e01 0x2214344832303e6) (w 0x5c42528cb9078e 0x15441b683910aca 0x514358847f0aaa 0x25dc0cc83a10dae))) (q (q (w 0x17aa0b8c58d073a 0x2324548853d0846 0x20040f983531972 0x1a242fd87e30876) (w 0x16340a286b102e2 0x19e440d4171827e 0x25dc1d086d70d8e 0x25c41914189873a)) (q (w 0x1cec1b685650d12 0x256428285550aa2 0x6240b8880d0ffe 0x1cdc099858d027e) (w 0x25c2e281370b66 0x1541ce897703ae 0x452099c7350332 0x1084696411580aa))))) (q (q (q (q (w 0x32e409fc55505de 0x1f243e98a2314ba 0x1ac43e787db0faa 0x1b5c1ce8977028a) (w 0x4143a441718742 0x75c6da874b0296 0x6c432b81450e0e 0x1a22082c39d12ee)) (q (w 0x1ac425283c7108a 0x11fc2a88565028a 0x64e0cc839d12ee 0x13dc292856b0201) (w 0x15440c987ed09fe 0xe8436b86e908fe 0x19341ce89770332 0xb82080c1450cd6))) (q (q (w 0x10ec0f98b1102da 0x1a242fd87e31042 0x19f40a286e90202 0x5cc1d241018b1a) (w 0x414080881b105e 0xe8436b81450cd6 0x195c08a81710cfa 0x4cc04b81990362)) (q (w 0x17d2080c73500aa 0x205c4ac862d027e 0x4540b881010c6a 0x25dc0d88657012e) (w 0x1541d086d7073a 0x40609987350332 0x30b404e870900bd 0x9c0118d8112da)))) (q (q (q (w 0x48c060806d17fa 0x27c00981e7138e 0x26fc11c824b01aa 0x75c04b801501fe) (w 0x1540d886150cae 0x40409987350332 0xd5c0d9836e802b 0x19f441087ed1016)) (q (w 0x360c292410580aa 0x40400a8535020a 0xb0439a8133012e 0x2b640998101002a) (w 0x40400a85350cfa 0x1b5c04b87350266 0x206a00ac0550742 0x16ec39641018652))) (q (q (w 0x1da40fc8688820b 0x5439b80a7020a 0x41639a85b3012e 0xc8a08ac1370e69) (w 0x1543a1412387de 0x15d40fd86888267 0x19ac326862b0dfe 0xe744bb847f028a)) (q (w 0x6d4127824d0332 0x16b209bc1d70296 0x123c0f884b50952 0x1fa428282b90d12) (w 0xdb42b281230e76 0x1b1c23f85550aa2 0x48e0cc839d12ee 0x1a240fc80a70ebd)))))) (q (q (q (q (q (w 0x171409981370246 0x41439a81150e6e 0x48e04b8055002a 0x48c41181e10311) (w 0x195c04b85c50e6e 0x48e39a80550362 0x1f243e684750fa5 0x4de3e887db0faa)) (q (w 0x41408a81230b92 0x1541d086d7012e 0x66c0904015802a 0x34082c10b0c56) (w 0x7cc0ab85db0256 0x32c25584af0446 0x1efc3d987c104d2 0x25c3de823100ee))) (q (q (w 0x19140a2866b03ae 0xe744bb86c70362 0x332203bc01500aa 0x288c03f833b0a46) (w 0x75c3e887d50fa6 0x6642a688188217 0x15400a8077022b 0xcec14884508243)) (q (w 0x48e0cc81070196 0x2dc064808f0085 0x206c064c64d0bb6 0x41c126824f0246) (w 0x42c09081090272 0x19ac04b80770332 0x6c432b8645028a 0xe8436b839d0d8e)))) (q (q (q (w 0x1de2e2801500aa 0x191404b810b0f65 0x1b5c1ce86c70362 0x42e00a80550742) (w 0xcdc1a683450f69 0x2a940ab82b305de 0x1f1c06589cb14ba 0x1ef411887bf0f82)) (q (w 0x6c432281450dd2 0xe8436b839d0d8e 0x1dc085801500aa 0x1542c188228243) (w 0x48403b810b002a 0x42409186808257 0x48409581238332 0x195c00a810b00ee))) (q (q (w 0xa0200ac1b10c8a 0x27c3c04077829e 0x7ec0da89bb04a2 0xf1c0c7410b8d12) (w 0x1cec23585650b4e 0xe744bb8043086a 0x1cd4085868903e2 0x29d439641218906)) (q (w 0x4c42e1412b8aca 0x10c43c1413180aa 0x10ec04f83cf1192 0x1fb43b484a51972) (w 0x34f209fc6b1102e 0xcc44a816501fe 0x514098813f0297 0x7e40f981fb0332))))) (q (q (q (q (w 0x10d439d87450d12 0x5424580970e6e 0x1382098c7350242 0x94c3a2812b8256) (w 0x42c0f881f901f6 0x4c424186890cfa 0x48609080550e6a 0x234c6d782251729)) (q (w 0x16cc3dc818f078e 0x122c05c839f0e76 0x7c411d830f055e 0x19ac3e0888f0c12) (w 0x2e604b87b3028a 0x2e605c80a70f75 0x15e27b825b00ad 0x7cc3a980b90f8e))) (q (q (w 0x223c497892915a6 0x1ecc3e0816b0c9a 0x12240eb80970f7e 0x1ba433580150916) (w 0x2e602a8121028a 0x223c25c809f1aed 0x9440a2866b02d6 0x20b2098c1d705da)) (q (w 0x208a01bc131006e 0x6640a2866b05fa 0x322098c39d12ee 0x6c432281450cd6) (w 0x93c12681390212 0x4c43a28199020e 0x171424580370b1a 0x48400a80970906)))) (q (q (q (w 0x20a200ac0b900aa 0x197a01bc8230c06 0x18544b58723013e 0x6640848895035a) (w 0x542418037012e 0x48402a81b10172 0x22544178ad301f6 0x5424180370212)) (q (w 0x51433580b90332 0x37b400ac0550242 0x1cb41f2849e806f 0x124c06a809f0e7e) (w 0x1d1439b8db50e92 0x1d2a05cc097006e 0x6dc3a140c9806e 0x5405c87450b1a))) (q (q (w 0x15439a84830192 0x32605180d48173 0x36d405c80fb8926 0x4862418037012e) (w 0x16ec3b081b70ec5 0x2e439a80a70e96 0x163402a80370906 0x20a200ac0150242)) (q (w 0x71201bc82311b6 0x120a05cc15300c2 0x42e6f687350216 0x1572090c84708a1) (w 0x15bc0cb81db006a 0x6c43228461020e 0x75c090403583e6 0x12f2090c1b10cae))))))) (q (q (q (q (q (q (w 0x59c2094131966a 0x2d5440e41398206 0x144407c80f50476 0x128419f82cb063e) (w 0x178c19040f5897e 0x192411a40f98606 0x6c430a847f0c96 0x6641d086d70d8e)) (q (w 0x4fe0fb839d12ee 0x16342e285210e82 0x4cc24c80150216 0x4ce6f687350906) (w 0x160422881f114b5 0xde425080bf0182 0x37b425f805d0912 0x6c432b80550266))) (q (q (w 0x17608580150e6a 0x288c08480cb0039 0x1b5c36387d30fa2 0x17200ec39d0742) (w 0x1532090c7350242 0x16cc40041338332 0x227c19c800b011e 0x41c1278291016e)) (q (w 0x4cc40c81091572 0x7409081f303ee 0x171402a80970332 0x17439a81b10c8a) (w 0x323407a400b9bda 0x1540eb805d0016 0x115a005c10b002a 0x18bc3dd8e0b013e)))) (q (q (q (w 0x2c0eb80970f8a 0x94c27d8834803b 0x148400e8737036a 0x760058097002a) (w 0x7439a81230e6d 0x19ac0eb809702f6 0x6c432b8645028a 0x208200ec0550016)) (q (w 0x176344814b027e 0x1cd40cc84830cfa 0x15400580150a42 0x2b2047c01d0b1a) (w 0x19ac14b832104b2 0x2b61ce86c7028a 0x2b40f981f71995 0x1ef43e380cb0272))) (q (q (w 0x25c3df87b30462 0x6c432280150a42 0x154005839d0d8e 0x1cdc0918114815b) (w 0x163404780ad016f 0x6c43228657003a 0x7602a800b012e 0x2c0da82530a81)) (q (w 0x23c2c6805c811f 0x148439a81990cfa 0x5400e80550016 0x2dc39a401d8906) (w 0x6c432b8645012e 0x7600e80550016 0x382c22685cb0715 0x182422280d5013e))))) (q (q (q (q (w 0x51433581d70f8a 0x2c3e380970f66 0xf469e405d8f76 0xacc5b78bb0807b) (w 0x23e4e2810f068e 0x18941ad8dcb0a7d 0x2de3298748815b 0xba2085c00b0e95)) (q (w 0xf41a6814505ce 0xcc0b28015003a 0x120c39a810b0016 0x43e0538766807b) (w 0x42c08ac5bb13f1 0xf639a803d0906 0x42a090c14f088d 0x51433581d70a2a))) (q (q (w 0x48e241803d0e6a 0x1d82099c01d05cd 0x6743ae4139815a 0x187c00c8093015a) (w 0x65c0ed856f0aba 0x191409c8447020e 0x5942dd82530362 0x2640f981f10066)) (q (w 0x200a00cc1450cd6 0x1f7a049c80f033a 0x24c01a87e1033a 0x94c04c81330032) (w 0x7400a81230216 0x1cd402a81450cd6 0x43a00cc483007a 0x1e0a00ec6530b76)))) (q (q (q (w 0x4cc051880b0b3e 0x1cd402a800b1c62 0x45400c8483007a 0x6639a84830032) (w 0x1f1402e80c90889 0x2c0a2866b012e 0x1e1424a40358906 0x93404f8e1108b6)) (q (w 0x1114323824f01aa 0x25c40b883503f6 0x64245852103ae 0x2c00a81450cd6) (w 0x19ac05b80350906 0xf62418035028a 0x120c0a2866b0039 0x76085803d006a))) (q (q (w 0xd63aa83d3096d 0x8641a689750b85 0xf1c45d84030606 0x7c40fc8dd10ed2) (w 0x1cd41428689102e 0x122424184bf0016 0x7400c801500aa 0xb8c04f8e1a807b)) (q (w 0x35440b816501f2 0x25c24980990642 0x120c00e8019002a 0x2c0a2866b007a) (w 0xdd4044405d8e6a 0x2e1c2bc857b0562 0x1740f88dd114b6 0x5400e800b00aa)))))) (q (q (q (q (q (w 0x1d2a01ec03d0032 0x13d46608165021a 0xe8436b87351992 0xf41b1847d0e86) (w 0x154005801503ae 0xf6241801d0032 0x22841f780810ee5 0x17625f89cf071e)) (q (w 0x7e43a980330ed1 0xf04040c3210802 0x12241b1805d02ca 0x120c00e81d7012e) (w 0x1540058019007a 0x20405a405d802a 0x29544be899d02ca 0x154005805d0f6e))) (q (q (w 0x5400c801d097e 0x2932005c03d0906 0xd344e2826107f6 0x1e8c2138524802b) (w 0x1e6c3d587a50f62 0x47400580970f3a 0x1cca00cc5b10b7a 0xc14185401d8016)) (q (w 0xacc01ec5090696 0x212c026848f0182 0x203440a8959101e 0x7406c82711022) (w 0x6600c839d0d8e 0x337c24a40558b6e 0x27c3ae8075040e 0x9ba02ec0970f9e)))) (q (q (q (w 0x1c5402e8ded05ce 0x204440a884b028a 0x15400e80d904e2 0x47400e40198032) (w 0x1f405c87a280ab 0x1cec47b8641031e 0xb1c3ce87ab0f5e 0x2c02a84890b9a)) (q (w 0x1eea02ec019012e 0x1974461823908e2 0x92c14c866b0ce6 0x17c0ca809d031a) (w 0x30b4384896d02c6 0x594674834d0162 0x19407f80231ab2 0x14242218d8100ea))) (q (q (w 0x35c2a3806b1b56 0x6402e85b7003a 0x8dc5e54019812e 0xe744bb811b0d56) (w 0x1761b983a10dae 0x1f4c3ed8a2314b9 0x7ac67f818e80fb 0x9c63c827900ca)) (q (w 0x1d439d8d370c0a 0x20603880430b66 0x269a03ec07d0fa9 0xcc55a408982a6) (w 0x9c69e816500ca 0xbbc316807d1a6e 0x1b5c03a873b0c0a 0x46c1d087350d3a))))) (q (q (q (q (w 0x22402a8081012e 0xbaa03ec01d00e2 0x109c180838114da 0x1f1c3dd87b909ee) (w 0x1ba43df87c10f7a 0x99a040c1450e2a 0x113c5fc40ad82ea 0x7b406f80b10af2)) (q (w 0x73c63c804700ca 0x2b4013802505fe 0x1d43028d37000e 0x2242db84850ff2) (w 0x1f400e80711bda 0x36a003c019012e 0x36042768999041a 0x9606b843d1b56))) (q (q (w 0x36042848113086d 0x1c406b8dab004a 0x6600c8007003a 0x960e682ab0d29) (w 0x2c402f81cf0139 0x8c4b68709185a 0x360428484431ab2 0x16dc032806b18f2)) (q (w 0x6400e80d71bda 0x120a003c097000e 0x1814193816508c2 0x16c418d80d5132e) (w 0x1c0518071012e 0x5040564019803a 0xb4a011c3fd13de 0xd1c01182ab16f2)))) (q (q (q (w 0x1642b680bf0692 0x8e00c80d9000e 0x298426781eb0ec9 0x2c1c338841b08f6) (w 0x1424004806f0c0a 0x36401185c302a6 0x8e003843d0032 0xfbc532856d13e9)) (q (w 0x1be03a801c80bf 0x11840d384d70ab1 0x120c5e5818f069a 0x283415980430692) (w 0x9c69e873502ca 0x1cec3028d3705de 0x28c04b80a700de 0x1a7406c8089000e))) (q (q (w 0x74011811b0d56 0x29c007407d8032 0x11840768201040e 0x9142a184930276) (w 0x1b5c03e80d50e5e 0x185435587150d8e 0x46c0a2839d0742 0x28c04480230362)) (q (w 0x74003800b012e 0x13843ed400f8032 0x19d423081ab0fa6 0x59406f85650362) (w 0x34f463c804703da 0x1d43028d37004e 0x37b4051808901aa 0x25c00e80d9001e))))))))) (q (q (q (q (q (q (q (q (w 0x652003c019000e 0x39440e8800f8ac2 0x360408984370316 0x35c02a8c790a12) (w 0x1e0038097003a 0x16aa00cc3f3150d 0x9e467185a5142e 0x6430284f109ce)) (q (w 0x16c4038837f041a 0x13d456440198516 0x2a341a482ef09ba 0x9e469d402386c2) (w 0x181469b80270bda 0x1f600385b301b2 0xd6c1a382ff19e5 0x364003807d00b6))) (q (q (w 0x1ffc02e880e80b7 0xbbc03d87bb12b2 0x1d406c873b0c0a 0x17744ff405d8112) (w 0xb5c0e481dd0a72 0x16c402e83610692 0x1eea02ec01d000e 0x181c3bb407d8be2)) (q (w 0x27640a88170ffe 0x17402a80890b85 0x16c2e1405d803a 0x17421e80890032) (w 0x2b200cc01d000e 0x16e16b80bf0136 0x33cc69b405d800e 0x11c2be82b08137)))) (q (q (q (w 0x1d430282ff04aa 0x1214044809b00ba 0x6400385b701b2 0x1542844019803a) (w 0x17600c801d01ae 0x1746c0853702f9 0x122413a8c0d1672 0x6406b800700aa)) (q (w 0x2e143354055803a 0x5941598ce90536 0xf4284831100ca 0xb2439d8c791b02) (w 0x35c2a385b705ce 0x6402a839503e2 0x58a01ec01d000e 0x1541ca803d03a6))) (q (q (w 0x1c00e801901ae 0x6646d8134800f 0x269201ec07104e1 0x1c400e80751492) (w 0xd3450a4055803a 0x128c550810908ce 0x20344ac880f02d6 0x1f3c3dd8811102a)) (q (w 0xe743638055012e 0x6bc1a2405d800e 0x119c46582ef0566 0x1f443ec8a230212) (w 0x25c3d987d50fa6 0x1b1c0a286e900aa 0x206204dc007073a 0x1ba43df88230032))))) (q (q (q (q (w 0x231c2864019828a 0x29c39a863f07be 0x1472056c0970146 0x2b404d40b59bfe) (w 0x1c00e827100ba 0x231c0518780816f 0x2dc3e2882d02d6 0x9c4003805d0136)) (q (w 0x25c1d4405d803a 0x74038805c8137 0x6600c882680bb 0x2b63e280ad0f75) (w 0x2c05a8ded0b29 0x17402a848300ca 0x20d205ac01d000e 0x2d441681b71bda))) (q (q (w 0x15400c805d015a 0x120c003801d04e2 0x11b200cc01d00e2 0x10a4046802d009e) (w 0x188c128868d0ac6 0x514335811b1186 0x1f344368a00805b 0x16dc2d887db0b7a)) (q (w 0x1aac35387cf0f66 0x18540a287150236 0x13e00e80970362 0x14bc0118a231bd9) (w 0x13c3e983a10dae 0x6404b86a70f9e 0x83c3974019803a 0x28c4fc81450cd6)))) (q (q (q (w 0x1cd403d873f0e92 0x7200cc019003a 0x4b200cc01900e2 0x163c23984b10632) (w 0x1b0437284810aa2 0x25dc068860d0466 0x81433586e90c8a 0x6c41ce824d049e)) (q (w 0x5ac497851d028a 0x191412685ce8047 0x5ac0d8892f0a3a 0x13540118744809f) (w 0x6424580070016 0x19a2011c4830e6a 0x6431885b1012e 0x202c6c18a6e80ab))) (q (q (w 0x1d439d85bd0b62 0x17600e80190c62 0x17dc314809f0ee9 0x1cec02e825305f6) (w 0x16f42d8807500fa 0x7402a80190c62 0x27c299875c80ab 0x27440b82530ace)) (q (w 0x1cec04b80550f9e 0x16f42d8807500fa 0x1940714055803a 0x202440a8d7b14de) (w 0x16f403a873b00aa 0x6400e85b10916 0x22400e40558b6e 0x19140c7805080bb)))))) (q (q (q (q (q (w 0xc2426981b10e76 0x7402a848901fa 0x1ee00c863100ba 0xc0c39d834d1775) (w 0x18c404b87cd031e 0x63c032875a80fb 0x1ec03a83870e76 0x6c433a805d00fa)) (q (w 0x5143838303069a 0x1d2400c8631003a 0x1ee173805d8e7e 0x204403ec109009d) (w 0x2c04b880f0f9e 0x4240278744811b 0x2b65818348813b 0x646f68d830b15))) (q (q (w 0x205a03dc07b00ba 0x6c40848ded061a 0x25c3dd880f0f9e 0xc3441a40b58016) (w 0x1f646fd81b11bda 0x25c05a807b0f8a 0x17402a80070016 0x1760538cd680ab)) (q (w 0x1f1c02e82730819 0x17602a80970f66 0x1f6c4aa85e10edd 0x181c3a6407b8f9a) (w 0x2f5a05ac7690eb6 0x23bc273880b1466 0xf641c683c307fe 0x17403d80b5040e)))) (q (q (q (w 0x1cec05380a301aa 0x8c2de83610dee 0x6402a85b1012e 0x29c13940238b6e) (w 0x1ecc3e0851d00bb 0x18fc19c407b812e 0x30400380970136 0x6424480fd09a6)) (q (w 0x27604e8e42816b 0x2de43c835d0691 0xacc5eb80a70139 0x14403d80b5016e) (w 0x6c439d869d0c8a 0x22418484d30236 0x15424580070016 0x64011848901fa))) (q (q (w 0xf1c3764051803a 0x2242e187cd048e 0x46c34e8bbb0e76 0x27600c8361012e) (w 0x33c1e381450a35 0x29c2d984c113fe 0x27400c83610a42 0x7401180510e6a)) (q (w 0x2f5c3ad40b580aa 0x46c0a2869d071a 0x1bdc39d83490566 0x170c0538247078e) (w 0x1441b0809d016a 0x8c00c801d00aa 0x165403e803680a3 0x1c005807b0906))))) (q (q (q (q (w 0x1446f680230916 0x124a00cc0550032 0x17604b87b300ba 0x27e203dc1210fa5) (w 0x17403d8145071a 0xd8417380a301aa 0x1d46f6873b0032 0x25c00e802300a2)) (q (w 0x663a48055000e 0x642c68ded0101 0x1460df80568047 0x179202ac0931051) (w 0x144c5748d8b10b6 0x2ec41a34057817e 0xb7418b80ea80bb 0x1ee1b0833113c6))) (q (q (w 0x119a03ec2530ba1 0x165c3a540818352 0x16c400387350906 0x3142d987a2813b) (w 0x1b243d4816b0672 0x25c3ce87ab010a 0x2baa042c0070016 0x243aa815307a6)) (q (w 0x1d439d806b00ca 0x1a7403880970f9e 0x22404240b58236 0x8cc10989b68113) (w 0x30465885db0aca 0x147449781f1126e 0x6c4322808500b2 0x2de0448019000e)))) (q (q (q (w 0x7c432581690f31 0x39c02083150092 0x208c080854509d2 0x2dc40d88051c06) (w 0x1b1c36b80b50112 0x16340d8839d0742 0x1cd404e8085000e 0xada020c5c50032)) (q (w 0xd544058e1b019a 0x1a7446d85db009e 0x230c13081b10c8a 0x1e541c040498236) (w 0x54c0248805105e 0x1ac0328009002e 0xdc08480750e76 0x2c04b8723016a))) (q (q (w 0x2740428071000e 0x1ec201bc0410e6a 0x2c3cd87ab11b6 0x12601b85b68083) (w 0x1eac46d8ded0f61 0x2c04b879d0f36 0x8a05ac037000e 0x2d401b80710c3a)) (q (w 0x386c2af40238092 0x236c0a98075013e 0x35403880230012 0x120c0058595125e) (w 0x2d46f680070e46 0x1ac04b80370092 0xc043dc4023816a 0x245d78153069a))))))) (q (q (q (q (q (q (w 0xf3c14440378f8e 0xc0c25881bf049e 0x1260b5851d125e 0x20144178a030381) (w 0x1c341a6873b0092 0x241838baf02a6 0x122c2c68547006e 0x16c4003872300e2)) (q (w 0x25c0118019003a 0x1d5201bc01d00d6 0x63c024c3d300ca 0x25c3e780250e76) (w 0x8c00e80431bda 0x136428340b58032 0x11cc2a780b301d2 0x159436886e30412))) (q (q (w 0x169c33f865b0952 0xf241e988d30b56 0xdcc0c783c7079e 0x7c40df80750e76) (w 0x5ac28e892f063a 0x122c2c680070016 0x6c432281450dd2 0x2ce00c839d12ee)) (q (w 0x27c39d8795031d 0x380c2cf877d004a 0x37b42e280b30f82 0x2d4011801d0086) (w 0x2ce00c8007006e 0x1c059808d0f75 0xde01b80230916 0x24bc06a809f0559)))) (q (q (q (w 0x24012873b02a6 0x64241802300e2 0xdc04b80070e46 0x168c3e04023803a) (w 0x1c01b84830046 0x8c035801c8047 0xf3c1e482f68047 0xc041b88091006f)) (q (w 0x255421384c30702 0x1f6c3e6806f0e76 0x135419880970f66 0x2362db85b10b7a) (w 0xe041808021006d 0x1ee431b84270986 0x16f426a83310f8e 0x16dc03a873b0b62))) (q (q (w 0x147c3a54021803a 0x8400c85bd0b62 0x21fa010c73f011a 0x2bf41a18d05042e) (w 0xc0c1a68677024a 0x84038800700ea 0xcc41218be3078e 0x8c00c801d0b66)) (q (w 0x2da41628056806f 0x122401b84bf1552 0xcc41218ded17c6 0x8400c801d0046) (w 0x54c0388008806f 0x1ac00e80210b86 0x2bf202bc037003a 0x1f34046c00909a2))))) (q (q (q (q (w 0x27c13040918fb6 0xb457e8783069a 0x2443e3880b0012 0xb9c12a80750e76) (w 0x74038803700ae 0x46c46180970046 0x1c404687b88167 0x15c03a825505ce)) (q (w 0x2360598023003a 0x24c12981a50065 0x2440d880b3011a 0x84003800b00ea) (w 0xdc02b82e704aa 0x8c00c801d00e2 0x23600e806b012e 0x2fc6048e2b0edd))) (q (q (w 0x1af45ea83a30c2a 0x542bc8a4d074e 0xb9c3e687db138a 0x1ecc3e9800900ba) (w 0x274c25f8071000e 0xb9c0298037012e 0x1cec00e802100ae 0x64011808d03c6)) (q (w 0x296c33a84de8123 0x1d2c2bc86bd04a6 0x1cd402e89c5002a 0xb9c01b80210122) (w 0x78c39d84bf00ae 0x1ac00c8023011a 0x21b200ac73f003a 0x11e430a87db0d56)))) (q (q (q (w 0x226c3b785b10e2a 0x1e743e680a308a6 0x16f400580970f66 0x28c2b84021800e) (w 0xde04b87c10047 0x1c403a8a490011 0x5401085b10082 0x16c4020806b000e)) (q (w 0x10600380150042 0x10400580850f35 0x1d420e873a80af 0x24dc16c815301ee) (w 0x8c40f8806b0012 0x120c003809704d2 0x6402b80710082 0x28c2cf877c810b))) (q (q (w 0x2dc04488051c06 0x540208483000e 0x6402b8059010a 0x120c01b80068083) (w 0x15e0208037802a 0x114c33580a30549 0x542418007012e 0x16dc020c0570082)) (q (w 0xe6404381a080af 0x13840888447020e 0x1f6c051876f01aa 0x25c3d987d50fa6) (w 0x642c680070016 0x2140118594810b 0x37b4003800b012e 0x10402b8023802a)))))) (q (q (q (q (q (w 0x1f4c04d80808083 0x1c04b87d10042 0x54443f402186c2 0x22c1fe840b01c2) (w 0x25c2d88baf01aa 0x1c40518361000e 0x10400c801d0042 0x30ec43e4021802a)) (q (w 0x170c121805f07ee 0xcc403d80710042 0x540208019003a 0x95403a8afa8043) (w 0xd84010801d00e2 0x225a010c0150082 0x7c41c483ed1462 0x1f0401b851d0086))) (q (q (w 0x25c23c869d0906 0x84114873b000e 0x13a01bc019002a 0x15cc2ac82510d0a) (w 0x122c00580970146 0x1c04e80370906 0x8a01bc0150042 0x582011c0370b6e)) (q (w 0x25c24487331552 0x8445da80070016 0x8400a836114be 0x261a01bc0230032) (w 0x58452d80f30aae 0x2ed452f803702fe 0x54010802306c2 0x1e00c8007012e)))) (q (q (q (w 0x7403a873b01a6 0x33bc04f8e14802b 0x1de404f898a8033 0x1d2c18084eb05f2) (w 0x1ac418184490032 0x6608d8691028a 0x3982010c007144d 0x640328e1b076a)) (q (w 0x51433580210606 0x16c4037873b000e 0x8e00e848309aa 0x1c181806519dd) (w 0x1c037801d144e 0x13e42d9875a806f 0xfc40328e5f008a 0xd4c003873b0912))) (q (q (w 0x10bc0b781c28083 0x10400c874b0a76 0x126c65c822f079e 0x514358803706a6) (w 0x1224037873b07e2 0x7424180070046 0xd9c2768d3c8047 0x1d1201bc16503e2)) (q (w 0x1ed2011c73f0046 0x126a020c00706d2 0x1c04b87c90092 0x116037873b003a) (w 0x316c1e9824f0cb1 0x24f425880f1037e 0xd4c28e892f0936 0x1bc39d800b002a))))) (q (q (q (q (w 0x56011804502d6 0xd4c0b5893d0a59 0x33fc2d9828c8093 0xb6449b80f700ca) (w 0x11e43da82df00b2 0x14740f88007012e 0x822027c73b0046 0x14b446984af0cb6)) (q (w 0xd4c24d84b1045e 0x147449781bf063a 0x131a02bc16b028a 0x93c24585b10082) (w 0x15c3da804f05be 0x24bc4618645037e 0x163423c81b10a3a 0x1cec022816b002a))) (q (q (w 0x8c005809700de 0x1cfc3a2801d000e 0x8e01e801c802b 0xc8428c849b080d) (w 0x1946708d8102ca 0x120c003802301ae 0x8e00e806f0e76 0xf1c3a586610e69)) (q (w 0x8433583030032 0x1c39d8483028a 0x5403780231bda 0x44c54f800e8033) (w 0x1c462b85091b56 0x8c00c80d70b6e 0x54003806f003a 0xb9c6f683ae801f)))) (q (q (q (w 0x5404b848302d6 0x1cfc3a28007001e 0x562048042801f 0x18f43f68de50735) (w 0xecc43884ab030e 0x543a087430e92 0x1cec00384830b7a 0x1ce200ac01d00ea)) (q (w 0x6608d869d0bfa 0x62010c0070e71 0x22f200cc741000e 0x25ba011c7df0d36) (w 0x8c15c86271a86 0x6439d4023941a 0x563a2801500de 0x1a0c23d804314c1))) (q (q (w 0x661ce897707de 0x108421f832d0f61 0x114c00c866b0e2a 0x16f43ce879b0526) (w 0x2c04b83ef00ea 0x10240078015000e 0x12b42918874802b 0x5b4247872f0e96)) (q (w 0x1d0c230847f02de 0xae405185b301aa 0x1cd42de84830042 0x21c439d800f012e) (w 0x51438a83b30db6 0x1f3200ac741002a 0x8200cc7c915ba 0x7403a873b0bfa)))))))) (q (q (q (q (q (w 0x1d0400a811b0d3a 0xf617380158e8a 0x1c540d8861502bd 0x37b408d86ab028a) (w 0x542db87350146 0x1d2a00ac00f007a 0x28c397403d9bda 0x51433584c904a2)) (q (w 0x7400787350a8e 0x1d22007c745002a 0x90423040159bfe 0x10e45887648083) (w 0x10f4244840f017d 0x1ccc13a81d301ae 0x11600784bf0016 0x1efc3bd820f0ec1))) (q (q (w 0x1d240388068809f 0x1d2c2ec872c80af 0x74032807519d2 0x1cfc2d987490906) (w 0x31dc0168b3680b3 0xd34266872c805b 0x1d439d8ce9066a 0x74007809f0e92)) (q (w 0xb202fc1450906 0x17c285873500ca 0x1cfc241801d00b2 0x1661b983be805b) (w 0x25c2d980d50be5 0xb405380a30906 0x28c016405f8e92 0x16c403a828080d3)))) (q (q (q (w 0x1dbc0a789fd0fb6 0x1c04b87b30f9a 0x29c20b827280f7 0x16c406a8493040e) (w 0x1ec0d88615012e 0x1c5408d86ab00d2 0xb402f801d028a 0x25c20382768103)) (q (w 0xf641f44085800e 0x158c4a4874d0eea 0x2140a2866b0926 0x14344a9875a810f) (w 0x1d439d8087040e 0x19ac040804f0e6a 0x1aac03d80a7010a 0x1a40a287150236))) (q (q (w 0x13e02f802d003a 0x3542d8807504f9 0x13c2a380410146 0xb400e800f012e) (w 0x152c3e940418e92 0x27f43ed85b10136 0x1f243e6876f029e 0x13e00380970f66)) (q (w 0x1ee39e859f0e5d 0x16c4280820713f1 0x1cd403d81090e86 0x1b6c3558069009e) (w 0xecc08d87150c2a 0x17c02081450362 0x1d7a016c749005a 0x1063ab875b15ba))))) (q (q (q (w 0x1cec01083770a05 0x101450e402180ea 0x16c45678a61196a 0x12fc23b848909ca) (w 0x25c04f80750042 0x74016800f0146 0x19400e4021800e 0x119404b80b0809f)) (q (w 0x17e39f804f0042 0x1fb43ef842d0ba5 0x7c2d885bd0a92 0x12a468c84910fca) (w 0x5946c080430182 0x7fc23081f10406 0x1dc41b2875704ee 0x25c3da87c90fc6))) (w 0x13c0078021000e 0x18540a287150cd6 0xb41d988710362 0x1f80be)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,29319808788896281006563353),(3,1695930),(5,1523767),(6,517972787932028935),(7,1966266),(10,136349642924089),(12,846816880929292418046644379712),(13,6125438744705404038538038238920710),(14,1523894),(15,1035930176594755630),(16,12483534963),(17,6937198172229635205747204971978839),(18,136904701567183),(20,136901748514995),(21,15906488491),(22,16644522099),(23,139104932995265),(24,1585386926071619672),(25,68723839295536),(26,76170370280912473220112448),(27,8670793953643472494638),(28,12987642871347331997783),(30,1015922),(31,6368958884011645846577117779017768),(32,846820508149536190439751344152),(34,1121523313291452462),(35,1728719),(36,4169423581151966535727),(37,1035927973074952234),(38,108203325485551235583762470),(40,61147023404446352143336132103339712560),(41,75264524655616365983866994),(42,623997044066187821881766715451),(43,136354878382177),(44,4243233072696968011855),(45,1085468127590965294),(46,9298244509318241714383),(47,15033909363),(52,16644522141),(55,1761466),(59,4746623653796751577721440081281083),(61,981870485036294186),(62,37783138013372382483701802),(63,7261682063566002567025611843829807),(65,8523359635189950996526),(71,886441239347352600868712931366),(74,9298167905238253314135),(75,1581242),(76,1441220604597854264),(86,1540345435662254167),(87,1581239),(97,9298140883638609731611),(106,1135012671697158205),(110,104576695600647841765367834),(112,1035920284480225327),(114,76171219020307545581469743),(115,60150082125198666234387639801687269432),(117,9298280541962477576307),(122,76473745654668521614262319),(125,9298172428631371423800),(130,33798608172834084827045338062267115496124772057094),(140,102815813951534),(141,428),(143,8265123232005696979002),(146,616564870211051010642616639692),(147,1121528814205984817),(148,544998782669348889),(149,616562148430437530998965501976),(152,36271907132028932963270696),(155,60152678570769512973758263831053623360),(162,413),(163,1103501769634365555),(164,8855473083357954768943),(167,8043645193032022056987),(169,14698537099),(170,1360113478899384334),(172,1859771),(173,1585333595798208599),(174,70730646958599258543751206),(176,864788446778294319),(177,101716906524718),(187,132503701921838),(188,5111781304272878963901548773171247),(192,1121499123901980838),(193,12684992558),(194,1080961228892078127),(199,63228026224727),(207,623987673341253008213689237564),(213,96723363809152957745594416),(216,432),(222,35738154885145),(234,14026547292),(236,8523413684433464639535),(239,1396146674501828646),(242,170428060852262),(243,170427993702438),(244,9187460449436949430387),(247,193529080586332),(254,1396182408629633049),(261,69823804979453883109654575),(268,623997044324473768516387455091),(271,9187564044321865908271),(272,1121528811319795827),(273,1441214007528095791),(277,15033139280),(278,14429937710),(286,1414163272302936090),(290,623996742056138868812214173756),(299,102816149495854),(304,106394770266968805148909648),(307,824257699667869742),(312,9150666050926625734753),(317,1135012671898730652),(319,2332742051094473960094833853136902),(321,1035927981262946350),(323,8634112154473641590831),(327,8486466157489234174016),(329,8634112154473641828406),(330,353),(331,175926223011896),(333,175926222979120),(335,136897050124345),(336,9298276029016866521177),(337,66526963793945),(339,596756921486023531787159748654),(340,8486331036855090610223),(353,1585405622333685840),(359,281379258510763385941133587263205122780148179197894710),(360,131953543487535),(362,871585959134110393701902245966),(364,569508639911113083534466506799),(370,9187564034978500583605),(371,1794162),(378,1135043460170186849),(384,68725987041360),(385,6510280784),(393,1085468126920122414),(400,4362534960),(402,1116998272919207993),(405,463901001343385614),(410,66526963753040),(412,26391433527334),(416,117660697673867),(424,7140032177227444083076548151484503),(431,68723839205405),(433,623997044324487282064853745711),(435,828762946549137454),(437,6510313560),(440,563003285842837578),(443,123155503587415),(445,563016481593032760),(446,1042420474522404676952757116983),(448,68725987041368),(449,886401642377635721902182293551),(450,3758546994),(457,132502762119214),(462,420),(464,416),(470,8486484171882576412759),(472,846827157241300861127171514455),(473,424),(475,7018337715373481954043535655927867),(476,188022394642502),(477,188022327492678),(478,307043890308155370335036063782),(479,481935743771099215),(488,544998783340732503),(490,8523413693780991590447),(493,37783396492998536334155867),(495,131945757868079),(502,1540294300586926150),(505,9298280541962410467443),(508,1035930730847363118),(517,1121528812863414441),(520,616564265231168433073143865382),(522,1558296054712582170),(524,517972787932479526),(530,74961665925839760250421337),(537,15054128499943426236495),(540,623996742093032377855321178280),(542,9187316318854703898670),(544,9187577545776375971992),(546,1441218405574606903),(548,6510313552),(549,5839142982),(554,1585335794821455960),(556,563013731606028348),(560,4362567728),(564,68725987049560),(570,896306371617738378730550288463),(571,75264524642109967228846272),(577,1523776),(579,15436898419),(580,15705333875),(582,2332717292293540692049742891401222),(585,4362567736),(601,13208413748962376736809),(602,8043645190834743615543),(605,34760565381070958293868591),(613,1121528812863619241),(621,56630755123279),(651,119854485659731),(654,62126769504303),(660,11806479219254303776797),(663,76171477306278366437712079),(674,517973337956999210),(675,1499200),(681,138548934615101),(685,579425459663894030720105799722),(687,138553095626840),(689,1441187618846343197),(697,131945757900847),(699,12885393456),(706,69521499588894111855689775),(713,1062963874154029103),(716,1396151622304055321),(717,7261870236195257180381788319965222),(720,594278926599015239825683587153),(731,1925234),(732,12618694466434170249307),(737,1135035763589070963),(739,37783175096033157212422223),(746,1711436585126035516),(749,11142342363015744405542),(751,5050916748231932676825507436077208),(755,9298086840439994327101),(761,83571004416060),(764,1612416773058781282),(767,37783175096033157212463183),(770,1035945575932575878),(778,3547451),(779,1121502422705283248),(781,3099395317540793450536),(784,37783138202526865703747631),(793,132506252337350),(794,9298240005718076661856),(796,6936818044912748806290),(799,131954280636463),(801,1116998272918495280),(802,3547439),(806,1441214007528054825),(810,66524816007216),(811,3547447),(817,626472924403044522468578951283),(823,74961665939342310312173632),(826,3547457),(835,12987642866954051207374),(837,9298194926832661831741),(839,106394327545140724812750936),(844,3449175),(846,3514711),(849,9298167939327274975329),(853,3514715),(867,3449191),(870,117659959230603),(875,3416427),(877,3481963),(963,103371422700298190545748056),(1021,1085473625686343726),(1059,126456051392551),(1064,9150666047626010296409),(1080,3481959),(1085,11807033199941621612591),(1105,113812808974422),(1110,1085481323408703627),(1116,559606930624056423382736355374),(1121,3514721),(1136,1842040971433844776),(1145,463901001410535438),(1147,9150593984536427307062),(1157,8486511180284925698087),(1158,1135039612953682121),(1167,11812266030),(1169,9335174030110500782264),(1175,62126769537071),(1176,100616656707630),(1178,108208048162776981355307078),(1190,9150593986729276547159),(1192,9298212941231439749181),(1196,8634112177563386011744),(1204,1135030266030686301),(1207,103371644061172647422779471),(1209,9150666050929376960608),(1211,3449203),(1212,1053962173465280650),(1217,623996742093032377854448730280),(1219,1121528813870399654),(1223,12987642871351694524513),(1226,14429536390),(1227,1761418),(1230,132506252378321),(1231,34457559077345613054541851),(1235,1499274),(1253,13208332681418425950255),(1255,75264524642109967967109296),(1267,1103481976277581939),(1283,14020088508102268911676),(1286,103372308143979643743690822),(1293,132504104607790),(1295,123709890977992),(1297,8634112159971199967296),(1299,131956429406289),(1330,9187460451637516640371),(1336,136902151184556),(1337,1085494518957400233),(1343,9298280536463375671411),(1351,8486475169637500305608),(1369,9298280537012527595635),(1379,109412029908202684592807978),(1384,7342801794834034060705374474338346),(1390,12618090917005437362255),(1405,8486466158589753491590),(1450,136903762043084),(1451,1121523315976560841),(1470,842273747645841542),(1488,1540294300586934359),(1498,9187564043226247192749),(1526,1121528813467541680),(1538,106115557187752),(1553,75264635363109004216041653),(1579,8523413693231168536710),(1589,1135026963334570077),(1591,102815948431406),(1596,11409866798),(1610,846779546498138282),(1652,1117015867252736089),(1661,9298280541963685331113),(1691,70730646931632093517660294),(1694,11812552750),(1703,7859263338288086687922),(1704,9150404784419448447030),(1708,114363102224523),(1711,12618117945200271351833),(1721,8486430115490425069607),(1728,11812519982),(1729,138553095626845),(1741,842267148361449518),(1745,100065759207481),(1749,127005875322926),(1782,2072690),(1788,108203104088588605979025455),(1798,1139547609419407541),(1809,1532018),(1816,9298212957725321977899)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2527455 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xa3c511893509b5 0x1c00580971172 0x121c007858d0a42 0x10e1d988710e76) (w 0x14fc20f8d4f1339 0x7b450f802b004e 0x5946c08bed1a7a 0x2fc106804308c2)) (q (w 0x9ec06a89a70726 0x1c04b85b30b7a 0x8400e843d001e 0x7c02f806f005a) (w 0x53c06e87da8057 0x25c3d9876f0f9a 0x25c03b87b28087 0x39c3bd404f800e))) (q (q (w 0x118401b849280ef 0x25c2d880d50086 0x1bc08d86ab0e76 0x8400e806b0056) (w 0x248c0f58162806f 0xf1c01b85c31c1a 0x1a7400f802b12de 0xb4007801d0236)) (q (w 0x11402f806f0e76 0x72c16c401f805a 0x3c20585a70552 0x158c03b87788057) (w 0xecc36d81450cd6 0x1161e383ac806f 0xee202fc0070056 0x1ce401582b9078e)))) (q (q (q (w 0x35424981f10e82 0x1bc39d84830b66 0x1a7400e8021012e 0x1c00f802d0236) (w 0x10c2d8804e80df 0x11439d40438e76 0x1c037801d00ea 0x7c401b8734808b)) (q (w 0x17142d880450056 0x10c2c6800f0a42 0x1aac037801d00ea 0xb4010801f0236) (w 0x124c0f8805e8057 0x1cec021802b01aa 0x46c355806f00ea 0xb400f8021012e))) (q (q (w 0x1d410c401f803a 0x1c2de85b30912 0xae007801f005a 0x86423084e5024d) (w 0x10c33180d50b86 0x1aac0078007012e 0x7401580750236 0x7e0168021003e)) (q (w 0x7c6f6402185ce 0x24c41c989828057 0x7c46c0806b06ce 0x354230849302ca) (w 0x3c2db80971bda 0x7c00e80690906 0x1d0c084807a805b 0x120c01680378e6a))))) (q (q (q (q (w 0x7c2db802100d2 0x7c03482a6805b 0x25c00e800f005a 0x16dc2418069006e) (w 0x8f2016c01f05ce 0x25c06a80c31c62 0xf4c1a7899e806f 0x1aac20a83e307ba)) (q (w 0x109c1c0830106e2 0x1f1c08d82f30ea6 0x1ed43dc809f0f7e 0x842db80070f76) (w 0xd9a021c01f1bda 0x7c4133806b0726 0x120c019809902ca 0x7c2db802100a6))) (q (q (w 0x514335800f003a 0x7c01e8033805a 0x1f43a5403d8086 0x1cd46f680550212) (w 0x8424185b70016 0xf601e801f005a 0x1f1c249829f08b1 0xb43dd87b9023e)) (q (w 0xf406a80210906 0x1aac1db4043812e 0x16dc003811b0066 0x10c010803d12d2) (w 0x10a003c01f1bda 0x152019c01f1bda 0xcc01580370c42 0xf400381b10c2a)))) (q (q (q (w 0xb400f85b70016 0xd9a003c0210906 0x25c07d402180d6 0x14c02d802103e2) (w 0x120c0038ded0b6e 0xb400f801d05ce 0x42401f400f801e 0x1d0c07681670c2a)) (q (w 0x1cd424984610362 0x3c2db84830016 0x28c01580d5003e 0x16d4003c097000e) (w 0x3e27e861a8017 0x7640686350a89 0x203a00fc5c1000d 0x68c003401d803a))) (q (q (w 0xb613180068057 0x1a019c5bf000d 0x388c00340378492 0xfe6378006807b) (w 0x1a021c119000d 0x45c003404584ca 0x14e1358006809f 0x1a02acc05000d)) (q (w 0x18e4003405f992a 0x1ae12b800680d3 0x1a037c181000d 0xfe400340298052) (w 0x1ee6cd800680ef 0x1a03ec177000d 0x20c0034081845a 0x2165be80068107)))))) (q (q (q (q (q (w 0xdaa003c159000d 0x153a043c73b06ee 0x22614987b11aa2 0x1e7a045c24b0aed) (w 0x2363d387a3158e 0x33ec53880550ff5 0x12cc47040559436 0x202c222847f0866)) (q (w 0x1f7c40488011006 0x1ac40d886750f46 0x2461d98871028a 0x11fc02e85f90691) (w 0x25e40098d3680bb 0x24e019807780ee 0x263a04bc081003e 0x2443e64099814a))) (q (q (w 0x209c1ed88288123 0x25a404f83b08137 0x26c17983bf06e2 0x148404c809106e6) (w 0x1cec00582d506a2 0xe740a286b10d32 0x1f8204cc0810066 0x26440687ff15ba)) (q (w 0x1cec04b839d0d32 0x26601e8081003e 0x1fc40328ce9031d 0x20401e80570ffe) (w 0x24a02bc099003e 0xf4c1d640938102 0x18403d82828133 0x1a7439d80990082)))) (q (q (q (w 0x7c04980810236 0x264020407b807a 0x1a74031803d013b 0x1cec049811b00f6) (w 0x18e39f801f0102 0x1f2a021c043134d 0x7c410b8493006a 0x21401b824b0042)) (q (w 0x10c00f80af0102 0x5940458036806b 0x1ae057806b0052 0x1ac03880350e7d) (w 0x15c031800b0086 0x15e56887d2806b 0x1a2031c08d0f51 0xbc02a4045808a))) (q (q (w 0x1560fc829a805f 0x8a03bc08100ed 0x46c34e873b014e 0xd4040803300ee) (w 0x1b32011c03d003e 0x15439940778102 0x2448f804102ca 0x19d408d869d0e76)) (q (w 0x20404b801f0362 0x7c4095405580ee 0x6c433a81bd052e 0x179c23a873c80ef) (w 0x1dc399407b8d16 0x1d0c3a580a300f6 0x2c05481370e8a 0xcc00f83b30db6))))) (q (q (q (q (w 0xf401a80970046 0x15400c87d080ef 0x7c08d869d0e76 0x29c01e8081012e) (w 0x1dc03e8033005e 0x202a00cc0350046 0x644063812f001e 0x7941908ac70ab6)) (q (w 0x254434585e7070a 0xf5c1e681bd03f2 0xeb4020806300ae 0x1a7439d828301fe) (w 0x1b6c0d886570236 0x6400280810766 0x28c01780a70016 0x7c03b807d007a))) (q (q (w 0xcc0118035012e 0x11840b28438800b 0x10c002400f8496 0x92c2f982448033) (w 0x29c05780370016 0x1401e8033006a 0x31e2011c0190e92 0x1400c802303da)) (q (w 0x28c007819e8047 0xf405780370496 0x2c00f87490066 0x8c00c8313006a) (w 0x16c042400f800a 0x14038800f0056 0xa4002400f8046 0x124c39b4019801e)))) (q (q (q (w 0x92c057802103e2 0x140218019006e 0x14007804300d6 0x3e0c1805e800b) (w 0x7c08d88c30d0d 0x2f401f800e8033 0xf400280810106 0x20c01f8daa801f)) (q (w 0xf4002800f0102 0x1e741c187d2800b 0x2082007c7d10fb2 0x77a010c81900a2) (w 0x1062011c19103e6 0x7d40ef402b877a 0x40c098402f8322 0xd6479832b01de))) (q (q (w 0xfe01682d10c2d 0x6a020c02d0c2d 0x6e111816b0c9a 0x195419080f10209) (w 0x37e44bb800d029a 0xac081839d0d8e 0x6c432b80cb0046 0xd40fd81e4801b)) (q (w 0x8c006815502d6 0xb6c0d886570c8a 0x10641ce86c71bf2 0x19ac00d400d8196) (w 0x6e0d88645028a 0x8e40582a11741 0x202c41a8d5f0ed1 0xcd4167815a8057))))))) (q (q (q (q (q (q (w 0x1ebc39d87a511ee 0x1ba402840359aa2 0x10e0a2851d125e 0x87c07080bb1565) (w 0x115441a405180de 0x12a02ac8151012 0x1684347405781fe 0x230c34e83b104c2)) (q (w 0x12ec407405b8e76 0x66005801880bf 0x76415985170895 0x2401981530912) (w 0x6400280250e76 0x14003820a804b 0x1de03086a280d7 0x1dc40b8043101d))) (q (q (w 0x1cdc0b58033003e 0x14012874500d6 0x64005848b0b1a 0x4400384a6804b) (w 0x1e00c8025059a 0xdc03489e71845 0xf7c12581f100ae 0x7c532863f0ae6)) (q (w 0x1c00c80050e6e 0x34294872e8023 0x1a2c4a8847f0e66 0xcc366809f0356) (w 0x19d431f85730012 0x2c00887370362 0x6a006c007000a 0x1e944078419057a)))) (q (q (q (w 0x7c01080771216 0x5ac28e81bf0066 0x5143748737125e 0x14036873b0016) (w 0x1d1401d80070b1a 0x7c4bc4007801a 0xc006c0130066 0x1e00c80070007)) (q (w 0x7b42ed80ff006d 0x92c0f8806f0182 0x1914002892f0a3a 0x1c39b87450362) (w 0x1224105800e800f 0x82c28e8148801f 0xcc0338489064a 0x1cdc31f86428023))) (q (q (w 0x151c009c007000a 0x1f7c1e887dc8033 0x9c424580490fd6 0x1c00280750e7e) (w 0x1d1400f80190026 0xd2405688a28033 0xc0c138834d0916 0x1d40328ce90f0e)) (q (w 0x7c003811b0d3a 0x4c03880130032 0x32c2548410800f 0x1e743e88a2300fe) (w 0x1407a83628027 0x79c15d848c8033 0x288c06589cb0eaa 0xe7432b86c70fa2))))) (q (q (q (q (w 0x1e743e487cd0362 0x43af401b8f9e 0x16643ab40019002 0x2b1c3b040219ae6) (w 0x32c0f284b503f2 0x195c03180210002 0x61d086d70362 0x110411381c7006d)) (q (w 0x2a3c265814703d2 0xdac22483c7069a 0x2c6c1800b07e6 0xcc00d800101fe) (w 0x242c2cc4001802e 0x195c00087a50eba 0x64033801b0362 0x2400b80330912))) (q (q (w 0x600f8007000a 0xd7c2ea84f50b25 0x11241a6872f04ba 0x5e0a2871512d2) (w 0x5e00b809f0e59 0x1cdc005874b0132 0xcc24484770e76 0x25642ff880e8037)) (q (w 0x1d2c00d87e10ffe 0xcc24484770016 0x1400f80010e76 0x1a7404e4001800e) (w 0x17c406401b8236 0x6c010c7e10f4a 0x7c01984890032 0x4030806d0e76)))) (q (q (q (w 0xbd2000c007000a 0x400f800b00ce 0x39462b401b8e7e 0x12ec41040258016) (w 0x26c179808906e2 0x230c04882d506e6 0x1cfc1ce89770236 0x6c39d800b004a)) (q (w 0x1400f80330912 0x600080070a42 0xe439d8ce902f1 0x5c3a5401b8e76) (w 0x1c00c80990e6e 0x1cec00f800b0912 0x4002803300e6 0x5c14a801a802f))) (q (q (w 0x14005801f00e6 0x263a000c73f0002 0x1d400040178072 0x14fc0ea87ce8037) (w 0x4f40a1849312d2 0x13c01b824b00a6 0x85401489a7017e 0x86402881f1041a)) (q (w 0x7c0058489000a 0x6c00380010066 0x1cfc00b873a8073 0x6c01c811b1186) (w 0x4038801f0016 0x82c15982868003 0x265a00bc0050912 0x5c1e28b55115a)))))) (q (q (q (q (q (w 0x40238033000e 0x1cb46c182a28037 0x6c01cc7490e7e 0x6e005801f00ce) (w 0xb4c4b481ef0691 0x46c461890d013e 0x494075403b80f2 0xb0c1a68afb0556)) (q (w 0x46c46184890032 0x7c003801b0016 0x1dda021c0010066 0x27c1a4896903aa) (w 0x9741b983bb0566 0x19bc1be887b129a 0x230c2908005006a 0x51438381b10cea))) (q (q (w 0x10c011839d000e 0x400f811b0d3a 0x6c03c873b0016 0xd4245803a806b) (w 0x7c003801b0016 0x15201ac0010066 0x184674832506f6 0x7c0218023006a)) (q (w 0x1cec08d88c30d3a 0x4001800b0036 0x7ac2ef8ab28007 0x6e4c38b57097e) (w 0x46c34e855f0f0d 0x14c058402399d2 0x83410a8037017e 0x6c3028051004e)))) (q (q (q (w 0x269c00580230052 0x1c002807500ca 0x4019801f0912 0x600180710006) (w 0xe0c28041017d 0x112003c04f14fe 0xc00dc0af017a 0x265401c8a7f000e)) (q (w 0x294002800b003e 0x7c01c40038002 0x2bc00180190016 0x405280330912) (w 0x289c4b4822a8007 0x4005801f0142 0x12c0b28040800f 0x2bc07f804f017e))) (q (q (w 0x1ccc23485848033 0x1d2c547818d078e 0x86c01681e9006e 0x25a400c801b017e) (w 0x88400f80090142 0x2bc003800b07e6 0x1e00280010006 0x12cc2e382bb04fd)) (q (w 0x205c20c802f158e 0x242c4068959102a 0x263c3f087a50ffe 0x1b5c0058007003e) (w 0xe8446186570d8e 0xc08d81b1073a 0xcc3a18005015e 0xe0368001014a))))) (q (q (q (q (w 0x16c22480ab18d5 0x46c0058a270e7e 0x2bc0128004800f 0x1cb200cc0010912) (w 0x640108099014a 0xc39d801f000e 0x40198005015e 0x1643ff400380e6)) (q (w 0x25400f87e112d2 0x29401980a10e86 0x4001800b0e76 0xf1c2cd87408007) (w 0x195c08d88c30062 0x1e1ce86c70362 0x3fc01f824b00d1 0x205c00e8811140e))) (q (q (w 0x25a40a28715000e 0x2bc3a18733108e 0x21440268748800f 0x57200cc031084a) (w 0x211c003801912e6 0xe74363811b1186 0x2c00f80af0e86 0x2bc00284890416)) (q (w 0x1cc0508033014a 0xb92003c0010006 0x6c05f834705fe 0xf1c1a680091ab2) (w 0x884039836b0892 0x23c1f5859a8013 0x243d2890b101a 0xe7436381b10cae)))) (q (q (q (w 0x2c00f80a112d2 0x2bc00284890416 0x1c00180730066 0xd3402e40098002) (w 0x1b1c1b58449084a 0x7f43ae4019873a 0x643d2890b102a 0x2844b480070012)) (q (w 0x7c3a181b10cae 0x14244820b0016 0xcc0528073015e 0x1e03680010006) (w 0x1ffa004c0af0681 0x284635401987da 0xacc35180188037 0x1a74244800b03b2))) (q (q (w 0x1cec01980050236 0x405280af000e 0x10446744019803e 0x1e1c2548373078e) (w 0x242c4ac815d0ffe 0x1cec08d869d0f4a 0x7400d8086803b 0x2bc052801f0032)) (q (w 0x1c00280330016 0x4004800d0002 0x1f62000c0070006 0x154c24940038252) (w 0x1cda004c1f1000f 0x368c003400d800e 0x28c00587370033 0xa401b401b8002)))))))) (q (q (q (q (w 0x1bc060833901fe 0x15cc190824b03e2 0x3200ec63f0e6e 0x28c10c805103e2) (w 0x142448001003a 0x28c00a8006801b 0x1d4005800d0e6e 0x3600080330036)) (q (w 0x41f780170789 0x5600680470066 0x14bc008800f0291 0x1b1c0058015064a) (w 0x122400283d5073a 0x3e000800d0066 0x112c15981d90025 0x7c3e683730b72))) (q (q (w 0x46c34e8489000a 0x439d839d0d8e 0x2c00080a30032 0x1d52008c00f0066) (w 0x1a001c79d0006 0x4419280030146 0x2c007873b0002 0x2ed453981608007)) (q (w 0x240284007939e 0x122400e8547000e 0x405180050016 0xd7c015873a800f) (w 0x1a7431f872f0a8e 0xacc31940098236 0x7c0518a0d0012 0x1cec005811b0d3a)))) (q (w 0x340018075000e 0xe00280330002 0x29c00180710035 0x2a400040038002) (w 0x3d0006 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h8 h55 h59 h61 h72 h75 h79 h80 h95 h123 h125 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u15 := (R u79 Z724 79)
  have u77 := (R u80 (R u79 (R u75 Z751 75) 79) 80)
  have u71 := (R u80 (R u79 (R u75 Z755 75) 79) 80)
  have u111 := (R u80 (R u79 (R u75 Z757 75) 79) 80)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have good : Claims4 f s2527455 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4127,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1407,Z2268,(R u63 Z3274 63)⟩,⟨(R u80 (R u75 Z597 75) 80),(R u63 Z1557 63),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3639⟩,⟨Z1025,Z1887,Z2767,Z3848⟩,⟨Z1226,Z2096,Z3004,Z3959⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4157,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1438,Z2329,Z3452⟩,⟨(R u80 (R u79 Z806 79) 80),(R u80 Z1644 80),(R (R Z2642 u119 119) u123 123),Z3726⟩,⟨(R Z1072 u81 81),(R u98 Z1936 98),Z2859,Z3881⟩,⟨(R Z1259 u17 17),(R u98 Z2152 98),Z3117,Z4039⟩⟩,⟨⟨(R u1 Z424 1),Z1478,Z2362,Z3540⟩,⟨Z917,(R Z1770 u33 33),Z2679,Z3774⟩,⟨(R u82 Z1115 82),Z1985,(R (R Z2910 u119 119) u128 128),(R (R Z3912 u8 8) u72 72)⟩,⟨(R u18 Z1302 18),(R u75 Z2205 75),(R u127 (R u125 Z3166 125) 127),Z4061⟩⟩,⟨⟨(R u79 (R u75 Z539 75) 79),Z1520,(R u63 Z2396 63),Z3593⟩,⟨(R Z966 u81 81),(R u34 Z1813 34),(R (R Z2724 u55 55) u61 61),Z3813⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2045,(R u125 Z2956 125),Z3935⟩,⟨(R (R Z1364 u11 11) u59 59),Z2240,Z3220,Z4105⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4131,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1418,Z2276,Z3325⟩,⟨Z625,(R u63 Z1568 63),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3661⟩,⟨Z1038,(R Z1899 u97 97),(R Z2779 u50 50),Z3859⟩,⟨(R Z1233 u72 72),(R Z2115 u97 97),(R Z3016 u114 114),Z4019⟩⟩,⟨⟨⟨(R (R Z244 u71 71) u77 77),Z4161,(R (R Z244 u71 71) u77 77),(R (R Z244 u71 71) u77 77)⟩,Z1443,Z2333,Z3489⟩,⟨(R u80 (R u79 Z813 79) 80),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2647,Z3738⟩,⟨(R u18 Z1077 18),(R u98 Z1943 98),(R Z2880 u55 55),Z3885⟩,⟨Z1267,(R u98 Z2160 98),(R Z3121 u123 123),Z4045⟩⟩,⟨⟨(R u75 (R u65 Z446 65) 75),(R (R Z1494 u77 77) u95 95),Z2371,Z3553⟩,⟨Z934,Z1789,Z2690,Z3789⟩,⟨Z1129,(R (R (R Z2009 u71 71) u111 111) u119 119),Z2921,(R (R Z3916 u8 8) u72 72)⟩,⟨(R u82 Z1319 82),Z2224,Z3195,Z4067⟩⟩,⟨⟨(R u75 Z548 75),Z1532,Z2456,Z3613⟩,⟨(R u18 Z972 18),(R u98 Z1836 98),(R u125 Z2735 125),Z3826⟩,⟨Z1187,(R Z2060 u72 72),Z2969,Z3939⟩,⟨(R u75 Z1370 75),Z2250,(R u63 Z3236 63),Z4111⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4137,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,Z1426,(R Z2297 u61 61),Z3335⟩,⟨Z638,Z1617,(R (R Z2616 u55 55) u59 59),Z3686⟩,⟨Z1051,(R u34 Z1906 34),Z2793,Z3866⟩,⟨Z1239,(R u34 Z2125 34),Z3087,Z4028⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z4165,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,Z1447,Z2342,Z3496⟩,⟨(R u80 (R Z829 u72 72) 80),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2655,Z3758⟩,⟨(R u18 Z1088 18),Z1958,Z2897,(R (R Z3900 u8 8) u72 72)⟩,⟨(R Z1285 u81 81),Z2170,(R u127 (R u125 Z3152 125) 127),Z4049⟩⟩,⟨⟨Z491,Z1503,Z2377,Z3575⟩,⟨(R Z941 u17 17),(R Z1795 u97 97),(R Z2697 u114 114),Z3799⟩,⟨(R Z1151 u55 55),Z2016,(R (R Z2934 u59 59) u61 61),Z3923⟩,⟨(R u82 Z1329 82),Z2229,(R Z3199 u61 61),Z4073⟩⟩,⟨⟨(R u79 (R u75 Z555 75) 79),Z1540,(R Z2460 u16 16),Z3617⟩,⟨(R u18 Z985 18),Z1860,(R u125 Z2746 125),Z3830⟩,⟨(R Z1203 u8 8),Z2074,(R Z2989 u50 50),Z3949⟩,⟨Z1394,Z2256,(R u63 Z3266 63),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z4153,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1432,(R u125 Z2308 125),Z3384⟩,⟨(R Z694 u16 16),(R Z1630 u16 16),Z2624,Z3719⟩,⟨Z1063,(R u34 Z1917 34),(R Z2801 u114 114),Z3875⟩,⟨Z1248,(R u34 Z2134 34),(R Z3094 u59 59),Z4033⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R Z1469 u61 61),Z2348,Z3524⟩,⟨(R u82 Z906 82),Z1763,(R Z2670 u50 50),Z3762⟩,⟨(R u82 Z1107 82),(R Z1979 u55 55),(R (R Z2906 u119 119) u128 128),(R (R Z3906 u8 8) u72 72)⟩,⟨(R u18 Z1290 18),(R (R Z2195 u11 11) u59 59),(R u127 (R u125 Z3162 125) 127),Z4055⟩⟩,⟨⟨Z504,Z1513,(R u63 Z2385 63),Z3582⟩,⟨Z960,(R u34 Z1801 34),Z2707,Z3805⟩,⟨Z1156,Z2039,(R u125 Z2944 125),Z3929⟩,⟨Z1342,Z2233,(R u125 Z3209 125),Z4077⟩⟩,⟨⟨(R u75 Z562 75),Z1548,(R u80 Z2479 80),Z3632⟩,⟨(R u82 Z1007 82),(R Z1877 u33 33),Z2756,Z3837⟩,⟨Z1213,(R Z2086 u33 33),Z2994,Z3955⟩,⟨Z1400,Z2262,(R u63 Z3270 63),Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4128,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1411,Z2269,Z3317⟩,⟨(R u80 (R u75 Z598 75) 80),(R u63 Z1560 63),Z2525,Z3641⟩,⟨Z1027,Z1892,Z2768,Z3849⟩,⟨(R Z1229 u72 72),(R Z2111 u97 97),Z3007,Z3960⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4158,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1439,Z2330,Z3456⟩,⟨(R u80 (R u79 Z807 79) 80),(R u80 Z1646 80),(R Z2643 u119 119),Z3733⟩,⟨(R Z1074 u81 81),(R u98 Z1937 98),Z2872,Z3882⟩,⟨Z1262,(R u98 Z2154 98),(R (R Z3118 u123 123) u128 128),Z4040⟩⟩,⟨⟨(R u1 Z426 1),(R u125 Z1480 125),Z2364,Z3542⟩,⟨Z922,Z1777,Z2680,Z3784⟩,⟨(R u82 Z1120 82),(R (R Z2005 u111 111) u119 119),(R Z2911 u128 128),(R (R Z3913 u8 8) u72 72)⟩,⟨(R u18 Z1303 18),(R u75 Z2211 75),(R u125 Z3175 125),Z4062⟩⟩,⟨⟨(R u79 (R u75 Z543 75) 79),Z1527,(R u63 Z2399 63),Z3594⟩,⟨(R Z967 u81 81),(R u98 Z1826 98),(R (R Z2726 u55 55) u61 61),Z3816⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2051,(R Z2962 u123 123),Z3936⟩,⟨(R (R Z1365 u11 11) u59 59),Z2241,Z3221,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4132,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1421,Z2277,Z3327⟩,⟨Z627,(R u63 Z1571 63),Z2594,Z3680⟩,⟨Z1039,(R Z1901 u97 97),Z2781,Z3860⟩,⟨(R Z1234 u72 72),(R Z2116 u97 97),(R Z3017 u114 114),Z4023⟩⟩,⟨⟨⟨Z247,Z4162,Z247,Z247⟩,Z1444,Z2335,Z3491⟩,⟨(R u80 Z815 80),(R u98 Z1735 98),Z2652,Z3739⟩,⟨(R u18 Z1081 18),(R u98 Z1948 98),(R Z2881 u55 55),Z3886⟩,⟨Z1273,(R u98 Z2161 98),(R (R Z3122 u123 123) u128 128),Z4046⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z1500,Z2374,Z3561⟩,⟨Z935,Z1790,Z2691,Z3791⟩,⟨Z1130,(R (R (R Z2010 u71 71) u111 111) u119 119),Z2922,(R (R Z3917 u8 8) u72 72)⟩,⟨(R u82 Z1323 82),Z2226,Z3196,Z4068⟩⟩,⟨⟨(R u79 (R u75 Z550 75) 79),Z1534,(R Z2457 u16 16),Z3614⟩,⟨(R u18 Z974 18),(R u98 Z1837 98),Z2736,Z3827⟩,⟨Z1191,(R Z2063 u72 72),Z2972,Z3944⟩,⟨(R u75 Z1375 75),Z2252,(R u63 Z3246 63),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4138,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,Z1427,(R Z2299 u61 61),Z3337⟩,⟨(R Z640 u15 15),(R Z1627 u16 16),(R (R Z2619 u55 55) u59 59),Z3697⟩,⟨Z1052,(R u34 Z1910 34),Z2794,Z3868⟩,⟨Z1242,(R u34 Z2128 34),Z3091,Z4029⟩⟩,⟨⟨⟨(R (R Z299 u66 66) u72 72),Z4166,(R (R Z299 u66 66) u72 72),(R (R Z299 u66 66) u72 72)⟩,Z1452,Z2343,Z3498⟩,⟨(R u18 Z890 18),Z1746,Z2656,Z3759⟩,⟨(R u18 Z1089 18),Z1962,Z2898,(R (R Z3901 u8 8) u72 72)⟩,⟨(R Z1286 u81 81),(R Z2191 u59 59),(R u127 (R u125 Z3153 125) 127),Z4050⟩⟩,⟨⟨Z497,Z1504,Z2378,Z3577⟩,⟨Z948,(R Z1796 u97 97),(R Z2699 u114 114),Z3800⟩,⟨(R Z1153 u55 55),Z2019,(R (R Z2935 u59 59) u61 61),Z3924⟩,⟨(R u82 Z1332 82),Z2230,(R Z3200 u61 61),Z4074⟩⟩,⟨⟨(R u79 (R u75 Z556 75) 79),Z1541,(R Z2461 u16 16),Z3618⟩,⟨(R u82 Z997 82),Z1866,(R Z2749 u119 119),Z3831⟩,⟨(R Z1205 u8 8),Z2076,(R Z2990 u50 50),Z3950⟩,⟨Z1395,Z2257,(R u63 Z3267 63),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z206 1),Z4154,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1433,(R u125 Z2310 125),Z3417⟩,⟨(R Z695 u16 16),(R Z1631 u16 16),Z2630,Z3721⟩,⟨Z1064,(R u34 Z1918 34),(R Z2802 u114 114),Z3876⟩,⟨Z1251,(R u98 Z2145 98),(R Z3096 u59 59),Z4034⟩⟩,⟨⟨Z406,(R Z1470 u61 61),Z2356,Z3536⟩,⟨(R u82 Z907 82),Z1765,(R Z2671 u50 50),Z3763⟩,⟨(R u82 Z1109 82),(R Z1982 u55 55),(R (R Z2907 u119 119) u128 128),(R (R Z3907 u8 8) u72 72)⟩,⟨(R u18 Z1293 18),(R (R Z2196 u11 11) u59 59),(R u127 (R u125 Z3163 125) 127),Z4056⟩⟩,⟨⟨(R Z506 u66 66),Z1515,(R u63 Z2388 63),Z3587⟩,⟨Z961,(R u34 Z1802 34),Z2710,Z3806⟩,⟨(R (R Z1176 u71 71) u95 95),Z2040,(R u125 Z2945 125),Z3930⟩,⟨Z1343,Z2235,(R u125 Z3210 125),Z4078⟩⟩,⟨⟨Z565,Z1549,(R (R Z2482 u111 111) u128 128),Z3633⟩,⟨(R u82 Z1009 82),Z1880,Z2757,Z3840⟩,⟨Z1215,(R Z2088 u33 33),Z2995,Z3956⟩,⟨Z1401,Z2265,(R u63 Z3271 63),Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4129,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1412,Z2271,Z3318⟩,⟨(R u80 Z604 80),(R u63 Z1562 63),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3642⟩,⟨Z1032,Z1893,(R Z2776 u50 50),Z3854⟩,⟨(R Z1231 u72 72),(R Z2112 u97 97),(R Z3012 u114 114),Z4017⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4159,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1440,Z2331,Z3458⟩,⟨(R u80 (R u79 Z809 79) 80),(R u80 Z1649 80),(R (R Z2645 u119 119) u123 123),Z3735⟩,⟨(R Z1075 u81 81),(R u98 Z1938 98),Z2875,Z3883⟩,⟨Z1264,(R u98 Z2157 98),(R (R Z3119 u123 123) u128 128),Z4041⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),(R u125 Z1482 125),Z2367,Z3543⟩,⟨Z924,Z1778,Z2681,Z3786⟩,⟨(R u82 Z1121 82),(R (R Z2006 u71 71) u111 111),Z2912,(R (R Z3914 u8 8) u72 72)⟩,⟨(R u18 Z1306 18),(R (R Z2217 u111 111) u123 123),Z3177,Z4063⟩⟩,⟨⟨(R u79 (R u75 Z544 75) 79),Z1528,Z2435,Z3595⟩,⟨(R Z969 u81 81),(R u98 Z1827 98),(R u125 Z2731 125),Z3817⟩,⟨Z1182,Z2054,Z2965,Z3937⟩,⟨(R (R Z1366 u11 11) u59 59),Z2242,(R Z3229 u128 128),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4135,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1424,Z2278,Z3328⟩,⟨Z628,Z1606,Z2598,Z3683⟩,⟨(R Z1044 u17 17),(R Z1903 u97 97),Z2782,Z3861⟩,⟨Z1235,Z2117,Z3071,Z4024⟩⟩,⟨⟨⟨Z281,Z4163,Z281,Z281⟩,Z1445,Z2339,Z3493⟩,⟨(R u80 Z816 80),(R u98 Z1736 98),Z2653,Z3741⟩,⟨(R u18 Z1083 18),(R u98 Z1949 98),(R Z2883 u55 55),(R (R Z3895 u8 8) u72 72)⟩,⟨Z1274,(R u98 Z2163 98),(R Z3123 u128 128),Z4047⟩⟩,⟨⟨Z459,Z1501,Z2375,Z3572⟩,⟨Z936,Z1791,Z2693,Z3792⟩,⟨Z1132,Z2011,Z2932,Z3918⟩,⟨(R u82 Z1325 82),Z2227,Z3197,Z4069⟩⟩,⟨⟨(R u79 (R u75 Z551 75) 79),Z1538,(R Z2458 u16 16),Z3615⟩,⟨(R u18 Z981 18),(R u98 Z1839 98),(R u125 Z2743 125),Z3828⟩,⟨Z1197,Z2064,Z2977,Z3945⟩,⟨(R u75 Z1381 75),Z2254,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z4139,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1429,(R Z2300 u61 61),Z3339⟩,⟨Z671,Z1628,(R (R Z2620 u55 55) u59 59),Z3716⟩,⟨Z1053,(R u34 Z1911 34),Z2795,Z3873⟩,⟨Z1245,(R u34 Z2131 34),(R Z3092 u59 59),Z4031⟩⟩,⟨⟨⟨Z316,Z4167,Z316,Z316⟩,Z1458,Z2344,Z3500⟩,⟨(R u18 Z894 18),Z1752,Z2664,Z3760⟩,⟨(R u18 Z1094 18),Z1965,Z2901,(R (R Z3902 u8 8) u72 72)⟩,⟨(R Z1287 u81 81),(R (R Z2193 u11 11) u59 59),(R u127 (R u125 Z3154 125) 127),Z4053⟩⟩,⟨⟨Z498,Z1508,Z2379,Z3578⟩,⟨Z950,Z1799,Z2700,Z3801⟩,⟨(R Z1154 u55 55),Z2025,(R (R Z2938 u59 59) u61 61),Z3925⟩,⟨Z1337,Z2231,(R Z3201 u61 61),Z4075⟩⟩,⟨⟨(R u79 (R u75 Z557 75) 79),Z1545,(R u80 Z2474 80),Z3619⟩,⟨(R u82 Z998 82),Z1872,Z2753,Z3833⟩,⟨Z1210,Z2077,(R Z2991 u50 50),Z3951⟩,⟨Z1398,Z2259,(R u63 Z3268 63),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z207 1),Z4155,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1436,(R u125 Z2319 125),Z3432⟩,⟨(R Z722 u77 77),(R Z1632 u16 16),Z2636,Z3722⟩,⟨Z1065,(R u34 Z1922 34),(R Z2804 u114 114),Z3879⟩,⟨Z1254,(R u98 Z2148 98),Z3111,Z4035⟩⟩,⟨⟨(R u1 Z415 1),(R Z1471 u61 61),Z2357,Z3538⟩,⟨(R u82 Z910 82),Z1766,(R Z2673 u50 50),Z3764⟩,⟨(R u82 Z1113 82),(R Z1983 u55 55),(R Z2908 u119 119),(R (R Z3908 u8 8) u72 72)⟩,⟨(R u18 Z1297 18),Z2198,(R u127 (R u125 Z3164 125) 127),Z4059⟩⟩,⟨⟨(R Z507 u66 66),Z1516,(R u63 Z2390 63),Z3589⟩,⟨Z962,(R u34 Z1810 34),(R (R Z2721 u55 55) u61 61),Z3808⟩,⟨(R (R Z1177 u95 95) u119 119),Z2042,Z2946,Z3931⟩,⟨Z1346,Z2236,(R u125 Z3211 125),Z4103⟩⟩,⟨⟨Z581,Z1550,Z2488,Z3635⟩,⟨(R u82 Z1011 82),Z1881,Z2761,Z3841⟩,⟨Z1217,Z2091,Z3001,Z3957⟩,⟨Z1404,Z2266,(R u63 Z3272 63),Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4130,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1413,Z2273,Z3319⟩,⟨Z624,(R u63 Z1566 63),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3644⟩,⟨Z1037,Z1894,(R Z2778 u50 50),Z3858⟩,⟨(R Z1232 u72 72),(R Z2114 u97 97),(R Z3015 u114 114),Z4018⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4160,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1441,Z2332,Z3488⟩,⟨(R u80 (R u79 Z810 79) 80),(R (R Z1654 u95 95) u128 128),(R (R Z2646 u119 119) u123 123),Z3737⟩,⟨Z1076,(R u98 Z1942 98),Z2878,Z3884⟩,⟨Z1265,(R u98 Z2158 98),(R (R Z3120 u123 123) u128 128),Z4044⟩⟩,⟨⟨(R u65 Z441 65),(R u125 Z1491 125),Z2369,Z3546⟩,⟨Z926,Z1780,Z2682,Z3787⟩,⟨Z1126,(R (R (R Z2008 u71 71) u111 111) u119 119),Z2920,(R (R Z3915 u8 8) u72 72)⟩,⟨(R u82 Z1316 82),Z2223,Z3194,Z4064⟩⟩,⟨⟨(R u79 (R u75 Z545 75) 79),Z1530,Z2446,Z3596⟩,⟨(R u18 Z971 18),(R u98 Z1828 98),(R u125 Z2734 125),Z3823⟩,⟨Z1184,(R Z2059 u72 72),Z2966,Z3938⟩,⟨(R (R Z1367 u11 11) u59 59),Z2247,(R u63 Z3235 63),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4136,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1425,Z2294,Z3333⟩,⟨Z637,Z1607,(R (R Z2615 u55 55) u59 59),Z3684⟩,⟨(R Z1046 u17 17),Z1905,Z2783,Z3863⟩,⟨Z1236,(R u34 Z2119 34),Z3086,Z4025⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),Z4164,(R (R Z295 u66 66) u72 72),(R (R Z295 u66 66) u72 72)⟩,Z1446,Z2341,Z3495⟩,⟨(R u80 Z819 80),(R u98 Z1739 98),Z2654,Z3756⟩,⟨(R u18 Z1087 18),(R u98 Z1950 98),(R Z2884 u55 55),(R (R Z3896 u8 8) u72 72)⟩,⟨(R Z1282 u81 81),Z2166,(R u127 (R u125 Z3151 125) 127),Z4048⟩⟩,⟨⟨(R Z483 u2 2),Z1502,Z2376,Z3574⟩,⟨(R Z938 u17 17),(R Z1794 u97 97),(R Z2696 u114 114),Z3794⟩,⟨Z1135,Z2013,(R (R Z2933 u59 59) u61 61),Z3922⟩,⟨(R u82 Z1328 82),Z2228,(R Z3198 u61 61),Z4070⟩⟩,⟨⟨(R u75 Z554 75),Z1539,(R Z2459 u16 16),Z3616⟩,⟨(R u18 Z983 18),Z1852,(R u125 Z2744 125),Z3829⟩,⟨Z1200,Z2065,Z2978,Z3946⟩,⟨(R (R Z1389 u95 95) u123 123),Z2255,(R u63 Z3265 63),Z4114⟩⟩⟩,⟨⟨⟨⟨Z194,Z4140,Z194,Z194⟩,Z1430,(R Z2302 u61 61),Z3341⟩,⟨Z681,(R Z1629 u16 16),Z2623,Z3718⟩,⟨Z1057,(R u34 Z1916 34),(R Z2800 u114 114),Z3874⟩,⟨Z1247,(R u34 Z2132 34),(R Z3093 u59 59),Z4032⟩⟩,⟨⟨Z319,Z1464,Z2345,Z3521⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1754,Z2665,Z3761⟩,⟨(R u82 Z1103 82),Z1971,Z2904,(R (R Z3903 u8 8) u72 72)⟩,⟨Z1288,(R (R Z2194 u11 11) u59 59),(R u127 (R u125 Z3161 125) 127),Z4054⟩⟩,⟨⟨Z501,Z1510,Z2380,Z3579⟩,⟨Z952,(R u34 Z1800 34),Z2706,Z3803⟩,⟨(R Z1155 u55 55),Z2028,(R u125 Z2943 125),Z3928⟩,⟨Z1341,Z2232,(R u125 Z3208 125),Z4076⟩⟩,⟨⟨(R u75 Z558 75),Z1546,(R u80 Z2476 80),Z3620⟩,⟨(R u82 Z1000 82),(R Z1875 u33 33),Z2755,Z3835⟩,⟨Z1212,Z2083,Z2992,Z3952⟩,⟨Z1399,Z2261,(R u63 Z3269 63),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z211 1),Z4156,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1437,(R (R Z2324 u77 77) u111 111),Z3441⟩,⟨(R u80 (R u79 Z804 79) 80),Z1643,(R (R Z2641 u119 119) u123 123),Z3724⟩,⟨(R Z1071 u81 81),(R u98 Z1932 98),(R Z2805 u114 114),Z3880⟩,⟨(R Z1256 u17 17),(R u98 Z2151 98),Z3112,Z4038⟩⟩,⟨⟨(R u1 Z423 1),(R Z1473 u61 61),Z2358,Z3539⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1768 u33 33),Z2678,Z3765⟩,⟨(R u82 Z1114 82),(R Z1984 u55 55),(R (R Z2909 u119 119) u128 128),(R (R Z3909 u8 8) u72 72)⟩,⟨(R u18 Z1299 18),(R u75 Z2200 75),(R u127 (R u125 Z3165 125) 127),Z4060⟩⟩,⟨⟨(R Z509 u66 66),Z1519,(R u63 Z2394 63),Z3591⟩,⟨(R Z964 u81 81),(R u34 Z1811 34),(R (R Z2722 u55 55) u61 61),Z3810⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2043,(R u125 Z2955 125),Z3934⟩,⟨(R Z1363 u59 59),Z2239,(R u125 Z3212 125),Z4104⟩⟩,⟨⟨(R (R Z588 u11 11) u16 16),Z1551,Z2499,Z3637⟩,⟨Z1023,Z1882,Z2762,Z3847⟩,⟨Z1223,Z2093,Z3003,Z3958⟩,⟨Z1406,Z2267,(R u63 Z3273 63),Z4124⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2576113 : Store4 := (node (node (node (node (node (lf 1138823) (lf 12685041835) (lf 8855486620552901755048) (lf 16107044931)) (node (lf 100615582834835) (lf 127008023060679) (lf 2040039) (lf 100615582834835)) (node (lf 8486322021408760414342) (lf 123709085524113) (lf 8657838145) (lf 8486322021408760414342)) (node (lf 132504104607889) (lf 9150593986187843141784) (lf 11678277678) (lf 132504104607889))) (node (node (lf 11208417415) (lf 16980091061) (lf 7584211023) (lf 123159664394326)) (node (lf 14563877015) (lf 14027399305) (lf 16712114409) (lf 14563877015)) (node (lf 11611234443) (lf 14832804051) (lf 85771570872336) (lf 11611234443)) (node (lf 12148170901) (lf 16980353229) (lf 13087653934) (lf 12148170901))) (node (node (lf 918828892453707914) (lf 576496490592567344) (lf 132507057660081) (lf 868453)) (node (lf 1581201) (lf 15906480269) (lf 4722929499901061333052) (lf 1581201)) (node (lf 4058562945234340462606) (lf 423386199232135190) (lf 85772107743256) (lf 4058562945234340462606)) (node (lf 12416639127) (lf 15101305041) (lf 117659958689846) (lf 12416639127))) (node (node (lf 13892968591) (lf 11953940565911115726914) (lf 16309182643) (lf 136355548954736)) (node (lf 1876137) (lf 62128917192783) (lf 1007727) (lf 1876137)) (node (lf 35737416572945) (lf 136903762043093) (lf 138548666662936) (lf 35737416572945)) (node (lf 136902151184567) (lf 495452590436827174) (lf 12885770304) (lf 136902151184567)))) (node (node (node (lf 1204363) (lf 1540266) (lf 4501501009324950700074) (lf 16644595832)) (node (lf 14429659287) (lf 7896134315035445444742) (lf 1990871) (lf 14429659287)) (node (lf 12416524455) (lf 8855378520966094717072) (lf 3260709) (lf 12416524455)) (node (lf 1466419) (lf 1802442) (lf 13825761358) (lf 1466419))) (node (node (lf 92919001325703) (lf 139101174472885) (lf 7449960495) (lf 131955757547606)) (node (lf 7969822186296669536392) (lf 1663051) (lf 16712016057) (lf 7969822186296669536392)) (node (lf 12684992683) (lf 16443449557) (lf 105562780467216) (lf 12684992683)) (node (lf 12685058197) (lf 139103322218701) (lf 11677769774) (lf 12685058197))) (node (node (lf 113809185431691) (lf 12953559225) (lf 132506990543024) (lf 16644874360)) (node (lf 1008911880117485712) (lf 4058707078566841466894) (lf 139104664527037) (lf 1008911880117485712)) (node (lf 96218744414351) (lf 14564384919) (lf 105563317338136) (lf 96218744414351)) (node (lf 12282290327) (lf 1035953273856082082) (lf 12214681654) (lf 12282290327))) (node (node (lf 14027202705) (lf 1745097) (lf 112434676557187076642734132) (lf 138555109113976)) (node (lf 1026919682631073954) (lf 123709085573325) (lf 909375) (lf 1026919682631073954)) (node (lf 97318524526737) (lf 123709622509721) (lf 105563585773596) (lf 97318524526737)) (node (lf 106115288703129) (lf 15503777959) (lf 138551351017536) (lf 106115288703129)))) (node (node (node (lf 1597587) (lf 68723839311901) (lf 68727060930667) (lf 123159127523406)) (node (lf 14429642899) (lf 1646665) (lf 1761463) (lf 14429642899)) (node (lf 11879653513) (lf 16309199059) (lf 3178821) (lf 11879653513)) (node (lf 16308936883) (lf 53332555702301) (lf 1335402) (lf 16308936883))) (node (node (lf 756688309946753158) (lf 4362592311) (lf 1974385) (lf 15369764960)) (node (lf 1228942) (lf 927853687049044106) (lf 1121530463204868280) (lf 1228942)) (node (lf 15906250925) (lf 52232775720983) (lf 123154966773776) (lf 15906250925)) (node (lf 279253966913945638) (lf 6376054863) (lf 131953073193006) (lf 279253966913945638))) (node (node (lf 13892722831) (lf 1597507) (lf 67627817787443) (lf 133056342933606)) (node (lf 1466531) (lf 114912858267791) (lf 139104597409980) (lf 1466531)) (node (lf 96768768655502) (lf 14430036119) (lf 117657945423896) (lf 96768768655502)) (node (lf 66524816023607) (lf 958565) (lf 138550679928886) (lf 66524816023607))) (node (node (lf 12013723795) (lf 1876181) (lf 139104933028053) (lf 12013723795)) (node (lf 96218610196615) (lf 132505178595529) (lf 8658067569) (lf 96218610196615)) (node (lf 132503030849705) (lf 123709622493337) (lf 117658213859356) (lf 132503030849705)) (node (lf 136902151184553) (lf 108807456308923179341512744) (lf 14362894422) (lf 136902151184553)))) (node (node (node (lf 13355786375) (lf 12953559213) (lf 1080994217999302828) (lf 131955220676686)) (node (lf 7896026202252887867526) (lf 15638012103) (lf 576527280542384216) (lf 7896026202252887867526)) (node (lf 8560118009301034123400) (lf 16309182611) (lf 3309929) (lf 8560118009301034123400)) (node (lf 8929043885775664726162) (lf 16980386013) (lf 16912769148) (lf 8929043885775664726162))) (node (node (lf 13624270987) (lf 1581121) (lf 4722875450107926020144) (lf 133055940280416)) (node (lf 1843357) (lf 13758980237) (lf 2072701) (lf 1843357)) (node (lf 26941189349391) (lf 423386749323591750) (lf 131951059927056) (lf 26941189349391)) (node (lf 101717107957927) (lf 576514084926357584) (lf 105565330604086) (lf 101717107957927))) (node (node (lf 113811198697611) (lf 1630403) (lf 549502383035138098) (lf 16241279082)) (node (lf 1417379) (lf 114363102478478) (lf 1056891) (lf 1417379)) (node (lf 62126769446959) (lf 53332287348761) (lf 10201415704) (lf 62126769446959)) (node (lf 106115288719541) (lf 2007269) (lf 117660629778496) (lf 106115288719541))) (node (node (lf 117110136283283) (lf 98531217785703672605851654) (lf 9150688575524852891828) (lf 117110136283283)) (node (lf 127005875364007) (lf 132505178595473) (lf 8658034785) (lf 127005875364007)) (node (lf 132504104607917) (lf 136903761928345) (lf 131951865233436) (lf 132504104607917)) (node (lf 9150449853405433594008) (lf 136905372803273) (lf 15435874371) (lf 9150449853405433594008))))) (node (node (node (node (lf 1204359) (lf 12617924778) (lf 9150634525732254580904) (lf 16107724912)) (node (lf 118207768879251) (lf 127008023109831) (lf 2040023) (lf 118207768879251)) (node (lf 8486322024707295297670) (lf 132505178546321) (lf 3285391) (lf 8486322024707295297670)) (node (lf 7084346957107568115856) (lf 14832787659) (lf 12215148598) (lf 7084346957107568115856))) (node (node (lf 13355901063) (lf 12684992669) (lf 7584210991) (lf 15369683030)) (node (lf 12416393365) (lf 15638143177) (lf 16712114393) (lf 12416393365)) (node (lf 11745452171) (lf 16443416787) (lf 10939924496) (lf 11745452171)) (node (lf 16443154611) (lf 14832738461) (lf 113261375242286) (lf 16443154611))) (node (node (lf 1171471) (lf 576496490592534576) (lf 132506789224625) (lf 1876074)) (node (lf 1843345) (lf 1695823) (lf 4722929499901061201980) (lf 1843345)) (node (lf 97318524510375) (lf 14564384979) (lf 10939990040) (lf 97318524510375)) (node (lf 100617327796375) (lf 15101272273) (lf 123157516910646) (lf 100617327796375))) (node (node (lf 7600842263877932630150) (lf 1646787) (lf 1099011914909499570) (lf 138554572243056)) (node (lf 1482925) (lf 53331750412305) (lf 1007711) (lf 1482925)) (node (lf 62126769446953) (lf 119311441764505) (lf 10940022812) (lf 62126769446953)) (node (lf 101717107875993) (lf 15638257863) (lf 131954281152576) (lf 101717107875993)))) (node (node (node (lf 1335435) (lf 12617924778) (lf 4501501009324950503466) (lf 16912449603)) (node (lf 100615582834823) (lf 8486430125394151096454) (lf 1990839) (lf 100615582834823)) (node (lf 11342766217) (lf 8855446076609772716176) (lf 3326245) (lf 11342766217)) (node (lf 11289920812058490978322) (lf 1720522) (lf 14362632278) (lf 11289920812058490978322))) (node (node (lf 92919001391241) (lf 139101174472877) (lf 7449927759) (lf 133055269191766)) (node (lf 14832607389) (lf 13893214411) (lf 136905641238745) (lf 14832607389)) (node (lf 11611234445) (lf 16443482325) (lf 13087408144) (lf 11611234445)) (node (lf 16443220149) (lf 9298167940976408625308) (lf 15369355310) (lf 16443220149))) (node (node (lf 9731956871) (lf 12953559217) (lf 132506722107568) (lf 16913309820)) (node (lf 417827) (lf 4058707078016750108686) (lf 139104664395965) (lf 417827)) (node (lf 792729753094504590) (lf 14430134471) (lf 10201096216) (lf 792729753094504590)) (node (lf 828762948696850582) (lf 8929260084949279064226) (lf 131953610063926) (lf 828762948696850582))) (node (node (lf 7674638247921714299016) (lf 1876169) (lf 139104933028083) (lf 7674638247921714299016)) (node (lf 1368103) (lf 132505178595533) (lf 778303) (lf 1368103)) (node (lf 132503030849709) (lf 136903762043081) (lf 10469531676) (lf 132503030849709)) (node (lf 136902151184565) (lf 1044962122311188646) (lf 13825065027) (lf 136902151184565)))) (node (node (node (lf 873787397950750854) (lf 68723570810909) (lf 139104396091597) (lf 15369617486)) (node (lf 12282159239) (lf 7047094345) (lf 1117025763931635894) (lf 12282159239)) (node (lf 15637815465) (lf 14295916691) (lf 3293509) (lf 15637815465)) (node (lf 12282388627) (lf 68725987057693) (lf 16107462768) (lf 12282388627))) (node (node (lf 900812294115631238) (lf 4362592303) (lf 62129856716849) (lf 126458870415456)) (node (lf 1286297) (lf 14027432139) (lf 8389615731) (lf 1286297)) (node (lf 15906349229) (lf 52232641470535) (lf 15369109520) (lf 15906349229)) (node (lf 279253966913945622) (lf 1843297) (lf 133052584837166) (lf 279253966913945622))) (node (node (lf 113811198713999) (lf 581699) (lf 549502933931933778) (lf 136354877866086)) (node (lf 1859747) (lf 113813078204559) (lf 139104597278908) (lf 1859747)) (node (lf 96218677297294) (lf 972895731106496662) (lf 123155503644696) (lf 96218677297294)) (node (lf 66524279136281) (lf 1876195) (lf 12885450816) (lf 66524279136281))) (node (node (lf 14161207443) (lf 1026937276964864194) (lf 139104933028021) (lf 14161207443)) (node (lf 127005338443943) (lf 114912858284177) (lf 8658067553) (lf 127005338443943)) (node (lf 106114751783057) (lf 136903762026649) (lf 123155772080156) (lf 106114751783057)) (node (lf 136902151184537) (lf 136905372803303) (lf 15033172035) (lf 136902151184537)))) (node (node (node (lf 10134610055) (lf 12953559197) (lf 1135037413527748780) (lf 133054732320846)) (node (lf 1253401) (lf 13490512009) (lf 576527280542384184) (lf 1253401)) (node (lf 1400875) (lf 8929188018558074372242) (lf 3342709) (lf 1400875)) (node (lf 7852171315) (lf 15101304989) (lf 100067235512366) (lf 7852171315))) (node (node (lf 13624500363) (lf 292768064666533936) (lf 4722875450107657584688) (lf 136354475212896)) (node (lf 1253521) (lf 14832771277) (lf 68727732084797) (lf 1253521)) (node (lf 4058562945784431853606) (lf 3468384250458863616022) (lf 133050571571216) (lf 4058562945784431853606)) (node (lf 101717107957911) (lf 576514084926324816) (lf 12214362166) (lf 101717107957911))) (node (node (lf 11745222791) (lf 1663171) (lf 16443662547) (lf 16643981418)) (node (lf 1482915) (lf 114363102445710) (lf 1056879) (lf 1482915)) (node (lf 62125695688721) (lf 66526426882073) (lf 131951596797976) (lf 62125695688721)) (node (lf 101717107974297) (lf 1892455) (lf 123158187999296) (lf 101717107974297))) (node (node (lf 1237015) (lf 118211393167559) (lf 9298262528114529304756) (lf 1237015)) (node (lf 127005338427527) (lf 132506252353741) (lf 8658034753) (lf 127005338427527)) (node (lf 132503030833297) (lf 9150593986187843240136) (lf 133051376877596) (lf 132503030833297)) (node (lf 9150418326558640242840) (lf 136905372803241) (lf 15436636262) (lf 9150418326558640242840))))) (node (node (node (node (lf 1335431) (lf 12617924778) (lf 9150666052578913616040) (lf 16241942642)) (node (lf 10268893319) (lf 118211393151111) (lf 2039991) (lf 10268893319)) (node (lf 1384489) (lf 132506252353681) (lf 3350935) (lf 1384489)) (node (lf 8855234388183685070992) (lf 14765670602) (lf 12886237248) (lf 8855234388183685070992))) (node (node (lf 13356032135) (lf 16980091053) (lf 7449960551) (lf 126458199326806)) (node (lf 14563877001) (lf 15638012041) (lf 16712114361) (lf 14563877001)) (node (lf 783720904639398026) (lf 14295916693) (lf 95667175669776) (lf 783720904639398026)) (node (lf 12685090997) (lf 16980353181) (lf 117659421818926) (lf 12685090997))) (node (node (lf 43433863553039) (lf 576496490458316848) (lf 132506990739664) (lf 16108003440)) (node (lf 1843393) (lf 4058707078566841499718) (lf 4722929499900524331068) (lf 1843393)) (node (lf 97318524510351) (lf 119311441748119) (lf 95667712540696) (lf 97318524510351)) (node (lf 12282388647) (lf 123709823844560) (lf 15369420854) (lf 12282388647))) (node (node (lf 11879456911) (lf 1679555) (lf 2007157) (lf 136355683172466)) (node (lf 1876141) (lf 62127843434513) (lf 1007679) (lf 1876141)) (node (lf 62126769446929) (lf 123709622509769) (lf 95667980976156) (lf 62126769446929)) (node (lf 136901614297257) (lf 15638257831) (lf 133053792796736) (lf 136901614297257)))) (node (node (node (lf 1597579) (lf 1458346) (lf 4501501008774590709802) (lf 16913031292)) (node (lf 118209782161559) (lf 8486466154191170060422) (lf 1892567) (lf 118209782161559)) (node (lf 15637749927) (lf 1728595) (lf 3277107) (lf 15637749927)) (node (lf 12282405043) (lf 1810525) (lf 15033720928) (lf 12282405043))) (node (node (lf 110512261177481) (lf 139100905971869) (lf 7449927727) (lf 136353804124246)) (node (lf 990895282651824268) (lf 13758980235) (lf 136905641238713) (lf 990895282651824268)) (node (lf 15906218155) (lf 9003002018649834406036) (lf 113259361976336) (lf 15906218155)) (node (lf 9002857885867424759956) (lf 6510338135) (lf 126455514972206) (lf 9002857885867424759956))) (node (node (lf 113809185431687) (lf 12953526449) (lf 1085497268139327664) (lf 15435907174)) (node (lf 1368227) (lf 114912858300615) (lf 139104127525053) (lf 1368227)) (node (lf 96768768688294) (lf 118211661586583) (lf 13087473688) (lf 96768768688294)) (node (lf 1515577) (lf 1089996469384528034) (lf 133053121708086) (lf 1515577))) (node (node (lf 3422740499) (lf 1745101) (lf 139104664576213) (lf 3422740499)) (node (lf 56628540203047) (lf 114912858316945) (lf 576527829895462974) (lf 56628540203047)) (node (lf 106114751783081) (lf 119311441666201) (lf 13087506460) (lf 106114751783081)) (node (lf 136901614280857) (lf 1908841) (lf 13826023502) (lf 136901614280857)))) (node (node (node (lf 4764917767) (lf 68723570745373) (lf 139104396091565) (lf 126457662455886)) (node (lf 14429642887) (lf 14027399367) (lf 2039929) (lf 14429642887)) (node (lf 12416524425) (lf 16309215443) (lf 3162439) (lf 12416524425)) (node (lf 16308953267) (lf 15101305045) (lf 16241680498) (lf 16308953267))) (node (node (lf 13624254603) (lf 4228309039) (lf 4722875450107926216784) (lf 15033253984)) (node (lf 1286289) (lf 14832738507) (lf 8389615723) (lf 1286289)) (node (lf 15906218125) (lf 52232641470487) (lf 126453501706256) (lf 15906218125)) (node (lf 279253966913847318) (lf 436900847076180048) (lf 136351119769646) (lf 279253966913847318))) (node (node (lf 11745222795) (lf 680003) (lf 549502933931933746) (lf 138553901154406)) (node (lf 10773348927599370633250) (lf 114363102478534) (lf 139104060407996) (lf 10773348927599370633250)) (node (lf 1450033) (lf 1777753) (lf 15369175064) (lf 1450033)) (node (lf 66524816023577) (lf 1908965) (lf 13087801408) (lf 66524816023577))) (node (node (lf 14161436819) (lf 1630279) (lf 139104664330421) (lf 14161436819)) (node (lf 100616656707719) (lf 132506252353743) (lf 8658067521) (lf 100616656707719)) (node (lf 132504104607919) (lf 136904298930377) (lf 15369207836) (lf 132504104607919)) (node (lf 136901614182553) (lf 132506789404873) (lf 15033983072) (lf 136901614182553)))) (node (node (node (lf 11208351879) (lf 16980123837) (lf 7584211051) (lf 136353267253326)) (node (lf 48932092846103) (lf 14564335817) (lf 576527280542253112) (lf 48932092846103)) (node (lf 11745468587) (lf 1744981) (lf 3187075) (lf 11745468587)) (node (lf 12416622771) (lf 16980353237) (lf 105564793733166) (lf 12416622771))) (node (node (lf 909820592747806859) (lf 4722659250934311747632) (lf 132507057856721) (lf 138553498501216)) (node (lf 1581209) (lf 15906513101) (lf 68727329366109) (lf 1581209)) (node (lf 4058562945784431853582) (lf 423386749323591702) (lf 136349106503696) (lf 4058562945784431853582)) (node (lf 12416639155) (lf 576514084792107088) (lf 13087719478) (lf 12416639155))) (node (node (lf 13892706439) (lf 1728707) (lf 16443662515) (lf 16912449642)) (node (lf 1417385) (lf 113813011087502) (lf 1056863) (lf 1417385)) (node (lf 35737416605713) (lf 66526963769369) (lf 133051108442136) (lf 35737416605713)) (node (lf 106115288719529) (lf 495453140528414790) (lf 15369502784) (lf 106115288719529))) (node (node (lf 47832447000599) (lf 127007486189767) (lf 9298276040562678857908) (lf 47832447000599)) (node (lf 6715398561535624495238) (lf 132505178579089) (lf 8657969249) (lf 6715398561535624495238)) (node (lf 132504104607913) (lf 9150593986187843240088) (lf 136349911810076) (lf 132504104607913)) (node (lf 9150449853405433495704) (lf 132506789159081) (lf 868419) (lf 9150449853405433495704))))) (node (node (node (node (lf 1597575) (lf 1540274) (lf 4501501009324950700106) (lf 16643981379)) (node (lf 12282175639) (lf 127007486173319) (lf 1990887) (lf 12282175639)) (node (lf 11879653543) (lf 8265082710607389065360) (lf 3178789) (lf 11879653543)) (node (lf 8855301943827363070096) (lf 1802450) (lf 1597603) (lf 8855301943827363070096))) (node (node (lf 7305658333200028598407) (lf 16980091037) (lf 7449960527) (lf 14362165334)) (node (lf 14564139161) (lf 8560262142083443769480) (lf 16712016089) (lf 14564139161)) (node (lf 11879686315) (lf 14832836821) (lf 100065222246416) (lf 11879686315)) (node (lf 16443187381) (lf 139103322218709) (lf 123156980039726) (lf 16443187381))) (node (node (lf 9731956875) (lf 106115557171377) (lf 132506990739632) (lf 16242221170)) (node (lf 15101075609) (lf 4058707078566841499662) (lf 139104664527069) (lf 15101075609)) (node (lf 97318524477583) (lf 119311441649815) (lf 100065759117336) (lf 97318524477583)) (node (lf 12282388631) (lf 63229100089443) (lf 126456051843126) (lf 12282388631))) (node (node (lf 14026940559) (lf 1679561) (lf 68727597867123) (lf 138554706460786)) (node (lf 1876149) (lf 62128917192721) (lf 909407) (lf 1876149)) (node (lf 106114751783085) (lf 136904298930391) (lf 100066027552796) (lf 106114751783085)) (node (lf 136901614297241) (lf 128108608413863) (lf 136352327729216) (lf 136901614297241)))) (node (node (node (lf 1335443) (lf 1548349) (lf 1941613) (lf 117661569302606)) (node (lf 12282159251) (lf 8486466157489704943750) (lf 1892535) (lf 12282159251)) (node (lf 12416589993) (lf 14430150867) (lf 3162431) (lf 12416589993)) (node (lf 12148170899) (lf 53332555767837) (lf 15436374118) (lf 12148170899))) (node (node (lf 110512261243017) (lf 9298023808193998979228) (lf 7449731119) (lf 138552827412566)) (node (lf 1237135) (lf 13893197963) (lf 136905641107641) (lf 1237135)) (node (lf 12685025453) (lf 1761367) (lf 117657408552976) (lf 12685025453)) (node (lf 1499191) (lf 6510338127) (lf 11677810734) (lf 1499191))) (node (node (lf 11745239183) (lf 106115490054320) (lf 1990771) (lf 131956831289446)) (node (lf 1400995) (lf 114912858300559) (lf 139104597410012) (lf 1400995)) (node (lf 96768768688270) (lf 14430134423) (lf 113259898847256) (lf 96768768688270)) (node (lf 35737953558553) (lf 860261) (lf 136351656640566) (lf 35737953558553))) (node (node (lf 14161191059) (lf 1876173) (lf 139104664576181) (lf 14161191059)) (node (lf 100617059377319) (lf 123709085573321) (lf 8658067577) (lf 100617059377319)) (node (lf 97318524493969) (lf 136904298930389) (lf 113260167282716) (lf 97318524493969)) (node (lf 106115288604825) (lf 66528037642343) (lf 14362001475) (lf 106115288604825)))) (node (node (node (lf 10134560903) (lf 12953559221) (lf 132507057627309) (lf 13825294414)) (node (lf 14429905047) (lf 14564270279) (lf 70926621122649) (lf 14429905047)) (node (lf 15637881001) (lf 14430134419) (lf 3318163) (lf 15637881001)) (node (lf 16308920467) (lf 15101305037) (lf 16644333688) (lf 16308920467))) (node (node (lf 11476787339) (lf 1432179870104207406) (lf 4722875450107926216752) (lf 131956428636256)) (node (lf 1581213) (lf 15906480331) (lf 8255332459) (lf 1581213)) (node (lf 1433647) (lf 52232641372183) (lf 9664544784) (lf 1433647)) (node (lf 279253416822489110) (lf 576514084926357592) (lf 138550143057966) (lf 279253416822489110))) (node (node (lf 13892706443) (lf 811075) (lf 549502933931802674) (lf 16107044970)) (node (lf 1384611) (lf 936862535504150670) (lf 1139544861982818492) (lf 1384611)) (node (lf 35737416622097) (lf 66526963769431) (lf 126454038577176) (lf 35737416622097)) (node (lf 66524279021593) (lf 1941733) (lf 113262583201856) (lf 66524279021593))) (node (node (lf 945853788350218387) (lf 56630687948871) (lf 9298276040563618513076) (lf 945853788350218387)) (node (lf 100617059360903) (lf 123709085573265) (lf 8658034801) (lf 100617059360903)) (node (lf 132503030849681) (lf 123709622395033) (lf 10469851164) (lf 132503030849681)) (node (lf 9150449853405433594024) (lf 132506789404841) (lf 1876163) (lf 9150449853405433594024)))) (node (node (node (lf 13355835527) (lf 12685058205) (lf 7584211047) (lf 138552290541646)) (node (lf 12416393367) (lf 15638077641) (lf 576527279736946744) (lf 12416393367)) (node (lf 96218878664843) (lf 14564368595) (lf 83572547584016) (lf 96218878664843)) (node (lf 12685058227) (lf 14832803997) (lf 11677491246) (lf 12685058227))) (node (node (lf 918828891648401546) (lf 576496490592567352) (lf 132507057856689) (lf 15436914790)) (node (lf 1843353) (lf 15906611405) (lf 4722929499901061333084) (lf 1843353)) (node (lf 4058562945784431820814) (lf 423386749323493398) (lf 138548129792016) (lf 4058562945784431820814)) (node (lf 12416639143) (lf 15101305049) (lf 113261912113206) (lf 12416639143))) (node (node (lf 113811198697607) (lf 1859779) (lf 134706483585203) (lf 133057014022256)) (node (lf 1482921) (lf 1712209) (lf 1056831) (lf 1482921)) (node (lf 62126769446957) (lf 123709622509781) (lf 136349643374616) (lf 62126769446957)) (node (lf 106115288719513) (lf 495453140528185382) (lf 126456722931776) (lf 106115288719513))) (node (node (lf 10268893331) (lf 113812943986823) (lf 2040051) (lf 10268893331)) (node (lf 8486285992611741450374) (lf 132506252353737) (lf 8657969217) (lf 8486285992611741450374)) (node (lf 132503030800529) (lf 9150562459341049888920) (lf 11677319203) (lf 132503030800529)) (node (lf 9150449853405299277976) (lf 136904835670185) (lf 1597546) (lf 9150449853405299277976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19ae0ad81650b39 0x19ac29281590a51 0x19b614e82728cd7 0x19be16e829505b1) (w 0x16b2338c66b0875 0x16c2339c64f0846 0x19ce339841f085a 0xf8233ac1570485)) (q (w 0xfbc31d467781da 0xd742ab46798c66 0xd742ad467b87de 0x90a33ec6610c6e) (w 0xdb4139467f82ca 0x1a061f7849886db 0x1a0e11982310b35 0x13b2342c1d50485))) (q (q (w 0x7440d84687883e 0xacc33646898462 0xbcc139468b85b6 0x9d419c42ed85da) (w 0x1a3e076813a8d1b 0x90a348c2df0775 0xb9c1dd469382b2 0x1a5e18c80128d2b)) (q (w 0x1a6620e84250c9d 0x19c2345c68b05b9 0xd5c1dd467187de 0x1a7605985708d37) (w 0x1a7e06881970025 0x127a350c0970161 0x1a9627786a387de 0xa5414582eb04e5)))) (q (q (q (w 0x4a409684d08d4f 0x176c1cc85e88d53 0x1ab60f480e88d57 0x1abe2f8858b0025) (w 0x1ac62cd80610b7d 0x16f42c180550025 0x89c31e46b38b36 0x1ade27a863c8d6b)) (q (w 0x1ae62cc860d0025 0x1aee2ea85850025 0x1af62c685f50025 0x1afe1cb82ef04e5) (w 0x1b061d483a704e5 0x175a356c1ef0d59 0xaac1c446c3855e 0xdb2363c3a10d8b))) (q (q (w 0x15c308436386c6 0xec4310436d8d7a 0xb4c1a946c9875e 0x184403085a68d97) (w 0x176c1d685d88d9b 0x183c03085a48d9f 0xf2368c6cd075a 0xf630886bd055e)) (q (w 0x175c369c2e904e5 0x9741c246d58bba 0xf6426746d784b6 0x160c00946d987ae) (w 0x74431646db8b7a 0x9ca36ec5d90b82 0xd5c2e746df8742 0x18ea370c5c30b82))))) (q (q (q (q (w 0x1b8e2e185db03a2 0x3a2372c0610161 0x9ca373c21702da 0x1b9c2d246e9872a) (w 0x1b9e09786230b16 0x87432585990d59 0x59c07446eb8432 0x192c2cc85b70ddb)) (q (w 0x1bc6030814e8ddf 0x1432379c4b30985 0x62e284818b0a06 0x140e377816d0b6d) (w 0x1426311858b01d1 0x812286c51104c1 0x1342288c0cf01a2 0x1ab4377c3d707b2))) (q (q (w 0x166407445118a22 0x7bc28886ad8c96 0x10b41f841e983d2 0x141428543f18846) (w 0x1cc1c3450581aa 0x14460b686ec8a17 0x1aea376c21d040d 0x175c18b86f580ae)) (q (w 0x15c02a85a28def 0x1bee02a80b08df3 0x167237ac6f50bad 0x16e403086fd846a) (w 0x8c435846ff8bae 0x93a37fc6ff0466 0xeb41dc470182ea 0x13d427785e68e07)))) (q (q (q (w 0x1c1e13d82da8e0b 0x198a384c4fb0c59 0x179a385c61f05ea 0x18ea386c4f709fe) (w 0x18ea387c4f309de 0x179a388c4f709fa 0x18ea389c5db09f2 0x1c4e389850109f6)) (q (w 0x1c562e184f90b9d 0xe1238bc2590519 0x3e40a94719855e 0x1c6e25984ec81f3) (w 0x1c762b282110b6d 0x1c7e2c085a10025 0x16262f685890025 0x1c8631984f90ca5))) (q (q (w 0x164391c123029d 0x1a9e353844a8e4b 0x100a07fc0cd01fd 0x1c9e2248447053e) (w 0x1ca6212841f0cad 0x1cae077816d02a1 0x1c4431b84f90cc1 0xa74151844a8e23)) (q (w 0x195c21485b08e5b 0x108c20e85ae8e5f 0xd5c2da472f8e5e 0x10a431a47318b4a) (w 0xbc41fa82a68e67 0x9a4136830a8e6b 0x139c26e84388e6f 0x1f40da47398822)))))) (q (q (q (q (q (w 0x3ac0df85c30e77 0x1ce40aa873d82a2 0x184403081cd09d6 0x127239cc3b1075a) (w 0x6d42e1473f88ce 0x73427580eb037e 0x49c0c34741875a 0x1d040a88153021e)) (q (w 0xcc42a980bb017a 0x1844030863b06b6 0xcc621883b1075a 0x2c23a0c28705b5) (w 0x9340fe4743813e 0x123c1f48151021e 0x73435286328e8b 0x1ce416f82db0e8a))) (q (q (w 0x18ec19887430aa6 0xec41d6861100c2 0x7f40e080b08663 0x154c39e810f02ea) (w 0xcc431b81cd09d6 0x1844030863d0c6a 0x8fa198c3ad0762 0x15ce2b987398422)) (q (w 0xcc405e80b30d9e 0xcbc0e684eb09ba 0x1b3a198c3ad0c7a 0x2f4298873d8cea) (w 0x73427584dd0176 0x9240d281f88e87 0x170c0d98189040e 0x13ac058807b0382)))) (q (q (q (w 0x37c0fc4745839a 0x38c0fd41f983fa 0x1d0c3a241fd81ba 0xeb419885a7065e) (w 0x154c05e873c8e87 0x1374233849d06b6 0x18ec19781cd09d6 0x137433a4745875a)) (q (w 0x1cec2a9474789d6 0x3b43a386cf017a 0x1d1431c84870c66 0xeb40e684eb0b86) (w 0xd6c24e473b865e 0x73426e81df0aa6 0x18e4233873d075a 0x144298873b0916))) (q (q (w 0x18f419885a70e86 0xec41d6863b0c22 0x73427584dd065e 0x1cee10782068663) (w 0x1d0e0c4873d847e 0x13ac27184dd08aa 0x119c2468633078e 0x176c31084890c72)) (q (w 0x18f41988635039a 0x138c22a47458c76 0x119c31a8633078e 0x81a3a4c63b0c7a) (w 0x9243a4874b8312 0x122431c848d0e8a 0x18da3a2c3310c42 0x1d362078411088e))))) (q (q (q (q (w 0x106a3a7c0b3045d 0x45c2258447057a 0x100c225475181c2 0x1c9c20d8267057a) (w 0x12443a881f701ce 0xfbc21a4753891a 0x38c0fb47558822 0xad4158475781ba)) (q (w 0x1d6e1c3838b0eb3 0x27c0fc475d80c2 0x81a0e0c0b10382 0x43c0c1475f8326) (w 0x35c06d81f68ec3 0x1d4c18582d48ec7 0x96412d826304ca 0x18402880130ec2))) (q (q (w 0x12443b1875700ba 0x1b4433a852e8ea7 0x73427584dd0d9e 0x1443a283af0662) (w 0x29c36547638382 0x7e404883170716 0x15c3b184910ea6 0x84437940a78382)) (q (w 0x119c2b781c18726 0x12240fc861b0166 0x183c30e861f0922 0x29c1d784dd0bae) (w 0xd4a053c7450662 0xe2c15582d306c6 0x114a365c3170106 0x13740e04753861a)))) (q (q (q (w 0x1d8e1ae849c8383 0x11523b2c411097d 0x9741c547678312 0x2f40fd476984b6) (w 0x4c06b80db0ed7 0x17402b80a70ed2 0xc9c1a9476d8922 0xe1c15582d30756)) (q (w 0x1dbe04883170716 0x1db605380b70eda 0x1044173815b0871 0xb3c20d84490c52) (w 0x188c27384dd0556 0x1cfc31547718c4e 0x1dc41c583190e7f 0x1b440e684dd03fa))) (q (q (w 0xd74028852f075e 0x93405e87450aa2 0x174198876d0d5e 0x1cfa3b8c0a700ae) (w 0x15441ae87710916 0x73426e876d017a 0x1db605387450662 0xe2c1c380370eb1)) (q (w 0x114c0c4830d041a 0x119c1e385ed08aa 0x123424486150c36 0x138c3b6860f0c2e) (w 0x1d663a283af0662 0x119c05e87630a9d 0x137430784890c36 0x4a3b6c3af039a))))))) (q (q (q (q (q (q (w 0xabc3b8c0950122 0x12723b9c38b0162 0x122432f477589ba 0x122429747778c52) (w 0xf8c20147798a76 0x1d4422583d50532 0xb7c16d82e70eee 0x1dee1eb841a87c7)) (q (w 0x1df6225844705d6 0x1dfe24684890ca1 0x1dfc31284870c55 0x139c26e87548eff) (w 0x1c9c133841a8eab 0x1d443be83d50806 0x189c24486588f03 0xf6c3c087770eaa))) (q (q (w 0x119c3bc83e30efe 0xf8e0e681fd0eea 0xf8c24584910e7d 0x73426e80c1049a) (w 0x1d1405387590eda 0x1d141ae83e38662 0x6740d282068e7f 0x19f433d849a8eb3)) (q (w 0x119c12683e30f02 0x123424481fd0aba 0x137439f85510922 0x1d14053876d039a) (w 0xf8e05380bd0662 0xd743c086a30cc5 0x2f40fe8561049a 0xebc30f81cd09ba)))) (q (q (q (w 0x93624686550922 0x18ba33dc0b70edd 0x1d1419883e3049a 0x19ec009424d814e) (w 0x1dca1f1c05700ba 0xf8c33dc0b1069e 0x165c304861d0c5a 0x1d141d780a7049a)) (q (w 0x1d2c0d940a78662 0x1704058807b0492 0x120c24281cd09d6 0x5442d3424d814e) (w 0x6d4198c0eb01da 0x822351c4eb0cfb 0x1f43518247024e 0x170c319855301d2))) (q (q (w 0x9341d6858d0c62 0x7340f981eb03e2 0x9360538481090a 0x1cfe27584dd0485) (w 0xf823a2c1cd02aa 0x1d1419886a3066e 0x170c3198639078e 0x73427383ad0c6a)) (q (w 0x1b3c23f8481090a 0xcde0538483049a 0x1d6410380710331 0x2c411f858b041e) (w 0x137412686cf066e 0x11fc24281cd09d6 0x832126c0a70906 0x6c408d83378312))))) (q (q (q (q (w 0x1a8e27584e70282 0x864104811b0281 0x7c407484eb09ce 0x14bc3a386cf03d6) (w 0x183c2e080ed00a2 0x73431286230b16 0x1b440218481090a 0x6c23a2c4830d92)) (q (w 0x4a4092474b89d6 0x1dce103820d0edb 0x3b402b874b0312 0x16342e186330c22) (w 0x1b4409b8745075a 0x120424186c9049a 0x29e0e680a7090a 0x1844126c0570ee5))) (q (q (w 0x1db23a2c58d0762 0x1d2e103820d006e 0xfb424d476d8b1a 0x179c24186ce8eef) (w 0x1e0608d820c8ef3 0xdb2351c0430d45 0x18443b6819700ba 0x17923b6c4890d92)) (q (w 0xc5c3ad478387c6 0x1b2402a805b0d7a 0x17d436685a70586 0x162418b875c8f0b) (w 0x1d7637c85a300b6 0x119c36587630a89 0x16042db85b50026 0x18402e85b30b56)))) (q (q (q (w 0x120c24487690eba 0x1e141d786d10df2 0x1a8e26e86a30f0f 0x1a8c07684dd0f0d) (w 0x115c19a81b28d47 0x1d123c3c4eb09c6 0x1843c387898312 0x188431d861108ce)) (q (w 0x123424086390d92 0x1a8c31e8633090e 0x183c030824c8f17 0x1e361d683af0b16) (w 0x16b429a86750bbd 0x17ec030805107c6 0x137424686150b1e 0x1a723c7c3af09d6))) (q (q (w 0x154405e86cf0382 0x18bc1d6877506ba 0x1e3c31284810c5a 0x1a8c3c583ad0efe) (w 0x119c240862c8d3b 0x1dd63bf862f0c4a 0x123432984670ca9 0x1dfc34e87750906)) (q (w 0x1a76351878b075a 0xf8c29386750b71 0x160c2df86b100a2 0x13ac26e84910b7a) (w 0x1e32351c3af0d3a 0xf1c3bfc4550312 0x18b4315862508ce 0x1704242848b091e)))))) (q (q (q (q (q (w 0xeb435186270c5e 0xf82351c69d09c6 0x62419981cb01d6 0x139c271845508a6) (w 0x1af41f0c08f0667 0xf1c308805700ba 0x18cc364862108ce 0x123c248863b0c72)) (q (w 0x18d42e184850916 0x29c34e86a30c7a 0x9360c9824c8d3b 0x113c1e383e10925) (w 0x17435e86210c6a 0xf6c364861100ae 0x74c2a943e1892a 0x1b8c2e186a3817a))) (q (q (w 0x12541f086390916 0x4dc3c4862087c3 0x11543c4c6c90da2 0x18ec23f8639078e) (w 0xf8631a84e307c2 0x6dc271833508b1 0x1e242e180ed066b 0xf1c233863b090a)) (q (w 0x1b44310863509d6 0x1a8c31d44558d92 0x11fc3c5c6e30b86 0x1a8c371478f8916) (w 0xf82351c1af0c76 0xf863c7863908aa 0x18cc24784810f15 0x120c3c543e187c2)))) (q (q (q (w 0x29c31e83e10922 0x17b43ae43e18d3a 0x2dc3b7854e88ab 0x1b2c2a4475d817a) (w 0x443ae85d70bba 0xf8c05e85428ebb 0x1dbe3b485890d76 0x15c3c5c0bd0a9d)) (q (w 0x1d763ae876f0dea 0x1d7402e878b0bad 0x74c0e883e1075e 0x12541ed84930d3a) (w 0x17a23aec44f035e 0x18342cc862f07c6 0xf8c2ef45998c3e 0x12342c785fb0c2a))) (q (q (w 0x1e2e05e85508edf 0x1d743b7878f8dba 0x1a7424a81d103a6 0x6bc1f083ad075e) (w 0x194c246862c8ebb 0x120424186248edf 0x138c3bf476f8ede 0xeb43ae876f078e)) (q (w 0x18241f1477f87c2 0x1dfc241861d0b2e 0x1dfe3ae83e1075e 0x17402b86cb0025) (w 0x18742cb86090abe 0x4fa3c8c62d0c92 0x3b4297879382ae 0x120c30786d100a2))))) (q (q (q (q (w 0x1dfc3bc81cf0f22 0x13ac273875d0ede 0xeb41d7869d0086 0x7442f0475d87c2) (w 0x120c1f1877f8cb6 0x17fc2c886270c2e 0x119c0e885988f2b 0x73c1f187788b33)) (q (w 0x1e4430e85970c12 0x16662cc862d0b32 0x86407483fb0ef9 0x93c314878d033e) (w 0x139c09f815502b6 0x188c02180a709d6 0x14429786d10b16 0xeb424183af0c1e))) (q (q (w 0x1e4c3bc479787c2 0x144076852f0f2e 0x120c3b7860f0da2 0x139c3ae8599092a) (w 0xeb43ca804309d6 0x166634e83e1075e 0x1d7623f84830c55 0x1d7433284890c59)) (q (w 0x186c30287828ef3 0x74c3c784890b2a 0x16643ae877903a2 0xeb41d7869d035e) (w 0x122c315459987c2 0x12242e647838b82 0x151a3c1c7830922 0x4c2dc81d50d96)))) (q (q (q (w 0x173c02e805707c6 0x16f42e285830b7e 0x1aba1f1c4910906 0x18402e8057049a) (w 0xf8c2c5860f0b82 0xf841d783ad0b32 0xa5438b43e18d3a 0xb7416c848f07c7)) (q (w 0x400482af0132 0x24c04780128b33 0x13743ba84c28d3b 0x4923c7c62f09c6) (w 0x83c1278209024e 0x49c12747938b16 0x1e5e09287958432 0x13ac1068189036d))) (q (q (w 0x3b43cb85c100f6 0x29c09b87930f1e 0x2dc2b8862f0726 0x166434e85c10c42) (w 0x2c4364860f017a 0x1e3e3b4858b07c2 0x544010810d0201 0x10443148175088e)) (q (w 0x10e23c9c58b081e 0x5540ba862905ce 0x13123ccc4e709ba 0x1e4c3cc824f041e) (w 0x1e4e27184dd07b6 0x1dbc3b1c1d30ec5 0x1e3c2d287930eea 0x30434e852f0b82)))))))) (q (q (q (q (q (q (q (w 0x29c26e80b10b32 0x1544364860f0c4e 0xe4c3b4858b017a 0x18bc1f080b70ae2) (w 0x119c26147758c42 0x1e4e2cc80b08f1f 0x3a4086874d0989 0x53c1278129042e)) (q (w 0x163427184dd02a2 0x13123a6c6350c62 0x5d431b87998822 0x18d427184dd0e9a) (w 0xeac18d83868e9b 0xb7416d82ab0e6e 0x63c0c886bd0046 0x144410380b10f26))) (q (q (w 0x83c12780c102ea 0x163405e80b70c62 0x8c16d479b8ed2 0xc6c35e87370f3b) (w 0x2c41c3818f0322 0x2f43c98217040e 0x142e28580b08f3f 0x5440ba879f0a21)) (q (w 0x18c405880210182 0x163405e87930d7a 0x1e6c3a6838d0a16 0x18443b4863d014e) (w 0xf843648775075a 0x83423081988a23 0x2c41c3869d042e 0x1e4c28585110f2e)))) (q (q (q (w 0x18443b4858d017a 0x29c12783e10d92 0x2c23a6c775075a 0x92c104479b8126) (w 0x14443cb874d0f3f 0x1b2430880bd0f26 0x1dd41d6858d07c2 0x1e3c31c474d814e)) (q (w 0x1374242848b0c76 0x6d23d0c3ad09c6 0x74c33e47a383a6 0x11fc243863b0c66) (w 0x85c05880710332 0x1e842e1807d041a 0xe343cf824f041e 0x1e4c28887970e9a))) (q (q (w 0x18f430880bd0aa6 0x13ac3ba83ad0b1a 0x144636483e1014e 0x1ec27581cf0369) (w 0xf8c16c467d8162 0x1d3615783e385ba 0x1dd603f80850d7a 0x1844058867d0aa6)) (q (w 0x170c1ed83310d92 0x73c39f43318d9e 0x55405887750aa6 0x1b3c1f083db0662) (w 0x170c36486110a22 0x19f6107823e8663 0x1b8c23387430f0d 0x121c24086390c76))))) (q (q (q (q (w 0x13742e183310c66 0x18f428886cf09d6 0x1e4c34e43318c42 0xf1c1998743810e) (w 0x18ec31c863308ce 0xcc4242848b091e 0x18f431a86210c22 0x1b241f080a70b1a)) (q (w 0x1b7411f40a78ed2 0xaec19083aa8663 0xabc16c838b0712 0x2cc042807f0d5e) (w 0x6240d943338162 0x1e1e2c584eb0ee6 0x1ec27580eb0369 0x1e960aa82428f43))) (q (q (w 0x73c3c387a102a2 0x170419985510f26 0x183c058807b0e86 0x1b3c05383ad0b16) (w 0x137436487690a22 0x54a053c3e109d6 0x157a199c0cd019e 0x1032288c1cf03a2)) (q (w 0x3441064787878e 0x19ec3d4c0cf0f4f 0x166c0e8859c8f57 0x29c1f087aa8f5b) (w 0x7042b747ab8ed2 0x70623383af0bae 0x1ebe31c83af0c35 0x1ec62e183af0b7d)))) (q (q (q (w 0x1ece31d83af0c39 0x1ed630f83af0c79 0x7042ed86e30ae5 0x1ecc24884eb09ba) (w 0x70624487af0906 0xac42b9c03b0411 0xe1c1c580ab0746 0x7060e080b1069e)) (q (w 0x13741d787630a9d 0xec1c546e388ce 0x2441a786bd0ec7 0x62410680b1012a) (w 0x70405e86e30e92 0x1ebc3d887b30f6a 0x12441f087690f56 0x29c244848d0906))) (q (q (w 0x81c10784c2814f 0xe343b384e309ba 0x6d20e0c4e3070e 0x74c24e43e181da) (w 0x1d261c984c28dc7 0x5023b3c2f104e5 0x73c2a8414181da 0xa7c18347ab8d9e)) (q (w 0x183a3d7c4470892 0x90a3dac611075a 0x7443a347b783a2 0x1eee07681b08f73) (w 0x17023dec02502a1 0x18223dfc4850906 0x10e23e0c5d503a2 0x123c1e547c3881e)))))) (q (q (q (q (q (w 0xe7436f43cb8916 0x1f161a5838a8dbf 0x17b23e3c34f0161 0x1ed23e4c5f5075e) (w 0x139c0a047b58d92 0xeb435e414189d6 0x1f2e1a880230d5e 0x1f3607184790d51)) (q (w 0x4fa3e7c32908f1 0x20c1a947d181da 0x492041c01106c6 0x8840cc43638f9a) (w 0xd8a3e6c74b0412 0x1f4e1c38209073a 0x1f5626a81ab099d 0x1f5e0968131029d))) (q (q (w 0x1f66094812f029d 0x53a3ebc7d709aa 0x1f7608087db820e 0x54c08380210201) (w 0xd4405847df829e 0x1f8e20784068fc3 0x12442c1867b0f61 0x168c0e983e08b07)) (q (w 0x19ec3d986150a9e 0x1ec24184eb075e 0xec3ef85830112 0x2c404a80910026) (w 0x6ca1f0c491091a 0xec1f083370d46 0x1ec24184eb0026 0x160c05880950122)))) (q (q (q (w 0xd3c1c543e18f52 0xf861f085838162 0xf8412d82dd0f91 0x74c3c543e18fc2) (w 0xe2233dc1af0dba 0x29c311878b8dbe 0xb7416c829504b2 0x1e2a3d4c3e10f6a)) (q (w 0xa543d483ad0c62 0x29c16e82d904b2 0x1e1a3d4c3e10f6a 0x2c23d9c4e709c6) (w 0x1ed4157850b0f96 0x10623e4c7a907c2 0x1dcc26782f10fae 0xc44230845b04e6))) (q (q (w 0xaac12d80a7070e 0x18c42c687a9055e 0x1ed41d687c905b6 0xbe406447d787c2) (w 0x1ad4112821d0832 0xc6c19184d3099e 0x12e40588387010a 0xc6a35ac50b0c62)) (q (w 0x77412747e18646 0xb6c3eb86b48fcb 0x29c28580130f92 0x1ea415782ab04b6) (w 0xeb42c683e10f6a 0x121c1e484628d6b 0x1f5e17882da8f93 0x1c409687cb0832))))) (q (q (q (q (w 0xaac26682070412 0x18c436f87b5055e 0x2c4053825b075a 0x1f9e1f087a90d6a) (w 0xb6c3f4c2f30191 0x1c401e87cb010a 0x18c436f86c90402 0x874058825b075a)) (q (w 0xabc15582250082 0x1ad41d287b50f52 0xfaa01ec3e1014e 0xbcc064877501e6) (w 0x1aa3bac2cd053e 0xa6c03f80c902de 0xf343ba82db0f96 0x3a401e87730f92))) (q (q (w 0x894110821d0082 0x1ed415782ab09a2 0x1b7c1d283830b1a 0x29c12d83ad0c62) (w 0xf843d486b50162 0x68c0cc403d8fce 0x132c103845d00e2 0x1ad40588743007a)) (q (w 0x1ed405383ad0b1a 0xf63d4825b07c2 0x54435ac4410831 0x38c0d1812509a2) (w 0x1de433d81b28eeb 0x1dd40cc844f08fe 0x4c3e5802105b6 0x81c104818900e2)))) (q (q (q (w 0xabc15580a709d6 0x1d0c2e0807b0c46 0x1ea412d858b0162 0x1dd61f0803d0f6a) (w 0xe1c06482f30dbd 0x1f2c230808505b6 0xabc03881990026 0x162c05887430c46)) (q (w 0x1ed43d4825b007a 0x874113822107c2 0x4a3e4c0a70eea 0x5423e5c08500fe) (w 0x1eac06487a102de 0x14243e487730f96 0x8941108227043a 0x2c43a185c10eea))) (q (q (w 0x1ea4157825b014e 0xf8401e858b0f6a 0xf863a98386807b 0xe1c3a9c0750f19) (w 0x42c1f54775807a 0x42e39a83f50062 0x18a41dec2e70779 0xe7436f837d0216)) (q (w 0x29c26e8775071a 0x26c02b805d0026 0xf43da80510a5e 0xf34310835d0902) (w 0x162c2f88623090e 0x1e2a3bac76f0c4a 0x18943ba82d304fa 0xf43da8623014e))))))) (q (q (q (q (q (q (w 0x1d4c1c547758be2 0x15c2c5805d0026 0xf43da86210be2 0x139c271840c8b17) (w 0x1e3610e80c88ea7 0x29c08d8209044e 0x1e8601e87b500a2 0x10c1e381410f05)) (q (w 0xf431386c90da2 0x1d4c04d87a10eea 0x26c2c582a90f42 0x139c09e458b8c4e) (w 0x1b3c0ab804309d6 0x14bc36486d1017a 0x154401e87b500a2 0x83c12047538b16))) (q (q (w 0x1d4c08d82090eeb 0x154405e86cf02ae 0x1ed4028852f0b16 0x13ac26e86c90da2) (w 0x144064458b807a 0x1854365821d0d93 0x18fc1d78209044e 0x123401e80a70c66)) (q (w 0x1ee42ee47538022 0x26c36587910a66 0x120c01e80510192 0x1d6c2c583af0022) (w 0x8241138075043a 0x2409b80a70ee6 0x6c204dc011001e 0x3b404d83370d46)))) (q (q (q (w 0x162c3a9848309d6 0x89c365878c8137 0x17143d880510412 0xf405380110136) (w 0x1f3204dc58b0922 0xf405384890922 0x4dc04d83378f4e 0x193204dc11b0b16)) (q (w 0xf402185c90282 0x5023a9c48d0922 0x50601e809b0086 0x5540ad844b0c9d) (w 0x14d436f82a3027a 0x29c27584e70c7e 0x1e0a29ac03d0086 0x123429a81410f66))) (q (q (w 0xb3c02882a90136 0xad415882d306a6 0xf40048011070e 0x162c18b80910716) (w 0x26e04d858b0ea6 0x6620a0c32b09a9 0xdc092874b01c6 0xcdc2448491019e)) (q (w 0x162c04d8137007a 0x16c43f184448137 0xd741a982a3077a 0xb3c169838d0dbe) (w 0xe2c1c385450552 0x1dc418b83c70d96 0x1c7c2d785ab0a4a 0x16842d985b50b5a))))) (q (q (q (q (w 0x17403080510b02 0x1e141d784550df2 0x120c24684890136 0x139c27184dd0b16) (w 0x124a04dc03d014e 0xf6c1d681370eda 0xf419786d1035e 0xcd219bc09b0762)) (q (w 0x11fc3c48639078e 0x1b4427580ed066e 0x18d41d8803d065e 0x170a19ac09b075a) (w 0x4c09b8335049a 0x16343da805700ba 0xcbc36883ad0bea 0xcd604d83b1007a))) (q (q (w 0x83c10e823f0d9d 0x13743a280750fa6 0x4dc31880a709d6 0x1a8c24383b10da2) (w 0x1742c680130902 0xf43da80570bea 0x18cc24785c3065e 0xf604d83ad066a)) (q (w 0x1afa04dc07d0365 0xbd41e240a7872a 0x174030871e866b 0x11561f6849e866f) (w 0x1f8406f84cf045d 0xbd435a8387030e 0xb7416d82ab0782 0x14d63b480030046)))) (q (q (q (w 0x1d640d584b10925 0x9cc117829904fa 0xe541cc839705b6 0x26428583bf0782) (w 0x90c2ee82070a6a 0x54c0a88155024e 0x2e406284eb09ba 0x1da4058803d0186)) (q (w 0xb641e083888a6b 0x83406787728b03 0x2c42cc85350b17 0x13ac26e867e8a6b) (w 0x166610e84d28b1b 0x19fe10e847109a5 0xa6e14d82990231 0x14e2351c0610b39))) (q (q (w 0x127a35fc5b102ae 0x19ac35f46cb86b6 0x16143a185b88d7f 0x8240a881248da3) (w 0x37c071819f030e 0x14d405880710332 0x175c3c985850186 0xf405f80c50762)) (q (w 0x46c2054535865e 0x1c4355820d0822 0xecc27384e30a16 0x1e023a2c0b1007a) (w 0xf1c06f840d0332 0x120425885df0802 0x138c0e681d30bce 0x17942c285dd09ce)))))) (q (q (q (q (q (w 0xe1c18883230a6a 0xbbc1e183c10daa 0x1aec010802305b6 0x1d0c15485e10e8a) (w 0x10c405885810da2 0x1e4c2a485850baa 0x2fc06283b10bae 0x126a200c32f007a)) (q (w 0xb5229ac4d308ca 0xe541cb827305de 0x1b3c2ee85d50712 0x16062ec83b10bae) (w 0x103c20884450bc5 0xd6c34085e28da3 0x17942f3877d08ce 0xc6424280dd020e))) (q (q (w 0x18437a810301fe 0xeb4355838b09ba 0x9f42ef82990732 0xe5c13980bf0a92) (w 0x16040128389072a 0x175c2ee85d50b0a 0xb6436785d90762 0xe541cb827305de)) (q (w 0xec42eb86cf0712 0x16062ee85d50bb2 0x179a3a1c66b027d 0x84058474583a6) (w 0x37c11782068e97 0xb6c1f4810101ba 0x2e41c383990782 0x2c4039808f00e2)))) (q (q (q (w 0x16142ea874b0026 0x175c2c082af0d9e 0x178a3a9c5d90762 0xf94083844b0e86) (w 0x13ac273810301fa 0x18402180eb0b0a 0xb3c351805100ba 0x17641d885d70ea6)) (q (w 0x1842c2824d0b02 0x175c3a9805d0dea 0x1d2a2c0c5d90762 0xaac13946a380ba) (w 0x1aea3a1c35f06ca 0x12442c04753855e 0x1db618a838a8eb7 0xe2a3c0c4110871))) (q (q (w 0xb7237bc0b10dee 0xbbc36a47858506 0x9ca36ac5d70baa 0xfbc24d4789872e) (w 0xb623c8c1d30f1b 0x9ec16a47a180c2 0x175c02e86f48f4f 0x1ea602a87c68deb)) (q (w 0x1aec3d4848d0205 0xe2c18b875b0b0a 0x742c147a98b02 0x2c23d4c5810f52) (w 0x53c01d87ab8ee2 0x1ea42c085850baa 0xa0c0818101020e 0x943ad85810b0a))))) (q (q (q (q (w 0x1ece3ee81028f63 0xa041398395070d 0x1dc401d82ad0f66 0xebc2ed80b1069a) (w 0x17742ea87b10bae 0x1ea43ad85810b0a 0x99c1584281804a 0x9401c82d30516)) (q (w 0x16042ea8281091a 0x12342c042818f52 0xd4c1df83868f63 0x175c1d785db062e) (w 0x1ec4081877100c2 0x16142ea80390026 0xa043d4875b0b02 0x40c3d585808207))) (q (q (w 0x1eca140c5d50b0a 0x1ea4140803b091a 0x16142c0875b0206 0xa0607181868207) (w 0x40e081801d0e95 0x111422481130805 0xd7c1b282728b03 0x1d6e1ba82728e97)) (q (w 0xd4a3d4c46708a5 0x42c2f147ab8e96 0x102c1e384110bbe 0xaa427384e3081a) (w 0x42e02e805105a6 0x4cc22487990bc5 0x824107822f025e 0x17941e6810b0236)))) (q (q (q (w 0x2fc3b9869f031e 0xe42c284e309ba 0xe6c1c685e1059e 0x9cc1cc83b30d56) (w 0x1bd402e8061072a 0x2c42ea85dd0556 0x177a085c3bf0586 0x9cc15183eb0f0e)) (q (w 0x1a5c18985e5079a 0x161427384e3070e 0xb4c01c82a90206 0xb0c37a805d0bc2) (w 0x17542ee82ab078a 0x40e05882cf0216 0x46c1068075070d 0xb0c08586f50206))) (q (q (w 0x7fa081c03d0162 0xad41c3410b81ba 0x111420784be8d2f 0x74c24d83ef0bc6) (w 0xe34355854908ce 0xe1c14a8299017e 0x13741a5801f0516 0x176c05885d509c6)) (q (w 0x179424885b9075e 0x177c24185e70912 0x175c1d885d9091a 0xe0c3d5434b8206) (w 0x1dce1c384bf856a 0x9cc17f86710bc5 0xb7c159806700b6 0xc3c18b83c50d76))))))))) (q (q (q (q (q (q (q (q (w 0xd2c25f87730686 0x120c24685e70bbe 0xebc1d885db0bb2 0x2c401c81030bae) (w 0x17742ea84e709ba 0x1eaa081c38900cf 0x17742ea86d50642 0xb54081803d0576)) (q (w 0x17821a5c0670bae 0x177c2338453078e 0x120c24685e50bce 0xe5c3d5830d062a) (w 0xd2c1d785db0d56 0x40c2ee85d509c6 0xe5436a82d48697 0x176436783b10bae))) (q (q (w 0xd2e03381030696 0x17623b9c3950f11 0xd2c03383b10f8a 0x178420885e28f57) (w 0x1cec262840f088a 0xe5c03a82730532 0x1bd4355838b072a 0x17742ea84e309ba)) (q (w 0x175c16c838d0766 0xe241a580670f56 0xaec37447ab80ce 0x17543d582950206) (w 0x1bda081c34b0bba 0xebc2eb8067050a 0x40c367834b0bb6 0x16142ea877080cf)))) (q (q (q (w 0xa161f683de8207 0x7021a5c3ef086d 0x19c1a786ab08ce 0x120c2f3803d0766) (w 0x179424685df078e 0xd3c2f083870912 0x1b4426241c180ce 0xa6400980710e76)) (q (w 0x137405782db0046 0x19c15785e109c6 0xeb4355838d0b0a 0xaac1ca82730daa) (w 0x17742ea83b10bae 0x7042ec83870d9e 0xbd420085e287bf 0x8c37a86cf05b6))) (q (q (w 0x1f2c1ef80730132 0xec42eb82af0d3a 0x7042ea85850bb2 0x10061c483df80ce) (w 0x19c03986f505b1 0x1b3c20083950daa 0x7042ec83b10bae 0x19e1ef838b07be)) (q (w 0xb720e0c2ef0da5 0xbd416a43df80c2 0x15342a180128803 0x132c0d5847c886f) (w 0x35e06b801288fb 0x4fa2a1c2ff04e5 0x1616297813f82b6 0x1a7631183b10c25))))) (q (q (q (q (w 0x1b3e2c483b10d5d 0x822368c1950419 0xca426746d38432 0x17c41d885ec8653) (w 0x14bc1d8852c8deb 0x168c1d885a48def 0x18a41d886188e77 0x1eae23584ce8ee3)) (q (w 0x1ec62cd81cf0a89 0x8ba14dc29b0519 0xf223d9c4cb0356 0xb413943c987a6) (w 0x14042f4402d81c2 0x136411f47b589e6 0xe6426947b989ca 0x11440c580d48f8b))) (q (q (w 0x1a5c1c5418b8336 0x1a5e27984ec88a3 0x11e239cc4f50e71 0x8fa3e4c1a308be) (w 0xafc20d47cb89f6 0x1f3627f84ec8837 0x9ca3e9c17d088d 0x1d6a1b8c37706e2)) (q (w 0xbec2a1475b86de 0x1114098841a8a87 0xd7424f47dd8896 0x54a3f3c3ef0fc7) (w 0x75424f47db8fb6 0x1fb602882da8fd7 0xcfa3f7c2e10869 0x1ec19f47f180fa)))) (q (q (q (w 0x1fd61ae83b68fe7 0xeea3fbc3ed07b9 0xe341db47f985c6 0x1ff608380fe8ff7) (w 0xeda3ffc277067d 0x1a042d848018726 0x20161f783dc9007 0x262403c0570161)) (q (w 0x202e0588809817e 0xb52401c8030b59 0x126a406c2d9003e 0xd6c371480f839a) (w 0x20460be824e8dc7 0xa3616a880d0519 0x1672406c3670789 0x13f43f74813818a))) (q (q (w 0x205613b83388fdf 0x205e15f82bd0789 0x151240cc731076d 0x166c3d681d3018e) (w 0x169c36087aa9037 0x16ac27884fd0b6e 0x144c130481d8b42 0x144e0ea823e84c3)) (q (w 0x12661f784f70931 0xf723fbc7f70889 0xe9c267481f84ee 0xb12410c46d074f) (w 0x81a411c3850552 0x1b0426748258436 0x20a61f98444904f 0x90a415c1d50f95)))))) (q (q (q (q (q (w 0x13dc2da482d839e 0x34c1e4481d903a 0x3f606680fc8793 0x11ea23cc3d908f1) (w 0x34c1e6447b87b2 0xa3e12c828e879b 0x662144c2590511 0x33c092419981a2)) (q (w 0xc6e12e831a824b 0xa2a080c0cd0201 0xf6423b428b84b2 0x10661eb841888ef) (w 0x1012158c25b0561 0xf54201440587aa 0x1afe11c86be8807 0x1f8219bc057066d))) (q (q (w 0xf643e747e184ba 0x34e06983ca8f9f 0x11f21e5c3d90f91 0xf44234447d8656) (w 0x9e6129827888d3 0x1cd21e7c3cf07e1 0xf5c35a43f184fa 0x1cd627e86948d6b)) (q (w 0x18b20f4c6eb03d1 0x33c3cb467b8cf6 0xcce19987de8dd7 0x1a023c9c0570f25) (w 0x96414d468189f6 0x62e1e8818a8537 0xcfa338c41f0ce1 0x14041db4797875a)))) (q (q (q (w 0x12fe12d84be8f93 0x1a9a3efc3af0775 0x13d438d46a784b2 0xd8e0678362905f) (w 0x1f9a126c00f0499 0xd643f847e789f2 0xef627e83bc8fe3 0x8da06ac50701a9)) (q (w 0x147428a42378a1e 0x8de28e82368a0f 0x4a130c51704c1 0x36c00940cd819a) (w 0x33e067801281b7 0x4a068c0d10025 0x163c00940d981b2 0x14562ca80128a1f))) (q (q (w 0x4a28bc5930025 0x165c009451d8ac6 0x163e2c880128ac7 0x3a2009c5230025) (w 0x2c0744005800a 0x3e00780e88017 0xf22074c58701d1 0xf4c1e6452384be)) (q (w 0x34e12f80d2879b 0x11f21e5c3230795 0x17dc074447d87b2 0x161e15e86b481d3) (w 0x1452287c5fb0a1d 0x180c28b45158c0a 0x14762b6851c8a2f 0x163a2b1c6090ac5))))) (q (q (q (q (w 0x14ac009456d8bfe 0x62e065818a8027 0x932295c4f70ce1 0x1a0c409424d80c2) (w 0x104441385b68b1f 0x16841f78435081e 0x10d62d784250b56 0x112a2c8c42509d9)) (q (w 0x1dec09880dd0806 0x16c22cac5810b27 0x140684435886a 0xbec21a45978016) (w 0xafc224443585be 0x1ad6004858a8ce3 0xdfa413c2ad0711 0x20ce1e28831817e))) (q (q (w 0xcf241ac21d0f89 0x6542cd883780fa 0xbec40e85b09073 0xaac146481d857a) (w 0x20f618883869077 0x16842d58273072a 0x21062098580907f 0x13bc27b85b70b62)) (q (w 0x11fc2da85ab103a 0x116c21a481d907e 0x11fc2da82b3070a 0x20741cb8833072e) (w 0x122423f883f04da 0x1cbc27644358b5a 0x20fe21384ec903b 0x111422581310ef5)))) (q (q (q (w 0x211609984189087 0x20fc2d7484789a6 0x212e33586849093 0x1312426c0370249) (w 0x84412044c58422 0x1e963d28448909f 0x2c00780050e3d 0x214e1f987dc90a3)) (q (w 0xcda42ac21d09a9 0x13fc40948578632 0x10d6243843490b3 0x214242dc3c708a5) (w 0x21762d581eb03e2 0xb6a42fc425103d 0x218601c80010e2e 0x1ba62d085ab0dd1))) (q (q (w 0x218e049808f0e3d 0x200a432c32309a5 0xd6c2c78467091e 0x133a401c0bf0a8a) (w 0x200c2db87c5108a 0x12442d283870646 0x9cc21a85b30b1e 0x200e37485a10b56)) (q (w 0x16d224cc4670931 0xc3419c48039006 0xd6c13b8823108b 0xb7c2a284910b4a) (w 0xcd41e285a3017e 0x163c24785ad09d2 0x219e1e384069047 0x208c434c31f070d))))))) (q (q (q (q (q (q (w 0x16842d582731006 0x2072401c5b50dd2 0x16cc411c5af096e 0x13b2436c43510d7) (w 0x21c62d7886f896e 0x21b2439c04305b9 0x12dc41f486d9006 0x10d441fc5b30b5e)) (q (w 0x21b437483350b46 0x19f43e248039006 0x9cc434880290db 0x200e37485a10b56) (w 0x16c443ac1d50b19 0xcd42a2859d0a4a 0x1cec05f80c50186 0x130243bc387061e))) (q (q (w 0x21a443b44c18822 0x16842d582731006 0x16da401c5b50dd2 0x12142c7487788ce) (w 0x211c267458f9006 0x133a43cc471108f 0x1ec43dc487b88e2 0x19fc269859d041e)) (q (w 0x13b425985b708e2 0x16b42d1842b017e 0x16da33fc4850902 0xcd4339871b10f2) (w 0x16cc2c784810cfe 0x200c1b786e9086a 0x163e2d085ab04e6 0x163233fc4830e75)))) (q (q (q (w 0x15142ce87b1839e 0x12142cd80bf018a 0xcd417b85b10a4a 0xdbc2c783c50cfe) (w 0x168413986e91006 0x6ac23c458f8b56 0x214233fc4cf09aa 0xb8c1da46e98b56)) (q (w 0xca61938328876b 0xa5422248038cfe 0xa7c22348518532 0x604225487d8892) (w 0x21fe15b82b08303 0x1d92440c7310775 0x68c23c476588ce 0x221617083ba9107))) (q (q (w 0x221e10682250249 0x81a444c21d0411 0xac222fc4d308be 0x121c41f488b8076) (w 0x223e25a85ae911b 0x1cc4448c7fb070d 0x22342d68277108a 0x662422c7310b4a)) (q (w 0x834104888d833e 0x2114244883e9127 0x22561518842908b 0xc6c44bc0750d69) (w 0x16dc44788489133 0xbfc17d858e9093 0xfd4421489b878a 0x104c411489d84ce))))) (q (q (q (q (w 0x9b42d988490cfe 0x208e42285a70b1e 0x2444fc2b10711 0xb0c450c3870636) (w 0x228e411826904ce 0x16c421088710b65 0x208c45183651136 0x21241cc88450b4e)) (q (w 0x127a411c8450b4e 0xc3441c4871839a 0xe24445820c9073 0x16942a283871072) (w 0x226c1aa836506ee 0x208c21a82670586 0x206a41cc8450b4e 0x167433582430916))) (q (q (w 0x16d41e28301018a 0x21142d38823086a 0x1672180c8390b62 0x151406180c51096) (w 0x20e42d8830106ee 0x169c41184350b6a 0x1afc1214301908a 0x21241cc830086ef)) (q (w 0xee2180c8450b4e 0xe7c139466b8726 0xb841dc439f8746 0x114c25e84068747) (w 0xe1c1c4830d0552 0x206e20984ce897b 0x9ca411c3f904e5 0x9ca1b0c36b06c2)))) (q (q (q (w 0x19b21b5c37906e6 0x134a1b9c3270576 0x22821bcc4730442 0x6ac23d466d8906) (w 0x20e623986e888f7 0x2116134826d0b1d 0x7d42a2807d0b35 0x4cc269484983ca)) (q (w 0x222e15d82729097 0x1eaa44dc41509a1 0xc4436f82730826 0xc0423f883e8f57) (w 0x20fe10c824e8603 0x1592451c3990789 0xfcc2d648a5816e 0x229e2d784250e5e))) (q (q (w 0x22a616a82970519 0x11a2455c2b7099d 0x11a622984590336 0x1412456c47104e5) (w 0xd6441b416182c2 0x20de43c82728a0b 0x21e636f887b04e5 0x164243dc2e70771)) (q (w 0x16b42d788af896e 0x22ce2d984811163 0xcf419c801504f1 0x9e61e584d6802b) (w 0x16b21e5c4670de5 0x8a437446f38b22 0x87410248b58456 0x16cc24688b0916f)))))) (q (q (q (q (q (w 0x22ee45a84d29173 0x169c45988b91031 0x22e618c838a9167 0x1d9a45ec2b70889) (w 0xfe4421476785d6 0x1e9a45fc27305e2 0x12d42c847a785e2 0xadc2c948c18b5e)) (q (w 0x230e45e88428b27 0x8322c0c5930b01 0x11fc40c4593832e 0x20662d388b30912) (w 0x1c6a453c8a709d9 0x16dc2d9871b8e5e 0x231618983869167 0x9cc19b82f10e0d))) (q (q (w 0x1684459830f062e 0xe2415583870b56 0x206418085a3071a 0x2c435a83368e0f) (w 0xcf422b807b0312 0x12cc24085b508ce 0xe1c18687070b4a 0x16cc18085a3071a)) (q (w 0x12f222bc5b71032 0x16bc25983c7084a 0x1cc225ec819071a 0x16b422b86b58902) (w 0x16dc2d98707097a 0x16b222bc4870b4e 0x115e2db84571182 0x5225ec47f0e61)))) (q (q (q (w 0x19fa00ac50d0a0e 0xe1a283c26d0826 0x20641c6850d861a 0xe441c780148e0f) (w 0x2cc13985650522 0xe1c2a283370626 0x16a42d585a10a0a 0x562d1838d0b3e)) (q (w 0x166a07ec10701f9 0xb54155848f002a 0xf6c40c85a705b6 0x12342d283010b46) (w 0x12342d2868d0e0e 0x1ad42d386910e0e 0x16cc45885a7091a 0xa461368418802b))) (q (q (w 0x1492346c4890029 0x49410646918e6a 0xe1c2308389055e 0x134c09983010b46) (w 0x5440c838d099e 0x1bac45b46b588ae 0x1c6424e81cd0f5a 0xe34245845b08ba)) (q (w 0x119418085a31032 0x5435a846b0b6a 0x5434684bd08ae 0x1c6c2db40158b4e) (w 0x70444a858e88af 0x12f62d085ab108a 0x12f4346c3970d89 0xc042d1801508ae))))) (q (q (q (q (w 0x16bc44e86f2897b 0xe5c2c784570d6b 0x21140e084bd078a 0x16ac18085a3002a) (w 0x115e2db84b30b42 0x16cc21a86b51039 0x16ac42281c108ae 0x5418085a30b42)) (q (w 0xe2222bc5b7111e 0x1ad63ad84bd872e 0x1d6c20988a70889 0x16842d588450382) (w 0xc042d1801508ae 0x10941f585ac8dd7 0x3140c184ed020e 0xa5c39682db00ca))) (q (q (w 0x19fc2c784150546 0x12dc43586eb0d8e 0x16bc1e285b3079a 0x21140e084570732) (w 0x168c00a85a10b56 0x215c1c340658602 0x19421a829705b6 0x70422b8399078a)) (q (w 0xc042d18015108a 0x22ea00ac5a10b56 0x134a032c3fb0956 0x5f437488b508e6) (w 0x194222844b082a 0x22d415f84d080cb 0xa8c1fd84ab04e6 0xc0619385ab0b42)))) (q (q (q (w 0x135426984131159 0x16841fc83fb116a 0x11cc25844578b56 0x10540be885d0dd2) (w 0x20e22c7c4450896 0x22d422484d102f2 0x10fc42e824e8dd7 0xfec45a86eb082a)) (q (w 0x1f4c45a458f8b1e 0xcac13946eb89aa 0x115c45a82bb09a2 0x168414f843d07f6) (w 0x11cc26844578b56 0x1f4c0bc88b50dd2 0x128c26746f3888e 0x131c42e84b08e0f))) (q (q (w 0x1c6e23784d28e33 0x134c25881f11169 0xed429247ad88ae 0x14042ce83550302) (w 0xe3418084fd0b62 0x16d4280859d00ca 0x16dc27e85b109f2 0x21a4139418189e6)) (q (w 0x1bcc3e9c413076b 0x60414e837308ae 0x16742da85b10b6e 0x140427c84fd09e6) (w 0x168c00a85ab0b42 0x206627a88128303 0x83440ec0750635 0x11340978125070e)))))))) (q (q (q (q (q (q (q (w 0x3142ce84ff0b62 0xab426a84cf0956 0xdbc21a8389056e 0x16841ba875b06ce) (w 0x20642db83990b56 0xab60c085a7002a 0x168421a87d31005 0x204a21ac3990b56)) (q (w 0x169c15685b509f6 0xe22156c0150302 0x16c2226c75b0566 0x11342da843509ee) (w 0x16dc1cc82ad053a 0x16840c085a71032 0x20ea0c0c0150b56 0xdd43ad83670902))) (q (q (w 0x16ac2d084f30b4e 0x16cc43385ac855b 0x10d6154847f0902 0xa5c22282d5081e) (w 0x1942d786df0602 0x140427e859d0b62 0x136c26c85ab0b42 0xe6436240658b6e)) (q (w 0x16dc03285a70eb6 0x542d585a1055a 0xba43ad40658302 0xc7c21a8384855b) (w 0x21e4139840f0b5e 0x13cc2d885b705d6 0xdcc15685a709fa 0x16ac2d08065053a)))) (q (q (q (w 0x60400a84db09b2 0x60640985a680cb 0xab62da84f909f6 0x16da032c01500ca) (w 0x16742da85b10b1e 0x140427c84fd09e6 0xe6440c85b68603 0x5418085a7078a)) (q (w 0x13d40c0443580ca 0x60600a85b709e6 0x11c437584130cd9 0x113622b87ad08d6) (w 0x113437984150e31 0x13f42ce85b108ae 0x19400a85a70a02 0x16c2226c181086a))) (q (q (w 0x115e226801510b2 0x69437488490681 0xe1c2588277061a 0x169420a843d0b5a) (w 0x120c43c84810f8a 0x150c17d82ff08e2 0x604226839908ae 0x168c03285ab0b42)) (q (w 0x60600a82ad086a 0x1b7c13984710f59 0x16c42db82eb05e2 0x13f427983010b3a) (w 0xab62d585a10a02 0x16dc27888bf0b61 0xf141cc8395072e 0xab42d385ab0b42))))) (q (q (q (q (w 0x13c441b85b68603 0xbbc17a83950b62 0x169c18082e90382 0xab62d585a1055a) (w 0x16c4180c3990669 0x13bc27b85a70b6e 0x60415685b509f2 0x111200ac01500ca)) (q (w 0x19620984cf0956 0xf2a0c0c13109a1 0x46c20442ad89be 0xfe15c803e886b) (w 0xeda226c87b0a49 0x304226445789be 0x169c2d8801509be 0x11341c988a4889b))) (q (q (w 0x332226c5a70b6e 0xe222c7c02100e6 0x109c2df466d8ff6 0x48c10446eb8b92) (w 0x1c661c987c88de7 0x173a3d6c7f90b85 0x10743c047d383aa 0xd641d683ba8f03)) (q (w 0x20660b282409027 0x9023ccc4b50f31 0xc341c5483982b2 0x67c10648458672) (w 0x1b6a42bc2091093 0x21662e2800f0016 0x172242ec2e30a4d 0x51c1f5486b884e)))) (q (q (q (w 0x171c243868b079a 0x1cb421484250b36 0x9a42e285bd0b92 0x21ac2df82970546) (w 0x740a380fc90d7 0x107443585ca81fb 0x5740b041478b92 0x10a435882da82bb)) (q (w 0x5862e484270b7e 0x135242cc00510b1 0x110c0a8486b844e 0x22560b5814e911f) (w 0x9a452c07f0161 0x1b6c07d8085014a 0x12041c04027914a 0xf7c157848d004e))) (q (q (w 0x171c214859b0d62 0x10742e582f5084a 0x109c2df814702c2 0xf9444740278b92) (w 0x1f6c0808152814b 0x223e0cf84d282c3 0x21a225ec4bd04e5 0x16f413988a7864e)) (q (w 0x12f2456c1470b8a 0x16f4456826d0556 0x1e2225ec1470b8a 0xaac1da4789864e) (w 0xe242de85c5028e 0x1b7c429837a915b 0x12f4456832706e6 0x172c0a385c50b7a)))))) (q (q (q (q (q (w 0x10942e38283083a 0x542013c0270b92 0x9c375414782ee 0xa0e03082da804f) (w 0x211402182a90595 0x9dc19f807b0162 0x1c5a165c02706aa 0x2c414b837b8046)) (q (w 0x8e42df86ff0506 0x13ac16544bd8d06 0x1a2c14e837a8597 0x16fc37f84bd0162) (w 0x17142de832f0596 0xb2e1ed88a70472 0x2c403080550561 0xd24228838b06f7))) (q (q (w 0xd543d643498686 0xac225ec04f0a4e 0xefc1bf838904ce 0x1ac402a84bd017e) (w 0x12f645380b100c2 0x1eb622882b10715 0x16c359884580e6 0xc6a429c06100aa)) (q (w 0xdf41df83870a16 0x120425e88530142 0x170416585c7090e 0x13ac26f88a70692) (w 0x124a050c6830466 0x1f7a165c3c908c6 0x644102434985c6 0xdf413483808793)))) (q (q (q (w 0xe060bb872c86fb 0x81a25ec5c510b1 0xfc42e34853832e 0xfc620e84250b96) (w 0x2166240848d0dc1 0xd741ac87bf0b9d 0x22b602981508f7f 0x1352458c3e90201)) (q (w 0x262459c12f0262 0x4021a8c02306a2 0x3cc0a648b5821a 0x230609784489177) (w 0x166c358804f10b9 0xb4c16782a690bb 0x1b7c1d0838b0562 0x9f413948c7870e))) (q (q (w 0x11e2464c6c704fb 0x8fa465c45b0646 0xe1a466c4eb09ba 0x103c20448cf8dbe) (w 0x234e0d1819891a3 0x235606e816b0e4d 0x2c246bc2b3060d 0x73c11f48d98122)) (q (w 0x4bc0cf822e91b7 0x54c0e1820c91bb 0x238604a86bc91bf 0x222a471c07101a1) (w 0xa541c583890642 0x239609188929117 0x13ac26e8511047d 0x33c066815291cf))))) (q (q (q (q (w 0x96412d83de91d3 0x23b60ba80c891d7 0x662206c2a90819 0x23be104820d042e) (w 0x23c62a88091086d 0x23ce19b87470025 0xb6247ac6dd0485 0x1e62445c2dd1116)) (q (w 0x56441648f78422 0x6640d184d091f3 0x23f60bc883e91f7 0x2a223dc4cb08f5) (w 0x56409e48ff8222 0x240e18d838a9203 0xe22482c0730161 0x23c3574907874a))) (q (q (w 0x221c10349098126 0xc6c1908388910f 0x2436157890b8716 0x243e00080090131) (w 0x1f5a488c2110f95 0xa6416d47d784fe 0x233a489c2f11086 0x1da4134839d10ca)) (q (w 0x1e8e03e87a290cb 0x90248ac05d0e81 0x138c42d491782ae 0x246e14b87169233) (w 0x24760e784eb0e71 0x1a1627584dd0d09 0x14b248fc3f90889 0xb9421d492185c2)))) (q (q (q (w 0x1a0c37e85b88877 0x248e27e88848dfb 0x1452492c4ff0cc5 0x249e323800b000a) (w 0x24a60b681670009 0x532495c4490b95 0x2c00280cf019a 0x822496c00f01d2)) (q (w 0xcac23c492f823a 0x126a498c4d509a2 0x3c35d493389be 0x4740918005126b) (w 0x137c3c649378bba 0x1400589348f1b 0x16c35d49358bba 0x1e3439385e29273))) (q (q (w 0x177424585e508ce 0x4cc09785e70bbe 0xe4c156478d926a 0x7340f1878c9277) (w 0x1dea3c6c0bd034a 0x24f6223844b057a 0x12e43c687570e9d 0x2c23a7c0bd034a)) (q (w 0x5323c6c05b010a 0x4a4097878d0202 0x79c0fa86fd126a 0x1d3e05e81a50e9e) (w 0x24fe37e89370411 0x13a420883ef0fdd 0x1fbc49e85e28fdf 0x54437f80bf0bb6))))))) (q (q (q (q (w 0x43c06e86fd0972 0x2f40fa85e7022e 0x81a3f7c0bd0bbe 0x1d3c3f7893f033a) (w 0x15449c47ef817a 0x47c02d80ce9273 0x47e0b5814d02a2 0x1fbc49fc1bd040d)) (q (w 0x1e34080474f8e9e 0x42405e81bf0dfa 0xd5c2ec41bf8e9e 0x1fbe03a838a8e9f) (w 0x1bfa4a0c2e30771 0xe4c4a080b1091e 0x27c2b485290bb6 0x137c05980bb017e))) (q (q (w 0x6fe0df80bd09d6 0x250e2ef82770bb1 0x6fe05e81bf0bc1 0x251608781090299) (w 0x1344195848b08f1 0x17a411281e709aa 0x76c0f18935037e 0x4b41044947817a)) (q (w 0x6fc2f48225128e 0x2f40ed81e3126a 0x2526171869a928f 0x54c0a8810f126d) (w 0x253611282089297 0x252c0848935126e 0x11ac0c0814e929f 0x24d40fb8937044a)))) (q (q (q (w 0x24e40fbc94b0212 0x1da0cbc19d032e 0x24e403f83190146 0x65c10381a503ee) (w 0x251c0df85e90dfa 0x1a6c2ec4197817a 0x80403b82e3062e 0x5342f380a30bb6)) (q (w 0x42403f80bf0a52 0x13c37f810f03ea 0x8944a789351272 0x17a427584df034a) (w 0x2f44a386fd037e 0x114403082b08147 0x1d44a781f78716 0x81c091819d0332))) (q (w 0x1bf40cb80a30412 0x2f40df85e9128e 0x5060a084788147 0x133a0cbc6a9025a) (w 0x1bf9096 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1026919682631073927),(5,1026919682631073931),(7,1026919682631073939),(9,657604719695413264),(10,95663820357678),(19,119309226336310),(22,7822338328240803946633),(30,1835103),(31,914325292021031050),(50,76473745654662473696542925),(51,12885680192),(65,68916704763853643288092819),(77,3210012722792375926809),(80,977381179060117558),(81,101715093749823),(82,8892380109248801398926),(83,8412728729037776216258),(102,873790146729820294),(103,873792345753075846),(104,873796743799586950),(105,15302680759),(106,14315123789751604543522),(107,873791246241448070),(108,873793445264703622),(109,873797843311214726),(116,107214464712872),(124,1040432130981970062),(126,100067437764751),(127,1035923583082487942),(128,1035927981128999046),(129,968379483135492160),(133,9150449853405299318936),(143,8892204438074592379026),(146,95669055742090),(159,34156212967058508257304590),(160,76473708779200820689731764),(163,1085463728604979342),(174,123616354697173141394046993),(176,8486322025257252274310),(192,1139544858761240749),(197,4538425991329451671570),(203,76473708765660331235451051),(204,1089971177462849682),(223,139104597278893),(224,8412728724089973891266),(244,869296444452053116),(251,115460466139274),(252,1116998273120780440),(254,1116994424628682904),(283,1751935443647512622),(294,113811735601295),(304,14942313105852063088706),(316,76473708738656327737770163),(318,69823878752919380542677186),(320,8855301946026721869968),(321,114363102445743),(322,1049399193229639718),(324,963883583378350214),(325,1035941177416278150),(326,69521130771167260737863874),(327,1035945575865442438),(328,131957301878956),(333,569517102945257209550647640198),(342,4612231017210392862780),(344,113263389532298),(357,614092012447011268418015248562),(374,8412670175645416308881),(384,1139543211977146575),(397,1089988771796639890),(404,139104060383445),(408,5030567478077582940749641472786492),(409,8486322025257252348046),(410,1085491220020134095),(411,113809252540462),(420,576514084523597841),(421,38690090848701209583083568),(424,896316391606640786),(432,9187505488733838868674),(433,626472622208469595058162983050),(437,9187505488733100589209),(438,8264798949191549976654),(440,8412728726838417309849),(441,1026942225639678146),(443,72541969292404120854446136),(444,139104932823221),(445,112163810566294),(446,1117015867454570648),(448,1085486820698218641),(463,1026942224498704541),(465,4722875442960161013839),(467,1139544861982859477),(474,8412706208840280506562),(478,508960090381549585),(484,133603280724138),(485,4722929499351238279228),(486,16242204866),(487,13282155690358707970088),(495,113813011087535),(496,990858996016373858),(497,8486466158039661658246),(504,534852666298860183353874538550),(512,1085491219147604166),(513,1117020816129196200),(514,1117024664621220008),(518,7489927593560938135594),(524,131957301805228),(525,1135037413527888044),(538,6309335972843594014818),(539,684627416971264024),(541,38689795687281930866655249),(550,76171182081789449672048686),(552,1720525),(554,1049409090042396728),(555,436900847076180031),(559,1139544311153189052),(564,921064870430277027198275321938),(571,1135043461982863540),(572,1117027414004367540),(573,1103514964445528253),(574,136355885326525),(588,4612231017211802476632),(606,819754099772031030),(607,68917073748280761030066326),(608,38690238463189494776291388),(610,38690238463185095320150045),(641,9298028306845622304814),(642,3579091736498885025817),(643,9335169527061703000269),(644,963869287847886934),(645,14765154446),(646,1802323),(647,1035908187906162790),(648,1116976274834137143),(649,4722911454162846187545),(650,1089951383434608754),(651,1080944184179867760),(654,702641815480746012),(657,1884387),(661,58034859457024725688836176),(666,76472675504764834313732152),(673,8892357587952331268290),(689,1116972981198831736),(694,80273610948714),(697,13624639627),(704,623996742093014362358575358152),(705,14430060686),(706,4340792216068984735397028978540558),(707,130306155094188),(708,927821796849270862),(709,11946803338),(710,508958989057720337),(711,950366185211486346),(712,4722915980854969483326),(713,16308846739),(714,623996742093014362358575366344),(715,68915929865480813025755282),(716,139104597278913),(821,4722929486155689361437),(822,909797499983347800),(823,113813011112078),(824,1085489020191482032),(825,131956831797359),(826,4722659250934043238417),(827,4058747620858488348719),(828,9150621011627119288416),(829,1117010361103884343),(830,851250702679785528),(831,9335169527061367455956),(832,4464634545523806371905),(833,100067235602495),(834,544987786076618777),(835,4722915984153504366654),(836,544971292731129894),(837,68916778559838786648817806),(838,15101190349),(839,33249260347934903160397866),(840,52593586324489687966351406),(841,4722875425365827190831),(842,4722875442960160981009),(843,4612235518061576962110),(844,131956831281259),(845,4722911471757179936848),(846,125908444364895),(847,1094481374092542086),(848,14429905038),(849,13892903047),(850,4612231016111619637304),(851,596757225119620152176533700742),(852,139104596893867),(853,995401079087431744),(854,1135006073687965820),(855,963850593868234838),(856,819733752497750062),(857,6715272446999947296814),(858,9187505493132019581122),(859,1135030260057505857),(860,1134987379708313724),(861,864771402066083904),(862,1008886590141939808),(863,1080959577744744497),(864,9335079445721964413122),(865,914336286801248320),(866,14765646029),(867,16980238541),(868,8265073695708331311247),(869,4722911475605000618009),(870,1008884938055467054),(871,7896134285344537362527),(872,16308953258),(873,12953428138),(874,8301989711202151415872),(875,1802435),(876,16980418780),(877,819735405792378934),(878,9150548936445525671993),(879,1139536064882999490),(880,9150593984536427307062),(881,4722911482202070376473),(882,13892968598),(883,7896075762191498395694),(884,810743601982406702),(885,113261912383542),(886,16980123826),(887,16980418748),(888,113811266068650),(889,12617900171),(890,117661570195551),(891,963883579619401744),(892,78624410157102),(893,11745280139),(894,105565331505215),(895,864791193610469439),(896,1085473625686343855),(897,576514084792098896),(898,136352327803005),(899,1139547610761887961),(900,1117010363989803073),(901,9298172437973059895374),(902,136352327802993),(903,136354475286653),(904,136355549806721),(905,136354475802753),(906,1117015865105063990),(907,1035945575462789254),(908,4612122919274195460125),(909,1139544311153000629),(910,9297942725251046023214),(911,783706608773414958),(912,1117019166458519654),(913,96768768458891),(914,113811266068619),(915,74962293209726508034556072),(916,16107036775),(917,869295345141883022),(918,132505715417264),(919,16107552879),(920,9150548926544216793134),(921,123152752181295),(922,508960090515767313),(923,1080987070167130256),(924,562985691710423069),(925,963883581632667694),(926,801711106778710072),(927,52231164854320),(928,1040445877024571527),(929,68917073730266362789060802),(930,9150449786876590481433),(931,427877702486581265),(932,38690238463189493702164509),(933,8412728726839155589314),(934,8486466158035635101830),(935,7896071221203106996288),(936,9298244482376448442537),(937,7637866382803025838144),(938,37783396483988588099002448),(939,1116998273120780461),(940,1515701),(941,9187505493132019597506),(942,16711041110),(943,12617965715),(944,7084382987553988771984),(945,14094262411),(946,316950433490470860305430569052),(947,8892357580805304344770),(948,195),(949,9150454357005060964520),(950,16309215434),(951,8053899350),(952,1080981572138434655),(953,1026944424931295426),(954,851250702679785520),(955,1049409090042626104),(956,8053997654),(957,138554371571884),(958,9298244508217052102828),(959,1116998267818156087),(960,4722929494952654798896),(961,7651115062),(962,1040449725315760270),(963,36876480744837932821069866),(964,8412728729038313029826),(965,1139536063607931074),(966,11745304711),(967,38690238463192243689455676),(968,38690090862213657396699161),(969,117661636952203),(970,106115221528747),(971,436897548205604886),(972,4722929494952654897212),(973,12282085511),(974,936862532081139847),(975,12953460906),(976,114363102478511),(977,4464503913093844484121),(978,72846488431803294284234808),(979,1085485721589465289),(980,4612235524110098907218),(981,626472924476876542456607867074),(982,14094549130),(983,72846488503903778604712080),(984,4169392038360777957393),(985,9039899997201130422428),(986,138551351058529),(987,4722911454162846146608),(988,67624327675960),(989,3800308533151081578543),(990,896313094615187591),(991,819708464468508697),(992,1116999922856960055),(993,8744333213820420489264),(994,139104597319868),(995,14430134414),(996,436900847076180033),(997,544971293200973880),(998,4501514521222471753790),(999,1117027414004408500),(1000,33249260347934903160397838),(1001,9150404751430072582169),(1002,139104060407989),(1003,1085481323139809415),(1004,103915594293390),(1005,96218677321870),(1006,9298244508218461757648),(1007,576514084523606095),(1008,1103514963975757970),(1009,4722911475605671706649),(1010,869298094457880745),(1011,4464621029226963206169),(1012,67707557569797681046585496),(1013,4722911475605067800601),(1014,114363102445713),(1015,13557457043),(1016,3579091736498079719449),(1017,680095226685743174),(1018,4722911471757179977753),(1019,72846488431793401230016582),(1020,4722803383716452884497),(1021,995365892903387224),(1022,1035925232752582790),(1023,3800452665933491200022),(1024,4722929486155689426973),(1025,9335169527061367455961),(1026,4464621033075656900678),(1027,13892763787),(1028,8301998703555248275590),(1029,8301998703554912698502),(1030,1121520017039089872),(1031,833236307928842344),(1032,1085473625686343849),(1033,576514084456497177),(1034,3800452665933491224655),(1035,130307229155533),(1036,4722875425365827223569),(1037,1139544862318362829),(1038,1089988771796639923),(1039,4058752127208774099023),(1040,1139544312227045589),(1041,75264524651118265860980930),(1042,12953469085),(1043,14765629579),(1044,1121528814205984976),(1045,544971293200973849),(1046,4722659250933976137753),(1047,4612203992863983804478),(1048,9150598489787470610632),(1049,74961702841849758124474568),(1050,139104597319873),(1051,626472924366137526820678467778),(1052,4722875425365827223599),(1053,69521130771167260939190466),(1054,16309256405),(1055,106115221553325),(1056,626472622171585122908373622984),(1057,1135039612819472588),(1058,113259832303754),(1059,1139544862251253964),(1060,12685058218),(1062,95669055742095),(1063,4722929468561355571229),(1064,132506990485703),(1065,16308994195),(1066,139104060408001),(1067,1482922),(1068,1040454671439437878),(1069,4501528034771005661266),(1070,6715258910908740976686),(1071,3948071662766516789327),(1072,69521130771167260804972683),(1073,824254399454986286),(1074,139103523479740),(1075,36876480744838482845556810),(1076,14765727957),(1077,139104060407965),(1078,76473561115113554826477624),(1079,4722884457307113766974),(1080,833236307928744024),(1081,113813011087375),(1082,4464621024826768957457),(1083,9297942706013082640430),(1084,76473745632148872733720770),(1085,4722875442960161013777),(1086,132506990485680),(1087,130305953980554),(1088,614082943436941450746662617134),(1089,1117027414004367539),(1090,4722875442960160981071),(1091,139100167717002),(1092,16980123818),(1093,1026934528051527822),(1094,1089975025887764626),(1095,1139544860908757171),(1096,945826297002311768),(1097,133053122166930),(1098,1085463729074946190),(1099,14161395859),(1100,1089988771796639918),(1101,1139544862318100653),(1102,1135039612752363721),(1103,120960105152650),(1104,8929215041255417430220),(1105,139103322177744),(1106,10268860558),(1107,1777877),(1108,69521241478653850850771138),(1109,1139544860908953803),(1110,932341891634348177),(1111,4722884455657577889854),(1112,896316392680513670),(1113,139102986313901),(1114,1049465169229701254),(1115,139101174382762),(1116,16309108883),(1117,1040428282691272873),(1118,1085495067505434827),(1119,623997044324460250020454170818),(1120,1085497266528559277),(1121,1135039612819472587),(1122,14765695123),(1123,5132024102818842691042497226948744),(1124,76473081513324626279194818),(1125,136355885244596),(1126,52231164887096),(1127,1139536064144801986),(1128,8744306190573187645482),(1129,1103514961828012178),(1130,74962293209726508034547885),(1131,8265082710607321956496),(1132,14429610126),(1133,4722659250934311739417),(1134,9298023808193931911324),(1135,824254950485975182),(1136,8265109701964690702432),(1137,873796744135131270),(1138,1089971177127035019),(1139,9150269659934462804023),(1140,7158124910807975280774),(1141,13893132463),(1142,72846045570359781437407376),(1143,1089977224910946450),(1144,5608490317826732245016),(1145,4198820309973973005299505013727288),(1146,5030567478077582940749641472786480),(1147,38690238422652148918001693),(1148,38689795484596856280178713),(1149,76473487377709849090875538),(1150,132504104665261),(1151,65288783458239153595138196),(1152,34156212980577554080808974),(1153,1089988771796566162),(1154,14161174670),(1155,16980197533),(1156,963870935705796694),(1157,133055269912722),(1158,1089988771460563083),(1159,963870386017198219),(1160,4612230989720588845085),(1161,9298244494472955633806),(1162,127007553347719),(1163,4722659250934311673873),(1164,4280162597888548659282),(1165,1035947225669755014),(1166,4612113896129807228953),(1167,1121528814205796553),(1168,7600707138843593809936),(1169,508960090515767375),(1170,1135039056150757441),(1171,8929034874177625145458),(1172,8412584591307564245127),(1173,8707800051580771631158),(1174,8412526042313250930856),(1175,12617900205),(1176,9335169527061367193780),(1177,544999333566079032),(1178,864790096045736000),(1179,7084360468456138932288),(1180,864787345521631296),(1181,37783396492990287110963229),(1182,1135039612819210412),(1183,12617982135),(1184,4722803383716721319953),(1185,8486466149785069477952),(1186,101716571013289),(1188,38690090776634818042650641),(1190,16979959978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576113,get4 s2576113 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576113 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x111c1c683bd0c89 0x14cc31883570db2 0x8bc1ea83d70c92 0x4740a2800f0a12) (w 0x2c4248875f041a 0x1d7c094820c877b 0x2ec05f83bd0dd2 0x8cc05e81bd0166)) (q (w 0x78c0f381db0146 0xef620a88d483b7 0x822425c05b0161 0x1af246ac11d0fb2) (w 0x124405f86af1292 0xcdc2c485630026 0x2c402d8055009e 0x28c11984eb09be))) (q (q (w 0x22024a3c1db03ce 0xb8c24884eb09be 0xcdc2d180bf0b4e 0x76c0f380bb0a4a) (w 0x2c44a380a30466 0x171c08b83ea83b7 0x52413b83cd097a 0xc5c10685c1023a)) (q (w 0xaa41c588b900ea 0x13a416482c704ea 0x1d6402185bd09d6 0x16c37f885d0d66) (w 0x1a0c11980bd0162 0x79e051823103b6 0x76c0f380bf0b85 0x28e04f80a30462)))) (q (q (q (w 0x18620a0c14108ed 0xeea0edc2e305ce 0x13ac26f87351242 0x11de275873483cf) (w 0x1fe2341c5430895 0x16c23fcc4eb09be 0x15142d685a70fce 0x1d43d648818b6a)) (q (w 0x248604a884a9173 0x251e18b81f711b1 0x48c3b48921019e 0x124424181f89293) (w 0x24e411886b283f3 0x822359c13700b6 0x28c0fc89490492 0x24d411986e89273))) (q (q (w 0x7e605181f89297 0x2c24a7c199040d 0x253a4a8c8e300c6 0x255618a89538eb2) (w 0xe2c104803b019d 0x1a844aa49578ed2 0x8244ab80cf006e 0x8d42e149558ed2)) (q (w 0x9244aa49578b4e 0x7f4092495583f2 0x28c10482070326 0xe4c3fa49598012) (w 0x24e44ac89548feb 0x24e60fc82490906 0x255629f84670a75 0x254a4acc4df0939))))) (q (q (q (q (w 0x24e400184910912 0x8320fcc1f90492 0x8d42d849398332 0x8d42d2495b8b96) (w 0x11ac268495d8b82 0x258602282c892bf 0xd6422bc4eb08ad 0x28c11a854512c7)) (q (w 0x257437e80c512ae 0x1d43f0496583f2 0xe1c269820708be 0xe341c985b708bf) (w 0x2dc11a856512ca 0x7e437e80c512ae 0xe4c22f85d092cb 0x2dc2b383b7071a))) (q (q (w 0x25942a3835909be 0x13ac37e80c512ae 0x117e05181f912ba 0x259629282350a4d) (w 0x134c26882bf0831 0x8124b4c1a712cf 0x63c101496b8442 0x25b608481508407)) (q (w 0x171a22bc38d08ad 0x12f24b7c5df0462 0xb2a4b8c9350462 0xfac2494973890e) (w 0x13ac26f87f492eb 0x25de07d81508feb 0x25e600d802102a1 0x8224bdc6df09a9)))) (q (q (q (w 0x874127497d844e 0x98c2a1889c92ff 0xfcc223489d84d2 0x11cc11084d09303) (w 0x26160f8897e9307 0x133a4c3c5430789 0x11cc2674989887a 0xc0e18182729317)) (q (w 0x1c3c31e84f90cd1 0x1ed435b85da8e1f 0x1cc639885a68d6f 0x12442da835b0b49) (w 0x1ed62cd8545090a 0x26362a384910aa1 0x151a4c7c0c50c41 0xc224c8c5cf06b6))) (q (q (w 0x10124c9c061009e 0xd6c2b1429f853e 0xd6c2a94405886e 0xd6431d499586ae) (w 0x15424cac9950abe 0xc224cbc62106ba 0x18b2184c26904da 0x1aba4cbc995132e)) (q (w 0xd642ac49998922 0xd6431c499b8c6a 0xdc0a6499d8aba 0x12443a785e6933f) (w 0x267c0a8474f890a 0x44c0868150933f 0x268604888e8821b 0x24f2489c2671225)))))) (q (q (q (q (q (w 0x52410649a387f6 0x269604781930162 0x1e5a391c0550e45 0x23ac2c4479784ee) (w 0x48c47149a7819a 0x17624d4c2070412 0x12f24d5c5c10462 0x1024d6c17d02f2)) (q (w 0xd943c449af806a 0x17142de83b10b82 0x21436d49b1807a 0x97c1e649b380fe) (w 0x34e1e980d284bf 0xf21e6c1310b0d 0x9742c743d3818a 0x11ee195847a8b0f))) (q (q (w 0x106a01fc035007d 0x8c4050441b87ae 0x163e04b89088143 0x2162458c0251161) (w 0x21c4d94859891e 0x1e0627887809213 0x247a2cbc00f0b2d 0x13bc1e549b385e2)) (q (w 0x26d627887988797 0x1bf21dec0e50779 0xf422646b38d66 0xfc601383f0889b) (w 0x10ea1d1c4fd0745 0xeb43f8443b8842 0x26de25b87648fe3 0x23e23d5c25d0f55)))) (q (q (q (w 0x8cc48048f98462 0x232612c88c89203 0x268a432c27110c9 0x13bc27649a381ba) (w 0x20ee133883a9373 0x144a4ddc4f50985 0x13cc3a4451389f2 0x26f61ce883c8e93)) (q (w 0x20b209ec2330279 0x13f43cc482d8462 0x26fe27c83ba8f33 0x165a4e0c2330d25) (w 0xeb4282459781d2 0xe8e1d783a28a0b 0x248a4dbc4f7136d 0x2447243af875e))) (q (q (w 0x23e627f88f891cb 0x19aa491c4b31371 0x13fc4e0466b89e6 0x270609684189373) (w 0xeb413b82e312c1 0x270e0fe883e92c3 0x26ea441c45d1105 0x107c40249c58422)) (q (w 0x271e1cc8388900b 0x22d24e4c1fd049d 0x170a012c02507ce 0x304062852705ce) (w 0x13ac26f880087cf 0x101e15484069397 0x273630f82e30a7d 0x273e29082e30add))))) (q (q (q (q (w 0x24b44e8c1d9049d 0x2756133877a93a7 0x111a0fbc1f70161 0x19524ebc3d507ae) (w 0x3fa4ecc61f04ee 0x100a07fc0df091e 0xec1f1440393aa 0x1f7e17087de93ab)) (q (w 0x72a3f9c4eb0fe5 0x23c067487190e2 0x27763fc853c93b7 0x13423ffc4eb0ffd) (w 0x5543c04247848e 0x278602e87d693bf 0x278e047809311d1 0x279629882e50c21))) (q (q (w 0x19924f3c05f0f39 0x23a24f4c65107de 0x24a400589eb801e 0x27b60b3816d01d2) (w 0x14005800f0ac5 0x1e042f449ef8c92 0x27ce157888a93e3 0x27d631584670c5d)) (q (w 0x25624fbc2b31179 0xacc2c0495986ba 0x27ee26f87e293f3 0x1aa160c2c10081) (w 0x85c49649fd80a6 0x6e410249ff8432 0x280607781ca8373 0x1f92501c217040d)))) (q (q (q (w 0x24ec2db47e582fa 0x226a49dc5650b4e 0x10ea0a0c4150282 0xd6c3ff443b87de) (w 0x281617287808fff 0x192432384670c95 0x1ae42338926940f 0x14005800f0ac6)) (q (w 0x6342cb4a09940e 0x33600780cc9417 0x283629d82e50c35 0x283e33184670cbd) (w 0x1ef602f87bd05b9 0x7c4508c16d049d 0x26464c885c09427 0x22a6454825905a9))) (q (q (w 0xe8a3f7c7ef040d 0x137c43d4a158726 0x8444da487b89d6 0x28661ac89ca942f) (w 0x25a250dc4df08a9 0xefc1be496981c6 0x10261e3840886fb 0x11e250ec37f0789)) (q (w 0xa464b389310522 0x24c250fc47312cd 0x24f2098c2910262 0xefc25844038806) (w 0x8841034a2188f6 0x1db601d876c9447 0xe344db84870ab9 0x12042af49b78ab2))))))) (q (q (q (q (q (q (w 0x158444e855b136e 0xe541cb839904e6 0x227601e854d0aaa 0x3140ad884f0a91) (w 0x15342aa88bf0ab6 0x158401e84eb09ba 0x14428f80610a8a 0x9342c98492909f)) (q (w 0x15240ab813d0236 0x10dc28f884f018a 0x18402e80510a8a 0x4f601e84e70086) (w 0x152440cc2111031 0x30c062855b0a3e 0x1374157813d1226 0xe6c2a0889d09d6))) (q (q (w 0x15342aa839504e6 0xf41cc8561072e 0x15241088916827b 0x1514028851f018a) (w 0x137409e87a105b2 0x15841cd854109d6 0xf2a09ec03d0732 0x120c2af8207041e)) (q (w 0x12fc157801b11c6 0x15841c682d505b6 0x9ec244855d0732 0x15541ca8273027a) (w 0x4f601e83970a9a 0x2e423389c50a81 0x1224062855d0a92 0x12fe2af803d09c6)))) (q (q (q (w 0x1e8627584dd1031 0x15342aa80a70279 0xf0401e413d807a 0x154424184be9033) (w 0x213e10888e6897f 0xec41cc84bf0ac1 0xe3401e813d0a9e 0xcbc04a88f0827b)) (q (w 0x23c0498436897f 0x2c0078436913b 0x239e2aa80050aaa 0x3c00580050ad9) (w 0x1406748f18c86 0x142c44917801e 0x26de309800f0016 0x289621684290c99))) (q (q (w 0x240a42fc3c710bd 0x82409280090076 0xedc31c4327864e 0x240e01e84d9096e) (w 0x11fc241832709a5 0x1c04268843f0962 0x812193c24f02f2 0x3c0058005019e)) (q (w 0xf64239859701d2 0x93c0bc8811064e 0x33c45b4327843a 0x165c007800501d2) (w 0xf5c20a88118016 0x289e19381f103d6 0x12945138247088d 0x1342123c3270952))))) (q (q (q (q (w 0x13e42764327843a 0x3c00286bc944f 0x2c0094a298016 0x28a63188a289457) (w 0x2c00780050a1d 0x3c4934a2d8c7e 0x28be01e84ec924f 0x1c4a3d1c0ed0f45)) (q (w 0x13b2518c6b708e6 0x10a430b4a33885a 0x13ec3304a35885e 0x10ac1644a3789fe) (w 0x38c0854a3984ee 0x28ee07881508217 0xe1a51ec1330411 0x1640a74a3f8632))) (q (q (w 0x26d41c985709483 0xb624dac20f0436 0x11fc1984a43855e 0x2604096893c948b) (w 0x5c40b58508948f 0x292e23f86dc9493 0x189a083c1070201 0xba441d4a4d884a)) (q (w 0x18b44cb89be949f 0x28ba528c621007a 0x6743804a2f89e2 0xa842254a53833e) (w 0x21f436f42a1854a 0x295e00e88b494ab 0x1dda526ca4d0c49 0x11ac2694a598dba)))) (q (q (q (w 0x16462c8862694b7 0x189252ec4290c4d 0xb7c3c04a339466 0x2986238876694bf) (w 0x112a531c46d09a5 0x105c4114a6585ea 0xc0a20bc4490896 0xc0e20b82fd85fa)) (q (w 0x69e0d381a509a1 0x189220bc0810d5d 0xff413945918b22 0x101e20388a89047) (w 0x1a6634c87290c99 0x186a394c1d1047d 0x822454c659084e 0xb8c38148dd91ba))) (q (q (w 0x1c0e1db83570c3a 0x12f2533c1890d11 0x24f225ec21f0446 0x55c3db4a69823a) (w 0x834094822e94d7 0x10a44374a6d840e 0x29c602f815094df 0x1f6a4bbc05f12ed)) (q (w 0x12cc32c4a7380b2 0x4bc4c04a75896a 0x17c0a94a778266 0x29ee02f87da94f3) (w 0x1c0c1db83570a79 0x109c20e86188e07 0x15f44e7869a94fb 0x19a44e6869a94ff)))))) (q (q (q (q (q (w 0x1a6e3818a7f0726 0x76c29682e10a71 0x10bc216861483b7 0x21ee1c9887a8e07) (w 0x174253fc4b50c69 0x13c431b4a81896a 0x2a160e787b89507 0xbe41fd817f0895)) (q (w 0x4740b4814e950f 0x14443e9854682d3 0x14443a285488fa7 0x153c21385588a23) (w 0x152411985448e8b 0x3a400589169513 0x2a2e51284ec922f 0x2a3611282211451))) (q (q (w 0x1a4a3e8c42d0fa1 0x494104469383a2 0x186a547c1990012 0x249a548c617096e) (w 0x108c30c49278c8e 0x7442934a93885e 0x90411f81570a7a 0x2a5e1fe844a952b)) (q (w 0x197a54cc03b10fd 0x1142944a9b896e 0x12dc3214a9d8bae 0x199425b865a953f) (w 0x176c11985a69543 0x1c7c11986ba9547 0x15e410886628e3f 0x2a9e259862a954b)))) (q (q (q (w 0x2aa631085010bb1 0x288a513c4b7144d 0x2ab60058aab9416 0x28ae002800f1455) (w 0x1a22349c4fb0d25 0x12d432b468981da 0x6441034aaf8cc6 0x2ace10f85089563)) (q (w 0x2c002800f0a39 0x140078516956b 0x49c48b4ab78016 0xa440be85969573) (w 0x189a55dc21d0dde 0x50255ec62b096e 0x12dc32e422b8456 0x195c123865a957f))) (q (q (w 0x20044e74ac18cba 0x198a4e6c3bb139a 0x6124e7c4fd09e6 0x259a0c2c0df01c6) (w 0x191455b446f88de 0x153c1ae861c956f 0x14f41ae851e9587 0xedc1dc8ac305c6)) (q (w 0x282c48b88b6958b 0x14cc5154ac78dde 0x2b261c9857c9457 0x2b2e2b783930c3d) (w 0x2b362b083590c5d 0x8aa564cac90cd1 0x2afc333422b81c6 0x2afe2768a7594ea))))) (q (q (q (q (w 0xe1c10388651039 0x248c32f481d874a 0x12143164acf8cc6 0x6345014ad18922) (w 0x2b3e56786609407 0x2c07480050199 0x6060c08966819b 0x11e4569c323070d)) (q (w 0xfdc49e4ad589a6 0x2b6623384c095af 0x2ad2259c4b30d59 0x280c48b4ab58aea) (w 0x1bbc47e8a0b116e 0xd6431448b7843a 0xb9c2bc4adb8ab6 0x266c3134add8a42))) (q (q (w 0xeec4008adc9337 0x14fc34a866295bb 0xd642b8469595ba 0xe4c1e545418a82) (w 0x1ae428e85630797 0x2dc34a4add8a2a 0x4d609a82c08d2b 0x2272044c089097d)) (q (w 0x2f437e42c1810e 0x22761d88a38897f 0x8aa4b4c1a512d1 0x99441d422b848e) (w 0x28e603882069077 0xd2a4b0c42f12c1 0x994527434b89ee 0x19d6119867484cb)))) (q (q (q (w 0x502393c9d70e4d 0x8cc535414181c6 0x1f4611a87d0949f 0x1a9a349c2350d25) (w 0x13e424e46a793ae 0x8f6119823c893b 0xc0a535c2310f6d 0x89c40e430381ca)) (q (w 0xeb61d6869a903b 0xd2a34dc4250f0d 0x13ec527434b883e 0x29ae27d8a6a949f) (w 0x1a6a0bdc17b0605 0xb744e64303896e 0x245c14d8add0076 0x83c125821713ae))) (q (q (w 0x7240e3820d040e 0x265c06080b7091e 0x2f41d9848b090a 0x23f40478093015e) (w 0x9240dd82068393 0xe448541c98392 0x9b43bd87ae8537 0x34402e87ad0636)) (q (w 0x83412581930536 0x2c43b4884d0412 0x30409b83b30916 0x24fa0e4c8fd0392) (w 0x72624881c90492 0x2f44cb80c10d29 0x7261d981c9090a 0x227a34ac09313b5)))))))) (q (q (q (q (q (q (q (w 0x1eb418d832104da 0x1ebe093884c8d37 0x145c35c87650a29 0x7223b2c5630ada) (w 0x63455d41c98922 0x8744448207024e 0x12140e4897f0392 0x27360968916927f)) (q (w 0x7640f089310412 0x874377893f03ba 0x4920e4c48b0392 0x2414d493f824e) (w 0xce418687ad13b7 0x83401d890a95bf 0x24c04781c70d7a 0x93402e86bc95c3))) (q (q (w 0x9dc56f4ae38f26 0x2b840588ae30c22 0x265424786330c42 0x7240628621017a) (w 0x7744bf4adf8916 0x29fe53f863c95c3 0x2b8e2b084b50ab1 0x2b82572c4b50c4d)) (q (w 0x81c4e6812d1576 0x87449886ef1112 0x2b7e2428ade9577 0x8121a5c4110695) (w 0x3fc0e54ae1837a 0x85c4f740ff833e 0x85c493419f8432 0xb9444e4ae78432)))) (q (q (q (w 0x2bae1cc86d895d3 0x16d42d7834b0b59 0x5540b685030b62 0x2bc0e5434b81be) (w 0x3bc395814d0402 0xd2c127844d0e57 0x3140ee8adf091e 0x2bb60c980d08697)) (q (w 0x239e504895911cd 0x48c0a286950161 0x81a577c2090ed2 0x2bbc1274af19416) (w 0x239a577cadf089a 0x29d42768209023a 0x77c0ec81cd0d32 0x248c33c893291cf))) (q (q (w 0x18f431c863708ce 0x19e60e6869911ce 0x76433c892f13dd 0x2b7c226834b15de) (w 0x2ada33cc0c5091e 0x23c450486ad0982 0x29d410782170432 0x85c10c86e88983)) (q (w 0xd2c260867891cf 0x3540eb89588697 0x16a42bf85a708ce 0x35610982150b66) (w 0x24b409681b90299 0x5d40ec872713ae 0x3520dcc7e50e02 0x119c3a48015046e))))) (q (q (q (q (w 0x16dc2d385450aca 0x8e40d781b90b66 0x6e400a85b509ca 0x2b7c1a580bd016e) (w 0x1964212865081ab 0x35624780d48373 0x75e2d9893b0029 0x9244eb872b13fd)) (q (w 0x75c2da42138496 0x83c1a58adf0426 0x1c9a06ac0d50436 0x10ac30842138806) (w 0xa8401942158c66 0x122c06280d48067 0x126c1f78a2c81ab 0x35211bcab71412))) (q (q (w 0x2a2c00a40d58922 0xd2e21386148543 0x7340ef86cb0a89 0x280c1488131107e) (w 0x16d42d883ef043a 0x35456f85a50b5a 0x22da0efc48b0922 0x1f940a08ac703b2)) (q (w 0x3540ef848b043a 0x8744e88aba83b3 0x5b4555813083bf 0x87437781df02ce) (w 0x274a0efc0d503b2 0x100e3f28175077a 0x764201848b03bd 0x35606a821d0dde)))) (q (q (q (w 0x14244f783571451 0x35624780d483b3 0x245a0efc7f50a89 0x3bc4cf4403823a) (w 0x15fe05a88dc8983 0x145c21b81d51371 0x75421b45a98d76 0x1cd429446798d76)) (q (w 0x2202365c2330bc6 0xecc365859d03aa 0x20042b4472b9512 0x1c740eb45698bd2) (w 0x1cac05a85690466 0x19cc55f41d78766 0x3541d9899703ae 0x15a6039889083af))) (q (q (w 0x79a440c2af0711 0x4a0f3c90b055e 0x265c0f388918e6a 0x75424e41e78766) (w 0x79c2f18a0f0ab6 0x79e1d9899701aa 0x8340e1857f0295 0x278c02780b10246)) (q (w 0x79c02787690162 0x72a0f3c1d701aa 0x15fe0c9808f134a 0x12744aa8735141d) (w 0x23c0e680b1009e 0xecc4cb81e70afe 0x1a6455f41d783ae 0x75e248848b03ae)))))) (q (q (q (q (q (w 0x15942db887b0b61 0x2ec05986cb0a4a 0x1ae4233868083cf 0x1bec35d85150a1e) (w 0x79c05180870afe 0x15fc37d85168d03 0x22de051808710f7 0x3540eb81e70d02)) (q (w 0x1d3c119873083cf 0x16c2340c3b30922 0x2662398c5e30466 0x1a04043857f0df6) (w 0x35405181e706ae 0x1dd410341d783ae 0x29d40eb84ec83cf 0x1f220ebc48b0d32))) (q (q (w 0x1e4c2eb47c9871a 0x1ec04787970b52 0x237624885d90bbe 0x2c402888850bad) (w 0x3542ce872b11ba 0x1cac05d86ca8e57 0x35434080d50b3a 0x3543f58a888b3b)) (q (w 0x167411985ad07de 0x1b2c05d86908d97 0x354340859d0466 0x8241128aac8b3b) (w 0x83451189368d23 0x1bec02a88de8d97 0x23ac474472b8246 0x19e43f3850e8fd7)))) (q (q (q (w 0x13c0644437886e 0x81c05882270cf3 0x10dc0c9808f11bb 0x224221bc3b30e56) (w 0x21c2bf86fb0176 0x1aba21bc4370146 0x28c043857f0df6 0x12441d98357132e)) (q (w 0x83221bc4370e57 0x10dc2ce48918246 0x52a21bc1d701aa 0x89c0e180c902de) (w 0x1544d4820d0d22 0x23c28b800d0246 0x64c46e459d8c8a 0x22dc2ce86fb0a2e))) (q (q (w 0x10dc2f182330b62 0x10de0eb83b301aa 0x17822cec6870bbd 0x122c2f2859d096e) (w 0x22de0c988868b3b 0x48455648dd8012 0x3542ce46918d22 0x75428f459d886e)) (q (w 0x153a491c9b90e6a 0x7540048885121a 0x221604b848b1372 0x221405880471245) (w 0x22162ce8437002a 0x22142d4819303cd 0x542ce815901aa 0x12444cb41e7886e))))) (q (q (q (q (w 0x2a420f3c3b303ce 0x242c15787cd0fbe 0x122c33984910012 0x33a442c4370b3a) (w 0x243610482070326 0x22143b487758eea 0x10dc00a859d02b2 0x2c4248829a910b)) (q (w 0x2a7c32349238012 0x21c24589229267 0x23420b41e783ce 0x26640088774811b) (w 0x542ce815903ce 0x79e4428357086e 0x122c32f8a6f0cad 0x79e0f38437002a))) (q (q (w 0x179420f8a270bc1 0x48c10681950bbe 0x9040aa899e882f 0x3bc0918209041e) (w 0x1a6427689330d22 0x48c1068195082e 0x79c21b81d701aa 0x3c0e68a00882f)) (q (w 0x288c1078225047e 0x188c0c9890d011a 0x23635785f10aa2 0x90a21bc43709d9) (w 0x10da219c3bb0866 0x33c10644378d32 0x1da43bac0d10b3b 0x178425b85e4910b)))) (q (q (q (w 0x64c2b488709247 0x24cc48b80ef06ae 0x288c112848b157a 0x440c9890d041a) (w 0x1942438c3ef0ad3 0x21c432684b70916 0x75c21b88850922 0x13b20ebc41703ce)) (q (w 0xe941c341e78866 0x10ce113890c882f 0x10dc32b848b1535 0x8cc34341d783ae) (w 0x3542f386610b6a 0x187221bc1d70ca6 0x21c15789970f2e 0x1bec316890b00f6))) (q (q (w 0x65400483b30922 0x75c3298123041a 0x13c4ee4195886e 0x1b9405889970c3a) (w 0x12442bf808f0146 0x6542b184ed0766 0x75c3308653083e 0x1543504195886e)) (q (w 0x21c604786e4886f 0x75c0ca848b1541 0x177c21285e0832b 0x3fe3ac80fe83af) (w 0x15b249dc1430425 0x2324ccc50f084a 0x72a046c35706ba 0x258429440818102))))))) (q (q (q (q (q (q (w 0x210413949618bae 0x13060b884c09083 0xec4d2c0091215 0x1da4104890d13a3) (w 0x1aec13b86c293a7 0xe2418688970672 0x83c261838d070e 0x2432361c5d913a6)) (q (w 0xe341f049dd8de6 0x277410783e18986 0x17841e387690d86 0x3542ef84910bca) (w 0x1d3c06a85e508ce 0xf82261c0d50bd2 0x16dc2d683c708ce 0xf8611985b30b5e))) (q (q (w 0xe401d88df0df5 0x278a2d7c0091216 0x9bc4fc46c3815e 0x1b941c482b104ce) (w 0x1d3e3b485af0d86 0x2b7406480a30afd 0x2c4027874f0156 0x83c1f085af0d86)) (q (w 0x6541d980d513a6 0x24ea1f0c4c30ed2 0x73408e81cb01de 0x64c03987cb041a) (w 0x130c1c384ed1332 0x1da44ee820f032a 0xf8415085af0ff6 0x1a0415043e18922)))) (q (q (q (w 0x1642261c3e101aa 0xd5c261872b0922 0xd5c51943e187c2 0x164603d87968987) (w 0xa6c15780b10bae 0x17642ef80091216 0x221c0c986ba8e57 0x1d3c248872a8e9f)) (q (w 0x2c42c885a28e57 0x24485829b055e 0x1c7a2c8c2330b4a 0x16423a7c8870326) (w 0x8cc2d6874f0922 0x34444345918e56 0xf842c882a08e57 0x124426142a181aa))) (q (q (w 0x3541508681002a 0x130e2668a548543 0x9cc2c8c767152d 0xe2428383130562) (w 0x130435d84c3070e 0x1da42ee893502e2 0x28c2bf87748d03 0x1b0c058804f0192)) (q (w 0x2a5a361c7690b5e 0x3c139876702e2 0xac427689990626 0xe1c1c485070db2) (w 0x89c36185af0f92 0x88424886810766 0xa841de876913ba 0x2340ca80d507c2))))) (q (q (q (q (w 0x124434086c30b5e 0xef44ee82270442 0x3543b483e10542 0x1602046c1950766) (w 0x223a150c27104d2 0x250c2eb43e18346 0xd2e1a5864c8b5f 0x18ba046c48b0119)) (q (w 0x29d40464681954e 0x221c0c988848d87 0x156425b855c8e9f 0xd5c2488abc8ff7) (w 0x3541c389230f92 0x12dc326488f811a 0x205455e48df8ca2 0x205654886a1061a))) (q (q (w 0x20541ab86a11579 0x1d3c01c82af11be 0x2343618389111e 0x225c248890a8e9f) (w 0x1d3e447874f0706 0x112a40ac4c10d21 0x1d9c1f6888f82e2 0xac42b48313001e)) (q (w 0xe242838815110a 0xd5c11087c9070e 0x24cc4918abd13ba 0xef4046876901aa) (w 0x6543a786c30922 0x1d9c16a408d8916 0x10942158616877b 0x225c03b434b8696)))) (q (q (q (w 0x105c2f440778326 0x1b0e17783c48ad3 0x1d6a3a7c0c30079 0xe5444f47c98556) (w 0xf43d6831b04da 0x19d240ac0030002 0x18742a7888583aa 0x263249dc4dd0762)) (q (w 0x1cec49d862d110a 0x31402d80bf00ce 0xf426e86f70162 0x1d3c0498485035e) (w 0x19a434285608e77 0x221602e80b08e9f 0x100a39dc0930e76 0x24ee0a88153021e))) (q (q (w 0x1cfa39dc4910e75 0x1843f549438d7e 0x263636083c48fd7 0xe2c1c483950635) (w 0x4cc56a49f9807a 0xc3c33f841901c6 0x280601e8399070e 0xb5224cc3550931)) (q (w 0x2012501c25904b6 0x1f3c3e24a27878e 0xe6440180e30266 0xe6440184190f9f) (w 0x23a2519c03d0d1a 0x1e4c29580610a16 0x30c06280bf0e76 0x28cc1e282df0dae)))))) (q (q (q (q (q (w 0x14ae01e83990916 0x1cec29587930a1d 0xf140e088c5017e 0x1b6436b848b1466) (w 0x158c28b803d0732 0x28cc1e281c1118a 0x1b6436b848b0e76 0xf41cc88810922)) (q (w 0xadc1c4452b890a 0x1a16342854e9467 0x200c3e78a330831 0x2956245803d0732) (w 0xc240b287c30cfd 0x31406180670dee 0x137452a83c505be 0xe64295877109ce))) (q (q (w 0x2282295c48b007a 0x121429547c38566 0x126428a452b8922 0x1ae428b85630a1e) (w 0x1264126850a8933 0x2204245852b0e76 0x15b43aa850e8933 0x1d5635c85170ac6)) (q (w 0x1d541c482cf0a15 0x220424c83c505be 0x1266295873b007a 0x1d5627184dd0ec9) (w 0x1d96047824d0161 0x1d943aa82af13f1 0xe34245852b0e76 0x287224cc4910932)))) (q (q (q (w 0x14ae01e82670566 0x1a161d886850c39 0x1894316843b0c1d 0x19c37b81650d0a) (w 0x137406280bf0186 0x124424c8771007a 0xd94420443b890a 0xf54461449986be)) (q (w 0xf542ca45818b02 0xd9c24c45959086 0x1d840e5449985ea 0x1d41bf872d0ffa) (w 0x2bc1c388a70636 0x1f3c06282db0506 0x30c36b83711236 0xe6436c8485066a))) (q (q (w 0x122c13282f50e76 0x1dd2342c43b007a 0x16541318913049a 0x2fc3c982650e76) (w 0xf417a8685090a 0x1112126c4910876 0x2282342c3d507ae 0x122c2838387063e)) (q (w 0xf421d8399090a 0xa844504755849a 0x122c1c484850eaa 0x14aa150c24d0876) (w 0xe2405f82a104da 0xf41df803d090a 0x3400886ce8543 0x51420d84488a57))))) (q (q (q (q (w 0x2c41068063023a 0x30c367808f0326 0xa841e283990e76 0xa86126803d0876) (w 0x2c40e3c1c70419 0x1d8614d803b0eab 0x122c15080091216 0x23143b086ce8543)) (q (w 0xa842a183950712 0x122c39d852b0d3a 0x936126803d0876 0x932150c30d1231) (w 0x96c3e4424d8922 0x14ae18b83868877 0xd9c3a582bd1005 0x1d8618781c08e77))) (q (q (w 0x2802126c48f0499 0x150c01e867f102e 0x1d0e12d87428ecb 0x195c32f8a0f10b5) (w 0x2692327c4e30c9e 0x182413947c9855e 0x1f3e1b383650c92 0x38407282370c91)) (q (w 0x5e448b423781ce 0xd0e1a183868ffb 0x205e12689b10b7d 0x13ac32589110ae9) (w 0x1834488851c9087 0x1e24003800d0022 0xe6c1cc84eb1086 0xf4c033451d807a)))) (q (q (q (w 0x4f40e9851d1087 0xd7c1cb87cf06d2 0xd0e1a18817007a 0x93401e80bf0fa5) (w 0x8321afc3d300ce 0x163429043699292 0x1da4139451d8af2 0xe5c1ca8595046e)) (q (w 0x122424683c50732 0x8de01e84dd06be 0x228c01e43438686 0x1bd43b9883286bf) (w 0x165601e83430d3a 0x16523e7c3b10c3d 0x1bd43b983c510d2 0xd0e01e83430d3a))) (q (q (w 0xf4061858d0a7d 0x165612685d103a2 0x13ac05f87d30e71 0x15f440bc24d007a) (w 0xd1c37248338cd2 0x21d403343478506 0x30c06285550a66 0x1482485c03d017e)) (q (w 0x138c4aa853f138a 0x1d0c3c483889223 0x8dc1a18a03007a 0x60c22586448e87) (w 0x39407083471216 0xf406280c307aa 0xd0c11b87430c92 0x168420085a8846f))))))))) (q (q (q (q (q (q (q (q (w 0x4412d88eb0c12 0xf40038259001a 0x24742ba43478686 0xd1c3b985c50c96) (w 0x2e405f813d06be 0xf41e983c500ce 0x243c0584347849a 0x2fc434837e8803)) (q (w 0x280c3b98347046e 0x233a1a1c03d0686 0x9c441845a9863e 0x8dc01e83470686) (w 0xd0e43b85b2846f 0xf405f87d30e7d 0xd0c4dd4347849a 0xd1c0ab85b70e3a))) (q (q (w 0x1dd41c5803b0666 0x24404a834f015e 0x30c126891109c6 0x1dd21a3c03d0172) (w 0xd0a39fc05500b6 0xf405f87d30e8e 0x1f1c39f849b049a 0x24441a38353062e)) (q (w 0x1f4c1c680c309ba 0xf405c824d017e 0xfb424482991066 0xf405c836504c6) (w 0x1d8c3ba4343891a 0x2541a780af0666 0x1eb21a3c24d0122 0x2c402a873f062e)))) (q (q (q (w 0x1f744a18263068e 0x30c1af826b0686 0xf4c03380bf0fa6 0xd941e2848d049a) (w 0xc21a1c237007a 0xd1e22582a70222 0x1f4c061858d0ded 0xf405f80c500ce)) (q (w 0x1f3c317435f849a 0x15c41d8856e87a7 0xf4c05c88170b1b 0xf406280670686) (w 0xe1c22d886c8def 0xf41cc84eb09ba 0x2fc06280670fa6 0x99c450803d049a))) (q (q (w 0x1bdc01e839904d2 0x1f2a1a1c343046e 0x205c28e46f789d6 0x1cfe3a385b68a3b) (w 0xd4c3a1c3830789 0xd9416a82db015e 0x8dc1a1827b007a 0x19c3e988cc85ab)) (q (w 0xf405f824d018a 0x1c743a3852086cb 0x244c03083650422 0x19c3e980c30172) (w 0xe6412680bf018a 0xd9611b8343007a 0xd94030873f0a7d 0x30c1a182371226))))) (q (q (q (q (w 0x2fc06280670fa6 0xd9601e8399049a 0x31403387d30ded 0x1bde01e80bf049a) (w 0x19c05c88751549 0x844290803d018a 0x31403380c30172 0x2fc09e86f7007a)) (q (w 0x1bde01e839906ca 0x14fc33181650e9d 0x30c05f83650dee 0xf41cc80c500ce) (w 0x19a4427857c86cb 0x2e41cc83650b9e 0xf405f80c500ce 0xc644794365849a))) (q (q (w 0xa5c345805d070e 0x98c1b28881078a 0xd0c11b826b04d2 0x31403387d30186) (w 0x15f6126803d017e 0xfac07e872d06ed 0x1f4c06184eb09ba 0xf405f80c500ce)) (q (w 0x1a2c12f82a3049a 0x98c1358269052e 0xf1414b82830926 0xd0c11b857d06ca) (w 0x8de126803d05aa 0x236a16ac7d30485 0xec42df42118422 0x15421a1c24d0b82)))) (q (q (q (w 0x1ce21b2c54f0762 0x11fc11b4377839e 0xf4c10883428763 0x4f41cc84830b1a) (w 0x2e411b84eb09ba 0xf40628067017e 0xc6c03a873c8423 0xd941b781cf070e)) (q (w 0x84440683c50686 0x2fc11b84eb09ba 0xec401e80c500ce 0xd0e34288be8423) (w 0x235411781a51441 0x23a43728071040e 0x184141827f0532 0xe641d880c50172))) (q (q (w 0xf405f84830f26 0xd961088a03046e 0xe5450183431285 0x8dc1088399072e) (w 0xf406280670186 0x159c47b85ca87a7 0xf4c0e785d10b92 0x19c05c824d09ba)) (q (w 0x2fc09e838d018a 0xe5c1ca8a030686 0x8dc01e82110732 0x1c5c01186e4827b) (w 0x84409e828306ca 0x4f611b84810906 0x1914356841110cd 0x190c32386d90c7e)))))) (q (q (q (q (q (w 0x39c07080e50d0a 0x12041c482a90876 0x8441d884e309ce 0x8dc01e813d078a) (w 0x84627189c4827b 0x8de29988750aa9 0xd0e0b28a5f0279 0x15d21b2c12302c1)) (q (w 0xf41c6839b0422 0x150c32786608423 0x1b5c1c3830d061e 0x122409e803d0782) (w 0xa841c343b1891a 0x191c503863f0422 0x12341d886430c96 0x31403342118912))) (q (q (w 0x1472108c03d0422 0x2fc05c824d0fa6 0x844218803d0186 0x165433442a19086) (w 0x84642182110542 0xc54187873b0ec9 0xe6436b86d9070e 0x84609e803d0422)) (q (w 0x172c2bc83770ab5 0xa8612684eb0cc6 0x9ca108c4830421 0x4f21bbc6450c06) (w 0xe405843b19032 0x27e4367809907a7 0xf405f88c5102a 0xec441e8211049a)))) (q (q (q (w 0x1a7437a803d0a86 0x1dc2208c211027a 0xd7e108841106be 0x15e42ad891d00cd) (w 0x172c05c80bf018a 0xf438582f5049a 0x10461af82c3027a 0x10444238323119d)) (q (w 0xec4322860306ee 0xd7c17782f505d2 0x147a208c13d007a 0x8dc13944e38686) (w 0x28ec35f42378622 0x137414f82430226 0x9ca26ec13d09d6 0x8de18882370c92))) (q (q (w 0x137411b825f12e9 0x2fc04c85870fa6 0x314058890500ce 0xe1c1c482cf059a) (w 0x84412688810dae 0xbdc17a82e90762 0x4f401e835f05de 0x138c2ac42378822)) (q (w 0xac448783d2859b 0xf041c482b306bf 0x84409e824d007a 0x2e417a82a08423) (w 0x4f401e80c500ce 0x1ce429042a18422 0x15da1a1c4eb0686 0x73c1a185370f42))))) (q (q (q (q (w 0x19c05c82f7059a 0x84409e803d018a 0x1e842b342cd8542 0xbdc12682cd0a4e) (w 0xf406280670172 0xb361508211027a 0x174429f87b10ac1 0x31403382a1059a)) (q (w 0x93401e821105ee 0xbbc41b4067827a 0x4f417482f5049b 0xe6436b82370db2) (w 0x2fc0338211007a 0x254442403d807a 0x4f601e84ec80cf 0x198a108c5110b71))) (q (q (w 0x195a11bc4f709de 0x1982150ca7d0842 0xeda166c4ef09e2 0x25447142e9807a) (w 0xd0e01e894085df 0xec62eb84270bc1 0x1a5a15dc2bb0ce1 0xa8430b43b7807a)) (q (w 0x13d42f142a194fa 0x8dc33443d389e2 0x175c27d861c846f 0x1c3451b85e28823) (w 0x1844213863489bb 0x13f428085e289c7 0x28a427c89ee89cf 0x19a427d85e889d7)))) (q (q (q (w 0x8cc41c44ed8e0a 0x8de16682368a3b 0xb360c8811d0b2d 0x81a290c0dd15ad) (w 0x162a166c209059a 0x5c451d45338d3e 0x8f63e9823c8a7f 0x17a21dcc03d0771)) (q (w 0x33a1e9c3d3124a 0x2a0c31e45558246 0x6044e14575939e 0x1ff22bcc21d12ce) (w 0x19e4058457d82fa 0x1874213865a8b1b 0x187c213865c8b2b 0xce601e83388c7f))) (q (q (w 0x1cd21ddc03d0775 0xf419f464f807a 0xd0601e8340867f 0xcea19ec03d0679) (w 0xf4163433b807a 0xb2601e82c8858f 0x20ba162c03d0589 0xf43354663807a)) (q (w 0x5601e80148cd7 0x22ba338c03d0e31 0xf44df4679807a 0x1a7601e886e8d2f) (w 0x1f3235fc03d1589 0xf40e446cf807a 0x1a1e01e86868393 0x200237ac03d159d))))))) (q (q (q (q (q (q (w 0xf406a46f7807a 0x23601e808c81ab 0x79a0cac03d0329 0xf433641e7807a) (w 0x34400d8152807b 0x199a336c1930386 0x13f4279865f048e 0x1c2e032875a8e0b)) (q (w 0x199c27a80c50bc9 0xdd419a83990e1b 0x181432387728e33 0x1d6c25388bc8e3b) (w 0x1c7419a473585ea 0x120438c828d0e6a 0xbd430286470906 0x1c761ba88a28e33))) (q (q (w 0x1c2c32386051319 0x1814323871d0d82 0x24ec00a470b8e1a 0x42444e8043008a) (w 0x105425881a5124e 0x1de426784d3087a 0x186c323849509be 0x1c76240865105be)) (q (w 0x10c022814f0029 0x1b04238871c8e6b 0xc1429d82ff0e32 0x1814323854306de) (w 0x177a2a1c70d0e16 0xf7626d85af07ba 0x1c2e31784f50bb1 0x1c662e884f50b71)))) (q (q (q (w 0x1c762a484f50ac1 0x1cee32a84f50bbd 0x192e32584f50bb9 0x183630684f50ba9) (w 0xcfa39ec07d067d 0x1b5c4c3473f84ea 0x187c27a85d68e8f 0x150e23f85428e9f)) (q (w 0xb1a3b1c4f50cb9 0x7408047658552 0x9dc39e401d829e 0x7c40f5892c8ee3) (w 0x53452b814e83e3 0x7ac08e85088eeb 0x18bc4bf89851112 0x7ac37784028f13))) (q (q (w 0x25fc10e89851112 0x1e4e23588348807 0x18e23d0c38d0771 0xbec43c47b18746) (w 0xabc28a47c785fe 0xee23a0c2d90e82 0xb7c1dd47cd85be 0x1ff620a88c08f9f)) (q (w 0x1452400c4230279 0x2002406c08500fe 0x107409e480189fa 0x1b3e11986ce902b) (w 0xb7c17083c50c71 0x1ec61cc87b0902f 0x1c1627c87050cc9 0x191c4938a0b12d5))))) (q (q (q (q (w 0x1b2636480b09033 0xba2417cae90bc5 0x193c2f1483186b2 0xe641cd8a6c9067) (w 0xb2617282c8906b 0x179a172c3c70819 0x71453c440d811a 0x8ba0e2c19301a2)) (q (w 0x27741cc88398736 0x832421c3890eb2 0x43c0a841bd837a 0x8343ac89370212) (w 0x23c05786fd00e2 0x288414c8282909f 0x176a436c0a70ee6 0x17542ee886d1062))) (q (q (w 0x11fc1c6854909be 0x22b41f482a69063 0xb40b782f30596 0x1b2c1ce80c9021a) (w 0xab42f488cf0732 0x179c1be89730bca 0x83c42287b31062 0x81c1c680ab023a)) (q (w 0x17741c38451041a 0x1c4004832f0baa 0x2bc03f86fd00e6 0x1eb2016c84f011e) (w 0x2b41c1839f0fae 0x61c10f82070342 0xfc2ea85dd000a 0x6840b888328343)))) (q (q (q (w 0x1aec35988d512f2 0x32429486fd11ca 0x1bf447286bb010a 0x9b418d41a18bb6) (w 0x1a414187ad0562 0xd6401e89790342 0x8c19784df0bb6 0x239435d80850a92)) (q (w 0x29b20d0c02d0dfa 0xc8c06f88470332 0xf0436a8187070e 0xb0c4f3868d05ea) (w 0x1acc46a80b90186 0x1bf447286bb12f2 0xcbc47281a10d36 0x1b520d0c6fd005a))) (q (q (w 0x176a165c3c1107a 0x279c16f82cb1026 0x68437e84df0586 0xb435d80850a92) (w 0x121c2d783408597 0xc340d0807b065e 0x2a165c2cb0f5a 0xbce09188d50fb6)) (q (w 0xb2c091820d0322 0x1acc37e85dd0342 0xb2e24581a1805a 0x24c35d832f1349) (w 0xb2e16581a1005a 0x1aec165803b038d 0xb60d0802d0126 0x1a6a0d0c2c30d35)))))) (q (q (q (q (q (w 0x400182cb80ba 0x64c14d80d086fb 0xfa64e98129041a 0x2c419785d506fa) (w 0xb2c058437d805a 0xc000802d0597 0x1f841c34451865e 0x1aea36ac3990f8a)) (q (w 0x1d642bf47b38536 0xdec03b481381fe 0x2314037867f056e 0x8bc1cc8389070e) (w 0x121420685db0172 0x11444e987b31026 0x2c419784df06fa 0x1de245848f005a))) (q (q (w 0x2a415d89870b19 0x129c254821f04e6 0x24f4019893507f2 0x177457485e31346) (w 0x16c37f80430baa 0x1bc189804f0a52 0x1bf437280550f5a 0xb405880770d66)) (q (w 0x228415b84468067 0x20bc26183fb0712 0xc6424980330d96 0x4740a287ad0626) (w 0x17542ee820d040e 0x1b9402a86b30086 0x177c37e804f0a52 0x2c403b86ff065e)))) (q (q (q (w 0x15435988b9005a 0x1dc37e86e50162 0xab43554033805a 0x81c10785e50766) (w 0xc6403a84810bce 0x1acc37280550f5a 0x1dc37e802d0162 0x176a156c38d0066)) (q (w 0x137c1c682ad0686 0x2c402785290dfe 0xab603b86fd005a 0x11242f48ad90bc5) (w 0x228415b82b30cfe 0x12042f382ad0712 0x81c2f28145041e 0x1d41898319041a))) (q (q (w 0x1b9401985e10f5a 0x1dc37e86b300aa 0xcbc27284df0162 0xb7c34b402d805a) (w 0xb424885d88067 0xbbc18b81f680ef 0x83424488e5111a 0x17642ea89490412)) (q (w 0xb603b86fd005a 0x13b203bc4d908a5 0xab635b864b0876 0xd9c15684810519) (w 0x18343ad82fb06ea 0xf4c35b864b09da 0x13b430686b4855b 0x1fda15dc6b70c96))))) (q (q (q (q (w 0x150c26d865d078e 0xadc41489d90caa 0x18343ad82fb0576 0xd9c38583d30c96) (w 0xab615686b709da 0xf7215dc9050635 0xd9c1c488c307da 0x1d6c17d83750ee6)) (q (w 0x177c1e3864b0c1a 0x150c15684f50bc2 0x120435b84ed07a6 0x18343ad868d09da) (w 0xab635b84ed0c96 0xbd432587dd0669 0xbee35b83d3055a 0xcd417d83f90ee5))) (q (q (w 0x13b41e9864b0c1a 0x1c7217dc2ad0d6e 0xd0435b807d017e 0x1d8c2f0437b8e32) (w 0x1c2c3ee83ed10be 0x120439d82fb0e9e 0x1adc2a1864b078a 0xab627683d3055a)) (q (w 0x27aa1bec9790161 0xdea1eec00b000a 0x1dcc1c3830d090a 0x183417f870b09da) (w 0x1adc1e982ad0c96 0x9dc240873a855b 0x1d3c38584ed055a 0xab6276848305f6)))) (q (q (q (w 0xb6403580350269 0x24d42808a28806b 0x18dc27f85da826b 0x39409a42fb89ce) (w 0x175217fc0e701c2 0x4d21bdc5f50a02 0xab44c184d1044a 0x280c24c830087a7)) (q (w 0x1c4c26e82f50d0a 0x1036156848d0906 0x10ee2f284fb0cc9 0xab4389830109b9) (w 0xf4e1fd83d288a3 0x494426800113a9 0x18cc28085de88a7 0x1a1417a82fe8933))) (q (q (w 0x18d428085e0894f 0x7600e814c89cf 0x43e1fd810f0895 0xab43fe81a50269) (w 0x1f543fe813489db 0x61a27ac2ad09aa 0x1b64126460d81be 0xe641e282650dae)) (q (w 0x103424082ad05f6 0xc4c446424d88a2 0xb3c0a888cf0b16 0x4d408487c90712) (w 0x10f422084b1034a 0x134c206847f090a 0x9b41348879037e 0x114423884a706f6)))))))) (q (q (q (q (q (q (q (w 0x192e156824d0602 0x1a361fd810f0961 0x192c34683790269 0xc042288471037e) (w 0x12c2325c2ad049a 0x23fa359ca3103da 0x112c3598135021e 0xd1c16982ba8d67)) (q (w 0x1bc00180730d66 0xfe43b383870636 0xaac13989b3082a 0x129c206847f0712) (w 0x1144180837b0c96 0x1792169c24d055a 0x4d21a3c6390a02 0x131c34684b10eb2))) (q (q (w 0x26cc17883f9082a 0xc041bd82d30dbe 0xab4228824d094e 0x13741ba82fa849b) (w 0x60c44b80d685a7 0x1cb44f08061070e 0x98c13582690d16 0xb4c1518445082a)) (q (w 0xab41cc829d052e 0x13ec2f04183849a 0x13ec49a43758cb6 0xabc0c1440d93de) (w 0x120443384988307 0x103c26d84d9068e 0x60c38984e70552 0xa8c169829d088a)))) (q (q (q (w 0x60c389847f049a 0x1c4c08784ec8307 0xb4c0c183bc821f 0x98c134826b052e) (w 0x16a41394183849a 0xab40c1824d094e 0x1d6a131c2ab04b6 0x137417d83990db2)) (q (w 0x93412d82ab04c6 0x271c17d424d855a 0x1e2a131c24d055a 0xab40c189c706f6) (w 0x60e13184a7049a 0x9362b184fb0d75 0x13fc2ee85d504e5 0xf1c03b426386ee))) (q (q (w 0xa5e061818280ef 0x136c26c8361080d 0x104c207837b0db2 0x139c23f8347078e) (w 0xab427a84810932 0x1c4c0c182fb150e 0x6416d4407852e 0xc4c06d804d006a)) (q (w 0x9cc146832d10c2 0x12c41fc843f0906 0x8b40d48481080e 0x4d451884d3021e) (w 0x2a1c27a84150826 0xa5c38982fb06f6 0x6615686d90306 0x60c17c82f705f5))))) (q (q (q (q (w 0x1362298208806b 0x120422584cd02ee 0xe741fc89b302f6 0xd40c182ad0dbe) (w 0xbec1bd82ff0e26 0x1c4c24180350032 0x5ee38485d8821f 0xab400c8399021d)) (q (w 0x14043084019806a 0xed201ac0190bae 0x322087c6df00ca 0x12ac1e941838702) (w 0x6a617d8713088a 0x1ec104884d0161 0xbec1aa8183067e 0x207401a8aa904ee))) (q (q (w 0x60e389847f055a 0x60a116c9d10249 0x6423f88a1099a 0x104c1b0836b082a) (w 0x1c4c1bd82ad05f6 0x6a4087826905fe 0xbec38982ad0932 0x1c4c240837b05fe)) (q (w 0x2a742808530821f 0x60e01a8019008a 0xdec1b984410e0d 0x1c4c17d82ad05fe) (w 0x21a417e41a9821e 0xdec087837305f6 0x119442d428d85fe 0xe1426784e7061a)))) (q (q (q (w 0xc1c15e88d709b2 0xab400c847f068e 0xaf44c084990e26 0x640d4828d060e) (w 0xdec1b982fb0e26 0x43e087829d05fe 0x5ac0b8898b0269 0x4d617d8713055a)) (q (w 0x1d6a0d4c043058d 0x177c27d86530bf6 0x44126428d821e 0x43a126c007001a) (w 0x34c4b942978786 0x29ac29e40d388c6 0x84214ec5270a52 0xe6445042118fa6))) (q (q (w 0x43c156874b057b 0x1032183c24d0032 0xcb607380e101ca 0x16e21b0c3a90a0d) (w 0xc1a1c0c5cf09f6 0x229c156832d06c2 0xaf41564307821e 0xc1c1b388a70032)) (q (w 0xa5c0324367821e 0xc1c1b382ad0752 0x12241bf4065821e 0x1942278543114e) (w 0x43c05f82a3021e 0x194c27d85de860f 0xa5c183844486cf 0x1dc4243828c852f)))))) (q (q (q (q (q (w 0xe0400c841106aa 0x934196874b02f6 0x43c032844f0a86 0xcb41b8855f051b) (w 0x1942278543049a 0xa5c209848b021e 0xa32183c065055a 0xc1c27d85490916)) (q (w 0x150c126832d06e2 0xa5c209810f089e 0x1c1a032c065055a 0xb4c13183a9056e) (w 0xab426e810f06de 0x98c1d4838900ca 0x43c16984dd06de 0x1862032c2ad00ca))) (q (q (w 0x43e00c85d709fe 0x136c24181a90575 0x11fc154830905be 0x1941e280190186) (w 0xbec1cc838709ba 0xab41cc8389055a 0x9dc16241a985f6 0xa361cc838684c7)) (q (w 0xe1a14bc2ad0e26 0x194451830d0782 0x60c44e42d3855a 0x28c40d384b08307) (w 0x126217dc065055a 0x120c2408aa90306 0xec49c4183802a 0x12143d683078012)))) (q (q (q (w 0x11fc00c82fb0716 0xbfc1c386df07f2 0xc3414b82d306f6 0xac2169c2ad0352) (w 0xab41d080190ae6 0xb4c266838b0613 0xb4e156830d070e 0x11fc1b7c485060d)) (q (w 0x1b7c1fc82fb0e26 0xe84158837b05fe 0xab40d48713070e 0xc2217dc38b0032) (w 0xe1c1c582fb099a 0x120c18d42fb855a 0x24389847f04d2 0x6415684130562))) (q (q (w 0x12c40d2836e8613 0xc24139847110ca 0xdec17f80190562 0x1c4c032847f0826) (w 0xbfc3c54309855a 0x1fba1b7c2ad06f6 0x120c450831b099a 0x9a4389847f0032)) (q (w 0xc24156841306de 0xf1c40f8aa88613 0x1eac24c830f068e 0xfb41fc83f304e6) (w 0x136c20984e70612 0xdec17f87130352 0x139a184c2fb055a 0x206c1a3846510b6))))) (q (q (q (q (w 0x21e436f87ab0932 0x1c4c26c83f907e6 0xd1e156837b05fe 0xb7c17e81350305) (w 0x6a426f8445088e 0x133c238837b05fe 0xbec1a38713055a 0x4d618481a905a6)) (q (w 0x226403a81450419 0x111c241831b0576 0xd1c23f8135073a 0x6a415682fb0612) (w 0x228a09ac71305a6 0xc1c34d4183887a 0x1f1425881a50712 0x121423888c5061e))) (q (q (w 0xe6436b8387130e 0x19400c83d70306 0x4d42a1844f055a 0x11c41d341838352) (w 0x133c1ec874685f7 0x194156839905f6 0x60e0c181a9026a 0x53c14e81390029)) (q (w 0xb1c08d80430e6a 0x136c26c848f0816 0x4d40c180c309be 0x146c0ae823a8273) (w 0x157c29e8469013a 0x125c065819b0bce 0xf441a0833908b2 0x136413b83c700ee)))) (q (q (q (w 0x30c16984b909be 0x4d41568183017e 0x4e4154838880ef 0x103c220807706ce) (w 0x133c0bd820f06ea 0xc74191830f0f8a 0xa5c1e2898705be 0x60c196824d0732)) (q (w 0x4d415680650352 0x93441e898680ef 0x4d403281a9065a 0xe640c180770876) (w 0x24b203bc135055a 0x2624258409d92da 0xf1426981a50197 0x1f1c1e2413588e6))) (q (q (w 0x19415686130bda 0x43c00c8411006a 0x55c11d413980ee 0x5421a894482bb) (w 0x26dc25881cd02ba 0x4e42078415087a 0x185430b820f078e 0x11c4240852d09a6)) (q (w 0xf144c38135060a 0x175c26f84db09b2 0x17b430984110a86 0x1dc08780350032) (w 0xd200cc2ad00ca 0xab403b80190732 0xd6512813c8033 0x1a32032c0190279))))))) (q (q (q (q (q (w 0x1a14007850b098e 0x143c33c856c80ef 0x11c4346410f8a2a 0x1a143eb800504e6) (w 0x23a438f810e826b 0xb641578077026a 0x120c41d847f0032 0x4c0ab87d080ef)) (q (w 0x43e28786bb0db6 0x3c34684c90411 0x14400a8453021e 0x1bfc030805700ba) (w 0x121434280770086 0x2312028c4810906 0x12c203bc2730dbe 0x36c03b83f90eb2))) (q (q (w 0x1204241883b0d0a 0x290a028c05108e6 0x8c058413580ae 0x4d4028805d05b6) (w 0x4d64d9887880a3 0x20ec09a841500a1 0x280c34284810906 0x4e61ec8a6080a3)) (q (w 0x6436c87a10c61 0xb7c00c83b882af 0x5742fa86de82bb 0xb7c17a815705e2) (w 0x5ee212863482bb 0x4412d8873021d 0x43e0038259001a 0x27e403809f121d)))) (q (q (q (w 0x4e4475810f0b41 0x60e17c848509a6 0x1dc0cdc88d0419 0xb7c17a815705d6) (w 0x120c229847f0306 0x4e42678415026e 0xbe41788485021e 0x120c04f41a982ba)) (q (w 0x121400681390196 0x8ee37e8014813f 0x133c20a84410139 0x4e406581a5094a) (w 0x8ea04ec8eb00c2 0x5740c1809d0352 0xb7c17a848502ae 0xbe4087813882bb))) (q (q (w 0x1de03b80d68273 0x121403b80030335 0x24d433a801280ef 0x1dc00c800f000a) (w 0x69420a812508fe 0x32c267810f039a 0x27c04e823b0272 0x55c0ae838d0306)) (q (w 0xbd417c82df090a 0x120402882eb05e2 0x175c118813c80a3 0x6402884850b7e) (w 0x1de24080510696 0x14403b847f1521 0x1de266838880a3 0x18ba04ec4f10279))))) (q (q (q (w 0x122c525409f8f02 0x4e6107823c821f 0x2aca0abc38d05d1 0xfdc225415d8446) (w 0x66e47c85508307 0x6a6092884d0801 0x1b4a111c2e70771 0x7c144423d823a)) (q (w 0x85c10c8508803f 0xa2618c80ce849b 0x4f204ec4b50139 0x1e8444042979356) (w 0x183c05880850d5e 0x2ec29782e7008a 0x16942e0819b114a 0x18ba022c4fd0086))) (q (w 0xe341c9840f10aa 0x56c17383b90872 0x2dc2b880c10a5e 0x1142ec84fd0846) (w 0x458b4a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1026919682631073927),(5,1026919682631073931),(7,1026919682631073939),(9,657604719695413264),(10,11677450286),(12,1572993),(14,8486322025807343861928),(15,963883583378350223),(18,128106460790951),(19,119309226336310),(22,12885426239),(25,114907086069848),(26,1035898291227181103),(30,111059265134680),(31,111611974123661),(34,64684246747913955203268623),(38,8486466158038722396332),(40,9335174030109896605774),(50,105561304449086),(51,14430101639),(59,139104127369405),(64,6789226075724599992467),(65,68916704763853643288092819),(68,118207634554904),(70,74961887142613322904313953),(77,3210012722792375926809),(78,563012083211132990),(79,76170222351150773231550512),(80,119309225959487),(81,12416393279),(82,8892380109248801398926),(83,8412728729037776216258),(101,626472924513770026206316077240),(102,1026919682631073959),(103,873792345753075846),(104,873796743799586950),(105,74962403921707350382624946),(106,136352395354240),(107,873791246241448070),(108,873793445264703622),(109,873797843311214726),(116,107214464712872),(124,1040432130981970062),(126,100067437764751),(127,6973693518111499796614),(128,1035927981128999046),(129,968379483135492160),(131,1035927981732978822),(133,1116998273120706712),(134,128104850071694),(135,1094492370080809017),(143,8892204438074592379026),(146,95669055742090),(152,76473708765688919074701489),(154,626472924403067048163364405442),(156,614075387945824867925214232623),(158,70376932360254),(159,34156212967058508257304590),(160,9335169527061702738093),(163,1085463728604979342),(171,121504625598552),(174,963874235381686358),(176,8486322025257252274310),(180,96218878451854),(189,123152752238688),(192,1139544862250991793),(193,1085494517749383337),(194,1080963428250927248),(197,4538425991329451671570),(202,74962256289190918019350625),(203,76473708765660331235451051),(204,1089971177462849682),(207,1116998823144915064),(208,1089988767366856783),(211,139104060121269),(212,7896026214348925264024),(220,133056342933615),(222,12416639146),(223,139104597278893),(224,8412728724089973891266),(226,62569069326014808942002314),(227,12282314903),(228,869295341987176495),(235,126456723005504),(236,74961665921321318558793817),(237,1080977169931051089),(239,430849077464688698886375981085),(243,316949526463956654769092149304),(244,869296444452053116),(248,75264044855604722401665196),(251,115460466196618),(252,14429921343),(254,1116994424628682904),(257,103366241108115),(264,1116998272919207993),(265,76171477306276163790143656),(266,1035951073422860384),(273,576522881220706321),(277,1139543762806513837),(278,1089988769246183595),(283,138555110064257),(285,105565331505198),(286,12953444525),(291,139104932995265),(294,963876435814318166),(303,1982691),(304,14942313105852063088706),(305,4058747614811845681226),(306,1035951623716331725),(316,76473708738656327737770163),(318,69823878752919380542677186),(320,8855301946026721869968),(321,114363102445743),(322,1049399193229639718),(324,8966067986008321900678),(325,1035941177416278150),(326,16980386002),(327,1035945575865442438),(328,76473708765688919074701484),(331,64684615718832474428391510),(333,1089988767366897803),(335,1117024664621293736),(336,16107815023),(344,113263389532298),(349,1089988771796639886),(350,76473487328184548854448332),(352,100615448510488),(354,495439944778072134),(356,4169459600052776476686),(357,8929187984468851376263),(358,1094500066394497192),(362,74960116115567355575648304),(370,61357486868970853215559722),(372,70375254491224),(374,8412670175645416308881),(375,968380584526274698),(377,1026919682832187531),(382,8892357580805304238225),(384,1139543211977146575),(385,517972787932512298),(387,1089982722469167243),(397,1089988771796639890),(403,139104597409985),(404,139104060383445),(408,5030567478077582940749641472786492),(409,8486322025257252348046),(410,1085491220020134095),(411,113809252540462),(412,48384350765126),(413,396364601467912214),(414,48384350765078),(415,48384350666774),(417,576514084792033297),(420,576514084523597841),(421,15436726383),(424,896316391606640786),(431,7896134317234737037464),(432,9335169527061703041229),(433,626472622208469595058162983050),(434,8486322025255373201542),(436,14429864111),(437,9187505488733100589209),(438,8264798949191549976654),(441,1026942225639678146),(443,1080980472493310064),(444,139104932823221),(446,96768768458887),(463,1026942224498704541),(465,62128917282895),(470,623996740801408964641623384151),(471,62128917250127),(472,113262583472192),(475,563017031013376062),(476,70375254491216),(477,70375254458448),(478,72846193301955953345216706),(484,133603280724138),(485,4612231017210728382493),(486,15906513073),(487,13282155690358707970088),(494,68915929865478614002499726),(495,113813011087535),(496,139102986346675),(497,8486466158039661658246),(499,869294791224598582),(500,73147908166947557392638086),(504,62569327575904597452873782),(512,963870386017124491),(513,1139547607875846319),(514,74959009283906837427200087),(516,36876480744838482845556778),(523,16980263069),(524,131957301805228),(525,138554371711148),(537,9334926300240594157702),(539,118209782341771),(550,9298240000218438680622),(554,1049409090042396728),(555,121502545150015),(559,846778446986461247),(567,9335147007960497430700),(571,508960090112909329),(572,1117027414004367540),(573,134706416558269),(574,136355885326525),(590,544999333096521784),(601,9297969755651815989363),(606,851280396406726710),(607,100067236323391),(608,1085468127255666827),(609,76473450448211047400054960),(610,38690238463185095320150045),(625,123159127646304),(629,9150593965844059193473),(641,9298028306845622304814),(642,436896998114123801),(643,9335169527061703000269),(644,963869287847886934),(645,14765154446),(646,1802323),(647,1035908187906162790),(648,1116998270905163831),(649,4464548950739855573017),(650,1089951383434608754),(651,1080944184179867760),(654,576522879072960559),(656,1135039612752101545),(657,1884387),(661,14765711507),(665,1094481373756997766),(666,76472675504764834313732152),(671,1085463728806281351),(672,7895909108658951888924),(682,873794546454118534),(689,1116972981198831736),(692,945861485401178176),(694,80273610948714),(698,138554573062273),(700,76473708774696118665003160),(702,8892357570357997478059),(703,101167352111251),(704,76171477306276165937881288),(705,14430060686),(706,4340792216068984735397028978540558),(707,116009685147786),(708,927821796849270862),(709,11946803338),(710,8265006132368071917718),(711,100615448510550),(712,596756015529623169253990858921),(713,16308846739),(714,136353267253359),(715,1026919683100868776),(716,139104597278913),(718,873796194043773062),(727,8486466157489234174016),(774,8855301946026721902736),(799,138552290541679),(807,62128917250065),(817,563013182722416702),(821,68725986951197),(822,58639654565881044645634186),(823,113813011112078),(824,563003285641371677),(825,131956831797359),(826,576496490189807633),(827,4058747620858488348719),(829,1117010361103884343),(830,851250702679785528),(831,9335169527061367455956),(832,1135040161366630486),(833,72846340947976033335263408),(834,16175112400),(835,576527830096863294),(836,4464575972337149952047),(837,68916778559838786648817806),(839,33249260347934903160397866),(840,1139536062332600459),(841,544997681681326127),(842,873798944500670602),(843,66526963761232),(844,16108011631),(845,1089988771393454218),(846,576523981604872254),(847,1094481374092542086),(848,14429905038),(849,13892903047),(850,4612231016111619637304),(851,72846340956976084891861126),(852,139104596893867),(853,995401079087431744),(854,1135006073687965820),(855,963850593868234838),(856,819733752497750062),(860,1134987379708313724),(861,864771402066083904),(862,1008886590141939808),(863,74961001559291693955293276),(864,9335079445721964413122),(865,1013430876934627529),(866,14765646029),(867,16980238541),(868,8265073695708331311254),(870,1008884938055467054),(871,549501284328677423),(872,16308953258),(873,12953428138),(874,9335142496116277739666),(876,16980418780),(877,819735405792378934),(878,9150548936445525671993),(879,1139536064882999490),(880,9150593984536427307062),(881,4722911482202070376473),(882,13892968598),(883,7896075762191498395694),(884,810743601982406702),(885,113261912383542),(886,16980123826),(887,16980418748),(888,113811266068650),(889,12617900171),(890,76171477310785256680177726),(891,576529478290440221),(892,78624410157102),(893,11745280139),(894,105565331505215),(895,864791193610469439),(896,1085473625686343855),(897,126457662529583),(898,1089977221353717857),(902,1135040162104877170),(903,138555109933185),(904,136355549806721),(906,1117015865105063990),(907,1035945575462789254),(909,1139544311153000629),(912,1117019166458519654),(913,11812593803),(914,113811266068619),(915,9150670557827942449320),(916,4722911454162846187575),(917,9334926295292053635206),(919,16107552879),(920,1080969475363045439),(921,123152752181295),(923,1080987070167130256),(924,562985691710423069),(926,396364600662482969),(927,109407313256470),(928,73148535419309650628165746),(929,1013428677575835851),(930,113259899117592),(932,4612235521360111566877),(934,8486466158035635101830),(936,9298244482376448442537),(937,7637866382803025838144),(938,12282314894),(939,1116998273120780461),(940,1515701),(941,9187505493132019597506),(942,16711041110),(943,12617965715),(944,68917073721256964645314754),(946,914291202865094670),(947,8892357580805304344770),(948,195),(949,9150454357005060964520),(950,133605092581515),(951,8053899350),(953,1026944424931295426),(954,8597218666330316988586),(955,1049409090042626104),(956,8053997654),(957,138554371571884),(958,9298244508217052102828),(959,1116998267818156087),(960,563012083009585200),(961,7651115062),(962,1040449725315760270),(963,36876480744837932821069866),(964,75263528346765710664368214),(966,11745304711),(967,38690238463192243689455676),(968,38690090862213657396699161),(969,1139547611231690945),(970,106115221528747),(971,3800466176732373311510),(972,4612194984015663169596),(973,12282085511),(974,936862532081139847),(975,12953460906),(977,36573806464468972835561497),(978,72846488431803294284234808),(979,1085485721589465289),(980,4612235524110098907218),(982,14094549130),(983,97318457401487),(984,76473487310115168118865999),(986,783709904019308590),(987,4722911454162846146608),(988,67624327675960),(989,3800308533151081578543),(990,932356185352691847),(991,819708464468508697),(992,1116999922856960055),(993,73148129617964379789705419),(996,133055269953675),(997,544971293200973880),(998,114907555831900),(999,114907555831896),(1000,463901001410535438),(1003,1085481323139809415),(1004,103915594293390),(1005,96218677321870),(1007,576522881220673615),(1008,1103514963975757970),(1009,4722911475605671706649),(1010,1085473625686335657),(1011,4464621029226963206169),(1012,67707557569797681046585496),(1013,932341339932147846),(1014,114363102445713),(1015,13557530771),(1016,436896997308817433),(1017,680091928083611711),(1018,4612231007312841777177),(1020,436897547668676625),(1021,133051108515864),(1023,36573806464478319221088278),(1024,549501283456237615),(1025,9335169527061367455961),(1026,544997684231815238),(1027,13892763787),(1028,8301998703555248275590),(1029,8301998703554912698502),(1030,1089955232597753970),(1031,833236307928842344),(1032,9335079428127026675880),(1034,576527830096896062),(1035,73148129626917696531210319),(1036,76473487139010271941820530),(1037,1139544862318362829),(1038,139104463011997),(1040,1139544312227045589),(1041,72846377841457033391915177),(1042,12953469085),(1043,14765629579),(1045,544971293200973849),(1046,576496490122706969),(1050,1013431425079607474),(1051,626472924366137526820678467778),(1052,76170628665955890754912428),(1055,106115221553325),(1056,5132063720829625326867595944067266),(1057,4564042347237483773319558349553798),(1058,113259832303754),(1059,1139544862251253964),(1060,12685058218),(1061,11745280135),(1062,95669055742095),(1064,132506990485703),(1065,16308994195),(1066,139104060408001),(1067,1482922),(1068,127008626122806),(1070,6715258910908740976686),(1073,824254399454986286),(1074,16980287676),(1077,139104060407965),(1080,113811735830675),(1085,72542338402951824741023856),(1086,132506990485680),(1087,130305953980554),(1088,14765645963),(1089,136355885252787),(1090,13892763783),(1091,139100167717002),(1092,16980123818),(1093,1026934528051527822),(1094,1089975025887764626),(1095,1085495067505189033),(1096,11946811531),(1097,133053122166930),(1098,1085463729074946190),(1099,14161395859),(1100,1089988771796639918),(1101,1139544862318100653),(1102,463918595744325646),(1103,120960105152650),(1104,8929215041255417430220),(1106,10268860558),(1107,1777877),(1108,133054732320879),(1109,1139544860908953803),(1110,932341891634348177),(1112,109413622153383),(1113,139102986313901),(1114,1049465169229701254),(1115,1139511322716823690),(1116,113261711351946),(1117,1040428282691272873),(1122,14765695123),(1123,5132024102818842691042497226948744),(1124,9335092958169510043847),(1125,136355885244596),(1127,1139536064144801986),(1128,8744306190573187645482),(1129,1103514961828012178),(1130,11745468558),(1132,14429610126),(1133,4722659250934311739417),(1134,139100503261331),(1135,133056343007334),(1136,8265109701964690702432),(1137,873796744135131270),(1138,133053122207883),(1139,869298643609649198),(1140,7158124910807975280774),(1141,13893132463),(1142,72846045570359781437407376),(1143,1089977224910946450),(1144,98967590600810),(1146,5030567478077582940749641472786480),(1148,508942495712141337),(1149,76473487377709849090875538),(1150,132504104665261),(1152,4169459592354651783182),(1153,8929233005619100483672),(1154,14161174670),(1155,16980197533),(1156,84122774093878),(1158,873801694084939910),(1159,963870386017198219),(1161,1135039611141693582),(1162,127007553347719),(1163,1026919682631098536),(1167,1121528814205796553),(1168,14429839495),(1169,133053792870464),(1171,1089970077414260850),(1172,8412584591307564245127),(1173,8707800051580771631158),(1174,8412526042313250930856),(1175,12617900205),(1176,9335169527061367193780),(1177,16242221179),(1178,864790096045736000),(1181,8412548562510410989710),(1182,1135039612819210412),(1183,97318457401482),(1186,101716571013289),(1187,118209245241482),(1188,14429839531),(1189,7084360467906450227263),(1190,16979959978),(1191,1089974476131958930),(1192,62266837853094002279137414),(1193,1089974476333301906),(1195,1008906383766847551),(1196,4464634536725028732953),(1197,1080963977804906559),(1198,963870387493060671),(1199,1139547611231781052),(1200,510089329938044392780948045871),(1201,436899747228803097),(1202,819750799357239312),(1203,1139544862250991788),(1204,139104328556725),(1207,1035933479626129471),(1208,7084369478404239851583),(1211,1040445325188653191),(1212,96768768532615),(1213,9335115476166841483452),(1214,16979935389),(1215,139101174431920),(1217,139104932954293),(1219,72846193360509896266252482),(1223,117660696969302),(1224,9150548930945954291766),(1225,8855378519866314449039),(1226,1117015863091470423),(1227,1117015867252736089),(1228,1035908187906162799),(1229,1008923974476578905),(1230,8929233021562488823895),(1231,96768768655499),(1232,64986920929199874894807174),(1233,1135044011469701289),(1234,133055269912715),(1235,6457112607209724887118),(1236,873801693548175494),(1237,963875885588070463),(1238,8892199938323725557814),(1239,918845935957803149),(1241,1121528814205788361),(1242,529896674458371435459724976214),(1243,927840490828922958),(1244,62126769504303),(1246,16980533461),(1248,131957301805227),(1251,16980385994),(1252,74960522106096258035064984),(1253,563003285641355293),(1254,1067478468093370536),(1257,1089988770185797766),(1259,16175112368),(1261,133055269429387),(1262,873801694085243014),(1263,797205861105492048),(1264,132505044328583),(1265,7158160955548516860042),(1266,8265069165717538734161),(1267,936862533691826311),(1268,9150675058121249792105),(1270,8412584591307564245134),(1271,1116991675178483832),(1272,76169410694411529608495152),(1273,1026934527514230923),(1274,9298249001915302977622),(1275,132506722083019),(1277,4464580493529500287001),(1278,62871780364736984255660168),(1279,8412584596255299461288),(1281,13960339651),(1282,4612194984014454849553),(1284,76171477310752275358351477),(1286,8929151952371149840465),(1288,869298094524981417),(1289,1121502422705234089),(1290,563012082338488349),(1291,4612194984015327404061),(1292,4612122915424226746393),(1293,1049405239536902200),(1295,9335174029558261653676),(1296,75264561540101164989128888),(1297,16980025522),(1298,15435948079),(1299,4464630041924447559750),(1300,1008905284121591904),(1301,810742502202146832),(1302,1035926881885814886),(1303,8264704362053093933118),(1305,15906603213),(1306,13825335343),(1308,12617703571),(1309,792729753027199111),(1310,15906218154),(1311,16309256339),(1312,932341891634380939),(1314,4929155430059324588629905216356412),(1315,76171514199765414411894955),(1316,8892294512816187367510),(1317,8966081495708430155833),(1318,126458199400534),(1319,544971292731105297),(1320,9150593984534414016592),(1321,1085473625216540847),(1324,5030614526448536971179495672152150),(1325,1139547611231649980),(1326,117655193960495),(1329,1139544311153205436),(1330,1085495068646301872),(1331,806210858115325990),(1332,9298244508214971719851),(1333,66524816007216),(1334,1135012671294685340),(1336,932341891634348167),(1337,932341341543014539),(1338,16913416315),(1339,1121528813870096557),(1340,932341341542989959),(1341,932341341543014535),(1343,138553498493024),(1344,1135007169910759478),(1346,553978492321456153),(1348,864786796167815192),(1350,1139533863711998048),(1351,73146948882210880102973612),(1352,133054732394574),(1353,131955220668463),(1354,614073270923579871696358178863),(1356,130305953980587),(1361,1008911881324986431),(1367,138554572234864),(1368,16308994229),(1370,810742502202245148),(1371,1080962878159519856),(1372,1026919682966642856),(1374,133055269265494),(1376,869262905857409130),(1377,9150512885652569923662),(1380,9298275991627162722397),(1381,9298086840441269624910),(1382,9298122867041077305433),(1384,12281905238),(1385,16443474133),(1389,8855401009271242760281),(1392,103366509650090),(1393,138548666654744),(1394,117656133787734),(1395,1089977225380692082),(1396,4169428079254035374094),(1397,16980418785),(1398,873798945037435014),(1400,1026924081415815336)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576113 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6405f882d0aa1 0x56e06285d902b2 0x16942e080450c42 0x17640ac87d0808b) (w 0x11406085a50b82 0x4fe211813e8337 0x161214ec0c50031 0x170407680450336)) (q (w 0x1162d2842312ba 0x56e2d2815b0b81 0x257455e88010b49 0x18840228625090e) (w 0xaac13e404582b6 0x56e17682d905b6 0xe341cc83a30c41 0x9f603a81988337))) (q (q (w 0x18820cbc1970411 0x4f2156c0c50fce 0x62c24d42c792ba 0xfbc121816302be) (w 0x18ac036847f0c5a 0x4f40d881b50c4a 0x121c0878625083e 0x26ac00c85c10c56)) (q (w 0x2af440a406d8bb2 0x58e227815f8c4e 0x1b603680191356 0x25620c5c4fd131d) (w 0x1194239862d0cf6 0x188405e855112ce 0x59c284809f018a 0x10c40aa816d0dce)))) (q (q (q (w 0x14bc1738627026e 0x27e06286210182 0xb4e0c583930445 0x15e4175c46512b1) (w 0xb4c31787890c5a 0x15c4218824f039a 0x14bc05e8551016e 0x27c06286210182)) (q (w 0x18ba169c5c1008a 0xb4c176c21d136a 0x62c0b180c50c42 0xb320b1c62700da) (w 0x1f9c316818b9426 0x1884176824f039a 0x27c05e80c50aa2 0x189431386230b82))) (q (q (w 0x27e022862b090e 0xab20c5c6230315 0x18b405e85510cf6 0x121c31285c10316) (w 0x58c022862b0317 0x1b431382ed00da 0x27620e809c855b 0x18b423284f70f21)) (q (w 0x121c31284310af2 0x31c04e862f0aa2 0x1b404f82ad0c42 0x170431381630c56) (w 0x189c04e862f0f26 0x1b40b1809f0c56 0x112036c2ad0c42 0x11cc55c409f8316))))) (q (q (q (q (w 0x265c4b384031426 0x2af451783bb0c5e 0x10742188623013e 0x2f4104811d0c4e) (w 0x13f4060852f05ce 0xb4c02280c50c42 0xa445098916813f 0x58e08e89670346)) (q (w 0x189c06282ed0c41 0x38c50f409f813e 0x183c0cd85348317 0x5540b2852f115a) (w 0x3ac11f8243041e 0x12d431785d900da 0x18941f7841d027a 0x644d5815f090e))) (q (q (w 0x12dc3bc8045013e 0x644d5841d027a 0x640af8a4b013e 0x116313809f1356) (w 0x54422582d107d5 0x29241fb80f300db 0x29ac2e0409f8a12 0x66e0d3893082bf)) (q (w 0x18ac3128a4d0811 0x1a6a0d3cabd0c4e 0x66c20982b10fde 0x8240918495049e) (w 0x27a156c175043a 0x8ac15682d18eb2 0x69c10e8175049e 0x82408d819b081e)))) (q (q (q (w 0x5d40cdc21d049e 0x114314815f0bb2 0x13e44c7415f892a 0x1662156c019034f) (w 0x66c31442d382ae 0x57c0aa8495008a 0x18a43ab82d08337 0x1e40d642d1808a)) (q (w 0x27c110818f08ea 0x112c2238767082a 0x17c407d83e50d5e 0x81a03cc7250c46) (w 0x27c3578221031e 0x5340a8811d00be 0x125439282d100f2 0x57c0aa80450c52))) (q (q (w 0xa5400f40798336 0x3cc0c1815107d6 0x109c09e401f87ee 0x2af431380790c1e) (w 0x1e60cd89ab055a 0x1e404fca4d0279 0x2af4156819b1356 0x26ac00c809e80f3)) (q (w 0x1143148247013f 0x2af403c862d0902 0x57e1ed876e80f3 0x24f20cdc8f50bb1) (w 0x17620d6c447147a 0x17040aa817514d6 0x296214ac0450c52 0x82445d81ad049a)))))) (q (q (q (q (q (w 0x12540228629052a 0x1c02156c62f09de 0x542168c24d101e 0x18a449e806107ca) (w 0xa5a173c11d008a 0xb9c307842705a2 0xa54290893d07da 0x27d431382ad023a)) (q (w 0x114314815f09de 0x57e03c86810c5e 0x13bc08e87771279 0x24f214ac1750c5e) (w 0x5d400e877501ba 0x15c41e58620855b 0x1544107821b018e 0xa540e681d3049e))) (q (q (w 0x18a42e08175055a 0xa5a063c62f008a 0xa5631784ef149a 0x1e4340862b018e) (w 0x268c00e40c782be 0x1e4340809e852f 0x93412742ad82be 0x188c08e89a303e2)) (q (w 0xb460ba829702ea 0x18a4063862d055a 0x31e0af8079008a 0x27c02282d10c51) (w 0x31c31784670c5a 0x18ac03c868102be 0x7443e5407984be 0x31e527852e813f)))) (q (q (q (w 0x169452e8079058d 0xb6a03ccabd00f2 0x4f207ec3eb01fa 0x13cc4c7415f8852) (w 0x69c31642ad8032 0x18a4156862f048e 0x1e603c8019008a 0x294434183c114c5)) (q (w 0x188c2f8844b05be 0x93c08b81ef048e 0x1e4284821d02fa 0x1c9a0d3c0450c52) (w 0x37420a8179090e 0x114314824700f2 0xb1e0c88a2283df 0x69e03c81ef034e))) (q (q (w 0x28ea0f7c0df0599 0x82409186af00b6 0x214c0f785091492 0x11431480790c46) (w 0x64522807883df 0x83c0d385d91356 0xbf406341ef83de 0x31e31185f10f4a)) (q (w 0x14bc0aa82fd0895 0x9cc1fe8a4f0486 0x1b74063841305a3 0x17c4235846d0c5a) (w 0x11431486230b82 0x17644d5801900f2 0xb9e0f785a5034e 0xafc31185f105a1))))) (q (q (q (q (w 0xe742d284d109a6 0x113c3bc81d109a6 0x644d585d90cfa 0x1143148079034e) (w 0x14241738a4b0b82 0xb1c0f781a700f2 0x1b7406341ef80f2 0x257c23685a50c5a)) (q (w 0x89420a889b125e 0x11431485c103de 0x17644d5801900f2 0xfec19840c7834e) (w 0x18a4063862f055a 0x57a0d3c5d9008a 0x1ce431741ef896a 0x43c0ae85710bb2))) (q (q (w 0x83c0638079034e 0x18844cb86f6821f 0x18bc15680bd018a 0x11431483fb018e) (w 0x43c126821b0ae2 0x18b433d89fa821f 0x3141fd85510c42 0x43c4d5824d017a)) (q (w 0xfb402286290b82 0x25740f785a4821f 0xab40f7862682bb 0x84a0d3c0c70c5e) (w 0x45c0f8824d890e 0x25740ba8701125e 0x11431486231356 0xb1e08780c700f2)))) (q (q (q (w 0x24bc12642d1834e 0x31c03c82d1002a 0xb1c08780450c52 0x31c3808294849b) (w 0x18a41fb862d021e 0x43e1268117008a 0x18bc156842d0279 0x43c2d282c7018e)) (q (w 0x11431483f70c4a 0x31c3178ae5049a 0x1e2087c07908fe 0x10b4347424d88fe) (w 0x540ba819a852b 0x43c0aa824d05a2 0x31c31782ad058e 0x18b2087c0450c52))) (q (q (w 0x5d42ec847f14d6 0x1e402286290b82 0x18bc156815d02aa 0xa5203cc627018e) (w 0x8d40d3415d8236 0x29a40d6419b8b82 0x18a4063810f034f 0x66c2d28079008a)) (q (w 0x1e614e8714808b 0x1b6c4de89e104e5 0x4f425b85cd147e 0x104c44080270142) (w 0x1e42e283990602 0x16e417a8a030b92 0x28409e40c7818a 0x1e419a8027804e))))))) (q (q (q (q (q (q (w 0xe6c2628566821f 0x174425a810f071a 0x172403c840f018e 0x4f2063c0c50b72) (w 0x244c15286ff07e2 0x174425a810f0ee6 0xb0c2e480790b8a 0x111406285b91406)) (q (w 0x2102087c2f5018e 0x200c19482a3090e 0x111408783990602 0xbd450185c5018e) (w 0x43e22f824e818f 0x4241847f0d35 0x40d0419b8006 0xadc33f41a18006))) (q (q (w 0xc540cc41ad8562 0x1e4174424d862e 0x21641c685c30902 0xa9617485c28547) (w 0xab6246873f0089 0xab416d83c10549 0x2c403d89091322 0x120403c848d071a)) (q (w 0x1742152c2b50562 0xe642dc86fd0cc6 0x1ac421482a3018a 0xac416182a500c2) (w 0x172424385cd056a 0x170c42c82e88547 0xe4058890f017e 0x1e4246838d0546)))) (q (q (q (w 0x1e416942a38902 0x170c1ac847f08ba 0x81c1778045018a 0x24242a385bd043a) (w 0x6a45298180854b 0x664469897f01c6 0x16f415282ef12a6 0x87410380711112)) (q (w 0xec2c1890e854b 0x2bc44482a5055b 0x13cc37b42a5817a 0x159c15285d1056b) (w 0x3142e187bf016e 0x1742152c0bd0a8e 0x13cc03c85cb048e 0x24447286da80f3))) (q (q (w 0xcca163c489012a 0xb4609188e5090e 0x34c169c47d070d 0xb92176c47f05cf) (w 0x46c2e383e3084a 0xbb42e684b7041a 0x26a447186db00e6 0x18416885c9058e)) (q (w 0x222a172c5bd0dca 0xe1c2de85c50546 0xb4436d807305ca 0x61a151c0610dca) (w 0xfaa0c3c443021a 0x1e1a172c48704be 0x171c21285cd096e 0x32425e82cc85db))))) (q (q (q (q (w 0x11fc2e280c702e2 0x174441081c0818f 0x172c3f386a50b86 0x173c4c88211018e) (w 0xb942e382ed08fe 0xa942e483cd030e 0x151c37285bd0b8a 0x18403482dd0552)) (q (w 0x279c53c81270236 0x254042802312f2 0x31e15186e50d46 0x1eb20c3c991067d) (w 0xa8e0638009120a 0xcca176c03b0b05 0x1b6c05880bf055a 0x123440542ad8546))) (q (q (w 0x682151c2a3055a 0x61a0d0c5bf090e 0x171c13b80450336 0x11403d85bf0342) (w 0x31c05880bf012a 0x1e042e841878546 0x1b041df82a68337 0x10ac09e41a18782)) (q (w 0x16fc24685c70547 0x9a435342a7818e 0x59414582990b96 0x1d4122835302aa) (w 0x1234104820d041e 0x1b6c15380a11292 0x64057805b00aa 0x61c02785270b72)))) (q (q (q (w 0x31405f84830422 0x12dc2e440a1818e 0xcbc3c180a102cb 0xc640b285cc8143) (w 0x285c49541658f5a 0xe641cb85d10ef6 0x9162e4838d0782 0x9141c487c30789)) (q (w 0x1d4106811d028a 0x15436d87ad0626 0x61c06285b900b6 0x113c05080c70ace) (w 0x91618c87ac8143 0x9142e680270141 0x31400c85b902ca 0x61c02a805b0db6))) (q (q (w 0x1e2013c0b9018e 0xaea03cc01909fa 0x10c1c583890642 0x113c162889d0552) (w 0xb8c13b842b065e 0x171c2a380bb0a4e 0x31c2df88590f7e 0x16fa050c0270b86)) (q (w 0x170c03c80c70692 0x1a6a050c0a1004e 0x59605888e5108a 0x31c0508527009e) (w 0x592050c32f089e 0x254058416580b6 0x61e02d80a1008a 0x21741dc838d0a55)))))) (q (q (q (q (q (w 0x239416386db0162 0x113c0508045030e 0x9c2e18079026e 0x112c07582848143) (w 0x149c2e5817702a2 0xb7c42e82e305c2 0x10ac01385c3026e 0x173424385c704ee)) (q (w 0x2843c180c70b7e 0x170c03c83ba818f 0x1734244847f0dc2 0x9e06380270142) (w 0x21ea03cc185049d 0x3dc0778ab7034a 0x12441f480b08143 0x180c05081290da2))) (q (q (w 0x180c4ee40a181ee 0x8da050c0a101ee 0x54a063c01903c2 0x4bc55b40f78536) (w 0x5360d2814d128a 0x31e00c821d018d 0x6940ee8219156d 0x69424281fe830b)) (q (w 0x22ac1584187830a 0x1eb442183991196 0x23431b80b9045e 0x123c37280b100b6) (w 0x61c06e81e50cc2 0x180c05181a5030a 0x54a0c2c4df0df6 0x64c100851700b6)))) (q (q (q (w 0x1bec05081850396 0x61e57081ca830b 0x1bec0c9884b0a2d 0x6160c2820703bb) (w 0x61a0f0c48501a9 0x2840ee81cb029a 0x197c063869c829b 0x2840e581850916)) (q (w 0x77424786990cae 0x1bd44b48290818f 0x53408e8699018e 0x77424781cb090a) (w 0x286050848b030a 0x70c0a980550cd9 0x31e0508603041a 0x28430181230d29))) (q (q (w 0x1a4c33240a1818e 0x81a063c5cd0bca 0x11fc22e845b05a6 0x4cc266841a829b) (w 0xac453d80d0830b 0x61c01c87da830f 0x61e254824e8073 0x70e06e84150e4d)) (q (w 0xba20eec35b0e79 0x225c3d6423786ae 0x1bc05442458012 0x7d4241831b00e6) (w 0x9a4133802f06d6 0x1be0e88908805f 0x72619381c911a5 0x165a142c227040d))))) (q (q (q (q (w 0x19cc09e428b82d6 0xab61ac851e854f 0x49215cc2b9135d 0xb2035c06b0256) (w 0x6409e812b8466 0xb1e56d8636858b 0x197c2f286cf0b65 0x76c4f2863685a7)) (q (w 0x4243ac891685c3 0x2f41a886e485df 0xf7c0d7838b120a 0xbee0308231005a) (w 0x1cdc4ff810d034d 0xacc1c383ab1352 0x43647580610506 0x18447582af11d1))) (q (q (w 0x58c1d58386834f 0x1cdc10382cd0576 0x54c159817502da 0x25435189e712f2) (w 0x2dc0608061034e 0x25e44d342ff818a 0xc0603081510e4a 0x279c135826f0615)) (q (w 0x5d412581a705fe 0x69e06280c10602 0x27fc08680f30e2d 0xe1c1d5826904e2) (w 0x92c10e81510556 0xc04880731472 0x2dc0608061034e 0x2c4118802d018a)))) (q (q (q (w 0x187a086c2fb00c2 0x92c4db818b0f02 0x18640aa816d02ce 0x100c016418b8c2e) (w 0x2b2c1dc41a78462 0x2dc26f818b034e 0x31430880c103b6 0xeea0c5c231005a)) (q (w 0x137c0ed818b1586 0x2f406286110182 0xf20c5c231005a 0x74c50d844710fe) (w 0x184426f861d1586 0x1c8c05e854f018a 0x62c118802d02ea 0x1c0449781f0834f))) (q (q (w 0x69c12389a313fe 0x8c401681750c26 0x16d2086c10d0316 0x239c22583fb0fea) (w 0x12fc2a284df0f9a 0x8c401681af046a 0x2dc2b2810f0726 0x8d40d780c50b4e)) (q (w 0x1ba2087c231005a 0x92c0be82070322 0x12fc0ef418b82f2 0x3142d380b70aca) (w 0x16dc118802d035e 0x120c02641a7846a 0x43c240824b02f2 0x69c2da844d0b6e)))))))) (q (q (q (q (q (q (q (w 0x8c40168235018a 0x16d2026c2350b46 0xd641ae895d0906 0x3142d384bf0a8a) (w 0x69e32785b0821f 0x15f409841db848e 0xf82098c21d0412 0x76c098820702ae)) (q (w 0x30429285ab09be 0x93c08780c50b4e 0x69a098c21d03f2 0x7e412781310316) (w 0x3142d380c10a4a 0x602098c10f043a 0x55e10e818b05d6 0x74c0ab845f12fd))) (q (q (w 0x3142d384bf0a8a 0x8d4118802d043a 0x115c52d4157835e 0x3142d381570b6a) (w 0x8c4016810f043a 0x1e52087c235035e 0x43c104822d08be 0x434026821d0262)) (q (w 0x6bc1188235005a 0x43626f81e0809b 0x2c4350809313a5 0x81c0c98337021f) (w 0x218c36441318b46 0x55e08684910f92 0x174242808d0b69 0x55c043848f0162)))) (q (q (q (w 0x4c411383b309be 0x1a8436a41318b46 0x55e1038193066e 0x1a840c5c7c910c5) (w 0x69e0c983370162 0x834426818b0161 0x55c11281a70922 0x122c2d181310b4e)) (q (w 0x55e22787c88263 0x62e2cd8863012e 0x166c0c5848b0b65 0x16d4247808c8317) (w 0x29b405c8aa3090a 0xcdc486819301fe 0x62c40380b100ba 0x4342cd85a109be))) (q (q (w 0x1342cd85a30262 0x4c605e812a81ff 0x66a086c10d0255 0x24fc2e5888907ce) (w 0x17241278155135a 0x66e124845e8317 0x256c12389cb0ba1 0x1efc095856708ee)) (q (w 0x31409885470b86 0x4ac05b80c10a4e 0x62c49f82028263 0x17320c5c009049e) (w 0x4941c9878f0b26 0x83c10e82190ba2 0x2409885cf0316 0x3142e184e509be))))) (q (q (q (q (w 0x1340cd80b70ace 0x4c607f812b021a 0x4c436d82a5100d 0x3fc08685bf0256) (w 0x24fc1044131809a 0x17415280b08317 0x13409585bf0262 0x9a086c0ff021a)) (q (w 0x1d32026c10d009a 0x23ac4f18093091e 0x134372809700c2 0x264c1e24131821a) (w 0x9b41348803088e 0xe2446281ac8337 0x1b3405c8a6d0342 0x245c0468117022a))) (q (q (w 0x6f43ac81290c3a 0x122c3af81e1090a 0x64c2bf848f051e 0x137c058805b0b12) (w 0x124430985ed026e 0x69e026810d0262 0x4dc0d386f90161 0x48c0e341a7821a)) (q (w 0x69c049808f0b12 0x136098810d009a 0x27b4086c1a3040d 0x87411e896702a2) (w 0x68e026813c8263 0x69e12c825b05b9 0x6b616e82b305b5 0x15d20edc46b0301)))) (q (q (q (w 0x31438841df818a 0x92624281e10407 0x78212cc0c50e1d 0x1bbc57842a58e1e) (w 0xa9410e822b0fca 0x1a12124c4850492 0x31412442a585ea 0xec01e42498916)) (q (w 0x1d6c36182bc8557 0x211a159c2730732 0xbae53a86c715a6 0x81a17dc05f0fad) (w 0x6ae23c88830356 0xcac0d542ff95a6 0x5c449341ab85fe 0x131c497887d05ff))) (q (q (w 0xc1630286df08f6 0xc141c489f71141 0x11c423980510586 0x120c12384a30942) (w 0x6ae53a89330356 0x4244cf887f00ed 0xe1c450831f0196 0x206c26784d30906)) (q (w 0x1de1fd81710896 0xb0c3b388a700a1 0x5c41fd844b00ee 0x18141bc81bf124e) (w 0x105417f40cb848e 0x1f341fc891f0896 0x24cc36f838d09b2 0x29d41cc86390c0a)))))) (q (q (q (q (q (w 0x9dc3f887fa8213 0x12c43ae88df03da 0x18e4123848100a2 0x12142e684730732) (w 0x29d449986df07f2 0xd5448141ed8c0a 0xe641c6865903da 0x32a084c10914ea)) (q (w 0x6ac53a81091266 0x54416783888197 0x5c40c1801f01e6 0x60e02f869a8213) (w 0x1454158805f0a7d 0x124a0f6c8e50712 0x97c0f6852b0212 0xac403081508213))) (q (q (w 0xe2408484c101de 0x249c0b880cb0a0e 0x29d40d584d3044a 0x8840d584d28213) (w 0x130a084ca750212 0x1814110822505fe 0xac43f7894e8357 0xff4091844b0ece)) (q (w 0xe84493820902e2 0x5041ce86050dbe 0x32c49981090356 0x25240b241ed94ea) (w 0x48c3f785150f7a 0x24cc08481ab0412 0xbec068416594ea 0x5941588207031e)))) (q (q (q (w 0x1b7c1d082090246 0x24cc08481ab0c0a 0x248a0b2c1ed14ea 0x5940aa81750f6e) (w 0x199427284d90b9a 0x8dc3c141658196 0xe6431c8165035e 0x32c3328109071a)) (q (w 0x1a6a065ca7509b2 0x233a084c0030002 0x9cc45380a9064a 0xa4045811907fa) (w 0x1152014c60503c6 0x1f3c31c411989b2 0x75408c8a650896 0x42436380290ff6))) (q (q (w 0x70c491822d1032 0x136424780d50922 0x12540658a751266 0x3d4116881881ab) (w 0x123c06a84910386 0x3560658a75092a 0x20641b080f50051 0xd6c11686390aba)) (q (w 0x12443c181c306ae 0x29d449980d5091e 0x121433281af0196 0x35616f889c8053) (w 0x71c28a829b0161 0x8b41cc8387112e 0x23424881c30c72 0x12143328029091e))))) (q (q (q (q (w 0xa60658a7509b2 0x221c07ac3e10331 0x225c44981098076 0x42208cc3870712) (w 0x4261c38389112e 0x8220b2c8230d05 0x29d406580290212 0x87439489228213)) (q (w 0x29d426c8109041e 0x199401485cd09ca 0x49442682ec8213 0x130c0a08209045a) (w 0x18144998a750212 0x105411641098196 0x130c241887d0412 0x42430281190dbe))) (q (q (w 0x29d449980cb0052 0x144363836a8053 0x29d412389331522 0xf1405480c88213) (w 0x71c1e6817f0222 0x229c2678819037a 0xc943f0822d103a 0x12440f088971132)) (q (w 0x136408c83871166 0x2a6065802914ea 0x226400089e10f59 0x13642478491011a) (w 0xc4f0869a8223 0xec44941198002 0x3f20bfc2450562 0xe2c0bf82f11192)))) (q (q (q (w 0x97c249889907ea 0x20c09c892281fb 0x24fc28a88890412 0x1e9c13d82af0706) (w 0xe8407e84d913c2 0x199408884e5002a 0x1b7c1ce83990c72 0x29d430289330152)) (q (w 0x4e6065802902aa 0x5fc44987af0b05 0x44407e8139048a 0xe8406580290cca) (w 0xe7430289330dbe 0x29d405483990c72 0x1f240c2818a8223 0x22641c5817f026a))) (q (q (w 0xe7408884850906 0x29d401480a90742 0xa606586051266 0x2a64e0894d0831) (w 0x2c402e84910d35 0x32e00180010126 0x221c09280e30331 0x1fa2088c0030002)) (q (w 0x8420b81310382 0xaec34d880d13ce 0x44402d89490162 0x29d413480cb1126) (w 0x401486051266 0x19f426b40cb8006 0x139426c88cf0fc2 0x215449181d10006))))))) (q (q (q (q (q (q (w 0x29d449980cb0dbe 0x20dc05486650c0a 0x24cc06586df0052 0x4c62e6860514ea) (w 0x4c4136831b070d 0x24cc06586df0006 0x224a098c60514ea 0x29d4088c0030222)) (q (w 0xc4a48892826b 0x1a6c24881350262 0x1b1c098c0030002 0xbac098413594ea) (w 0x32c36f813504e6 0xa4302893314ea 0x4c645b85148197 0x32c26c848f0329))) (q (q (w 0x232c42341358052 0x18e41cc8387104e 0x1a4406f8029026a 0x32c09b81311266) (w 0x249a098c48514ea 0x12841ff84d1044a 0x11ec0ae8208826b 0x4e60ac84e50962)) (q (w 0x73c09c836b0ab9 0x2a409a89b9039a 0x1b1c1c388cf11be 0x91444b8481031e) (w 0x197c3028933110e 0x4c42e681370052 0x4d6065851514ea 0x4e636f8827106d)))) (q (q (q (w 0x56611281210415 0x260c24183071349 0x4e413381310832 0x24cc3028029026a) (w 0x6640ac413994ea 0x4d4004813901c6 0x4c4063813114ea 0x31e014865f0472)) (q (w 0x20fc35484a5032d 0x1454092893f031e 0x8741038889026e 0x32c53a80c70bca) (w 0x131c0e486388263 0x4841c489670732 0x81c09880090076 0x31c2f2821d1112))) (q (q (w 0x31e0148a7509b2 0x4c632f838d0f61 0x4c441380390711 0x1a441068a731522) (w 0x29d400488e50246 0x5401486051266 0x98a01cc4e5018e 0x120425188df102e)) (q (w 0xa432f84e11522 0x14ac55e83890552 0x1d4511831308f2 0x29d401c8515070e) (w 0x14143fd41318196 0x9cc159802f0c72 0x12142e681310d8e 0xc34302893308f2))))) (q (q (q (q (w 0x249c2958abd0626 0x1d410382251446 0x32c01c8515070e 0x28cc267402f94ea) (w 0xa453a802f108e 0x267405d853a805f 0x196426c89030446 0x18e41c680290cbe)) (q (w 0xbc55e8a750732 0x14444f487e28263 0x1d743bc87830ff6 0x12343d6827b0106) (w 0x18e4098832f062e 0xbc1d086df0732 0x18144998a7509b2 0xe428a80290cbe))) (q (q (w 0x58c103402f8196 0xbc01cc21d1112 0x29d427280c7002a 0x237a014c0291266) (w 0x20ac3fd402f913a 0x83c272808b0107 0x196c53a821d1246 0xb2c01484b7090a)) (q (w 0x23742ff80d70922 0xa425b822511e2 0x1d52063ca750442 0x124411680c70536) (w 0x31e53a88dd044a 0x1a6a040c1930101 0x22c0e58201038a 0x3bc0f1808101ae)))) (q (q (q (w 0x22c09180f68117 0x3bc2ff81e30102 0x12dc11288f1018e 0x124453a82210052) (w 0x248c10784e50106 0x121432d8a75043a 0x2a12040c029096e 0x29d410e8923041e)) (q (w 0xa425b80810b92 0x225c183872a8107 0x22e08883870712 0x83c272809f0cb5) (w 0x172453a821d1246 0x31e01484b70102 0xac3e4804113f9 0x14dc30b86c502de))) (q (q (w 0x193c3ef838d05be 0x136432b82e90776 0x89c110822511e2 0x12dc04185590906) (w 0xae0638a750052 0x111c16184c900ed 0xfec0b881090986 0x23c42ff89330056)) (q (w 0x20c2ac8221044a 0x29d40638029096e 0x10623d808a8057 0xb0c11682451125) (w 0x2042ff81090906 0xac53a8225018e 0xa425b80830ab2 0x1dc28e865680ef)))))) (q (q (q (q (q (w 0x139426c802b002a 0x29d410e8923041e 0x18d2015c029096e 0x20c2ac802b017e) (w 0x1ca2015c029096e 0xe0c1a9407789b2 0x229404280d6818f 0x120401740cb8162)) (q (w 0xd5c32d8abd1522 0xc5c31a8abd05c6 0x2a443d68537017e 0x16c030804f0ada) (w 0x17fc47280cb0086 0x29d4110822511e2 0x12dc04185590102 0x1da017c02b0052))) (q (q (w 0x139404085c9041e 0xa425b821d1246 0x1b7c045407794ea 0x17fc1108081005e) (w 0x29d44998029096e 0xffc02084b08117 0x1dc32d81f50116 0xd5401780810bfe)) (q (w 0x23c404185590056 0xa425b8221044a 0x16c3cd402b94ea 0x1060158206805f) (w 0xa4424881830a7d 0x8244e6812d024a 0x24c400081931266 0x10453a802b031a)))) (q (q (q (w 0x12444e94077890a 0x82203bc02b00ee 0xac34d81111292 0xc0008a7500ee) (w 0x81c05488fa8103 0x20402e87d70107 0xe8401580770006 0x29d42ff89330dbe)) (q (w 0x2c2040c029096e 0x1f242b6808b9472 0x20401484b70056 0x19bc34580c68197) (w 0x31e36f886504f6 0x19bc1578a390ad9 0x1b7c01580cb018e 0x12dc2ff8a751266))) (q (q (w 0x195a063c0810052 0x1241de8537027e 0x17fc49984e5055e 0x10c53a802b10ca) (w 0x1dc2e480ed018e 0x822024c029096e 0x237c024848306c6 0x21942728015091a)) (q (w 0x24cc36f827b0056 0xa425b85ff14ea 0x195a024c0c700c2 0x494096887d1202) (w 0x1384104811b127e 0x17fc49986df0056 0x18400a804314ea 0x12dc06380490f92))))) (q (q (q (q (w 0x15b2024c4e50052 0x31e47282071172 0x1dc0408049048a 0x32e01484b70056) (w 0x123446f80ed14cd 0x15b41d0817f134a 0x54065804114ea 0xac0408049018e)) (q (w 0x12dc03b85c909ca 0x120c32d40418052 0x15b40bf89a50082 0x20402480c70196) (w 0xa425b8a750742 0x3d2020c0770056 0x1041c3820700ea 0x10603b802b14ea))) (q (q (w 0x434103827d070d 0x1dc0158a750b32 0xa425b80410bc2 0x123414a88de8093) (w 0x294c12380fd002a 0x63c4bf808302aa 0x222410387590236 0x1dc2e4802b09ca)) (q (w 0x1b7c1d080410bc2 0x1241ce85ff1266 0x20601484b714ea 0x2a44e6857d0b21) (w 0x20fc0e681b08107 0x54092893f01da 0x26cc240803911be 0x1fbc15880831262)))) (q (q (q (w 0x81c0c481990012 0x1b7c1d085c909ca 0x29d4024839d0bfe 0x20449980770412) (w 0x12dc02085e10056 0xae24580298052 0x127201cc3d71399 0xd5419e404186ae)) (q (w 0x5b425a88f08093 0x1ae203bc1370a06 0x62040c56d096a 0x3fc00a40838e0a) (w 0x14612380508153 0x2662063c2350529 0x108416440cb800e 0x3d63fc804c81af))) (q (q (w 0x28ca046c4f90119 0x2442240f7857e 0x3fe377897a81fb 0x132084c7970099) (w 0x3a41ee41118ffe 0x4c61198a9481d3 0x79a00fc171003d 0x8940cb41358a02)) (q (w 0x4fe0cd867e8273 0x56611c80190481 0x232065c00d0195 0x13dc343408d892a) (w 0x58e02a82f282bb 0x4e20b7c02d00c9 0x2a042e4413981c6 0x60e56683ae82ff))))))))) (q (q (q (q (q (q (q (q (w 0x118a099c1330ef5 0x17c51d418b829a 0x25243b6858a832f 0x17a20cdc20d0052) (w 0x2020d5c56111b6 0xa20d8c1230f1a 0x8fc2f041c588fe 0x136428881ab096a)) (q (w 0xb9c01441ab89ca 0x7140cd8769040e 0x3140d881aa8393 0x83c106817f0b16) (w 0xc640e2802b040e 0x6a20e8c0290392 0xac0e88123017e 0x66c10682070252))) (q (q (w 0x196c25a866883a3 0x1364155858a83c3 0x7140f08357041a 0x29fc015819b008a) (w 0x1dc1be419b83a2 0x2040d5805b042e 0xc640cd81230362 0x83c09481c50392)) (q (w 0xa40bf8207041a 0xf341e240778056 0xd544cb8399099e 0x1dc1978151067a) (w 0xa40a680d3061a 0x84003807b065e 0x264014847f0162 0x206058802b065e)))) (q (q (q (w 0x1cc06984cb070d 0xcbc05880810022 0x1dc103802908fe 0x1da414487ac8103) (w 0xa4040806100b6 0x6a2040c20d0246 0x204103820d044a 0x20619780770056)) (q (w 0x179c35583570079 0xe2405d847f0262 0x136400a88870076 0x12e4015802909ca) (w 0x81c10e820f0102 0x7da03bc20d00ee 0x1e34067807f0632 0x1da410680770246))) (q (q (w 0x52a03bc0810052 0x11203fc05b01e2 0xa401580770912 0x34e114871a8103) (w 0x3c610e86ef1021 0x52e1dd83b71599 0x28420a6c0810279 0xa2a0cdc0dd03d2)) (q (w 0x10ac32941ab82e2 0x1d4c3c241b18c3a 0x1b9403080950122 0x179a0e4c02d002a) (w 0x1aea0e8c3570902 0xeea0f3c78d114a 0x75c0e485d903a2 0x12d416f801902de))))) (q (q (q (q (w 0x23643f885d882df 0xa0c4f382750d76 0x1b9446785e902de 0x18409b85dd0baa) (w 0x9a42ed85490bc2 0xc3c28285d88393 0x176c2a481c9061a 0x1844f380b08393)) (q (w 0xe0c43580c883a3 0x17a41ef8069079a 0x1b940b7802312f2 0x7442ed85e1026e) (w 0x7b603089050d76 0x176c064816f0ad1 0x17840348387014e 0x1b940f389e712f2))) (q (q (w 0x18409b85dd0baa 0x75e0eb813c82df 0x175403480a70191 0x56c0eb41f58bba) (w 0xb400c80c90392 0x16e40f385dd0baa 0x1b94038808110e2 0xe1c030808b0156)) (q (w 0x18320e4c16f0d76 0x30c3b98a6d10a2 0x7d414181c90732 0xe1c08e80ab030a) (w 0x17540a981510116 0x1c403081e70bba 0x6160b786e50d76 0x29b414180df1161)))) (q (q (q (w 0x7240558399014e 0x17742ea808b070e 0x1aec038887100c2 0x5be0c2816f0dca) (w 0xc8c2f1884713e1 0x17840f681c105ea 0xf7c0d681550706 0x1b940f3802312f2)) (q (w 0x74416f85dd0baa 0x5bc03089050d76 0x1842ee85d513e6 0x616014813c82df) (w 0x23c20d6c277144d 0x64404041c9884e 0xec409e41918052 0x79e10b8ab083a3))) (q (q (w 0x19fa0f6c2170791 0xe6415e81e501ee 0x6941178313145a 0x122c1f482070f5a) (w 0x143c2bf81930162 0x124402682c30bf6 0x16b405c86fb12de 0x4ac2d6802f0256)) (q (w 0x123c0eb40f792de 0xb0c026848b0052 0xd20ebc2490032 0x92400c8029091e) (w 0x13401780150916 0x24fc03540358586 0x7d600d879c80d7 0x6427c84f31581)))))) (q (q (q (q (q (w 0x402c836483ef 0x82e06f828080b3 0x26a40b181231091 0x8a624285628447) (w 0x18ea119c24b13fd 0xa40324195832a 0x18aa032c659083a 0x123c2488651113a)) (q (w 0x283403282310b9a 0x10c030804f0c36 0x43c2e640658bca 0x2c2087c5e50462) (w 0x22442e6869500ca 0x18142f282d30462 0x83421884e909ca 0xe4c3cc86588473))) (q (q (w 0x20942bd80c50c72 0x81c10786670472 0x72c032893a8473 0x173409180ef0d2a) (w 0x179409582310b66 0x8e4511821d122e 0x191c103820d0252 0x16c08740658c0a)) (q (w 0x8c42d985cd13ba 0x8e630285e50256 0x90602d80550a29 0x194433281110ab9) (w 0x3e403d8087090a 0x64c31582410162 0x16cc10085cd0922 0x179409582390462)))) (q (q (q (w 0x252434d40f980ca 0x23943d680751126 0x9242e682350b66 0x134161806501f2) (w 0xda44b1862a80cb 0x15ec37686670726 0x2dc2d986390aba 0x173411a80c5017a)) (q (w 0x1d4449340f98492 0x24140948759028a 0x1eb434d820d0afe 0x13416182071122) (w 0x179411885cd0922 0x4ac2d980650cbe 0x354225423981f2 0x3bc02181cb022e))) (q (q (w 0x1a5449380b102e2 0x81c1068163044a 0x123c32882391446 0x18ac02686050c8e) (w 0x179411885cd0922 0x4ac2d980650cbe 0x8040a740d581f2 0x63412081ab021e)) (q (w 0x35432382490326 0x422077c0650cbe 0x18ac4cb865100fa 0x249c0fc81f1003e) (w 0x80408e870104be 0x35452981750c8e 0x31431c80bd0aba 0x8c42f2804d0586))))) (q (q (q (q (w 0x19432f80ef0b9a 0x199c1c9834280cb 0x15ec29d80651112 0x31405b80c10c72) (w 0x3bc2e682310bca 0x1732032c04d09be 0x16cc11a812b0492 0x31431c406580ca)) (q (w 0x3be032813c81ab 0x3e62d984290cb1 0x3e4084c02901dd 0x31431c808301f3) (w 0x1940418184821f 0x6365738206829f 0x3e20e5c7650715 0x81a07cc10f0032))) (q (q (w 0x1c603883870156 0xe1c28a8119073d 0x1c6302864700e2 0xc04143844305c9) (w 0x24142c385150e82 0x197c07c80af00e2 0x22a40dc841d084e 0x14ea038c32f0cb2)) (q (w 0xebc1a4865f028e 0x43e04180f90c36 0x267408787cf03e9 0x16c04a80210c56) (w 0x203404183b301f2 0x5440a388ec821f 0x199c51189268233 0x1794064867102d2)))) (q (q (q (w 0x197c08c80f3031a 0x1c40dc841d0af6 0x267430288e30cb2 0xecc40680910c56) (w 0x43c28a80f900c2 0xa40418065027a 0x1c6087851501fa 0x407c86050445)) (q (w 0x1c603880838c8e 0xfdc079817100d9 0xfac221865e80db 0x22a40dc841d03ea) (w 0x84011865904be 0x1c32087c0f912f2 0x4f40a3c0190dda 0x18e4302808311c6))) (q (q (w 0x19401488a900e2 0x238c0a3810882d3 0x1c431c86050106 0x199439485e48213) (w 0x1b424085cd15ce 0x6e420e865f091e 0x83c0a381690212 0x181404188e31352)) (q (w 0x1c431c80f900ca 0x20e087865904be 0x20c014829d01dd 0x291a038c0710c72) (w 0x9416d408387e6 0x1b94454402582a2 0x53c038c0f900e2 0x96012844a81df))))))) (q (q (q (q (q (q (w 0x4f206ac0ef01a9 0x64014806500e2 0x91c2ad406581aa 0x158427c84fd0abe) (w 0x123400f407189e6 0x4e40fd829100da 0x1a7c376406d84be 0x1bbc17740d580b6)) (q (w 0x3540a840ef843a 0x8f4104812301de 0x165a06ac21d049e 0x3e6102894503da) (w 0x3142f687970be9 0x54424385fb00c2 0x101403e80f901de 0x1bbc25c81e90a9a))) (q (q (w 0x34003821d049e 0x92402285bd0022 0x7f2003c0d508fe 0x11fc0038249017a) (w 0x3c2003c21d049e 0x5d40b6816708de 0x259a003c21d000e 0x432006c175043a)) (q (w 0x5b4078800d043a 0x7a43ac806c801b 0x93c12484030972 0x124c10e8007001a) (w 0x1c124800d0806 0x1c08e894c800f 0x360388552800f 0x30401888c70161)))) (q (q (q (w 0x254c00180111472 0x12b4377812101ba 0x38c49881f3095e 0x226410e8127049e) (w 0x1aa409688550656 0xc60038249129a 0x1aa4093846b1391 0x2f4104821d0492)) (q (w 0x172a018c21d0062 0x2592038c55b00fa 0x9244ab80c101ea 0x8740d4820881ab) (w 0xc61248031000e 0xc2077c4870051 0x13f40fb4031817a 0x28a427986ac81f3))) (q (q (w 0x43624180308213 0x642ba810f8e22 0x4b600c80c5024f 0x51e31984f30ca9) (w 0x4220a7c48700c9 0x22243874167842e 0x5a600c829d0236 0x6442b86d30211)) (q (w 0xfec3be8950831b 0x63400180110012 0x4dc08d86d31126 0x5a4123829d0182) (w 0x63600c8249025a 0x6320d4c7bb028d 0x59a0b4c16908fe 0x8320b3c0190432))))) (q (q (q (q (w 0x620b4c11b02d2 0x46c3cf400d801a 0x18d20b4c1690032 0x13cc2e840f981f2) (w 0x63600c82490b86 0x6320dcc0bd0019 0x1c3c2408147018e 0x136c09d41e982aa)) (q (w 0x1c8209dc15509be 0x1c5409d80ed091a 0x9240b481e9048e 0x1f40dc413b8032) (w 0x11400c82490e2a 0x7a412382490276 0x6da09dc01902d2 0xc40f441b789be))) (q (q (w 0x1c84246801902d2 0x1c5409d81b701da 0x5a412481e9048e 0x3b614e80190312) (w 0x3b409dc1df0031 0x234c004893e836f 0x6412481810412 0x4dc14e871103b6)) (q (w 0x2a3a076c1b701da 0x67400c82490272 0x2f404d800c8273 0x1140e6871509be) (w 0x4e424480190492 0x93c0c48137048e 0x6408780ed0032 0x6a2006c019018a)))) (q (q (q (w 0x73414e818d09be 0x62400c80ed049e 0xa743878481001a 0x8742ba400d801a) (w 0x87400c409b8032 0x43e0be89a281db 0x26c076870f02ce 0x3600c800d053a)) (q (w 0x26e00c810f0e1d 0x31c0a340ed82ce 0x7ac12781550902 0x5a400c80ed0e1e) (w 0x5e40c340c7831a 0x6438783fb0212 0x822087c0c701da 0x4240bc84470072))) (q (q (w 0x3b4063810f0136 0xb6204dc29d0032 0x13e430440c785ea 0x87404d40ed8bea) (w 0x3600682070032 0xc204dc44f0925 0x1c82084c0190912 0x21f407f410f8812)) (q (w 0x436086801881ff 0x80a09cc47f00c9 0x4ec0068019021a 0x3b407f400d801a) (w 0x3400a871102ea 0x81a076c01909be 0x3b420a84eb14a6 0x137c00680150032)))))) (q (q (q (q (q (w 0x1b408740ff8e22 0x2514084811b00ca 0x103c07f80df0336 0x1c4438080f901da) (w 0x5412484db09b2 0x12e400c84df001a 0x91c093406d853a 0x64062801900da)) (q (w 0x62036c019043a 0x77a06fc06d04b2 0x137c006801502ea 0x37a076c06d0032) (w 0x3b409682970902 0x137c00680150492 0x3b606f806d0032 0x5d403689a302cd))) (q (q (w 0x137c00680150032 0x1b609680df053a 0x7ac01c84a9088d 0x5d403687011426) (w 0x3400a8019025a 0x3607680df09be 0x1843ed4019827a 0x83447186e48073)) (q (w 0x1b630480030012 0x1f64520805f01b1 0x215c10489ef025e 0xe603680390c12) (w 0x1b642b864902c5 0x1924494807f033d 0x1e3410887b880ff 0x173c2f38231027a)))) (q (q (q (w 0x1b434f807f001a 0x83442b8209041e 0xe40d886090da2 0x1b4017888c80db) (w 0x4f203fc2090006 0xa400680390362 0x2b2435f406d80da 0x86c10e80bd0c76)) (q (w 0x8c401680c1018a 0x64c2e7820900da 0x3403f80390ac6 0xe442b81628073) (w 0x258a01cc20d0c92 0xc5c31680311592 0x2f431d855f0f5a 0x13416180c5016e))) (q (q (w 0x24f405c819480db 0x4fa03fc00d14da 0x10cc2c681a111a2 0x245c08b811500fe) (w 0x46c0a2875f034a 0x194c01c828f078e 0x122c247810b00ca 0x12442bf808f0146)) (q (w 0x179c11885cf0326 0x16c02a856300da 0x1394274804d0586 0xe632d86090c92) (w 0x342ca88530309 0x1b4100814c80db 0x158c03085950072 0x1b6006805500b6))))) (q (q (q (q (w 0x1fe3d680750419 0x16c2b1806100da 0x1a7c014406d80aa 0x36600480030102) (w 0x19206fc9db0d35 0x340e840ed8b26 0x3fe00681a281f3 0x192084c31500c9)) (q (w 0x1224032410b8916 0x43e34f8064821b 0x90a093c44f04bd 0x113c0cc412d801a) (w 0x4f600683ba8277 0x19209fc00d05d1 0x3424f414788d6 0x59e1888064829b))) (q (q (w 0x1920b4c44f0635 0x118403241798632 0x60600683b882fb 0x1f820c3c00d047d) (w 0x113c33f418d889e 0x66600686e2832b 0x1920cdc44f1141 0x113c477419d937a)) (q (w 0x68e22788e4833f 0x5020d2c44f12a5 0x113c5044141889e 0x6c62278a208353) (w 0xeb20dbc00d0ce9 0x113c11541b9801a 0x76e22789da83a3 0xb5201ec00d0079)))) (q (q (q (w 0xb3403241df801a 0x7ae299806483d3 0x1a6a0f6c44f0459 0x3409841f3889e) (w 0x7de00682a28263 0x8da0f7c00d03dd 0x340a541fb801a 0x80622788928297)) (q (w 0x192014c44f0051 0x34c032418b8316 0x1960f3806481a7 0x57a0f3c00d054d) (w 0x113c13e415f801a 0x81600683488407 0x36227800d0309 0x163206fc44f01bd))) (q (q (w 0xa141038a8d03c6 0x1af404782490326 0x18ca0c2c05b00aa 0x8c4016417b82f6) (w 0x1d420c9c019005b 0x1644d041e381ba 0x248447580610dca 0x67c0d1807e8433)) (q (w 0x92410c82491292 0x620cfc48d021a 0x109c00c42198542 0x16240cf802d0447) (w 0x1eb2115c9210fd6 0x8ac2b6422d8212 0x12341a5422b9242 0xb400c80910dca)))))))) (q (q (q (q (q (q (w 0x9a115c22b033e 0x8b2115c22b0922 0x8ac4a387eb0052 0x154168422b9242) (w 0x8ae11584370df6 0x520c0c2df0301 0x4fa116c4e90852 0x1cbc00c4231871a)) (q (w 0x8e608d8200846f 0x12e023804b0db5 0x82207fc2c301fd 0x3740718ab9025e) (w 0x1b7c20a887d01ca 0x89444d423f81ca 0xc43e080408483 0x434022824108ca))) (q (q (w 0xe6411f86090bea 0x53c0e1423f835e 0x105411f84d5025e 0x12dc00c41c38272) (w 0x4424085ff0196 0x70c0e881928197 0x1420c9c1c30052 0x5ac1b9823b085e)) (q (w 0xfe40c9887d088a 0x3940d780cb0dbe 0x70c0e8802d082a 0xb0c25580508197) (w 0x71400c834b088e 0x13540df8a77025e 0x74401684150196 0x8940a040cb8386)))) (q (q (q (w 0x62065c1c30196 0xfb40a6412f944a 0x64e11680188283 0x7606e811d0039) (w 0xc20e1c2350031 0x8b416241d1833e 0x24604888e0847f 0x662120c2df0279)) (q (w 0x1f0436d424388ce 0x88c2b640db81b6 0x138c1ab85948447 0x97e156853084b3) (w 0x98e018848f0475 0xa40168223134d 0x8240a4808a8447 0x9a620e80188293))) (q (q (w 0x9ac0a189d706ee 0x8320a1c27104de 0x27bc478814314ce 0x5241108935019a) (w 0xb40d180290446 0x120407980fb01d6 0x26da066c48f004e 0xa840b881438392)) (q (w 0x72601682188293 0x7244eb801f1259 0x1d403f8a23028a 0x68c03087ad01be) (w 0x49c0148031091e 0x8840a480188393 0xa42478027005a 0x7ca0a4c0cd02a2))))) (q (q (q (q (w 0x68c0a482198116 0xc424780270392 0xe740ad80c88293 0x2294039850b051a) (w 0xa7a0adc0b1034e 0xa1c1f584430226 0x89c0ad4113922a 0x120432480b11352)) (q (w 0x5ba0adc1a70aaa 0x56c0a8815514d6 0x54c0a881490226 0x9c06681270392) (w 0xc4131848f0902 0x83c0c3816e819b 0x184452808b0422 0x44a0a4c2c3009a))) (q (q (w 0x5243f5897701f6 0x123c0d18481024e 0x1bec05e890e8227 0xb94240829e8293) (w 0xa1c07d816d02ea 0x28a20adc977122a 0x6a43568ab50e92 0x85c125815101e6)) (q (w 0x314240808b041e 0x1fac0308029016e 0x123c089814902b6 0x2adc502864281e7) (w 0x140c4db89ed1456 0x5cc0b68155042e 0x5240f9411382ea 0x2620adc0030492)))) (q (q (q (w 0x2f40ad80b10116 0x92406680f30226 0x2f407e80988227 0x9240a880fb0162) (w 0x44e066811301e6 0x154a0adc1b90089 0x3140ad863d0486 0x9c05e8249008a)) (q (w 0x13c124848100da 0x33408980f30436 0x69e1d7804c82b7 0x93c10388b90349) (w 0x44c0ad8209028a 0x33407982490292 0x56e10187ac8227 0x123c10380df031e))) (q (q (w 0x63e02a80cd01e6 0xb404f802901f1 0x123c240802700da 0x334079818f041e) (w 0x229406d40f98226 0x161c3d640db8422 0x5440c7c7230162 0x9e0168026834b)) (q (w 0xa400c81590761 0x9c10781a502aa 0x9c00c415981e6 0x6d436d41a58052) (w 0x36c03d80fd01d6 0x1bcc07d80270162 0x4b4037821081b7 0x6942ca83b10162)))))) (q (w 0x54c0a8812302aa 0x50a037c02701b6 0x1bc00682a1003e 0x3e40798159024e) (w 0x7e0668113004e 0x802037c48f0902 0xb0c0f68245091e 0x37c06f0152)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1026919682631073927),(3,139102583791791),(5,1026919682631073931),(6,7718420542),(7,1026919682631073939),(9,657604719695413264),(10,11677450286),(12,8188182590),(14,1035927981665935533),(15,614088082847657576083485515822),(18,72845455409661261185933454),(19,105565331513407),(20,1007731),(21,1499259),(22,12885418039),(23,12282355847),(24,16980295873),(25,114907086069848),(26,13893034119),(28,1116988924452864063),(30,13556785240),(31,111611974123661),(32,544999333096513592),(34,14362787926),(36,119302850756630),(37,819735406262214710),(38,639039),(40,1139547611097399374),(44,1035941725963935883),(50,12953493618),(51,14430101639),(53,62870562857093628412641416),(54,136351187067000),(55,1040449173210423342),(56,8855256894083166822423),(59,11946385495),(60,72542670466868099532832912),(63,113261107372170),(64,1458299),(65,9298280541963484004523),(68,118207634554904),(69,12617670798),(70,1035928528602734689),(72,1008924524165546080),(77,1117019165787865203),(78,68727060914238),(79,544971293200973879),(80,131953677688944),(81,12416393279),(82,8892380109248801398926),(83,8412728729037776216258),(99,1085491219147604110),(101,139104395567159),(102,9335092950470243541038),(103,873792345753075846),(104,873796743799586950),(105,1139531664957284466),(106,1008912431080734783),(107,508950193299922958),(108,13020323963),(111,963883579754012787),(116,8412526041763293757582),(118,11409711218),(119,1892475),(120,1139516820677820584),(122,53332220043281),(123,8486515689385735536703),(124,69823362077432884914708526),(127,13892534382),(128,1035927981128999046),(129,968379483135492160),(131,1035927981732978822),(132,14430134386),(133,1499250),(134,1761394),(135,873796743262683250),(136,4464575984432314523670),(137,69823362158499329420976174),(140,72846045561347634380341390),(143,8892204438074592379026),(146,95669055742090),(149,12885418031),(150,35738289111088),(151,126452024983599),(152,9150404794861318799407),(153,138554371571901),(154,36876406899304394916347960),(156,2039922),(157,819754100241612915),(158,6510280784),(159,6510313560),(160,128101225529400),(163,139104933027954),(164,963876435344613515),(165,623986462939540739251898023998),(166,66527433523256),(167,1892466),(171,117661636845683),(173,7600878312468576813171),(174,549505682576826430),(175,67077390450735),(176,8486322025257252274310),(177,125356406595723),(178,596756016009261034817843495081),(179,14295916658),(180,963886882650996851),(183,113812339810368),(188,14161174642),(189,126458870489184),(190,14161436786),(191,138550679920694),(192,14026547292),(193,76170222526800506359914575),(194,76472823065236865301995616),(195,35738289143864),(197,124258908258418),(198,1103499570611110003),(199,927838292006985870),(200,1482875),(201,95665699774526),(202,9335169523761758765171),(203,932341891634372743),(204,544999332425162777),(205,8117531279314518638707),(206,16980287602),(207,14429986991),(208,626467785988668796628127727752),(209,100067303317619),(211,62128917250111),(213,8892357563211104788655),(214,36574249303445074409611343),(216,75264192573692292235722867),(219,35737886384145),(220,76171477148609492753850455),(222,12416639146),(223,139104597278893),(224,8412728724089973891266),(225,67077591719983),(226,2039931),(227,12282314903),(229,945816400256688142),(232,16980123823),(235,13893034048),(236,74961665921321318558793817),(237,117657341878387),(238,544983388365709337),(239,9150404799259365326896),(240,138555109105784),(241,1135039609665093801),(243,1080990366084055102),(244,1026924080878911602),(245,873793994483613810),(247,68726657892399),(248,75264044855604722401665196),(249,963883579753971827),(250,114363102060679),(251,67077122154558),(252,14429921343),(253,66526963794007),(254,1116994424628682904),(256,100066967830643),(258,53332220174353),(261,1080969475833340048),(264,1116998272919207993),(265,76171477306276163790143656),(266,1035951073422860384),(268,7896134308434550014067),(276,824239005419749496),(277,1761455),(278,11677851755),(280,14831853656),(281,1026926830597562536),(283,131953073274942),(284,100065356963883),(285,105565331505198),(286,12953444525),(287,864786794154909743),(288,14026547288),(290,13825851539),(291,139104932995265),(292,1581239),(294,968389930576674995),(300,9150593980133616066647),(303,8264825971336050040848),(304,14942313105852063088706),(306,1035951623716331725),(308,67077793472574),(316,76473708738656327737770163),(321,114363102445743),(322,16980000925),(326,16980386002),(327,1035945575865442438),(336,16107815023),(338,132506520920271),(346,68725987016733),(348,111611974221965),(352,100615448510488),(355,8855446079355061403737),(368,1080987069696835665),(382,8892357580805304238225),(385,517972787932512298),(412,48384350765126),(413,396364601467912214),(414,48384350765078),(421,15436726383),(431,7896134317234737037464),(438,8264798949191549976654),(463,1026942224498704541),(472,113262583472192),(486,15906513073),(487,13282155690358707970088),(496,139102986346675),(497,8486466158039661658246),(512,963870386017124491),(523,16980263069),(550,9298240000218438680622),(590,544999333096521784),(601,9297969755651815989363),(607,100067236323391),(625,123159127646304),(642,436896998114123801),(646,1802323),(647,1035908187906162790),(649,4464548950739855573017),(651,1080944184179867760),(657,1884387),(661,14765711507),(671,1085463728806281351),(672,7895909108658951888924),(682,873794546454118534),(689,1116972981198831736),(694,80273610948714),(703,101167352111251),(704,76171477306276165937881288),(709,11946803338),(711,100615448510550),(718,873796194043773062),(727,8486466157489234174016),(799,138552290541679),(807,62128917250065),(821,68725986951197),(824,563003285641371677),(827,4058747620858488348719),(833,72846340947976033335263408),(836,4464575972337149952047),(843,66526963761232),(844,16108011631),(849,13892903047),(854,1135006073687965820),(855,963850593868234838),(862,1008886590141939808),(867,16980238541),(876,16980418780),(877,819735405792378934),(882,13892968598),(885,113261912383542),(886,16980123826),(888,113811266068650),(894,105565331505215),(896,1085473625686343855),(897,126457662529583),(913,11812593803),(917,9334926295292053635206),(919,16107552879),(920,1080969475363045439),(921,123152752181295),(923,1080987070167130256),(929,1013428677575835851),(930,113259899117592),(934,8486466158035635101830),(940,1515701),(943,12617965715),(944,68917073721256964645314754),(947,8892357580805304344770),(949,9150454357005060964520),(953,1026944424931295426),(954,8597218666330316988586),(959,1116998267818156087),(966,11745304711),(977,36573806464468972835561497),(980,4612235524110098907218),(982,14094549130),(986,783709904019308590),(991,819708464468508697),(1004,103915594293390),(1005,96218677321870),(1013,932341339932147846),(1014,114363102445713),(1016,436896997308817433),(1017,680091928083611711),(1026,544997684231815238),(1027,13892763787),(1028,8301998703555248275590),(1050,1013431425079607474),(1052,76170628665955890754912428),(1059,1139544862251253964),(1067,1482922),(1073,824254399454986286),(1090,13892763783),(1093,1026934528051527822),(1095,1085495067505189033),(1098,1085463729074946190),(1103,120960105152650),(1106,10268860558),(1114,1049465169229701254),(1122,14765695123),(1130,11745468558),(1137,873796744135131270),(1140,7158124910807975280774),(1141,13893132463),(1144,98967590600810),(1148,508942495712141337),(1150,132504104665261),(1155,16980197533),(1161,1135039611141693582),(1162,127007553347719),(1163,1026919682631098536),(1175,12617900205),(1178,864790096045736000),(1182,1135039612819210412),(1189,7084360467906450227263),(1190,16979959978),(1195,1008906383766847551),(1197,1080963977804906559),(1200,510089329938044392780948045871),(1202,819750799357239312),(1208,7084369478404239851583),(1212,96768768532615),(1214,16979935389),(1219,72846193360509896266252482),(1226,1117015863091470423),(1227,1117015867252736089),(1228,1035908187906162799),(1229,1008923974476578905),(1233,1135044011469701289),(1236,873801693548175494),(1244,62126769504303),(1251,16980385994),(1262,873801694085243014),(1263,797205861105492048),(1264,132505044328583),(1265,7158160955548516860042),(1267,936862533691826311),(1273,1026934527514230923),(1279,8412584596255299461288),(1290,563012082338488349),(1292,4612122915424226746393),(1298,15435948079),(1302,1035926881885814886),(1306,13825335343),(1309,792729753027199111),(1334,1135012671294685340),(1336,932341891634348167),(1343,138553498493024),(1346,553978492321456153),(1348,864786796167815192),(1353,131955220668463),(1356,130305953980587),(1367,138554572234864),(1382,9298122867041077305433),(1384,12281905238),(1393,138548666654744),(1396,4169428079254035374094),(1397,16980418785),(1398,873798945037435014)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576113 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xb2054c3590569 0x190a06dc5c5018a 0x12d432140eb883a 0x3ee356801901e7) (w 0x3ac07380e501c2 0x38407986ac81fb 0x190a079c0e701ca 0xa943098019084e)) (q (w 0x3ce07980fd0c8a 0xbc0cd883913b9 0x92408584911296 0x3cc02680db0586) (w 0x9bc07280e101ce 0x36e57585f704e2 0x1712079c1d9027d 0x42c324809f813e))) (q (q (w 0xf64268820f0272 0x384078893507ae 0x6207ec0e501ce 0x12045168127884a) (w 0x12dc07280e701c2 0x83c04f40fd81fa 0x24d41eb83d909a2 0x39407380e101e2)) (q (w 0x3ca04fc0fd0c92 0xe3407e809f0922 0x38406d86310db2 0x27e32180e501ce) (w 0x39451684250c85 0x64079c0e701c2 0x120404f81390966 0x3f607380e101ca)))) (q (q (q (w 0x394070809f01f5 0x3ac322409f81ce 0x39c0ec869681d7 0x111416f80e101ca) (w 0x19241eb83d501d6 0x27a075c0db0c62 0x123407540f381e6 0x27e07e809f01e6)) (q (w 0xeac1158149113d 0x171411a80b70b56 0x384073824901e2 0x36c138826f01ca) (w 0x3ae04f804d0586 0x1214324802f0119 0x3ac4b8894b091e 0x39c06d8631013e))) (q (q (w 0x167204fc0e501c2 0x97400d805711c6 0x55c085401b80e6 0x38601580fe81b7) (w 0xcf2072c12f0029 0x266400c40e7932e 0x27c3b381f481d7 0x3ce3a182d681e3)) (q (w 0x27c12e830f0382 0x27c12e876081f7 0x133c09d8a6c81fb 0x8453883cd0416) (w 0x2fc06280b90132 0xc8419182f505ee 0x1cc07e825d0382 0x9740e08167013e))))) (q (q (q (q (w 0x59c0e040fd813e 0x3207fc09f04ba 0x13407e82f50e5e 0x202207ec0ff0586) (w 0x2bc07d40ff80e6 0x3ca07dc345069a 0x3fc02e80230092 0xc3403d80fb008a)) (q (w 0x5a4085404981fa 0x1cc1e2832101e7 0x3ca07dc049012e 0x25c03980fb063e) (w 0x1cbc07040f38092 0x25c06d858e81c3 0x38617a80e081b7 0x123c12e874d11d1))) (q (q (w 0x25c07980af01c2 0x12603980490126 0x2be04f825d13e5 0xfa070c9950675) (w 0x8a201fc2b9016a 0x9d419d40b583aa 0x36c1ac830d00f6 0x6dc00940f38582)) (q (w 0x1fac00a80f30fda 0x75c05a82c3009a 0x90403980930582 0x4e06d82c106b2) (w 0xb7c17c825f0279 0x38624080e0816b 0x2ba079c2af05b9 0xf8a009c01300ae)))) (q (q (q (w 0x36c186807b01c2 0x4c04382c306da 0x1cc04b80490126 0x4c15786bc80af) (w 0x15c024809300e6 0xdb435e80f304ea 0x1cc16180930026 0x265419e40138092)) (q (w 0x211a02bc30d00f6 0x1b1c1c1831f00a2 0x142043c2c302d2 0x97416180f1063e) (w 0x21e0c6808680a3 0x51c26782b7108d 0x12431e8051010e 0x9a2028c0730706))) (q (q (w 0xc0a04bc2c3009a 0x59c24086330472 0x18d404b863701e2 0xaa4039825d14fe) (w 0x14425c80130092 0x1cc197809900ae 0x242028c0490026 0x1240288045055e)) (q (w 0x39c02240518026 0x4c024830d00f6 0x46410f80ac80af 0x47c29f8917007e) (w 0x2d40db801502a6 0x17407881f5064a 0x11404c83830042 0x974161804d069e)))))) (q (q (q (q (q (w 0x144009804900e6 0x29c4072403f813e 0x12c40b384430052 0x7d418f83230902) (w 0x13404c802101e2 0x4c039825d0586 0xfc0e68211069e 0xabc081403f8026)) (q (w 0x14140224091807e 0xfc2a485b90122 0xfe0288013061a 0x1fac36d88f90029) (w 0x13428b81030112 0x25400980730586 0x15a044c03f055e 0x52a048c0890902))) (q (q (w 0xb7c09c8029010e 0xb0c02682db00ae 0x264011805d00a2 0x1a6404480730026) (w 0x4ba01fc03f0122 0x46400a80570902 0x8402482c3009a 0x1cc009809900ba)) (q (w 0xa0c11b40218052 0x59c01480210e6e 0x8c02482c3009a 0x4e03980130132) (w 0x4c0b4813900ad 0xfc03980b70182 0xa424680ea8027 0xb0c0268109055e)))) (q (q (q (w 0x4e009809500e6 0x238c2b680810325 0x4c04282af0fd6 0x1cc12e82c3009a) (w 0x4c12e888a8027 0x9ca009c01b013e 0x27c0e0401b813e 0x3e04f800e8043)) (q (w 0x12005c09f0015 0x27c1cf4005813e 0x12604f888a807f 0x29a028c09f130d) (w 0x27c3414057813e 0x21e04f89fe80e7 0x7a2044c09f122d 0x27c3b94091813e))) (q (q (w 0x25e04f82fc812b 0x7c204cc09f01d1 0x27c0b140a7813e 0x2be04f81a0815b) (w 0x6aa05ac09f02c9 0x27c11940db813e 0x268c0418100813f 0x18f2041c249048e)) (q (w 0x18dc161804d013a 0x29445a409d8c6a 0x1bc408e893d0d46 0x2740ba8119004a) (w 0x2dc124806103a2 0x63c08c409d817a 0x27405e80b702ea 0x63c4ef863c814b))))) (q (q (q (q (w 0x29417086370c6a 0x242052c09d0182 0x5b412581230432 0x67c052815102a6) (w 0x2ba43194091813a 0x1fc0bc811d0226 0x18dc0cf80450f5a 0x3042988249026e)) (q (w 0x1af4021809d0c22 0x1fe048805500b6 0x81c04d89a3010d 0x8f40bc80750226) (w 0x1fc0ba819f0f5a 0x24402a805b0d7a 0x74404e8249026e 0x1fe0f1821280b7))) (q (q (w 0x24612a82570f51 0x182a04ec48d0061 0x53c014809d0122 0x2942408606814b) (w 0x38611f823a814b 0x24624080910c0d 0x24430580cb0199 0x4dc0a780ef091a)) (q (w 0x3bc05281af01c2 0x19dc2cf40918bfa 0x152c50c856a814b 0x2dc2f985ef0c16) (w 0x31411581d1017a 0x182c0868006819b 0x3340fb84b50052 0x1e2fe80910bf2)))) (q (q (q (w 0x36c391817d0f59 0x49c04080290322 0x17e41618007005a 0x12003c5fd0122) (w 0x36c065805f1476 0xa40c8860b021e 0x17f412884b50102 0x1c2f581af00b2)) (q (w 0x17f421280190122 0x1c02680910bf2 0x17e42fe8425014a 0x1612b82530122) (w 0x17e4003c8050c0d 0x17e4344860680b3 0xa40c4814f0272 0x108c00c85d30102))) (q (q (w 0x2460028601046a 0x1430084230385 0x246048859e814b 0xc4241809d00b1) (w 0x14300825704a6 0x29425a85fc80b3 0x2442cf80590c16 0x94c0e2800680b3)) (q (w 0x64002860104ae 0x1430085f9083e 0x164066802c800f 0x1e077800700b3) (w 0x180400c841d0bf9 0x160038059000a 0x1e12a82530671 0x1c1ab84850c0d))))))) (q (q (q (q (q (q (w 0x17ba003c0050b76 0x142dd80070922 0xce2003c0bf0be6 0x17bc003854b06b6) (w 0x16ec12a82530922 0x16ea003c607000a 0x160038005090a 0x4fa003c3e10275)) (q (w 0x4dc0f3405986ba 0x92405087308123 0x7440ba89a2813b 0x2840dc805a8143) (w 0x3040e8804d0586 0x8ac02280b7018a 0x7c0a740a18492 0x8ac09b81fd00fe))) (q (q (w 0x7c11e80a6803f 0x744050809f0e02 0x7e1248175017a 0x12fc2a282350a8d) (w 0x1141ac80d480ff 0x7c03f80c512ae 0x8144b2409f8492 0x13406289570182)) (q (w 0x296124801f0143 0x120c3df82350b69 0x255c04f80a506ba 0x92400f807f018a) (w 0x17443358566803f 0xb8405b844d046a 0x30400f804d0586 0x27e12480c512ae)))) (q (q (q (w 0x4ec0e580430115 0x27c10e86ed049a 0xb0c06082e109d2 0x924062801f009a) (w 0x22c10b80788117 0x8ac00f81f90182 0x1502045c03100f3 0x27e02681a7142a)) (q (w 0x29629c82c701e9 0x16c052809f0305 0x304045801f009a 0x1e405b80c5017a) (w 0x255c1ac864e8117 0x22c4ad807f12ca 0x3140608045003e 0x2b3203cc0790492))) (q (q (w 0x2f409e85410cd6 0x31417081d1016e 0x30400f804d0586 0x7e062805b0456) (w 0x112045c2490142 0x1e4045810d06b2 0x924062895700fe 0x76c058401f803e)) (q (w 0x4ac3f985a480f3 0x169413b8079003e 0x1ed4026801f0256 0x404685a7017e) (w 0x123c2d68491005a 0x4ac08584850b6a 0x37c058402d803e 0x218c03cc04d0586))))) (q (q (q (q (w 0x4ac248810b005a 0x30c2d3402d803e 0x2c42da8063011a 0xc004808f090a) (w 0x4ac02682c3005a 0x42a004c48f003e 0x242bf849100f2 0x18e12e87ac805b)) (q (w 0xb0c0e3812303e5 0x242bf8491009a 0x832004c02d0216 0x2c404781bb0aaa) (w 0x4ac2d2802f0be2 0xb600f800903f2 0x271c4628a990329 0x188405c8a6d015e))) (q (q (w 0x7fc0468117022a 0x12143ac81bd15a2 0x17c457686af0146 0x15402682c3051e) (w 0x169401783db005a 0x7c00481f90256 0x7e424786250216 0x18c067402d8012)) (q (w 0x13202ac04d0586 0x1cc0c2406381ae 0x14da039c009127a 0x1cc04e8063035a) (w 0xb0c13b87ad0626 0x13c021802d009a 0x121401c808d0022 0xbc0fc812b01f2)))) (q (q (q (w 0x7c3ac800f022e 0x3dc31940118012 0x121401c808d0022 0x51407c8055011e) (w 0x7c00481f90256 0x42c091811d005e 0xe63ac80088023 0x143c0f281110ac5)) (q (w 0x2c403d808f0582 0x4403780390112 0xbc08e81230216 0x7c00481f90256) (w 0x20d42d34011805a 0x16d41ad803d0712 0x48401d800b03ca 0x2c43ac88630376))) (q (q (w 0x28c544802d0256 0x2e008801f0012 0x494094875f01bd 0x42c00481f90586) (w 0x134008800b006e 0x1bf2004c009037a 0x26004801f004e 0x461a5800b8032)) (q (w 0x2a00cc0090365 0x73c0db401f8d32 0xb600487a2804f 0x61a017c0090259) (w 0x1413040378012 0xe60048512800b 0x57200ac0090029 0x2409a40438012)))))) (q (q (q (q (q (w 0x13e00481de809b 0x57a02ac00903dd 0x2400640638012 0x260048090801b) (w 0x62039c2a10015 0x4c1c540798312 0x2a03fc2af100e 0x504225408b944a)) (q (w 0x109c378856e811b 0x52047c577045a 0x120c4cd409182ee 0x15641ae865b0766) (w 0x1e4040409d817a 0x195c327853680f3 0x93a04fc17502e6 0x268c11e8087014e))) (q (q (w 0x27c0068699048e 0x21e04e81390902 0x10c32b80330895 0x21c32d809f0c9a) (w 0x196c0e98141013a 0x9242e480bd0ab2 0xce246809d010e 0x172405e85050ab1)) (q (w 0xcc313850d0492 0x62019c09d0462 0x74c313804380fa 0x9242e480bd0ab2) (w 0x196c08680810312 0xce0198029010e 0x71400584811449 0x15da043c033002a)))) (q (q (q (w 0x1234512409d816e 0xcc0058015013f 0x9242e4807d0c4e 0x432050c0bd0ab2) (w 0x1f431380a10052 0x2f42ac82490b92 0x28e0e980788143 0x1428c83cf0015)) (q (w 0x14149813c800b 0x6fc4788105029a 0x74c019801508ca 0x196c05080a306ba) (w 0x172405e8559010e 0xe441c786410492 0xe4c32e838d01a6 0xd740e9849d013a))) (q (q (w 0x2f42ac80870cb6 0xd7409f82490b92 0x2f42ac80870cb6 0x21c02c865a800b) (w 0x1bb2019c0bd0ab2 0x1974018852b000e 0x14019838d0726 0x232002c249013a)) (q (w 0x4f416f802f02aa 0x142f0804d0cae 0x5ac00a40078052 0xce08e8014805f) (w 0x102026c8d50029 0x2c0ea80390976 0x1064dc85ca8073 0x2a02cc5af0fe1))))) (q (q (q (q (w 0x2b8a03cc1d300f2 0x225400a40878062 0x27610a800a811b 0x72050c17b0015) (w 0x7742a4401d82d6 0x6603d8018814b 0x31a039c02900e5 0x1ee17a89130b02)) (q (w 0x18d202dc05b0029 0x14c0124005800a 0x9dc0ee402585f2 0x54030811880a7) (w 0x1f603e80a2814f 0x5202fc05f0029 0x4dc09240a382e2 0x3060918014815f))) (q (q (w 0x52063c16d0029 0x51400a406180c2 0x33e3ec8014819b 0x52069c7db0029) (w 0x68c00a40d582c2 0x37e475801481af 0x52070c9a90029 0x278c00a40e58dca)) (q (w 0x3a64bc801481cf 0x52075c2830029 0x24bc00a40ef93ce 0x3d64ee801481e7) (w 0x162a07bc1370e55 0x4dc0f540f9826e 0x3f63ba801481f7 0x5204cc0990029)))) (q (q (q (w 0x4dc12240ad815a 0x4063c6801481ff 0x52081c1970029 0x36c00a410582de) (w 0x1ae09b806a81b7 0x52036c06d0029 0x7400a41118aaa 0x44e3f58014803b)) (q (w 0x5208ac22b0029 0x9400a4117911e 0x962d780a4802b 0x1fb200ac0910029) (w 0x554027409185f2 0x2960b38386809f 0x18403f80e701c9 0x1542f440df81be))) (q (q (w 0x105c54c827880ab 0x89c4838285074a 0x83406b815a81cf 0x34c04c40d790ae) (w 0x62a069c04d0133 0x466088810f02f2 0x19404480c70206 0x7a032c0c10066)) (q (w 0xc0c32d40898056 0x3f416781168183 0x36c00780990716 0x35c42b820d00ea) (w 0x2a00ec01d0402 0xac00840758056 0x34402f80d28057 0x2660768857041a)))))))) (q (q (q (q (q (q (w 0x3e007822501e5 0x46c0fd80c10ca5 0xe1c1c6801f003a 0x39402480130552) (w 0x454014804500c2 0xa405080290022 0x3a4080804e803b 0x4c082818b021e)) (q (w 0x1fc04c80e500ca 0x1eb200fc01d0a46 0x2040c8817d015a 0x741a5800b0093) (w 0x37c015401d803e 0x41c041401d803a 0x1a6400a80a70192 0x2ac06c88a50016))) (q (q (w 0x7406a80e10226 0x4c1c3806100fe 0x604077401581ca 0x4c1c3838d002a) (w 0x740e2801101ca 0x1af406c800a802b 0x2c20b8a7e803f 0x3a407780690192)) (q (w 0x16c009801f0202 0x27403f80e502f6 0x121400e81c5002a 0x9fc16d4015803a) (w 0x29200dc0210036 0x17c00d401d872a 0x148c086811904ca 0x5400e807f0132)))) (q (q (q (w 0x7e08a809a8037 0x12400f801b0021 0x179a00dc01f0036 0x1d640d8401f804a) (w 0x3bc14c80e1045e 0xa3402b809501d6 0x314009804d070e 0x2e403080e50272)) (q (w 0x714008801b002a 0x6e04480118036 0x3c18980a30169 0x1122007c28d0442) (w 0x3c03d8133019a 0x124410682650222 0xd403f80f515da 0x3e00a82f50022))) (q (q (w 0x6c00784850021 0xd2c03a8010801f 0x964338400f801e 0x461d8863f09c6) (w 0x82200ac481001d 0x1cc00dc061019e 0x3c08a806f0066 0x23f2010c00f029e)) (q (w 0x38c00a80dd0ed6 0x2cc04740258042 0x6643a280bf0022 0x34375863f08ce) (w 0x1b400d894d008a 0x1bc019802f011a 0x1bc00a8025022a 0x53c0108115001e))))) (q (q (q (q (w 0x3e007848f001e 0x25f2002c0630009 0x2bb407c401181ce 0x100200ac00f00fe) (w 0x3dc00dc0bb008e 0x38c0574021801e 0x9607c82010276 0x32015c20f0261)) (q (w 0xce007802f946a 0x11e006809f001d 0x1dfc32d8357000d 0x289439985c90902) (w 0x342148047008a 0x1e0198015001e 0x400180350049 0x6019800f000e))) (q (q (w 0x400780290009 0x14dc01385c88003 0x3421485e10ab2 0xe00080c3001e) (w 0xba003c033002a 0x1c0018093110a 0xe00080bf001e 0x600180c50001)) (q (w 0xbd402e891500f5 0x1e000814e8007 0x162006c0010219 0x1142dc8001029e) (w 0x562a485db001a 0x112012c0010271 0x424146401f803e 0x3c02a8001004f)))) (q (q (q (w 0x940a7801f0bc2 0x42c00085b9002a 0x408540158002 0x1c403c8660803f) (w 0x1144dc85cb0ab6 0x2a4c0128211001a 0x2b8a014c015001e 0xbe00581e100fa)) (q (w 0x83c104803b015d 0xce0078a85007a 0xcc2af86890aad 0xce03b8189001e) (w 0x184431d80530c65 0x32c00580330aa6 0x3c51a8997008a 0xa4012800d000e))) (q (q (w 0x94022802f002a 0xbe006800f146a 0x25c058801700d5 0x324025801b0042) (w 0x67401b820f0412 0x173c01c85d10022 0x3fc01785470b86 0x84401480150002)) (q (w 0x3c51a8025008a 0x10c5714011801a 0xd7a00aca350016 0x271c028837f04ce) (w 0x400e80270732 0x5fc0c48014802f 0x434022800b00ee 0x941088029002e)))))) (q (q (q (q (w 0x3c51a80110002 0xb42f34011803e 0x562a485b90bbe 0x3c03f888501ed) (w 0x2b8c47c8aae802f 0x19c087401b82fe 0x2c000808100fe 0x440858015008a)) (q (w 0x177c21680250002 0x5a00ac00f000e 0x20406c81890032 0x94108800f0012) (w 0x4008810b000e 0x67407880fa8013 0x3c06c807f002e 0x240008011002f))) (q (q (w 0x1c0078a250016 0x844020800e8013 0x42c0128009002a 0x400b40098002) (w 0x3c51280090016 0x322004c011000e 0x2444f08003007e 0x4c011801b070e)) (q (w 0x20403f810f110a 0x440858025001e 0x22c00480150002 0x782001c00f000e) (w 0xc4022808700fa 0x4012810d0492 0x1400140098006 0xa002c009001e)))) (q (q (q (w 0x160028009818a 0xc402280a90ba1 0x159c2a385c3001a 0xc12480b7000a) (w 0x21444240038012 0x4007807f01f6 0x2ec00140058006 0x176c4b085de8013)) (q (w 0xec01582088023 0x40be87ad0716 0x9400680450022 0x20400780070012) (w 0x1c00787030016 0x42c00180bf000a 0x600180bd0002 0x96c000400384ba))) (w 0x30716 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h79 h80 h93 h95 h109 h111 h117 h123 h125 h128 h136
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2576113 := ⟨⟨⟨⟨⟨(R u65 Z24 65),(R u93 Z1478 93),Z2696,Z4095⟩,⟨Z541,Z1780,(R u127 (R u123 Z3049 123) 127),Z541⟩,⟨Z967,Z2055,(R u63 Z3274 63),Z967⟩,⟨Z1228,Z2274,Z3982,Z1228⟩⟩,⟨⟨(R u65 Z128 65),(R u93 Z1533 93),(R u63 Z2814 63),Z4115⟩,⟨(R u80 Z598 80),(R u98 Z1838 98),(R u123 Z3099 123),(R u80 Z598 80)⟩,⟨(R u93 Z1057 93),(R u98 Z2148 98),Z3896,(R u93 Z1057 93)⟩,⟨(R u82 Z1322 82),(R u109 Z2363 109),Z4021,(R u82 Z1322 82)⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1630 u16 16) u160 160),Z2901,(R Z4143 u117 117)⟩,⟨(R u80 (R u79 Z811 79) 80),(R u98 Z1950 98),(R Z3199 u190 190),(R u80 (R u79 Z811 79) 80)⟩,⟨(R Z1155 u151 151),(R (R Z2196 u59 59) u171 171),Z3918,(R Z1155 u151 151)⟩,⟨(R u123 Z1377 123),(R u80 Z2476 80),Z4039,(R u123 Z1377 123)⟩⟩,⟨⟨(R u79 Z346 79),(R u34 (R Z1729 u2 2) 34),(R u123 Z2954 123),Z4163⟩,⟨(R u82 Z909 82),Z2019,(R u63 Z3238 63),(R u82 Z909 82)⟩,⟨Z1199,Z2252,Z3939,Z1199⟩,⟨Z1427,(R (R Z2620 u59 59) u179 179),(R Z4074 u117 117),Z1427⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R u93 (R Z1497 u77 77) 93) u95 95) u125 125),(R Z2722 u181 181),Z4100⟩,⟨(R u79 Z545 79),Z1794,(R u127 (R u123 Z3056 123) 127),(R u79 Z545 79)⟩,⟨(R u82 Z998 82),Z2060,Z3493,(R u82 Z998 82)⟩,⟨Z1235,(R (R (R u109 (R Z2326 u77 77) 109) u111 111) u125 125),Z3994,Z1235⟩⟩,⟨⟨Z175,Z1539,(R u63 Z2821 63),Z4120⟩,⟨Z615,Z1852,(R u123 Z3106 123),Z615⟩,⟨(R u82 Z1107 82),(R u98 Z2157 98),Z3903,(R u82 Z1107 82)⟩,⟨(R u82 Z1331 82),Z2369,Z4026,(R u82 Z1331 82)⟩⟩,⟨⟨Z330,(R u80 Z1644 80),(R (R Z2909 u119 119) u128 128),Z4150⟩,⟨(R u80 Z829 80),(R Z1983 u167 167),Z3221,(R u80 Z829 80)⟩,⟨Z1167,(R u123 Z2206 123),Z3925,Z1167⟩,⟨(R u123 Z1387 123),(R Z2537 u117 117),(R Z4045 u117 117),(R u123 Z1387 123)⟩⟩,⟨⟨(R u80 Z399 80),(R u98 Z1736 98),Z2991,Z4167⟩,⟨(R u82 (R Z916 u66 66) 82),Z2039,(R u63 Z3245 63),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1211,Z2256,Z3946,Z1211⟩,⟨Z1432,(R u123 Z2640 123),Z4078,Z1432⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1516,Z2755,Z4105⟩,⟨(R u79 Z551 79),Z1799,(R u127 (R u123 Z3063 123) 127),(R u79 Z551 79)⟩,⟨(R u82 Z1008 82),(R u109 Z2096 109),Z3632,(R u82 Z1008 82)⟩,⟨(R u93 Z1268 93),Z2344,(R Z4008 u117 117),(R u93 Z1268 93)⟩⟩,⟨⟨(R Z188 u66 66),(R u63 Z1560 63),Z2859,Z4134⟩,⟨(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111),(R Z1901 u117 117),(R Z3123 u128 128),(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111)⟩,⟨(R u82 Z1115 82),Z2177,Z3909,(R u82 Z1115 82)⟩,⟨(R (R Z1363 u59 59) u155 155),(R u63 Z2399 63),Z4030,(R (R Z1363 u59 59) u155 155)⟩⟩,⟨⟨(R u79 Z335 79),Z1659,Z2919,Z4155⟩,⟨(R u82 (R u65 Z864 65) 82),Z1991,(R (R Z3225 u125 125) u128 128),(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u123 Z2216 123),Z3929,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1401,(R u34 (R u18 Z2561 18) 34),Z4049,Z1401⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1742 98),Z3003,(R u65 Z446 65)⟩,⟨Z949,Z2043,(R u63 Z3266 63),Z949⟩,⟨Z1215,Z2262,Z3950,Z1215⟩,⟨Z1438,Z2670,Z4082,Z1438⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u93 Z1528 93),(R Z2802 u117 117),Z4110⟩,⟨Z562,(R u98 Z1828 98),(R (R Z3092 u59 59) u188 188),Z562⟩,⟨Z1021,(R u109 Z2109 109),Z3799,Z1021⟩,⟨Z1285,(R u109 Z2358 109),Z4016,Z1285⟩⟩,⟨⟨(R u65 Z233 65),Z1606,(R Z2883 u184 184),Z4138⟩,⟨(R u80 (R u79 Z807 79) 80),(R u98 Z1938 98),Z3177,(R u80 (R u79 Z807 79) 80)⟩,⟨Z1132,(R (R Z2191 u59 59) u171 171),Z3914,Z1132⟩,⟨Z1369,(R (R Z2459 u16 16) u176 176),Z4035,Z1369⟩⟩,⟨⟨Z342,(R u98 (R u65 Z1689 65) 98),(R (R Z2938 u59 59) u185 185),(R Z4159 u117 117)⟩,⟨(R u82 Z902 82),(R (R Z2008 u111 111) u119 119),(R u63 Z3232 63),(R u82 Z902 82)⟩,⟨Z1191,Z2230,(R Z3935 u117 117),Z1191⟩,⟨Z1421,(R u98 (R u82 Z2587 82) 98),Z4068,Z1421⟩⟩,⟨⟨Z495,Z1769,Z3015,Z495⟩,⟨Z961,Z2047,(R u63 Z3270 63),Z961⟩,⟨Z1223,Z2269,Z3957,Z1223⟩,⟨Z1443,Z2690,Z4091,Z1443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u93 (R Z1494 u77 77) 93) u95 95),Z2697,Z4096⟩,⟨Z542,Z1789,(R u127 (R u123 Z3050 123) 127),Z542⟩,⟨Z969,Z2056,Z3324,Z969⟩,⟨Z1229,(R u109 Z2307 109),Z3984,Z1229⟩⟩,⟨⟨(R u65 Z129 65),(R u93 Z1534 93),(R u63 Z2815 63),Z4117⟩,⟨(R u80 Z603 80),(R u98 Z1839 98),(R u123 Z3100 123),(R u80 Z603 80)⟩,⟨(R u93 Z1063 93),(R u98 Z2151 98),Z3899,(R u93 Z1063 93)⟩,⟨(R u82 Z1323 82),(R u109 Z2364 109),Z4022,(R u82 Z1323 82)⟩⟩,⟨⟨Z300,(R (R Z1631 u16 16) u160 160),Z2904,(R Z4144 u117 117)⟩,⟨(R u80 (R u79 Z812 79) 80),Z1958,(R Z3200 u190 190),(R u80 (R u79 Z812 79) 80)⟩,⟨Z1156,(R u123 Z2199 123),Z3921,Z1156⟩,⟨Z1381,(R u80 Z2479 80),Z4041,Z1381⟩⟩,⟨⟨Z349,(R u98 Z1730 98),(R Z2963 u125 125),Z4164⟩,⟨(R u82 Z910 82),Z2020,(R u63 Z3239 63),(R u82 Z910 82)⟩,⟨Z1200,Z2253,Z3942,Z1200⟩,⟨Z1428,(R u123 Z2628 123),Z4075,Z1428⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R u93 (R Z1498 u77 77) 93) u125 125),(R Z2724 u181 181),Z4101⟩,⟨Z546,Z1795,(R u127 (R u123 Z3057 123) 127),Z546⟩,⟨(R u82 Z999 82),Z2063,Z3496,(R u82 Z999 82)⟩,⟨(R Z1260 u29 29),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z3996,(R Z1260 u29 29)⟩⟩,⟨⟨Z184,Z1541,(R u63 Z2823 63),Z4121⟩,⟨(R u80 Z713 80),(R u109 Z1880 109),Z3111,(R u80 Z713 80)⟩,⟨(R u82 Z1108 82),(R u98 Z2160 98),Z3905,(R u82 Z1108 82)⟩,⟨(R u82 Z1332 82),Z2381,Z4027,(R u82 Z1332 82)⟩⟩,⟨⟨(R u79 Z331 79),(R u80 Z1646 80),(R (R Z2910 u119 119) u128 128),Z4152⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1984 u167 167),Z3222,(R u18 (R u1 Z838 1) 18)⟩,⟨(R Z1176 u95 95),(R u123 Z2210 123),Z3926,(R Z1176 u95 95)⟩,⟨(R Z1388 u95 95),Z2538,Z4046,(R Z1388 u95 95)⟩⟩,⟨⟨Z402,(R u98 Z1737 98),Z2992,Z402⟩,⟨Z917,Z2040,(R u63 Z3246 63),Z917⟩,⟨Z1212,Z2257,Z3947,Z1212⟩,⟨Z1433,(R Z2643 u119 119),Z4079,Z1433⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1519,Z2793,Z4107⟩,⟨(R u79 Z555 79),(R u34 Z1811 34),(R u123 Z3068 123),(R u79 Z555 79)⟩,⟨(R u82 Z1009 82),(R u109 Z2097 109),Z3639,(R u82 Z1009 82)⟩,⟨(R u93 Z1273 93),Z2345,Z4010,(R u93 Z1273 93)⟩⟩,⟨⟨(R Z190 u66 66),(R u63 Z1562 63),Z2869,Z4135⟩,⟨(R u80 (R u79 Z804 79) 80),(R u98 Z1932 98),(R u63 Z3125 63),(R u80 (R u79 Z804 79) 80)⟩,⟨(R u82 Z1120 82),Z2181,Z3911,(R u82 Z1120 82)⟩,⟨(R (R Z1364 u59 59) u155 155),Z2435,Z4031,(R (R Z1364 u59 59) u155 155)⟩⟩,⟨⟨Z336,(R u34 (R u1 Z1663 1) 34),(R (R Z2933 u59 59) u185 185),Z4156⟩,⟨(R u82 (R u65 Z866 65) 82),Z1997,(R (R Z3226 u125 125) u128 128),(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2218 u111 111),Z3931,(R (R Z1181 u95 95) u119 119)⟩,⟨Z1404,(R u98 (R u82 Z2577 82) 98),Z4065,Z1404⟩⟩,⟨⟨(R u65 Z447 65),(R u98 (R Z1745 u66 66) 98),Z3004,(R u65 Z447 65)⟩,⟨Z950,Z2044,(R u63 Z3267 63),Z950⟩,⟨Z1216,Z2265,Z3952,Z1216⟩,⟨Z1439,Z2678,Z4085,Z1439⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u93 Z1529 93),(R Z2804 u117 117),Z4111⟩,⟨Z565,(R u98 Z1829 98),(R (R Z3093 u59 59) u188 188),Z565⟩,⟨Z1023,Z2114,Z3849,Z1023⟩,⟨(R u18 Z1297 18),(R u109 Z2359 109),Z4017,(R u18 Z1297 18)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1627 u16 16) u160 160),(R Z2884 u184 184),Z4139⟩,⟨(R u80 (R u79 Z808 79) 80),(R u98 Z1942 98),Z3184,(R u80 (R u79 Z808 79) 80)⟩,⟨(R Z1151 u151 151),(R Z2192 u171 171),Z3915,(R Z1151 u151 151)⟩,⟨Z1370,(R (R Z2460 u16 16) u176 176),Z4036,Z1370⟩⟩,⟨⟨(R u79 Z343 79),(R u98 (R u65 Z1692 65) 98),(R u123 Z2941 123),(R Z4160 u117 117)⟩,⟨(R u82 Z903 82),(R (R Z2009 u111 111) u119 119),(R u63 Z3234 63),(R u82 Z903 82)⟩,⟨Z1192,Z2233,Z3936,Z1192⟩,⟨Z1423,Z2594,Z4070,Z1423⟩⟩,⟨⟨Z512,Z1777,Z3016,Z512⟩,⟨Z962,Z2051,(R u63 Z3271 63),Z962⟩,⟨Z1224,Z2270,Z3958,Z1224⟩,⟨Z1444,Z2691,Z4092,Z1444⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R u93 Z1495 93) u95 95) u125 125),Z2699,Z4098⟩,⟨(R u79 Z543 79),Z1790,(R u127 (R u123 Z3051 123) 127),(R u79 Z543 79)⟩,⟨Z970,Z2057,Z3328,Z970⟩,⟨Z1231,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3988,Z1231⟩⟩,⟨⟨(R u65 Z130 65),(R u93 Z1535 93),(R u63 Z2817 63),Z4118⟩,⟨(R u80 Z609 80),(R u98 Z1841 98),(R u123 Z3101 123),(R u80 Z609 80)⟩,⟨(R Z1072 u117 117),(R u98 Z2152 98),Z3900,(R Z1072 u117 117)⟩,⟨(R u82 Z1325 82),(R u109 Z2365 109),Z4023,(R u82 Z1325 82)⟩⟩,⟨⟨Z310,(R (R Z1632 u16 16) u160 160),(R (R Z2906 u119 119) u128 128),Z4146⟩,⟨(R u80 (R u79 Z813 79) 80),(R Z1979 u167 167),(R Z3201 u190 190),(R u80 (R u79 Z813 79) 80)⟩,⟨Z1158,Z2200,Z3922,Z1158⟩,⟨(R u123 Z1382 123),(R (R Z2482 u111 111) u128 128),Z4043,(R u123 Z1382 123)⟩⟩,⟨⟨(R u80 Z387 80),(R u98 Z1731 98),Z2965,Z4165⟩,⟨(R u82 Z912 82),Z2021,(R u63 Z3240 63),(R u82 Z912 82)⟩,⟨Z1202,Z2254,Z3943,Z1202⟩,⟨Z1429,(R u123 Z2629 123),Z4076,Z1429⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),(R Z2726 u181 181),Z4102⟩,⟨Z548,Z1796,(R u127 (R u123 Z3061 123) 127),Z548⟩,⟨(R u82 Z1000 82),Z2064,Z3559,(R u82 Z1000 82)⟩,⟨(R u93 Z1262 93),Z2329,Z4000,(R u93 Z1262 93)⟩⟩,⟨⟨Z186,Z1545,(R u63 Z2824 63),Z4122⟩,⟨(R Z722 u77 77),(R u109 Z1887 109),Z3112,(R Z722 u77 77)⟩,⟨(R u82 Z1109 82),Z2166,Z3906,(R u82 Z1109 82)⟩,⟨Z1337,(R u63 Z2388 63),Z4028,Z1337⟩⟩,⟨⟨Z333,(R u80 Z1649 80),(R Z2911 u128 128),(R Z4153 u117 117)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1985,Z3223,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2211,Z3927,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1394,(R Z2539 u117 117),Z4047,Z1394⟩⟩,⟨⟨(R u1 Z420 1),(R u98 Z1739 98),Z2997,(R u1 Z420 1)⟩,⟨Z935,Z2041,(R (R u63 (R Z3247 u59 59) 63) u191 191),Z935⟩,⟨Z1213,Z2258,Z3948,Z1213⟩,⟨Z1436,Z2647,Z4080,Z1436⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1520,Z2794,Z4108⟩,⟨(R u79 Z556 79),(R u98 Z1826 98),Z3071,(R u79 Z556 79)⟩,⟨(R u82 Z1010 82),(R u109 Z2102 109),Z3642,(R u82 Z1010 82)⟩,⟨(R u93 Z1274 93),(R u109 Z2356 109),Z4012,(R u93 Z1274 93)⟩⟩,⟨⟨(R u65 Z227 65),(R u63 Z1571 63),(R Z2880 u184 184),(R Z4136 u117 117)⟩,⟨(R u80 (R u79 Z805 79) 80),(R u98 Z1936 98),(R u63 Z3126 63),(R u80 (R u79 Z805 79) 80)⟩,⟨(R u82 Z1121 82),Z2183,Z3912,(R u82 Z1121 82)⟩,⟨(R (R Z1366 u59 59) u155 155),(R (R Z2457 u16 16) u176 176),Z4032,(R (R Z1366 u59 59) u155 155)⟩⟩,⟨⟨(R u79 Z340 79),(R u34 (R u1 Z1668 1) 34),(R (R Z2934 u59 59) u185 185),Z4157⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2005 u111 111) u119 119),(R (R Z3227 u125 125) u128 128),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1182,Z2223,Z3933,Z1182⟩,⟨Z1413,(R u98 (R u82 Z2583 82) 98),Z4066,Z1413⟩⟩,⟨⟨(R u65 Z452 65),Z1746,Z3010,(R u65 Z452 65)⟩,⟨Z951,Z2045,(R u63 Z3268 63),Z951⟩,⟨Z1217,Z2266,Z3954,Z1217⟩,⟨Z1440,Z2679,Z4086,Z1440⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u93 Z1530 93),(R u63 Z2808 63),Z4112⟩,⟨Z575,(R u98 Z1836 98),(R (R Z3094 u59 59) u188 188),Z575⟩,⟨(R u93 Z1051 93),Z2117,Z3866,(R u93 Z1051 93)⟩,⟨(R u82 Z1316 82),(R u109 Z2361 109),Z4019,(R u82 Z1316 82)⟩⟩,⟨⟨(R Z244 u77 77),(R Z1628 u160 160),Z2897,Z4140⟩,⟨(R u80 (R u79 Z809 79) 80),(R u98 Z1943 98),Z3194,(R u80 (R u79 Z809 79) 80)⟩,⟨(R Z1153 u151 151),(R (R Z2193 u59 59) u171 171),Z3916,(R Z1153 u151 151)⟩,⟨(R u123 Z1371 123),(R (R Z2461 u16 16) u176 176),Z4037,(R u123 Z1371 123)⟩⟩,⟨⟨(R u79 Z344 79),(R u98 (R u65 Z1694 65) 98),(R u123 Z2942 123),(R Z4161 u117 117)⟩,⟨(R u82 Z906 82),(R (R Z2010 u111 111) u119 119),(R u63 Z3235 63),(R u82 Z906 82)⟩,⟨Z1196,Z2242,Z3937,Z1196⟩,⟨Z1425,(R (R Z2615 u59 59) u179 179),Z4072,Z1425⟩⟩,⟨⟨Z522,Z1778,Z3017,Z522⟩,⟨Z964,Z2053,(R u63 Z3272 63),Z964⟩,⟨Z1226,Z2272,Z3959,Z1226⟩,⟨Z1445,Z2692,(R Z4093 u117 117),Z1445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R u93 (R Z1496 u77 77) 93) u95 95) u125 125),(R Z2721 u181 181),Z4099⟩,⟨(R u79 Z544 79),Z1791,(R u127 (R u123 Z3055 123) 127),(R u79 Z544 79)⟩,⟨(R u82 Z997 82),Z2059,Z3488,(R u82 Z997 82)⟩,⟨Z1234,(R (R (R u109 (R Z2325 u77 77) 109) u111 111) u125 125),Z3992,Z1234⟩⟩,⟨⟨Z139,(R u93 Z1536 93),(R u63 Z2820 63),(R Z4119 u117 117)⟩,⟨(R u80 Z610 80),Z1850,(R u123 Z3105 123),(R u80 Z610 80)⟩,⟨(R u82 Z1103 82),(R u98 Z2154 98),Z3901,(R u82 Z1103 82)⟩,⟨(R u82 Z1329 82),Z2367,Z4025,(R u82 Z1329 82)⟩⟩,⟨⟨(R u79 Z328 79),Z1643,(R (R Z2907 u119 119) u128 128),Z4148⟩,⟨(R u80 Z822 80),(R Z1982 u167 167),Z3220,(R u80 Z822 80)⟩,⟨Z1161,Z2205,Z3923,Z1161⟩,⟨(R u123 Z1383 123),Z2499,Z4044,(R u123 Z1383 123)⟩⟩,⟨⟨(R u80 Z388 80),(R u98 Z1735 98),Z2966,Z4166⟩,⟨(R u82 Z914 82),Z2031,(R u63 Z3244 63),(R u82 Z914 82)⟩,⟨Z1210,Z2255,Z3944,Z1210⟩,⟨Z1430,Z2630,Z4077,Z1430⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1500,Z2753,Z4103⟩,⟨(R u79 Z550 79),Z1798,(R u127 (R u123 Z3062 123) 127),(R u79 Z550 79)⟩,⟨(R u82 Z1007 82),(R u109 Z2091 109),Z3606,(R u82 Z1007 82)⟩,⟨(R u93 Z1267 93),Z2342,Z4006,(R u93 Z1267 93)⟩⟩,⟨⟨Z187,Z1552,(R u63 Z2826 63),Z4123⟩,⟨(R u80 (R u79 Z755 79) 80),(R u109 Z1893 109),Z3113,(R u80 (R u79 Z755 79) 80)⟩,⟨(R u82 Z1113 82),Z2170,Z3907,(R u82 Z1113 82)⟩,⟨Z1341,(R u63 Z2390 63),(R Z4029 u117 117),Z1341⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1654 u95 95) u128 128),Z2912,Z4154⟩,⟨(R u82 (R u65 Z862 65) 82),Z1988,(R (R Z3224 u125 125) u128 128),(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u123 Z2212 123),Z3928,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1400,(R u34 (R u18 Z2557 18) 34),Z4048,Z1400⟩⟩,⟨⟨(R u65 Z441 65),(R u98 Z1740 98),Z2998,(R u65 Z441 65)⟩,⟨Z948,Z2042,(R u63 Z3265 63),Z948⟩,⟨Z1214,Z2261,Z3949,Z1214⟩,⟨Z1437,Z2652,Z4081,Z1437⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u93 Z1527 93),Z2795,(R Z4109 u117 117)⟩,⟨(R u79 Z557 79),(R u98 Z1827 98),Z3083,(R u79 Z557 79)⟩,⟨(R u82 Z1011 82),(R u109 Z2103 109),Z3756,(R u82 Z1011 82)⟩,⟨(R u93 Z1280 93),(R u109 Z2357 109),Z4014,(R u93 Z1280 93)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1574 u15 15) u29 29),(R Z2881 u184 184),Z4137⟩,⟨(R u80 (R u79 Z806 79) 80),(R u98 Z1937 98),(R u63 Z3135 63),(R u80 (R u79 Z806 79) 80)⟩,⟨Z1129,Z2188,(R Z3913 u117 117),Z1129⟩,⟨(R (R Z1367 u59 59) u155 155),(R (R Z2458 u16 16) u176 176),Z4033,(R (R Z1367 u59 59) u155 155)⟩⟩,⟨⟨(R u79 Z341 79),(R u34 (R u1 Z1669 1) 34),(R (R Z2935 u59 59) u185 185),(R Z4158 u117 117)⟩,⟨(R u82 Z901 82),(R Z2006 u111 111),(R Z3228 u125 125),(R u82 Z901 82)⟩,⟨Z1190,Z2229,Z3934,Z1190⟩,⟨Z1414,(R u98 (R u82 Z2586 82) 98),Z4067,Z1414⟩⟩,⟨⟨(R Z455 u77 77),Z1763,Z3013,(R Z455 u77 77)⟩,⟨Z960,Z2046,(R u63 Z3269 63),Z960⟩,⟨Z1218,Z2267,(R Z3956 u117 117),Z1218⟩,⟨Z1442,Z2680,Z4090,Z1442⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u93 Z1532 93),(R u63 Z2811 63),Z4113⟩,⟨(R u80 Z597 80),(R u98 Z1837 98),(R (R Z3096 u59 59) u188 188),(R u80 Z597 80)⟩,⟨Z1052,(R u98 Z2145 98),Z3895,Z1052⟩,⟨(R u82 Z1319 82),(R u109 Z2362 109),Z4020,(R u82 Z1319 82)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1629 u16 16) u160 160),Z2898,Z4142⟩,⟨(R u80 (R u79 Z810 79) 80),(R u98 Z1948 98),(R Z3198 u190 190),(R u80 (R u79 Z810 79) 80)⟩,⟨(R Z1154 u151 151),(R (R Z2195 u59 59) u171 171),Z3917,(R Z1154 u151 151)⟩,⟨(R u123 Z1376 123),(R u80 Z2474 80),Z4038,(R u123 Z1376 123)⟩⟩,⟨⟨Z345,(R u98 (R u65 Z1695 65) 98),Z2948,Z4162⟩,⟨(R u82 Z907 82),Z2011,(R u63 Z3236 63),(R u82 Z907 82)⟩,⟨Z1197,Z2250,Z3938,Z1197⟩,⟨Z1426,(R (R Z2619 u59 59) u179 179),Z4073,Z1426⟩⟩,⟨⟨(R u79 Z539 79),Z1779,(R u127 (R u123 Z3045 123) 127),(R u79 Z539 79)⟩,⟨Z966,Z2054,(R u63 Z3273 63),Z966⟩,⟨Z1227,Z2273,Z3981,Z1227⟩,⟨Z1446,Z2693,(R Z4094 u117 117),Z1446⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2539506 : Store4 := (node (node (node (node (node (lf 548875) (lf 495430047025676302) (lf 66526426882073) (lf 3178773)) (node (lf 87420906365067) (lf 102816351084699) (lf 6510338135) (lf 128653061865496)) (node (lf 100615985488019) (lf 129207314784459) (lf 4501501009324950700106) (lf 136351119769646)) (node (lf 18144022470673) (lf 132505178546321) (lf 66528306159701) (lf 16643981413))) (node (node (lf 11208302727) (lf 131953073684624) (lf 9150593986187843240136) (lf 3162443)) (node (lf 7600842263877932630150) (lf 811075) (lf 4722803383716721328160) (lf 133051376877596)) (node (lf 972861642219094152) (lf 15906480331) (lf 132507057873101) (lf 119859250413626)) (node (lf 1859747) (lf 133605361361107) (lf 1990887) (lf 1859747))) (node (node (lf 109960827576454) (lf 8929043885775664726162) (lf 990912328639266970) (lf 3162491)) (node (lf 14161191059) (lf 118210990497927) (lf 133056612294818) (lf 11677319203)) (node (lf 120407060603019) (lf 114912858300615) (lf 7449927727) (lf 16241279043)) (node (lf 1035927981531652258) (lf 14564368595) (lf 16712114393) (lf 1035927981531652258))) (node (node (lf 15944059559947) (lf 1499303) (lf 15101305051) (lf 131951059927056)) (node (lf 99516339658901) (lf 13490512009) (lf 15504007367) (lf 16107462768)) (node (lf 121506572230805) (lf 62127843418129) (lf 64329148424243) (lf 133055269191766)) (node (lf 129204361715851) (lf 423386199232135190) (lf 1056863) (lf 129204361715851)))) (node (node (node (lf 1335431) (lf 11745452175) (lf 123709622509781) (lf 3162407)) (node (lf 113809185431687) (lf 12550750362) (lf 6376087631) (lf 86871887822876)) (node (lf 118209782210711) (lf 129207314768011) (lf 130307900334283) (lf 117659958689846)) (node (lf 53328528793617) (lf 8855446076609906966672) (lf 16712114419) (lf 136354877866086))) (node (node (lf 13355835527) (lf 32439284424723) (lf 1794139) (lf 3342675)) (node (lf 79724190736521) (lf 1745101) (lf 123709823844560) (lf 100066161770526)) (node (lf 50029725442067) (lf 15906611405) (lf 16175177933) (lf 128655343566906)) (node (lf 1482925) (lf 133605361344659) (lf 1892535) (lf 1482925))) (node (node (lf 5033287691) (lf 7852236853) (lf 120410617757850) (lf 85771570872336)) (node (lf 12013756563) (lf 127007486173319) (lf 1892455) (lf 12482723875)) (node (lf 102815008776331) (lf 114363102478534) (lf 62129856913489) (lf 123159127523406)) (node (lf 32438747504683) (lf 14832836821) (lf 8255332411) (lf 32438747504683))) (node (node (lf 918828891648401546) (lf 1499289) (lf 14832853197) (lf 86871619387416)) (node (lf 30238650343447) (lf 15638143177) (lf 1044962122311188646) (lf 100067235512366)) (node (lf 120956816408724) (lf 132505178595533) (lf 549502383035138098) (lf 126458467762266)) (node (lf 8633859947400709554314) (lf 14564384967) (lf 1007679) (lf 8633859947400709554314)))) (node (node (node (lf 89070240874630) (lf 16174669997) (lf 123709622509721) (lf 3178821)) (node (lf 96217938911371) (lf 4228341807) (lf 6375989279) (lf 102265050841116)) (node (lf 7896026202252887867526) (lf 1053962173263995018) (lf 129758144512202) (lf 126456051843126)) (node (lf 53328528744465) (lf 50033618231379) (lf 16712114389) (lf 133057014022256))) (node (node (lf 7305658333200028598407) (lf 102816485367955) (lf 4501428942933745877018) (lf 3309923)) (node (lf 14026940559) (lf 56630151028807) (lf 123709823844560) (lf 117658348077086)) (node (lf 50031738740763) (lf 44535523139655) (lf 7584211051) (lf 13825065027)) (node (lf 56628540153895) (lf 1089990970819895442) (lf 576527280542384216) (lf 56628540153895))) (node (node (lf 10403029131) (lf 2007221) (lf 53332555816989) (lf 100065222246416)) (node (lf 1220629) (lf 1646665) (lf 61029808136231) (lf 13825761358)) (node (lf 120409073868939) (lf 113813011087502) (lf 576522882093219920) (lf 131955220676686)) (node (lf 102816082665643) (lf 14832803989) (lf 13946292525157864652858) (lf 102816082665643))) (node (node (lf 25840603766799) (lf 16711590041) (lf 123709890928797) (lf 102264782405656)) (node (lf 30238650327047) (lf 50033081294923) (lf 136905372803303) (lf 117659421818926)) (node (lf 87421577519247) (lf 114912858284177) (lf 134706483716307) (lf 136354072559706)) (node (lf 1417387) (lf 14430036119) (lf 576527829895462974) (lf 1417387)))) (node (node (node (lf 4764917767) (lf 1417361) (lf 136903762026649) (lf 3342661)) (node (lf 113810124955783) (lf 4228243487) (lf 53332287299617) (lf 123155772080156)) (node (lf 396334361072549908) (lf 5167996941) (lf 129207784521898) (lf 136351656640566)) (node (lf 811043) (lf 63227757748243) (lf 2040051) (lf 811043))) (node (node (lf 110510650499207) (lf 133603213631667) (lf 121510733439131) (lf 3178869)) (node (lf 1812127763) (lf 98531217785703672605851654) (lf 106994141370980030466244642) (lf 128653464518686)) (node (lf 120407194837147) (lf 4058707078566841499718) (lf 7449960551) (lf 827459)) (node (lf 88859811084653856798556166) (lf 6241820755) (lf 16712114409) (lf 88859811084653856798556166))) (node (node (lf 13624270987) (lf 34088551759894) (lf 53332555702301) (lf 119856431841296)) (node (lf 10182981059645553156114) (lf 7047028745) (lf 495452590436827174) (lf 15033720928)) (node (lf 8043618172539944263818) (lf 62128917192783) (lf 132506990739664) (lf 123159664394326)) (node (lf 129205167038635) (lf 52232641470487) (lf 1999068) (lf 129205167038635))) (node (node (lf 43432789794827) (lf 67623924949035) (lf 14832803997) (lf 119856968712216)) (node (lf 87421443301511) (lf 99740291233316286277107722) (lf 136355080093896) (lf 126455514972206)) (node (lf 10671571086) (lf 132506252353741) (lf 16309313715) (lf 133055940280416)) (node (lf 15906218125) (lf 66526426882133) (lf 3162371) (lf 15906218125))))) (node (node (node (node (lf 9518817198302440800262) (lf 495430047025643534) (lf 66526963769429) (lf 3178789)) (node (lf 113809185431691) (lf 102816283967642) (lf 6510338127) (lf 131951596797976)) (node (lf 118208171532435) (lf 129207314800843) (lf 4501501009324950700074) (lf 102266795671606)) (node (lf 53328528793629) (lf 132506252353681) (lf 66528306159669) (lf 128658296356966))) (node (node (lf 13355786375) (lf 1466419) (lf 9150593986187843240088) (lf 3244363)) (node (lf 1187857) (lf 11953940565911115726914) (lf 4722803383716452892704) (lf 136349911810076)) (node (lf 1269787) (lf 14832771277) (lf 132507057873069) (lf 123157785346106)) (node (lf 10773348927599370633250) (lf 120410819158163) (lf 1990871) (lf 10773348927599370633250))) (node (node (lf 109961364447366) (lf 1482805) (lf 120960977617050) (lf 3187075)) (node (lf 10403111059) (lf 127007083520135) (lf 827491) (lf 11678277678)) (node (lf 120409073885339) (lf 114912858300559) (lf 7449731119) (lf 16643981379)) (node (lf 1035927981061849222) (lf 14832804051) (lf 16712016089) (lf 1035927981061849222))) (node (node (lf 24740957921293) (lf 1499287) (lf 123709890977949) (lf 133050571571216)) (node (lf 954862087250813074) (lf 14564335817) (lf 15504007335) (lf 16241279011)) (node (lf 121506572230797) (lf 62128917192777) (lf 549502933931933778) (lf 136353804124246)) (node (lf 129205167022219) (lf 119311441748167) (lf 1056831) (lf 129205167022219)))) (node (node (node (lf 1204363) (lf 11745419407) (lf 119311441764505) (lf 3326247)) (node (lf 96217938927759) (lf 102816283967642) (lf 6376087583) (lf 10940022812)) (node (lf 118209782145159) (lf 1053962173398221003) (lf 130307900334251) (lf 119858981978166)) (node (lf 18143888220177) (lf 8855446076609906933904) (lf 16443662549) (lf 131957099724906))) (node (node (lf 11208417415) (lf 63225878470707) (lf 67626206978131) (lf 3244381)) (node (lf 9731956877) (lf 14228750536) (lf 15101296856) (lf 102265185058846)) (node (lf 50031738724379) (lf 14832738445) (lf 16175177901) (lf 131953878499386)) (node (lf 12081004706) (lf 1089990970954121427) (lf 1761463) (lf 12081004706))) (node (node (lf 2885902347) (lf 1482931) (lf 1810525) (lf 86871082516496)) (node (lf 14161240211) (lf 1035945575865450695) (lf 61029942616135) (lf 12483584058)) (node (lf 120407194820747) (lf 936862535504150670) (lf 4722875450107926216784) (lf 13825253454)) (node (lf 32438747488267) (lf 16443449557) (lf 8255266907) (lf 32438747488267))) (node (node (lf 918828892453707914) (lf 2039991) (lf 121510733389981) (lf 10939990040)) (node (lf 47830836387863) (lf 14564270217) (lf 1908841) (lf 102266258800686)) (node (lf 120956816408716) (lf 114912858316945) (lf 16443662563) (lf 128657491050586)) (node (lf 8633913990596238000266) (lf 14430134471) (lf 909407) (lf 8633913990596238000266)))) (node (node (node (lf 1105927) (lf 1433745) (lf 119311441666201) (lf 3195205)) (node (lf 113810124955787) (lf 4228341791) (lf 1843297) (lf 113260167282716)) (node (lf 7896026205551489900678) (lf 1679437) (lf 129758144512170) (lf 128655075131446)) (node (lf 319523) (lf 63227757764691) (lf 16712114357) (lf 136355548954736))) (node (node (lf 13745036271623) (lf 133603213615283) (lf 4501428942933745811482) (lf 3342691)) (node (lf 14026940557) (lf 56630687948871) (lf 1859683) (lf 119857371365406)) (node (lf 87421711769747) (lf 61028331806795) (lf 7584211047) (lf 14362001475)) (node (lf 30239724199943) (lf 1089990970954113170) (lf 70376865300584) (lf 30239724199943))) (node (node (lf 11476770955) (lf 1499191) (lf 51133398294557) (lf 102264245534736)) (node (lf 15944596496403) (lf 5436416071) (lf 495453140528414790) (lf 14362632278)) (node (lf 6862900449933387776138) (lf 1712209) (lf 16175177961) (lf 133054732320846)) (node (lf 96218878664843) (lf 16443416725) (lf 16443613405) (lf 96218878664843))) (node (node (lf 43432789811215) (lf 2039961) (lf 15101305037) (lf 10201096216)) (node (lf 47832447049751) (lf 58829979639883) (lf 132506789404873) (lf 119858445107246)) (node (lf 87421510402190) (lf 132506252353743) (lf 134706483716275) (lf 126458870415456)) (node (lf 15906218155) (lf 972895731106496662) (lf 8658034801) (lf 15906218155)))) (node (node (node (lf 4765048839) (lf 1974445) (lf 136904298930377) (lf 3162439)) (node (lf 113811198697607) (lf 581699) (lf 4722803383716721393744) (lf 126454307012636)) (node (lf 396334361072549896) (lf 6241787981) (lf 1941613) (lf 12482797626)) (node (lf 1368227) (lf 102158438020455122562727954) (lf 2040039) (lf 1368227))) (node (node (lf 110511187370119) (lf 133603213598867) (lf 121510733373595) (lf 3277173)) (node (lf 5570453523) (lf 118211393167559) (lf 133606435250403) (lf 131951999451166)) (node (lf 102814874558611) (lf 4058707078566841499662) (lf 7449960527) (lf 15435874371)) (node (lf 100617059360903) (lf 7852433491) (lf 16712114393) (lf 100617059360903))) (node (node (lf 11476885643) (lf 279253416822489110) (lf 12839352759550854397980) (lf 123154966773776)) (node (lf 86321931657363) (lf 14027399367) (lf 15638257891) (lf 15436374118)) (node (lf 8043618171440365453450) (lf 53331750412305) (lf 1990771) (lf 126458199326806)) (node (lf 129204227498123) (lf 423386749323591750) (lf 1933532) (lf 129204227498123))) (node (node (lf 25840603750407) (lf 4501284810151336230938) (lf 14832738461) (lf 123155503644696)) (node (lf 100615985504407) (lf 120410416455883) (lf 136355549880520) (lf 128654538260526)) (node (lf 10671538318) (lf 123709085556881) (lf 16309182643) (lf 136354475212896)) (node (lf 1433647) (lf 53332287348809) (lf 3187075) (lf 1433647))))) (node (node (node (node (lf 1138823) (lf 4058562945234340462606) (lf 66526963769417) (lf 3309861)) (node (lf 87420906365063) (lf 12550815914) (lf 6510338079) (lf 133051108442136)) (node (lf 100615985488007) (lf 120410416439435) (lf 4501501009324950503466) (lf 12214362166)) (node (lf 18144022437905) (lf 8855446076609906966728) (lf 13724904574675183108148) (lf 131956831289446))) (node (node (lf 10134610055) (lf 32439284441139) (lf 9150562459341049888920) (lf 3342667)) (node (lf 360305563516649484) (lf 1679561) (lf 4722803382616941264928) (lf 10940039198)) (node (lf 32437673631771) (lf 15906513101) (lf 15906726093) (lf 12483076154)) (node (lf 1417379) (lf 133605361377491) (lf 1990839) (lf 1417379))) (node (node (lf 109961364504713) (lf 3557187605) (lf 120960977551514) (lf 3219847)) (node (lf 12013723795) (lf 127008023109831) (lf 860261) (lf 12214255651)) (node (lf 102815008776339) (lf 114912858267791) (lf 110620845065368920025317422) (lf 117661569302606)) (node (lf 7046766601) (lf 16443416787) (lf 8255332459) (lf 7046766601))) (node (node (lf 95118293049483) (lf 12282290327) (lf 14832853205) (lf 136349106503696)) (node (lf 954862087519248530) (lf 15638077641) (lf 127008828350631) (lf 16241680498)) (node (lf 86321998758028) (lf 62128917192721) (lf 549502933931933746) (lf 123159932829786)) (node (lf 6862972516324592599178) (lf 14564384979) (lf 1007727) (lf 6862972516324592599178)))) (node (node (node (lf 1335435) (lf 96218677297294) (lf 123709622509769) (lf 3162411)) (node (lf 113810124972175) (lf 33539064504349) (lf 6376054863) (lf 95667980976156)) (node (lf 6715326495144419672198) (lf 981897982156300426) (lf 130307900137643) (lf 123157516910646)) (node (lf 53328528777241) (lf 8855446076609772716176) (lf 16443662517) (lf 133056611369066))) (node (node (lf 13355901063) (lf 63225610002451) (lf 67626206978123) (lf 3318163)) (node (lf 114908697059469) (lf 1630279) (lf 15101296848) (lf 10603749406)) (node (lf 32437673615379) (lf 15906480269) (lf 15906480301) (lf 133053390143546)) (node (lf 1368103) (lf 981902380739747986) (lf 1117025763931635894) (lf 1368103))) (node (node (lf 5033517067) (lf 16443154611) (lf 53332555817045) (lf 10939924496)) (node (lf 14161436819) (lf 963883583378350214) (lf 57731273252903) (lf 1335363)) (node (lf 120409073901723) (lf 114363102478478) (lf 576522882093252712) (lf 126457662455886)) (node (lf 58827831894059) (lf 14564368533) (lf 8255266875) (lf 58827831894059))) (node (node (lf 1171471) (lf 1482905) (lf 14832853149) (lf 95667712540696)) (node (lf 47832447000599) (lf 8560262142083443769480) (lf 66528037642343) (lf 11677491246)) (node (lf 120956816359564) (lf 123709085573321) (lf 16443662547) (lf 131956025983066)) (node (lf 1417261) (lf 118211661586583) (lf 909375) (lf 1417261)))) (node (node (node (lf 4764803079) (lf 1974447) (lf 136904298930389) (lf 3227973)) (node (lf 113811198697611) (lf 4228309039) (lf 53332555800657) (lf 117658213859356)) (node (lf 7896026205551422750854) (lf 6241755211) (lf 129758144315562) (lf 131953610063926)) (node (lf 352291) (lf 63228026216531) (lf 16443416757) (lf 136355683172466))) (node (node (lf 22541666230281) (lf 133602810945683) (lf 4501428942383386017818) (lf 3285391)) (node (lf 936828446616682632) (lf 47834057990151) (lf 63229100089443) (lf 123155906297886)) (node (lf 87421711769739) (lf 61028331806791) (lf 7584211023) (lf 14630469699)) (node (lf 56628540203047) (lf 1744981) (lf 70376865300568) (lf 56628540203047))) (node (node (lf 10403045515) (lf 34088551858214) (lf 51133398229021) (lf 113259361976336)) (node (lf 29139004497941) (lf 5973286983) (lf 495453140528414758) (lf 14630469667)) (node (lf 8043492070650799079562) (lf 53331750412361) (lf 16175177937) (lf 136353267253326)) (node (lf 129204361732267) (lf 9003002018649834406036) (lf 16376496348) (lf 129204361732267))) (node (node (lf 43433863553039) (lf 136351657132184) (lf 123709890863261) (lf 113259898847256)) (node (lf 87421443301523) (lf 50033081278475) (lf 136905372803273) (lf 123156980039726)) (node (lf 87421510402190) (lf 123709085573265) (lf 134706483585203) (lf 128657893703776)) (node (lf 1417357) (lf 1777753) (lf 8658034785) (lf 1417357)))) (node (node (node (lf 9597689991) (lf 16174653585) (lf 123709622395033) (lf 3211591)) (node (lf 113811198828687) (lf 614467) (lf 3579091739248066953248) (lf 128653330300956)) (node (lf 10268893333) (lf 14027432139) (lf 62129722466349) (lf 113262180548666)) (node (lf 1400995) (lf 120410953392339) (lf 2040023) (lf 1400995))) (node (node (lf 110511187435657) (lf 6863008549520194945170) (lf 120410684874907) (lf 3309941)) (node (lf 10134659219) (lf 127007486189767) (lf 128658297348258) (lf 133051511095326)) (node (lf 120407060603027) (lf 4058707078566841466894) (lf 7449960495) (lf 15704342595)) (node (lf 127005338427527) (lf 5704933397) (lf 2040053) (lf 127005338427527))) (node (node (lf 13624369291) (lf 12282388631) (lf 123709890978005) (lf 126453501706256)) (node (lf 117108257235091) (lf 14564270279) (lf 128108608643271) (lf 15704809578)) (node (lf 8043618172539877081226) (lf 62127843434513) (lf 67627817787475) (lf 128657222615126)) (node (lf 102816082649227) (lf 423386749323591702) (lf 1056891) (lf 102816082649227))) (node (node (lf 43432789794823) (lf 4501284810151336165402) (lf 8265136760400524181660) (lf 10201374744)) (node (lf 118208171548823) (lf 129206509478091) (lf 1925227) (lf 131953073193006)) (node (lf 87421510402190) (lf 132506252353737) (lf 1099011914909499570) (lf 16107044965)) (node (lf 61026049810471) (lf 66526963769431) (lf 3326211) (lf 61026049810471))))) (node (node (node (node (lf 1204359) (lf 11745452199) (lf 66526963769369) (lf 3326245)) (node (lf 96216999387271) (lf 12550815898) (lf 6376087639) (lf 136349643374616)) (node (lf 118208171532423) (lf 129206509461643) (lf 4501501008774590709802) (lf 113261912113206)) (node (lf 53328528793625) (lf 8855378520966094717072) (lf 13724918087123332661300) (lf 133056342933606))) (node (node (lf 11208351879) (lf 63225878454323) (lf 9150593986187843141784) (lf 3293523)) (node (lf 360305563516649480) (lf 1745097) (lf 123709890961617) (lf 95668115193886)) (node (lf 50029859676187) (lf 14027432077) (lf 15906726061) (lf 126456320278586)) (node (lf 1482915) (lf 120410953375891) (lf 1892567) (lf 1482915))) (node (node (lf 1138699) (lf 7852171315) (lf 990912328639266970) (lf 83572547584016)) (node (lf 14161207443) (lf 118211393151111) (lf 958565) (lf 12215148598)) (node (lf 120407194820755) (lf 113813078204559) (lf 1974385) (lf 119860592590926)) (node (lf 1400875) (lf 14295916693) (lf 8255332443) (lf 1400875))) (node (node (lf 112711552966797) (lf 1499317) (lf 121510733455517) (lf 85772107743256)) (node (lf 1237015) (lf 14027399305) (lf 15503777959) (lf 16644333688)) (node (lf 990878240020267148) (lf 123709085573325) (lf 549502933931802674) (lf 14630559834)) (node (lf 8633913991695816810658) (lf 119311441748119) (lf 1007711) (lf 8633913991695816810658)))) (node (node (node (lf 1335443) (lf 1433773) (lf 136904298930391) (lf 3350935)) (node (lf 113811198713999) (lf 4228341815) (lf 6376054815) (lf 100066027552796)) (node (lf 7896026205551489900690) (lf 1053955576194228362) (lf 129207851638955) (lf 12214640694)) (node (lf 53328528777233) (lf 1728595) (lf 134706483601589) (lf 136355146301546))) (node (node (lf 13356032135) (lf 102816619602099) (lf 4501428942933745877066) (lf 3260771)) (node (lf 114908697059465) (lf 47834058006599) (lf 15101264080) (lf 113260301500446)) (node (lf 32437673615371) (lf 1695823) (lf 1080994218401956012) (lf 136351925076026)) (node (lf 30239724216359) (lf 1089988771796639890) (lf 2039929) (lf 30239724216359))) (node (node (lf 9597722763) (lf 1482901) (lf 53332555817037) (lf 95667175669776)) (node (lf 7748434236364146507923) (lf 1035945575462789254) (lf 61029808365639) (lf 13825064995)) (node (lf 120409073868947) (lf 114363102445710) (lf 576522882093252688) (lf 128656685744206)) (node (lf 90067113590792198824411146) (lf 16443482325) (lf 8255135803) (lf 90067113590792198824411146))) (node (node (lf 43431850270727) (lf 2039989) (lf 15101305045) (lf 100065759117336)) (node (lf 47830836371475) (lf 1663051) (lf 66528037642281) (lf 113261375242286)) (node (lf 1302559) (lf 132505178595529) (lf 16443662515) (lf 133055537627226)) (node (lf 7315234859) (lf 14430134423) (lf 778303) (lf 7315234859)))) (node (node (node (lf 1543626759) (lf 16174669969) (lf 123709622493337) (lf 3293509)) (node (lf 96217938911367) (lf 4228309023) (lf 53332555800609) (lf 119857237147676)) (node (lf 1253401) (lf 7315497035) (lf 1062978719843958954) (lf 133053121708086)) (node (lf 417827) (lf 50033618214931) (lf 1117027414004367540) (lf 417827))) (node (node (lf 40133852274697) (lf 102816619585683) (lf 121510733439179) (lf 3309935)) (node (lf 1204243) (lf 98530627489893313900199942) (lf 106993846205060452603936802) (lf 126454441230366)) (node (lf 102815008792731) (lf 61028197556295) (lf 7584210991) (lf 15033172035)) (node (lf 56628540137479) (lf 5973385299) (lf 70376865202264) (lf 56628540137479))) (node (node (lf 11476787339) (lf 34088551858198) (lf 53332555767837) (lf 117657408552976)) (node (lf 46731190542357) (lf 7047028807) (lf 495453140528185382) (lf 14631067738)) (node (lf 8043618172539944263826) (lf 44535523123217) (lf 16175145169) (lf 119861129461846)) (node (lf 102815948431499) (lf 1761367) (lf 1999084) (lf 102815948431499))) (node (node (lf 25840603750411) (lf 1531963) (lf 15101304989) (lf 117657945423896)) (node (lf 118207768879251) (lf 99740291179273090748661770) (lf 136355549880550) (lf 11677769774)) (node (lf 10671571094) (lf 132505178595473) (lf 16309313747) (lf 131956428636256)) (node (lf 1941677) (lf 53332287348821) (lf 8657969249) (lf 1941677)))) (node (node (node (lf 10134560903) (lf 1974417) (lf 136903761928345) (lf 3342663)) (node (lf 6420178585566483398790) (lf 680003) (lf 4722803383716721393696) (lf 131951865233436)) (node (lf 14563877013) (lf 14832738507) (lf 16175177963) (lf 117660227125306)) (node (lf 1466531) (lf 118211795902611) (lf 2039991) (lf 1466531))) (node (node (lf 83572548509830) (lf 8929061901273753084066) (lf 120960977617098) (lf 3252619)) (node (lf 10403094675) (lf 113812943986823) (lf 133056343859362) (lf 136350046027806)) (node (lf 102814874558603) (lf 4058707078016750108686) (lf 7449927759) (lf 16107044931)) (node (lf 819750800901554310) (lf 6241853525) (lf 136905641238745) (lf 819750800901554310))) (node (node (lf 13624500363) (lf 1499315) (lf 123709890977997) (lf 128652524994576)) (node (lf 99516339626131) (lf 15638012103) (lf 15638257863) (lf 16107044899)) (node (lf 1286173) (lf 62128917192781) (lf 67627817787443) (lf 131955757547606)) (node (lf 129205167055019) (lf 423386749323493398) (lf 1056879) (lf 129205167055019))) (node (node (lf 43433863667727) (lf 4501284809600976371738) (lf 6510338139) (lf 126454038577176)) (node (lf 118207768879239) (lf 113813212455051) (lf 61030076801099) (lf 133052584837166)) (node (lf 18144022470681) (lf 123709085524113) (lf 2007157) (lf 16241279077)) (node (lf 495430047025676326) (lf 53332287348761) (lf 3350935) (lf 495430047025676326))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd6429a84830671 0x14cc29a874c8f2f 0x1e6e17182aa8f33 0x1e761a882db0699) (w 0x1e7e3c285370df1 0x1e7c29985410df9 0x1e8603882008f3f 0x1dea3d1c1b509b1)) (q (w 0x19fa3d2c77309da 0x15c04f47a7880e 0x1eae1b5834c8f53 0x1e9e3c487a70ee5) (w 0x16c23d6c4130555 0x121425147af89da 0x1da409887268f63 0x1ed62e785f08f67))) (q (q (w 0x1ede3c283650cb9 0x1ee635d83650c95 0x1e6a3ddc303087d 0x1efe1a787bd863a) (w 0x1f061b583710555 0xf6a17fc2ff0555 0xb9c01847c3855a 0x77c10647c58686)) (q (w 0x1f260da81fe8f8f 0xa123e5c3530945 0x114434f42398472 0x3e40bd47cd8eda) (w 0xd940c884a28f9f 0x172c2e687208fa3 0x14c429c87848fa7 0x11fc24087568fab)))) (q (q (q (w 0x1d6424387648faf 0x1efc1a847d78fae 0x11fc24286b28f7f 0x1d9424586b48fb3) (w 0x73410047d98fb2 0x67c11d80108fb7 0x1f7e27685b68fbb 0x175a3f0c24b0479)) (q (w 0x147c2ac47e383e6 0x12b41e087bc8fcb 0x1f9e22284430956 0x6aa3f4c51f0a21) (w 0x107425747eb84da 0x1fbe1b984ae8fdb 0x5da3f8c0fd02f5 0x1a9c37887f381fa))) (q (q (w 0x3ec07e87088feb 0x2740bc47f782ee 0x1fee36980108ff3 0x1ff6374809d0e0d) (w 0x1ba436380910021 0x20061be84ae8fff 0x1aca401c4850941 0xa3c3554805890e)) (q (w 0x4f40a08010900f 0x202e23b816c9013 0x203636588090e41 0x4fc407c6d70021) (w 0x203640681430276 0x42408c6d90021 0x17fc30c48138d96 0xaaa2ffc6070546))))) (q (q (q (q (w 0x11cc237860786da 0x205e25584af102b 0x181a40cc2c50691 0xd9c256460788be) (w 0x105c15584731037 0xaaa40ec817083a 0x2086239881f88de 0x1eb2411c1f70bb5)) (q (w 0x2743a3440b8816 0x12343ab47ad8de6 0x20743a248258912 0x1d1a413c4870912) (w 0x1f9a414c80f0126 0x24c3a4482b88c2 0x24c008482d9022 0x20b424086d30e8a))) (q (q (w 0x120c2468758905f 0x3f4417c82f1063 0x20ce0bc817701ea 0x20d63a4809d0de9) (w 0x12043a2809d0de1 0x2c0ab4837906a 0xd9c155415782b2 0x1abc247874482b3)) (q (w 0x124424686b09073 0x121c38548399072 0x52c008483b8e12 0x20fe3638010907b) (w 0x1c62420c4690555 0x210e386870907fa 0x5e2422c09d02f9 0x21260a488478126)))) (q (q (q (w 0x6aa425c81d0e0d 0x83c375484d841e 0x1b2c38187eb052a 0x214636981aa909f) (w 0xa12429c6110545 0x1fae3f5819d033e 0x215635d85350d5d 0x110a42bc3050889)) (q (w 0x2440bc4859818e 0x217607a817690b7 0x120435a485f828a 0x217c0084861891e) (w 0x5f2431c7030d8e 0x120438f4865829a 0x24437748678e46 0x51440748698126))) (q (q (w 0x5f2435c14d0292 0x514008486d8122 0x77c28a486f8292 0x21ce25d851290e3) (w 0x21d6336809d0ce9 0x208243bc14702ed 0xe54218487986fa 0x21f643c871490f7)) (q (w 0x21fe35a85f50d7d 0x22062f985f70ef5 0x220e38685f50e31 0x213636c884d0de9) (w 0xd9c1a6831f0959 0x123c3784885813a 0xc7c15548878d4e 0x1daa444c4ad0692)))))) (q (q (q (q (q (w 0x1f4e3e987290b9e 0x1d5a402c8050d61 0x2016402848f0916 0x1ae2445c305087d) (w 0x1aba446c6bb0a62 0x1ae2447c6b70a7e 0x42448c6af0a76 0x58407248938d86)) (q (w 0x1d6a0b0c0bf07a2 0x4244ac7450a7e 0x121435848978da2 0x1ada44cc8610eb2) (w 0x1ae244dc773090a 0x1dd244ec6bd096a 0x22742428779096a 0x1b6424286a4913f))) (q (q (w 0x1dcc2fa87889143 0x229614c82029147 0x229e29c85330f15 0x1c9c35b81250d35) (w 0x1ddc2fa87929153 0x8bc14248819102 0x1e2c29e86fc9157 0x14dc29886fa915b)) (q (w 0xff438048ad915a 0x14f43ba48af8de2 0x13cc17648b18dea 0xaa41c648b386de) (w 0x16f413a48b5854e 0x3b412c48b784a2 0x22ee164834e9173 0x16d245ec1a904e9)))) (q (q (q (w 0x32412048bf8802 0x1592460c2850512 0xc7c18748c38bce 0x274462c4430892) (w 0x23260fd87ad118f 0x1da2465c2c70061 0x16d2466c70b036a 0xe7415548cf880e)) (q (w 0xfd427583f305da 0xbec1a185b50b66 0xb1c1a842ed8bc2 0x41c081801091a3) (w 0x23561a9834e91a7 0x235e3af85a30f21 0x23662d385a30f0d 0x236e3ad85a10ec1))) (q (q (w 0x16ac13a48dd91b2 0x30c083883c91bf 0xa1a41ec17b02f2 0x73410248e18496) (w 0x23962f785eb11c7 0x1f5c473c14d050d 0xa1a430c3d710c2 0x1d92474c09910de)) (q (w 0x534475c7490912 0x23b636c828711d2 0x180c477c6430bf1 0x16d2478c1a30006) (w 0x26441648f38b02 0x20c43a488ed0476 0xe9c46248ed8b46 0x25c3b28811028e))))) (q (q (q (q (w 0xcbc24488310122 0x232241ac8350dea 0x25c44b8147074e 0x232643487ad0dde) (w 0x88c11588610e45 0x1d14474871e90c3 0x120424188990da6 0x23a611b88e891eb)) (q (w 0x167c38688610eb1 0x15a2430c5990ef2 0xf6612d85e707b2 0x1d8a464c8c90d5d) (w 0x1d6a47bc7890b4e 0x23de47b859b0b3a 0x314461822b11e9 0x1d1404980990ff6))) (q (q (w 0x230e44c84810906 0x23d62cc859d0ec1 0x23d43ca85a30ec5 0x1c242d2876091f3) (w 0x16ac2d1871691f7 0x17e400148fb91f6 0xb6c16745f98bf6 0xd441a685a90bf7)) (q (w 0x1400583050222 0x414080801091fb 0x240609c817891ff 0x5f2481c4070949) (w 0xb41a748fd91fa 0x51c42c817c920b 0x23f60a588fc90b3 0x962483c1471021)))) (q (q (q (w 0x17ec1a649098bde 0x7c40f545fb86a2 0x3ec47e88fe9217 0x2436485820c91ff) (w 0x243e46e81b50de1 0x24460cd819d0419 0x12d4283490d921a 0x7060cd81c09227)) (q (w 0x70446582e70089 0x1cbc0e68700808b 0x1de424187529197 0x1c342418706922b) (w 0x11fc2418746922f 0x6d412c48eb91d6 0x202404d81e49233 0xaaa48dc0570286))) (q (q (w 0x8ac13f491d86de 0x81248fc5ef0bce 0x16ac3854921836a 0x168c3b749238fae) (w 0x68425f49258fae 0x24a604c817a924f 0x88c115828b0e45 0x20b418383509257)) (q (w 0xfc4083810311a6 0x1462496c32f0db2 0xd42497c05b00ba 0x24ac38649318606) (w 0x24ae2d187790b56 0x24ce02b80590a31 0x24d63a484810e89 0x24de41887d70606))))))) (q (q (q (q (q (q (w 0x1b4449cc8d302ed 0x24dc18183090906 0x8ac14387229277 0x147c289493d8446) (w 0x25060da8254927f 0x15924a1c5ef0dea 0x1b6449c49458afe 0x24e649b83091276)) (q (w 0x23ac49b892d02ed 0xa1c390493b9272 0x9544a3c2230456 0x234c0be87ad036a) (w 0x248c49286d70ed2 0xcbc183893b08fe 0x169c2f7893911d6 0x12143574939926e))) (q (q (w 0x124435a493b8906 0xc0c49dc93b0e92 0x25c4a149498fb2 0x51c40885a70ee6) (w 0x534391822b00ba 0x16ac38689491272 0x252e49b85a30ef2 0x20f24a6c57f0ba9)) (q (w 0x252449b86d91296 0x21bc11587229297 0x5ec04e80991286 0x169c3b985ab0e1a) (w 0x1b6446985a30ef2 0x252449b893900ba 0x1b5a4a1c94b11d6 0x952368c6d10606)))) (q (q (q (w 0x6d4390894b8456 0x24943b487ad10d6 0x17bc18180991246 0x1b44469817b0b4e) (w 0x1744a1847f0906 0x248e4a489371272 0x8ac04b89410ddd 0x5340a3871d0022)) (q (w 0x23ac48b89150e9a 0x16ac2f7817b1246 0x1b4446985a70b46 0x1744a1847f0906) (w 0x1b464a489371272 0x175248ac57f0bb1 0x121433d49178a3e 0x167c3bd49238cd2))) (q (q (w 0x167438449258e1a 0x16ac38c49378b3e 0x249424089370ec6 0x1c3424286a8924b) (w 0x79404b80109273 0x234c0bb814d028e 0x674293883d00ae 0x169c49385190a22)) (q (w 0x8ac2b449438b46 0x253e28d854e9293 0x254602d805702f1 0x254e2cd8599097d) (w 0x25562d285a9097d 0x26404e886b03c9 0x67402d88d302f6 0x5dc04988d292af))))) (q (q (q (q (w 0x255e0ce895702f2 0x26404e886f03c9 0x6740bb817b00b6 0x146447587d9125a) (w 0x168c49385110a4e 0x24b636887d70b4e 0x149c496847f12ad 0x168c49385190a22)) (q (w 0x1f5c3ec88eb0b4e 0x1194420492d8da2 0x24d24abc43f1083 0xe9c22449359062) (w 0x17ac4904959829e 0x1194155495b8bde 0xfac15d8525087e 0x168c49383510a22))) (q (q (w 0x1b4444c893b0b4e 0x1204408495d925a 0x257e1f8802d0ff6 0xd444b0c9431269) (w 0x5ec0a5814712be 0x24b4368895d02f2 0x24b4368896092bb 0x258e063817692c3)) (q (w 0x20bc4b2c1470892 0x1b444b080991286 0x902417c95d125a 0x26c0f282870496) (w 0x24b422483a70022 0x15c2d5893b1142 0x1444293895d0a32 0x22642d385a3124e)))) (q (q (q (w 0x165a4a1c6d1105e 0x10e42ec896184a2 0xe3445a82e307e6 0xb1c04480250692) (w 0x25742ce893b125a 0x249c28885250a3e 0x20bc44c85a70b46 0x424b3c9430da2)) (q (w 0xb8c1f949699142 0x25ae15582bb0692 0xe9c061843f08ca 0x14944a1896712d2) (w 0x249c28c851100ae 0x226449d85a70b46 0x1b44496895d105e 0x6a42cb87e28da3))) (q (q (w 0x53c23281eb105f 0x165a0f5c449087e 0x141c35c492d8796 0x227c2f585e7090a) (w 0x168c36885a71136 0x141c3ba49439132 0x227c2f585e71286 0x168c36885a71136)) (q (w 0x7ac17789439132 0x167445086d1038e 0x22643ec83a70b46 0x25760da820283d7) (w 0x25a40f5814f0511 0x202422149678fb2 0x3a412b480988da 0x102c07b83f292db)))))) (q (q (q (q (q (w 0x1ad4495896c92df 0x95a495c5ab0e1a 0x1af435589718456 0x30c49584850d52) (w 0x16ac2f783f301ce 0xe9c4b789230b46 0x1aea495c8990fb2 0x12941b28973842a)) (q (w 0x110c22584850bc2 0x2024344818f07ea 0x14bc2ed4809890a 0x10ec411821512eb) (w 0x1b44242864b1012 0x23c3ec82fb1142 0x8ac4b648099276 0x1de435a89778e46))) (q (q (w 0x248c40489798e1a 0x17bc44c85ab0b46 0x23960da88e49013 0x239435388091255) (w 0x121435c86a90d56 0x259c4b7892312f2 0x1b442f782fb068e 0x226c2d185ab1276)) (q (w 0xe9c0f5806d0b4e 0x7ae3ec89691132 0x30c232846912d5 0xe9c0f58449087e) (w 0x24ec3ec889912d2 0x1194234879a83d7 0x1a9a404c43f0692 0x1ae435486ab11ca)))) (q (q (q (w 0x24ae2f78979090a 0x9040d481e90511 0x1b4421d892b050e 0x168c2d588a10fb2) (w 0x24ae44c85a71136 0x23044b3c24d0bb1 0x7cc0f448c1850a 0x1b444b5c5db1182)) (q (w 0x24ac2d185ab1142 0x202417d840b1246 0x1c49d809b058e 0x22641f2806d03d6) (w 0x25dc3bc49798fb2 0x25de2f784850e1a 0x15fc4bb82ed0d7d 0x168c2ce85ab0bb2))) (q (q (w 0x24ac4bc801d004a 0x202417d840b1246 0x1c49d809b058e 0x22641f2806d03d6) (w 0x252435542ed8fb2 0x20262f386a90d7a 0x1c343bc89490e45 0x227c2f38809090a)) (q (w 0x158c28d894c9013 0x248e41781e8913f 0x248c46084390511 0xfcc1c7839d1012) (w 0xb1c04d802505da 0x22843ec86d103d6 0x168c2ce85ab1276 0x7ae44c85a71136))))) (q (q (q (q (w 0x11241c782891011 0x7ac02a805700b2 0x168c2d587d90da2 0x7ae44c85a71136) (w 0xc1421b89231181 0x16ac1f5839d06a2 0x1a9a176c5a30b3a 0x110a404c6f5090a)) (q (w 0x25a423288c1829e 0xbec15d82c70556 0x1f6444c834d069e 0x25a2495c1eb1276) (w 0x11241a8814f058e 0x7ac49d87d91132 0xa242328922929b 0x10ec4b549238886))) (q (q (w 0x16742d5894d1246 0x24ec0f582ed0b46 0x1b4444c87d91142 0x54418284489247) (w 0x226436882ed1246 0x7ac49d88a10fb2 0xaec420888a85db 0x222e182835107d6)) (q (w 0xd4421f82bb1081 0x1dd424286b89247 0xfcc0738908929b 0xaac15d834f0f7a) (w 0x16ac49c81b508ca 0xbec2d3889b1012 0x1f6444c81eb1246 0x73448f489b9276)))) (q (q (q (w 0x25ae3bc8723123f 0x121435e891f0d55 0x226c221812312d6 0x16ac49c85a30fb2) (w 0x2024368894d1132 0x7043e242ed85da 0xd3c4b482fb0556 0xfac1d3839d06a2)) (q (w 0x169c2d582ed07de 0x1f6449d81eb1116 0xdbc4ba42ed9132 0x7dc2ea44858556) (w 0xd3c24281a90b2e 0x16741f5839d086e 0x14ba242c2fb0b46 0x20262ed87c58aaa))) (q (q (w 0x1b4449d87d905f6 0x70c486489b9046 0x226c1a7892b058e 0x222c2d385ab1142) (w 0x24ec0f582ed090a 0x222e36888990fb2 0x226e106802b0385 0xfcc44d81c71285)) (q (w 0xaac15d834f0f7a 0xbec242888b08ca 0x16ac45086d105de 0x1f6449d81eb0b4e) (w 0x248a176c2ed1132 0x7ac176835107d6 0x7ae44c87d91276 0xbb636c847f0dad)))))))) (q (q (q (q (q (q (q (w 0x12160f583f102f5 0x243436bc05b0419 0x222e19085da8fb3 0x1b44475830f0876) (w 0xc7c445489980ba 0x1402445c6d10622 0x1ef41e585d50a36 0x179c08388a187e6)) (q (w 0x22641a781eb0bd6 0x174445843b087a 0x224a491c48505de 0x51c49180111222) (w 0x248e0f5805d1116 0x247c36588d31141 0x48c2f585e71246 0x22641a781eb029a))) (q (q (w 0x174445843b087a 0x176248fc48505de 0xfcc3de89238796 0x24e636e892b91a6) (w 0xd3c0f586d1123e 0x222c21d843d1132 0x24aa48fc48500ba 0x7ac2d384b50db6)) (q (w 0x10ec21e8899069e 0x247c242805d1116 0xd3c0f586d11272 0x222c21d843d1132) (w 0x24aa48fc48500ba 0xd3c0f585a30dca 0x222c21d843d1132 0x2282495c48500ba)))) (q (q (q (w 0x1b1c38888d3096a 0xd3c495891f0e26 0x222c21d843d1132 0x1b442f585e700ba) (w 0x12142d385ab03d6 0x1b1e0f5817905de 0x5f4445c3ef0891 0x204424188969133)) (q (w 0x247e1c785689143 0x51c45080091079 0xd4447588990296 0x121624281eb0d8e) (w 0x1b1e23283a1087d 0xc9421f856d0ba9 0x1b1e36382ab08d2 0xebc41ec3c50bb1))) (q (q (w 0x210421f88591133 0xb6c3eb81eb0d8e 0x121449a8351069a 0x17ac2f389128d8f) (w 0x7343b986c705de 0x1b443ba87d90dea 0x7ac0be814d10ce 0x1762450c4850fae)) (q (w 0x22843bc89138b16 0xbc16482bf0556 0x216400882fb12be 0x24d418286d903d6) (w 0x228636384850fae 0xeba495c02b02f5 0x15542ed4939878a 0x121449a88a1069e))))) (q (q (q (q (w 0x7dc29748a18902 0x24d417d88a10bb6 0x12143eb86c70da2 0x24ee21d81789143) (w 0x1f5c0f586c71142 0xdbc1a748a1890a 0x25360a681789287 0x257e24287d703d6)) (q (w 0x6b4115890d121d 0x23e2487c25904ae 0x243a4b4c8f7096a 0x257c43386d10bde) (w 0x1b4c47f870901ce 0x1b1c3eb8935060a 0x23fe450848503d6 0x1414487c51b0bb5))) (q (q (w 0xd3a4b5c5eb0bce 0x1f64411802f1012 0x25ac3ae81cd0de2 0x5f40a3843b0022) (w 0x1b4c4af886711fe 0xbec18288a10eba 0x1f5c49a86c705de 0x12160f586d1090a)) (q (w 0x23e44b488c302ed 0x1b443ae8759124a 0x1b4c04c8011028e 0x1f5c24289350126) (w 0x13cc2ac46c783d6 0x1b1c2f088ce9013 0xfc45946c78eb2 0x12961b284a4807f)))) (q (q (q (w 0x2104211803f0ebe 0x17842ec844b08ca 0x64408b87d70132 0x121449a808d0cae) (w 0x1b1c2cd857f03d6 0x23dc3ad8759080e 0xaf44208444807f 0x51c3ad803f068e)) (q (w 0x24c36980990022 0x7ac3eb8485126a 0x444b287d6807f 0x24d404986d30132) (w 0x141a211c1eb090a 0x1c7a363c5eb0bce 0x20dc0e381cd0512 0x51c368875d1062))) (q (q (w 0x24c36980990022 0x7ac3eb8485126a 0x12d44ad88fa9143 0x1d74418883700da) (w 0xfc0f584850da2 0xbbc45086c71142 0xfe368875d0846 0x51c01f88330ced)) (q (w 0x1b4c04980990022 0x12140f587d7126a 0x11fc4358288807f 0x1c2d387730e4e) (w 0x17ac4ae442383d6 0x108c242806d0bde 0x21bc1444423807e 0x1c00784230e06)))))) (q (q (q (q (q (w 0x108e01f85ab03d6 0xa2438e84830e45 0x7ac00880550126 0x53414546c7890a) (w 0x7ac0cf82ed0d96 0x20b423f882885db 0x1b2e475832f0132 0x1b1c24180990e39)) (q (w 0xbb424281eb0e46 0x1b1e0a6828885db 0x12140f586cb05da 0xbb60e381cd0846) (w 0x51c144894b0e51 0x1d3c04980990022 0x11fc24181b50ed6 0x1b7438987830f1a))) (q (q (w 0x17bc0e382ed0eea 0x16ac24281eb0da2 0xbb601f85a30b4e 0x802211c51b0ab1) (w 0x1b2e03685ef0bd6 0x176a176c2ed090a 0x7cc41786d3879e 0x234c43b482d8fc6)) (q (w 0x26404e86c31126 0x120c46487ad10d2 0xfc176883508fe 0x12140f5816f0da2) (w 0xbb62bf85b4807f 0x16b447688e510cd 0x1204368877500da 0xf5c41b82530992)))) (q (q (q (w 0x7ac01f848d090a 0x1de425a83d8905f 0x6d4417859910c2 0x12141eb88370bde) (w 0x12043ba81eb091a 0x1b2a1ecc6d1007e 0x1c344748867039a 0x24c04c801107b2)) (q (w 0x12043ba86d9126a 0x12141eb88370da2 0xf660f5803f091a 0x95a310c6430c41) (w 0x24f4419867b01da 0x51c2d087790bde 0x24c04c86d90022 0xf5c3eb8485126a))) (q (q (w 0xf643b985a90e1a 0xfe01f848103d6 0x12bc0f5c45d0c0d 0xdcc25443d98956) (w 0x26404e8892890b 0x1bbc04b88968c0f 0x1543d681470c0e 0x1122365c17b02ee)) (q (w 0x2643e746d18606 0x1eb62f087de8db3 0x110a3ebc09906a1 0xe94224482f88c2) (w 0x20ce16283509063 0x10fa41ac45f0555 0xf24155483788be 0x219e04e834c90c3))))) (q (q (q (q (w 0x1562437c14702f9 0xf2c15548a189f2 0x102420682aa9167 0x232620d82aa9187) (w 0x110a467c2dd0555 0xc7c22148e5819a 0x20d622e883491d3 0x14022b3c22b0acd)) (q (w 0x13b42a6489f913e 0x23ae0da89088a9b 0x1122476c1e10419 0xdb40ac48ff8612) (w 0xdd4046834a82b3 0x249604e83509213 0x1fea49ac3730691 0x4249ec80f090e))) (q (q (w 0x6a4110466b8cd6 0xc477861092b7 0xdc01986118546 0x46408d80d701a6) (w 0x8a447840d78316 0x1940b248ef844a 0x203c244889680cb 0x25961be82aa92bf)) (q (w 0x1c1a4b4c08102f1 0x12aa4b5c70b0912 0x10944bac4af0646 0x1d124bbc2a50552) (w 0x25e64128747090e 0x5ea4bdc4ed0aa1 0x25fe0bc897d8186 0x260644b848d0ff5)))) (q (q (q (w 0x153a2ffc5ff0345 0xb8c255498386ba 0xf2c2ea4985895a 0x1bbc24686f0930f) (w 0x262e2c485d49313 0x1c824c6c2e5095d 0x1a524c7c71f090e 0x1da24c8c7570256)) (q (w 0x1bca4c9c75b090e 0x19e24cac6f1090e 0x1db24cbc677090e 0x4424ccc75f090e) (w 0xb74166499b818e 0x26761b284a2859b 0x267e23483010889 0x171c37d88ff0de5))) (q (q (w 0x166438048ff8b8a 0x268e18183489343 0x179c2ee83ff093d 0x269e23085d8934b) (w 0x127a4d4c5e707b9 0x23a422449ab8896 0x1396272892691d3 0x46a4d6c37b0959)) (q (w 0x169c25f4035806a 0x173c43d44bf8b46 0xbc417a8610935f 0x10fc02e830e9363) (w 0x15d42cb49b38886 0xd6419d4575849a 0xb8402149b58a6a 0x4c421940238046))))))) (q (q (q (q (q (q (w 0xe5c1c886108087 0x107420b82aa872f 0x232620a88c88c23 0x10ca4b2c37912c9) (w 0x26de2e582f3024e 0x16da4dcc35b0945 0xc324ddc4ed080e 0x199a4dec2ab073a)) (q (w 0xd324dfc6470302 0x17c24e0c05d00aa 0x183c31249c38a86 0xbde00182f70bfa) (w 0x14424e2c79f0be1 0x272617e89c78a4a 0x152a4e5c08d069d 0x39c1ef49cd86b2))) (q (q (w 0x17cc28f86fc939f 0x274e07983de93a3 0x63435381350d19 0xd5425149d5830e) (w 0x275e0c3866c86ab 0x17c24ecc2b307bd 0xa8a4edc6f90a7e 0xa5c37446198c32)) (q (w 0x277e4e986e893bb 0x1e7c4f0c4ed09a5 0x25b24f1c6f90dfa 0x24c0be49e5852e) (w 0x27a60c484a293cf 0x12aa4f5c4b313c5 0xacc19c49ed88de 0xdcc377853f13df)))) (q (q (q (w 0x1bf43cf854c93e3 0x1c0437c851b0a3e 0x208425549f38b32 0xd34014834893eb) (w 0x27e61a9849a93ef 0x12aa4fdc37313ed 0x16844f949fd87ea 0x27cc4e889a093e7)) (q (w 0xd244fb82ce9343 0x27ce07583de93a3 0x27324ffc1310861 0xacc1ed49cd8bee) (w 0x193c0c486a69403 0x28160c184a09407 0x281e19483250951 0x2826375814d0d4d))) (q (q (w 0x127a505c57f0f5d 0xd6424d4a0d915e 0x185630a82a2941f 0x1a9a508c44b0935) (w 0x234c07b89d793ae 0x2822469c6c30022 0x9fa504c28f052e 0x60c2514a138262)) (q (w 0x285e0c1849e942b 0x17dc37a88211315 0x56417e89d09433 0x48c2194a1b8556) (w 0x20de1808836943b 0x16c230bc6170545 0xcea50fc4ed0be6 0x17d424d4a2180e6))))) (q (q (q (q (w 0x2896039833c9447 0x1122513c21f0c9d 0xacc3cb4a2982a2 0x10e2e780429457) (w 0x28b62e7812b0865 0x1baa4f5c9eb0a21 0x17c1864a2f851e 0x1a9a518c5130a22)) (q (w 0x117437a49dd93ba 0x1bc44ca84810f76 0x162c23785d49467 0x28de2fa86f5146b) (w 0x6aa51cc0f30dd1 0x28143464a3b8436 0x12b41e484ae940b 0x28fe4d085d6947b))) (q (q (w 0x5da520c137050d 0xc7c4f54a43818a 0x1be437782b313fa 0x27f641085d493d7) (w 0x286a522c9651141 0x262601f89891466 0x28ce1e583cf0955 0xaac50d89eb0f5d)) (q (w 0x1bc437c86fd1466 0x28fc2bf85990e02 0x27c23d7c9a10b46 0x1be43d788a106a6) (w 0x144417785990de2 0x168c4c48a3f0ad6 0x163c51d47af9342 0x1bf4450831d0556)))) (q (q (q (w 0x1ebc37a88af1416 0x1b0c51f856b0a22 0x166438086f91342 0x291437a458f8b46) (w 0x17cc2fa8a370dfa 0x26842cc87010b1e 0x1540bd458f8b42 0x17cc38046c382ee)) (q (w 0x68425e47af9432 0x6fe0cd81be897b 0x902260c1a10981 0x6740f24241833e) (w 0x79e0ce81e683cb 0x70a0f4c19d03d1 0x67c11f41c38336 0x8f60cf823c847f))) (q (q (w 0x181a3f0c19f0fc1 0x6844a946078126 0x242e0ce890a92a7 0x12fa4aac1a112a9) (w 0xa5450444bf8342 0x161626385849313 0x161a17cc29d05f1 0xa7c1cd44c7898e)) (q (w 0x73e0ca81ce8737 0xae20dcc1930371 0xa6c15b42b98536 0x12de0cc84b6856f) (w 0x23b225cc1990971 0x17dc3e845878122 0x213e134884e8fa3 0x23f244dc9111135)))))) (q (q (q (q (q (w 0x17dc4ce48fd8126 0x246e0ce891a9223 0x96a17bc29d05ed 0xa5c12b499d851e) (w 0x27c624083de93d7 0x128a4d8c29d1361 0x12444dc4a098906 0xe5e14f83969373)) (q (w 0x2892505c47f0861 0x17d44dd4a198922 0x286e1fe8a229377 0xa252c5f70949) (w 0x180c0d140038bfa 0x68e30281a28bfb 0x1512151c6130545 0x19042e845458c6e))) (q (q (w 0x180e321861a8ba3 0x1832302c6430c11 0x190c2e846098c86 0xa8e32282a28ba3) (w 0x18ba306c63f0c29 0x18b431346138c6a 0x185e31686168c2b 0xa305c60f0c15)) (q (w 0x66c00840038c1e 0x69e0d380108337 0x420d0c1a10021 0x67c008419d833a) (w 0x6960d28010833f 0x42307c6cd0021 0x1b6c008461b8d4a 0x18b637280108c4f)))) (q (q (q (w 0x42317c6e10021 0x1b9c00846358d16 0x18fe36e80108c6f 0x6aa008c64d0021) (w 0x340d540098012 0x3e00781aa801b 0x12e20d5c2a1096d 0x130c0d544b78542)) (q (w 0x12de26184b68357 0x1f1225cc3c50ae9 0x120c4da4575864a 0x10e24580428c83) (w 0x274a321c1891371 0x121c4d74645891e 0x1a2e2468a1a8c9b 0x163c4d0856d13f9))) (q (q (w 0x1b3617989ee8d4b 0x13b42a5851b13f9 0x1b6e35286fb0a72 0x1bbc366c5390d99) (w 0x1b6e36d86fc8dbb 0x67a12ec25d0fc1 0x1b6a370c00d0012 0x17c236dc35306f2)) (q (w 0x172c2f846e58a72 0xd4c1b386dc8dcf 0x1f1602d81e88dbb 0xf724d7c44b085d) (w 0x1ebc37e49b581da 0x27423d7c32506f2 0x4dc0b449b985f6 0xaac410891293a7))))) (q (q (q (q (w 0x288e22e89129437 0x28744e7c9cf02ed 0xa5c4ba86a707ea 0x172c4ca85a50dd2) (w 0x1bec37982f30896 0x274437782b30d4a 0x1bc450d8323063e 0x14e42f886f90b46)) (q (w 0x172c2d189950df2 0x287635286fb0de6 0x1be450e86dd0959 0x168c4ca8a1b0de2) (w 0x1a9635286fb0de6 0x1bf436ec5291141 0x166438087af0be6 0x15b436d47af9436))) (q (q (w 0x1664380831d087e 0x1a9422f84ad08be 0x1a9637c8a1b0f5e 0x1b9a36dc0f313d5) (w 0x22b42f846e78a76 0x265629d85f08f5f 0xd3c1a480590621 0x28761ae8a209437)) (q (w 0x3400780091125 0x2896136821b1443 0x10fa519c00702b5 0x26a42f84a37863a) (w 0x16843524a3b81d6 0x28fe2e3887a8d4b 0x10c2523c26f1441 0x146c2a54a498256)))) (q (q (q (w 0xf72526ca311497 0x12aa527c40101d6 0x171c2f84a51903e 0x295629a85f094a7) (w 0x29441e5881f0bb1 0x280437c481f8556 0x14fc2d386f894a3 0x280252cc5f114af)) (q (w 0x2140bd4a5b872a 0x297e1c783da94bb 0x17c2530c4b50a01 0xab44984a638b8a) (w 0x299e52a86fc94cb 0x10f44e089f71125 0x1bec2e2899494d3 0x29b62e485f094d7))) (q (q (w 0x224a537c3730959 0x5ea538c96f01fe 0x16442ec4a7381ce 0x16462c885d494eb) (w 0x29de1c782ef087d 0x10ba53cc5c714a9 0x2fc0714a7b8b8e 0x176a05fc16d02d6)) (q (w 0x11cc2568a7d864a 0x9a43364a7f903e 0xc7c2884a81830e 0x1272542ca311507) (w 0x112c2ed449d86b6 0x2a2650786fc950f 0x15b42bb8a850ba9 0x172c37d89a10b1e))))))))) (q (q (q (q (q (q (q (q (w 0x168437c853f0be2 0x268637986ef0dfe 0x10d402580b90005 0x113c30c82f30a0a) (w 0xf7421782af056a 0xed429d82f307b6 0x14a428f82ab0df6 0x1b0437686f70a36)) (q (w 0x1bbc2e38395150e 0xccc24d404b8dea 0x1bc205cc5f1085e 0x1be437e85a70096) (w 0x1bbc529853f0a6a 0x1bc41ca80b88097 0x294c29f86f90b4e 0x1bd44d085c70096))) (q (q (w 0xaaa025c6f30dde 0x15a205cc47908f6 0x295c52943338966 0xed645786f30dde) (w 0x22ba4d0c38f085d 0x12c1da86ff0b46 0xf244c3404b8dea 0xa9425f8a30876b)) (q (w 0x22bc249804b0a3e 0x295e2d388a0930f 0x261a211c4eb0845 0x14ec37d8429065e) (w 0x1564279804a930f 0x261c37e404b86a6 0x289a4c3ca5314f2 0x12c24d4a858322)))) (q (q (q (w 0x10a4197851f0926 0x14fc37c8a790dfa 0x261c529853b0df6 0x261e28f85da8097) (w 0x294c545c53b0df6 0x29e437e804b0896 0x29e61368a208097 0x2a3616f82db0ab1)) (q (w 0x12c37f85a113b5 0x2a3e25d85108097 0x2a4618d83150671 0xce402480170005) (w 0xc841874017867a 0x2a5622589869527 0x2a5e2f8853b0df6 0x116e306862b08b5))) (q (q (w 0xbe2315ca9714cd 0x299e19e83390092 0x234c08380ff13ad 0x275e4c386fc91a7) (w 0x2a5e225870112f6 0x29542f88a8b0df9 0x13cc4fc87e49517 0x14ec37c86fb1082)) (q (w 0x1bf402586f30a7e 0x17c4545862b14aa 0x18ae28f8a8c8097 0x12e0258a59115d) (w 0x2a344fcca7107e5 0x176a52cc5db1082 0xc041848a59086e 0x147c2d389270a22))))) (q (q (q (q (w 0x1a3450a86a694b3 0x112c2218143029a 0x1bac0a888fe942b 0xc2422248ff8b92) (w 0x15762ae8a1e94e3 0x2a2e27988410bb5 0x1f9254cc24d0b2d 0xd6437e851f1516)) (q (w 0x24542da4a8b86a6 0x1c045458a111537 0x1bfc2e286fb115e 0x10ec1434a8b8096) (w 0x28842ed822f153b 0x193c28f821d0a22 0x249c1ac835b0dfa 0x28541c78a00843b))) (q (q (w 0x1bc437c88af0936 0x1bec54585ad043a 0x1bfc2e486eb0b8a 0xd64251421d8096) (w 0x53450b86a69403 0x285e2d0821c942b 0xbbc4c387970df9 0xd644eb4a8b887e)) (q (w 0x173454586fa93af 0x2a2e37c82b30dd6 0x53435385a513bd 0x2a2c37c82b30886) (w 0x1bc4457821d142e 0x16342eb49df8096 0x147c10d8a211517 0x1a9a54fc5cd0df6)))) (q (q (q (w 0xacc24f8183139e 0x1a3454f86eb142a 0x112c50786fd08da 0x87450b86f913be) (w 0x297c02586f1115e 0x1bc450b86f90566 0x275c345421d915e 0x126a345c51f150e)) (q (w 0x1be415983db0856 0x1a2c37e83590b42 0x172c37d85c70dfe 0x1bc402587010de6) (w 0x175a345c21d115e 0xcbc28f8a310ad6 0x22bc2c782a51512 0x172c37d85c70dfe))) (q (q (w 0x112c025821d0de6 0xc7c518458f8d16 0x147c52884bb151e 0x1bec2e386ff065e) (w 0xe3c54486f30b96 0x87445786f10b1e 0x876345844b0096 0x13b41ac8a4b0bb5)) (q (w 0x169c38086fd0df2 0x171437d89870bca 0x168c025821d0dfe 0x168c37f458f843a) (w 0x289a4e7c5c90d17 0xba43f249d786b6 0x157c12b49df85c6 0x112c4eb849a941f)))))) (q (q (q (q (q (w 0x296433684070b1e 0x1bec10e870113be 0x12c37f88410b8a 0xbbc3cb49d78b1e) (w 0xb04449814f0892 0x101c33689f9055a 0x1bf447f8a8907ea 0x1bf41ac8a1091ff)) (q (w 0x12840c187f493f3 0x10e44fc84070cda 0x275c37e835911fe 0x2104234846d0d1a) (w 0x1bac22583d70dfe 0x12c10e858f139e 0x163e10e85a30e02 0x163c37985c70d15))) (q (q (w 0x224a025c21d0096 0xeba10ec0ff01ee 0x20dc2c7c4450196 0x1a2e154845f0602) (w 0x15f247fc9650959 0x102425549cf8a16 0x103440049d791fe 0x29f440f49f994fe)) (q (w 0x2002508c985095a 0xad44d84a1593be 0x39c1ee83e107f2 0x49c09486a702ee) (w 0xe54218842f0246 0xb4438086c10dee 0x293437d41298b8e 0x1e7c1a984ed0dce)))) (q (q (q (w 0x12bc37e86f9124e 0x1bc420689f90b4e 0x118434686f30252 0x112c410847308ee) (w 0x12c37a832f1422 0x176a094c7010dfe 0xc3c22243f98a52 0xebc00580cb1363)) (q (w 0x13cc4934a119366 0x285e28f87e51462 0x5dc37c80e713b1 0x26dc09186a70b42) (w 0x1bec2e582f30866 0x27e450a83f50de2 0x11dc346844b1002 0x1a944c284610de6))) (q (q (w 0x289e02586f50252 0xd4c2d0897b0df1 0x1be2525c6fd0a6a 0xfd4526c5a10fbe) (w 0x4a43808a4b095e 0x289c37e804b0dea 0x4a6179833a8097 0x276e025859b13b5)) (q (w 0x119e23584670555 0x1282235c2730cd9 0x6443274a2786b2 0x5e4469866d0102) (w 0x1bc435381770fea 0x299c31088528feb 0x1bf427a87e49497 0x19b2528c35306b2))))) (q (q (q (q (w 0x40c07a86f107fe 0x5e401280811126 0xbbc44f4a5f82ee 0x227e2218445071e) (w 0x1bf415583c5122d 0x1bc2533c35914a2 0xbbc533859d13de 0x5344cf8443088a)) (q (w 0x27be025859b0df2 0x126c0c78a5f0c9d 0x11b4528868d0942 0x5344f7844b1082) (w 0x17242e286eb0df6 0x12c35389db0bca 0x27be37a86f30dfe 0xaaa52fc5210a21))) (q (q (w 0x1e6a20cc41f0832 0x10fa3cdc3c90646 0x149c2ed458f8b1e 0x11b45288a0494cf) (w 0x110a502c44b1082 0xc044e34a51827a 0x2a262c985d894ff 0x2882515c2ef1455)) (q (w 0x1bec5338a9f9512 0x3241204aa18096 0x2a82551c2850512 0x1bcc50286ff0b8a) (w 0x171437d89ef0dea 0x27be02586ff13b6 0xce415382ef0b1d 0x1bc434582b3103e)))) (q (q (q (w 0x17f430481ce940b 0x166c50286f8839f 0xd4c2e286fb0bca 0x1bfc4ed84610952) (w 0x16744f786f30096 0x1a2c53546098096 0x27bc30488c9081e 0x182637f804b0de6)) (q (w 0x1bfc30485c713b5 0x276e2c98a208c13 0x27be15382a9103d 0x175a502c9650fc9) (w 0xc8421f4a6b8a36 0xc8c1554aa18652 0x2a9e29585d6954b 0x12e02585990c11))) (q (q (w 0x163a304c08d02f1 0x5ea554c7bb0782 0x193c4ea808d11a6 0x61c0c886a70fea) (w 0x193c09c86088feb 0x6340c886a70d1a 0xe541ed4609830e 0xd2416e89d091a7)) (q (w 0x2aae1e087ba93ab 0x163a3fac3d70fe9 0x1e6c48b4aad85f6 0x2ac617e82aa955f) (w 0x224a559c1f303c9 0x131a55ac0890106 0x131e2b18569048e 0x1eea2b1c5270bad))))))) (q (q (q (q (q (q (w 0x26d255bc3cf078a 0x29d415549b587fe 0x2ae61548aac94eb 0x164642085910555) (w 0x2aee1b2818f0941 0x175a55ec79f14a5 0x2af428f87e50b72 0x64423545b98b36)) (q (w 0x2af41bb864f0942 0x12c37785b906a6 0x14e4529446b8b36 0x166c37c846b0df6) (w 0x16e6066828688d7 0x291a55fc14f0892 0xc0c288851903e6 0x1bcc4a9804b0dde))) (q (q (w 0x11ae37a86ff08d6 0x1bec2e286e50df1 0x11ae2cd846b0dfe 0xf741ed80190571) (w 0xaac29285da8033 0x277c1da84209583 0xf245554ac38a3e 0x2b1615e83489557)) (q (w 0x29a252fc2fd14bd 0x1eec2228a698196 0x3740674ac78606 0x18741af82a29593) (w 0xa8e151861c9597 0x18762508acb056d 0x2b2e37c87df0df9 0x1fd4566ca250cd9)))) (q (q (q (w 0x2b2c02586ef093e 0xa9c23e47f58b4e 0x11ac3fa870088fb 0x158c5104acb8dea) (w 0x12642a84acf84da 0x16cc2bf8ace8933 0x1bf427684070cda 0x295a568c5a70df2)) (q (w 0xfca569c2bb0682 0xc1c10e8ad31342 0x296428886f305de 0x101c33683f50a3e) (w 0x11ac3808acb15a2 0x12c37784bf0dea 0x171c52c86f2843b 0x101c3368ad1043a))) (q (q (w 0x1bfc37a8acb07ea 0x187210ec46b0e02 0x13b426a801b0932 0x1bb437b86fd13c6) (w 0x101425a83d70096 0x1be429c87f50806 0x71c14244998b4e 0x12642038acc8c3b)) (q (w 0x1bd410e86fb0fea 0x87637f846b0e02 0x16da24cc46d0bb1 0x1bf42f8849b0a92) (w 0x11ac10e88af0e02 0x13ac3f247f58dea 0x16c624d85b106a6 0x15fc4d0c51f0bad))))) (q (q (q (q (w 0x1c043fa85b113c7 0x1bd4235821d115e 0x68c0f68a788b63 0x16d430b84ef0b06) (w 0xd7c1b188f30b6e 0x1bcc304849b0cda 0x1bf44568a53093e 0x1bbc36086ed0dee)) (q (w 0x2a1456641a38096 0x16c40d1849f03db 0x87445787010dfe 0x25820d1c6f508d6) (w 0x19b45638acf08ca 0x127c24d860906a6 0x874457804b0dde 0x171c37986f508d6))) (q (q (w 0x1bfc0d185c50df6 0x87601381be8347 0x110a235c31f10c1 0x8643f545838192) (w 0x1a9c5408a388b63 0xd32360c0e702f6 0xbf43d547f5860e 0x218637286fa8f57)) (q (w 0x2472479c2fd0691 0xed4155491d86d2 0x108251cc51f13be 0x5e252cc2a50552) (w 0x2b2e1a88a8180ba 0x28362d185991419 0x13b42d188af0b6d 0x1c042d086f90dfa)))) (q (q (q (w 0x7b45064acd8b32 0x68e37a81a3159a 0xd4246ac2ad11a9 0x128c37a4a0d8592) (w 0x68c2258ac706a6 0x2942563c04b0dde 0x16644574a518752 0x2b3e2d386f0959b)) (q (w 0x1be455e8a9510c1 0x1bcc37f85c7159e 0x180c00c48618346 0x12c37686f710a6) (w 0xd8c2514019872a 0x1324226844f0032 0x1bfc37988610dfa 0x68c54a86f50346))) (q (q (w 0xd8e54a89c48033 0x1bfc0d185c70032 0x1f0c50d40198de6 0x171c3d7844b07f2) (w 0x1bcc1ca80190346 0x12c37788610dfe 0xd8a00cc6f50f96 0x131a1b1c1a30b8e)) (q (w 0x1be41b186fb096a 0xfec30b863d0b36 0xe5400c83fd115e 0x11342e3886107ae) (w 0x1bb437b86f3089e 0x6637f81a30dea 0x2a6a1b1c59b115d 0x166c38081a30896)))))) (q (q (q (q (q (w 0xd8e37a85a706c6 0x113637d85c50dc9 0x1bbc0d1844b0f76 0xd8c37c80190096) (w 0xd4c534444f8dfe 0x14e425a84a3113e 0x62263c6fb0b8a 0x1bd422784c7158e)) (q (w 0x1bbc00c81a30896 0x1bfc1b186f90096 0x24e42ce8a96889f 0x32c28f879f0bb2) (w 0x1eec18184450a22 0x6402586ef0896 0x12541b189270df2 0x11340d1844f0dea))) (q (q (w 0x6637f83630df2 0x1c021b1c0f31351 0xaa4297444d8fbe 0x12562d18018889f) (w 0x68c263c44b0bb1 0x162417687008dcb 0xd3a372c0190dca 0x2b3437246f7857e)) (q (w 0x6637a8019092a 0x125655a86071405 0x1b04372c39507b9 0xe543e146c18de2) (w 0x169c24a86f1069e 0x1bfc37981a3092e 0x12c37786f50032 0xb1446986f0892b)))) (q (q (q (w 0x24b23d7c34f055a 0x2a4090841904da 0x36c0b4816d0186 0x176c2ec866d0a4a) (w 0x1ebc04686a7030e 0x1bbc24a8a53115a 0x6424b844b0096 0x68c37984510d1a)) (q (w 0x882054c6ff0dea 0x68c22580a91046 0x125c2d386c08153 0x2c437a80190346) (w 0x125609981748163 0x1bcc05480b10dfd 0x17642cd89608163 0x112c05480b1116a))) (q (q (w 0x2af437f40a98346 0x29e2054c0a90de6 0x166422640b19046 0x1bd40d18019092e) (w 0x2a437e85a10df2 0x2a637a801903da 0x1bbc30480b10cd9 0x112c00c80a90096)) (q (w 0x1b9200cc6f50346 0x4040bb40a981d6 0x68e22f8aac8163 0x2324207845f0b1d) (w 0x11364108ac083db 0x644f781590959 0xbbc4d7804b0dde 0xb743788349072a))))) (q (q (q (q (w 0x27bc0ac844d081a 0x171c00c804b0dde 0xb7450d44978dfe 0x125c4568a528c13) (w 0xfe224bc6ff0de6 0x1b0600c881f1042 0xa9416e89df1435 0x56424b86c10f5f)) (q (w 0x12c377801913de 0x644f78159095e 0x1bf224bc04b0dde 0x106c38083f5149a) (w 0x12bc00c84970d4a 0x12c37789ef02b2 0x1ebc25746c18032 0x1a944f781590f87))) (q (q (w 0x12c37784970d82 0x118425644978032 0x27bc0ac84970d83 0x6602586ef0032) (w 0x1f9428f85bf0bad 0x125e2df85d88097 0x125c2ac852b153d 0xaac19485d6892f)) (q (w 0x1f2e1e482e90b7e 0x156440fc52b148d 0x175c10d89da90c3 0x1c044308553113f) (w 0x154e2fb86fd0bea 0x227a430c5930bad 0x17d438085530aaa 0x1bd42a9c5f70dfa)))) (q (q (q (w 0x26be2288432915f 0x20824e2c12b0c99 0x276e25784ad0836 0x642f98701115e) (w 0xc942dd85d49407 0x1c044fa88c90f36 0x293600c86fd0be6 0x1bec5188527148d)) (q (w 0x254c37c86f10d9a 0x2934152859b0b3a 0x17cc3808a0306a6 0x22bc37786f30dfa) (w 0x20842564a038032 0x1762534c2e9149b 0x17742174a798b1a 0x168425e857c885f))) (q (q (w 0x10bc1c783950dfe 0x12b422585d30496 0xbcc4618a210de2 0x156437d85290a56) (w 0x12bc00c8a690fca 0x6445786ef0de6 0x11bc491442f9406 0x11bc534c4ab12ca)) (q (w 0x22bc501842f12ca 0xe5453d442f8032 0xaac1948558915f 0x1bf440f889e9407) (w 0x154e2a98018903f 0x106c46488211035 0x154c37a842f1037 0x17cc53786fc94f7)))))))) (q (q (q (q (q (q (q (w 0x6453d8701085e 0x1ebc41085530dea 0x1c042f986fd06e6 0x1bd4217801914f6) (w 0x8ac4ce4a7b8aa6 0x10bc53d8816933b 0x193a217c5530dea 0x2a141fa821f093a)) (q (w 0x17d4380841f0cda 0x112c42085f70dfa 0x1bf42fa8701092e 0xf044d9441f8bee) (w 0x1276294851f0556 0x107c171879b113e 0x17d42fb87010dfa 0x107e377842f0032))) (q (q (w 0x1276230849d0bb5 0x10bc20f86c10de9 0x105418e858e8aa7 0x1bf244fc8c9081e) (w 0x227c380849d0be6 0x11842a982e30d4a 0x10bc00c841f0dea 0x1bfc53086f8883f)) (q (w 0x127617785990b36 0xb742ac83490a36 0x125c37d88410f96 0x17742fb86fd0096) (w 0x1a94556404b8bbe 0x2324207841508c2 0x6402586f50836 0x2322025c41f085e)))) (q (q (q (w 0x127421f449786ce 0xaac28d86fb0782 0x1bf41b485911472 0x1e6c24b86f50bee) (w 0x177c2ee804b05c6 0x12e20f842f0032 0x1bf424ec46114dd 0x1c042fa85f30dea)) (q (w 0x10bc00c841f0096 0x107e23084a88097 0x6437a85f7103d 0x164623084aa8aa7) (w 0x154c025c04b085e 0x17d402586f4885f 0x6600c842f0e02 0x175a025c1f70bad))) (q (q (w 0x12cc26a442f84a2 0x1bee08f816c8aa7 0x13ea3e5c08d02f5 0x78c144481f85d2) (w 0x29862e58712913f 0x1c1a4d5c9ab0889 0xa2253dc7130a76 0x4cc41f4a8583ba)) (q (w 0x2a6e0e38200952f 0x2a7e29a85370ff9 0x1462556c1df0515 0xd3c38344bb8976) (w 0x2a5e09a8a96956b 0x2af61ff84810945 0x4b6096812f0005 0x4be23a84710555))))) (q (q (q (q (w 0x2b1e007800d107d 0x2ad2566c46f0bb5 0x194255ac535153e 0x50c1444acf86b6) (w 0x14d43f2871495a3 0xba429d871305c6 0x130410584e895a7 0x1ba438885a10f7e)) (q (w 0x1f94389853d0a72 0xb8c16e82e9054e 0x244256acad30e0e 0x2b663288ad78312) (w 0x1efc55a808f0d52 0xb8c15385eb07ea 0x14dc3748ad30e0e 0x2b6e16e8ad50e2a))) (q (q (w 0x82e013820b037d 0x1ba256ec4c109d2 0x1c442a08adf842a 0x1564105850909d2) (w 0x1c5a570c7070692 0x1aa4571c5a10152 0x1c542998a9f0e22 0x17ac181870b15c2)) (q (w 0x1c52570c7070692 0x2b84389853115aa 0x103433787090f7e 0x1c1c56d870d083a) (w 0xba416e82e315a6 0x2b72569c3f5054e 0x1c4c29c87110b42 0x1c4c29d8707069e)))) (q (q (q (w 0x2b6e1e4892295ab 0x2b5427885a70842 0x14c438a85390e22 0x2222210c71315a6) (w 0x14ec3838ad3147a 0x2b1a210c4210e26 0x2a0c48b4ad58012 0x28e427885bf124e)) (q (w 0x13c621087e50a3e 0x2b0a2dfc51f0841 0x28e41fc882114ae 0x108456984f10b7e) (w 0x15f411a8ac689e3 0x166445085230a12 0xaac41f83cb0782 0xd3c17e83070136))) (q (q (w 0x10842788ad30692 0x1504374853f0e0e 0x8d627885a10e22 0x13c629a88f30e0d) (w 0x19bc3088ad70e19 0x1c643848395149e 0x1aa4328859b0b4e 0x1c2c1a78ab5011e)) (q (w 0xfd427882ab1556 0x1c5c29b86e90bd6 0x1c4429a87070b42 0x108411a87150a66) (w 0x1e6c1fc423595a6 0x108611a85350e2a 0x14d438a8aaf0469 0x2b4c21082ab0796)))))) (q (q (q (q (q (w 0x13c60ef82888843 0xda415583cb155d 0x10843838ad3046a 0x2a7c56d87be8a47) (w 0x108438385230e2a 0x19bc57187108a47 0x102420b85330e12 0xfd41b981590e2a)) (q (w 0x108438382350bd6 0x17622dfc5230d52 0x295e11a83cb0f36 0xda41b58ad90e29) (w 0x2b4c2f583f50556 0x1aa42108707046a 0x16fc3868a570a46 0x26c29b86e88a47))) (q (q (w 0x32c1b4883f0e2a 0x11143df82ab00aa 0x2b4c55583030f76 0x108438382350f36) (w 0x1084291870a8843 0x177c1fa89e88843 0xdcc38683530bd6 0x14c438a83770ca2)) (q (w 0x1c4c29d8707046a 0x2a0418845238842 0x148c35487fd124a 0xda429e86e90852) (w 0x14ec38385310e2a 0x148e11a84210e26 0x16fe0a380f502f9 0x16fe2df87cf107d)))) (q (q (q (w 0x169c2df859b084d 0x1ba43fe8925060a 0xdcc29c87110a7a 0x2b4c11a85310e2a) (w 0x14ec38385230e16 0x1aa2213c4210e26 0xddc328842713d2 0xdcc38683f50bd6)) (q (w 0x14ec38383530bbe 0x108438985310e2a 0x2541a84235846a 0x109e1e083ac8843) (w 0x832291c1c30419 0xfd446945bf89ce 0x1c242f58235055a 0x14844a988a08f7f))) (q (q (w 0x14cc38a8a5f06d2 0x138428847cf8e22 0x1f3c17e852513d3 0x1c2a3e7c23515a6) (w 0x1f3c1558aab0f7e 0x8d41f4871715a6 0x14cc51c87148f7f 0x1f3c3df85a10e22)) (q (w 0x1f3e1818aa88f7f 0x14c438a853d15bd 0x1efe3df8a578e26 0x2abe22280cb087d) (w 0x2b4c4f4846b0bb5 0x1c4429d8713046a 0x147c3df87070a7e 0x14ec29a87130e2a))))) (q (q (q (q (w 0x5e211ac7bf0e0e 0x2741a747bf826e 0x12f42be85ac93d3 0x2b0e18e8310956b) (w 0x1092563c9e906a2 0x8cc1424ad3930a 0x5240a2883e95af 0x144c190830c95b3)) (q (w 0xdd42564adb8a32 0x2b7e14885f095bb 0xa1a570c5f70a6e 0xc7c4674ae38476) (w 0x2d2467c34d069e 0x24dc38c40238046 0x70a572c40707fe 0xfc40884ae789ce))) (q (q (w 0x20c41f4ae9805a 0x3241424aeb8112 0x22c5674aed8512 0x1c5a567c6e90ffa) (w 0xd743284aef8b42 0xbcc2194af18e2a 0x2bd61368ad495e7 0x91e123863d0b09)) (q (w 0x140a31ec18f0d11 0x21042214af7839a 0x2bee1b7834895f3 0x67a57ec24d0481) (w 0x141a57fc0c5004a 0x17bc12b4b01839a 0x21be081886e9607 0x67a582c1071021)))) (q (q (q (w 0xf0c5524b07818a 0xb6c584c449088a 0x2b0e561834e9617 0x96a43bc10310ed) (w 0x66c1064b0d835a 0x24c5654b0f833a 0x2c460e687749597 0x196a589c10702f5)) (q (w 0x52c483436b86d6 0x2c465888722920f 0x2ace28c8ab30a21 0x19aa58ac10302ed) (w 0x1d6a58bc6770206 0x2c2c1a64b199232 0x52c0bc4b0b86a2 0x2c7618185189637))) (q (q (w 0xa8e14d82a3056d 0x135a15bc3230719 0x12d426a4323836a 0x11b422244d7836a) (w 0x4043fd4b1f8272 0xf0c2224b21820a 0x442514ca29075e 0xeba591c0050016)) (q (w 0x6d43b94b258786 0x2ca607c8810964f 0x5624a1c2bf1285 0x2cae25584af08e2) (w 0x2cb607a80f9101d 0xd3c01680c31279 0x20144bc817b02f2 0x2cc604c88ba965f))))))) (q (q (q (q (q (q (w 0x2cce2578a3d119d 0x23459ac37515ba 0xfa59cc03f166f 0x24f259dc979103a) (w 0x205a59ec009001e 0x2cfe01f881b9036 0x201408281011279 0x86c3d689989683)) (q (w 0x99c4cb8b3d0802 0x167c3b8899304d2 0x208259ec5a9090e 0xfc5a1c79b0c12) (w 0x56429783b4968b 0x22f45a284ad06e6 0x207440b8b3f12ee 0x248a5a2c979007e))) (q (q (w 0x25e401f8159094e 0x2c0e0768b02968f 0x8ac4a38145131d 0x2cbc59888291606) (w 0x264c2d0876f168e 0x1dc451c89990f5a 0x2cfc4cb897707ea 0x20ec5a2881d102e)) (q (w 0x2094402803f167a 0x17f2414c48712f2 0x34c2a785f90a3a 0x4641b0803301aa) (w 0x17ac2f080d70236 0x35616f82ce81a7 0x25e401f83f5102d 0x1cd436a876701a6)))) (q (q (q (w 0x20a40498a73008e 0x62c402848712f2 0xf2416e82fe81a7 0xd3c25784ad069a) (w 0xd206bc03f06e6 0x121c13587710802 0x62c069817b1646 0x29cc08b80d71332)) (q (w 0x20144bc88290126 0xdd4011890881a7 0x17402880d30cb2 0x121c01f811702f2) (w 0x25e440288290126 0x34e16e82ce8047 0x121c0118b3b0cf1 0x35e09a81788047))) (q (q (w 0x20a404980230d2e 0x8e2438979100a 0x12ac17fc3cd02d9 0x18c478451d88e2) (w 0x11cc297406180c2 0x175c2ec828503e6 0x13d627a85588bc3 0x192a2fec35d1431)) (q (w 0x1952414c07500fe 0x20a641486af00e2 0x154241dc2b30679 0xa5435448f186ba) (w 0x2c9c38649098532 0x263e2fb8a00928f 0x27324c9c0f307b9 0x17a44d749978a6a))))) (q (q (q (q (w 0x84c33149998bde 0x34004862c935f 0x29ce1078008939b 0x1b82581c20f1399) (w 0x244094b27841e 0xa3c4094b2f801a 0x2cf604b817a9677 0x2cec41f4b3f81f2)) (q (w 0x1c84147870a9677 0x201e40386a8968b 0x28ba5a3c14710b9 0x17a42194a2f852a) (w 0xe545054b498bde 0xa5c14987029417 0x2d360078b2e9697 0xa4457a820f0dd1))) (q (q (w 0x2bb25a7c269051e 0x3d40a281730412 0x2440cf828282e7 0x5cc59f81790412) (w 0x6740cf828496a3 0xbcc4cc4b538292 0x2d4459f8b529333 0x3c30d417382e6)) (q (w 0xa5c0b98a73001a 0x9b4134820f15aa 0x27720b9cb4f109e 0x107409049099212) (w 0x5ec35280e5003a 0x2aea352c0f913de 0x90435286f5150e 0x4dc449868d050a)))) (q (q (q (w 0x17bc2f182890292 0x2bb451286fd1212 0x7c40fb82190c9e 0x25ec388464f9442) (w 0xbcc28a87128d4b 0x1c1c14a8b4905de 0x1c2c07c8a871252 0xa24091814d15b2)) (q (w 0xa5457a81f103ee 0x213c0b989090c9e 0x5ce1368269169e 0x201a327c1490511) (w 0xf0c1d848079696 0x3430d484f8872 0x165a4eec00f0012 0x176c512c5d7079e))) (q (q (w 0x2d3e12f82849577 0x12825a8c3a707e5 0x28945334b5386b6 0x17a45054a258a4e) (w 0x2d5612082849417 0x165a5abc3c30759 0x1f8c0f986d38da6 0x2d6601d81208fc7)) (q (w 0x2d6e10681d51219 0x7545aec5270a25 0x2d8604b817c96bf 0x1d425b1c24b0509) (w 0x20425b2c35b06ca 0x2d9e3918149028a 0x2da6346818d0cd9 0x2dae2f785e90861)))))) (q (q (q (q (w 0x2db63b884070cf1 0x1caa5b7c35d0679 0x1b5c0be47d18fa2 0xa3c56a4b718122) (w 0x169c0e14b2f965e 0x41c59d805b041a 0x1ba40bd81790206 0x2cee14785ab0522)) (q (w 0x169c2f685e30d49 0x1c6410a871506ba 0x22c32887fd0b3a 0xa3c14886e91676) (w 0x8543e846a58b56 0x16ac3818a2f0bde 0x19c42ce872f080e 0x1caa3e8c1730d4a))) (q (q (w 0x169c39384ed042a 0x1cbc2f185b71677 0x1a943818a2f0b3a 0x2cec3974b738b56) (w 0x2dd63ec81789677 0x26325bbc05b1135 0x2c524c6c4fb103e 0x15443954b798266)) (q (w 0x12bc1a98b3b042a 0x1f443918b7307ea 0x28bc2ce85ed0bc6 0x1f462d586a50e06) (w 0x11d4256832702d9 0x2dce10986529677 0x1a943818a2f0fa2 0x51458a46a58b56)))) (q (q (w 0x2c564cc86548fa3 0x21ba5b0c10716c1 0x2d840ce83a7118e 0x21be0ef81dd029a) (w 0x1a043ba89bb0f15 0x22463c7830f1e 0x41c0ce4b6184de 0x7743e8820902f6)) (w 0xb7b8d4a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089733908562725388294),(4,12081004679),(6,12081004683),(7,12081004691),(8,657604719695413264),(11,67959012582317134502898406325194252306),(12,95663820357678),(17,119861129502807),(26,3246811622151467221009),(31,1835103),(33,414381198463688735),(34,313095504809186275352397138723650315337863),(37,1999021),(48,16616688715103144019930474951534026758),(50,779209057533853835),(84,34760085711682396609568793),(88,100615985512595),(92,14832697501),(95,8117522254519789093004),(105,1035947225669755014),(106,1049465171377447046),(107,87421711663243),(148,33249408066022474269712398),(150,123615100291544634567647238),(151,123709890822301),(171,981886983952629915),(172,123709286916303),(176,121508115734677),(185,1253439),(205,91819019944070),(206,94018043199622),(207,98416089710726),(208,124804368777350),(209,73148314107924214735036621),(210,95117554827398),(211,99515601338502),(213,194620672491619),(220,10847144907794660253702),(223,100067236438150),(224,126456052433063),(225,126456052375686),(231,2028384577127457100133599765872650),(242,837765199746654346),(243,1053944579064430763),(244,1053937981860438154),(245,1013431426891784399),(246,75264561508572668794405066),(261,12215181455),(270,100067236438159),(282,119309226336310),(284,133603213631658),(286,837769598330101906),(287,1089973376620331187),(288,1089971177462849682),(291,1819518578539003955),(302,102266595106962),(337,247614002861602096447494873094),(347,8855446083207178027152),(348,12027736546106405347334),(358,977398780709625990),(374,134698765328472),(379,262466865186225991416331452422),(380,12175328519691929477130),(383,990911229328597132),(401,4058752127206894788655),(409,1022384193340588082),(426,38689205319405182030258208),(433,4538295406734017486879),(437,8265082711157211136016),(459,2028466291749516060052333485178886),(461,12470512453668838203410),(474,15839469781),(492,123709756735695),(508,16175038669),(517,119311441690777),(524,136903761952921),(527,123709756735696),(528,932356186829086859),(529,132505110683753),(531,981904030141407378),(535,1933493),(550,129207717494984),(551,1080994218402029740),(557,247616118703174372530829410332),(563,121510733349021),(565,121510599155912),(574,8265136760399987286172),(578,1085491220020134095),(586,716158662482223246),(587,1121520016837714127),(588,16376357021),(590,132506252435663),(594,4169401060405654323217),(603,194621209395299),(604,136355885244595),(605,1094503917571096746),(606,15705358563),(607,1859799),(608,16242262243),(611,1998941),(619,34760676079559146520109103),(626,133056142303399),(632,129205167055002),(634,1121528814205796553),(654,123709353599116),(657,8486322025257252274310),(674,122105640351707897185026094),(678,4722911480554346872935),(681,1022377595532795942),(686,37178933583191771301216339),(689,16376488109),(691,4501528034769327579191),(698,130307833077932),(705,990912328639078547),(706,1675403390463148084),(707,1058442130840871051),(711,8929215044004330766538),(712,15101288664),(728,12550611089),(732,116011027349651),(735,1040440927074992270),(744,14352120894779474788410),(752,9003092100538791583922),(764,14351864145614343323654),(765,8486466158039661658246),(766,4169459600052776591377),(767,2028448957264014187371642338213922),(769,3187015),(770,3186983),(771,932332543839166510),(772,70730204205267426326708425),(773,3350823),(774,14647165200672710262850),(775,80273610948675),(776,123709622419609),(777,3285347),(778,3318099),(779,14942313105852063088706),(780,15052993570294320398402),(781,711649014735487006),(782,12550815787),(784,3187019),(787,1035908187906162790),(789,132506923376839),(790,1089951383434608754),(791,1080944184179867760),(794,702641815480746012),(795,1116972981198831736),(798,5829873742162616893457),(799,1053922586415644778),(800,508960089509019662),(801,4722803380417313628177),(802,396364600662482975),(806,4243165518152532975642),(807,102815747006603),(821,684627416971264024),(837,8929282601297611768013),(850,118209983537215),(864,15101288656),(865,10671538315),(867,120409073991839),(869,716154810164428846),(870,32342566127358913182040143),(872,1058466323049865370),(873,1117027414004564148),(875,788221204657979531),(876,113810125037703),(877,47832447205407),(878,9150670554527931408584),(880,98968060395666),(882,4243174525351855054870),(883,4722848419712927916094),(891,936862535436583047),(893,990911225570467980),(971,508960089509019718),(972,126457662546031),(973,14832836817),(974,113813011112078),(975,131956831797359),(976,4058562945234340405265),(977,4058747620858488348719),(978,9150621011627119288416),(979,9150621011629736509529),(980,6420237140058287759494),(981,1058459725644046478),(982,544997684231790680),(983,8892312547557742600393),(984,4722803380417380745247),(985,8486484160886587252763),(986,4722861930511809888315),(987,8855473062466563088465),(988,8855148803293056737310),(989,1058466873409683663),(990,119311240405195),(991,102815008792718),(992,116562259992721),(993,8892344073304890007753),(994,1053937981860438171),(995,1058448728514674830),(996,4058747601066272350250),(997,113810125013137),(998,8855419025868775497821),(999,73148683047312037668110543),(1000,118210050646163),(1001,128657491705979),(1002,131956831281259),(1003,932356186828955783),(1004,8633913992245169840270),(1005,4058765615465050267662),(1006,1094477525801844870),(1007,576527280341049432),(1008,102266796662930),(1009,1117025760575856811),(1010,132506923630800),(1011,123709823869082),(1012,132506923581642),(1013,12550766745),(1014,123709018415257),(1015,132506252411087),(1016,118208171548814),(1017,118208171557017),(1018,1058460275534053515),(1019,716157013415608374),(1020,113811198828698),(1021,963850593868234838),(1022,6715330993791345016878),(1023,55011991514685236757053486),(1024,132506252411081),(1025,4722803382616404000799),(1026,119861130018911),(1027,102266796490815),(1028,1085497268072218825),(1029,123705595429004),(1030,707150362641645626),(1031,981864992377716826),(1032,1008886590141939808),(1033,837749804301860922),(1034,123709890896079),(1035,15101264079),(1036,1040449725382910154),(1037,16711950543),(1038,15101190297),(1039,136355549880537),(1040,15101305032),(1041,1802413),(1042,119861129502799),(1043,1013427574170968155),(1044,927828394320977935),(1045,15101288602),(1046,136355683606699),(1047,123709756686490),(1048,1094495120404332698),(1049,1040449725315760270),(1050,123709890977992),(1051,1058469622188753101),(1052,117661569892447),(1053,33249260492067685570043918),(1054,14765695187),(1055,819735405792378934),(1056,14832853192),(1057,9150593984536427307062),(1058,932341340804694166),(1059,113810125045899),(1060,113812004135051),(1061,1013409981984784438),(1062,123157382692910),(1063,1089992620019769490),(1064,117659825176662),(1065,14315123807345938333762),(1066,1080977170870689822),(1067,990912328437547147),(1068,990912325216264334),(1069,96217939001483),(1070,87421510426771),(1071,102815008759955),(1072,16712040629),(1073,55011991546207685369610294),(1074,986391133402873998),(1075,936862535503962271),(1076,716150965162065966),(1077,842260551895662682),(1078,788217356300238987),(1079,8080642281020750913695),(1080,1062978718233223343),(1081,1094504467595583658),(1082,5866749241203313983512),(1083,120410952949907),(1084,132506252452049),(1085,36876480672772091640733722),(1086,8302030243598126940214),(1087,1117015863494451230),(1088,136355549806721),(1089,1117015865105063990),(1090,1013423729370587295),(1091,963865988372881454),(1092,8301989710653403234502),(1093,986406529451376791),(1094,1080992564033478686),(1095,1035941174596984862),(1096,1053955573106466846),(1097,783706608773414958),(1098,1035945575864721494),(1099,927821796849270862),(1100,1089992070465740946),(1101,8486322025257252348046),(1102,8929278060856559296542),(1103,129205166882955),(1104,9150670557827942711496),(1105,1117019166458519654),(1106,495421800084398094),(1107,131957099716711),(1108,8486340030308973068315),(1109,102816619602090),(1110,131957100232815),(1111,4243174525901812195402),(1112,1053965469784858720),(1113,134704738697416),(1114,1080987070167130256),(1115,16443162776),(1116,391847256132993049),(1117,1040445877024571527),(1118,136351657074840),(1119,576527280542244889),(1120,990912328639144083),(1121,123709622509772),(1122,8634062630277010899082),(1123,74962256307231161092079722),(1124,136904298930380),(1125,9150422825756194070571),(1126,8486484158686758821927),(1127,8154438278260954095758),(1128,968387732895285383),(1129,4243174525351855054918),(1130,113808983597127),(1131,131949046661206),(1132,14429339750),(1133,117655395418198),(1134,7651246166),(1135,136353871724696),(1136,12550840474),(1137,33249407921889691792883726),(1138,990912326558498963),(1139,120409074057375),(1140,120410617782426),(1141,463922992112853014),(1142,1058442130840731787),(1143,16616688732438838669006218255830958086),(1144,4722875450107657576465),(1145,1058460275534569670),(1146,16711041110),(1147,8053899350),(1148,8053997654),(1149,7651115062),(1150,8080637788415165923467),(1151,132506252443860),(1152,120407194837134),(1153,38690090776633718060875801),(1154,936862532081139847),(1155,8265127720761850642528),(1156,100067236364351),(1157,128655344099466),(1158,8633913992245169733770),(1159,1802349),(1160,4169401061505165950993),(1161,16309256405),(1162,1802357),(1163,134156593750236),(1164,463904850170994710),(1165,66196326350660617758793871),(1166,132505379938511),(1167,950326599302791218),(1168,33249260347934903093248014),(1169,14765727957),(1170,932356186829086879),(1171,16242229475),(1172,113810125013127),(1173,91819892392071),(1174,1117027414004408500),(1175,129207784136843),(1176,1058466322848465038),(1177,129207784038539),(1178,1085491219147604166),(1179,16710811702),(1180,1103514963975757970),(1181,995415927796523150),(1182,8043744266731232739423),(1183,132506923581610),(1184,463904850171019311),(1185,1085481323139809415),(1186,1103448986633388082),(1187,8486511180284925698087),(1188,4501523521823851372599),(1189,517948045967941670),(1190,120409073901710),(1191,1067423488015188048),(1192,11476918411),(1193,2040035),(1194,1859767),(1195,120410617757896),(1196,986406529451647123),(1197,131953543463056),(1198,4058747601066272350222),(1199,8043708237934213775455),(1200,136355885498580),(1201,116009148301459),(1202,132506252378321),(1203,14765433011),(1204,87421510361227),(1205,981897980679020598),(1206,279253416822431769),(1207,7933045819780329840787),(1208,517948045967941654),(1209,96217871548446),(1210,15101264077),(1211,1117016417008984216),(1212,119861130412127),(1213,4722911480554346831952),(1214,87421577486478),(1215,10671513742),(1216,7896134285344537362527),(1217,4722875450107926011921),(1218,15101296841),(1219,16175161564),(1220,986383986308145207),(1221,136905507045596),(1222,136355549880545),(1223,4169401061505166336032),(1224,8043744272225300602907),(1225,3468384250458863493151),(1226,4722915980854365380670),(1227,508966138500882511),(1228,32342344752912631104512026),(1229,7896156823134823178374),(1230,517946396431925270),(1231,129207314784410),(1232,16376537323),(1233,1058466322915647686),(1234,4538335941879778246681),(1235,16376406235),(1236,553991138517336086),(1237,542278793643060787966607294496),(1238,123709823754385),(1239,133052651946000),(1240,70730278001249820706291850),(1241,8634067138824709456076),(1242,3579091736498885025817),(1243,32342234076958386618097693),(1244,69521315265630145689002184),(1245,544997684231807001),(1246,64987548258139110620332170),(1247,5756068777307792465944),(1248,114363102093451),(1249,4722915973706533027887),(1250,4243165518152532975645),(1251,129207784546506),(1252,129207784562893),(1253,936862535235395729),(1254,1089970077414080626),(1255,73753441181594520896553131),(1256,8486466158589753508040),(1257,990894733030301844),(1258,8486479672687237652682),(1259,132506252443863),(1260,3800452665933491200022),(1261,16711950544),(1262,98967590518814),(1263,132506923507913),(1264,4464621033075656900678),(1265,16175161461),(1266,30239925461017),(1267,932332544376094859),(1268,936862535235526815),(1269,30239925461014),(1270,15101264085),(1271,1843413),(1272,436897548205604886),(1273,3468384250458057990169),(1274,15101264072),(1275,114363102478471),(1276,16175079639),(1277,1085491219147604103),(1278,134156258123976),(1279,36875705900513246224801823),(1280,38689795628729638756933664),(1281,8892375600151817486536),(1282,1085496718383653076),(1283,130307229155533),(1284,4722803380417381130272),(1285,34760196396652087761952794),(1286,1040445326933213319),(1287,4538426026515031842838),(1288,599233709292125307270466224332),(1289,36875595084923220812709919),(1290,132506923573449),(1291,599235825465707448184243585225),(1292,4058644027621698166801),(1293,8634058125577939419334),(1294,34156213111191290935238673),(1295,544999334170386520),(1296,98967724851246),(1297,133605764063445),(1298,1117025764266901677),(1299,38689795628729639025369120),(1300,599229175598864247485581377675),(1301,7489887057315329925199),(1302,3468402267055859392541),(1303,102266258841655),(1304,8707921672962785788108),(1305,8043618171440365387911),(1306,133606502310101),(1307,990912328639324365),(1308,132506923507916),(1309,2596420804489060377684736177594393),(1310,15101239504),(1311,4243174525901812195354),(1312,102816283877533),(1313,98416962257043),(1314,74962293209726507833524424),(1315,136900876009518),(1316,36875705900513246224801821),(1317,1226685282260015467361762109561884892551757890),(1318,15101198536),(1319,4464535452036943306777),(1320,1094495670428213395),(1321,4722884457306241327166),(1322,4722915984152900263998),(1323,128655075172406),(1324,1117015867454570701),(1325,34760417766588171598618703),(1326,87421241925767),(1327,1085496717980852429),(1328,1053942376617959478),(1329,4722884457307113766974),(1330,1058466322848006215),(1331,15772385453),(1332,132506252443857),(1333,1998957),(1334,4722884457306241089595),(1335,132506252443855),(1336,1058466873409224843),(1337,12081029255),(1338,136903963279560),(1339,120960976576587),(1340,16309256373),(1341,1053955574717079606),(1342,14765662413),(1343,129207784661197),(1344,111611101692043),(1345,1062978719844114637),(1346,102816082509963),(1347,1933405),(1348,16711909557),(1349,16309387445),(1350,132506990485703),(1351,1094504467595583690),(1352,4058707085713667104838),(1353,1067481768373346442),(1354,16175161437),(1355,6715331001493094449206),(1356,1117027414004367539),(1357,770176013581017102),(1358,995415927796752562),(1359,6715330993793694294070),(1360,130306826453197),(1361,1089973926376145066),(1362,121510263660744),(1363,16376537261),(1364,599234011523580212577161568458),(1365,1058466323519676623),(1366,1058448728716075162),(1367,120960977551507),(1368,1058462474557808840),(1369,8670987639222433071242),(1370,614092012594657280801826586802),(1371,1103511116020621519),(1372,8929215044004330725581),(1373,136355684122804),(1374,4722803379867624931353),(1375,120410080764051),(1376,129207381950664),(1377,70730204160228680669446282),(1378,1040445877025063113),(1379,579421832480570821402724253834),(1380,64383048328715367900954771),(1381,113812742332555),(1382,15839535317),(1383,55011991501149145550733358),(1384,120409073991837),(1385,74961702841851407526166680),(1386,100067639132214),(1387,133603213615274),(1388,6899902026121131114550),(1389,8670987648019868237962),(1390,123709823770769),(1391,4722915982503632658479),(1392,4501514514075646124079),(1393,133603213394067),(1394,819708464468508697),(1395,109413622145158),(1396,896316391606640786),(1397,7637771781922016583734),(1398,12550750355),(1399,127005807755318),(1400,8855256889683039871030),(1401,36876185524866912287842330),(1402,100067102105654),(1403,36876296268389996135145519),(1404,120410617741466),(1405,1085481323207401670),(1406,1103514961828012178),(1407,98416425296010),(1408,36876296263881447094837295),(1409,1089970077615407218),(1410,67707778714526292569571424),(1411,98416425255046),(1412,986403230916870298),(1413,986402131404865678),(1414,752135226322731030),(1415,788210208669253766),(1416,8634085135073625366571),(1417,118208171458695),(1418,4178532937425903049756137442459664),(1419,48060409819999336426815512),(1420,69521130221648381739393046),(1421,120407194714251),(1422,1058470171944542378),(1423,120410080534685),(1424,7896030709700805869654),(1425,963870386017198219),(1426,1089992620221554834),(1427,98968060420242),(1428,67705712652168439335567456),(1429,123709555335325),(1430,8043496572600890507354),(1431,6863008549519725051967),(1432,1040445877024710791),(1433,1013431426153570446),(1434,123708950847630),(1435,123708950962321),(1436,113810124972127),(1437,123708816728212),(1438,96217938968711),(1439,96217938993287),(1440,8043744287073070301279),(1441,70730462477704354999165132),(1442,981886985562701887),(1443,120407194804371),(1444,414381198463721498),(1445,102266795712543),(1446,102266662387770),(1447,12550856874),(1448,8080646800015084404883),(1449,38689205319407381053177873),(1450,8929066404873380380818),(1451,995415378779332754),(1452,7969898747490334834823),(1453,6862977020473640075402),(1454,129207784284330),(1455,129207784300717),(1456,16711516295),(1457,12550840490),(1458,1080977166776803345),(1459,8264857502583775559738),(1460,6420169582762187407393),(1461,414381199000592410),(1462,9150566928848098377817),(1463,34156213111191290666688526),(1464,788221204926480523),(1465,102266325909520),(1466,8633913992245169873038),(1467,69519950030899164897984651),(1468,118208171581587),(1469,968370138629005375)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2539506,get4 s2539506 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2539506 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dec5b1859d04e9 0x2dee35285ab02e6 0x1dea5bec241050d 0x23845be4b7f8b6e) (w 0x1bcc14a870a96fb 0x224c14a883e9703 0x1bd414a870c9707 0x1a8c4cc878e970b)) (q (w 0x16ac5c14b878eaa 0x2e2602b82889707 0x1b4a5c5c14902f2 0x147c2eb85a304a2) (w 0x2e360f881e90442 0x2145c68b6311bd 0x2e2c5c1810702f6 0x1f442ce8b7b02e6))) (q (q (w 0xa5438b48df8d4a 0xe3c1ca857d0dfe 0x1c2414a86f09707 0x2e0c28585d6971b) (w 0x2daa5c1cb81171a 0x7a45c08b83098e 0x2e0e0a681231646 0xa125b5c39516d5)) (q (w 0x92c12888e11706 0x2e0e46f81730352 0x2e3e0bc8aff0505 0x2bfe0bc8aff050d) (w 0x28845c8c5890095 0x28825c9c17304ea 0x2e4c120828503e2 0x237c5918aff0186)))) (q (q (q (w 0x175a5cac1731706 0x16641204b978b12 0x7c45c782850186 0x2e5414a827515aa) (w 0x237c0b98b231706 0x86c5b787149707 0xcf25b7c5ef0bda 0xd5e2f785ed06ae)) (q (w 0xbd4178839707b5 0x131c20083571692 0x245b082510e32 0x19bc2f782b316de) (w 0x4c38786c502e6 0x9bc0f88b5486af 0x131c2184b5596c2 0xe545aa827504a2))) (q (q (w 0xd5c38885a10e2e 0x237c5c685ef0bd2 0x2b640a2812302e6 0x1944484814d0e16) (w 0x24a403680850e0e 0x242456c8b8302f6 0x131e5c1817686af 0x7a21abc90906ae)) (q (w 0x2d8c11085d70a3e 0x2145c981a904a2 0x5244498b8302f6 0x24241ab8295028a) (w 0x224c5b586fe9127 0xa5409188df171a 0x24241ab89891702 0x291c128892c96ab))))) (q (q (q (q (w 0x208c2ec84ab1126 0x2d542258451170a 0x262409b8b810d1a 0xd5e1ab82951212) (w 0xd5e1ab84c71211 0xe5a263cb8b15fd 0x14ba178c2f505e2 0x175c0ef83978652)) (q (w 0x224e5b1868d8bb2 0x83c539898984a2 0x19ba57fc357042a 0x5cc3344b5582e6) (w 0x218a5aacb55052e 0x2b640bc48638122 0x5240bc486390c6 0x3c118828296d7))) (q (q (w 0xa0e0a28209041e 0x5cc1ab80910cd6 0x5e25b7caff16aa 0x2dac3354b81828a) (w 0x2dbc57f8b5502e6 0x2bfe5aa8b6f1702 0x2d564ee829715a9 0x5940b4832b00d1)) (q (w 0x5e4104828896d7 0x4425b7c357026e 0xd5c04b817716f6 0x2dee0bc8aff022e) (w 0x14625c1c92b0f8d 0x2d8c5394b8583be 0x2e0e04b8b82971f 0x68456d8607161d)))) (q (q (q (w 0x2e0e0fd81df1706 0x282c46385a10f19 0x2ad2463c49308a2 0x17843ba4a0b8b42) (w 0x45c45b8b61118e 0xa0410a8aff0eba 0x5ec0838b8f03a2 0x1a7431f876b012e)) (q (w 0x48c5b783571706 0x231e5bd814d0292 0x1d1c1ae8a6b0a9d 0x260a5c1c6590eda) (w 0x1d224c1c5ed0bc6 0x17bc48889830bc2 0x2e3e1ab821509fa 0x2e3a5c9c4e90b59))) (q (q (w 0x101c5c34a6b94d6 0xd5c10a85e0970f 0x1d444cc87768bc3 0x2e1c53549998d3e) (w 0x29ae27e8aff0322 0x1d242eb851b1305 0xd5c10a899914d6 0x192458a865a9307)) (q (w 0x2b1c5c185e11306 0x17b42f1817b005a 0x5340a4812316de 0x25c46384fd16f6) (w 0x83c5b082150426 0xd5c53982510496 0x260e45b85d88bc3 0x225c1798b490896)))))) (q (q (q (q (q (w 0x45c1ab8b0f013a 0x203c463812315fe 0x2dec0a4814d0bc2 0x1092463cb810bc3) (w 0x26662ea83b50b76 0x29ae00589631189 0x266625589851331 0xd5c2f08283118d)) (q (w 0x77c2d084bc8507 0x2b8c0658aed0afa 0x175c1cb85d88bc3 0x224a463c251072f) (w 0x9440d48357042a 0x224c1078b549127 0x2d5a141c28306ae 0x15f42d183578872))) (q (q (w 0xdec1bf82aa9127 0x2a961e78aa495ff 0x2c5618481410889 0xe2a5aac5370aa1) (w 0x249a1c4c389054a 0xf4090438b8ae6 0x1af42e386b2807b 0x175c55285da8ae7)) (q (w 0x2dbe02e8152954b 0x12a2524c5cf1491 0xe542b44b7b92ca 0x2e0e41482009703) (w 0x207a5c3c1430885 0x14dc2f845c38b86 0x2e3e181834c903f 0x2e5639784010ce1)))) (q (q (q (w 0x16ac38084010de1 0x2e66374866d0b3e 0xd4c3c4883b0ea9 0x12bc2d4806d013a) (w 0x1dec38c86bf02f6 0x2e6e1fa83ff0802 0x12bc15983530679 0x27433f867b0cea)) (q (w 0x5ec2d483fd00da 0x2e6c334866f0d0e 0xa3c5cc829307ea 0x16ac33b4b9b8522) (w 0x82428c4b9d8cde 0x1d5c5a482f30eba 0x1fec3a28147061a 0x25c048809d0246))) (q (q (w 0x112c2d5817b02ee 0x161c0488b749693 0x2d241328b2116eb 0x101c3ac89750956) (w 0x16a43588763124e 0x201a4bac3f50b56 0x2e744ba87090d4a 0x19ba352c8fb0ab6)) (q (w 0x18da4bac7190802 0x404082826516ea 0x17b420086bf1736 0x2e6435289750bde) (w 0xa3c13b82930522 0x9945ba866a9693 0x19a45cd8101020a 0x9dc35289751692))))) (q (q (q (q (w 0x2e6414985ef0bda 0x2d82352c291051e 0x30c587802b16b6 0x16740bd81791646) (w 0x20ec3fe4b498b3e 0x12bc1a98b4900da 0x19bc4038ae50e1a 0x166c2cf89370e22)) (q (w 0x9dc1fa8b990d4a 0xa3c14885ef0bda 0x20ee17284fa8d4b 0x2d261fe84010cf5) (w 0x2d2434383ff0ef5 0x1d64203867696b7 0xa9c154838696eb 0x51c0a5819a9733))) (q (q (w 0x2d6c5ba87629737 0x2e762288a4896b7 0x2e7e3ba83ff0d01 0x2e8634283ff0ef1) (w 0x1a2352c1730d49 0x5b42ed8051065a 0x18444004ba382d2 0x86c4ee4ba5854a)) (q (w 0x2ea613789dc974f 0x18fa5d5c5a10d79 0x9bc5b0800d001e 0x2ebe15989f0975b) (w 0xa1c14481dd160d 0x2ece17080409763 0x1c1a5dac21b15a9 0x2b525dbc71506b2)))) (q (q (q (w 0x118c3f34bb98432 0x12b420481589777 0x2efe46184ae977b 0x25945e0caff0441) (w 0x2f1629e85f09787 0x1f6a5e3c5950555 0x3e441f4bc98a7a 0xf5c0114bcb81ea)) (q (w 0x15d60fb85748047 0x213a5a5c2831695 0x424590484f8196 0x2bd61348af49643) (w 0x2dd2573c02f15cd 0x3ec5e54b499692 0x209e413803e96eb 0x91a370c00f0dc1))) (q (q (w 0xdbc27a42478abe 0x264e247899289eb 0x29725e5c4870dc9 0x3c5974bcd81f2) (w 0x26de24489b6965f 0x296a366c4890d99 0xb8c3d74a5b8912 0x240e2fa89028f5f)) (q (w 0x2892513c5f7144d 0x14d44784a258352 0x2bde2e68af691e3 0x233a51fc487147d) (w 0x6a44c448cf8792 0x29ae0a38a6a9313 0x29524dcc2a51371 0x124450e4a558bee))))))) (q (q (q (q (q (q (w 0x293e2478a4e943b 0x2a25e7c4870869 0x123c4f940a98916 0x2f462fa84a293e7) (w 0x7b25e9c48d13b1 0x173c56f41ed882a 0x28ee2478a3a95bf 0x127a5eac5f30b6d)) (q (w 0x1c0894bd788fe 0x12044da410f821e 0x234e24388d28227 0x17824dac483144d) (w 0x14f457b423b8476 0x263e241898e8bc3 0x2952467c79b119d 0x12243734a278906))) (q (q (w 0x287629a8a1c8dcf 0x2b1a50bc2a5142d 0x121c4574a55813a 0x22be0f9852e890f) (w 0xc4254cc56f1531 0x54a563c05d0876 0x278257bc005000e 0x118455749e18a66)) (q (w 0x2f6e2768bd497b3 0x10ba577caef0e21 0x83c2a78b2f0a36 0xa4437485ed0bc6) (w 0x85438a8277051e 0x2f7614782910dd2 0x2c06f813316d5 0x2dae225844281bf)))) (q (q (q (w 0x2c2a519c0051465 0x233c2564bdf8606 0x1c541b2870d095e 0xd4c10982150ca2) (w 0x84c10a8af097c3 0x1ba45f0870715e3 0x2f865ee828f0522 0x2f745f08af10ff9)) (q (w 0xa4413b88070dd2 0x16dc380428f851e 0x1a9414885e304d6 0x99c5104af1851e) (w 0x2f8609980b097bb 0x28225f1c0e713e1 0x16a41474be586b2 0x18bc3ef862697cf))) (q (q (w 0x17bc4ec4be98c6e 0x2fb607d817697d7 0x144c288805f03c9 0x17c0f881e497df) (w 0x29a439c873151e 0x165c2eb406f80de 0xa3c10d8bdc814f 0x2644a14a8f8522)) (q (w 0x1c042768af09287 0x2f9c37c828f04d6 0xa461488a8f0dfa 0x5ec0808105161d) (w 0x4237cc09d0203 0x1bf60bd897f020a 0x5ec4bf8105112d 0xc0c48647018df2))))) (q (q (q (q (w 0x196c1ae8748951f 0x5e413286d695e3 0xa44147809102f6 0x1bf41ae870084cb) (w 0xacc46986588dfb 0x197433180b1028e 0x1c061ae80110cae 0x225c5f8c267001d)) (q (w 0x1be437e80970e02 0x16ac2d285a90d4a 0x83c1098265051e 0xe545e742658522) (w 0x1c06045817a8dfb 0xa44107826713b9 0x9961498265051e 0x2f3e04d80950c35))) (q (q (w 0x1afa5f9c09b1209 0x16a42cf86b712f6 0xa3c14985ed0bc6 0xc0c3ce4bf584ca) (w 0x8240f0810097ef 0x1e1c27687948203 0x340078b0e97f3 0x18da5fdc20f14e6)) (q (w 0x17b42f1862712f6 0x2dc42cf85a904ca 0xa3c130829104c6 0xa441318b3d17ea) (w 0x2fc2130cbf5051e 0xa441478261041e 0x34007863684c3 0xc1c2fd42658012)))) (q (q (q (w 0x1be4148497b800a 0x16ac2fd46f9851e 0x2f9c37c800500ba 0x5e41478291013a) (w 0xa4237cc291013a 0x2fc43174b7190b6 0x2dc40bc8bf1812e 0xa4410a820f051e)) (q (w 0x83c5f84b7184c2 0x296c3c84bf1842a 0x51c2d2875f0eda 0x1e14352862f0b56) (w 0x2dc437c875117ce 0xa3c1488261042a 0x834080890c94b7 0x9dc5f88a5b0376))) (q (q (w 0x4061308291051e 0xa44080809102f5 0x4244ec875e8203 0x1be43a8810101ce) (w 0x17bc5f382150f0a 0x984148828f0d4a 0xa4c148826112e6 0x4261f483488203)) (q (w 0xa1a0ddc32d00d5 0x1f1414342618186 0xa460d488ab051f 0xa4e29586d3154d) (w 0x23c2196c4751185 0x3c0d043e989da 0x1b82352c009001a 0xd743a946d3845e)))))) (q (q (q (q (q (w 0x1740aa46f98cc6 0x1c224b9caed0512 0x26c50649d992ea 0x21e043820c941b) (w 0x169413387e313b9 0x231e0d488c694b7 0x2a9e08082830d55 0x167c12f8a5b0509)) (q (w 0x296e08086ab154e 0x2a9e0ec82391449 0x165a5b8c4011795 0x113e1cb8abb089e) (w 0x2f9e22781f71575 0xd325b5c38f16d5 0x1aba5f8c05700be 0xa0c3384bf58566))) (q (q (w 0x118401f4bfd8202 0xf5c0838b1697ff 0x14dc29a8874962f 0x34007866a90eb) (w 0x2431f4c018012 0x672601c00f001a 0x225a602c00f0012 0x3c0068c078012)) (q (w 0x1d340da87069813 0x9f6080827c9817 0x135a606c3bb0545 0x14f43c144d78a7a) (w 0x4043754c0f8a82 0x49434b4c118032 0x2f260808bc89827 0x17742e2849f0ef1)))) (q (q (q (w 0x12d42f04c15807e 0x306603888a4982f 0x17340e6853d0a09 0x40414a87028a0b) (w 0x304e0988c129837 0xa1452385e11699 0x189c0ce8215096a 0x3c0048c03139a)) (q (w 0x147c295800d0dc2 0x166c2cc826f0a36 0x252a2f0c5bd0bae 0x2d34523c295036a) (w 0x288610a8a20983b 0x1d4a60fc3ff1795 0x17143944c2180ea 0x3a433b4c238b92))) (q (q (w 0x17d42f84c2581e6 0x3c0048810984f 0x63c0084c29801a 0x6343234c2b8c6a) (w 0x1440344c2d831e 0x252a617c16d02d2 0x4c4344494b8202 0x122c3574c318256)) (q (w 0x3ac384448b8912 0x196a619cc250cde 0x4261ac185030e 0xfc24d4c37801a) (w 0x30e624984070bea 0x3400780090c4d 0x273600789cc9877 0x1c461ec1b51149))))) (q (q (q (q (w 0x2a620080a8987f 0x310638c81b50f11 0x1c0a621c03f0be1 0x168c2d2871f01e6) (w 0x9ee080827a988b 0x5da5aec1d916b9 0x1fc3a44c47804a 0x150c03f88a49893)) (q (w 0x31362a085f09897 0x296a2b3c3950acd 0x24743f24c4f8532 0x297c26e88f298a3) (w 0x314428f88090556 0x2bc02048f3923a 0x14f43a7404185ce 0x11d430840af8a86))) (q (q (w 0x297e208869505cf 0x314e08082830e39 0xcf262ac3cb0849 0x12ba62bc2b30a7e) (w 0x316e4f48c5985ba 0x1bde0ac80990ded 0x25c262ec0150235 0x317e08087091866)) (q (w 0x1fea630c0710d61 0x5da631c179026a 0x319609b84c7898e 0xd52633c3090a31) (w 0x4ec3fd4355880a 0x31a6099885c880b 0x6e2635c0891175 0xc0c55746058c0a)))) (q (q (q (w 0x31be04d890c98db 0x27da4b4c13512d1 0xc0c4fd49f78606 0x31ce08085f098e3) (w 0x31d629082fd0a29 0x31de41c83031009 0x310a63cc375095d 0x11c457f4c438202)) (q (w 0x29263dc4af0956 0x3d424a406180c2 0x4945dd8694892b 0x93c6174c7d8246) (w 0x26e61b389b898ff 0x3206136820f10a1 0x1d6a0d1c2a90345 0x9b433b4c838b42))) (q (q (w 0x195c4288185190b 0x1d5a643c213041e 0x184263ec13118fa 0x14cc46e4c8986ce) (w 0x323627688dc9917 0x1842647c5cf18e5 0x5642544c91864a 0x32562e48c729927)) (q (w 0x201264bc5390eb5 0x12aa64cc03f08c2 0x310a64dc8ff082a 0x2cc17f4c438b92) (w 0x2ce25584ad15fe 0x12ac256841715fd 0x110c012899a85ff 0x48c4c8817702f2)))))))) (q (q (q (q (q (q (q (w 0x32762c485d89337 0x1d7c6408b5b1221 0x321c1098657042a 0xd32643c759007e) (w 0x176215bc79d056e 0x83c4288c9f84a2 0x317c64585f09943 0x1d5c2e7826d0202)) (q (w 0x321c6508c9908c2 0x8543af85f30d62 0x321e10788510ec6 0x320433b81911205) (w 0x327c225865706ca 0x84c10788510eb2 0x240e3b182150ebe 0xd4c1ae8c5b0e89))) (q (q (w 0x316e1b68c5a9903 0x1d14645c5350a9d 0x175c28d8c8118b6 0x9442ec88210ebe) (w 0x195c2f98c871206 0x84c107875f10a2 0x240e3b1871f042a 0x1d8262dc5c90ec1)) (q (w 0x2142640c5c90b32 0x240e481820f04de 0x23da626c1011899 0x40412a4c87836a) (w 0x1bc42a08c8284ab 0x6bc4774ca19206 0x6be0e481cb0366 0x20020e4c1011789)))) (q (q (q (w 0x4040ff41cb9192 0x232425741ff839a 0x11c423a815911df 0x12bc23a88c888e3) (w 0xf3c4794ca3895a 0x1d1428f85db0bae 0x14f42a1875f0eba 0x17c448186f10a6e)) (q (w 0x1c7c0808c4d0eb6 0x17d401f89030de2 0x2a2a479c7590ec6 0x13b43af88510a3e) (w 0x184c31d8584989b 0x16cc2db84b70806 0x1d7a201c5f509aa 0x13b462686138436))) (q (q (w 0x6d420187628c77 0x1d743b0863b044a 0x1d642f285cd0b92 0x1d8c38f89030de2) (w 0x6d412a42258e12 0x1c7c48186f10e12 0x172446e88f3044a 0x1c7a112c71f11e6)) (q (w 0x240c378803f15c2 0x1d6411285e10ebe 0x89638f82251902 0x320a12acc330d61) (w 0x2a2c4284403836a 0x12ba479c51f0436 0x15443d6835307ea 0x1d74479875f0c76))))) (q (q (q (q (w 0x31cc46e822b0ec2 0x236a31dc7090456 0x18ec0ff81b50456 0x100c0ff463b8e12) (w 0x17cc3af88f30eba 0x1c2411587610c76 0x15f4065889283ff 0x32840ff87628807)) (q (w 0x1c2438f822b0ec2 0x7fe11289030de2 0x4042d089410eb5 0x240c378871f0e12) (w 0x207462f463b83fe 0x1eb63b085430e8a 0x20e440e89e50ced 0x12cc4a248db8d62))) (q (q (w 0x147c49f89418bae 0x9fc0e381cd0eba 0x17cc3af89458202 0x1eb463e88db18e6) (w 0x1d843b187090d62 0x207441089988f5b 0x1d743a2851f142a 0x14dc29e85430ebe)) (q (w 0x266c230899091b7 0x12ac64885da9323 0x17c24ccc461095a 0x20743a28999104a) (w 0x882412c8db0202 0x31cc4bc8b390f5e 0x20842378bc3095e 0x214412889a70bb2)))) (q (q (q (w 0x1eb446d8825117a 0x26444a248258de2 0x9b412885d908ee 0x17cc3af821b10a2) (w 0x1d8c37887ad104a 0x1c7c0ff863b0ec2 0x16640ffc2251206 0x16bc643894a8c77)) (q (w 0x7fc31d87610e12 0x7fe48186f10e3e 0x1d7c2ee8c8d0b6d 0x1d742e4876111e6) (w 0xfd438f81ff0b9a 0x1d5c23087630956 0x1c7c11281ff0b9e 0x7fc2e487610b32))) (q (q (w 0x16c58541ff8e3e 0x1452112c5191266 0x202231dc1f103ee 0x164c1cb47ad8702) (w 0x236e2768b54904b 0x12a2479c4630959 0x14941c349038c22 0x40452949458a3e)) (q (w 0x26461e289b29297 0x12b41bd88c90955 0xdec1bf882086f7 0x864428499b93b6) (w 0x1e0a570c1ff04ce 0x2f2a3eac7d5114e 0x7cc14448a781ce 0xa6c14f83e09673)))))) (q (q (q (q (q (w 0x127c21589a896ab 0xe541fa8992989b 0x223e2d0888e98bf 0x27c2043c1df010d) (w 0x26a21fdc2af07f6 0x26c10649a9871e 0x32062a1874898fb 0x320e29d85310ea1)) (q (w 0x2d9432a83590cc1 0x321e2a0874c96cb 0xff43c94c8d8a86 0x3246250849f06ca) (w 0x321e2f889c3190d 0xf5c61980ed0cd1 0x30160068c049943 0x32962e385cb0f19))) (q (q (w 0x2f2a558cab10a21 0x303c2f84ca781e6 0x25762a0895c9953 0x14f435d851f0d71) (w 0xab44694cab8a6e 0x14dc28f877691a7 0x17143a94cad9162 0xa3c1424caf8e9e)) (q (w 0x1d1c2e5874e851f 0x150c29b87509963 0x17c28681e89967 0x176c25c8b39088e) (w 0x11b40a185d9050e 0x1434549444795a2 0xc2428a44b980be 0x1a7c093876c9527)))) (q (q (q (w 0x116422b861895a3 0x96c0fe827e9673 0xc8a65ac0f30456 0x2eac35b43238566) (w 0x1d5c079870a996f 0x32ee0ec8aa29973 0x32943b585c50edd 0x101609f8404994b)) (q (w 0x32f6002800702a9 0x30de004800f186d 0x57265fc24d0dc1 0x1c0a0aec005000e) (w 0x17243a94cc18262 0x232e465878e9987 0x2e5a662c5a10e99 0xfd45e54cc78a4e))) (q (q (w 0x4fc09d88109993 0x333607c88969997 0x17c2667c5c50d79 0x3c31a4cd1994a) (w 0x1af2669c00d0012 0x3c3174a6d94da 0x2e0266ac00d0012 0x1cfc2ff4b818456)) (q (w 0x285a2ffc6df0efa 0x7345094a178b1a 0x335e0f88c049427 0x300a66cc1830d21) (w 0x1e3266dcb4d0b9a 0x3376611872d0b9a 0x1e3a66fc0af0be2 0x27c2670c78b0bc2))))) (q (q (q (q (w 0x1e3a671c2b307fa 0x1aaa672c72f0b9a 0x1922673c6b90b9a 0xe5a674c1830312) (w 0x172c3b84ceb8352 0x7245a64ced8f1e 0x17343894cef9806 0x7343c54cf18e06)) (q (w 0x18f43254cf38e56 0x1fc355463d99d2 0x306c6084ce98e3a 0x172435e4cf58506) (w 0x1aac2e786b299ef 0x33ee0c0869899f3 0x33f60d4858d072d 0x33fe2e385cf0e59))) (q (q (w 0x33fc39085c90edd 0x19e42e786709a03 0x341609b88e09a07 0x341e33c85c70d09) (w 0x342638585cf0e05 0x3ac2f883ff1899 0x34004880e989b 0x8646004d0b801e)) (q (w 0x34360c481870c8e 0x343e0c381830ccd 0x343c334818d0d11 0x16dc2768cc49a1f) (w 0x1d542f885c90ea6 0x33166278a010e3a 0x1cac3c885c91385 0x33166278cc50ea2)))) (q (q (q (w 0x27cc688c2b30f09 0x333c35c4d139402 0x2bce2e58af2999f 0xa1268ac4070e5d) (w 0x34663698d17980a 0x346e33b81910cad 0x30b433381910c91 0x30040c68cd2985b)) (q (w 0x345668a86709a3b 0x347e0c481910cd1 0x347c32581870c8d 0x19d40c686928c8f) (w 0x1a0c0c6869e9a3f 0x348e09b82889a43 0x1d543a889bb0e99 0xf440714d258cea))) (q (q (w 0x2aca1e8c16502d6 0x16a43cf4d278606 0x1d4c50087909a53 0x1caa695c3ff030e) (w 0x344a696c78b0b9a 0xa4a689c3ff030e 0x147c5f742938352 0x16a414989271a5f)) (q (w 0x34c46598cc49a63 0x61c62781fb19be 0x33162d2859f07fe 0x16a46988cdd1951) (w 0x24cc4bd4ca983f6 0x17c466e83031566 0x32a469485a912aa 0x303a654c3d703f6))))))) (q (q (q (q (q (q (w 0x7ec2f88d310b52 0x337e6278ca91a02 0x340466f8d290be1 0x167c2d28cc51952) (w 0x3012654cc4f03f6 0x1b4c1428cc584ce 0x34ce2f08cdf8526 0x167c3aa855d1475)) (q (w 0x16a4689874d0ea2 0x32cc2d28d2b07fe 0x16946998cb30be2 0x14622aecca9189e) (w 0x167c4aa8a25198a 0xa442274a3b8606 0x22bc1424cc58da6 0x2aec12f852d1a27))) (q (q (w 0x28ec2cf8cc50352 0x16940fd8d330aba 0x99c685425f9952 0x33442cf8a250abb) (w 0x34cc2d4879f189a 0x7ec65485a504be 0x1e0a12fc187189e 0x198a51dc7270b9a)) (q (w 0x1d8a654c75306b6 0x331620385ab0b3e 0x3022148c22f0521 0x140a500ccd51402) (w 0x73425a844b121e 0x337438f875d093e 0x1d6c6998d2f0a82 0x16a447d89550526)))) (q (q (q (w 0x7ec12985ab0b4a 0x33142f0825f030e 0x12c1cb4cd184be 0x1c742e787468097) (w 0x165c29689909a57 0x1d8a4c8c5d90bb6 0x167c3ad875f0fbe 0x334466285a90b56)) (q (w 0x1694536425f84be 0x1adc62785410d56 0x1aea536c25f0b52 0x1adc2d28d330fbe) (w 0x9ac35f84070b52 0x30da12fc25f14da 0x33160c48a6d84da 0x1a02668c1f70441))) (q (q (w 0x1a1469885c9178a 0x313c0fd86710b4a 0x207a5e2c5e104be 0x313c2d286850b92) (w 0x97c5e286830ce2 0x2f1662d871e903f 0x146240fc269103d 0x298c3424d33833a)) (q (w 0x2a9c340853d0b4a 0x99c134826b1802 0x97e40f825f189e 0x1d7a40fcc731699) (w 0x1d72531c68307fe 0x4d44234b9f973e 0x199c1ff8694908f 0x25464a881e49a6b))))) (q (q (q (q (w 0x2a0269bc0811635 0x41452e4a818102 0x2c60a380b09a73 0x2b1a610cc210cc5) (w 0x7e40dd4ac7863e 0x10600e80408377 0x2c5a5e7c09d179d 0x94c6504b1781fa)) (q (w 0x9fe080827e9943 0x2e7262bc48d18ad 0x32b437a4b9d88fe 0x34ee2f08292995b) (w 0x37a130c0c504c1 0x120c1aa40df8352 0x120e2f9854c86ab 0x73a2a6c46f0bb1))) (q (q (w 0x171c2b34195832a 0x7262e681c8839f 0x25720cbc197035d 0x14fc19141af852a) (w 0x159e2e38b808647 0x16d24aec5cb1425 0x150c1004a138bea 0x270e24889c29703)) (q (w 0x1b92240c4811921 0xa5412d447f88fe 0x238e29e88e28dcb 0x33d237bc2a70ded) (w 0x4044b84c918bde 0xd562fa835499eb 0x2bca241c5330905 0x162c2a64af38912)))) (q (q (q (w 0x2576080895c8a9b 0x26c24e1c2991385 0x23141d783c30552 0x18d40c6866a9363) (w 0x7a437082849a7b 0xa461488abb03ee 0x345a69fc1f31809 0x99c5538d178dc2)) (q (w 0x7ec5c5826b0522 0x256c5f3429184be 0x35062cb85d8954f 0x21042ec83f9178d) (w 0x207e10c881e978f 0x350e32981910ce1 0x22b4133881f154d 0x207e14881fb19ba))) (q (q (w 0x16a413187cb0f6d 0x2fa2500ca010946 0x88469c89690b52 0x13b45008d1d17c2) (w 0x33541328b5b0b6e 0x207c512826704d2 0x97e12f849303f6 0x3374133821b19dd)) (q (w 0xa440fd825f1a62 0x2f243ae425f8b3e 0x207e0f881e88523 0x97e2d585a504bd) (w 0x1ada500c143050d 0x17243294be197ea 0x2fd62e4867097d3 0x17343384cef8d0a)))))) (q (q (q (q (q (w 0x173c32c4d1d8d02 0x1d462b4d318ca6 0x12bc51e84249a73 0x351e4bb83871a8b) (w 0x80a6a4cb950e3d 0x1540504d4b8a6e 0x5e402c84409a9b 0x61433c4d4f8296)) (q (w 0x19226a8c6b30cb2 0x26fc3344649830a 0x1aec0bf869e937f 0x12b43de858e9aa7) (w 0x355e30884ae9aab 0x19264df817f0c91 0x12ac6acc41711fd 0x14bc5a185da9ab7))) (q (q (w 0x5ec6a681769687 0x357668085f09a9b 0x149c69f86d30509 0x310a369cabb17ce) (w 0x1de43bb87230a6e 0x2d344a58d0a9887 0x7ec553494b939a 0x12ac49685d8954f)) (q (w 0x205c0ac86089abf 0x358623784611042 0x252c5128219154d 0x97c6218d5f08c2) (w 0x2d324a5c2670da6 0x252a553c9cd192a 0x2d324a5c1fb1a52 0x334c1ca8d191492)))) (q (q (q (w 0x112c23084771a16 0x273412f8c291abe 0x86c42882670436 0x252e2cf82671296) (w 0x182625786091a89 0x1822621c35d18ad 0x2d54399460992ee 0x8e40f88d1896ab)) (q (w 0x16944a5423984ce 0x1c7c1fe87229297 0x1e1429f8750992b 0xff45e547998f32) (w 0x1d6c200867e9a33 0x1e3429c87869a8b 0x325e64b875c9ac7 0x33526b2caaf0c59))) (q (q (w 0x33ec35a4d678a66 0x2f7267dc63d0cb6 0x354c3414bdd842a 0x135400d82a29aa7) (w 0x35a60bf86988547 0x35ae28a82090699 0x1a821d2c3a5087d 0x1d326b6c68502fe)) (q (w 0x99c3694d6f8a76 0x169466f46d38b4a 0x16ac4a546d38da6 0x1da24a5c6d31822) (w 0x192a66fc7270b9e 0x19244df86890316 0x1cac29987268c93 0x1ddc2998772937f))))) (q (q (q (q (w 0x9941fe8c289ae3 0x33dc3554d7390a2 0x2d342e489cc99ef 0x35de2e487269aeb) (w 0x17243bc4d798f0e 0x17243954d7b8e46 0x1dda6bfc7911afb 0x36063c9875f07fa)) (q (w 0x1e546c1c5c90e5d 0xff462d8c949b0b 0x1eea62dcd7b1b0a 0x32543974d8788c2) (w 0x16942998aa6992b 0x335461d820f04ce 0x252c3698267041e 0x1c8c2e687748da7))) (q (q (w 0x7ec1088bdc954f 0x2f22369c6d31296 0x8e45f3494b80ea 0x11dc6af423984ce) (w 0x36262ba85da97cf 0x1b4a6c5c477095a 0x74460246d38b52 0x1e4c29987889b1b)) (q (w 0x359e6b38c3a9b1f 0xa2414382370339 0x1d4c2e387469b23 0x330e661871c9b27) (w 0x203e40985cf101d 0x1c72633c1e118cd 0x11b42214d958b92 0x1cac2e7876c9b2f)))) (q (q (q (w 0x366e1ac88029b33 0xaaa6cec1e3127d 0xa4c69746dd8dba 0xa9419088a09b3f) (w 0x1b726d0ca1b0692 0x1e0a6d1c2a906d2 0x17143c14d6f9ade 0x14fc3a74da58f0e)) (q (w 0x17ea6b7cd6f0a72 0x204a6d3c05d00aa 0xc326d4c63f0b9a 0xdb42544dab8686) (w 0x36be1ec803e9b5b 0x36c635c848f0eb9 0x2c261818b091345 0x122c35984910e8d))) (q (q (w 0x99c2308d5e8917 0x12462d2859f007e 0x24c455982c9124d 0xa426d9c0050606) (w 0x1c7c32b86b100e2 0x36366c6820c8523 0x20144bc8b411251 0x1d32248c491000a)) (q (w 0x27f25a0c7690912 0x12424fec2a50a4a 0x52c4f344918b56 0x36d604e8b0e93cf) (w 0x36de3fd848f0c35 0x36e63ad848f0d6d 0x123c44e8b010d55 0x2b7414885e70bd6))))))))) (q (q (q (q (q (q (q (q (w 0x36c401f88390472 0x8e664c88870b3e 0x8e2148c237050d 0x201464c8aaf05de) (w 0x36e42d284911b6e 0x176c107852e8473 0x169441c81a31932 0x8e611c8805007e)) (q (w 0x8e41818c99155d 0x20e440284911b6e 0x2c0a88a288473 0x111422e83ae8bcf) (w 0x369c2f5c03f0892 0x1694402800b060a 0x8e641c84910472 0x176c29781a91321))) (q (q (w 0x8e2443c03f08c2 0x24b44d342398b56 0x1f3c297489d8352 0x68c23085db113a) (w 0x16946d787cf807e 0x163a4c8c59f0b56 0x2602514c2a90642 0x17ae55785eb0296)) (q (w 0x14bc18480b11301 0x17ac2ed889d1452 0x8e401f84611322 0x118425584910b4a) (w 0x17ae2d5859f007e 0x24c2488da702f1 0x2acc5a149918472 0x205c25688230686)))) (q (q (q (w 0x28944284343807e 0x99c4bb83431ac2 0x5ec04e8757104e 0x12443fd8177028a) (w 0x167c01f80231642 0x8e42d289271322 0x25e211cc5ab0bd6 0x8e62f582390b56)) (q (w 0xd0e11c849d007d 0x1276204840d0db9 0x36822f5c373081e 0x1ebc0698da31472) (w 0xdcc248859f095e 0x16ac1a18239007e 0x26cc1e08a1081a7 0x11842d283f91472))) (q (q (w 0x34c4bc803f0472 0x34c4bc803f083e 0x2c46a789808687 0x117441c84910782) (w 0x1174255803f12f2 0x8e44bc834312ca 0x2c62d580d3007e 0x34e18289c10889)) (q (w 0x230211cc0930fe9 0x12243794343874e 0x29f4461441f8dde 0x1aaa244c4ab08bb) (w 0x2c2248c71f091e 0x28dc4d940b18b52 0x176c50388868ddf 0xf9455046f3807e))))) (q (q (q (q (w 0xfc38fc8c30bb6 0xe744b286f28feb 0xfc3fa84a90dde 0x20da377c8390b3a) (w 0x12ac379c8c307ca 0x1bbc41c803f0feb 0x209e17d88c28ddf 0x209c21f83e30691)) (q (w 0xfc25486ef007e 0x1aa4247870887c7 0x31dc55448878162 0x2f1c00449818dde) (w 0xb2401384e909e6 0x130405885ad1176 0x23244c087cf113a 0x1bbc1f1803f0346))) (q (q (w 0x32844b886bc804f 0x23040ff8491091e 0x2c42f780271b6e 0x68c0698611110e) (w 0x9e37783e3007e 0xb741a7820b1725 0x9c1e0842505d2 0x184446489810982)) (q (w 0x1bbc1f181a30162 0x9e01f84a9007e 0x179a069c03f0912 0x166c49343e3860a) (w 0xdcc3e78816891f 0x1bbc01f80d3004e 0x9c1b6836714ea 0x230a013c03f0dde)))) (q (q (q (w 0x12b401f40d385fa 0x17be46188168923 0xfc248880506ce 0x168c013c0270916) (w 0x95665082548ddf 0x15340ac47cf84b2 0xfc37788390922 0x15365ff8027804e)) (q (w 0x1462377c21b1809 0x2084013483992e6 0x10342574887807e 0x1534402803f110e) (w 0x122c013803f102a 0x53426340278a9a 0x15360838a5c8917 0x1242402c13302d5))) (q (q (w 0xfa248c03f1042 0x213c0bb4815895e 0x22762008674910f 0x422460c10707e5) (w 0x2ffc25640d381a6 0xb044604109807e 0xa9c01383b112be 0x230601f8979081a)) (q (w 0x25e440ac40d1029 0xfa4afc03f0922 0x131a40ac491102a 0x182411c893d028a) (w 0x1fb440a81ff0dee 0x124401380b1007e 0x29c2011c95f0046 0x7d403542398296)))))) (q (q (q (q (q (w 0x1d4a40ac0b50923 0x8a49ec761091a 0x123438340238212 0x19da084c0b10e12) (w 0x24324afc675091a 0x166c4e8497195ce 0x106c207897908d6 0x8c01f84af095a)) (q (w 0x8e01f84ad08c2 0xfa20dc85b004d 0x221c1f949739042 0x8c01f84a7004e) (w 0x2445bb841a910f 0x107a20dc0270162 0x40c460841b11d6 0x25cc16d888701ce))) (q (q (w 0x9c2d185a71682 0x8c058896b12f2 0x8c244803e8837 0x106e20d8979083f) (w 0x18ba244c4ab007d 0x148a443c1450292 0x4440bd48c183ba 0x29f415548eb92fe)) (q (w 0x25ce01584e892d7 0x5e24bcc3251315 0x5f2499c92f1266 0x264608389818132) (w 0x396090824f01c9 0x10924e8c51f1461 0x261425585991446 0xfc20d84610b46)))) (q (q (q (w 0xfc230841e9447 0x33d438e441f8836 0x5340ff848d01da 0x4244af893d0fce) (w 0x118401380b1083e 0x2664511803f0836 0x1222013c03f0836 0x9c011836d1042)) (q (w 0x5644108923007e 0x8c01f802706da 0xc2a013c5f10047 0x14d43c5403f863e) (w 0x7345c040b19906 0x1ca44db86908213 0xc2e35587210e3a 0x1ad220dc02313fd))) (q (q (w 0x107e323867b186a 0x28b2244c0230941 0x8c24f448d8046 0x12860118b52893f) (w 0x1dd22f8c02318e5 0x1d3a49ec74915e6 0x12ba058cc830162 0x31412e495f86fe)) (q (w 0x97603a8010818b 0x26de3a383590ed9 0x482218c0230861 0x323a4ffc0db01ee) (w 0xa9423e4a238046 0x1abc1ac86ba88fb 0x106e2e7841a945b 0x28de3aa85f30ea1))))) (q (q (q (q (w 0x29763c785f30f15 0x29c63b885f30ed9 0x29d63a485f50ea9 0x29f661485f504c9) (w 0x17cc35d4aa18436 0x17d43ba4aa98d7e 0x9dc60881cd1196 0x17d43b24ab38046)) (q (w 0x17cc3c24ae78ee2 0xd743324b018f12 0x84c20f4b218be6 0x2d0e20688209683) (w 0x19425a9c21f083d 0x2e025bbc65d036a 0x8c6434b81838e 0x2f1e08e81649727))) (q (q (w 0x309a250c1890941 0x34943a44bff8046 0x1a042e58678984f 0x2986530870a986b) (w 0x1942639c95b04e9 0x8c1ed4c778bfa 0x128e01184a287b7 0x126a219c0230865)) (q (w 0x8c1ef449b8046 0xf8601183e087bf 0x10d21eec02307b9 0x8c19d44358046) (w 0xcf6011833c8677 0xcfa19cc0230671 0x8c488433f8046 0x5e01180169223)))) (q (q (q (w 0x2a42529c02314a5 0x8c5254a918046 0x6601180189497 0x292256fc02315bd) (w 0x8c5e84a498046 0x30460118c1097a3 0x1ed20e4c0230391 0x8c4ca47b58046)) (q (w 0x31360118c4c932b 0x21ea12fc02304bd 0x8c094487b8046 0x320e0118d5c8253) (w 0x1b4a5aac02316a9 0x8c4d546d38046 0x26ae09184348047 0x10ca643c1270865))) (q (q (w 0x166c3c34c8f85de 0x328613789cc9933 0x9543544d258436 0x3b41ee42559866) (w 0x353e10a80189867 0xf7a6aec38f07b5 0xab41ef4d6181da 0x1b960da86e49b43)) (q (w 0xf826d7c38f07b9 0xbbc19c4db1871e 0x2f865f083e09b6f 0x36e621f82ef0675) (w 0x315a6ddc2b31ac1 0x30f43ad4dbd80da 0x195a61ec6b10e12 0x177c1004c6198c2))))))) (q (q (q (q (q (q (w 0x77c41c4dbf8bc6 0x370622584889073 0x5ec08381030c59 0x26d43bc4dc381ae) (w 0x371e2d487169b8b 0x128a6e4c1f11399 0x2043164dcb86a6 0x14dc0134dcd810a)) (q (w 0x33741848b1e9b9f 0x6bc64c4dd19a02 0x374264ccbff0f2a 0x324438b8c9918ca) (w 0x1d4c342854301f6 0x24404981910dfe 0x25a406b866300da 0x3e407a862c81f7))) (q (q (w 0x2d8464f82749933 0x644331844b0432 0xd4c61c4b618d0a 0x17dc3ef878718d6) (w 0x328261cca270ea6 0x1e4461c87950432 0x24046808685043e 0x124c6e187611742)) (q (w 0x5e409b872d0202 0x3734316810516c2 0x326434281910cc6 0x2ac0b24b6181f6) (w 0x2f406181790157 0x1a140c8866316c2 0x373a07dc0fb1932 0x1e4410986ff0bee)))) (q (q (q (w 0x33fc3968101043e 0x34dc0bc876f0292 0x1a143318c990102 0x3ec350818d031e) (w 0x2d8613689cc81f7 0x198c3428c398432 0x386070816498d7 0x1af40c3818918d5)) (q (w 0x30e433140fb81f6 0x1af467fc18918d7 0x1e526e8c0fb02ee 0x1d4c2a1827317fe) (w 0x25c04c81010dfe 0x4e4316872d1a02 0x5ec02a8133026e 0x1a840c78c6a9ba7))) (q (q (w 0x374467f86bd1ba6 0x37340bd4c6b81f6 0x198c35081770266 0x61c0c8818d0d7a) (w 0x3ee07d8c6b0d0a 0x2d2635c5f3004d 0x4bc17584a702c6 0x3ec059877882c7)) (q (w 0x3ec3bc8c7b02c6 0x2bfc1e6816882c7 0x3ec3bc8c7b095a 0x3ec3bc816308ee) (w 0x33fe10f879082c7 0x1de46e8c4770959 0xf344054dd381f6 0x58c6e98aff015a))))) (q (q (q (q (w 0x2b607d877918f6 0x5640b1c3cd185d 0x1d4c107880b86ce 0x17b429b85350032) (w 0x1e6c05680fb0ef2 0x1e6c4054c7b9ba6 0x83c650480b841e 0xb8c4058d469bab)) (q (w 0xc9c402862c9017 0x370c4618091012e 0x3ec3bc8dd51016 0x2b433181850d7a) (w 0x374c3cd85470d0a 0x1c5c0d788d8900b 0x1b43ca85f30da6 0x3ec3bc8dc3081e))) (q (q (w 0x1bfc34281850d7a 0x20160568663100a 0x274c0b481391905 0x1e5421285f3079a) (w 0x1e6c34281850d7a 0x198c63d8dd305c6 0x2cea405c805015a 0xc9c0b5813301c6)) (q (w 0x1de413788c9082a 0x1a140c286bd01f6 0x2b43318dd30f36 0x4044e9872c91b3) (w 0x2364212880b079a 0x374c3cd82e3100a 0x2b433181850d7a 0x150c01343cd8d0a)))) (q (q (q (w 0x23fc4bb8162900b 0x1e44692821b13ae 0x2b407d8779079a 0x58e4028752815b) (w 0x3ec3bc84770159 0xf362cf86d2815b 0x2b4405c4770955 0x1cb2056c0fb0ef2)) (q (w 0x9c46cc1010506 0x1de44ed89d38da6 0x10544e94c7b81f6 0x31ec57f846f0956) (w 0x62c33180fb0ef2 0x14d434280ad0d42 0x1de44f78afe882b 0x1a840c5866301f6))) (q (q (w 0x2d24e9c0ad0d0a 0x2e2c0a2806b1b9a 0x11cc1758d01098e 0x12bc256882108c2) (w 0x1de410c841513a6 0x198c6b686bd01f6 0x1a1405686a10316 0x266c3ca44158ea6)) (q (w 0x274e07d87790be6 0x1de44e98b370829 0x198c6b686bd01f6 0x1a1405686a10316) (w 0x1a840c5866319fe 0x2932056c685015a 0x2b407d8779174a 0x259420b89ec882b)))))) (q (q (q (q (q (w 0x2b407d8779082a 0x274e6358794882b 0x27b63a98535004d 0x27be25581610241) (w 0x1044f7879b1abd 0x2b40bb82730352 0x10607d877902f6 0x1de402087ed1499)) (q (w 0x2fea020c0ad01f6 0x14dc29a801910d2 0x289465248698352 0x2b407d87791332) (w 0x10464c8869004e 0x5cc13987950be6 0x2d8420a8791015a 0x2f9c3504041815a))) (q (q (w 0x2d8410c86630302 0x3ec3bc827304da 0x10602086bd015a 0x265a056c4770165) (w 0x16e41d740b397f2 0x258207dcb870286 0x105649185d90b76 0x2c54680813f113d)) (q (w 0xe744e382aa8b73 0x1de22ddc841087e 0x34fc55148698952 0xd4c1ac88689247) (w 0xfde1fb876090d3 0x23e22e8c5d110a5 0xc746d54961880e 0x271e2cd8794932f)))) (q (q (q (w 0x2cde2d3876107fa 0xff45c3c5a70ec1 0xb8c16e89a297cf 0x14dc6278c4c85c7) (w 0x14dc3d04c6b8bee 0x198a63dc16f189e 0xd4c1b2834f0112 0x1043bc85f70912)) (q (w 0x10bc55d4c83857e 0x1e4428f84f51933 0x112c09d862d1906 0x13d60f180b908ee) (w 0x1e1c03685410401 0x24745468809069e 0x34960b78c4f0a3e 0x313c59b89210f0d))) (q (q (w 0x34943c8853702de 0xfdc4294b378dfe 0x1ec1a785f90576 0x1c5c59b806d00ee) (w 0x36441a9835f016e 0x320c24f8489033a 0x13d469287910bee 0x112c37187410efe)) (q (w 0x11dc3bc8479038e 0x1bfc0f180b905a2 0x1e521afc04103be 0x17dc2fa87910bc2) (w 0xcfa27ac7b107ef 0x2540cf45f980da 0x2b0c1a846e398fa 0x53c06388c49587))))) (q (q (q (q (w 0x2cde0ef8522918b 0x1bf2627c22b0db5 0x156c0f64c8385e6 0x357e18f830c9a4b) (w 0x28626b6cdb7087d 0x27040aa4d918bbe 0x2d8c551415595da 0x36ae4a985129383)) (q (w 0x30ca6dbc20d0031 0x17c2f34c33872a 0xed447f45e783d2 0x15f44aa8a0a9b87) (w 0x282e2308a1092ab 0xf72508c47307f1 0xbc419d4dd381d6 0xabe15a82af07ba))) (q (q (w 0xcea15ac95f13e9 0x269a178c2f300ea 0xbcc2434dd58b26 0x200640089f4890f) (w 0xcfa0f3c5e703cd 0xcfe07983e114ee 0x2a9221ac1310869 0xc7451845e78a3e)) (q (w 0x158c02549f58a22 0x29de65980269463 0x32126ebc4771045 0x21405a4c858316) (w 0x5140dd82eb0ff6 0xa1c5c5879b1042 0x92c2eb82b50bb2 0x2aa6eccae104a2)))) (q (q (q (w 0x93c6ec87bf026e 0x2b434a40ab95c2 0x19dc05586b102fe 0x341435840ab84da) (w 0x1d640c681870d2a 0x2b8413686770156 0x318a055c21910a2 0x1a540c486b1092a)) (q (w 0x1d6468d8657031e 0xa240ff40ad8156 0x1fec02a805717da 0x6243588c69015a) (w 0x346c32b818f0d2a 0x7fa02bc0ab0eb2 0x3e40bb813704d2 0x62434a86b100ae))) (q (q (w 0x195c3ac818f1a36 0xc9c37d40578156 0x15c3088a5f095a 0x2b602b880b02be) (w 0x18440fb84730bb5 0x15c13689ef10a2 0x3e40bd8177003a 0x2b434a81810d62)) (q (w 0x1efa02bc0ab0cae 0x184a056c137188e 0x1d8c36988510be6 0x7fc134c26704d6) (w 0x1a540c286b1015a 0x195c02b86770316 0x2e4455140578156 0x2b6137885119ae)))))))) (q (q (q (q (q (q (q (w 0x9ae0ff85f30ec6 0x61434a8d230d61 0x9bc33b8cd70316 0x7fc055865704e6) (w 0x193c3fd46fb84d2 0x1d660ff805710be 0x60434a84050511 0x9d466b87590d62)) (q (w 0x7fc02b80ab0cae 0x44237dc6fb04d2 0x1014358817701be 0x321433b8695030a) (w 0x2ac32b86fb04da 0x15e13481ff00ae 0x2ae5d2812f1ab5 0x1222134c44b093d))) (q (q (w 0x15fc509440586ca 0x1b6457987448caf 0x1b1c0a487570ff6 0x10744af46778246) (w 0x1bee17f88210d2b 0x2c623acc2c90ff5 0x1bc45c687090b42 0x5bc0ff85b104aa)) (q (w 0x2e34135802693df 0x1d842e386f10a6e 0x71c4e0426b93de 0x2e3461e82010b42) (w 0x5bc63081ff0a6e 0x1f8c4e049ef8de2 0x9ae13589ee8fc7 0x14dc2d88c610405)))) (q (q (q (w 0x16843ad81b50f9e 0x7fc3788b8d0e12 0x2afc3ac470982de 0x79c18189310b5a) (w 0x1b403f874507c6 0x22f410086f103fe 0x1d5c3788537171a 0x1c244e081c704d6)) (q (w 0x9bc66b426b83fe 0x1c244e0826b0e8b 0x1f8c3f5426b83fe 0x1c24135827304da) (w 0x357c28b426b83fe 0x3e4494838b0eba 0x1fec14285d70cee 0x16840f881f70896))) (q (q (w 0x208c42f8b8b098e 0x9b43f587e30916 0x9ac35881ff04e6 0x51428588928717) (w 0x94447085d919d6 0x9d4125842f16c6 0x1d5a245c1ff0a8e 0x335c470814d14a6)) (q (w 0x17cc24587611382 0xe2c29b8b8d0ec6 0x1bc40ff826b0d62 0x7dc5cb89c084d7) (w 0x2b4135438b83e2 0x14cc01340ad83fe 0x122e0de8c7c84d7 0x151c107898910a1))))) (q (q (q (q (w 0x3012056c1ff015a 0x19de0e88397049a 0x24fa378c1a91049 0x8543af470983be) (w 0x9a42ec4757815a 0x13a4105834e84d3 0x1d6629e80268417 0x2d8c470851f0f89)) (q (w 0x34ec3ab875b885e 0x2144056875f03fe 0x1d5e056875f1a76 0xd5a309c0ad0c25) (w 0x147c0f489550476 0xa1c2eb85d900b6 0x2144119858d050a 0x2b43af85e10c26))) (q (q (w 0xeb2056c1ff0eae 0x7fe1e184390196 0x1c4a11dc5410f91 0x1c5c38587071906) (w 0x21f450b8bb486af 0x175c2ed882108c2 0x2ed221cc7150a3e 0x1c642f98715085e)) (q (w 0x2f243ad87028c27 0x87c374865100ea 0x1d5e2958bb5042a 0x1c1c50d8c591041) (w 0x220c230887d0eae 0x17cc38a85290e26 0x29bc44147578e32 0x1c643ab85f30e2a)))) (q (q (q (w 0x1d43ed87028f93 0x259c374828f0ca2 0x1c4c5da8215043e 0x1d5c3e487070a56) (w 0x17cc38a85e30bbe 0x2a3441047578e32 0x184e3ab86128f93 0xdcc41084610f85)) (q (w 0x184c28f84390bb6 0x220c38c85f30e2a 0x184e1e084aa8873 0x1d5e08082830e05) (w 0x1c323e1c31f0691 0xd241a981eb0912 0x20b40f447cf8896 0x1f6e2d0859b0606))) (q (q (w 0x1c3432881890d51 0x20fc0f58aeb0132 0x2afc1a483510f9e 0x168421c83e30fb6) (w 0x166c38c43e38b36 0x10e424f47cf8e22 0xb41f182888fb7 0x169c21d8287160e)) (q (w 0x404381831f061e 0x17142cd8439004e 0x14f404e85a10e2e 0xc7c187832f0ffa) (w 0x10ec49d81770e26 0xc3c02c8178861f 0xac583430f8876 0x1c521f1c7c7155a)))))) (q (q (q (q (q (w 0x1f6a3fdc4390bc2 0xc3c58547db926e 0x2b645d888448ffb 0x168426084e8904b) (w 0x13a42ab883a905b 0x53454748518b36 0x27643ef4893813a 0x1f7e38887190872)) (q (w 0x29cc428871504de 0x224c52a850f042a 0xb45f98c7d06a2 0x27408380f90056) (w 0x2740bd87f9000a 0x24de2ba8aa49127 0x16fe04e85bf0a45 0xd342df805f12e1))) (q (q (w 0x216a49dc09d069e 0x2742df897100b6 0x70a4b8c893104a 0xc445cd88590ffa) (w 0xc7402f883f121a 0x24ec04e897106a2 0x21620e1c893104a 0x2b2c41f8311061e)) (q (w 0xd4418e81c30a46 0x209404e893b12e2 0x26ac3fc41c39126 0xbbc3858d09072a) (w 0xd444988717015a 0x148c2df85a10b4e 0x70c4498825013a 0x20fc04e897c861f)))) (q (q (q (w 0x224c0e1830f03c2 0x2b20e1c09d02f2 0x16842d3892f06ae 0x3424106889b09c6) (w 0x5ec091814b00b6 0x25fc41f81c302f2 0xc3c56c8a84861f 0x1c2a187c97f107e)) (q (w 0x11844c146e78dce 0x29cc10a898902b6 0xc3c003800501f2 0x1452187c17b02f2) (w 0x1c543898d5f0aaa 0x2a7c29d84ab095e 0x10e23fec707046a 0x83c56a802704de))) (q (q (w 0x34240e182090ffa 0x24441f8145028e 0x1ff61878757012e 0x176a412c53f004d) (w 0x112c2568985128a 0x1c5c1ca83571492 0x4ac2e784290e16 0x173c41287110b42)) (q (w 0xd5e21c87570e0e 0xd5e1ab882b0e15 0x2ab43898a6b0dcd 0x1c1c21c83570e06) (w 0x1d5c045868f0386 0x5dc08180ad160e 0x25c048883f0ffa 0xd4c19e4357861e))))) (q (q (q (q (w 0xacc1ef83f5095e 0xd5c2cd87110a7e 0x5dc0738103015a 0x20fc03681c30e0e) (w 0x1ff418780970122 0x20921abc477061f 0x16842cc87110872 0x2f41ab81688dcf)) (q (w 0x216c0bb8097107e 0x1f3a05ec30f02f2 0xe541f08b710566 0x2b4373871706af) (w 0x5ec33780e7020e 0x25c59f870b1a12 0x1c1c05e8a970272 0x319418787570386))) (q (q (w 0xd5c33740bd861e 0x1fea187c1c30e0e 0x1b9e25183578bee 0x2a141f188c51361) (w 0x1c521f1c14d10ca 0x634572821717ca 0x24045ba868f0cde 0x1c1c0458d3702f6)) (q (w 0x2f438683570386 0x19441ad86e68f9f 0x1c1c05e870d0f9e 0x1ffc48046e78386) (w 0x19bc3478b47167e 0x1c340fd8191031e 0x2c6c41f47fb817a 0x19bc5a38b3f0ffe)))) (q (q (q (w 0x19443fd86e715ca 0x2f438681fb0f9e 0x2a5c5ce868e8dcf 0x2dd40bb47fb872a) (w 0x1c3459f87fb10b6 0x1ff6373870b017a 0x5ec0bb80970ff5 0x1c2c3fe830f01ce)) (q (w 0x1b9e05e870d0dce 0xc3c5568a6b0e15 0x5dc3ff80e7160e 0x7ec56c817910b6) (w 0x1fee37387030386 0xf8c073830f0e15 0x70c3fd809702f6 0x1b9c38183d70ab6))) (q (q (w 0xc3c59f8862861f 0x1c2a187c6e70e06 0x1ffc38181471446 0x3f459f817b15b2) (w 0x1c341ab81fb0fee 0x169c388853f017a 0xf8e0e18707015a 0xd6c38587cf0ca1)) (q (w 0x6343ed84a308a2 0x2b941ab81c30e0e 0x2f438683e30cde 0x5dc08187fe87c7) (w 0xf8c347445182f2 0x2b40fd8451152e 0x25c58943e3861e 0xc3c05683e308a3))))))) (q (q (q (q (q (q (w 0x166442183de861f 0x1c4415980bd0b46 0x70c38387170b42 0x5ea0e1c30f11f6) (w 0x2f438681fb159e 0x1c021f1c1c301ce 0x2a5a373c1c301ce 0x5dc0bd868f012e)) (q (w 0x1b9c32884a3031e 0x210c0e180e707c6 0xc3c38b85a30b32 0x2f605e870d06ae) (w 0x208416e8c8f0691 0x112c230876d15a2 0x177425684af1ba2 0x1db456884328387))) (q (q (w 0x12b4187c44b08c2 0x1d442ee89f30662 0x1e4c20083530386 0x17641288cd48387) (w 0x70e0e184771bae 0x12b41a987ed1041 0x70e1a981c30d06 0x70e0e1835313b5)) (q (w 0xcc62568b43095d 0x33521abcbcb0f21 0x24b451883e384ce 0x1b9e2d284af04ce) (w 0x1e442d08bd30f09 0x2624395812b0c9a 0xd4c4f4875104ea 0x1f3e341871501da)))) (q (q (q (w 0x36ec3c285a106ad 0x6a411089cb0ea2 0x1c543e7827501da 0x184416e86830dce) (w 0x1db44ed84731042 0x112c23083f50d3e 0x1aec25684af1ba2 0xd4c198875f0386)) (q (w 0x2dbc22141c38eee 0x178c1e64331887e 0x744463844e86af 0x16942cf8b4f03be) (w 0x1af432287168dcf 0x1db4098872a8f9f 0x166410d88808fb7 0xa142b785d68fef))) (q (q (w 0x1fee16184e88adf 0x256a3fec4011ac1 0x248c64c47ff9312 0x142c14248598ffe) (w 0x15ac2bc84bd0bae 0x1c40d744bd8b42 0xf841db839a8af3 0x11b44c343b787be)) (q (w 0x21961fe849e90c7 0x1462449c4611a01 0xf82462c30703c2 0x285441048fb81e6) (w 0x210455b89169247 0x296a49dc36f123a 0x11c17c4945852e 0x179419d46218c42))))) (q (q (q (q (w 0x253e4a7851092e3 0x176a112c3030449 0x118438f8461140e 0x1c7c46184aa8e3f) (w 0x86c4e6471f88c2 0x26ae12889cc9307 0x1674090824f1a81 0x1ec24e5c0ff0076)) (q (w 0x258602085dd12c2 0xd4c1ac89a30ea5 0xb044e5868512c2 0x14941eb839d0556) (w 0x12ac3bc851f0f22 0x3ec66e4961882a 0x3ee23382ab133e 0x272e3428ba11ba5))) (q (q (w 0xeaa4eccba10945 0xff44c740fb81f6 0x3ec05c883c8757 0x17641e9816881f7) (w 0x2e42218ca51582 0x316c1b140fb81f6 0x166c2d487170ec2 0x12ac4b08519124e)) (q (w 0x1af420a8cdd0a2a 0xe3c557862d163e 0xd8e680846d087e 0x11b45578899087d) (w 0x246c1a843d39a02 0x1d4c434854a907b 0x1e442ce8bf9107a 0x1444160851b0a3e)))) (q (q (q (w 0x17942ee89270b76 0x2abc3168445082a 0x340423683d314ce 0xf4c2d38cdd06c6) (w 0x21a45fc854a86c7 0x176c431851b0f22 0x17942ee85a70b3a 0xc0c3a9846d082a)) (q (w 0xf4e1b18d0119ba 0x3ec1538963075d 0xf44e545bb9b2e 0x1cc4b8403d9016) (w 0x11b420a803d0cc6 0x31c1c787610ea6 0x3ec15383af0182 0xf4c2dd86bd1b2e))) (q (q (w 0xd8c1778cdd0606 0x218c3c8403d9a02 0x105401e80c190d2 0xd8c181875308da) (w 0x30201ecd0119ba 0xacc6b640c188da 0x3ee2f2859b0f0e 0x1de407d8c5b1411)) (q (w 0x1042ee80c11016 0xc0c3a9846d082a 0x10f43b08d0119ba 0x34041b183d3007a) (w 0xd644c3872a807b 0x11b466e8a3d1af6 0x30615583531a02 0xc0453f84bf0b1d)))))) (q (q (q (q (w 0x2adc2ec40fb8552 0x3ec15580c10e3a 0x306680846d19ba 0x146c28f854f0e55) (w 0x17942ee80c10bb6 0x1724680846d19ba 0x11b42ed40c1807a 0xa9c136859686c7)) (q (w 0x345450943af8182 0x36142bf803d0b92 0x26146bd403d875e 0x340423680c1007a) (w 0xf42c98d74807b 0x3374680846d14ce 0xf424c8d00807b 0x175c12f8afc807b))) (q (q (w 0x2d40a484908183 0x257c3df82eb02f2 0x1b403f8c210d7a 0x2a6c4e043af854a) (w 0x17a42ee88c90da6 0x364c1d784730bca 0xebe2578d011042 0x26aa1e9c923130d)) (q (w 0x11cc25788c9144a 0x105665285d70bb6 0x27045fc850b0415 0x1e5436985b7075e) (w 0x170c41083f505ba 0x177425684af13b6 0x340465283d30f22 0x71c0aa8288875f)))) (q (q (q (w 0x34042f285e90402 0xebe1d7841482ab 0x26ac1e6838b1931 0xe2e68085dd0bae) (w 0x176220ac46f1781 0x149c20a843d9356 0x7ec1e983af0716 0x1ffc59343af994a)) (q (w 0xa1457682150426 0x1384210449183be 0x16ee27189268933 0x34041d784910dfd) (w 0x299c21e43af994a 0x177424445c3994a 0x170c22583af0ef2 0x1ffe4e08d008f7f))) (w 0x97c4558b030dfd 0x1de42ee8aed0ffe 0x3ffcd01075e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15089733908562725388294),(4,12081004679),(6,12081004683),(7,12081004691),(8,657604719695413264),(11,8295777898883607280199393268129810),(12,11677450286),(17,66196141802131443843530784),(19,70376932360254),(26,3246811622151467221009),(30,1089973374942265467),(31,1053963823470985419),(32,16241279009),(33,414381198463688735),(34,313095504809186275352397138723650315337863),(37,16376529130),(43,14362001441),(48,1115146161251131606955520224844631088772005894),(50,779209057533853835),(55,2951834853757417488391),(67,8670811983992216232071),(83,1117025764334272692),(84,4464630029828476887065),(85,132506251927705),(86,14362787926),(87,128656685785135),(88,131957100494959),(89,614091407983651047808604840015),(92,14832697501),(94,100067303481398),(95,8117522254519789093004),(96,73148719756112462216962095),(98,12483715223),(105,8670983143871089344719),(106,1049465171377447046),(107,87421711663243),(111,815238954265763984),(112,815237854552858764),(114,65289816381322892860866696),(125,1090000317205668045),(128,516155),(132,3947959050233226584078),(135,963870386419859607),(137,436896998114123801),(148,4058765631409378418702),(150,123615100291544634567647238),(151,123709890822301),(170,4908882928812612952056834954747918),(171,981886983952629915),(172,123709286916303),(174,981886983952621703),(176,121508115734677),(177,73147612721771263568625711),(185,1253439),(202,247605539200129040543652315146),(203,247607957310063223079140941863),(205,91819019944070),(206,94018043199622),(207,98416089710726),(208,124804368777350),(209,8929237562002467578061),(210,95117554827398),(211,99515601338502),(213,194620672491619),(215,56628540203022),(220,10847144907794660253702),(221,130302598029450),(223,100067236438150),(224,126456052433063),(225,1080934836585889873),(228,70375925309487),(229,1121528813467566281),(231,4280162589091381600311),(242,837765199746654346),(243,73148646149317538956542123),(244,1053937981860438154),(245,1013431426891784399),(246,9187568543526937108682),(255,121510397894811),(261,70126220951338424833982646),(270,100067236438159),(274,1058470171944542347),(282,119309226336310),(284,1058466873409265803),(285,463904850170994730),(286,837769598330101906),(287,1089973376620331187),(288,1089971177462849682),(291,1819521877275213875),(298,963870386419859479),(302,44131105699797614385815567),(303,100613904670767),(304,12550594707),(306,136351522848888),(308,1098948684332859424),(309,576527830096863294),(317,549472143847866394),(318,549472143847800858),(319,549471593488007194),(321,12550848575),(327,1053945129088696492),(328,102816619380883),(329,136355684163757),(337,149741523498493934636067505367655941472327),(343,149740858641077413048600771859197215293454),(346,15101264017),(347,72543814313632103021019278),(348,12027736546106405347334),(358,977398780709625990),(369,1058466323519627465),(371,1013431426757140633),(374,134698765328472),(376,33249408052505628006277137),(379,262466865186225991416331452422),(380,12175328519691929477130),(383,123709823328401),(389,579421832443623280713726132282),(391,594279229088499364041874554911),(401,3837386685927263756335),(406,1013431426757615773),(408,66499000698567076326113426),(409,1022384193340588082),(412,495439944778072134),(413,495439944778072078),(414,495439944778039310),(415,4462672363789244618522786026217486),(417,990912328974688403),(426,544988886527975456),(427,1499199),(431,4908925022702957699346364155969567),(433,15839486109),(437,8265082711157211136016),(445,136904298954897),(452,1080987069898670224),(453,1090000866826477682),(459,134156526633132),(461,12470512453668838203410),(466,1094495670428688586),(469,4464621025927757422624),(471,1089994819512524914),(474,15839469781),(475,102158438020456770957393938),(486,1499264),(488,6641535016349532831884),(489,16175161569),(492,123709756735695),(493,48384350765126),(494,48384350765078),(495,48384350666774),(496,47834259308566),(497,131953677664368),(500,4722911480553876873233),(507,133049564938337),(508,16175038669),(509,436896997912944662),(513,9003105606939358675099),(514,4722875442960026304529),(517,119311441690777),(522,8855450586806805184684),(524,136903761952921),(525,414381199000559647),(527,1008893188151312417),(528,932356186829086859),(529,132505110683753),(531,981904030141407378),(535,1933493),(536,549489738181656602),(537,549489738181591066),(538,4501415426636164587551),(540,136351656714294),(542,133055672320114),(547,1117013116661907613),(550,129207717494984),(551,9150675063626861543596),(552,118209245339783),(557,247616118703174372530829410332),(558,1013430877001801937),(563,121510733349021),(565,121510599155912),(568,1121520017106133149),(574,1008927827197239452),(575,4243188036150737166358),(576,614090799757528876717321748497),(577,66528037666919),(578,1085491220020134095),(579,4243233072696968011855),(580,576514084792041504),(581,1040445325121503367),(582,414381198463688733),(583,16712089827),(584,15772115119),(586,716158662683549838),(587,1121520016837714127),(588,8523418192982236848267),(589,576514084792107088),(590,74962293182702160753385680),(591,576514084792107040),(592,4722803382616336883729),(593,576514084523606048),(594,4169401060405654323217),(603,194621209395299),(604,130305953980587),(605,1094503917571096746),(606,16309313723),(607,1859799),(608,16242262243),(611,12550660250),(619,4243233079294842822703),(626,133056142303399),(632,129205167055002),(634,73144218381231418583023647),(642,486447588594638895),(654,123709353599116),(657,8486322025257252274310),(674,122105640351707897185026094),(678,118208171483271),(681,1022377595532795942),(686,119859049758810),(689,16376488109),(691,4243192539750297198647),(695,133606501998762),(697,1089990967195295774),(698,15906717905),(700,463901001343295505),(705,990912328639078547),(706,1675403390463148084),(707,1058442130840871051),(711,8929215044004330766538),(712,15101288664),(728,12550611089),(732,8929282598544671334523),(733,16242204839),(735,62569253788949747051257990),(737,1089992070733455474),(744,20439192892361412631107624969131540538),(752,2040049),(755,132506923442376),(757,8892366595151921602767),(759,123709488226508),(760,70376932360251),(764,644075225155715142),(765,8486466158039661658246),(766,4169459600052776591377),(767,594245071879327059109264850984),(769,3187015),(770,14352026281799475060742),(771,932332543839166510),(772,614088989948012807706455433368),(773,3350823),(774,14647165200672710262850),(775,80273610948675),(776,123709622419609),(777,123709823819987),(778,3318099),(779,14942313105852063088706),(780,15052993570294320398402),(781,711649014735487006),(782,12550815787),(784,14352192947974392348747),(787,1035908187906162790),(789,132506923376839),(790,1089951383434608754),(791,1080944184179867760),(794,702641815480746012),(795,1116972981198831736),(797,15772237997),(798,711654512695975969),(799,1053922586415644778),(800,508960089509019662),(801,4722803380417313628177),(802,396364600662482975),(803,711652313672720417),(804,711654513233231905),(806,4243165518152532975642),(807,102815747006603),(811,134698295369816),(821,684627416971264024),(827,8855491100509740589227),(837,8929282601297611768013),(838,9003092074696912765099),(842,123708548259985),(850,15235186860),(864,15101288656),(865,10671538315),(867,120409073991839),(869,716154810164428846),(870,3948067152569081397327),(872,1058466323049865370),(873,16644497536),(875,788221204657979531),(876,113810125037703),(877,47832447205407),(878,9150670554528199868616),(880,12081062060),(881,62568515887658852229988495),(882,463901001544753174),(883,131953946189999),(887,16174710955),(888,136905305702581),(889,1058469622188810455),(891,1013423729102020743),(892,8929151952371149840465),(893,15100747921),(894,4501523517975896342554),(896,96217938968721),(900,1085496717980688559),(911,15101288663),(930,2039979),(939,12214329398),(940,576527829693874223),(941,1085470326681616556),(971,508960089509019718),(972,131956832059503),(973,14832836817),(974,113813011112078),(975,131956831797359),(976,4058562945234340405265),(977,4058747620858488348719),(978,9150621011627119288416),(979,9150621011629736509529),(980,6420237140058287759494),(981,1058459725644046478),(982,1085497268072161425),(983,1085487371528036553),(984,4722803380417380745247),(985,8486484160886587252763),(986,576521231550365755),(987,8855473062466563088465),(988,8855148803293056737310),(989,1058466873409683663),(990,119311240405195),(991,8929205984021805924384),(992,116562259992721),(993,995409880751382726),(994,1053937981860438171),(995,1058448728514674830),(996,1085497267669672135),(997,113810125013137),(998,8855419025868775497821),(999,73146727413159314540126278),(1000,118210050646163),(1001,128657491705979),(1002,131957100691567),(1003,932356186828955783),(1004,8633913992245169840270),(1005,8855419042361449373723),(1006,1094477525801844870),(1007,74961887282251301242413110),(1008,102266796662930),(1009,9150675034486313746605),(1010,132506923630800),(1011,123709823869082),(1012,132506923581642),(1013,12550766745),(1014,123709018415257),(1015,132506252411087),(1016,118208171548814),(1017,118208171557017),(1018,1058469622255935703),(1019,133605696577665),(1020,113811198828698),(1021,8560329705973458714759),(1022,544983388365709337),(1023,1089990968000602226),(1024,16175079640),(1025,4722803382616404000799),(1026,576527827814826031),(1027,102266796490815),(1028,1085497268072218825),(1029,15101264029),(1030,707150362641645626),(1031,8043618165941666365563),(1032,1008886590141939808),(1033,837749804301860922),(1034,62871669594184056575180936),(1035,15101264079),(1036,1040449725382910154),(1037,16711950543),(1038,15101190297),(1039,128654538793098),(1040,15101305032),(1041,1802413),(1042,576527829425578046),(1043,8302021240799134081227),(1044,927828394320977935),(1045,15101288602),(1046,1053969871657287846),(1047,123709756686490),(1048,1094495120404332698),(1049,1040449725315760270),(1050,123709890977992),(1051,1058469622188753101),(1052,71032730812568315580629148),(1053,136355549880529),(1055,819735405792378934),(1056,14832853192),(1057,9150593984536427307062),(1058,932341340804694166),(1059,113810125070475),(1060,113812004135051),(1061,1013409981984784438),(1062,123157382692910),(1063,133055739748507),(1064,1040455772763898022),(1065,14315123807345938333762),(1066,1080977170870689822),(1067,990912328437547147),(1068,9150675063623707443344),(1069,96217939001483),(1070,87421510426771),(1071,102815008759955),(1072,16712040629),(1074,4722911471757045719072),(1075,936862535503962271),(1077,842260551895662682),(1078,788217356300238987),(1079,8080642281020750913695),(1080,1062978718233223343),(1081,8966180598543021457582),(1082,5866749241205663326232),(1083,120410952949907),(1084,132506252452049),(1085,4501523518525920698394),(1086,8302030243598126940214),(1087,1117015863494451230),(1088,136355549806721),(1089,1117015865105063990),(1090,1013423729370587295),(1091,8855279415932480438384),(1092,8301989710653403234502),(1093,986406529451376791),(1094,1080992564033478686),(1095,1094487969752801310),(1096,1053955573106466846),(1097,1089994819714367611),(1098,1035945575864721494),(1099,927821796849270862),(1100,1089992070465740946),(1101,8486322025257252348046),(1102,7600743172038122463310),(1103,129205166882955),(1104,9150670557827942711496),(1105,1117019166458519654),(1106,495421800084398094),(1107,680106771759169623),(1108,8486340030308973068315),(1110,131957100232815),(1111,1080994218401956011),(1112,1053965469784858720),(1113,134704738697416),(1114,1080987070167130256),(1115,16443162776),(1116,391847256132993049),(1117,1040445877024571527),(1118,136351657074840),(1119,576527280542244889),(1120,69520134529876093897367686),(1121,123709622509772),(1122,1058470171138973835),(1123,16108044469),(1124,136904298930380),(1125,9150639005139001606187),(1126,8486484158686758821927),(1127,121510599188622),(1128,968387732895285383),(1129,896279553872953431),(1130,113808983597127),(1131,131949046661206),(1132,133053121708095),(1133,4722911480553876881455),(1134,7651246166),(1135,14429708351),(1136,12550840474),(1137,3947882487389488463886),(1138,990912326558498963),(1139,120409074057375),(1140,120410617782426),(1141,7896026206101245640838),(1142,1058442130840731787),(1143,136904298856652),(1144,576522881690361873),(1145,123709756670109),(1146,16711041110),(1147,8053899350),(1148,8053997654),(1149,391858252256043039),(1150,8080637788415165923467),(1151,132506252443860),(1152,120407194837134),(1153,1013430876397731993),(1154,936862532081139847),(1155,8265127720761850642528),(1156,100067236364351),(1157,128655344099466),(1158,8633913992245169733770),(1159,1802349),(1160,508960090112655377),(1161,16309256405),(1162,1802357),(1163,134156593750236),(1164,463904850170994710),(1166,132505379938511),(1167,950326599302791218),(1168,33249260347934903093248014),(1170,932356186829086879),(1171,16242229475),(1172,113810125013127),(1173,91819892392071),(1174,1117027414004408500),(1175,129207784136843),(1176,1058466322848465038),(1177,129207784169611),(1178,1085491219147604166),(1179,15705186504),(1180,1103514963975757970),(1181,1085496717511106767),(1182,70730425516595134570651674),(1183,132506923581610),(1184,1062974314817413170),(1185,1085481323139948679),(1186,10603716663),(1187,8486511180284925698087),(1188,4501523521823851372599),(1189,481928594797748241),(1190,120409073901710),(1191,71032730740478281788538960),(1192,837765199746654367),(1193,2040035),(1194,74962403921718345767469234),(1195,120410617757896),(1196,986406529451647123),(1197,131953543463056),(1198,3948013091778883608607),(1199,123709555286161),(1202,132506252378321),(1203,14765433011),(1204,87421711687819),(1205,120960507846856),(1206,279253416822431769),(1207,7933045819780329840787),(1209,8560329705973257265287),(1210,9150404799260976144438),(1211,1117016417008984216),(1212,1121529912643690701),(1213,8671005660219421343883),(1214,87421577486478),(1215,10671513742),(1216,932332544376094855),(1217,133057081671794),(1218,15101296841),(1219,16175161564),(1220,131953946173615),(1221,136905507045596),(1222,136355549880545),(1223,508960090113040416),(1224,968387730009702535),(1225,396364601467789343),(1226,576527829694013502),(1227,981899631356141706),(1228,15101288601),(1229,16711950481),(1230,517946396431925270),(1231,129207314784410),(1232,16376537323),(1233,1058466322915647686),(1234,4538335941879778246681),(1235,16376406235),(1236,950327147246575638),(1237,134706416156786),(1238,123709823754385),(1239,133052651946000),(1240,599233709255209296722970951818),(1241,8634067138824709456076),(1242,508960090381475872),(1243,8855419053355559501905),(1244,8486515704233438339277),(1245,544997684231807001),(1246,64987548258139110620332170),(1247,1080990366889271354),(1248,133053457809578),(1249,576527827814703135),(1250,4243165518152532975645),(1251,133056410091634),(1252,129207784562893),(1254,133052987965554),(1255,73753441181594520896553131),(1256,8892389113699881304268),(1257,74962329589740518540951614),(1258,8486479672687237652682),(1259,132506252443863),(1260,4908897767165208118260857576226848),(1261,16711950544),(1262,98967590518814),(1263,132506923507913),(1264,544997684231815238),(1265,16175161461),(1266,30239925461017),(1267,986402128519151755),(1268,936862535235526815),(1269,30239925461014),(1270,73147612721771263569043518),(1272,436897548205604886),(1274,8707921672962785812686),(1275,1058466322915647623),(1276,16175079639),(1277,1085491219147604103),(1278,134156191015117),(1279,7969961800084342595720),(1280,120409074057373),(1281,8892375600151817486536),(1282,1085496718383653076),(1285,599233709476592748007561740492),(1286,1040445326933483655),(1287,4538426026515031842838),(1288,16175079629),(1289,66528238903384),(1290,132506923573449),(1292,4058644027621698166801),(1293,8634058125577939419334),(1294,508950193568473105),(1295,544999334170386520),(1296,132503232151598),(1297,70376126898235),(1298,136355684114605),(1299,549501283456376894),(1300,8929291605748087439565),(1301,7489887057315329925199),(1302,8855364983771751915550),(1303,102266258841655),(1305,981886983818403975),(1306,133606502310101),(1307,1117024662808698958),(1308,132506923507916),(1309,1053968769125146726),(1310,15101239504),(1311,517964540790104090),(1312,102816283877533),(1313,98416962257043),(1314,74962293209726507833524424),(1315,517970585956311087),(1316,414381199000559645),(1317,149741855744620889021833260342896732192834),(1318,15101198536),(1319,544983389170819097),(1320,1094495670428213395),(1321,576523981604741182),(1322,70730204160225930347012234),(1323,128655075172406),(1324,1117015867454570701),(1325,10603716638),(1326,1117024664687747178),(1328,1053962171786944566),(1329,8855401009271242760281),(1330,1058466322848006215),(1331,15772385453),(1332,132506252443857),(1333,1053962723153666195),(1334,94568268824592),(1336,1117024663614005338),(1337,12081029255),(1338,1117015866715676750),(1339,8855364967280755064879),(1340,16309256373),(1341,1053955574717079606),(1342,1117015864971198593),(1343,129207784661197),(1344,111611101716619),(1345,1062978719844114637),(1347,1933405),(1348,16711909557),(1349,16309387445),(1350,132506990485703),(1352,495447091603677254),(1353,1062978719373934731),(1354,16175161437),(1356,136355885252787),(1358,995415927796752562),(1360,1117025213772890241),(1361,1089973926376145066),(1362,15839404232),(1363,1053965470590263392),(1364,1117024659587473438),(1365,1058466323519676623),(1366,1058448728716075162),(1367,120960977551507),(1368,8707921672962383143112),(1369,74962034901235487602073643),(1370,614092012594657280801826586802),(1372,8929215044004330725581),(1373,136355684122804),(1374,4722803379867624931353),(1375,120410080764051),(1377,8634058125027579117706),(1378,1040445877025063113),(1379,128657693171867),(1380,64383048328715367900954771),(1381,113812742332555),(1382,15839535317),(1384,8855419025868774957083),(1385,74961702841851407526166680),(1386,100067639132214),(1387,133603213615274),(1389,8670987648019868237962),(1390,123709823770769),(1391,576521231550341167),(1393,133603213394067),(1395,1117015867520983130),(1396,896316391606640786),(1397,7637771781922016583734),(1398,12550750355),(1399,100063209373750),(1400,8265069165717538734161),(1402,11543978038),(1403,837756402579759239),(1404,120410617741466),(1405,1085481323207401670),(1406,1103514961828012178),(1407,123709286916241),(1408,1117024664419311718),(1409,1089970077615407218),(1410,67707778714526292569571424),(1411,98416425255046),(1412,8670956116774760267930),(1413,986402131404865678),(1414,752135226322731030),(1415,788210208669253766),(1416,8634085135073625366571),(1417,118208171458695),(1418,1058466873409249419),(1419,968361341193633816),(1422,1058470171944542378),(1423,120410080534685),(1424,9150233649832362909775),(1425,963870386017198219),(1426,1089992620221554834),(1428,67705712652168439335567456),(1429,123709555335325),(1430,8043496572600890507354),(1431,837769598330044479),(1432,1040445877024710791),(1433,1013431426153570446),(1434,123708950847630),(1435,71032878246906568029356166),(1436,123314123386407213708361757),(1437,123708816728212),(1438,96217938968711),(1439,96217938993287),(1440,1008902534402867233),(1441,123709890961623),(1442,981886985562701887),(1443,120407194804371),(1444,1008923974476701785),(1445,12214329375),(1446,102266662387770),(1447,12550856874),(1448,8080646800015084404883),(1449,1085490666103046177),(1450,14361845782),(1451,995415378779332754),(1452,7969898747490334834823),(1453,1117015867252736089),(1454,129207784399021),(1455,129207784300717),(1456,133052450938994),(1457,12550840490),(1458,1080977169931051089),(1459,8264857502583775559738),(1460,6420169582762187407393),(1461,120406858768467),(1462,9150566928848098377817),(1465,102266325909520),(1467,8486322008206566809616),(1468,118208171581587),(1469,1085491220020134100),(1470,1089973926375932050),(1471,9150593937252192878680),(1472,770158971150786574),(1473,62265509529859518357692458),(1474,1058470170803527855),(1475,133056410042454),(1476,102814673133707),(1479,1058466322915647630),(1481,8486430085806564032559),(1482,9150422813659485626426),(1483,16712098028),(1484,1080981022584717456),(1486,436899197137412125),(1487,8634085150470546735193),(1488,8929233021562488823895),(1489,990886486558802064),(1490,132506252288153),(1491,132503232036894),(1492,136900741677086),(1493,127004197142558),(1494,136904902541418),(1495,3800466176732373311510),(1497,109411071762566),(1499,8855364996965891448886),(1500,100067638911030),(1501,123709756252314),(1502,1013430877001801935),(1503,123709488234700),(1505,1013426478418084012),(1506,1089988770051088470),(1507,707149814161399948),(1508,58827831894030),(1509,517963990832963606),(1510,87421443252359),(1511,932341339932188702),(1512,544988887132012576),(1514,66528037634136),(1515,4722803382617142657056),(1516,123709756620947),(1517,66528037625944),(1518,132503433478190),(1519,1058466322848104590),(1520,69520835398016121264390166),(1521,680096875953184838),(1523,8929264529717450252377),(1524,837748703783444496),(1525,3800425643785434161174),(1527,8707921672960638042284),(1528,114363102224523),(1530,837753101829955608),(1531,1058466322848489614),(1532,9150675058121249792105),(1533,12081029262),(1534,100065759191064),(1535,549505682375450686),(1536,98967590469656),(1537,128654941454442),(1538,12081004715),(1539,7600869300869060968526),(1540,113261778665550),(1541,8486430115490425069607),(1542,2373289537630070148210128476233734),(1543,128658296397871),(1544,12483674158),(1545,981870484633411611),(1546,73148276782031671162241056),(1547,4243237584543737667631),(1548,495421800084398097),(1549,102266795712559),(1550,56221692214629156801404975),(1551,4243188036150669549590),(1552,8929151952371149299727),(1553,128655343706227),(1554,963853886832238615),(1555,74962256289213462839754830),(1556,123157383315552),(1557,47153494062834282639663137),(1558,702645114417979425),(1559,8117486221324723585168),(1560,711654509138894875),(1561,4243161012903638130713),(1562,1053962169773678616),(1563,98967590404112),(1564,133051175805042),(1565,126455918198886),(1567,4058747597217444651025),(1568,9150620988537844391975),(1569,4169428079254035374094),(1570,1094476967924981783),(1571,87421510344839),(1572,8265069139324829949967),(1573,43433863725087),(1574,2596420805395865422849153186390041),(1575,517961789863288863),(1576,1085496718383546575),(1577,113261912113215),(1578,9150688561780017922200),(1579,463918595744325646),(1581,74962330049162661013184601),(1582,3246946730140288335879),(1583,8006404891980710993951),(1586,12550660253),(1587,1058470171944280203),(1588,87421711753363),(1589,3204900521145651247840973782507545),(1590,1058466873409659027),(1591,70729798237268071574225031),(1592,8892389113150192607367),(1593,9150666024537742835856),(1594,1085496716705767594),(1595,450653699798844146766347419679),(1596,123709555335313),(1597,508932599234945041),(1598,932341341542989959),(1599,8117486226273532616848),(1600,1008919573678522415),(1603,4501419935183594053661),(1604,1013429227197423769),(1605,576522881958805583),(1606,126457662529583),(1608,12215238719),(1609,1013430876934668495),(1610,9150593984536695742522),(1611,1053968771004096598),(1612,16644980972),(1613,136905372737756),(1614,16712098012),(1615,1802421),(1616,136905439412338),(1617,136904298856605),(1618,133056612221051),(1619,4243161012903638130719),(1620,8929151952371149709393),(1621,1067439980554870814),(1622,1067476268666970208),(1623,1089999766509543502),(1624,1053962173397557326),(1625,131955220668463),(1626,20273059687673372149474858573051977754),(1627,86869069840414),(1628,8043744286519219970071),(1629,8929282580404407533741),(1630,981871590655615111),(1631,16443138220),(1632,6863008500583537827867),(1633,1089984372004577358),(1634,6346369091270420471839),(1635,136905507037357),(1636,977344347165614102),(1637,8264983604474263158880),(1638,62265546463902608049389646),(1639,1089999763288317982),(1640,131957301559440),(1641,98967590502428),(1642,131953476337776),(1643,1474731),(1644,6862891410292029530143),(1645,1053944579467083899),(1646,133056611958907),(1647,1035947773545898086),(1648,128650914431082),(1649,4464575989931483717654),(1650,1117021362931589240),(1651,1053944577990287390),(1652,7600896314764337471503),(1653,134156526633141),(1654,1117021365079072888),(1655,1089973374606598168),(1656,1053944579600900150),(1657,8855491099955487432747),(1658,63225878470678),(1659,1089973375009251358),(1660,981886983952359454),(1661,1008893188419747873),(1662,133606770819253),(1663,133050638680176),(1664,133055538217083),(1665,981886983549706264),(1667,1089990966792642584),(1668,981886985562972214),(1669,119858848432218),(1670,810731502320230431),(1671,711654513232846881),(1672,8855473044873370263623),(1673,8855504637148823773362),(1674,9150422813660022513722),(1675,12550832300),(1676,4464630033127280664598),(1678,1053944577587634200),(1679,7600761203479598972961),(1680,8855139800492855271457),(1682,9187491979034602586227),(1683,71032730817082911062605962),(1684,131953677680751),(1685,981897980947685454),(1686,1080992565912625264),(1687,8892389113697733558444),(1688,981886983012835344),(1689,8670987639219748421766),(1690,7895909108658951888924),(1691,120407194738827),(1692,3800421136337515962385),(1693,16242319533),(1694,47153715432770366409023521),(1695,15906275499),(1697,6862873421734660751393),(1698,8486466127797655748697),(1699,614090803336724210853124178064),(1700,9150548933144977547322),(1701,508940845907755022),(1702,7600842272124739649670),(1703,16173744174),(1704,8043492068451037167649),(1705,8855148809893817745441),(1706,73148314112430563477078228),(1707,123709018439833),(1708,1085491220020142233),(1709,132506252443801),(1710,116004383023174),(1711,995415378242396298),(1713,1089999768120082543),(1714,73148129640476875603099762),(1715,1080990366487117935),(1716,8264843959342521901081),(1717,8707921663066442907823),(1719,128658297176175),(1720,1080990369439408224),(1721,9150593984536293769305),(1722,1089973376486047867),(1723,1035930177131929702),(1724,1089997566144110694),(1725,1089994267609227360),(1726,1080966173405634672),(1727,1090003063702249584),(1728,9150666047630171045977),(1729,1116994970424639603),(1731,1058469622188753103),(1732,15705276625),(1733,15705317533),(1734,842272098110193806),(1735,1117024664419237999),(1736,4759620302422661128209),(1737,1089990970416521294),(1738,927843786075037774),(1739,120410617389210),(1740,1080983769819603056),(1741,38689795628728538640941087),(1742,1085496717980688523),(1743,74962330125735402235445422),(1744,109407313256470),(1745,9150670554527864299720),(1746,1089999768120156262),(1747,8486466158036507517062),(1748,8633913976300372017275),(1749,136905037275306),(1750,1013430876934627529),(1751,116004383023126),(1752,116004315774998),(1753,599234011486632664189098901639),(1754,7637740263871517638790),(1755,765703205648056366),(1756,66499000698525289649135630),(1758,644071377401937999),(1759,70921654452238),(1760,995365892903272480),(1761,1085497267669663961),(1762,73148276741502573050716192),(1763,133056410042422),(1764,133052987957362),(1765,941322697374892064),(1766,8928940284290255675506),(1767,576527830096527407),(1768,15101198493),(1770,136904298946741)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2539506 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32943ff81d91809 0xd7c2b9483d9a02 0xd34036808d02aa 0x1efc1a983591b26) (w 0x151c110838b0a1a 0x7642e183af0ef2 0x32943ff81df0032 0x1e420aac5e91a02)) (q (w 0x76441e81550eb6 0x329468087ff03be 0x124468041558082 0x2d3c4e0435f994a) (w 0x92c66b838b9a02 0x642f28200875f 0x71c03685e906be 0xebe1d78d01050a))) (q (q (w 0x1132248c059132d 0x193a20bc417083a 0x2cb40bd441d83c6 0x10741d781550b8e) (w 0xf322e1cd01194a 0x157c45f464f8bba 0x250c55847bf8bba 0x268428883cf1abe)) (q (w 0x1ffe20e851f0bb6 0x2b3449384db1409 0x1ffe28f87ff107b 0x22dc40b88cf0bb1) (w 0xd42131c17b04c6 0x98457485d70a1a 0x97c4e0817b116e 0x17746c982630eca)))) (q (q (q (w 0x17a41af8019194a 0x171c68085c3075e 0x11f41c2425f82aa 0x6ec2ec80b5082a) (w 0x9444ad801f0a4a 0x335c435875b085e 0xd7c0ec817b02f2 0x3194652841d075e)) (q (w 0xcbc68081550b8e 0x127a12fc38b04be 0x98e2ee818716da 0x12bc17581bb0169) (w 0x1054410847710b2 0x176422582630eca 0x1d6c217825104de 0x1fac683855d19ae))) (q (q (w 0xebc1af81550b8e 0x7640f1825f0ae6 0x5561c58ca51a02 0x1b820ddc0390169) (w 0x2dac1ee425f8422 0x5540134263893e 0xe16531877686bf 0xe2e5b28af10eed)) (q (w 0x1d921d7cb690de9 0x17d4391441d8b9e 0x29d22aec8cb1566 0xb5c2a545738bc2) (w 0x251401345c385a6 0x16c2df486382de 0x5ec061802d161e 0x249404e82530ff2))))) (q (q (q (q (w 0x94c141486994b6 0x17401588129157 0x27408087f902f6 0x1fe463f815a9197) (w 0x17c485830305fa 0x2fec10788cb041a 0x1fe2465c213013a 0x232c467c09d12fa)) (q (w 0x10ec21987209197 0x232c22587f90246 0x22ac08082ef0bd2 0x314a434ca5b10d2) (w 0x1baa434c86904a6 0x94c14a88690506 0xd5c3ab46eb8202 0x146d343578dd6))) (q (q (w 0x1e7449b834c8dd7 0x176c19088ae869b 0x934143834d158e 0x83c0ef839717f6) (w 0xf345a583568643 0x21a601383578bc6 0xc761a8831d069d 0x992455c5890095)) (q (w 0x864465ccd50be6 0x564304490b84ce 0x220440e846f08c2 0x16942d58a251046) (w 0x182413382648c13 0x234c50d46098be6 0x11cc230815914e2 0xf8c512882308de)))) (q (q (q (w 0x1e4440e86830802 0x169430487930ebe 0xf3451b88810b56 0x17d433243cd8b3e) (w 0x99c53e43e38cb6 0x1b4c304c5e10436 0x208248dc3cd0bc2 0x205c36084ad0f5e)) (q (w 0xf3448d87af86e6 0x86c1338c089237 0xa4a1e6c91b079a 0x23c1a742938b4a) (w 0x248e3d78c089237 0x11844648dad1415 0x179445249438556 0x258e2348ab892c3))) (q (q (w 0x2a8a4b8c32f0799 0x934551497d8352 0x265e4be85d9051e 0x337469d875b1305) (w 0xff460a49cb842a 0x1de24f7c7790082 0x112c2308c1507fa 0x281e0a8862c93e7)) (q (w 0xa942ed88af132d 0x32944f989c69413 0x272c66e8a090f1a 0x369446e81fb0082) (w 0x25861298961036a 0xafc4f9c7c1069d 0x1fc0388caf0cc6 0x2586153896100da)))))) (q (q (q (q (q (w 0x17642ed8afd1a25 0x25f42974a09854a 0x23d464c48af915e 0x33744e582a5115e) (w 0x17746cd4a1784a6 0xd4456382869463 0x28c4657809b057e 0x1de402087910896)) (q (w 0x285c1eb82a71286 0x22bc4308241194a 0xa942f489610032 0x94c0038cdd1396) (w 0xa9412988af0bb6 0x27ba4a1ccdd1396 0x1e54504844b08c2 0x32941298a171286))) (q (q (w 0x1c4e5878d19ba 0x250c32787169287 0x2642d589b09287 0x1c002810502fa) (w 0x6a41204105829a 0x1c002828703d2 0x21bc19089b082fb 0x414144817d012e)) (q (w 0x32944a186bd029a 0x1c00289cb19ba 0x5f645785da820b 0x329408288411396) (w 0x28a42ed432199ba 0x3294082884110df 0x21044e58cdd02fa 0x265a4a1cca5020a)))) (q (q (q (w 0xc842ed852d03d2 0x33740828841000a 0xbec1a84321994a 0x2ca296c09b058e) (w 0x1c7c28d87790b3a 0x14b465785a70bb6 0x41442089cb0f22 0x5f41908943194a)) (q (w 0x41442089cb19ba 0x5f64b880b3994a 0x210443785ab0165 0x2262059cca5020a) (w 0x1c15589b3073a 0x5f465281051082 0x53c50340b38166 0xa240fd881e820b))) (q (q (w 0x329466e80b3020a 0x174c060877882fb 0x75c222839708c2 0xa1c0be800b00be) (w 0x4144e585dd0512 0x3066528cdd0166 0x641448677050d 0x17a405981050182)) (q (w 0x2ce4e58cdd194a 0x306153839d15f1 0x5f62f282b3067d 0x1b041e5845d1aa9) (w 0x2244f941d78956 0x335c5514321857e 0x193c2ec8251067f 0xd345b243cb99ba))))) (q (q (q (q (w 0xa3c10a82090426 0x112c401843b050a 0x33740a68ccf0306 0x11b434e84610eea) (w 0x2cc2e28ca50796 0x23840d4824b0bba 0x3374327833f19ba 0x194c2e6865e8167)) (q (w 0xf2e2d280b2869b 0x162c1d0840912a9 0x26144b587d30166 0x14b63e984610956) (w 0x12ac29689791191 0x14b63e980b308c2 0x36a22c5c5990165 0x1a722e9cbcd1a6e))) (q (q (w 0x174a327c6910b9a 0x34742e9c7d3168e 0x339c0c7834d031a 0x11b46c4486f8306) (w 0x2a9c3e9886f0c9e 0x86466d48998a5a 0x11b405985d90b1a 0x250e437864f0fa6)) (q (w 0x4e45d1811d02ed 0xd340c48ce71046 0x21bc327846d1286 0x94413a49438fa6) (w 0x11b44a185d9193a 0x1f4c059886f0c9e 0x193c3608aa68c9f 0x193e1e587d31132)))) (q (q (q (w 0x207c66b82151311 0x193c142828700b6 0x2f3469b863e8c9f 0x11a41fc486f968e) (w 0x8ee14a823a87f3 0x238a202c5f70809 0xca451448998202 0x238e2e784348653)) (q (w 0x8024a1cbeb06ad 0xa6410249618532 0x24862a0892092d7 0x42214bc29704b1) (w 0xa643d041098202 0x1d6e0d4875a8533 0x236a4b8c1871899 0x5bc63548db8be6))) (q (q (w 0xc86153832092f3 0x36e233bc1df0ced 0xa5449049979082 0x25e60c389789243) (w 0x1f8a22ec4a708b9 0x168c05644a78352 0x26c613680088fc7 0x1e0a4e5c07f0031)) (q (w 0x168405949ef8b42 0x281e2ee85b493e7 0x1da24f7c9ef0165 0xacc4f785cb0b42) (w 0xf7c1568a551962 0x5242cc8ced0802 0x53453080ed0166 0x172c31f49ef8796))))))) (q (q (q (q (q (q (w 0x5344f78c349413 0xbb44aa49ef850e 0x33b420083dd071e 0x17740f481f3172e) (w 0x3b44f783d70166 0x52461a83cb14c2 0xbb64738287050a 0x2cfc0a28a0910d5)) (q (w 0x27be0ee82ed02ee 0x3d459680f91411 0x239c17681dd13de 0x7c414741dd850a) (w 0x5da0eec28503ba 0x173438d42ed8272 0x44c67849ef8e7a 0x2552089c3cb03ba))) (q (q (w 0xf5c0598ce50cae 0x44c2cc838f07fe 0x336a089c1dd0166 0x129469643ff84da) (w 0xffc411821b0896 0xd342c58ce507fa 0x193c0898d1d0ba6 0x14b4360411383ba)) (q (w 0x1f4c0898aa707ff 0xffc3e9411383ba 0x244410c834c83bb 0xffe69688c719b6) (w 0x87c00c8c3f0699 0x33941fe83ff042a 0x17a42d085991476 0x77455380b30bca)))) (q (q (q (w 0x193c1e58cf119ce 0x85467541138226 0x7c466b828f0b1a 0x44e0598113050a) (w 0xa1c2ec84bd0805 0x1c544c7870c83bb 0x129626682b887ff 0x12f635c85cb0d65)) (q (w 0x13362ed852b051d 0x1f8a296c26d19ad 0xf2e05983cb0226 0x172e36986091101) (w 0x19822e9cb210385 0x26ca304c6650be6 0x23fc1bc83c11472 0xe5420d464f8d82))) (q (q (w 0x1f8e10f890a8caf 0x2f7403a8267186d 0x23fe10d87e3079a 0x99c00c820f1195) (w 0x1f8c47f860900ea 0x1f8e36983cd0bc6 0x2d3469781091805 0x1f8c13386a51a2e)) (q (w 0xf341498bdd03f6 0xa4e02783d084cf 0x208c23785970095 0x1a8c2f9869e87a3) (w 0x1cac2f9872e8d47 0x16ac62b876291ff 0x242c2e985a91602 0xf343f185cb0926))))) (q (q (q (q (w 0x1b4c2f986d304ce 0x16ac62b875e8ec7 0x1f8c2d48b010ec6 0x172c249890b0ba6) (w 0x99e13386d3079a 0x1d462143cd8b3e 0x1b4e62b86b68b97 0x1d8e6878d690cf5)) (q (w 0x1c723f1c9670dc1 0x242e35787470262 0x1aea4d9c07f12c1 0x282635f86691376) (w 0x27fa403c3cd100d 0x71c4b049ff8816 0x28a662486b4942f 0x832518c5a302a9))) (q (q (w 0x2c9422446e38dc6 0x9b420f4a3b888a 0x144469f851894ab 0x298629e85f094bf) (w 0x2142537c8d3069d 0x1d42103c50f040e 0x6d46db4a759a22 0x172438b4a85835a)) (q (w 0x16e401e4a8f8e06 0xf6059815508da 0x2cc0aa846901f5 0x6341368cee81f7) (w 0xf402085c90d22 0x9c44d28cee8b73 0x2f142c985d90896 0x35ea2dcc5b90b3a)))) (q (q (q (w 0x16e60aa85b91baa 0x35e45e28a2b14bd 0x330c2cd89530b3a 0x176c2308d7b1afe) (w 0x2cc2dc8d750a4e 0x123c69349a582aa 0x35d40ed81d5134a 0x36ac0aa80b30b72)) (q (w 0x16e40598d750a4e 0x1e6c50141d58bc2 0xf3405641db8792 0x123e2f285fc8793) (w 0x7522dcc3590e55 0x315c3c241d58b32 0x173c3b845fd8ea2 0x203a4d2c1d50e5e))) (q (q (w 0x280e0068009001e 0x9d2515c1431775 0x2cc0134a5f879a 0x2a6e52d8824952f) (w 0x11dc40589851165 0xe5452486aa9167 0x1da4643869a953f 0x1aea558c5e50d6e)) (q (w 0x2ac65588533061e 0xc3e2f28477061d 0x1e4c3c8840114dd 0xb2a537c59f0b4a) (w 0x1a02165c03f0c56 0x1a0c29c88210c56 0x303c6a7462b8cfe 0x208416f8ab38fca)))))) (q (q (q (q (q (w 0x17b423082cb06e6 0x77c3954ab787ae 0x29bc21985bf0256 0x1aec1a08347057e) (w 0x208434f876d061e 0x2adc3ea87990f3e 0x179423084770896 0x20743cc42bf85de)) (q (w 0xc3c3d782ca861f 0x11841eb82bf0c56 0xb7c3f28c96857f 0xb2e1b988210576) (w 0x22544e885a3124d 0x151c15f82cb007e 0x205a01fc46108e6 0xafe3cc882105ba))) (q (q (w 0x354559403f807e 0xdcc4fd82cb07ae 0xfe15f803f0bda 0xfc6b7851f0f91) (w 0x32346a7403f857e 0xafe3d780d58bda 0x118423b844b1561 0xbbc3cf89e90bca)) (q (w 0xfc410836d0692 0x192201fc2bf0f32 0x60466942bf903a 0x9b44ee8c370597) (w 0x11dc1098649041e 0x168c51283d085bb 0x315c32a42df8352 0x315c34d430f8cba)))) (q (q (q (w 0xd040c086d28683 0x1a4c0c086ae8683 0xd06414830f0682 0x12ba191c4ed0645) (w 0xb7c02b834106a6 0x64110861104e6 0x192415f83cd1212 0xb7616e847308ee)) (q (w 0x1ca21a0c0051585 0x175a219c72b0a62 0x29a315c1f70b7a 0x7dc0d480a78b46) (w 0x1b4e315882308de 0x49e0938c310d21 0x1f2610c821b0c11 0x49e60981270e41))) (q (q (w 0xf340d4862b04e9 0x242632b8b4c912b 0x73a4f4cc571601 0x330438549fb922a) (w 0x2ac665e828894df 0x1802559c3cd0505 0xdc06c82b90c06 0x46408d83bd048a)) (q (w 0x31742008a4f0176 0xde20080e913ca 0xf2a06cc2a309a5 0x244a122c0b30466) (w 0x112c20242a388f2 0x148c01783408573 0x28e21a0c09d041a 0xb8c15543bd87f2))))) (q (q (q (q (w 0x12fc28c42e39556 0x10162a087a287f3 0x20d2300c3fd07b9 0x2a0c4e846038d2a) (w 0xc1c21046958a3e 0x179e2f387e49227 0x24023f2c4070945 0x1eea4e8c139188e)) (q (w 0x2f7c1d08af708ce 0xff45e84a83854e 0x2ade1e081209557 0x13dc27c82e90fdd) (w 0x3ae0758cc889ef 0x2ada27cc0251209 0x10743914905878e 0x173458e863e883b))) (q (q (w 0x203e40781a11026 0x2ade1838bf10a29 0x2ae606380c30da1 0x2302560c5f519c1) (w 0x1912460c005012a 0xab447d4ac3855a 0x2b3e2e78696958f 0x13e256cc3fd17b5)) (q (w 0x32242554ae186ee 0x6440084ae5895a 0x2bc60818107162e 0x792579c1c704fd) (w 0xbf4290863b1ad6 0x108a17ec36918ea 0x28bc3ab442386a6 0x2be61078b4c8c77)))) (q (q (q (w 0xfa610a83e90e55 0x1ba4a1c0ed1285 0x22e433d40338066 0x18541cd406f8e1a) (w 0x9b465d4247848e 0x2a721cdc3cd16c2 0x175c4c38abb049a 0x1856059851f02aa)) (q (w 0xc2430a821503c9 0x289428f893f0a22 0x12fc2ce80b302aa 0x41c0a4862c83cb) (w 0x248230ac17b02f2 0x1b41e687170c3a 0x2d8a30ec0970dfe 0x237430e82410502))) (q (q (w 0xf340bb81490c5a 0xa063e8861507ae 0x5c40128b890c59 0xa063e886150502) (w 0x208420a8dcd0375 0x18b43ff85d912b6 0x1ac12881df028a 0xa046e4826f12ee)) (q (w 0x7c40a48c650736 0x18b2035c3cd1382 0x23620ddc0970122 0xf3438b4281879a) (w 0x187614080268c2b 0x1ffe05986d102a9 0x23661e6824b0481 0x236646c81451485)))))))) (q (q (q (q (q (q (q (w 0xa2414cc1c70531 0x79401349778a6e 0x25dc4c18790953b 0x236435e86ff0cc6) (w 0x95a4bbc2310192 0x1a124c1c0e90502 0x1c5c4bb8c3913ca 0x236435e8223079a)) (q (w 0xf344c1871692ef 0x2c5e2a088dc9307 0x88c13689830d09 0x25dc12088d90d7a) (w 0xe6c05948d9879a 0xa0429b85f3004e 0x1faa1cdc6ff0f2a 0x2c5c54e49779a76))) (q (q (w 0x1e424c1c2810ec2 0xe6e139839b12ee 0x91a452c5371149 0x293c45f80bb0776) (w 0x1e544f285a70ec2 0x22940da87870b36 0xa0401381550852 0x14dc34283cd0e2e)) (q (w 0x373c4738154848f 0x91c35e88d90502 0x1872123c6ff0736 0x22963c886ff0a6e) (w 0xa12123c2470f21 0x17cc3ca89778e8a 0x91e3c888d9048e 0x29060c68a410d41)))) (q (q (q (w 0x55254ec1550c39 0xfdc30e806d129a 0x208c21e494d8a6e 0x1ac40f4b198896) (w 0x5240a688d9050a 0x1e444a6877902f2 0x1ae123806d0dfe 0x22924a6c24f02c9)) (q (w 0x206c3bc48a582aa 0x2c6e2f983f70f2a 0x4142ec83211081 0x229414382191356) (w 0x198c3c888d91636 0x1af403f875300e2 0x1ae37f824700d6 0x1de458b8ba1093d))) (q (q (w 0x1bfc1cd81550c3a 0x1ebc03542479632 0x91c52086468643 0x236410f83210ef2) (w 0x58c035839b0d0a 0x58e37f828102aa 0x2e843b081e51009 0x261c3e241e58502)) (q (w 0x112c14282871a76 0x1ac3bc81e5093e 0x1bfc46c839b0082 0x91e10f806a83cb) (w 0x239c14282990d79 0x150c0b188d90dfe 0x1bfc3a982470cc6 0xa6646c8286848f))))) (q (q (q (q (w 0xa0405987590f19 0x1ac63882468643 0xa640b18321020a 0xd4c4ec42478dfe) (w 0x7943a989f71306 0x5fc19082470ef2 0xa640a681050d7a 0x1bfc0b18a010d42)) (q (w 0x1ac1cd868511b2 0xa3c51c880082c7 0xfdc3bc8d3b1422 0x1ae46c806b02c6) (w 0x58e1fb87af0ef1 0x1414246851b150d 0x7963b782f30d42 0x91e10d84770879))) (q (q (w 0x91c0b181e50ea5 0x58e39683f70ef2 0x1e3428f883d1b3d 0x1de437f85e102c6) (w 0x2fba0b1c06b07ee 0x1ac2cd89270c56 0x7942938ca083cb 0x1d4c610810883cb)) (q (w 0x9bc4e68b1b0432 0x17cc3ca81e50f1a 0x1cb437f81630f22 0x13f4190410980d6) (w 0x796140880482c7 0x136c2ac836f1549 0x17846cf82478a3e 0x15043c687910f0e)))) (q (q (q (w 0x1ac37f853d0a6e 0x55414cc281004e 0x2c4a179c7530212 0x2014179439b8132) (w 0xa040aa81090dfe 0xfdc0f286fe8213 0x1e541fb87e483cb 0x2d82179c32f1952)) (q (w 0x10f605981d5144a 0x12362038041131d 0x10f434282f319fe 0x1040f281d50f2a) (w 0x20d46ad41e580d6 0x75c4d342f3974a 0x23244e9443d9126 0x193c22e83290f22))) (q (q (w 0x75c36084ab0baa 0x10f42a1828108c2 0x42419781e50ef2 0x20d20f2c6ff00d6) (w 0x72e64d845f0396 0xca60388bc90f19 0x1ea458e84e1124d 0xdcc6388935171e)) (q (w 0x65c4f5445d8606 0x1d0429b8c7b0406 0x3a414080710efe 0x14166e589a2832f) (w 0x12fc27087951692 0xfdc020892712a6 0x89469345598ef2 0x1e4422e85590bab)))))) (q (q (q (q (q (w 0x1bfc0b78329032e 0x1ac39683cd0e2e 0x45c08481e50ea6 0x2ae40bb40a38146) (w 0x2643168197828e 0x12fc27088fd1262 0x1d4c03585d5124e 0xca608b810903ca)) (q (w 0x58e3c68b1b02c5 0x1de422ec3f70c39 0x1ebc059878d0a7a 0x7943a981630f22) (w 0x1bfc05186bd0652 0x1de42308adc8147 0x13844d1416387ee 0x17542ac892706ea))) (q (q (w 0x28c33181630642 0x42403586ff022e 0x1d4a051c1e50ea6 0x14120b1c1e50532) (w 0x12fc270877918b6 0x7542ea881d124e 0x10403581630166 0x1a1408481e50ea6)) (q (w 0x20743bc406b8146 0x28c342806b07ee 0x3592035c1e50ea6 0x10fa051c30313ee) (w 0x42619d82ef1b82 0x1dfc3a084570ba1 0x55421480b309fa 0x1ac1078b6082c7)))) (q (q (q (w 0xa66109806a83cb 0x219c4c68dc50ea5 0x142c286885109d2 0x41c01585ad041a) (w 0x1ac0dd862d15d2 0xc861e680410f22 0xca63a986f91915 0x112c0358321119e)) (q (w 0x1e443ca85f30a36 0x5ec04e83288643 0x146c3ca85f30642 0x27342ec85d704de) (w 0x1ac1e6820f116e 0xa660f282990f22 0x161c42d85bb125d 0x21b214cc06b0532))) (q (q (w 0x169c2718b23125e 0x161c00283cd0a46 0x1e52190c09103c2 0x2142194c1d5091a) (w 0x122c45d83510a1e 0xb2604d82c9037a 0x177c0208be70945 0x14cc3c3859b0f2a)) (q (w 0xff42db448b8f22 0x23c1a782c50ec2 0xd4c1b285490cc6 0x14d43a985df0916) (w 0x14cc3c3859b0f2a 0x1812245c06b0f22 0x46c12c8639002a 0x13bc12483bb0b0a))))) (q (q (q (q (w 0x264c1ef85b70b6a 0x1ac0fd82810802 0x1af438b80f30082 0x5440e8684802b) (w 0x122c3bc85a911ba 0x1d4c3c3859b0f2a 0x1e442ef85350a66 0x10427a42498532)) (q (w 0x2b0c1a743bb8ef2 0xd4c1b28663011e 0x20743bc8be70776 0xeee035859b0f2a) (w 0x1de4013899902a9 0xa041dd87530756 0x166c3ca85f30082 0xa6435e87911b8e))) (q (q (w 0x1872124cb870492 0x5446e43bb8be6 0x92434285f3079a 0x1e44264859b0f2a) (w 0x85c3c840158532 0xac01287c68493 0x1236059861c8533 0x48c0958bdf0edd)) (q (w 0x13d610a806a89df 0x17c2282c5950bb1 0x2cc2c987950be6 0x13d43c8878d0a62) (w 0x33ac035820f139a 0x13d4035820f139a 0xd941fb854e8a93 0x146c4d784f50f22)))) (q (q (q (w 0x24422acc06b0bb6 0x1564299878717ce 0x27342ec85930f2a 0x26bc27a8791041e) (w 0x14cc2a8455980d6 0x15622c2c78717f2 0x13d43c887790572 0x324a15cc06b135e)) (q (w 0x224c4d382e30b2a 0x9dc13e815501f6 0x17c421e815484fb 0x17cc13e87530a6a) (w 0x9dc2cd80150f2a 0x27342a484f50f22 0x5615c806b041e 0x17c413ec1d50b09))) (q (q (w 0x1e443c3853304ee 0x17cc13787948ab3 0x13d43c886f90ab2 0x1ac10789cd0426) (w 0x2c6c3c84559802a 0x9f41a980a28b0b 0x249c46281551126 0x15642c285f100d6)) (q (w 0xae400a87870a66 0x13d43c882770a92 0x32a41ac8248802b 0x2c0a051c32f00d6) (w 0x1ac05981df15da 0xc540b1424988ba 0x32a419d84a107f6 0x1b8c03686630ea6))))))) (q (q (q (q (q (q (w 0x96c0d687c7010e 0x924117871701e6 0x2bb413b83f70502 0x1af41428223020a) (w 0x50c35081df0d8e 0x55403580b309e2 0xb540b1408788ba 0x128450c864308b2)) (q (w 0x1b1c35e827707ee 0x13c40a186a103be 0x11740aa806b0166 0x26bc03540a38146) (w 0xb1c04d835082c7 0x28c0b1422f8606 0x21c3b0822f0ea6 0x2cc03584f1020a))) (q (q (w 0x1a12043c45d02aa 0x13d43c8832903ca 0x26ba051c45d010e 0x147c5f387911222) (w 0x71c28c8515124e 0x1ac0208125002a 0x1e5401e86a10e5a 0x2cc181808703aa)) (q (w 0x1174051875302aa 0x71c0178c7c820b 0x52c0a380150c5a 0x2744928bdf09de) (w 0x1d4c18181050d7a 0x1cb401e86a10146 0x11740598155010e 0x146200ac04100d6)))) (q (q (q (w 0x1e42043c92509ca 0x13d424540a3842a 0x23542514015802a 0x132446e410587be) (w 0xd3c103820c82c7 0xa5c15681ad06a2 0xf5c47586bd0f9e 0x58c40e868501da)) (q (w 0x543bc85a90e2e 0x34406741e580d6 0x464111838f02ae 0xdc36d8a4f02be) (w 0x1af408787cf0c5a 0x23c04e80950cc6 0x1a1420080ed03ca 0xf5c2648041103a))) (q (q (w 0x1de42d4871702c6 0xcbc214806b002a 0x166c3ca806b0592 0x1cb414085cf13da) (w 0x1e442cd87950be6 0x14d421e80268083 0x1e542f982810ea6 0x892068c0150ef2)) (q (w 0xc0c5ec862d0932 0x1043b780d10592 0x543bc806b0b36 0x2bb431640418f22) (w 0x2e14270842101a3 0x34208cc06b03be 0x77c1648119060e 0x357a068c06b0082))))) (q (q (q (q (w 0x1741268967134e 0x77c27882851546 0x543bc85a900d6 0x2ac2068c0d10082) (w 0x6ec31689a708ee 0x2bb402a824d12ce 0x77c27882851546 0x1f1c00a877900d6)) (q (w 0x16a40688b8509c6 0x10627a804100d6 0xa0401385f3138d 0x8543c885310166) (w 0x106020878d00d6 0x2932068c629076d 0x46600a8779126e 0x1e1c3b786cd11f1))) (q (q (w 0x17cc05141638082 0x1de403589db0f2a 0x11840b140a3802a 0x1e443a985f3130a) (w 0x28c1a9837d06da 0x1de43c68119091a 0x1d1456d40a3802a 0x1af4190898508c2)) (q (w 0x23d413982b31b22 0x249c3c385f30f2a 0x1e441a9806b0082 0x198c1b6875306fa) (w 0x46600a877906fe 0x261408c84611539 0x46605180150ef2 0x1e5425783f517b5)))) (q (q (q (w 0x46427a879111de 0x1e1c00a8779054a 0x13d43c841198082 0x1fd42d641638776) (w 0x1de40aa88350082 0x94c2d78163002a 0x27320b1c1190146 0x1ac5af88211512)) (q (w 0x4640518041124e 0x543bc81630f2a 0x1e4401f898680d7 0x1de40358d630a66) (w 0x18540208787002a 0x1061498178802b 0x21a2035c0d30ce9 0x1a0c2f986810a72))) (q (q (w 0x103c34386750bd6 0x209c1d240a38cfe 0x103441080a31462 0x243c2e140a38cea) (w 0x160406c89e11042 0x19f42f984ed143e 0xc4c20683f507ae 0x5420786871186)) (q (w 0x5425a8da30d06 0x103433f85390146 0x1a0433a88c3081e 0x168c00a40a38b4e) (w 0x56403580a281a7 0x1132035c4090cea 0x19c2051c409081a 0x9c06cc1011566)))))) (q (q (q (q (q (w 0x1a0c2f9806b0a76 0x168c059840f0d0e 0x2262035c0a30d02 0x169c24e40a3836a) (w 0x10240358965081e 0x9a08cc80100d7 0x262420a416399de 0x12ac257889504ea)) (q (w 0x16741e6811900d6 0x14cc2d1816280d7 0x1ac06c85a70cfe 0x1a1c08c86830be6) (w 0xed4212406b8b3a 0x5206cc51f13be 0x2de433541198b42 0x520b1c9690a9a))) (q (q (w 0x11b40b541bb8b32 0x1a1c2f0868282d7 0x34320f2c5f50bee 0x19a423685d904a2) (w 0x5aa0b1c67b02c6 0x240409c866b009e 0x58c20f89d110ee 0x153443b866a82c7)) (q (w 0x58c6878c2d1a6e 0x17d453041638cf6 0x226c34386810cda 0x169c25f859d125e) (w 0x16c0bd83cd0cf6 0x2040bc81490ce2 0x2040bc81491a06 0x19b2103c54d0cd6)))) (q (q (q (w 0x87c10986830a6e 0x19b440286748493 0x340c0bd808b011a 0x343c10387d10206) (w 0x19ec0f283cd17fa 0x1cc383416382c6 0x163434642078ca2 0x8541078d1715ae)) (q (w 0x8544c48d1684fb 0xa040e8897c8503 0x1c320e8c3cd04fa 0x19ea13ec7150bee) (w 0x7c44be41e583ca 0x7dc2b74281879a 0x7de14081a919ae 0x1afc33281890ef5))) (q (q (w 0x1994240877a8503 0xf3419f42939102 0xa964bb824b0b32 0xae63b685f70ec9) (w 0x1dcc32d8d390e91 0x31ca189c38b0dea 0xa940e88329879a 0xcfc3ad8274867f)) (q (w 0xa940e8833f879a 0x92c0ee85ac86fb 0xa941e6827504a2 0x163411981dc874b) (w 0x1be4a3806e83bb 0x7a40cf80cd0da1 0x239c36389e71302 0x3b438a43b7829a))))) (q (q (q (q (w 0xc0c0f343bb8d06 0x1c2c0a686c70046 0x7442d0801508fe 0xe94056897503ee) (w 0xa941e687190bea 0x261c3f1828e8047 0x244424f87150896 0x7dc0e886510322)) (q (w 0x17d433780ad12ea 0x79e15283cd0e32 0xa3c227824d072d 0x2afc5758104872f) (w 0x1c2c2d083970606 0x25d401186a912f2 0xe9433786e9015a 0x1c5415287190bea))) (q (q (w 0x7dc38381e7043e 0x1a3a011c3cd03a2 0x61c0c686a918ca 0x8e1e6866f0046) (w 0x1c340e887af0651 0xa941e687070046 0x1184529870a83cf 0x79c63c8add046a)) (q (w 0x1c342d08439002a 0xd5c1d282a50046 0xcfa011c3cd0e0e 0x8c07382550f96) (w 0xf340e882a50e0e 0x5344d986a88047 0x71c2f98a530e16 0x23845b18715002a)))) (q (q (q (w 0xa0c13a821f03ba 0x8c2a182a50e32 0xdf40e883cd0dd2 0x79e5e586788047) (w 0x9a6509857f04d1 0x13a4275849f16fd 0x191414b82ad035a 0x634134433f8ec6)) (q (w 0x19a435f86b50d12 0x111c4738255067e 0x92c01183a5015a 0x238402d881f0a16) (w 0x1764225842f16c6 0x1d6c4408b5b04a2 0x74415283cd04ea 0x32ac52986b284d3))) (q (q (w 0x5ec574897286fb 0x11f427d819d010a 0x1d6c1948c65028a 0x16c40f850b0bb2) (w 0x10bc5b1825111c2 0x218a1cbc3cd04ea 0x13a441d83491966 0x6743fd80b887ef)) (q (w 0xa5c0d683f709be 0x9541be833f0276 0x22041348155072e 0x8c1d280ad16b6) (w 0x77400a82830032 0x207c286850b0eb6 0x2d8c470805b03a2 0x9442ec844b085e))))))))) (q (q (q (q (q (q (q (q (w 0x8e15283cd04ea 0x13a44af82bd0599 0xe9465e81bf1042 0x16c40f850b0652) (w 0x11dc2178b6311c2 0x263412889a70bb2 0x7441e682750eb6 0x6720eec023054a)) (q (w 0x6fa134c8210586 0x9a4274821d1256 0x8c4c681dd028a 0x16c40f85d90a16) (w 0x1d6c12888e1085e 0xa941d2827516c6 0x1fac011c1d1079a 0xff448841dd83ee))) (q (q (w 0x754672834d154e 0x17dc58841f79a5a 0x30442ae85e119e6 0x8f406488e4843b) (w 0x1f4c1e5846112ce 0xa0e2fb8ac084d3 0xfd44fc8c330159 0x1c4c14187751002)) (q (w 0x118432742c3879a 0x1dac166c7af1002 0xb0e14187750586 0x3b42d089190f05) (w 0xb0c00a89f9015a 0x1dd41e687130bc6 0x20846ac42c38506 0xb0c3408ba51002)))) (q (q (q (w 0xb0e3c582830eea 0x151c52e88951759 0x151c52e82730586 0x7ec10e42c38586) (w 0x118423b830a843b 0xbc4329430b8896 0x177c25683530706 0xb3439087af0e3a)) (q (w 0x2c8c01280a085e3 0xcfe1e6817702f2 0x28cc6a680c30221 0xc2c1a6c3cd067e) (w 0x11cc23b8611043e 0x27e4166880105e2 0x7340fd88ff0f5e 0x121c05642f18586))) (q (q (w 0x1c842cc859d002a 0x1c82185c44b08c2 0xc944c5858f0252 0xe1c20787bd00ea) (w 0x261425586531732 0x1c741a9830b06f6 0xbc42f0881b13b6 0xb0c0e683cd0bbe)) (q (w 0xb0e3698d168253 0x77414289c10466 0x4a60e383cd0252 0xcbc33080750bf9) (w 0x86c5b18d168467 0x1bc44558aa285e3 0x4a410e82f11102 0x1c62094c1c7079a))))) (q (q (q (q (w 0x8761e687150be6 0x1b82141c2830ee9 0x30ea178c21b0496 0x1aa185c59b0476) (w 0x3240bb437b81d2 0x3161e680c50fc2 0xf34455826f047d 0x232c3d087c886fb)) (q (w 0x177c1be8aa90496 0xdf617881290bc6 0xf3413a86d30fd5 0x934161439783ba) (w 0xbc41be81dd0096 0x31415283968587 0x207a062c2c30496 0x1bc45518afd0016))) (q (q (w 0xa9645583cd0096 0x22ac15286f1047d 0x7ec1e680c51102 0x17d439740c585e2) (w 0x1e8435742a58e46 0x77410f8655069a 0x355c3d788011686 0x4a40fd85e30bbe)) (q (w 0x21e423b846108e6 0xb0c53484ac8587 0x29f428282aa8587 0xbc62f0852b0a52) (w 0xaf453c84c10415 0x14ac1788a7d09e6 0xdf62f083cd0bb6 0x29f41cbc58d0029)))) (q (q (q (w 0x176c28d852b182e 0xa0c45185e10bb2 0x7ec06284cd054a 0xbc21d2c5e10586) (w 0xe941be85db06de 0x29f2178c2c30ae6 0xdbe2f0821b04da 0x220c0f28b5b1865)) (q (w 0x228a1bec3cd015a 0xb0c44185a7148e 0x16b21d2c3cd0bc2 0x17841d283f78ab6) (w 0x6fc2744425879a 0xaac59884f3057a 0x2b9c2328963123a 0x13041d2842506fa))) (q (q (w 0x15cc0fd83cd0ab6 0xb0c1b785e105e2 0x16346d78ab4837f 0x2d6c3fb80ed14fa) (w 0x3142d085a3015a 0x7942f083cd1106 0xa3a0f2c2c306de 0x540df82a5117a)) (q (w 0x7ec1e6836f03ca 0x6fe2f082c3018a 0xf34441822b0dc9 0xdf64ae8ae686df) (w 0x247427982bd0415 0xdf41e684651082 0xf342f088830456 0xb5c18b8c0c8417)))))) (q (q (q (q (q (w 0x141c2b28569098a 0x3c426b84d90a06 0x6d425a836f01e6 0x1774115820b1146) (w 0xf342f088830bbe 0x34ec14740f18ae6 0x156c26080f1054a 0xa0c062812903f6)) (q (w 0x17840df887f05e2 0x168c0ee40f18586 0x3c40f28014837f 0x7962ad8aba81e3) (w 0xf8a105c1291b7d 0x82c141c075043e 0x2772105c5e101e2 0x2840ad87a102f2))) (q (q (w 0x30dc0078009001a 0x168c0ee821f0436 0x176c545846108ee 0xb0e0fd85e30bbe) (w 0x300c61b894b1699 0x25842d08be085af 0x355c19f882904aa 0x2b44aa838f03fe)) (q (w 0xb5c2c68a790b46 0x177c10f8575037e 0x178406281fb079a 0x82c16185290a56) (w 0x6fe09480f1065e 0x4a42f185df1705 0xd320ffc0f1065e 0x7fc6e8826d13f2)))) (q (q (q (w 0xa3c16b8575065e 0x87c29581fb018a 0x282a0ffc0f10416 0x269c25488c30b2a) (w 0xa3c16b81ff08c2 0x14ac294821f0aea 0x3c419780c503f6 0x165a062c1bf0416)) (q (w 0x178456685d7085e 0x3160df80c50416 0x3c639585f70e45 0x6fe66a85f71851) (w 0x8820ffc2511195 0x7ec062820b8c56 0x864137830a851f 0x82a147c129051e))) (q (q (w 0xf34147827d1336 0x2c02105c0c503f6 0x87409485a10476 0x4a600a820b018a) (w 0x22040ff825107a1 0x82c094855b0096 0x56c0bc40c5818a 0x1054255412992fe)) (q (w 0x27d429385251192 0x249c0fd89db1036 0x82e062859b0b32 0x12ac5cc87bd03d9) (w 0x1184360899b1036 0x178410581ed8b32 0xa3e225841a8417 0x89e146822704f5))))) (q (q (q (q (w 0x202213dc5f30d05 0x2b34410892712ca 0x34bc28f89871516 0x1ac2f981dd0d06) (w 0x6a410581fb0d0e 0xf4c062428d818a 0x3b42f182588587 0x11bc5e18bbf015a)) (q (w 0xa340d483cd08e6 0x7ec161820b043a 0x17644618c5484b3 0x96425589ad130a) (w 0x7ec161895b0416 0xa365c0851284b3 0x1a8a16bc5a703b9 0x112c23b83951492))) (q (q (w 0x176400a80ad14e2 0x7fc2d085a7134e 0xb5c47f81a9079a 0x96410e81b51602) (w 0x82c13a820b0586 0x112c4fd420b879a 0x1a1a12cc3950862 0xb7c056427b84f6)) (q (w 0x7ec1e6822118ae 0x174c30480751602 0x82c37d881d146e 0x21cc51240758926) (w 0x1bec0fd822119a2 0x31403a82d70416 0x20846e1880080eb 0x1d4105851f174a)))) (q (q (q (w 0x1d61058273018a 0x1d420dfc26f037d 0xe2c18985f70466 0x178403a81fb0432) (w 0x17541e6859d015a 0x16740ee81fb124e 0x166c06285630b12 0x82c0e782b88417)) (q (w 0x158c2bf8589002a 0xf3405680c504fa 0x1d42ce81dd01e2 0x177412c40f18bc2) (w 0x3c40df41cf8262 0x1fa2078c0750bc2 0x179c155831f09b6 0x147c2ed89a1079e))) (q (q (w 0x1d407880c51102 0x8ac16b82a48417 0xf3444185dd0aca 0x2a2c00a89a10afe) (w 0x31428f821b14fa 0x8ce03a80f11102 0xa0c11984b30519 0x82c2798c510ae6)) (q (w 0x178c2ed89a1079e 0x3c444080c50a3e 0x8ec441420b80ea 0x71c10588a3079a) (w 0x1d40788881127e 0x2a2c5504233818a 0x147c1058233124e 0x31403a80f11102))))))) (q (q (q (q (q (q (w 0x22042f18d4f00eb 0x9444e78a8a818b 0x83c4c488ca81e3 0x178c03a8019042a) (w 0x83c46388ca8417 0x178c03a8019042a 0x85410781fe8467 0x7fe2f180750032)) (q (w 0x9fc05681c707f1 0xf342ee822b039e 0xbdc62185fe839f 0xbda031c31900c6) (w 0x2942e981c306c2 0x28da031c60900c6 0x11c17a81a718fa 0xe44067806d00c6))) (q (q (w 0x43c10681b1036e 0x168c0788b01015a 0x95c00a80bb0b42 0xbbc0d68193039e) (w 0x10c0ab8297071e 0xf340b780e90836 0x13f4121821d0926 0x8cc41082d10896)) (q (w 0x1824136827b0316 0x11dc351812b0426 0x29c410588ff0bb2 0x92c06281ff134e) (w 0x83c10a88cb049e 0x11e2f180750032 0x193400a85a113d1 0xc342e983f9015a)))) (q (q (q (w 0x1b4104809d146e 0x11c55483210252 0x11cc23b86a30256 0x269c2ec8a710896) (w 0x124c1e6823303fe 0x83c465826d0426 0x85410588ff018a 0x11e2f180750032)) (q (w 0x12a031c37b1849 0x12e02385e10b7a 0x1242052c2551795 0x301428c89db03da) (w 0x9bc0df86a517f6 0x1d400c80470bc2 0x64107804b0bc6 0x52023c5e300ea))) (q (q (w 0x52c42d404b8ad6 0x9e023802680eb 0x2ca05dc04714ed 0x2c00383cb0fba) (w 0x3c60238994818b 0x2772094c0471009 0x2c0714193998a 0x2fc1938c2f00d2)) (q (w 0x2fe0fa80be81c7 0x93c0b68327185d 0x6fe0238862836f 0x1f7a0e1c0471385) (w 0x11c2f841cf879a 0x7fe2d18aa283db 0x9a105c25d112d 0x7b4329421d852a))))) (q (q (q (q (w 0x95e0238b928467 0x5212cc5a50029 0x1f7400a425d8afa 0x9f62bb801484f7) (w 0x902141c5710029 0x156c1d842418ab6 0xa5e02384a2851b 0x16d2152c047093d)) (q (w 0x11c2db42b9808e 0xb7e02385b28587 0xeca178c3a10029 0xea400a42f58ab6) (w 0xc2e2bd801485ef 0x152a186c0470a9d 0x11c2444317808e 0xc9e023849a8633))) (q (q (w 0x8fa19fc56d0029 0x11c2a8423f8ab6 0xd860238802869b 0x24e21b7c8310029) (w 0x156c493437b8ab6 0xe462ad892c86fb 0x521d0c0470f61 0x11c52943a5946a)) (q (w 0xec62ad858e8753 0x521d9c55b0d15 0x11c5eb43d194a2 0x10562ad884e87c7) (w 0x2b7a201c4030029 0x2b8c00a4425808e 0x111e2ad8b7c8873 0x22fa226c04711e1)))) (q (q (q (w 0x311400a444f808e 0x72602381c888bb 0x288a0d1c55b0345 0x12ec00a4487808e) (w 0x122e44780148913 0x25c2240c0470901 0x156c551448d808e 0x12662ad8a248923)) (q (w 0x35d224dc55b1af5 0x156c6cf449d8ab6 0x12862ad8cf6893f 0x316a251c55b1b65) (w 0x11c43444b58ab6 0x130666380148977 0x2162262c55b1125 0x11c55e44cd8ab6))) (q (q (w 0x129e2ad84a689af 0x219226dc0471049 0x11c13144df808e 0x13962ad88ae84c7) (w 0x75a274c55b12c5 0x156c0aa41d78ab6 0x2ce2ad80b282ab 0x3ea275c55b1475)) (q (w 0x29e400a40fb8ab6 0x13ce2ad8a8e89df 0x298227ac0471535 0x11c3da4503808e) (w 0xf62ad803c8a0b 0xd7e023855b06bd 0x521f4c04707d1 0x11c13542a38546)))))) (q (q (q (q (q (w 0x142e023894e84d7 0x10f2289c55b0ffd 0x2a0c00a443d8ab6 0x42602381088a4f) (w 0x412043c55b010d 0x11c3ac4105808e 0x156c0238a968a53 0x14ae5458014808f)) (q (w 0xbfa00accfd0029 0x28c401345498c06 0xa2433b82868a97 0x1e64013454f842a) (w 0xf340ce84908aa3 0x5142288149034e 0x148a228c0d30a9e 0x153e002809103c2))) (q (q (w 0x1ca22acc3530631 0x1dc229dc71d0a76 0x622adc76507fa 0x1c522aec5ed0a7a) (w 0x9a2b1c7130a62 0x237c403456b8faa 0x15be22582a48adb 0x1cac391898f0e39)) (q (w 0x15ce4c787068ae3 0x15de3ab8235004d 0x34a2bdc8ad004d 0x2b5220ac3f3082a) (w 0x11cc52c457d841e 0x1c341fa856e8b03 0x16c4328456f9686 0x15bc0c6818f0cde)))) (q (q (q (w 0x15be3478b430e1a 0xe422c2c35b052d 0x15bc2ce85d904a2 0x1c0c27981ec8723) (w 0xe461c882350adf 0xaa418084690761 0x9c0ee84f28b13 0xe461c88757046a)) (q (w 0x15dc01e8a2b02a9 0x86457a45778722 0x1a3c0c6870c8b1b 0x1c622c7c0b91042) (w 0x1ba4137853717fe 0x84c6848bb90e2a 0x1a3c2368c65043e 0x6440c686a90ca2))) (q (q (w 0x73a2c9c757030e 0x2d0c10f87150232 0x19444cd895f0722 0x1c3423b868f0316) (w 0x163e337858f0b26 0x1ba438c88db15dd 0x14d410783a904e6 0x355c38a8ad506a6)) (q (w 0x212c5d2826d0e16 0x1c34230882108e6 0x1d5c2c68651031e 0x14dc5ff45938b1e) (w 0x1c6410d86e90e2a 0x9cc57a857d1a12 0x6243548c6504da 0x1c34236858f0eae))))) (q (q (q (q (w 0x15f62c9868f08ee 0x163c2be858d0ca1 0x15f464f8bb88afb 0x163e45985d88b1b) (w 0x1704128811f14bd 0x47e25585d91676 0x164e337882315e9 0x164c0c8811f0e19)) (q (w 0x165e2c686510afa 0x163c38681910b25 0x1634328857d0b2e 0x1a3c0c585928b1f) (w 0x15f42c686510b1e 0x163629b80268afb 0x12aa2c7c32f0975 0xdb45df4593977a))) (q (q (w 0x4be2c9812f08ea 0x2bba15cc57f0571 0x15dc40544758566 0x2caa2bfc1bb0aef) (w 0x18422c9cca3092e 0x362c13a85db0a4a 0x11dc27784770956 0x15de2bf85770b2f)) (q (w 0xa922bfc541004d 0x11440ee45999a2a 0x4044a287270b43 0x3a2d1c3cd0e22) (w 0x87c20f85a584da 0x9b400645ad8436 0x20440c480108b5f 0x16b410f89b10b67)))) (q (q (q (w 0x2d4c10d85af0436 0x2d4c1368ba68b5b 0x251401345ad8b5a 0x11b425e83cd0afa) (w 0x277225ec5ad111a 0x13045d445b5841e 0x34c02b8ad90d7e 0x130635d8bab0d6e)) (q (w 0x1a9c1098a550b69 0x12f426081550b1a 0x15f44a285ad0d76 0x1a4225ec46d079a) (w 0x79a260c6970cae 0x257c1fa84c102fe 0xf342be80630c92 0x5bc0ee80570ec6))) (q (q (w 0x1d8c230844b1042 0x2bfc5df41e782de 0x1d8c237847303ce 0x1dda0f3c16f0c92) (w 0x5542d681870b1a 0x2d2c5a0801908da 0x5bc0f38477079a 0x13042c686828983)) (q (w 0x6423681550b5a 0x11dc1e68b4b1682 0xd7a0f3c16f03ce 0x36d2260c3cd17fa) (w 0x233c56585b58592 0x643408675057a 0x14dc29885350cfe 0x2ff434184c10a66)))))))) (q (q (q (q (q (q (w 0x157401344c1879a 0x9444d086810b6f 0x130410d82151802 0x19a415583cd17fa) (w 0x64432f44c182aa 0x26841af855d1162 0x87c10a8251145e 0x15f40ee85e104ea)) (q (w 0x11b423d84c1079a 0x16ee0f3847708f2 0xe163b683851795 0x33d42decd430e45) (w 0xe1429b80190426 0x15f407681dd0bda 0x16f21c2c057079a 0xf340808c910426))) (q (q (w 0x7742dd8385004e 0x11b423d84c102aa 0xe160f3847708f2 0x87c00c858d0c5d) (w 0x55410989690a9a 0x130646f846d16f2 0x140c0d7849f0f05 0x231a2ddc0190652)) (q (w 0x8545e7820915b6 0x9d40aa806d0b76 0x2bc44084209879a 0x8222ddcb1302f6) (w 0x16ec25f859d0b4e 0x11dc0f38c650b7a 0x130446f846d16f2 0x8261c283cd0afa)))) (q (q (q (w 0x35c027894d0081 0xe145bc8209026a 0x10425e86b48083 0x2c12020c47703ce) (w 0x281405741358206 0x2c8c40a42099966 0x5d21c2c7010116 0x205405a8b2300a2)) (q (w 0x234104835e816b 0x2d40ee8c911822 0xba417588c3070a 0x10441082b515fe) (w 0x11cc230846f079a 0x1a5c0c58678816b 0x271432941758cb2 0x8260c5805703ba))) (q (q (w 0x167401f84cd0465 0x62c10489f90b4e 0x5d40aa83cd0896 0x1a42104c04108c2) (w 0x167401f84cd03da 0x5541e689f90b4e 0x8ce104804108c2 0x7740768cf50d21)) (q (w 0x15f4104823300ae 0x82602080b5079a 0x7741ca8a490ce1 0x824035866700ae) (w 0x10422580b502ea 0x77454f40b588c2 0x1a241bf8bbf00ae 0x2d441086b30c92))))) (q (q (q (q (w 0x79c225846108e6 0x343c35a40b58082 0x8262c683ae82eb 0x8ce10f82131a42) (w 0x77434881010b92 0x21dc31a437f831a 0x11f469b837f0a9a 0x79c02080b502ea)) (q (w 0x4a41d7437f831a 0x5ec0808d1f0116 0x1f4408186910f96 0x4041194129831a) (w 0x2040bc81490d22 0x6342a681290c6a 0x15c69a8c328253 0x21040aa86970252))) (q (q (w 0xf342be818d06fe 0x79c02080b502ea 0x84c10487768253 0x1c8c24d8101043e) (w 0x10405a812903ba 0x34dc43b88108413 0xdf456d42338a9a 0x22c4a8893d0b4e)) (q (w 0x5dc0bd87d10246 0x86409a88110f96 0x4d611987650a9a 0x1dd428a8cad004d) (w 0x84c08083af0a06 0x2a040bc805b16ce 0x8cc0aa81350102 0x112c09482090a9a)))) (q (q (q (w 0x79c02080b502ea 0x2ff412480268103 0x58c0ee8bf5079a 0x20602080b50102) (w 0x196c33d818b0d31 0x2d40408129985a 0x16459440418082 0x2d1c275817702f2)) (q (w 0x1dd424c89b080b3 0x1bd407285030832 0x241c59f80f90076 0x21042348b4700b2) (w 0x774391849b08ca 0x2061368c2880b3 0x1c8c02c89c50ec9 0x104225805703ba))) (q (q (w 0x129c3f540598d32 0x2d61e687230b3a 0x213424c85030ee9 0x1724139826d1852) (w 0x1660208059016a 0x2d661b818f19a5 0x4d6348818f0ca5 0x83c24c88ad008d)) (q (w 0x9b40b980b50436 0x10467d805904e6 0x1264648857a80b3 0x58e1e6821b041e) (w 0xa5402c846106bd 0x8820bac3cd0afa 0x7ec0ba85431246 0x554139826d02c6)))))) (q (q (q (q (q (w 0x5d6020805908c2 0x1fe446288cf02b5 0x14c429a8c031812 0x2cbc66a80270d4a) (w 0x58c0ba8c11042a 0x55413983cd04da 0x1fac020805908c2 0x554020827302c6)) (q (w 0x620b1c05908c2 0x83c40e80bb8176 0x11840aa80410436 0xf342be894500b2) (w 0x2424685417582c6 0x15c0ee826d13ba 0x112c5d282dd0b4e 0x5d40b1804108c2))) (q (q (w 0x16602c882100b2 0x58e02c86fb0081 0x5d634b81830ec9 0x126c109858d0de9) (w 0x62e2d881830eee 0x30420f3c5c90b19 0x1a4434f81e70426 0x620c5c5b10316)) (q (w 0x128435d82130b1a 0x15f44a285b10316 0x1040b185ad079a 0x152463b418b80b2) (w 0xbe418a89b48413 0xcf400b80490c4a 0x15f438286c50f2e 0xd6429a84fd0852)))) (q (q (q (w 0xd6c10f8650802f 0x1c540dd8843052e 0x3bc2be8493002e 0x95200bc0d3015a) (w 0x126069816f05e6 0x12438a85350411 0x5bc12a80170e1a 0x34c056847501a6)) (q (w 0x1261a98296802f 0x3be05982e302a9 0x1c1a104c5350e55 0x1c52119c57d07fe) (w 0x210c11942498a6a 0x1cac5ce869e8467 0x74c070800c852b 0x14c4013405380a6))) (q (q (w 0x1c8c2de858481c3 0x2e54080865306ae 0x11845a241d38202 0xcbc6a389851796) (w 0xf240768b9506ae 0xf4c08087030ce2 0x5cc1e4821303a6 0x3b60ee8c110b36)) (q (w 0x20fa0e9cd570c91 0x940368921079a 0x46216ec6070126 0xb7461d85a709d6) (w 0x2d342ea863f039a 0x6940d381a10516 0x24c3038b07033a 0x10dc0638025013a))))) (q (q (q (w 0x1ac430086be839b 0x303c183862685bb 0x2d6c1ee437f8a82 0xebe2318ae4870b) (w 0x39c1e482ad1b61 0xdd425843ed87da 0x1f541b984f887ff 0x1066012802d1262)) (q (w 0xd5c0ac804705e1 0xbec4814465865e 0x11941a5c34b086e 0x940168931021e) (w 0xf3406381150832 0xdb41b984fa88cb 0xac23288bb105a 0x454012802d1262))) (q (q (w 0x9a1b6c3cd018e 0xbc4059859b0832 0xd5c1b6834b02b2 0xb4498810f065e) (w 0xf340638115004a 0x9c46c6890c8697 0x24c4059858e84e3 0x31c08a802d004a)) (q (w 0x9c400c436d879a 0xcbc1ab836d181e 0x43c498802b000a 0xf3408a802d004a) (w 0x138c1bb018e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,15089733908562725388294),(4,12081004679),(6,12081004683),(7,12081004691),(8,657604719695413264),(10,131957100290162),(11,581898013867880926772034002967),(12,11677450286),(17,14362828952),(19,8188182590),(25,2951834853757954433031),(26,3246811622151467221009),(27,164713615011443249617939263883297801052177),(30,102265118482547),(31,126458938499183),(32,121506236358689),(33,414381198463688735),(34,313095504809186275352397138723650315337863),(35,128650578870334),(36,114905475383328),(37,16443531378),(41,6457130627656622219403),(43,14362001441),(44,995381289220464673),(48,1115146161251131606955520224844631088772005894),(49,1013393482733314071),(50,779209057533853835),(53,123709487775768),(55,569520124632472788443414904879),(58,120408268595339),(64,123156846288992),(67,581894387828566615445524963443),(81,3948067134974747598862),(82,529893348768790960947879149655),(83,1117022464390103220),(84,4464630029828476887065),(85,132506251927705),(86,14362787926),(87,128656685785135),(88,131957100494959),(89,15704481907),(90,6641602571442917744673),(92,14832697501),(93,1080977171944521790),(94,100067303481398),(95,8117522254520862875800),(96,120410953392282),(98,128655411011707),(104,123314639863712781514752018),(105,1761394),(106,132506587873391),(107,87421711663243),(108,9150670557277314531480),(111,815238954265763984),(112,67077793472574),(113,544757698065556661613930676368),(114,65289816381322892860866696),(117,8006404891980710797337),(118,71032915261991901360283694),(119,977394932284088435),(120,67077390590014),(125,13758324851),(128,516155),(130,62567150477271541508997142),(132,542281209871246917803211751438),(135,963870386419859607),(137,128654806835287),(140,1892466),(143,123709823754397),(147,8043618172539943247899),(148,1008892088639684641),(150,123615100291544634567647238),(151,123709488226461),(154,6862891436133170233377),(170,14630740083),(171,981886983952629915),(172,123709286916303),(174,981886983952621703),(176,121508115734677),(177,1013431422663155745),(181,120407060594828),(185,1253439),(186,8265123215508592926751),(190,4462672367718843864114434370953230),(197,995382389537398817),(201,54408008274272532376068129),(202,247605539200129040543652315146),(203,1058466322848145555),(205,91819019944070),(206,94018043199622),(207,98416089710726),(208,124804368777350),(209,8302021239149329752179),(210,95117554827398),(211,99515601338502),(213,194620672491619),(215,56628540203022),(219,8117508744271669469328),(220,10847144907794660253702),(221,2039922),(223,67077591719967),(224,126456052433063),(225,67075511279647),(228,7181131823),(229,136905372737755),(230,547235693838220314102534955151),(231,9150621006132178460726),(232,1532079),(233,68009752117678750123032609),(234,16711630971),(235,1103505618529640563),(237,1085495068377948360),(238,1753275),(242,136355281010803),(243,517976083715809327),(244,1053937981860438154),(245,1013431426891784399),(246,8188182587),(251,594281949282409081483962277920),(255,968376736437141674),(259,7600878292668978028559),(260,1080966172600033338),(261,62265066808017147323080719),(270,67077591719983),(274,1058470171944542347),(275,4501523500381428228122),(279,8670956121173276352647),(281,74962256262186367517638710),(282,119309226336310),(284,1058466873409265803),(285,56628540203050),(286,837769598330101906),(287,837769598330101875),(288,819754100241612915),(290,128655411290235),(291,1085496718316560591),(292,1080963973576777782),(298,963870386419859479),(299,1035941172180664367),(300,1499250),(302,1099002567986659442),(303,132503232209071),(304,12550594707),(305,66194370657973198062354454),(306,136351522848888),(307,2031799),(308,1053966020346560635),(309,67077793439806),(312,616563660879385008694719922327),(317,842271545871089778),(318,15235440754),(319,549471593488007194),(320,9150593953747551846433),(321,134705409843314),(326,981901281160478835),(327,995345550931353631),(328,102816619380883),(329,614090803299515423445540855840),(330,72542412068296291466829906),(331,53332220182560),(332,1058448728514551943),(337,14295474290),(338,53332488683552),(343,149740858641077413048600771859197215293454),(346,15101264017),(347,72543814313632103021019278),(348,16442663000),(351,8301967165164052676641),(353,8121024600),(356,1058472919918043271),(357,6641602571435468120081),(358,16175079643),(363,1892539),(366,74961296734192629461532694),(367,8121122920),(369,1058466323519627468),(371,1013431426757140633),(374,120407194837142),(376,120410819158130),(377,132506252435609),(378,981902380672106611),(379,120410684416114),(380,12175328519691929477130),(382,8892389103253648261258),(383,123709823328401),(389,14161436786),(390,62129789829200),(391,69520835334965726346870798),(393,594280740356679555341418758231),(395,508967238281003088),(396,53332488618016),(398,113813212414094),(400,1058442130371051659),(401,36574175471421786570547247),(403,53332488683600),(404,1117024660661403792),(406,1013431426757615773),(408,66499000698567076326113426),(409,1022384193340588082),(412,495439944778072134),(413,495439944778072078),(414,495439944778039310),(415,16443400306),(416,579425459663898571157869510815),(417,990912328974688403),(421,68010157991113508487676055),(422,62129789796432),(426,544988886527975456),(427,639039),(431,119854485848126),(432,436899746758787103),(433,15839486109),(437,8265082711157211136016),(439,986406529451376754),(445,1103499570611110003),(446,15436898419),(447,69520872494198690998509615),(450,74961665921305919691046934),(452,1080987069898670224),(453,1080987069696835665),(456,977381185167450166),(459,16443154546),(461,118211392823431),(464,436897547735531551),(466,129757473316978),(468,63229301317694),(469,4464621025927757422624),(471,1013430326574424217),(472,8117553798412569755763),(473,8670983144970533838963),(474,15839469781),(475,66196326418216262443458710),(477,8855256894083166822423),(478,132506923524313),(484,1753174),(485,15704932475),(486,183),(488,990912325082046578),(489,16175161569),(492,123709756735695),(493,48384350765126),(494,48384350765078),(495,48384350666774),(496,47834259308566),(497,436899747497443360),(500,56221507517498240029638673),(502,14161600663),(507,1117019165787865203),(508,129207046324394),(509,436896997912944662),(511,1013430876934627473),(513,9003029042994028437618),(514,463924642386993199),(517,119311441690777),(522,8154433776309922652310),(523,129207717535897),(525,414381199000559647),(526,1008926175781675104),(527,1008893188151312417),(528,932356186829086859),(529,132498466873425),(530,60479246917679),(531,981904030141407378),(535,1933493),(536,549489738181656602),(537,1080992565912526906),(538,4501415426636164587551),(540,102814673166450),(542,1013430325164859507),(547,842273196212371571),(550,62129386938385),(551,66528238821401),(552,118210050777247),(557,247616118703174372530829410332),(558,837732206746263575),(563,121510733349021),(565,121510599155912),(568,1121520017106133149),(575,4243188036150737166358),(576,74962255690162136645107729),(577,66528037666919),(578,1085491220020134095),(579,7382720571),(580,1058472919582457970),(581,927828392308236318),(582,33249039117628000964960281),(583,4538407992325849735185),(584,842273197957398643),(586,716158662683549838),(587,1121520016837714127),(588,136355213844595),(589,1008908579367706720),(590,837768498281144435),(591,74962293205220706565341299),(592,837756400364838942),(593,581898014790542441863391010931),(594,98531328466168114862940166),(602,74961665921324613804908633),(603,194621209395299),(604,130305953980587),(605,8188182606),(606,67708000070954872702509086),(607,1859799),(610,1013431424676487283),(611,12550660250),(619,436896997979717657),(621,67077122154558),(623,544988887400505376),(626,72544293987523164351414387),(628,986405980031524979),(629,8080637785666051260531),(631,14765432946),(632,129205167055002),(633,837769594504372278),(634,711635818246692894),(635,1117020816129401039),(636,114363102060679),(641,67077390426159),(642,60479246942267),(645,8670987639217533599824),(649,945869731537051763),(654,123709353599116),(657,8486322025257252274310),(659,4766908538978287230469930816168050),(660,67077390450735),(661,15839174770),(662,1400985),(669,1053955574985515066),(674,122105640351707897185026094),(676,123709756219537),(677,119861196734526),(678,118208171483271),(679,8671005642625087955083),(680,1080990368231538750),(681,1022377595532795942),(684,114905475416096),(685,9150593986729276547159),(686,11677851755),(689,1080992565644091446),(691,4243192539750297198647),(693,1080992568865407038),(694,14429929535),(695,837769593967460406),(696,72543814246066556087255072),(697,62266394833956322886991904),(698,15906717905),(699,123707273224246),(700,463901001343295505),(701,1080992565107310654),(702,12214255649),(703,67077122015279),(704,1117014218187129037),(705,990912328639078547),(706,436897547668422673),(707,1058442130840871051),(708,1058466323318284403),(709,16712024187),(710,67077793103919),(712,15101288664),(713,136904298848413),(715,1117016414861107314),(716,74960263689502904633737248),(720,12550791327),(721,126455582081087),(722,11543978131),(726,132506184826913),(727,11543978123),(728,12550611089),(729,67705232996282978609143839),(730,71032915230462858631463050),(731,95665699774526),(732,8855274878243026100282),(735,62569253788949747051257990),(741,4169428079254035619857),(746,8670987648569691291822),(752,2040049),(759,123709488226508),(764,644075225155715142),(765,8486466158039661658246),(768,544988887064920086),(773,3350823),(774,14647165200672710262850),(775,80273610948675),(776,123709622419609),(777,123709823819987),(779,14942313105852063088706),(780,15052993570294320398402),(781,711649014735487006),(784,14352192947974392348747),(787,1035908187906162790),(791,1080944184179867760),(795,1116972981198831736),(797,102266796621887),(798,711654512695975969),(799,1053922586415644778),(800,508960089509019662),(802,396364600662482975),(803,711652313672720417),(804,711654513233231905),(811,4243165518152532975647),(821,684627416971264024),(842,8892389113700082729166),(850,15235186860),(865,10671538315),(869,716154810164428846),(872,1058466323049865370),(875,788221204657979531),(876,113810125037703),(877,47832447205407),(878,9150670554528199868616),(883,131953946189999),(885,1035945575932190859),(887,16174710955),(889,1058469622188810455),(891,1013423729102020743),(893,15100747921),(894,4501523517975896342554),(896,96217938968721),(900,1085496717980688559),(911,15101288663),(930,2039979),(972,131956832059503),(973,14832836817),(974,113813011112078),(975,131956831797359),(977,4058747620858488348719),(978,9150621011627119288416),(979,9150621011629736509529),(981,1058459725644046478),(982,1085497268072161425),(983,16175079631),(985,8486484160886587252763),(987,8855473062466563088465),(988,8855148803293056737310),(989,1058466873409683663),(990,119311240405195),(991,4538444040915219013657),(992,116562259992721),(993,995409880751382726),(995,1058448728514674830),(997,113810125013137),(998,8855419025868775497821),(1000,118210050646163),(1001,128657491705979),(1002,131957100691567),(1003,932356186828955783),(1004,8633913992245169840270),(1005,8855419042361449373723),(1008,102266796662930),(1009,14765416620),(1011,123709823869082),(1012,132506923581642),(1014,123709018415257),(1015,132506252411087),(1016,118208171548814),(1017,118208171557017),(1018,1058469622255935703),(1020,113811198828698),(1022,544983388365709337),(1024,16175079640),(1027,12483543103),(1028,1085497268072218825),(1029,15101264029),(1030,707150362641645626),(1031,62568774119544690008178811),(1033,837749804301860922),(1034,62871669594184056575180936),(1035,15101264079),(1036,1040449725382910154),(1037,16711950543),(1038,15101190297),(1040,15101305032),(1041,1802413),(1044,927828394320977935),(1045,15101288602),(1046,1053969871657287846),(1047,123709756686490),(1049,1040449725315760270),(1050,123709890977992),(1051,1058469622188753101),(1052,71032730812568315580629148),(1053,136355549880529),(1055,819735405792378934),(1056,14832853192),(1057,9150593984536427307062),(1058,932341340804694166),(1059,113810125070475),(1060,113812004135051),(1062,123157382692910),(1065,14315123807345938333762),(1066,1080977170870689822),(1067,990912328437547147),(1069,96217939001483),(1070,87421510426771),(1071,102815008759955),(1072,16712040629),(1077,842260551895662682),(1079,8634062602235907547242),(1080,1062978718233223343),(1082,5866749241205663326232),(1085,4501523518525920698394),(1086,8302030243598126940214),(1090,1013423729370587295),(1091,8855279415932480438384),(1092,8301989710653403234502),(1093,986406529451376791),(1094,1080992564033478686),(1096,1053955573106466846),(1099,927821796849270862),(1101,8486322025257252348046),(1102,7600743172038122463310),(1103,129205166882955),(1104,9150670557827942711496),(1107,680106771759169623),(1108,8486340030308973068315),(1110,131957100232815),(1112,1053965469784858720),(1114,1080987070167130256),(1115,16443162776),(1116,391847256132993049),(1118,136351657074840),(1120,8486434621845811880075),(1121,123709622509772),(1122,1058470171138973835),(1123,16108044469),(1126,8486484158686758821927),(1127,113811198828691),(1128,968387732895285383),(1129,896279553872953431),(1131,131949046661206),(1137,409872651033993247),(1140,120410617782426),(1141,7896026206101245640838),(1142,1058442130840731787),(1145,123709756670109),(1147,8053899350),(1149,391858252256043039),(1152,120407194837134),(1154,959382729375531144),(1155,8265127720761850642528),(1157,8043708259925788049435),(1158,8633913992245169733770),(1160,508960090112655377),(1161,1058459725174530187),(1162,1802357),(1163,134156593750236),(1165,936862535235526801),(1166,132505379938511),(1167,950326599302791218),(1170,932356186829086879),(1172,113810125013127),(1173,91819892392071),(1176,1058466322848465038),(1177,129207784169611),(1181,1085496717511106767),(1183,132506923581610),(1184,1062974314817413170),(1185,3800425643784360353817),(1186,10603716663),(1187,8486511180284925698087),(1188,4501523521823851372599),(1192,837765199746654367),(1195,120410617757896),(1196,986406529451647123),(1199,123709555286161),(1200,495421800352833550),(1202,132506252378321),(1203,14765433011),(1205,4058495388490882342926),(1206,279253416822431769),(1207,7933045819780329840787),(1210,9150404799260976144438),(1213,8671005660219421343883),(1218,15101296841),(1219,16175161564),(1220,131953946173615),(1223,508960090113040416),(1224,968387730009702535),(1225,396364601467789343),(1227,66196437157192309309825038),(1228,15101288601),(1230,517946396431925270),(1231,129207314784410),(1232,16376537323),(1233,1058466322915647686),(1234,119859250684024),(1235,16376406235),(1236,950327147246575638),(1238,123709823754385),(1240,11543978119),(1242,508960090381475872),(1243,8855419053355559501905),(1244,8486515704233438339277),(1245,544997684231807001),(1246,64987548258139110620332170),(1247,1080990366889271354),(1252,129207784562893),(1253,783669770032766991),(1256,120407194837127),(1258,8486479672687237652682),(1259,132506252443863),(1262,98967590518814),(1263,132506923507913),(1264,544997684231815238),(1265,16175161461),(1266,30239925461017),(1269,30239925461014),(1271,128655343706179),(1272,436897548205604886),(1273,15705366651),(1275,1058466322915647623),(1276,16175079639),(1278,134156191015117),(1279,7933018772341022417032),(1281,981886985429155963),(1282,1085496718383653076),(1283,67628086231128),(1284,74962255964914700337815582),(1286,1040445326933483655),(1287,4538426026515031842838),(1289,66528238903384),(1290,132506923573449),(1291,770176012574253070),(1293,8634058125577939419334),(1294,508950193568473105),(1296,132503232151598),(1299,549501283456376894),(1300,8265069173412978876431),(1302,8855364983771751915550),(1304,14631493755),(1305,981886983818403975),(1308,132506923507916),(1310,15101239504),(1311,517964540790104090),(1313,98416962257043),(1314,74962293209726507833524424),(1317,149741855744620889021833260342896732192834),(1323,128655075172406),(1325,10603716638),(1327,16644472984),(1329,8855401009271242760281),(1330,1058466322848006215),(1331,15772385453),(1333,1053962723153666195),(1334,94568268824592),(1335,8043618185727237677083),(1337,12081029255),(1338,8855473096552094556231),(1341,1053955574717079606),(1343,129207784661197),(1346,6272532552837344190503),(1347,1933405),(1350,132506990485703),(1352,495447091603677254),(1353,1062978719373934731),(1354,16175161437),(1356,136355885252787),(1363,1053965470590263392),(1365,544988887064903712),(1366,1058448728716075162),(1367,120960977551507),(1369,1531967),(1371,1062978718636040331),(1372,1058466322848080019),(1375,120410080764051),(1378,1040445877025063113),(1379,896264160105914399),(1380,64383048328715367900954771),(1381,113812742332555),(1383,981870488928608284),(1384,8855419025868774957083),(1385,74961702841851407526166680),(1386,100067639132214),(1388,544997684231807063),(1389,8670987648019868237962),(1390,123709823770769),(1392,1085481319784390791),(1394,123709823770777),(1396,896316391606640786),(1400,64985629549024475609833505),(1401,770182610449481754),(1402,11543978038),(1403,837756402579759239),(1404,102266662412346),(1405,1085481323207401670),(1407,123709286916241),(1411,98416425255046),(1412,8670956116774760267930),(1413,986402131404865678),(1414,752135226322731030),(1415,788210208669253766),(1418,1058466873409249419),(1422,1058470171944542378),(1423,120410080534685),(1429,123709555335325),(1431,837769598330044479),(1433,1013431426153570446),(1434,123708950847630),(1435,71032878246906568029356166),(1436,123314123386407213708361757),(1438,96217938968711),(1439,96217938993287),(1440,1008902534402867233),(1441,123709890961623),(1443,120407194804371),(1444,1008923974476701785),(1446,102266662387770),(1448,8080646800015084404883),(1450,14361845782),(1451,995415378779332754),(1452,7969898747490334834823),(1453,1117015867252736089),(1454,129207784399021),(1455,129207784300717),(1465,102266325909520),(1467,8486322008206566809616),(1468,118208171581587),(1469,1085491220020134100),(1474,1058470170803527855),(1479,1058466322915647630),(1482,9150422813659485626426),(1486,436899197137412125),(1487,8634085150470546735193),(1490,132506252288153),(1493,127004197142558),(1495,3800466176732373311510),(1497,109411071762566),(1499,8855364996965891448886),(1505,1013426478418084012),(1507,707149814161399948),(1509,517963990832963606),(1510,87421443252359),(1512,544988887132012576),(1514,66528037634136),(1517,66528037625944),(1519,1058466322848104590),(1521,680096875953184838),(1524,837748703783444496),(1530,837753101829955608),(1531,1058466322848489614),(1533,12081029262),(1537,128654941454442),(1538,12081004715),(1539,7600869300869060968526),(1540,113261778665550),(1541,8486430115490425069607),(1543,128658296397871),(1548,495421800084398097),(1549,102266795712559),(1550,56221692214629156801404975),(1551,4243188036150669549590),(1553,128655343706227),(1555,74962256289213462839754830),(1556,123157383315552),(1557,47153494062834282639663137),(1558,702645114417979425),(1561,4243161012903638130713),(1563,98967590404112),(1565,126455918198886),(1568,9150620988537844391975),(1573,43433863725087),(1575,517961789863288863),(1578,9150688561780017922200),(1579,463918595744325646),(1583,8006404891980710993951),(1587,1058470171944280203),(1588,87421711753363),(1590,1058466873409659027),(1591,70729798237268071574225031),(1592,8892389113150192607367),(1598,932341341542989959),(1600,1008919573678522415),(1606,126457662529583),(1608,12215238719),(1609,1013430876934668495),(1610,9150593984536695742522),(1615,1802421),(1619,4243161012903638130719),(1625,131955220668463),(1626,20273059687673372149474858573051977754),(1627,86869069840414),(1628,8043744286519219970071),(1631,16443138220),(1634,6346369091270420471839),(1637,8264983604474263158880),(1638,62265546463902608049389646),(1640,131957301559440),(1642,131953476337776),(1644,6862891410292029530143),(1647,1035947773545898086),(1649,4464575989931483717654),(1651,1053944577990287390),(1652,7600896314764337471503),(1656,1053944579600900150),(1658,63225878470678),(1660,981886983952359454),(1661,1008893188419747873),(1665,981886983549706264),(1668,981886985562972214),(1675,12550832300),(1676,4464630033127280664598),(1679,7600761203479598972961),(1680,8855139800492855271457),(1682,9187491979034602586227),(1683,71032730817082911062605962),(1684,131953677680751),(1685,981897980947685454),(1687,8892389113697733558444),(1688,981886983012835344),(1689,8670987639219748421766),(1691,120407194738827),(1694,47153715432770366409023521),(1698,8486466127797655748697),(1700,9150548933144977547322),(1701,508940845907755022),(1704,8043492068451037167649),(1705,8855148809893817745441),(1707,123709018439833),(1710,116004383023174),(1711,995415378242396298),(1715,1080990366487117935),(1719,128658297176175),(1720,1080990369439408224),(1721,9150593984536293769305),(1723,1035930177131929702),(1726,1080966173405634672),(1728,9150666047630171045977),(1729,1116994970424639603),(1731,1058469622188753103),(1735,1117024664419237999),(1738,927843786075037774),(1739,120410617389210),(1740,1080983769819603056),(1742,1085496717980688523),(1744,109407313256470),(1754,7637740263871517638790),(1758,644071377401937999)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2539506 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc2c1b6c3cb004d 0xbc448e87d506ae 0xb449884f9065e 0xf340638115004a) (w 0x9c613883cd07ee 0x20ea178caa7004d 0x155c1c6437786ee 0x20b4172859b06ee)) (q (w 0xac27c831d04e2 0x454012802d1262 0x9c61a583cd018e 0xb963b685330ed1) (w 0x9c40878b5715c9 0x13e2087c3cd018e 0xf3408a810f071a 0x9c41d682a9054e))) (q (q (w 0xc441a8410f818e 0x245c012802d000a 0x2d5c1e68115021e 0x9c41d683c50552) (w 0x6ec16e410f818e 0xf7216ec0e70d6a 0x39c2e781dd192a 0x43c1ff80ad071e)) (q (w 0x2d5c17a81bb079a 0xd2e0638271084e 0xa641ee84351929 0x39c1a580270f3e) (w 0xaa4188811905ba 0xd441778005075a 0xffc5708025005a 0xf3408a80ad021e)))) (q (q (q (w 0x6ec1978357071e 0x9c42138b5705ea 0x18043b24025818e 0x39c0dd80250ee2) (w 0x2d5c17a810f07fe 0x31c0568271084e 0x3062012c38f079a 0x43e3598659119a)) (q (w 0x186a012c3ef0049 0x1e7c01342718b66 0x1aac0c3867085bb 0x6740d085188697) (w 0x1c9c135872a86ef 0x5641e18612871b 0x12b441a84268787 0x31c08887ed095e))) (q (q (w 0xf141f384ae878b 0xf0e1e683c309f2 0x17621e2c8b1004d 0xdee1bd82f5086e) (w 0xe3c07383850159 0x9a1c2c3cd0786 0x6ea1f3c01906fe 0xfbc063838506f6)) (q (w 0xaa417d83ac86f7 0x6ec6b983dc85f7 0xc1c17a81a5034e 0x31c1c780e70606) (w 0x3f405680f90786 0xc1e1e6802506f6 0xc2c44d83cb07cd 0x3e419783570232))))) (q (q (q (q (w 0x17c04982f5079a 0x31c07e82fb0622 0x17e012837b060e 0x2c1c31f83cb0b6d) (w 0xc1c02f83051b6a 0xcbc1ab837b01f2 0x2c2c02fc025018e 0x17c0128445039a)) (q (w 0x5c402f8350839b 0x300a17dc1cd004a 0x69c40785d50b6e 0x36d40d0819d034a) (w 0x5340a582fb005a 0x31c1978357039a 0x28c40941cd804a 0x5c428c828b0c7e))) (q (q (w 0x684583835100da 0x189c1e6883f033a 0x249400c80c70232 0xd5c012805f07da) (w 0x24c1a840a3865e 0x5c6012805f07da 0x940b887d70145 0x189a051c3ed00be)) (q (w 0xd4404985a70afe 0x28c0aa82f5020e 0x7341f689250032 0x31c197835700be) (w 0x14b41444025804a 0x148c02d805280bf 0x25400283cd0b4e 0xc140a0844880a7)))) (q (q (q (w 0x1540278bc68147 0x45408683f106a2 0x152a0b8c3cd000a 0x14c00c837f0146) (w 0x5c41978357021a 0x1408a80250b4e 0x1942d74053879a 0xf34002810d00cb)) (q (w 0xf34002810d023a 0x4fc403854a8147 0x1408a80a30282 0x9b45fd4115879a) (w 0x454659801902e3 0x28c02a813f100e 0x141e6810d00a6 0x14c10d85ae80a7))) (q (q (w 0x14e1e68005021a 0x1e9c35b83a10ee5 0xaa418083b08147 0x2a9c10a83c4821b) (w 0xbc208ac7230202 0x1ddc29887230202 0x4562d08775022a 0x1c344a2824b06d9)) (q (w 0x1dd43bb8531022a 0x83c6144115879a 0x45610a8115027f 0x296c00c8541196d) (w 0x19a426b86b0839b 0x83c13689dc8517 0xbc60798b548553 0x252408c42f58e66)))))) (q (q (q (q (q (w 0x1c6c4f7829f0542 0x252217dc4fd05ae 0xc1e14f82a10b92 0xf6c1fe83d30e6d) (w 0x166c3a1829f0536 0xbec39e85a70e66 0x10044f8873685f7 0x1b6427c867306e6)) (q (w 0x233c0bd860f01ce 0x6ec3a1809d0536 0xc2e17d82530a9e 0x1ccc18582f10d59) (w 0xa742fc817a85e3 0x2d54073829b0a7e 0xbc439882f50d5a 0xbc606982fb0e76))) (q (q (w 0x1c2438d42f5860e 0xbec178837d05ea 0xbc420286ec85e3 0xbec39d82a10536) (w 0xbd63d186ec85e3 0x134c19c84230a01 0x14e4150829d0536 0xf2c122825e8617)) (q (w 0x1cec18589ef048b 0x97e178873d05f6 0x3a122c2f10489 0x65430782110486) (w 0x6b40d881ef18fa 0x141c0e384d90a02 0xa6c13b88c1048a 0x439c82a1053a)))) (q (q (q (w 0xbc439e853904a6 0x1cc40fd82fb0e76 0x27bc25d400184be 0xbc439e85390002) (w 0xbd412f82fb0e76 0x1cec178873d0a72 0x6150829b05f6 0x65639d89e10e85)) (q (w 0xa8414d81190376 0x1bb429b821c835b 0x6520d8c0010e7e 0xa6c0ee859d05ae) (w 0x656000873f0542 0x65438d830701a5 0xff42c8873683df 0xa7c14d83db07ea))) (q (q (w 0x173c3a187350e66 0x1c6c0f781b103aa 0xc1c0d64195832a 0x74438d80010e7e) (w 0x277c5bd4001832a 0x1c120cac2a708c2 0xe1a000c001079a 0x207408f84ad0156)) (q (w 0x2ae23b89850df6 0xf22068c00301a1 0x283c16f411f81a6 0x13c405941ad8bd2) (w 0x7460c382a48363 0x1fd20f7c06d02f5 0x85c329421188c2 0x1fa41818d9500e6))))) (q (q (q (q (w 0x2cc2e48155097e 0x62c4da849a842f 0x36542ed844b098a 0xf40aa85110606) (w 0x85c6be80b3097e 0x8762e481ef0d56 0x35dc0ea84831b05 0x35f42d3821d0a36)) (q (w 0x17240f786ab042e 0x11145578152842f 0x1754419837c82a7 0x17a400c8ce90606) (w 0x1b42e480b302aa 0x85e0f78217043b 0xa120e0c1c10061 0xc0c2ed84b90fc6))) (q (q (w 0x169c1be8b5d02aa 0x702121c0b3042e 0x20a20d8c06d0362 0x62122c06d102a) (w 0x6c412fc245166e 0x17a41f9879b05d6 0x16ac18181ef00da 0x11b421b88410876)) (q (w 0xc0410b85a70486 0x97a0d8c0b302aa 0x6c416082e105b6 0x16ac121846d1082) (w 0x7bc03685e90b4e 0x5541818301042e 0x6f41be41b18166 0x90e3e38b0f170a)))) (q (q (q (w 0x256412185ab0381 0x1b410b81b102aa 0x169c010802f0166 0xfac16089568043) (w 0xaac1ce8956805f 0x29fc01780310072 0x20a401085a706fa 0x90c00c81ef11a2)) (q (w 0x85c0d8815512b2 0xddc2f480b300da 0x55410b81b112b2 0x25641bb40218166) (w 0x225c3e389ca805f 0x984036861b0336 0x5542f4802f0606 0xa22017c0210166))) (q (q (w 0xbc081886b033a 0x742017c0210b8e 0x112c24d8031880e 0x110c41786ab17ea) (w 0xe9c061810301ee 0x5540ea8d831026 0x8401780398b92 0x30e4b38240805f)) (q (w 0x840858007050a 0x10ec1fc4103805e 0x40e0aa80b30206 0xe041b08a090145) (w 0x167416b824506a6 0x11a4420818b1452 0x3fc00f844b08c2 0x17a414c80191052))))))) (q (q (q (q (q (q (w 0xbc0168931020e 0x5540a1806d0042 0x12e421f401f8166 0x40c00f85db07de) (w 0x84017802d1262 0x7e03681550166 0x222a051caff0951 0x7c01082890a1a)) (q (w 0xa1a081c1550166 0x3042ce85d71532 0x7e0818155003e 0x17a4001822d12d9) (w 0x2ce401841038002 0x1bcc05140318002 0x40c018872308c2 0x1e4155865305a2))) (q (q (w 0x1a44060899f00e6 0x13cc3558bf51b2a 0x1b24392803d15ee 0x24c400f81d51b06) (w 0x42c083802d01fe 0x554010802f0026 0x4e03685c90166 0xc2410e81e107f1)) (q (w 0x7e05981550026 0x131402085990935 0x7bc07e82390896 0x2cc0aa81d5003e) (w 0xa2200fc0130b92 0x4c00f81e302a2 0x2b22009c0b302aa 0x1914056401f873e)))) (q (q (q (w 0x230a010c2ad058a 0x7ec16e402f935a 0xf3410a8c908063 0x306559856c8147) (w 0xd5c109844d0ca5 0x40e05181010e56 0x13b428d88610e5d 0x194c1ae8103061a)) (q (w 0x1cac1ab85ed0426 0x3b42d180a30202 0x3040ee863b1836 0x35244a140ed879a) (w 0x77424c8b2e8207 0x42e07683cd0182 0x166c1be8b5f165d 0x77431d80ed0216))) (q (q (w 0x2cba076c3cd0182 0x7741e6863b041e 0x3b446340c18182 0x2b2051c0a30182) (w 0x19c4381856d0206 0x4642d1810102e6 0xf34559863b0146 0x28c1378b2e8147)) (q (w 0xf34559863b041e 0x30634a89868147 0x754076c0a3004d 0x40e1fe83a08203) (w 0xd7a085caab0d7d 0x137c3bb41438146 0x7fa0b9c44b08c2 0x66e1e6826d0a5a))))) (q (q (q (q (w 0x6043bb86fb0cc1 0x1a7c35d8d530306 0x8ac4b686ba8363 0x14ba0e0c0a30e56) (w 0x5cc2ed89a309d2 0x83c10983530716 0x3cc1ef83a1055a 0x1ddc2d3875f1b02)) (q (w 0x6c42cd87931332 0x4f40e086830d76 0x6c638a8147029e 0x9a0e0c54101d9) (w 0x78e05181d19afa 0xc0c0f7caf30a31 0x35f409187d50f32 0x1c540a7872b0456))) (q (q (w 0x35f4013837d079a 0x3420ffc0a3029e 0x1d4453a807900fa 0x7543c981730f76) (w 0x1d7c07980270796 0x10a436f80b701a6 0x1aec0a780cb0192 0x7fc1e68715028e)) (q (w 0x1d4203cc0a30002 0x235c0b987bb02fa 0x9c1e581d50f26 0x53c06580c900f2) (w 0x1c543c281470d76 0x1e605181ff079a 0x6043bb85490cc1 0x1a7c35d8d530306)))) (q (q (q (w 0x32c6c3879880fb 0x4f403e80790faa 0x34c6c040b7828e 0x2dc3bb82a50376) (w 0x1f543cc87bb0896 0x32c0ff807d00f2 0x46403cc13d028e 0x1e42d481b0816f)) (q (w 0x1c5465a875e81a3 0x34400c83cd0b4e 0x1cac0a386bb0246 0x28c2f28079029e) (w 0x74405b4079816e 0x1e60518079029e 0x1dda05bc3cb01d9 0x1aec03e818708c6))) (q (q (w 0x9b410c8cd481a3 0x3cc0688262829f 0x62424040d18d76 0x344341814f0cc2) (w 0xbdc03c84430896 0x36043bb875f0d76 0xbdc03c882f01a6 0x110c22584de81a3)) (q (w 0x1d7c17b8079029f 0x6ec06987770f26 0x1184690877682fb 0x1e42218b471b2e) (w 0x5f2068c0d105ee 0xbdc03c80d1105e 0xa92068c7150376 0x964068417d9b02)))))) (q (q (q (q (q (w 0x6c626d878481a3 0x1e620e8c0a30aa1 0x92c11f41ff8b52 0x9a10bc3cd01a2) (w 0x169c3cc41ff83fe 0x15aa116c027043b 0x8e605186d11afa 0x90e3c581c90e55)) (q (w 0x8dc47484e50bad 0x33403c86d1042e 0x12e42eb423781a2 0x33411b84490512) (w 0x2ea122c21700f2 0x324c6c040bb8146 0x10dc4c983f50b36 0x97e3af838f0746))) (q (q (w 0x35f400583331a4d 0x8e2131c38f01a2 0xa442d480d100f2 0x7243c5423980f2) (w 0x28c12180188393 0x90c13186d08487 0x344395822b00f2 0x211436d86ba8487)) (q (w 0xe9c3af80c700f2 0x9be586890c84c7 0x1e455680c50ad5 0x8ac13140c58146) (w 0xf3438a80d10e56 0xd240ac8d8084c7 0xf74156825f0b36 0x3cc13180c511f6)))) (q (q (q (w 0x211435d83cd0e2a 0xe8c063838f00f2 0x3161d3875f019a 0xa1a063cac71345) (w 0x90a066c0cd00f2 0xf3438a80cd018a 0x31436881c8818b 0x28c395801900f2)) (q (w 0x274073826e819b 0x314368800b108a 0x1cac11580cd00f2 0x342066c0a301a2) (w 0x1a0c074872b19ea 0x31410b80cf01b6 0x33e06686bb00f2 0x33c06dc0e719e9))) (q (q (w 0x3b2067c72b01a2 0x5cc3c940e98faa 0x169c3af859b0886 0x1f4368851301d2) (w 0x1e406280cd019e 0x31411c40cd81a2 0x8da066c0cd0e2a 0x1e4143820f197e)) (q (w 0x144c368857b019a 0x28c0688079018a 0xf3c2ce8a98818b 0xa1c12281dd0686) (w 0x3440f180cd80f2 0x3140d88750819f 0x28c06880cd1afa 0x1e441541738b52))))) (q (q (q (q (w 0x1e642cd8d808363 0xcd41ef41c9818a 0x33520f1c0f3052e 0x84c330421784da) (w 0x1d440e481e30312 0x6c43bb875f0d76 0x3140678cb30032 0x7fc38a41b18146)) (q (w 0x3346be80c50362 0x33a0d8c0a301a2 0x6c606281b1043a 0xce000803300c1) (w 0xeec030c5a70ebd 0x33d406280cf0f32 0x1c54066872b01a2 0x1e40d8885d02e6))) (q (q (w 0x33608c879e80f3 0x2c2068c3950529 0x207425580ed082e 0x366422587cd0eee) (w 0x4cc03c8007110e 0x21ec3b6417390ba 0x48c3cc811900c2 0x1e400388871b32)) (q (w 0x3664013817310ba 0x217403c8007110e 0x6c640e80618146 0x1a7c0c787cb0cc1) (w 0x1e7c21241c98eee 0x28c3f8809d0032 0x1c443872b0eda 0x1d7c42e85a700f2)))) (q (q (q (w 0x1ddc0dd817c83ff 0x7240ff83d701a2 0x1c44380f50eda 0x5cc42e813300f2) (w 0x1e62068c1b10eee 0x34403040f58232 0x464467879880c3 0x33d438a40d1819a)) (q (w 0x4cc011872a8267 0x3443af83cd0776 0x4ce2d5806180c2 0x1e7a0b9c21d00c1) (w 0x2bcc291417d8b4e 0x4ac2f2809d0b4e 0x2de40be876d0d3e 0x34403c80070456))) (q (q (w 0x5cc099871500c2 0x184228817c81a3 0x184068872a80c3 0x1db42e7802700c3) (w 0xa1a068c0a300f2 0x4ae068872b028a 0x1c095835f04f5 0x1cac03080790016)) (q (w 0x10e2030c0a301a2 0x121c39540d18276 0x1e43b680d10257 0x1e7c59b87d481a3) (w 0x22dc12e41338232 0x10d4111838f0277 0x71c177850f04fe 0x4643ea85230bf6)))))))) (q (q (q (q (q (q (q (w 0x1f6c06685e5025e 0x344099872b01ea 0x1e43b6800704a6 0x2cca097c0610d76) (w 0x4bc5728b2b0f36 0x2b92097c0d101ea 0x134401b413385ce 0x1e4c3af87fd1172)) (q (w 0x57c238832d006f 0x5ce0518185065e 0xd9c24b88c3006d 0x1a0c0c28173095a) (w 0x23c3308b2b0266 0x3d419780cd025e 0x57c03086bb01a2 0x96438a40378146))) (q (q (w 0x4cc5954037806e 0x3343cc8504819b 0x167c3c980a90d06 0x16ac3af80370b52) (w 0x1e43b680610d76 0x50a068c0a30e56 0x1e406886e71a52 0x28c16e40d1806e)) (q (w 0x4ce1ca828e825f 0x1e2c11588710e55 0x70c07889e50032 0x1ef41b383250ea2) (w 0x230c204832d095a 0x2cac11640f18146 0xdc03c815501e2 0x2ac34180d10e2a)))) (q (q (q (w 0x34605180610d76 0x1d7c23b80eb0955 0xdc03c876d01a2 0x18435d80ab0d06) (w 0x2ae67a872a806f 0xcdc27f84cf0a89 0x159c0ee872a81a3 0xd4404f81fb01a2)) (q (w 0x12a430b875106ea 0xfd415682d5066e 0x112c229845505de 0x21ec37e8bcb07c2) (w 0x2c00383d7072a 0x9c34f876d0efa 0x1e401b8ad102aa 0x405180610d76))) (q (q (w 0x18403c883881a3 0xdf405587d5006e 0x28c03c8155004e 0x5f4068875f0b4e) (w 0x55401380d10ebe 0x6fa055c0a300f2 0x8741d440d19966 0x3cc3af80790eda)) (q (w 0x28c03086bb0156 0x8fc0ab801e81d7 0xf541a28595166e 0x324c1cf80dd07e6) (w 0x1c20885a70952 0x7c01f83a8803f 0x1e40aa876d025e 0x3ac2d380e704a6))))) (q (q (q (q (w 0x2ac079875f00c6 0x28c01b80610d76 0x7c3ea83a8803f 0x1d7c2d380790eda) (w 0x18435d80ab01e6 0xf3438a401f8146 0x1cc1574037803e 0x3d4079864506a6)) (q (w 0x2b9438a84ad0ea2 0x1db43be86df079a 0x10443af82ff0cc2 0x18435d84ab07ea) (w 0x4aa039c03700f2 0x1db40ac81dd01ea 0x1cc03c846f095e 0x2ae01b88d707ae))) (q (q (w 0x6ec05585810c21 0x1cc01b88d707ae 0x3664518802280e7 0x1ff426888b88047) (w 0x4643c281bb0f26 0x1c5401380d30ebe 0x1a0c01180a3079a 0x8e01b807900e6)) (q (w 0x802013c0a30405 0x28c10240378146 0x2ae051825a80e7 0xa06ec0a3144d) (w 0x422d40038002 0x3c6000860c81d7 0x214a095c0010c2d 0x430c41578002)))) (q (q (q (w 0x5f605183a882e7 0x620d8c0011495 0x409640198146 0x4b605188b88003) (w 0x352a0e1c0a30919 0x28c54241c98146 0x806051826a83ff 0x1ba101c0a30a51)) (q (w 0x28c023406f8146 0x816051858c808f 0xe3210ec0a304ad 0x28c0f342238146) (w 0x38605180e083cf 0x3b2018c0a30061 0x25431740a38162 0x49e0b78126845b))) (q (q (w 0x1f82029c00b00a5 0x6a40db4237879a 0x2fe0d480be836f 0x29a0d4c3cd11d5) (w 0x14d419e40a78b3a 0x8fe2ae80ec8473 0x64121cc0f01d9 0xc1400584ea848b)) (q (w 0x1baa129c2590b56 0x94e12985ab0b52 0x20cc002805b0a45 0x2c2c1298095060a) (w 0x2c2a12bc095060a 0x17ec21084e70dae 0xc14002809504ae 0x95e079899c812b)))))) (q (q (q (q (q (w 0x3b212cc3051615 0x5ac67d425b8226 0x96402780930106 0x164c1e38ad284bf) (w 0x118c22081670956 0x9640278305075e 0x117c6ab404f84be 0x13c3248ae503d6)) (q (w 0x964049808304be 0x7ac22f81d2809f 0xe740ac416788c6 0x97c0b38441095a) (w 0x24c0418305009e 0x9f4112404f84b2 0x59e230885682b3 0x8940e9cc0f008d))) (q (q (w 0xc141b785a706fa 0x91212fc0950032 0x2c2758119012a 0x2bea122c30504be) (w 0x21040fb88fb055a 0x20c1228cf119ce 0x59c02782590126 0x1114129825f015a)) (q (w 0x13e1828449071e 0x564027825f03b9 0x97c00584eb0892 0x1564063404f860a) (w 0xc141fc897a8107 0x31e027805500b6 0x1baa0accc2301d9 0x13c0a8815901a6)))) (q (q (q (w 0x25400c80c7181e 0x56667381ec818f 0x255a0b3c119018d 0x1ae411284b3123e) (w 0x6425085030456 0x94c354879d012a 0x52c3558055060a 0x5620fbc04f02a2)) (q (w 0x1aac0fb8489039a 0x52c0a8805b012a 0x566182804f018e 0x1c4c381855d03d9) (w 0x2544ab838f11f6 0x5641a882ad0f3a 0xc140638833015a 0x59c611825300aa))) (q (q (w 0x89204ac04f02a2 0x31c1a8809509c2 0x13e182804f00aa 0x6840278c6d1a65) (w 0x3b204acaaf009e 0x2f2c08c40c78a6a 0x148455b82fc82a3 0x2bc076415986d2)) (q (w 0x7de2d383c882cf 0x89632e81910cfd 0x178445a80bf01c5 0x2fe1e681b704ea) (w 0x68404b8509056d 0x211c03481650806 0x33442ba838901c7 0x93c125842f0aaa))))) (q (q (q (q (w 0x297c45e80df072e 0x2fc23d80410376 0x124c1e68647185a 0x27dc1818094817f) (w 0x22c04e8654836f 0x9164958db48117 0x22c32a88cf108e 0x14d410a86608497)) (q (w 0x45c616824b04a7 0x892125c2130322 0x1f6433085330592 0x1fe410a8db5026e) (w 0x22c32a88cf108e 0x92c1098c2d0322 0x6441098253022e 0x92e08b84931682))) (q (q (w 0x45c20f821f0d75 0x542129c0190a6e 0x41c3b680ad14c6 0x1f2c317890101ce) (w 0x1d440308847011a 0x14dc2a18117043e 0x1e7a0a8c3cd0032 0x34820a8c151043e)) (q (w 0x14dc08b8151043e 0x61c12582530032 0x307c05641518926 0x5ec32c80e715e2) (w 0x211c1e681911202 0x30da056c117185a 0x2b404c801101be 0x894423821b0232)))) (q (q (q (w 0x54461686550cc2 0x150c29b854104a6 0x6440c3824b0032 0x3a008c493022e) (w 0x19ac34180df0436 0x2b629b88470022 0x18bc10d805f1a5d 0x211c63481a10a6e)) (q (w 0x4dc69740df8032 0x18bc0d0821b01be 0x14dc42380ad18d2 0x31a431f40ad8032) (w 0x211c00880ad0d02 0x2fc27c40ad8aba 0x2b605686d91252 0x1a0c29982c90cfd))) (q (q (w 0x3e40158c6f042a 0x1fe40bd8db5026e 0x211c056809d119e 0x85434140ad8022) (w 0x19d42a185350032 0x35c666817a817f 0x5c424a80190a86 0x14d431740bf817e)) (q (w 0x25c63480df912e 0x302209bc2150122 0x32cc10d815184da 0x4de09b80190a86) (w 0x150c0b8c2150031 0x21d433a8683044b 0x4405680bf026e 0x86c1368192815b))))))) (q (q (q (q (q (q (w 0x1aea0c9c493083e 0x30da125c6610312 0x107c0c4826d041e 0x92c29b80190926) (w 0x6415480ad0326 0x107c0c9824b0a6e 0x2d2056c493015a 0x2b4616826d0436)) (q (w 0x23b40438488816b 0x1fe4615805d00b6 0x22c36c8087919e 0x6432e865f0caa) (w 0x14dc29985310a6a 0x2b431e8c2d0cc2 0x274043408b816a 0x1a6c34e86930db2))) (q (q (w 0x14cc29885350032 0x22c0c7869f0a6e 0x2b431e8c2d016a 0x22e46785b4810f) (w 0x3462056c3590211 0x29d43fe40b581e6 0x118427741098d06 0x7860f08a9284a7)) (q (w 0x966448851f10a9 0x1db212fc85501d9 0x2792131c7470a6a 0x3314154426b8456) (w 0x1aaa137c213041e 0x44076427599b2 0x9f664f8a5e84f7 0x1b42020c0d30082)))) (q (q (q (w 0x102147c3a7027a 0x21c07640418b3a 0xa5610c8c288523 0xbe15a8b43005d) (w 0x13da14cc5c901d9 0x103c0ed846b1032 0xdcc3f789d7081a 0xa766b780ec8537)) (q (w 0x12aa14fc4111015 0x10414f841102c6 0x307400c416381a6 0x30ec60282130922) (w 0x169c069826d0432 0xa7e02083cd0afa 0x9c2150c26d0081 0x33ec02080f700a6))) (q (q (w 0x26c2029c163053e 0x2ecc4b740f783ea 0x32c007806713fe 0x5b402880f704e2) (w 0xa7c67d804102d2 0x9c2028c2a102c6 0x19e67d8141027a 0x32e20980ff16b1)) (q (w 0xfcc1d3806504e1 0x14c033812105c2 0x10423384130196 0x1440b1829f19f6) (w 0xa340fc85a480cb 0xfcc0b280d3014e 0xa9c20982e1082a 0xa7c67d80410172))))) (q (q (q (q (w 0x19402882a102c6 0x64c614406780a6 0x79c06940b98436 0x83c39180190197) (w 0x5946148ccb0eee 0x144090840b0656 0x14c03380b919f6 0x58c14f82a10082)) (q (w 0x2f6c3db832681ef 0x3dc125844b0b4e 0x9cc1fa82810172 0x10402980670242) (w 0x1441508163053e 0x5940cd815c80a3 0x33ec4d8806503ea 0x1040288163053e))) (q (q (w 0x24006827080a3 0xa7c15080b88013 0x584411405382c6 0x196a02fcd1700be) (w 0x1ad42d387730af2 0x58c14f83cd0afa 0x1960b182a1109a 0x17c0c480cb0ca5)) (q (w 0x19413780190496 0x14414f82a100a6 0x12f42ed40518082 0x9bc0298cd100a2) (w 0x58c14f8cfb00ca 0x6bc31340518082 0x1b6400c80538b4e 0x1fcc3f8805500da)))) (q (q (q (w 0x17c4d880a080bf 0x1fcc3f88055001e 0x29a032c82300bf 0x16410d847919a2) (w 0xf342be806500be 0x34c020805104da 0x27409b80ec80b3 0x30ac38f890680bf)) (q (w 0x1274007805f02b6 0x164228820f167e 0x1fcc3f8805501a6 0x166020805104da) (w 0x86400c800f00a5 0x9b402c87010a9a 0x1b407e83cd0afa 0x1443f987f100aa))) (q (q (w 0x241414640418082 0x14e0da802680a3 0x320202ac7d301d9 0x70400c40118022) (w 0x7e00f862e80b3 0x37a02fc4dd0a2d 0x7b2011c5350046 0x140c34040659a12)) (q (w 0x1040ee40678ce2 0x8dc0a38a428143 0xf2c05087d3014f 0x8641368c028143) (w 0x61c32f86810197 0x28605086b90312 0x284065827b0d01 0x22b2050c0a10522)))))) (q (q (q (q (q (w 0x772065c213043e 0x121c07687291462 0x21bc06580f78ed6 0x1f4c5a382368197) (w 0x86c60140ff8796 0x16143a7412184da 0x4f64678018826f 0x3fe13b80ff01d9)) (q (w 0x18fc02d85bf1595 0x2c436c88cf0ff2 0xf3409080ff115a 0x274012817a81ff) (w 0x7402883f2804b 0x5240a6863f0052 0x1fc407e87f301a6 0x9cc3c783fd0eba))) (q (q (w 0x6200ec3f510be 0xa636c8b3f015e 0xa40bb814d01ed 0xa607c80ff0e52) (w 0x217c31f8849026d 0x3fc394801d0052 0x76065865f0142 0x169c60781710fa9)) (q (w 0x1e3a014c0d3008e 0x1f4a028c3fd0376 0x1b6c3ae40cb83ba 0x8ac00e86b90052) (w 0x761e687130e52 0xa9207bcda1069d 0x77400e40fd8142 0x6f4637401d8052)))) (q (q (q (w 0x17641fe82b881ff 0x112c00e81bb0f1e 0x14407e80290eba 0x76014875d003a) (w 0x1e3c249859d173d 0xa600e8681080e 0x84c3c589110cbd 0xa601480a1042a)) (q (w 0x303a028ca310195 0x642c580ed0b36 0xc6c07540298052 0x14423684ee8197) (w 0x112c48a40eb8166 0xa43c784071426 0x101c152801d0d02 0x7434080290f1e))) (q (q (w 0x4ac318401d8142 0x3f63df86da8053 0x48635480a90e15 0x4ae3fe84d10259) (w 0x48209bccf101d9 0xacc3fe4121879a 0x57623f87208283 0x3b20b0c0f30e46)) (q (w 0x14cc24341638942 0x5961fe8d810f12 0x1e120b6c5390e25 0x32542b84187931e) (w 0x2600780088327 0x1c42007c0d10af9 0x1dda0cdc7150a66 0x1c520d7c7730402))))) (q (q (q (q (w 0x1c1a070c71301c2 0x1d5200bc0f3002e 0x42a0dec9b509be 0xd6c555410b945a) (w 0x12dc001863283cf 0x7b60a181188007 0xbbc1a988d30691 0x7d61ca88e3052e)) (q (w 0x28fa0fcc7c31435 0x31c3bb42018896 0x169c64a40c78e92 0x9be55583c88497) (w 0xf2205ac0b503ed 0x8ac2d382718db6 0x8b604d822c84e7 0x147c3d68841130d))) (q (q (w 0x12602481b684ef 0x9ee49d8841036d 0x1261fe844b0091 0x3b4124c2490e0d) (w 0x20d40f58ac48503 0xaf41b88348851b 0x1cbc26f87228523 0x137c0de8792853f)) (q (w 0xa86225829e837b 0x5bc1ee838f0662 0x11840eb85d8854b 0xa9e13480ec83af) (w 0x35720b6c16d0e21 0x255c15683c91b02 0x18bc5fb893111a2 0xc0c02780c5045a)))) (q (q (q (w 0xad624d80ec855f 0xc5a15bc7d5008d 0xb8c40b42b98a36 0xff46718186857b) (w 0xb060368a64830f 0xaf2024c04909bd 0x3cc08f42c59372 0xb6e02483c885a3)) (q (w 0xe945bd42dd81a6 0x1b72170c03f05bf 0xb844b28a0505d2 0x18da170c51f074a) (w 0x1b445ef82f70136 0x337c07642e7809e 0x27f41418a7e85d3 0x16e438e4283906e))) (q (q (w 0x6000817285d7 0x188c19e82b101e1 0x34ba078c64105f2 0x19c20b9c93f03e2) (w 0x1cbc076899901fa 0x7b42d383c90532 0x12ac4af883481fb 0xf3407e856e83e3)) (q (w 0x6207ec1010232 0x3f415a42b1822a 0x79c1098be881fb 0x79e39785a70792) (w 0xbac1ad827717d1 0x18840a942778166 0x116422b82ef02ae 0x9dc18c833b0896))))))))) (q (q (q (q (q (q (q (q (w 0x79c00c8ce906aa 0x3b401e85c50d22 0x3f414c87250e5e 0x3f60f6842902de) (w 0x3f607e8d9501d9 0x2aa0abc01d154d 0x462039c07304f2 0xaf207ec10101fa)) (q (w 0x126c05981a38346 0x12405941e781da 0x3f40f380ed1b06 0x4040a185a70792) (w 0xb4c06540fd8232 0xf7c14f8aab0772 0x3cc214815f1326 0x1cbc39284930792))) (q (q (w 0x112c2c183ca8197 0xa7c02482a5071e 0x1cbc24980f31326 0x8542ae40cb8196) (w 0xf3452b80fc82bf 0xf3438c83c90092 0x79c115827083cf 0x8d41ec870c83cf)) (q (w 0x79c1e48c4f079a 0x10ca0f3c11901fa 0x7b607e872902be 0xecc14682e30955) (w 0x7b418180490e46 0x79c39781190792 0x2bc0b841e78b4e 0xc6c000827e815f)))) (q (q (q (w 0x137c0fe81b305a6 0xe4c12b83df17a2 0x8ac07985e507ba 0x1c1c3aa800187fa) (w 0xf342a1874b0d9e 0xf3410a82328367 0x6cc00c8c4f0926 0x6ce1e481e701fa)) (q (w 0x1c743818c9503c5 0x3f41e684930366 0xca0d9c3c903ce 0xf7c01a8399066a) (w 0x954337897507ba 0x1a3c092822705e6 0x15dc10386510e2a 0x1b1438681f10a6a))) (q (q (w 0xf3411a87070e1e 0xce1e485e502de 0xd63a485350eed 0xca092c89d0ea9) (w 0x113a019c3c9189e 0x3cc1ee89eb0ac2 0x1cac1798b950ce2 0x1c7438187230a6a)) (q (w 0xf340d980330e5e 0xce1e481e701fa 0xca0d9c2090e39 0x2bd2019c1190b4e) (w 0x1c2c5e582550932 0x5bc1e685631086 0x169c1e48c4f0926 0xf220f1c03301fa))))) (q (q (q (q (w 0xf34381849302c2 0xcc0f1824b0b4e 0x78e08c81618926 0x1c0c42181f50e15) (w 0x79e1e48493079a 0x1b543b380010ee1 0x2a5420d4001994e 0x74000855b072a)) (q (w 0x124c10a80190aba 0x3f401981e303ce 0x92c0ae40018792 0xf240f380f30002) (w 0x4642d384930066 0x1d5405a87468003 0xf3400c85430e0e 0x6000803301fa))) (q (q (w 0x464000821502c1 0xf240998ae48003 0x1cac13585a70d06 0xf343bb87150eda) (w 0x6429b80010066 0x8041e440b581fa 0x1c2c53785a7090a 0x5761e682350e1a)) (q (w 0x8ac4f2881d00cd 0x642f288b10e52 0x250424f40678aba 0x8ac03385e50a3e) (w 0xcc00080b502ba 0x20844c3416181fa 0x1c8c1b9851f1012 0x2d40ae806702c2)))) (q (q (q (w 0x464000803301fa 0x48440e866e80cf 0x1c6438685a70792 0x9cc21940b5879a) (w 0x207413586788243 0xefc014415d8eca 0xb5426181ab062a 0x23ec2b484350836)) (q (w 0x8ac0ae8395194e 0x179426481f70053 0x405a812109fa 0x2d607e803302de) (w 0x33422581270861 0x2a4338412195ca 0x169c1e483950242 0x2d439787210e46))) (q (q (w 0x3f401980010bca 0xce08c8067042a 0xcc1e682730491 0xcc07e81b301fa) (w 0xf34139870c80cf 0x8d440040a98002 0x2a403380fd079a 0x14ea054c1f7189e)) (q (w 0x19c054872307a6 0x464019800101fa 0x22b402340018b36 0x2c24044880c8067) (w 0x194c01082911262 0x92c39182750312 0xc0c214857d02de 0x19e02081a28043)))))) (q (q (q (q (q (w 0x128a010c2990041 0x1ddc31780870112 0x19c0108537018a 0x6400083cd009e) (w 0x36045e540218066 0x19840c286828067 0x112c0198add15ca 0x14dc395876d0cae)) (q (w 0x15f407980210286 0x40208057079a 0x2dca010c59b0032 0xa64019c7230312) (w 0x22601080678002 0x23c29880c5161d 0x45407f80870142 0x11b40c540a9809e))) (q (q (w 0x2a41818a0d012a 0x84000816f0112 0x84c004408983ae 0x15a004c20f04da) (w 0x15f411580410db6 0x84c0434095879a 0x50c04a87230153 0x25604480210002)) (q (w 0x354205ac08f1669 0x15a062c16f103a 0x3f62be804118be 0x3f607e81330955) (w 0x3fe1e6804100ae 0x60433880cd0d21 0x312066c653030a 0x2d4066808901fe)))) (q (q (q (w 0x8600080950042 0xf342be85c901a1 0x342044c0210002 0x2243918275007a) (w 0x41e6857d02de 0x2a401a40958042 0x64010800100ce 0xf340074067812a)) (q (w 0x2fd2007c0210002 0xf4348899902fe 0x40078155012b 0xe1a007c08900ce) (w 0x1184044c4ad130a 0x2c402083b30426 0x19c00780190532 0x98a007c0210002))) (q (q (w 0x10402b800f01fa 0x840338299079a 0x9b457c400f8002 0x3b2062c1850ce2) (w 0x3c0d98143087a 0x22c2007c02100ce 0x21a010c55d0142 0x9b405c4067843e)) (q (w 0x4007816f083e 0x194a050c00f043e 0x9fa05cc189043e 0x8ac2e4825703fa) (w 0xb343d7890b02e2 0x15f40b78299044a 0x40208057079a 0x23ca068c0a1001e))))) (q (q (q (q (w 0x5fc32986910706 0x50c1798671030a 0x4068800f0142 0x33610f80cc81fb) (w 0x3f406682250e39 0x400780a101a2 0x3e2e681568003 0xa9a000c0010231)) (q (w 0x743ba40a1879a 0x3c00080e8803b 0x9b41078c3a81a3 0xa3c04183c881fb) (w 0x11141c786270896 0x2f7c18186d10136 0x1ecc0768799009e 0xf343b987111152))) (q (q (w 0x48c068800102de 0x1e41168bde8107 0x3b4299879905ca 0x409181310106) (w 0x8ac0f7407981a2 0x363a041c30306fa 0x1e6404181bb05ba 0x20e1e680010336)) (q (w 0x9ac29980fd0cfd 0x1a0a04dc3cd0336 0x83c135809b042e 0x407683cd0336) (w 0xb0c26587b68137 0x19141d08105011e 0x34c1e4816501e6 0xb9404d81bb1b1e)))) (q (q (q (w 0x1e646b8819b0106 0x41e6807901da 0xcfc2ec407981a2 0x2a441df81b08107) (w 0xd6415983fb131e 0x26e3c08755037a 0x20e23680830f75 0x17ec225808f0525)) (q (w 0xb9c0418af702a6 0x1e2404d804f0606 0xf2427e800102de 0x61c5ed874c8107) (w 0x179404183fd0092 0x20e00083c903aa 0x1e4c1578ce30ea1 0xf2407980830f0a))) (q (q (w 0x20e0ea800101a6 0x26dc1b2891b1a61 0x19141d082ad06a6 0x366406983c90ab6) (w 0x2d22041c1d50106 0x1e9406982c30102 0x83c04187770ef6 0x40a040c1d50002)) (q (w 0x1c641e48049176e 0x204386870b01a6 0x1e42e481d50b9e 0xa03cc0d1079a) (w 0x1e409740038332 0x172416840818002 0x8ec3a640838102 0x1cc055807f04f2))))))) (q (q (q (q (q (q (w 0x26e2e480d2811f 0x23c62081871815 0x13641608072811f 0x12425987891882) (w 0x26c1e4808f0baa 0x23e0ea879f0032 0x1ec03b82290005 0xe03980ab09aa)) (q (w 0x1dcc3bb89470f4a 0x13b400140778b92 0x337c6cc89a5119a 0xf340418077011e) (w 0x1e7c00c80d109fa 0x7542e4800100f2 0x15ca001c0810b9e 0x34c1e488430092))) (q (q (w 0x1c3438a8d090e32 0x2042e481d50006 0x15f2001c0d1079a 0x2a400183cd037e) (w 0x6bc000812f0006 0x2420f40778002 0xaaa004c16f0426 0x1494036882917ee)) (q (w 0x2ddc1b180730546 0x40b78cfb021e 0x15f4020805701e6 0x2400c85e5079a) (w 0x34403b85c90b9e 0x30ea03cc0030312 0x1a6c23684ef14ce 0x301a03dc0010ed2)))) (q (q (q (w 0xf4458a84ef14ce 0x206695869308da 0x24c41558527059d 0x1f0407b408397ee) (w 0x20c0ba855b0546 0x1b403f80810f56 0x1e403d81b500e6 0x3cc000816f0306)) (q (w 0xf342be804100ae 0x2400c81d50bca 0xc03b85c90b9e 0xdac041407981a2) (w 0x1b45148071171e 0x1e420e894700e6 0x17942e480090032 0x15c2be80f300ee))) (q (q (w 0xf3406880030082 0x854001c00102de 0x1c60b680ec8013 0x1de00e8009047d) (w 0x1e6000837d0181 0x1ee1e685e107ed 0x24001837d02e5 0x34c040c00100ee)) (q (w 0x1e2454a84de8107 0x150404183c90376 0xc000808101da 0x1de004801900ee) (w 0x1dc3b9800900b1 0x85402c40778002 0xc03380ec80b3 0x1643b9406780ee))))) (q (q (q (q (w 0x19e001800100ce 0x34ac466807f00e5 0x1de2e785e51a12 0x5cc10d852b0d49) (w 0x242e480818a3e 0xe0018067001e 0x1c9c02c80010446 0x2d42004c0030002)) (q (w 0x210440980ef0576 0xc0c0a9822f1392 0xdf40aa803d118a 0x3c1178038801f) (w 0x55446280490792 0x754397816f06fa 0x19c41368b4c801f 0x1c8406983c90386))) (q (q (w 0x1794391800f05ba 0xc00481d50e5e 0x392007c001041e 0xe7415588130076) (w 0x2b453f83e5074e 0x55401e801318ce 0x26ec33885e506fa 0x1cbc395800f0e3a)) (q (w 0x4393800903aa 0x3cc1e480e70e46 0x11741e680030e06 0xae428840398006) (w 0xfdc009864105de 0x179439183cd06fa 0x1c9c276800f0e3a 0x240ea872f0002)))) (q (q (q (w 0x32545d7403b8006 0xe401d80d30792 0x1c8c007871d05d6 0x75400087270e56) (w 0x53a01cc0030012 0x8f41e482f70192 0x2cc1e5801501a6 0x1c8c1e6803900a2)) (q (w 0xc00481d50e5e 0x1cac00981c88073 0xe400c81b50012 0x3cc1e480010e4e) (w 0x117400183cd0e06 0x17540aa403b8006 0x154c2ea404986fa 0xf74215829e80cf))) (q (q (w 0x1c8406983c9192a 0x7542f2804900ce 0x1263938019036a 0xc54026842d01e1) (w 0x263c4b58641077e 0x1c741758ce9136a 0x5bc27e803b0092 0x13b42f287230e4a)) (q (w 0x240ea872f0e56 0x1c0c01c8019036a 0x40018727079a 0x32415084428073) (w 0x34c11e83c905ee 0x14405983cb002a 0x7541e680030072 0xc01940158012)))))) (q (q (q (q (q (w 0xe61368a028067 0x6d4033803b8432 0x13b42f280330032 0x1cbc00087270e56) (w 0xf3438181d50696 0x1c8c00a81890ca6 0xce004800302de 0xcc024cce30e39)) (q (w 0x75439780010e4e 0x1c0c020805701e6 0xc3918015079a 0xf4411e40338012) (w 0x1441e580eb08da 0x5413a803d0066 0xc391816f079a 0x306432940158012))) (q (q (w 0x3c00c81b5043e 0xf3438180010e4e 0x5400180090bca 0xce10a849e801f) (w 0x312a026c2150029 0x134033c019036a 0x4393800f0e3a 0x2e400183cd0e06)) (q (w 0x3e00a80030e46 0x75464a80cb0e45 0x2cc02880d30792 0xc381800f0012) (w 0x1c8c3938049079a 0xf2407981d50e5e 0x3c00480b301a6 0xf3400187030002)))) (q (q (q (w 0xe0b780150b5a 0x104425584c501a5 0xc07980630792 0xaf2004c3cd0e06) (w 0xb12007c15501f6 0x3524161401581a6 0x1cbc27680d3103a 0x3b4007872703aa)) (q (w 0xc00089bf0e56 0xf340d68702801f 0x2600481d50e5e 0xc2a483e90ca5) (w 0x19c2024c0010e4e 0x1361e4872f0ffa 0xacc02680490071 0x1c9c10780d30792))) (q (q (w 0x1cbc1e687030002 0x24033804983aa 0x1cbc276800f0e3a 0x26fc39580ed03aa) (w 0x41e687270e06 0x349437983f68013 0xc1e68303102e 0x66c076400f8002)) (q (w 0x3b41368d66809b 0x279403540678002 0x83c033822b0006 0x14cc341406b8012) (w 0xa40ae848713ca 0xf2411580030926 0x2427e806700d6 0xf34026800f041e))))) (q (q (q (q (w 0x3e000812f0002 0x5bc1e6881d04a9 0x207400140298006 0x14cc095868280cf) (w 0x6e4305861e80d7 0x6c16c81c5094a 0x4b43fe811b0586 0x363c035867f1a8a)) (q (w 0x19c02683c901da 0x7ec06981bb0052 0x3c1978001079a 0xf2420883d88037) (w 0xa600180f300c6 0x26e412a81eb1aad 0xa42bb80d302a6 0xc0278001079a))) (q (q (w 0x6c097402982de 0x6e00081d10002 0xa200bc017023d 0x5e1e680170606) (w 0xf3400b80d31971 0x17240008014802f 0x56001801b0012 0xa600d809b0011)) (q (w 0x2241fa89a9106d 0xc2a484610956 0x5c00a80290792 0x6c00485c90b9e) (w 0x18e284825c802b 0x12ac4c28c55134d 0xa400a806788c2 0x56001801b03aa)))) (q (q (q (w 0x340c1618401023d 0x242e48003103a 0x466f89a509da 0xa600d80151b32) (w 0x340a035c3cd0b2d 0x123c2008d310df6 0x26c1e482b307be 0x36644d280291a56)) (q (w 0x173c00b801519be 0x4004801b0b92 0x85404f40098006 0x117c41a82e312be) (w 0x13c6388b8f036e 0x354076401586e6 0xc00480150002 0x6ec170401582de))) (q (q (w 0x28e4242401781da 0x40ac80ed007e 0x1e200dc0090006 0x56004801b002a) (w 0x240018001002d 0x4c4cb4015802a 0x1ec4de83531b2a 0x1fa425482bd03c2)) (q (w 0x147c24f8195077a 0xdf40aa84c501f6 0x179400480030002 0xa00bc01503aa) (w 0x36416f401b8f5e 0xbcc06984610a3e 0x540ea80090006 0x14ac5014029802e)))))))) (q (q (q (q (q (q (w 0x24014851f0436 0x742004c017002a 0xfda007c001001e 0x2402080030396) (w 0x3040078001079a 0x41be800f0036 0x6ec03582be801f 0x5bc076879f016a)) (q (w 0x40018009001e 0xbbc0218d50801f 0x27546ab821f0896 0x5643f780cd095a) (w 0x5bc162800f06e6 0x2402080030002 0x9b41658a6c801f 0x5bc25584630c92))) (q (q (w 0x400781d0802b 0x6464681be802f 0x15f40008017042a 0x3e00783cd0012) (w 0x1aa00bc0c50ca5 0x12438e40298376 0x1524033403f801e 0xc004804103aa)) (q (w 0xa0c3084043801e 0x10c00a80290c92 0x3c0b7820f087a 0x25200ac0030012) (w 0x3c00480030b92 0x3c0ea806a8053 0xa014c0290006 0x754004804100ce)))) (q (q (q (w 0x172c3294043801e 0x1a6a024c7270e3a 0x1cc5bb81b50302 0x20a4014807d0092) (w 0x5400c80430a92 0x4001816f058a 0x15f4020805701e6 0x3c2f283cd0012)) (q (w 0x173c0bf8696802b 0x2d437d803f1a06 0x5540ea806b0012 0x2b3a014c003001e) (w 0xa469880170302 0x5540ea806b0012 0x12200bc003001e 0x340c40e86fb00ee))) (q (q (w 0x5c00c81b5025a 0x400a8cdf1b32 0x10402b80f30006 0x3c1e680090afa) (w 0x2416680028013 0x28541d28a44802b 0x2400a81550a3e 0x3c0ea80030002)) (q (w 0x3e13480e88013 0x41e680090006 0x35bc0508002802b 0x2ccc1a389d48007) (w 0xa6c3f784ad03f2 0x6c00a401786e6 0x600480010006 0x36d2001c2130031))))) (q (q (q (q (w 0x233c4928ae901f2 0x2619780190d96 0x24a404c8ae91261 0x17540cb81a10db2) (w 0xf34181800903f6 0x1f62004c04f0852 0x1fe404e88cf048a 0x93c18e80e2802b)) (q (w 0x85445b827d0a56 0x56c59f8a73005a 0x153c0bd8237161e 0x1fe404e88cf041e) (w 0x6e0dd8119079a 0x1fe41a0805b0029 0x233c2a78db48053 0x1afc25082dc807f))) (q (q (w 0x10e0ea800119ce 0x12600480a70795 0x402480430d69 0x4b401d8d028087) (w 0x84c046895103fe 0x337c06983c90432 0x467c81550232 0xec4888d308077)) (q (w 0x55406983c907fa 0x1ce02189a5083a 0x202025c04b1341 0x366410f80778036) (w 0x5543e98cf900e6 0x1afa021c0010086 0x1adc2cd85a705b6 0x435a86bb0a66)))) (q (q (q (w 0x147c54689a280e7 0x3b4039893b04f6 0x57c44640738086 0x40398079803a) (w 0x72039c04301da 0x2403dc0150aba 0x13c02180ed00e6 0x1ee4154828a80e7)) (q (w 0x1adc00c85a70426 0x1ad435d85330a6e 0x1784019407d8002 0x2a1c1fe83e28067) (w 0xcc1be85a70792 0x1afc28f86b30d6a 0x732040c0010bc2 0x403e8081042a))) (q (q (w 0x1e4039804301da 0x1e6000804301da 0xe6c44d874507ed 0x1e7c04e803f02f6) (w 0x16fc489407d879a 0x1fe404582c900b6 0x327c10b8a5e80b7 0x36043b683e30896)) (q (w 0x16c00c85370eee 0x1f42d3859b0932 0x84c00d4081879a 0x3b404081190f3e) (w 0x6e03c80730086 0x20e019824706f9 0x1cc00d821f00ee 0x9b4088401b80f2)))))) (q (q (q (w 0xa40bd8bfb1066 0x2c42d809100ba 0x7403d855d000a 0x10c07683cd0036) (w 0x3b2002c07900e6 0x13c024800900f6 0xf3400280010d52 0xf34684804c8037)) (q (w 0x46404080ec8087 0xf3468480010d52 0xf3468480e10086 0x10c68480588087) (w 0x1400d83cd0e22 0x6c0418042809b 0x8fc00e4059800a 0xf3410a8d0900b2))) (q (q (w 0x464002801b0086 0x2cfc3414005809a 0x74200dc0cf0c5e 0x9b424e4043800a) (w 0x360c24c89bb17ea 0x10c0ea8d771afa 0x10e0028799056a 0x10e021837d0065)) (q (w 0x13600084a104bd 0x263a02ccb3f0c6d 0x3b46ca8d7d096a 0x37a02ec5a70b36) (w 0x5dc3618b3d028e 0x6cc06d8cb30032 0x14021804d00ba 0x9b)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523743),(1,1187886),(2,123159195369504),(4,1058466322848366751),(6,12081004683),(7,8855491124152327684278),(8,8265069147571167174681),(9,118205755318287),(10,8634008573885262585994),(11,8892384612299747049679),(12,1425454),(13,594277414002683006911809175576),(14,15705309290),(15,72543850833281343355224119),(16,1053965469784858657),(17,72543851139528318314733647),(18,116012369698975),(19,60476293955598),(20,579425459663898573357362569375),(23,15101255825),(24,131956831371311),(25,1085496717980680307),(26,1080987069696565344),(27,60476293988366),(28,981886984892129403),(29,8043712763524543373367),(30,102265118482547),(31,71032878336978560576905350),(32,1761313),(33,8671005665715569975328),(34,313095504809186275352397138723650315337863),(35,15704416366),(36,986402130331164795),(37,132506923589746),(38,4868360204402791440532820583702560),(39,14698537099),(40,15705260155),(41,495452587550957582),(42,128657491705966),(43,14362001441),(44,74959857892689270365307000),(45,8671010159969080565919),(47,71335294376443485124878506),(48,131952066846832),(49,73753219811644692762083442),(50,8043618185730996002870),(51,1117016417344602264),(53,136354542624882),(55,69521499588924900933034031),(56,1053968768856703030),(58,120408268595339),(62,72544220182534118391570543),(67,79172287078433),(68,8855450586256848289936),(81,131957100494970),(82,529893348768790960947879149655),(87,132506856308847),(88,131957100494959),(89,15704481907),(91,15704932462),(93,131955221184634),(94,100067303481398),(95,7600774717030280323096),(97,990891985593319539),(99,1080987069696655456),(105,1761394),(107,87421711663243),(110,67077793390671),(111,8855364977177434046575),(116,131957100691578),(118,999534),(122,131955220693103),(128,16711630958),(132,594280739692353545168791199799),(133,614090802635495674542060470302),(134,8670960626972396986483),(137,128654806835287),(140,1892466),(146,9150512885652033036366),(148,1008892088639684641),(150,47832447107097),(154,6862891436133170233377),(155,1053944579600793654),(157,8338874177305969885298),(158,113810124988462),(159,123157383340128),(160,4464575984433388511257),(161,14630674542),(168,113261241638990),(170,14630740083),(175,16174145643),(177,837756399827927070),(179,128656685875247),(181,120407060594828),(184,1974318),(190,7718420571),(201,614090803299830722704764780576),(205,1080990366620835894),(206,94018043199622),(207,98416089710726),(210,95117554827398),(211,99515601338502),(212,963857741633405062),(221,2039922),(224,8188125231),(231,9150621006132178460726),(232,131956832059514),(233,128658296430639),(234,16711630971),(235,15101288563),(237,1085495068377948360),(238,1753275),(242,136355281010803),(244,1053937981860438154),(248,123709756735633),(257,8188157999),(258,8188207151),(261,62265066808017147323080719),(264,129207717552343),(270,126457662619695),(283,12483715218),(284,508950743660150798),(286,837769598330101906),(288,819754100241612915),(289,128658296487983),(297,123709756448882),(300,1067466371988578334),(301,128654806728791),(303,1080977170870779934),(304,12550594707),(305,1080983771161682010),(306,136351522848888),(307,2031799),(308,1053966020346560635),(311,963836847220981792),(318,16644800664),(320,1080977172481392694),(321,1058469622188712050),(330,123157383094368),(331,53332220182560),(334,128658297176186),(339,1053966020346560622),(340,96217871884318),(344,128657893621806),(346,1008908578830794848),(347,131957100691571),(350,1058469622188728524),(353,8121024600),(358,16175079643),(363,1892539),(372,1035947773545791590),(374,120407194837142),(391,69520835334965726346870798),(393,594280740356679555341418758231),(400,1058442130371051659),(401,36574175471421786570547247),(404,1117024660661403792),(422,62129789796432),(446,15436898419),(447,69520872494198690998509615),(453,1080987069696835665),(456,977381185167450166),(466,129757473316978),(469,4464621025927757422624),(473,8670983144970533838963),(474,15839469781),(475,66196326418216262443458710),(484,1753174),(486,183),(497,436899747497443360),(507,1117019165787865203),(508,129207046324394),(522,8154433776309922652310),(526,1008926175781675104),(535,1933493),(542,1013430325164859507),(547,842273196212371571),(550,62129386938385),(565,121510599155912),(581,927828392308236318),(584,842273197957398643),(588,136355213844595),(589,1008908579367706720),(592,837756400364838942),(611,12550660250),(619,436896997979717657),(629,8080637785666051260531),(633,837769594504372278),(634,711635818246692894),(636,114363102060679),(645,8670987639217533599824),(654,123709353599116),(678,118208171483271),(679,8671005642625087955083),(699,123707273224246),(702,12214255649),(707,1058442130840871051),(708,1058466323318284403),(726,132506184826913),(728,12550611089),(741,4169428079254035619857),(752,2040049),(759,123709488226508),(776,123709622419609),(787,1035908187906162790),(791,1080944184179867760),(795,1116972981198831736),(799,1053922586415644778),(850,15235186860),(876,113810125037703),(887,16174710955),(891,1013423729102020743),(893,15100747921),(972,131956832059503),(975,131956831797359),(979,9150621011629736509529),(983,16175079631),(997,113810125013137),(1000,118210050646163),(1002,131957100691567),(1011,123709823869082),(1012,132506923581642),(1015,132506252411087),(1016,118208171548814),(1020,113811198828698),(1022,544983388365709337),(1024,16175079640),(1033,837749804301860922),(1035,15101264079),(1037,16711950543),(1038,15101190297),(1057,9150593984536427307062),(1059,113810125070475),(1077,842260551895662682),(1082,5866749241205663326232),(1086,8302030243598126940214),(1090,1013423729370587295),(1092,8301989710653403234502),(1094,1080992564033478686),(1099,927821796849270862),(1103,129205166882955),(1104,9150670557827942711496),(1107,680106771759169623),(1110,131957100232815),(1147,8053899350),(1160,508960090112655377),(1166,132505379938511),(1177,129207784169611),(1183,132506923581610),(1200,495421800352833550),(1218,15101296841),(1219,16175161564),(1220,131953946173615),(1224,968387730009702535),(1232,16376537323),(1234,119859250684024),(1256,120407194837127),(1265,16175161461),(1266,30239925461017),(1273,15705366651),(1276,16175079639),(1281,981886985429155963),(1283,67628086231128),(1290,132506923573449),(1291,770176012574253070),(1294,508950193568473105),(1296,132503232151598),(1302,8855364983771751915550),(1305,981886983818403975),(1308,132506923507916),(1310,15101239504),(1333,1053962723153666195),(1341,1053955574717079606),(1350,132506990485703),(1372,1058466322848080019),(1375,120410080764051),(1386,100067639132214),(1388,544997684231807063),(1389,8670987648019868237962),(1422,1058470171944542378),(1423,120410080534685),(1439,96217938993287),(1443,120407194804371),(1453,1117015867252736089),(1486,436899197137412125),(1490,132506252288153),(1493,127004197142558),(1499,8855364996965891448886),(1505,1013426478418084012),(1510,87421443252359),(1514,66528037634136),(1517,66528037625944),(1519,1058466322848104590),(1521,680096875953184838),(1530,837753101829955608),(1538,12081004715),(1540,113261778665550),(1541,8486430115490425069607),(1555,74962256289213462839754830),(1557,47153494062834282639663137),(1558,702645114417979425),(1561,4243161012903638130713),(1565,126455918198886),(1578,9150688561780017922200),(1579,463918595744325646),(1588,87421711753363),(1625,131955220668463),(1642,131953476337776),(1647,1035947773545898086),(1651,1053944577990287390),(1656,1053944579600900150),(1660,981886983952359454),(1665,981886983549706264),(1679,7600761203479598972961),(1685,981897980947685454),(1687,8892389113697733558444),(1688,981886983012835344),(1691,120407194738827),(1694,47153715432770366409023521),(1711,995415378242396298),(1719,128658297176175),(1721,9150593984536293769305),(1728,9150666047630171045977),(1740,1080983769819603056),(1742,1085496717980688523),(1758,644071377401937999)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2539506 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1402680350569 0x1a9412889a0809b 0x13aa02ec21b0066 0x1ce005814b0612) (w 0x9f2026c05d0099 0xf8c349844b18d2 0x14d43aa83fd173a 0x2fa03bc39500c2)) (q (w 0x5e41c5815b09ae 0x6406f80970426 0x138c2c340799966 0x6403b80791266) (w 0x42c0a182631966 0x166c0c983c90002 0x1340aa80c70b4e 0x2882021c0050086))) (q (q (w 0x6940d388970a86 0x10e02e8042809b 0xcc25989e30ac9 0x2cc00280a28067) (w 0x57c02340778086 0x10e03b8043003a 0x451680d304dd 0x11c08086be808f)) (q (w 0x10c00286b50916 0x12c69740478002 0x11c025c21b042a 0x54461340478086) (w 0x8640a84077841e 0x244409686550cea 0xff403b80191816 0x1d443aa80d30792)))) (q (q (q (w 0x9b461d4077879a 0x18bc5e6810880f3 0x18414b838b1a6e 0x34c1e483fd0756) (w 0x14021804700ee 0xf241fe8bd480c3 0x366466f84ed01a6 0x18602180ed00c2)) (q (w 0x35ca02cc54f00b1 0x642e586650432 0x2d6c1368b4700b2 0xd6406983c9052e) (w 0x1843c48793134a 0x11c0768077079a 0xc4a023c0050086 0x186136813f052a))) (q (q (w 0xacc03087fd0cf5 0x1d243bd80d30792 0x10c00280470ee6 0x12c02181190202) (w 0x1407a40478086 0x10c0258043008e 0x1abc27a86b6808f 0x2da030c00119ce)) (q (w 0x35bc0308a6b046e 0x4646b780550232 0x10e0028043008e 0x2f2023ccf901d9) (w 0x141404061879a 0x1de1e6804309e6 0x34c14b81bb1085 0x2edc03b83cd0e1a))))) (q (q (q (q (w 0xf3402180050e1a 0x147c2178ad480ef 0x10c03b83cd0436 0xf3453d813680ef) (w 0x16002804300ee 0x10e40b83f50585 0x1aec35b853302c5 0xaa400c40778002)) (q (w 0x192c06983c90b96 0x1ee00086b70df6 0x1ec02380d300cd 0x14cc02186af00ee) (w 0x1afc35d86b709da 0x11dc13e40438002 0xfdc1088142808f 0x1f43cc4067879a))) (q (q (w 0x34c033c04300ce 0xfc51987f880ef 0x2060968d0280f7 0xba41e480ed036a) (w 0x1ac40e807b0032 0x19c02183cd0012 0x18c21f408380ee 0xaac62a83b50782)) (q (w 0x51c141823d0c22 0x94c25589850fce 0x280a031c3cd08c2 0x34c42e58019041e) (w 0x1bec0768d991a56 0x1dc03180830792 0x22e021826d00ce 0x10c03b806305d2)))) (q (q (q (w 0x2692046c00500ce 0x3b46958d030282 0x234174808f8792 0x10c03b808300c6) (w 0x1ea03bc00500ce 0x1e643cf806b0012 0x10c1e6806700ee 0x141e6800f000a)) (q (w 0x75440d81d0801f 0xaaa007c005001e 0x1ec37b80690a3a 0xfc107854f110a) (w 0x6a2035c3cd0426 0x228203bc1791466 0x200450a8a3906f2 0x1ebc14e407b8a3e))) (q (q (w 0x141e6807b04d2 0xb3400b408d801e 0x3c2f0808c802f 0xaf412c80ec801f) (w 0x1184108810d0bb6 0xf22046c0010942 0x205c2d383f5014a 0x45d583cd103a)) (q (w 0x128404686b304be 0x7a046c0011756 0x24c04c8019040a 0x2074023807700b6) (w 0x4640048155079a 0x84c05d40918b4e 0x24421e84610112 0x22608c85a70766)))))) (q (q (q (q (q (w 0x1a94602800d15b5 0x494619400d84da 0x25c00f802310ea 0x98c65980190642) (w 0x3402380770286 0x4642d384990792 0x50a006c0890122 0x6200fc1190112)) (q (w 0x7ec0f4402383be 0x2261068018808f 0x62048c1fb0f3d 0x7ec1104093813a) (w 0x25e0fd88ac812b 0x62022c1fb0089 0x262400c409b967e 0x27e0fd8bc2813b))) (q (q (w 0x62050c20f0031 0x7ec19440a3817a 0x29e0fd8312814b 0x62054c1fb076d) (w 0x221400c40ab8a9e 0x960128018815b 0x82030c0610031 0x16400c402183f6)) (q (w 0x5600a801880b3 0x6201fc03f0031 0xa400c401b8036 0x16e02d80188053) (w 0x6203ac0750031 0x10402b401980d6 0x1adc56c86ba80af 0x15c00086b50d7e)))) (q (q (q (w 0x16b4002406b800a 0xc043406b80d6 0x3b435b8541016b 0x1ad4002806b03aa) (w 0xfdc09d406b8002 0x143c02083cd046e 0xac016808906a2 0x9401f817b0db2)) (q (w 0x141e68093027a 0x211c409402580d6 0x3b401d813518d2 0x6d409686710db2) (w 0x24402b87230e4e 0x1ac0028009004a 0x211c0d280948057 0x92016c6d918d2))) (q (q (w 0xb434b403f8062 0x1964096818f1a06 0x10742e7803b036a 0x24015803f19be) (w 0x94035800500ae 0x6c276834c804b 0x1e6408b8b4700b2 0xc1c583cd0156)) (q (w 0xae236827c8037 0x6c03c402d8252 0x6e0508003005a 0x34c40c880391a05) (w 0x74400d8003083a 0x9403580050142 0x18dc191862e8037 0x2d1c1368bcd1812))))) (q (q (q (q (w 0x5da01cc2191a6e 0x5ea01dc14717c6 0xec69e808517c6 0x15c0158d1f0566) (w 0xe45ad806f1a6e 0x1402b8041079a 0x2744349403980d6 0xee32a8897031e)) (q (w 0xfe10582390c5d 0xfc07c8dbd02f5 0x2d1c02b803b0566 0xc3c0c786928077) (w 0x2c7c0bc806d18ae 0x15c01d83090296 0xe41c580a7005a 0x94035800500ae))) (q (q (w 0x2f34313402d8036 0x1a6a01ccd37168e 0xae33f818d0056 0xbb4236811d02d1) (w 0x19740c7869b0272 0xb43b9802b0072 0x3352015c06b000a 0x9b46b9826517b6)) (q (w 0xb610c80050082 0xe60da808103a1 0x34ac6cc85cb1a61 0x15c01c802d03a2) (w 0x3743a6402d800a 0xb43b9878519be 0x6e012801b0056 0x1041e683f70095)))) (q (q (q (w 0x3b200dc01b000a 0x1ac2f081bb00fa 0x17840e8801b03aa 0x5200dc01b03aa) (w 0x3a2012c029009e 0x15c53582370226 0x6c1e6802502e2 0x30aa014c00500d6)) (q (w 0x152015cc2d0136 0x1ac0128d6f0052 0x3b2012c01b079a 0x8dc12d40298092) (w 0x7429e802914d6 0x15c00d806b004a 0x9429e8055000a 0x3b200dc01b003a))) (q (q (w 0x435a8025816a 0x4e40b54029800a 0x30b45a3802a805b 0x1042c48069005a) (w 0x16c01a402b8142 0x21c08c83cd00ba 0x3b4002801b0006 0xc01540298052)) (q (w 0x554250849b00ea 0x1400081190052 0x9415840038036 0x6c002800313e6) (w 0x17410286ba8007 0x6c5d584a10006 0x8407640258002 0x40128ce70006))))))) (q (q (q (q (q (q (w 0x2f340264025800a 0x1d2433a8087168e 0x462a180111966 0x2fd45a38bcd1025) (w 0x126c09a8691031a 0x4407685c9007a 0x14020800900e6 0x9400d81190006)) (q (w 0x6c08c81430023 0x21c45387ca8053 0x32cc3b687771b02 0x4400280570082) (w 0x14dc012801b0232 0x46402e80030052 0x4600d859b0036 0x8400e85c501d9))) (q (q (w 0xe00280030022 0xe00181190035 0xc1e6857d0009 0x1606b80768007) (w 0x206c3d7808d0105 0x7c04140118006 0x44001881b0f5e 0x4600183cd054e)) (q (w 0x6e001807b0085 0xcc010c08d0005 0x6c5d584a10456 0x6e08080010d56) (w 0x3b466f808b011d 0x44001806700c6 0x1ec00780410036 0x17408c400f8006)))) (q (q (q (w 0xc00d800f003e 0xc1e682a70202 0x14cc01086b6801f 0x3c00086bb111a) (w 0xc00680668023 0x2074002400d8022 0x2b404980150bde 0x3404b80b103ae)) (q (w 0x160018011001e 0x1f5404880090031 0x12006c0030f32 0x4400681190b36) (w 0x1ec0014005801e 0x148402f400d800a 0x18440ed846b1112 0x28f425687ef174a))) (q (q (w 0x174002401186e6 0x5e00b8d6e802b 0x2bc00187af0009 0x56002800f002a) (w 0x3600a81190019 0x540068119002d 0x1784002800f0006 0x240324005800a)) (q (w 0x435487030336 0x73a004c005079a 0x113432886fb005e 0x1c4427680090e0e) (w 0x141e687190e2a 0xe4440040098006 0xf3400280030aee 0xe9404f88a0801b))))) (q (q (q (q (w 0x28c10d851f142a 0x43548009001a 0x261e680050006 0x140048cf100e1) (w 0x66c0808009879a 0x242f083cd000a 0x14dc0be870a8013 0xe44255806108c2)) (q (w 0x1c541e685770232 0x400286a90012 0x21f2000c003079a 0x12ac25780010a8e) (w 0xc2bb81190722 0x600283cd0012 0xa14064843b0185 0x1464001c0010512))) (q (q (w 0x16000802306fa 0x2600080d303b9 0x1615b83cd000a 0x2006c2310001) (w 0x8c000400f83b2 0x5e0a68000802b 0x200cc1490001 0xa1c000401b828a)) (q (w 0x864358000803f 0x2011c2890001 0x131c0004025813a 0xae22380008053) (w 0x2016c7d10001 0x2afc000403384c2 0xe61428000806b 0x201dc4910001)))) (q (q (q (w 0x774000403d913e 0x1060548000807f 0x2021c5b10001 0x3674000404985ae) (w 0x5c400280088003 0x5402880e8800b 0x9401d4005800a 0x160b88009000a)) (q (w 0x124002859f04ce 0x55400ac031000b 0x7cc023850d006a 0x1674005800503ca) (w 0x8c00f803f0482 0x9637780228017 0x2a01ac1c10d6d 0x9344d0400b804a))) (q (q (w 0x90c00a800b003e 0x285c011400b800a 0x2f7c3a64015800a 0x54002806d00fe) (w 0x4c01f403b8d6e 0x11c0298004808f 0x17940aa80b30076 0x4c00a403b8016)) (q (w 0xec35485e5007e 0xdfc01b400b8016 0x1054036803309f2 0x24741fb8a8d069e) (w 0xf3c2f08a390556 0x175c21d831f1abe 0x43f481c70bb6 0xdf4002893f0a3e)))))) (q (q (q (q (w 0x600580050062 0x179401f801312c1 0x140aa8b1d038e 0x10ec4c3401586fa) (w 0x7c43d340338fd2 0x27942af8a0707ea 0xee0aa80430cfe 0xd7450e82ef0a15)) (q (w 0x1d3447b803b0cba 0xf5c2f2837d0f0a 0x9c0da803f0b3a 0x1401f80130066) (w 0x540aa85e506fa 0xd4005c00b0002 0x4c0134015800a 0x6d42a0803f002a))) (q (q (w 0x2e002800b0d6e 0xe01f800307f1 0x4c00181c7006d 0x5540028541007e) (w 0x74c00587110002 0x12000c049000a 0x72001c0b302ce 0x2005c0b30406)) (q (w 0x6740114001879a 0x2ae400780408027 0x3e0aa80b3163a 0x2009c03d0025) (w 0xc01f8013005a 0x1c1e6802a8007 0x67401c40038006 0x169c10e4007833e)))) (q (q (q (w 0xc00b8155000a 0xc2001c03f0002 0xdf4006800f004a 0x140098049003e) (w 0x2c00080031322 0x64003400b800a 0xd3a003c0010036 0xb1c2a687f1008a)) (q (w 0x1c04c85a7020e 0x2c00183cd000a 0x2003c03f0002 0x1674052400b8052) (w 0x1401f802f13f2 0x44317400d800e 0x14f429b86270c7e 0x840ce817d0a82))) (q (w 0x6c001800d0db2 0x4003800b0032 0x9000a 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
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
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h80 h94 h95 h96 h97 h114 h123 h125 h126 h128 h143
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u92 := (R (R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1656 u80 80) u94 94) u95 95) 96) u128 128)
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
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
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u84 := (R u92 (R u88 (R u82 Z1007 82) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have good : Claims4 f s2539506 := ⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z1153 u24 24) u151 151),Z2233,Z3412⟩,⟨Z328,Z1490,(R u63 Z2388 63),Z3935⟩,⟨Z550,Z1886,(R Z2721 u181 181),Z4032⟩,⟨Z779,Z2056,Z2968,Z4149⟩⟩,⟨⟨(R u65 Z117 65),(R u88 (R Z1231 u84 84) 88),Z2270,Z3661⟩,⟨Z349,(R u34 (R u1 Z1669 1) 34),(R Z2459 u176 176),Z3958⟩,⟨(R Z613 u80 80),(R u98 Z1937 98),Z2782,Z4055⟩,⟨(R u82 (R u65 Z866 65) 82),Z2096,(R u127 (R u123 Z3055 123) 127),(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1285,(R Z2324 u111 111),Z3865⟩,⟨(R u65 Z441 65),Z1781,(R (R Z2539 u97 97) u114 114),Z3981⟩,⟨Z653,Z1985,(R u63 Z2824 63),Z4097⟩,⟨(R Z965 u84 84),(R u98 Z2145 98),(R u92 Z3113 92),(R Z965 u84 84)⟩⟩,⟨⟨Z249,(R u123 (R u92 Z1376 92) 123),(R u126 Z2358 126),Z3914⟩,⟨Z497,(R u98 Z1829 98),(R u123 Z2634 123),Z4010⟩,⟨Z704,Z2027,Z2922,Z4121⟩,⟨Z1065,(R (R Z2196 u59 59) u171 171),(R u63 Z3235 63),Z1065⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u88 Z1158 88),Z2250,Z3498⟩,⟨Z333,(R (R (R Z1497 u94 94) u95 95) u125 125),(R u63 Z2396 63),Z3940⟩,⟨Z557,Z1898,Z2732,Z4039⟩,⟨Z786,Z2061,(R u126 Z2992 126),Z4156⟩⟩,⟨⟨(R u65 Z127 65),Z1247,Z2276,Z3706⟩,⟨Z380,(R u98 Z1739 98),(R (R Z2482 u111 111) u128 128),Z3964⟩,⟨Z625,(R u98 Z1948 98),(R u126 Z2793 126),Z4060⟩,⟨(R u82 Z910 82),Z2109,(R u127 (R u123 Z3062 123) 127),(R u82 Z910 82)⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1306 18),(R (R Z2328 u111 111) u125 125),Z3896⟩,⟨(R u65 Z449 65),Z1791,Z2594,Z3985⟩,⟨Z658,(R (R Z2005 u111 111) u119 119),Z2865,Z4105⟩,⟨Z1025,(R u98 Z2154 98),(R u63 Z3137 63),Z1025⟩⟩,⟨⟨(R Z296 u66 66),(R u96 (R u92 Z1426 92) 96),(R u126 Z2363 126),Z3919⟩,⟨Z518,(R u98 Z1839 98),(R Z2643 u119 119),Z4017⟩,⟨(R (R Z720 u80 80) u94 94),Z2040,(R (R Z2938 u59 59) u185 185),Z4127⟩,⟨Z1072,(R u123 Z2204 123),(R u63 Z3240 63),Z1072⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u88 Z1212 88),Z2256,Z3632⟩,⟨Z340,(R u63 Z1568 63),(R u63 Z2402 63),Z3945⟩,⟨Z562,(R Z1903 u97 97),(R (R Z2747 u119 119) u125 125),Z4044⟩,⟨Z795,Z2065,(R u126 Z3003 126),Z4162⟩⟩,⟨⟨Z139,Z1267,(R Z2299 u173 173),Z3773⟩,⟨(R u88 Z389 88),Z1752,(R (R Z2487 u80 80) u128 128),Z3970⟩,⟨Z634,Z1959,(R u63 Z2808 63),Z4079⟩,⟨Z926,(R Z2115 u97 97),(R (R Z3092 u59 59) u188 188),Z926⟩⟩,⟨⟨(R u65 Z225 65),(R u92 (R u82 Z1329 82) 92),Z2333,Z3901⟩,⟨Z459,Z1799,Z2613,Z3994⟩,⟨Z664,(R (R Z2010 u111 111) u119 119),(R (R Z2884 u24 24) u184 184),Z4110⟩,⟨Z1051,(R u98 Z2161 98),(R Z3149 u62 62),Z1051⟩⟩,⟨⟨Z308,(R u92 Z1436 92),Z2368,Z3924⟩,⟨Z529,Z1854,Z2678,Z4023⟩,⟨Z761,Z2044,Z2946,Z4131⟩,⟨(R u88 (R u82 Z1103 82) 88),(R u123 Z2216 123),(R (R u63 (R Z3247 u59 59) 63) u191 191),(R u88 (R u82 Z1103 82) 88)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u96 (R u88 Z1222 88) 96),Z2265,Z3641⟩,⟨Z344,(R u63 Z1573 63),Z2453,Z3952⟩,⟨(R (R Z588 u28 28) u140 140),(R u34 Z1912 34),(R (R Z2752 u119 119) u125 125),Z4048⟩,⟨(R u18 (R u1 Z840 1) 18),Z2080,(R u127 (R u123 Z3045 123) 127),(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨Z174,Z1274,Z2309,Z3842⟩,⟨(R u1 Z417 1),Z1769,Z2513,Z3976⟩,⟨Z648,(R Z1979 u167 167),(R u63 Z2817 63),Z4087⟩,⟨Z940,(R u34 Z2122 34),(R u123 Z3099 123),Z940⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2344,Z3908⟩,⟨(R Z484 u2 2),(R u34 Z1815 34),(R (R Z2620 u59 59) u179 179),Z4000⟩,⟨Z668,Z2019,(R (R Z2906 u119 119) u128 128),Z4115⟩,⟨Z1058,Z2183,(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128),Z1058⟩⟩,⟨⟨Z315,Z1465,(R u126 Z2374 126),Z3930⟩,⟨Z543,Z1877,(R (R Z2697 u84 84) u114 114),Z4028⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z2051,(R u123 Z2953 123),Z4138⟩,⟨(R u82 Z1121 82),Z2226,Z3317,(R u82 Z1121 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1154 u24 24) u151 151),Z2235,Z3488⟩,⟨Z330,(R (R Z1494 u94 94) u95 95),(R u63 Z2390 63),Z3936⟩,⟨Z551,Z1892,(R Z2722 u181 181),Z4034⟩,⟨Z781,Z2057,Z2969,Z4153⟩⟩,⟨⟨(R u65 Z118 65),Z1235,Z2272,Z3665⟩,⟨Z353,(R u34 (R Z1729 u2 2) 34),(R Z2460 u176 176),Z3959⟩,⟨Z618,(R u98 Z1942 98),Z2783,Z4056⟩,⟨(R u18 (R Z900 u2 2) 18),Z2097,(R u127 (R u123 Z3056 123) 127),(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1288,(R (R Z2325 u111 111) u125 125),Z3866⟩,⟨(R u65 Z443 65),Z1782,(R u34 (R u18 Z2551 18) 34),Z3982⟩,⟨Z654,Z1988,(R u63 Z2826 63),Z4099⟩,⟨(R Z967 u84 84),(R u98 Z2148 98),(R u92 Z3117 92),(R Z967 u84 84)⟩⟩,⟨⟨Z261,(R u123 (R u92 Z1377 92) 123),Z2359,Z3915⟩,⟨(R Z509 u66 66),(R u98 Z1836 98),(R u123 Z2635 123),Z4011⟩,⟨Z706,Z2028,(R (R Z2933 u59 59) u185 185),Z4122⟩,⟨Z1069,Z2198,(R u63 Z3236 63),Z1069⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u88 Z1161 88),Z2253,Z3506⟩,⟨Z334,(R (R Z1499 u95 95) u125 125),(R u63 Z2398 63),Z3942⟩,⟨Z558,(R Z1899 u97 97),Z2733,Z4040⟩,⟨Z788,Z2062,(R u126 Z2997 126),Z4158⟩⟩,⟨⟨(R u65 Z128 65),Z1248,Z2282,Z3745⟩,⟨(R u88 Z382 88),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3965⟩,⟨Z628,(R u98 Z1949 98),(R u126 Z2794 126),Z4061⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u84 84) u114 114),(R Z2111 u97 97),(R u127 (R u123 Z3063 123) 127),(R (R (R u82 (R Z916 u66 66) 82) u84 84) u114 114)⟩⟩,⟨⟨(R u1 Z211 1),(R u92 (R u82 Z1316 82) 92),Z2329,Z3897⟩,⟨(R u65 Z450 65),(R Z1793 u97 97),Z2600,Z3986⟩,⟨Z659,(R Z2006 u111 111),(R Z2880 u184 184),Z4106⟩,⟨Z1037,(R u98 Z2157 98),(R u63 Z3138 63),Z1037⟩⟩,⟨⟨(R Z298 u66 66),(R u96 (R u92 Z1427 92) 96),Z2364,Z3921⟩,⟨Z519,(R u98 Z1840 98),Z2647,Z4018⟩,⟨(R (R Z721 u80 80) u94 94),Z2041,(R u123 Z2940 123),Z4128⟩,⟨Z1074,(R u123 Z2210 123),(R u63 Z3244 63),Z1074⟩⟩⟩,⟨⟨⟨Z88,(R u96 (R u88 Z1216 88) 96),Z2258,Z3633⟩,⟨Z341,(R u63 Z1569 63),Z2435,Z3949⟩,⟨Z563,Z1905,(R (R Z2748 u119 119) u125 125),Z4045⟩,⟨(R u18 (R u1 Z833 1) 18),Z2067,(R u126 Z3004 126),Z4163⟩⟩,⟨⟨Z146,Z1268,(R Z2300 u173 173),Z3774⟩,⟨(R u88 Z395 88),Z1763,Z2488,Z3971⟩,⟨Z645,Z1961,(R u63 Z2811 63),Z4081⟩,⟨Z934,(R Z2116 u97 97),(R (R (R Z3093 u28 28) u59 59) u188 188),Z934⟩⟩,⟨⟨(R u65 Z226 65),Z1341,Z2336,Z3902⟩,⟨Z460,(R u34 Z1800 34),(R (R Z2615 u59 59) u179 179),Z3996⟩,⟨Z665,Z2011,(R u88 Z2898 88),Z4111⟩,⟨Z1052,(R u98 Z2163 98),(R u126 Z3220 126),Z1052⟩⟩,⟨⟨Z309,(R u96 (R u92 Z1439 92) 96),(R u126 Z2369 126),Z3926⟩,⟨Z531,Z1866,Z2679,Z4024⟩,⟨(R (R Z771 u80 80) u95 95),Z2045,Z2947,Z4135⟩,⟨(R u82 Z1109 82),(R Z2218 u111 111),(R u63 Z3269 63),(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u96 (R u88 Z1223 88) 96),Z2266,Z3642⟩,⟨Z345,(R u34 (R u1 Z1663 1) 34),(R Z2456 u176 176),Z3955⟩,⟨(R (R Z590 u28 28) u140 140),(R u34 Z1916 34),Z2753,Z4051⟩,⟨(R u82 (R u65 Z859 65) 82),Z2089,(R u127 (R u123 Z3049 123) 127),(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨Z176,Z1280,Z2311,Z3847⟩,⟨(R u1 Z426 1),Z1777,Z2525,Z3977⟩,⟨Z650,(R Z1982 u167 167),(R u63 Z2820 63),Z4091⟩,⟨Z960,(R u34 Z2125 34),(R u123 Z3100 123),Z960⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1367 u59 59) u155 155),(R Z2354 u62 62),Z3909⟩,⟨Z486,(R u98 Z1826 98),(R u123 Z2622 123),Z4006⟩,⟨Z669,Z2020,Z2912,Z4118⟩,⟨Z1059,(R (R Z2191 u59 59) u171 171),(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128),Z1059⟩⟩,⟨⟨Z317,(R Z1470 u157 157),(R u126 Z2375 126),Z3931⟩,⟨Z544,Z1880,(R (R Z2699 u84 84) u114 114),Z4029⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z2052,(R u123 Z2954 123),Z4139⟩,⟨Z1129,Z2228,Z3318,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1155 u151 151),Z2240,Z3495⟩,⟨Z331,(R (R (R Z1495 u94 94) u95 95) u125 125),(R u63 Z2392 63),Z3937⟩,⟨Z555,Z1893,(R Z2724 u181 181),Z4036⟩,⟨Z782,Z2058,(R Z2990 u62 62),Z4154⟩⟩,⟨⟨(R u65 Z125 65),Z1236,Z2273,Z3670⟩,⟨(R (R Z377 u24 24) u136 136),(R u98 Z1735 98),(R Z2461 u176 176),Z3962⟩,⟨Z621,(R u98 Z1943 98),(R u126 Z2787 126),Z4057⟩,⟨(R u82 Z902 82),Z2102,(R u127 (R u123 Z3057 123) 127),(R u82 Z902 82)⟩⟩,⟨⟨(R (R Z193 u66 66) u84 84),(R u18 Z1296 18),(R (R Z2326 u111 111) u125 125),Z3868⟩,⟨(R u65 Z446 65),Z1789,(R u34 (R u18 Z2557 18) 34),Z3983⟩,⟨Z656,Z1991,Z2829,Z4103⟩,⟨(R u18 Z986 18),(R u98 Z2151 98),(R u63 Z3135 63),(R u18 Z986 18)⟩⟩,⟨⟨Z281,(R u123 Z1387 123),(R u126 Z2361 126),Z3916⟩,⟨(R Z510 u66 66),(R u98 Z1837 98),Z2636,Z4012⟩,⟨(R (R Z718 u80 80) u94 94),Z2031,(R (R Z2934 u59 59) u185 185),Z4124⟩,⟨Z1070,(R u123 Z2199 123),(R u63 Z3238 63),Z1070⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1181 u95 95) u119 119),Z2254,Z3517⟩,⟨Z335,Z1506,(R u63 Z2399 63),Z3943⟩,⟨Z559,(R Z1900 u97 97),Z2736,Z4041⟩,⟨Z790,Z2063,(R u126 Z2998 126),Z4159⟩⟩,⟨⟨(R u65 Z129 65),Z1251,Z2284,Z3756⟩,⟨Z383,Z1746,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3967⟩,⟨Z630,(R u98 Z1950 98),(R u126 Z2799 126),Z4062⟩,⟨Z917,(R Z2112 u97 97),(R u123 Z3068 123),Z917⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1323 82),Z2330,Z3899⟩,⟨(R u65 Z452 65),(R Z1794 u97 97),Z2604,Z3991⟩,⟨Z660,(R (R Z2008 u111 111) u119 119),(R (R Z2881 u24 24) u184 184),Z4108⟩,⟨Z1038,(R u98 Z2158 98),(R u63 Z3139 63),Z1038⟩⟩,⟨⟨Z300,(R u96 (R u92 Z1432 92) 96),(R u126 Z2365 126),Z3922⟩,⟨Z522,Z1850,Z2652,Z4020⟩,⟨(R (R Z723 u80 80) u94 94),Z2042,(R u123 Z2941 123),Z4129⟩,⟨Z1076,Z2211,(R u63 Z3245 63),Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u96 (R u88 Z1217 88) 96),Z2261,Z3635⟩,⟨Z342,(R u63 Z1571 63),Z2446,Z3950⟩,⟨Z564,(R u34 Z1910 34),(R (R Z2750 u119 119) u125 125),Z4046⟩,⟨(R u18 (R u1 Z836 1) 18),Z2076,(R u126 Z3010 126),Z4165⟩⟩,⟨⟨Z158,Z1271,(R Z2302 u173 173),Z3823⟩,⟨(R Z401 u80 80),Z1764,Z2499,Z3972⟩,⟨Z646,Z1964,(R u63 Z2814 63),Z4083⟩,⟨Z935,Z2117,(R (R (R Z3094 u28 28) u59 59) u188 188),Z935⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2338,Z3906⟩,⟨Z471,(R u34 Z1801 34),(R (R Z2616 u59 59) u179 179),Z3997⟩,⟨Z666,Z2016,(R u88 Z2901 88),Z4112⟩,⟨Z1053,Z2166,(R (R u126 (R Z3224 u125 125) 126) u128 128),Z1053⟩⟩,⟨⟨Z310,(R u92 (R Z1444 u84 84) 92),Z2370,Z3928⟩,⟨Z539,Z1867,Z2690,Z4025⟩,⟨(R (R Z772 u80 80) u111 111),Z2046,Z2948,Z4136⟩,⟨(R u88 (R u82 Z1114 82) 88),Z2223,(R u63 Z3270 63),(R u88 (R u82 Z1114 82) 88)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u88 Z1224 88),Z2267,Z3644⟩,⟨Z346,(R u34 (R u1 Z1666 1) 34),(R Z2457 u176 176),Z3956⟩,⟨(R u92 Z594 92),(R u98 Z1932 98),Z2769,Z4053⟩,⟨(R u82 (R u65 Z862 65) 82),Z2091,(R u127 (R u123 Z3050 123) 127),(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨Z185,Z1282,Z2320,Z3848⟩,⟨(R u65 Z434 65),Z1778,(R (R Z2537 u97 97) u114 114),Z3978⟩,⟨Z651,(R Z1983 u167 167),(R u63 Z2821 63),Z4093⟩,⟨Z962,(R u34 Z2126 34),(R u123 (R u92 Z3101 92) 123),Z962⟩⟩,⟨⟨(R u65 Z238 65),(R u92 Z1370 92),Z2356,Z3912⟩,⟨Z489,(R u98 Z1827 98),Z2623,Z4008⟩,⟨Z670,Z2021,Z2918,Z4119⟩,⟨Z1063,(R (R Z2193 u59 59) u171 171),(R u63 Z3232 63),Z1063⟩⟩,⟨⟨Z318,(R Z1471 u157 157),Z2377,Z3932⟩,⟨Z545,Z1881,Z2700,Z4030⟩,⟨(R (R Z776 u95 95) u111 111),Z2054,(R Z2963 u125 125),Z4145⟩,⟨Z1142,Z2229,Z3327,Z1142⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u88 Z1156 88),Z2242,Z3496⟩,⟨Z332,(R (R (R Z1496 u94 94) u95 95) u125 125),(R u63 Z2394 63),Z3938⟩,⟨Z556,Z1894,(R Z2726 u181 181),Z4038⟩,⟨Z784,Z2060,(R Z2991 u62 62),Z4155⟩⟩,⟨⟨(R u65 Z126 65),Z1242,Z2274,Z3704⟩,⟨(R (R Z378 u24 24) u136 136),(R u98 Z1736 98),Z2472,Z3963⟩,⟨Z622,(R u98 Z1944 98),(R u126 Z2788 126),Z4059⟩,⟨(R u82 Z903 82),Z2103,(R u127 (R u123 Z3061 123) 127),(R u82 Z903 82)⟩⟩,⟨⟨Z194,(R u18 Z1297 18),(R Z2327 u125 125),Z3895⟩,⟨(R u65 Z447 65),Z1790,(R u34 (R u18 Z2561 18) 34),Z3984⟩,⟨Z657,Z1997,Z2859,Z4104⟩,⟨Z1023,(R u98 Z2152 98),(R u63 Z3136 63),Z1023⟩⟩,⟨⟨Z293,(R u96 (R u92 Z1421 92) 96),Z2362,Z3918⟩,⟨Z512,(R u98 Z1838 98),(R u123 Z2640 123),Z4014⟩,⟨(R Z719 u80 80),Z2039,(R (R Z2935 u59 59) u185 185),Z4125⟩,⟨Z1071,Z2200,(R u63 Z3239 63),Z1071⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 (R u88 Z1210 88) 96),Z2255,Z3613⟩,⟨Z336,(R u63 Z1566 63),(R u63 Z2401 63),Z3944⟩,⟨Z561,(R Z1901 u97 97),Z2745,Z4042⟩,⟨Z792,Z2064,Z3001,Z4160⟩⟩,⟨⟨(R u65 Z130 65),Z1262,(R Z2297 u173 173),Z3771⟩,⟨Z386,Z1751,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3969⟩,⟨Z632,Z1958,(R Z2802 u114 114),Z4063⟩,⟨Z922,(R Z2114 u97 97),Z3071,Z922⟩⟩,⟨⟨(R u65 Z221 65),(R u92 (R u82 Z1328 82) 92),Z2331,Z3900⟩,⟨Z455,(R Z1796 u97 97),Z2606,Z3993⟩,⟨Z663,(R (R Z2009 u111 111) u119 119),(R (R Z2883 u24 24) u184 184),Z4109⟩,⟨Z1044,(R u98 Z2160 98),(R u63 Z3140 63),Z1044⟩⟩,⟨⟨Z307,(R u96 (R u92 Z1433 92) 96),(R u126 Z2367 126),Z3923⟩,⟨Z525,Z1852,Z2665,Z4022⟩,⟨Z724,Z2043,(R u123 Z2942 123),Z4130⟩,⟨(R u18 Z1083 18),(R u123 Z2212 123),(R u63 Z3246 63),(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u88 Z1218 88),Z2262,Z3639⟩,⟨Z343,(R u63 Z1572 63),Z2448,Z3951⟩,⟨Z565,(R u34 Z1911 34),(R Z2751 u125 125),Z4047⟩,⟨(R u18 (R u1 Z838 1) 18),Z2077,(R Z3015 u114 114),(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨Z159,Z1273,Z2307,Z3824⟩,⟨Z406,Z1768,Z2511,Z3975⟩,⟨Z647,Z1970,(R u63 Z2815 63),Z4085⟩,⟨Z937,(R u34 Z2119 34),(R (R (R Z3096 u28 28) u59 59) u188 188),Z937⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2342,Z3907⟩,⟨Z472,(R u34 Z1802 34),(R (R Z2619 u59 59) u179 179),Z3998⟩,⟨Z667,Z2018,(R u88 Z2904 88),Z4114⟩,⟨Z1057,Z2170,(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128),Z1057⟩⟩,⟨⟨Z314,Z1447,(R u126 Z2371 126),Z3929⟩,⟨Z542,Z1875,(R (R Z2695 u84 84) u114 114),Z4026⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z2047,(R u123 Z2952 123),Z4137⟩,⟨(R u88 (R u82 Z1115 82) 88),Z2224,(R u63 Z3272 63),(R u88 (R u82 Z1115 82) 88)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u96 (R u88 Z1228 88) 96),Z2269,Z3651⟩,⟨Z347,(R u34 (R u1 Z1668 1) 34),(R Z2458 u176 176),Z3957⟩,⟨(R u92 Z607 92),(R u98 Z1936 98),(R u126 Z2781 126),Z4054⟩,⟨(R u82 (R u65 Z864 65) 82),Z2094,(R u127 (R u123 Z3051 123) 127),(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R (R Z188 u66 66) u84 84),Z1283,(R (R Z2323 u111 111) u125 125),Z3854⟩,⟨(R u65 Z437 65),Z1779,(R (R Z2538 u97 97) u114 114),Z3979⟩,⟨Z652,(R Z1984 u167 167),(R u63 Z2823 63),Z4095⟩,⟨(R Z964 u84 84),(R u34 Z2128 34),Z3111,(R Z964 u84 84)⟩⟩,⟨⟨(R u65 Z239 65),(R u123 (R u92 Z1371 92) 123),Z2357,Z3913⟩,⟨Z491,(R u98 Z1828 98),(R u123 Z2628 123),Z4009⟩,⟨Z671,Z2025,Z2919,Z4120⟩,⟨Z1064,(R (R Z2195 u59 59) u171 171),(R u63 Z3234 63),Z1064⟩⟩,⟨⟨Z320,(R Z1473 u157 157),(R u63 Z2385 63),Z3934⟩,⟨Z547,Z1882,Z2712,Z4031⟩,⟨Z778,Z2055,Z2965,Z4147⟩,⟨(R (R Z1151 u24 24) u151 151),Z2230,Z3328,(R (R Z1151 u24 24) u151 151)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

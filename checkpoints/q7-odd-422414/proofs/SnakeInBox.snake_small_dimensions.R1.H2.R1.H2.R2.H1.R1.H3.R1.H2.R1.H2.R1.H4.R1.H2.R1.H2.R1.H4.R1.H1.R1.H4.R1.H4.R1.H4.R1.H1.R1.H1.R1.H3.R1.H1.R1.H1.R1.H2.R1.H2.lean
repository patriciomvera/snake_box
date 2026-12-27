import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2576109 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 136351119769646) (lf 286727) (lf 286727)) (lf 11342766217) (lf 6510223433) (lf 8121131097)) (node (node (lf 9887797121271134789642) (lf 16913031292) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 12953395345) (lf 53332287348761) (lf 3178789)) (node (lf 100615582834823) (lf 103916399648939) (lf 193520556802136) (lf 3178857)) (node (lf 121508719763613) (lf 1679561) (lf 130307900154029) (lf 128653061865496))) (node (node (node (lf 2617368583) (lf 138550679928886) (lf 2617368583) (lf 2617368583)) (lf 129205167038635) (lf 63228026183699) (lf 1711436585126035516)) (node (node (lf 122887) (lf 131956025983066) (lf 122887) (lf 122887)) (lf 102816619585683) (lf 1117012018828214424) (lf 3211577)) (node (lf 88520954929301) (lf 35738221977629) (lf 7047274567) (lf 3539313)) (node (lf 106113677893777) (lf 5973352521) (lf 16175194345) (lf 10469818396))) (node (node (node (lf 9740205152083120300038) (lf 13087801408) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1417387) (lf 7852433429) (lf 3227907)) (node (node (lf 5570224147) (lf 16108003440) (lf 5570224147) (lf 5570224147)) (lf 16443220149) (lf 999920078253867162) (lf 3195205)) (node (lf 3959644179) (lf 139101174472885) (lf 1117024664621449384) (lf 85771570872336)) (node (lf 368681) (lf 99740291233316286277107722) (lf 1099011914909499570) (lf 14362001443))) (node (node (node (lf 2885902347) (lf 786499) (lf 2885902347) (lf 2885902347)) (lf 11745452199) (lf 122610110882003) (lf 3490065)) (node (node (lf 117108525703317) (lf 133057014022256) (lf 117108525703317) (lf 117108525703317)) (lf 35737953558581) (lf 139103053766869) (lf 3211609)) (node (lf 981886983818403978) (lf 21475369016) (lf 1071986469458690250) (lf 136349106503696)) (node (lf 56628540203047) (lf 6241755149) (lf 9150688575524852891828) (lf 16643981347)))) (node (node (node (node (lf 1335431) (lf 12214362166) (lf 1335431) (lf 1335431)) (lf 15637749897) (lf 62128917192781) (lf 8120901689)) (node (node (lf 95118293082253) (lf 15369683030) (lf 95118293082253) (lf 95118293082253)) (lf 864786797510852752) (lf 66526963769417) (lf 3326245)) (node (lf 118209782145159) (lf 103366643826858) (lf 106994141352965631956762658) (lf 3391851)) (node (lf 8117288054694580748428) (lf 1876173) (lf 8855504637150434525356) (lf 138548666662936))) (node (node (node (lf 10134560903) (lf 117660227125306) (lf 10134560903) (lf 10134560903)) (lf 129204361715851) (lf 133605361361107) (lf 139104664395965)) (node (node (lf 79174434898054) (lf 827488) (lf 79174434898054) (lf 79174434898054)) (lf 6863008549520194945170) (lf 1558296054712647706) (lf 3506491)) (node (lf 119307280490633) (lf 68723839311901) (lf 6912794663) (lf 3277175)) (node (lf 105563922071696) (lf 14564270279) (lf 7852679267) (lf 136349911810076))) (node (node (node (lf 110512261111943) (lf 12885729344) (lf 110512261111943) (lf 110512261111943)) (lf 1548461) (lf 14832836821) (lf 3350935)) (node (node (lf 12013707411) (lf 16644874360) (lf 12013707411) (lf 12013707411)) (lf 3825655859) (lf 1810525) (lf 3342661)) (node (lf 6107389979) (lf 139100905971869) (lf 59930564976683) (lf 102264245534736)) (node (lf 1482915) (lf 129207314768011) (lf 68727597867061) (lf 786467))) (node (node (node (lf 11476770955) (lf 1876163) (lf 11476770955) (lf 11476770955)) (lf 12953444525) (lf 122610110881943) (lf 3522841)) (node (node (lf 1677910035) (lf 138554706460786) (lf 1677910035) (lf 1677910035)) (lf 35737953542169) (lf 139103053766813) (lf 3473755)) (node (lf 51131384569883) (lf 581699) (lf 1071985919098699946) (lf 10939990040)) (node (lf 100616656707719) (lf 13758980237) (lf 991335) (lf 100067235512366)))) (node (node (node (node (lf 1597579) (lf 12214599734) (lf 1597579) (lf 1597579)) (lf 58827831894059) (lf 132505178579089) (lf 16712106216)) (node (node (lf 918828892453732493) (lf 133055269191766) (lf 918828892453732493) (lf 918828892453732493)) (lf 32439284424723) (lf 136903762043093) (lf 3359023)) (node (lf 1253401) (lf 1548349) (lf 860261) (lf 3244397)) (node (lf 8117414157133615890572) (lf 6912811079) (lf 16175194287) (lf 102265050841116))) (node (node (node (lf 11208351879) (lf 15369453626) (lf 11208351879) (lf 11208351879)) (lf 8633859947400709554314) (lf 133605361344659) (lf 139104597278908)) (node (node (lf 1225023080250851340) (lf 16107044960) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 7852171315) (lf 122610379350219) (lf 3350935)) (node (lf 972865490711134344) (lf 106115557187741) (lf 62129454243881) (lf 3375485)) (node (lf 352291) (lf 15638077641) (lf 7718199347) (lf 12215148598))) (node (node (node (lf 756688309946753158) (lf 131954281152576) (lf 756688309946753158) (lf 756688309946753158)) (lf 15906349229) (lf 14832803989) (lf 3383707)) (node (node (lf 12013756563) (lf 16107044966) (lf 12013756563) (lf 12013756563)) (lf 3691307031) (lf 53332555816989) (lf 3342667)) (node (lf 102814874558603) (lf 9298023808194401697948) (lf 1630361895557480490) (lf 117657408552976)) (node (lf 1482925) (lf 1053962173196812426) (lf 136905641320629) (lf 1876131))) (node (node (node (lf 13624270987) (lf 15705071722) (lf 13624270987) (lf 13624270987)) (lf 11745435793) (lf 999917878962176198) (lf 3391773)) (node (lf 3691175955) (lf 66524816023577) (lf 995415378645057692) (lf 3318163)) (node (lf 88521223397525) (lf 1630403) (lf 110016382146554406048989228) (lf 10201096216)) (node (lf 819747502366670982) (lf 15906480269) (lf 942167) (lf 117659421818926)))) (node (node (node (node (lf 1105927) (lf 128655075131446) (lf 1105927) (lf 1105927)) (lf 102816082665643) (lf 131955422724240) (lf 68726792364093)) (node (node (lf 3154255887) (lf 14630559834) (lf 3154255887) (lf 3154255887)) (lf 100617462112403) (lf 136903762043033) (lf 3522863)) (node (lf 48932092846101) (lf 68723839311931) (lf 1908965) (lf 3408241)) (node (lf 19193348110) (lf 109964519030918) (lf 1657386792527921232) (lf 117658213859356))) (node (node (node (lf 13356032135) (lf 133053390143546) (lf 13356032135) (lf 13356032135)) (lf 3020251149) (lf 5973385299) (lf 1949918)) (node (node (lf 1204243) (lf 835685) (lf 1204243) (lf 1204243)) (lf 12685058227) (lf 122610245066955) (lf 3506497)) (node (lf 1946378251) (lf 103916399599773) (lf 136905372803273) (lf 3506557)) (node (lf 1400995) (lf 1663051) (lf 133605898215603) (lf 12886237248))) (node (node (node (lf 1138699) (lf 14362001475) (lf 1138699) (lf 1138699)) (lf 166029410254886) (lf 5973401671) (lf 3326217)) (node (node (lf 15944596496403) (lf 131957099724906) (lf 15944596496403) (lf 15944596496403)) (lf 12282380438) (lf 68725987057741) (lf 3490127)) (node (lf 120409073868939) (lf 1581121) (lf 130307900334283) (lf 9664512016)) (node (lf 1368103) (lf 6241787981) (lf 139104933028021) (lf 16107044899))) (node (node (node (lf 7453250302387237781643) (lf 16241942642) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 16174669969) (lf 999917328870719638) (lf 3408159)) (node (lf 5838921751) (lf 1414163272303001642) (lf 14967070935) (lf 3490145)) (node (lf 103914386186389) (lf 11953940565911115726914) (lf 132507057873101) (lf 10201333784)) (node (lf 7046766631) (lf 183623811121166) (lf 712759) (lf 11677777966))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138550143057966) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637749927) (lf 7584096337) (lf 8121131065)) (node (node (lf 86321394720907) (lf 119861129461846) (lf 86321394720907) (lf 86321394720907)) (lf 16174817449) (lf 66526426882073) (lf 3195173)) (node (lf 118207768879239) (lf 103916399648923) (lf 193520556802128) (lf 3211625)) (node (lf 103914386137229) (lf 1745097) (lf 139104396091597) (lf 131951596797976))) (node (node (node (lf 2617434119) (lf 105565599039546) (lf 2617434119) (lf 2617434119)) (lf 129204227498123) (lf 102158438002440724053245970) (lf 14020088509751603462204)) (node (node (lf 385039) (lf 133055537627226) (lf 385039) (lf 385039)) (lf 133603213631667) (lf 1794139) (lf 3359035)) (node (lf 119307280507029) (lf 68723839311925) (lf 7047274535) (lf 3309941)) (node (lf 106113677861009) (lf 7047159881) (lf 16175177961) (lf 128653330300956))) (node (node (node (lf 9740205152083657170950) (lf 117660629778496) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 12684992683) (lf 14564368595) (lf 3260675)) (node (node (lf 5570453523) (lf 16241279077) (lf 5570453523) (lf 5570453523)) (lf 16443154581) (lf 999920078253801626) (lf 3227973)) (node (lf 6107127827) (lf 106115557073053) (lf 1080992018976014504) (lf 10939924496)) (node (lf 10773348927599370633250) (lf 129207314784459) (lf 133605831098546) (lf 14362632278))) (node (node (node (lf 5033385995) (lf 1597536) (lf 5033385995) (lf 5033385995)) (lf 16040452263) (lf 119311441748167) (lf 3522833)) (node (node (lf 954862087250813074) (lf 136355548954736) (lf 954862087250813074) (lf 954862087250813074)) (lf 35737953558569) (lf 121510733455517) (lf 3277145)) (node (lf 981886983751221386) (lf 12953559201) (lf 1071986469458690218) (lf 138548129792016)) (node (lf 56628003266567) (lf 14027432139) (lf 9298262528114529304756) (lf 16644333688)))) (node (node (node (node (lf 1597575) (lf 13087719478) (lf 1597575) (lf 1597575)) (lf 1400875) (lf 62127843418129) (lf 66527500640313)) (node (node (lf 112710479126669) (lf 14362132566) (lf 112710479126669) (lf 112710479126669)) (lf 1080959579624636560) (lf 53332287234073) (lf 3162407)) (node (lf 819738705199775878) (lf 103366643826842) (lf 1053967672365564066) (lf 3457387)) (node (lf 8117414157133615939732) (lf 1876181) (lf 9298226494919463764140) (lf 10940022812))) (node (node (node (lf 11208302727) (lf 119859250413626) (lf 11208302727) (lf 11208302727)) (lf 129205167022219) (lf 133605361377491) (lf 139104127525053)) (node (node (lf 95667176464522) (lf 1876064) (lf 95667176464522) (lf 95667176464522)) (lf 8929043885775664726162) (lf 1558296054712582170) (lf 3522875)) (node (lf 720660063086346376) (lf 95509714816837451367415836) (lf 1908841) (lf 3342711)) (node (lf 105563922038928) (lf 15638012103) (lf 7852679251) (lf 138548935098396))) (node (node (node (lf 92919001391241) (lf 15369502784) (lf 92919001391241) (lf 92919001391241)) (lf 1417357) (lf 16443449557) (lf 3482023)) (node (node (lf 10403111059) (lf 16912449637) (lf 10403111059) (lf 10403111059)) (lf 31339772698647) (lf 53332555817045) (lf 3162439)) (node (lf 85232590957988797898440714) (lf 139100905906333) (lf 1630362445917470794) (lf 105562780467216)) (node (lf 1417385) (lf 1053962173263995074) (lf 112434528969722038816768052) (lf 1335392))) (node (node (node (lf 13624254603) (lf 835651) (lf 13624254603) (lf 13624254603)) (lf 11745468561) (lf 122609976631495) (lf 3162395)) (node (node (lf 1677910023) (lf 138555109113976) (lf 1677910023) (lf 1677910023)) (lf 66524816023605) (lf 139103053717661) (lf 3490139)) (node (lf 10478164998020038606868) (lf 614467) (lf 1941613) (lf 100065759117336)) (node (lf 100617059360903) (lf 14832771277) (lf 991319) (lf 102266258800686)))) (node (node (node (node (lf 1335443) (lf 12214640694) (lf 1335443) (lf 1335443)) (lf 90067113590792198824411146) (lf 132505178546321) (lf 16712106200)) (node (node (lf 1171471) (lf 136353804124246) (lf 1171471) (lf 1171471)) (lf 63225878470707) (lf 119311441764505) (lf 3408175)) (node (lf 48929945346069) (lf 35738222026805) (lf 893029) (lf 3309933)) (node (lf 1812127759) (lf 6912925767) (lf 16040943791) (lf 105563585773596))) (node (node (node (lf 13355835527) (lf 12483084346) (lf 13355835527) (lf 13355835527)) (lf 8633913990596238000266) (lf 8043744303020015894674) (lf 139104060407996)) (node (node (lf 1225023080250851336) (lf 16241279072) (lf 1225023080250851336) (lf 1225023080250851336)) (lf 4094107701) (lf 122610379350171) (lf 3375425)) (node (lf 972865490711117960) (lf 139101174472891) (lf 66528037642313) (lf 3391869)) (node (lf 417827) (lf 15638143177) (lf 134706483716307) (lf 12482723875))) (node (node (node (lf 900812294115631238) (lf 133053792796736) (lf 900812294115631238) (lf 900812294115631238)) (lf 15906218125) (lf 16443416725) (lf 3227913)) (node (node (lf 14161240211) (lf 16241279078) (lf 14161240211) (lf 14161240211)) (lf 100617327796375) (lf 68725718605853) (lf 3359055)) (node (lf 120407060603019) (lf 9298023808194401632412) (lf 131407546245347) (lf 119856431841296)) (node (lf 1876141) (lf 1679437) (lf 139104664576213) (lf 835619))) (node (node (node (lf 11476885643) (lf 16107044931) (lf 11476885643) (lf 11476885643)) (lf 16174669993) (lf 999917878962176150) (lf 3490077)) (node (lf 5838659603) (lf 94300641405253634983526424) (lf 1135028616763703452) (lf 3375457)) (node (lf 103914654638235) (lf 1663171) (lf 110016824868412175078228012) (lf 13087473688)) (node (lf 1384489) (lf 8707854109071898132620) (lf 942135) (lf 119858445107246)))) (node (node (node (node (lf 2617319431) (lf 131953610063926) (lf 2617319431) (lf 2617319431)) (lf 96218878664843) (lf 1728595) (lf 1711436585663037532)) (node (node (lf 3154239499) (lf 15369715802) (lf 3154239499) (lf 3154239499)) (lf 133602945179827) (lf 136903762026649) (lf 3309875)) (node (lf 10330573011789929414664) (lf 68723570860085) (lf 1941733) (lf 3457393)) (node (lf 19193315342) (lf 117661100425350) (lf 202317723697256) (lf 119857237147676))) (node (node (node (lf 7305658333200028598407) (lf 136351925076026) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315234859) (lf 7852433491) (lf 3162371)) (node (node (lf 1543675923) (lf 1876070) (lf 1543675923) (lf 1543675923)) (lf 12148170901) (lf 122610245066907) (lf 3522881)) (node (lf 3959660571) (lf 139100906021037) (lf 136905372803241) (lf 3539325)) (node (lf 1466531) (lf 6107537483) (lf 134156727894226) (lf 1597475))) (node (node (node (lf 1006739467) (lf 14362894422) (lf 1006739467) (lf 1006739467)) (lf 166029410254862) (lf 5973401623) (lf 3244301)) (node (node (lf 46731190542357) (lf 133056611369066) (lf 46731190542357) (lf 46731190542357)) (lf 100617260679318) (lf 53332555702301) (lf 3539279)) (node (lf 837755303000948874) (lf 175926223011896) (lf 130307900137643) (lf 128652524994576)) (node (lf 30239724216359) (lf 7315529805) (lf 136905641074869) (lf 16107462768))) (node (node (node (lf 15944059559947) (lf 16643981379) (lf 15944059559947) (lf 15944059559947)) (lf 12953428113) (lf 1777753) (lf 3473695)) (node (lf 84023517546404981246148614) (lf 1414163272303001626) (lf 14967062742) (lf 3514795)) (node (lf 121508719730843) (lf 1646787) (lf 132507057873069) (lf 10201374744)) (node (lf 3825541129) (lf 183623408467982) (lf 13798705061769037660214) (lf 128654538260526))))) (node (node (node (node (node (lf 1138823) (lf 102266795671606) (lf 1138823) (lf 1138823)) (lf 1384585) (lf 6510223377) (lf 8121032793)) (node (node (lf 95118293049483) (lf 14362083414) (lf 95118293049483) (lf 95118293049483)) (lf 16174620817) (lf 66526963769429) (lf 3260709)) (node (lf 118209782161559) (lf 103916399583387) (lf 193520556769360) (lf 3342697)) (node (lf 121508719730837) (lf 1876169) (lf 139104396091565) (lf 133051108442136))) (node (node (node (lf 4764917767) (lf 12482797626) (lf 4764917767) (lf 4764917767)) (lf 102816082649227) (lf 120410953392339) (lf 139104664527069)) (node (node (lf 96216999387275) (lf 136354072559706) (lf 96216999387275) (lf 96216999387275)) (lf 133602945163411) (lf 51133398212635) (lf 3391803)) (node (lf 119307817394327) (lf 35738221912093) (lf 6913024071) (lf 3342709)) (node (lf 88521156264080) (lf 5973286921) (lf 1085498367919587536) (lf 131951865233436))) (node (node (node (lf 84122371432583) (lf 119859653066816) (lf 84122371432583) (lf 84122371432583)) (lf 11611234445) (lf 14832804051) (lf 3293443)) (node (node (lf 10134659219) (lf 16242221170) (lf 10134659219) (lf 10134659219)) (lf 1098981675319574676) (lf 990912328639266970) (lf 3260741)) (node (lf 3959644171) (lf 139101174472877) (lf 1117020815994978472) (lf 95667175669776)) (node (lf 1384611) (lf 120410282221707) (lf 2007157) (lf 14630469667))) (node (node (node (lf 5033517067) (lf 1876035) (lf 5033517067) (lf 5033517067)) (lf 131403384971431) (lf 119311441748119) (lf 3162391)) (node (node (lf 954862087519248530) (lf 138554572243056) (lf 954862087519248530) (lf 954862087519248530)) (lf 35737953558553) (lf 139103053766861) (lf 3359067)) (node (lf 1286173) (lf 12953551008) (lf 1071986469458493610) (lf 85772107743256)) (node (lf 88859811120682653817520134) (lf 14832738507) (lf 9298276040562678857908) (lf 16912449571)))) (node (node (node (node (lf 1204363) (lf 117659958689846) (lf 1204363) (lf 1204363)) (lf 32438747504683) (lf 62128917192777) (lf 136905641238745)) (node (node (lf 112711552966797) (lf 128657222615126) (lf 112711552966797) (lf 112711552966797)) (lf 1466419) (lf 66526963769369) (lf 3162411)) (node (lf 963853893275631750) (lf 103366643761306) (lf 1089996469384528034) (lf 3506539)) (node (lf 8117414157133615939724) (lf 1026937276964864194) (lf 9298240007367613317292) (lf 95667980976156))) (node (node (node (lf 13355786375) (lf 12483035194) (lf 13355786375) (lf 13355786375)) (lf 6862972516324592599178) (lf 120410953375891) (lf 139104597410012)) (node (node (lf 95667176464518) (lf 835680) (lf 95667176464518) (lf 95667176464518)) (lf 8929061900174174208146) (lf 1558295504352788506) (lf 3277117)) (node (lf 972865490711134356) (lf 106115557187765) (lf 66528037642343) (lf 3187075)) (node (lf 1335331) (lf 13490512009) (lf 64329148424243) (lf 11678277678))) (node (node (node (lf 110511187435657) (lf 12885737536) (lf 110511187435657) (lf 110511187435657)) (lf 1941677) (lf 14564368533) (lf 3514795)) (node (node (lf 12013723795) (lf 16913309820) (lf 12013723795) (lf 12013723795)) (lf 3825655847) (lf 53332555817037) (lf 3211591)) (node (lf 102814874558611) (lf 7084401006900703232156) (lf 1630362445917470762) (lf 9664225296)) (node (lf 1482921) (lf 981896882577490058) (lf 139104933028083) (lf 1876003))) (node (node (node (lf 10403045515) (lf 1597542) (lf 10403045515) (lf 10403045515)) (lf 16174669997) (lf 122609976631447) (lf 3244315)) (node (lf 3691192343) (lf 35737953443865) (lf 139103053652125) (lf 3539291)) (node (lf 10478164998020038606860) (lf 680003) (lf 68727060930667) (lf 102264782405656)) (node (lf 819750800968704162) (lf 15906611405) (lf 991287) (lf 11677491246)))) (node (node (node (node (lf 1597587) (lf 15369420854) (lf 1597587) (lf 1597587)) (lf 90068884478223274941366282) (lf 114912656949392) (lf 16712007896)) (node (node (lf 3154255887) (lf 138552827412566) (lf 3154255887) (lf 3154255887)) (lf 92487031301390908245950482) (lf 136903762043081) (lf 3457327)) (node (lf 48929945346057) (lf 35738222026797) (lf 958565) (lf 3285391)) (node (lf 157231907782670) (lf 98531217821732469624815622) (lf 131957436268718) (lf 10469531676))) (node (node (node (lf 11208417415) (lf 128655343566906) (lf 11208417415) (lf 11208417415)) (lf 1417261) (lf 8929188018558074372242) (lf 1139544861982818492)) (node (node (lf 10805715081) (lf 16643981408) (lf 10805715081) (lf 10805715081)) (lf 7852204085) (lf 121510733439131) (lf 3408193)) (node (lf 1269787) (lf 103916399665309) (lf 66528037642281) (lf 3416479)) (node (lf 811043) (lf 15638012041) (lf 134706483716275) (lf 12483584058))) (node (node (node (lf 900812294652502150) (lf 136352327729216) (lf 900812294652502150) (lf 900812294652502150)) (lf 1433647) (lf 1761367) (lf 3260681)) (node (node (lf 14161436819) (lf 16643981414) (lf 14161436819) (lf 14161436819)) (lf 100617260679318) (lf 68725987057749) (lf 3408207)) (node (lf 120409073885339) (lf 9298010295745849426076) (lf 131407546245323) (lf 9664462864)) (node (lf 1876149) (lf 5436448843) (lf 139104664576181) (lf 1335398))) (node (node (node (lf 13624369291) (lf 16107724912) (lf 13624369291) (lf 13624369291)) (lf 12953444497) (lf 972895731106496662) (lf 3522845)) (node (lf 3691175943) (lf 1531963) (lf 1135028616763637916) (lf 3408225)) (node (lf 121506840682651) (lf 1728707) (lf 110016824881924623227781164) (lf 117657945423896)) (node (lf 3825541159) (lf 183623811153990) (lf 843863) (lf 11677728814)))) (node (node (node (node (lf 4764803079) (lf 133053121708086) (lf 4764803079) (lf 4764803079)) (lf 129204361732267) (lf 63228026200147) (lf 1711436585663037500)) (node (node (lf 122891) (lf 14630568026) (lf 122891) (lf 122891)) (lf 133603213615283) (lf 136903761928345) (lf 3326259)) (node (lf 10330573028832560988180) (lf 68723570860077) (lf 2007269) (lf 3482023)) (node (lf 88521223381137) (lf 1646665) (lf 202317723697232) (lf 10469769244))) (node (node (node (lf 13745036271623) (lf 138550948364346) (lf 13745036271623) (lf 13745036271623)) (lf 4094009357) (lf 6241853525) (lf 3187075)) (node (node (lf 1812111379) (lf 15705350250) (lf 1812111379) (lf 1812111379)) (lf 16443154611) (lf 122610245001371) (lf 3547567)) (node (lf 6107144219) (lf 139100906021021) (lf 132506789159081) (lf 3383707)) (node (lf 1859747) (lf 7181393995) (lf 134156727894194) (lf 1335363))) (node (node (node (lf 2885804043) (lf 14630469699) (lf 2885804043) (lf 2885804043)) (lf 166029410222094) (lf 5839151127) (lf 3293453)) (node (node (lf 86321931657363) (lf 136355146301546) (lf 86321931657363) (lf 86321931657363)) (lf 12282282134) (lf 68725987057693) (lf 3162451)) (node (lf 981870491076804746) (lf 175926223011896) (lf 131407411962059) (lf 131951059927056)) (node (lf 56628003282983) (lf 5436448781) (lf 139104664330421) (lf 16241279011))) (node (node (node (lf 24740957921293) (lf 16644595832) (lf 24740957921293) (lf 24740957921293)) (lf 16174817453) (lf 53332287348821) (lf 3490079)) (node (lf 100615582834835) (lf 1414163272302936090) (lf 53332555800657) (lf 3539297)) (node (lf 103914654638229) (lf 1679555) (lf 139104127639757) (lf 15369175064)) (node (lf 7046897705) (lf 1712209) (lf 2039929) (lf 131953073193006))))) (node (node (node (node (node (lf 1204359) (lf 105565330604086) (lf 1204359) (lf 1204359)) (lf 1908905) (lf 7583965201) (lf 8121032761)) (node (node (lf 112710479093899) (lf 14362124374) (lf 112710479093899) (lf 112710479093899)) (lf 16174817425) (lf 53332287332377) (lf 3309861)) (node (lf 118209782145171) (lf 102816351084699) (lf 1859683) (lf 3359083)) (node (lf 6936696433977169445004) (lf 1745101) (lf 139104127393965) (lf 136349643374616))) (node (node (node (lf 9597689991) (lf 13087752250) (lf 9597689991) (lf 9597689991)) (lf 129205167055019) (lf 133605092925651) (lf 139104664527037)) (node (node (lf 96216999387271) (lf 138553095848026) (lf 96216999387271) (lf 96216999387271)) (lf 133603213598867) (lf 1558296054712647754) (lf 3473723)) (node (lf 119307817394325) (lf 68723839311917) (lf 6913024039) (lf 3252619)) (node (lf 105563922071704) (lf 14027399367) (lf 1990771) (lf 133051376877596))) (node (node (node (lf 110511187370119) (lf 12885688384) (lf 110511187370119) (lf 110511187370119)) (lf 15906218155) (lf 16443416787) (lf 3326211)) (node (node (lf 10403094675) (lf 16643981413) (lf 10403094675) (lf 10403094675)) (lf 1499191) (lf 999919527894007962) (lf 3293509)) (node (lf 6107127819) (lf 139101174472861) (lf 1925227) (lf 100065222246416)) (node (lf 1417379) (lf 129206375243915) (lf 68727597867123) (lf 14631067738))) (node (node (node (lf 10403029131) (lf 1597541) (lf 10403029131) (lf 10403029131)) (lf 1071952929991475342) (lf 122610110881991) (lf 3211543)) (node (node (lf 1237015) (lf 136355683172466) (lf 1237015) (lf 1237015)) (lf 66524816023607) (lf 121510733389981) (lf 3391835)) (node (lf 33537051025421) (lf 1597507) (lf 1062978719843958954) (lf 10200834072)) (node (lf 100617059377319) (lf 15906480331) (lf 991347) (lf 16912769148)))) (node (node (node (node (lf 1335435) (lf 119858981978166) (lf 1335435) (lf 1335435)) (lf 32438747488267) (lf 62128917192721) (lf 136905574121688)) (node (node (lf 918828891648401546) (lf 131955757547606) (lf 918828891648401546) (lf 918828891648401546)) (lf 32439284441139) (lf 103972048106303450790821912) (lf 3309867)) (node (lf 963870385950048390) (lf 102816283967642) (lf 827491) (lf 3539307)) (node (lf 8117414155484147122316) (lf 1630279) (lf 16175194347) (lf 100066027552796))) (node (node (node (lf 10134610055) (lf 12483076154) (lf 10134610055) (lf 10134610055)) (lf 8633913991695816810658) (lf 133605092909203) (lf 139104597409980)) (node (node (lf 95667109314694) (lf 15704342624) (lf 95667109314694) (lf 95667109314694)) (lf 1482805) (lf 122610379350227) (lf 3326269)) (node (lf 972861642219094152) (lf 106115557187757) (lf 62129454243913) (lf 3219847)) (node (lf 319523) (lf 14564335817) (lf 7718330451) (lf 12214255651))) (node (node (node (lf 110512261177481) (lf 128655746220096) (lf 110512261177481) (lf 110512261177481)) (lf 12684992653) (lf 16443482325) (lf 3547567)) (node (node (lf 14161207443) (lf 15704342630) (lf 14161207443) (lf 14161207443)) (lf 3825655831) (lf 68725987057755) (lf 3162443)) (node (lf 120407060603027) (lf 9298023808194401697964) (lf 1630362445917274154) (lf 13087408144)) (node (lf 1876137) (lf 1053954476615417994) (lf 136905641320661) (lf 1335397))) (node (node (node (lf 11476787339) (lf 15704342595) (lf 11476787339) (lf 11476787339)) (lf 12953444521) (lf 122609976533143) (lf 3277083)) (node (lf 5838675991) (lf 66524816023593) (lf 1135028616763703500) (lf 3244381)) (node (lf 10478164998020038557708) (lf 811075) (lf 68727060930605) (lf 105563317338136)) (node (lf 783718705347707014) (lf 14832738445) (lf 942183) (lf 13087653934)))) (node (node (node (node (lf 873787397950750854) (lf 12214648886) (lf 873787397950750854) (lf 873787397950750854)) (lf 90068884532266470469812234) (lf 131955422757008) (lf 2072701)) (node (node (lf 139279) (lf 14630518874) (lf 139279) (lf 139279)) (lf 102816619602099) (lf 119311441666201) (lf 3506479)) (node (lf 48932092846103) (lf 35738222026781) (lf 1876195) (lf 3375473)) (node (lf 19193348118) (lf 118210990497927) (lf 1974385) (lf 13087506460))) (node (node (node (lf 13355901063) (lf 131953878499386) (lf 13355901063) (lf 13355901063)) (lf 4094009387) (lf 8929206032956583854226) (lf 1958111)) (node (node (lf 7674566190327676371080) (lf 16912449632) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7852236853) (lf 121510733373595) (lf 3473729)) (node (lf 1946378259) (lf 139100906021045) (lf 108807751456828358694338600) (lf 3473789)) (node (lf 1368227) (lf 8560262142083443769480) (lf 134706483585203) (lf 12885426211))) (node (node (node (lf 900812294652559497) (lf 138551351017536) (lf 900812294652559497) (lf 900812294652559497)) (lf 1360112928808026126) (lf 5973401683) (lf 3293449)) (node (node (lf 1220629) (lf 16912449638) (lf 1220629) (lf 1220629)) (lf 12282380454) (lf 53332555767837) (lf 3457359)) (node (lf 120409073868947) (lf 9298023808193998979228) (lf 131407546245291) (lf 15369109520)) (node (lf 1026919682631073954) (lf 6241755211) (lf 139104933028053) (lf 15704809578))) (node (node (node (lf 13624500363) (lf 16241279043) (lf 13624500363) (lf 13624500363)) (lf 16174817455) (lf 999917878962077846) (lf 3359007)) (node (lf 5838659591) (lf 33539064422427) (lf 1135028616360984732) (lf 3473761)) (node (lf 86322065875085) (lf 1859779) (lf 139104396091627) (lf 119856968712216)) (node (lf 2751782921) (lf 183623811153934) (lf 843831) (lf 15369355310)))) (node (node (node (node (lf 1543626759) (lf 136351656640566) (lf 1543626759) (lf 1543626759)) (lf 102815948431499) (lf 63228026216531) (lf 1711436585662906428)) (node (node (lf 3154239495) (lf 128657491050586) (lf 3154239495) (lf 3154239495)) (lf 133602810945683) (lf 977398781112287384) (lf 3178809)) (node (lf 10330573028832560988168) (lf 68723570860061) (lf 7047274595) (lf 3506545)) (node (lf 106113677893785) (lf 5973286983) (lf 202317723664464) (lf 15369207836))) (node (node (node (lf 40133852274697) (lf 12885450816) (lf 40133852274697) (lf 40133852274697)) (lf 7315365933) (lf 7852466261) (lf 3195139)) (node (node (lf 1812127763) (lf 16107044965) (lf 1812127763) (lf 1812127763)) (lf 12685058197) (lf 999920078253867210) (lf 3178821)) (node (lf 50031738724379) (lf 106115557138589) (lf 136904835670185) (lf 83572547584016)) (node (lf 368675) (lf 6107521035) (lf 134156727763122) (lf 1597603))) (node (node (node (lf 5033287691) (lf 14631329882) (lf 5033287691) (lf 5033287691)) (lf 1360112928808026126) (lf 5839052823) (lf 3457297)) (node (node (lf 99516339658901) (lf 138554169589866) (lf 99516339658901) (lf 99516339658901)) (lf 100617260679318) (lf 105181121517887267174711324) (lf 3178841)) (node (lf 981886983818403986) (lf 21475369020) (lf 131407411962027) (lf 133050571571216)) (node (lf 30239724199943) (lf 7315628109) (lf 9298276040563618513076) (lf 16241680498))) (node (node (node (lf 9887797121270329483274) (lf 16912449603) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 16174653585) (lf 66526963769431) (lf 3522847)) (node (lf 118207768879251) (lf 1414162721943142426) (lf 1585320401323098192) (lf 3342691)) (node (lf 121506840682645) (lf 1745091) (lf 139104127639725) (lf 10201382936)) (node (lf 1384615) (lf 6510223437) (lf 8121131113) (lf 133052584837166))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfd2476c42b08e1 0x238c45a88ef8806 0x23ce1d7838c91e3 0x19da47ac09504b5) (w 0x23e635988f78e7a 0x14b445a48fb832e 0x12343bf48fd915a 0x240639e86b291ff)) (q (w 0x1e0a481c8f906bd 0x241647188b1091a 0x20ec483c149032d 0x193c35d4909914a) (w 0x22b2485c3610d77 0x1ae247fc8d511fe 0x243633e83610c9a 0x20b2487c1350615))) (q (q (w 0x125c1c649118292 0x244e39e8690892f 0x66c48ac8f70de5 0x246639e86a2922f) (w 0x103c3ac491b8de6 0x2404348491d91a2 0x247e21584be9203 0x1c5a490c3e311e5)) (q (w 0xfcc1c649238e7a 0x249e3798504924b 0x1c4233fc64f0cfd 0xde42b986c30e4e) (w 0x198637d86608ae7 0xc32494c22704cd 0x96c09a892b8416 0x19dc348892d8332)))) (q (q (q (w 0x7ac16e46918ca2 0x1582498c101125f 0x244c38b49338b66 0x228426887a4926b) (w 0x1a5438e867a926f 0x24ee07382d89273 0x158249ec1d905bd 0x141249fc37306ee)) (q (w 0x17ac4454941881e 0x17d444949438bd2 0x6624a2c94311aa 0x17e440f49478292) (w 0x17b440649498bd6 0x205a4a5c9491126 0x23524a6c5e90bda 0x253e4a6881f0bee))) (q (q (w 0x167a4a8c21104b5 0x1c5c1b085050c16 0x5a305c6b30de6 0x22724a9c1bb054e) (w 0xc6c30e49558bd2 0xe40f7431b8b92 0x255e1d383988b93 0x243a4acc9390331)) (q (w 0x3b40cd495b8622 0x257e48c86b292bb 0x16924b0c19f108d 0x126430a49638aee) (w 0x259e2e685be92cb 0x66a4b4c5770ac1 0x20f24b5c35f11f2 0x208a4b6c8570662))))) (q (q (q (q (w 0x25b64b68347067a 0x25be39987350de9 0x5a4b8c5390c1d 0x1be24b9c85b0f86) (w 0x25de35c89758df6 0x25ee1af89798a06 0x1b6236bc71d0dad 0x25fe34b897d8df6)) (q (w 0x140a4c0c25d07f2 0x6560ca8983922a 0x261639987350d69 0x261e0a78153002d) (w 0x1bcc4c4c73d0dc9 0x263632686a89317 0x19e44c7c7350d49 0x26364c686ea9323))) (q (q (w 0x209c3da89871055 0x217c3e38016930f 0x5540a681510f8f 0x26243984987930e) (w 0x1f9c44080169327 0x21043dc80169103 0x1f2c43180168f73 0x209c3da80168f97)) (q (w 0xd9412483548f6b 0xde432486c8932b 0x124c24b49978d12 0x125e4bb835e8927) (w 0x97434ac64b0d29 0x340af49998d6e 0x540ad415f82c2 0x1f4400b41618022)))) (q (q (q (w 0x12fa4cdc38d0fa3 0xbea4cec37306ea 0x1474316499f851a 0x17ac47549a18a36) (w 0x248c33b49a3912a 0x167c32787208cef 0x269e065810e934b 0x5a4d4c5f9100d)) (q (w 0x1a623d8c80b0f62 0x17e441049ab8c9e 0x26be272838c935b 0x19f24d8c7350e65) (w 0x1264309467d8c9a 0x26d610181d69367 0x204442382e71169 0x1a843978682936f))) (q (q (w 0x17ac45a46838386 0x1f0c0eb46a1910a 0x1afc1bc47c39112 0x146c28e862e9373) (w 0x23343f381d69377 0x20a42f5883a8fcf 0x70c3248688937b 0x1a2603682668c93)) (q (w 0xc224dfc5cd0c25 0x270e19789c18482 0x185428e85d11369 0xc224dac1b70c26) (w 0x1bca4e2c30b00e6 0x272612e89c79226 0x8943e549cb8a06 0x6ec16f49cd8fea)))))) (q (q (q (q (q (w 0xdd423c49cf836e 0x89c2b249d186e2 0x21542f3885293a7 0x201c2f6885493ab) (w 0x27662f688b493af 0x17c442949db9022 0x17e440849dd9086 0x16f24f0c88513bf)) (q (w 0x167c3c149e38b9a 0x279e4cc835e93cb 0x1bcc4f4c73d0da5 0x140c4f6c3f913d7) (w 0x27c639a86e693df 0x19ea4f9c5cd0c1d 0x27de1fc89f58dae 0xafc228818501c9))) (q (q (w 0x11464fb819a830b 0x193632686d907f1 0x61236cc2b905ad 0x17ac44449f9818a) (w 0xc5c3d549fb9192 0xc5c3d049fd8632 0xc5c41c49ff9066 0x24340cd4a018f4e)) (q (w 0x1a0e34182f2921b 0x18dc11286890619 0x1eb43f780168d13 0x27444e780169407) (w 0x281615d80e4939f 0x281e3ce813d112d 0x282628b851d0b75 0x282e12e89390335)))) (q (q (q (w 0x22420f7c1b703dd 0x283e2fa8a0d8bde 0x2846419813b0f41 0x284e19682970611) (w 0x285628c851d0c21 0x285e07e82a105b1 0x167c50cc64b0e35 0x22dc26988969437)) (q (w 0x9442b24a1d8f3a 0x1cf43834a1f8486 0x288e10882fc9443 0x26641b04a25863e) (w 0x28a64c2835c944f 0xbea515c51b0b15 0x1cb431d495f92be 0x70c0018681145b))) (q (q (w 0x96c480835e945f 0xb52518c3191203 0x18ec00142d5851a 0x1c1c2a7463b8c7a) (w 0x1c1e4d887188c7b 0x8ca31ec6510c79 0x1cd43494a338482 0x7b2352c6a5146b)) (q (w 0x84440041ed836e 0x193c3554a379076 0x1aae18f861e8c9f 0x14360de85170a19) (w 0x15a251cc9190e61 0x15a251dc07300ea 0x158a51ec06f00e2 0x248c3694a3f8aee))))) (q (q (q (q (w 0x192e32586b68da7 0x1c6a491c44f09e1 0x15dc316464b8c96 0x2906049825a8e37) (w 0x1782270c4e1135d 0x1c7438549af8896 0x29161a086309487 0x153a149c29305f5)) (q (w 0x1cd43844a478422 0x10d622384349493 0xbe2525c56b0c65 0x24d412d4a4d8c9e) (w 0x1c2651a8708926b 0x131a51ac44f0c65 0x1b72527c37306ea 0x1b3a36ec6bf0e5a))) (q (q (w 0x15b431046cf8e5a 0x294e21584c694a3 0x11e252ac56d0b39 0xe3252bc0350072) (w 0x81c2a24a598892 0x171430745458b4a 0x14ac30a4a5b8a56 0x297e103861494bb)) (q (w 0x1672530c22904cd 0x269434c4a63926a 0x1dcc3b480168d33 0x194439886208ed3) (w 0xc51686be8ca3 0xfc01e86bf86f2 0x47408f80db01b2 0xfe15c8364807b)))) (q (q (q (w 0x28ba06cc5930a15 0x179206dc28f0522 0x5a08ec6290582 0xa8c16f411f838a) (w 0xa46151830e838b 0x70a4d2c32f0619 0x9241b24997932e 0x29960f0888a945b)) (q (w 0x142a533c64f05f5 0x13c1c6450b8a2e 0x125c280404f839e 0x13cc1c384f494d3) (w 0x13d637d871e89e7 0x130a535c42b08e5 0x16ea536c4e50786 0x10a42608a6f889e))) (q (q (w 0x257e4af835e94e3 0x29ce29f84950c1d 0x29d623c83a908e5 0x29de0838109002d) (w 0x65c53cc9150a01 0x12fc09a84c914f7 0x29f621584f914a6 0x29fe26383e50981)) (q (w 0x170a540c0ef032d 0xa6416c4a838546 0x2a1e39a8678950b 0x2a261dd83bf0d7d) (w 0x18b2545c99105f9 0x1d41e74a8d84a2 0xd72547c4c1097e 0x16dc2f04a918652))))))) (q (q (q (q (q (q (w 0xfb42c54a93857a 0x129c32886e48b17 0x2a562b6854a8ca3 0x15601683ad00a9) (w 0x208254bc19f06c9 0x2a1c3734a998632 0x5242558907150f 0xef409e84aa9537)) (q (w 0x1694126858a953b 0x1c2c38e86e88b17 0xaf416083088e17 0x2a8648a8504953f) (w 0x25c2028aa38332 0x2a9e09d8196954b 0x1402554c4cf0955 0x2ab62548aab9316))) (q (q (w 0x1be2557c57d0ac1 0xa8c2de44f589ea 0x2ac6201859c8df3 0xfd2559c4030a05) (w 0x2ade2828ab593d6 0x184a55ccaa1032d 0x166255dc5cf0922 0x17dc3f44abd8806)) (q (w 0x2b061158290957f 0x2b0e40085e90ff1 0x7ba562c4010a09 0x17d43f84ac783fe) (w 0x2b2e2f488009593 0x2b22566c6f50a01 0xb72567c7f91576 0xcc454b4ad183d2)))) (q (q (q (w 0x1b26364837895a7 0x2b2a56ac347152d 0x1882567c7f9159e 0x8ac4a94ad7930a) (w 0x2b6e1cc847095b3 0x11ca56ec915032d 0xbea56fc471006e 0x17d43fc4ae1863e)) (q (w 0x13d427f4ae38fe2 0x1852573c59915cb 0x13fc574c52b08f6 0x2b6a575c4030b32) (w 0x2afc3fc4adb95be 0x39c0a48ab895db 0x1fac238847908f6 0xe401b82dc95df))) (q (q (w 0x1bd438c8aea806f 0x179430d87330e6a 0x1fdc40185bb0b8a 0x11ec2958ae695d7) (w 0x2b2c578c6130c22 0xa6c57585b50806 0x1fe43fe856b15da 0x15f440184cf0af2)) (q (w 0x1fdc3f78acf071a 0x14b430a880095d7 0x13fc2cc847b0a56 0x1cd437a87190806) (w 0x16fc2e2861b0e66 0x1ff42b584cf15d6 0x15f440185790ff2 0x1fdc3f78acf071a))))) (q (q (q (q (w 0x2bce01a81ee95d7 0x2bca57ac2d705b2 0x2bce16b82d9039a 0x2b22575caeb0fe9) (w 0x1fcc25f8af789f2 0x1fe41f683e715d6 0x1fdc3f78acf071a 0x2bae2db8af0959f)) (q (w 0x26d437a847b09fd 0x186c399873505ae 0x100c57585bd0b8a 0x1ff4567856b0aa6) (w 0x2bae4c585028aa7 0x133c57685530c71 0x154e2be85811006 0x2bb61c684271591))) (q (q (w 0x2b3c3f787f70aa6 0x1fd43fc8acb0ff2 0x154c2bc8aec8aa7 0x1fe456787ef0fee) (w 0x2bb607c81968aa7 0x154c3f9842b1591 0x18e22a9c7f9159e 0x16dc16c4af18b1e)) (q (w 0x1fa423684610c26 0x17a42fb87f11002 0x154c3fc8acf0bea 0x2b3e06782d88aa7) (w 0x2be62e8829b0b79 0xde257dc40309fd 0x1bd457d46c38d86 0xc2a399c7330e6a)))) (q (q (q (w 0xdc1cc4afb8582 0x2afc3f782a315de 0x1ff420185c30ff2 0x39c09a8ab8806f) (w 0x5c57784791582 0x2b6c23d87ad0732 0x1fe42fb87e90fde 0x2bf608482dc95df)) (q (w 0x1fa45778aff94ae 0x1ff420187f90bee 0x2c060a487ea95df 0x334065830f1572) (w 0x1c1cc847901ce 0x2b6c201847b15de 0x1fbc01b87fd0abe 0x2bbe2e6862c806f))) (q (q (w 0x29f201bc0370c71 0x11ec1cc847901ce 0x1fa457f87ef15b6 0x1fcc1e187f90bee) (w 0x1fdc3f7838d006e 0x52417f40378fea 0x2c0e01c847494fb 0xb62582c2a305b1)) (q (w 0x52417f8b07851a 0x13e43f98b050fd6 0x82c3fc85f70fd2 0xe6401c82dc9613) (w 0x1bcc27f847b08ea 0x1fbc58486a30e7a 0x133c3fc85f70fd2 0x1a8e27c87f30fea)))))) (q (q (q (q (q (w 0x16d4584c9b505ad 0x11a453b86130446 0x1eb42b085650d46 0x100c31b85530fde) (w 0x17dc3f487fd0fea 0xe3c23a4b0b8ff2 0x1b5427f88ef08f6 0x1b9c39e87350de6)) (q (w 0x1fac0a484ab0dca 0xee41e38a77160a 0x1fbc3d684cf1616 0x1fd420184f90fe6) (w 0x1fe42fb87e90ffa 0x82c48d82f88dcb 0x11ec2b287eb09fe 0xf94188828d0546))) (q (q (w 0x18bc2df86130992 0x1b9440185cd15de 0x1fe42a985f70fd2 0x1ff43fa84030c6e) (w 0x1fdc3f7838d006e 0x150a01bc7f91592 0x171430f46e58406 0x174414d85be8dcf)) (q (w 0x246e37282dc8e7b 0x1282585c1490955 0x2c362388479020a 0x12fa363c6c706f1) (w 0xaf42f24b0f8786 0x2b2a588c5bb0b86 0x2bc401bc7f9006e 0x169429d81d69627)))) (q (q (q (w 0xf941f582b9143e 0x173457785bf0c5e 0x27ac2814b158b1e 0x101404b8b1787ee) (w 0x15943a283b91633 0x14ec0eb824104fe 0x163c3fb87ad0b4a 0x6541158b009637)) (q (w 0x1a8c04b80e714ee 0xf8c20885650e8a 0x1fa439e8b1b07fa 0x200c267858f0bee) (w 0x1fbc1c68037162a 0x1fe43d687f70aa6 0x1fe43fa8ac91626 0x18e2351c7f91596))) (q (q (w 0xde257bc58f15ee 0x2bdc3f946dd8dba 0xde3fc80370d46 0x25c351c9ed0a09) (w 0x2bde24d861293db 0x131a375c6fb0dd5 0x2aec01b4b1382b2 0x151201bc7f91592)) (q (w 0x1dc1e64b158b1e 0x200a58dc5630ac2 0x2c7626484cf0c5a 0xde3fc80371595) (w 0x187a565c28d05f1 0x25c0cc4b1f9472 0x29dc1118b089643 0x17dc40087e905b2))))) (q (q (q (q (w 0x1fe43f787ad0bd2 0xb6401a82d68f5b 0x2c264fb819894ef 0x39c49e4b23812e) (w 0x14361bb850c927b 0x142a502c0c91409 0x6ec156450b837a 0x10ce1ba8432855b)) (q (w 0x178a2f0c51d0bc1 0xdc41cd45e38a3a 0xaae0dd82aa8737 0x8b221bc375086d) (w 0x6e4117422d8372 0x8ce0dc8232845f 0xf32118c1b90461 0x6dc0f843cd86e6))) (q (q (w 0xe661b8839883e3 0xaa22efc51d0bbd 0x14742f242a98376 0x162628d85888bcb) (w 0xf2a1e7c373079d 0xdcc1e843cb86e6 0x24861b9892087a3 0x150a2a0c5190a81)) (q (w 0x146c2c645438a32 0x294e27c8a528b1b 0x26ba21ac3750869 0x6e451949af8a3a) (w 0x3660de80d89467 0x472549c51d1525 0x6c410a411d889e 0x17260db85c8842b)))) (q (q (q (w 0xf021cac3690729 0x6c410b43c186d6 0x14de2888536842f 0xa522e5c5150b95) (w 0x144c2ba41b38366 0x15c62898570852b 0x84a211c36d0845 0x6bc0f242138362)) (q (w 0x6d60da850883cb 0x255a284c10115a1 0xdac544457586e2 0x1916322800292af) (w 0xa323c6470005 0x1904001463f8c7e 0xe32180028c83 0x70a321c6810385))) (q (q (w 0x1a1c0e146818d0a 0x1a1636083788387 0x17ea1bcc6c506f1 0x1cac2fd46878e52) (w 0x19c639a86708bf7 0x19ca32fc71d0cbd 0x1af433146738df6 0x19a635e86688cc7)) (q (w 0x1b2a33ac6bd0ce9 0x1cb433246bd8e5a 0x19ae396866a8ccb 0x1a32345c72d0d15) (w 0x1cbc31f468d8e5a 0x1a1639786848c7f 0x1902329c7270ca5 0x1c9c36146418e4e)))))))) (q (q (q (q (q (q (q (w 0x195638a86548d83 0x1a02001c7150005 0x1c541bc46818e2a 0x195e378865686f3) (w 0x191232ec6f10cb9 0x1bc436346458de2 0x196635886588d87 0x1aba34ec6b10d39)) (q (w 0x1ac432346af8d62 0x6de0db80168c8f 0x5a0e4c1c9002d 0x6b400b41bd837a) (w 0x6e60dc8016835b 0x5a0ddc1bb002d 0x1ef400b41c7838e 0x1b163e780168d63))) (q (q (w 0x5a363c7d5002d 0x1f6c00b46cb8fbe 0x1bee3c580168de3 0x5a38ac7e3002d) (w 0x1d0c00b471d8fae 0x2600481d6802f 0x75a007c00f03ad 0x1efc0eb40138026)) (q (w 0x143c1b781b483af 0x143e43487d0836b 0x362393c3770a15 0x111c54940d98a2e) (w 0x47628e811c8e53 0x6b20dec3770379 0xd9c35841ad8f76 0x1b1643386c48d63)))) (q (q (q (w 0x1b1a0ebc86903ad 0x21e436546c790da 0x1bc643a86f08d97 0x1c5237dc7970df5) (w 0x21c438e471590fa 0x5e3a780168e3b 0xbea395c9f10da9 0x934515472d931e)) (q (w 0x2b8239ac5450e5f 0x28e430e4743827e 0xac0f7474f85f6 0x3c00481ba8f17) (w 0x1eee1de84ac8f2f 0x2a6a3dec50b0b75 0x1cc11847bf877a 0xc2c12182308f9f))) (q (q (w 0x187c4ad84a88fa3 0x1f5e17b854e8fab 0x1f6e1af864b0b39 0xbf425585490c45) (w 0x188e4c789f11362 0x19e23efca870331 0x1114537472d8e5a 0x16f422385c28fc7)) (q (w 0x21a64fa819890cf 0x1cbc2d2495b87f6 0x28ae54384ac8e5f 0x12aa537c3270c91) (w 0x134c09f86211326 0x134c54e4a89863e 0x2b4650c859c9527 0x10ca570c0cf0865))))) (q (q (q (q (w 0x141c2e14b2581aa 0x4c0048a02964f 0x106c2df4b29801e 0x2a7a596c28d1657) (w 0x21a41fb4b2f8416 0x21a2598c09710d3 0x2c9a599c097080e 0x2a22593c28d0836)) (q (w 0x18ca544c56d077a 0x4245014b358666 0x1f441484b37820e 0x26c430f47d18546) (w 0x2cee21089569673 0x194259ccb390cf1 0x12a2328c56d077a 0x17bc3fc4b3d950e))) (q (q (w 0x1b5c1fd4b3f8ffe 0x2d0e1de84a69683 0x18c247cc8f906b9 0x91c2c64b45867a) (w 0x2d260738476968f 0x1c4a5a5c28d1275 0x8fc2b8c5710d86 0x32c03a8a028e27)) (q (w 0x11cc56f84bf0982 0x2d3e09d8b20969b 0x2d461b282490515 0x1d0a5a9c56d0b31) (w 0x134c2d885ab163e 0x1d0e09a81968b63 0x11ca5aac3b9097d 0x192c2cf4b578836)))) (q (q (q (w 0x134c2544b5986c2 0x3545674b5b827a 0x2d761608632959f 0xa525afc3e50ac1) (w 0x2ca214ac54b0476 0x1b74211454b8fee 0x1b7620d8b428847 0x2ca627584ed0719)) (q (w 0x186a5a1c4610c71 0x33c21b4b618ada 0xc2a5b1c47708e2 0x106c2544b65857a) (w 0xeac1d385a496cf 0x174c21385ba96d3 0x2db62ea85bc96d7 0xbbc0e14b6f8536))) (q (q (w 0x2dce1f383ce96e3 0x137a5bac4010d85 0x158226fc6c10dde 0xf02377c5790786) (w 0x17e1fc83f500be 0x2d324b1c58f12c5 0x1c125a6c4f90856 0x54c27b47058c92)) (q (w 0x25bc2804b7794a6 0x14025bdc61f16f3 0x2dda4bbc35d12ee 0xdc1e483810706) (w 0x54c5294b778856 0x5641e484c296fb 0x5641e484c496ff 0x2e0e502812e9703)))))) (q (q (q (q (q (w 0x16f25c2c3b907ed 0xcec1184b878b8a 0x19fc0cb4b89861e 0xccc1864b8b81ce) (w 0x2e3e57985e4971b 0x17925c8c31714d1 0x24cc38d4b938582 0x11c2499c58f0aee)) (q (w 0x260c0cb4b9596d2 0xebc1d98962972f 0x163c2bb8b951733 0x2e6e2d9862e972b) (w 0x8ac5cec1510619 0x2c6e5cd8b1a973f 0x13042df8135133d 0x1584110858c9737))) (q (q (w 0x27e40994ba18ad2 0xc324fcc3650262 0x2e961978ba38442 0x2e9e33c89f116b5) (w 0x2e1a5d4c2a305ad 0x2cf40cb4b878a0e 0x139c271838c967b 0x15a41f68b469757)) (q (w 0x17143084b478ac2 0x17c36789b8975b 0x1b3e1cb847680bf 0x1b4e1fb86d30b39) (w 0xc7c281896f0c41 0x160c3164baf89ba 0x2ece23d86129763 0x2ed624a84910719)))) (q (q (q (w 0x2ede24e849b0719 0x23ce22483eb11e5 0x184a5dcc5390c29 0x15f41c64bbb8bc6) (w 0x2cc08a819a977b 0x2efe18c835e822b 0xe3c2318b55156d 0x1842231c4f908f6)) (q (w 0xf0c5574b558bb2 0x15fc19d8632955f 0x176419b86309783 0x18cc18285669787) (w 0x29b61e18a6d0afa 0x2f1618680d10555 0x18dc5364bc78612 0xe3c4774a6d955e))) (q (q (w 0x296c2cc4aaf88e2 0x26c437b8a190c36 0x176c3094a5b8dea 0xcd414b830a9793) (w 0x2f3616085e29797 0x178a5e7c53b0c29 0x152a5e8c543039a 0x288454a4bd38a7e)) (q (w 0x2f5e2c3863297ab 0x29a220ec41d1675 0x262c2554b3b8632 0x2d0c2c7891a97b3) (w 0x17dc3f887e908ca 0xdc3fb87f90bea 0x16dc308491b8766 0x125401b846505b2))))) (q (q (q (q (w 0x2f6e2dc82d89687 0x1fc42fb8b430fd1 0x2b0c48d87f90bea 0x88c5e94b43967e) (w 0x11b459b80370e7a 0xdc1d5847497a7 0x18e45e98bdb17bb 0x1fac5608b3697a7)) (q (w 0x106c09a814917ba 0x2f6e57584a70956 0x2f7601b83ab08e1 0x184a5edc40317b5) (w 0x2f4c2b24bdf8ba2 0x2f6c5e9c3b90ac2 0x101413f874497b7 0x2f8e57584a697c3))) (q (q (w 0xdc20d8be117a6 0x1ff429d85390a96 0x140a01bcbdf17b6 0x1ff42018a5b94b6) (w 0xdc2b585530a72 0x17dc3f48803099e 0x1eb414840378ff2 0x1fe42fb87e90546)) (q (w 0x2bac25481351602 0x1ff42018bdd0836 0x2d0c01b86370b1e 0x2b0c59f8803099e) (w 0x187a01bc7f91592 0x88418445539452 0xdc30a47ad8546 0x2afa01bcb431586)))) (q (q (q (w 0x2ddc23987f9166e 0x28a65a6842b09f2 0x2b8a55fc4310b85 0x2d0c01b87f31452) (w 0x184201bcb3f0fea 0x173430985cd1236 0x28a62708aee9237 0x2b0c59f891b006d)) (q (w 0x100c2b68ae6806f 0x2b2623282d89237 0x106c573caab094d 0x1fbc28585bb1603) (w 0x133c30683bd167e 0x2d0e56187fb08f6 0x13fc28f8bd50de5 0x154248dc4031236))) (q (q (w 0x12ac30f852505ee 0x262451089b107ea 0x13fc37986f513d2 0x2b0a5a6c4cf077a) (w 0xa142a54b778c22 0x1d16202874504fe 0x133c48d87fd169a 0xa8c564491b877a)) (q (w 0x174448d87eb1506 0x1fa459f8b770b8a 0x11ec56187f90bee 0x2d0c3fd87ef0a16) (w 0x1fd401b880315c6 0x106c23d8ae69237 0x2d0e2ca86389593 0x11845648b1d0b06))))))) (q (q (q (q (q (q (w 0xef43f7850b0b76 0x1fdc3f78bb50ff6 0x2b8c59f8ac30b9a 0x246e3fa80371236) (w 0x133c201856d14b5 0x5245758aa894b7 0x2b262678a830fd6 0x2f84564841b17c5)) (q (w 0x1fe42fb87e9099e 0x14ec2858bdf0a96 0x2cfc3f78a5b0ffa 0x152e3fd83bd1586) (w 0x2b0a52dc4f50a05 0x26fc401854b0c2a 0x1fd448d8ac3167e 0x17143de454b806e))) (q (q (w 0x13fc37a89b10c36 0x2cda48dc4030ada 0xe3c3c6847902a6 0x27a417d83f5063e) (w 0x13fc37e86f30c9e 0x4d427c8b3f0856 0xfb41f384be8f1b 0xbfc2a4861a9593)) (q (w 0x1bf437a864f1362 0x1fac3a284ff0f1a 0x170c3f4828d0546 0x17443fc850b0bee) (w 0x246c3fe87bd0b8a 0x29fc09a847b0ff6 0x1fbc3fb8ac3176a 0x1e3659f842b09f2)))) (q (q (q (w 0x200c3f5c4e515dd 0x13e45da8ac90f1a 0x2b0c3fb87ef0856 0xdc3fa8ae3167e) (w 0x11e23c6c54b0fe6 0x118c55c87f781ce 0x13e4260813508f6 0x1ef42e8874488c7)) (q (w 0x10ac23184030ffa 0x25d438644638fde 0x2cfc2318ae28e8b 0x1fcc01b87f51586) (w 0xde3c684c90a96 0x10ac27c8ac91769 0x1e361d58ada88c7 0x13e430a84710fde))) (q (q (w 0xa8c18547bd8856 0x2cfc3de8ae28fdf 0x152c3f980371586 0x152e2018b52806f) (w 0x1ef62e8829d0b7d 0x118e5da84630fd5 0x2bba3f5c5850c5d 0x10a4270838d0b06)) (q (w 0x16ec59285bc8fe7 0x1fee1518af48ff3 0x8b23fec2070a85 0x175c3094803848e) (w 0x2b0e223838c9237 0xe32564c53b03dd 0x15fc3174ae38bae 0x2c9615e8afa963b))))) (q (q (q (q (w 0x130a59bc4f50b39 0x39c0cd4b3f9756 0x171e2e3861e969b 0x6625a9c38309e1) (w 0x3e40cd4b77826a 0x1844295859a97a7 0x2f6e0d0836497ab 0x1c8e36187230b95)) (q (w 0xd925eec3e514b1 0x10fc3914be18666 0x56456042b7856e 0x10bc083847297cb) (w 0x2fa62e785ba97cf 0xadc30d4beb884e 0x55c26342b78c42 0x242c37e4bed8862))) (q (q (w 0x2fc615c82a897df 0x16fa5f9c2a7061d 0xa342de429f853e 0x166427a850497eb) (w 0x2fde23f85048b33 0x16225fcc443086d 0x13d42cf4bfb870e 0x2ffe207894117fb)) (q (w 0xb5a600c9530615 0x17643094c03851a 0x301e2ec8630980b 0x2a72604c0ed1535) (w 0x112c2f14c0b8fbe 0x2502607c611181b 0x2dea608c40f166e 0x2ff42824c1389ba)))) (q (q (q (w 0x2864201859e97fb 0x305e1f4808e982b 0x167a60cc13f0951 0x25d45594c1b8a56) (w 0xd406781b6983b 0x142e113850a983f 0x1344410833d0f1d 0x8941864c21899e)) (q (w 0x3096105825a9847 0x309e1fc84590a09 0x30a619484dd14d1 0xc3a615c6fd0a05) (w 0x25e45df4c2d844e 0xc7c3104c2f899e 0x30ce1de84aa9863 0x2efa61ac4050a05))) (q (q (w 0x17d440b4ad795ae 0x12341788976986f 0x5040a286469873 0xd7415a861e9877) (w 0x3ac24742b58646 0x50c0a38644987b 0xc4c174835c987f 0x4c00787b09883)) (q (w 0x10143a34c43902a 0x311e1778648988b 0x2ab2624c1550619 0x246214c4b89a2) (w 0x112c22185ba9887 0x313e0a48aa4989b 0x10ca628c2270619 0xae43184c538886)))))) (q (q (q (q (q (w 0x28ce519826698ab 0x154262bc44315c1 0xf9c1e64c59877a 0xfda62dc5690ac6) (w 0x317e2808c5d93d6 0x62a621c8151885 0xd92630c33d029a 0x81402a4c63867e)) (q (w 0xcfc6214055816e 0xecc1c64c658686 0x1ec44a98abe98cf 0x17442de4c699016) (w 0xcb46214c6b853a 0x3441844c6d865e 0x1bcc2804c6f861a 0x62c127808e98e3))) (q (q (w 0x4fc5124c738312 0x31de09e819898eb 0xb944db84990ef1 0x31e6188835e936f) (w 0x294263dc31105f9 0x31f618f8a251472 0x97263fc4e10981 0x2f443094c8183b2)) (q (w 0x26ac6404bd18c2a 0x320e2b5859c9903 0x24d234cc69904b9 0xd5a49aca550422) (w 0x321e1248c858572 0xaa2644c0cd0375 0x322e2e185bb057a 0x11cc646c3a90731)))) (q (q (q (w 0x32462168c8f88f2 0x170a649c42b0b85 0x325621585bb057a 0x170a64bc237145d) (w 0x32662158c950552 0x326e0dc81b704cd 0x16324dbc9b71021 0x1a9417c4c9d87da)) (q (w 0x15a44018560993f 0x1c26384854e9007 0x7760f181dd145d 0x13c2572cae514a9) (w 0x18c43178ca187da 0x329650a88c89947 0x183a346c68d0c85 0xaf43174ca788f6))) (q (q (w 0xecc1d584769953 0x32b62c788029957 0x3232657c6291799 0x32c623c84730066) (w 0x1632659c3ed0acd 0x327c12f4cb584a2 0x2e265c4830a996f 0xbe4601c1d91805)) (q (w 0x32e64d5864f04b2 0x227a65dc1e11159 0x1f45174cbd8aca 0x173437c407b80f6) (w 0x28be29c85a480fb 0x754633cc670c21 0xc041544cbf8552 0x18bc1f282b90ace))))) (q (q (q (q (w 0x319a660c57d0c5a 0x16ec06a8cc106ea 0x329462685cd0b7a 0x319e2e686130bfa) (w 0xf9e2b183e70ad1 0x210c660c5f51099 0x223c2fa88d09987 0x21342fb8806998b)) (q (w 0x20442fb88ac998f 0x332e1c983f89993 0x2342666c4070b3d 0x1ff2667c81b0bee) (w 0x100c2cc47fd8766 0x334620387548b33 0x31762018c5d0a09 0x2032669c3290f39))) (q (q (w 0x205a66ac5f50bee 0x335e66a888b0bf2 0x184266cc4030a09 0x4ec3d24cdb8ffa) (w 0x17e44424cdd906e 0x338626e850099bf 0x1842671c0ed1219 0x146c3cb838d0a7e)) (q (w 0x15842b48c6b0442 0x1fe437784b9197e 0x336c578858f08c2 0x16ec06a8375189a) (w 0x17e44414cbf8b7a 0x17dc4104cdb901e 0x100c1fb4ce591ae 0x33a62fa888499cf)))) (q (q (q (w 0xc3265fccbf0c25 0x32d61f38563196a 0x1a3a530c59314c1 0x214a109c2130c8a) (w 0x1b2a675c75f04ea 0x33b6462800f0012 0x33be13782690011 0x33c6137826919d9)) (q (w 0x33ce13782690f2d 0x20c400780090f69 0x75c0dc4cf58026 0x12d4222843699ef) (w 0x3c00987b8896b 0xb7a67cc84b0012 0xc2a67dc1eb0202 0xf3a67ec30f0486))) (q (q (w 0x17821e7c4c714fe 0x8745194a35946a 0x28d42ef4cff84ce 0x133c26887aa8bbf) (w 0x296e52d859e946b 0x1d92680c3870829 0x1dda681c7a9091a 0x1e42682c8a5091a)) (q (w 0xfda683c82d09a2 0xef41fa4d0993d2 0x34361de83f69a17 0x1e5a687c42f191d) (w 0x344645e875b04d6 0x129c1c78b410dd1 0x344e0f582de9683 0x11ec68ac4050a09))))))))) (q (q (q (q (q (q (q (q (w 0x34662c98c5a9a2f 0x28d43cd84dd114d 0x34762c787269a37 0xd9268fc5cd0c5d) (w 0xfb42c44d21865a 0x349613781d69a47 0x24a268cc2271a31 0x171459549298b26)) (q (w 0x287668d8a1c9657 0x346e3178d230c61 0x13c2691c48d1821 0x113c59483eb09c2) (w 0x184c1d986e49a4f 0x1b9430a4d298c22 0x34a42f1844b0706 0xf240a984c29a57))) (q (q (w 0xe9400d80429a5b 0x34061c18d008037 0x105e20b83810831 0xb0454f80730615) (w 0x14b42cd4419857a 0x34c62da850c9a5f 0x10a624c33d1891 0x14141fc83a5003a)) (q (w 0x1c6a00ec4050166 0x18ca021c57716ba 0x56a5aec62f1a4e 0xcdc3174d2780ea) (w 0x11a416e4d338bb2 0x34de209838c9a6b 0x18c269cc1550981 0x8442a64d3b8692)))) (q (q (q (w 0x34f626486328a9b 0xd4a69fc07502c5 0x32921a8c35103a2 0x1de21a9c8ab08fe) (w 0x22d2241c47f0906 0x120e24187870902 0x3506442848d0ee9 0xaf42db80d50559)) (q (w 0x120c6a088929a87 0x35061de88de8907 0xb626a2c2bd05ad 0x273c4b94d479a86) (w 0x1e363c68470939f 0xab26a4c7270b85 0x352e16e82d7019a 0x11da6a6c5930c71))) (q (q (w 0xe6423a4d4f8732 0x354e1f8808e9aa3 0x62c0c8863300ce 0x11c41d586149aab) (w 0x11ec30a84829aaf 0xc341128c889ab3 0x130450e4d5b8616 0x292c2ce4d5d8992)) (q (w 0xa0c13e8c429abf 0x358e201881a9ac3 0x19ea6b2c5db0719 0xa046214c15982a) (w 0x37c0994d6784f6 0x35ae051819a9ad3 0xb126b6c0a30331 0x187c06b828d0b8a))))) (q (q (q (q (w 0x263c4d8816b05f6 0x2a8a06bc31f0ce2 0xe32338c0a30806 0xc5c4bd45dd8bba) (w 0x35a65db8d689adf 0x35c61c08387093d 0x307a06cc37701b1 0x119462b4c1f86ea)) (q (w 0x32be2278cae9ae7 0x305a25ac0d30969 0x14643724c1780d6 0x23b627c88ec8dcb) (w 0x274a377c58f0ddd 0xdcc5ee49d38b26 0x6e0fb801a97bb 0x344a0fbc0130f2d))) (q (q (w 0xd644db47978212 0x344e24a8d56936f 0x2c42547c99d151d 0xdb42114b119412) (w 0x145628a87228847 0x84a391c3750fe5 0x285469442138362 0x32c60178cb08fe7)) (q (w 0x35a2694c20305b9 0x6bc0ee4d5783aa 0x34464388d1083bb 0x2ae05580050159) (w 0x15842b180770799 0x7de0eb81f6815b 0x16c2536c4e514d9 0x2c28545b1863e)))) (q (q (q (w 0x2c6e1ba8b1a8a17 0x16f267ac83119e9 0x56a6b4c8670bca 0x20ca6bac005000e) (w 0xca42a94d778bea 0x35ee2bb881a9af3 0x14026bec23f132d 0x10143b14d7f92ea)) (q (w 0x360e20287409b03 0x361600880150f71 0x2b26c3c2b905b1 0x362e1c48d898a36) (w 0x106c6474d8d8a2e 0xab400381ee9b1f 0x364e01782dc9b23 0x365637a89b114a1))) (q (q (w 0xa9467c821b038d 0x6da6c2cd850536 0x1fcc16e4d9783ae 0x15841dc8ce69b33) (w 0x1dc1164d9b8ad6 0xf26cec5630ac2 0x1c1429b403d80b2 0x367e0ff8d4a8e0b)) (q (w 0x18426d0c1eb036d 0xaf416c4da38582 0x1fcc16b4da58c22 0x16326d3c29b0ba2) (w 0x326a6d4c56307ce 0x33bc0078dab8026 0x36b6134826f03ae 0x33bc00780130d8d)))))) (q (q (q (q (q (w 0x1c526d7c26f04d2 0x2324004800f0026 0x36ce065815c9b63 0xc2a6dac0cb0615) (w 0x74450987cf8f9e 0x41416c4db7865a 0x1c2e38585509b73 0x18e26ddc5850c65)) (q (w 0x177c3f54dbd89f2 0x91c18447eb8b0a 0x1fec0ff8ba89b7f 0x3c00981bc9b83) (w 0x7da6e1c5170012 0x4c0db4dc5852e 0x1ea426988a49b8f 0x372e1308a129b93))) (q (q (w 0x572340c6810d59 0x1ab6637830d00ea 0xddc1b9837d1741 0x373621585ba9743) (w 0x191a6e7c42b15bd 0x2aca09bc139026e 0x374626e8d959b2a 0x1b246e9c0eb0c8d)) (q (w 0x375e0aa84c29bab 0x36da6ecc67502d5 0xf245894ddb9b8a 0x1b9e37386129bbb) (w 0x1c1e528870714a9 0xc3c18683391b89 0x29e05382669bbf 0x37126f0c50d0acd)))) (q (q (q (w 0xc226f1c27b0502 0xd416c4de58546 0xb626f3c2a31752 0xd40f48de99b8a) (w 0x37b62ef862e9bd7 0x12d639484b50c61 0x11e44e883a914b1 0xc4418449d188e6)) (q (w 0x37b45fd85e094b3 0x12dc3564bfb9a36 0x37c62b485889bdf 0x1852018c0311b25) (w 0x178a1d7c3b1075e 0xb621d8c2a3052e 0x164c2b44d938196 0x24a42c98a3c9be7))) (q (q (w 0x2fec1268dec947b 0x36a412685629beb 0x37e608382d89bef 0x4326fdc71714a9) (w 0x185416e812508d2 0xd946e2820703fe 0x2cac30f4dfd8616 0x25bc2e34b2b8952)) (q (w 0x303c30a496f8a02 0x2b7a6ffc53b181f 0x380660685e3088e 0x1be2701c3370615) (w 0x1dc5294afb95f6 0x26641ad4e0580e6 0x3c00987689333 0x381e3be80090efa))))) (q (q (q (q (w 0x18c2704c45f0335 0x11f44cb4a8d951a 0xf8411e81fb074a 0xd7c1b085050a06) (w 0x1acc37980b10166 0x7ee33d88f70cbe 0x4c00780090e39 0x79c16e423d917a)) (q (w 0x28642908ccc874b 0x251c0a4867b1646 0x31ba23ec097080e 0x240dc48bd8432) (w 0x370c6b44e0b8026 0x383e2d186109c1b 0x317e04c83bd18bd 0x1b1a707ce0f0c5d))) (q (q (w 0x384e3658e118bde 0x207470ac5ef102d 0x38662f7889c9c2f 0x386e16e81010349) (w 0x251c70ec13b0f35 0x17bc4194e1f8332 0x84438489509c43 0x17cc16b8d608e13)) (q (w 0x33b413e81d7036e 0x7dc009800f0012 0x383c28e85cd0bb2 0x2eb2707c27d0506) (w 0x17cc6764bad8a56 0x4c6e181f713c6 0xd041a285fd194a 0xb5c6214e239c1e)))) (q (q (q (w 0x4c00481b71c46 0x17f4652800f03ee 0x383c1a0834503ae 0x22442f7888a9c1f) (w 0x383e1418e0e9c47 0x317a712c5cd0c21 0x20b4415874909a2 0x225a62fc8350f22)) (q (w 0x14a41fc4e27877a 0x38ae2f788ce9c53 0x52470e4e2d91b6 0x38be19983089c3b) (w 0x310a51fc58f147d 0x164401b4e318bee 0x17c42fa88d29c67 0x17cc2fb88d29c6b))) (q (q (w 0x222a71cce171c6f 0x17dc3bf4e3b8bee 0x38fe2fb889c9c7b 0x3c00980090f95) (w 0x62c033808e9c83 0x179c45a4e438322 0x179c4524e459166 0x4f43c84e479146)) (q (w 0x392e68688189c93 0x393612d8939128d 0x96a720c8ab1c81 0x243634e4f938e) (w 0x22ec728c00f0026 0x39562f388b29ca7 0x33b272bc34106c9 0x7845054ced8026))))))) (q (q (q (q (q (q (w 0x1d2441980ed012a 0x25fc1fb4e598eda 0x254726497f84b6 0x39762f387a69cb7) (w 0x397e40f81e111a9 0x317e3a4840518bd 0x1d7c72dc2111cb5 0x27442604e6191b6)) (q (w 0x398e27c842b14fe 0x399655980a3122d 0xe4c733c0a307f5 0x96402e8c969cd3) (w 0x28c12e4e6b84ba 0x39be172835c9cdb 0x2212738cdeb05b9 0x17dc2fa88110212))) (q (q (w 0xbec03082149ce7 0xfc42c6421585f2 0x148c0fc85369ceb 0x10646da81b683f3) (w 0xb5c16c80350582 0xaf45794e77857a 0x39e60518a0a95e7 0x17b445985d11169)) (q (w 0x1a546124e7b8be6 0x2bcc73d88109cfb 0x172c34e872495e7 0x2eca158c2b10366) (w 0x172e30f85010b8a 0x1a7628e85190c1d 0xfdc1c983bd119d 0x15b42a6472587f2)))) (q (q (q (w 0x39fe00682a89cf7 0xddc1ba837f1621 0x3a0e15185be9d03 0x3a1606c855f0461) (w 0x3a1e0a480950331 0x1b0a744c56f0c85 0xc8c5374e8b89aa 0x3a364f48ce694df)) (q (w 0x295202ec05d042d 0x135436442178806 0x10fc28a4e8f89b2 0x2fd62e28bf49d23) (w 0x972749c3c90ad1 0x2b1202ec25900ba 0x13647454ac58912 0x3a560ac89729d17))) (q (q (w 0x96412d802103c9 0x79624286c28043 0x86321868b0041 0x4b2345c0e7032d) (w 0xf7c2b94e978202 0x3a6626785028ae7 0x1e626cdcd9b1579 0x18246bf4e9b89ba)) (q (w 0x35fe30f85530e72 0x25d430e8ac50ae1 0x3a7635a86b91362 0x35fc301860112ed) (w 0x25de71d880c8c07 0x1f0a6bfc13b0f31 0x159271dc27304da 0x10ca74fc5790786))))) (q (q (q (q (w 0x7c2750c5c310ce 0x27c45954ea383fe 0x164431c4b2b9362 0x3a9e19f8a969d4b) (w 0x23dc754c6f31565 0x9bc13487c29d57 0x103c74c4ead9d4e 0x3abe07a863a9d33)) (q (w 0x2ec00f83a10d7d 0x187c1ee805b0882 0x6640cb85010a06 0x25d4398816d02d6) (w 0x1aa448c86730cfa 0xc7c09d84dd05f6 0x5242678b96803f 0x2ee4bc836080b7))) (q (q (w 0x1674281856b1a79 0x1adc35c8a1912ea 0x5b624286c882d7 0x150a220ca871539) (w 0x1afe30986738766 0xd7c35988f71641 0x34f625785be92f3 0x3062758c8f70331)) (q (w 0x4ec17d4eb389a2 0x299e53386fc9d6b 0xbea75bc5cd0c61 0x2c8275cc35d0592) (w 0x3aee28186fd0cfe 0x240275ec3450f85 0xb2c0cd4ebf8146 0x15345c3861c9d83)))) (q (q (q (w 0x3abe0788eae970f 0x83c0ef81db01b5 0x133c30f40db841a 0x3af61a08ebc83bf) (w 0x1912761c4e10c61 0xaa204dc09f0136 0x2544cc4ec581aa 0x3b1e49c825a9333)) (q (w 0x3b2626781491655 0x224a765c5e71121 0x3b22766c8910bce 0x2464767c149133e) (w 0x2c2a768c6b30d6a 0x14ac6534ed3877a 0x187455e85050b8a 0x1ae44d88a1912ea))) (q (q (w 0x329e20186b50d6e 0x223c446856d177e 0xc6431c85910b26 0x22144a28829112a) (w 0x101413c87509dab 0x25d45598503111e 0x345c5ef4ed78d72 0x9cc13c87c30ea2)) (q (w 0x345e35c897504da 0x17e297852100bd 0xe8c02f83790d0d 0x223c20185050b3e) (w 0x221c42c85471a2e 0x128c2d385fd058e 0x1adc50c86b313d2 0x135426c86b912ea)))))) (q (q (q (q (q (w 0x15b4653405f9dae 0x17c4468d17111e 0x1b84247405f92ee 0x2eb430e46878d0a) (w 0x13ec02f8bbe975b 0x20a444a83191daa 0x159202fc885128a 0x34da653c241049a)) (q (w 0x8444804d178822 0x9740ec82dc9a6f 0x1acc07389131dab 0x28c76bc35f12d6) (w 0xc6402f87f11db3 0x17e4148977112a 0x2bd276dc21105f1 0x9fc3e14edd8536))) (q (q (w 0xffc7484edf850a 0x140415a861f0802 0x17c7114e918a06 0x3b86073890680bf) (w 0x34aa02fc05f1085 0xbea771c7f3057a 0x24644838b4b9696 0x5241af86b311ee)) (q (w 0x12bc2228ae09dcb 0xa6c2ea85bf05b2 0x2dc65b8836095c3 0x1f0c0218ae11d95) (w 0x25dc578826d04e6 0x1c9c5b64ee79126 0x3b9c7658e3b0536 0x17c447889312ee)))) (q (q (q (w 0x11ec5c8879896db 0x14e430984c91652 0x38ec5aa85d90086 0x2e46414885b1112) (w 0x222c3938af9141d 0x2e444bb888f1c76 0x210c4428b6d111e 0x1ff47124b6d80be)) (q (w 0x165c50787fd937e 0xecc5944b919116 0x38ee4df8e251d6e 0x1afe5aa85d90d7d) (w 0x1fc45b68b911289 0x39c0974b6d80be 0x3b9e30485009723 0x29a4774c47b137d))) (q (q (w 0x347c57783110992 0x3bae4458a0f0aee 0x283c48c8acb13c5 0x38ea565c35f0d66) (w 0x1e64507885b1112 0x8445658311062e 0x3bac44687271052 0x2bba565c8851116)) (q (w 0x29a42cd84c90ad6 0x26fc712847b0a56 0x3bb62648ab29dd7 0x17bc775ceeb1121) (w 0x1adc50c888f1116 0x2b2c442831106be 0x17c5b68843128a 0x17bc50c8eea9ddf))))) (q (q (q (q (w 0x2832775c35f0d6e 0x3bac18b87991c76 0x2214414885b1112 0x3bbc565888f1116) (w 0x2db4421805f128a 0x2b2e2b58598941b 0x251a5b6cb850ac9 0x3bbe33f8eeb8146)) (q (w 0x3bc6354867d1dd5 0x222a779c8f71dd5 0x291a77ac8930bd2 0x79c6a54a47877a) (w 0x3be628f859a9def 0xb72779cef30d65 0x3bee0cd81d901ce 0xbf277ec52304b9))) (q (q (w 0x1a9610889510d4a 0x2bd277fc0df069d 0x17c44734f0184ee 0x3c161518f038bd6) (w 0x3c1e47584cf1149 0x4ba493c405124d 0x115427d4f098056 0x249e47b89269e17)) (q (w 0x14126a9cd53031d 0x30fc0e14f0d922e 0x377c10c8dc49e1f 0xb741d281eb0a1e) (w 0x66c09a80e705b2 0x95a287ca170332 0xb74105825783b2 0xc4409a80e7061a)))) (q (q (q (w 0x19fc1af81990336 0x1902788c6bb1356 0x377c33687cd10ca 0x16411283a50296) (w 0x143c07380f701e6 0x59417a81990336 0x143e49381550946 0x143c37e8f11006d)) (q (w 0x13ec20280970a0a 0x143e22a85eb10aa 0x25aa3e6c2251739 0xe9413380e70126) (w 0x1f346ef831103fe 0x2152432c22502a2 0x5446ef49278bd6 0x24c44328714973b))) (q (q (w 0x332c46a4865942e 0x25478886db080a 0xd4c42a8865006e 0x6a44a4850f08fe) (w 0xd4c2f5876086a7 0x3c0db82de86a7 0x37140eb80130012 0x377c122818e85bf)) (q (w 0x90c1ab450f8672 0x52a432c30b061e 0x1d0a320c6410cda 0xb6418788f701ce) (w 0x9ac1af8dc50d66 0x894052826703ce 0x23ac3d487150652 0x285c49885eb1192)))))))) (q (q (q (q (q (q (q (w 0x66c49c825e814b 0x764073820b0cdb 0x1d0e16b82d9061e 0x1d0a49cc2470619) (w 0x3c0c1518f138146 0x29478bc0371e2b 0x2cac33c40a5833a 0x39c0ac8197114a)) (q (w 0x2ea46f382d9036e 0x3c6609a887d0546 0x3c0a78dc5ef11a9 0x137419480a51e32) (w 0x6742f588eb0f52 0x2524052c927142e 0x254505435386a6 0xb5c4e680e703b2))) (q (q (w 0x39042848a1705b2 0xc3c18583350672 0x40478989cc9293 0x3c6650b830f05b2) (w 0x225c2e38b2b1165 0x19e40ac89b1143a 0x39c08081970f96 0x285c09a88b705b2)) (q (w 0x11541a986a08b8f 0x19e44d885ca86a7 0x1d6a2e5c8f70de6 0x28c01b8227012e) (w 0x3c7e23d8c709e3b 0x2ab4280845d15b9 0x115c22d8b3c9e43 0x11ec5344b3d9e42)))) (q (q (q (w 0x27a470483f89e43 0x382637e86f30cfe 0x141422d845908a1 0x311404b84519c12) (w 0x67422cc5f90e8e 0x1a06340832a988b 0x79c771826d1b89 0x254073803705ba)) (q (w 0x4d450a8199032e 0xa8c71a4f238546 0x6f45418e349e4b 0xb5c0808c1f1e4f) (w 0x285c0a88f2505b2 0x80c2878dc49e53 0x1844092812705ba 0x22795ca150c26))) (q (q (w 0x63a796c5090a1e 0x3712797c30d00d2 0x6ec7978339040e 0xdfc07086151e5a) (w 0xa5c79583b1181a 0x3cae50b8a150546 0x1854101800f19ed 0xcd419c81250202)) (q (w 0xc3c18582d905ae 0x285c50a8f291e56 0x38d2622cc4506a6 0x2544b54cf79bce) (w 0x4bc2e78a049e53 0x16042b24f2d8c26 0x17e42f8881c9e5f 0x3cce63c83089e63))))) (q (q (q (q (w 0x29a79ac3d30719 0x16e465f40a7844e 0x17e461b4f378b6e 0x171423d8c12986f) (w 0x1852609c6110c2a 0x1bea79cc38d0a7e 0xb6267bca1719ee 0x172c0cb80e71e4a)) (q (w 0x33dc19484dd026a 0x33de22a84fb02b2 0x219416c812517bd 0x4943094f3b8546) (w 0x219418582d90582 0x3cfe2f887a69e7b 0x33de67b8f3b1c69 0x23a279fc4dd1e7d))) (q (q (w 0x3d0e1518f418be2 0xc2408080731101 0x3cca7a2ca1705b2 0xc140cb88f70d66) (w 0x4d416c8f4501ce 0xc1667b8f4319ee 0x33dc1828f3b1e81 0xc161a98c45186e)) (q (w 0x2f4a622c2211e5d 0x101404b8503122a 0x26a618289a899ef 0x54420c850f19f1) (w 0x185430987b90406 0xb5c09281210202 0x143e50b884b05b2 0x143c4eec2a313b9)))) (q (q (q (w 0x26a41a981a908aa 0x11544ee450f860a 0x1cc52c85ca9e67 0x40409a87b9032e) (w 0x3ccc16c8f3d01ce 0x6743c984dd142e 0xc144d4850f10ae 0x143e4ef830586a6)) (q (w 0x26a615185f11165 0xb640a881010f95 0xc144d48a171292 0xc143aa81a90a1e) (w 0x26c450e861e9293 0x1f2c33c85c502b2 0x40409a81970c26 0xb6479e80e7024a))) (q (q (w 0x1e741948a171352 0x252445b8847033a 0xc162878353060a 0x11621a9c3630619) (w 0x107c473450f8346 0x140423f8760883f 0x360c5fb4949986a 0x36045fb4a598f52)) (q (w 0x252452c84dd11d6 0x1014201875c9293 0x2fde202875894b3 0x2bb478e813506a5) (w 0x14ec6e2435397a6 0x30d630a8aed84fa 0x3a4d2c2411349 0x11ec61a4f1d8832)))))) (q (q (q (q (q (w 0x30d6281850114b2 0x184c30881251a51 0x37f4188861f0b8a 0x285c4d28dc50a12) (w 0x33bc01b4d29942a 0x5640cc80170146 0x26c469481351e46 0x30d437e86f50cfe)) (q (w 0xa5c50a8a170346 0x3d04151819f1e7e 0x26d471a4c358546 0xb6416b89c3024a) (w 0xc142878f0b186a 0x2546d68036986b 0x8946cb4d298126 0xdc187826f1b96))) (q (q (w 0x66c0cb80a3026a 0xb5c4a486fd0cfe 0x365e16c80e71386 0x365a791c13d14f5) (w 0x30d478282d90202 0x143c50b81a3033e 0x11fc4714c35860a 0x3cfe61a89de9e67)) (q (w 0x185430982031e39 0xc3c3a189cc9e83 0xc4445585c71a52 0x4043e589c5065a) (w 0x3d0445a8a1705b2 0x270c09281010f96 0x285c4d482d905ae 0x30d445587551e7e)))) (q (q (q (w 0xc16182819f0346 0xc2a2e3c09f187d 0xec24e6c18102ea 0x3c9461b4c35889e) (w 0x12cc79e80a49a53 0x34a44e684f30352 0xb72052cc37060a 0x12745768f3d8dca)) (q (w 0x184c3088a15024a 0x143c1828c351e0a 0x32bc3094aed814a 0x4940808d97136a) (w 0x2bb416c82d70616 0x13cc2598a17134a 0x2940cf81a30a1e 0x26a440840a5860a))) (q (q (w 0x2bb6052850f8bf2 0x13cc2598f1913bd 0xc140528aed139a 0xc161d9849e814b) (w 0x273630986110892 0x19024efc0a304bd 0x3bc6b54aed8f8a 0x75c0078e0a986b)) (q (w 0x2f0c75b82aa9b2f 0x382e19e814d02ea 0x8c40c7857d011d 0xaac123800d01ba) (w 0x4ba047ceb70c66 0x175c1558a05019a 0x30140258613137e 0x3cfe2e687f89e33))))) (q (q (q (q (w 0x1a746028f1903ed 0x3d06025812e9e33 0x3d0e009800f02b9 0x2ca41c685830c65) (w 0xd84166825c9e8b 0x3ec31f86669e8f 0x3d2614281f68ccf 0x15dc46e4f4b84fe)) (q (w 0x14240044f4d91c6 0x36fe19d8dbe9e9f 0x3d4619b8e770c5d 0xc2a791c4d11e45) (w 0x5545e1808f811e 0x6a462484e9067a 0x2a34259830c9ea7 0x2f127aac33b048e))) (q (q (w 0x2eda5e2c1d1048e 0xc227abc5bb06ee 0x12cc18547cf8f9e 0x34f45774f598c66) (w 0x23146764d3d8b9a 0x370c6cb856299db 0xcec5d14f5b8c6e 0x24e619d89389747)) (q (w 0x82c727ce4f0a05 0x3d76319830d0992 0xc327afc0991201 0x3d8e19d8f618482) (w 0x3d8c259833b1b75 0x301424e84e09ecb 0x156c1184f679786 0x1ca449c84c500ee)))) (q (q (q (w 0x554318830b0c66 0x8c662484e9067a 0xd827b4cad10cf5 0x2dca7b5c40302d6) (w 0x13142adc0770ab6 0x18c475b8633086a 0x3124274833d02aa 0x2ac47a786f096e7)) (q (w 0x6645e1867b1432 0x285409a84b302b2 0x1c827a7c0a3142e 0x3db60518ab11e22) (w 0x346c27284350989 0x1bc411580770b12 0xa5c0fb85091eda 0x3d3c186830b0546))) (q (q (w 0x10d62b58a17142a 0x3d3e1238de51c69 0x3d2221ac455086a 0x15dc2c287cf052e) (w 0x10d601b8a15086a 0x49416e820305bd 0xcdc31386130c22 0xb7e50a84350676)) (q (w 0x3714080821f1911 0x1854026853f025e 0x10d650a8bb7071a 0x15927a4cd1f1c69) (w 0x2ba42824f6f8792 0x1ae450c89750b3e 0x100c1af8ae98d6e 0xc0c53b86f09ee3))))))) (q (q (q (q (q (q (w 0x18dc7b74f7382b2 0xa8c2f888e09eeb 0x285c0518f730e86 0x3dde0db82d69ee7) (w 0x75c7bcc009001e 0x3dc47b982851b8a 0x34cc7a483110676 0xdc50b8a1505be)) (q (w 0x28540808e7085bf 0x3dce20188509ce3 0x39c43dc89dd1389 0x3d3e50b84551e9e) (w 0x11ec295859910a1 0x33e43098611050a 0x3d3c19d83370c4e 0x27743a14f4f8ad6))) (q (q (w 0xcec73887b902b2 0xb7c0518f4f1e92 0xb7e01b8a1708aa 0x39c43e589a91389) (w 0x39421a4743942e 0x12cc272844f061a 0x934319862f1eb2 0x218c50b874303a2)) (q (w 0x10d41888ed6886b 0x6a416f88470146 0x13ec61b8a1716e6 0x18dc052803708aa) (w 0xa8c49c8dec85bf 0x10d64dd830b03ee 0xe241c584f11341 0x26a612686328e87)))) (q (q (q (w 0x37ac2f0837f023d 0xb74151829703ee 0x17ac38a49dd85b2 0x26a44ee81011ce3) (w 0x285c25981590c62 0x3db437849dd9376 0x37b42b58bfb0456 0x10d449c8509050a)) (q (w 0xc2c15182971bda 0x285c01b89dd061a 0xc0c53b8e70886b 0xdc21a8f1502b2) (w 0x249c50b8637014a 0x29416f82310352 0x10d661b8f0b0c6e 0x22cc493c5ef1159))) (q (q (w 0x115421a86a09273 0x8ac5fd42df85be 0x16dc4e04435861a 0xb423a84470bc6) (w 0x74409783b500a6 0x126430989650396 0x10140ca49c189f6 0x261c3e58017099e)) (q (w 0x270407381031102 0x5440a6817109f6 0x6a405181550672 0x3cb20b8c13505ea) (w 0xc2463782ab016a 0x1264120819d03a2 0x2ac427a8ab2832b 0x2acc27a8abc9383))))) (q (q (q (q (w 0x31c22980e489eb 0x656124819493bb 0x25aa5fdc40314b5 0x1e9405188510652) (w 0x9fc2958bfb11ca 0x6740ca80e7006e 0x16d42b4419592ca 0x31bc35682ab1ce3)) (q (w 0x4ba155c6370612 0x1d40ae80ff016a 0x18dc11082ab143e 0x27760e8819d13ba) (w 0x1e7445780a31815 0x184c4ee8195112e 0x4d427d8a1d0932 0x65601b8171033a))) (q (q (w 0x137405185cb0331 0x210c44a87990652 0x6740ca84f9110a 0xdc16f813502e2) (w 0x239426788a082e3 0x25d438b85030b3e 0x296412d86971226 0x133c3a94195806e)) (q (w 0x13e44bb49dd8ec6 0x31be19c8f609817 0x172a0b8c1a902e2 0x28c63b88e50652) (w 0x3c565fd88a10f4a 0x31da796c4531409 0x28c3c988511d56 0x9fc755cf15108a)))) (q (q (q (w 0x6744b2852b006e 0xca459c8c769e2b 0x211c44b879d0146 0x184c2e28f15116e) (w 0xdc27d8a1d0932 0x3b7c4474b39833a 0x18542958bfb1dbf 0x3c5423d8c289e2b)) (q (w 0x210c44a879909ba 0x67459c84f9110a 0x5c60e882df02e2 0x2ce601b8a591c9d) (w 0x1acc48982d104b9 0x25d45598ede9c9f 0x1e6426e8a910d72 0x2a460e88843112a))) (q (q (w 0x3b7e3d2832911c9 0x3c563d2813d1141 0x1d627a4cbef1565 0x3d663a38f4f8bee) (w 0x23dc3798503080a 0x3df6167881a9ef7 0xa225b2c33516c9 0x14ac5fd8f7d0a76)) (q (w 0x2ea7becf7b0336 0x365c18740bb94b2 0x2ec29d8f7f83ee 0x66409a8b651efa) (w 0xdc051869d1ef6 0x7432a86e28177 0x1b5c379848f03e6 0x10f41cf81f70cbe)))))) (q (q (q (q (q (w 0x2c8c184867b11ee 0x4d40b98199154a 0x2e447944173880a 0x7dc188817d0412) (w 0x2a7c0b9830f061a 0x4d45b241738222 0x14ec33e8d970332 0x82c12d81950d2e)) (q (w 0x17f405d89dd02e6 0x1264309869d0146 0x2ee01b89650a56 0x331a0b9c5f71099) (w 0x5c416f84fb0176 0xd84760825c8177 0x5f635d89ab0cfe 0x13540cac39f0d0d))) (q (q (w 0xfe4281850507ae 0x5f436d86fd07ee 0x203444a8751080a 0x216444388430cab) (w 0xb7c08880bb09f2 0x332401b80a30bfa 0x34c6a840bb8352 0x2e460ae800701fe)) (q (w 0x2e4459281f710c9 0x3aac29d85391e3a 0x1a744b286130a56 0x302c27d8a1d0932) (w 0x2ec0ce8cc910cb 0x2ee01b82df02e2 0x1bf4186867f16ed 0x296459c85030416)))) (q (q (q (w 0x2c962f6876082e3 0x5f437e4b39880a 0x2ce659c8c0b8a06 0x2294755c5ed101d) (w 0x23ac2f688209d83 0x3dee27c894a9e3b 0x13ea05dc0bb129d 0x302a7a9c0bb1ea6)) (q (w 0x3d3e7a78c0b880a 0xacc11b81f50d01 0xd841af825b04ba 0x140c37e86bb1356) (w 0x204c3d78747080a 0x3d3e7a780369efb 0x3df27c0c2370d01 0x28c30b82f51e9e))) (q (q (w 0x2f3c67c4f4f806e 0x19fc0cc81351ec6 0x5c420285030dfa 0xdc0518f4f0e96) (w 0xde42f988c282e3 0x10f41cf848f0dc6 0xfe4282836b07ae 0x5f436d86fd07ee)) (q (w 0x23c1864f4f880a 0x256412d408f867a 0xc247b1c20b12b3 0x132404781351c16) (w 0x28c0b2833d02e2 0x3d4c24c8c050352 0x3df20b8c0bb006e 0x59430b82f51672))))) (q (q (q (q (w 0xdc051803713ae 0x382e44c84de9673 0x382c1de85ed1e99 0xdac1eb843d073e) (w 0xfdc1fc85051562 0x5f436d86fd0e42 0x2c942b58617080a 0x35ea7a9c4c90c66)) (q (w 0x1b6c3908e4b1562 0xbac7c04d7b8ad6 0xd841af825b05de 0x35ec175c6bb1356) (w 0x1d1c407881f080a 0x185c7a988130f5e 0x2ce44eb84c90c66 0x28c0b2833d0462))) (q (q (w 0x5c401b82f50352 0x1aca0b8ccc90176 0x3d943e146918d22 0x222442d8f67050a) (w 0xb2c4d58e6a9113 0x399437e80f101ea 0x3da2165c4030a06 0x5a431981990ad6)) (q (w 0xb8c1af82cb0992 0x28c7b5816b05c2 0x299412e416b8806 0xc441af86b31226) (w 0x28c444888f02d6 0x210c40684fb0f32 0xb2e42c88870f82 0x18ba532cbc51b7d)))) (q (q (q (w 0xaae2bf82210556 0x365c07f80c71e81 0x2714184830b02ba 0x126460284f91e32) (w 0x13245328632818f 0x25944df852b17f6 0x13442204a658932 0x228446c80a30332)) (q (w 0x31da59cc7a51e2a 0x2f1626884418882 0xaac13f8a651671 0x301427c8743018e) (w 0x29742cf40c78932 0xd7c35b8a190557 0x17cc4704a658806 0x3d0c1874dbf9036))) (q (q (w 0x17cc4294e6b9b2e 0x14ec6df8a65100e 0x3c644df8e6b12ca 0x301406383110676) (w 0xb2c27c84990e86 0x3d1c40840c7833a 0x23dc359867b0d2a 0x28c27c8a070332)) (q (w 0x6740638885108e 0x1a463488360818f 0x4dc0b6c3ff02d9 0x66456285030a02) (w 0x1acc35c88f712ea 0x136c26b86c8826f 0x140c0b6850094cb 0x1f840b587a882db)))))))))) (q (q (q (q (q (w 0x3dac173887b118e 0x31dc47b860a82d7 0x5ac407878f103e 0x1a420b5c0a30806) (w 0x28c40d88e305ce 0x182e2f687a885cf 0xa1412d8b2f1b61 0x1a5454e8f4d0c5e)) (q (w 0x31dc33c867b13e2 0x9fc05188a509a2 0x13e401b860b0bda 0xa142ea8c42965f) (w 0x2a7440c85770c5e 0x179c33c881d13e2 0x1e3c40f84d118ee 0xb9c13f8b2f101e))) (q (q (w 0xdc27c80a302d6 0x152465e416b93ae 0x2acc1dc84a50ad6 0x25d40cc8ce71562) (w 0x82c47b89e91432 0x240435986b70d72 0xb9e051863706be 0x31da2a4c6b306bd)) (q (w 0x1ea44528b2f9206 0x2cbc3c74cbd8146 0x28c65e85ed101e 0x13e40b5831113ae) (w 0x31c4a589db006e 0xdc05d8171033a 0x3c240f740bb85be 0xb74101849901c2)))) (q (q (q (w 0x140a063c965020a 0x3cac37e816b8992 0x13ec0aa8f111e26 0x6a404c8885080a) (w 0xec20b8c8430ea2 0x12640d48613018e 0x2ec16f81711b72 0x2dcc27d4171806e)) (q (w 0x272e0ec89ca965f 0x2cbe50b8b2f0351 0x10dc65ec5c908e9 0xa8c16e8203018e) (w 0x126408289650352 0x5c459784f91b72 0x3a52063c0bb142e 0x222c5078f3b1bce))) (q (q (w 0x3d720b8c19d142e 0xc442b586330966 0x223c2018f711eda 0x13ec05181711112) (w 0xb7c01b88851086 0x7ba0b8c0c70176 0x80c796812f008a 0x4144b2861305ba)) (q (w 0x6740b88db90932 0x3d7a063c0bb018e 0xc34177820b14de 0x720b8c0990d22) (w 0x1f0c35b81f30cbe 0xc4419a833906be 0x140c747865902e2 0x3c4436d86fd158a))))) (q (q (q (q (w 0x216408884fb02aa 0x221420287c1110e 0x1d4442181a90132 0x5c611884fa803b) (w 0x6a232ccc8105b9 0x2ec00e889502e2 0xb7c01b80c71126 0x1bf4562816c803b)) (q (w 0x1a441778f110c92 0x28c1888321064a 0x244c011825c82db 0xd7c4b586b3026e) (w 0x3b2a09bc0a302da 0x216409b416d8546 0x6743cc87c1110e 0x2b145324171806e))) (q (q (w 0xbbc47b86490de6 0xc940b486910332 0x222605183110642 0x4e4011864714c9) (w 0x66412e8ac5017e 0x1ae447b891312ea 0x22241af896b0d66 0x1e640b888898146)) (q (w 0x210c449801d033a 0x216444387c1110a 0x31c16f80370176 0x3c442678c2a803b) (w 0x23ac3b088a5080a 0x3c4437e8ee682e3 0x140c3018d80965f 0xd8418886b912ea)))) (q (q (w 0xdc0518b2f0d22 0x2fc2528aec9857 0x240447b80650332 0x243418886b3004a) (w 0xda4304869106c2 0x1bf41fc83f70a0a 0x27742028f110db6 0x28c27c82f51856)) (q (w 0x28c27c8171006e 0x17a44564025806e 0x940b8c8b500cb 0x132c343402582ca) (w 0x140c282839f07ae 0x1b6c37e83f907ee 0x1d8445284051e22 0x2bb643d88c7116a))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,1188999232510689289),(14,67405510514773068648554649),(15,309515236545801054768156917789),(16,50180425894264476946815888659252052002),(18,41875712456992799794725488207529640001),(24,12282093703),(27,1425454),(30,3122293541407430269144091266337316039026720785),(31,106115020251296),(33,1139543212648267957),(39,7822338328240803946633),(42,62871485144761566481203340),(45,4612122917624391098390),(46,91284894117785883076034598),(47,1135024766727962710),(50,991328),(61,16616688715103144019930474951534026758),(62,9335174031210079281335),(71,344407132007951687922305863251728260079760),(77,14942159963120948363279),(82,76171108290306255799656535),(83,71939757079054428111249543),(85,11678122127),(86,8781713157805590659276),(93,67404698835513078512361625),(99,75263860383661485056073881),(107,1032498818955813392054854328346),(108,16040878255),(109,2028404386284037923464322595741730),(138,86448231532086432966516750),(142,136355885326525),(143,873791246241448070),(155,254561619001684729990751702135696498376733),(175,119859250954395),(176,107214867234971),(181,193528878342224),(182,7896048737295333793878),(184,2031712),(185,12885426231),(190,1950094376470700046),(194,121508719665298),(202,2434136767347830231678982065504280),(214,80273610948643),(217,11289920813158069854226),(218,194621209362531),(219,873790146729820294),(220,873792345753075846),(221,873796743799586950),(222,124804368777350),(225,14905419600110310195234),(226,1094477526070509718),(227,873793445264703622),(228,873797843311214726),(235,107214464712872),(238,2089335797133173826439968242941962),(239,14020088509750865256508),(242,1002768005516987078039959044162),(246,100067236446375),(247,95668787273862),(248,100066833784966),(251,1026919683100868776),(252,1621361843598065703),(253,390660774542793824806364689483517751599118),(265,163425616307353245215308726278),(266,777516413555760094553181634604),(267,1657393389933256801),(278,837765199746654346),(279,1053944579064430763),(280,9335169514413695025309),(281,1053944578930204810),(286,1053941280395296874),(299,1360178899841269774),(328,1094477526070542490),(329,11585073225236054728730),(330,7383693401798483610300883088785451),(335,1099011913835520147),(340,837769598330101906),(341,1657461566566441040),(342,1089973376486105234),(344,36272091640008663909163026),(346,14020966716625669070901),(347,517249969341432039186687935647780430217282),(357,23112771386639551493726932010875816005090111307823),(362,100616455241779),(367,67404698835508679593369687),(371,67405657732891802423754799),(373,71946980590261139478941483053223215118),(386,1049458024551973016),(397,14020088512500382261301),(424,1135012671898730652),(425,708160040041841365379309035575),(444,14794739153262386675778),(458,12027736550504451858438),(460,13423403142),(461,14362927238),(466,100617059377302),(471,16711819465),(472,9298262511619103187123),(480,12175328519691929477130),(485,128657491853515),(486,119860459298954),(487,8634076146023963771018),(488,128657491845258),(499,1071985919098724522),(523,16107839632),(524,134702725243019),(526,284756435538809090376894529542),(527,9150674997646566547539),(529,282280555275775397087943393298),(537,981902380739747986),(538,42041866003515191594967011814043500683),(539,1089990970819895442),(544,481935743770664974),(552,53332153073678),(556,100065222598743),(561,626472924476817990714052501698),(574,508963388849086481),(577,136353804386393),(585,8412692696941886718105),(587,23689961532),(602,76473708765672976156090523),(623,2515266406971510306941989988876316),(624,9335079443522806939842),(633,138553297944732),(634,508966138500882524),(644,100616656593031),(645,1022419931495751815),(646,1982691),(647,102816350470231),(650,297140974714950986839901093940),(667,13282196222757367775272),(672,136355549880488),(673,131957033337000),(674,74962293218737005824442568),(676,27649384508),(677,13577366650333239771233),(678,13355929156955920621615),(681,4612208486566060326968),(685,15906463915),(696,2271899778577775247328590166507564),(697,2515288693821595332952751874785324),(698,14027382918),(708,1080994218401956012),(709,623994626362167588914137374928),(710,1135039063399170220),(716,508966138500882520),(728,4612203982417885093917),(739,122407096840666035289022479),(740,109413085282471),(741,10589552563342484930620),(750,76473598022154291630325941),(751,9150688575525389566132),(752,1117027414004367540),(753,1135041812513849524),(754,1135043461982617780),(765,15053083658781287170102),(769,4612231007314788229180),(773,136349911277596),(785,8458074324795364698291946002014234),(797,14351864145614343323654),(798,1860046026913169450),(799,14499438098204019736582),(800,1825580289944514897476308764278790),(801,14315123789751604543522),(802,14942159955973048975366),(803,15089733908562725388294),(804,15089887040847405711394),(805,3023169),(806,235850613440526),(807,3547451),(808,37783101309053563839332412),(809,3252489),(810,23021037215447455394888280089867403509072578936846),(811,3318025),(812,1950159254032080910),(814,3318029),(815,3481873),(816,3514641),(817,3547409),(818,3186967),(819,1744450650320982378149293051691014),(820,3547417),(821,3186971),(822,211692274780913678),(824,508960090112778266),(825,131957033476264),(826,3547421),(827,3023135),(830,3514655),(831,3547423),(832,2515266397298923014271456770277404),(833,2434136757675242939008448914014232),(834,14499591248083033849922),(835,2434136767347830231678982132613144),(836,8228094636420488282251),(837,19194372122),(838,11031603344631304355874),(840,6936817980582996074510),(842,3481903),(844,4169432579003224735758),(846,16711983320),(848,16644751456),(849,436897547735842830),(850,3947873480190233624590),(853,14020088509750529450013),(854,8043694750228364476572),(855,3350845),(856,80273610948675),(861,3547457),(862,3187015),(863,1139547611030003880),(864,14647165200672710262850),(865,14942313105852063088706),(866,80273610948709),(867,80273610948710),(868,15052993570294320398402),(869,1089951383434608754),(871,8191327264457543041159),(873,508966136890081294),(875,3481935),(876,103916131229862),(878,1558361476728324187),(882,131957033336999),(883,14020647011082119643196),(885,3514715),(887,1085496717980950733),(888,1080944184179867760),(892,1099011914909311159),(893,702641815480746012),(898,2434149150677748454006948261855266),(899,4612194984015327526972),(900,3984978645767281827854),(901,1562807901146923050),(905,2271899778577775247328590166507581),(906,1116972981198831736),(909,1139544862318485724),(910,1053922586415644778),(913,626472924476876542457144828104),(914,12323478933584403365902),(915,1917155),(916,136355885244595),(917,2842959),(918,1292566082363998234),(919,76171219038350535755956428),(921,1715933586945441880),(922,5111781311226268831379221902885064),(926,1121529911972389045),(929,139103590629532),(930,2974049),(935,37783211994004011390222362),(948,684627416971264024),(965,95668787273865),(966,8597182656227613229250),(971,968374537145409671),(982,8966176069101918019757),(984,819735405792378934),(986,837749804301860922),(988,864771402066083904),(989,1558304301049856026),(990,1121529911972421813),(991,481935743770910742),(993,963869287847886934),(995,981864992377716826),(997,80273610948704),(998,846779546028187787),(999,8633923006042299809964),(1000,73450877460088965743984778),(1002,7708172360418669915138071471022162),(1003,109411771653769707727052827),(1005,508966136890007612),(1007,23286988814),(1009,133605831188693),(1011,1135006073687965820),(1013,76473708765689468830515373),(1015,1094478076094898330),(1017,136905574187175),(1019,999917328870719511),(1020,9003105606939157643476),(1021,1094477526070575272),(1022,139104933011696),(1025,71939757254709658328088714),(1074,2810232853308436838736128265285010725280596015),(1075,133605831123122),(1076,43985431379982),(1088,1134987379708313724),(1092,31073158820651778120841168411435483165),(1118,846779546028318867),(1142,1094495120471548102),(1143,1504264404458881094),(1144,12323542065895017365574),(1145,1026942225639678146),(1146,166029410254865),(1147,3383583),(1148,157784281153592),(1149,21542158358),(1150,136347026006112),(1151,136349643227225),(1152,292766964282376206),(1153,19260776508),(1154,1117024659184681049),(1155,157236270161942),(1156,10552654622728702066710),(1157,29058670648),(1158,35737886179342),(1159,103366643826715),(1160,102261024579611),(1161,3383599),(1162,2892063),(1163,23689609230),(1164,3383611),(1165,139104932790485),(1166,1080943082252017745),(1167,8966117539901095993546),(1168,1026940026280878283),(1169,1103503419372044444),(1170,4787213233618450788608549353701516),(1171,942176),(1172,1058448728514674830),(1173,103366643630123),(1174,11143121553380639891470),(1175,100617059221639),(1176,100617059246215),(1177,76473524293741835720483018),(1178,37783101309046964621795342),(1179,8855419025868775497821),(1180,1982560),(1181,12282380311),(1182,100617259638807),(1183,130857723322563),(1184,1585329197751664657),(1185,1753209),(1186,2031830),(1187,157236270161934),(1188,106394770402078996147478615),(1189,16644751542),(1190,1491065),(1191,2031798),(1192,1360145915297783822),(1193,8965991420966902775942),(1194,14630723674),(1195,247615514018863101733507317766),(1196,25841342038030),(1197,40686628061198),(1198,157233853964302),(1199,292766965087748122),(1200,725165861937872960),(1201,1139543212648366288),(1202,136904768675993),(1203,1139547611231568050),(1204,9335137999664885547210),(1205,35738154614798),(1206,851266649557827642),(1207,37783396492990289057349692),(1208,1121530463808848073),(1209,963850593868234838),(1210,3514721),(1211,14362787926),(1212,35738154647569),(1213,436899746759057468),(1214,3514703),(1215,360328655274328078),(1216,360326456251039758),(1217,157786428899408),(1218,3121473),(1219,707150362641645626),(1220,3383643),(1221,2892123),(1222,2842939),(1223,3416379),(1224,2580767),(1225,3121499),(1226,9298028310144358809756),(1227,2028448957264014187371642338213922),(1228,2398346976349363945489),(1229,64080595611984007657504902),(1230,122060556427459),(1231,1414228693312036890),(1232,16980418780),(1233,138555109851260),(1234,106115422855322),(1235,963870386218524806),(1236,139102986404013),(1237,3547439),(1238,138550679928919),(1239,1117027414004408500),(1240,3416445),(1241,136905573982361),(1242,1121529912374952103),(1243,8006855301971831169081),(1244,14315123807345938333762),(1245,16980418748),(1246,136353804664890),(1247,139104933011672),(1248,62129655521372),(1249,106115422896301),(1250,103366643826827),(1251,2892079),(1252,194066956730382),(1253,6161649420365749149710),(1254,1121530462466654360),(1255,67102135172563114608607318),(1256,68916963067816319242567830),(1257,1062978718233223343),(1258,136355683762240),(1259,136352328237120),(1260,16643784759),(1261,16644489312),(1262,9298140877039728304144),(1263,166029410254886),(1264,14362787936),(1265,1139547611231699122),(1266,13577884585730662596632),(1267,292766964282343438),(1268,3383631),(1269,2892111),(1270,436897547735842833),(1271,436899746759098382),(1272,3416411),(1273,1139547611231748312),(1274,2744607),(1275,157785287868430),(1276,8154433764212744593544),(1277,16644874454),(1278,1134992872366907451),(1279,837755299443515453),(1280,8929061886975671803965),(1281,783706608773414958),(1282,116560246309013),(1283,119857237196827),(1284,16309330130),(1285,25841073569806),(1286,117660630597718),(1287,16242098279),(1288,102265051201563),(1289,869297544702107818),(1290,2040037),(1291,102816619372691),(1292,3481969),(1293,233653805056080),(1294,138553096110173),(1295,1071985917487980717),(1296,3383659),(1297,11585037196439035699226),(1298,94905289007684416478355482),(1299,292764765259087886),(1300,626472924476854024459007885506),(1301,1292583126337929242),(1302,12953428128),(1303,9187564047075276095689),(1304,4611978784841914466318),(1305,71939720181062681064751242),(1306,1134992874514653275),(1307,9150422825756194070571),(1308,3121467),(1309,1071985919098314891),(1310,8670987630975357599883),(1311,1139543212648317098),(1312,166035852746794),(1313,3481963),(1314,1139544860908855477),(1315,13355929156955450859567),(1316,3416427),(1317,139102986403949),(1318,1950091627960090666),(1319,122060489121946),(1320,14020088508102268911676),(1321,1094495120404332698),(1322,1657393389933256784),(1323,999917328870465671),(1324,131951059804241),(1325,508963939007823952),(1326,16711876713),(1327,16711876777),(1328,1058442130840731787),(1329,4169450593401734250510),(1330,123314123386407213708361757),(1331,1589803657770450970),(1332,436899747295928380),(1333,8966117539351138853014),(1334,9335110971468977643707),(1335,123617277192009961460531234),(1336,8966135555399117086874),(1337,1121530462063894697),(1338,999917328870744214),(1339,12282380423),(1340,157786428899416),(1341,436899747295608854),(1342,1414180314733232170),(1343,999919527894032538),(1344,157236001456153),(1345,1094498968359362743),(1346,100617461874835),(1347,2842911),(1348,4612194984015260246045),(1349,1292566082363932698),(1350,139104597278893),(1351,8634076146574324023500),(1352,5111697116491857707185331013075000),(1353,1558314197728321565),(1354,13356005721448725102666),(1355,106115489833113),(1356,9297978704020017471542),(1357,414381198463688726),(1358,1558304301117038621),(1359,134702725243050),(1360,157786428866640),(1361,436897547735482382),(1362,53332219740177),(1363,157234122432534),(1364,12765709902292852490266),(1365,190771777732696),(1366,3579082731499056414746),(1367,827011049595584464770527141962),(1368,202317723697249),(1369,193521630584924),(1370,194069171617862),(1371,436897547735875654),(1372,436897547735482390),(1373,136905506873557),(1374,1657386792527921249),(1375,1094498968963268755),(1376,8966176068551893532811),(1377,9039931532844889342146),(1378,193522167455817),(1379,11678310534),(1380,9187564044322335940742),(1381,1067415241073893464),(1382,228704928890968),(1383,14161469587),(1384,233653805088848),(1385,106115422724249),(1386,139101174210713),(1387,4612172457769041363003),(1388,73450914385104509913620614),(1389,8191327264458147430594),(1390,23689642006),(1391,999917878962176135),(1392,76473524212669345443537077),(1393,76473745672681269380055234),(1394,37783101309056312685559888),(1395,3579082731499056414794),(1396,1445792377167683664),(1397,190771777732688),(1398,337596333241719820176202169823101592993806),(1399,1139547611231781084),(1400,16175161566),(1401,134702322532448),(1402,100617260744872),(1403,136905573965977),(1404,1121529913046130869),(1405,73450582312183786861117594),(1406,118209782268039),(1407,999917328870596743),(1408,7784962898852928225354),(1409,7969961829222340280455),(1410,133603213631638),(1411,12282150963),(1412,43985162944526),(1413,1558296054712582203),(1414,614085362801592058547415859383),(1415,8670969634721743126733),(1416,9298276039463033012434),(1417,8191340772507713495179),(1418,74962293209729256813887688),(1419,436899746759131150),(1420,53332488568849),(1421,5132051340522759500811255714250940),(1422,1139544861915447469),(1423,1418702609883824188),(1424,19193348113),(1425,43985162944529),(1426,136349105971216),(1427,133597307232307),(1428,9335079443521531822237),(1429,1032515441575152628765896966170),(1430,134156726722611),(1431,3793263718510825944518484929404942),(1432,43985431379985),(1433,62127373238289),(1434,1139540462862344379),(1435,194071386488912),(1436,72544183234974734743248943),(1437,4612122918174683832379),(1438,436899747497435162),(1439,564567761377705758646892470426),(1440,7342218522535402225678),(1441,131957100626094),(1442,1139544860908806301),(1443,76171182144862937690120394),(1444,999917878962077719),(1445,11585379470010715684887),(1446,19194372110),(1447,157234122432529),(1448,8855306445777454497936),(1449,995415378108162204),(1450,139104932921525),(1451,999917878961684563),(1452,508963937866752056),(1453,1558314196654506013),(1454,76473265980763713637466300),(1455,8781713157805590683853),(1456,14020088509751939129436),(1457,73148203422957272563351750),(1458,1103484725190959258),(1459,1558361475721682970),(1460,1085498367919333575),(1461,1139544311555875029),(1462,100954087650979337919397902),(1463,1139544311555612853),(1464,1000352270272718893990535331874),(1465,76473745555579981345824914),(1466,122407429021691294629068866),(1467,19194404878),(1468,209463475404888),(1469,4612208489316651565116),(1470,8966104026352293486731),(1471,8670969634721742938251),(1472,8670960626972128403595),(1473,65289816484907333759189128),(1474,183632065593358),(1475,63145672633752686771464434882573721647),(1476,76473192009122789901680778),(1477,29059375130),(1478,1139516821147566234),(1479,76171477324280667164786862),(1480,539807147055685747224343683210),(1481,1135043461982617789),(1482,76473450479736795956920521),(1483,436899746758737942),(1484,1139543212648243401),(1485,6369280803736230665563365718851643),(1486,68915671624569631903293579),(1487,1058449279075721355),(1488,9298240007917838819515),(1489,1139539910891774106),(1490,1058452027854921882),(1491,1292601818639646749),(1492,133603213631654),(1493,8412710713539151020189),(1494,14020646961053199835196),(1495,4612172460518827057181),(1496,1139544862318362829),(1497,16712106073),(1498,9187505488733838868674),(1499,9187505488733100589209),(1500,136905372664009),(1501,9298280542512233480372),(1502,76473302905787504613982402),(1503,175930249584699),(1504,1139539913106481325),(1505,1139547609687875765),(1506,481938492549734414),(1507,8929070911221921120426),(1508,136903694917813),(1509,842273747780214938),(1510,1135041812513849533),(1511,136905372663977),(1512,76171514204273411079438536),(1513,157236001693710),(1514,1657461568445489260),(1515,1139531665762648237),(1516,1589821252104175642),(1517,106115489833105),(1518,1026942225639629000),(1519,136905506881717),(1520,139101174456480),(1521,3579082731498653745226),(1522,8966176086144348250251),(1523,8966117537701804040339),(1524,1121529913046376658),(1525,1121529913046393045),(1526,8966117539350199099539),(1527,23689961528),(1528,851282596369686674),(1529,1094477525197996179),(1530,133605830336563),(1531,79171683098705),(1532,1089990971155439762),(1533,62129387085916),(1534,508963939007791184),(1535,508963939007791121),(1536,73449401725068866288173190),(1537,12281339943),(1538,139104932790453),(1539,1139547609687883957),(1540,3394610777814538313753),(1541,29319845619328535547224078),(1542,1135041812513890484),(1543,1135044011537268916),(1544,508966138031046673),(1545,9187523452546893447197),(1546,157787502739553),(1547,111611974123661),(1548,12765561280206010277917),(1549,202325776801872),(1550,235852828254300),(1551,116009685147786),(1552,57128644878783260614418486),(1553,846779546028163211),(1554,166037731794958),(1555,12988012083499219157006),(1556,563003285641371677),(1558,1058448728716075162),(1559,4612122917624391147579),(1560,14020088505352482938909),(1561,1558304301117038618),(1562,157236001628185),(1563,1491031),(1564,4464548965583463874585),(1565,15089733922307694616582),(1566,851739018086837868878413094919),(1567,14942272563556993163270),(1568,1441187618846318617),(1569,819754099772031030),(1570,8781708637711678005421),(1571,1012671525831125987457279295522),(1572,1139531114798727325),(1573,3579078226249758515226),(1574,133605831155925),(1575,436899197540065297),(1576,1058449279075868826),(1577,981904030141407378),(1578,1139544860908757171),(1579,981904030141407383),(1580,1630361895557619754),(1581,8781708649257623699594),(1582,508960090112999438),(1583,4746623645332425949806445384384559),(1584,76472675500278829288685715),(1585,106115020095645),(1586,7121294492848293650486),(1587,9335174031210683580598),(1588,601707171482019217629267410998),(1589,1121529913046163637),(1590,7121294495598012334134),(1591,102815948316826),(1592,226505905635416),(1593,544755278406032920444406988938),(1594,94905289007702009469853725),(1595,157236269916174),(1596,21476384833),(1597,1414234190802927642),(1598,309519165923766777377276010522),(1599,626466576841461225469494444186),(1601,202326045237328),(1602,9298023808193931870364),(1603,1135012671898673308),(1604,873796744135131270),(1605,8966135548799832473746),(1606,14564253830),(1607,999917328870326406),(1608,8191340775253002576006),(1609,1094498968963571890),(1610,1094498968963571893),(1611,16616688737389691836617105506075492358),(1612,73450582456316567458594962),(1613,71938244391981243870298246),(1614,1135039063399309484),(1615,1364623676401926186),(1616,1067474622353146012),(1617,9335151499467107565724),(1618,1876088),(1619,130857655943341),(1620,1139540460714762419),(1621,1049460773398061206),(1622,72846451619420630209118346),(1623,134706416558269),(1624,999917328870269063),(1625,8670987649669068832938),(1626,623994324130717185555184304282),(1627,18136064235225958058344462),(1628,15975704559553589141546),(1629,52780249505831),(1630,65289927304993261076406422),(1631,9187577560622870315190),(1632,12885614656),(1633,14362869824),(1634,16107880560),(1635,12886392896),(1636,1491040),(1637,1504258906229702670),(1638,202317723664401),(1639,16107618416),(1640,79172421288017),(1641,702630267789516861),(1642,14362787943),(1643,1753270),(1644,193521630584920),(1645,119861130215514),(1646,1080966175620202523),(1647,14362083383),(1648,1585335794821431325),(1649,292764765795852302),(1650,16912924796),(1651,1504264404458881038),(1652,14362140768),(1653,1089967324742025232),(1654,1089970077414260850),(1655,1026926829993582727),(1656,8929093425371297235058),(1657,68915929924028158407205010),(1658,837768498281513018),(1659,436899747228737553),(1660,864790096045736000),(1661,824256600088977543),(1662,102816283992218),(1663,71937949244090909535092874),(1664,14295900304),(1665,9150287705671201398812),(1666,9150566928848098377817),(1667,837755298839748666),(1668,227054520451086),(1669,1504261105521393734),(1670,1504261105521393678),(1671,8966117537147685855366),(1672,579410346652163227657236725776),(1673,1121518367436062921),(1674,193520556769297),(1675,8892357580805304238225),(1676,8670987648018593210506),(1677,9335151511563211866284),(1678,16175194339),(1679,1139547611231781052),(1680,106115422920864),(1681,4464621031975742021649),(1682,878308042290356396),(1683,914332989407846546),(1684,12550824023),(1685,76171514204273411884482727),(1686,8670969634721742692491),(1687,1657391190910009447),(1688,16443531443),(1689,1139547610761617589),(1690,1004422028345139366),(1691,3947895998738931769358),(1692,8191345281055680061597),(1693,1139544860908757149),(1694,76473745663678469447049394),(1695,981896331680506002),(1696,1135035757280059467),(1697,134704335896755),(1698,134702456807590),(1699,1103497919666249878),(1700,133606367969458),(1701,1089973376687440038),(1702,15772401839),(1703,8191327264457475932294),(1704,7969961829224554872966),(1705,4807475826508591366795195292188810),(1706,626464157735231702525732356240),(1707,616555801939071663091001532552),(1708,127557711364185),(1709,58639839069350577686372486),(1710,9298158927726081425501),(1711,13577943169914851172432),(1712,1085473625283657782),(1713,1080963972637270070),(1714,75264672202539662455619765),(1715,869294795721416758),(1716,9298276039463032750258),(1717,19193520150),(1718,19193520154),(1719,3579082725450198769693),(1720,119311374590104),(1721,119861331779735),(1722,102265051635847),(1723,12482961466),(1724,4612208486566060294173),(1725,8762627418072969889473117393698830),(1726,18112759891526742782501747786997104674),(1727,963856087936098331),(1728,1134986279256858705),(1729,702640713217220636),(1730,4929100957977402469016370397888576),(1731,103916131229846),(1732,8781708650907428405452),(1733,1071985919300223194),(1734,130857656164570),(1735,999917324843663443),(1736,73146875086226835918618791),(1737,100617260589203),(1738,4612194984015663169596),(1739,1026919682631098536),(1740,1121530463741468822),(1741,7464753750029814604696945645330446),(1742,71939794188743396533059756),(1743,1089973376687440041),(1744,7158160955549590634634),(1745,136904768463029),(1746,1121523862846480534),(1747,1121529913985654965),(1748,76171182144862937689718954),(1749,39549157744366023161490262293113553030),(1750,8781677105915740151950),(1751,1026926829993582694),(1752,1116991675178483832),(1753,981870491076845706),(1754,846779546229465235),(1755,70729281732942006387622062),(1756,118209782366361),(1757,1139543211641372845),(1758,15973703895),(1759,133057014579312),(1760,133603213631662),(1761,124806650757288),(1762,8412557571359201657000),(1763,564559297457987292910505246854),(1764,9150566931049000927325),(1765,7121285486199667286183),(1766,1099011914909573335),(1767,8966117539351138852999),(1768,4612194984015662907421),(1769,123615100178949695544115210),(1770,16617053857906804222867418794854334474),(1771,8191345281055143190685),(1772,15975294731985484988436),(1773,4746648406249975715556685142917288),(1774,8670969634171383144587),(1775,68915671624569631903293594),(1776,1090000867967975594),(1777,8412584595156257628305),(1778,1094478076094898346),(1779,133603213631623),(1780,8412557571358731862166),(1781,8412557571358731853959),(1782,9335169527061367193780),(1783,66800641758581733673107611),(1784,594283158688024219005331275946),(1785,1058470170803429546),(1786,76473708765688922161774772),(1787,9298240007917839073450),(1788,118209782366355),(1789,1855551773537558608),(1790,338959124974589823007798957254045955408006),(1791,9298280542513910939817),(1792,76171366630310925731004551),(1793,1139513522210095258),(1794,1094495120404078731),(1795,810742502202212376),(1796,194069641429006),(1797,4421872330836653025046226767724572),(1798,76171477315255875388407976),(1799,139104932995265),(1800,80273610948723),(1801,133050705985670),(1802,12214755382),(1803,16241836086),(1804,14630674522),(1805,6752256017036995592327),(1806,119857236893723),(1807,1288149350664855566),(1808,12483190842),(1809,16242098262),(1810,139104933011688),(1811,119853948862539),(1812,1504258905759604750),(1813,15704416362),(1814,16242262122),(1815,1139516821147631786),(1816,819754099772031079),(1817,16175194158),(1818,1982551),(1819,1982519),(1820,1982646),(1821,76473745663674069454127261),(1822,10200997912),(1823,14630469687),(1824,98967590600800),(1825,544755279439118145865691332752),(1826,16644980832),(1827,136355683975258),(1828,837755298705260571),(1829,100953939833753197487767566),(1830,409860004838195214),(1831,1445685720109998094),(1832,1026919682631073894),(1833,98967590600806),(1834,16241336416),(1835,139101174407328),(1836,6862873421732043481135),(1837,481935191867514897),(1838,133051376934940),(1839,1116992771199459367),(1840,73148645811492585751404591),(1841,8966144560948835467414),(1842,508960090381213718),(1843,183623408468015),(1844,1504258906229653551),(1845,564566551271195432012400099484),(1846,20267261990),(1847,1441187618913443865),(1848,74055672641001777280737450),(1849,83022188437600),(1850,1135039063398908045),(1851,1103488573884522677),(1852,3154427926),(1853,109412398870107956040917039),(1854,233657696903182),(1855,837769598330101899),(1856,138555110088899),(1857,1099011913835569335),(1858,1076485117055426698),(1859,1288079525166833681),(1860,960679253586773158480243392546),(1861,122408351372412926619615298),(1862,1860048775021150222),(1863,123315045737123898500644930),(1864,517287690242321595213073934526212047642684),(1865,8781708649257690808459),(1867,7969817686545534189703),(1868,12987070839973862924305),(1869,7895909093815544946774),(1870,29322770560242089627973219659233008964345499451436),(1871,8892402629446632841386),(1872,8966135553199758000274),(1873,12215181446),(1874,16175055023),(1875,106115020071065),(1876,226506979418204),(1877,119858982232154),(1878,7896075754493575372886),(1879,14351864157160289263626),(1880,27716173838),(1881,12765583798204147130397),(1882,1414163272303001629),(1883,1139547611231649980),(1884,96725650417215588662698010),(1885,436899746758737937),(1886,9335016377732847435862),(1887,35738154819626),(1888,136354073067610),(1889,76473561128674390548431036),(1890,950361788171845811),(1891,157783073046542),(1892,1032515441575152631514676035643),(1894,136355683942486),(1895,1032536902406527520764768780347),(1896,97025262704697099954913339),(1897,1558304301117038651),(1898,1360187702846545934),(1899,824194469963620366),(1900,100609676509231),(1901,11585037196439035723823),(1902,1094475326913101992),(1903,9298239962829606625341),(1904,157240296955963),(1905,76171514204273411884474535),(1906,824208763950432315),(1908,139104933011545),(1909,157236270161967),(1910,193528878473313),(1911,238050374803503),(1912,173179188764719),(1913,176477723648047),(1914,16644751446),(1915,8929061901823508865193),(1916,1657386792527913059),(1917,157242444013582),(1918,1360144818738946062),(1919,623979815212880184710983262357),(1920,1085473625350750376),(1921,16644980823),(1922,1116995524207468631),(1923,9298276025712023183453),(1925,14967062615),(1926,436897547735449614),(1927,2028466285401511664810180064010246),(1928,15975722641572466384910),(1929,842273747578863663),(1930,1080983767806246939),(1931,9150427334307248029783),(1933,16643981427),(1934,138555109589116),(1935,226513958740060),(1936,977334451627892796),(1937,436899197539819542),(1938,102816619585623),(1939,63475505436290604464128087),(1940,292766964282212369),(1942,134702188167317),(1943,8781708637711677890730),(1944,16241836119),(1945,9150665986049667965015),(1946,1026937276696379469),(1947,9187573052623585460403),(1948,75264044959202359117365417),(1950,1080992017096827030),(1951,76473745663672971553325268),(1953,68916815309192502525001883),(1954,626470506071704371203474423965),(1955,11807276329999398199310),(1956,508960090381361208),(1957,1085492866602918033),(1958,9335169524304802873450),(1959,329413271567029220766462735121799582982158),(1960,9335115457474271305909),(1962,76473561169208987493032109),(1963,616567893005260429128409645209),(1964,12214992912),(1965,71335294353921087464898728),(1966,5132033994248828614527219843588110),(1967,292766964282376209),(1968,103366643785882),(1969,94011398504462),(1972,157787502772304),(1975,8781713157805120503947),(1977,1080969470195408960),(1978,8707921671313585160331),(1979,7158160957197448724614),(1980,564559297568703791647675449490),(1981,136354408915126),(1983,8412557569709464420506)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576109,get4 s2576109 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576109 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36e2597cb2f0d21 0x28c5974c2b8546 0xe41cc4b2f806e 0x26bc2f084750706) (w 0x36e416e82970e52 0x2cbc2648631020a 0x39522f0c33d1856 0x9457685e11856)) (q (w 0x13e406380bb0222 0xdc00e80a30352 0x17a4426402585be 0x19322f0c85505bf) (w 0x942f0464d871e 0x19fc63b4025818e 0x187c2d58e908e53 0x26c435986f316b6))) (q (q (w 0x31dc33c88f713e2 0x23ac45287a90652 0x26be50e887b116a 0x2bb635981351d61) (w 0x2cbe30183291cb9 0x395459785e711d1 0x287405189af1856 0xa146d849af89f2)) (q (w 0x238c7a68f5104fe 0x27c43798a9d1566 0x134463b867911ee 0x21f445a88a50f52) (w 0x4da597c0370146 0x179c3ee88771186 0x7fc16e41379cba 0x3a4616c8dc51903)))) (q (q (q (w 0x1f1442e88890f35 0x13e461581371132 0x22242688e5c9113 0x30ac72a8c2b026e) (w 0x26bc01b84f9165e 0x2ec00e80c7006e 0x214a012c025033a 0x9442a85e7160a)) (q (w 0x2ec063801d020a 0xc6407c8f28803b 0x22dc4088755105a 0x2ee0a48b3c804b) (w 0x9650684590049 0x74063cc371419 0xc940fa8682826f 0xd7c1b0825d0642))) (q (q (w 0x2832190c6970d72 0x1d62192c01d1aee 0x17d446b48898bea 0x28c76b8319135f) (w 0x2cf62e588d6965f 0x2cf43d084dd11ad 0x38242824b3d93fa 0x2cf450881989c13)) (q (w 0xda59ec0a30bea 0x116c7044b2f965e 0x7ee20281fb0336 0x1d7c3ee88771186) (w 0x17c418883131d6e 0x6a427480a31dae 0xc94597803709f6 0x382600e8a0d026e))))) (q (q (q (q (w 0x173425784e51ead 0xc445008eb7137e 0x28540518ed70be2 0x2cbc704819d1cab) (w 0x74506803709f6 0x36ea192c325026e 0xc6476b4b2f8696 0xc4471d88b29b77)) (q (w 0x28540d48ed70be2 0xc5c76b4e0990c6 0x22dc704819d0f3a 0x283401b80a31b76) (w 0x74192882d026e 0xa261038288864b 0x26ac33f8efb04b9 0x1414704c6fd1b77))) (q (q (w 0x1e440ce8749080a 0x1bf272ec0a31852 0x10140b2850505d6 0x20bc3d987490352) (w 0x7ec3b04e958146 0xc4c43d88c70fc2 0x28c76b80a30bd6 0x4dc19289bd141a)) (q (w 0x1ea209bc01d006e 0x3ac618b81fb8bd6 0x23dc0cc813b03f5 0x3ac4051835f0d66) (w 0xdc4de8137033a 0x4de192801d141a 0x1a820fdcb210ea9 0x185209bc325026e)))) (q (q (q (w 0xb5c53b81251592 0x3304506432585b2 0x20f209bc01d026e 0x302c2678f4f137e) (w 0x3ac62fe882b0222 0x97423a864d0d2d 0xb6430981d91a86 0x3ac4402810505ba)) (q (w 0x101427c84550932 0x140c3048bee8c9b 0x20da5f7c4cf1cba 0x20d430289330b3e) (w 0xee41de84c908ea 0xfdc2818839071e 0x1bf439085e707f2 0x3a54175847b0db6))) (q (q (w 0x20140828bef107a 0x1014326883b0bda 0x1ecc417882b0e92 0x6a40b280a309f2) (w 0x228418c82e685d7 0xb444cc42e7914e 0x229c18c8f29059e 0x1acc7a3464d901e)) (q (w 0x19ec47b88210d2a 0x10143268eeb185e 0x302c4df8f4e8c9b 0x35ec5b649338bfa) (w 0x19fc40c820b0dae 0x3bac72d8e4d0cf6 0x10143268933101e 0x11547ac81110c6e)))))) (q (q (q (q (q (w 0x24ce24c80a309f2 0xb746a182031979 0x4146dc89650c26 0x24ce01b84991266) (w 0xf5c4ccc4851c15 0x1bf41fb8ac50a0a 0x2174605817d0db6 0x2db620288a5101e)) (q (w 0x20400d86530cb5 0x2c412e850307c2 0x197c34a86f30166 0x19ec47b820f041a) (w 0x5247758e4d154a 0x1014326861716da 0x20659287468037 0x6e05184f90036))) (q (q (w 0x2ce33d86951da9 0x25d474e86010a09 0x83410884d509b2 0x28c42cb86030d72) (w 0x229c1738319177e 0x83642e8899080a 0x140c28283e11331 0x1bcc107c0b1158a)) (q (w 0x101433d88f70cbe 0x25d410742e790ba 0x83e42e84050cc2 0x1a5c1af82f704b5) (w 0xb9c0cc820f0d72 0x836452820d0c2e 0x83610680b31dd5 0x83e4c783191d9d)))) (q (q (q (w 0xb9e3b085e90eb1 0x24cc00d8105041a 0x28c27c811105d6 0x6a40b2801d006e) (w 0x32ec408401b826e 0x83408282dc841b 0x19ec34a825d03b2 0x6c41688971dd6)) (q (w 0x13e400e80370146 0x17dc419401b826e 0x4442fe8321041b 0x31dc33e882f0f66) (w 0x8dc1598c4685d7 0x1b2412d836106be 0x1004175883b090a 0x1bcc281850107fe))) (q (q (w 0x19ec47b86950d66 0x1e440518d0718ee 0x1ecc412882f1056 0xbde35c835e85d7) (w 0xf863c785f70f41 0xf84326c31706bd 0xe621f0c8f70d66 0x4bc23a804d008a)) (q (w 0x36e43098f2d1a86 0x387c24c83e1020a 0xf8627c80370146 0x1934305c60b0f1d) (w 0x193670f88f70d66 0x2c2c28083bb03c9 0x132c36141e5958a 0x79656281e5099a))))) (q (q (q (q (w 0xf8432681051da9 0x28c70f867b0d2a 0x13e400e803705d6 0xbae00d819d026e) (w 0xd741648db91021 0x263c35982fb051a 0x3bac18b867911ee 0x20b444b879d140e)) (q (w 0xdc00d819d05d6 0x6e09b84f9003a 0xde437182df091d 0x140c1cf84cb0593) (w 0x2c8c41f8849154a 0x10141fb83bb080a 0x211c22a81110e96 0xb22175c4f9108a))) (q (q (w 0x140c28084010872 0xeec268883f1092 0x1e4c2688eb31616 0x1b5c37982eb033a) (w 0x19e433d88f713e2 0x28c42289470292 0x13e400d88471046 0x7401b813708aa)) (q (w 0x204c341401b8222 0x4de04a8ed6803b 0x31da164c20b04bd 0x1ebc3c783210cfa) (w 0xf6c38942eb9026 0xaaa1ddc61b0c3e 0x1c84155c47b09fa 0xf8614e87ce87b7)))) (q (q (q (w 0x61c30983ef176d 0x37c19a8b650316 0x194e04580b68c9b 0xcec32dc21f0619) (w 0x1c4e6e28af48d07 0x572499c0890319 0x28124ccc005000e 0x2816098812b089a)) (q (w 0x2b160078dc51c05 0x377a591c1f71cd5 0x2f2c28480090482 0xfe40ca8504964b) (w 0x21644438654832b 0x9140c346558146 0x1952122c339061a 0x44401b85fd08b2))) (q (q (w 0x196e19c865a8cab 0x252a5b2c15518dd 0x2f0c04746558caa 0x19540aa823109d2) (w 0x31bc004408f89f6 0x1ec2118ca1502aa 0x196c06e86558bf2 0x5541188f7f048a)) (q (w 0x5432a4b6d942a 0x2854326800b0022 0xacc193801c9787 0xc3410586911202) (w 0x1843204bef8f5e 0x311e35988f70332 0x17f45f740f381e6 0x3dc0794bef9042))))))) (q (q (q (q (q (q (w 0xc44480896b06be 0x17e43d7880917de 0x4445e18b6d03e6 0x59425180a305ea) (w 0x3740e340f382aa 0x1f0c11882450cb6 0x28540aa885b0c9a 0x19f4167819a81ef)) (q (w 0x28c348825b0d2e 0x8c601b830d0416 0x25ac1af80f1188d 0x6411883111202) (w 0x6601b80a305ea 0x4ac02c80dd12e5 0x19f40cd80e71d5e 0x96c19386970c86))) (q (q (w 0x1a4410582e11202 0x1f044438859061a 0x3c407a8c468463 0xc44480896b06be) (w 0x7cc02580190462 0x1f04406889501ee 0x28c17a80f310b2 0x5540b284a3006e)) (q (w 0x2dcc06e8c608033 0x23c4a5801909d2 0x3c4a00cc4fb0036 0xdc0aa808f9e4a) (w 0x70c1cf8e8a81e3 0x7cc1fc85030a0a 0x371436d86fd0646 0x10147888137064e)))) (q (q (q (w 0x1f043a8889516ca 0x28c0788859110e 0x55478985fd194a 0x3c650b8b73006e) (w 0x32946ef82411b89 0x39a436340f38bfa 0x2fc0a5805900c6 0x1a7c0cc819b0cd6)) (q (w 0x1a5c15982f30cfa 0x240412d86910db6 0xb1c05182f51e22 0x17f4088830d0416) (w 0x3b6207ac1f3142e 0xebc5d540f78622 0x20c037818d016e 0xc3407a885b12e6))) (q (q (w 0x2c94079804b01ee 0x329450b8f1301e2 0x59425180370bfa 0x55478b406f82aa) (w 0x224c0b68f1281e3 0x55400c806f01e2 0x6627d80370036 0x1bf426d84d70329)) (q (w 0x10140be8c0b0db6 0x221c3a8880d0f32 0x28c088845910b2 0x1be2fe8019006e) (w 0x662078c9671e61 0xca405180f39206 0x3abc2e5819a81eb 0xb8432180f50272))))) (q (q (q (q (w 0x2a4419484dd05c6 0xb2c4328895046a 0x221c3e0880d0f32 0x28c0378c3710b2) (w 0x7da037c019006e 0x1bc4a540f5857a 0x6b4362832080df 0xac50240f78df6)) (q (w 0x4e60808a7705ba 0x5640cc867d01ed 0x23c01b40f7826a 0xdc051811101ee) (w 0x285c2fe82c709f6 0x6c00c806f0272 0x12ec0ac8f26811f 0x81c60740f7942e))) (q (q (w 0x5b6124835682cb 0x3c5c00d813901ed 0x13ec00c806f011e 0x3c4c1518e22811f) (w 0x285c09c897302b2 0x13ec00c806f011e 0x58a00cc0370036 0x355a037c005000e)) (q (w 0x23e0e480450ca6 0x2edc0268d650c25 0x52440240f79aae 0x3dc27686308273) (w 0x43a0bec5d90692 0x43e09880b7005e 0x2eda0cac34b1265 0xbc126813107e6)))) (q (q (q (w 0x11420d6c045016e 0x71c05181ad07fa 0x2c32a41ad8112 0x4cc01489a68463) (w 0x22c0bb8bb7025a 0x17e46b184508053 0xaa46a485e282ef 0x28c0bb8a0c8597)) (q (w 0xe32170c019006e 0x184a171cbb71772 0x2405742cb8596 0xb2c09480b7050a) (w 0x38417183f30af2 0x4aa094c34f0322 0x23c0e48045005e 0x3942022c12901be))) (q (q (w 0x332c07b8bb7179e 0xb8402283fd0822 0x6b436b84bb0052 0x4d40cc867b0462) (w 0x53c25984bd0146 0x283401284fb02a6 0xa600d80370032 0x632022c5f91029)) (q (w 0x4a6044808f8492 0x2edc02683af021d 0x13ec09484e71756 0x9240c3410f8112) (w 0x114044810f01ba 0x546458e12821f 0xddc00583750022 0x63477f81888253)))))) (q (q (q (q (q (w 0x5de1718176835b 0x3dc1a7818b01c2 0x8c605181ad0116 0x8c427384e302ed) (w 0x114014810f0146 0x13ec01b801b004a 0x9600c8a0d0252 0x53c25d82a901e1)) (q (w 0x13a44d0812902fa 0x278c1038dc28053 0x5f41548f311c4a 0x13ec27481951342) (w 0x22c5db8132808b 0x37400981890096 0x6544d0817d008a 0x116401484fb09d2))) (q (q (w 0x6c27d8129004a 0x4ca012c019141a 0xb8c1c180e100a6 0x2f3c014ca15176e) (w 0x3a5a022ca15176e 0x2edc171802901c2 0xa60228509142a 0x11631b82890b49)) (q (w 0x285429f81f715e9 0x384227818a8097 0x1854309804b071a 0x285407b8bb7069e) (w 0x138c070818880a7 0x3de06f812a81e3 0xed457a82d30261 0x185430985d7071a)))) (q (q (q (w 0x2f5a087ca15176e 0x2b8a094c34b09da 0x301430a86130096 0x352a025ca15176e) (w 0x5de30a89bf0406 0x65606f83491aa9 0x352c0078009036d 0x8c650a89bf02ee)) (q (w 0x3892144c1f71ef1 0xb6416e82ad0406 0x47c04381890246 0x285411882890a12) (w 0x804095412389da 0x37407e801305ba 0x38ec6a541238246 0x72c1a58129021e))) (q (q (w 0x2ca087ca1503a2 0x53c0cc81c70202 0x1142094c13502a6 0xdc051802914b2) (w 0x4ae05181288053 0xdc18881371111 0x139c046818c8463 0x8c401b80290256)) (q (w 0x220418c81368257 0x4400a80170f6a 0x4ae01b812b0016 0x1a5441b895111b1) (w 0x66c264867b17f6 0x1c40738565031a 0x9041248031015e 0xebc05b8131049a))))) (q (q (q (q (w 0x14ac171838d009a 0x285431b8bb70c2a 0xc604480370146 0x3c401884e7011d) (w 0x22401b80a30252 0x542fa86c68063 0x4aa026c00b0022 0x3da018c04d0062)) (q (w 0x142416e80090056 0x13401440718202 0x23e0dd8f768053 0xa22057c153029e) (w 0x62c06f80dd023e 0x6b40438ed90622 0x2bc01b802909ce 0x13450a803100e2))) (q (q (w 0x22c27381ac8053 0x1c4057802900a6 0xa650a804d0062 0x652018ca150245) (w 0x1c4057803102fa 0x13a450a810f0096 0x38d414689e28063 0x66433c898f05fe)) (q (w 0x1c742628211026a 0x541b988030f6a 0xddc00583750022 0x13ec01484e90062) (w 0x6c31b80250146 0x9600c8a0d006e 0x35da014c019018d 0xda018c037167a)))) (q (q (q (w 0xa401884fb1caa 0x6600c8a0d004a 0x2372012c4cf0175 0x644a24029946e) (w 0xb341678e788033 0xd84727890c8063 0x3d82025c0a30062 0x37c0cc8c43026a)) (q (w 0x39c34b812d0cfa 0x7d40f98e7904ba 0xc8c1938691003a 0x12c3d781110622) (w 0x255c1fd401d8146 0x78c0a1843f0802 0x97430f85030a52 0x26c44ba88170332))) (q (q (w 0x1ae447b891313d2 0xd7c53486b30d6a 0x203c17584cf003a 0x44402588130f5e) (w 0x385a00ec0370146 0x12c410804d937e 0x126427c801d0932 0x38fc407401d806e)) (q (w 0x62038c4f900a7 0x1e2a00ec01b003a 0xb744b281310406 0x74063c105015f) (w 0x7600c801b0932 0x3c6c47340dd929e 0x199a078cc2b01bf 0x3c406e40f78046)))))))) (q (q (q (q (q (q (q (w 0x1eb200ec01d0032 0x13e475540dd8676 0x43e4a6801c81e3 0x9740a3814301ed) (w 0x1acc47b89130332 0x180a07bc35f12d6 0x17a44694123899e 0x4ae61581298bce)) (q (w 0x4de0d881af04bd 0x6400e812b021d 0x12640638070803b 0x235a063c4f9114a) (w 0x43e2fb88330632 0x43e0878a991009 0x43c026804b006d 0x253c00c801d0932))) (q (q (w 0x263c3598eb8809b 0x3bac087c67911ee 0xdc2fb88330292 0x1ebc40480f68257) (w 0x13409580a301ef 0x7406384550222 0x13601b801b0032 0x4ae2bf834b1a3d)) (q (w 0x2be0828499015d 0x2ca0bec29b1b71 0x20ec059ceeb0146 0x31c0268105015e) (w 0x7400c80370036 0x31e2f68804809b 0x1ebc40481e516e1 0x1acc37985ed1026)))) (q (q (q (w 0xc4c33c88f713e2 0x3c40638eeb062a 0x28c2f680f6818f 0x44422a80f1018e) (w 0x13e44aa40c7806e 0x3de2f4883281e3 0x6561b4836b12b5 0x3c408280b301ed)) (q (w 0x6400e804d018e 0x17d44564019806e 0x644428019003b 0x271453b81b8809b) (w 0x7444240b38612 0xbe4601825e818f 0x15a42dc84c481e3 0xb7416b8c890792))) (q (q (w 0x6466440f78c6e 0x78e1d88612835b 0x6c0d680af02e1 0x225200cc019009a) (w 0x18dc62d404d935a 0x7966548dec835b 0x8c65078e351115 0x12a2165cf031d99)) (q (w 0x235a170c4ab083a 0x1c5c60d42e3899e 0x2400986fa85d7 0xa8c11842f3801e) (w 0xe7e27486328643 0x3c00480130de1 0x237c267889e875f 0xd3c12781888763))))) (q (q (q (q (w 0x158c1218d9c8313 0x3b142de424f8c6e 0xdcc65644118b76 0x16ea20ec3770022) (w 0x17343f9443f8e4e 0x13242b589c089b7 0x15841f286328bc7 0x158a321c637049e)) (q (w 0x190c056464d84a2 0x14fc1c646438c6e 0x195648d8f388ca7 0x1d2a32dc019198d) (w 0x1842333c40504fe 0x13e4422466b8ba2 0x17a442a46919086 0x21342f788528d3f))) (q (q (w 0x1bee2da86108d8b 0x6c2fa80af1085 0x18ca00dc65b0032 0x18dc2b0824f0962) (w 0x213400d869e815f 0x84453e40198032 0x196e26887928037 0x214234fc6651371)) (q (w 0x1e2e20186678cce 0x2c2a401c4d11539 0x190a385c2110e16 0x264c30d4643815e) (w 0xa4e149875e90cb 0x81c4d3c2411b2d 0x28162f986ca935b 0x221251bc5f31c29)))) (q (q (q (w 0xd143f54a7d89f2 0x74415e87ce8fd7 0x184424d8c0d179a 0x4ec0cc449b8c2a) (w 0x9241408cf49523 0x1bb254ccea7152e 0x4f459947298e52 0x7342a14a9d877a)) (q (w 0x1734712849d0822 0x1c9c4a78e0f137e 0x2a42571c0191c72 0x2c9641a87a30146) (w 0x2cf641580a31c3d 0x2d961a283411b85 0x11d25b6c3650506 0x260c63b4b71885e))) (q (q (w 0x13e47608b7389a2 0x28c5e1c94b0c16 0x2fbe22c897697af 0x300e3a482110eb5) (w 0x302e1a283411b61 0x306e0e883411a35 0xa0c13e81f70f9d 0xf8613e83e11857)) (q (w 0x253a623c3331376 0x6471c8c470ffa 0x19fc0cc4ae395c6 0x16f262dc6fd188f) (w 0x3942630c5d10572 0x31846b08c6f8bee 0xd94393827d0506 0xb042de4c61942a)))))) (q (q (q (q (q (w 0x229265ec2b91953 0x237447587a918ea 0x11840964c759076 0x31844a74d4988da) (w 0x2892630c0191c72 0x20ec47587a90276 0x32f63938cbc9aaf 0x310a6b0c9b319ad)) (q (w 0x35842e8828318de 0x6471c827d142a 0x35ee63b8b3c9acb 0x17b430086ab1009) (w 0x26c43798c750a02 0x35ec33c88f7131e 0x360c4a584dd09f2 0x28c6b28bd71b02))) (q (q (w 0x64630819f0346 0x1f9a300cae3006e 0xd94141827d197a 0x11642fc8d668d57) (w 0x2f5e00c8ea712ee 0x25443e38ec90d25 0x240fb800f0146 0x33d411e87e70026)) (q (w 0x2f5c27c8965040e 0x2b8c71c80371d4e 0xd941888249142a 0x17446b04bd78032) (w 0x92471c8bd706aa 0x2f5e571801906ca 0x1d6c3b189350eb9 0x2f5c4a74c618e92)))) (q (q (q (w 0x31d64a3883c97af 0x2cf45b98e1f0f21 0x287428186fd0cfe 0x28c52c8bef09f2) (w 0x2f5c0cf81a3197b 0x2b8c01b80190c02 0x146420a872e8c03 0xa1c5ebc3850712)) (q (w 0x18dc1988ea71856 0x75419683e09ac3 0x25cc67b801687c3 0x2400784f909ba) (w 0x31b459182f30026 0xd94141828707c2 0x358413e8a150d56 0x7dc70646ab8032))) (q (q (w 0x35a45eb81f699ef 0x18dc14182871b86 0x6413e83e10d56 0xd8c5eb8c2a8d57) (w 0x18dc35581a307c2 0x18045718e390032 0x170c25d830e87c3 0x1aae6e18d9703ee)) (q (w 0x66c16884591019 0x1bf44d5867f04ba 0x28c30a847b0a0a 0x1aac140820714b2) (w 0xcbc50a8d2109f6 0x81c591445986ca 0xcbc22c84f912ca 0x348450a8ad306ca))))) (q (q (q (q (w 0x38e430083e1129e 0x335a22cc019006e 0x1aae145820712ca 0x311c6b0c72114a9) (w 0x311e026888f111a 0x28746b2cc5b0a05 0x269409a8c4709f2 0x29640518bc30d56)) (q (w 0x11640cf81a3014a 0x18dc571860107c2 0x1a921f0c0370032 0xd943ce83110276) (w 0x39043aa8ea70132 0x20b4141827d050e 0x28c09d895888b3 0x1806108819f0f3a))) (q (q (w 0x1aae1038e2513b1 0xd141268d1f13b1 0x180472b86ab1c82 0x337a355c8af105a) (w 0xae415f85bf1a92 0x276600c8af306ca 0x1d5466880991269 0xa0413d8e409787)) (q (w 0x1aac45b89d91786 0x20b430084591162 0x22bc71c80370032 0x390222cc3e11022) (w 0x1806690827d0506 0x1c1c2fc8a7d1439 0x2b4c1b28cd10622 0x645f088b70502)))) (q (q (q (w 0x1c1e19783648d57 0x180445886ab1c82 0x204445780191a42 0x2a4a300c45907c2) (w 0x221427c88970e52 0x28c57188b7014a 0x1164300819f0f3a 0x6431b83e1115e)) (q (w 0x1d0c0fb43e1806e 0xa2409d879e88b3 0xbe414682d901fa 0x96a17cc1d705fa) (w 0x1a9c34a86018146 0x8f467a821105f2 0xd141888e5715aa 0x4ec55242f986ca))) (q (q (w 0x1d6c44687a308fe 0x2542355c83511ba 0x1ca64de8211193e 0xa3471280a30d56) (w 0xb7416b8d4b020a 0xbe4140820703fe 0x2b541b28e570622 0x1aac27c889e93b3)) (q (w 0x1d6c3d1840516e6 0x75c00982888d57 0x4145c18db88513 0x175457086309527) (w 0x2c0c0e44ae18596 0x1e41bf8449088a 0xfb404883cb09e2 0xa6415e86310c5e))))))) (q (q (q (q (q (q (w 0x4146dc815f05ba 0x27ec144409189f2 0x24422c41c995c2 0x8bc0e484f91b72) (w 0x383c1b1827d0506 0x27640d180ab15aa 0x24600c803707c2 0x286437982ab1565)) (q (w 0x4ec33d88f7154a 0x1d6c3d18b250d56 0x8be051883511b2 0x337467383b90989) (w 0x17346578d43026a 0x1bcc3f98c5b13d2 0x141427d82d905ba 0x5dc23d8499024a))) (q (q (w 0xd044a28a150512 0x28c0488a59068a 0x2b5401b89d90346 0x29321e5c3e10032) (w 0x141462f86fd0422 0x3245b582ac88b3 0x116423d812f1526 0xa3414482010e4e)) (q (w 0x4146dc874305ba 0x8bc52c83cb09f2 0x2b544ec81a30122 0xd14188803707c2) (w 0xa2a1e5c0190682 0x13160e6845983a2 0x346c14585cd1b3d 0x272c6a549fb898a)))) (q (q (q (w 0x9343198d1f0992 0x272e262803713f6 0x141409d845b0f31 0x19f44ba81990336) (w 0xdc4de89510d2e 0x272c56a822f13f7 0x28c0488a590796 0xf8400c89d90346)) (q (w 0x5ac319422f806e 0x1a5c12689751397 0x7640ff825d0516 0x28c117810505ba) (w 0x27640d1809114b2 0x641f083cb006e 0x1aac26e85ca8123 0x28c46f87a3164a))) (q (q (w 0xf2e2288828845f 0x2bd2355c63717ad 0x1aac14489d98572 0xa0c13e8091050e) (w 0x8ba526c01907c2 0x20d446f87a3063e 0xa6c4d98230845f 0x2d32192c325057a)) (q (w 0xa6c34b82d90cfa 0x26f64de82cb12a2 0x355c2f38e611071 0x76412e8693131e) (w 0x4140be82dd1c8e 0x8bc19289bd09f2 0x29341b280370146 0xa0c35582891d4e))))) (q (q (q (q (w 0x641f0828704fa 0x100c6b043258122 0x1f9c10888c11972 0x3a9c54c8289047a) (w 0xd9412483110502 0x85c66e49bd8346 0x29360738e78842f 0xd5436c81d91b0e)) (q (w 0x68c1b28249137a 0x24400c83e1006e 0x114444649bd864a 0x185423d8f0c9533) (w 0xa340518a990e52 0xb7416b80e7020a 0x2d44188820703fe 0x296401b819f152e))) (q (q (w 0x263c10880f08e53 0xf2c33d86950cf2 0x3c607381050336 0x20da1e5c211196d) (w 0xf2c489883d1bf6 0xb7414681d904ba 0x28c52c80f105b2 0x2544666883681e3)) (q (w 0x185450c86950a56 0x4940cd89fb0cf6 0x31841b280e7020a 0x8bc05180f10622) (w 0x296400c83e10e52 0xdc0488325137a 0x85c0b387aa8797 0x19f438b80b10332)))) (q (q (q (w 0x97434b89130cc2 0x31841e582dd03b2 0x1ca4051822f01e2 0x24419289bd14b2) (w 0x24600c83e1006e 0x9f461582970f9d 0xa22078c3331376 0x9f41418dc51b6e)) (q (w 0xf8414380f10d56 0x37f2078c0910032 0x40464481590d06 0x285c19980b31376) (w 0x59c1518df482cf 0x59e1998a170166 0x13ec0b3845110b5 0x68c0518a59020a))) (q (q (w 0x2dda10bc33306ca 0x8be34b89a50cfa 0x7640ff825d1b8a 0x28c10b82d905ba) (w 0x26ec1b281a3098a 0x641f080370666 0x230210bc0f10122 0x1f9c11e879f1ba2)) (q (w 0xd94188832f0512 0x2b4c0d182811a42 0xf2e26e8e64864b 0x41444788950f32) (w 0x13e444e466181ce 0x126c78286608d07 0x7fc5d482dd05ae 0xc94197828b040e)))))) (q (q (q (q (q (w 0x244078821715a6 0x126e00c803707c2 0x7fc12e822f0515 0x29433082dd03b2) (w 0xc94051849b06ca 0x24456980f1042e 0x641f080370c6e 0x19ec34a89508123)) (q (w 0x67c5a7879c81e3 0x3a9c09d879c842f 0x92414186a51c82 0x3c410b83650622) (w 0x8be14387550132 0x9f41418ddb1c81 0x6401b822f105a 0x22ca117c8af1156))) (q (q (w 0x15345c3861d0b52 0x32e42b6870f0e76 0xbe418882b9116e 0xa0413d83651c82) (w 0x22bc41682110346 0x263c09d8c7a85f3 0x85c349879d06ca 0x22dc078895115aa)) (q (w 0xbe43aa8bc30132 0x22bc00c882d0422 0xdc1f0822f1162 0x348472042f98122) (w 0xc960d1828104f6 0x2d440ff850f05ad 0x2cd224dc019064a 0x39044d2824d0966)))) (q (q (q (w 0x2940b382dd03fe 0x225c27c88850936 0xc943aa84c5153a 0x22c417c8ad30f3a) (w 0x24443188af045e 0x24600c863707c2 0x190a0b3c51b049d 0x31ba117c57716da)) (q (w 0x31946e1824f0a36 0xbe614182491d4e 0x263c3a482930e8d 0x2dcc09e8679080a) (w 0x16fc3058ec11af6 0x25dc27c89b31a92 0xae41608311186e 0x28c17c8355057e))) (q (q (w 0x8bc1248037050e 0x8be00c83650122 0xbf417d80db04b9 0x19e433d898f0d2a) (w 0x3a9c3ce813b1642 0x20444168e410eaa 0x8bc45487c910c2 0xdc14382830146)) (q (w 0x641b282490622 0x3c2088a0481b7 0x146c31380090026 0xa046b38b65049e) (w 0x641b283410492 0x2fbc4b2860a845f 0x185472f4293840e 0x974282847b08fe))))) (q (q (q (q (w 0x19ec47b86950de6 0x28c4bb8a9105f3 0x140c11c8572864b 0x12142ce80b104b6) (w 0x197c34a86f30912 0x19ec47b8aa51432 0x228444c8753114a 0x4ec5b98e1f032a)) (q (w 0xa4c19284f912ca 0x2b5452c86170a8e 0x2f4a0cac2070146 0x20ac27c897705f2) (w 0x654402879116e6 0x81c0518ad514b2 0x36c048822f16a2 0x9720cac019006e))) (q (q (w 0x66433d86951976 0xa043aa80990276 0x20444168e410f3a 0x92456a8341032a) (w 0x65600c803706ca 0x93c6d4851b1b2d 0xf2a117c6371b86 0x100c5b940f981f2)) (q (w 0x3b040518dbf0473 0x26cc6a485bf0c16 0x3a9c16082b9057e 0x253a149c4f906ca) (w 0xa4c117820712ca 0xd94124809119ae 0x65406d8019006e 0x175428640db9992)))) (q (q (q (w 0x253a0cac62f1b86 0x68c5f7422f9c1e 0x172c04042938032 0x360c6c08405063e) (w 0x387c47b86f30a06 0x20ac2028b72857f 0x287415f87490f22 0xdc051829309f2)) (q (w 0x36c0cf81a3045e 0x35ec3c842bf8032 0x24da1f0ce1f064b 0x1bcc28184c91abe) (w 0x121633d88f71432 0x67c14984f907c2 0x68c52c80370146 0xbe2149c01906c6))) (q (q (w 0x18cc2bf828b040e 0x23dc37985030992 0x68c52c80370146 0xafc14942f986c6) (w 0x67c15f8cbd01b6 0x6401b80db0346 0xf9449140db9992 0x2e4418542938c5e)) (q (w 0xcb415e84190a72 0x2c8c4d989650932 0xafe50a8ad309f6 0xbcc3f385a31825) (w 0xc441968f5b1c82 0x9f47078a1515a6 0x2fc03d42f38506 0x66c05881db0046))))))))) (q (q (q (q (q (q (q (q (w 0x19fc331825d0332 0x101428186fd1356 0x221c44282af09ba 0x20343a887c110b2) (w 0x2943e18799112a 0xafc27c82f306ca 0x9f405186371c1e 0x1ee56982870506)) (q (w 0x370c31b8d8b1645 0x2dcc20280808163 0x28c040c60b1d82 0x2b4c03d8f7b13b6) (w 0xdc04880db050e 0x362c6cb407b8032 0x76e6e18637035a 0x1f0c46080f90f3d))) (q (q (w 0x2c46d484f91b2e 0x31b46e18e410fce 0x18dc199832d065e 0x329c25e86ac81f3) (w 0x68c1458ba50442 0x18dc56980f906ca 0x36c00c80370122 0x29644f740f980f6)) (q (w 0x3945b88bcc855f 0x4bc1578453071e 0x26cc4b284990412 0x66c0738081039a) (w 0x296428186fd0cfe 0xccc14080a315a6 0x1ec27d8a1d1992 0xccc01b80f915a6)))) (q (q (q (w 0xc3a040c0db0032 0x96c1058da90b6a 0x1bf462d89ab026a 0x184423d8c0d0a0a) (w 0x73431b82070c2a 0xa0452c80a30396 0x278419982af9296 0xdc048808109f2)) (q (w 0x6407c80db00f6 0x82c2b58a628103 0x4d478a8b8d1eba 0x24b215fc4850332) (w 0xbce37e89ab0cfe 0x296415f8a1d0a06 0x23f466642bf8146 0x225c63b867b1432))) (q (q (w 0xafc458879d0eaa 0x28c56984fb12ca 0x223c17c8352857f 0x18c217cc5471036) (w 0xc2425984bd1ce2 0x106631b8b8d178e 0x167409a856b1eb9 0x13e41b282f90332)) (q (w 0x1c5c34b867d14b2 0x1064105825b1226 0x73415780370146 0x20410382bf09f2) (w 0x36c03d80f90502 0xabe00c8091006e 0xd4c20c8e7d0cf5 0xabc4088885014a))))) (q (q (q (q (w 0xd9410382bf09f2 0x73414080a30102 0xdc06d807b01f2 0x2442a380190c6e) (w 0x370c0b381f680f7 0x1ec57a82b90492 0x146c14440818122 0xd141a08b65015e)) (q (w 0x29dc07e81b6815f 0x322206dc2d905ae 0x18ba07cc2dd1c36 0x3d62bb874301ea) (w 0x25d42818d7b1b05 0x97405186970cfa 0x1cb470f41678146 0x281c45b879d063e))) (q (q (w 0x28c50e8167105a 0x3d613e80f482cf 0x93465382930c65 0x7640b380f50516) (w 0x4146dc82dd051a 0x24401b863709f6 0x2041b281a3152e 0x190a07ac01900f6)) (q (w 0x59e13e8577032a 0xb2a0cacaf500f5 0x370c2d1829b0c2a 0x96c10585691eea) (w 0xf2413e84f90c6e 0x28c0cd867b0d2a 0xb7407c80e7024a 0x143437742938346)))) (q (q (q (w 0x20a2157c613176e 0xa6c15742bf9afe 0xabe50a81f7057a 0x25d40cc8949057d) (w 0x1a5c12e42cb8cfa 0xabc35080a30596 0x59c0ca829303b2 0x68c54b841d04fa)) (q (w 0x24403d808106ca 0x3d427c80370032 0x28c52c83f682cf 0x1d520cac97d0346) (w 0x19f40ca882d042e 0x3e40ec825d0d2e 0x3dd41dc837301b6 0xa2c120824d194e))) (q (q (w 0x68c05180f502ce 0xdc0408365152e 0x6403d80910c6e 0x158c1808af48103) (w 0xcbc1448dc30a36 0x329a06dc637065a 0xa5c05882210d5a 0x2c631b84fb1b72)) (q (w 0x39c0ec8e791405 0xb6416b8a77138a 0x1f0c4dd80a481eb 0x3e614b86371b8a) (w 0x3e45d284bd194d 0xd940588dbd01ea 0x20450b8ad301b6 0x6403d80910c6e)))))) (q (q (q (q (q (w 0x387c68385028103 0x1a5c33e8975167a 0x2c60518a5904ba 0x13ec06dc1051901) (w 0x3da07cc07b0102 0x36a4099837702f2 0x141410584c908f6 0x1a54379825b0a06)) (q (w 0x29640cd867b11ee 0xb746a580e7018e 0xd1c141820503fe 0x72c0e68637033e) (w 0x13e414080a30a12 0xdcc1e4811e818f 0x352c712894481ef 0x31c1aa820703fe))) (q (q (w 0x73404880f909f2 0x1ec01b80810396 0x18544a240c78032 0x7fc16e8105024a) (w 0x2040638365040e 0x1e2063c01900f6 0x5641158f751cea 0xccc1418ba1023e)) (q (w 0x13ec07b81cb0c6e 0x3e62848a1701b6 0x16742828f33111d 0x19ec47b8a190de6) (w 0xdc52c80a30336 0x1f2c0ac843482cf 0x13ec0f2856b02ce 0xdc330888482cf)))) (q (q (q (w 0x49430a8167014a 0x3d45d482dd01ce 0xd94141820703fe 0x285c56980db01f2) (w 0x142414080ab018e 0x1ec04081cd0396 0x6600c86370122 0x1ee0e885d51a35)) (q (w 0x2061a283410511 0x24618589c502b9 0x2012052c9cd0c61 0x1db2063c80f1dd6) (w 0x1daa06dc7771dd6 0x243e340f99c7a 0x8c20b3c013001e 0x3af20cace0f0ffa))) (q (q (w 0xb620f2cc0b0bd6 0x378c18589c51b66 0x69210bc365034a 0xa22149c365050e) (w 0x23041d742af9376 0x30d42018aa085f3 0xd4c2f588e286a7 0x100c09d8aa2875f)) (q (w 0x1d943c1876d0146 0x6424183af0833 0xafc33843af84aa 0x6424183af111e) (w 0xafc6b643af84aa 0xccc14183ae857f 0x10d60788c34875f 0x33d470380a3047a))))) (q (q (q (q (w 0xd041d78ebd015e 0x95400c8333068a 0x36d407a40af89f6 0x72207acde305b2) (w 0xd940d2827b0502 0x65412a8019015e 0x100c5b98d04815f 0x72668189050146)) (q (w 0x19fc59e83bd1649 0x100c62e85050dfa 0x100c49b43af9672 0x1bcc28085050913) (w 0x24dc280449b91ee 0x23dc24286f30806 0x121627c80a307c2 0x121211cc0a30471))) (q (q (w 0x6414982170392 0x2bc27c874304aa 0x100c14189368393 0x23dc37985010a0a) (w 0x20419980a307c2 0x2bc27c87430392 0x100c141890487c3 0x340c68280a316e6)) (q (w 0x640e4808107c2 0x2bc27c874304aa 0x18bc2488ca08393 0xa242ec86130c62) (w 0xd940d2827b0502 0xeba1f0c4f90e86 0x189c69886430146 0x11a416c82dd0fe6)))) (q (q (q (w 0xd04040817708f6 0x72470783e10666 0x6405784f90e86 0x68452c408184aa) (w 0x59e44d8166815f 0x3bac0e4c48d1075 0x18ca06dcd0501b6 0x29644e543af82ea)) (q (w 0xf861a3827d049a 0x2bd2157c347055d 0x12ce3188485857a 0x10143b0848d0e7d) (w 0x12ca25ec5010a06 0x383c15784bd0992 0xf8412a80190516 0xd1c1b281a10dfa))) (q (q (w 0x18cc6418904855f 0x140c23d84c90c2a 0xa0c1038a590a0a 0x36ec37e8721055e) (w 0x641b281a10146 0x206040834704aa 0x452157ca4b1821 0x213a08ac67f0cc6)) (q (w 0x251c1de88231746 0x210c09a84f9108a 0x27a461a819907ee 0xf8637e86f30cfe) (w 0x210a259c5ef1099 0x251c411450f89f2 0x21542e686c48b53 0x1414264848d0c62))))))) (q (q (q (q (q (q (w 0x1e2c1a583e10a06 0x6404080a30ede 0x16a4422434b84aa 0x210c09a84f91796) (w 0x27522d4cc350332 0x132431885d90baa 0x301442a45cb8a02 0x172c321c47b091a)) (q (w 0xd242d488f70de6 0x6404080a30ede 0x25b4495465f84aa 0x7644a3825f1046) (w 0x4d427c82dd108a 0x66c0cc884301ce 0x198e4d5867f186a 0x101442882850e95))) (q (q (w 0x1414355c4030d4b 0x21544df86c48e53 0x1bf4394847b091a 0xd2c32f8cf90cc6) (w 0x204051876f0c2e 0x143a1a5c2550032 0x143e28288450902 0x1dbc3c58b7307c2)) (q (w 0x1a421f0c2550032 0x288a32fcc3518ee 0x10c411884f0276 0x1324188833710a2) (w 0x141428085cb0806 0x23dc3798679131e 0x28c1a587930cbe 0x20412a80190ede)))) (q (q (q (w 0x64040876f0c86 0x2dcc28745cb84aa 0x1bcc2e58cf90d56 0x1e4c1f0865f11ee) (w 0x2043b780a30696 0x1412040c2550032 0x365c717434b94b2 0x1e2424688ea87c3)) (q (w 0x172e77786fc8a1f 0x172c192c0a30649 0x172e37e867f0946 0x24120e4c1c90ed9) (w 0x172c25e8ab3050e 0x128c50e82550032 0x17ac61a87868c87 0x1d8232fc6fd0cfe))) (q (q (w 0x198e20285eb17b6 0x1a4624184f91a09 0xafe59e84f9057d 0x287427c8e9b1129) (w 0x1bf433f82be8d57 0x197c394c6ab0a02 0x197e12a80190d22 0x17ac4d184dd0f51)) (q (w 0x9fc47245eb88aa 0x17ae2f585008e5b 0x1e2e37e80a31b75 0x141428084cf1b01) (w 0x12f2406c78b0f93 0x2034287878b099e 0x184a406c2550032 0xaf414448a9976a))))) (q (q (q (q (w 0x184c50a827d1e02 0x23946dd83da9247 0x248c52c8503099e 0xf6e05187c908f6) (w 0x1d42495c80d0f16 0x24b6202875309f2 0x14141b281a10cc6 0x198e12a80190d22)) (q (w 0x248c44784f91141 0x141428182ab08f6 0x28c6dd892d0e42 0x141420288888557) (w 0x14ac52c89e49293 0x11ec2408d591246 0x646dd87211292 0x198c155845504aa))) (q (q (w 0x684495878b0146 0x13743d2466386ca 0x10641a9892b91ca 0x17c43c249498a02) (w 0x252423d848117be 0x120470382550032 0x6422a89490906 0x35c3d2496d84aa)) (q (w 0x239466e883705f2 0x1aac15f8ab30cf2 0x293215fc78b12da 0xaf416b82d903b2) (w 0x190c34e86130512 0x172c51a850108f6 0xa4c0d2827b057e 0x95400c83650cc6)))) (q (q (q (w 0x18544068690857f 0x198e12a801908f6 0x198c355c78b0695 0x198e1408283040e) (w 0x10143ab42bf857e 0x13ec0aa8bcb0512 0x1a423abc92d08aa 0x1d5c282847b1246)) (q (w 0x3c2c155475784fa 0xd2c4d2869102aa 0x640d287570516 0x100c46042ab84aa) (w 0xd2e143850501ea 0x11ec348869d01e9 0x95400c82ab0696 0x143a07ac365057e))) (q (q (w 0xf6c155c4bd099e 0xd2e12a80190f92 0x28d410b8ab31181 0x128c1a581a1050e) (w 0xafc12a801901ea 0xaac3e440f586ca 0x13e461a87c2842f 0x3d2155c1671c0e)) (q (w 0xbcc28240f58f16 0xbce12a80190d22 0x29641798e09042d 0x303c12a80190146) (w 0xa0c0ff82071752 0xafc07a81cd0502 0x2764124828881eb 0xafe07a8255142a)))))) (q (q (q (q (q (w 0x6434885eb0e51 0x190c28042f384aa 0x197a179c2f3146a 0xcfc179c2f30b96) (w 0x251c155434b81ea 0x28c127823d01e2 0xa246e18cf50a36 0xd0c17942ab84aa)) (q (w 0x6415f834b0556 0x2312155c0f504aa 0x1be426e848d12de 0x370c28e879f194a) (w 0xcbc14487e71c0e 0x64155832d0662 0x3d607a831104aa 0x133c155ca791dd5))) (q (q (w 0xbce2f38cec857f 0x3d21a5c9551149 0x2ea460740f58cc6 0xf6e0e681ff040e) (w 0x2412020c0410235 0x1404281811b8806 0x17ae1a182888b97 0x190e44185f51139)) (q (w 0x1dfa32fc9af1129 0x1b646a546638902 0x1d5e6f581ee8e53 0x17e27c8cc100bd) (w 0x1bcc28084cf108a 0x1dbc05185a911ee 0x6404080f510ae 0x1214309478b84aa)))) (q (q (q (w 0x1e2c23d848d10aa 0x6404080f50ede 0x19e4345448584aa 0xa3409d80d705b2) (w 0x12143c984dd003e 0x212441f87b710ae 0x1e2e04080f51046 0x215c02f82bf1089)) (q (w 0x2acc333405f9046 0x23dc37982bf8a06 0x13e442284cf1dd6 0x1dbc02f84811086) (w 0x95400c88571046 0x12141a8878a80bf 0x20407a805f19f2 0x1e4c0aa8bca80bf))) (q (q (w 0xd4626784dd108a 0x210c2408a791869 0x95400c876f09f2 0x16a463b8792890b) (w 0x123430988548b53 0x23dc379850108f6 0x121442280a30b52 0x1dbc42b8e7706a2)) (q (w 0x6404080f51082 0x34a4185435184aa 0x13e419c81551086 0x133c26e88450f26) (w 0x309418645a990ae 0x6643c981350672 0x1bf44d5867f18ee 0x3d42d488450a02))))) (q (q (q (q (w 0x2a1c61946678102 0xffc1fb478b8332 0x51c32389570d92 0x66c0cc80bf01d6) (w 0x1bf4379867f13d2 0x199c243848b057e 0x16a424288450146 0x643b7835119f2)) (q (w 0x212441f87b704aa 0x17e02f808101ea 0xafe04080f51981 0x1bcc2818ab30d49) (w 0x21142678eeb11ee 0x215c15f884309f2 0x20407a882300be 0xb6415186c486a3))) (q (q (w 0x1bf433f819b01ce 0x215c42284cf0a02 0x21440738e64890b 0x1854101853b05ba) (w 0x121423d848d10aa 0x13e442280a3099e 0x1dbc42b82bf1086 0x95400c808101ea)) (q (w 0x7da02fc35100be 0x20668e8af515f2 0x296417c81a118c5 0x285431c80811292) (w 0x252207ac50504aa 0x3d4516827d015e 0x141422a8403128a 0x2be08884550462)))) (q (q (q (w 0x2bc37e867f1869 0x3d665281f6815f 0xafe0518a591e19 0x2bc07782830502) (w 0xd6402f84810c2e 0xd461a38bda815f 0x2d94242c1f713c5 0x173475b8a8d0682)) (q (w 0x383c1a988d08b53 0x11544a285f50902 0x127a057c0af135e 0x26fc62683538a7e) (w 0x157c3e846679c4a 0x2b3c0658bf31506 0x18e416c810d001a 0x2bc11882a31bce))) (q (q (w 0x4441ac805f04aa 0xe7c0d240af88aa 0xe7e1b2827b049a 0x3672352c1d10fd5) (w 0x1eb2362c58f0aee 0x378c57a479f865e 0xd940ba82928f5b 0xc2c6cb8db70086)) (q (w 0x383c3528dc50612 0x131a352c3331376 0x7a40868acf0196 0x4323dbc2d705b2) (w 0xb642e181e90862 0x9f43e147c985ae 0x147413e81f68fa3 0x2bd414d87d11b9a)))))))) (q (q (q (q (q (w 0x12fa3f5caf10e4e 0x15742da85b9139a 0xfdc08a86da901b 0x159c41fc3b918ba) (w 0x1d44120824d101a 0x28c20187990342 0x25144478a2d003e 0x1f0442c88871052)) (q (w 0xa3408887c3112a 0x5d413d81a4901b 0x71a421c4c7097e 0x210c1b983c915fe) (w 0x10ac50481f7145a 0x2bd414d82a5101a 0x44405787eb0c72 0x203612a835900be))) (q (q (w 0xb7423c8039191d 0x65c48a85ca9087 0x131c25f81350992 0x248e12a8b42922b) (w 0x2c42496c35900be 0x20344964949989a 0xd6402f80af0fd6 0x15743db480d84aa)) (q (w 0xd4c308455d8f92 0xd4e2148d430c26 0x12fc09a84c91ac9 0xd4c41f87b7898e) (w 0xd6402f82810ea2 0x2bc20180a30222 0xa0c447855d128a 0x2bc31c8111101a)))) (q (q (q (w 0x22321a9c35900be 0x28c2018353126a 0xa0c44a8829111e 0x23b21a9c0af101a) (w 0x65c1cc88f71e3e 0x245409a84c91a26 0x41c07b8a53097e 0x10ac42180e70212)) (q (w 0xd6402f89230abb 0x444406828306a6 0x254207893486a7 0x2234578888e8f93) (w 0x27c43798c331566 0x133c775867911ee 0x220c44a88290292 0x184424a8542901b))) (q (q (w 0x241c59e483f8c26 0xc9637e867f064a 0xafc0d08a1d0a02 0x150c073861508f6) (w 0x20fc6a18d131086 0x2bd414d81f7145a 0x17c2c78255142a 0x9342b3492386b2)) (q (w 0x133c73242238446 0x88c0b387e705f2 0x7bc0dd82dd01ce 0x63a496c25515ea) (w 0x6944abc3430496 0x7dc516827b09de 0x11dc2508381070a 0x1bc08482dd0072))))) (q (q (q (q (w 0x33d42678a9a92db 0x172a4b7c1670fce 0x255c192ca1d064a 0x34fc07384ef12de) (w 0x24b416e83c70772 0x38c4b681ef0376 0x95457a829b0b72 0x18e44918e810b1e)) (q (w 0x109c217835900be 0x24b62f488ba8b73 0x16e24abc1f71b62 0x17c057880d0222) (w 0x34122dcc35306b2 0xafc0e4850f00b6 0x28b419281a114b2 0x210c14d81f701ce))) (q (q (w 0xd6402f825515ea 0x163c49185b91412 0x2bc1a9880d0222 0xc961ac805f0c72) (w 0x285431c827d0101 0x25ba040c6390b2a 0x9f40b3823d077a 0x25b40f782dd01ce)) (q (w 0x95457a829b01c6 0x34522dcc427085e 0x12f410b89dd1a0a 0x248e63a88a6842f) (w 0x18e408885b90b29 0x2bc40683250102 0x9541ac805f06a6 0xe0c6268ada8b73)))) (q (q (q (w 0x3a042dc87271622 0x203412a83250102 0xd6402f80af06a6 0x28c48b82168103) (w 0x34742e143258502 0x26d423d8465057e 0x17c31c81cb05ae 0x184a2dcc0e706b2)) (q (w 0xafa48bcd431ae6 0xe64238847b0506 0x4242dc89171a26 0x16e61ac805f01ce) (w 0x210c1018d430c21 0x16e448bc2d905ba 0x16e61ac805f0502 0x32042dc80e70649))) (q (q (w 0xd6402f880d0102 0x2061a980af0222 0xc9641e8149114d 0x34144828e990ec1) (w 0xd4e088850f091a 0x16e641985e91075 0x203608381090379 0x20612a8dc10101)) (w 0x19b24b6c25515e9 0xf2c3d1496f8146 0x1e5c8df11b2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(12,14966702233),(13,11585037213481465954351),(14,786519),(15,309515236545801054768156917789),(16,50180425894264476946815888659252052002),(18,563003285842878523),(20,9150639005139001606187),(24,3825655855),(27,1425454),(30,3122293541407430269144091266337316039026720785),(31,106115020251296),(32,46528334626506628647457288874960748550),(33,1139543212648267957),(34,596758433787095266784433242256),(37,4362526767),(38,138552827887740),(39,7822338328240803946633),(41,14631223386),(42,62871485144761566481203340),(45,4612122917624391098390),(46,91284894117785883076034598),(47,1004403328727646255),(50,991328),(55,119859250946183),(56,122609976393818),(61,9335147007963584495797),(62,9335174031210079281335),(64,76171292622636800754966553),(71,873798942822842502),(72,8043627195683594010770),(77,14942159963120948363279),(82,9335174031759029797016),(83,71939757079054428111249543),(85,11678122127),(86,8781713157805590659276),(87,7121267424515848527897),(88,594277112177042965374771257382),(89,7158183480145871257746),(93,436899747497435195),(99,10552519497147425931311),(107,1032498818955813392054854328346),(108,16040878255),(109,708176663915671793488580255791),(110,9335147005211651268781),(111,16644980856),(120,1292591920887226382),(121,35738154647566),(122,810746350761476216),(123,8670956114573656211590),(124,12215058456),(135,10588723865274370416666),(138,15975281232181450645518),(141,9150666008039900520529),(142,136355885326525),(143,873791246241448070),(145,4612231007314721120316),(148,1982585),(149,9335174031210683146397),(155,166029410197518),(156,837769592356388891),(175,119859250954395),(176,107214867234971),(178,1135044011536842921),(179,981883686357368922),(181,193528878342224),(182,1135012671898681500),(184,2031712),(185,12885426231),(187,76473745542053789032677545),(190,1094492919233421465),(194,121508719665298),(196,41875144472763757057525538908229812372),(202,139104932774081),(214,8670987650769452613770),(217,11289920813158069854226),(218,194621209362531),(219,873790146729820294),(220,873792345753075846),(221,873796743799586950),(222,124804368777350),(225,14905419600110310195234),(226,1094477526070509718),(227,873793445264703622),(228,9150422813660022513722),(235,107214464712872),(237,71032620132100024831377546),(238,2089335797133173826439968242941962),(239,14020088509750865256508),(241,76171514087164425658622131),(242,9335169511665318731944),(246,100067236446375),(247,95668787273862),(248,100066833784966),(251,1026919683100868776),(252,1621361843598065703),(253,157239827234842),(262,12482723895),(263,126039482375448200147902523),(265,163425616307353245215308726278),(266,777516413555760094553181634604),(267,106394770402113081545195617),(273,1058470170803413131),(278,837765199746654346),(279,139104395731126),(280,1982678),(281,1053944578930204810),(284,508960090314104861),(286,1053941280395296874),(290,6899861494274374975636),(295,71335294344913888814252206),(299,1360178899841269774),(324,1026921332435419304),(328,1094477526070542490),(329,1085473625686114456),(330,7383693401798483610300883088785451),(335,1099011913835520147),(340,837769598330101906),(341,3579082731499056226351),(342,1089973376486105234),(343,76472675504756586365779985),(344,36272091640008663909163026),(346,14020966716625669070901),(347,517249969341432039186687935647780430217282),(351,8855085727059146039318),(356,1360181098864492558),(357,8701777716707663303857778742534158),(362,100616455241779),(367,12885893184),(368,7017998479299053705291418459914246),(369,1134963187700703323),(371,16644177936),(373,226515032612944),(377,1089970077414260857),(379,28723126332),(380,1080962878159519856),(386,1049458024551973016),(397,14020088512500382261301),(400,117660295028915),(402,1135026965348057115),(421,16644784218),(424,139101174210705),(425,7140032177227444056014261142102041),(444,14794739153262386675778),(458,12027736550504451858438),(460,13423403142),(461,14362927238),(463,9335038895730917220504),(466,100617059377302),(471,9335115454173991379099),(472,9298212975316300472413),(477,517249969260297448407461202620828797698114),(480,12175328519691929477130),(485,623994323982787382618207150102),(486,119860459298954),(487,8634076146023963771018),(488,128657491845258),(493,1135044007845879977),(496,626466575771405937512113602728),(499,1071985919098724522),(520,9003105606937009897652),(523,16107839632),(524,594267439663663363681163796504),(526,1085496715900305582),(527,9150674997646566547539),(529,282280555275775397087943393298),(537,981902380739747986),(538,3947995077380172619790),(539,1089990970819895442),(543,134156727959762),(544,481935743770664974),(552,53332153073678),(556,1080963428049551504),(561,626472924476817990714052501698),(574,508963388849086481),(577,136353804386393),(578,626472924476817994559859818664),(580,8855419025867768832081),(585,8412692696941886718105),(587,23689961532),(589,10589512082077088751704),(601,12885844032),(602,76473708765672976156090523),(606,12987624804171660402780),(610,131953543463056),(621,1139547611231813799),(623,2515266406971510306941989988876316),(624,9335079443522806939842),(633,138553297944732),(634,508966138500882524),(644,100616656593031),(645,1022419931495751815),(646,1982691),(647,9298275989428407902297),(650,297140974714950986839901093940),(667,13282196222757367775272),(672,136355549880488),(673,131957033337000),(674,74962293218737005824442568),(676,27649384508),(677,13577366650333239771233),(678,13355929156955920621615),(681,4612208486566060326968),(685,15906463915),(686,40380168732170617968114506739433537633),(696,2271899778577775247328590166507564),(697,2515288693821595332952751874785324),(698,14027382918),(708,1080994218401956012),(709,623994626362167588914137374928),(710,1135039063399170220),(716,508966138500882520),(724,76473745663674071198998696),(728,4612203982417885093917),(732,16644522042),(739,122407096840666035289022479),(740,109413085282471),(741,12987624852550708895836),(750,76473598022154291630325941),(751,9150688575525389566132),(752,16644571200),(753,130306959876193),(754,1135043461982617780),(757,68915893012527261813112989),(765,15053083658781287170102),(768,20267261994),(769,4612231007314788229180),(773,136351656935452),(785,8458074324795364698291946002014234),(797,14351864145614343323654),(798,1860046026913169450),(799,14499438098204019736582),(800,1825580289944514897476308764278790),(801,14631485530),(802,14942159955973048975366),(803,15089733908562725388294),(804,15089887040847405711394),(805,3023169),(806,8781708649255677567146),(807,3547451),(808,37783101309053563839332412),(809,75264229480686291741327529),(810,76473745596113478644940969),(811,3318025),(812,1950159254032080910),(813,7084252339178893434944),(814,3318029),(815,16913186940),(816,5111761486653190250020703652462639),(817,684603224963620951),(818,3186967),(819,76473745663672971284521112),(820,3547417),(821,136905507012789),(822,211692274780913678),(824,508960090112778266),(825,131957033476264),(826,3547421),(827,3023135),(830,3514655),(831,3547423),(832,2515266397298923014271456770277404),(833,122609975738458),(834,14499591248083033849922),(835,2434136767347830231678982132613144),(836,8228094636420488282251),(837,19194372122),(838,11031603344631304355874),(840,9150589446846235230297),(842,3481903),(844,4169432579003224735758),(846,16711983320),(847,10293733599277256081474),(848,16644751456),(849,436897547735842830),(850,5132048865547788658579312725000344),(853,8855261393283741057071),(854,8043694750228364476572),(855,3350845),(856,80273610948675),(861,3547457),(862,3187015),(863,1139547611030003880),(864,14647165200672710262850),(865,14942313105852063088706),(866,76473450479738993033724076),(867,80273610948710),(868,15052993570294320398402),(869,1089951383434608754),(871,8191327264457543041159),(873,508966136890081294),(875,3481935),(876,103916131229862),(878,1558361476728324187),(882,131957033336999),(883,14020647011082119643196),(885,3514715),(887,1085496717980950733),(888,1080944184179867760),(892,1099011914909311159),(893,1121529913449144499),(898,2434149150677748454006948261855266),(899,106115422855328),(900,3984978645767281827854),(901,32342381650910975959195695),(905,8412557571358866112680),(906,1116972981198831736),(909,1139544862318485724),(910,1053922586415644778),(913,626472924476876542457144828104),(914,12323478933584403365902),(915,1917155),(916,1089975026156232870),(917,2842959),(918,1135002223584968816),(919,76171219038350535755956428),(921,1715933586945441880),(922,5111781311226268831379221902885064),(926,1121529911972389045),(929,139103590629532),(930,2974049),(935,37783211994004011390222362),(939,68915671624571831195074727),(948,684627416971264024),(965,481935743770640398),(966,8597182656227613229250),(971,968374537145409671),(975,8966176071850697089197),(982,68915893003520062155718801),(984,819735405792378934),(986,837749804301860922),(987,67103463608383182912225294),(988,864771402066083904),(989,1558304301049856026),(990,1121529911972421813),(991,481935743770910742),(993,963869287847886934),(995,981864992377716826),(996,37783101309056310470631441),(997,80273610948704),(998,846779546028187787),(999,8633923006042299809964),(1000,8892294519963214217302),(1002,7708172360418669915138071471022162),(1003,109411771653769707727052827),(1005,508966136890007612),(1007,23286988814),(1009,133605831188693),(1011,1135006073687965820),(1013,4929222287889754998123232494944342),(1015,1094478076094898330),(1017,136905574187175),(1019,999917328870719511),(1020,9003105606939157643476),(1021,1094477526070575272),(1022,139104933011696),(1025,1558304301452582941),(1030,1022435325195247754),(1055,1121530463741730984),(1057,999917328870596758),(1074,1562817797959811164),(1075,133605831123122),(1076,43985431379982),(1088,1134987379708313724),(1092,9664389136),(1108,9187577552375190749378),(1118,846779546028318867),(1142,1094495120471548102),(1143,1504264404458881094),(1144,12323542065895017365574),(1145,1026942225639678146),(1146,166029410254865),(1147,3383583),(1148,157784281153592),(1149,21542158358),(1150,136347026006112),(1151,136349643227225),(1152,292766964282376206),(1153,19260776508),(1154,1117024659184681049),(1155,157236270161942),(1156,10552654622728702066710),(1157,29058670648),(1158,35737886179342),(1159,103366643826715),(1160,102261024579611),(1161,3383599),(1162,5030631860027934856054056501911574),(1163,75263823593755579914723478),(1164,3383611),(1165,139104932790485),(1166,1080943082252017745),(1167,8966117539901095993546),(1168,1026940026280878283),(1169,10552672637127211581454),(1170,4787213233618450788608549353701516),(1171,942176),(1172,1058448728514674830),(1173,9298239962829606887517),(1174,1876089),(1175,100617059221639),(1176,100617059246215),(1177,66497856833787026402918545),(1178,37783101309046964621795342),(1179,8855419025868775497821),(1180,1982560),(1181,12282380311),(1182,100617259638807),(1183,130857723322563),(1184,1585329197751664657),(1185,1753209),(1186,2031830),(1187,157236270161934),(1188,9298276039463033053394),(1189,16644751542),(1190,1491065),(1191,2031798),(1192,1360145915297783822),(1193,8965991420966902775942),(1194,14630723674),(1195,1116991675648278696),(1196,25841342038030),(1197,40686628061198),(1198,157233853964302),(1199,292766965087748122),(1200,725165861937872960),(1201,1139543212648366288),(1202,136904768675993),(1203,1139547611231568050),(1204,9335137999664885547210),(1205,35738154614798),(1206,100617260695599),(1207,25841342136342),(1208,1121530463808848073),(1209,963850593868234838),(1210,3514721),(1211,14362787926),(1212,35738154647569),(1213,436899746759057468),(1215,360328655274328078),(1216,360326456251039758),(1217,157786428899408),(1218,3121473),(1219,707150362641645626),(1220,3383643),(1221,2892123),(1222,2842939),(1223,3416379),(1224,2580767),(1225,3121499),(1226,9298028310144358809756),(1227,2028448957264014187371642338213922),(1228,119857237680263),(1229,64080595611984007657504902),(1230,122060556427459),(1231,1414228693312036890),(1232,16980418780),(1234,106115422855322),(1235,125356406562984),(1236,139102986404013),(1237,3547439),(1238,128108406931627),(1240,3416445),(1241,136905573982361),(1242,1121529912374952103),(1243,8006855301971831169081),(1244,14315123807345938333762),(1245,16980418748),(1247,139104933011672),(1248,62129655521372),(1249,106115422896301),(1251,2892079),(1252,194066956730382),(1254,1121530462466654360),(1255,67102135172563114608607318),(1256,68916963067816319242567830),(1257,1062978718233223343),(1259,136352328237120),(1260,851280947035095208),(1262,9298140877039728304144),(1263,166029410254886),(1265,1139547611231699122),(1267,292766964282343438),(1268,3383631),(1269,2892111),(1270,436897547735842833),(1272,3416411),(1273,1139547611231748312),(1274,2744607),(1275,157785287868430),(1276,8154433764212744593544),(1278,1134992872366907451),(1279,837755299443515453),(1280,8929061886975671803965),(1284,16309330130),(1285,25841073569806),(1286,117660630597718),(1287,16242098279),(1288,102265051201563),(1289,869297544702107818),(1290,2040037),(1292,3481969),(1293,233653805056080),(1294,138553096110173),(1295,1071985917487980717),(1296,3383659),(1298,94905289007684416478355482),(1299,292764765259087886),(1300,626472924476854024459007885506),(1301,1292583126337929242),(1302,12953428128),(1303,9187564047075276095689),(1304,4611978784841914466318),(1305,71939720181062681064751242),(1307,1491059),(1308,3121467),(1309,1071985919098314891),(1310,8670987630975357599883),(1311,1139543212648317098),(1312,166035852746794),(1313,3481963),(1314,1139544860908855477),(1315,13355929156955450859567),(1316,3416427),(1319,122060489121946),(1320,14020088508102268911676),(1321,1094495120404332698),(1322,1657393389933256784),(1323,999917328870465671),(1324,131951059804241),(1325,508963939007823952),(1326,16711876713),(1327,16711876777),(1328,1058442130840731787),(1330,123314123386407213708361757),(1331,1589803657770450970),(1332,436899747295928380),(1333,8966117539351138853014),(1334,9335110971468977643707),(1335,123617277192009961460531234),(1336,8966135555399117086874),(1337,1121530462063894697),(1338,999917328870744214),(1339,12282380423),(1340,157786428899416),(1341,436899747295608854),(1342,122610244124758),(1343,999919527894032538),(1344,157236001456153),(1345,1094498968359362743),(1346,100617461874835),(1347,2842911),(1348,4612194984015260246045),(1349,1292566082363932698),(1350,139104597278893),(1351,8634076146574324023500),(1352,157234122432526),(1353,65289927314005407328051336),(1354,13356005721448725102666),(1355,106115489833113),(1357,414381198463688726),(1358,508965587872096273),(1359,134702725243050),(1361,436897547735482382),(1362,53332219740177),(1363,157234122432534),(1364,12765709902292852490266),(1365,190771777732696),(1366,3579082731499056414746),(1367,827011049595584464770527141962),(1368,202317723697249),(1369,193521630584924),(1370,194069171617862),(1371,436897547735875654),(1372,436897547735482390),(1373,136905506873557),(1374,1657386792527921249),(1375,1094498968963268755),(1376,8966176068551893532811),(1377,9039931532844889342146),(1378,626466575550026989830371754123),(1379,11678310534),(1380,9187564044322335940742),(1381,1067415241073893464),(1382,228704928890968),(1383,14161469587),(1384,233653805088848),(1385,106115422724249),(1387,4612172457769041363003),(1388,73450914385104509913620614),(1389,8191327264458147430594),(1390,23689642006),(1391,999917878962176135),(1394,37783101309056312685559888),(1395,3579082731499056414794),(1396,1445792377167683664),(1397,190771777732688),(1398,21543215118),(1399,1139547611231781084),(1400,16175161566),(1401,134702322532448),(1402,100617260744872),(1403,136905573965977),(1404,1121529913046130869),(1405,73450582312183786861117594),(1406,118209782268039),(1407,999917328870596743),(1408,7784962898852928225354),(1410,133603213631638),(1411,12282150963),(1412,43985162944526),(1413,1558296054712582203),(1414,614085362801592058547415859383),(1415,8670969634721743126733),(1416,9298276039463033012434),(1417,8191340772507713495179),(1418,74962293209729256813887688),(1419,436899746759131150),(1420,53332488568849),(1421,5132051340522759500811255714250940),(1422,1139544861915447469),(1423,1418702609883824188),(1424,19193348113),(1425,68916815340722098231640220),(1427,133597307232307),(1428,9335079443521531822237),(1429,1032515441575152628765896966170),(1430,134156726722611),(1431,1139543211641249949),(1432,43985431379985),(1433,62127373238289),(1434,1139540462862344379),(1435,194071386488912),(1437,4612122918174683832379),(1439,564567761377705758646892470426),(1440,7342218522535402225678),(1441,131957100626094),(1442,1139544860908806301),(1443,76171182144862937690120394),(1444,999917878962077719),(1445,11585379470010715684887),(1448,8855306445777454497936),(1449,995415378108162204),(1450,139104932921525),(1451,999917878961684563),(1452,508963937866752056),(1453,1558314196654506013),(1454,76473265980763713637466300),(1455,8781713157805590683853),(1456,14020088509751939129436),(1457,73148203422957272563351750),(1459,1558361475721682970),(1460,1085498367919333575),(1461,1139544311555875029),(1463,1139544311555612853),(1465,436899197002948622),(1466,122407429021691294629068866),(1468,209463475404888),(1469,4612208489316651565116),(1470,8966104026352293486731),(1471,8670969634721742938251),(1472,8670960626972128403595),(1474,183632065593358),(1476,76473192009122789901680778),(1477,29059375130),(1478,1139516821147566234),(1479,76171477324280667164786862),(1481,1135043461982617789),(1482,76473450479736795956920521),(1483,436899746758737942),(1484,1139543212648243401),(1485,6369280803736230665563365718851643),(1486,68915671624569631903293579),(1487,1058449279075721355),(1488,9298240007917838819515),(1490,1058452027854921882),(1491,1292601818639646749),(1492,133603213631654),(1493,8412710713539151020189),(1494,14020646961053199835196),(1495,4612172460518827057181),(1496,1139544862318362829),(1497,16712106073),(1498,9187505488733838868674),(1499,9187505488733100589209),(1500,136905372664009),(1501,9298280542512233480372),(1502,76473302905787504613982402),(1503,175930249584699),(1504,1139539913106481325),(1506,481938492549734414),(1508,136903694917813),(1509,842273747780214938),(1511,136905372663977),(1512,76171514204273411079438536),(1514,1657461568445489260),(1516,1589821252104175642),(1517,106115489833105),(1518,1026942225639629000),(1519,136905506881717),(1520,139101174456480),(1521,3579082731498653745226),(1522,8966176086144348250251),(1523,8966117537701804040339),(1524,1121529913046376658),(1525,1121529913046393045),(1526,8966117539350199099539),(1528,851282596369686674),(1530,133605830336563),(1531,79171683098705),(1532,1089990971155439762),(1533,62129387085916),(1534,508963939007791184),(1535,508963939007791121),(1536,73449401725068866288173190),(1537,8633913975194752737296),(1538,139104932790453),(1539,1139547609687883957),(1540,3394610777814538313753),(1541,9335169500120178032760),(1543,1135044011537268916),(1544,508966138031046673),(1546,157787502739553),(1547,111611974123661),(1548,12765561280206010277917),(1549,9335151511563211907253),(1550,235852828254300),(1551,116009685147786),(1552,57128644878783260614418486),(1553,846779546028163211),(1555,12988012083499219157006),(1556,563003285641371677),(1557,596757829508585344014380073134),(1558,1058448728716075162),(1559,4612122917624391147579),(1560,14020088505352482938909),(1561,1558304301117038618),(1562,157236001628185),(1563,1491031),(1564,4464548965583463874585),(1565,15089733922307694616582),(1566,851739018086837868878413094919),(1567,14942272563556993163270),(1568,1441187618846318617),(1569,819754099772031030),(1570,8781708637711678005421),(1572,1139531114798727325),(1573,3579078226249758515226),(1574,133605831155925),(1575,436899197540065297),(1576,1058449279075868826),(1577,981904030141407378),(1578,1139544860908757171),(1579,981904030141407383),(1580,1630361895557619754),(1582,508960090112999438),(1585,106115020095645),(1587,9335174031210683580598),(1588,601707171482019217629267410998),(1589,1121529913046163637),(1592,226505905635416),(1593,544755278406032920444406988938),(1595,157236269916174),(1596,21476384833),(1598,309519165923766777377276010522),(1599,626466576841461225469494444186),(1600,12282306710),(1602,9298023808193931870364),(1603,1135012671898673308),(1604,873796744135131270),(1605,8966135548799832473746),(1606,14564253830),(1607,999917328870326406),(1608,8191340775253002576006),(1609,1094498968963571890),(1610,1094498968963571893),(1611,16616688737389691836617105506075492358),(1612,73450582456316567458594962),(1613,71938244391981243870298246),(1614,1135039063399309484),(1617,9335151499467107565724),(1618,1876088),(1619,130857655943341),(1620,1094498966950027442),(1621,1049460773398061206),(1622,72846451619420630209118346),(1623,134706416558269),(1624,999917328870269063),(1625,8670987649669068832938),(1626,623994324130717185555184304282),(1628,15975704559553589141546),(1631,9187577560622870315190),(1633,14362869824),(1634,16107880560),(1635,12886392896),(1636,1491040),(1637,1504258906229702670),(1638,202317723664401),(1639,16107618416),(1640,79172421288017),(1641,702630267789516861),(1642,14362787943),(1643,1753270),(1644,193521630584920),(1645,119861130215514),(1646,1080966175620202523),(1648,1585335794821431325),(1649,292764765795852302),(1650,16912924796),(1651,1504264404458881038),(1652,14362140768),(1653,1089967324742025232),(1654,1089970077414260850),(1655,1026926829993582727),(1656,8929093425371297235058),(1657,68915929924028158407205010),(1658,837768498281513018),(1659,76171477315282263801692328),(1660,864790096045736000),(1661,824256600088977543),(1662,102816283992218),(1663,71937949244090909535092874),(1664,14295900304),(1665,9150287705671201398812),(1667,837755298839748666),(1668,227054520451086),(1669,1504261105521393734),(1670,1504261105521393678),(1671,8966117537147685855366),(1672,579410346652163227657236725776),(1673,1121518367436062921),(1675,8892357580805304238225),(1676,8670987648018593210506),(1677,9335151511563211866284),(1678,16175194339),(1679,1139547611231781052),(1680,106115422920864),(1681,4464621031975742021649),(1682,878308042290356396),(1683,914332989407846546),(1685,76171514204273411884482727),(1686,8670969634721742692491),(1687,1657391190910009447),(1688,16443531443),(1689,1139547610761617589),(1690,1004422028345139366),(1691,3947895998738931769358),(1692,8191345281055680061597),(1693,1139544860908757149),(1694,76473745663678469447049394),(1695,981896331680506002),(1696,1135035757280059467),(1697,134704335896755),(1698,134702456807590),(1699,1103497919666249878),(1701,1089973376687440038),(1702,15772401839),(1703,8191327264457475932294),(1704,7969961829224554872966),(1705,4807475826508591366795195292188810),(1706,626464157735231702525732356240),(1707,777502516148277350135245922351),(1709,58639839069350577686372486),(1710,9298158927726081425501),(1712,1945623766084968528),(1713,1080963972637270070),(1715,869294795721416758),(1716,9298276039463032750258),(1717,19193520150),(1719,3579082725450198769693),(1720,119311374590104),(1721,119861331779735),(1722,102265051635847),(1723,12482961466),(1724,4612208486566060294173),(1726,18112759891526742782501747786997104674),(1728,1134986279256858705),(1730,4929100957977402469016370397888576),(1732,8781708650907428405452),(1734,130857656164570),(1735,999917324843663443),(1736,73146875086226835918618791),(1737,100617260589203),(1738,4612194984015663169596),(1739,1026919682631098536),(1740,1121530463741468822),(1741,7464753750029814604696945645330446),(1742,71939794188743396533059756),(1744,7158160955549590634634),(1745,136904768463029),(1746,1121523862846480534),(1747,1121529913985654965),(1748,76171182144862937689718954),(1749,39549157744366023161490262293113553030),(1750,8781677105915740151950),(1751,1026926829993582694),(1752,1116991675178483832),(1754,846779546229465235),(1755,70729281732942006387622062),(1756,118209782366361),(1757,238056548720654),(1758,15973703895),(1760,133603213631662),(1761,124806650757288),(1762,8412557571359201657000),(1763,564559297457987292910505246854),(1764,9150566931049000927325),(1765,7121285486199667286183),(1766,1099011914909573335),(1767,8966117539351138852999),(1768,4612194984015662907421),(1769,123615100178949695544115210),(1770,16617053857906804222867418794854334474),(1771,8191345281055143190685),(1772,15975294731985484988436),(1774,8670969634171383144587),(1775,68915671624569631903293594),(1776,1090000867967975594),(1777,8412584595156257628305),(1778,1094478076094898346),(1779,133603213631623),(1780,8412557571358731862166),(1781,8412557571358731853959),(1782,9335169527061367193780),(1783,66800641758581733673107611),(1784,594283158688024219005331275946),(1785,1058470170803429546),(1786,76473708765688922161774772),(1787,9298240007917839073450),(1788,118209782366355),(1791,9298280542513910939817),(1792,76171366630310925731004551),(1794,1094495120404078731),(1795,810742502202212376),(1799,139104932995265),(1800,80273610948723),(1801,133050705985670),(1804,14630674522),(1806,119857236893723),(1807,1288149350664855566),(1808,12483190842),(1810,139104933011688),(1811,119853948862539),(1812,1504258905759604750),(1813,15704416362),(1814,16242262122),(1815,1139516821147631786),(1816,819754099772031079),(1817,16175194158),(1818,1982551),(1819,1982519),(1821,76473745663674069454127261),(1824,98967590600800),(1825,544755279439118145865691332752),(1826,16644980832),(1828,837755298705260571),(1829,100953939833753197487767566),(1830,409860004838195214),(1833,98967590600806),(1835,139101174407328),(1836,6862873421732043481135),(1837,481935191867514897),(1841,8966144560948835467414),(1842,508960090381213718),(1843,183623408468015),(1846,20267261990),(1847,1441187618913443865),(1849,83022188437600),(1850,1135039063398908045),(1852,3154427926),(1853,109412398870107956040917039),(1855,837769598330101899),(1856,138555110088899),(1857,1099011913835569335),(1858,1076485117055426698),(1859,1288079525166833681),(1860,960679253586773158480243392546),(1861,122408351372412926619615298),(1862,1860048775021150222),(1863,123315045737123898500644930),(1864,1026923531660001430),(1865,8781708649257690808459),(1868,12987070839973862924305),(1871,8892402629446632841386),(1872,8966135553199758000274),(1873,12215181446),(1874,16175055023),(1875,106115020071065),(1876,226506979418204),(1878,7896075754493575372886),(1881,12765583798204147130397),(1882,1414163272303001629),(1883,1139547611231649980),(1885,436899746758737937),(1887,35738154819626),(1888,136354073067610),(1889,76473561128674390548431036),(1891,157783073046542),(1895,1032536902406527520764768780347),(1896,97025262704697099954913339),(1897,1558304301117038651),(1901,11585037196439035723823),(1902,1094475326913101992),(1903,9298239962829606625341),(1904,157240296955963),(1905,76171514204273411884474535),(1906,824208763950432315),(1908,139104933011545),(1909,157236270161967),(1910,193528878473313),(1911,238050374803503),(1912,173179188764719),(1913,176477723648047),(1914,16644751446),(1915,8929061901823508865193),(1916,1657386792527913059),(1918,1360144818738946062),(1923,9298276025712023183453),(1926,436897547735449614),(1927,2028466285401511664810180064010246),(1934,138555109589116),(1936,977334451627892796),(1937,436899197539819542),(1940,292766964282212369),(1942,134702188167317),(1943,8781708637711677890730),(1946,1026937276696379469),(1947,9187573052623585460403),(1950,1080992017096827030),(1951,76473745663672971553325268),(1953,68916815309192502525001883),(1954,626470506071704371203474423965),(1956,508960090381361208),(1957,1085492866602918033),(1962,76473561169208987493032109),(1964,12214992912),(1965,71335294353921087464898728),(1967,292766964282376209),(1968,103366643785882),(1969,94011398504462),(1972,157787502772304),(1975,8781713157805120503947),(1977,1080969470195408960),(1979,7158160957197448724614)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576109 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e640d08af108b1 0x21644438829003e 0x1f0612a88950f82 0x1f04443caf1107d) (w 0x29e23e0c35900be 0x1014601497d8992 0x1bcc4d1c25b0a0a 0x66c33d88f70d2a)) (q (w 0x8c441f82870146 0xd94309847b0f82 0x33415682b9057a 0x204057896d051a) (w 0x17bc47347c181ce 0x20fe088848d11fe 0x23824d7cd5711b9 0x26bc28285e70806))) (q (q (w 0x19e447b898f0de6 0x263c6ab49af9ad6 0x35ac4d78679091a 0x17a43b043cb8796) (w 0x1414201892a935f 0x1bcc2e5883f1257 0x6840888d6b11ee 0x17c12a8af108b2)) (q (w 0xd943e080e706b2 0x33415682d30db2 0x268a4dec96d0102 0x23dc34a86f3107e) (w 0x39c051819b0cf6 0xf2a41fc2870102 0x26f441f84590342 0xb4c15686d906ca)))) (q (q (q (w 0x39c3e0896d019a 0x303a1e5c08104aa 0x10143af47c19b4a 0x20fc2f78bf6907f) (w 0x97434b89750a0a 0x184c143847b0146 0x2b2400382ad057a 0x3b8c4b6c1d904aa)) (q (w 0x285416c82dd0f82 0x28c4e482168f83 0x17c57849a38222 0x305c26149bd86b2) (w 0x12f409a84c9031e 0x1a5c33e89750332 0xae415d829304ba 0xb641ac805f03a2))) (q (q (w 0xa4e05182dd03b2 0x3421680d1079d 0x268c14982ad0fa2 0x2bc3e0835900be) (w 0xb740ec82d90222 0xa1c04089bd0796 0x23ac00f87a88527 0x20ec43d87e1118e)) (q (w 0x27161e582dc9347 0x1a5c4ba892b0a01 0xae41b281a11cda 0x116612a845905b2) (w 0x28c52c89c90a09 0x272e0518c5c9257 0x1164004827b1255 0x11ec22184a1070a))))) (q (q (q (q (w 0xe477a8a5708ee 0x9544e281d903de 0xf2c3e0835900be 0xa4c08880af0102) (w 0x20f410888de8527 0x116610889de8797 0xa4a3e0c12901bd 0x34ac3e049c58506)) (q (w 0x7346a589c5039e 0x1c4a149c2930102 0x271650a871384fa 0x20412a82930f82) (w 0x28c2018f0c93ab 0x36da4f0c88f13b7 0xecc5dd49e5852e 0xa5c60785430706))) (q (q (w 0x7346ff49ef95ea 0x280e2f788d093f7 0x10146844a0591c2 0x27bc3e04a078de6) (w 0xa4c040825513aa 0x27541ed87c093ab 0x18ca040c0810526 0x28c2c2819b12fa)) (q (w 0xa4e7078c0b1b62 0x9f44bec92d03ed 0x39c149825515ea 0x17c31c8d1d16de) (w 0x383c4a2429386b2 0x285e0fb82d893ab 0x18e468e8b6f04fa 0x18bc1a384f09447)))) (q (q (q (w 0xe2428d89a11b9a 0x27545b58a230a3a 0x17c31c8d1d0526 0x10ac421429386b2) (w 0xa4e141829293ab 0x3c0eb80091b8d 0xa4c70787c0946b 0xa0c35242938102)) (q (w 0x9f41418db08d4b 0x17c31c8d1d16de 0x383c3e08e0f06b2 0xa4e0408293091a) (w 0x245426080751911 0x16a4215899d15ea 0x18e42ca80e70aba 0x132424489a10212))) (q (q (w 0x23dc37985010a0a 0x278415f83511ad6 0x39c1ac805f04aa 0xe7e1a2839e8913) (w 0x15763d08f231139 0xa4c05781110911 0x7fc3e144898102 0xd6402f839f13aa)) (q (w 0xe7e16c829b05ba 0x20a444181490ce1 0xd1458e45a9911e 0x285c49680f48ce3) (w 0x8e43d4491585b2 0x245211cc8e3114a 0x210c6a1867103fe 0x9542ca839f0b52)))))) (q (q (q (q (q (w 0x18e414980af0222 0xb74040835900be 0x2be24482d90536 0x11cc23c83a90941) (w 0xfe4290859e873f 0x19ec50c86d70753 0x28c201819b0913 0x11ec4df890511aa)) (q (w 0x7fc57a45a981ce 0x27dc06d467185ae 0x28c201842b071e 0x2414241884308ee) (w 0x12342d4847b137e 0x4441ac805f015e 0x126a057c2930102 0x36e15f8d6b06a2))) (q (q (w 0x2bd444382bd0559 0x80c23286148937 0x73407b8d4b097e 0x1bcc28084c90936) (w 0x41c06d8d6b11ee 0x17c12a80e70212 0x2b3c24d40db86b2 0x95406d89171086)) (q (w 0x9545a1835900be 0x8c43e0835900be 0x2bd400382ac81b7 0x17646a5820303de) (w 0x1f0407bc6150c26 0x20412a80db08f6 0x20aa057c0af0526 0x379c0dc40db9a0e)))) (q (q (q (w 0x157c5418375159e 0xa8c18580730b2a 0x95424dc3331bca 0xa4c1ac805f0c72) (w 0x24aa2d4c081015e 0xb6416e8de303b2 0xafc14087ac910f 0x26ec12a888701ce)) (q (w 0x5d45d242bf8666 0x378c6e281a51782 0xd9430a820715ea 0x3a423d6c3331376) (w 0x1f02443c3331376 0x11ec31c85950f5a 0xd6402f8255057e 0x20405782930222))) (q (q (w 0x52417d40818b52 0xa4e4fd89c4815f 0x17aa15fc0131eed 0x27244a045a99d4e) (w 0x93414545eb812a 0x22fc00f87a48f5b 0x239441b88730fb2 0x19fc0738d6a8fb3)) (q (w 0x1e4409e882a922b 0x24ae2f38786922f 0x272650a85a9152d 0x278647185eb0ec1) (w 0x20a24fbc0fd1509 0x1cfa50bc8950f92 0x1e243c187810f92 0x285c4474a4b8eda))))) (q (q (q (q (w 0x1e1250bc88d0ea2 0x148c5ff4a4d8bde 0x38a412e4a638bd6 0x1c8438b89ab13d2) (w 0x18542958ccd14f3 0x1e0c2078a6308f6 0x1cfc3bf809515e2 0x298e040835900be)) (q (w 0x140a542c2071391 0x23dc03a86f31aba 0x4046448d6b0446 0xdec1da812f01ce) (w 0x150c6a18d311e5a 0x296450a8af503ee 0x18545428bdf0c26 0x17c57886ab08f6))) (q (q (w 0x81c531825506b2 0x2bc4355847b0c2a 0x352a111c35900be 0x1314531ca151a56) (w 0x17c12a8af10446 0x318c703422386b2 0x7c3b2827b0342 0x1e241408af5051a)) (q (w 0x1dec3b387710eda 0x16a44ec83548ecb 0x68c1b2828104f6 0x95450a82230eca) (w 0x103c2cf42238102 0x17a43bf45a98a5a 0x1dc604087678f0e 0x1d623bdc1051085)))) (q (q (q (w 0x27842f488d10bd6 0x251408282dd03b2 0x27661118771137a 0xf1c1f9855700f1) (w 0x5e41cd83b7071a 0x41464480e10306 0xb7416b89f90266 0x142410381ff040a)) (q (w 0x2d4420b80ab039e 0x11ec0cf8639152e 0x1dc41ac805f13b2 0x88c7408255137a) (w 0x5e64de86aa81c3 0x1d44445871f0b51 0x7bc0588dcf0596 0x11fc33082dd03b2))) (q (q (w 0x2bd414687d91346 0x11ec1ac805f04aa 0x11fc4d140b18146 0xb7416b8661051a) (w 0x88c3b880b103fe 0x2c60bc80e1137a 0x38623b85c905b9 0xb7421382011525)) (q (w 0x1f020bcc10508e6 0x1dc2058c2230162 0x255c57a41838446 0x95413d8ea70502) (w 0xa0476e83548403 0x88c1008365145a 0x60c12a80b10346 0x2bd46c88d4a8163))))))) (q (q (q (q (q (q (w 0x88c05887c08307 0x9542fa87ea8163 0x1cfc72d87770efe 0x2c4525876d0f02) (w 0xa0c1ac805f0102 0x1d9404080b11496 0x1dfc526808104aa 0xd0c4ab42018102)) (q (w 0x1f243ac4223952e 0x234441988d7119e 0x2bd414d82228597 0x285a1a1c2551392) (w 0xb2c16e81050bea 0xd0c165c28303fe 0x27241118af48687 0x88e12a8ea70502))) (q (q (w 0xa6c1aac97d01e9 0xd0a1cdc25515ea 0x88e10080b10446 0x21ac45c801f0f41) (w 0xd0e41988d70fa6 0x12643bd8d430c25 0x1f4450b447f95ea 0xd6402f847f0bea)) (q (w 0xd0c14d82010162 0x88c12a8af5051a 0x11fc2f489a288ff 0x95457a828d0686) (w 0x80405882cb0446 0xd94124839a8447 0x80411182810346 0xa2c4b682dc8447)))) (q (q (q (w 0x184c3088365024a 0x60c15e81d10572 0x2c412a82cb15ea 0x88c3e082230402) (w 0x2bd401f81828163 0x88c05881a30502 0x1d9a01fc2550402 0x2c601f80811c1e)) (q (w 0x1dcc3be8e3b0ecd 0xfc1a38a970102 0x244c17586148403 0x7642f5825d08f6) (w 0x24ac20780951a96 0x1cfc26282010f0a 0x2c43c1825506a2 0x20401f8347152e))) (q (q (w 0x26fc23d84188403 0x2c41008081007e 0x1dfa058c0810ece 0xb2e3c282238bde) (w 0x2752058c0810162 0x1ff44a28239020a 0xbae1ac805f15e2 0x36c41a1c47b02f1)) (q (w 0x1d845b7813b154a 0x347441d87a9128a 0x18e4707828704fa 0x1a9c34a825886a3) (w 0xb7414681d905fe 0xa44a281051b72 0x1ea409d825505d6 0x17c1a887fd1076))))) (q (q (q (q (w 0x11ec47642eb86b2 0x332c282838f1126 0x23dc36b86f307f2 0x28c20181990cf6) (w 0xd4647188d50472 0xfc058820105d5 0x2a941a18a2285d7 0x22ec5088759020a)) (q (w 0x80414385e91286 0xfc1ac805f0162 0x10ac44e434385d6 0x28c201884316e6) (w 0x250c3d088d1020a 0x8042f4835900be 0x80617583430162 0xbae55389070f35))) (q (q (w 0x1f04118849901ed 0x804058803f04aa 0x1dfc6e08a4c807f 0x2c601f808104aa) (w 0x3de01f82551b81 0x34ac16e81050461 0x285414989ef039a 0x3dc3e0803f04aa)) (q (w 0x82c6ef40f78162 0x2cd40ba8b8c8403 0x1a9414587ad0482 0xccc1b281a51b82) (w 0x7fc5d482ca8527 0x3dc04082550526 0x26ec3894081807e 0x37842ca42938666)))) (q (q (q (w 0x2cd45c686391bde 0xa4c14587ad0482 0xd6402f82551b82 0x3dc0408ad30666) (w 0x2b4449b428b807e 0x2e5c0cc87b70cf6 0x29640518135096a 0x15ac2ab8555171a)) (q (w 0x49430a8ded1bea 0x18e444382d701ce 0x734569833306ca 0x7fc5d482070396) (w 0xa0c1ac805f0102 0x20607b803f0516 0x82c09a80a312b1 0x2046f18e2f0616))) (q (q (w 0x3dc01f83331376 0x20652888a0807f 0x3de3d085f50f31 0x233a145c56d175d) (w 0x17a446b42cb8bd2 0x23421cdc8eb0687 0x11fe47184198bd2 0x12d63cd8a470f45)) (q (w 0x373a129c2531ce9 0x22ec6d7450989f2 0x16a60668db48aab 0x27ea2f5c29715f5) (w 0x144438246619c1e 0x15c628985708d4b 0x2cfa2b9c5130ae5 0x37bc18646ab949e)))))) (q (q (q (q (q (w 0x1c4e50a8d2a8e0b 0x29a39fca151dc5 0x7340bb40a78b26 0x1d961238d9682ef) (w 0x312a1f0c1f707c1 0x9542ca4767827e 0x1dce2b688ae8ee3 0x349a3bdc03f0d41)) (q (w 0x170c26084bf054a 0x1ede1ba85ba8efb 0x16523e4c21112b1 0xcfc6d847d18afa) (w 0x2400782be8fb3 0xcb41ed81d701ea 0xafe1248a150bfa 0x22720b2c1cd02c9))) (q (q (w 0x15b469743938726 0x1fae203893487b7 0x1552495c2a10375 0x17a472943db87b6) (w 0x24de13b8036926b 0x8f24b6c4cf0a01 0x9bc134833f07b6 0x9a43ec43db86ca)) (q (w 0x35a23ecc36504de 0x25f6151872713ca 0xdc4dec03f02e1 0xdc41bf8b0c9393) (w 0x27661c78b4893ab 0x2ea41328a131ad1 0x1c9c3e086390546 0x1f024f0c9c91a9a)))) (q (q (q (w 0x14bc4cb49e58546 0x4ec5a549978a62 0x3a2c45649f9954e 0x187430d831d0386) (w 0x1f4c2ff85350a66 0xc6c2f488b910d6 0x14ce2e28dcc8637 0x30c4269861d113a)) (q (w 0x348c45644d3863e 0x67c0d0877f0eb2 0x17fe1088cb88a6b 0xcfc2aa89fb806e) (w 0x1e8429a83650622 0xc6c2cd872109a6 0xc6e2b685e91066 0x102c36380e70079))) (q (q (w 0x1e5c16c8df90efe 0x9d414d817d0eb2 0xc7c2ff80370aaa 0x19a445c886b0fa6) (w 0xf6c18889fa807b 0xf43d0853506ca 0x166c52a86050c0e 0xc6c39d87371432)) (q (w 0x233c2b688330e4e 0x25142f488d70bd2 0xf620c87c113c2 0x30c430e85331b91) (w 0x27e218dc7a9063e 0x20ec47587a9063e 0xf6e4d188b4867f 0x1cec327867f067d))))) (q (q (q (q (w 0x238c46e856d0636 0xc6e4a288eb1076 0x1c7c64a897506a5 0x9bc52a8c111b62) (w 0x103c475856d04d2 0x130219fc8e30ec2 0xcfc40043538856 0x67c45a80b10f0e)) (q (w 0x39ea058c9450342 0x17fc38787211df2 0xd943ec8311006e 0x238c2b6883b0162) (w 0x235446e831b11d6 0x278439387c1007a 0xdc01f8064807b 0x3062058c03d1a9a))) (q (q (w 0x24644c482fb165a 0xcfe0e68ef68637 0x353401b803f1169 0x3ad201ec0b1007a) (w 0x179c41c40b1863e 0x134e23d8b568817 0x31da299c67f1dc1 0x20ac3c88749012a)) (q (w 0x1df43f18b108a6b 0x24d46d845ff8856 0x1cde75289c88c3b 0x126c31c403d807a) (w 0xa4a4d1c03d0f82 0xa4e01e89a30506 0xa8c6f2826505ad 0xccc14987c10c72)))) (q (q (q (w 0xa3400d4265807a 0x1c9c5b785548037 0xf44e48d4d0f82 0x10ac0d1839e8527) (w 0x2a9445280e70ec2 0x268e09d8803154e 0x4d40738e631149 0x25c590819b128e)) (q (w 0x268c3d481a10ec2 0x1bf4379867f1312 0x232446e84030a0a 0x1c9c5b582930bd2) (w 0x25144e48d4d0f82 0x5c413285b9007a 0x9bc30e429388fe 0xa4c30ece5704d2))) (q (q (w 0x7da149c03d1392 0x36e40bc89a384d2 0x11ec45d88ff033e 0x28241b88cf282f3) (w 0x2dbc2158c9311da 0x262c61949e197ce 0x27e609f84d11566 0x6843b081491665)) (q (w 0x22941de89f90f52 0x16e42f488dd116a 0x1f045b7817913c2 0x25146a6872704ca) (w 0xa4c23d803d1392 0xbe45b788e082f3 0x9a416e81e70bde 0x1c9c4688905020a)))))))) (q (q (q (q (q (q (q (w 0x9940bc861c84cb 0x27244a28d4d0526 0x3baa01ec737007a 0x37e20bcc0a301e2) (w 0x98418442658542 0xdd44ea429385ae 0x3714149461d86f6 0x1cde1528df88527)) (q (w 0x41c2df844b073d 0x24162178be7054a 0x2b0439385eb1ad1 0x17a447f45eb8546) (w 0x2786740808e93ab 0x27e62678b7903bd 0x1be475086290985 0xc2c187872700ee))) (q (q (w 0xcec56246299582 0x79c5d449fb861a 0xcec0ac8f431427 0x8946f2830f066e) (w 0xa8c3144a178546 0x27ec10f8ac48c53 0x18a6006862893f7 0x240231ac56b0c69)) (q (w 0xc3c185820b0622 0xc2c15081b89203 0x181c4854a23861a 0x242e2828bfd0dfa) (w 0x18245ac4a478806 0x292e20186058c0a 0xf416f8a47948e 0x279418742df8832)))) (q (q (q (w 0x27fc61c4419844a 0x41426484e90efe 0x22ec2158e630982 0x29364c48ea893cb) (w 0x3a4a542c1490952 0x181c2cf4a998452 0x18144854aa186c2 0x242e21385be8c0b)) (q (w 0x2112562c61d011d 0x323c4a2465b8cb6 0x1302564c0d30196 0x1eec4224ad189d2) (w 0x17ac3e04ad5909e 0xcf4529823895c3 0xa8c187830b00ee 0x200457089450f82))) (q (q (w 0x1c54132894480ef 0x260203bc0770473 0x12224c0c5210a46 0x20ec2018eeb0146) (w 0x1dc45288d51002 0x25fa244c2df11c6 0xf2401484030146 0x1f042448a530772)) (q (w 0x1dc4718801128a 0x1cdc3e0407785be 0x1dc244c715128a 0x8e420c807785be) (w 0xc4c4cb423985be 0x28641af859f062a 0x1bf437b86bb0627 0x2d9c64744198a0a))))) (q (q (q (q (w 0x2e5c37980e71312 0x23724cbc4031566 0xee41de80790452 0x323c041841b095a) (w 0x1bcc07387611312 0x1e62828ab9154a 0x23dc35983130cf5 0x231c43d87e10627)) (q (w 0x123a570c40311aa 0x1b24370864701d2 0x11dc1cc839d0d0a 0x24244a380e70142) (w 0x1f8403c847b15c2 0xf442a88c710f6 0x100c46a85f500b2 0x13443d484cb099a))) (q (q (w 0x251403b8149132e 0x229447182391076 0xc4c4a3407785be 0x133426580770126) (w 0x22942018149132e 0x238c463887b0fc2 0x20ec01e885511aa 0x1de16f89450472)) (q (w 0x179409d84e90f51 0x32546e68a71172e 0xf2426487270806 0x398c52984c101ce) (w 0x25143e080770856 0x8e441d88e31192 0xa9455f407785be 0xb7c03b848880f3)))) (q (q (q (w 0x13444cb894480ef 0x5440ac87a9114a 0x1dc09a82df11c6 0x25144cb88a48473) (w 0xb7c4718077026a 0x1b863958d0a8913 0x11dc20d838f095a 0x242423d80e708e6)) (q (w 0x21ec3f083130832 0xef4201883b118e 0x2b84484472b914a 0x1cac46e4a719076) (w 0x8e44a2813511aa 0x132c471803d10aa 0x22942448077099a 0xc4c775472b85be))) (q (q (w 0x231c43d87e10806 0x3752189c8a51076 0x1e1c20c848b01d2 0x370c538817d0806) (w 0x37cc1338ca703ce 0x1cac18988010b26 0x122426584cd0f82 0x231c43d87e1114a)) (q (w 0x1b403a805911aa 0x8e44a2883b00e6 0x238c01e885500ee 0x25d42e5431385be) (w 0xbec4e886a9020a 0x1df414684c909ca 0x1f042158c930bfe 0x1ea418b88c90e4e)))))) (q (q (q (q (q (w 0x106601e88551076 0x20021a8c3510f81 0x54c20c83511a9a 0xb7c11c89450626) (w 0x1c5211cc077026a 0xb7c03b82391592 0x8e6136816680ef 0x10dc1c184431a9d)) (q (w 0xc4e0738d8e85bf 0x4142f488ff0ab9 0xc2c19e8b0501ce 0x25143e082a30bd6) (w 0x25141328ac486a3 0xb7c647435186a2 0x106618c860285bf 0x17a4244c179119d))) (q (q (w 0xd442aec0370b72 0x1dc57880771d4a 0x1cae5678c8e86a3 0x25523bec3e50799) (w 0x90c362435186a2 0x308c5114801947e 0x29c615e8c549447 0x25122f5c5eb13c1)) (q (w 0xd443e084c10856 0x10c408e8e8293c3 0x17ae15185eb0616 0x17a4426841911ad) (w 0x13242f584198b72 0xd443e0803d13c2 0x2e2470286288bd7 0x18a6151829115e2)))) (q (q (q (w 0x250c2f489e51099 0x1f042f580770c52 0x1dc752803d06a2 0x14f402783b686a3) (w 0x17ae0d58e42809f 0x2a7c6b48a171b81 0x10cc562807302a2 0x1be443380d30a3a)) (q (w 0x1f041a882a31506 0x15744aa46298e4e 0xb8c44e455d8c52 0x1572314c5e90832) (w 0x170a2aec0771d4a 0x29ea4f0c0d101a6 0x2744073810513aa 0x12fc2ff84c909ca))) (q (q (w 0x28240dd807502a6 0x18742158c931506 0x15744f08135128a 0xd461a887c10e4e) (w 0xd461a88af100ed 0xe322aec44915b5 0xee44ad44438886 0x97410585290aca)) (q (w 0x398a2ffc0a304b6 0x2c1c17d461d820e 0xa3476d46a98d52 0x8842c08de093cb) (w 0x29ee112830e8b03 0x63a485c5d31215 0x10bc2e14a9f81c6 0x3242564c2a5157f))))) (q (q (q (q (w 0xf1425f4ae1820e 0xdd41b8847095c7 0x1cbc28c873495f7 0x146428d85a48e5f) (w 0xf140ac84c28a33 0x2c0e1d583988e6b 0x18f2571cae3151d 0x2643f5463d8416)) (q (w 0xe1c2148a8e8fd7 0xedc1028050963b 0x1d1c666881a80a3 0xe9e1d38470964b) (w 0xddc1ba80151915 0x2ce62bb80ac88e3 0x206a370c6e11865 0x208440c878f18fa))) (q (q (w 0x237c61988a6967b 0x2d261068804967f 0x12a4040c081113d 0x2d2e4d889f1167e) (w 0x21144278a8910ad 0x1f1a544c8510f26 0x39c084871d0f7e 0x2d360a484a88f8f)) (q (w 0x3022543c907150e 0x204445787791c4e 0x20642fb88ce969f 0x1b860a486e096cb) (w 0xc64585899314a1 0x22c444b88af1c4e 0x1bac3544993908e 0xda5b6c0e716cf)))) (q (q (q (w 0x19fc3aa8eeb04ea 0x2c2c0a486ed1666 0x22c444b88af1c4e 0x2b962018ae49667) (w 0x1ccc42283190101 0x3b4c42740819142 0x1aec4c48bbf108a 0x1cce28086fd0de6)) (q (w 0x140437989891da5 0x2dc45df884e96e3 0x20428086fd0d76 0x25fe04c897e8103) (w 0x30ca5b9ced31141 0x28844c483bd0fae 0x2dde04b895c8faf 0x23722f6c5ed0f61))) (q (q (w 0x38cc31c42cb8596 0x2e0e77786ec96f3 0x23ee73780ed11f5 0x2caa5c3c5171b11) (w 0xe0c277499f933e 0x2c9c2534b898702 0xef41088edb0aa2 0x154651089891232)) (q (w 0x101404c8a070a05 0x281e2fb88d68133 0x1d4c18c840512f5 0x3afa4bdc897108a) (w 0xda593c0370422 0x1bb433f8eeb04f2 0x267a5c8c1491866 0x2efc35986b51232))))))) (q (q (q (q (q (q (w 0xc64264899f8292 0x2e9622786129747 0x3bcc01b4bbb89de 0x3bc417d4bc3977e) (w 0x2f362028eba978f 0x19e420d89f11699 0xdc02f8eeb15b6 0x1d2c2fb880704f2)) (q (w 0x211c5c484c9179a 0x2e8e5d18149109a 0x25ee5d184c912f5 0x2f4e142827f02cd) (w 0x180c452897b17be 0x2e8c44b88450632 0x28c01b46038992 0x2e0e5c18c3292f7))) (q (q (w 0x24da5d1c2870e8d 0xf44a74bd7807e 0x2c84143875497cf 0x22bc61986ed0cfe) (w 0x1f225f7c1490992 0x9dc3ad80370146 0x13245f78bcd050e 0x2c523adc6030292)) (q (w 0x253a3e4c3eb07da 0x2fbe301817117ae 0x39045f9c3e5194d 0x1854227853b09de) (w 0x1d6c2c7861317be 0xa1c3ac475b97de 0x2f5c5d1cba30bee 0x1d6c0a484c9179a)))) (q (q (q (w 0x2f7c6e1475b8c06 0xfb42b0828304fa 0x3346a84bd78b1e 0x17dc4074bf7800e) (w 0x9a429d816697fb 0xfc5ef8615006e 0x225c44e8bef17fa 0x1f9a301c6030eb6)) (q (w 0x23ac5ef872d179e 0x2f343b188d70bd2 0x52445b85970992 0x187a301c603114e) (w 0x22b23adc2fb17ea 0x18a617a85e90c52 0x83c5f7c6f51565 0x18a445a88e310aa))) (q (q (w 0xaa2314c6030992 0x2f343ac4bf5885e 0x318c2aa4bfd8342 0x22b401f803717fa) (w 0x6845e6876097ff 0x9bc1348cf69807 0xfc01b8c0318c6 0x2ffc2f488b51192)) (q (w 0x18a4279894f0292 0x2d92314c34b0992 0x21946194c03877a 0x106c54248658ada) (w 0x30364c78ece9813 0x6c2de4c138cf2 0x1c2c37685070c9e 0x6e0a483bd1866))))) (q (q (q (q (w 0x1852283c0ed1cc9 0x1d1a385ca5f0a86 0x33245fe8bcd0bee 0x1c2a5fec1a10292) (w 0x18a631486031712 0xda385caeb1615 0x302456d4aeb8f2e 0x229c2648b89116e)) (q (w 0x3026301862911ca 0xdc20d87971aa1 0x3bac5a686130b6a 0x26244758821168e) (w 0x17dc07388df0cfe 0xef437e86f30bd2 0x1c2c2818b970772 0x2e2445b84030292))) (q (q (w 0x132446b8c090c6e 0x18a430188e5114e 0x18a66a680368c07 0x264a496c92d1191) (w 0x83c56640818102 0x22c24c9c855116a 0x8b42b247738ee6 0x19417a8418959b)) (q (w 0x193c4f244199326 0x171437e80370b7a 0x264e5bd85011d4a 0xa34253898d1db5) (w 0x17142dd85bd0836 0xef42a887310c3e 0x2de442388af0632 0x1546264847b0e66)))) (q (q (q (w 0x225c44f83191325 0x1c9c0408551108a 0x1546301847b0992 0x225c4238319133d) (w 0x11ec59d47338992 0x3bac314498d8992 0x1bf433f898d108a 0x13242a887330a02)) (q (w 0x7ea2a8c60308f6 0x1d6c18883650342 0x19fc32787310e4e 0x52458586ed1312) (w 0x225c45783bd0992 0x2f9c2a841fb89e6 0x264e7188e528e67 0x2d942b687d714a1))) (q (q (w 0x13fc37986f51362 0xda3ebcccf0806 0x267e2648ea50556 0x2796134826f05f1) (w 0x28641378a550479 0x279420184ff0dee 0x18e406c826915f2 0x1f5c01f80370992)) (q (w 0x7ec23d84c9133e 0x17dc01f80c6847b 0x31e752889d006e 0x31c4cfcae51141) (w 0x227c28086fd0cfe 0x13240fd8733047a 0x1544301847b05ea 0x7ee20188a0818f)))))) (q (q (q (q (q (w 0x68411ec47d0ea9 0x3904140823c8e67 0x22c43998c63145a 0x31c44b88ad15e2) (w 0x18a211ec55109e6 0x1543a34629807e 0x32c407380ed08f2 0x2ab44cb805b0836)) (q (w 0x5245fe8403154a 0xfac5788ccf01f2 0x132423d849907de 0x2f9c11e862900a6) (w 0x180c22484f309de 0x370a02ac551018e 0x31e753826904de 0x6406384190695))) (q (q (w 0x11ec26484a11622 0x1545c4846109e6 0x16ea063c6030892 0x8f62d287270c1a) (w 0x2a5220ccb7311b1 0x267c44f4551877a 0xda399c4c9112e 0x2b2457c805f19e6)) (q (w 0x2ccc39387d705b2 0x2041ac84690e66 0x112427783ed047a 0x18dc2308a0911e6) (w 0x15406384c908f6 0x52442240818c06 0x1aec3278bbf05fe 0xa6c66485010dfa)))) (q (q (q (w 0x14ec2df8f5b051a 0x13242d28ca70c1a 0x82c50488f308f6 0x366211ec6370aca) (w 0x2044399c2d91a62 0x1de418c814911f6 0x201a3ebc897108e 0x5242fb82ff160e)) (q (w 0x1bf4422884d0c9e 0x8f43eb8501131a 0x1264234847b0992 0x15941058561018e) (w 0x11845048bdd0102 0x13bc1f686371712 0x8f6301844900aa 0x14043ebceeb112d))) (q (q (w 0x96c34b867d12ea 0x132413b80370146 0x9d43a348fb88f6 0x3bac55280ed006e) (w 0x1bf433f814900b6 0x3e4201805309fe 0x23ec3998cc9199e 0x15842b2820b047a)) (q (w 0xfb406384990102 0x28245c484ef17ba 0x15431b846108d2 0x180c224847b0992) (w 0x2065558b0a80ab 0x2cfa063c0550735 0x1bcc4c488a70292 0x8f6264847b0a02))))) (q (q (q (q (w 0x1cf41388cff0fcd 0xdc20d859303d6 0x2d3404980050ec6 0x5244cb8b211dd6) (w 0x229c57888e51246 0x1bcc4c486fd0cfe 0xbd42fb88210a02 0x8f446b847b0992)) (q (w 0x15430188b7018e 0xe9410e8f5a91f7 0x159439e8eeb006e 0x23ec31b846108d2) (w 0x8f446b85f71042 0x31c28086fd0cfe 0x22dc453847b0992 0x1544668b8917ba))) (q (q (w 0x180c22484ef07da 0xc5c2f487a880ab 0xbd435480c793fe 0x180e073823d929e) (w 0x12a454388cd8dd6 0x30cc46687be91f7 0x322c06685c2919b 0x5245c1498d88e6)) (q (w 0x132475280370596 0x23bc46849978696 0xe3c47885e9115a 0x39c37484770dae) (w 0x5241de87bf1866 0xd2c4cb84c90596 0x178446682ca91e3 0x11d2466c4c90292)))) (q (q (q (w 0x140420d86fd0a66 0x326a299c149155a 0x1464136800f0012 0x24c1d2847f0c6e) (w 0x19fc7758947006e 0x39c37683fd0806 0xef43df8c330e16 0xb2c5b78ac90292)) (q (w 0x13240b88727129e 0x23c61a588f100aa 0x106c23b80e7150d 0x31e17a80c6932f) (w 0x17824cfc38116a5 0x106c1a5814911f6 0x23ee264899f15b6 0x163c5ca8b69132d))) (q (q (w 0x42436749978aee 0xd444cb88a48d9f 0x24b459486cf00ee 0x15426488fb129e) (w 0x299a47dc17111e2 0x242c2818311051a 0x2c5427883fd16ba 0x267c26485770f92)) (q (w 0x4144ba823c9217 0x30e4468877f1566 0x8f6063894f0bd2 0x2acc5cb89750c05) (w 0x242c11e88e30806 0x13243a185e11c3a 0x8a401b423d80aa 0xee434a85650bfe))))))))) (q (q (q (q (q (q (q (q (w 0x241c54d88ff0cf6 0x253c0738105101a 0xc445b345ff8292 0x11d420d8b1b169a) (w 0x2da405685330bfe 0x17fe0a4894f0aee 0x4145cb811b0a65 0x46e0a480e708de)) (q (w 0x18bc10e85d51b85 0x370a237c0ad0aca 0x18942dd85bf0536 0xe94237c46f0afe) (w 0x2d3418880370836 0x19fc4c486a91dd6 0x1bf437989750772 0x11fc2018ab30e16))) (q (q (w 0x253c0a485ff0236 0x2e1c275838d0992 0x23ec11e84ed0c6e 0xd2c02a88f102e2) (w 0x22bc00d889689d7 0x1544df84ea8037 0x14ce076866c89d7 0x15122ffcbe709d5)) (q (w 0x267c312811d16ba 0x180c01f801a8c07 0x18dc2648277006e 0x340200dc0550e86) (w 0x15dc58a84f1050e 0x1543a1801b0f92 0x268c16c401b933e 0x180e082817d074a)))) (q (q (q (w 0x1c3cb829b19e5 0x12a420d84750732 0x172c08d86f31312 0x1d0c264860302e2) (w 0x13ac4a7801b133e 0x6e2ff814900aa 0xdc08dc05f02e1 0x13ac4a783590036)) (q (w 0x46a00dc34b0bfe 0x253c13b803706b2 0xb2a08dc5ff09d6 0x2ffa3e4c1491866) (w 0x23c645a81490bd2 0x2f344d748fb8992 0x9d447d814917fe 0x17c47848fb8992))) (q (q (w 0xd6426488fb006e 0x17fc275894f0036 0x1b342f4839491e3 0x5140a080eb0c7e) (w 0x25c590819b07f2 0x9d433f89e90ea6 0xe7401b86fd0de6 0x2ca401f840309fe)) (q (w 0x225c45086910eee 0x21743e2889b114a 0xd1c54b811b11e2 0x11542ff894f0036) (w 0x26fc02a84eb0992 0x1324155401b80aa 0x5c4752803708f6 0x1ea208dc34b0036))))) (q (q (q (q (w 0x35bc1ad859f0c0e 0x1bf437b86bb1432 0x11fc063840309fe 0x11ec26481710bc2) (w 0x124a155c01b0236 0x26245a6435b925a 0x13fc4e886f30836 0x11fc03b84030212)) (q (w 0x13242508385129e 0x5c41ad844908f6 0xaac276811b0036 0x5c208dc34b00aa) (w 0x8f61a588cd047a 0x140437989890f91 0x132400d817108f6 0xe94188846e8557))) (q (q (w 0x3bac1dc86a9006e 0xaac4a780810292 0x140437e89750cfe 0x18dc23d84c902e2) (w 0x15411e84ed08d2 0xd2c00d811b08c2 0x64301894e8237 0x13c4250838917ce)) (q (w 0x46c00d8449133e 0x17c47d8036847b 0x5c411e8be7129e 0x46e1a5811b06b2) (w 0x1c9c5b286dd0b75 0x2bc59684a8847b 0x262437e864f0292 0x118421f40af8de6)))) (q (q (q (w 0x4fc18d85488557 0xc442e6879d108e 0xc6c05785008637 0x2be18885cd08f6) (w 0x2be0578e0f0ff9 0xc4423d8a691089 0x112465180af112e 0x46c26480550b9a)) (q (w 0x14ac5fd431b8036 0xc6c70788a11c4a 0x132465180af112e 0x46c02a85cd0892) (w 0x29a442540af8036 0x22ac4dd8311068e 0x46c24a80af1652 0x132402a801b08f6))) (q (q (w 0xdf41bf84ee8037 0x11d423d808080ab 0x441b883750f8e 0x21c41de8863002a) (w 0x2c3431b856110be 0x16ec02a86250b9a 0xdc41bf837308e2 0x6c1bb837b06ea)) (q (w 0x2e3a00dc4c905ea 0x253c057c6f90546 0xc6e00d85b88237 0x253a1adcd7305b1) (w 0x2e9c29a437192fa 0x10fe415883d0f22 0x262237c98506bd 0xdc3a4882d077a)))))) (q (q (q (q (q (w 0x8640fb44a1906a 0x1f3460044eb853a 0xc34275830a8a6b 0x9fc1428cf489d7) (w 0x11dc20d8b408bff 0x5340dc460388e6 0x181e6f287ef00e6 0x16445c483ed0a89)) (q (w 0x1f8c277838907d6 0x46c2dc463f8e4e 0x1c9c3f1801b0c7e 0x9e458c87488c7f) (w 0x132441a83bd105a 0x2a464d46cd8036 0x9e40048013001e 0x13bc1c4827304da))) (q (q (w 0x1f8c2c886cd18d6 0x17fa366c63f0e4e 0x1284106880515f2 0x18fc393801b0992) (w 0x2454301420d8d9a 0x2b9c05186ed08f6 0x25743a344a1894e 0x1bf47a5867f0146)) (q (w 0x11ec24c850101f2 0x128420d8adb0b86 0x1c9c5b283bd0132 0x91204cc0371992) (w 0x3d2c0fb80e30356 0x1e2c09a8901054e 0x14ec6638b650146 0x26431b80190b16)))) (q (q (q (w 0xe245c48c6b0992 0x18fc10684ef07d6 0xdc39387e309e6 0x2f3c3fd40998d9a) (w 0x12861518a8306b6 0x18fc366820d0132 0x14ec11c40998e4e 0xfb41f585910b4a)) (q (w 0x17dc250880e841b 0xd2c63584ef041a 0x1f8c04c882b113a 0xc6a04cc01b0e4e) (w 0x83604c827706e2 0xdc416803f1691 0x13bc1c48c2a8473 0x1f8c11c833118d6))) (q (q (w 0x6c13b820d0e4e 0x6f204cc09909e6 0x11b40e2420d829a 0xdc620188d88473) (w 0xc22250cc1d0e19 0x14d44a9814d0372 0x54410645358f9a 0xfe41de8370841b)) (q (w 0x1dcc45b437187f6 0x11be2378a508b17 0x1d541de8cd112fd 0x338a31fc8af1162) (w 0x26dc3bc86cd8146 0x8236ec8471022 0x1444159823f059a 0x2fec7a489c106be))))) (q (q (q (q (w 0xb447254021835e 0x19fc4f4825f1ad6 0x140c37e86f31356 0x82c31f42cd8146) (w 0xcc40ba81a1061a 0xb32168c33106ca 0x6841868a590416 0xd9419884c902ea)) (q (w 0x5d601b833105a2 0x16e429a8de7129d 0x253a166c01b09e6 0x1c9c08e82d18df2) (w 0x18fc166811a8c7f 0x6c39387e30b72 0x23bc29285508237 0x2acc37989e91442))) (q (q (w 0x20dc41a83bd0992 0xb36419882d107a 0x184a31fc2250371 0x1dce56d870d8b6e) (w 0x4d4398863d0619 0x15b41de88650c36 0x33243798cd88c7b 0x8f623d823d1312)) (q (w 0x25d4559835f108d 0x1cec39c83110d76 0x8f42e2861b0c7a 0x2d946728ccf0ada) (w 0x129c5268cce847b 0x106c6648b65077a 0xb345c4823d15b6 0x8f626480990036)))) (q (q (q (w 0x106c2e18a5f03ed 0x18f418883390ca2 0x2d943938c6b199e 0x154a3e3c6130b8a) (w 0xc444fc8847136e 0x16ec66785c50c7a 0x1f1c23d846116ca 0x13bc1c4823d19ca)) (q (w 0x6c16687270fc6 0x132427980990236 0x154e2308612847b 0x181c0bd863f061d) (w 0x2b245a182a30f2e 0x11b4582463d8e4e 0x8f4541863d0f2f 0x6c2798099059a))) (q (q (w 0x33bc29a423d8e4e 0x37040ba463d8662 0x13bc1c4823d0c7a 0x13cc00d82cd18d6) (w 0x46c39387e30132 0x13244e088968237 0x227c45088a70ada 0x274a04cc0990236)) (q (w 0x253a08dc3ed07ca 0x13bc222844f1d06 0x5d618d80990236 0x157211ecaf10131) (w 0x157c6b442cd888a 0x1576185830f066a 0x18f640d8ab31021 0x1f1e1c4838b09dd))))))) (q (q (q (q (q (q (w 0x1594115880d1609 0x157c0bd8de48f93 0xfb41f287c90aba 0x13cc16684ef015e) (w 0x2be15180991712 0x5ee222844f1d05 0x2e3c7418797015d 0x2ca057c2a302f6)) (q (w 0x2bc4a744458662 0x2d22057c31b02ea 0x26c43ea41758036 0x84456444f93e2) (w 0x18f466785f713be 0x113c35a86930dea 0x365c0f98cc719ca 0x16cc2b3820b0442))) (q (q (w 0x1dcc20d85c50ba2 0x3a22010cadb0c26 0x3d244e082b505da 0x201c35d89b10c76) (w 0xdac1df87af1026 0x1bf437a80eb01d2 0x140473289cb0a0e 0x1b746728ccf01f2)) (q (w 0x1324010847b0932 0x16cc3094021806e 0x2bc401042b595b6 0xf941f687c7015e) (w 0xb3427781750236 0x2562010c0991712 0x297c00443bf826a 0x174418481b90442)))) (q (q (q (w 0x2b6c3098773085e 0xc32227c331173e 0xfe409a85290592 0x26ac33f89e90332) (w 0x141c37e86f3102e 0x100c07c84ff0146 0xb261988ccf1992 0x2bc401b844f08f6)) (q (w 0x846a6817515a6 0x2e2405784f30992 0x2e92010c7c70132 0x46c227c4ef176a) (w 0xa74487455d8f8e 0x28c6e18959066a 0x82c1f585a50a76 0xf942b08565188a))) (q (q (w 0x157e5d284ef07da 0x1142b282851b2d 0x118462283ed0f7a 0x18dc5ee8bb511e6) (w 0x13cc2ae80370abe 0x18dc5a487c71712 0x6c04c80af0042 0x113e3e3844e808b)) (q (w 0x333c6648a5d17f5 0xdac3d78f0e8abb 0x7cc289856f12b2 0x272c28382e901d6) (w 0x39944e08f490146 0x333c3de80f91b2e 0x11ec23086dd19ca 0xdc1058cc70aba))))) (q (q (q (q (w 0x46c62285650032 0x11422783ed07ca 0x2bc00d84c91692 0x8431b87c70132) (w 0x2eec1f28bd6808b 0x1ef41418f5a8abb 0x15745da846107da 0x370a2aec7c704fa)) (q (w 0x11ec30985d114be 0x158462280370592 0x113c1f683e50236 0x1140ba8ad30aba) (w 0x13cc26480210c6e 0x2fca010c099015e 0x33d45dd80458b1e 0xb2600d8bdf179e))) (q (q (w 0x1cf42b0853b1b85 0x11841f680450b4a 0xb245ee8bb511e6 0x2e24057858f047a) (w 0x11601087c70132 0x82c12d89c71565 0x132415a85670146 0x8f641b8d4d006e)) (q (w 0xba4291868d00b9 0x2fec4d5856f05da 0x1db437e89c11e92 0x8f423d849909fe) (w 0x151c2648d4d006e 0x208c419882f0f66 0xb7202ec8370806 0x8a440687371b42)))) (q (q (q (w 0x1bf44d58601006e 0x15842b2820b1566 0xfb41f2805d0c6e 0x20b40228837089e) (w 0x2bc00d84c9107a 0x11601080991712 0x5ec277811b1b81 0x8404c804500bb)) (q (w 0x1ccc114880c808b 0xfb41f285610aca 0xdc2c98277089e 0x111211ec82d007e) (w 0x11439b823d0546 0x13cc00d80af0042 0x17402980218132 0x8404c801b1056))) (q (q (w 0x1e4c220884e8043 0xf941f68560808b 0x1d5202ecb6b09e2 0x1e7445788b1153a) (w 0x3a943fe4099912e 0x2e92057c021129e 0x14ec712423d8892 0x2d0c39389e303ee)) (q (w 0x8f465183370676 0x253c2e68175142a 0x1212057c0af0042 0xaac309423d9b86) (w 0x844a780af0b9a 0x163c29d85a4815f 0xfac6e187fd0557 0x13c431583370676)))))) (q (q (q (q (q (w 0x5d44cf82cd1946 0x253c0578c670b9a 0x11844b342b58042 0x159418086130593) (w 0x328c278862b07ca 0x184a222c6370b9a 0x2bc15a84450892 0x844a785cd02ea)) (q (w 0xcf44dd8e3a815f 0x840ba894f015e 0x1fbc0398de4815f 0x4743f7815d02eb) (w 0xc6c3938ac90df2 0x379c303411d815e 0xc6c08e82b5867a 0x25aa08ec0af0042))) (q (q (w 0x5d405184458622 0x42403b8ac5108e 0xdc4828b0501ce 0xa8c278811b1b72) (w 0xc6c08e8af102f6 0x2bc18d82b5015e 0xf943e4411b8042 0x5ec02e84f107da)) (q (w 0x17631b8021015e 0x47418d811b056a 0x126a08dc0af0042 0x38bc113863915e2) (w 0x424443417b8546 0x1e7c0bd805d0c0e 0x46c18d8333023a 0x2b9a02ec0af0042)))) (q (q (q (w 0x1c9c2dd841b1dd2 0x20d41de85cd0992 0x8402e882d1056 0x3c84309411b8036) (w 0x267c1668ca30622 0x208c2e684c9105a 0x476010805d0036 0x2ed45398bdf19e9)) (q (w 0x1734276812b1652 0x1cf41a6412b9062 0x2f742308ca3143e 0x18dc4cf86130892) (w 0x20c408d812b023a 0x1742e680af0036 0xd6c4df411b8042 0x4762e682a31d06))) (q (q (w 0xd1401b826f19e9 0xfb468f803f0682 0x46c3098bb5105a 0x1742e6811d1062) (w 0x8600d8021015e 0x4400a8a830bd9 0x21f41bb83750016 0x209c02a85bb0b9a)) (q (w 0x6c010837706ea 0x861d28de88037 0x227202ac2490d11 0x22ca02ec7a1178a) (w 0x2382057c8a31006 0x22cc2688ab304f2 0x2c84051875f006e 0x262433f86f318ee))))) (q (q (q (q (w 0x228c09e80af0dda 0x46e1bb87b6815f 0x2bbc2e68583071a 0xa6c07a411d9342) (w 0x5ee1ad85c08257 0x20ca15ace591009 0x1e4218dc7a1063e 0xd3641588350882)) (q (w 0x22320b0c161149d 0x39221adc3bd0e4a 0x184a220c197120e 0x25c0cd444f9a8e) (w 0x167411f86a4890b 0x764505449b8b3e 0x13c633f848489df 0x184a2aec9d907f1))) (q (q (w 0x25c4b5455f8586 0x121c24586c88acf 0x170635d8e6e8adf 0x184a2f6c0e70909) (w 0x17b416e46079a8a 0x1a6439081d90cfe 0x66a2f6c0a3199a 0x23dc4f4855d8aba)) (q (w 0x1a3622386128c57 0x185234cc2991bf1 0x42449746b5876a 0x10e422b84228dbb) (w 0x140c1ef859c8847 0x115e20486f30e2e 0x66401180bf01f5 0x28c07dc19b04ba)))) (q (q (q (w 0xde422b88f71226 0x123c36f86e30cca 0x38d443b88c30222 0x19962fe88b31c6e) (w 0x70c11f8a5d0b35 0xd7c36182e905da 0x1acc38b845706c2 0x214c3ee88771186)) (q (w 0x22cc71b881d007e 0x7e42048a1a8d87 0xd8438089b90d6e 0x3ac08b80610c76) (w 0x9740cc825b01d2 0x23dc48980a30336 0x17f433287850d86 0x11ec3ee88771186))) (q (q (w 0x38dc40e803f10a6 0x292c47341f99166 0x207401f885303f2 0x1a7a0fcc8b31c6e) (w 0xfec07d862b07aa 0x244c4f4838f0146 0x64359847711ee 0x18243c28361020a)) (q (w 0x21dc46188e7091a 0x95471a889108f6 0x38dc40e803f10a6 0x3cd41bc40fb9166) (w 0x11cc29c86e3088e 0x644b2848f0c26 0x17f423d8111020a 0x184c29c8ac287ab)))))))) (q (q (q (q (q (q (w 0x28c1fc46098c2a 0x176411a8cec8c57 0x29bc309864911d2 0xd841af82e905da) (w 0x382332c7dd1186 0x238407d847b179e 0x38d4448825503f2 0x1e3234fce37103a)) (q (w 0x199436483d30c12 0x28c0cd88f70d66 0x21dc4618879118a 0x2f3c459803f10a6) (w 0x18543c28e37103a 0xf5423d869f01ce 0x9540fc88e101f6 0x38dc40e8e351122))) (q (q (w 0x231443c88c310ee 0x20e409a82008d3f 0x251c0cc825b0f4e 0x231447b891318ee) (w 0x140a100ce37103a 0x1b24361c3ff099a 0x80435986f30cca 0x1a7c27c88a30146)) (q (w 0x3ec5e783d50f0a 0xfc42981f911c2 0x230c43c88c504aa 0x22cc71b881d10ee) (w 0x3ee71a889108f6 0x1b243718665091d 0x11ec43b88c306f2 0x9b414441f98bfa)))) (q (q (q (w 0x7e41e9838d1792 0x21e446286150a72 0x7e671b881d08f6 0x26e43718c3d0c75) (w 0x228c361814706f2 0x66405f8ea509f2 0x1ae447b89750336 0x21dc46181f90d66)) (q (w 0x38d444888b30fba 0x7e62fe80fb006e 0x214a100cdb90349 0x3ec01b81f904ee) (w 0xbb453741f98f82 0x115c6be859c86f3 0x23dc17482ed1432 0x66c486896b0cf6))) (q (q (w 0xaf41348cec87a7 0x22cc01f803705b2 0x66a1eace37103a 0x22cc1ea80e7182a) (w 0x214c30a852b0c26 0x250427886fc891f 0x214c01f803719d6 0x11ec4598e37103a)) (q (w 0x150c30883d501ce 0x214c2cb8231092a 0xdc0838cf089e3 0x38dc40e88b3007e) (w 0xb740f383d48ccb 0x2074459803f006e 0xf5630986651c6e 0x7346758097091d))))) (q (q (q (q (w 0x22cc01f803707aa 0x8c471b881d10a6 0xf5413784f087ab 0x2074429803f006e) (w 0xf563e088b31c6e 0xdc1ea827711c1 0x38dc40e8853007e 0x121c0fc43d59166)) (q (w 0x1bcc1fc85050722 0x1e1433d88f70dae 0x207407381050336 0x8c446988b31c6e) (w 0xe464ba86a883f3 0x346a247c1070d95 0xaf43f944f18bb2 0x1a7e4fa8ce68ccb))) (q (q (w 0x8c4247c109091d 0x10236fce37103a 0x70c3228657017a 0xbb4050823f0a5e) (w 0x12142ce859f0566 0x28641af83610336 0x1bdc35d867f0cd2 0x100c55c85050dfa)) (q (w 0x20c2af818e8083 0xc440b481350f4e 0x19fc676835f032e 0x1c84264826b0d76) (w 0x25c2cf8bfb0ebe 0x18541e9852b040e 0x10423d84870916 0x1f7443b88c30806)))) (q (q (q (w 0x1e1402c88b307aa 0x39c36f8231020a 0x1064698e37103a 0x1d7c41f809703f1) (w 0x104470827904e6 0x2ca40c840419166 0x2efc50088e9010e 0xf5443c88c506be)) (q (w 0x20fc28240bd9072 0x6ac05e86b912ea 0x184c23d8499176a 0xae415d86cb0a72) (w 0x371434c8da5057a 0x231413c826d19da 0x22cc1ea835910f2 0xb740f581e705b2))) (q (q (w 0x38dc40e80410462 0xb6433282dc817b 0x2f471b881d0082 0x236c05787a683f3) (w 0x27ec51d815902a2 0x231400682ad0e7e 0x7e4286826305b2 0x10405e82dd03ce)) (q (w 0x2ca2057ce37103a 0x23a424c812f0d6a 0x61c5df818f0356 0x34406488391402) (w 0xd7c05781b704ca 0x92c3af840f15d2 0x7e4676826b0492 0x7ac11880bd11c2)))))) (q (q (q (w 0x10416e82d903ce 0xd644598879118a 0x10671b881d07aa 0x191a057ccab0a85) (w 0x18c32340bd81d2 0x18e28183f71d1e 0x377a0c3c4f915c1 0x39c48641f982aa)) (q (w 0x1043e043d387aa 0x157e763819a8083 0x3ea32bce351121 0x1ffc459848b090e) (w 0x28c3ff40fb8082 0x182447046658082 0x130c23283c513b6 0x23a427c815315a2))) (q (w 0x135c26a88a30f4e 0x1ffc43c88c50996 0x207432b848f0082 0x140426487c11c6e) (w 0x19940cd88f70de6 0x247c8b301ce 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(12,14966702233),(13,133605495619799),(14,786519),(15,309515236545801054768156917789),(16,8412557571358933221526),(18,563003285842878523),(20,9150639005139001606187),(24,3825655855),(27,1425454),(30,136354341593271),(31,106115153797167),(32,16241778802),(33,1139543212648267957),(34,70729244699792236700237838),(37,4362526767),(38,138552827887740),(39,40047374898444427758836872034806734993),(40,574469467897426504578755592326),(41,14631223386),(42,8228090126223656927371),(45,4612122917624391098390),(46,8043483036509952286734),(47,1004403328727646255),(49,32156760415885819592554069688405928398093610500102),(50,991328),(55,119859250946183),(56,122609976393818),(59,9150666046528579223649),(60,1094498968963309715),(61,9335147007963584495797),(62,9335174031210079281335),(64,3579082731499056349243),(71,873798942822842502),(72,8043627195683594010770),(76,8855491117550627061856),(77,14942159963120948363279),(82,9335174031759029797016),(83,8670811983992216232071),(85,11678122127),(86,8781713157805590659276),(87,8855486616153982566550),(88,1414199006430904349),(89,7158183480145871257746),(93,436899747497435195),(94,123615100178949695544049670),(99,1116978473857425467),(107,1032498818955813392054854328346),(108,16040878255),(109,981886983817895994),(110,9335147005211651268781),(111,16644980856),(112,67103352950426298599407766),(120,1292591920887226382),(121,35738154647566),(122,810746350761476216),(123,14362574876),(124,12215058456),(125,133048558100505),(135,10588723865274370416666),(138,15975281232181450645518),(141,16376553667),(142,76473745663681218024734920),(143,873791246241448070),(145,4612231007314721120316),(148,1982585),(149,8965941876972485673080),(155,166029410197518),(156,837769592356388891),(175,119859250954395),(176,999919526887243932),(178,138555177189545),(179,981883686357368922),(181,193528878342224),(182,1135012671898681500),(184,2031712),(185,12885426231),(186,1094478076094898315),(187,9335174016363987919017),(188,58829979476015),(189,73753441132045579616444594),(190,1094492919233421465),(193,8929061901823508857000),(194,121508719665298),(195,986406528176251014),(196,41875144472763757057525538908229812372),(202,139104932774081),(214,8670987650769452613770),(217,11289920813158069854226),(218,194621209362531),(219,873790146729820294),(220,873792345753075846),(221,873796743799586950),(222,124804368777350),(225,14905419600110310195234),(226,1094477526070509718),(227,873793445264703622),(228,9150422813660022513722),(235,107214464712872),(237,71032620132100024831377546),(238,2089335797133173826439968242941962),(239,14020088509750865256508),(241,76171514087164425658622131),(242,9335169511665318731944),(246,100067236446375),(247,95668787273862),(248,100066833784966),(251,1026919683100868776),(252,68916852234211894783967389),(253,1080983763846643793),(256,7932924208294256672912),(262,1022419930287661190),(263,126039482375448200147902523),(265,163425616307353245215308726278),(266,777516413555760094553181634604),(267,106394770402113081545195617),(273,10201489432),(278,837765199746654346),(279,139104395731126),(280,1982678),(281,1053944578930204810),(284,73450471757835527735664806),(286,76473745663674068514472104),(290,6899861494274374975636),(295,71335294344913888814252206),(297,138554573168781),(299,1360178899841269774),(306,118210050842771),(324,1026921332435419304),(325,37783101309056311880015901),(328,1094477526070542490),(329,68915708536079325127344296),(330,7383693401798483610300883088785451),(335,1099011913835520147),(340,837769598330101906),(341,9187564045975697359017),(342,1089973376486105234),(343,76472675504756586365779985),(344,36272091640008663909163026),(346,6863008534124682493999),(347,517249969341432039186687935647780430217282),(351,9298280515572386455735),(356,76473745663671322218782898),(357,16644915306),(358,8191349782456485609666),(360,1117026864315777211),(362,100616455241779),(367,73148203422956718444920966),(368,7017998479299053705291418459914246),(369,1134963187700703323),(371,16644177936),(373,1288149350664855574),(377,1089970077414260857),(379,28723126332),(380,1080962878159519856),(386,1049458024551973016),(393,999917323769503767),(397,837755300987322429),(400,117660295028915),(402,1135026965348057115),(415,1089973376687399081),(417,16912449657),(421,16644784218),(422,70730204065627242857185294),(424,9150584960291521372257),(425,8966117539901095993498),(426,98968060395688),(429,100953939977868385563795470),(440,100954161428872561898864654),(444,1012672734756945604285812719641),(456,13024225557238151340058),(457,119852807938119),(458,12027736550504451858438),(460,13423403142),(461,16913465468),(463,74961592138866218084008086),(466,100617059377302),(467,8191327264458147504329),(468,13578307902655091572750),(471,9335115454173991379099),(472,9298212975316300472413),(477,517249969260297448407461202620828797698114),(479,85215305613326),(480,12175328519691929477130),(485,9298212957725321977899),(486,119860459298954),(487,8634076146023963771018),(488,128657491845258),(489,1089954130602426382),(490,16241279040),(493,9298276008122253246514),(496,76472970675220451356410024),(499,1071985919098724522),(517,133053390200890),(520,9003105606937009897652),(523,16107839632),(524,104580938887782971285930043),(526,1085496715900305582),(527,9150674997646566547539),(529,34458075608697675058839570),(537,981902380739747986),(538,3947995077380172619790),(539,1089990970819895442),(543,623987673119892091971343695919),(544,1288131758479073302),(545,8412692694742863511746),(546,103908211081230),(551,9187451442237829210262),(552,53332153073678),(555,226506979418189),(556,1360145915297783846),(561,626472924476817990714052501698),(567,4612194984015327404092),(568,133603750527158),(574,508963388849086481),(575,16644964464),(577,136353804386393),(578,19193315345),(580,1053898394005102639),(583,1089954130602688597),(585,8412692696941886718105),(587,23689961532),(589,61146921975063847792725458119500824610),(592,199568944537692),(601,12885844032),(602,896339318646545811890508259356),(606,12987624804171660402780),(610,131953543463056),(617,999917324843294803),(621,1139547611231813799),(623,2515266406971510306941989988876316),(624,9335079443522806939842),(629,73450656103665879947215002),(631,91812375216142),(632,76473745650166568704188588),(633,138553297944732),(634,508966138500882524),(643,4169401060403439853593),(644,1094495120471548039),(645,1022419931495751815),(646,1982691),(647,9298275989428407902297),(650,297140974714950986839901093940),(652,132507124932816),(665,2029353540382831616014),(666,73449401725068867697614982),(667,13282196222757367775272),(672,136355549880488),(673,131957033337000),(674,74962293218737005824442568),(676,27649384508),(677,13577366650333239771233),(678,13355929156955920621615),(680,13356005721448725102683),(681,1121530462600880339),(682,106114953109606),(685,15906463915),(686,100955858475349576912601102),(687,25841342005262),(691,35738154614801),(695,123314123386405014953541657),(696,277331515939597768003812868140),(697,307042076882487431396084695084),(698,14027382918),(704,8929282590301354418349),(708,1080994218401956012),(709,1135039063197065312),(710,1135039063399170220),(716,508966138500882520),(724,103366643605651),(728,4612203982417885093917),(732,16644522042),(736,1950094376806309913),(739,122407096840666035289022479),(740,109413085282471),(741,12987624852550708895836),(750,76473598022154291630325941),(751,9150688575525389566132),(752,16644571200),(753,130306959876193),(754,1135043461982617780),(757,4462635250374772020399927075176592),(758,6752017294915562496017),(765,15053083658781287170102),(767,1085469776858456122),(768,20267261994),(769,549710667369743574253500448782),(770,544997683829014593),(771,1121515066753458342),(773,136351656935452),(782,73450656243292862095245459),(785,8458074324795364698291946002014234),(788,1058467971176259681),(789,183623811121199),(794,1139544860908814445),(797,14351864145614343323654),(798,1585399022444314678),(799,7158178969948368552070),(800,1825580289944514897476308764278790),(801,14631485530),(802,14942159955973048975366),(803,15089733908562725388294),(804,15089887040847405711394),(805,3023169),(806,8781708649255677567146),(807,3547451),(808,37783101309053563839332412),(809,75264229480686291741327529),(810,76473745596113478644940969),(811,16242098290),(812,1950159254032080910),(813,8043645193034236928064),(814,3318029),(815,16913186940),(816,1121529364297031849),(817,684603224963620951),(818,16241278991),(819,76473745663672971284521112),(821,136905507012789),(822,211692274780913678),(824,12282380462),(825,131957033476264),(826,3547421),(827,3023135),(830,3514655),(831,3547423),(832,2515266397298923014271456770277404),(833,122609975738458),(834,14499591248083033849922),(835,2434136767347830231678982132613144),(836,8228094636420488282251),(837,19194372122),(838,136903694917843),(840,9150589446846235230297),(842,3481903),(844,118209782390931),(846,16711983320),(847,1292595221972467726),(848,16644751456),(849,436897547735842830),(850,297137347494716228791800496162),(852,15791237168294584082458),(853,68916963058801972490772634),(854,8043694750228364476572),(855,3350845),(856,80273610948675),(861,3547457),(862,3187015),(863,1139547611030003880),(864,14647165200672710262850),(865,193520556793933),(866,76473450479738993033724076),(867,80273610948710),(868,15052993570294320398402),(870,292764765796032537),(871,8191327264457543311495),(873,508966136890081294),(875,3481935),(876,103916131229862),(878,118209782341767),(880,3948017612972710477883),(882,131957033336999),(883,14020647011082119643196),(885,3514715),(887,1085496717980950733),(888,1080944184179867760),(892,1099011914909311159),(893,1121529913449144499),(898,8154375214670621786268),(899,106115422855328),(900,3984978645767281827854),(901,3579082731498519478331),(902,1121529912375271603),(905,9298280542513843830951),(906,1116972981198831736),(909,1139544862318485724),(910,1053922586415644778),(913,626472924476876542457144828104),(915,1917155),(916,1089975026156232870),(917,8191322743262307049606),(918,1135002223584968816),(919,623996742093050394454129213640),(922,8191345281055344517259),(923,133605092679827),(926,1121529911972389045),(927,9298280542513843822759),(929,139103590629532),(930,2974049),(935,37783211994004011390222362),(939,68915671624571831195074727),(941,7708093149182888012823166202634266),(946,1067478468093370536),(947,3579078226249758760989),(948,684627416971264024),(952,131957436268591),(957,1117010368285564975),(958,121510666264714),(965,481935743770640398),(966,8597182656227613229250),(971,8966122040751407194295),(982,1080994214375129232),(984,819735405792378934),(986,837749804301860922),(988,864771402066083904),(989,1558304301049856026),(990,1121529911972421813),(991,481935743770910742),(992,2031858),(993,963869287847886934),(997,80273610948704),(998,846779546028187787),(999,8633923006042299809964),(1000,9335133496615148036270),(1003,1288149346638323759),(1004,9150454351506026242168),(1005,508966136890007612),(1007,23286988814),(1009,133605831188693),(1011,1135006073687965820),(1013,4612194984013112664081),(1015,1094478076094898330),(1017,136905574187175),(1019,999917328870719511),(1020,9003105606939157643476),(1021,1094477526070575272),(1022,139104933011696),(1024,76473450479738993235148974),(1030,1022435325195247754),(1055,1089950282312065105),(1057,999917328870596758),(1074,37783212016547850265255962),(1075,133605831123122),(1076,43985431379982),(1088,1134987379708313724),(1091,9334921798841735151766),(1092,9664389136),(1108,9187577552375190749378),(1118,846779546028318867),(1142,1094495120471548102),(1143,1504264404458881094),(1146,166029410254865),(1147,3383583),(1148,157784281153592),(1150,136347026006112),(1151,136349643227225),(1152,6899884008967802052622),(1153,19260776508),(1155,157236270161942),(1156,10552654622728702066710),(1158,35737886179342),(1160,102261024579611),(1161,3383599),(1163,981886983817609243),(1164,3383611),(1165,139104932790485),(1166,1080943082252017745),(1167,8966117539901095993546),(1168,1026940026280878283),(1169,10552672637127211581454),(1170,4787213233618450788608549353701516),(1171,942176),(1172,1058448728514674830),(1173,7158178974346951868550),(1174,2031845),(1175,100617059221639),(1176,100617059246215),(1177,66497856833787026402918545),(1178,98967590600825),(1179,16174817326),(1180,1982560),(1181,12282380311),(1182,100617259638807),(1183,130857723322563),(1185,1753209),(1186,2031830),(1187,157236270161934),(1188,9298276039463033053394),(1189,16644751542),(1190,1491065),(1191,2031798),(1192,1360145915297783822),(1193,8965991420966902775942),(1194,14630723674),(1195,1116991675648278696),(1196,25841342038030),(1197,40686628061198),(1198,157233853964302),(1199,292766965087748122),(1200,725165861937872960),(1201,1139543212648366288),(1202,136904768675993),(1203,1139547611231568050),(1204,9335137999664885547210),(1205,35738154614798),(1206,1585335794821455960),(1207,25841342136342),(1208,1121530463808848073),(1209,963850593868234838),(1210,3514721),(1211,14362787926),(1212,35738154647569),(1213,1425423),(1216,472934591091826702),(1217,157786428899408),(1218,3121473),(1219,707150362641645626),(1220,3383643),(1221,2892123),(1222,601707171592830304607492587702),(1223,3416379),(1224,2580767),(1225,100067639132328),(1226,9298028310144358809756),(1228,119857237680263),(1229,64080595611984007657504902),(1230,122060556427459),(1234,106115422855322),(1235,125356406562984),(1236,139102986404013),(1237,3547439),(1238,128108406931627),(1240,3416445),(1241,136905573982361),(1242,1121529912374952103),(1244,14315123807345938333762),(1245,16980418748),(1246,136352395354159),(1247,139104933011672),(1248,62129655521372),(1249,106115422896301),(1250,75264524470951738831388840),(1252,136352395354286),(1254,1121530462466654360),(1255,67102135172563114608607318),(1256,68916963067816319242567830),(1258,136349643382873),(1259,136352328237120),(1261,508960090112778262),(1262,9298140877039728304144),(1264,133605830647955),(1265,1139547611231699122),(1267,292766964282343438),(1268,3383631),(1269,2892111),(1270,436897547735842833),(1271,623997044361407767617895514280),(1272,3416411),(1273,1139547611231748312),(1274,2744607),(1275,100617461899411),(1277,76472970648196653763477643),(1278,1134992872366907451),(1279,837755299443515453),(1281,16107069552),(1282,16242311280),(1283,16912449591),(1284,16309330130),(1285,25841073569806),(1286,117660630597718),(1287,16242098279),(1288,102265051201563),(1289,1094477526070583465),(1290,2040037),(1291,626471110534501579180253347979),(1292,3481969),(1293,233653805056080),(1294,138553096110173),(1295,1071985917487980717),(1296,3383659),(1297,58639839069354977142194310),(1298,94905289007684416478355482),(1299,292764765259087886),(1300,626472924476854024459007885506),(1301,1292583126337929242),(1302,12953428128),(1303,9187564047075276095689),(1304,4611978784841914466318),(1305,71939720181062681064751242),(1306,1026919682631073959),(1307,1491059),(1308,3121467),(1309,1071985919098314891),(1310,8670987630975357599883),(1311,1139543212648317098),(1312,166035852746794),(1313,3481963),(1314,1139544860908855477),(1315,66528037576769),(1316,3416427),(1319,122060489121946),(1321,1094495120404332698),(1322,1657393389933256784),(1323,999917328870465671),(1324,131951059804241),(1325,508963939007823952),(1327,16711876777),(1328,1058442130840731787),(1329,76171514204273409065935028),(1330,123314123386407213708361757),(1331,1589803657770450970),(1332,436899747295928380),(1333,8966117539351138853014),(1334,9335110971468977643707),(1335,123617277192009961460531234),(1336,139102986346675),(1337,1121530462063894697),(1338,999917328870744214),(1339,12282380423),(1340,1661884892717637646),(1341,842270998598467723),(1342,122610244124758),(1343,999919527894032538),(1344,157236001456153),(1345,1094498968359362743),(1346,4169401060405856059451),(1347,414381199000559638),(1348,623994323983066653078063677499),(1349,1292566082363932698),(1350,139104597278893),(1351,8634076146574324023500),(1352,157234122432526),(1353,65289927314005407328051336),(1354,13356005721448725102666),(1356,8781708649257690849419),(1357,414381198463688726),(1359,4462655056206179551408873255616652),(1360,13578244856659025985601),(1361,436897547735482382),(1362,53332219740177),(1363,157234122432534),(1364,12765709902292852490266),(1367,827011049595584464770527141962),(1368,202317723697249),(1369,193521630584924),(1370,194069171617862),(1371,436897547735875654),(1372,436897547735482390),(1373,136905506873557),(1374,1657386792527921249),(1375,1094498968694833299),(1376,8966176068551893532811),(1379,11678310534),(1380,1094498968694874259),(1381,1067415241073893464),(1382,589330793994077818007768629386),(1383,14161469587),(1384,9335052420824926757018),(1385,106115422724249),(1386,104580717454782197068726298),(1387,4612172457769041363003),(1388,73450914385104509913620614),(1389,8191327264458147430594),(1390,23689642006),(1391,999917878962176135),(1393,8634076146574324023435),(1395,3579082731499056414794),(1397,968374537145081902),(1398,21543215118),(1399,1139547611231781084),(1400,16175161566),(1401,134702322532448),(1402,100617260744872),(1403,136905573965977),(1404,1121529913046130869),(1405,122060287959235),(1406,118209782268039),(1407,999917328870596743),(1408,7784962898852928225354),(1409,15637995654),(1410,133603213631638),(1412,43985162944526),(1413,1558296054712582203),(1414,614085362801592058547415859383),(1415,8670969634721743126733),(1416,9298276039463033012434),(1417,8191340772507713495179),(1418,74962293209729256813887688),(1419,436899746759131150),(1420,53332488568849),(1422,8966171584196203208917),(1423,1418702609883824188),(1424,19193348113),(1425,68916815340722098231640220),(1426,13577884602226021564470),(1427,783685163397120059),(1428,9335079443521531822237),(1429,1032515441575152628765896966170),(1431,1139543211641249949),(1432,43985431379985),(1434,1139540462862344379),(1435,194071386488912),(1436,76473450493254742402875596),(1438,41875550224940676663520618621694238746),(1439,104581381609640741120475162),(1441,131957100626094),(1442,1139544860908806301),(1444,12483739706),(1445,8458388799046729633384101302468634),(1446,1558296054712647739),(1447,579421831558026408699181621307),(1448,8855306445777454497936),(1450,139104932921525),(1451,999917878961684563),(1452,508963937866752056),(1453,1558314196654506013),(1455,8781713157805590683853),(1456,14020088509751939129436),(1457,73148203422957272563351750),(1458,15704965226),(1461,1139544311555875029),(1462,12802864578875546091543),(1463,1139544311555612853),(1464,3948040131521341489211),(1466,122407429021691294629068866),(1467,157233853964305),(1468,16175054894),(1469,4612208489316651565116),(1470,8966104026352293486731),(1471,8670969634721742938251),(1472,8670960626972128403595),(1474,183632065593358),(1477,29059375130),(1478,1139516821147566234),(1479,76171477324280667164786862),(1480,8891983724304019447867),(1481,1135043461982617789),(1482,76473450479736795956920521),(1483,436899746758737942),(1484,1139543212648243401),(1485,6369280803736230665563365718851643),(1486,68915671624569631903293579),(1487,1058449279075721355),(1488,9298240007917838819515),(1489,132504104648720),(1492,133603213631654),(1493,8412710713539151020189),(1494,14020646961053199835196),(1495,4612172460518827057181),(1496,1139544862318362829),(1497,16712106073),(1498,9187505488733838868674),(1499,9187505488733100589209),(1500,136905372664009),(1502,76473302905787504613982402),(1503,175930249584699),(1504,1139539913106481325),(1505,783695060746641467),(1506,481938492549734414),(1507,3357577669831729471514),(1509,842273747780214938),(1510,53332488175633),(1511,136905372663977),(1512,76171514204273411079438536),(1513,1085487369044500570),(1514,1657461568445489260),(1516,1589821252104175642),(1517,106115489833105),(1518,1026942225639629000),(1519,136905506881717),(1520,139101174456480),(1521,3579082731498653745226),(1522,8966176086144348250251),(1524,1121529913046376658),(1525,1121529913046393045),(1526,8966117539350199099539),(1527,228706002673756),(1528,851282596369686674),(1530,73450176591902205642440883),(1531,7969961829224555110547),(1532,1089990971155439762),(1533,62129387085916),(1537,128655075008587),(1538,139104932790453),(1539,1139547609687883957),(1541,9335169500120178032760),(1542,126039482375448200147861563),(1543,1135044011537268916),(1544,508966138031046673),(1545,86749393237972751969910843),(1549,9335151511563211907253),(1551,116009685147786),(1552,57128644878783260614418486),(1555,12988012083499219157006),(1556,563003285641371677),(1558,1058448728716075162),(1559,4612122917624391147579),(1560,14020088505352482938909),(1561,1558304301117038618),(1562,157236001628185),(1563,1491031),(1564,4464548965583463874585),(1565,15089733922307694616582),(1567,14942272563556993163270),(1568,1441187618846318617),(1569,819754099772031030),(1570,8781708637711678005421),(1572,1139531114798727325),(1574,133605831155925),(1575,436899197540065297),(1576,1058449279075868826),(1577,981904030141407378),(1579,981904030141407383),(1580,1630361895557619754),(1585,106115020095645),(1587,9335174031210683580598),(1588,601707171482019217629267410998),(1589,1121529913046163637),(1592,226505905635416),(1593,544755278406032920444406988938),(1596,21476384833),(1599,626466576841461225469494444186),(1600,12282306710),(1602,9298023808193931870364),(1603,1135012671898673308),(1604,873796744135131270),(1605,8966135548799832473746),(1606,14564253830),(1607,999917328870326406),(1609,1094498968963571890),(1610,1094498968963571893),(1611,16616688737389691836617105506075492358),(1612,73450582456316567458594962),(1613,71938244391981243870298246),(1614,1135039063399309484),(1618,1876088),(1619,130857655943341),(1620,1094498966950027442),(1622,72846451619420630209118346),(1623,134706416558269),(1625,8670987649669068832938),(1626,623994324130717185555184304282),(1631,9187577560622870315190),(1633,14362869824),(1634,16107880560),(1635,12886392896),(1636,1491040),(1638,202317723664401),(1639,16107618416),(1640,79172421288017),(1641,702630267789516861),(1642,14362787943),(1643,1753270),(1644,193521630584920),(1645,119861130215514),(1646,1080966175620202523),(1648,1585335794821431325),(1649,292764765795852302),(1650,16912924796),(1651,1504264404458881038),(1652,14362140768),(1654,1089970077414260850),(1655,1026926829993582727),(1657,68915929924028158407205010),(1658,837768498281513018),(1660,864790096045736000),(1661,824256600088977543),(1662,102816283992218),(1665,9150287705671201398812),(1669,1504261105521393734),(1670,1504261105521393678),(1671,8966117537147685855366),(1672,579410346652163227657236725776),(1673,1121518367436062921),(1675,8892357580805304238225),(1676,8670987648018593210506),(1677,9335151511563211866284),(1678,16175194339),(1679,1139547611231781052),(1680,106115422920864),(1682,878308042290356396),(1683,914332989407846546),(1686,8670969634721742692491),(1688,16443531443),(1689,1139547610761617589),(1690,1004422028345139366),(1691,3947895998738931769358),(1692,8191345281055680061597),(1693,1139544860908757149),(1694,76473745663678469447049394),(1695,981896331680506002),(1696,1135035757280059467),(1697,134704335896755),(1701,1089973376687440038),(1702,15772401839),(1704,7969961829224554872966),(1705,4807475826508591366795195292188810),(1706,626464157735231702525732356240),(1709,58639839069350577686372486),(1712,1945623766084968528),(1713,1080963972637270070),(1715,869294795721416758),(1716,9298276039463032750258),(1717,19193520150),(1720,119311374590104),(1721,119861331779735),(1722,102265051635847),(1723,12482961466),(1724,4612208486566060294173),(1728,1134986279256858705),(1730,4929100957977402469016370397888576),(1734,130857656164570),(1737,100617260589203),(1738,4612194984015663169596),(1739,1026919682631098536),(1740,1121530463741468822),(1741,7464753750029814604696945645330446),(1742,71939794188743396533059756),(1745,136904768463029),(1747,1121529913985654965),(1748,76171182144862937689718954),(1749,39549157744366023161490262293113553030),(1750,8781677105915740151950),(1752,1116991675178483832),(1756,118209782366361),(1757,238056548720654),(1758,15973703895),(1760,133603213631662),(1761,124806650757288),(1762,8412557571359201657000),(1765,7121285486199667286183),(1766,1099011914909573335),(1768,4612194984015662907421),(1769,123615100178949695544115210),(1771,8191345281055143190685),(1772,15975294731985484988436),(1774,8670969634171383144587),(1775,68915671624569631903293594),(1776,1090000867967975594),(1777,8412584595156257628305),(1778,1094478076094898346),(1779,133603213631623),(1780,8412557571358731862166),(1781,8412557571358731853959),(1782,9335169527061367193780),(1784,594283158688024219005331275946),(1785,1058470170803429546),(1787,9298240007917839073450),(1788,118209782366355),(1791,9298280542513910939817),(1792,76171366630310925731004551),(1794,1094495120404078731),(1795,810742502202212376),(1799,139104932995265),(1800,80273610948723),(1801,133050705985670),(1804,14630674522),(1806,119857236893723),(1807,1288149350664855566),(1808,12483190842),(1810,139104933011688),(1811,119853948862539),(1812,1504258905759604750),(1813,15704416362),(1814,16242262122),(1818,1982551),(1819,1982519),(1824,98967590600800),(1826,16644980832),(1830,409860004838195214),(1833,98967590600806),(1835,139101174407328),(1837,481935191867514897),(1841,8966144560948835467414),(1842,508960090381213718),(1843,183623408468015),(1849,83022188437600),(1852,3154427926),(1855,837769598330101899),(1856,138555110088899),(1858,1076485117055426698),(1859,1288079525166833681),(1862,1860048775021150222),(1863,123315045737123898500644930),(1868,12987070839973862924305),(1871,8892402629446632841386),(1872,8966135553199758000274),(1873,12215181446),(1874,16175055023),(1875,106115020071065),(1878,7896075754493575372886),(1881,12765583798204147130397),(1882,1414163272303001629),(1883,1139547611231649980),(1888,136354073067610),(1889,76473561128674390548431036),(1896,97025262704697099954913339),(1901,11585037196439035723823),(1902,1094475326913101992),(1903,9298239962829606625341),(1906,824208763950432315),(1909,157236270161967),(1910,193528878473313),(1918,1360144818738946062),(1923,9298276025712023183453),(1926,436897547735449614),(1934,138555109589116),(1937,436899197539819542),(1940,292766964282212369),(1942,134702188167317),(1943,8781708637711677890730),(1947,9187573052623585460403),(1950,1080992017096827030),(1951,76473745663672971553325268),(1954,626470506071704371203474423965),(1957,1085492866602918033),(1962,76473561169208987493032109),(1964,12214992912),(1967,292766964282376209),(1968,103366643785882),(1969,94011398504462),(1972,157787502772304),(1975,8781713157805120503947),(1977,1080969470195408960),(1979,7158160957197448724614)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576109 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x70c4b582370abd 0x230c1e982e905da 0x1043ff83d50fba 0x207432b81050f0a) (w 0x2dd407386651c6e 0x141428083d9091e 0x1bcc45988771186 0x39c332819b11ee)) (q (w 0x195c082878501f6 0x325a1e9ce37103a 0x2fc030802303ea 0x66c0cc825d04b6) (w 0x7d6159867f1356 0x230c1b0835f0146 0x1ffc1ea87dd10ee 0x141437e86bb0082))) (q (q (w 0x13e426143d99166 0xee409a8a0f091f 0x15343848959036a 0x132c34088a30422) (w 0x192437f86c914ca 0xacc30b84c91166 0xd841af81f50e1e 0x1f7402087ff07aa)) (q (w 0x30120dac8c310ee 0x33b43c288e7176e 0x23140f982ed05de 0x228a177c3d510f2) (w 0xee41de8231091e 0x8dc4ac854f026a 0x7d438782ef036a 0x21dc461836106be)))) (q (q (q (w 0x1ffc05183d50fba 0x52a0dac4c90082 0x19bc3648a650996 0x8c03080030c8e) (w 0x97412d8951017e 0x23dc4898d6b0332 0x160c46d81b50d66 0x21dc46185770b0a)) (q (w 0x1ffc05188b30fba 0x191a001c56b0082 0x96c05f802300c2 0x244c6b5819904ba) (w 0x1d5a0a5c0a311ee 0x7cc0fc82dd048e 0xd7c5df8a6f1072 0x1e9c451814b0d66))) (q (q (w 0x23a46148e8f099e 0x21dc46188c50006 0xf5471b881d0fba 0x10041e980410ffe) (w 0xe45983d907fe 0x7cc16c827f1b89 0x23145df8a6f1072 0x38dc40e87dd1186)) (q (w 0x3a3c1ea835f07a6 0xd7c188863311d2 0xf5445988771186 0x143451f41b58992) (w 0x19044a888db03e7 0x82c03084cb11d2 0x299474780bf0046 0x66412e825b0d92))))) (q (q (q (q (w 0x23dc489814b1ad6 0x230c00181b50d66 0x28c41f87dd10ee 0xffc20080410ffe) (w 0xd82001c8b307b2 0x29a437e86bb03ea 0x230c05180030a02 0xf5445987dd10ee)) (q (w 0x382001c0410ffe 0x2f3c07d87850032 0x10471b881d0f82 0x38d4448847b07a6) (w 0x1c39540038006 0x1860fe86a48047 0x1aec1b081f506bd 0x18541d58f3c817f))) (q (q (w 0x38600c849908ee 0x28c05f86fd0a09 0x1f7443b88c301f6 0x22cc20187ff07aa) (w 0x1f04070878511c2 0x1041e980030462 0x38a001ce37103a 0x63422682bb024e)) (q (w 0xc341858069031e 0x256a020c151001a 0x100c35140e18146 0x2ac4188863481f7) (w 0x1bdc35d8a1906be 0x49e20185050dfa 0x129a0dac7051bc1 0x32c18741f5899e)))) (q (q (q (w 0xa8416c81fd8542 0x7ac15081b6848f 0x211a12dc2dd05b2 0x1d142a8405f80be) (w 0x3c0048daa8577 0x1d5472d88ae85df 0x84414682fe8757 0x8fc11d82fc87a7)) (q (w 0xf6657d885a8477 0x21a2226c78d0c1d 0x12fc63f83b9026a 0x5245158946891f) (w 0xbac220882a89ab 0x15841f180ac85d7 0x135e10385408883 0x65a2a0c6371b59))) (q (q (w 0xd6c1fb445d88ba 0xb0415c85be86b7 0x18dc10e864c8573 0x9a413782928a9b) (w 0x2212149c1d5065a 0x25dc75687f1007e 0xef458c432d941a 0xd3231ac4cf0c13)) (q (w 0x4d427540db81b6 0xd7c1678311032e 0xb3e35d867f06c2 0x140a24fc019093d) (w 0x12dc3be44eb881e 0x13c60e884f08c83 0x163c68e8ca90f9d 0x1302324c29d03a2)))))) (q (q (q (q (q (w 0x1da326c4bf1a4e 0xef459846578c6e 0x19963ae88d914b2 0x37a2334cde51409) (w 0xb62337c1e71182 0xa4450246818606 0x19be33782430d02 0x1a0633787ef1409)) (q (w 0x21d412d80730cd1 0x2812337c6810cde 0x23e2337c66f038a 0x1c9c54146818622) (w 0x8941138ba9183e 0x89c0fe86f0844f 0x1bc2351c66f1bce 0x223a352c1070212))) (q (q (w 0x19bc2f8c6a50be2 0x2812337c6a311c2 0xb043f946a39752 0x79c23f824905f2) (w 0x19bc11286690d46 0x1e6c585879085f3 0x22840a488368cd3 0xafe15f83648cdf)) (q (w 0xa058c9910161 0x192c55846a38bde 0x1ad67b481988c97 0xd7a207c095081e) (w 0x11c097464b8c96 0x1b261038962808f 0x140a365c2e519c5 0x6423b46df966e)))) (q (q (q (w 0x21342b387588dc7 0xfc49c46ff8d46 0xecc0f14701806e 0xa8c60785430706) (w 0x9b40fb41e3852e 0x127a382c29704e6 0xa8c709449f88d2 0x19844e247098542)) (q (w 0x1c2408483208cc3 0x1eb41d781a48e13 0xcec70789a516a2 0xd7c4c281de875f) (w 0x5960b281e28e1f 0x1d6444e80950f15 0xdc13f86a31c5a 0x9b409a81590992))) (q (q (w 0x161419d89fb0c66 0x1d622c2ca150396 0x1bcc2828405050a 0x1a8c4568d6b11ee) (w 0xdc5e7847b01ce 0xa8c2c281f704e6 0x161650a8709052e 0xa8c2c2822b03e5)) (q (w 0x2edc08641f38e12 0x168431c4585976a 0xa842c28387093e 0x14e43828011000a) (w 0x285415181f3181e 0x1fa2d0c709052e 0x70c28183dd0cba 0xba433a897502de))))) (q (q (q (q (w 0x1cec39c811905da 0x187c5bd8d791e52 0x22b43d084dd0652 0x235c3e988b90efe) (w 0x8c408286a3109a 0x198401b823501ce 0x16845ce86130b8a 0x14ec0fb821f00b2)) (q (w 0xa8c14b81f3181e 0x1663848a150e0a 0x18442c28caf0e69 0x9240fb82070c2a) (w 0xa8c0ac84f91446 0x4400282970542 0x1bfa03fca150e12 0xc4412481f704e2))) (q (q (w 0x285467982a301ce 0x1c2415082970022 0x2642018ab88233 0x81c138861508f6) (w 0x2642018b9682df 0x93413586330992 0x4d40b781f703c6 0xa5c08c8d5b0f9a)) (q (w 0x2854008800501ce 0x16403f870905f2 0xa8c2868a3c80ff 0x43403f870905a6) (w 0x1fe1508709000a 0xda04cc447086d 0x414190407f80fe 0x64071407f80fe)))) (q (q (q (w 0x16545948639031e 0x46650a86150a7e 0x4642c284ed0081 0x72c0348d1b0bae) (w 0x2e7c0a889fb061a 0x10650a8011000a 0xfb42ca822b1bc1 0x1f44319411987ca)) (q (w 0xe1c24f86390232 0x4400285850702 0x1a8c02e8e2c8233 0x161c10381f680bb) (w 0x5be30a8a15052e 0x4640b7824d0b11 0x16450a807f04aa 0x5be15182a10e12))) (q (q (w 0x2f042be865303ed 0x1854008863302de 0xa5c08c86130bae 0x16450a807f04aa) (w 0x5be15182a10e12 0x22820dac22b0369 0x225a0f9c8d90f16 0x7cc5fd88af0f16)) (q (w 0x4d40ac81f38146 0x132430a852b061a 0x4643098625036a 0x954020816f142a) (w 0xa8414b805900fe 0x27ea020c2a30e12 0x18540208307040e 0x1c2415082a30232))))))) (q (q (q (q (q (q (w 0x16403f8255142a 0x303c10381e28083 0x16414b82a30082 0x214476f835e8083) (w 0x127c6f08b428233 0x11241d983e507da 0x32bc30986110b0a 0x5be50a8011000a)) (q (w 0x87e00c84f90219 0x87c31c8b7f0b29 0x264309421f800a 0x1e34190409997f2) (w 0x5bc10f80990022 0x1fc12a80410602 0xa8c150870900b2 0x28c02e43218c2a))) (q (q (w 0x14342b186a3115a 0x1c041ab405d8c4e 0x18dc02e81e30396 0x5bc10f86130642) (w 0xc04150829704aa 0xa8c384807f0082 0x3c8c450405d80b2 0x78a190c8b10f4a)) (q (w 0x1640208c850396 0xa8c03f82550e02 0x23dc2a4884683c7 0xccc1908d6b13b6) (w 0x39c02e847b03c6 0xc040b7821f0622 0x16403f82550082 0x16615182a10e12)))) (q (q (q (w 0x1a8c359835f1099 0xcc402ecd6b11ee 0x10418880e700b2 0x399a020c2a300fe) (w 0x211a02ccd6b13ea 0x3344458407f99a6 0x54450e416f94b2 0x28ec65a41e382b2)) (q (w 0xb7210fc6370456 0x37fc002804103de 0x1462150c2a3052e 0x18dc1c28389082a) (w 0xc8413680208643 0x8602082a104f2 0x592150c04105b9 0xb72010c0210546))) (q (q (w 0xa8c0fb8dff0e7e 0x27ba190c041052e 0x9a40e582a304fa 0xdc01f8e448663) (w 0x378c1d78dec870b 0x72c14b82a3049a 0x9a400c832f03a6 0xfc1988e448713)) (q (w 0xe2413482a3006e 0x221c02087c08663 0x3d21c4c3310546 0xa8c1378ced0bce) (w 0xcc41518385052e 0x17f4652832081eb 0x3d6198838901ea 0xa4e14981e70511))))) (q (q (q (q (w 0x7fc2fe8ca503de 0x3d416b89c314ee 0xc8414989c88643 0xa4e07a82d71386) (w 0x147428b86f905e5 0x270c46481cf03aa 0x3d619080f50526 0x73e31785d50251)) (q (w 0xa4e31b8dbd0035 0x18cc0e785df1286 0x12bc3fc41cf8c5e 0x792179c7e30b76) (w 0x9bc144874309f2 0x73c1a283470682 0xd041378288839f 0x1b7a0f2c51b068a))) (q (q (w 0x9d42b5832194b2 0x29c426481cf04ee 0x260c0cd433185ae 0x17c4530809314b2) (w 0x39c13a833111c2 0xaf460d829b05ba 0xb5c53884c904ee 0xdcc1be8df08663)) (q (w 0x354a1a3c63706ee 0x32c06282c50c4a 0xa644fb82d9034a 0x1ec09440c5811e) (w 0x9bc14482770afa 0x1ee0e781e50a36 0x13ec035818f0401 0x143454c8df31476)))) (q (q (q (w 0x18dc31885d50586 0x5fc09081a48403 0xb641008625058a 0x29c426483208243) (w 0x31403d85890242 0x7ac13b8261068e 0xa2472b82750662 0x79428d856b04de)) (q (w 0x9a413b847f039e 0x166429080fa80f7 0xb6409580de818b 0x13ac37e867f0d16) (w 0x9dc13a88e30ec2 0x37e134807b04de 0x1f02090c26f1815 0x37c26486310baa))) (q (q (w 0x9a4090826f1b62 0x20ec0a480df80f6 0xaba0bfc07b01ea 0x69675384e90d22) (w 0x6943d4813b01bd 0x238c3b0817f114a 0x9bc6d8827704ea 0x1ec41d82690242)) (q (w 0x9d43b0407b81ea 0x37e26e813b179a 0x101404b80ef1e19 0x67c3b087870d22) (w 0x37c3d487d90342 0x37e45284f91126 0x6843b081491799 0x20ec06f84cf0fb2)))))) (q (q (q (q (q (w 0x48603d88eb01ea 0x4fc0bfc4cf1799 0x23ac06f81210f52 0x1d8407a883b00f6) (w 0x10ec2d682b0834b 0x133c3b38b7b0186 0x1bd436141cf863e 0x16c447384231656)) (q (w 0xc7c26788c70186 0x3762061c28d027e 0x3acc54386ed0226 0x1e1c0e7848b0186) (w 0xb1c0d281a307b6 0x1ea409f831f099e 0x1ec47580df0242 0x2a1a089c0f51076))) (q (q (w 0x107c44941a59276 0xd944ca8db90572 0x122c06141e58836 0xa340d281e50f0e) (w 0x1ea447584cf07b6 0x299a061c0f51076 0xb1c0618ce1039e 0x1ea409f88eb063e)) (q (w 0x48408980f51076 0x3d441d88eb01be 0x9a449a40c380f6 0x37e01b826f18c6) (w 0x44e137892d0511 0x179c1ea817d1289 0x69606183590243 0x39c16c829b0251)))) (q (q (q (w 0x140437e867f120e 0x44c0d280c313aa 0x313c3b14129806e 0x37c75381a10a1e) (w 0x128c09484cf143a 0xdc03d80c30226 0x333429688328253 0x68413b8749106e)) (q (w 0x140437b8a1901be 0x30c094883d099e 0x37e07a803700f6 0xa6c16c80e705d5) (w 0x128c06f840b01ea 0x140437e867f0226 0x30c094883d099e 0x1ee07a803700f6))) (q (q (w 0x4a403d81210391 0xdc06183590226 0x1ee01b826901ea 0x37e2f486831285) (w 0x1ee12a807b0186 0x44e281840311c9 0x17d453e41218c3e 0x19e45248c588253)) (q (w 0x73e27c86a0834b 0x225a0f2c3bd10d1 0x22c4456847d0252 0x9dc13a81298eaa) (w 0x1f02100c0f5105a 0x9dc15e829b1b32 0x1ec100426185b2 0x10a4092830480f7))))) (q (q (q (q (w 0x13e439e8bdf0cd6 0x98403d86a30533 0x1cf462b8bde855f 0x1a8a158c2610d46) (w 0xabc158846d0e7a 0x292157c26100f6 0x30142ec8469024a 0x13e414c8230814b)) (q (w 0x235c48e805b113a 0x1ec05282af1066 0x3d41b1827704ea 0x29613080e70402) (w 0x1b6416087f300f5 0x954052893706ca 0x29650a828880f7 0x30a092c07b04d2))) (q (q (w 0x1ec1378125126a 0x20b203dc20104d2 0xa04141803f0252 0xa2403d80f5006e) (w 0x352a061c5fd194a 0x1d52092c1ff0ffa 0x1a9c34a88f504f6 0x2e12094c2111db6)) (q (w 0x121433d8ca70dae 0x22c431b875519a2 0x221407780370146 0x1ec00c877909f2) (w 0x2f1a130c27b0403 0x22bc13088970292 0x1ec01b882d0252 0x18645ea412981ea)))) (q (q (q (w 0xb5c6a588b70b6a 0x97426481d90c66 0x27c450c86951616 0x158c33c867b0772) (w 0x18dc1d58eeb194e 0x22c404a8241049a 0x3d403d8037105a 0x30c188827b0eaa)) (q (w 0x221421a88ae84c3 0x98444b84f90402 0xdc13d8755012a 0x1de407a882d0186) (w 0x2bd2100c07b0032 0x4a4146807b0396 0x30c13e80c30402 0x30e03d8037007e))) (q (q (w 0x4a603d877b006d 0x1ec01b80c31379 0x1ec01f80368403 0x225c0bc88ae84c3) (w 0x3d401b8261105a 0xfc579429980f6 0xac60e68edc855f 0x184428685a31b39)) (q (w 0xac60e886370562 0x8041308af31c8a 0x3b7414c80f500f6 0x98610081cd00f6) (w 0x3c445782b10d41 0x2bcc4428c350146 0xdc01f882d0ef2 0x80413084f901ea)))))))) (q (q (q (q (q (q (q (w 0x2d6a078c07b0032 0x262447b813d08ba 0xca41af42618d66 0x9862fa8261109a) (w 0xda070c0e1006d 0x101c1fc429984d6 0xb0604b87468563 0xa8c5418acf1d41)) (q (w 0x3dc0f5820c858b 0x11543938929185a 0x24c4bd8e350546 0x379c10680f6860b) (w 0x38d41628e3508aa 0x19b401b432188aa 0x76416c822701ce 0xc84148820b1752))) (q (q (w 0x30dc15182c5060a 0x9842518e3508aa 0x17440bd8bde84c3 0x984419417b8536) (w 0xccc15f42618bea 0x92409542bf86ca 0x17f414083650e52 0x2c4553430585ae)) (q (w 0x19a418f88a68163 0x263c4f882fb0956 0xc8670e8e1f0cf2 0xbec5a685ad03bd) (w 0x19e44c789f11362 0xcc626789470292 0xd1e63181a10989 0x59214bc2970ce1)))) (q (q (q (w 0xb5a0b2c6711b82 0x90c2d442a18542 0xdd4541436383fa 0x16a41c2c1b9037a) (w 0x3a1454143899bca 0x340fe80cf06c6 0x175c76141fd960a 0x2ed436743638706)) (q (w 0x7a415043ab871a 0xf5628d8764875f 0x247a1eec5931531 0x17342dd43ed89f2) (w 0x102e2c88648880f 0x61a179c29305e5 0x163c74f4187800e 0xe260ba8388882b))) (q (q (w 0x329a1b1c38b06c5 0x164432b438b8b1e 0xafe15f8304883f 0x2b6a182c5190a89) (w 0x2bec3c6442395f6 0x10de24c8a92886b 0xbba166c3830599 0x3545fb42ef83ae)) (q (w 0x13e1c1804e81ab 0x225a0dacb9f0369 0x1384247443b969e 0xd8e1bf8362888f) (w 0xb321a8c5fd06a1 0x163c59c42cd86fe 0x13e209804e86ff 0x3ca011c1070045))))) (q (q (q (q (w 0x12642844095812a 0xcec19b8dc28827 0x11260ac8a7a866f 0x18c222ec69f0335) (w 0xabc3184337866e 0x80403d8341006e 0x13e409442af807a 0x19e470f4129807a)) (q (w 0x3914051829b1656 0x20b444b813f063e 0xfc50e879d116e 0x80403d8037068e) (w 0xabc01e80f101ea 0x3c401e41298252 0x286447e859a827f 0x15ac0518a910cf6))) (q (q (w 0xd1c3ce83410c5e 0x20b41008af31162 0x3d403d8037007e 0x73c27942af807a) (w 0xdc1a3803f055e 0x4a401e820100f6 0x6c316403d827e 0x4a628e851b118a)) (q (w 0x220a09fc0e709dd 0x73e1ad83f90726 0x4fe16c813f05ad 0xabe19989bb07c1) (w 0x18dc0ed8d8d001d 0x734092803c83b7 0x296052803c824b 0xd1e3d080b111ad)))) (q (q (q (w 0x60a1adc5f50efd 0x49435f80a504d2 0x1902092c03d0ffa 0x2cd42ca8de1036a) (w 0x2945c68de5049a 0x18e41318297134e 0xa8419980f503fe 0xf42fe8ca5024a)) (q (w 0xb4c23c8ce881eb 0x30c57a85c90b6e 0x22b40e881cb0e26 0x1fcc07a8037007e) (w 0x4ac39f40c3807a 0x3d401e85fd15ea 0x3222061c0c303fe 0x30c16b82dd1ce6))) (q (q (w 0xdc01f8863115a 0x181c33986108187 0x3d4531833f057a 0xf415082d70186) (w 0x17f46528cee824b 0xf406181251b4e 0x23c1348d248307 0x3340928da70306)) (q (w 0x30c01e82d705ba 0x369c13480a4824b 0x30c09281e7007a 0x304423d8bd08307) (w 0x1c7400b837b0ada 0x6dc3e588810de2 0x5c6fc8230802f 0x1c4c39f85db04ea)))))) (q (q (q (q (q (w 0xf43f980f50306 0x3534061812503d6 0x1fca00bc0c300f6 0xb6416e8c8f1a86) (w 0x2ed46988cb28187 0xf241f6813f1c0a 0x14ac44b86110c2a 0x353401b85ed08fa)) (q (w 0x4401e85fd194a 0x22c466888ad002e 0x2cc2092c755012e 0x60e44b8e270292) (w 0x60c0daccf31925 0x1c9c45787eb0fea 0x22143518da7024a 0x20b44568cd10bea))) (q (q (w 0x329445888b70eaa 0x4407a803d0bfa 0x6d2092c017001a 0xf42fe8ca51b4e) (w 0x1c9c00b800d0022 0x304408a87208307 0x1e84753877f14aa 0x1a8c46b828b0ada)) (q (w 0x296401e818314c6 0x3d4092803f006e 0x369c2aa4115812e 0xfc01b803d0462) (w 0xaf44da8712836b 0x43430982d905ba 0x314196826908f6 0x2254145856d0f32)))) (q (q (q (w 0xf408a81b50bea 0x296400b800d000a 0x3d4092803f006e 0x60c35140c5812e) (w 0x31446785f5111a 0x3534092803f006e 0x316092803f006e 0x1b6c33f89470c85)) (q (w 0x113c6474115839e 0x121466c80e708f6 0x1b6c4f4867f0de6 0x30c01e41b5807a) (w 0x229a061c017000a 0x18541de852b0a96 0x3364275847b0762 0x19ec47b8a190de6))) (q (q (w 0x339c06180e70336 0x3143148115036a 0x296400b8005007a 0x31604b80f5024a) (w 0x228433786290cc9 0x60a08ac0c5024a 0x45466286a30c52 0xfc01b80c511a2)) (q (w 0x60c3a840c5824a 0xfc01b86a30bea 0xdc6a68759024a 0x1d4208ac125007e) (w 0x16c05d80e70186 0x1d8c08a875313ba 0x3d40928a59018a 0x20d41de882a8187))))) (q (q (q (q (w 0x6d4314818319ce 0x142fa88290d46 0x49401f8037002e 0x1d2404b8833106e) (w 0x1ec26240c38186 0x2c1203dc0c30402 0x28c3898a0b01ce 0x76407a8037098a)) (q (w 0x30e01e807b0542 0x9a40f38dcb0149 0xf403d82a10186 0xf407a816480f7) (w 0x1ea052c07b04ea 0x2c43ce40c384ea 0xafc14680e70342 0x20b401e82d705ba))) (q (q (w 0xdc01f88b7158e 0x3d403d80a50186 0x24e200bc017000a 0x9542fe86710256) (w 0xf400b827d0506 0x13745e6403d807e 0x235c50887590f42 0x3c401e8b78807f)) (q (w 0xffc1e04017802e 0x1d6c1d888ae807b 0x26c417e83cb0422 0x1c9c0cc8679131e) (w 0x28741a689fd1c3a 0x5c01b805f09f2 0x2374178878080f7 0xd742348211137e)))) (q (q (q (w 0x5c02f86a905fa 0x18cc2b584b4814b 0x1acc0528311062e 0x23dc33e898f1492) (w 0x36c70e8e1f0cf2 0x5c02f829309f2 0x11203dc03700f6 0x11642288470cb6)) (q (w 0x26c459f87270eb5 0x387c33c898f13e2 0x2961a689fd1c3a 0xc7c14785150c3d) (w 0xffc2468487003e 0x22643bb879b101e 0x7e1d087c510ba 0x303418f878b0f45))) (q (q (w 0x2cfc2818501003e 0x10ec4f889b10de6 0x387c00b867911ee 0x387450e85a7008a) (w 0x2874052801f869a 0x2963ef84a8808b 0x2c618c8ed1177d 0x30e18c8c13128d)) (q (w 0x2b2062c21f1a31 0x26b42d240db8b1a 0x3c61f385790882 0x2b45b5824d0b19) (w 0x3d631b838709f2 0x39c2f483470b71 0x63c1cc83db08ea 0x1ac69f8005022b))))))) (q (q (q (q (q (q (w 0x13e431b8569035a 0x28ec0348114824b 0x18dc092822d000a 0x9cc01b411584aa) (w 0x5c151834f022a 0xa345f58b6b0526 0x35421385bb08a6 0x76c626838310ce)) (q (w 0xe1c05680f50af6 0x203a06ac4f90c6e 0x253a07ac77701da 0x1a2206acbeb01aa) (w 0xff439741159d46 0x253a092c5030b96 0x133c5b8412b97d6 0x17a406f88ff11ae))) (q (q (w 0x49431186f482cb 0x23ac26781490632 0xb2c2dc8165114a 0x28ca092c6370bc2) (w 0xe640198039000a 0x49400c810508ea 0x4ac00b82a302e2 0x31341c383830c6e)) (q (w 0x16ec2e2886717d6 0x2dac27c80d5084e 0x4961928b3e81ab 0x58c0af80670321) (w 0xdc051807a80cf 0x57e0c4818a8257 0x5963b682f11075 0x7e1ac84f9003d)))) (q (q (q (w 0x60e2dd860d08e9 0x6260448339031d 0x1d2c3b18c2f0ea5 0x5243dd41b58e92) (w 0x10fc0518320839f 0x98e00c812a8403 0x387a147c4cf1871 0x219214bce1d1516)) (q (w 0x20d441b8791027a 0x2b215fc82b107a 0x72c2a18381049a 0x28646cd43218c6e) (w 0x2acc37986f713d2 0x94c056432d8c6e 0x81c0ed408b8116 0x3d2129c4f90642))) (q (q (w 0x19fc0cc819b094a 0x15842b58abd0e42 0x133c19243218772 0xc8422e886901ea) (w 0xc866678cc90806 0xc84664832d199d 0x13e406284f90c6e 0x3cb455f80e48643)) (q (w 0xc640a48978865b 0x22dc4b0882d0eaa 0x20f2199c19d112e 0xcfe26788d708fa) (w 0x228441b80c310a1 0x25c7ac434791ca 0xfc41f48560869b 0x9c41a643598c6e))))) (q (q (q (q (w 0x2ed41f3821d1b2e 0x13e431b8d8d0c2a 0x25742908816869b 0x3e4667867f01f6) (w 0x333a1aec5050dfa 0xc84664835d0806 0xd3430a896508f6 0xc8627c80c508e2)) (q (w 0x29021a6ce7f0459 0x81437e803b1356 0x63c50e850103fe 0xc0456c830701c6) (w 0x119c2e1834d054e 0x185423d846108d2 0x82c1be83591992 0x18dc0e58da901b6))) (q (q (w 0x6406a829309f2 0x2aca102c321006e 0x76a180cce713d6 0x1852190c4f90482) (w 0xf9c008834d976a 0x94c1028321035a 0x253c31b84f91b1a 0x8841d78d96840b)) (q (w 0x1be40d681b9171e 0x363410f8ba10546 0x186c19242538c6e 0x180434989591362) (w 0x28ec0c78a1d0146 0x8b41a783590ad6 0xa4c31b80db1b3a 0x640718017006e)))) (q (q (q (w 0x3541028ac904a6 0x37dc120820b09f2 0x44c45b40db8c6e 0x23dc4d886f30c36) (w 0x245c0cc41138cf2 0x37c45242539c3e 0xd760f38afc86b3 0x87411481db0372)) (q (w 0x44c2b58563127e 0x37da1bdc4f90c6e 0xe4e1d281db043a 0x18dc1bd82eb01ce) (w 0x36c06282051592 0x28ec0b1437b89f2 0x13e450e837a87c3 0x109e2a6834e86f7))) (q (q (w 0x57c0d5808b031d 0xa4c071837b0117 0x18dc56483e101aa 0x36c27c80c5084e) (w 0xe4a1bdc205002e 0x81406d837b020a 0x104206dc4f90c6e 0x18dc00c80c50726)) (q (w 0xdee31b8df6840b 0xdec10e83a503b5 0x13e423680c50822 0x31606d85c50b76) (w 0x8b410ec2a3129d 0x1bf44d5860086f7 0x5c40458a1d0b96 0x28ec2088017069e)))))) (q (q (q (q (q (w 0x82c309837b043e 0x11842de86371b52 0x13e4236820501c6 0xdc2dd842f01aa) (w 0xa4c06d85c5018a 0x7bc16e84108117 0x16ec2368005043e 0x72c06d85c5018a)) (q (w 0xc840d640c58116 0x13e404581cb018a 0xe141d785e48117 0xd32062cac90df2) (w 0x15ec0ed853b0016 0x18dc6c680f1015a 0x14ca06dc4f90116 0x1b1c3b481e10146))) (q (q (w 0xa9c2e141e18f62 0x26ac12b4205885e 0x2ac05186fd0076 0x11b4664804f042e) (w 0x2c44024839708c2 0x78400580db071a 0x8b410580c5040a 0x15ec0ed80d5035a)) (q (w 0x18dc6c680f1015a 0x22c01b801909f2 0x10fc4fe82968093 0x17ac66380c58146) (w 0x11ac141804f069e 0xa4c645841b08c2 0xdc056857b03b6 0x22c0788011071a)))) (q (q (q (w 0x3407186371b1a 0x8ac105801901aa 0x31206dc4f90092 0x106c230846b009e) (w 0xd3458840c589f2 0xd3c0c780c5035b 0x1a406d801700be 0xdc149820b0456)) (q (w 0x6400680e31476 0x124008838d0a7a 0x2b42bd81db01aa 0x13e431b8d8d01e2) (w 0x13c10040698116 0xa3420d846108d6 0x28741a68d691622 0x5c560834f031e))) (q (q (w 0x38c51d80370526 0xe3429e8019001a 0x15ec0ed80d50022 0x13e46c680f1015a) (w 0x15a403583b90116 0x1ae024863700d2 0x57c21f8e1d10d1 0xa0c79b81ab061e)) (q (w 0x28c02883fd129e 0x106c230846b009e 0x38c51d80370526 0xe3429e8019001a) (w 0x15ec0ed80d50022 0x13e46c680f1015a 0x1a42b483b90116 0x124002806b0c6e))))) (q (q (q (q (w 0x441c6853d035a 0x15ec0ed80d50092 0x18dc6c680f1015a 0x76c13984f90116) (w 0x22c07880ad0af6 0x12627c86371b1a 0x13e5e781ff1a69 0x63c3da80830355)) (q (w 0x248c09a8bbf0316 0x244c33e86b30332 0x22c2028c25d0d2e 0x14403d4069868e) (w 0xa4c27c834f0146 0x5c01b805f0032 0x1443cb8a8280a3 0x7a40f3801901c6))) (q (q (w 0x1240e58ac903b2 0x8e4541405181aa 0x11b452f8b1080d7 0x14416e80d508d2) (w 0x22e1db892480a3 0x6ac051819100f5 0x92c124827f006e 0x31600b829304da)) (q (w 0x59c72080b119f1 0x31206dc7e719ea 0x316136801901c6 0x166a036c06d02c5) (w 0x7cc50c83cb0c32 0x35ac33d896b0abe 0xdc02f80a300d2 0x1b40d5826704fe)))) (q (q (q (w 0x64409a816300e6 0x1ce00b8637031e 0x2340d5816318e5 0x1ca042c089010a) (w 0x12414980850492 0x39c035801709f2 0x28240fb8ac901c6 0x170c30a852b00a2)) (q (w 0x3542368b1108d2 0x112039c2dd020a 0x86c133408989f2 0x22404981639466) (w 0x170c0fb80730256 0xb74082846d1412 0x144024863700d6 0xb4c23685c280d7))) (q (q (w 0x22603582d900e7 0x286408c8aa10bc1 0x1bf437b8a590d76 0x255c13584bd04da) (w 0x184c0b8826307b6 0x13e450e84611a86 0x257a08cc28d002e 0xafc5448e1d13fa)) (q (w 0x1714095801704da 0x46450485bb03ee 0x1440248089051a 0x3542044c4f9143a) (w 0x12644b283b50b6e 0x3542f284371b72 0x1ac00c81eb00e6 0x4bc05a81a88233))))))))) (q (q (q (q (q (q (q (q (w 0x4642dd8461025a 0x5c06a80e50112 0x22603580731592 0x286404b8a551245) (w 0x1bdc23f82cb0cfe 0x29640da85030dfa 0x2d60b880db04d6 0x239206fc4cf01bd)) (q (w 0x235c453883d08fa 0x6d405a8f0701be 0x36c135826d14b2 0xef426a40b582e2) (w 0x36e453883d11be 0x13e402489b30169 0x2d600c8051002e 0x25942db8b0308e9))) (q (q (w 0x2d42f28db90932 0x1cc06a801903d6 0x9240c840b580d6 0x1a742308a0881bf) (w 0x37c13581aa8233 0x279a06fc017010a 0x1bc0c783110146 0x37c01b81ef00be)) (q (w 0x13e408c8a35010a 0x76402880170526 0x2d4071808900d6 0x63a08ccac901aa) (w 0x7bc037812b8492 0x21600b808501be 0x33e46d88319051d 0x1f9c7038cf502ce)))) (q (q (q (w 0x38c08c8171010a 0x3541498089016a 0x14400b8ac909f2 0x1ac0398b0500d6) (w 0x2ed4386847480a3 0x135c23083b680d7 0xfcc1c6806b1622 0x92c1268309082e)) (q (w 0xa4c10c826b04da 0x492039c24903a6 0x1bdc4c48a190a96 0x140c6678b650de6) (w 0x2c942a58a06810b 0x22637b8a19199e 0x136442e88990d0d 0x25c1a380db067e))) (q (q (w 0xec40448505087a 0xccc52c81b5010a 0x4440238131065a 0x106c27c804908aa) (w 0x17f40038c8b08c2 0x35402884110bca 0x28740424047873a 0x38c664818f14b2)) (q (w 0x1b94125826b008e 0x9a4295806f0526 0x1c64584610c2a 0xf4403984110bca) (w 0xd40158039000a 0x35427c80490016 0x1440f681f10492 0x1824029402b8396))))) (q (q (q (q (w 0x14a01acb651eb2 0x25c06d8039899e 0xd601a89dd008f 0x1440f6826d0055) (w 0x18dc0b1402b8396 0x24c051803700df 0x332413f803480e7 0x22601c8ce4806b)) (q (w 0x13e46648035010a 0xd629580510092 0x1c0668b030305 0xd420d85c31916) (w 0x35402884110bca 0x216046812a806b 0x21450e8b610249 0x1140d5815e810b))) (q (q (w 0x333c13f807304fa 0x1bd44c489b1010a 0x33242828b650de6 0xa4c23d8bb50932) (w 0xac0e984f90092 0x10442f285c508e2 0x27842e180c901aa 0x25ea042c0511916)) (q (w 0x7e00f80930a82 0x179420d80850c29 0xd406a80510822 0x1b64f0806c811b) (w 0x26c437981210b15 0x2d633c88f70226 0x27f405a807304a5 0x2d650e82bf1512)))) (q (q (q (w 0x1cc022826d0031 0xac02484f9016a 0x11602884110b8a 0x7c05ac2690031) (w 0x12427c8a1d008a 0x300c07a401f83a6 0x333c66483011cca 0x124039827d09f2)) (q (w 0x1160158051016a 0x2774202808d008d 0x12427c80451992 0xda022c05104f6) (w 0x2a2022c04504d2 0x57c0718007001a 0x296401a40478356 0x9b40c6833312ca))) (q (q (w 0x10442f2824b0492 0x1b4135804700a2 0x124015806f09f2 0xa4c06a801f008a) (w 0x38c0648abe808f 0x2784124806680db 0xa4c27c81ab02be 0x640368045003e)) (q (w 0x21200fc0d5008e 0x100c01a861508c2 0x7c13f8cc9199e 0x14406a84110bca) (w 0x6ac0c481a6803f 0x1b400f8293134a 0x321c7b0403581aa 0x33f401a82450e0e)))))) (q (q (q (q (q (w 0xd606a806d003e 0x21a45b283bd00a5 0x864133404589f2 0x11404980a3006e) (w 0x11e6a088a6808b 0x100c667827f1eb1 0x4d40228cc9080a 0x1440248637006a)) (q (w 0x135a01ac01f0056 0xfcc249808b00d6 0xcc18484170016 0x9b4054802f004e) (w 0x99c125824904d6 0x93402a821907a2 0xac00f80350032 0x354149863703a6))) (q (q (w 0x253a00fc4f90092 0x81c4c9402780a2 0x7c028802712ca 0xae2fb87b0804f) (w 0xc04017c285199d 0x208405183bd099e 0xce5b284f9101e 0x3b41de845d005d)) (q (w 0xcc2fb889d0146 0x9c401b80f916ca 0x14400f80271326 0x235a00fc4f90092) (w 0x2082013c89d0c6a 0x9c2fb880f0c6a 0x12400f8b651eb2 0x144664805109f2)))) (q (q (q (w 0x10442e6894e803f 0x312017c01f004f 0x3552019cac901aa 0x1b402f807b088a) (w 0x41401b81ab0146 0x3204139828501ce 0x5c00f80d50526 0x7c09482890066)) (q (w 0xbc01984f90b4e 0x16e47728358805f 0xe92019c0170bc2 0x63a01ac019020a) (w 0x31c10880a3077e 0x17c18885b90596 0x31c2dc4045802e 0x9c40d58d550bc2))) (q (q (w 0x16241f88045006e 0xa4c01983110c66 0x5c01784f9003e 0x35401a806d0396) (w 0xce2308176805f 0xbe00f802f080e 0x3adc577825103ed 0x9244d4404593c6)) (q (w 0x4a4149802f0512 0x9c27c85a7003e 0x3c41bf4027803e 0x12607383a4805f) (w 0x5c423f8a470bc1 0x19dc5584051802e 0x2422035ceeb00ab 0x1ac01b80550092))))) (q (q (q (q (w 0x14441d88a511c6 0x15ac2bf81db02e2 0x18dc27c802f015a 0x76c1ae811e8093) (w 0x15841278243078e 0xdf41f3857d0c66 0xa4c4a78ac90092 0x7c2d38129004e)) (q (w 0x112024c63709f2 0x1242038c670066 0x7c0948293004e 0x101a013c4f90b4e) (w 0x7e00f85cd0aa6 0xce00f82d1004d 0xb6400fc01f129d 0xce23680330b6e))) (q (q (w 0xcc0138a83003d 0x5744cc8114803f 0x38c0d58190804f 0x1d546688b308067) (w 0x225c45783bd1162 0x14659889dc8093 0xef40288bd90a05 0x21141678d6080a3)) (q (w 0x144453880f1142 0x34441d88bcc80a3 0x296415182a700a2 0x370c13585170092) (w 0x184c24c80328093 0x9c03a83cd070e 0x9ac1258049194e 0x13e431b826904da)))) (q (q (q (w 0xcdc15182a71b86 0x4d4149801f0b6a 0xca013c21d061a 0x150c1f486ad04fe) (w 0x2ed424884951e5e 0x13e431b86130c22 0x11a4233803a8067 0x9ec30980ab00ae)) (q (w 0x1d41e681bd0702 0xee00c830d09f2 0xcc01d8c451151 0x145c1bb863703da) (w 0x87415182a71b86 0x7c2da80270032 0x9e00f87270526 0x370c01382210e4d))) (q (q (w 0x1c9c00f4027803e 0xcbc19c8c868067 0xa4c2da8337004e 0xc22013c01f1b86) (w 0x370c01382210492 0x9e00f8727003e 0x133c5e6827b1eb1 0x2d246728149002e)) (q (w 0x5c02980171992 0x9c00f8dc309f2 0x18cc2bf87268077 0x370c149803b068a) (w 0x944577403b803e 0x67449940499d6e 0x29640da4051826a 0x5fc7ac40558eaa))))))) (q (q (q (q (q (q (w 0x15e029814919ca 0x2d22036ccc9056a 0x9c27c8cc900ae 0x1be365877880af) (w 0x370a039c0ed00b5 0x15e00f805704d6 0x14c5a480c3198d 0xdc6648ce50146)) (q (w 0xec01384f900ae 0xa4c024894e80af 0x15e02b801f1b86 0x1ee2bf82490c65) (w 0x1e22042c2930e4e 0x1dbc3bb876d0162 0x9ac3b1408b8ef2 0x2360518097006e))) (q (q (w 0x21a46c084030e59 0x2360a480b1011a 0x2c8401b826b0ea9 0x2efc35988f70fae) (w 0x2360a4808d116e 0x9b41358b1900a9 0x211c42b8037099e 0x329c1dc808d00be)) (q (w 0x214393808d8c6e 0x9fc3a440a989f2 0x140c5598405106e 0x2b605180be8157) (w 0x1d22058c1930751 0x31624280b584d6 0x3140588bcd0169 0xdc13688370806)))) (q (q (q (w 0x19fc4f48a19015a 0x2ac37e86f30dee 0x20f44118833099e 0x20b43d98825105e) (w 0x1d4a054c0850152 0x2c8405180ab8532 0x1acc5df40ad8332 0x13e405680b191ee)) (q (w 0x8540ee89e6815b 0x1914347869b0366 0x2aa05ac19b01d6 0x2d2055c0a3012e) (w 0x8d45df86b31232 0x399a05ac3190a8e 0x279c294862b007a 0x33642458062807b))) (q (q (w 0x21743e288a103f6 0xf401b40639132 0x27a44ba806304da 0x2d462086b30d72) (w 0x66c0758c3b0da2 0x5040a280b10156 0x211444e8319015a 0x217444c88a71056)) (q (w 0x169c05488970f8a 0x1c9c0458547058e 0x228201ec4f9010a 0x1acc04b88971d1a) (w 0xd7c02a83b9011a 0x1c9c1368ca704d6 0xec02b803d0032 0x13e400f8dc3004e))))) (q (q (q (q (w 0x16d46cc40558c6e 0x152031c1051b72 0x20ec42a80558632 0x64136806311d6) (w 0x370c013803b007a 0x16e2042c01f00ae 0x9b403185e100aa 0x9c01d803d0032)) (q (w 0xd0c00f80571b86 0x16d416c4055810a 0xf40828055151a 0x370c013803b00ae) (w 0x9c4013c01f0526 0x2aec5398bbc8077 0xddc14985cd15de 0xf6013801f0a2e))) (q (q (w 0x31e46284055929e 0x1bf45a481350d76 0x133c74c80c3179a 0x333c7ac8cc9012e) (w 0x1546638ce500a6 0x20b202bc03b09f2 0x22b43aa88b108fa 0xf447f4063912e)) (q (w 0x52423e8aa511ae 0x81c37d4085985e 0xb9a045c1e705ae 0x11fc27c834b010a) (w 0x22c2f085b902de 0x15c01a8a1300c6 0xec00f802709f2 0x143a01dc02704e6)))) (q (q (q (w 0x1bcc28286910186 0x35ac2dc88f70146 0x5c42da871b00af 0x32046e0867101ce) (w 0x253c00c803700be 0xec00f80270526 0x4d47b1856480c7 0x1b42d289011242)) (q (w 0x28c2da8bb50af2 0x18dc14286110c2a 0x7c28b837709f2 0xf40138abb0a76) (w 0xec00c8037198e 0x9c031804f00c6 0xaac2bc834c809f 0xc640b240638a76))) (q (q (w 0x5c4486896b1b02 0x32046e080a301ce 0x17c3648019050a 0xff4031803b006e) (w 0xddc28b8027009e 0x81c2d24063803e 0x14ec4a7406d8c6e 0x253a042c02700c6)) (q (w 0x15e40318085069a 0xddc02783fd00da 0x13e00f80270a2e 0xe666780391381) (w 0x18e41086cb0f11 0x18f2036c06f1021 0x1ebc26780bf0dfa 0x144c025880f1012)))))) (q (q (q (q (q (w 0x331c031806d0072 0xdc02a80a309f2 0xe6027803b0032 0x289c302852311a9) (w 0x18e20180a316b2 0x18b40b2856b00d5 0x18c09f85b50546 0x13e4051847f0696)) (q (w 0x7c0b8805f0526 0xdc01c804f0032 0x34d201ec03d0076 0x26d2031c6130fe6) (w 0x16d416c82d708d2 0x9c0e5801f00c6 0x15c201847e80c7 0x159202bc05f02e2))) (q (q (w 0x15c560822b00ea 0x16fc2f283870b1a 0x18dc073846d101a 0xdc00c803d0396) (w 0xe403180270076 0xe416c801f009e 0x1814783850280d7 0x1a420186590dfa)) (q (w 0x5c402b80e70146 0xf4031806b0546 0xdc027803900be 0xcc27c803b0032) (w 0xcc14180268067 0x9c13780188073 0x5c02a403b8066 0x7e00f87270066)))) (q (q (q (w 0x9e0198281004d 0xac440b852117f5 0x9c7ac8b77012e 0x1bf4379867f13d2) (w 0x133c66780f91566 0xcc00b803b0072 0xe600b8052804f 0x13e401c802719c9)) (q (w 0x332400f8033002e 0x301200fc033002e 0x7c1498a710592 0x16fc2308bde804f) (w 0x5c4019c01f0ba2 0xe414d8cc88073 0x6843d54039803e 0x3b45528f230ec6))) (q (q (w 0x1ef43c48365064a 0x11ec23084990572 0x9c5ef88a71042 0xee01c801f09f2) (w 0xa4c01d8a451e39 0x175478e403b803e 0xee00f803b0ba2 0xda01ec5d1129d)) (q (w 0x9dc7ac8b491d0e 0x1bf433f8543050e 0x125423d81cd12da 0x2f7c23087bd0cd6) (w 0x7c01c803b129e 0x253a01dc4f900a6 0xca4387404f9366 0x3c7476089d70c16))))) (q (q (q (q (w 0x13c2e285d10baa 0xec01c801f09f2 0x7c217829e809f 0xce019894e80ab) (w 0x33940298c0d1691 0x184c23d85010dea 0x174401c8033053a 0x253c0138a1d003e)) (q (w 0xca441e403389f2 0x24202bc9fd0f22 0xcc1888057053a 0x174402a802709f2) (w 0x3c8a013c01f129e 0x1dbc3c980ed1766 0x9c2e88807108a 0x7c27c804f129e))) (q (q (w 0x34ea013c03b0072 0x83c37a40338baa 0x3394663896d1692 0x1c44a7861308f6) (w 0x9c019803b0072 0x7c14e82bd0526 0x13e033818a8077 0x294051850b006d)) (q (w 0x1ef420d8c6b00a6 0xc2c09a83090112 0xc2c4a78c6b041a 0xa4c019803b066a) (w 0x13e400f8039004e 0x15e5a68b4880ab 0xdc7ac8279199d 0x2acc2028b491dd6)))) (q (q (q (w 0x262433f86f30a06 0x16fc20d80570dda 0xf402a80390076 0xee27c8053003e) (w 0xec03884cf19c9 0x7c01380330072 0xb8c4aa40278526 0xb62019cf070bd2)) (q (w 0x9c00f829b08da 0x1bf433f82ea8077 0xf60d58217009e 0x724287813d01ad) (w 0x1bcc2808d030d22 0x2874175867911ee 0x10e418e8570809f 0x1b0c3df861b06da))) (q (q (w 0x143c2cb84a903be 0x172c1d086910392 0x26c44f88b970a02 0x65c47b86f30cf2) (w 0x20c0c781350066 0x39c406803d009e 0x3a0439b82d90166 0x170c2e282c30baa)) (q (w 0xec15c85bf0e7a 0x9c00b829b02fa 0x13e4149801f0072 0x2b5a013cea5003f) (w 0xf542b440338632 0x24c404740398ac2 0x5c4bb403b93ee 0xf245be403d941a)))))))) (q (q (q (q (q (w 0x15fc50f8d1e809f 0x15e201883680ab 0x17e2e88af9197d 0x322406581bd0b85) (w 0x2b7c1e484730982 0x18e00f83ed0856 0x19e06980d112cd 0x29c408d84430b7d)) (q (w 0x219c4cd40698baa 0x246e1801303ae 0x26034800f03ee 0x140428284011d1d) (w 0xe7c406894e80d3 0xf0c2498bb50896 0xa34649872700c6 0x2e6c03a813505f6))) (q (q (w 0x21b445d83ed0982 0x1422035c42b09f2 0x20340dd894f176a 0x398c53f83c9019a) (w 0xa3417d813514a6 0x17142dd85bf0e4e 0x10ac03584c90c3e 0x263c43688bb09f2)) (q (w 0x28e417e406b9362 0x17bc436406f8c42 0x20e2fa803c80e3 0x240a042c139101d) (w 0x294c00d4089862e 0x1c00f8d0e8117 0x23600f8638800f 0x30b2048cb1f05f9)))) (q (q (q (w 0x2d7c1bf40a592a6 0x1e82054c58f0aee 0x2b32055c8d70652 0x172437140ad943e) (w 0x2d62b684f48167 0x2b7a062c4030f49 0x23400140c79292 0xa069c5f30193)) (q (w 0xc640874027804e 0x7c6898baa81ab 0x35e215886d1176 0xe041c18b9509ed) (w 0x7c4c687270846 0x1bd206dc0d70856 0x1404035c31b00d6 0x11ec23188ad11ae))) (q (q (w 0x22ec17a80d701b6 0x13244a785f710da 0xc16385f912ee 0x17e44bb801b0be6) (w 0x35e16385f30006 0xc5e78bdf1ca5 0x17dc163894f0be6 0x133c1de8ae681b7)) (q (w 0x11ec20d842b00a6 0xc248811d11ae 0x25dc24a80d70be6 0x2d942fb894f0bf2) (w 0x1a06fc2c70b1e 0x38e64585c3019a 0x17e44bb8d1d01be 0xb1c17a85f30006))))) (q (q (q (q (w 0x17e44bb88ad01a6 0x36c069c5f7058e 0xa1c0cf803e81b7 0x1d6201fc5f7145a) (w 0x213406a8b2104fe 0x12446b82f5007e 0x22b42f9800301b6 0x17dc163894f01ae)) (q (w 0x5241a98052807f 0x25dc00f803f026a 0x17cc00182c70bf2 0x18c393403f81ae) (w 0x25dc21580d301c6 0xbd42f980030bf2 0x35c2fb886d058e 0x2d941dc838a81a7))) (q (q (w 0x133c07687bf1536 0xfc07c80d300a6 0x22b406d804911ae 0xb1c4a785f30006) (w 0x108a01fc5f701ae 0x1ac27f40d3874e 0x235c1f684c909ce 0x11ec5da84630786)) (q (w 0x17dc201886d1176 0x38c393803f199e 0xc17a894f0856 0xb1c2fc89770be6) (w 0x2acc1dc8ab480d7 0x13c363814f0116 0x13241c089f309ee 0x18c2118435071e)))) (q (w 0x1c9c03588ed0a12 0xbd400f80e30806 0x21b44a7803f199e 0xb1c2fc89770856) (w 0x17dc45685f30006 0x17e44bb894f1576 0x1ae2f98003058e 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1982578),(3,133605092409491),(4,5132051337499854574891833459310760),(7,1026919682631073931),(9,1026919682631073939),(11,1581239),(12,14966702233),(13,133605495619799),(14,786519),(15,16309280983),(16,76171514118675878886400139),(17,122060220588179),(18,563003285842878523),(19,132505580986482),(20,9150639005139001606187),(21,819735405792378983),(23,626470506440742850864405495988),(24,3825655855),(25,563009333223759931),(26,1004420926685913241),(27,1425454),(28,8781708649256550039720),(29,7158160958848662446218),(30,14362820694),(31,16173719607),(32,1121499123834839191),(33,1139543212648267957),(34,626472924476817994562544238760),(35,1135035763588563019),(36,1139547611231649965),(37,4362526767),(38,138552827887740),(39,8966176086146227085451),(40,66497856833785376866967579),(41,14631223386),(42,76473745663679569763844269),(43,1080966171660525626),(44,40686628233238),(45,4612122917624391098390),(46,1089976666966843414),(47,1121529913650462901),(48,297137347494716231541116469282),(49,73450914502215694894686402),(50,991328),(51,1139547611231117459),(52,123323420671525002857349186),(53,14697324599),(54,819738701508124686),(55,37782916774041237999403034),(56,1597555),(57,37782510941179011878281241),(59,9150666046528579223649),(60,1094498968963309715),(61,139103993299117),(62,9335174031210079281335),(63,864776898751496253),(64,3579082731499056349243),(65,14362820711),(66,981886985562406939),(68,157784281145373),(69,1094496219915960474),(70,16309403863),(71,873798942822842502),(72,37783211921946417352228890),(74,292766964282245137),(76,1121529362753675410),(77,14942159963120948363279),(82,601709890642776143012215996550),(83,8670811983992216232071),(84,9335137998015014084826),(85,1134992874849968189),(86,589330793994077819657841393802),(87,8855486616153982566550),(88,157788307726395),(89,65289927142860375888961686),(90,4612194984016132972636),(93,436899747497435195),(94,123615100178949695544049670),(95,130869909619371662761017358),(97,73446855664506345747865614),(98,1080949678986108956),(99,623996742166783320956839018631),(100,15973671026),(105,999917878962176209),(108,16040878255),(110,9335147005211651268781),(112,95662478245914),(121,35738154647566),(123,14362574876),(124,12215058456),(125,508960090112966670),(141,16376553667),(142,76473745663681218024734920),(145,4612231007314721120316),(147,76473561092587312500113473),(155,166029410197518),(165,1860211500661465122),(176,999919526887243932),(181,193528878342224),(182,1135012671898681500),(183,16107307089),(185,12885426231),(186,1094478076094898315),(188,58829979476015),(189,9187573047676252905653),(194,121508719665298),(195,120410953146515),(202,139104932774081),(210,1292591923504832554),(219,873790146729820294),(220,873792345753075846),(221,873796743799586950),(222,124804368777350),(225,14905419600110310195234),(226,1094477526070509718),(227,873793445264703622),(231,1558304301049856059),(241,1135009920837574749),(242,481935193276629006),(247,95668787273862),(250,12765709902292852555850),(252,68916852234211894783967389),(253,1080983763846643793),(254,1094506113641406611),(258,1094498968694907027),(262,1022419930287661190),(265,163425616307353245215308726278),(273,10201489432),(275,8965959893570219761815),(279,139104395731126),(280,1982678),(281,1053944578930204810),(285,1414190210337841178),(286,76473745663674068514472104),(291,102816619511955),(301,7158178974346683531402),(304,864759854039490618),(306,118210050842771),(325,37783101309056311880015901),(328,1094477526070542490),(330,7383693401798483610300883088785451),(332,11611021358),(336,136901748514982),(340,837769598330101906),(342,1089973376486105234),(343,9334921798841533825192),(347,517249969341432039186687935647780430217282),(349,13023964328121953173595),(352,100065222246415),(354,8966135553199758074039),(357,16644915306),(358,122060623503573),(362,100616455241779),(367,73148203422956718444920966),(368,7017998479299053705291418459914246),(375,71939498793112199188775054),(377,1099011914909606109),(379,28723126332),(380,1080966727188471920),(386,9150670558927856992456),(393,999917323769503767),(402,1135026965348057115),(408,37783175050993310567456782),(417,16912449657),(421,16644784218),(424,999899731583770721),(426,98968060395688),(429,10201260056),(433,1139547609620979900),(440,100954161428872561898864654),(444,1012672734756945604285812719641),(450,73449143448125039587704966),(452,8965964399369407094918),(456,13024225557238151340058),(458,12027736550504451858438),(460,13423403142),(461,16913465468),(466,100617059377302),(469,5050884559070496112407118083448967),(471,1121499123834757255),(477,517249969260297448407461202620828797698114),(480,12175328519691929477130),(485,9298212957725321977899),(487,8634076146023963771018),(489,11585361481450729627674),(492,122060287795286),(494,1058470171944280203),(502,1094495670428688586),(515,1139547611231699154),(517,1094507216642728117),(519,4169450602747582955537),(521,9187573043827760636039),(522,1085496717511073962),(524,104580938887782971285930043),(526,1085496715900305582),(527,9150661521487938240609),(529,999917878962176200),(537,981902380739747986),(538,1049460773465284818),(546,103908211081230),(547,5132014197485250359046098486165518),(548,986391134678147211),(550,75264635282036515348824258),(552,53332153073678),(555,226506979418189),(556,1360145915297783846),(561,626472924476817990714052501698),(567,4612194984015327404092),(568,133603750527158),(575,16644964464),(577,136353804386393),(578,19193315345),(580,1053898394005102639),(585,8412692696941886718105),(587,23689961532),(589,61146921975063847792725458119500824610),(592,199568944537692),(601,12885844032),(617,999917324843294803),(621,1139547611231813799),(623,2515266406971510306941989988876316),(624,9335079443522806939842),(632,9335174029561348718773),(643,4169401060403439853593),(644,1094495120471548039),(646,1982691),(666,73449401725068867697614982),(667,13282196222757367775272),(673,131957033337000),(677,13577366650333239771233),(680,13356005721448725102683),(685,15906463915),(686,100955858475349576912601102),(687,25841342005262),(691,35738154614801),(695,123314123386405014953541657),(696,277331515939597768003812868140),(697,307042076882487431396084695084),(698,14027382918),(704,8929282590301354418349),(706,616563056342643179739413627014),(709,1135039063197065312),(716,508966138500882520),(732,16644522042),(736,1950094376806309913),(739,122407096840666035289022479),(750,76473598022154291630325941),(752,16644571200),(753,130306959876193),(754,1135043461982617780),(765,15053083658781287170102),(767,1085469776858456122),(769,549710667369743574253500448782),(782,73450656243292862095245459),(789,183623811121199),(794,563008783803703313),(797,14351864145614343323654),(798,1585399022444314678),(799,7158178969948368552070),(801,14631485530),(803,15089733908562725388294),(805,508966138030858300),(806,67103500542408130997485714),(807,3547451),(808,37783101309053563839332412),(810,76473745596113478644940969),(813,8043645193034236928064),(815,16913186940),(817,684603224963620951),(819,76473745663672971284521112),(822,211692274780913678),(827,3023135),(830,3514655),(831,3547423),(832,157792602693688),(834,14499591248083033849922),(835,2434136767347830231678982132613144),(838,136903694917843),(842,3481903),(844,118209782390931),(850,8855405529915917942896),(853,68916963058801972490772634),(855,3350845),(856,80273610948675),(858,508966136889688078),(861,3547457),(862,3187015),(863,1139547611030003880),(864,14647165200672710262850),(865,193520556793933),(866,76473450479738993033724076),(867,80273610948710),(870,292764765796032537),(873,508966136890081294),(875,3481935),(878,118209782341767),(880,3948017612972710477883),(883,14020647011082119643196),(885,3514715),(887,1085496717980950733),(888,1080944184179867760),(892,1099011914909311159),(901,3579082731498519478331),(906,1116972981198831736),(909,1139544862318485724),(910,1053922586415644778),(913,626472924476876542457144828104),(915,1917155),(923,133605092679827),(926,1121529911972389045),(927,9298280542513843822759),(935,37783211994004011390222362),(952,131957436268591),(958,121510666264714),(965,481935743770640398),(984,819735405792378934),(986,837749804301860922),(988,864771402066083904),(991,481935743770910742),(992,2031858),(993,963869287847886934),(997,80273610948704),(1003,1288149346638323759),(1005,508966136890007612),(1009,133605831188693),(1019,999917328870719511),(1021,1094477526070575272),(1022,139104933011696),(1024,76473450479738993235148974),(1057,999917328870596758),(1075,133605831123122),(1076,43985431379982),(1088,1134987379708313724),(1092,9664389136),(1118,846779546028318867),(1142,1094495120471548102),(1143,1504264404458881094),(1147,3383583),(1153,19260776508),(1155,157236270161942),(1160,102261024579611),(1161,3383599),(1165,139104932790485),(1171,942176),(1173,7158178974346951868550),(1174,2031845),(1175,100617059221639),(1176,100617059246215),(1182,100617259638807),(1185,1753209),(1186,2031830),(1187,157236270161934),(1189,16644751542),(1190,1491065),(1191,2031798),(1192,1360145915297783822),(1193,8965991420966902775942),(1194,14630723674),(1197,40686628061198),(1201,1139543212648366288),(1202,136904768675993),(1203,1139547611231568050),(1204,9335137999664885547210),(1205,35738154614798),(1206,1585335794821455960),(1207,25841342136342),(1208,1121530463808848073),(1209,963850593868234838),(1210,3514721),(1211,14362787926),(1212,35738154647569),(1213,1425423),(1216,472934591091826702),(1217,157786428899408),(1219,707150362641645626),(1220,3383643),(1221,2892123),(1223,3416379),(1224,2580767),(1230,122060556427459),(1235,125356406562984),(1237,3547439),(1240,3416445),(1244,14315123807345938333762),(1247,139104933011672),(1254,1121530462466654360),(1255,67102135172563114608607318),(1256,68916963067816319242567830),(1264,133605830647955),(1265,1139547611231699122),(1267,292766964282343438),(1268,3383631),(1270,436897547735842833),(1272,3416411),(1277,76472970648196653763477643),(1279,837755299443515453),(1281,16107069552),(1288,102265051201563),(1290,2040037),(1291,626471110534501579180253347979),(1292,3481969),(1293,233653805056080),(1294,138553096110173),(1296,3383659),(1298,94905289007684416478355482),(1299,292764765259087886),(1300,626472924476854024459007885506),(1301,1292583126337929242),(1303,9187564047075276095689),(1304,4611978784841914466318),(1307,1491059),(1311,1139543212648317098),(1313,3481963),(1316,3416427),(1319,122060489121946),(1321,1094495120404332698),(1323,999917328870465671),(1325,508963939007823952),(1333,8966117539351138853014),(1334,9335110971468977643707),(1338,999917328870744214),(1340,1661884892717637646),(1343,999919527894032538),(1344,157236001456153),(1345,1094498968359362743),(1346,4169401060405856059451),(1349,1292566082363932698),(1351,8634076146574324023500),(1352,157234122432526),(1354,13356005721448725102666),(1359,4462655056206179551408873255616652),(1360,13578244856659025985601),(1361,436897547735482382),(1362,53332219740177),(1363,157234122432534),(1364,12765709902292852490266),(1367,827011049595584464770527141962),(1369,193521630584924),(1370,194069171617862),(1371,436897547735875654),(1372,436897547735482390),(1373,136905506873557),(1380,1094498968694874259),(1381,1067415241073893464),(1383,14161469587),(1384,9335052420824926757018),(1385,106115422724249),(1386,104580717454782197068726298),(1390,23689642006),(1393,8634076146574324023435),(1395,3579082731499056414794),(1397,968374537145081902),(1398,21543215118),(1399,1139547611231781084),(1400,16175161566),(1403,136905573965977),(1404,1121529913046130869),(1407,999917328870596743),(1408,7784962898852928225354),(1409,15637995654),(1410,133603213631638),(1412,43985162944526),(1414,614085362801592058547415859383),(1415,8670969634721743126733),(1416,9298276039463033012434),(1417,8191340772507713495179),(1418,74962293209729256813887688),(1419,436899746759131150),(1422,8966171584196203208917),(1425,68916815340722098231640220),(1427,783685163397120059),(1428,9335079443521531822237),(1431,1139543211641249949),(1432,43985431379985),(1434,1139540462862344379),(1438,41875550224940676663520618621694238746),(1442,1139544860908806301),(1444,12483739706),(1445,8458388799046729633384101302468634),(1446,1558296054712647739),(1450,139104932921525),(1451,999917878961684563),(1457,73148203422957272563351750),(1458,15704965226),(1462,12802864578875546091543),(1463,1139544311555612853),(1468,16175054894),(1469,4612208489316651565116),(1471,8670969634721742938251),(1472,8670960626972128403595),(1477,29059375130),(1478,1139516821147566234),(1480,8891983724304019447867),(1481,1135043461982617789),(1482,76473450479736795956920521),(1483,436899746758737942),(1484,1139543212648243401),(1489,132504104648720),(1492,133603213631654),(1493,8412710713539151020189),(1494,14020646961053199835196),(1495,4612172460518827057181),(1496,1139544862318362829),(1498,9187505488733838868674),(1499,9187505488733100589209),(1500,136905372664009),(1505,783695060746641467),(1506,481938492549734414),(1509,842273747780214938),(1510,53332488175633),(1511,136905372663977),(1513,1085487369044500570),(1517,106115489833105),(1518,1026942225639629000),(1519,136905506881717),(1520,139101174456480),(1521,3579082731498653745226),(1522,8966176086144348250251),(1524,1121529913046376658),(1526,8966117539350199099539),(1527,228706002673756),(1528,851282596369686674),(1530,73450176591902205642440883),(1533,62129387085916),(1538,139104932790453),(1539,1139547609687883957),(1542,126039482375448200147861563),(1543,1135044011537268916),(1549,9335151511563211907253),(1552,57128644878783260614418486),(1555,12988012083499219157006),(1560,14020088505352482938909),(1561,1558304301117038618),(1565,15089733922307694616582),(1567,14942272563556993163270),(1569,819754099772031030),(1572,1139531114798727325),(1574,133605831155925),(1577,981904030141407378),(1580,1630361895557619754),(1588,601707171482019217629267410998),(1589,1121529913046163637),(1592,226505905635416),(1604,873796744135131270),(1606,14564253830),(1607,999917328870326406),(1609,1094498968963571890),(1610,1094498968963571893),(1612,73450582456316567458594962),(1613,71938244391981243870298246),(1614,1135039063399309484),(1619,130857655943341),(1622,72846451619420630209118346),(1633,14362869824),(1634,16107880560),(1635,12886392896),(1636,1491040),(1639,16107618416),(1642,14362787943),(1643,1753270),(1644,193521630584920),(1645,119861130215514),(1646,1080966175620202523),(1648,1585335794821431325),(1650,16912924796),(1651,1504264404458881038),(1657,68915929924028158407205010),(1658,837768498281513018),(1661,824256600088977543),(1662,102816283992218),(1669,1504261105521393734),(1670,1504261105521393678),(1673,1121518367436062921),(1675,8892357580805304238225),(1678,16175194339),(1679,1139547611231781052),(1680,106115422920864),(1686,8670969634721742692491),(1689,1139547610761617589),(1691,3947895998738931769358),(1692,8191345281055680061597),(1694,76473745663678469447049394),(1702,15772401839),(1713,1080963972637270070),(1715,869294795721416758),(1716,9298276039463032750258),(1717,19193520150),(1720,119311374590104),(1721,119861331779735),(1722,102265051635847),(1723,12482961466),(1730,4929100957977402469016370397888576),(1737,100617260589203),(1738,4612194984015663169596),(1739,1026919682631098536),(1740,1121530463741468822),(1745,136904768463029),(1756,118209782366361),(1757,238056548720654),(1761,124806650757288),(1762,8412557571359201657000),(1766,1099011914909573335),(1768,4612194984015662907421),(1769,123615100178949695544115210),(1771,8191345281055143190685),(1774,8670969634171383144587),(1775,68915671624569631903293594),(1776,1090000867967975594),(1778,1094478076094898346),(1779,133603213631623),(1781,8412557571358731853959),(1785,1058470170803429546),(1792,76171366630310925731004551),(1794,1094495120404078731),(1800,80273610948723),(1804,14630674522),(1808,12483190842),(1810,139104933011688),(1812,1504258905759604750),(1813,15704416362),(1824,98967590600800),(1830,409860004838195214),(1833,98967590600806),(1841,8966144560948835467414),(1842,508960090381213718),(1843,183623408468015),(1852,3154427926),(1856,138555110088899),(1874,16175055023),(1882,1414163272303001629),(1883,1139547611231649980),(1906,824208763950432315),(1909,157236270161967),(1910,193528878473313),(1918,1360144818738946062),(1951,76473745663672971553325268),(1954,626470506071704371203474423965),(1957,1085492866602918033),(1962,76473561169208987493032109),(1964,12214992912),(1967,292766964282376209),(1975,8781713157805120503947),(1977,1080969470195408960),(1979,7158160957197448724614)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576109 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x333c45684cf1509 0x26fc46b8053007e 0x17cc00185f700d6 0x16a06ac2c7129e) (w 0x35420d847301ce 0x26fc46b8053003e 0xc2fc897700d6 0x22b4201894f0be6)) (q (w 0x17dc163803f199e 0x126403980f881ab 0x333c201806b00a6 0x253c06a88ad007e) (w 0x17dc16385f912ee 0x16f46d18bf480e7 0x1664393852b080e 0x3adc2e6856b0afa))) (q (q (w 0x22b40398ce515de 0x6c06a847b176a 0x17cc00185f912ee 0x253c01f8ccf05ea) (w 0x17dc43688bb058e 0x10bc5f8403f80d6 0x3adc2e684070b7a 0x1ce33188ac80d7)) (q (w 0x1b74046841f1169 0x3562748dd6811b 0x13041dc84c9162d 0x5ac25f40d7898e) (w 0x21a447b83b90de6 0x35e06b81350332 0x15ba06dc55b0c65 0x41c3dc40bd817a)))) (q (q (q (w 0x1b9a06fc0170212 0xd6c3ba40e38632 0x132c26689b881db 0x3d6649800281e3) (w 0x335a083cc0d0005 0x6544a5410f802e 0xdac7334111802e 0xa089c6d706d2)) (q (w 0xd0427841158b86 0x47e2ea8c1a8233 0x1952090c9670005 0x3012092ca15176a) (w 0x1c0014129976a 0x9c413582ee800f 0x260c242412b8c6e 0x15f4094412d880a))) (q (q (w 0x75408c8d330222 0x4c621580028233 0xa09cc5a70559 0x1744001413f8536) (w 0x53e2dd80028283 0xa0aec5bf0005 0x16d4001415f92a6 0x5962d9800282c7)) (q (w 0xa0b3c5cd0005 0x10a4001416b8ba6 0x5de218800282e3 0xa0bec42f0005) (w 0x173c001417f8546 0x62615380028307 0xa0c5c2a50005 0x169c286418d94a6))))) (q (q (q (q (w 0x6465418002831f 0xa0c9cb110005 0x714001419595de 0x67e39e8002833b) (w 0xa0d0c5a716c5 0x219c00141a98fc6 0x6b647680028357 0xa0d9c4630005)) (q (w 0x2f7c00141b58e46 0x7263fd8002838b 0xa0e9cbed0005 0x326400141d7989a) (w 0x77664a800283b7 0xa03ec07d0005 0x31a400141df98d6 0x7b64f1800283c3))) (q (q (w 0xa0f8cd690005 0x142400141f39b0a 0x8066e6800283ef 0xa103cde70005) (w 0x3794001420f8df2 0x85e5d48002842b 0xa10dcd1f0005 0x169c700421d9d02)) (q (w 0x8b67128002843f 0xa11ace050005 0x398c00142399452 0x9162d38de08487) (w 0xa124ceb70005 0x2dbc001424b937e 0x93e57c8002849b 0xa129c5a70e7d)))) (q (q (q (w 0x169c11842579a7a 0x98e2d387c08463 0xa133c6670005 0x2c14001426989b6) (w 0x9de564800284e7 0xa03cc0790005 0x169c16f42878e6e 0xa3e50b80028513)) (q (w 0x1602149c61d0005 0x278400142978b4e 0x6e00d80028537 0xa14ec5350005) (w 0xfb4001429f963a 0x5d60ba80028547 0xa06ec0dd0005 0x1ff400142a588e2))) (q (q (w 0xa461488002854f 0xa155cf3f0005 0x46c00142ad880e 0x47608e80028237) (w 0xa113c2270005 0xbcc00142b18816 0xae62d38c0e856b 0xa04cc5a70131)) (q (w 0xe2400142bd870a 0xb0e2098002857f 0x1720fec1fd0005 0x5ec001405d8b4e) (w 0xb265f4800282f7 0xa024c0490005 0x154001406780ce 0x8f611e800280ab)))))) (q (q (q (q (q (w 0xa031c0630005 0x17c001408b8116 0x116022800280bf 0xa00fc01f0005) (w 0x814001404f809e 0x260048002840b 0xa061c0c30005 0x234001406b80d6)) (q (w 0x2960528002811b 0xa167cbe50005 0x31c00142d194d6 0xb4e55d8002818f) (w 0xa162c2c50005 0x7c4a24003823e 0x4c41e7411f84c6 0x9c4135800e85af))) (q (q (w 0x18c42c185dc801f 0x5ea0eac1d50c66 0x73435f42df8e4e 0xb9e00b8a3685c7) (w 0x205a175c403156d 0x572179c81f0bd2 0x15ac01942fd851a 0x8040b3894e8603)) (q (w 0x40e08187ca8617 0x3d414d80cd0485 0x2ed44a740cd83b6 0x29fc40a880b03b7) (w 0x1d1a14dc01f0262 0x100c202881b1e96 0x2ad4281431b902a 0x6b41c788110636)))) (q (q (q (w 0x63426483b90536 0x774098801f0982 0xc86393829b81ea 0xc2c4108add19c1) (w 0x34e4260878f026a 0x4c400f847901ce 0x3340d6881108f6 0x3774190430b902a)) (q (w 0x29fc5da81f70f62 0x624098801f1016 0xc8640a80cd01ea 0xb0405b8d67034d) (w 0x39c0498479005a 0x1bcc47b81970332 0x7dc161847b0a02 0x13dc0f083eb07de))) (q (q (w 0xc8409a815502b2 0x774098801f0326 0x6a42648815019a 0x1bf45c589d0805b) (w 0x2044016850109ca 0x5640f081f708f6 0x20540668131003e 0xb614d81350992)) (q (w 0x11ec408831b156d 0x5641c781e103ee 0xa8c260830b0772 0x3d40ee80cd005a) (w 0xb6098801f102a 0x202c39383c303b5 0xa8c05bc02d102a 0x323416841a783ee))))) (q (q (q (q (w 0x69c3d880cb08f2 0x7c15184c100ea 0x171417e40758262 0x201418f8b7b05f6) (w 0x29c39341a79042 0x3ec05182c10fd2 0x295c5cb87f7071e 0x69c0e98159037a)) (q (w 0x2f743c7808b026a 0x4c400f8bab09c2 0x193c20184c9005a 0x1d44088cd90dfa) (w 0x29e23d880b102a 0x206c053849505e5 0x28c13c87e8814f 0x4d45e681990e8e))) (q (q (w 0x19fc05380b70116 0x11ec40885010dfa 0x18f2045c0750992 0x1bcc618882112c6) (w 0x15ac33c88f71362 0x20143c78565154e 0x1ec46ee804f046a 0x1d426484b70196)) (q (w 0x10d416880e703ee 0x4c400f808b01a6 0x274323856e814f 0xfec28083ff0142) (w 0x23dc36b86f307ea 0x121c1dd40b78cf6 0x1cc428185011566 0x28bc40d40cb8de6)))) (q (q (q (w 0x32c4f488ef129e 0x2a9c3c784e91042 0x35ac3f480a5100a 0x20243d78813016e) (w 0x39c1c780750992 0xe641ce80d30a8e 0x2e42ac83b9035a 0xb40de80ff0ed6)) (q (w 0xf24644815d0b8a 0xb4440580a7031a 0x4c404581f7003e 0x29601687271022) (w 0x206c3f48e651021 0x39c0528d1d01b2 0x1d4264808b05a2 0x3354016c01f005a))) (q (q (w 0x2e644b84075902e 0x22e2bb823902ce 0x28642a5856d1759 0x29637a89b10dee) (w 0x24b2053c73101c5 0x52451540b7942a 0x2e6453883d120e 0x215a065c03f1691)) (q (w 0x213c42888230516 0x10ca069c793108e 0x33e0678d730d1a 0x203c402805b1041) (w 0x14ec4b240d99022 0x3ee05b838c81c7 0x4a0aec0b70925 0x2dc5da4013816e))))))) (q (q (q (q (q (q (w 0x6ce05b81b2834f 0x2eaa0dac0b70369 0x2dc5db41d3816e 0x8e605b8b2883b7) (w 0x3712145c0b719e5 0x2dc6ef429b816e 0xbf605b8dea85e7 0x90a185c0b713a1)) (q (w 0x2dc6cb4243816e 0xc7e05b86aa8637 0xa4a190c0b713f5 0x2dc7a54293816e) (w 0xcb605b8b148653 0xbba197c0b71a2d 0x2dc59142ef816e 0xcd605b84468667))) (q (q (w 0x269a0fcc0b703f1 0x2dc2c24337816e 0xd0605b83aa867f 0x11211ec0b70479) (w 0x2dc7a24045816e 0x2605b8008868b 0x4aa017c0b7005d 0x2dc147412b816e)) (q (w 0x4a605b8128851f 0x332007c0b7001d 0x2dc04540cd816e 0x2de00b8cc88117) (w 0x74417ec2fd0541 0xdb41b581f483a3 0xd1e2fb886a83eb 0x21ea065c2c70195)))) (q (q (q (w 0x17a4435434d8bd2 0xb260b882c8869f 0xd4e42c85f510d5 0x13c4128aa70f29) (w 0x323c35880e7059e 0x20240c38131003e 0x11ec1754359868e 0x21841b5836903ee)) (q (w 0x21fa175c87306a6 0x21bc3938a95055a 0xd4c098836f06b2 0x1b5452486db0cfe) (w 0x21cc1b5886111de 0x21ea175c2eb06d2 0xbae175834f869e 0x28c1acc2790fd9))) (q (q (w 0x4d45e6874d12b6 0x2184175836b06d2 0x1d3402c835886b7 0xd6c12180e7025a) (w 0xbac430836b06d2 0x34b45c0864c825b 0x3409684c915c6 0xd32096c131003e)) (q (w 0x18c1e1886b034e 0x1d321a6c2a306ce 0x3d40ee8aa50652 0x21840fb872708f6) (w 0x4c4260813505d6 0x1ac2175c34d003e 0xd1c40482eb030e 0xa1c40442eb825a))))) (q (q (q (q (w 0x139c0ad4329868e 0x424121819d0616 0xd1c40486b114ae 0xbac0968131003e) (w 0x2f8a096c3530652 0x69a0cec36d06d6 0x6c0b3824b1762 0xd9c2f4887b05d7)) (q (w 0xc2e1a9886b025a 0x21740fa81130dd1 0x7c75287ed025a 0x2184185887f06a6) (w 0x133c125887e8227 0x100c55b819d08f6 0x21741b5836910c2 0xd3c096811310e6))) (q (q (w 0x4b618b8eb48227 0x44e08985ef10d5 0x6760e883af0635 0x7a0fac4f7151d) (w 0x662185ccc30966 0x374a18bc09d028e 0x3162194c11301d2 0x1b5c5218e670a4a)) (q (w 0x211a1a3c3bd0dd2 0x178415688571552 0x5241a38ad50836 0x151c393884d0946) (w 0xd1e1de82110966 0x3dda1a6c01f09f5 0x534106811506ea 0x536103817f02a2)))) (q (q (q (w 0x25ea0a8c42501f5 0x1fa106c0931936 0xc4443188b7053a 0x99e393826680ff) (w 0x65a0ebc1d70555 0xa76089819b0b8e 0xc32021c0a90085 0x1cc44540a98676)) (q (w 0xaae36d8c2680e7 0xd3e30a82030541 0xbce5e5833705e5 0x13b419e8087153d) (w 0x185415c81a70922 0xa8413286c70406 0x2f2c4368035075e 0x4f441987a105e6))) (q (q (w 0x28dc27c889d0292 0xd609a823104c6 0x25ca017c043005d 0x57c0f080f500f2) (w 0x3d413b81ba8087 0x17dc021803d005a 0x7a021c5f50bde 0x84495401f9406)) (q (w 0x333c0688d928043 0x333c5018292810f 0xb5a043c087198a 0x264409640d189f2) (w 0x7f431c412d954e 0xef414a8c58827b 0x65c18b832883c3 0x80e07f847283fb)))))) (q (q (q (q (q (w 0x137a132c1130c8d 0x44c36042778226 0xae608989b8852b 0x18ea16bc1130d09) (w 0x44c15b42f38226 0xcde0898c3e856f 0x84a1a9c1131875 0x44c2b842138226)) (q (w 0x26e089809a86b3 0xeea1adc1130ae5 0x44c05f435d8226 0xd96089856e817f) (w 0x1a1a0a5c1130295 0x44c03443678226 0x3c608980f080d3 0xa4205ec1130179))) (q (q (w 0xd5c1058113829a 0x72c07382bf0cda 0x238c0ec8269039a 0x81c10b81c904e6) (w 0x214417c803705e2 0x1a046b5414d802e 0xb640738109057e 0x214401b80a3029a)) (q (w 0x333c00b82f902fe 0x333c0bf8db8829b 0xb420a6c14d0f06 0x5c0f9426989f2) (w 0x1d245d7874083e7 0x28dc0668cd685a3 0xda627c865e85e3 0x3321b5c1310981)))) (q (q (q (w 0x17bc46b40cd840a 0xdb64978ce4840b 0xdb61b6810919c9 0xc96023832512b5) (w 0x235c2fa80271129 0x29e44c0859e804f 0xdee0e581c886df 0xd5c089820b12dd)) (q (w 0x7640f780e7039a 0xdec10b820705b2 0x7be01b801702fe 0x5fc10382bf05b1) (w 0x65a0f7c1ef057f 0xc4414881351206 0xb6415f80e7044e 0x7bc00b885702fe))) (q (q (w 0x263c16a82fa83df 0x188216ac1990cf2 0xbca11dc31d0476 0x4ca18ec0f1013a) (w 0x370c01c413383b6 0xdee20180d68073 0x17bc36382bd0055 0xc64052402b8d8e)) (q (w 0xab43e58cd91102 0x17a41ec887d08f6 0xa9408a81f30bea 0x1c7437881cb1c22) (w 0x6f42c985910466 0x18dc36381b906ea 0x157a0f9c02b0f6a 0x17d44e780a301ce))))) (q (q (q (q (w 0xdc2f782a50d8e 0x82c31b802b03e6 0x251a015c6c70372 0x25ca0dcc4cf1306) (w 0x1b1c2fa85ef0192 0x13a40b0402b8056 0x8a47b740c9933a 0x301c276812882c3)) (q (w 0xe8c03041298692 0xd7c1b08cd90566 0x1112030c6b30de6 0x8e40ea41f381ce) (w 0x50c17941d58692 0xa140948e528467 0x98c43687a1165e 0x235c27c834d0bde))) (q (q (w 0x1d6427c834d0bde 0x25b426484d1003e 0x13e41a685ef0a02 0x3a418e82e08253) (w 0xd40cc81970142 0x3a620085ef0fa6 0x8e60cc80a105c1 0x1bcc33f898901d1)) (q (w 0x13e41a681290dfa 0xd342f7803481d3 0x17bc3ac412989f2 0x2a8c051803704f2) (w 0x7c27c834d0252 0x24c095401f81d2 0xb62074c0a3006e 0x3a417182dd04a6)))) (q (q (q (w 0xd4551819701ce 0x1bf433f811f0eb2 0x7c2cb8cd90806 0x7e27c834d0bde) (w 0x17bc00f80351549 0xd8200fc4f9069a 0x1aec33f819b022e 0x167411f806081d3)) (q (w 0x4359835f0b3e 0x1af40cc839511ee 0x1b0c28182b9094a 0x1bf439083f907ee) (w 0x122c24380e90db6 0xd6c2ce40018806 0x3a636d87211a16 0xba408b89070655))) (q (q (w 0x1aec33f835f06c2 0x19dc0cb40e981d2 0x99429b81430b3e 0x3a40df81c10652) (w 0x1af43578703072a 0x1334078836505ae 0x122c24384cf09a2 0x4050809d0806)) (q (w 0x18543f0849a81d3 0xd7c1b082e905da 0x1bdc29586bb1432 0x3a42818bfb0dfa) (w 0x4a6201848b08f6 0x4ae281898b05c1 0x4a62f385ef0251 0x234446b8969119d)))))))) (q (q (q (q (q (q (q (w 0x7061dc81bf831e 0x27c436b84ad1a16 0x65c21086790cf6 0x133c04e80bd05e6) (w 0x2c2424580f1099a 0x8fc0a38232847f 0x122c07886bd072a 0xfdc68681c081e3)) (q (w 0x3ac0cd867b0dae 0x17bc31b80f10142 0xd3400b830b0252 0x7c267845509f2) (w 0x13e41a685ef0fa6 0x1f4c01a823881d7 0x1bf4379867f1312 0xd342f780eb0a06))) (q (q (w 0x3ae00f848b09f2 0x16ac1dc835d037d 0x26c42548c330956 0xd40fe867913e2) (w 0xc2c09485ef0c6e 0x115427c834d002e 0xd94245848709fa 0x1f4c00f80eb07fe)) (q (w 0x28dc27c834d0bde 0x17bc44e84f9069a 0x17bc45c84f9069a 0x26200fc4f9069a) (w 0x12645818475159e 0x64082893112ca 0x7c27c834d0446 0x21140a48822803f)))) (q (q (q (w 0x28dc00f811e806b 0xd3200fc4f9069a 0x7e00f84f9124e 0xc7a075c0ff0205) (w 0xf1c65340f1878a 0x6f40dd81f08207 0x51e39381928253 0x11e20c9c4990495)) (q (w 0x3fc00341bf803e 0x3fe2be8194800f 0x13ea0e0c01716c9 0x17d403941f1803e) (w 0x7f600f877500e7 0x8c210cc219006d 0x5641904223803e 0x55c0ac81c68467))) (q (q (w 0x86103802119fa 0xd3c3e1824b03e2 0x25dc01e885b038a 0x7c241847b0902) (w 0x22120fec22303fa 0x1ce00f81fd00e6 0xd7a0fec8630041 0x28c4b54239862a)) (q (w 0x43211fc31901de 0x5dc7aa827305fa 0x47c0b3812104ae 0x7c4bb803d02fe) (w 0x89c4b7803682ef 0x76408682470416 0x47c17e82a105b2 0x7c4bb803d02fe))))) (q (q (q (q (w 0x47c0f881770042 0x7c4bb803d10b6 0x8407382728043 0x88c00f8977007a) (w 0x12bc1d980088043 0x7140cf8b551ae2 0x2608f801f047a 0x14ac0ca8acb1989)) (q (w 0x22b411689cd0116 0x46c039801f04ce 0x1c9a0bbc11f02ce 0x12425882b500aa) (w 0x18dc0b381770012 0xecc07d4009823e 0x67c6b8861102e2 0x394c43681c50282))) (q (q (w 0x2222024c11f003e 0x8fc01b82710ace 0x17d407788330632 0x8fc136803680ab) (w 0x3362077c0211066 0xc640778cc5092e 0x15402488ad1066 0xda41858073003e)) (q (w 0x88c01085f50012 0x7fc150405583e2 0x1262fa811f0092 0x23dc3798ce101ed) (w 0x33f409a81551502 0x1540bf804903fa 0x7c0f8800906d2 0x17d4111811f00e6)))) (q (q (q (w 0x29466c40098042 0x7c0048cd68043 0x3b2004c01f021e 0x225a004c009003e) (w 0xac2b440499222 0x1bc202ac01506e6 0x2c02a4073810e 0x12e408a40558c6e)) (q (w 0x18dc6e183550072 0x1bcc15540398446 0x121404b88f70cfe 0xf4043c889080a) (w 0x10542a140a5803e 0x12740ed82290c22 0x7340e2803b0282 0x240f880190446))) (q (q (w 0x9ac13880388077 0x240f880190076 0xddc008805481db 0x36640b183dc80ab) (w 0xe40c5826d036e 0x88c1d282d905ba 0x6449881f100aa 0x29400e40398012)) (q (w 0xec076803901ce 0x15408f801f007a 0x27b201cc01f19ae 0x1d6422d845f080a) (w 0x17d4363800f010e 0x1e4127801f007a 0x7c411180390e4e 0x2400c811f1262)))))) (q (q (q (q (q (w 0x335c00f803d003a 0x12ec148401d803e 0x88c0de82bd0322 0xe407e82728073) (w 0x88c0bf844919f6 0x335c0f880090032 0x2112004c01f003a 0x2475240199dd6)) (q (w 0x7e0048d4c803b 0x167a01cc00915e1 0x140a01dc40300c2 0x1a202ac3ff09b2) (w 0x1c5c01d406186ca 0x1a600486388077 0xee35982390075 0x2372043c01f006d))) (q (q (w 0x3c40a840a588b2 0x3b600481530982 0x100c3d280891521 0x3be00480a301ae) (w 0x872078c1af04b1 0x20ea07bc0090192 0x163c01740a5814a 0x16e40a4834a805f)) (q (w 0x13a41b5894481fb 0x4ec09a88eb0f52 0x2b44508410f8012 0x250c2f4813111ae) (w 0x16e40878009026a 0xd4207ec26301fa 0x43e12180090212 0x1c6c31981651001)))) (q (q (q (w 0xcbc3b0411f8aee 0x5ac188832d012a 0x47c38d8633172a 0x2401b887d0aee) (w 0x2942938c58812b 0x1a5404a82cb0052 0x3bac33c867b1492 0xdc45288d50036)) (q (w 0xa64a280091d4a 0x238c04ac0a306dd 0x29436e8036814b 0x238c46a80770806) (w 0xa403bc8b50012 0x98c475894f128a 0x15d2014c5b901fa 0xf8c58680ad000a))) (q (q (w 0x2e540b5830501f6 0x107408f871b0c66 0x6c752858f0aee 0x5e444e40a58012) (w 0x2512056c5e90596 0x3a9401b80ad014a 0x296131894f0012 0x2445686dd06a1)) (q (w 0x2a8420188ac815b 0xda08fc47f0bd2 0x1acc08f40ad815a 0x47e33d88f71432) (w 0x6642f480a30159 0xa405280ad823e 0x253c4a280fd0b72 0xcb2014c0290686))))) (q (q (q (q (w 0x2960048577172a 0x2e5405283fd0669 0xf4c07a40a58012 0x263c05287270596) (w 0x4c405181990cf2 0x3a9401b80f7128a 0x2b403b40a58012 0x6ea03bc0a5128a)) (q (w 0x296004811515c6 0x98c2dc80770735 0xa64a7802901fa 0x241a03bc00906f5) (w 0x48c03240ad8162 0x2f0a07ec9550632 0x16e407e88a5011a 0x253c4a282630052))) (q (q (w 0x4241e487b4811b 0x3f6121818d030e 0x1c5427183c9028d 0x43c032411f8f52) (w 0x6341b58109023e 0x4d409882930486 0x185c09d89450012 0xa42dc808d04c6)) (q (w 0x43e058819680cb 0xa8c36e83b901c1 0x11e46ba81d3071e 0x39c1218c8f14ea) (w 0x2409880f7021e 0x3de004884281c3 0x16e403280e11289 0x253c046802904c6)))) (q (q (q (w 0x12a4269896c8053 0x19e447b89f10de6 0x662032c009099e 0x79c1aa40898112) (w 0x23616c82dd027e 0x193420a82cd09ed 0x4c40068235009e 0xa42f0400d8012)) (q (w 0x38605183248053 0x43e4d58137017d 0x1d5445b831912f1 0x4aa024c82d0092) (w 0x122c00080a101d2 0x73c2d781e08003 0x2de2074c9f11492 0x1c4407486791dd6))) (q (q (w 0x1d645c884cb052a 0x165c2f78e2b1172 0xffc20084050012 0x47e0518b7881d3) (w 0x52471583bd10d2 0xbc71080e90012 0xcc2017c18f0c2e 0x38841028319023e)) (q (w 0x75a017c009005e 0x1324125871b0e4e 0xbac01e8d770176 0x33d2074c1670236) (w 0x1bf208fcbcf038a 0x47c23d896d017e 0x353401b827f0146 0x10143a487b3105e))))))) (q (q (q (q (q (q (w 0xb7c2ff411f8012 0x20f42028749023e 0x28c05f411f81d2 0x1d2205fc7b3105e) (w 0x353441a863504f2 0x140c37e80bf006e 0x3a441e84cf023e 0x14940d240bf8012)) (q (w 0xdc1e580e11dd6 0x9e46b88df004e 0x2d32070c0e90072 0x1bac073847b16ae) (w 0x1bd417b890712da 0x133c18c81070cf2 0xe42074c03d0012 0x94074411f81ce))) (q (q (w 0xa401780bf01c2 0x190a05fce19005f 0x24f2070c85f05d6 0x2f4c4b589e7027e) (w 0xdc05184050ea6 0x38a2074c0091a9a 0x28c08789e70db6 0xc6444c889d01d2)) (q (w 0xdc41580e1114e 0x2c9a074c0091a9a 0x3844538319003a 0x2fc074889f1056) (w 0xe62017c02f0052 0x2f423b8367073a 0x280c3e9803a817b 0x2fe77588f70bde)))) (q (q (q (w 0x100c559811f00b5 0x17f405f808680b7 0xc4c0e740e19c42 0x2447b8989120e) (w 0xe6448d81a081d3 0x11ec0008367073a 0x133407486f319b2 0x100c1de870b0996)) (q (w 0x280c71588b90fa6 0x52422a85fd0bde 0x133c38540018012 0x235c201811f877a) (w 0x17bc5018e2b0002 0x636e80291c42 0x388400080bf006d 0xbc01485fd01c2))) (q (q (w 0x1572000ce190462 0x1bcc4f486fd0cfe 0x25441b40bf8012 0x20cc02b808701c3) (w 0x3fc0d3824a8247 0x4ae43a88e501ff 0x4ac201836f0075 0x23dc0618695026e)) (q (w 0x17f477580a30cf6 0x30e00d801f006e 0x3312012c0250cbd 0x59c125847b024e) (w 0xf405d84c9004a 0xbc01481230186 0x119416e40bb8002 0x92c02282ad03ce))))) (q (q (q (q (w 0x140c28f82ba808b 0x11441e84cf016a 0x17d401b803d0036 0x20dc02b883501c2) (w 0x30e393817b1066 0x19ec20d86d7155d 0x2e600489070172 0x11ec05c80e70179)) (q (w 0x115407486f319b2 0xdb400487e51196 0x132c266809d0142 0x2394201870b10d2) (w 0x11e0a488df008e 0x236420c8b6d0f7d 0xc64267805b0292 0x5ec2fe8045008e))) (q (q (w 0x6c06181490e4e 0xdc42948488808f 0x19ec34a86d704ba 0x11c01b8eeb0146) (w 0x75c12540478186 0x30c023803d004a 0xbc01480bb0e4e 0x9c417740258002)) (q (w 0x254043404784d6 0x16e44e81fb1142 0xc6404ec56d0fb5 0x6c02288a70173) (w 0x228404a80371056 0x5ec44f889d03f6 0x190c014805b0e4e 0x60178001004a)))) (q (q (q (w 0x1f5c01b826b0119 0x12405680e70162 0xf400d80ff116e 0x20b401485ef0bea) (w 0x444b88ad10c6 0x22dc18c8ee4804b 0x5ec44b801b008a 0x249c0bc80370106)) (q (w 0x225c0128727115e 0xa4000882d115a 0x2fba012ca370003 0x339418c84cf020e) (w 0x335c00d80ff199e 0xe40298b49054a 0xbe0008029004a 0x2044c4847b014d))) (q (q (w 0x9c1de84cf1552 0x1ac5a4814916ca 0x14c66b87270036 0x33946b1811e804f) (w 0x6c035803f16ca 0x335c0138b490e4e 0xa4017802500a6 0x60008cc90002)) (q (w 0x9666e80890f49 0x9e51f82410d89 0xbe3d08a110111 0xd1201fc4e90bde) (w 0x12618889ff06c6 0x1b1c08481e905b5 0x9fc07681391ca6 0x2a2c548405b83aa)))))) (q (q (q (q (q (w 0x1d6402d87a11422 0x17bc05180491ebe 0x63c0138e2b0422 0x1260048ea5006e) (w 0x9fc4ff8f5f0eb1 0x2f3c6028e53165e 0x38ac1088049092a 0x63c01380370bde)) (q (w 0x61c01f80091d4a 0x3a9401b80a31c42 0x9e11880090052 0x2421284910845) (w 0x12624a8bb8807f 0x38ac46b82111461 0xfc07d86ef0bde 0xdc051818f0092))) (q (q (w 0x9c7108029003a 0xba013c2310002 0x1254076403f89d2 0x100c559802f017e) (w 0x3b40174049807e 0xf7c369405b807e 0x4ec26182770772 0x17bc45c84a3026a)) (q (w 0x1ae004843d0806 0x1ac0cc88f70075 0xe7424a80bf19b2 0x185c01f804900b6) (w 0x280c20187d30bfa 0x1262f786dd0d8e 0x12402dc0b911ad 0xf747158a030806)))) (q (q (q (w 0x61c2f786dd0d8e 0xb8c0074049831e 0x16c2f786dd0d8e 0x38ac02480970eb2) (w 0xa436e86c707ba 0x40c38e21031e 0x9c50184030bde 0x5141eb83c08093)) (q (w 0x254467386d11566 0x27a40a586fd0332 0xec08788f71226 0x1f4c02480370146) (w 0x17f42f78a031172 0x9c71084a30052 0x9e03882310002 0xee156801f0e4d))) (q (q (w 0x67c07e800f01a1 0x164c02340498262 0x11ec0fb80a4808f 0x4c45cb8ab90992) (w 0x16c073884280b7 0x4d4035c0470e4e 0x24c04b87490092 0x4c4143819f00ee)) (q (w 0x20dc02b85f5007a 0x24014801d1066 0xd4c03587588093 0x1dc04980a1012e) (w 0x1f4c46885fb0806 0x115400e82c70bfa 0x24098819f050e 0x90c00786a480af))))) (q (q (q (q (w 0x3e098819f003a 0x1cc35281eb05a9 0xc64007813502a6 0x35c01288e502de) (w 0x4c401d801d00ee 0x2401480270002 0x164c027820c801f 0x13dc68981d2804b)) (q (w 0xec16984c114fe 0xb42035c0090262 0x5bc3b181610ad6 0x1b74023820d004a) (w 0x16a012c0930b26 0x39c0a9812d018a 0x4d40988c8f0086 0x2439380f5051a))) (q (q (w 0x25c035802515fe 0x67c01d8057001e 0xa400e8131050e 0x2400080270092) (w 0x9600e82a6801f 0xa342e281350e9d 0x2408a814f0982 0x7c04e88ce8077)) (q (w 0x100c012865f0632 0x3c01e8cc50bea 0x4013801d0092 0x3654438400f8052) (w 0xac6f984c90632 0x267406488751102 0x4400a8373104e 0x7400783770016)))) (q (q (q (w 0x1d22007c0090002 0x35c41b84050bfe 0x24098819f00ee 0x7e05188330106) (w 0x4c40b381b30899 0xe3c0d640258012 0x39c084833f00b2 0x131c1218a7f0772)) (q (w 0xf2a015c0090262 0xa3417d82ff0632 0x9401c8727022a 0xee473340438262) (w 0x11e273838f0546 0x1cc352834108f2 0x1b5c02180ef02a6 0x66433c867b131e))) (q (q (w 0xb4c03b802b026a 0x7c0518131050e 0x14e411640438012 0x22c01f829f023a) (w 0xa14729403f8012 0x34dc467404984fe 0x67c2fa804880af 0x28c22884050eb2)) (q (w 0xc04517405b8bea 0x17a038c4c903a6 0x3ec51780490ab2 0x163c03884c30786) (w 0xff409a80570012 0x28c22884050eb2 0x5c407983190bea 0x197c18c802f00b6))))))))) (q (q (q (q (q (q (q (q (w 0x11442018cc5007e 0xf400f80a30bea 0xc64048401f8086 0x171409a84c90422) (w 0x1cc656871d1102 0x293c4ce80c900ee 0x541b988270236 0xddc00583750022)) (q (w 0x3c01b80a3003e 0x2400080270052 0x20a007c9270017 0x662008c863004a) (w 0xa1c01581350162 0x4445b80a310c6 0x3c456801d006e 0x2c41680290002))) (q (q (w 0x4600588ad0106 0x193427b81031939 0x164c3e5804f02c2 0x5600481310dba) (w 0x162c01d84c90065 0xa1c09880150e4e 0x9445b831905a6 0xd7a00ac82d10c6)) (q (w 0xdc051802b15da 0x9445b8319002a 0x20c431882d050e 0x2c00788ad0022) (w 0xbc2007c0010052 0x460078001031e 0x2bda00ac009161d 0x5c178401f8306)))) (q (q (q (w 0xc445ed40278e4e 0x2cf4207806f0e8e 0x84441084cf0ada 0x203c40880370382) (w 0x5c40d8027010a 0x7b40be82a8805f 0x253c66b8033855a 0x1c9c00b802f0006)) (q (w 0xb02017c0cb05ce 0x335c032894704ea 0xbc05b8821010a 0xbe00b8027101e) (w 0x26c437982b712d9 0x19e447b840d0812 0xbc073819701b2 0x70441084cf0ada))) (q (q (w 0x203c40d8813016e 0x205c2f78027010a 0xca013c017129a 0x253c66b80270006) (w 0x1c9c00b88170bde 0x246a680038196 0x6e407f8ce4804f 0x202c6b180a30036)) (q (w 0x335c016894f101e 0x5c065881105ce 0xe01380370006 0x28c7264027803a) (w 0x84406582f1101e 0x1c9c0e08027006e 0x240018af1002e 0xc00b8b488007))))) (q (q (q (q (w 0x2421682028007 0xbe0048a7e804f 0x2c4a019c00916fd 0x246ee403b8012) (w 0x10e004821e807f 0xa22024c00906a1 0x24571404f8012 0x16e004860280af)) (q (w 0x8a02fc009015d 0x241a040238012 0x1be00480c680cb 0x352038c00903e9) (w 0x2409e40738012 0x26004836a8103 0xda042c1e7006d 0x89401b408983d6))) (q (q (w 0x23612a81c88117 0xda048c28b006d 0x22f401b409384de 0x7600e8036812b) (w 0xda04bc25b006d 0x112401b409d85f2 0x2b612a80b2814f 0xda057c28f006d)) (q (w 0x1fc01b40b18c7e 0x116022803680ff 0x6a01bc06b006d 0xada035c0ff004a) (w 0x126401340b386b2 0x25d47768194804f 0xd7c32586b90ad6 0x9242f1821a816f)))) (q (q (q (w 0xbaa05bc0b70622 0xc01440b9804a 0x2f615b85008177 0x103420489751362) (w 0x166c52d871f0e32 0xa7406084a8817f 0xcdc04d88f71312 0x115c05e409b813e)) (q (w 0x92a04fc6f30e62 0x4440340bd98a6 0x2060c0cb0006 0x32c001880700ea) (w 0x31600184b28187 0x3040628003001d 0xc420806a8183 0x31e0988076818b))) (q (q (w 0x31442b81b9108a 0x28c0148451007a 0x208c42888471ee6 0x3c06080870006) (w 0x31600180c10186 0xc01a81e51089 0x9400d80448193 0x210412685f5007a)) (q (w 0xb72022c003109a 0x54c3dc80df0112 0xa1c4208029006e 0x1b8201bc003001e) (w 0x211426780b50a42 0x34c2fa803d006e 0x2134393804510ae 0x2144423884f1ee6)))))) (q (q (q (q (q (w 0xc014800f1046 0xa606080c3018a 0x114406480c70079 0x211c4278f730146) (w 0x314001800f10a2 0xa601480c10186 0x208a01bc77100d1 0xa200cc0030032)) (q (w 0x4403a4045803a 0x32c001800f0002 0x38c05682dc8003 0xf4082800f8932) (w 0x4403884d0bea 0x11401480cb0006 0x11c0df40118176 0x54c3dc80df00ca))) (q (q (w 0x34427403d8262 0xf43c9815b144a 0x19e433d898f0dae 0x208c01581350332) (w 0x201c14382d30146 0x17bc05c88570196 0x40018029109a 0x2ca006c0bb008a)) (q (w 0x8ec1ff8401090e 0x263c4d886f30a02 0x23dc1a384cf0372 0x6401a88450cf2) (w 0x17bc05c8857001a 0x208c2fe80290b2e 0x1dbc05188471092 0x114000884d0022)))) (q (q (q (w 0x213404180030176 0x182000c0030002 0x1243e5400d80aa 0x6605e82ac8023) (w 0x2104065800b1015 0x600088630006 0x24c157400385ea 0x2005c0010232)) (q (w 0x8ac00040298442 0xd60af80008057 0x201ec1590001 0x554000404582ae) (w 0x1261838000808f 0x202ac3030001 0xc3400040618612 0x20e19e800080eb))) (q (q (w 0x2044c30f0001 0x864000409382fe 0x22e0458000815b 0x2059c1890001) (w 0xce400040b58676 0x30600189868177 0x2061c1910001 0x23400040338066)) (q (w 0x3165368000811b 0x2063cc210001 0x2cd4000407d80fa 0xee01d80008193) (w 0x2065c1df0001 0xc10940d3971a 0x35e624800081ab 0x206cc29b0001))))) (q (q (q (q (w 0x83c000403f807e 0x386569800081bf 0x2074c2150001 0x25400040ed842e) (w 0x3be1398000812b 0x2079c2070001 0x5d400040fd852e 0x40e148800081ff)) (q (w 0x204bc0970001 0x7e400041078666 0x27604e8000821f 0x98208ac2b10001) (w 0x29c00040038006 0x4661d78000814f 0x208dc2a10001 0x78c00040418082))) (q (q (w 0x47e5a28000823b 0x2091c2cf0001 0x34840004127858a 0x37606e80008257) (w 0x2057c0af0001 0x2f8400040b18162 0x4de0e88000825b 0x209cc19d0001)) (q (w 0x44c000413b85fa 0x1ce03980008227 0x203fc07f0001 0x20400040a98152) (w 0x4f60f780008103 0x209fc14d0001 0x8cc0004141857e 0x1cc27480da8003)))) (q (q (q (w 0x12406840738106 0x1c9c0458cd701ea 0x4a2024ca37010e 0x4c406681dd00de) (w 0x335c012894e80df 0x6a402b4025946e 0x804098806f0bca 0xeb4099405783ba)) (q (w 0x69c07d8181035a 0x14085818500e2 0x3441218009005e 0x82004c13100ea) (w 0x33945b2884d0156 0x7dc23d8cc90bee 0x24023803d006a 0x77402b82c90122))) (q (q (w 0x4fc01680cd01ea 0x12451b80870e4e 0x2512010ccd7004a 0x1c9c131809301ea) (w 0x46a012c0870042 0x1a64118402f810a 0x4e405880790636 0xbc0438727015a)) (q (w 0x1b1a023c021004a 0x11411885ef15d6 0x840238089014e 0xc446e888d6808b) (w 0x25a024c0750152 0x38ac3d08049007a 0x11402080d90bde 0xbc087809d010e))))))) (q (q (q (q (q (q (w 0x249c0108025008e 0x3a4127816c808b 0x11c087804500fa 0x21c3938025005e) (w 0x8600e8021002e 0x2a008c0110e29 0x196a005c0d3015a 0x2b9c37e80c70b82)) (q (w 0x14c07c8cd9077a 0x47c188847b16ca 0x64c00d82490496 0x2cc20d80bd027e) (w 0x28dc0f68167055a 0x253c00580870e4e 0x6c124400b8042 0xab40338055017a))) (q (q (w 0x1c9c0058a3703da 0x2e4a78021010e 0x2840a1823701a9 0xc5c6868aa90a9e) (w 0x19fc4f489891442 0x140c6ca86fd0de6 0x100c2b683bd099e 0x333c5b28ce500a6)) (q (w 0x3324010800b010e 0x2bc5c9400b803a 0x4405880ff0226 0x37c0d58aeb050e) (w 0x1c9c1318093024e 0x960058021010e 0x11605681390161 0x4e00980b50129)))) (q (q (q (w 0x4d459882990eb1 0x394c20183bd0152 0x21c2f78e2b113a 0xb8c0098045013a) (w 0x16bc2534013805e 0x128437985511312 0x235c1de84cf1566 0x4c2f78e2b113a)) (q (w 0x940438021013a 0x4e493801d0016 0xc4450e8b4b17dd 0x40c0748113026a) (w 0x30c143841b008a 0x21c39381ed024e 0x7404e80930042 0x11600580250026))) (q (q (w 0x1fc081811d0ca1 0x2bac20d80ad038e 0x30c720813d050e 0x22bc06581ed024e) (w 0x11444b80870e4e 0x24c01780170042 0x94009801d013a 0x1cc06b400b8016)) (q (w 0x7610485428027 0x336a010c4cf18e1 0xe4bb804d0006 0x3c2012c1a30259) (w 0xac122402f8362 0x94464e40458792 0xf4015804500ea 0x5c25940338066))))) (q (q (q (q (w 0x38440928000807b 0x3140d3891b00ca 0x912000c023031e 0xa403d857f0efa) (w 0xa60118e110276 0x104030831100b9 0x14015804f01ce 0x8c00b80010052)) (q (w 0x3f2000ca370016 0x17c30781a70786 0x4dc09d81090086 0x8c0198e110232) (w 0x10c02f8610800b 0xa608c81370212 0x22408e8e65124d 0x384407380410056))) (q (q (w 0x8c0028029009e 0x280c0058a370002 0x2c01b823104c6 0x1601b800a8003) (w 0x157c188820b00c1 0xa6073804112d6 0x19f428081690331 0x4c34b81170f42)) (q (w 0x39e412e8a2713ce 0x46c07b81d90132 0x1bf4014800f0efe 0x17bc01188ad1b76) (w 0x401e80a30462 0xd7a009c00b146e 0x34011c36106f2 0x1dfc47b86b30de6)))) (q (q (q (w 0x28c07381050336 0x8a014c8b90fa6 0x1bf4006814b0d66 0xa4007877f1b76) (w 0x1f4c45c88d7115a 0xf405182310bde 0x451b800b0026 0x27a423d80208003)) (q (w 0x28c1de8e6700b6 0x60008262801f 0x1444289859b117d 0x40358cd68027) (w 0x4ec08680ee8043 0x406e808100d6 0xa64a780238042 0x3bc0a080a303e5))) (q (q (w 0x1784015c0010016 0x35ac07380ee8067 0xa201bc0010016 0x32011c0230066) (w 0x339466480f90296 0xd8435c89750d66 0x244c50c802f0026 0x331c1b086b30d6e)) (q (w 0xdba006c00b0046 0x3324009c8171ac6 0x4fc05180310053 0xe4006800b0002) (w 0x82c089400d99ae 0x72c0ec835704be 0x2340768141039a 0x19ec34a800b0002)))))) (q (q (q (q (q (w 0xbe00580a3006e 0x2112006c023001a 0x34341c7847b035a 0x4005862b0a0a) (w 0x4fc05b806c8047 0x2c05180010172 0x1b32018ccc7129e 0x14a473c403d85ca)) (q (w 0x2c040df404180b2 0x3c02d838f08f6 0x133c1de804101ce 0xf4016881700a6) (w 0x2d946728cc901f2 0xc4000800b0146 0x3666b8cc7001a 0x1782007c0b9129d))) (q (q (w 0x28c0118f730172 0x19ec36b80010016 0x330c01b88f70de6 0x3b2011c847109e) (w 0x4005825d03b2 0xdc051867b0d2a 0x1da006c00d0016 0xb600588ad0146)) (q (w 0x44400b806b129d 0x1dc2018c00d0002 0x1a400b800b045e 0xb2018c031001a) (w 0x4c401c813f0bee 0x133c283402d8002 0x2c67280531992 0xe409f8031002e)))) (q (q (q (w 0x3e40168001001a 0xa2016c00d002e 0x2c00b802d0146 0x40068039027e) (w 0xa6006801719ae 0x3d413e828306a9 0x2e8a016c069022a 0x33940298cc90c6a)) (q (w 0x1dc4018802d002e 0x2c393800100d2 0x335c00680290382 0x3992006c00d002e) (w 0xa607380eb0992 0x9a409f8063007e 0x3400584990262 0xed400e402d8002))) (q (q (w 0xb60168cd6803b 0x48c0408101011d 0x4006809305b2 0xc401c802c8063) (w 0x9a40148062805b 0x4c401f800d0016 0xb44a740298002 0x20407980108063)) (q (w 0x401680310246 0x57427280148023 0x4098813f0052 0x12c0b94015801a) (w 0x28c00940298016 0x409f8cc90052 0x8400880030016 0x33c0904003929e))))) (q (q (q (q (w 0x24c00682d91b72 0xc00880330002 0xe01c8003005e 0x6d2009c04b0015) (w 0x34156824b093a 0xf9427b40218002 0x3d401a80a50076 0x341618131004e)) (q (w 0x335c014c0010592 0xd411a8008805b 0x9c07a80290182 0xb24251800d0586) (w 0x8466b80010e4e 0x160018727000a 0x7b405981930031 0x331a004c00d0002))) (q (q (w 0x1447ac40138026 0x6c05186350f16 0x133c00680010016 0x3bf200cc0bb00a6) (w 0x27c0e189130136 0xc8c193852f0a62 0x133c2b6846f017e 0x440d80091042)) (q (w 0x203c40987af0bfa 0x1e3a010c8170016 0x2c0518019178a 0x38c6218cd7101e) (w 0x84004882119ae 0x204440c87270196 0x340028013100e 0x164a780010006)))) (q (q (q (w 0xc002802b0045 0x1ad2001c005005e 0x15ac2ab80d3026a 0x4fc00a801b0192) (w 0x4034803902de 0x9400580a30222 0x1dc2002c00d0006 0x5c0058005001e)) (q (w 0xc00080690222 0x34070802c800b 0x443938005002e 0xc00b894f0006) (w 0x4ac13d8106800b 0xc0d180e10502 0x19ea004c005001a 0x4bc073819b1436))) (q (q (w 0x714072852b003a 0x1264003813f12ca 0x3400f80e102de 0x5c66b80010006) (w 0x253c00580a30006 0x1e0048003002e 0x38c66b40098072 0x384065827d020e)) (q (w 0x1c9c0028017001a 0x240008003000e 0x60018017129e 0xdd4000400386ee) (w 0x17dc061880a800b 0x400180050bde 0x110da 0x0)))))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h15 h16 h39 h59 h79 h88 h92 h95 h112 h115 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576109 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z4032,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u82 Z999 82),(R u39 Z2016 39),(R u59 Z3074 59)⟩,⟨⟨(R Z272 u2 2),Z4102,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u88 Z1225 88),Z2230,Z3488⟩,⟨Z546,Z1478,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3793⟩,⟨Z713,(R u98 Z1735 98),Z2789,Z3935⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4049,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1058,Z2083,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4129,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,Z1273,(R Z2275 u112 112),Z3582⟩,⟨Z592,Z1512,(R u59 Z2602 59),Z3832⟩,⟨Z817,(R u34 Z1810 34),(R u88 Z2892 88),(R Z3955 u115 115)⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4066,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u88 (R u82 Z1103 82) 88),(R u34 Z2137 34),Z3321⟩,⟨⟨(R u1 Z421 1),Z4146,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1332 82),(R Z2325 u125 125),Z3633⟩,⟨(R u15 Z630 15),Z1539,(R Z2695 u115 115),Z3896⟩,⟨(R u18 Z890 18),Z1877,(R Z2962 u123 123),Z3995⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4085 u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u88 Z1156 88),Z2197,Z3397⟩,⟨⟨Z498,Z4162,Z498,Z498⟩,Z1395,Z2361,Z3726⟩,⟨(R Z668 u79 79),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R Z2747 u125 125),Z3916⟩,⟨Z935,(R u34 Z1923 34),Z3015,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4036,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1012 82),Z2025,(R u59 Z3081 59)⟩,⟨⟨Z287,Z4117,Z287,Z287⟩,(R u88 Z1229 88),Z2240,Z3496⟩,⟨Z558,(R (R Z1495 u95 95) u125 125),Z2512,Z3803⟩,⟨Z719,(R u98 Z1740 98),Z2802,Z3939⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4054,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1065,Z2096,Z3222⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z4133 u112 112),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1282,(R (R Z2299 u47 47) u61 61),Z3595⟩,⟨Z606,Z1516,(R u59 Z2614 59),Z3855⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1827 98),(R u59 Z2914 59),Z3959⟩⟩,⟨⟨⟨Z177,Z4071,Z177,Z177⟩,(R u88 (R u82 Z1113 82) 88),(R u98 Z2154 98),Z3328⟩,⟨⟨(R u65 Z440 65),Z4150,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u59 Z1345 59),Z2329,Z3641⟩,⟨(R u15 Z634 15),Z1545,Z2710,Z3902⟩,⟨(R u82 Z903 82),Z1898,Z2978,(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4090,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u88 Z1210 88),Z2203,Z3439⟩,⟨⟨(R u15 Z513 15),Z4166,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1406,Z2365,Z3738⟩,⟨Z681,(R u34 (R u1 Z1663 1) 34),(R Z2752 u125 125),Z3921⟩,⟨Z951,(R u98 Z1938 98),(R u63 (R u59 Z3023 59) 63),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4041 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1038,Z2053,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨⟨(R Z299 u66 66),Z4121,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1247,Z2252,Z3536⟩,⟨Z565,Z1500,(R u34 (R u18 Z2557 18) 34),Z3813⟩,⟨Z723,(R u39 Z1752 39),(R u127 Z2841 127),Z3945⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4058,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1072,Z2109,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4137 u112 112),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,(R u18 Z1297 18),Z2304,Z3613⟩,⟨(R Z616 u92 92),Z1529,Z2654,Z3873⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1837 98),(R u59 Z2928 59),Z3984⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4075,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z1120 82),(R u98 Z2161 98),Z3341⟩,⟨⟨(R u65 Z449 65),(R Z4154 u115 115),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u59 Z1361 59),Z2333,Z3670⟩,⟨Z652,Z1549,(R (R Z2726 u55 55) u61 61),Z3907⟩,⟨(R u82 Z910 82),(R Z1904 u103 103),Z2995,Z4004⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4094,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u88 Z1214 88),(R Z2217 u123 123),Z3452⟩,⟨(R u15 Z524 15),Z1413,(R Z2377 u112 112),Z3756⟩,⟨Z698,(R u98 (R u65 Z1689 65) 98),Z2776,Z3926⟩,⟨(R Z967 u115 115),(R u98 Z1950 98),(R u63 (R u59 Z3030 59) 63),Z4023⟩⟩⟩,⟨⟨⟨⟨Z88,Z4045,Z88,Z88⟩,Z1051,(R (R Z2062 u103 103) u112 112),Z3197⟩,⟨⟨(R u39 Z310 39),Z4125,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1264,Z2259,Z3543⟩,⟨Z581,Z1504,(R u98 (R u82 Z2583 82) 98),Z3827⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R (R Z1795 u103 103) u115 115),(R (R Z2880 u55 55) u64 64),Z3950⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4062,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1082 18),(R u34 Z2119 34),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z406,(R Z4141 u115 115),Z406,Z406⟩,(R u82 Z1319 82),Z2313,Z3618⟩,⟨(R u15 Z620 15),Z1534,Z2690,Z3878⟩,⟨(R u82 (R u65 Z862 65) 82),Z1852,Z2958,Z3988⟩⟩,⟨⟨⟨Z194,Z4081,Z194,Z194⟩,(R (R (R Z1151 u24 24) u31 31) u55 55),(R u59 Z2178 59),Z3359⟩,⟨⟨Z460,Z4158,Z460,Z460⟩,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2343,Z3686⟩,⟨Z664,Z1606,Z2732,(R Z3912 u115 115)⟩,⟨Z917,(R u34 Z1916 34),Z3004,Z4009⟩⟩,⟨⟨⟨Z244,Z4098,Z244,Z244⟩,(R u88 Z1218 88),(R Z2222 u123 123),Z3462⟩,⟨(R u15 Z531 15),(R (R Z1469 u31 31) u61 61),(R u127 Z2420 127),Z3762⟩,⟨Z703,(R u34 (R Z1729 u2 2) 34),Z2782,(R Z3931 u112 112)⟩,⟨(R u18 Z974 18),(R (R (R u39 Z1983 39) u47 47) u55 55),(R u63 (R u59 Z3037 59) 63),(R Z4028 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4033,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1000 82),(R u39 Z2019 39),(R u59 Z3075 59)⟩,⟨⟨Z275,Z4114,Z275,Z275⟩,(R u88 Z1226 88),Z2233,Z3489⟩,⟨Z547,Z1479,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3794⟩,⟨Z714,(R u98 Z1736 98),Z2793,Z3936⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4050,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1059,Z2088,(R Z3202 u61 61)⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4130,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,Z1274,Z2276,Z3589⟩,⟨Z595,Z1513,(R u59 Z2603 59),Z3848⟩,⟨Z820,(R u34 Z1813 34),(R u88 Z2898 88),Z3956⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4068,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1107 82),(R u98 Z2145 98),Z3323⟩,⟨⟨(R u1 Z426 1),Z4147,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1334 82),(R Z2326 u125 125),Z3635⟩,⟨(R u15 Z631 15),Z1540,(R Z2696 u115 115),Z3899⟩,⟨(R u18 (R Z900 u2 2) 18),Z1886,(R (R Z2964 u123 123) u125 125),Z3996⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4086 u112 112),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u88 Z1162 88),Z2198,Z3399⟩,⟨⟨(R Z509 u66 66),Z4163,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1399,Z2362,Z3729⟩,⟨(R Z670 u79 79),(R u88 Z1646 88),(R Z2748 u125 125),Z3917⟩,⟨Z936,(R u98 Z1932 98),Z3016,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4037,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1023,Z2027,Z3091⟩,⟨⟨Z288,(R Z4118 u115 115),Z288,Z288⟩,(R u88 Z1231 88),Z2241,Z3498⟩,⟨(R Z559 u79 79),(R (R Z1496 u95 95) u125 125),(R Z2537 u115 115),Z3806⟩,⟨Z720,(R u98 Z1742 98),Z2804,Z3942⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4055,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1069,Z2102,Z3223⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z4134 u112 112),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1285,(R (R Z2300 u47 47) u61 61),Z3596⟩,⟨(R Z612 u92 92),Z1525,Z2647,Z3857⟩,⟨(R (R Z828 u79 79) u112 112),(R u98 Z1828 98),(R u59 Z2915 59),Z3960⟩⟩,⟨⟨⟨Z184,Z4072,Z184,Z184⟩,(R u88 (R u82 Z1114 82) 88),(R u98 Z2157 98),Z3335⟩,⟨⟨(R u65 Z443 65),Z4151,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1349,Z2330,Z3642⟩,⟨Z643,Z1546,(R (R Z2721 u55 55) u61 61),Z3903⟩,⟨(R u82 Z906 82),(R Z1899 u103 103),Z2989,(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4091 u115 115),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u88 Z1211 88),Z2207,Z3441⟩,⟨⟨(R u15 Z517 15),Z4167,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1407,Z2374,Z3739⟩,⟨(R Z694 u16 16),(R u34 (R u1 Z1666 1) 34),Z2753,Z3923⟩,⟨Z960,(R u98 Z1942 98),(R u63 (R u59 Z3024 59) 63),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4042,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1044,Z2056,(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨⟨Z300,Z4122,Z300,Z300⟩,Z1248,Z2253,Z3538⟩,⟨Z569,Z1501,(R u34 (R u18 Z2560 18) 34),Z3816⟩,⟨(R u15 Z735 15),(R u39 Z1763 39),(R u127 Z2847 127),Z3946⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4059 u115 115),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1074,Z2112,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4138 u112 112),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,(R u18 Z1299 18),Z2306,Z3614⟩,⟨(R Z617 u92 92),Z1530,Z2664,Z3874⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1839 98),Z2946,Z3985⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4076,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1121 82),(R u98 Z2163 98),Z3353⟩,⟨⟨(R u65 Z450 65),(R Z4155 u115 115),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1381,Z2339,Z3680⟩,⟨Z653,Z1550,Z2727,Z3908⟩,⟨(R u82 Z912 82),Z1905,Z2997,(R Z4005 u115 115)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4095,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u88 Z1215 88),(R Z2219 u123 123),Z3456⟩,⟨(R u15 Z525 15),Z1418,(R Z2378 u112 112),Z3758⟩,⟨Z700,(R u98 (R u65 Z1692 65) 98),Z2778,Z3927⟩,⟨Z970,Z1955,(R u63 (R u59 Z3031 59) 63),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4046,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1052,Z2064,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u15 Z314 15),Z4126,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1265,Z2265,Z3560⟩,⟨(R Z587 u16 16),Z1507,(R u98 (R u82 Z2586 82) 98),Z3829⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R (R Z1798 u103 103) u115 115),(R (R (R Z2881 u24 24) u55 55) u64 64),Z3951⟩⟩,⟨⟨⟨Z139,Z4063,Z139,Z139⟩,(R u18 Z1083 18),(R u34 Z2125 34),Z3317⟩,⟨⟨(R u1 Z408 1),(R Z4142 u115 115),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1322 82),Z2315,Z3619⟩,⟨(R u15 Z621 15),Z1535,Z2691,Z3879⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z1854 39),(R (R Z2959 u123 123) u125 125),Z3990⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4082,(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R (R Z1153 u24 24) u31 31) u55 55),(R u59 Z2180 59),Z3375⟩,⟨⟨Z472,Z4159,Z472,Z472⟩,(R (R Z1391 u92 92) u123 123),Z2344,Z3688⟩,⟨(R Z665 u79 79),(R (R (R Z1628 u24 24) u31 31) u64 64),Z2736,Z3913⟩,⟨Z922,(R u34 Z1917 34),Z3007,Z4010⟩⟩,⟨⟨⟨Z249,Z4099,Z249,Z249⟩,(R u88 Z1222 88),Z2223,Z3464⟩,⟨Z536,(R (R Z1470 u31 31) u61 61),(R (R (R Z2430 u79 79) u103 103) u112 112),Z3763⟩,⟨Z707,(R u98 Z1730 98),Z2783,Z3932⟩,⟨(R u18 Z984 18),(R (R (R u39 Z1984 39) u47 47) u55 55),(R u59 Z3042 59),Z4029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4034,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u88 (R u82 Z1008 82) 88),(R u39 Z2020 39),(R u59 Z3079 59)⟩,⟨⟨Z281,(R Z4115 u112 112),Z281,Z281⟩,(R u88 Z1227 88),Z2235,Z3493⟩,⟨Z548,Z1481,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3800⟩,⟨Z716,(R u98 Z1737 98),Z2794,Z3937⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4051,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1063,Z2091,Z3220⟩,⟨⟨Z329,Z4131,Z329,Z329⟩,Z1277,Z2285,Z3591⟩,⟨Z598,Z1514,(R u59 Z2608 59),Z3849⟩,⟨(R (R Z825 u79 79) u112 112),(R u34 Z1814 34),(R Z2906 u128 128),Z3957⟩⟩,⟨⟨⟨Z172,Z4069,Z172,Z172⟩,(R u82 Z1108 82),(R u98 Z2148 98),Z3325⟩,⟨⟨(R u65 Z434 65),Z4148,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1337 u92 92),(R Z2327 u125 125),Z3637⟩,⟨(R u15 Z632 15),Z1541,(R Z2697 u115 115),Z3900⟩,⟨(R u82 Z901 82),Z1887,Z2965,Z3997⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4088,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1168,Z2200,Z3422⟩,⟨⟨(R Z510 u66 66),Z4164,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1400,Z2363,Z3733⟩,⟨Z671,(R (R (R Z1655 u92 92) u95 95) u128 128),(R Z2750 u125 125),Z3918⟩,⟨Z941,(R u98 Z1936 98),Z3017,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4039,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1025,Z2028,Z3111⟩,⟨⟨Z293,Z4119,Z293,Z293⟩,Z1235,Z2242,Z3517⟩,⟨(R Z560 u79 79),(R (R Z1497 u95 95) u125 125),(R Z2538 u115 115),Z3808⟩,⟨Z721,(R u98 (R Z1745 u66 66) 98),Z2805,Z3943⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4056 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1070,Z2103,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R Z4135 u112 112) u115 115),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1286,(R (R Z2302 u47 47) u61 61),Z3602⟩,⟨(R Z614 u92 92),Z1527,Z2652,Z3866⟩,⟨Z830,(R u98 Z1829 98),Z2922,Z3982⟩⟩,⟨⟨⟨Z185,(R Z4073 u115 115),Z185,Z185⟩,(R u88 (R u82 Z1115 82) 88),(R u98 Z2158 98),Z3337⟩,⟨⟨(R u65 Z446 65),Z4152,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u59 Z1350 59),Z2331,Z3644⟩,⟨Z650,Z1547,(R (R Z2722 u55 55) u61 61),Z3904⟩,⟨(R u82 Z907 82),(R Z1900 u103 103),Z2992,Z4002⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4092 u115 115),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u88 Z1212 88),Z2209,Z3445⟩,⟨(R u15 Z518 15),Z1411,Z2375,Z3741⟩,⟨(R Z695 u16 16),(R u34 (R u1 Z1668 1) 34),Z2755,Z3924⟩,⟨(R Z965 u115 115),(R u98 Z1948 98),(R u63 (R u59 Z3025 59) 63),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4043,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1046,(R (R Z2059 u103 103) u112 112),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨⟨(R u15 Z308 15),Z4123,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1259,Z2257,Z3540⟩,⟨Z574,Z1502,(R u34 (R u18 Z2561 18) 34),Z3823⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),Z1770,(R (R Z2855 u103 103) u115 115),Z3947⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4060,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1076,Z2114,(R Z3228 u125 125)⟩,⟨⟨(R u88 Z396 88),(R Z4139 u112 112),(R u88 Z396 88),(R u88 Z396 88)⟩,(R u18 Z1303 18),Z2309,Z3615⟩,⟨Z618,Z1532,Z2665,Z3875⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1841 98),Z2947,Z3986⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4077,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1129,Z2170,Z3355⟩,⟨⟨(R u65 Z452 65),(R Z4156 u115 115),(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1388 u92 92) u95 95),Z2341,Z3682⟩,⟨Z654,Z1551,Z2729,(R Z3909 u112 112)⟩,⟨(R u82 Z914 82),(R u34 Z1906 34),Z2998,(R Z4006 u115 115)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4096,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u88 Z1216 88),(R Z2220 u123 123),Z3458⟩,⟨(R u15 Z529 15),Z1447,(R Z2379 u112 112),Z3759⟩,⟨Z701,(R u98 (R u65 Z1694 65) 98),Z2779,Z3929⟩,⟨(R u18 Z972 18),(R (R (R u39 Z1979 39) u47 47) u55 55),(R u63 (R u59 Z3035 59) 63),(R Z4025 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4047,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1053,Z2070,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R Z4127 u115 115),(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,Z1268,Z2269,Z3561⟩,⟨(R Z588 u16 16),Z1509,(R u98 (R u82 Z2587 82) 98),Z3830⟩,⟨Z814,Z1799,(R (R (R Z2883 u24 24) u55 55) u64 64),(R Z3952 u112 112)⟩⟩,⟨⟨⟨Z146,Z4064,Z146,Z146⟩,(R u18 Z1093 18),(R u34 Z2128 34),Z3318⟩,⟨⟨(R u1 Z411 1),Z4144,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1323 82),Z2317,Z3620⟩,⟨(R u15 Z622 15),Z1536,Z2692,Z3881⟩,⟨(R u82 (R u65 Z866 65) 82),(R u39 Z1866 39),(R (R Z2960 u123 123) u125 125),Z3991⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4083,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R (R Z1154 u24 24) u31 31) u55 55),(R u59 Z2186 59),Z3378⟩,⟨⟨Z486,Z4160,Z486,Z486⟩,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2345,Z3697⟩,⟨(R Z666 u79 79),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2738,Z3914⟩,⟨Z924,(R u34 Z1918 34),Z3010,Z4011⟩⟩,⟨⟨⟨Z261,Z4100,Z261,Z261⟩,(R u88 Z1223 88),Z2224,Z3465⟩,⟨Z541,(R (R Z1471 u31 31) u61 61),Z2446,Z3764⟩,⟨Z709,(R u98 Z1731 98),Z2787,Z3933⟩,⟨(R u18 Z985 18),Z2011,Z3071,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4035,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u88 (R u82 Z1009 82) 88),(R u39 Z2021 39),(R u59 Z3080 59)⟩,⟨⟨Z282,Z4116,Z282,Z282⟩,(R u88 Z1228 88),Z2236,Z3495⟩,⟨Z554,Z1490,Z2488,Z3801⟩,⟨Z718,(R u98 Z1739 98),Z2799,Z3938⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4052,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1064,Z2093,Z3221⟩,⟨⟨Z332,Z4132,Z332,Z332⟩,Z1280,(R (R Z2297 u47 47) u61 61),Z3594⟩,⟨Z604,Z1515,(R u59 Z2609 59),Z3854⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1826 98),Z2912,Z3958⟩⟩,⟨⟨⟨Z176,(R Z4070 u112 112),Z176,Z176⟩,(R u82 Z1109 82),(R u98 Z2151 98),Z3327⟩,⟨⟨(R u65 Z437 65),Z4149,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1341,(R Z2328 u125 125),Z3639⟩,⟨(R u15 Z633 15),Z1542,Z2700,Z3901⟩,⟨(R u82 Z902 82),Z1888,Z2966,Z3998⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4089,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1181 u95 95),Z2201,Z3424⟩,⟨⟨Z512,Z4165,Z512,Z512⟩,Z1401,Z2364,Z3735⟩,⟨Z679,Z1659,(R Z2751 u125 125),Z3920⟩,⟨Z948,(R u98 Z1937 98),(R u63 (R u59 Z3019 59) 63),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4040,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1037,Z2031,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R Z296 u66 66),Z4120,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1236,Z2247,Z3524⟩,⟨(R Z564 u79 79),(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3809⟩,⟨Z722,Z1746,(R u127 Z2834 127),Z3944⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4057,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1071,Z2106,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4136 u112 112),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1288,Z2303,Z3604⟩,⟨(R Z615 u92 92),Z1528,Z2653,Z3868⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1836 98),(R u59 Z2926 59),Z3983⟩⟩,⟨⟨⟨Z186,Z4074,Z186,Z186⟩,(R u82 Z1119 82),(R u98 Z2160 98),Z3339⟩,⟨⟨(R u65 Z447 65),(R Z4153 u115 115),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u59 Z1351 59),Z2332,Z3661⟩,⟨Z651,Z1548,(R (R Z2724 u55 55) u61 61),Z3905⟩,⟨(R u82 Z909 82),(R Z1901 u103 103),Z2994,Z4003⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4093,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u88 Z1213 88),Z2214,Z3446⟩,⟨(R u15 Z519 15),Z1412,(R Z2376 u112 112),Z3745⟩,⟨(R Z697 u16 16),(R u34 (R u1 Z1669 1) 34),Z2768,Z3925⟩,⟨(R Z966 u115 115),(R u98 Z1949 98),(R u63 (R u59 Z3029 59) 63),Z4021⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4044 u115 115),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1048,(R (R Z2061 u103 103) u112 112),Z3177⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R Z4124 u112 112),(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,Z1262,Z2258,Z3542⟩,⟨Z575,Z1503,(R u98 (R u82 Z2577 82) 98),Z3826⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z1781,Z2859,Z3948⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4061,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1081 18),Z2115,(R u127 Z3260 127)⟩,⟨⟨Z401,(R Z4140 u112 112),Z401,Z401⟩,(R u18 Z1306 18),Z2311,Z3617⟩,⟨(R u15 Z619 15),Z1533,Z2671,Z3877⟩,⟨(R u82 (R u65 Z859 65) 82),Z1850,Z2948,Z3987⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4078,(R Z193 u66 66),(R Z193 u66 66)⟩,(R (R Z1150 u24 24) u31 31),(R u59 Z2173 59),Z3357⟩,⟨⟨Z459,(R Z4157 u115 115),Z459,Z459⟩,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2342,Z3684⟩,⟨Z663,Z1552,Z2730,Z3911⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1910 34),Z3003,Z4008⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4097,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u88 Z1217 88),(R Z2221 u123 123),Z3460⟩,⟨(R u15 Z530 15),Z1455,(R Z2381 u112 112),Z3761⟩,⟨Z702,(R u98 (R u65 Z1695 65) 98),Z2781,Z3930⟩,⟨(R u18 Z973 18),(R (R (R u39 Z1982 39) u47 47) u55 55),(R u63 (R u59 Z3036 59) 63),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4048,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1057,Z2076,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u15 Z317 15),Z4128,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1271,(R Z2271 u112 112),Z3581⟩,⟨(R Z590 u16 16),Z1510,(R u59 Z2596 59),Z3831⟩,⟨Z815,(R u34 Z1801 34),(R (R (R Z2884 u24 24) u55 55) u64 64),Z3954⟩⟩,⟨⟨⟨Z159,Z4065,Z159,Z159⟩,(R u18 Z1094 18),(R u34 Z2131 34),Z3319⟩,⟨⟨(R u1 Z417 1),Z4145,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1331 82),(R Z2323 u125 125),Z3632⟩,⟨Z628,Z1538,Z2693,Z3895⟩,⟨(R u18 Z886 18),(R u39 Z1867 39),(R (R Z2961 u123 123) u125 125),Z3992⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4084,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1155 u31 31) u55 55),(R u59 Z2190 59),Z3395⟩,⟨⟨Z497,Z4161,Z497,Z497⟩,(R (R Z1393 u95 95) u123 123),Z2354,Z3725⟩,⟨(R Z667 u79 79),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z2739,Z3915⟩,⟨Z934,(R u34 Z1922 34),Z3013,Z4012⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4101,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u88 Z1224 88),Z2229,Z3467⟩,⟨Z542,(R (R Z1473 u31 31) u61 61),(R (R Z2456 u47 47) u64 64),Z3774⟩,⟨Z710,(R u98 Z1732 98),Z2788,(R Z3934 u115 115)⟩,⟨(R u88 (R u82 Z997 82) 88),(R u39 Z2013 39),(R u59 Z3073 59),Z4031⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

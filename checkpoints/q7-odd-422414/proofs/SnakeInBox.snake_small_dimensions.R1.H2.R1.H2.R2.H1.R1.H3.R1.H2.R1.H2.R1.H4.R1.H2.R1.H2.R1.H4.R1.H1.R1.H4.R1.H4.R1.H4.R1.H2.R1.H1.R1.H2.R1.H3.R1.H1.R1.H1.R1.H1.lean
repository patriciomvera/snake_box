import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2574829 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 131951865233436) (lf 90119) (lf 90119)) (lf 30239724199943) (lf 761933) (lf 1990771)) (node (node (lf 1171471) (lf 131953073193006) (lf 1171471) (lf 1171471)) (lf 1071953480082833550) (lf 16443449557) (lf 3227907)) (node (node (lf 47830836371475) (lf 16912449603) (lf 47830836371475) (lf 47830836371475)) (lf 35737953558581) (lf 68725987057741) (lf 3227973)) (node (lf 121508719730829) (lf 811075) (lf 1908841) (lf 3187075))) (node (node (node (lf 2617368583) (lf 1875998) (lf 2617368583) (lf 2617368583)) (lf 7046766631) (lf 122609439662223) (lf 112434528969722038816768052)) (node (node (lf 113809185431687) (lf 133053121708086) (lf 113809185431687) (lf 113809185431687)) (lf 97318524493969) (lf 66526963769431) (lf 3391773)) (node (node (lf 119307817394325) (lf 15704342614) (lf 119307817394325) (lf 119307817394325)) (lf 1414163272302936090) (lf 123709890863261) (lf 3293521)) (node (lf 53328528793629) (lf 1876181) (lf 1630362445917470794) (lf 105562780467216))) (node (node (node (lf 92918464454791) (lf 1597603) (lf 92918464454791) (lf 92918464454791)) (lf 32438747488267) (lf 6510190609) (lf 2039929)) (node (node (lf 792721505079378056) (lf 138550948364346) (lf 792721505079378056) (lf 792721505079378056)) (lf 32439284424723) (lf 1794139) (lf 3211559)) (node (node (lf 32437673615371) (lf 131956428636256) (lf 32437673615371) (lf 32437673615371)) (lf 68723570860077) (lf 6510321697) (lf 3490145)) (node (lf 53330676293649) (lf 14564270279) (lf 68726792478765) (lf 10939990040))) (node (node (node (lf 13624254603) (lf 16643981347) (lf 13624254603) (lf 13624254603)) (lf 7315234859) (lf 981901281160872082) (lf 1711436585663037500)) (node (node (lf 14161207443) (lf 704579) (lf 14161207443) (lf 14161207443)) (lf 7852236853) (lf 999920078253867162) (lf 3359035)) (node (node (lf 1286173) (lf 138554169589866) (lf 1286173) (lf 1286173)) (lf 1581121) (lf 860261) (lf 3244397)) (node (lf 352291) (lf 129206509478091) (lf 16175194287) (lf 136349643374616)))) (node (node (node (node (lf 1138823) (lf 1335326) (lf 1138823) (lf 1138823)) (lf 11745435815) (lf 6241755149) (lf 134706483716275)) (node (node (lf 43432789811215) (lf 102266795671606) (lf 43432789811215) (lf 43432789811215)) (lf 62125695688749) (lf 16443416725) (lf 3350935)) (node (node (lf 84023517546404981246148614) (lf 123159127523406) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 66524279136281) (lf 123709890978005) (lf 3211591)) (node (lf 8117414157133615939724) (lf 1859779) (lf 16712081641) (lf 3416479))) (node (node (node (lf 10134560903) (lf 16643981342) (lf 10134560903) (lf 10134560903)) (lf 7046897705) (lf 1071978770998050958) (lf 139104933028053)) (node (node (lf 783705509597364358) (lf 12482797626) (lf 783705509597364358) (lf 783705509597364358)) (lf 132503030849681) (lf 53332287332377) (lf 3408159)) (node (node (lf 972865490711134356) (lf 16912449622) (lf 972865490711134356) (lf 972865490711134356)) (lf 103916399583387) (lf 9298167940976811344076) (lf 3473751)) (node (lf 35736342749201) (lf 47834057990151) (lf 130307900334251) (lf 9664380944))) (node (node (node (lf 110512261177481) (lf 1335382) (lf 110512261177481) (lf 110512261177481)) (lf 90068884532266470469812234) (lf 12396644405983100600336) (lf 8121032761)) (node (node (lf 3422724115) (lf 12885606464) (lf 3422724115) (lf 3422724115)) (lf 133602945163411) (lf 1558296054712647706) (lf 3359023)) (node (node (lf 102814874558611) (lf 15705350250) (lf 102814874558611) (lf 102814874558611)) (lf 35738221912093) (lf 123710025179297) (lf 3309923)) (node (lf 106113677893777) (lf 14564270217) (lf 110016824881924623227781164) (lf 105563317338136))) (node (node (node (lf 11476885643) (lf 100067235512366) (lf 11476885643) (lf 11476885643)) (lf 7315365933) (lf 5973385299) (lf 139104664527037)) (node (node (lf 15944596496403) (lf 15033172035) (lf 15944596496403) (lf 15944596496403)) (lf 3825655847) (lf 1810525) (lf 3522875)) (node (node (lf 85837127663781805736280084) (lf 136355683172466) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1441187618913386528) (lf 1908965) (lf 3375473)) (node (lf 1400995) (lf 129207314800843) (lf 1958095) (lf 95667980976156)))) (node (node (node (node (lf 1204363) (lf 12885426206) (lf 1204363) (lf 1204363)) (lf 100617059360903) (lf 14832738445) (lf 134156727894194)) (node (node (lf 43433863536651) (lf 113261912113206) (lf 43433863536651) (lf 43433863536651)) (lf 62126769446959) (lf 5839151175) (lf 3383707)) (node (node (lf 100065692762246) (lf 131955220676686) (lf 100065692762246) (lf 100065692762246)) (lf 66524816023593) (lf 139103053766869) (lf 3244363)) (node (lf 1288047087694594070) (lf 11953940565911115726914) (lf 16712016041) (lf 83572547584016))) (node (node (node (lf 13355835527) (lf 12214255651) (lf 13355835527) (lf 13355835527)) (lf 11879653513) (lf 7583948877) (lf 1135043461982748884)) (node (node (lf 927837190347636870) (lf 119859250413626) (lf 927837190347636870) (lf 927837190347636870)) (lf 132504104607889) (lf 136904298930389) (lf 3522847)) (node (node (lf 1269787) (lf 128657491050586) (lf 1269787) (lf 1269787)) (lf 103366643761306) (lf 9298154428528259072156) (lf 3473755)) (node (lf 35736342732825) (lf 13490512007) (lf 1071986469458690250) (lf 15369109520))) (node (node (node (lf 1138699) (lf 15033720928) (lf 1138699) (lf 1138699)) (lf 129205167022219) (lf 47834460741651) (lf 16712106216)) (node (node (lf 5570256915) (lf 15369502784) (lf 5570256915) (lf 5570256915)) (lf 1089973376418857106) (lf 122610379350171) (lf 3522863)) (node (node (lf 120409073885339) (lf 16242221170) (lf 120409073885339) (lf 120409073885339)) (lf 106115557187741) (lf 123709958095008) (lf 3309929)) (node (lf 123705863905425) (lf 50033081294923) (lf 139104396091597) (lf 10201251864))) (node (node (node (lf 1155085) (lf 13087653934) (lf 1155085) (lf 1155085)) (lf 1360113478899417126) (lf 5973385237) (lf 139104597409980)) (node (node (lf 116558434312338) (lf 15704342595) (lf 116558434312338) (lf 116558434312338)) (lf 3691307031) (lf 53332555816989) (lf 3375425)) (node (lf 121506840682651) (lf 12953551024) (lf 15638225095) (lf 3539313)) (node (lf 434217) (lf 8043708269824413548682) (lf 7584194609) (lf 10469531676)))) (node (node (node (node (lf 1597587) (lf 704542) (lf 1597587) (lf 1597587)) (lf 6715398561535624495238) (lf 5302214727) (lf 68727597867123)) (node (node (lf 43433863667727) (lf 12214640694) (lf 43433863667727) (lf 43433863667727)) (lf 35737416572945) (lf 1777753) (lf 3211543)) (node (node (lf 119307280507029) (lf 14630469718) (lf 119307280507029) (lf 119307280507029)) (lf 33539064487963) (lf 139103053766813) (lf 3408207)) (node (lf 1318945) (lf 1745097) (lf 136904835670185) (lf 10939924496))) (node (node (node (lf 13745036271623) (lf 12885426211) (lf 13745036271623) (lf 13745036271623)) (lf 1400875) (lf 7584096335) (lf 942167)) (node (node (lf 6493974569610265067656) (lf 128655343566906) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1080969475564880016) (lf 123709622395033) (lf 3260709)) (node (node (lf 50029859676187) (lf 138553095848026) (lf 50029859676187) (lf 50029859676187)) (lf 35738222026797) (lf 14967070927) (lf 3318163)) (node (lf 53330676293661) (lf 598087) (lf 1071985919098699946) (lf 136349106503696))) (node (node (node (lf 5033385995) (lf 16107044899) (lf 5033385995) (lf 5033385995)) (lf 8633913991695749628042) (lf 102158438002440724053245970) (lf 136905574121688)) (node (node (lf 12013707411) (lf 136352327729216) (lf 12013707411) (lf 12013707411)) (lf 7852171315) (lf 122610245001371) (lf 3359031)) (node (node (lf 981870491076804746) (lf 16913309820) (lf 981870491076804746) (lf 981870491076804746)) (lf 105565801365660) (lf 13060808269526108487714) (lf 3441003)) (node (lf 1008894837687255184) (lf 99739700883462732043010058) (lf 1135039063399366860) (lf 15369175064))) (node (node (node (lf 112710479126669) (lf 123156980039726) (lf 112710479126669) (lf 112710479126669)) (lf 97318524510375) (lf 14832804051) (lf 1949918)) (node (node (lf 30238650343447) (lf 16241279043) (lf 30238650343447) (lf 30238650343447)) (lf 12282380438) (lf 51133398229021) (lf 3522881)) (node (lf 121508719763613) (lf 1597507) (lf 130857454813350) (lf 3252619)) (node (lf 1876137) (lf 1679437) (lf 1085498367919587504) (lf 119857237147676))))) (node (node (node (node (node (lf 155655) (lf 133051376877596) (lf 155655) (lf 155655)) (lf 10846928731713944436742) (lf 893005) (lf 7852679267)) (node (node (lf 17043571204107) (lf 133052584837166) (lf 17043571204107) (lf 17043571204107)) (lf 1071952929991475342) (lf 14564368533) (lf 3260675)) (node (node (lf 30238650327047) (lf 16913031292) (lf 30238650327047) (lf 30238650327047)) (lf 35737953558569) (lf 53332555702301) (lf 3260741)) (node (lf 6936696433977169445004) (lf 1630403) (lf 66528037642313) (lf 3219847))) (node (node (node (lf 2617434119) (lf 15704342558) (lf 2617434119) (lf 2617434119)) (lf 3825606697) (lf 1071978770998051014) (lf 139104933028083)) (node (node (lf 113811198713999) (lf 136351656640566) (lf 113811198713999) (lf 113811198713999)) (lf 132503030849705) (lf 53332287348761) (lf 3490077)) (node (node (lf 119307280490633) (lf 16107044950) (lf 119307280490633) (lf 119307280490633)) (lf 1414162721943142426) (lf 139103322218653) (lf 3162451)) (node (lf 18144022437905) (lf 1026937276964864194) (lf 1630362445917470762) (lf 9664225296))) (node (node (node (lf 110511187370119) (lf 13825064995) (lf 110511187370119) (lf 110511187370119)) (lf 58827831894059) (lf 7584096329) (lf 8121131113)) (node (node (lf 792721505079361672) (lf 12885450816) (lf 792721505079361672) (lf 792721505079361672)) (lf 92487031301390908245950482) (lf 51133398278219) (lf 3309863)) (node (node (lf 50029859659787) (lf 133055940280416) (lf 50029859659787) (lf 50029859659787)) (lf 68723570860061) (lf 1585320401323098144) (lf 3514795)) (node (lf 88521223381137) (lf 15638012103) (lf 68727060930637) (lf 95667712540696))) (node (node (node (lf 10403045515) (lf 16644333688) (lf 10403045515) (lf 10403045515)) (lf 4094042157) (lf 1089987672217763986) (lf 1711436585662906428)) (node (node (lf 12013756563) (lf 1597526) (lf 12013756563) (lf 12013756563)) (lf 1499191) (lf 999920078253801626) (lf 3391803)) (node (node (lf 33537051025421) (lf 133057014022256) (lf 33537051025421) (lf 33537051025421)) (lf 35738222010417) (lf 893029) (lf 3309933)) (node (lf 417827) (lf 129207314784459) (lf 1958123) (lf 138548666662936)))) (node (node (node (node (lf 1204359) (lf 11677319198) (lf 1204359) (lf 1204359)) (lf 100616656707719) (lf 14832738507) (lf 134706483585203)) (node (node (lf 43433863553039) (lf 105565330604086) (lf 43433863553039) (lf 43433863553039)) (lf 35737416622121) (lf 9003002018649834406036) (lf 3482023)) (node (node (lf 100615582834835) (lf 13825253454) (lf 100615582834835) (lf 100615582834835)) (lf 35737953542169) (lf 123709890977997) (lf 3293511)) (node (lf 8117414155484147122316) (lf 598083) (lf 16175145161) (lf 3506557))) (node (node (node (lf 11208302727) (lf 16912449566) (lf 11208302727) (lf 11208302727)) (lf 11879653543) (lf 1071978770998018190) (lf 1135043461982863588)) (node (node (lf 927820697673220230) (lf 13087752250) (lf 927820697673220230) (lf 927820697673220230)) (lf 106114751733905) (lf 66526963769417) (lf 3440927)) (node (node (lf 972861642219094152) (lf 123159932829786) (lf 972861642219094152) (lf 972861642219094152)) (lf 102816351084699) (lf 8265136760400524181660) (lf 3539287)) (node (lf 53328528793617) (lf 12027628456416746422278) (lf 130307900137643) (lf 119856431841296))) (node (node (node (lf 110512261243017) (lf 14630469667) (lf 110512261243017) (lf 110512261243017)) (lf 102816082649227) (lf 12396716463577138528272) (lf 8120901689)) (node (node (lf 1812127763) (lf 119859653066816) (lf 1812127763) (lf 1812127763)) (lf 133603213598867) (lf 1558296054712582170) (lf 3408175)) (node (node (lf 120407060603027) (lf 16107044965) (lf 120407060603027) (lf 120407060603027)) (lf 68723839311917) (lf 123709890961569) (lf 3342691)) (node (lf 123705863938193) (lf 15638012041) (lf 139104396091627) (lf 10201096216))) (node (node (node (lf 13624369291) (lf 102266258800686) (lf 13624369291) (lf 13624369291)) (lf 7315234829) (lf 6241820755) (lf 139104664395965)) (node (node (lf 46731190542357) (lf 15033983072) (lf 46731190542357) (lf 46731190542357)) (lf 3825655831) (lf 53332555817045) (lf 3277117)) (node (node (lf 85837127663781805736280076) (lf 138554706460786) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1441187618644951072) (lf 1941733) (lf 3408241)) (node (lf 1466531) (lf 120410416439435) (lf 1958063) (lf 100066027552796)))) (node (node (node (node (lf 1335435) (lf 548894) (lf 1335435) (lf 1335435)) (lf 12282355879) (lf 15906480269) (lf 134156727763122)) (node (node (lf 25840603750407) (lf 12214517814) (lf 25840603750407) (lf 25840603750407)) (lf 62125695688721) (lf 5839151127) (lf 3211529)) (node (node (lf 1253401) (lf 133054732320846) (lf 1253401) (lf 1253401)) (lf 66524816023577) (lf 121510733455517) (lf 3293515)) (node (lf 1288047087694594062) (lf 1679555) (lf 136905372803273) (lf 85771570872336))) (node (node (node (lf 11208417415) (lf 12215148598) (lf 11208417415) (lf 11208417415)) (lf 15637815465) (lf 6510207049) (lf 991347)) (node (node (lf 1187857) (lf 123157785346106) (lf 1187857) (lf 1187857)) (lf 864788446912512144) (lf 123709622493337) (lf 3178789)) (node (node (lf 17044376608787) (lf 131956025983066) (lf 17044376608787) (lf 17044376608787)) (lf 102816283967642) (lf 9298167940976408625308) (lf 3490139)) (node (lf 53328528777241) (lf 13893165191) (lf 1071986469458690218) (lf 128652524994576))) (node (node (node (lf 1006739467) (lf 1335397) (lf 1006739467) (lf 1006739467)) (lf 837765199679471754) (lf 63228026216531) (lf 16712106200)) (node (node (lf 5570453523) (lf 128655746220096) (lf 5570453523) (lf 5570453523)) (lf 3825639475) (lf 121510733439179) (lf 3162419)) (node (node (lf 120409073868947) (lf 16643981413) (lf 120409073868947) (lf 120409073868947)) (lf 139101174472891) (lf 123709958062240) (lf 3342697)) (node (lf 123708011454617) (lf 58829174317131) (lf 1135039063399416036) (lf 119856968712216))) (node (node (node (lf 9887797121270329483274) (lf 113261375242286) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1360113478899417102) (lf 7852499029) (lf 139104597278908)) (node (node (lf 116558702747794) (lf 15705071722) (lf 116558702747794) (lf 116558702747794)) (lf 11437233557518980268054) (lf 68725718605909) (lf 3408193)) (node (lf 86322065875085) (lf 12953551008) (lf 15638225063) (lf 3277173)) (node (lf 434221) (lf 8634004080183119200394) (lf 1657386792527921200) (lf 13087506460)))) (node (node (node (node (lf 873787397950750854) (lf 14630469662) (lf 873787397950750854) (lf 873787397950750854)) (lf 1384489) (lf 5302214671) (lf 68727329415253)) (node (node (lf 96216999387275) (lf 15369420854) (lf 96216999387275) (lf 96216999387275)) (lf 62126769446953) (lf 53332287348821) (lf 3424537)) (node (node (lf 88520954929289) (lf 15033172054) (lf 88520954929289) (lf 88520954929289)) (lf 33539064422427) (lf 139103322218709) (lf 3457359)) (node (lf 18144022470681) (lf 1876169) (lf 9150666052578913616040) (lf 95667175669776))) (node (node (node (lf 40133852274697) (lf 12886237248) (lf 40133852274697) (lf 40133852274697)) (lf 32438747504683) (lf 6510206993) (lf 942135)) (node (node (lf 720655664502898824) (lf 131953878499386) (lf 720655664502898824) (lf 720655664502898824)) (lf 1080969475564830864) (lf 136904298930329) (lf 3309861)) (node (node (lf 50031738724379) (lf 15033213024) (lf 50031738724379) (lf 50031738724379)) (lf 35738222026781) (lf 123160269373646) (lf 3375457)) (node (lf 35736342700049) (lf 729161) (lf 1941613) (lf 138548129792016))) (node (node (node (lf 5033517067) (lf 16107462768) (lf 5033517067) (lf 5033517067)) (lf 3288703019) (lf 133605361361107) (lf 2072701)) (node (node (lf 14161191059) (lf 138551351017536) (lf 14161191059) (lf 14161191059)) (lf 4094107701) (lf 120410684874907) (lf 3178809)) (node (node (lf 981886983818403986) (lf 131957099724906) (lf 981886983818403986) (lf 981886983818403986)) (lf 138551351550138) (lf 16309379299) (lf 3457387)) (node (lf 1008911880453062800) (lf 99740291179273090748661770) (lf 16175194347) (lf 128653061865496))) (node (node (node (lf 85771571798154) (lf 11677769774) (lf 85771571798154) (lf 85771571798154)) (lf 1071953480082866342) (lf 16443416787) (lf 3162371)) (node (node (lf 47830836387863) (lf 16241942642) (lf 47830836387863) (lf 47830836387863)) (lf 100617260679318) (lf 68725718605853) (lf 3547567)) (node (lf 103914386137229) (lf 581699) (lf 127558517047462) (lf 3277175)) (node (lf 15302197410) (lf 630859) (lf 132507124990128) (lf 123155772080156))))) (node (node (node (node (node (lf 548871) (lf 136349911810076) (lf 548871) (lf 548871)) (lf 100617059377319) (lf 630797) (lf 7852679219)) (node (node (lf 17043571204103) (lf 136351119769646) (lf 17043571204103) (lf 17043571204103)) (lf 1450033) (lf 16443482325) (lf 3293443)) (node (node (lf 47830836371463) (lf 13825130574) (lf 47830836371463) (lf 47830836371463)) (lf 35737953558553) (lf 68725987057693) (lf 3293509)) (node (lf 8117288054694580748428) (lf 1663171) (lf 66528037642281) (lf 3375485))) (node (node (node (lf 4764917767) (lf 16107044894) (lf 4764917767) (lf 4764917767)) (lf 3288670217) (lf 999912930287337614) (lf 136905641320661)) (node (node (lf 113811198697611) (lf 138550679928886) (lf 113811198697611) (lf 113811198697611)) (lf 106114751783057) (lf 66526426882073) (lf 3522845)) (node (node (lf 720660063086346376) (lf 16241279062) (lf 720660063086346376) (lf 720660063086346376)) (lf 103916399648939) (lf 139103053717661) (lf 3359063)) (node (lf 35736342749209) (lf 1630279) (lf 1630362445917274154) (lf 13087408144))) (node (node (node (lf 92919001391241) (lf 13825761358) (lf 92919001391241) (lf 92919001391241)) (lf 58827026554891) (lf 6510157841) (lf 8121131097)) (node (node (lf 1204243) (lf 13087801408) (lf 1204243) (lf 1204243)) (lf 102816619585683) (lf 50033349713947) (lf 3244331)) (node (node (lf 50031738740763) (lf 136354475212896) (lf 50031738740763) (lf 50031738740763)) (lf 35738221977629) (lf 123710025212121) (lf 3539297)) (node (lf 106113677893785) (lf 13490512009) (lf 110016382146554406048989228) (lf 100065759117336))) (node (node (node (lf 11476787339) (lf 16912449571) (lf 11476787339) (lf 11476787339)) (lf 3288702989) (lf 1089990970752647314) (lf 1711436585126035516)) (node (node (lf 14161240211) (lf 14630469699) (lf 14161240211) (lf 14161240211)) (lf 3825655859) (lf 990912328639266970) (lf 3473723)) (node (node (lf 51131384569883) (lf 136355548954736) (lf 51131384569883) (lf 51131384569883)) (lf 1441187618913452080) (lf 958565) (lf 3342701)) (node (lf 811043) (lf 120410282221707) (lf 16040943823) (lf 10469228572)))) (node (node (node (node (lf 1335431) (lf 12214255646) (lf 1335431) (lf 1335431)) (lf 12282306727) (lf 15906480331) (lf 133605898215603)) (node (node (lf 25840603750411) (lf 12214362166) (lf 25840603750411) (lf 25840603750411)) (lf 62125695688745) (lf 5973401683) (lf 3514795)) (node (node (lf 100615582834823) (lf 15369617486) (lf 100615582834823) (lf 100615582834823)) (lf 66524816023605) (lf 139103322218715) (lf 3342663)) (node (lf 8117414157133615890572) (lf 630851) (lf 16175145129) (lf 3539325))) (node (node (node (lf 10134610055) (lf 11677319203) (lf 10134610055) (lf 10134610055)) (lf 11342766217) (lf 8781650092016033906830) (lf 1117027414004498644)) (node (node (lf 927837190414786698) (lf 113262180548666) (lf 927837190414786698) (lf 927837190414786698)) (lf 132504104607913) (lf 53332287234073) (lf 3473695)) (node (node (lf 972865490711134344) (lf 14630559834) (lf 972865490711134344) (lf 972865490711134344)) (lf 103366643826858) (lf 9298167940976811344028) (lf 3359067)) (node (lf 53330676293663) (lf 13893181639) (lf 131407411962027) (lf 123154966773776))) (node (node (node (lf 900812294115631238) (lf 14631067738) (lf 900812294115631238) (lf 900812294115631238)) (lf 129205167055019) (lf 1728595) (lf 136905641238745)) (node (node (lf 3422740499) (lf 123158187999296) (lf 3422740499) (lf 3422740499)) (lf 837769598262853778) (lf 1558295504352788506) (lf 3457327)) (node (node (lf 102814874558603) (lf 16108003440) (lf 102814874558603) (lf 102814874558603)) (lf 68723839311901) (lf 123709958095064) (lf 3178857)) (node (lf 123708011454621) (lf 1044953874296258696) (lf 132507057873101) (lf 13087473688))) (node (node (node (lf 13624500363) (lf 105564793733166) (lf 13624500363) (lf 13624500363)) (lf 1433647) (lf 7852433491) (lf 139104127525053)) (node (node (lf 86321931657363) (lf 1597541) (lf 86321931657363) (lf 86321931657363)) (lf 3691405351) (lf 53332555817037) (lf 3309885)) (node (node (lf 88521223397525) (lf 138555109113976) (lf 88521223397525) (lf 88521223397525)) (lf 106115557105825) (lf 2007269) (lf 3457393)) (node (lf 1859747) (lf 129206509461643) (lf 16040714415) (lf 102265050841116)))) (node (node (node (node (lf 1597579) (lf 1597470) (lf 1597579) (lf 1597579)) (lf 11745419399) (lf 1062970472097464460) (lf 133605831098546)) (node (node (lf 43432789794823) (lf 119858981978166) (lf 43432789794823) (lf 43432789794823)) (lf 35737416605713) (lf 5839052823) (lf 3178765)) (node (node (lf 84628054252200188107210772) (lf 136353267253326) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 94300641405253634983526424) (lf 139103053766861) (lf 3342667)) (node (lf 1288047087694561294) (lf 1745091) (lf 136905372803241) (lf 9663922192))) (node (node (node (lf 13355901063) (lf 12482723875) (lf 13355901063) (lf 13355901063)) (lf 15637749897) (lf 7583948873) (lf 991319)) (node (node (lf 82208726765350394861289480) (lf 12483076154) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 1080969475564880040) (lf 136903762026649) (lf 3195173)) (node (node (lf 17044376608779) (lf 133055537627226) (lf 17044376608779) (lf 17044376608779)) (lf 1548349) (lf 15101321435) (lf 3539291)) (node (lf 35736342732817) (lf 927851487757353094) (lf 1071986469458493610) (lf 131951059927056))) (node (node (node (lf 1812062219) (lf 1876131) (lf 1812062219) (lf 1812062219)) (lf 1053937981793255562) (lf 50033618214931) (lf 136905574121688)) (node (node (lf 10134659219) (lf 131954281152576) (lf 10134659219) (lf 10134659219)) (lf 4094074931) (lf 122610245066955) (lf 3309875)) (node (node (lf 120409073868939) (lf 16644874360) (lf 120409073868939) (lf 120409073868939)) (lf 139100906021021) (lf 123709823844512) (lf 3359083)) (node (lf 123708011454609) (lf 58829979639883) (lf 1080994218402152652) (lf 123155503644696))) (node (node (node (lf 86321394720907) (lf 11677646894) (lf 86321394720907) (lf 86321394720907)) (lf 1360113478899384334) (lf 7852433429) (lf 139104060407996)) (node (node (lf 1237015) (lf 16107044931) (lf 1237015) (lf 1237015)) (lf 100617327796375) (lf 51133398294557) (lf 3473729)) (node (lf 121506572230805) (lf 106115489988768) (lf 16040878247) (lf 3309941)) (node (lf 10773348927599370633250) (lf 8634058123378647646346) (lf 132507057856689) (lf 113260167282716)))) (node (node (node (node (lf 1105927) (lf 15033171998) (lf 1105927) (lf 1105927)) (lf 3288670247) (lf 1504245711217672206) (lf 68727597867093)) (node (node (lf 113809185431691) (lf 128655075131446) (lf 113809185431691) (lf 113809185431691)) (lf 62126769446929) (lf 48934106603545) (lf 3244315)) (node (node (lf 119307817394327) (lf 827478) (lf 119307817394327) (lf 119307817394327)) (lf 1414163272303001642) (lf 123709890928797) (lf 3490127)) (node (lf 18144022470673) (lf 1745101) (lf 1925227) (lf 100065222246416))) (node (node (node (lf 9740205152083657170950) (lf 1597475) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 58827026571307) (lf 7583948817) (lf 712759)) (node (node (lf 792713258540826760) (lf 133053390143546) (lf 792713258540826760) (lf 792713258540826760)) (lf 1466419) (lf 136903761928345) (lf 3326245)) (node (node (lf 32437673615379) (lf 15369764960) (lf 32437673615379) (lf 32437673615379)) (lf 68723839311931) (lf 1843297) (lf 3408225)) (node (lf 53328528744465) (lf 860233) (lf 68727060930667) (lf 85772107743256))) (node (node (node (lf 10403029131) (lf 16241279011) (lf 10403029131) (lf 10403029131)) (lf 4094009387) (lf 133604958691475) (lf 68726792364093)) (node (node (lf 10403111059) (lf 13825065027) (lf 10403111059) (lf 10403111059)) (lf 3825639445) (lf 999920078253867210) (lf 3211577)) (node (node (lf 981886983818403978) (lf 133056611369066) (lf 981886983818403978) (lf 981886983818403978)) (lf 138551150198940) (lf 8929278099347788546210) (lf 3506539)) (node (lf 1335331) (lf 99740291233316286277107722) (lf 1974511) (lf 131951596797976))) (node (node (node (lf 112159850864778) (lf 15369355310) (lf 112159850864778) (lf 112159850864778)) (lf 8781442908838841073806) (lf 14295916693) (lf 3187075)) (node (node (lf 47832447000599) (lf 16643981379) (lf 47832447000599) (lf 47832447000599)) (lf 12282282134) (lf 68725987057749) (lf 3178821)) (node (lf 121506572181645) (lf 614467) (lf 130857454583974) (lf 3342711)) (node (lf 1368103) (lf 6241755211) (lf 132507124957360) (lf 15369207836))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138548935098396) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 96218610196615) (lf 7315628109) (lf 134706483716307)) (node (node (lf 25840603766799) (lf 138550143057966) (lf 25840603766799) (lf 25840603766799)) (lf 35737416622125) (lf 14832803989) (lf 3326211)) (node (node (lf 47832447049751) (lf 119860592590926) (lf 47832447049751) (lf 47832447049751)) (lf 66524816023607) (lf 105180088500219139439820828) (lf 3342661)) (node (lf 8117414157133615939732) (lf 1728707) (lf 13282196222757233557544) (lf 3391869))) (node (node (node (lf 9597689991) (lf 16241279006) (lf 9597689991) (lf 9597689991)) (lf 3825541129) (lf 1071970524325265550) (lf 139104664576213)) (node (node (lf 113811198697607) (lf 105565599039546) (lf 113811198697607) (lf 113811198697607)) (lf 132504104607919) (lf 66526963769429) (lf 3359007)) (node (node (lf 7969714099905612644488) (lf 16643981398) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916399648923) (lf 139103053652125) (lf 3424599)) (node (lf 53328528793625) (lf 47834058006599) (lf 1630361895557480490) (lf 113259361976336))) (node (node (node (lf 110511187435657) (lf 704547) (lf 110511187435657) (lf 110511187435657)) (lf 58827831861259) (lf 7584096273) (lf 8121131065)) (node (node (lf 1543675923) (lf 113262583201856) (lf 1543675923) (lf 1543675923)) (lf 133603213631667) (lf 1558296054712647754) (lf 3326251)) (node (node (lf 85232590957988797898440714) (lf 138553498501216) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 68723839311925) (lf 123710025212065) (lf 3162467)) (node (lf 123705863938201) (lf 15638143177) (lf 110016824868412175078228012) (lf 102264782405656))) (node (node (node (lf 13624270987) (lf 16912769148) (lf 13624270987) (lf 13624270987)) (lf 7315267629) (lf 1744981) (lf 139104664527069)) (node (node (lf 14161436819) (lf 14631329882) (lf 14161436819) (lf 14161436819)) (lf 31339772698647) (lf 999919527894007962) (lf 3506491)) (node (node (lf 85835946946058649289785356) (lf 138554572243056) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 1441187618913452064) (lf 1876195) (lf 3285391)) (node (lf 1368227) (lf 129206375243915) (lf 16040943791) (lf 10940022812)))) (node (node (node (node (lf 1597575) (lf 12482723870) (lf 1597575) (lf 1597575)) (lf 11342766215) (lf 15906611405) (lf 134156727894226)) (node (node (lf 43432789794827) (lf 13087719478) (lf 43432789794827) (lf 43432789794827)) (lf 35737416622097) (lf 5973401623) (lf 3547567)) (node (node (lf 83573018345606) (lf 128656685744206) (lf 83573018345606) (lf 83573018345606)) (lf 35737953443865) (lf 123709890977949) (lf 3162443)) (node (lf 17044242358287) (lf 696387) (lf 16712016073) (lf 3383707))) (node (node (node (lf 11208351879) (lf 11678277678) (lf 11208351879) (lf 11208351879)) (lf 15637749927) (lf 6510207053) (lf 1135041812513980628)) (node (node (lf 927837190414786694) (lf 12482953274) (lf 927837190414786694) (lf 927837190414786694)) (lf 132503030800529) (lf 66526963769369) (lf 3490079)) (node (node (lf 972865490711117960) (lf 15369715802) (lf 972865490711117960) (lf 972865490711117960)) (lf 103366643826842) (lf 9298167940976811278492) (lf 3391835)) (node (lf 18143888220177) (lf 113812943986823) (lf 129207851638955) (lf 9664503824))) (node (node (node (lf 900812294652502150) (lf 15033172003) (lf 900812294652502150) (lf 900812294652502150)) (lf 129204361715851) (lf 50033618231379) (lf 136905574121688)) (node (node (lf 3422773267) (lf 12885729344) (lf 3422773267) (lf 3422773267)) (lf 1089971177395601554) (lf 122610379350227) (lf 3506479)) (node (node (lf 120407060603019) (lf 16241279077) (lf 120407060603019) (lf 120407060603019)) (lf 95509714816837451367415836) (lf 1013431976714764448) (lf 3211625)) (node (lf 106113677861009) (lf 1663051) (lf 139104127639757) (lf 113259898847256))) (node (node (node (lf 7453250302387237781643) (lf 11677491246) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11142049619144025096206) (lf 7852466261) (lf 139104597410012)) (node (node (lf 117108525703317) (lf 1876163) (lf 117108525703317) (lf 117108525703317)) (lf 3691405335) (lf 68725987057755) (lf 3350935)) (node (lf 103914654638235) (lf 106115489988768) (lf 16040927459) (lf 3482023)) (node (lf 368681) (lf 129207314768011) (lf 1974385) (lf 105563585773596)))) (node (node (node (node (lf 1335443) (lf 13825064990) (lf 1335443) (lf 1335443)) (lf 12282290311) (lf 1695823) (lf 2007157)) (node (node (lf 43433863536647) (lf 123157516910646) (lf 43433863536647) (lf 43433863536647)) (lf 62126769446957) (lf 12617969311018801217558) (lf 3490065)) (node (node (lf 84628054252200188107210760) (lf 138552290541646) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1531963) (lf 121510733389981) (lf 3359055)) (node (lf 1288046537603203086) (lf 1679561) (lf 132506789159081) (lf 9663963152))) (node (node (node (lf 13356032135) (lf 12483584058) (lf 13356032135) (lf 13356032135)) (lf 1044931881915957384) (lf 5302198289) (lf 991287)) (node (node (lf 97317584773263) (lf 15369453626) (lf 97317584773263) (lf 97317584773263)) (lf 1080961229026295952) (lf 136904298930377) (lf 3227941)) (node (node (lf 32437673631771) (lf 136354072559706) (lf 32437673631771) (lf 32437673631771)) (lf 35738222026805) (lf 15101321423) (lf 3244381)) (node (lf 53328528777233) (lf 1646665) (lf 1062978719843958954) (lf 133050571571216))) (node (node (node (lf 2885902347) (lf 15704809578) (lf 2885902347) (lf 2885902347)) (lf 1053944578863022218) (lf 63228026183699) (lf 16712007896)) (node (node (lf 10403094675) (lf 133053792796736) (lf 10403094675) (lf 10403094675)) (lf 3557187605) (lf 122610245066907) (lf 3326259)) (node (node (lf 837755303000948874) (lf 16912449637) (lf 837755303000948874) (lf 837755303000948874)) (lf 139101174472861) (lf 1859683) (lf 3391851)) (node (lf 864779649611399312) (lf 58829174300683) (lf 1135037413930598604) (lf 10201374744))) (node (node (node (lf 112710479093899) (lf 119858445107246) (lf 112710479093899) (lf 112710479093899)) (lf 1360112928808026126) (lf 14564368595) (lf 1958111)) (node (node (lf 17044108140551) (lf 16107724912) (lf 17044108140551) (lf 17044108140551)) (lf 12282380454) (lf 68725718605901) (lf 3506497)) (node (lf 121506572230797) (lf 12953452704) (lf 130857454813382) (lf 3342709)) (node (lf 1384611) (lf 8634058124478159274122) (lf 132507124990184) (lf 10469687324)))) (node (node (node (node (lf 1543626759) (lf 827422) (lf 1543626759) (lf 1543626759)) (lf 3825541159) (lf 122609439695047) (lf 68727597867061)) (node (node (lf 96216999387271) (lf 131953610063926) (lf 96216999387271) (lf 96216999387271)) (lf 106114751783081) (lf 53332287348809) (lf 3375389)) (node (node (lf 119307280507017) (lf 1876054) (lf 119307280507017) (lf 119307280507017)) (lf 1414163272303001626) (lf 139103322218701) (lf 3211601)) (node (lf 35736342749213) (lf 1876173) (lf 59930564976683) (lf 102264245534736))) (node (node (node (lf 84122371432583) (lf 1335363) (lf 84122371432583) (lf 84122371432583)) (lf 58827831877675) (lf 7584096333) (lf 1684412238985347126)) (node (node (lf 792721505079378060) (lf 136351925076026) (lf 792721505079378060) (lf 792721505079378060)) (lf 32439284441139) (lf 1008925627771322520) (lf 3162407)) (node (node (lf 50029859659795) (lf 128657893703776) (lf 50029859659795) (lf 50029859659795)) (lf 68723570860085) (lf 6510321753) (lf 3473761)) (node (lf 53330676293657) (lf 598025) (lf 62129722712109) (lf 10200793112))) (node (node (node (lf 11476770955) (lf 16241680498) (lf 11476770955) (lf 11476770955)) (lf 3020251149) (lf 133605361344659) (lf 1711436585663037532)) (node (node (lf 12013723795) (lf 13826023502) (lf 12013723795) (lf 12013723795)) (lf 7852204085) (lf 8191345281055680184474) (lf 3309881)) (node (node (lf 981886983751221386) (lf 136355146301546) (lf 981886983751221386) (lf 981886983751221386)) (lf 138551351550108) (lf 827491) (lf 3539307)) (node (lf 319523) (lf 120410416455883) (lf 16175194319) (lf 133051108442136))) (node (node (node (lf 112160656171146) (lf 128654538260526) (lf 112160656171146) (lf 112160656171146)) (lf 1071953480082866318) (lf 14832836821) (lf 3195139)) (node (node (lf 30238650327059) (lf 16644595832) (lf 30238650327059) (lf 30238650327059)) (lf 100617260679318) (lf 53332555767837) (lf 3195205)) (node (lf 121508719730837) (lf 680003) (lf 130857051930790) (lf 3449251)) (node (lf 30239724216359) (lf 7315497035) (lf 132506990739632) (lf 128653330300956))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25be3d6829310f1 0x21b22e3c5630b8d 0x1e824b8c293053a 0x25c64b8879b0522) (w 0x25144b9c4391229 0x9ca4bbc96512eb 0x1e3c3534979810e 0x10a24bec6f112f7)) (q (w 0x1e3c378497f80ca 0x260e4be83689303 0x6b44c2c1450321 0x261e49b8829117e) (w 0x10a24c4c0650151 0x1a3c37c498b8146 0xdac34686f68df3 0x4c4197498d8d5e))) (q (q (w 0x26460a288b2931f 0x1b224c9c55b0aed 0x25ec39d49958f1e 0x10a24ccc195132f) (w 0x1e3c370499b8102 0x1e524cec73b0dc3 0x1aea4cfc825088e 0x26860fa87050e72)) (q (w 0x260436449a38722 0x269e1f484dc934b 0x26a61c283890b61 0x1da24d5c4470f65) (w 0x18c21449ad8f1e 0x26c61f584e3135f 0x1a5a358c68f0d61 0x93414146978e86)))) (q (q (q (w 0x26d611c83309367 0x1b240c982730262 0x1ee24dbc6910d4e 0x84417e49b9888e) (w 0xa441b549bb821a 0x1b343b786ac937b 0x270619d8800937f 0xbe24e1c10b05f1)) (q (w 0x111c3d049c581ea 0x27260a28192938f 0x18d443a49cb835a 0x18f445149cd910a) (w 0x18dc44949cf8c6a 0x7ea4e8c9cf124e 0x90c13940138026 0x2756405880f13a7))) (q (q (w 0x275e0d681a90f59 0x27660f582cb0035 0xb0c35987810da5 0xcf41b246d383ea) (w 0x187c19f866093b7 0xa342c285f293bb 0x2786015804e93bf 0x263a4f1c9bf0325)) (q (w 0x1ab41b38193066a 0x1b34348868b0de2 0x3e40ca46c98d92 0x1b84378498f834e) (w 0xcf41b3831d13cb 0x71c46649e7835a 0x172c2fb49e9838a 0x27b629a855093d7))))) (q (q (q (q (w 0xe4439b87790e01 0x84c2bc45078a0e 0x27be31186128e6f 0x27c61b4897d0329) (w 0x1cf24f9c4b90aa5 0x154a4fac7870f12 0x212400d49f78976 0x1d0c3a049f991c6)) (q (w 0x1c6a4fdc6f70e83 0x12ec32c471b8ede 0x19662b4856d12aa 0x1c724fec2ad06ed) (w 0x1e24379471d8e86 0x53c00d49ff8f0e 0x1e3c3964a018296 0x1b9a502c73b1407))) (q (q (w 0x1e243714a078d1a 0x1cca505c6a91413 0x28044584a07940e 0x6a500c8ab106e) (w 0x534426c8e7109a 0x280650081510292 0x6a506ca030f09 0x6a507c8671206)) (q (w 0x6a41dc8c51076 0x6a428c85111d6 0xdca41bc8ab106e 0x147c2a84a1186ba) (w 0x154c25c84b30746 0x146c1d14a138a6e 0x284c4824a158a3e 0x1b3634586cc9427)))) (q (q (q (w 0x56a50bc6f504ea 0x55a0adc15d0022 0x6a0aec0150032 0xe1c26e485590aa) (w 0x1e3c36c4a19870a 0x286e15e831e8db3 0x28762b5856d0cdd 0x1c92393c77f0e4d)) (q (w 0x18d44b647258f1e 0x26b43534a1f9252 0x288606e81108d4f 0x2324511c63d1115) (w 0x203431e8818944b 0x223c419801a944f 0x1b4634786d09067 0x23244498307124d))) (q (q (w 0x28ae31e88a49453 0xe8a516c21305fd 0x12844514a2f8a2a 0x1e1a518c8971126) (w 0x1a3435747878f12 0x1abe11781fa8d1b 0x7d436e87830d69 0x246c31a89449467)) (q (w 0x247c42481fa946b 0x28de37e83909093 0x28e62b5856d0ce1 0x219e4ac886703f5) (w 0x28ee4578635117d 0x28f640c86351051 0x20a251fc4bb13a1 0x1af2520c80d0c6e)))))) (q (q (q (q (q (w 0x2682344c1f50d12 0xa0a35ec39105ba 0x188c32949a180c6 0x195c2b686ae9487) (w 0x1842357c1e70ca6 0x1a41964a458ada 0x27ec1b44a47865e 0x21e412588509493)) (q (w 0x225c31b89449497 0x232431c88d6949b 0x294631c8942949f 0x17b433c4a539236) (w 0x295e311861094ab 0xda252cc55b0b65 0x14dc33c4a5b942e 0x1c5e3c7871694bb))) (q (q (w 0x185252fc7890e5d 0x28542a64a618ab6 0x259a531c6570b26 0x188c3274a658b12) (w 0x29a638d86ac94cf 0x17ea535c5891245 0x8cc0fd4a6d8ba2 0x7ac17b4a6f8cae)) (q (w 0x12ec32c8a6f03ce 0x19660e983770c82 0x29be243817f01e5 0x10ac21180670151) (w 0x29be06a8a6e94e3 0x29ce4aa8635123d 0x15f253ac3eb09b9 0xa0a53bc2130bd6)))) (q (q (q (w 0x10a40368a798426 0x201a53dc0a50bda 0x22f253ec33d0676 0x221a53fc8030676) (w 0x15fa540c7e9069a 0x652541c3830712 0x28cc18a498d931a 0xcc2542c9531467)) (q (w 0x268633b824b1342 0x2a1e41788710035 0x211646f88450035 0x24aa544c5170309) (w 0x183a545c7fb0272 0x9fa546c5670ada 0x652547c0a50496 0x17f2548c275137e))) (q (q (w 0xa7c1404a93845e 0x15b43284a95840a 0xb1417c4a978ad2 0xf1c2fe4a998216) (w 0x1a2e345876c9537 0x1db643a84a11109 0x1fec4a384fb1255 0x2a7e2c583cc953b)) (q (w 0x10aa3c7c78f0ea9 0x90c1904aa18766 0xa3c1b54aa38686 0x17c03280b8954b) (w 0x17cc4d68754954f 0x26043aa49ad8b46 0x111c3d54aa986ce 0x27fc1b34aab9266))))) (q (q (q (q (w 0x2abe3c78784955b 0x175a558c4471245 0xd42154ab38ad6 0x2ade4f2831e956b) (w 0x1e0433d4ab986ce 0x7d400386b31577 0x2afe11e8245157b 0x17da560c2850bf5)) (q (w 0x26941b44ac38b76 0x19ec0034ac584e6 0x1d542d1467b8cfa 0x1e1c3b5467d8d22) (w 0x1dae30b86608eab 0x1b8c563c7890d95 0xc1418387e08dc7 0x27964f283209593))) (q (q (w 0x2212565c35d06e1 0x1ba2566c8bf0486 0x1b843c2468f8d1e 0x1a403585b88dd3) (w 0x2b462dd85b2959f 0x2b4e03280670b71 0x244256ac30706d5 0x111c3ee4ad7888e)) (q (w 0x2b6e223882495b3 0x1ea256ecab10f51 0x14445174adf888e 0x2b86240862c945f) (w 0x1b94571c76f0eb5 0x2b9e115827e95cb 0xc82574c2430b49 0x1d5a575c5a515ca)))) (q (q (q (w 0x11ec2314aed8f12 0x2bc62c585f695df 0x17f23abcac70ead 0x121433a4ac7850a) (w 0xe141c384e695e7 0x1bf43c0872295eb 0x1c3e3c0870e8e47 0x2bde1c883d90dfa)) (q (w 0x8da57cc6290ce5 0x235257dc3c50786 0xa3c3da4afd8bfa 0x9b41488aff9102) (w 0x2bfe4b88afe9603 0x2362581c5bd0cc9 0x10f446a43098612 0x2c1e2f68428960b))) (q (q (w 0x1fba584c50b0745 0x11fc1d14b0b8686 0x2c3e2ef8678961b 0x229a588c4b70745) (w 0x14245844b138486 0x2c5e2c08656962b 0x6a58cc2330cad 0x19923e0c7cd0f82)) (q (w 0x1bf2348c6910f0a 0x2aee1c880071576 0x3ac074803b0072 0xe60d78115022e) (w 0xee15f82c11579 0x3a61a983510a61 0x1842075c1f70035 0x160432841158aae))))))) (q (q (q (q (q (q (w 0x14c6163833283ef 0x248a58dc5e31241 0x12043374b1d887a 0x246409d87f6963f) (w 0x7e402483a29643 0x2c8e1e083b48093 0x14ba524ca490a85 0xbfa296c52d073a)) (q (w 0xb1c17c452f858e 0x2c9e242860e964b 0x150a594c45b09c2 0x14343394b2b8946) (w 0x21a4043879c965b 0x29662f18a58965f 0x644598c9970a85 0x139c20584e09667))) (q (q (w 0x2cde07d8190966b 0x1aa259cc2c70c29 0x282c0c94b3b8f12 0xcf40d4831f167b) (w 0x2d060ea8550967f 0x2cdc5a1ca0b0641 0x1ac1f94b45826e 0xd9a5a3c4e109ba)) (q (w 0x182c3164b49869a 0x175e20785d69697 0x1a4626386910e59 0x17f25a6c5bd0b41) (w 0x2d4633b8b4f8b12 0xdca5a9c48f0a85 0x2cec3974b55838a 0x51426589850e5f)))) (q (q (q (w 0x11542278aba9677 0x12e425983a288ab 0x2c462588b108967 0x2d5e1ea81390995) (w 0x1cc22ebc5d70bed 0x7ea3adc75b0ede 0x4dc0c8476f8412 0x1e440ce87bc96b3)) (q (w 0x2fc013804e96b7 0x13bc26540278186 0x17b45738282809f 0x26be03589ae95cf) (w 0x28162648a050a85 0xf6c34386ef0e29 0xb1c3084b5d800e 0x2d8621c887896bf))) (q (q (w 0x15e25b1c3350661 0xdda5b2c20d0b1a 0x1d405d4b678556 0x2dae1ab837296d3) (w 0x1fa2213c677084d 0x82c17e4b6d86aa 0x2dc61a88b5496df 0x10bc383c7070721)) (q (w 0x2dd61ab8b5496e7 0xbda5bbc0370af1 0x179433c4b798c12 0x2df64ff866496f7) (w 0x197a5bfc0810329 0x9444ec4b8193ea 0x2e160e885529707 0x2d225c3c9970321))))) (q (q (q (q (w 0x108a5c4c7450df2 0xc7a5c5c4290062 0xcb44354b8d8686 0x15425c7c3350686) (w 0xab41b84b918332 0x2e5624c86569727 0x6425cbc4990a85 0x1e0437e4b99820e)) (q (w 0xbe237ec3910e8e 0x178c33c4b9b81c2 0x2e7e2c88656973b 0x2e862c8820d0af1) (w 0x21d431e886903f6 0x178c2ad887d105e 0x1c063808390905f 0x1d9c381843f0721))) (q (q (w 0x197c17086210ee6 0x15e401b83b49747 0xecc2bf4ba58aee 0x20be41789cc974f) (w 0x19ba5d4c5890c9d 0x25fc2da4bab8c46 0x8e41e785b4975b 0x2ec60a28322975f)) (q (w 0x2ece1f1850b09b9 0x1e6a5dac6170cc5 0x10f42a88bb78396 0x2eee0a284ca9773) (w 0x2ede21e8bb70aa9 0x1c141c84bbd8fd2 0x2efe318860e8e0b 0x21aa5e0c5db0cf1)))) (q (q (q (w 0x2db60a2813916da 0x194a391c7230721 0x1d0c3994bc3896a 0x2f160aa84e68e67) (w 0x1cb61b389810e59 0x19ba245c0ef0915 0x2e242a145118a22 0x16c403683f09303)) (q (w 0xfb45d64b898b66 0x2f1e28d866e975b 0x2f262a8847f0aa5 0x15325e5c5350a99) (w 0x1ba43314bcd8a6e 0x2f462c485f6979f 0x2f4e43681d50f35 0xbda5eac0890325))) (q (q (w 0x27825ebc2f90066 0x36407949e1845a 0xb460f582d081b3 0x118210cc1e70431) (w 0x15b43164461870e 0x18be2b6862e8c5b 0xed22aec1ed0ab9 0x7ac16743b58706)) (q (w 0x94e0f48252859f 0x95212bc1e904ad 0xe141f8425583d2 0x118e1c3846287e3) (w 0x18aa232c38708c9 0x7ac166462b8ada 0x18c62b68630859b 0xfd212cc1e904b1)))))) (q (q (q (q (q (w 0x15ac2ea43f5870a 0xfce1c283f28bab 0x166a1fbc38507ed 0x15ac2ec459b8ad2) (w 0x174e2b585d28bb3 0x2bba57fc36115fd 0x15b45704aef870e 0x2c8e1c18b2295c3)) (q (w 0xf725a5c56d1695 0xdf41ed43dd86fa 0xf661be83d887b7 0x161a124c1e10491) (w 0x159431045878ac2 0xb0e0f182c28c43 0x17122e4c5630b91 0xdfc22c45c58ac6))) (q (q (w 0x80e0ef820288b3 0x15621d5c37b0755 0xeb454f41e583ca 0x2a3e2f68a8e8ab3) (w 0x2e2a53ac53914e9 0x4345b74a9f8a6e 0x269e29c89a696df 0x1b4a5ecc5370aa5)) (q (w 0x218454246d383c6 0x1dbe0f4876e950b 0x2afa5aec37d16b9 0xdfc22a4abf83c2) (w 0x298e54b8a6288ab 0x1a342c685000d 0x19fc00346878d0e 0x1a0634080068cff)))) (q (q (q (w 0x7d2003c683000d 0x1ad40fa46838d66 0x1ad635b81f48d67 0x7d235bc6b903e9) (w 0x1bfc1c841f58d76 0xe4638183908d73 0x18fa35dc77b0c7d 0x1e24350463f8efa)) (q (w 0x1a6e3bf869a8d43 0x1a92351c7430d45 0x1e043a346a58df6 0x1afe3c086be8df7) (w 0x1aca33fc7830cfd 0x1e0c35c46b38f06 0x1a063bc86808d73 0x1c0235ac7790d69))) (q (q (w 0x1d9c00346ff8ef2 0x1ade3b386b6800f 0x1c2a1c8c7670721 0x1ce438947018e72) (w 0x1c2e39c87208e07 0x1c12342c7390d09 0x1bbc36347058e72 0x1b5e37786d68d8f)) (q (w 0x6a343c6ef0d0d 0x7b400d41e783ce 0x7760ee801a83db 0x6a0f4c1e90035) (w 0x20fc00d41eb83d6 0x1c4e429801a8ddf 0x6a390c8090035 0x216c00d473990be))))) (q (q (q (q (w 0x1d1e3f3801a8e87 0x6a3b3c8630035 0x1e6400d477990ae 0x3600681fa8037) (w 0x7ea00bc01703f5 0xe040f241fb9082 0x23bc42a41e58abe 0x15762b3855c8ef7)) (q (w 0x7b23bec47b1695 0x20f40ee41ed8712 0x1bbe1bc86ee83bb 0x7ea389c8ed0e25) (w 0x177c54f41fb91de 0x1c8640a87208eff 0x1d0a39cc8fb0e71 0x1fcc3a3474391ee))) (q (q (w 0x1d9e47f87668e8f 0x6a3bcc8f30ef1 0x66c5a2401b8f4a 0x1e0e07384608f03) (w 0x2e323c4ca09063d 0x340f547998276 0x13a42a847a58026 0x202619d83668fcf)) (q (w 0x95241fc6f306d1 0x954199484180d2 0x215600880e510a7 0x4e45ab872f166d) (w 0x1cbc0c948578f86 0x217e1f284e290b7 0xf7c3cd808910e5 0x4c43f484e30396)))) (q (q (q (w 0x3ec59b819516b2 0x1aa2431c1990a16 0x4e45cc47898f12 0x2a7e23c8b2691df) (w 0x2c9e308847b0c29 0x13a42908b570fd1 0x21dc405853710e6 0x29a40c94b458a6a)) (q (w 0x15bc33c4b4b883a 0x19e25c6c9cd0c9e 0x2f764408bdb8bba 0x19e25efc1931015) (w 0x2f8e4398be18bd2 0x11fc2428b8d153d 0x2f9658889cc971b 0x2e3443e88710a9a))) (q (q (w 0x2e36438887d0746 0x13325f3cab30bed 0x17545e34be98e5e 0x2abe5578b4c978f) (w 0x65408281010d0d 0x2fb61a5868897d7 0x132a5f7c3cf0851 0x13ec09d8665141a)) (q (w 0x18945d44bf18686 0x268a5f9c9cd1753 0x2d322c1c5850b06 0x1fa42ab8b570eb6) (w 0xf54274851d153e 0x74427d88568b0b 0x15543cd87e90332 0x22042c2843d176e)))))))) (q (q (q (q (q (q (q (w 0x21d4438887d0746 0x21dc29b88731016 0x20bc43f8b8d0a6a 0x215e27d8b568b0b) (w 0x21f41d18bf30b09 0x2fcc5e3458590e2 0xe8c2c288870c4e 0x2f94417887110fa)) (q (w 0x2f4a2c2c87d10e2 0x64c3328089069a 0x1cd450186b10f0a 0x16f4405813916ae) (w 0x1fa427485530332 0x2e362a68bdd0a42 0x16125dbc5570b41 0x2e36417887f171a))) (q (q (w 0x2f8a5e3cb7d06d1 0xb1c5c74b8d971a 0x18f4332823910d2 0x2b8c3c2886b0b4a) (w 0x2e3e3988a0317e2 0x13a42908b450fd2 0x14dc43983d510ea 0x13ec5c78b56968b)) (q (w 0x2d145de8b8f87aa 0x202c43a85850b7a 0x21fc5c6853710e6 0x16244e64b45905e) (w 0x21d45c785bb0bee 0x2ef62c48656971b 0x2d165a28881139a 0x2e3c3f485211771)))) (q (q (q (w 0x21fc44085bd10ea 0x14840e585509773 0x16145dc880a97a7 0x1d543304bb9905e) (w 0x2ee65dc8be28eab 0x6223adc75b0999 0x11525f2c3350262 0x13340478095086a)) (q (w 0x1d743588733032e 0x1184307408f8ebe 0x2e843268bf3802e 0x23c5a68557174a) (w 0x21ac0a2863d10d2 0x21f4438837306a2 0x13041fc882d10f6 0x2e3c3f483d50a92))) (q (q (w 0x3ec43f88810b7a 0x21cc4e684bb0f86 0x16141ce86770a6e 0x202c43a8b45105e) (w 0xa141b4408f9772 0xcd403c80bf17eb 0x204044832f0f36 0x1ac459b81950262)) (q (w 0x2fde0d280fb0df2 0x155c5d2864d0c21 0xb1c5fb875f169a 0x2fde439887510e2) (w 0x8fc5fcc2230da5 0xda41b380d305b2 0xc7c19084cd0cc2 0x282452f87870de2))))) (q (q (q (q (w 0xcf44c286a912f6 0x21a45fb886b028a 0x23c43681a50c7a 0x273425d87c301f6) (w 0x202c1ea8b8f0fd2 0x14dc2a4887510e6 0x22042de8bb90cee 0x21fc2c2860110f6)) (q (w 0xc82047cb45105e 0x2f6c04740d3967a 0x5c0068a86967b 0x11343094b8f8026) (w 0x6525fbc2bd1773 0x68c044875f0d62 0x155c3cd80fb0b42 0x2e9415887c30b76))) (q (q (w 0x16245a884bb0bee 0xf5443a8871139a 0x202c5a2853710e6 0x21fc04785dd167a) (w 0x2f9459b4bfb905e 0x1d7c37c86b106d2 0x104c2ab81a50b42 0x2e9414287c30b76)) (q (w 0x16245a884bb0bee 0x1fa45fd886d139a 0x21cc40583d5171a 0x14dc2a4854510ea) (w 0x2d1404785dd167a 0x20bc43f858510e2 0x15bc2c88bf2811f 0x273431186790ca2)))) (q (q (q (w 0x221c260839d10fa 0x2f7259ec585011e 0x1e6c5f08873087a 0x4e459b4b459682) (w 0x168415e8114971b 0x1aa45048aed063e 0x21ac3f4819b166e 0x45619a835306ae)) (q (w 0xda42c88285004d 0x25ec3cd86f10ca2 0x21b40d28b37087a 0x155425d87c3022a) (w 0x14dc43983d510ea 0x104c2dd882f10fe 0x188c3398b6d066a 0x17444408b3d1016))) (q (q (w 0x161428f89cd1756 0x194a08ac08f110e 0x273431181150a92 0x23e0478887167a) (w 0x175a08ac57305ed 0xaf417c45d78b12 0x16ec1428bc6967b 0x2f1e2c485f70bfa)) (q (w 0x55417b8217150d 0xd4c33a4bdd858e 0xcf40a8886a97cb 0x2fce5a483670fd2) (w 0x2d1628585351689 0x198411f84731345 0xe9c19e83210cca 0x17a45ee887310d6)))))) (q (q (q (q (q (w 0x4c4416886f10f6 0x2fcc185830f0cf2 0x1e1c39386f1092e 0x1aa4355897b1412) (w 0x117c09880fb166e 0x2f7626e84e3089a 0x19845f9c6170c1d 0x72c5a68a810aae)) (q (w 0x1aa43cd8aed0f0e 0x2cd40988b37087a 0x221c2de81990a6a 0x2fee12a85309503) (w 0x198437d8473146d 0x7941d3833d0cca 0x1e1c3938b4d092e 0x218c35486ab15da))) (q (q (w 0x14d41fc886f10f6 0x21aa1d3c0fb0b7a 0x113426d83a717f6 0xf941ef88731502) (w 0x21a44058bdd079e 0x180444085bd0c7a 0x66444383f910fe 0x142c2a684990aa2)) (q (w 0x12ec3e18bdb0a6a 0x14d45a2886d0a9a 0x164400943a78a16 0xd4c328815710c7) (w 0x1064224415782de 0x1bec0f283b90b42 0xa5c0fa86830e16 0xd9c1b4830b061e)))) (q (q (q (w 0x2bb439386f1092e 0x1aa4355897b0166 0x66407d8b3703ae 0x1f0c0ab886d1016) (w 0x117c09884990976 0x153419a816f089a 0x220426e84e30aa2 0x16ec2e8840d0ce6)) (q (w 0x21d41d38bab0c46 0x21dc29a850b139a 0x20b443d887d011e 0x20bc43f86010a7a) (w 0x1a42047c58507f2 0x21d20abc5bd07aa 0x13220b7c8830c72 0x1c6c20e43a78e5e))) (q (q (w 0x6444be83668773 0x112601781e68833 0x1d8a285c2bd1389 0x138a2c2c5c50e0a) (w 0x2e2c54345c587d2 0x2cda26dc4db135e 0xadc1bb46918346 0x1f0e3c386608e17)) (q (w 0x194a416c53716f5 0x4c42714a818c52 0x13ec2644b45879e 0x35c0784bdd8272) (w 0x2e3a5fdc18d0312 0x16342fb4b8f90fa 0x2ffe0dc8a4897fb 0xe8a22cc72308b1))))) (q (q (q (q (w 0x2c7a391c5250a4e 0x6fc1b34b1f88fe 0x300e2de865e9803 0x21b2602c58b0aed) (w 0xf0c2fb4c0786ae 0x264e2f189929813 0x21aa605c55b177d 0x156c2d849b5936a)) (q (w 0xbf2607c5e3181b 0x10341f94c11841a 0x30561558b8e9827 0x305e2e683e30b61) (w 0x27aa60cc2b106ed 0xff42d049eb8bb6 0x1a243a94407880e 0x307603180ba9837))) (q (q (w 0x307e33189f50a85 0x27ee1b389fb0a85 0x1392610c0510cf5 0x15fa611c15507de) (w 0x185c3084c258762 0x2a1c10b8c24984f 0x15fc1e18578984b 0x30ae1a983309853)) (q (w 0x30b6309866b065d 0x2ffa617c151065d 0x102c5c44bff8676 0x27aa5c4c55b181a) (w 0x5341984c31878e 0x118a61ac2511867 0x215261bc4e301ca 0x17642d8485581ce)))) (q (q (q (w 0x4b4537812e9873 0x162c5f34a6f86e6 0xbda61dc3970bba 0x155c6134c3d858e) (w 0x4bc06a80f2984f 0xe9c0c84c3f825a 0x31063448776874f 0x310e28b85130745)) (q (w 0x31162d8840f0bb1 0x311e2f185cb17a1 0x19ba624c0370431 0x31242bb4c4b8ba2) (w 0x17742eb4c498af2 0x313624c86528baf 0x16c2627c5cd0bed 0x164c1d14c518b9a))) (q (q (w 0x31562c7857698a7 0x315e2bb83c11749 0x316625e84b50745 0x195a60acc1506ed) (w 0x30dc26e4c5b8b26 0x317619e8366986f 0xda262fc14b09c1 0x17c43324c61867a)) (q (w 0x318e2ca86568be3 0x17f2632c4e90a99 0x15cc17e4c678bba 0x31ae19e8a4898d3) (w 0x198a636c0351645 0x2e7c6244aad955a 0x31c622f861498df 0x31ce1e083c71325))))))) (q (q (q (q (q (q (w 0x1cb263ac58f0c9d 0xcf45e3472d867a 0x31e607c819098ef 0x31ee207840d09b9) (w 0x31f63cd82af171d 0x17f237ec6fd03c9 0x17742c4843b18fa 0x273443c8b611102)) (q (w 0x31f6163832e96c3 0x31fe30787830c21 0x5bc5b0858f011d 0x23c25b8657139a) (w 0x23e4e6816f16c2 0x185c3284b6197c6 0x16e02d8af697c7 0xe8a5efc08117bd))) (q (q (w 0x1c3c1ed4c8187c2 0x4d45f54c83946e 0x310c2714c858326 0x32260a28196990f) (w 0x17941f6897f0b71 0x32361d684229917 0x31462f283e118a1 0x269c27180e509b5)) (q (w 0x198a26dc3e90bca 0xa6c34449a78c32 0x41c0ca429b852e 0x301e60387e8991f) (w 0xdca648c2d30da5 0x1dd43104c938392 0x102c58647758e0a 0x16f45d18664961b)))) (q (q (q (w 0x21bc43d882f10fe 0x1e1c44388810c02 0x3104310487b8e7a 0xb8423787749747) (w 0x17da170c6650cbe 0x2f1c4364c41881a 0x325e3268c7e992b 0x172c6188b1f0745)) (q (w 0x31066208be69863 0x168a64cc2cb0665 0x155c0988145136a 0x119c2368c7f140a) (w 0xcd430b844310f6 0x1e3c3c386650cbe 0x21dc2a1873b0e7a 0x11b644388810b7a))) (q (q (w 0x11b424c8b9f171d 0x202c320882f10fe 0x273404788730a72 0x21ee24c8bbc88db) (w 0xccc2ab82390b4d 0x4c426282c71672 0x124c4c2819110d6 0x1e3c3a286b1089a)) (q (w 0x131631e88690e76 0xcbc19a83511929 0x5143f4886b058e 0x13145028bdd0262) (w 0x1cec501863d10d2 0x20bc43f88870a86 0x14e443b816f08da 0x23c43988751016))))) (q (q (q (q (w 0x21ec43c8b610cee 0x21e45b0816f08da 0x6641b9446d939a 0x26d60d6886d105f) (w 0x6b43cd8c1510d9 0x21e423681990356 0x11dc540446d9016 0x188c2ad860f18fe)) (q (w 0x21cc29c816f139a 0x1e6e5b0846d011e 0x2db40a28c7d10d5 0x18f450288690262) (w 0x1842262c543098a 0x290c3b6486b857a 0x1e6c43f84c50932 0x14e443b880b10ea))) (q (q (w 0x11b40b7808f10e6 0x26d2262c87916c2 0x13140d681a1180e 0x11b643c880b08da) (w 0x136a262c3d90b41 0x21cc29c846d09d2 0x91c2d344db811e 0x13bc26d88768edb)) (q (w 0x136e43c846d110e 0xf7c22f8c250745 0x138c2708b2907d6 0x17a429c887d10e2) (w 0x202e10b8ba68f37 0x1e6c0a7814b150e 0x85c2be479b8bd2 0xe8c543858f075e)))) (q (q (q (w 0xfac1ef845b08be 0x21f443884e309c2 0x10aa1d7c5e90a72 0x21cc3af86b117be) (w 0xf3c5c54871811e 0x2a1c1d98871169a 0xebc098814f0296 0x21a42f4879b0aae)) (q (w 0x1fa427489cd0c7a 0x13bc43b85390a0a 0x21cc43c846d110e 0x220443a816f011e) (w 0x317a26dc4db10fe 0xecc2be479b88be 0x53c5438871842e 0x136c2c48869075e))) (q (q (w 0x1e6c43a89cd0c7a 0x21dc28287e90a72 0x13a443c888709de 0x23c43985e908da) (w 0xfb412943af82de 0x17a41d68c5489b7 0x21de29c8be08fd3 0x194243ec5390cf1)) (q (w 0x188c5c7887f8b22 0x5be1d7816f139a 0x5ba1d7c39d0ba9 0x5be43c846d0a82) (w 0xc82236c9d9065d 0x3ec0ca4879940e 0x23c52e88729103 0x23c43985e902de)))))) (q (q (q (q (q (w 0x5be15e82f6811f 0x154c2a884b71429 0x26d642d8856910f 0x27361d1840f0bed) (w 0x1744337864d0bed 0x2a061428370940f 0x1944594c4810c5d 0x14140db8c1e96c3)) (q (w 0x17c63c385f096db 0x2e9e1e382330b35 0x79a5efc13b0991 0xa02603c03301c2) (w 0x10ec4484c15842a 0x22941aa87ea983f 0x1e72612c4ef09e2 0x13bc6354c55888e))) (q (q (w 0x31ae21c889098bf 0x99420284710d79 0x9960b581690446 0x9ca238c43d113d) (w 0x10f43ce46bd8472 0x227a64dc891192b 0x10e444b4c9d888e 0x14144c04c9f913e)) (q (w 0x328621c889e9303 0x328e1a685051491 0x228a652c43b0f39 0x10f44484ca78626) (w 0x32ae60f879c9953 0x1992656c55b0b71 0x8e413f4caf8686 0x31ae635889e9963)))) (q (q (q (w 0x1a1a62acc55113d 0x198a659c13d0282 0x32d61a3836705be 0x32de19e89e518c1) (w 0x32e609f81430d09 0x32ee290851d0745 0x100c2e44cbd8a9a 0x2ffe2788bfe997f)) (q (w 0x330619b830b06cd 0x330e143828b03e9 0x226c00b80131065 0x331e0a88330998b) (w 0x183a662c00d1989 0xa02664c48108ee 0x156c6644ccb813e 0x10b6052842c999b))) (q (q (w 0x1182667c5390851 0x154444b447788ee 0x2c2623f8b0899a3 0x2c42669c2570505) (w 0x8242bc4cd5989e 0x3366274854299af 0x16e42d9840d07e1 0x331644d8cc499b7)) (q (w 0x61a66ec2cb065d 0x63266fc3550292 0x9a06bc18901ae 0x338606182350796) (w 0xe8a606c5d91819 0x333462b8ce3878e 0x31c2672c55b0bc6 0x339e447883313b2))))) (q (q (q (q (w 0xcb2674c20904f5 0x64a675c33101c6 0xeb41d14ced8272 0x33c60db87e499df) (w 0x2c0a679c3350641 0x1ba61a18aa30dd2 0x9d267aca2f09c1 0x26bc26f4cf783fa)) (q (w 0x26be3688cf689bf 0x7aa67cc9e506d1 0xb3430a4cfb81be 0x33fe21e87ac99fb) (w 0xbf2680c25d1579 0x79c1414d038426 0x8bc10c4d0583d2 0xda2683c5770afe))) (q (q (w 0x2a82684c33b036a 0x1b8c18e4aa18bd2 0x343612985b89a17 0x15f2687c7570b49) (w 0x33cc33a4d11878e 0x344e207852a99e7 0x1e7a68ac6730ce2 0x1d542f94d178526)) (q (w 0x194c2c086170eab 0x2a5c4aa4d198cae 0x26964d282709a37 0x343268ec3cf0b4d) (w 0x19ac3174d1f8bb6 0x342e68582769a43 0x348e01780310afd 0x10a2692c0350afd)))) (q (q (q (w 0x11e42714d278bd2 0x5ba5e2cbc508c6 0x9c418e816f83fa 0x34ae368868f1a53) (w 0x33d61d1845b19e9 0xc72696c5890af1 0x3442697c2bf067e 0x17da688c5e9075a)) (q (w 0x338c3284d318b26 0x16dc19282cc99c7 0x173c33786710816 0x134c19285b69a67) (w 0x338a269c66f0ce2 0x183c0738d33070e 0x16de66486230c22 0x15ac16684d318fd))) (q (q (w 0x183c0738cc90b6e 0x188c32986230c22 0x16cc20685b889a7 0x338e21e879e8b6f) (w 0x2334699c439118d 0x22c04c87949a6b 0x205c04387a69a6f 0x33fc4844d379a6e)) (q (w 0x34ee21c88d49a73 0x1e8269acd3511a9 0x34f646688110356 0x205c69fc4391039) (w 0x350e21c891a9a83 0x1fd264fcc9f1121 0x35164568817026e 0x22ec41281371001))))))))) (q (q (q (q (q (q (q (q (w 0x352631e891a9a8f 0x1e926a5c5050a85 0x303c62b856b0b22 0x178c63f84d50a72) (w 0x183c0738387173a 0x246226accc90c22 0x24a26a6c8950c7a 0x352444b4d4f9456)) (q (w 0x35066a088249aa3 0x205a26ac4d50ca5 0x35564128d538872 0x248c6abc4391209) (w 0x17641ce8c7e9ab3 0x1a462285b109c6 0x2644084c4580da 0xa9446b4d5b918e))) (q (q (w 0x3439c4d5d8f6e 0x326afc9510026 0x3441b4d61853e 0x9ea6b1c8b70026) (w 0x4c00681e903ce 0x10e43a14d6583f6 0x35a621c894c9acf 0x9fc13d80630891)) (q (w 0x35ae2298a048893 0x358a6b6c43b0f3d 0x7ec0f44d63802e 0x112667584489adf) (w 0xcc26b2c0171ac9 0x10f440b44498892 0x3400987209ae3 0x35ce41080171042)))) (q (q (q (w 0x20ea6bac43d0f29 0x10f44634d77802e 0x111c4664d798f42 0x340098d769af7) (w 0x43417f4d7791a2 0x178413d4d7d8422 0x1e8421d88cc9aff 0x360e61483b49b03)) (q (w 0x15fa6bdcd7b0f41 0x156c2bc4d858ab6 0x362623c84609b0f 0x22b2579caf30c59) (w 0x10f44b24d8b8876 0x2bcc3154d8d922a 0x2b5e21d8ad68c57 0x2bce40084470f25))) (q (q (w 0x363e27784f1100d 0x364645d84470f3d 0x364e48384391265 0x2a6a6cac5df0bf9) (w 0x13c43f64d978bba 0x1d2c0f24d999166 0x23526cec6891b37 0x10e43da4d339a66)) (q (w 0x139c59a83f29b3f 0x368e2f1857c9b43 0x369648a843b0f71 0x363c3fc85051271) (w 0x36a622387b69b4f 0x26e44b24dab92c6 0x36be31186709b5b 0x17526d8c4470f21))))) (q (q (q (q (w 0x16042bc4db3881e 0x28c02280c09b6b 0x26ce2f389b29b6f 0x2ee26dcc24d0b71) (w 0x33fc4a04bb98c2e 0x10ec3d44dbb9212 0x1e9a6dfc9051b7b 0x36ec6cfcad71b3e)) (q (w 0x2a766d38a9c9b83 0x208a6dac5571b69 0x36cc3394dc38b7a 0x14d42304db38ce2) (w 0x30566918c149b8b 0xa02103c2071995 0x19dc6e3c02d0066 0xbf417b8cfb1b93))) (q (q (w 0x27405087209b97 0xa0403282569b9b 0x37460ea85529b9f 0xdc2663c355198d) (w 0x8ac6b94dd386a6 0x17745784dd58bfa 0x16242ee85f895e3 0x376629a8b469baf)) (q (w 0x376e40b843b0f29 0x17f26eec5950bf9 0x37862f08ddf8546 0x20326f1c63b104d) (w 0x37542bc4de58c7a 0x1944311855d0bba 0x37562c4881513d6 0x206a6f3c639104d)))) (q (q (q (w 0xf542654de987aa 0x37b62c48a3c9bd7 0x1b5410181f10585 0x8406786850d86) (w 0x9c4139831d0642 0xd9437889950dc2 0x15419041f18486 0x37be4ca86e104e6)) (q (w 0x90c1b281f10de2 0x37be1218dee83e3 0x206a6f8c2430b45 0x446864df389de) (w 0x35cc1068209059a 0x178c40a86151706 0x14e46224df58ab6 0x39c30584770e42))) (q (q (w 0x35cc1068de4988b 0x31143084df79032 0x37dc2bc4c458c1e 0x303c2e78c450c9a) (w 0x33341d18c5107c2 0x156c2f18821102a 0x35ca622c3ad0766 0x31166228df7973e)) (q (w 0xfb41d1845d0e41 0x205462285b90b6e 0xecc2ad85e31042 0x16442bc445d875a) (w 0xf846fa8d73188b 0x183c31283a30b6e 0x178c410881508ba 0x11761d683b30ab6)))))) (q (q (q (q (q (w 0xa026fac3350315 0x28f26fcc5790466 0x2c230445d88ba 0x241da4dfb876a) (w 0xa1405e4dfd87e2 0x28f41e08df69bff 0x2e942c88d729bef 0x156c2f188151bee)) (q (w 0x195a22eca3d08ba 0x8bc6b94df78b1e 0x264c2ad85e30afe 0x17642d9445d88ba) (w 0x14dc4c54e018b6e 0x109621384249317 0x109e45f84a50f8d 0x380e49e84a11a35))) (q (q (w 0x381625084a50fa9 0x38143f084a31289 0x246c25787d09c0f 0x382e14f83769c13) (w 0x383630580e705a1 0x381e7038e09124d 0x2412707c3d512c1 0x29e2708c7cf0946)) (q (w 0x128c3ed4a798bd6 0x10e43ee4e13927e 0x385e032827a9c2b 0xb4270cc4391049) (w 0x386e17e82f701be 0x1f270bce170501 0x63433a805d0826 0x12cc2a94e1d830e)))) (q (q (q (w 0x38861568d729c3f 0x209a711c5891481 0x8bc1404e2588ba 0x66c63c4e278466) (w 0x126432b8e0698f3 0x2b6656c87909c53 0x38ae2b382091ac9 0xe842b484bf0c9d)) (q (w 0x33ea716c39b0ada 0x38be19783310496 0x80a718c5eb0cf1 0x1d3c35f86b9000a) (w 0x158411085870e9a 0x1e540e0881c800b 0xab4662474d93ae 0x38ce1558cc493af))) (q (q (w 0x224271ac50f13d9 0x2343434e378132 0xd6433a4e398e0e 0x38f620980791c77) (w 0x38fe1cb839d097d 0x301a2aec3890ab9 0x12146904c07870e 0x305e2ed8c169a43)) (q (w 0x34f2720c5dd17a1 0x73c5b34d3d8e9a 0x38167028e089c87 0x262a586c3851619) (w 0x189c288498b8bda 0x1e9600b87a48a23 0x33a2704c53916f5 0x66c5c64ce98bd6))))) (q (q (q (q (w 0x2d1e50c8b46971b 0x11625dfca8d177d 0x15943ba445986fe 0x320e1be8c828eeb) (w 0x328a66ac5db19a9 0x176c6274ca38372 0x39162f08678989f 0x2ba5e3c5dd178d)) (q (w 0xfc2056c0ad0012 0x2be2d885b300da 0x1e925d9c5351765 0x178c60647a583f6) (w 0x2e262f18b88981b 0x358a208c4111c79 0x18c43084d63916e 0x2ddc1da4e3d964e))) (q (q (w 0x333a5bbc9930ab6 0x1d042a14e4787d2 0x245c21d87ba9c93 0x1e4c21d87f49c97) (w 0x393e6e7827a9c9b 0x159c1cf856b015d 0x15a42b585f89ca3 0x395601682fc9ca7)) (q (w 0x79a72bc5bd0b45 0x396e0098e5983f6 0x39762bc8c290b35 0x1e5272fc43b1229) (w 0x217a730c81d03aa 0x217e00a8cf5145e 0x16c467ac06d04a5 0x33d46074e638b66)))) (q (q (q (w 0x306c2c34cf594b2 0x399624480f09837 0x399e05380a50e41 0xbda734c5230ce5) (w 0x5c6824e6b8426 0x7ec6b080131a0b 0x5c3b34d61853e 0x39b64aa800d0026)) (q (w 0x139a6c1cd830afd 0x1332737c55d0c1a 0xf542d34e7187aa 0x17dc2098be69ce7) (w 0x39de29a8e309ceb 0x138a73cc0dd02b1 0x104c03f4e7b8a6a 0x39f600c883680ff))) (q (q (w 0xcba73fc0dd065d 0x176c2fd48419082 0x3a0e1068c3c9d03 0x25622cbc5970bf9) (w 0x3a164aa89510c32 0x3a1e3db843d1225 0x5c0f64e8992c6 0x3a2e2b3800d0026)) (q (w 0x18ba746c01703cd 0x1adc3754e8f88f6 0x35c66b887949d23 0x562749c29f06e1) (w 0x3a56675833100d6 0x30e274bc5ed14b9 0x30e61c483850726 0x138a363c6c70e0d))))))) (q (q (q (q (q (q (w 0x14dc2144e9982a2 0xddc1558d729d37 0x6640db87951d3b 0x1c8274fc1b91022) (w 0x194a750ca991376 0x9fa751c787176a 0xcca752c5e10552 0x178c2da4ea78f4a)) (q (w 0x3aae15587a49d53 0xbf2756c2c70659 0xcc17c4eaf806a 0xbe2758c2c7187a) (w 0xcc1058eb38f4a 0x18ae31586709d6b 0x36cc31583af0c59 0x3ade086812a875f))) (q (q (w 0x43a72ac02f1ca9 0xb1c3174eb98976 0x3af610882829d77 0x2b4a75fc0dd05f1) (w 0x1e52760c9b30bce 0x389c3d24ec38526 0x3b161088e5505ee 0xbe417e820d0f49)) (q (w 0x3b261068d829d8f 0x198a765c20d1ae5 0x1e145dcc4c91772 0x27d44d34ecd8e66) (w 0x3b2c17b49f58a86 0x3b4631c88189d9f 0x2e7a769cb610cad 0x3b5e2c88ed596c2)))) (q (q (q (w 0x3b6641386331052 0x35ca76dc58d0bf9 0x3b3c1a982c71db2 0x3b3c71185fc9d9f) (w 0x388e2ee8d73055a 0x209c76cc45d1045 0x3a7c5cb86569dbb 0x1e2c3a08a410b22)) (q (w 0x141422e88231606 0x207471188251bc6 0x20ac1a887e5066a 0x3b3c4068d7306a6) (w 0x153c1188a6e9483 0xdda5cbc1d306ee 0x17a452e4de383a6 0x3a7e29c83b49c47))) (q (q (w 0xd92767ce230769 0x5c3e04edf942e 0x1f6400687d90026 0x3b8624a81948f83) (w 0x3052771c8550c25 0x343bc4c158cee 0x25264a480170026 0x7a2772c20505f9)) (q (w 0x38f2773c017001a 0x344224ee99d16 0x3bae48680170026 0x18a40fd8a6d0745) (w 0x3bb609b87f894db 0x1942777c1931392 0x343c4e94ef18b12 0xbdc4eb4d0f8486))))) (q (q (q (q (w 0x3bd62c48c489de7 0x7ec0f3863b1de5 0x5c009800d1abe 0x3bc42b686230f4a) (w 0x2f8a779c3711726 0x18ec6af4be38b02 0x5c74587a514ae 0x331277bc6411a36)) (q (w 0x340f38ef705ee 0x346c00987a5002e 0x17da77bc1fb0c82 0x17fa77cc5690ad6) (w 0x3bcc2ca86510cd2 0x1942779cef7055a 0x90c5754ef78c46 0x3bb60a28eec95d7))) (q (q (w 0x312259dc3d51675 0xd4c1964efb8bba 0x3bfe2c48efa9dfb 0x3e608380f90fa1) (w 0x3c0644482431139 0x4c00b800d10a1 0x4ec0a287e49e07 0x3c1e09c87ec9e0b)) (q (w 0x1f1c40780fb115d 0x1f1407d88929e13 0x69c3d640f981f2 0x26fc4e44f0b8346) (w 0x4c00d4f0d84e6 0x3c0e49e8f029e1f 0x3c464a286331285 0x1692789c0171abd)))) (q (q (q (w 0x21c7864f15879e 0x244c31c89049e2f 0x90c0d58f169e33 0x3c6e4ae87b7104e) (w 0x107278ec5dd0af1 0xa441b44f1f8132 0xc140d283669e43 0x3c9620985d89e47)) (q (w 0x2422793c2210b0d 0x2645484f298132 0x320e1fe8c829e57 0x61c0c180790a51) (w 0xa3c043898c8a53 0x2074083891a9e5b 0x188436b87769e5f 0x249236bc2d90586))) (q (q (w 0x31323bbc63b0c7a 0x198c2a18f318c2e 0x15b42b4864e9e67 0x2c044b888d49e6b) (w 0x2df65be89da9603 0x12ca79bc5bd1be1 0x247c3fb852111c6 0x2ec11882b49e73)) (q (w 0xa941ba4f3b817e 0xe1c1ca8bbe9e7b 0xb1c3094f3f8712 0x17ac2d682549e83) (w 0x21e643c84ca8b5b 0x2462723c5e51c8d 0x39a43fb4f438c6a 0x39a619e833b1252)))))) (q (q (q (q (q (w 0x7c27a2c63b1125 0x18cc31b8337061a 0x1da40f2867c9e8f 0x192434185f30df6) (w 0x33d233ec6330622 0x21c0c94f4984da 0x90c78b4f4b828a 0x3d3627e87049e2f)) (q (w 0x2c0a5f6c34717d9 0xa844244f4f8a82 0x13f416f87749ea3 0x2c0c33083670a02) (w 0x13f43834f538b7a 0x185c4354f558a02 0x3d362808f4c90d7 0xbf27abc4030cbd))) (q (q (w 0x36727acc217021a 0x186633086190c3e 0x80a30fc29b0e95 0x367613882730042) (w 0x13f430184430df9 0x1e1c58186610a02 0x180e2de83690de6 0x1bf62bc8e271cb9)) (q (w 0x2bda7adc2051091 0x13bc28084fd0872 0x1bcc3c38b030886 0x18742c14af786d2) (w 0x19844ee85f3047e 0x1e1c34585a3080e 0x1bc437986f50f1e 0x16f419e89db16fa)))) (q (q (q (w 0x160e0a489f8880f 0x187632486470ea9 0xe8a2e2c1510b89 0x1afc6ce47559852) (w 0x350c48249dd8d06 0x3d762ad877696fb 0x101a7afc0a11541 0x101e19e85bd0c3a)) (q (w 0x246230ec10d0251 0x1e6c3fb4f6187aa 0x13a427785051232 0xd9c2f886f29ec7) (w 0x3d966918d828be3 0x1fda5c5cb8b13f1 0x51440c4f678a0a 0x2e2a7b5c9191ed3))) (q (q (w 0x36f25c5c4e3029e 0x1f0c3794f6d8552 0x3dbe04c81928f87 0x192c7244f719032) (w 0x3dce3318aad0f16 0x3dcc323864513f5 0xc845a285a693f7 0x19ea5a2c6e10f1e)) (q (w 0x12ec3294f738282 0x61479c81289eeb 0x31127bbc161038e 0x179c2ad8f798412) (w 0x24844e888491ef7 0x38f27bec8930eee 0x1fda7bfc55b1ef6 0x29ac2fe4f81826e))))) (q (q (q (q (w 0x3bc44914f839246 0x1e142218f529f0b 0x168c3af878f0df2 0x6b47c28f538b7a) (w 0x15f27c3c23911c2 0x95c13c80091d9e 0x248c5358f831876 0x1fdc0e389ec9d9f)) (q (w 0x51409b84e91232 0x3c8c1908b030fa2 0x1e3c37c868f0f0a 0x3b3c2de85a30ebe) (w 0x274431b8f871236 0x224c30885eb0aae 0x2064464833d0cb6 0x22bc7be859d0472))) (q (q (w 0xa8c4244ecf8c02 0x17ac4918f831f0f 0x79430f89da9f07 0xc7469785a305ca) (w 0x1e1437c868f0f1e 0x3e0c2de86610f1a 0x2474767861713a2 0x232419e8893108e)) (q (w 0x18044578f7d0472 0x13a2d1c8930eee 0xf3c1f48919028a 0x13a47b18b8a87d3) (w 0x16d230fc4ef1232 0x15524edc5cd07c2 0x31cc6fb4b8b8976 0x3d742db8b270746)))) (q (q (q (w 0x224c471891f13a2 0x224a697c9210bce 0x34be6978ecf8eee 0x1ea27b1c5bb1c81) (w 0x2f4c70f4f7d853a 0x39042068be69f13 0x1fdc2c4865b0c3e 0x13bc48c85390a0a)) (q (w 0x16a30fc1ad178e 0x110c28084fd09de 0x248c5818b4d1ea6 0x247447084170c3e) (w 0x16e0d686010b3a 0x16242f58f6d0bf9 0x3e2e21c89229ea7 0x1dac3084f539ea6))) (q (q (w 0x16c49185570b7a 0x1e1c7a989050c3e 0x18dc37886f30f1e 0x246c0d6836713a2) (w 0x16e2f5859d1126 0xbbc2748b911309 0x1b84501831f0992 0x1f9a30fc14512f6)) (q (w 0x1e141b38b030332 0x187e19e861f0de2 0x16243f3cf870bf9 0x3e40c84f8d8bd6) (w 0x39ec2a681310976 0x2d3458183cf09d2 0x1bcc4bd878f0f0e 0x1f427c7c3670de2)))))))) (q (q (q (q (q (q (q (w 0x67c2a885531e72 0x24647c78199034a 0x274419e88930c3e 0x1ea47c487f68c3f) (w 0xf543ad85a09f1f 0x187c29a8919028a 0x18443098557089a 0x2e7c424461f8b7a)) (q (w 0x1f447c8ca3f0eb7 0x19843c686f91e46 0x248c2de861f0c2e 0x274471189051f1a) (w 0x206419e889300b6 0x187e2f587e680b7 0x2040518f7d13e1 0x15cc21c89050506))) (q (q (w 0x6b42f586110ca2 0x7941ec8b4c8fcf 0x1d2c38a8439087e 0x6540c8829b00aa) (w 0x1ac43c78369130a 0x19843c687850df2 0x248c2de87e70c2e 0x246c0d682eb1f1a)) (q (w 0x180419e8847123a 0x14d47b040558602 0x7942a98905169a 0x1d2c3c781d117b2) (w 0xa7414d87850f52 0x29ac2de8d190cc2 0x12ec32986570c2e 0xc0418287d100aa)))) (q (q (q (w 0x2474300805b1452 0x232419e8893108e 0x168c3bb8d2f1032 0x246a02ac8af1126) (w 0x6b40d4819f1f1e 0x1f44471891f0332 0x2c9c230405b834a 0x10ec48d429b8c2a)) (q (w 0x26145aa80f88b47 0x113426487350d62 0xdd23f3c1450c2a 0x27240e280811ac2) (w 0xeec3ba4d2f81f2 0xafc1fd8f6188d2 0x13c26486630a86 0x297c3c3873b063e))) (q (q (w 0x13bc354897b1412 0x1b9c3708ecc857f 0xafc4c282ef063e 0x51430084ef0c6e) (w 0x3df621e87a89d9b 0x3e3e15382a51246 0x2ee63c38a5f1771 0x13ec3fb81cd06ed)) (q (w 0x24143548f8f1772 0xa946f14f939d2e 0x26145ea80f90f52 0x5147c94f95828a) (w 0x246c74b89051f2a 0x3b3647088931d9a 0x34be48f8d2f1309 0x167c160c2c10645))))) (q (q (q (q (w 0x11a4170892108b2 0x150c1fd83bb1eba 0x13bc02787e70992 0x514300891d11c2) (w 0xdd23f3c8930c6e 0x3a5c0e689051f1e 0x297c50487e71236 0x25ec39d86a90f0e)) (q (w 0x1fdc71886771a5e 0x246476683350686 0x20465847e79032 0xdda658c1930642) (w 0x7344f64d2f838a 0x3b3609b87f70a1e 0x8246e7cdcf19d1 0x3dfe33b88491efe))) (q (q (w 0x3dfa7c7c2a71f15 0x11d43ba4f7f8cb6 0x5a433184030776 0x3e4e28285430cca) (w 0x246c4828f8f1efd 0x1f9c71885350a72 0x32c23f3c8af00aa 0x2122658c6b10d1e)) (q (w 0x34be6978f7f853e 0x1dda7c7c50f0aa1 0x1f423f3c8930fce 0x6840d387f71a5e) (w 0x3e5e50581969f2b 0x3b3448c4f998642 0x3dfc1bb4ecd828a 0x1f9c0cc80551eff)))) (q (q (q (w 0x1f9e21e890480ab 0x3e6e29c843b1209 0x2af22c5c58b0bf9 0x3fc1818301052a) (w 0x1bc40c8836706d2 0x1b8404280830d1a 0xcf418f8b3f0dce 0x3d4c43e8904957b)) (q (w 0x246c43ec9d10bd6 0x143c3cd82cc9ea7 0x24643fb8f530a6a 0x1b8418f8145026e) (w 0xaf414283690de2 0x2064464833d00aa 0x19ea7a9c199115e 0x3e6c33c4f9d8206))) (q (q (w 0x2af40a289191236 0x211c44982bd0f52 0x2b5a7cdc8e1123a 0x1ea47cd85e10bda) (w 0x1540e381c31236 0x9f256bc199115e 0xc7404081fd0472 0x1b842f5819505e6)) (q (w 0x3c8c378897b0db2 0x224c3e880f9060a 0x2af43d4427d867a 0xc047c9891b03a2) (w 0x1bc43c28367060e 0x1b9c37086a30e82 0x2b5c3fb8137063e 0x23840cc8f5304fa)))))) (q (q (q (q (q (w 0xaf44498847123a 0x2064464833d00aa 0x2462179c8af0c02 0x1b8418f814510fa) (w 0xcf414283690de2 0x1b664578055057a 0x1fdc36c8e351235 0xc7c0a281371232)) (q (w 0xa141b486f10dc2 0x22bc19e8055057a 0xbac2f88cb68db3 0x9fc4c289230472) (w 0x13bc05182bf178e 0x238448c853b028a 0x18dc40c853d067a 0x24145a88f8a857f))) (q (q (w 0x274433c82bf0a72 0x14f430088931f36 0xbac1b342bf9032 0xafa2f8c9850de2) (w 0xbcc36c80550bd6 0xafe4648819115e 0x1b9c370868d0be1 0x206448c8145063e)) (q (w 0x194c2748bb48be3 0xd9c51484bb0a9e 0xc7c37086f10f0a 0x38d429a87f7026e) (w 0x224c2f882bf1236 0x232419e8055057a 0xafe17988af1032 0x6b448d8f9113a1)))) (q (q (q (w 0xafe40c88c9057e 0x1f440d286d904f9 0xaf445782f3057e 0x1ddc40c88c900aa) (w 0x10e4535427d9126 0x7c1dd8aba857f 0x10140298475018e 0x64c0c885430cc6)) (q (w 0x1d043c2816b02d2 0x1b9c37086a30d1a 0xd0c09b8505063e 0x31e0e4837680a7) (w 0xa9c5a842f3854a 0x274471884471246 0x14c3fb82f30f52 0x22bc02a82bd1f2a))) (q (q (w 0x9f4470891d108e 0x1e240c842f39032 0xdcc19a84059d9a 0x22bc69781cd01f2) (w 0x206413e8055057a 0x28422f8c2f31236 0x196c20280f903a6 0x2064179891b04fa)) (q (w 0x22bc2f887f70686 0x3dfa02ac055057a 0x15613e80550332 0x9f648285a30f51) (w 0x17f2179c62313a1 0x284c48d44058796 0x238c48f8447087a 0x17c625985548b47))))) (q (q (q (q (w 0x3bda31bc72f16ad 0x133c30946a38b12 0x165e2cb83a28db3 0x21f629181c70aa1) (w 0x375a509c4f117bd 0x316432b4abd8b96 0x2d5e2e8859515af 0x2ed6471891f1092)) (q (w 0xc7a697c1d10aa9 0x164477b4f23826e 0x27447bfc8491ea7 0x15602a89291d9e) (w 0x3b3e31183590ce5 0x19ca7c8c06713f1 0xb9418f4f938c46 0x3d4c3bb4f9586ce))) (q (q (w 0x3cda7cdc8931092 0x180e148833d0c06 0x3bc430b8f630cc1 0xc727cfc9231ec7) (w 0x8e47d0c27105da 0x24842f18f5d1c02 0x1e1c7cf85ef0c06 0x1bcc4ca86e10f1e)) (q (w 0x23841428c610de2 0xcf443a8893123a 0x232440c81ad1252 0x248c5358c669f47) (w 0x241404c8ac498cf 0x246452c8e090472 0x198c33084ef0b76 0x24847ae84d50c2e)))) (q (q (q (w 0x1ddc3c787870c06 0xa4463086f10de6 0x6b44e88fa318ce 0x224c48e88e11236) (w 0x24a4464833d10ea 0x2644824fa39032 0x3e9e30b8ef09f4b 0x38027d4c33d1f3d)) (q (w 0x90c49085e31eba 0x3ea42f78fa10472 0x1bcc4ca86e10f0e 0x21d44498c610de2) (w 0x3ea61428929067a 0x3eae25d8bbd1245 0x16f4575c3d515d5 0x17bc15a4fad9242))) (q (q (w 0x1f4425d8b9f1f56 0x20644648fa9034a 0x1544578fa313a2 0x13542dd876a9f53) (w 0x90c4908f5d14b2 0x1b843c38fa10472 0x318437886f3132a 0x224c3bb8c670522)) (q (w 0x14842aa476b867a 0x195c312858f0746 0x238c48f8f5d09aa 0x3eb444987770976) (w 0x246448281451f56 0x1f443fb85350a6e 0x6640d2819f00b6 0x232419e8fa90ed6))))))) (q (q (q (q (q (q (w 0x21d449489d11032 0x1dae02a88af1f46 0x3e8e142829118cd 0x3e827d4c5cd1c81) (w 0xe8a7d5c9950dc2 0x3eb62fd8a9b081e 0x15e47d7c5911091 0x3ece0a2831e9f63)) (q (w 0x65277dc5f51df5 0x2a7c0c542e785ce 0x33f4667846108fa 0x44569806900be) (w 0x1542ad8cad1a1a 0x22bc1f48ad38bca 0xbbc2a0819487d3 0x1e1c346831d0cc6))) (q (q (w 0x3ed636586cf1412 0x3ed413b81fd1f61 0x33f27d8c5e31eba 0x391c686801108c2) (w 0x24143f483a307c2 0x18947d880810132 0x3d742f184d50c2e 0x21d445788e3123e)) (q (w 0x391e449892900aa 0x309e6f88c270cc1 0x16f449182b118cd 0x6540d587a9184e) (w 0x1a3418e82bd05de 0x1b3c5048aed0f0e 0x319a613c9290d96 0x1d2c57181e51e6e)))) (q (q (q (w 0x3e6418e8cb30dca 0xa1410082f105da 0x2384613827304ee 0x309e3008929108e) (w 0x3ec64918a6b1b29 0x13bc3a4870307b1 0x169458181e507fa 0x1b8457187851e6e)) (q (w 0xa3401d831d0dca 0xa147d885bd0512 0x2414423891d11c2 0xa3615588488513) (w 0x16f479b8db50be5 0x1b94571828d1f62 0x17a41388fa103fa 0xf667d58769120a))) (q (q (w 0x1d2c0f28d1d199d 0xc840a28cb31232 0xf643658a0915da 0x24143d485e90512) (w 0x2340498099010e 0x391c4908c270102 0x15443a884711c2 0x18043b588af1252)) (q (w 0x7243d442899126 0x15e4535829306de 0x9cc13b828503fa 0x8cc62b8b9e87b3) (w 0x1f440e2836f1092 0x297c34683e9131e 0x238c1ec86cb0d9e 0x24a402a88751126))))) (q (q (q (q (w 0x32021ecc5e30ed6 0x2644828ad30fd2 0x3d7426a862507b2 0x15443a88e3123e) (w 0x4f47b943d99126 0xfa47cb832287d3 0xbc417681ff0d06 0xbbc0cb43fd8402)) (q (w 0x2d543e843198632 0x9dc367868d131e 0x211c48e88e107fa 0xd0419a889310ea) (w 0x1c0e1a187f7067e 0x263e138828506dd 0x2b8c1468f371f61 0xfa40f283230dca))) (q (q (w 0xbb40ff86830df6 0x24c423891d11c2 0x21c3d48099120a 0x248c1588fb08df7) (w 0x1a1465982c095a7 0x3cdc0f287490e96 0x1b2c5048aed15a6 0x1ea40e486fb131e)) (q (w 0x24c04c8087120a 0xf644908703011a 0xd0c1a0833f0fee 0x211c4708289066a) (w 0x24a402a88751126 0xa26300876b115e 0xe8c2c78c7318dd 0x13542f186250b6e)))) (q (q (q (w 0x8e412189211eba 0x22bc471891f0512 0x246c02a88751126 0x206444989d10eee) (w 0xb0607f8f9c8513 0x1b9417886cd04ed 0xc8a1ecc3211f32 0x1b3c504868d0632)) (q (w 0xcfc1fe82770d96 0x2c4218cc3d90682 0x2f6421485510816 0x1ea429b85e903aa) (w 0x20404c8087120a 0x247c48e88e10632 0x3b3444988e3108e 0x7fc01d43199032))) (q (q (w 0xee11d82410402 0x2c441d1858f18dd 0x13542f186250b6e 0x224c471891f1eba) (w 0xc6411c82431242 0xa24494887513a2 0x1ddc45780550ed6 0x17a46ac40559126)) (q (w 0x198a100cbdb03ff 0x2c442a9428989de 0x3a0218cc5510a42 0xa44491833f8b96) (w 0x3d742694341850a 0x156c26943d99126 0x6fc724875c87fb 0x316449087d11be2)))))) (q (q (q (q (q (w 0x193c2ab855b0932 0x149c28c858f18fe 0x16ec27485250e46 0x247c3118daf1f26) (w 0x19ca205c91b11c6 0x39c16644d3945e 0x27447bf80548a4b 0x1a1202ac8930eee)) (q (w 0x161a37dc093011a 0x98c13485f3077a 0x156c31387548e07 0x3e440c47558bc6) (w 0x3e4c29187f68ed7 0x221a4c7c3350676 0x15742bd488783aa 0x26fc1394ad39b46))) (q (q (w 0x13bc0a28bb8984f 0xa1411c8cb698df 0x7460a8a7907d2 0x211c4708d831a46) (w 0x17ac02a8213115e 0x65404a8cb287d3 0x3e4427240958322 0x32cc53c801d09d2)) (q (w 0x279c18f82390262 0xbfc15e82c90c1a 0x28dc1f4809501ea 0x14e448284331eaa) (w 0x140427e89191c62 0x1b844fd821309de 0x6b41b386f112f6 0x246c423891d11c2)))) (q (q (q (w 0x15449388af067a 0x180c49140959032 0x23845ce8bdb1242 0x25443a88af123a) (w 0x6b41b386f10f1e 0x246c4578929067a 0x107412183dc87d3 0x1c3c011802504ee)) (q (w 0x3d5451b81411966 0x2642198193032a 0x13f448c8539120a 0xfa44fd84ef0a02) (w 0x1bc44bd89950e2e 0x247447081ad06ce 0x22bc19e891b108e 0x24a404a8875124e))) (q (q (w 0x18cc49240259032 0x964938025012b 0x29e20a0c55b1b05 0x1834272806d00ce) (w 0x43467d8d83029e 0x14e41098d031cd6 0x13bc28289190fee 0x38c433b89fb09d2)) (q (w 0x1f44457833d11c6 0x6b402a89270626 0x19e21f4c91b1032 0x180e48d82018402) (w 0x31842198f4d1985 0x834424470f8de2 0x25ec0ca80f505fa 0x14e448280990e1e))))) (q (q (q (q (w 0x27ec27789190c06 0x20640d683e910ea 0x246c423891d11c2 0xc344578929067a) (w 0x9602a8927004a 0xfa64928633124d 0x9649380250129 0x180e0a28a1b18dd)) (q (w 0x1c3e37886f30dc2 0x199465a83ff1ec1 0x2eec26485430cc6 0x32c439a87450f1a) (w 0x5143878c61050a 0x295429c891909de 0x24a419e88e10bda 0x18040128641115e))) (q (q (w 0x3e2a38bc91b035a 0x241448d86790bc2 0x165442449e78e2e 0x19dc7c58f6d0bfa) (w 0x30562f78c6694ab 0x1c5c4828a5513cd 0x198238bc91b004a 0x1c5c40c49e797c6)) (q (w 0x1e1c2f78f9e8e2f 0xcf414283690de6 0x206448d81ad115e 0x17bc6338929004a) (w 0x2bdc2d24a55804a 0x1e3c12185bd1bde 0xcf414883690de2 0x2bdc5bd892095ef)))) (q (q (q (w 0x24744708a551246 0x20640d688af1252 0x295638b88751236 0x24643878fa318c1) (w 0x24a419e8a550a72 0x20640d68025115e 0x1c3e38b88751236 0x4f401180070d75)) (q (w 0x25ec4ca819304ea 0x2b144f886f10482 0x211c470828506d2 0x21d438789050132) (w 0x180440c81ad0e2e 0x24a419e80250c82 0x22bc02a82e31236 0x265467b82fc827b))) (q (q (w 0xda44f886f101ea 0x4f460a80248483 0x246c38789051f16 0x1c3e121831c827b) (w 0x1dd40f982d90b0a 0x1994331840308de 0x1bcc1dd86e10f0e 0xcf41b48c5f0de2)) (q (w 0xabc42441f389de 0xc740678c908807 0x1e1c7cf47178642 0xa1452ac3690de6) (w 0x944578929067a 0x20411c8a7896f7 0x4f41098e1a97c7 0x33ea09ec05510ea)))))))))) (q (q (q (q (w 0x340c17b8e171b8e 0x317e4718c158426 0x19825bdcb7b1191 0x2dec6334ad195a2) (w 0x2d725bdc8c9004a 0x24c04680cd087e 0x26145dd8439063e 0x25ec27781451392)) (q (w 0xda43788a030dc2 0x3e925aec33d0522 0x24a419e82411c12 0x2d7448c8055115e) (w 0x22bc48d89290b3a 0x4f45bd8291108e 0x29525aec8191192 0xa146334a55867a))) (q (q (w 0x944948a5516f7 0x2d744908af7115e 0x246c457891d11c2 0x96464813d1252) (w 0x206209ec5dd1245 0x23240128a55835a 0x2f8c19040259236 0x2f8e0a289c916bb)) (q (w 0x2614285c50b063d 0xda4378897b0dc2 0x385c6e54cb1828a 0x3e1c42482051a3b) (w 0x386a691c8e30cf2 0x348c02a4da39eb6 0x2b7a6dac9231a47 0x1544718c151ea2)))) (q (q (q (w 0x2b7e43a8db51236 0x3bdc7c983c70e45 0x2ebc2654db59486 0x1bc43708a030642) (w 0x2c843fb833b06d2 0x247c51787231232 0x27aa590c4e911c6 0x2ebe01288490b1a)) (q (w 0x241452c84db181d 0x1a2c2f984390b76 0x1d5226dc26d0dea 0x19d433987558b9e) (w 0xcd419d87f70e46 0x30a42c084db06d2 0x247c424820d0af2 0x156c14888af11c6))) (w 0x2ebc04a892300aa 0x2b7c01288c91236 0x4db924e 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,36271648783038509220282407),(3,14794586003383372562438),(6,15302197383),(9,15302197387),(11,15302197395),(13,657604719695413264),(18,1135030264286101590),(19,60452784991338113027678348),(28,3122240455364105195389349438561857214248787978),(29,2028404386284037923464322595741730),(36,7822338328240803946633),(39,12765709902292852490266),(41,20771215915279992755492794126762762269),(42,12483739734),(45,999846400638591007),(63,130302598029450),(71,1425454),(74,16241336406),(86,113261375783055),(87,71939794188743398680805580),(99,106114684526737),(105,18136064199188913963876366),(107,8117414157133615882380),(108,116560246309013),(116,66801195268999683409158331),(117,873791246241448070),(124,100065758928919),(138,128108339847346),(158,16039936086),(160,8966189605740598313094),(171,309519165923766794971811274812),(173,119859250954395),(174,107214867234971),(183,12281339943),(238,80273610948643),(242,23757471843),(243,873790146729820294),(244,873792345753075846),(245,873796743799586950),(246,124804368777350),(248,155186539079191546771280519075977541050402),(249,11419319741546961422224856298497859665496098856992),(250,14905419600110310195234),(251,16712106089),(253,1597608),(255,131957435146326),(256,14898962518),(257,1324087979945549830),(259,8781442908838773792903),(268,819750800968704134),(288,453105701636843405805099409422),(292,10994736881380184383498),(297,102266259726474),(298,128654538793098),(299,128655344099466),(300,1053944579064422538),(306,25942769225122153478127861994331950864809295323162),(318,123159127916630),(324,14020088509750865256508),(326,106114751537238),(333,1094498968896159890),(351,1121524406830153807),(352,117570471175457090184601610),(353,11289920813158069854226),(358,102266796662930),(359,133053122240658),(360,133053390676114),(368,517249969341432039186687935647780430217282),(371,86440299278989811010232334),(377,139104664576182),(388,9150449786876590481433),(396,75264044999740252650471581),(415,139104396075184),(416,9335110894492827656239),(456,14794739153262386675778),(467,27808651527870649867649046),(469,1468216364308684806),(471,9335169527061636006076),(474,113263121064070),(476,1914073277308387342),(492,9335174031210683220054),(493,12175328513094859710474),(494,12175328519691929477130),(500,16644980822),(504,981897982156300426),(505,1053955576194228362),(506,1053962173263995018),(507,1053962173398212746),(510,1139547611231772854),(513,132503030603862),(514,1085498365570318473),(515,170161290326082713192072152560028587786274),(517,42041886288395839621794578121345163311),(520,9334975844786243772557),(524,19647258430245742634549270),(530,113813011087502),(531,9150422813659485626426),(534,71939277553795349765021835),(548,71938244450550581296488618),(554,2028466291749516060052333485178886),(556,282280555275775397087943393298),(558,16309379102),(560,119860996235410),(561,133055135768722),(562,133055538421906),(566,73449401725068866288173190),(568,1080963971429089297),(571,119861331779730),(581,73752592536779443454320793),(601,8412728726838417309849),(610,7343049349592778218679346689310730),(617,76473561128674390548431036),(618,1121530463943221474),(621,614090199242794313311480102944),(623,589326562200383418984390279307),(643,2028478672963555933725056765018140),(645,11585379470010715684887),(648,1139544312226996437),(658,116010960470195),(660,41875225666782005104206695762565955729),(662,1135030266232520860),(663,1094477526070509718),(664,1094477526070542490),(684,1085486271345270920),(686,16242262243),(705,6899789433930282745942),(706,2271899778577775247328590166507564),(707,1621361843598065704),(709,132507124703408),(715,596759038434490535833037570217),(717,1117024664621220008),(721,9334773161357635928081),(726,131406874632330),(731,1071985919098724522),(738,71032583247640519492722845),(739,13429788191944845393964),(740,13429788193594314162220),(745,138554573168874),(746,131957302051020),(747,9298280541963685757149),(748,138554573168844),(760,68917073743771113484451993),(769,8458542304514273450104985848602655),(780,63140865400598094615720154376354201634),(782,7969817686545534189703),(783,132506721837142),(784,13724918087124272185396),(789,1139547061408858300),(790,136355885498580),(791,138554908754132),(792,138555110105300),(795,86744375574962615928217629),(799,1837534626315943990),(812,1121520015226888345),(829,14351864145614343323654),(830,1349348910087699372780006418562373378673819682),(831,14499438098204019736582),(832,14647012050793696149510),(833,14315123789751604543522),(834,14942159955973048975366),(835,15089733908562725388294),(836,15089887040847405711394),(837,3481969),(838,3514655),(839,3547451),(840,10551929440373620023313),(843,3514641),(845,3449113),(848,3416349),(849,139104933011697),(850,3547421),(851,3023135),(855,16711876775),(856,3547423),(857,14499591230488700059682),(858,14647165183078376472610),(859,14794739135668052885538),(860,14499591248083033849922),(861,1801505829296980022),(862,1360181098931675150),(863,3186983),(867,11031603362225638146114),(868,750248187656341085507639566350),(870,3481903),(872,3547439),(873,282280554095039643588122443794),(875,36272091640008663909163026),(876,9003105605290091569330),(880,3383611),(881,2580783),(884,309519165923766777377276010522),(887,80273610948675),(892,3547457),(893,122406174417886809864421391),(894,74962256325243357290086542),(895,14647165200672710262850),(896,3318087),(897,111234457600773036735569960),(898,14942313105852063088706),(899,15052993570294320398402),(901,8855306445777454497936),(903,11585037196439035723823),(905,80273610948709),(907,52174511276858908223245567086349860904),(909,3481935),(910,3514703),(912,80273610948638),(913,9335079443521531822237),(914,3383639),(915,3449175),(918,12802603372845937917984),(919,2842911),(921,3514715),(923,1071984269831102639),(924,1089951383434608754),(928,3514721),(929,1080944184179867760),(931,702641815480746012),(934,123154966519841),(938,626471715551038917278355177638),(939,2973999),(941,16711876694),(947,1116972981198831736),(949,100065759379479),(950,13355924648406880313355),(951,125356071018663),(954,297140974714950986839901093940),(955,1982519),(956,1053922586415644778),(957,125903880405126),(958,136355885244595),(959,1085491219147604103),(960,26296350451642499535708185),(961,119860996235443),(963,3416445),(964,1292566082363998234),(967,3383659),(972,11585118278274758623261),(973,8966117539901095518355),(978,15302287528),(992,11275534360),(993,1445724207648178236),(1011,113257281667089),(1012,136904365957321),(1028,11806208973589243494429),(1029,1071980970021150855),(1046,15772426447),(1047,12953550881),(1049,819735405792378934),(1051,837749804301860922),(1053,864771402066083904),(1055,1873533183140954144),(1056,8633923006042299809963),(1058,927821796849270862),(1060,1376342),(1062,981864992377716826),(1064,1008886590141939808),(1065,8633918497494601515146),(1066,1053958323832209555),(1067,104576695564619044209549341),(1069,1562766664964194318),(1071,626471110534659224960098320523),(1073,136904835891339),(1075,16912810108),(1077,133605830336563),(1080,1071984268556034183),(1083,1794255),(1084,27808651491857247890653210),(1085,16712081497),(1086,1139534415682314393),(1087,16712106153),(1088,10551929440923711381518),(1091,626472923923402159351607599249),(1143,86441553801710807428620317),(1188,15704850538),(1207,8264925050529462878257),(1208,864786795631353905),(1209,1117005965339533409),(1210,1117015866715603057),(1211,1117024664017289336),(1212,11142049619144025038865),(1213,3383583),(1214,2629919),(1215,8781650092016033685643),(1216,37782510927659966457446429),(1217,1292568831210160160),(1218,10551947470165694996502),(1219,708176663915671775896394014742),(1220,783720353071489158),(1221,1013423729169260689),(1222,19647110820264355939139598),(1223,626472924476804406787445334075),(1224,8264979067335235330075),(1225,133606435258566),(1226,3383599),(1227,2892063),(1228,1589788262728384526),(1229,1071978770998050831),(1230,2892091),(1231,131951059804190),(1232,8228094636420488282251),(1233,2028448957264014187371642338213922),(1234,1445681871819456550),(1235,14020088512500852293692),(1236,130857723322563),(1237,1053921485226066017),(1238,34156139382775536758947882),(1239,1950150451093954574),(1240,8781650099164000411787),(1241,1058448728514674830),(1242,2535566147130843000300927109513230),(1243,1022595298862544476828044877838),(1244,1116971880479072353),(1245,100617059246215),(1246,11806425149669892284448),(1247,2482463),(1248,8855139778499468304443),(1249,100617260572819),(1250,12282380311),(1251,864770300876431424),(1252,10551947470165694996494),(1253,86441775180659589822799886),(1254,596759038582136555363808903362),(1255,16644489303),(1256,2031798),(1257,11142315338119512449038),(1258,91280762353385084899541006),(1259,1085473625283633206),(1260,8965991420966902775942),(1261,8892402629445827535018),(1262,50180385215554181418736295569766285346),(1263,13577348635934796931113),(1264,109962371203209),(1265,1364608281359892494),(1266,1445688469694529562),(1267,14020646961053199835196),(1268,725165861937872960),(1269,139104396075240),(1270,123709823869088),(1271,1139547611231568050),(1272,19647258394216945615552526),(1273,1013431975439237273),(1274,309521584070576447957808676896),(1275,1121520017172856985),(1276,80273610948694),(1277,37783396411922745173442592),(1278,132504104542368),(1279,3121473),(1280,707150362641645626),(1281,3383643),(1282,29319845736440270149648410),(1283,76473745654672369502593229),(1284,3416379),(1285,2580767),(1286,3121499),(1287,1134987379708313724),(1288,1135013221453004956),(1289,12765583798204147130397),(1290,9335079445721964413122),(1291,1445681871819423758),(1292,122060556427459),(1293,1414228693312036890),(1294,16980418780),(1295,16913465468),(1296,100065961238662),(1297,105565330792512),(1298,12886392896),(1299,1490974),(1300,1116998272918667321),(1301,138550679928919),(1302,100617260753046),(1303,9335079443522806939842),(1304,1117015865104736310),(1305,2434136757675242939008448914014232),(1306,16644833376),(1307,14315123807345938333762),(1308,16980418748),(1309,16644522042),(1310,2031646),(1311,123709622239385),(1312,1008912432088178718),(1313,139104933011672),(1314,133606032556210),(1315,103366643826827),(1316,29319845722916825407553568),(1317,67706745750898610778406958),(1318,136354475720800),(1319,16241918016),(1320,133055940132951),(1321,16242180192),(1322,53332085841953),(1323,1139547611231699122),(1324,133606502391978),(1325,19647258394225192422604814),(1326,15973753039),(1327,3416411),(1328,133606435078322),(1329,76473745654665222811222210),(1330,1135044010932404336),(1331,1139547611231748312),(1332,2744607),(1333,136904834941014),(1334,5132066197919035590657188356817064),(1335,8154433764212744593544),(1336,71939277553793149130899590),(1337,2031845),(1338,990912328639307915),(1339,127556637876399),(1340,100617059385486),(1341,999912929012080779),(1342,1134992872366907451),(1343,8929061886975671803965),(1344,12953550897),(1345,15973507238),(1346,614054529363309102598229131288),(1347,783706608773414958),(1348,66196252509633430609363084),(1349,8265123215508995563547),(1350,16309330130),(1351,932347939015483531),(1352,14508844000472858901004302),(1353,1085498363892539559),(1354,8781519474430888452238),(1355,2040037),(1356,102816619372691),(1357,1085498366644265136),(1358,1135030266030686301),(1359,133605831188693),(1360,122059683381383),(1361,94905289007684416478355482),(1362,11806208971939372072977),(1363,6494024117452704669832),(1364,1634842402890383392),(1365,1080983767000817754),(1366,37783211921949166198521888),(1367,14056981996249688064074),(1368,131947905597457),(1369,138554371817676),(1370,8781650092012610896007),(1371,1445688469694595098),(1372,19647258443769736931311642),(1373,2028448957264014187361744988487686),(1374,1139547611097555120),(1375,2170465435547780508135207559380998),(1376,132507124990001),(1377,132507124957293),(1378,19647258394225192691040270),(1379,132507124957233),(1380,1116976274834137143),(1381,1135013221453136028),(1382,9150422825756194070571),(1383,1071985919098314891),(1384,940906369614143700985382338620),(1385,133056477839526),(1386,11806461178466844147744),(1387,9187523509178924023961),(1388,1080947483117101080),(1389,131947905138705),(1390,131951059804246),(1391,1071979869099442222),(1392,136355885498585),(1393,3481963),(1394,2974011),(1395,932341341543014542),(1396,13355929156954310008879),(1397,267427390608980069483643527194),(1398,3416427),(1399,134706416476306),(1400,16175169737),(1401,1080949682140356636),(1402,122060489121946),(1403,20771479611373918284407259527203119136),(1404,1139547609688088764),(1405,905332938320978086),(1406,8781695119764224868416),(1407,1080959577744744497),(1408,8855301942176215605295),(1409,14020088508102268911676),(1410,1080969468987310097),(1411,999912930287149198),(1412,68917073748282960992862402),(1413,7084252354570109820987),(1414,1026942225639629000),(1415,16175055055),(1416,9187505493132019597506),(1417,7084387452663326171179),(1418,8412728729038447247554),(1419,16711876713),(1420,136903694622889),(1421,16039886934),(1422,131947167342609),(1423,139104060383445),(1424,344405304644094891352942958444798426873888),(1425,119310837670022),(1426,133603213631638),(1427,133605831123122),(1428,138554908754137),(1429,12986944727638752886809),(1430,1139544861244612796),(1431,6715398548333900587023),(1432,1292586425544015904),(1433,29319845722898681519357974),(1434,999919527894032538),(1435,10551929440923711389721),(1436,1094498968359362743),(1437,264946977058585753522872246294),(1438,12282150963),(1439,309504657042854804172140847118),(1440,1013431976714576017),(1441,1292566082363932698),(1442,8377184878184582828580199610146858),(1443,70730351792736862400528588),(1444,11806479192865420607517),(1445,23879015370781403396653070),(1446,13356005721448725102666),(1447,136905372844208),(1448,136905372721328),(1449,12986944727638752886807),(1450,106115489833113),(1451,626472924403071551762119073945),(1452,10551803340134145040406),(1453,5756068777307792465944),(1454,94907429136242292008632335),(1455,1099011914909311159),(1456,1135044011537268953),(1457,102815746965565),(1458,1085498367248097449),(1459,106114214789265),(1460,5903665248452677296264),(1461,139101174235293),(1462,37783211944479808718872593),(1463,100616656593031),(1464,106115422724249),(1465,123314123386402266375848002),(1466,139101174210713),(1467,8966189605742343471304),(1468,1103515514603757734),(1469,136896714555441),(1470,123159127662678),(1471,1288108110657085462),(1472,1589839395724034140),(1473,73450914385104509913620614),(1474,1013431976445812881),(1475,1589788262728417302),(1476,73450951463258936370118850),(1477,1121520017038639257),(1478,10551947485558790660121),(1479,11678318638),(1480,123709958094881),(1481,132504104698025),(1482,16712007769),(1483,8302034751046783672473),(1484,10551929453568162258970),(1485,116010759110803),(1486,1925342),(1487,16711876777),(1488,1121527164267061417),(1489,2434178864865468816020628893401122),(1490,8781695138457936527554),(1491,1117024664621359281),(1492,1121529914053034197),(1493,1139547611231781084),(1494,8781713157805322133643),(1496,11584965138294637936671),(1497,1058469622188753101),(1498,9335174030111305572438),(1499,1630427866926506058),(1500,1032515441575152628765896966170),(1501,12765561280205473407007),(1502,16712081624),(1503,9298276039463033012434),(1504,16175161566),(1505,136905573965977),(1506,599230082477696399194557923467),(1507,75264524164654729448095776),(1508,123709958037664),(1509,123709823869144),(1510,123709823844559),(1511,1418702609883824188),(1512,136905372844268),(1513,1013431975707648145),(1514,10551893412126692425745),(1515,12282380423),(1516,123709555335328),(1517,1974494),(1518,12765709898993713274909),(1519,12765561280206010277917),(1520,1818831),(1521,6369384772563908768292317687971871),(1522,1139540462862344379),(1523,9298244511517399384268),(1524,1292583126337929242),(1525,8296213655892576140887563882840074),(1526,123617277192009961460531234),(1527,1071978770997559371),(1528,4612172457219889520669),(1529,133605831098485),(1530,1441249191900184608),(1531,134156726722611),(1532,2312442300053332916468614301057042),(1533,66498742345056558871937164),(1534,132507124990121),(1535,29319808829428677921341469),(1536,11806353092076122865689),(1537,14020088509751939129436),(1538,1085498367248244934),(1539,116009685147786),(1540,1085498367919333575),(1541,76171477315286115313942738),(1542,9298253519816232632522),(1543,133606502392010),(1544,12282306710),(1545,1067481768373346442),(1546,1071963376224436399),(1547,1085496717980950733),(1548,132504104468625),(1549,297137347420929252496962289698),(1550,5903656241253288337544),(1551,927841585306451985),(1552,14352192925980401221638),(1553,8670960626972128403595),(1554,57128644878783260614418486),(1555,1292559484488859662),(1556,130857051955366),(1557,1139516821147566234),(1558,76473524203656097062863002),(1559,986391685037965469),(1560,76473450479740094625972418),(1561,846779545692643467),(1562,1058449279075721355),(1563,8929224051753676865738),(1564,1135039063466533059),(1565,138554640253129),(1566,133603213631654),(1567,7969948290934929301640),(1568,9298244511517399384267),(1569,8412710713539151020189),(1570,1121527164266946726),(1571,139104932995307),(1572,8781695138456325701800),(1573,1139544862318362829),(1574,16712106073),(1575,132506923630797),(1576,1085496717980852429),(1577,75264524651118265860980930),(1578,1080963975791517750),(1579,8781695138458674774210),(1580,9187505488733100589209),(1581,136905372664009),(1582,11806479192865622130720),(1583,1071957328440713302),(1584,11806479192865622065184),(1585,136905372663977),(1586,123709958062173),(1587,136901009735766),(1588,128108339847318),(1589,1080977172481187894),(1590,119310837670039),(1591,8458366497383650357368226083987487),(1592,1094498968963268755),(1593,133606435135689),(1594,136905573990601),(1595,616566986125964337928605229088),(1596,10551785325185745502233),(1597,1067475172176052429),(1598,1094478076094898330),(1599,1099011914909565140),(1600,71032804572534009650282690),(1601,262473514905463726972644950026),(1602,8296213655892576140887563882962958),(1603,564567761377705758646892470426),(1604,10551947470165627813902),(1605,1058470172145868939),(1606,1071978770998051017),(1607,10551929453568162258958),(1608,282280554205729115229634494482),(1609,106115489833105),(1610,819734304602578998),(1611,75264598438093461590319316),(1612,1094477525197996179),(1613,927841588461051958),(1614,1080963972637048849),(1615,1080987069697146934),(1616,1080963972637253686),(1617,4612122915974116933661),(1618,819734303528837174),(1619,9150404751430072582169),(1620,927841586380193809),(1621,927841588460920886),(1622,1094505567106973866),(1623,14020088505352482938909),(1624,453113559839192391425502478367),(1625,123615100291544634567647238),(1626,114859759342597481028821024),(1627,37781330205425513064038426),(1628,122407096840658888262115334),(1629,8412728729037172129949),(1630,68917073752784910211891357),(1631,1639378441600868396),(1632,11806208973589042167833),(1633,122105197422654854925770786),(1634,12215189558),(1635,1139531114798727325),(1636,133605831155925),(1637,8781442908838572466311),(1638,133606435135701),(1639,1071977121730609294),(1640,8191345260711358758966),(1641,71939720181062681064751242),(1642,616566986015765833424005963970),(1643,1071984269831037097),(1644,1585388571379564576),(1645,71939757254718455763255434),(1646,1094478076094660755),(1647,76472675500278829288685715),(1648,8596975459854200217740),(1649,837748703112060986),(1650,73450914538243391730843842),(1651,601707171482019217629267410998),(1652,96768768688297),(1653,103366643761299),(1654,10551947455322220896270),(1655,8412670174545703395522),(1656,702614870398582801),(1657,94910011955220149545811994),(1658,1094504467595215022),(1659,1360178899908419598),(1660,19647258443765338347929626),(1661,873796744135131270),(1662,8966135548799832473746),(1663,1008885488952279119),(1664,16616688737389691836617105506075492358),(1665,12282355862),(1666,589328374629683967617544568966),(1667,8781668101465398689926),(1668,11806208973588706598929),(1669,18136064235225958058344462),(1670,71939757254709658328088714),(1671,32644945066125572801159182),(1672,119310904795302),(1673,8744765618765524795548),(1674,76473561110659443088392348),(1675,6862837375892594237487),(1676,75263601827462591728287792),(1677,1876088),(1678,71939314388726255191449766),(1679,72846451619420630209118346),(1680,134706416558269),(1681,1085498364563677270),(1682,1071980967269425287),(1683,122059683872910),(1684,777517625322378296533493080106),(1685,130872971751863002314694698),(1686,1121528814340161702),(1687,1013430876934185105),(1688,1121528814340243657),(1689,1080977173152276544),(1690,1080987069697228864),(1691,113259361722383),(1692,1008919575893254240),(1693,1080969470195392576),(1694,123158188392481),(1695,123152886259742),(1696,131956429406238),(1697,123152886317135),(1698,927843788289327131),(1699,1080966175620202523),(1700,15033172023),(1701,12987070831177165439005),(1702,14631223386),(1703,16912924796),(1704,15033876576),(1705,113257281757214),(1706,131955220553758),(1707,113257281757270),(1708,131955220553814),(1709,927847080649941007),(1710,8929021365024385925136),(1711,133052182446194),(1712,8781677105915538825358),(1713,12483625018),(1714,1071982067452338344),(1715,8855094756801476567119),(1716,131956764057679),(1717,284755528881373903497283764250),(1718,837748702038319162),(1719,770207905056112774),(1720,113259362263070),(1721,1376286),(1722,79172421148702),(1723,12886278208),(1724,927847086019190848),(1725,1008911879311859776),(1726,824256600088977543),(1727,1085464278964977830),(1728,1008911879311581248),(1729,1071980969953902726),(1730,1094505567106941094),(1731,1094505567107219622),(1732,121510666330258),(1733,927843784329740305),(1734,1117024662808625169),(1735,1134992874514653275),(1736,1080966174814773306),(1737,1080983771161567322),(1738,132506722099376),(1739,132505715417264),(1740,8264979100320718872634),(1741,27381350499),(1742,91284746309640615218200616),(1743,131955220938849),(1744,70730351788228314701971594),(1745,1089973376687398998),(1746,1117005966950203489),(1747,1135026963334570077),(1748,1089950282312196193),(1749,1090003060883603553),(1750,1117024658647875681),(1751,1139547611231781052),(1752,684626315781611544),(1753,1139544862251368636),(1754,76473745663674069454127261),(1755,62568405207193859814269073),(1756,8781708649256550097071),(1757,1080987069696835680),(1758,79171347464271),(1759,113259362132054),(1760,131956429406352),(1761,1053911039865626654),(1762,1013432525933666450),(1764,1004399485672153223),(1766,932325396946477086),(1767,71939720181063231424766118),(1768,1013431976446140561),(1769,139101174456496),(1770,139104932995102),(1771,136905372827824),(1772,579423948580465087757011222722),(1773,113259362131998),(1774,1121528814339752105),(1775,1085498367650685097),(1776,132506721837225),(1777,123708011577497),(1778,12214525982),(1779,16241057822),(1780,981843547941068830),(1781,12765628834750780792858),(1782,16175144990),(1783,124825538748690652589318155),(1784,13355929156955920621615),(1785,981853444753825822),(1786,8117274542246028476477),(1787,16711876809),(1788,8781668088820142489742),(1789,8043735295270669844679),(1790,8043708269824413597895),(1791,653100020690649137),(1792,9298240007917839073450),(1793,125909114495063),(1794,123155503849561),(1795,136354475475033),(1797,106114617516192),(1798,134704335896755),(1799,9298212923638247186507),(1800,927825092632322126),(1801,8634085116382599127127),(1802,1080947479962837016),(1803,1071953480082833547),(1804,131947905540126),(1805,133053390708902),(1806,76472675504782428916056208),(1807,68917073752778312739192985),(1808,132504104607774),(1809,1843407),(1810,15771516958),(1811,1071984816164249742),(1812,127558382452825),(1813,1071981517696524455),(1814,136904567423128),(1815,58639839069350577686372486),(1816,1818799),(1817,869294795520090166),(1818,123709756276893),(1819,7600878243190485016591),(1820,136126905203972540194209550650157849239558),(1821,9335115471768258035868),(1822,1135043461848514738),(1823,123159866613912),(1824,16712081644),(1825,106114214731921),(1826,16175055023),(1829,1135020365459718241),(1830,927827294809759772),(1831,8781704123664945242278),(1832,1071985919300157646),(1833,132507124932784),(1834,12282093703),(1835,13356005721448725102634),(1836,756696556418187398),(1837,1026913085225582726),(1838,9150666055327558205606),(1839,1117005965339402257),(1840,869283245211238416),(1841,8781713157805590397102),(1842,134700376170642),(1843,932341339932188702),(1844,73752776878049562263527483),(1845,12282380463),(1846,16644374648),(1847,70730536269184798213693594),(1848,12765628834200420999194),(1849,13355924648408021327914),(1850,9298244511517399384205),(1851,15101288623),(1852,981870491076845706),(1853,1013430877135913114),(1854,878304191180750906),(1855,846779546229465235),(1857,133603213631657),(1858,1135043461781430389),(1859,1089984369185931377),(1860,1090003065044598898),(1861,1859752),(1862,8412589088309450457222),(1863,138554908754131),(1864,11695686131284848214050),(1865,106115489980585),(1866,8043694750228364476572),(1867,15101190319),(1868,8191345281055143190685),(1869,1071980420265492622),(1870,106113610686494),(1871,1004423126850265222),(1872,6899906538516717322270),(1873,15385706072536626462780),(1874,1085463728873414798),(1875,1026923530787553434),(1876,129758144315562),(1877,1026926829926490257),(1878,1094478076094898346),(1879,109413689245831),(1880,133603213631623),(1881,125356607864982),(1882,125356607856775),(1883,7969817682696907849863),(1884,9187491977930661314694),(1885,9298262511619103187123),(1886,8781474434036232470663),(1887,100617260589203),(1888,8670987630975357599883),(1889,648580472037040158),(1890,8781699643155531817095),(1891,15302320278),(1892,8781668105863512268934),(1893,12282290206),(1895,76473745663669671273382044),(1896,942110),(1897,138555177189608),(1898,1135044011537268905),(1899,138555177189545),(1900,16308322334),(1901,132507124498601),(1902,7651278878),(1903,19647258430254539801411598),(1904,10551929462364255281166),(1905,73753441168057331587858579),(1906,100617059377302),(1907,1026927379145359498),(1908,1135043461848121512),(1909,13825802318),(1910,981870484633411611),(1911,86446239585456102966550542),(1912,16712106225),(1913,139104932995265),(1914,75264524673635162472693928),(1915,139104933011688),(1916,16175186149),(1917,72846525406385929327067304),(1918,1139516821147631786),(1919,9187564040474582171816),(1920,8633913996085943459883),(1921,15033761888),(1922,85768014356507),(1923,6862891406993494630427),(1924,102264782405655),(1925,1008885483583037465),(1926,225322920576877649162462814222),(1927,8412471982622967382032),(1928,136355684024416),(1929,133056209158258),(1930,1630414672786972714),(1931,264946673646399610962649014289),(1932,16242032718),(1933,4908922523547625601238539262361647),(1934,132506722255014),(1935,12322780866295170981919),(1936,11806425149670160719904),(1937,11584825526706189361181),(1938,138554573168781),(1939,1621361843598065703),(1940,8265069139324829949967),(1941,23878056036510077672480790),(1942,19647110815760756311769105),(1943,123151745212439),(1944,16711065689),(1945,940940824516056648283975024672),(1946,16711983320),(1947,109412398870107956040917039),(1948,8302030247994227081244),(1949,72542633510316360774828172),(1950,869298093920878737),(1951,138555110088899),(1952,1099011913835569335),(1953,14630723674),(1954,12214755414),(1955,2454436501159933558788927737159714),(1956,1094504467595214895),(1957,86441553675605619815735313),(1958,122408351372412926619615298),(1959,114852565058373787259994145),(1960,97318524297302),(1961,139104933011625),(1962,123315045737123898500644930),(1963,1711436585662906445),(1964,12282175623),(1967,122059683405959),(1969,1711504763772706876),(1970,1071980969953902735),(1971,702630267856855126),(1972,50033550909467),(1973,119852539273243),(1975,10551893420373096783898),(1976,10551924963163681062938),(1978,136905574064281),(1979,557120473699127305818548043862),(1980,1121527164266995881),(1981,1121529913650045097),(1982,79172421206095),(1984,702608824829468699),(1985,136900942626902),(1986,136905573138518),(1988,564568668182714883271296229521),(1989,131947905597519),(1990,136905372328022),(1991,1013431976647196829),(1993,1139547611231649980),(1994,792376528217830102324822147098),(1995,1418650926796947470),(1997,139104932511830),(1999,14020646961053468115004),(2001,1121443590577725487),(2003,16712081525),(2004,136905372819661),(2006,596759038434531075377717592240),(2007,16712015958),(2008,1121510118480805974),(2009,11584965138844997795871)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574829,get4 s2574829 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574829 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bc43c78ac31be1 0xffc2e44ac386d2 0x1b2c5768df10b4e 0x1acc3b286c11b3a) (w 0x155c56183390d12 0x86c2c6820d0af2 0x24744708f471092 0x249c32d82e3108e)) (q (w 0x17bc02a88af0486 0xc44370871687ff 0x90c1b481f10de2 0x1d9676d88488b93) (w 0x24841ff8ac3850a 0x16fc32485f287ff 0x18cc34585c903e2 0x16fe14883690dea))) (q (q (w 0x16ec3258cd90ce9 0x1d043788df106d6 0x1b2c367899515da 0x1d2c36081e51b3a) (w 0x180412186890d66 0xeb41e784248c93 0x19d42ab87230b4e 0x2040fe85bb1cba)) (q (w 0x274c13889df120a 0x26543c7868b0872 0xc441b586f10dea 0x238c48f86490436) (w 0xce419a82910486 0x16fc19d87f7066e 0x15417189271246 0x238448e8847115e)))) (q (q (q (w 0x136c49083ff012a 0x9448d88c9124e 0x180431f43ff95be 0x33c2bc86870aba) (w 0xc8418e81fd0042 0x26543708def04e2 0x90c1b48ac50de2 0x211c4708ac30043)) (q (w 0x162432082e3115e 0x212226dc92100aa 0x1fdc205855d1742 0x136c19a840b8676) (w 0x136e02a88af188e 0x17cc27485bb1755 0x3bdc24c85811492 0x1bd4345863f9486))) (q (q (w 0x2412324c33506d2 0x10e4208841507c2 0x2c7c69083c10746 0x8345cf86510afa) (w 0x247c15c82b50b22 0xa44324826d11c6 0x9456f84db1246 0x1541ff88c91236)) (q (w 0x12fc02287a8856b 0x8dc58f8afb088e 0x16441068b9f0afa 0x248c15a88491236) (w 0x23240128adf09b6 0x17ca15ac05507fe 0xad42dd866903ee 0xcd41b486f50d16))))) (q (q (q (q (w 0xffc26d89230522 0x7de4648adf004a 0x150c15ac499173d 0x19d427484119092) (w 0x83468884be8c93 0x195c424862918b2 0x173c2f985810ca2 0x10e448286490b76)) (q (w 0x1bd437b868b0e82 0x192648d88e3123e 0x2e7c3a5c3c10af9 0x2c84424858f041a) (w 0x277e45780550cea 0x3164106874b097d 0x194432b88490c52 0x2be23a5c8e3123e))) (q (q (w 0x1d2c2c783a30e46 0xcec3fb89df0b9e 0x238c48f864906d2 0xa440fb8055115e) (w 0x941ff84db1246 0x820fbcadf1192 0x211c47083351f5e 0xa4402a864105c6)) (q (w 0x34a2010c8af1242 0xda437889950dc2 0x2484324c2430522 0x842058055115e) (w 0x22bc02a84db1246 0x102e0fe8e1a8043 0x2b7c1ff81f70041 0x246a010c0251192)))) (q (q (q (w 0x12f432b402594aa 0x9401041f78b1e 0x26440c40219192 0x842ee81fe87ff) (w 0x14d45e040219236 0x136e1428c1483ff 0x2f8c48c474b98c2 0x15445785351032)) (q (w 0x25ec370867913bf 0x84471874b0de2 0x23244578929067a 0x2b4252ac87500aa) (w 0xc841b382390c8e 0x25ec50487870de2 0x51404c81930d52 0x7fc48289191032))) (q (q (w 0x22bc19e8021105a 0x17ca0ffc55b1192 0x3d242dd86610c86 0x1bcc37a87870d16) (w 0x7fc491829118c2 0x249c46488af067a 0x191e29a8f6a83ff 0x16ec2e08ac10b91)) (q (w 0xb8c423891d11c2 0x2324457833d00aa 0x22bc32386788b83 0x18646f845c98042) (w 0xa2c1438ae30f0a 0xc8465b86e50dc2 0x17042e48243067a 0x7fc49085bf1246)))))) (q (q (q (q (q (w 0x211c48e88e10c02 0x22bc19e805505c6 0x24a452a89271192 0x154a0ffc927012a) (w 0x2e722e0cbc91f5a 0x1bc44bd86e113be 0xcf401088e30e96 0x15446488af1252)) (q (w 0x186604c89c88b93 0x20b62c48cd50cad 0x844efc8e3123e 0x3dc448241ff83fe) (w 0x25ec33c85370c8e 0x248c1488c610de2 0x8446488af03fe 0x7fe2e488751252))) (q (q (w 0x25ec3708b5d0325 0x1d2a2e4c055115e 0x15447185c90de2 0x34a3a5c8af067a) (w 0x1d2c43a82430132 0x14dc3238819120a 0x24a419e80210cf2 0x7fc49088c9115e)) (q (w 0x16ec78a8c3683ff 0x143459686750c52 0x136e26d83688e97 0x247c2e88b1114c5) (w 0x340c43a4a5591c6 0x27244c2809901ea 0x2464482805512f6 0x317c02a4a63915e)))) (q (q (q (w 0xa443b289229583 0xda41428ac110ea 0x20644648a630de2 0x19e401085350a6e) (w 0x298e11c8ea48ecb 0x1d5472782a11ef9 0x84c471891f1092 0x348c491809500aa)) (q (w 0x39a429b8927120a 0xcec3fb85230cea 0x7fc01088c9115e 0x2b0633c8765066a) (w 0x1d52561c3d515d1 0x2b0c490834119ee 0x1aa43568aed0d9a 0x2643198193124a))) (q (q (w 0x19d42dd8ac110ea 0xcec73487f70a46 0x247c4938765066a 0x191c0ff88c911c6) (w 0x246429b89051032 0x22bc01086790a6a 0x172437884da8683 0x191c464805511c6)) (q (w 0x22bc01086791032 0x195c3148c5289b7 0x247c2e88b110ca6 0x81470d45c991c6) (w 0x263c6d180548ecb 0x7fc46488af09b6 0x102a26dc3410042 0xa441b48275131e))))) (q (q (q (q (w 0x232402a8e411246 0x25ec37886ad0d9a 0x14dc48280990326 0x22bc01086471032) (w 0x136c43a81ff0682 0x2c4458b440b8cf2 0x248414885cf0be6 0x16ec2e48ac31246)) (q (w 0x1ab4576868b0816 0x21d404c81930d52 0x2464482834109b6 0x14d429b86471032) (w 0x22bc471891f0cf2 0x7fe0ff80211192 0x178c43a85bf1241 0x211c48e88e10bd6))) (q (q (w 0x22bc19e805505c6 0x23240ff85dd1246 0x32da1a0c929124e 0x282c4e4440b9ed2) (w 0x20640a280990642 0x21d448289210486 0xcf42f085df0bb6 0x1726588854e89b7)) (q (w 0xa4420582431635 0x136c49185eb10ea 0x22bc49481ff1232 0x3d417e440b9192) (w 0x7fa26dc19503fa 0x181436b4ac18bba 0x4dc5ac831f019a 0x10041de85071032)))) (q (q (q (w 0x2c0c33085f308e6 0x25ec37087870d16 0x318437886f30dea 0x154171891d11c2) (w 0x1304320833d0a7a 0x102c2f189210b7a 0x232401081ff0682 0x2b044918929115e)) (q (w 0xa442f588748683 0x23241a081ff0803 0x3c321a0cac11246 0x17a448288190132) (w 0x21d42f189210486 0x24640ff88af0bd6 0x2b062f581fe8817 0x4f643a82910279))) (q (q (w 0x102c0ff88c91582 0x4f62f5813c8817 0x1e3c4e9841b0b49 0x19f41b586f1132a) (w 0xce419b86750b76 0x17a448285bf066a 0x248c2f189210486 0x23842f588750bba)) (q (w 0xb8c4578847123a 0x102c28681ff00aa 0x232449383410042 0x19f60e885508b7f) (w 0x7fc464813d0b7d 0x16fe2f181fe827b 0xcd44c78aed0e95 0xffc4e98ac50d96))))))) (q (q (q (q (q (q (w 0x248412185e9120a 0x22bc56088750b7e 0x7fc33b80211192 0xffe09e840b0682) (w 0x17fc337864d0a99 0x248a2dfc67714aa 0xffc14285bf0802 0x2324205850d027a)) (q (w 0x4f61a081ff0042 0x30520ffca5d0041 0x33d404a43418552 0xc821ffc9270b9a) (w 0x100612189d30dc6 0x21d404c83ff1242 0x247c25d84b30682 0x24a419e805511c6))) (q (q (w 0x22bc32381ff120a 0x6a43d481a50fa2 0x8409e88c91032 0xe8c201858a83ff) (w 0x7fc2aa851d0a42 0x67c0d487f70f52 0x238c48f86791032 0x232409e81990042)) (q (w 0xffe02d881883ff 0x17045c8440b8a6a 0xa140cc88e3123e 0x248457588748b7f) (w 0x247c25985cd0682 0x246402a88af11c6 0x16ec464813d0816 0xe8a1a0c0210bf6)))) (q (q (q (w 0x155428e85210b16 0x1fdc3d487d10682 0x24140cf81a9034a 0x16fc29b86471032) (w 0x24a419e81ff050a 0x66445788e3123e 0x7fe4648021027a 0x17dc2fd82331091)) (q (w 0x148c2aa84b30ba2 0x67c0d287f70fa2 0x238c48f81ff1032 0x4f40cc80211192) (w 0x845c8813c83ff 0x3ddc07189f88683 0x47c091809b05f2 0x3d4406180bf007e))) (q (q (w 0x247c2aa84b300f2 0x66402a809b91c6 0x6a43d4819f0fee 0x8440c81a50fa2) (w 0x622205c8c9027a 0x2c4031858b86b6 0x12cc03c8f3b1caa 0x238c48f840b0aaa)) (q (w 0x7fc29b819900aa 0x6a43d4819f0fee 0x19e440c81a50fa2 0x102e464813d0042) (w 0x156c2ab84071241 0x18c4319892518fe 0x211c48e88e1124e 0x166442444079252))))) (q (q (q (q (w 0x14d445784070cae 0x14741d181ff1246 0x1514471891f0a42 0x20640cf87f70816) (w 0x4f446480210cf2 0x16fe0be812e880f 0x11c20382850186 0x151428e85210746)) (q (w 0x1fdc3d487d10816 0x20640cf81a9034a 0x2324471891f0cf2 0x101e09e81990042) (w 0x10545b783e70161 0x1e42e78f3b1092 0x28242dd8cf28817 0x274c1ea86cb1a1e))) (q (q (w 0x26420589210486 0x155404d84b310ea 0x8402a88e3123e 0x1fdc45789050332) (w 0x1f440d487a9033e 0x232409e8819034a 0x1f4404d88750522 0x6a40d287f70f52)) (q (w 0x191c40c8919033e 0x22bc1a085350a6e 0x66401088c900aa 0x101c0ff8923027a) (w 0x7fe0cf88188137 0x26c29183418fee 0x4f401088c9080e 0x8433b83fe8043)))) (q (q (q (w 0x3d2a010c13d1192 0xdda04dc4ef1662 0x128472f413d851a 0x18d431c8968851b) (w 0x24da203c2c707ff 0x2b52205c96d09de 0x14e460f45c1851e 0x1dec3d245ff912a)) (q (w 0xbe417e8ee50422 0x18c654c819501ea 0x24bc4268ec50bf9 0x150c22384ef1266) (w 0x2a3c318897b0e76 0x7f413746479532 0xcc417e823904df 0x65419a813101ea))) (q (q (w 0x1b4435883690326 0x1b8e147866f8df2 0x1d9a323c647011e 0x221454782810422) (w 0x1d143238081010e 0x14ec49b84ef0a86 0x397a323c8291532 0x2364323874b8a72)) (q (w 0x84468e46478c6a 0x191c50f477b801e 0x280413c8ea68c8f 0xa8c3d28d7d05ee) (w 0x111c2778933125e 0x30ca43ac3170a86 0x18e439c48858496 0x9e417e810d131f)))))) (q (q (q (q (q (w 0x2a641978331058e 0xb1c10887389403 0x3d422982f905fa 0x280409881910992) (w 0x3baa500ca9909de 0x10ec29c89110546 0x211243ac44710ea 0x2804044884d0a72)) (q (w 0x2a644428ea10c62 0x2dfc14146319376 0x8ac772824b01ea 0xda46bb88111076) (w 0x1ac45018631066a 0x21d43a2873b0df2 0x18c64dd82851532 0xa0c07a808113e1))) (q (q (w 0x3a9c19a822b1dca 0x21d6125814d110a 0x283c46d89591056 0xa1454c89bb0c62) (w 0x280631a89368c63 0x18d448a4a5589de 0x10ec52a8539151f 0x21c33787450a86)) (q (w 0x18c451e808f050a 0x2362318ca1f0c8e 0x18c631886478c6a 0x814125814d1d4d) (w 0x23fc3bd8d1d0ece 0x16ec31c82e09583 0x111c4b284410bf6 0x23f424f893709de)))) (q (q (q (w 0x1d2c3c684a112a6 0x23c14780870cde 0x12844148e031582 0x26ec43a87669583) (w 0xaca43ac2851532 0x32d418a49bb96de 0x25ec10d86f106d6 0x1d9c0288beb0566)) (q (w 0x1ae438386dd1376 0xb8c0898a550882 0x21844a988fd1532 0x21c142866f0f1a) (w 0x21d646c8875011e 0x25b44148ac10e96 0x127c24d8e0311b2 0x273c54c86310942))) (q (q (w 0x1ee23a5c19903b6 0x1d2e3a589bb8c6a 0x150a52ac44712cd 0xd7c197428d851a) (w 0x1a0434e814695a3 0x17c03280bc828f 0x6544df8276817b 0x7f407a82390d03)) (q (w 0x1a7617b82f90666 0xffc4dfc2c715a1 0x2ee43544ad58386 0x3d40aa8191126e) (w 0x30f475882f903ce 0xffc09888ff058e 0x20a4282834d15aa 0x66431a896d100a))))) (q (q (q (q (w 0x109256aca990386 0x2b543234adf80d6 0x2a423a5c74b139e 0x3d40fe828f010e) (w 0x2a6417c82f71496 0x2b561998f0316de 0x64a574c2131b05 0x2ee44a14aeb92fa)) (q (w 0x1e1c54e892b134e 0x64442886a902aa 0x251c17c80f5021a 0x28d24d3ca990262) (w 0x165444f474b8e96 0x17fc3ce4af9998a 0x1aa43c38f328bff 0x1eaa57dc97b0e76))) (q (q (w 0x2c5e0438d370a72 0x1c1a58dcddd15fd 0x2c7e24f849b0882 0x2c862a184451ea9) (w 0x126c7aa8f570e0d 0xa641b54b2d893e 0x2dfe1428ddc96bb 0x28142a18493170d)) (q (w 0x123424783a6970f 0x353427783a7970e 0x29225c8c13102a2 0x227c5cf829d0932) (w 0x2ebe19a8bc7198a 0x2f2632b85891939 0x16441d9820f0af9 0x62c02f8cc51066)))) (q (q (q (w 0x2ebc1988bc90242 0x70c3ce81990596 0x2ebc1974bc989de 0x14ec6a684ef1792) (w 0x2f260e1879d0332 0x17fe31e84c10bfd 0x20344508b911792 0x1d2c0cc863d0c72)) (q (w 0x3a441a74b918386 0x2e465c88a2a9793 0x2f8e07a8d03011d 0x307e31c8f590e71) (w 0x311e54c8c33858e 0x314e0f68b39183d 0xbe417b810d180e 0x311e54c814d188e))) (q (q (w 0x1e92573c0a515cd 0x47417e8c5f845e 0x336654b86530ca2 0x62a679cb6f0019) (w 0xa2267ac33100be 0x27c43798b170f0e 0x9ec0478aff06d2 0x8cc2ca82fd01ea)) (q (w 0xcd419287a5045e 0x195c67981eb19ea 0x3aec594839501de 0x6641638cd90c2e) (w 0x33de54c8a970386 0x195c11780131add 0xbe417b811d021a 0x2a5c6238cf70666)))))))) (q (q (q (q (q (q (q (w 0x311e5c8874b1532 0x1c8467bceb1183d 0x34a61638de69a47 0x35cc6b7c22f0cad) (w 0x34a417c82f7023a 0x311e3a58b91188e 0x2a640a68cf7141d 0x367604389f09a53)) (q (w 0x9ec57f80f5011e 0x8bc119859505fa 0x33d419a83250f4a 0x3bc32b8cf3141e) (w 0xb1c66c8ebb1652 0x1eec54c8a970332 0x219a6d1c82b0386 0xbe417b811d1ade))) (q (q (w 0x2e446238d291b46 0x156c2db4b918e96 0x34a65e38ca0988f 0x22826b7c43912c5) (w 0x6426d1c63d0c72 0x2e1c1a6848f15f6 0x371e31e8d4d0fd6 0x256a6e5c34d0fe9)) (q (w 0x17f26f7c90f0872 0xa44704c89f15f2 0xabc6ee4e47850a 0x397e1af832c9c93) (w 0xd2c2b186891659 0x1aa43c38afb0cbe 0x150c24c86530c2e 0x371a596c97b0e76)))) (q (q (q (w 0x1fac28288950272 0x14e469488909b8f 0x1fac1a685051b8e 0x6646e3c63d1a53) (w 0x2db2734cb910e96 0x195c5b6c6170932 0x14143f24e818ca2 0x28ac7348de49d23)) (q (w 0x3a8631c88029cd3 0x3a9619a834d1d5a 0xda424c8ea30de5 0x2e1c49a4ea39946) (w 0xbe41638639091e 0x3a9457d819101ea 0x14e454e815900d2 0x33dc3a34ea58262))) (q (q (w 0x30cc17c4cf79532 0x2a6457d819101ea 0x33dc1a685050262 0x2a64752853b02aa) (w 0x2ee4148883e9867 0x2f1c163808f104a 0x18e4034882714f2 0x14e46e6881b02b2)) (q (w 0x20fe3f2834d0262 0x20fc29d81551a45 0x6640ed8c331d22 0xb1c750483f9532) (w 0x33de19a834d065e 0x3ada691cbc712c5 0xe5424481eb007e 0x373654c86531d76))))) (q (q (q (q (w 0x4e40c8848f170d 0x2bec31c8935104e 0x14e454e8cf71d42 0x33de41f89bf0332) (w 0x348a752c34d1d41 0x66431c89130872 0x348c2828ea09a47 0x20fc4df8cf71d4a)) (q (w 0x33de31c896a907f 0x1a45074d23858e 0x2a6417c832d021a 0x3a941948e5e9d4b) (w 0xca641f8d23107e 0x20fc19489bf19ed 0xca63a58b911cd2 0xb1c527483f9446))) (q (q (w 0x195c1178d769723 0x2e4417c82f7023a 0xca6194883f0e96 0x367241fc0a70505) (w 0x18f444b4b91851e 0x250a691c32919ef 0x297c5dc8bdd08a6 0xb1c5284d9d8d52)) (q (w 0x53408688509cbf 0x397c54c8ad505f2 0xca44668199103a 0xca43d681db1a46) (w 0x1e1c54e866295ab 0x2144354861702aa 0x43409881910ca6 0xbe456880f5023a)))) (q (q (q (w 0x207454c81991cbe 0x23340e187fb069a 0x1d2c1948ad5128e 0x297c5ee43299a46) (w 0x15e23a5c6a9091a 0x2b6a56acef10c12 0x265c6764d239c42 0x1fac59788950a86)) (q (w 0x12843dc4a319462 0x392a734c28d0a86 0x39367348e4d0a0a 0x2e1c24c8b9f1989) (w 0x18f46a687eb0272 0x17fc0cc81c5153a 0xab46ee4ea5839e 0x273c7528de49d6f))) (q (q (w 0x3b162ca87a49d4b 0x258a766c6391269 0x18e43db4f158c72 0x3b142238f149e67) (w 0x3d1e1638a970cae 0x2ca417e8c5f0ca1 0xb1c7998f47023a 0x396a62fca97039e)) (q (w 0x4740868657045e 0x2a6472dc2f905ee 0x317e7528c5f152e 0x3d1e489843b0f6d) (w 0x359262fcc5f0651 0x21c0478a951ac2 0x4e46b54f498102 0x1e4c3d587b70942)))))) (q (q (q (q (q (w 0x1d2c0c84d6b8f72 0x128440289370272 0xa6c7418e8a8e97 0x3a147a48d6a9ea3) (w 0xcbc19a86631ea2 0x1e1c0ca81910262 0x150c3a2873d0d62 0x2a7417c80f50e96)) (q (w 0x92c72c474b880e 0x4c40478333152a 0x6540c880811a6e 0xbdc72687450d62) (w 0x2cca54ac2f901ea 0x24e42508b338272 0x2a743a5880712da 0x3d40868a950a72))) (q (q (w 0x66462f840705f2 0x3a9454c81cf038a 0x348c1b8474b8652 0x73c3a58a410f2a) (w 0x12844b2474b8652 0x2b5262fc543088e 0x1d2c67b4ad58b12 0x195c11780129a47)) (q (w 0x292e34e8a4a9ad7 0x24f44d38f490666 0x4344288a47066a 0x35ac4a28a9905f2) (w 0xbdc08e810d10a2 0x348c54c8e5f05f2 0x1d2c49e87ad103a 0x66419481c5039e)))) (q (q (q (w 0x1cfc5a981948653 0xa3c13986cd0d5a 0x269e11c80870e97 0xecc691c5910af9) (w 0x17fc419853b042a 0x269c047824b0c7a 0x368c54b82cb0f4a 0x18f43ce49a789d2)) (q (w 0x66451189a71cb3 0x76c0bc81710662 0x110455d49a78652 0x269e4d389ce9447) (w 0xa342508539126d 0x34a4445428d8a86 0x269c0e181990c7a 0x269e6f289cf1456))) (q (q (w 0x3a160bc8171065d 0x3a1429684d115a1 0x269e19489a71e93 0x33647abc4851d75) (w 0x18c266cc329134e 0x14e47344f5b8942 0x2b0433788750e8a 0x380c3dc8087051e)) (q (w 0x21d6250849f0936 0x2b063dd8f5b12d9 0x269c1638cd907fd 0x3b1a4d3c3291e92) (w 0x101c3298a97023a 0x269c75283291eae 0x29043578a9499b3 0xbdc197811d021a))))) (q (q (q (q (w 0x134454c8cd905f2 0x73c752852d0a72 0xca40cc89a7038a 0x18f472f8896934f) (w 0xca47a489a7152b 0x2a645b78a4a99b3 0x2a541998f0319ee 0x14e426889090112)) (q (w 0x7140e7852d0f5a 0xca44d3881d19b2 0x16546cf43298332 0x18f444f452d8cae) (w 0x11fc1e384be934f 0x1f121e3c6530ca2 0x10e448b4a4b8c7a 0x38dc4064a9592ce))) (q (q (w 0x38de70a87ce99b3 0x329e5648ca70f89 0xc2656483090f91 0x3f607c80fd0f7d) (w 0x3bc432b84811d75 0xc2c6614ac98b12 0x39a604c81949987 0x8141404ea581f6)) (q (w 0x4c7734f498542 0x3e4c1674ee783f6 0x5c61aa814902e2 0x9540c585cf00f9) (w 0x19d4167801101da 0x37c0954f5b9f26 0x290c31482cf01b2 0x368a7aec0450ca6)))) (q (q (q (w 0xca47b0c4991486 0x188c63f4f698cee 0x3d767ae87a49ed7 0x344e7c98d131b5d) (w 0x3e4a7aecf351eb9 0x18e42a188d709d2 0x21c647897b0e76 0x6641aa81c30f42)) (q (w 0x23bc2788b309edb 0x232c7b687ef11df 0x2cc60cc88111116 0x2cbc11c84e90e95) (w 0x5c41988f930f3a 0x23c0cc83550386 0x13c409c8b8682e3 0x20340b8874b8fd6))) (q (q (w 0x2cc431e8da31a9a 0x23c29c81991ed2 0x5c667b86770652 0xe8c095800f1441) (w 0x4ae32b8599046a 0x3c1c189890849 0x173c2d5812b18b2 0x5b431482551dce)) (q (w 0x291c51c86750ce6 0x70c742832f065a 0x4c0ac412b86aa 0xe14640416d802e) (w 0x1d2c40649898b62 0x3d8431e8d4d112e 0x14e40cc81710256 0x3b9a095c6770652))))))) (q (q (q (q (q (q (w 0x30d4198855d1742 0x2a5c33b8c1f029a 0x1d2e16381719532 0x19dc19483550256) (w 0x195c11781fa9663 0xcb4523811d03d2 0x2cc417c82f717ae 0x2a6433b832906aa)) (q (w 0x4e41d34b318256 0x24d4640c4f1170f 0x66431c89431006 0x4ac1638b310a72) (w 0x396c09582c71bce 0x4ae0958a971532 0x3122598c2e904e9 0x182456a8de78456))) (q (q (w 0x29ac77886571652 0x111c491867718ce 0x111c564892298cf 0x2ed45584c6798ce) (w 0xd540fb87230cea 0x247c0e187a918ce 0x3cc45564ab191c6 0x2bec0c882eb1302)) (q (w 0xd3409c891b09e2 0xa447514aad8fee 0x224c633cac91246 0x664494834d155a) (w 0x1fdc27888c91032 0x396e29c89191236 0x234084867f0d31 0x1ac433781910126)))) (q (q (q (w 0x150c502874508ae 0x44c148875b0932 0x2494171813909e2 0x14e448c88190fee) (w 0xb1c0cc88e1108e 0x248c2018fb088af 0x396c7cd84570eb7 0x23240478ab103b6)) (q (w 0x9ba22bc12b1236 0xecc356857d0d9a 0x52411c81e90326 0xcbc1968a470262) (w 0x248c5358bc7066a 0x1ea41478087088e 0x238c0cc86770386 0x14e448c84ef1032))) (q (q (w 0x232448d8199155a 0x9be40c85391232 0x47432b822f1091 0x9bc44982f905ee) (w 0x115c095808f1252 0x184c771847684df 0x1ddc1ec86231486 0x27e21ecc8930a72)) (q (w 0xbdc5eb811d1ad6 0x9bc1ec8a9905f2 0x4ae095891f08ae 0xc44186834903e9) (w 0x1284477426f86d2 0x115e09589ce87b3 0x28164b285cb12bd 0x2ac63da85cb0f65))))) (q (q (q (q (w 0x115e095840708ad 0x35ae09585391401 0x9542d4829b07fd 0xcb452386750292) (w 0x16a67428355065e 0x6644148c811009 0x2cce2788b329cb7 0x35ac2d486351cb5)) (q (w 0xca4095853908ae 0x115e0958a350cee 0x50c25384ab1445 0x25ec3a081930a86) (w 0x1bc437b810301fe 0x16a604385c11e5a 0xcb204ac2c70129 0x192c19a86c90d7a))) (q (q (w 0x1d142a1809513f6 0x13bc14780870dc6 0xd344fd45c19252 0x1ea40e187f70c97) (w 0x24a427789d10b82 0x1af649388c90332 0x27e2364c12b13a1 0x291c0a489fb99e6)) (q (w 0x18cc49282c7065e 0x249c48f81db06aa 0x14e448c88190d7a 0x23c09584571236) (w 0x1c46ff46bd8d92 0x1bc419a816b06d2 0x25ec523809d0d42 0x42c0c889f90d52)))) (q (q (q (w 0x66407a811b021a 0x70c3fb813909e2 0xbe440c85391232 0x1af43198925058e) (w 0x246c46489270d92 0xcba038c12b08ae 0x14641aa81511eb6 0x3e4a095c1db198e)) (q (w 0x1be45178369066a 0x17cc21c877111be 0x19445218581097a 0xa4431185bb0ad6) (w 0x19442ca89a708af 0x15ac0cc86230f4a 0x4412a8cea8d7b 0x39c27246c9859e))) (q (q (w 0x19b42ea82cf081a 0x341a167c6c9064e 0x3164336c00f0706 0x157416785d11eba) (w 0xca404781c30d7a 0x237a167c56b0cee 0x3c00a80191ace 0x172c2e78f5d18b2)) (q (w 0x14ec0e1856b059e 0x3162167c6770652 0x2a3435ec60f0712 0x2eac26785151eba) (w 0x70c1678da30c46 0x19dc194853b0256 0x3d4c745412b80e2 0xcb2364ca57059f)))))) (q (q (q (q (q (w 0x1b246d148419082 0x4ae09586770652 0x1b2633a84d1065d 0x1b6631186d91755) (w 0x19dc2ca82af0bf1 0x2a364a88f129447 0x359e7758a231221 0x19dc7458ee70b65)) (q (w 0x33dc0958a248b67 0xa3c0458ac48257 0x37fe5ab8a229ad7 0x139403685ab04a9) (w 0x19cc19786750efa 0x331c28c835502a2 0x396e21c89648efb 0x304a095c12b139d))) (q (q (w 0x2bbc272806d0b56 0x5443398f930cea 0x304e663851906aa 0x115c663c6391225) (w 0x1e944204e858332 0x24446ff85cb1d47 0x23c54b88df1d0a 0x10e467987429d0b)) (q (w 0x3b8e54c8a9702aa 0x36cc28a8aef09c9 0x1d0c128806d0baa 0xb1c3d28b6f0872) (w 0x2a5c7718331065e 0x15745b24aef9532 0x172c42082c70f4a 0x2a5c33b8e8515de)))) (q (q (q (w 0xbf41178eb29d0b 0x19a43298651023a 0x1e92742ca971d0a 0x31641d186570b32) (w 0x5460f4eb3952e 0x1b2428a84851d66 0x2a6433a86711b5e 0x1b261f785b48ce3)) (q (w 0x1bd4345863f198d 0x18fe6b3829106d2 0x5541938bd70e85 0x1b2633b86c89acf) (w 0x359c34e82c71e29 0x359e54c88250132 0x4c6d7c1e705ed 0x1e940fd8eb3801a))) (q (q (w 0x18fc21c8d671446 0x6647428671066a 0x18fe0478a99152e 0x34ea742ca9719e5) (w 0x231454b8d771bfe 0x291a31fc63f118e 0x2a6474288511cbe 0x250414882409a77)) (q (w 0x34ec19a8f031bfe 0x207446689090132 0x2a5c0cc863f11d6 0x4ac54c8c1303b6) (w 0x19dc194808f0a76 0x2d5c2fc463f80e2 0xe842958a1c9a77 0x1c429d452b873e))))) (q (q (q (q (w 0x18b41ca80ea9dc7 0xbf416387a51d6a 0x18d43b34f1385f2 0x19cc789810d0ecf) (w 0x28e454c84d102aa 0x3c4c203832e9e27 0xc9c5eb87669e27 0x8ac05e476782aa)) (q (w 0x3d6e7758845017b 0x35ca7aec0990d39 0x3d6c7ae8721017a 0x3ac417c83330236) (w 0x2a640cc82c7187a 0x23c789876707fe 0x1c454c86770652 0xca431f877d03b6))) (q (q (w 0x2f60958ee30cee 0xeba095c93d1d8d 0x356a31fc33104a2 0x2bec0c947678522) (w 0x259c27789329dc7 0x1eec27787aa9e27 0x2f4038827c9eb7 0x3da61a68afa9ec3)) (q (w 0x20aa7b6c48901b1 0xbc413a4df39be6 0x259a7b8c6f1132a 0x24ca7b9c801069a) (w 0xcca7bbc8010272 0x3dfe3d28f7d9dce 0x1ac455282e704e9 0xb9e14786f90da2)))) (q (q (q (w 0x195a7c3c7a515a1 0x3e8c65142bf857e 0x1fdc49482bf0932 0x246c15fc8c9120a) (w 0x2f40388f610386 0xc1c2d44f91811e 0x40c2178aba8b53 0x64c0ca8133026a)) (q (w 0x1bc425384ab12f6 0x1fdc04c8b491302 0x24a440c89271452 0x211c46489051126) (w 0x70c52688e1123a 0x1c40cc8f9104fa 0x3c0a4c0c08f017a 0x28a6475893d16ae))) (q (q (w 0x21224dbc9b70de1 0x3e2c48f88e31bfe 0x33b25abc905149b 0x5b419946378c6e) (w 0x2cc44de416d9dce 0x2d5c48d4b318522 0x26de4db836a9f23 0x140e28184ff0e0d)) (q (w 0x3e444e84f998866 0x2f403889811ec2 0x2dec43d8ca29303 0x232449484391246) (w 0x241452681c30fee 0x3d8405e80711236 0x1d144d782fc90f7 0x55404a869c935f))))))))) (q (q (q (q (q (q (q (q (w 0x21245b78a9913f2 0x23c40c80990332 0x1c448289270a76 0x1c643d80bd1302) (w 0x24e205ec6b119d9 0xbf2325c7f90c96 0x21ee33b82af1526 0x260619e81071721)) (q (w 0x22c444a87ab1272 0x252c47a81f2949b 0x7ce45d8b0112ce 0x225c3d689811165) (w 0x5141d34981928e 0x3d8631e88889527 0x3d8454984ef1455 0x66452689811457))) (q (q (w 0x293629c8071011e 0x22727c8c5391a99 0x1e741fe828f1e2e 0x3e447b0863d1b46) (w 0x6647cec021011e 0x37940388021149a 0x2f1a526c0710042 0x23043f688bb069a)) (q (w 0x13c431e87ea978f 0x14e47b08d4d1526 0x37947d0c02119ee 0x840cc8a4d0386) (w 0x17fc29d4a4d80e2 0x32aa4c0c0211302 0x32ae0108cf70c7a 0x32aa6f2c5ff19ed)))) (q (q (q (w 0x2292655c071149a 0x34a631e880d1a52 0x258a7d1cb5112b5 0x2af67d183fd157a) (w 0xa446eacdd51049 0x18e41218abc9f47 0xda414282910642 0x1aa44bd8a090de2)) (q (w 0x26419d81370326 0x18f4448880d0fd6 0x23c0cc8d291ec2 0x29346558cf70386) (w 0x3cb2526c0710042 0x2af649b87ab060e 0x32ae0a284f1074d 0x273a7b0c9cf0041))) (q (q (w 0x28940388021149a 0xd1c10f8b2c949b 0x2e4479681951522 0x2d4a596c087051e) (w 0x13bc59680f5135e 0x31fa4d7c087051e 0x3bdc08e84b518d2 0x26bc46086231486)) (q (w 0x22c44078639117a 0x20d401081990a72 0x1e7c6c5879f1152 0x26be0388a4d011e) (w 0x2e1a596cb870fd9 0x14e44588c699b32 0x362e3f680210332 0x1b3c3468c8516e5))))) (q (q (q (q (w 0x126c24f809904ea 0xa442c488ba96e7 0x290c70d81fd16e6 0x20d404784990cae) (w 0x150a5b9c8b51152 0x1a343a08c851f32 0xd2410f8a329b33 0xda41b58275068a)) (q (w 0x2f1a7ccc6cf0dee 0x1fb446085050872 0x3e6414888ba978f 0x2dcc3118d991de2) (w 0x26431c88bd178e 0x1fb44078d8b115a 0x22a445a89af0386 0x23c0cc8113106a))) (q (q (w 0x190417180710042 0xe0c62c49af949a 0x2f1e4b0899318a2 0x19dc3da8ab117a1) (w 0x2f467ad8a929563 0x1eaa628c087162e 0x156c5e34bd197a2 0x25ac0f98a65177a)) (q (w 0x3c5c4b08639088e 0xa3c120833d1272 0x19040478c5117a2 0x3cca0f9c539152e) (w 0x299665883351f26 0x194c2c9859514d9 0x164e54b86770cae 0x2bfc31c86a30f6d)))) (q (q (q (w 0x2c5c54984e914ca 0x1a8e0478199010e 0x36d425a838918fd 0x299654b8a430c46) (w 0x111c33a85cb12c5 0x1edc5498f1b09d2 0xcd431c8a65126a 0x90c5584a6d8482)) (q (w 0x1aa415e8a090646 0x4740a289c905f2 0x25c414785930f56 0x1a8c536828515fe) (w 0x23c0cc81db03e6 0x26bc52680710042 0x27145ac46a38a72 0x14c4b8cafb057a))) (q (q (w 0x212c47287f91272 0x2a7453e8a93125a 0x1b842858b5894db 0xcec1b486f112f6) (w 0x24ca5e3c1371563 0x23c142829116a2 0x14e43fc8bc70a72 0xcd47c98ea0978f)) (q (w 0x2d444004d8b9962 0x13c46c582850522 0x2f1e5e38a9309d2 0x14e435181c314da) (w 0x1c4010808f0332 0x392a351c9af149a 0x34dc0cc8241067a 0xa145a88afe9b17)))))) (q (q (q (q (q (w 0x2d4c5ac4d8b9b16 0x1fd44bd87410a0a 0x26437886f7122e 0x392e53e824106d2) (w 0x1fd4488850518ed 0x3b8a750c677122e 0x20044b38d470a0a 0x2641428a7d16a2)) (q (w 0x392e72582911d42 0x23c0cc8d8b0386 0xcd47c98f469b17 0x3a8669b82410c72) (w 0x47417c8ec50bf9 0x3a841428aff0b26 0x66433b81db0a32 0x362c047853b152e))) (q (q (w 0x8452689af0d46 0x3514558459380e2 0x145435e4ab18fea 0x3e4c5218623099e) (w 0x90431c833514fe 0x1af654b8ab10132 0xa1404c8b511221 0x156c52b4ab18522)) (q (w 0x90c15e896312b6 0x2824190831f0c72 0x351c19d81930d52 0x2ac40478b511002) (w 0x1af635e82850522 0x14ec6c585930386 0x8404781990d46 0x164e4d78a4d00e2)))) (q (q (q (w 0x11744128af71045 0x37cc31c882718ee 0x207c40986771056 0x111c6ea46a38a72) (w 0x290c4134ab18f2a 0x1f945ff84990c72 0x1a8c7d18ab10386 0x1a8e0cc85391036)) (q (w 0x2b1431c82431db9 0x6644158d37067a 0x2ac414787949563 0x10e463b88249563) (w 0x1f9440b882b0a0a 0x66433b8ab10386 0x241c09d87f49563 0x205c21c8dd497ff))) (q (q (w 0x26bc2c986a31562 0x164e0388021011e 0xa141488b511281 0xcf44d7ccb10d47) (w 0x14e44958199128e 0xcd453289429563 0x76c1478cb10c72 0x362e49581990f5a)) (q (w 0xa444a08a290bf5 0x1fec19d8cb1050a 0x24ac5588d8b0386 0x23c0cc86770a72) (w 0x164c4598a4d0042 0xb4c5194a2980e2 0x2824378831f06ce 0x4dc0c986a912f6))))) (q (q (q (q (w 0xa2c3d681c30ff6 0xcf41208287051e 0x24ec17181990226 0x36d44a14ab1909e) (w 0xa3c1208639066a 0x2a5c0cc87ad03b6 0x1a8c12041db91d6 0x76c0e187fb0676)) (q (w 0x242404c8ab1128e 0x8404781991452 0x164c4598a4d0c82 0x76e2c9881d00e2) (w 0x28ea2c9c2330565 0x268a514c1db00e2 0x2a942a1831109d6 0x1bc439d84450882))) (q (q (w 0x1eec25089c912f6 0x255c432896d1272 0xcf419b83391202 0x32cc2508b2090cb) (w 0x24b442588e51272 0x272c0c989370f56 0x1bc437b897b0e82 0x21944f88369020a)) (q (w 0x21965e88c51051e 0x369c549864b126d 0x192e0cc88650386 0x26e2432c20d1c35) (w 0x25ec7a549578c6a 0xda431a86f10f72 0x1ee478b8a049347 0xcd44ab86750c6a)))) (q (q (q (w 0x280454984e91346 0x255c14789ba92af 0x268e31a880492af 0x280454989b989e2) (w 0x28a432589570386 0x1c4010808f0332 0x76c51a853903b6 0x3d44cc85428c97)) (q (w 0x7f434482fd0a06 0x9d41a283490622 0x3692514c36906d6 0x76c32580210c6a) (w 0xcec4d14ab180e2 0x64c09b89a297a3 0x31461b486f112f6 0x3144659c099151d))) (q (q (w 0xcfc4874c5197a2 0x2a14169831e9b17 0x25ec50486f106ce 0x201409b81930d52) (w 0x362e6c589109bab 0x2f4465986351ba9 0x70c62882870516 0x6640898a3b1562)) (q (w 0xb8c0388021011e 0x28d432581db149a 0x76c51e464b83b6 0x4745de41db8c96) (w 0x107c2bf464b85f2 0x8e40fe855b195a 0x234c1398275149e 0x1b34043867713a6))))))) (q (q (q (q (q (q (w 0x14e44658f4b0d5a 0x31645de441f8332 0x8e412188d313b6 0x2c0432582bd0646) (w 0x3d2c3548a09083e 0x23440cc86770f42 0x14e44658145118a 0x192e02988da883f)) (q (w 0x107c0e18cab0fdd 0x107e0cc85391196 0x47415e8a430c95 0x235c0fe82fd05ee) (w 0x20e4467863904ea 0x64c35686cd1186 0x2352325c199026e 0x192c142843916a2))) (q (q (w 0x356c6c081c30fde 0x84047841f118e 0x76c45388cd149a 0x76c010864700e2) (w 0x1c60ed881100e2 0x7b20edc28516a1 0xb1c758829b148e 0x192e44c8a32883f)) (q (w 0x87c12e82db05d2 0x9cc552836903be 0x25ec36686f104ea 0xa3c32081ad0d5a) (w 0x41c44a4839810e 0x2c8445248cf9232 0x368c247874114ca 0xcc411c82730d9e)))) (q (q (q (w 0x1a1c44c8131051e 0x233c08280cb0286 0x41c44688310326 0x6b40898839032a) (w 0x2ebc4524143810e 0x41c0a18355184a 0x44c41c8195119e 0x26da0a1c087035a)) (q (w 0x3e7a4edc1ad05d6 0xcd41aa8929088e 0x224c173878d13b6 0x20e40ca828f0286) (w 0x50e0d680870226 0x50c41cce590f51 0x107c7664143811e 0x9024edc9191532))) (q (q (w 0x21c1478a4d835a 0x29ae5358b949563 0x2c8627784470a86 0x19d45da85a31245) (w 0x7dc59089290e46 0x107c4ed817111c6 0x1b8c3a28ab1066a 0x2a5c54c81ad010e)) (q (w 0x1edc74180128b47 0x1ea474286390036 0x50c54c8a970b46 0x50e29c808f00e2) (w 0x6b444a88cf1579 0x2b0427788748b47 0x6b433b8a990c62 0x107c1ff46319402))))) (q (q (q (q (w 0x274431883551532 0x2a6420f4631811e 0x17043198355124a 0x6b43188919124e) (w 0x1ea22e0c08f13a2 0x50c2e086319376 0xcd40b841438a72 0x6b434e8ab1058e)) (q (w 0x2a3c0478151120a 0x241469b87a70bfe 0x50e04781430a76 0x1bc43f5897b19d9) (w 0x6b47968aa5020e 0x126c2a145c1810e 0x110422285030e0a 0xd24181868903ea))) (q (q (w 0x3cb43a28875868a 0x225446782e71722 0x24b442588e50ff2 0x33b2173c087035a) (w 0x1fac4edcf990d1a 0x18f40d688991062 0x44c147808705ce 0x14e43208143011e)) (q (w 0x3e6c49442e79cb2 0x25ec3788369069a 0x1fdc147808719da 0x14e417387a91232) (w 0xb9e0a181ad011e 0x2e44796873b10e9 0x2244647810712f6 0x242c69b87a70fea)))) (q (q (q (w 0x6b448288dd1086 0x1fac2788a3090eb 0x23bc3448b1e9403 0x254c43088050692) (w 0xc0c1808b9111fa 0x6b42e08107060e 0x1fdc27885a88607 0x238448e8847124e)) (q (w 0x1e4a181c1ad0606 0xc0c3d487b907b2 0x14e417385a31402 0x50c0d6808f10ea) (w 0x1114113803c85cf 0x41433f80b50d26 0x26dc0998163026a 0x1a3419a8193032a))) (q (q (w 0xf67cc8ab10d2e 0x24b442588e50ff2 0x14e417181ad0226 0x19040478087051e) (w 0x200c4a789da816b 0xcd420f863910ba 0xb8c08980b51562 0x23c043828f0a72)) (q (w 0x2d654c8641035a 0x211c48c89db0fed 0x44c32080b5123a 0x21c147853905c6) (w 0x28a205ac1ad011e 0x1ab44bd86cd0de2 0x12842228503190a 0x1fe449b8133851a)))))) (q (q (q (q (q (w 0x6b4496884b11ca 0x4d60478087051e 0x12844a988611f31 0x13c467685430d1a) (w 0xb8c08981351346 0x1b8c3a2828f0a72 0x4d60d6808f010e 0x1bc4382826f1549)) (q (w 0x25ec25584a70882 0x1fdc2788ced0a86 0x24744238919124e 0x1d1405a813511c2) (w 0x23c14780870dc6 0x3d0205ac539035a 0x4d63118a4308ee 0x1ea43d58c810f25))) (q (q (w 0x2d60d68539016a 0xb8c08986410079 0x242c42188dd120a 0xf60d6808f051e) (w 0x1d1401e81331229 0x1fd4260828f0dc6 0x210c4858d370f4e 0x2d429d890511ba)) (q (w 0x6b4047814305ce 0xe241c18576807b 0xb6c10f8314816b 0x50e22a84968267) (w 0x110c21f87250756 0x58e27785430e76 0x127c24d843f146d 0x19ec343870d02c6)))) (q (q (q (w 0x226427783a7027e 0x234049888d1062 0xff46d94163811e 0x22941aa82278c46) (w 0x3e440d685ef02c6 0x3bd20b1cda30c7a 0x19dc724826f9d16 0x30947c988a485cf)) (q (w 0x227a181c4e909de 0xe9c0c782e702c6 0x3e4431e8da30606 0x4cc4f84163835a) (w 0x112c14889bd1522 0x1c1435c86df0e3e 0x126c24684c707f6 0x1bc439d8543093e))) (q (q (w 0x654354897b14be 0xda20c7c63d035a 0xa444de82750266 0x4cc173889e8267) (w 0x1d1436f86f90da2 0x63c0828b531972 0x223418183a702c6 0x18f46d188991062)) (q (w 0x6b404781131f22 0x2ea099c6410166 0x1145cf8c5900f2 0x63e471884902c7) (w 0x2cc2173c081123e 0x25ec37886ad0d9a 0x26dc19a8ede860f 0xc1c0ca82f105d6))))) (q (q (q (q (w 0x224c173875b0522 0x4ce0d6808f0266 0xb9e52184b51a25 0xc1e1488a49066a) (w 0x35343f58303170d 0x6b4181c63d1b46 0x1c401e81330a72 0x13c4626830687b3)) (q (w 0x3e1431189190fee 0x2ab449487770c46 0x4cc1ec89191126 0xf40d6808f00e2) (w 0x3baa099c9d10a72 0xc1e48688df1bfe 0x24141ecc63d1121 0x7b414d41338266))) (q (q (w 0x2e21fdc2c71d62 0x1d4222c0450456 0x30f414d83fb1d16 0x357a225ca99058e) (w 0x18e460f801502c6 0x112c0b1ca971532 0x63c29c80810897 0x27e20c7ca970102)) (q (w 0x5341fd8c1f1d0a 0x58a1fdca990a72 0xb1c54c8c1f013a 0x10420b1c1ad0d3a) (w 0x248c148866f0e8a 0x246449484ef1592 0x63c1fd869d02c6 0x58e29c81ad011e)))) (q (q (q (w 0x2a640a6817113f1 0x39243d2418f86aa 0xd540b843fb8cee 0x2741fd8f3a82e3) (w 0xcbc0b889f900ea 0xd545328e85031e 0x2a5c54c853902c6 0x30cc1d3893882c7)) (q (w 0x14e40988da7035a 0x24d45c3880282e3 0x5c44df818f8c72 0x4cc0b18da7035a) (w 0x5c629c8071007a 0x64407a8c6705f1 0x24a409c8f69069a 0x369c0b889190fee))) (q (q (w 0x58c29c81ad011e 0x5c6038803d0266 0x200a0c7c539031d 0x63c31c893509e2) (w 0x4a0c7c539035a 0x2ccc24c83fb973e 0x3d644fc8ec701ea 0x4d40c789190fee)) (q (w 0x2a6454b816302e2 0x4cc01e81ad00e2 0x5342c141638a72 0x63e1ff83e882e3) (w 0xb1c17c810b1ea1 0x1d404e80ba8823 0x14e420883fe88ab 0x104629c841107d2)))))))) (q (q (q (q (q (w 0x129e004800b02b1 0x58e09981630821 0x104642486351cd9 0x4b4092848301b1) (w 0xfc0868bd701b3 0x15de4d187f68957 0x11120b6c7a502d9 0x30f41998ee700ca)) (q (w 0x30a222c075058e 0x168e32885838466 0x2ca43178489025d 0x111477580450b46) (w 0x2434742884500ea 0x24145478a9902a2 0xcbc1628c128b47 0x5442d183550efa))) (q (q (w 0x5540a988448b47 0x2b441638cc68b53 0x115c36c45c1920a 0xc1c4888cc7058e) (w 0x168c25585a90b82 0xf4099853b120a 0x58c038808f035a 0xf60b18905151e)) (q (w 0x36f2099c43b0035 0xf420b853b0bfe 0xc1e31e883282c7 0x115e54b81511efd) (w 0x192a2d1c6771c8d 0x26dc56282db0696 0x20c40d683310472 0x64c02b81468b83)))) (q (q (q (w 0x4040a3c6f112f6 0x19042d185c08bff 0x4142ff45c1914a 0x6b456289f106d2) (w 0x170419a85a30bff 0x86c31e8831111a 0x26418b811308ae 0x115e0a881610982)) (q (w 0x1b3c34682eb0329 0x2640d689b704e6 0xa446ee89228b47 0x168a2e0c677050a) (w 0x168e04783310472 0x27c41b480ff028d 0x742d18335158a 0x23c04c8317035a))) (q (q (w 0x14407689f88b47 0x65407a82c1024a 0xd2c36786830d1a 0x8e41808ac504e6) (w 0x23840d68331136e 0x51a160c847123a 0x27c41b480ff0206 0x168c1608335158a)) (q (w 0x212410d80450b82 0x238442388931252 0x26418b81ad08ae 0x5440b084c1011e) (w 0x51e31e8cc48207 0x146460980ed19bd 0x58c4e884170206 0xf420b853b00e2))))) (q (q (q (q (w 0x1e5c610801a8207 0x10ec06581050f46 0x1b6c3468193032a 0x9cc16d83150d9e) (w 0x2640d689b7158a 0xa1458d42c185c6 0x1d2c7ae43018582 0x115e0d6808f02a2)) (q (w 0x1e5c3da8b7f0bfd 0x2ac421c87a50f46 0xc5c33b8457066a 0x346c0b084c10132) (w 0x23c0a88f5d0c82 0x1e9222bcdbd035a 0x170632085a39a36 0x1a340ca80f51d8d))) (q (q (w 0x2640d682730d9e 0x16545b045ff9a36 0xa4455387431b9a 0xcc411c85ff050a) (w 0x3d741638a990c82 0x29322ffc045035a 0x37743a1464b8132 0x1d4061466f8cee)) (q (w 0x10e432582850cde 0x346c6798a99066a 0x17042ff80450c82 0x3d74609845719e6) (w 0x6b43208d1b1532 0x115e0a8808f082e 0x23c0d684071eb9 0x3d72337c1510bff)))) (w 0x249c04ac1ad012a 0x54408184570cde 0x105c29d808f00e2 0x103807a)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,36271648783038509220282407),(3,14794586003383372562438),(6,15302197383),(9,15302197387),(11,15302197395),(13,657604719695413264),(16,12886425686),(18,123151074205729),(19,60452784991338113027678348),(28,3122240455364105195389349438561857214248787978),(29,2028404386284037923464322595741730),(30,37222907334744757551620189125528264735),(36,7822338328240803946633),(39,12765709902292852490266),(41,20771215915279992755492794126762762269),(42,12483739734),(45,999846400638591007),(56,8265145753303577272473),(63,130302598029450),(71,1425454),(74,31074416463751982469810242885182152735),(77,2535541388330389455694742132350993),(86,113261375783055),(87,71939794188743398680805580),(90,15973810371),(94,15975290212992829071374),(99,106114684526737),(105,18136064199188913963876366),(107,8117414157133615882380),(108,6604655040100574609544),(116,66801195268999683409158331),(117,873791246241448070),(124,100065758928919),(126,819738700904062999),(129,37222907334744757551638234311638392863),(138,128108339847346),(149,123157584461920),(153,5387097863744826122319),(154,76473745663668571426185362),(158,106113610686550),(160,8966189605740598313094),(161,3813563557017258452111071658619218261641871366),(163,12215189591),(171,309519165923766794971811274812),(173,119859250954395),(174,107214867234971),(177,304930056886229056281499244034546859515935),(182,1026940574358634652),(183,12281339943),(184,842259452384034902),(199,2031858),(237,136905372721201),(238,80273610948643),(242,23757471843),(243,873790146729820294),(244,873792345753075846),(245,873796743799586950),(246,124804368777350),(248,155186539079191546771280519075977541050402),(249,12656163630985572107646756085702798343955447907222981603229727),(250,14905419600110310195234),(251,16711753881),(253,1597608),(255,47283362340893),(256,14898962518),(257,1324087979945549830),(259,8781442908838773792903),(268,819750800968704134),(275,9335174031211018813622),(288,453105701636843405805099409422),(292,10994736881380184383498),(297,102266259726474),(298,128654538793098),(299,128655344099466),(300,1053944579064422538),(306,25942769225122153478127861994331950864809295323162),(311,9187564047071651938472),(318,123159127916630),(324,14020088509750865256508),(326,7140022266146067064092308141244433),(333,1094498968896159890),(346,16711491673),(351,623997043033026004480491700271),(352,77348105860188821694939703152506769974039250473395202379844149272),(353,11289920813158069854226),(358,102266796662930),(359,139104933011683),(360,133053390676114),(368,517249969341432039186687935647780430217282),(371,626472924476799975763840565401),(377,139104664576182),(384,56319520744774493176042981365099566165021081009547285937303281675343176654872),(385,5050859789690391745804339805159455),(387,819735405792378967),(388,1116998270905163831),(396,75264044999740252650471581),(404,623993719151244479538979348567),(415,139104396075184),(416,85767678861345),(456,14794739153262386675778),(467,29319845736439717038383130),(469,1468216364308684806),(471,9335169527061636006076),(474,113263121064070),(476,1914073277308387342),(483,1121530462668038296),(492,113261912186958),(493,12175328513094859710474),(494,12175328519691929477130),(500,16644980822),(504,981897982156300426),(505,1053955576194228362),(506,1053962173263995018),(507,1053962173398212746),(509,136904500248715),(510,1139547611231772854),(511,16644980823),(512,32340979549718945017839630),(513,132503030603862),(514,1085498365570318473),(515,1116995524207468631),(517,9298276025712023183453),(520,2031784),(524,19647258430245742634549270),(527,8966099507908252721298),(530,113813011087502),(531,9150422813659485626426),(534,71939277553795349765021835),(546,40379925224401341172954644927541813387),(548,71938244450550581296488618),(549,41376643397143991560928260199946502231),(554,7637672708777528352904),(556,282280555275775397087943393298),(558,16309379102),(560,119860996235410),(561,133055135768722),(562,133055538421906),(566,73449401725068866288173190),(568,1080963971429089297),(571,119861331779730),(581,73752592536779443454320793),(595,119857237680263),(597,6752228992690250981511),(601,8412728726838417309849),(610,7343049349592778218679346689310730),(617,76473561128674390548431036),(618,1121530463943221474),(621,10552361790336296804366),(623,589326562200383418984390279307),(641,123314123386407213708361757),(643,2028478672963555933725056765018140),(645,11585379470010715684887),(648,1139544312226996437),(658,116010960470195),(660,41875225666782005104206695762565955729),(661,1139536614840287388),(662,9187451439487908970593),(663,1094477526070509718),(664,1094477526070542490),(684,1085486271345270920),(686,16242262243),(699,16644276252),(705,8596943934656338821256),(706,2271899778577775247328590166507564),(707,1621361843598065704),(709,623988277804297944960393756812),(713,1049444278173286544),(715,596759038434490535833037570217),(717,1117024664621220008),(721,12013863032),(724,8080601748622762098766),(726,131406874632330),(729,1062978719978348712),(731,1071985919098724522),(735,66801121247810366739685512),(736,16711573672),(738,71032583247640519492722845),(739,13429788191944845393964),(740,616563056637872164009267445920),(745,138554573168874),(746,131957302051020),(747,9298280541963685757149),(748,138554573168844),(760,68917073743771113484451993),(767,41209861133066923256023785687315128351),(769,8458542304514273450104985848602655),(780,86441553765684210439553055),(782,7969817686545534189703),(783,132506721837142),(784,13724918087124272185396),(789,1139547061408858300),(790,136355885498580),(791,138554908754132),(792,16644177936),(795,264946977058585738679398146062),(799,626472622208523625060424171659),(803,136352327458880),(804,453120210480749292626196684832),(805,453115373744453165981024772127),(812,1121520015226888345),(822,1071980969215836334),(824,42041886271064377984182150307161251927),(829,14351864145614343323654),(830,1013431976714248337),(831,14499438098204019736582),(832,14206428078128464511811598),(833,14315123789751604543522),(834,14942159955973048975366),(835,15089733908562725388294),(836,15089887040847405711394),(837,3481969),(838,3514655),(839,3547451),(840,10551929440373620023313),(845,3449113),(846,463044889616714062520901689358),(848,3416349),(849,75263897416711185828814895),(850,3547421),(851,3023135),(855,16711876775),(856,3547423),(857,14499591230488700059682),(858,14647165183078376472610),(859,14794739135668052885538),(861,1801505829296980022),(862,12706380444869761836090656967991481860018781644032566075064351),(863,3186983),(867,11031603362225638146114),(868,8707921671313585160331),(870,3481903),(872,3547439),(873,282280554095039643588122443794),(875,36272091640008663909163026),(880,3383611),(884,309519165923766777377276010522),(887,80273610948675),(892,3547457),(893,122406174417886809864421391),(894,74962256325243357290086542),(895,14647165200672710262850),(896,3318087),(897,111234457600773036735569960),(898,14942313105852063088706),(899,15052993570294320398402),(901,8855306445777454497936),(903,11585037196439035723823),(905,80273610948709),(907,52174511276858908223245567086349860904),(909,3481935),(910,3514703),(912,80273610948638),(913,9335079443521531822237),(914,3383639),(915,3449175),(918,12802603372845937917984),(919,2842911),(921,3514715),(923,1071984269831102639),(924,1089951383434608754),(928,3514721),(929,1080944184179867760),(931,702641815480746012),(934,123154966519841),(938,626471715551038917278355177638),(939,2973999),(946,1089973376687399081),(947,7600923311622486089743),(949,100065759379479),(950,13355924648406880313355),(951,125356071018663),(954,297140974714950986839901093940),(955,1982519),(956,1053922586415644778),(957,8781654582419776725127),(959,1085491219147604103),(960,26296350451642499535708185),(961,119860996235443),(963,3416445),(964,1292566082363998234),(967,3383659),(972,11585118278274758623261),(973,8966117539901095518355),(978,15302287528),(992,11275534360),(993,1445724207648178236),(1011,113257281667089),(1012,136904365957321),(1028,11806208973589243494429),(1029,1071980970021150855),(1046,9187564045425471922370),(1047,12953550881),(1049,819735405792378934),(1051,837749804301860922),(1052,12214992912),(1053,864771402066083904),(1055,8781582520427289559175),(1056,1053945679448522926),(1058,927821796849270862),(1060,1376342),(1062,981864992377716826),(1064,1008886590141939808),(1065,8633918497494601515146),(1066,1053958323832209555),(1067,104576695564619044209549341),(1069,1562766664964194318),(1071,626471110534659224960098320523),(1073,136904835891339),(1074,133053390708905),(1075,16912810108),(1077,133605830336563),(1080,1071984268556034183),(1083,1794255),(1084,27808651491857247890653210),(1085,8892335046861564067985),(1086,1139534415682314393),(1087,16712106153),(1088,10551929440923711381518),(1090,846779546028187787),(1091,626472923923402159351607599249),(1127,981884780364947479),(1188,15704850538),(1195,344406965813780907064034614569487323889695),(1207,8264925050529462878257),(1208,338951646079199678191701676521015765884957),(1209,1117005965339533409),(1210,1117015866715603057),(1211,1117024664017289336),(1212,11142049619144025038865),(1213,3383583),(1214,2629919),(1215,8781650092016033685643),(1216,2810198825072028711004842738764410084938481695),(1217,1292568831210160160),(1218,10551947470165694996502),(1219,708176663915671775896394014742),(1220,589330793994194933590863241416),(1221,1013423729169260689),(1222,19647110820264355939139598),(1223,1089951383434608727),(1224,8264979067335235330075),(1225,133606435258566),(1226,3383599),(1227,2892063),(1228,1589788262728384526),(1229,1071978770998050831),(1230,2892091),(1231,131951059804190),(1232,8228094636420488282251),(1234,1445681871819456550),(1235,131953610063959),(1236,130857723322563),(1237,1053921485226066017),(1238,34156139382775536758947882),(1239,2776747707273766043158451325010407617099726879),(1240,8781650099164000411787),(1241,1058448728514674830),(1242,2535566147130843000300927109513230),(1244,9150287675434363215959),(1245,136349106233360),(1246,11806425149669892284448),(1247,76171292618135405923106970),(1248,8855139778499468304443),(1249,100617260572819),(1250,12282380311),(1251,864770300876431424),(1252,10551947470165694996494),(1253,86441775180659589822799886),(1254,596759038582136555363808903362),(1255,16644489303),(1256,2031798),(1257,11142315338119512449038),(1258,91280762353385084899541006),(1259,1085473625283633206),(1260,8965991420966902775942),(1262,50180385215554181418736295569766285346),(1263,1121528814138826838),(1264,109962371203209),(1265,1364608281359892494),(1266,1445688469694529562),(1267,14020646961053199835196),(1268,725165861937872960),(1269,139104396075240),(1270,123709823869088),(1271,1139547611231568050),(1272,19647258394216945615552526),(1273,1013431975439237273),(1274,309521584070576447957808676896),(1275,1121520017172856985),(1276,80273610948694),(1277,8412539540465802887254),(1278,132504104542368),(1279,3121473),(1281,3383643),(1282,9335169524304802873450),(1283,76473745654672369502593229),(1284,3416379),(1285,2580767),(1286,3121499),(1287,1134987379708313724),(1288,1135013221453004956),(1289,12765583798204147130397),(1290,9335079445721964413122),(1291,1445681871819423758),(1292,122060556427459),(1293,1414228693312036890),(1294,16980418780),(1295,16913465468),(1296,100065961238662),(1297,9187564045974891733137),(1298,12886392896),(1299,1490974),(1301,623978001565495480833531969567),(1302,100617260753046),(1303,9335079443522806939842),(1305,2434136757675242939008448914014232),(1306,16644833376),(1307,14315123807345938333762),(1308,16980418748),(1309,16644522042),(1310,2031646),(1311,123709622239385),(1312,1008912432088178718),(1313,139104933011672),(1314,133606032556210),(1315,103366643826827),(1316,29319845722916825407553568),(1317,100065759387672),(1319,16241918016),(1320,133055940132951),(1321,16242180192),(1322,1135039055814991889),(1323,1139547611231699122),(1324,133606502391978),(1325,19647258394225192422604814),(1326,15973753039),(1327,3416411),(1328,133606435078322),(1329,1085463727195668523),(1331,1139547611231748312),(1332,2744607),(1333,136896714580054),(1334,2810232853475117670947556593396064135736983583),(1335,8154433764212744593544),(1336,71939277553793149130899590),(1337,2031845),(1338,990912328639307915),(1339,127556637876399),(1340,100617059385486),(1341,999912929012080779),(1342,1134992872366907451),(1343,8929061886975671803965),(1344,12953550897),(1345,15973507238),(1346,614054529363309102598229131288),(1347,783706608773414958),(1348,66196252509633430609363084),(1349,8265123215508995563547),(1350,16241721458),(1351,136353266982990),(1352,14508844000472858901004302),(1353,29319845736439718850330655),(1354,1135039061318140001),(1355,2040037),(1356,102816619372691),(1357,1085498366644265136),(1358,1135030266030686301),(1359,133605831188693),(1360,122059683381383),(1361,94905289007684416478355482),(1362,11806208971939372072977),(1363,6494024117452704669832),(1364,1634842402890383392),(1365,1080983767000817754),(1367,14056981996249688064074),(1368,55311935208486548678107153),(1369,138554371817676),(1370,8781650092012610896007),(1371,1445688469694595098),(1372,19647258443769736931311642),(1373,2028448957264014187361744988487686),(1375,2170465435547780508135207559380998),(1377,109411771653779054783848495),(1378,19647258394225192691040270),(1379,132507124957233),(1381,1135013221453136028),(1382,9150422825756194070571),(1383,1071985919098314891),(1384,9298023807094353002650),(1385,133056477839526),(1386,9187573055923932258470),(1387,9187523509178924023961),(1388,1080947483117101080),(1389,131947905138705),(1390,131951059804246),(1391,932353984919879819),(1392,136355885498585),(1393,3481963),(1394,2974011),(1395,932341341543014539),(1396,8781668105863512318086),(1397,1445673074652561422),(1398,3416427),(1399,344407132413723685182126847659751156490319),(1400,16175169737),(1401,1080949682140356636),(1402,122060489121946),(1403,20771479611373918284407259527203119136),(1404,1121524412534620214),(1405,86749614598901636551639072),(1406,8781695119764224868416),(1407,1080959577744744497),(1408,8855301942176215605295),(1409,14020088508102268911676),(1410,1080969468987310097),(1411,999912930287149198),(1412,68917073748282960992862402),(1413,7084252354570109820987),(1414,1026942225639629000),(1415,16175055055),(1416,9187505493132019597506),(1417,7084387452663326171179),(1418,8412728729038447247554),(1419,8227896424701978992655),(1420,136903694622889),(1422,131947167342609),(1425,119310837670022),(1426,133603213631638),(1427,133605831123122),(1428,138554908754137),(1429,12986944727638752886809),(1430,3772914452891313473939676049178655),(1431,6715398548333900587023),(1433,29319808829410534100279318),(1434,999919527894032538),(1435,10551929440923711389721),(1436,1094498968359362743),(1437,264946977058585753522872246294),(1438,12282150963),(1439,309504657042854804172140847118),(1440,1013431976714576017),(1441,1292566082363932698),(1442,8377184878184582828580199610146858),(1443,70730351792736862400528588),(1444,11806479192865420607517),(1445,23879015370781403396653070),(1446,13356005721448725102666),(1447,136905372844208),(1448,136905372721328),(1449,12986944727638752886807),(1450,106115489833113),(1451,626472923738849112285151764566),(1452,10551803340134145040406),(1453,5756068777307792465944),(1454,11806208971938969419793),(1455,1099011914909311159),(1457,102815746965565),(1458,1085498367248097449),(1459,106114214789265),(1460,5903665248452677296264),(1461,139101174235293),(1462,74054712901327310658183185),(1463,100616656593031),(1464,106115422724249),(1465,189339822786745221657707664887121065899145018663493661),(1466,139101174210713),(1467,8966189605742343471304),(1468,1103515514603757734),(1469,136896714555441),(1470,123159127662678),(1472,1589839395724034140),(1473,73450914385104509913620614),(1474,1013431976445812881),(1476,73450951463258936370118850),(1477,1121520017038639257),(1478,10551947485558790660121),(1479,11678318638),(1480,19647258389713345988182033),(1481,132504104698025),(1483,8302034751046783672473),(1484,10551929453568162258970),(1485,116010759110803),(1486,1925342),(1487,16711876777),(1488,1121527164267061417),(1489,2434178864865468816020628893401122),(1490,8781695138457936527554),(1491,1117024664621359281),(1492,1121529914053034197),(1493,1139547611231781084),(1494,8781713157805322133643),(1496,11584965138294637936671),(1497,1058469622188753101),(1499,1630427866926506058),(1500,1032515441575152628765896966170),(1501,12765561280205473407007),(1502,16712081624),(1503,9298276039463033012434),(1504,16175161566),(1505,136905573965977),(1506,599230082477696399194557923467),(1507,189339823199341676434692009782523747482779176971534367),(1508,2515266397298923014271456770277404),(1509,123709823869144),(1510,123709823844559),(1511,1418702609883824188),(1513,1013431975707648145),(1514,10551893412126692425745),(1515,12282380423),(1516,123709555335328),(1517,1974494),(1518,12765709898993713274909),(1519,12765561280206010277917),(1520,1818831),(1521,12281298967),(1522,1139540462862344379),(1523,9298244511517399384268),(1524,1292583126337929242),(1525,8296213655892576140887563882840074),(1526,123617277192009961460531234),(1527,1071978770997559371),(1528,4612172457219889520669),(1529,133605831098485),(1530,1441249191900184608),(1531,134156726722611),(1532,2312442300053332916468614301057042),(1533,66498742345056558871937164),(1534,132507124990121),(1535,8043708243427744768027),(1536,11806353092076122865689),(1537,14020088509751939129436),(1538,1085498367248244934),(1539,116009685147786),(1540,1085498367919333575),(1541,76171477315286115313942738),(1542,9298253519816232632522),(1543,133606502392010),(1544,12282306710),(1545,76473745555575583299313810),(1546,1071963376224436399),(1547,1085496717980950733),(1548,132504104468625),(1549,297137347420929252496962289698),(1550,5903656241253288337544),(1551,8929048374529670332503),(1553,8670960626972128403595),(1555,1292559484488859662),(1556,130857051955366),(1557,1139516821147566234),(1558,76473524203656097062863002),(1559,986391685037965469),(1560,76473450479740094625972418),(1562,1058449279075721355),(1563,8929224051753676865738),(1564,1135039063466533059),(1565,138554640253129),(1566,133603213631654),(1567,7969948290934929301640),(1568,9298244511517399384267),(1569,8412710713539151020189),(1570,1121527164266946726),(1571,1094505567106998442),(1572,8781695138456325701800),(1573,1139544862318362829),(1575,132506923630797),(1577,519991340534124161365844213847),(1578,1080963975791517750),(1579,8781695138458674774210),(1580,9187505488733100589209),(1581,136905372664009),(1582,11806479192865622130720),(1583,871584749912597875665628561425),(1584,11806479192865622065184),(1585,136905372663977),(1586,123709958062173),(1588,37222156796430535717869018873306800157),(1589,1080977172481187894),(1590,119310837670039),(1591,8458366497383650357368226083987487),(1592,1094498968963268755),(1593,133606435135689),(1594,136905573990601),(1595,616566986125964337928605229088),(1596,10551785325185745502233),(1597,1067475172176052429),(1598,1094478076094898330),(1599,1099011914909565140),(1601,262473514905463726972644950026),(1603,564567761377705758646892470426),(1604,10551947470165627813902),(1605,1058470172145868939),(1606,1071978770998051017),(1607,10551929453568162258958),(1608,282280554205729115229634494482),(1609,106115489833105),(1610,819734304602578998),(1611,75264598438093461590319316),(1612,1094477525197996179),(1613,927841588461051958),(1614,1080963972637048849),(1615,1080987069697146934),(1616,1080963972637253686),(1617,4612122915974116933661),(1618,819734303528837174),(1619,1116992773347090489),(1620,927841586380193809),(1622,1094505567106973866),(1623,14020088505352482938909),(1624,453113559839192391425502478367),(1626,114859759342597481028821024),(1627,37781330205425513064038426),(1628,122407096840658888262115334),(1629,8412728729037172129949),(1630,68917073752784910211891357),(1631,1639378441600868396),(1632,11806208973589042167833),(1633,1000285777286411089550051131417),(1634,12215189558),(1635,133054732099662),(1636,133605831155925),(1637,8781442908838572466311),(1638,133606435135701),(1639,1071977121730609294),(1640,8191345260711358758966),(1641,71939720181062681064751242),(1642,616566986015765833424005963970),(1643,1071984269831037097),(1644,927841582420713487),(1645,71939757254718455763255434),(1646,1094478076094660755),(1648,8596975459854200217740),(1649,837748703112060986),(1650,73450914538243391730843842),(1651,601707171482019217629267410998),(1652,96768768688297),(1653,103366643761299),(1654,10551947455322220896270),(1655,8412670174545703395522),(1656,702614870398582801),(1657,125356607742087),(1658,66497856896835771717288075),(1659,123157516910679),(1660,19647258443765338347929626),(1661,873796744135131270),(1662,8966135548799832473746),(1663,1008885488952279119),(1664,16616688737389691836617105506075492358),(1665,12282355862),(1666,589328374629683967617544568966),(1667,8781668101465398689926),(1668,11806208973588706598929),(1669,18136064235225958058344462),(1670,71939757254709658328088714),(1671,32644945066125572801159182),(1672,119310904795302),(1674,76473561110659443088392348),(1675,6862837375892594237487),(1676,75263601827462591728287792),(1677,1876088),(1678,71939314388726255191449766),(1679,72846451619420630209118346),(1680,134706416558269),(1681,1121527162387898534),(1682,1071980967269425287),(1683,122059683872910),(1684,5111783781664114827184887877345312),(1685,130872971751863002314694698),(1686,1121528814340161702),(1687,1013430876934185105),(1688,1121528814340243657),(1689,1080977173152276544),(1690,1080987069697228864),(1691,113259361722383),(1692,1008919575893254240),(1693,42041886283448312328655001664921870489),(1694,123158188392481),(1695,123152886259742),(1696,131956429406238),(1697,123152886317135),(1698,927843788289327131),(1699,1080966175620202523),(1700,15033172023),(1701,12987070831177165439005),(1702,14631223386),(1703,16912924796),(1704,15033876576),(1705,113257281757214),(1706,131955220553758),(1707,113257281757270),(1708,131955220553814),(1709,927847080649941007),(1710,8929021365024385925136),(1712,8781677105915538825358),(1713,12483625018),(1714,1071982067452338344),(1715,326707463694323996975720262708447611838496),(1716,131956764057679),(1717,23878683284360327426474001),(1718,837748702038319162),(1719,1090003058870198351),(1720,113259362263070),(1721,1376286),(1722,79172421148702),(1723,12886278208),(1724,927847086019190848),(1725,1008911879311859776),(1726,824256600088977543),(1727,1085464278964977830),(1729,1071980969953902726),(1730,1094505567106941094),(1731,1094505567107219622),(1732,121510666330258),(1733,9334980339584811745358),(1734,1117024662808625169),(1735,1134992874514653275),(1736,1080966174814773306),(1737,1080983771161567322),(1738,132506722099376),(1739,132505715417264),(1740,4783645974150261555607468780998928684235857934),(1741,27381350499),(1742,3200461858567764026800769581029416059873239066),(1743,131955220938849),(1744,70730351788228314701971594),(1745,16241836119),(1746,1117005966950203489),(1747,1135026963334570077),(1748,1089950282312196193),(1749,1090003060883603553),(1750,1117024658647875681),(1751,7158160957197448724614),(1752,684626315781611544),(1753,1139544862251368636),(1754,76473745663674069454127261),(1755,62568405207193859814269073),(1756,8781708649256550097071),(1757,1080987069696835680),(1759,113259362132054),(1760,131956429406352),(1761,1053911039865626654),(1762,1013432525933666450),(1763,41376744796804447885601841013718253599),(1764,1004399485672153223),(1765,7600761188634916823101),(1767,71939720181063231424766118),(1768,1013431976446140561),(1769,139101174456496),(1771,136905372827824),(1772,579423948580465087757011222722),(1773,113259362131998),(1774,1121528814339752105),(1775,1085498367650685097),(1776,132506721837225),(1777,123708011577497),(1778,8265145768147520979031),(1779,71939646574234220350521511),(1780,981843547941068830),(1781,12765628834750780792858),(1782,16175144990),(1783,1080992567254663265),(1784,13355929156955920621615),(1786,8117274542246028476477),(1787,16711876809),(1788,8781668088820142489742),(1789,8043735295270669844679),(1790,8043708269824413597895),(1791,5132066196709630088123954544976017),(1792,9298240007917839073450),(1793,125909114495063),(1794,123155503849561),(1795,136354475475033),(1796,9187550505486041088054),(1797,106114617516192),(1798,134704335896755),(1799,9298212923638247186507),(1800,927825092632322126),(1801,8634085116382599127127),(1802,1080947479962837016),(1803,1071953480082833547),(1804,131947905540126),(1805,133053390708902),(1806,76472675504782428916056208),(1807,68917073752778312739192985),(1808,132504104607774),(1809,1843407),(1810,15771516958),(1811,1071984816164249742),(1812,127558382452825),(1813,1071981517696524455),(1814,136904567423128),(1815,58639839069350577686372486),(1816,1818799),(1817,869294795520090166),(1818,123709756276893),(1819,1080977170467921944),(1820,136126905203972540194209550650157849239558),(1821,9335115471768258035868),(1822,1135043461848514738),(1823,123159866613912),(1824,16712081644),(1825,106114214731921),(1826,16175055023),(1828,1121528814339694737),(1829,188591534361026893509747079500095474451028785303388191),(1830,7140032177226189398194071995605024),(1831,8781704123664945242278),(1832,1071985919300157646),(1833,132507124932784),(1834,12282093703),(1835,13356005721448725102634),(1836,100065222516752),(1837,1117024657037074511),(1838,9150666055327558205606),(1839,8264983618769524621399),(1840,869283245211238416),(1841,8781713157805590397102),(1842,134700376170642),(1843,932341339932188702),(1844,10551893420373096783894),(1845,12282380463),(1846,16644374648),(1847,70730536269184798213693594),(1848,12765628834200420999194),(1849,13355924648408021327914),(1850,9298244511517399384205),(1851,15101288623),(1852,981870491076845706),(1853,1013430877135913114),(1854,878304191180750906),(1855,846779546229465235),(1856,75264192123264151119437841),(1857,133603213631657),(1858,136901479833735),(1859,1089984369185931377),(1860,1090003065044598898),(1861,1859752),(1862,8412589088309450457222),(1863,138554908754131),(1864,702630267856855070),(1865,106115489980585),(1866,8043694750228364476572),(1867,15101190319),(1868,8191345281055143190685),(1869,1071980420265492622),(1870,106113610686494),(1871,1004423126850265222),(1872,23112771382554833680031710564979126526543267102751),(1873,8634103150577754423464),(1874,86441406191725022686732313),(1875,1026923530787553434),(1876,129758144315562),(1877,1026926829926490257),(1878,1094478076094898346),(1879,109413689245831),(1880,133603213631623),(1881,8412589096556526108818),(1882,125356607856775),(1883,1121528814339891369),(1884,9187491977930661314694),(1885,9298262511619103187123),(1886,8781474434036232470663),(1887,100617260589203),(1888,8670987630975357599883),(1889,648580472037040158),(1891,15302320278),(1892,8781668105863512268934),(1893,12282290206),(1895,76473745663669671273382044),(1896,942110),(1897,138555177189608),(1898,1135044011537268905),(1899,138555177189545),(1900,16308322334),(1901,132507124498601),(1902,7651278878),(1904,10551929462364255281166),(1906,100617059377302),(1907,15302221992),(1908,1135043461848121512),(1909,13825802318),(1910,981870484633411611),(1911,86446239585456102966550542),(1912,16712106225),(1913,139104932995265),(1915,139104933011688),(1916,16175186149),(1917,72846525406385929327067304),(1918,1139516821147631786),(1919,9187564040474582171816),(1920,8633913996085943459883),(1921,15033761888),(1922,85768014356507),(1923,6862891406993494630427),(1924,102264782405655),(1925,1008885483583037465),(1926,225322920576877649162462814222),(1927,8412471982622967382032),(1928,136355684024416),(1929,9298239996914467348573),(1930,133057014005847),(1931,264946673646399610962649014289),(1932,16242032718),(1934,132506722255014),(1935,12322780866295170981919),(1936,11806425149670160719904),(1937,11584825526706189361181),(1938,138554573168781),(1939,1621361843598065703),(1940,8265069139324829949967),(1941,23878056036510077672480790),(1942,19647110815760756311769105),(1943,123151745212439),(1944,16711065689),(1946,16711983320),(1947,109412398870107956040917039),(1948,8302030247994227081244),(1949,72542633510316360774828172),(1950,869298093920878737),(1951,138555110088899),(1952,1099011913835569335),(1953,14630723674),(1954,12214755414),(1955,1089984369185931361),(1956,8781474434036165386382),(1957,86441553675605619815735313),(1958,122408351372412926619615298),(1959,114852565058373787259994145),(1961,139104933011625),(1962,123315045737123898500644930),(1963,9298262516566905512115),(1964,12282175623),(1965,9298140877039728304144),(1966,463044889616714080114094374943),(1967,122059683405959),(1968,136352328270006),(1969,1711504763772706876),(1970,1071980969953902735),(1971,702630267856855126),(1973,9335174031210079535316),(1974,134702188167317),(1975,10551893420373096783898),(1976,11843057419692470886414),(1977,9298239962829606625341),(1978,136905574064281),(1979,8855419025868774957083),(1980,1121527164266995881),(1981,1121529913650045097),(1982,1026923531324424346),(1983,125356876300442),(1984,702608824829468699),(1985,136900942626902),(1987,76170739215813193629925530),(1988,564568668182714883271296229521),(1989,131947905597519),(1990,136905372328022),(1991,1013431976647196829),(1992,122609439522906),(1993,1139547611231649980),(1994,792376528217830102324822147098),(1995,1418650926796947470),(1996,4772522824638343840398824986836989585221943310),(1998,2821383225908006398831560587167052810502275103),(2000,4543811935044491007117750274621471),(2003,16712081525),(2004,136905372819661),(2007,16712015958),(2009,11584965138844997795871)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574829 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x115e00680171e1d 0x371a337c9ef1b45 0x10e457c4693835a 0x18f46d188a51dee) (w 0x40c01e86930d2f 0x1a4c5ab82be8d27 0x23c01e841702c6 0x3e620b1c9d10206)) (q (w 0x6c0ee8713051e 0xac06c41dd8e8e 0xae0868bd705fa 0x5540c9868d03b9) (w 0xc0206cc1ad0262 0x2a5c33b8f870436 0x190406c83310472 0x26420b853b05c6))) (q (q (w 0x34ea0eec35f011e 0x6c15fc595002a 0xb04142828f15fe 0x23c08986770436) (w 0x8e454b8a990c82 0x23c7ae87a50662 0x2bfa160ca97035a 0x192c00d8285057e)) (q (w 0x1e9416083351562 0x19dc06c8f5d03ba 0x23c04c81ad0226 0xb8c01e84170a76) (w 0xac54b8a990c82 0x366038810302c6 0x2a6426b815518a5 0xe4c29984e483bb)))) (q (q (q (w 0xafe1c38395070a 0x2a9c160c2331da9 0xc0654b8013008a 0x7ac180835f0661) (w 0x3d741638a99057e 0x105c29d802b03ba 0x546ff42bf835a 0x2bbc2e587a504aa)) (q (w 0x3d7454b83310ce2 0x288a180c1ad011e 0x2c43a180b900fe 0x546ff8d6680ff) (w 0x10e4022828500fe 0xc0419a8f7f0c96 0xac06c81dd057e 0x6b40388a99152e))) (q (q (w 0xf420b853b011e 0x77203fc1630206 0x1fc2ff80710056 0x105c29d810302c6) (w 0x10e45bd407f807a 0x2e6494834d0c96 0x10ec3d48dff1f15 0x238c48f80b91092)) (q (w 0x54c4fd40b98fee 0x249c04a891f02aa 0x40c0b1807f0172 0x23c01e84170a76) (w 0x24005815e807b 0x5c009815e80ff 0x2e65158f90812b 0x27479d40d9835a))))) (q (q (q (q (w 0x494076817302be 0x19dc04a8e49008a 0x1fe54b807f1442 0xf401080d90a75) (w 0x36429c83d881b3 0x9ba06cc03d0042 0x2a4c41b41038cee 0x27405084e9109a)) (q (w 0x1fa050cf3b0312 0x1fe0d68f9d0a72 0x4420b1c2cd0cdd 0x11c2cc812d001a) (w 0x195c32986290746 0x118433741dd98b2 0x8416681dd073a 0x1e40c2426f8a72))) (q (q (w 0x12f462c8723057f 0x3b400b8045025e 0x33f46d1426f84de 0x9bc1c483870032) (w 0x6b47ce807f0042 0x24bc2748a9280ff 0x14e403f8a1d116e 0x3641ec8021035a)) (q (w 0x1fe01e802100e2 0x288206cc00f060d 0x3164094812f0052 0x3282014c07902e6) (w 0x2e7c745426f8c7a 0xc06166862f0c2a 0x1fc01e826f0041 0x316462d83a2860f)))) (q (q (q (w 0xc06180865286bf 0x2ec157800d0161 0x3bc18081230186 0x492180c35b031a) (w 0xc041834395805a 0x134406c84d70052 0x260429d814f0296 0x8403f81ad082e)) (q (w 0xa6038808f007a 0x19b206cc63d1135 0x9ba180c6770712 0x61c077826f86be) (w 0xc1e2c5807906b6 0xc1c28b851304dd 0x1c44c080d90052 0x105c29d808f035a))) (q (q (w 0xf4010807f0602 0x52c26b81628053 0x48c2c18e8a81b3 0x368c77b8a4314ae) (w 0xb340ee80791512 0x105c29d8519143a 0x1e462c812e8247 0x3b400b8185008a)) (q (w 0x146450e812302c7 0x379406c84170a76 0x105c29d83010052 0xf4010807100fe) (w 0x6b40f98d908053 0x3bc026812e80ff 0x2a5c62c835f0732 0x2a5c62c8c6301b3)))))) (q (q (q (q (q (w 0xbdc3048e1a8247 0x2d44159822b1742 0x270a0eec6771de2 0x77403f41f381c6) (w 0x3cec724809480ff 0x57c02e806300fe 0x84038867703e6 0x14e40148a97007a)) (q (w 0x364077861c83bb 0x36654b8c5906be 0x20dc0f9c4ef1525 0x5400c8a0f109a) (w 0x362137c1ad001e 0x17da06cc12316de 0x48e33b85fb0b26 0xe8c0778485030d))) (q (q (w 0x31641ad865303ee 0xd6c05042cd952e 0x3b41ad85288143 0x14e40d680a08603) (w 0x162c20783011c82 0x1fc166839d00f2 0x1c429c81dd04de 0x1fe014803d0042)) (q (w 0xcf40478ab10f4d 0x612050c917115a 0x3aa0eec51301de 0x3bac0a7814b16de) (w 0x2112137c8df059a 0x162c0a7814b19e6 0x284137851700f2 0xf4038807f0a76)))) (q (q (q (w 0xe8a03fc029152e 0x3164329862903ee 0xa3c78b40a1952e 0x20dc42688f304df) (w 0x641c28d0d0036 0x19dc1c4800f002a 0x290c1178e1a8603 0x3d4c43243078cae)) (q (w 0x14e454b809506bf 0x4c00681e6812b 0x2a5c52183071c36 0x13463d28eb2860f) (w 0xbf4168822f1ded 0x1dc0c2811905f2 0xc1c2688b6f01d6 0x492183c527152e))) (q (q (w 0x42c00b82fd045a 0x254294c30701da 0x2a5c0d683010142 0x58c18343018a72) (w 0x284293809502c7 0xe245d04095952e 0xc0404a81fb0cee 0xa3c7504095811e)) (q (w 0x2112180c1ad0f4e 0x2dbc0b1814f0296 0x146405083011dd6 0x1fc04a853b11be) (w 0xf4010808f00e2 0x367a03fc029152e 0x1d0a04ac41701b2 0xcf457b864b03b6))))) (q (q (q (q (w 0x343441b8a0f11e6 0x641bc838511da 0x19dc1c4800f002a 0x25406cc08f035a) (w 0x58e0f58dae812b 0x13420edc14f0296 0xcd40c380ed01d6 0x104c0918b010c96)) (q (w 0x25428b858b00ee 0x2a5c67981db011e 0x145c2c5409581b2 0x76c04a82cd00f2) (w 0x25654b80d919e6 0x33cc0ed8a970a51 0x295a06cca970142 0x28241918c1f057a))) (q (q (w 0x90c09881930d52 0x343441b877909ca 0xe1c00a8019070a 0x146406c8389001e) (w 0x105c04c853b012a 0x1c433b802900fe 0xf401081ad011e 0x840d68d288053)) (q (w 0xa40d68fa080ff 0x1a5c1ec4095807a 0x8403f865b012a 0x22c203fc029007a) (w 0x29b46d381ad165a 0x392c4564095835a 0xa145a74123835a 0xd3421c864b1176)))) (q (q (q (w 0x23c33b88c10fda 0x25429c81231c96 0x1fb204ac1ad011e 0x2f1c0d688b118d2) (w 0x48e0d6808f0a72 0x28428a85d11c75 0x28400a8e7c8143 0x36647cc82911176)) (q (w 0x22b43f6809916e6 0x44c41a88a9116a 0x23c1718641035a 0x254091853b0d7a) (w 0x1c4014807f0056 0xf401081ad011e 0x24dc0f9896c8053 0x6b4015ca3b0c6a))) (q (q (w 0x8a40fa407f8a72 0x1bc438285f306d6 0x1ab44bd84430d16 0x254c47e81ad130e) (w 0x2b344af409590c2 0xbe410d87a48143 0x48e4aa82e3150a 0x25ec2218e391395)) (q (w 0x404091836b0de2 0x16ec04a80f5020a 0xcd419c83370cea 0x13ac430895311fa) (w 0x24dc54984e909da 0x32c204ac08f035a 0x34442ac4105835a 0x39b41d1820d008a))))))) (q (q (q (q (q (q (w 0x19d44b286270ba2 0x41419a80950ce6 0x1fc4ab811307fe 0x13a447f8955011e) (w 0x14e449b81ad1526 0x2562c68e6c80ff 0xa1414889651b2a 0x28ec31a808f00fe)) (q (w 0xf40148f610042 0xce419b8a8480ff 0x3cac4f8898d043e 0x39b2082c099035a) (w 0x259408280f510f6 0x44c21d84390f72 0x416047891505c6 0xa444b280950bf9))) (q (q (w 0x28ec33b8105050a 0x3d8403f8635011e 0xa601e80210052 0x3caa01ec05907b5) (w 0x263202cc2e905d6 0x1641b5807f9ee2 0x4163198912812b 0x48e0f081df04ed)) (q (w 0x25ec50486f11f29 0x10cc7aa42e98d52 0xdec1be8b4a8603 0xb1c5238850860f) (w 0x2a6431c89431eb2 0x145e0148d5087b7 0x3a1442880751e75 0xf6c28b45299532)))) (q (q (q (w 0xf6e014891b066a 0x156672f89c51721 0x27422545838f5a 0x2a6448d8e8510a2) (w 0x3d46ce81908897 0x251c54e8e5f05f2 0x164e54587fb1256 0x112c2c9813514a1)) (q (w 0x246c04780710b06 0xa44a28a9907b6 0x3d7209ac53b0a2e 0x246c0a8844b9cbe) (w 0x160e04785391212 0x12ac42881550895 0x246c2ac87ad0b06 0x23c29c89091532))) (q (q (w 0xa40388517026a 0xef43ba413587b6 0x17cc33084f709e6 0x392429443db8cca) (w 0x3a14428809d1e06 0x4aa225ca990cee 0x194c62c8a890232 0x1d422281dd0c5e)) (q (w 0x304c0a88cf310a2 0x145c54c844b0a76 0x4d40cf874d0ff6 0x23ac49e8071128a) (w 0xa448d86350052 0xcf44d78a348257 0x3c0a09ac5391256 0x24f46da8e1b041a))))) (q (q (q (q (w 0x7764a38a3511d6 0x4ac459808f026a 0x1982222c5170052 0x1dc43c683db05be) (w 0x90c0f885bd1a56 0x7c6148833d05c6 0xf6e17c810b0535 0x19dc2ad8ba11e05)) (q (w 0x25047248f028897 0x250c225893f03e2 0x23c33b86410c72 0x24ac48d88e9109e) (w 0x1d340ee8a350a72 0x4ac4598517088a 0xa46a441dd8052 0x14e41738a5083e3))) (q (q (w 0x225c09a8947146a 0x7743fd819f03e2 0x4ac459891b011e 0x3d4c78141358052) (w 0x28d431c894306b6 0x4d4014812b1236 0x1fec06c8946826b 0x1a8c120833b067a)) (q (w 0x33dc04c88eb146a 0x22cc09a853b1212 0x23c014891b0256 0x5bc13b41dd80e2) (w 0x1e4166416f863a 0x3d6462181db0b16 0x1fec51a80d903ee 0x33dc0ee819f0e9a)))) (q (q (q (w 0x24f403881350a76 0xa4095891b11d6 0x19dc2ad8ec88053 0x3665c4867480e3) (w 0x205c095c5391035 0x76e0148a26826b 0x336a0eec6771ec9 0x7043c941f18cee)) (q (w 0x35bc48942418372 0x111621c88ba859b 0x1c82225ca971d8d 0x18f449144ab8216) (w 0x244227bc89f09e7 0x31aa28bc90f0b7a 0x5c3a345298c7a 0x22b22acc013001a))) (q (q (w 0x3d4c6d14445888a 0x209c7658c3c8b07 0x3b1a2c5c8190c72 0x3d4c413459394e6) (w 0x206451e8d730c72 0x76c014858a8bff 0x1d0a0edc029101e 0x162e009800d002e)) (q (w 0x398a30ec04716d1 0x1494308464b8cee 0xe1468f45258c1e 0x2092336c389002a) (w 0xa141488a3d16a2 0x244a337c029011e 0x3d8c51e46718872 0x2c0c2a08af68d27)))))) (q (q (q (q (q (w 0x34ac3c68693104a 0x90c2ff882b067a 0x289c413845d1046 0x18e43378813103e) (w 0xc5c014808f0042 0x174472041db83b6 0x23ac06c862a8a83 0xa40ed881c81b3)) (q (w 0x35da0edca250053 0x23222ffc6771c92 0x1824328462b8c72 0x1a4e0d087ee8cdf) (w 0x35da34bc2431761 0x16242be86a3841a 0x34cc01481db0cee 0x7dc466853b1d3e))) (q (q (w 0x1ae601481db1eb2 0x35da35ec1a11665 0x293c36ccef70b22 0x11345f9865e8db7) (w 0x1e1446a84c90b7a 0x1b9c37085ff0e66 0x51454986971a7a 0xf6c15e82c7114e)) (q (w 0x233427788111192 0x1a721edc5391196 0xe9c04388a70262 0x34f43d086091526) (w 0x204446685ff1de2 0x3cda1d3c5391196 0x229c15e869715ca 0x23543518c3d05ee)))) (q (q (q (w 0x293c1ed8557074e 0x233436d88db09de 0x21b440881db1192 0x1ae429c88cb11a6) (w 0x2e846bb43a78052 0x19dc1d38a4f0ab6 0x23220edc1db0052 0x76c1d3c8d90c6a)) (q (w 0x283432f40298052 0xf6e1558d9e83b7 0x1ce22ffc1cf1b3d 0xf6c1bb469d8c76) (w 0x1ae609b81928d47 0x228236dcda31e89 0x1cd236dc6db0eee 0x5c14d40bd817a))) (q (q (w 0x3bcc4e846df8f4a 0xbcc29246e38052 0x1a8c745470d8db6 0xa437185ff0e1a) (w 0x8cc11585788dc7 0x1e4a386c67706ee 0xdca38fc1a10356 0xab4751472386a6)) (q (w 0x1d1e1a98a391ba6 0x367a3a5cec31049 0x1b8c39181cf0e8e 0x1e9414d46e38052) (w 0x40e15681028e47 0x1d6e01489d106ee 0x1df633b836d169d 0x1d6c3be810306e1))))) (q (q (q (q (w 0x152081c9d10052 0x243a081c1030a52 0x256a294c8ad13a6 0x2f9a3adc8bb0486) (w 0x3baa1cfc39f0ad2 0x5c00680130266 0x2a5c1bb82ad0562 0x1e9477441338052)) (q (w 0x38f41cf87a48efb 0x19dc1bb82ad1d16 0x36fa099c0290266 0x4cc33b8329039e) (w 0x40c37186db0052 0x1e5e6b48eea8267 0x1e9430a84d70665 0x14ec1ed8e8b1dce))) (q (q (w 0x1df240fca9706ee 0xddc1ed8eeb1ad2 0x1b8c0818133103e 0x4cc2ff80290db6) (w 0x34e2099cd510052 0x2f442b43db96ce 0x17fe194891a817b 0xddc77982ad0821)) (q (w 0x134409b87fc8dc7 0xaf417c810b1ae6 0x1df60fd8321063a 0x1b3413980991ae5) (w 0x358c121877d0dca 0xcd45ba8eeb1292 0x1a8c1bb828506e6 0x5c26846e38dc6)))) (q (q (q (w 0x46c11b44d183f6 0x46e1068c110b1a 0x1df633b8e5309a2 0x4cc014808f0dc6) (w 0x20de53984d0903f 0x4cc779881f055a 0x282c18e481f8052 0x207c6cf4843832a)) (q (w 0x23c09986e3039e 0x73c60c46e38052 0x4cc3be8376903f 0x19dc1cf477d8052) (w 0x1c7c6788794873f 0xab41cf84d0908b 0x1b8c01481330efa 0x2d9c3cb84d08dc7))) (q (q (w 0x264407477d839e 0x1df40994797915a 0xbf243ac6e30052 0x90c0b7487b8456) (w 0x1ab436686a91412 0x23b61218d0a82df 0x367a477cd171175 0x36fa371c6e310ea)) (q (w 0x207c33b83770652 0x24f615684d090eb 0x4cc3a3839f10ea 0x1e9a1cfc6e30052) (w 0x367a371c9110526 0xa4099839f0efa 0xcd454089d2873f 0x1ab40b786cd0efb)))))))) (q (q (q (q (q (q (q (w 0x207409b8bd482df 0x21d60cc81c50ff6 0xddc4abc2ad1e05 0x1eb4045816f10ea) (w 0x17fc1bb408b903e 0x22cc3a389570cee 0x24fc014808f0116 0x73c5b38f028117)) (q (w 0x2424045894119fe 0x22e0148133073e 0xab47458efb0c95 0x4ce014808b06ee) (w 0x5c00985250d39 0x192c2b58669001a 0xddc5b38e331d16 0x22c6cf802906e6))) (q (q (w 0xf6c4a0439f8266 0xa4099839f1e06 0xf6e2b58ee6873f 0x19dc745864b1c02) (w 0xa404586a30bff 0x2d6234ec39f0266 0x1c342ff46a38342 0x225c31d89430ab6)) (q (w 0x22c099839f0d3a 0x2bc451741338052 0x19b419f836d0cea 0xe7e2e5864b0ace) (w 0xe7c19f836d01b1 0x2b2a06ccef30b96 0xc7c01d8275050a 0x3644a383430642)))) (q (q (q (w 0x225c474884f1276 0x1b346dd87fb1166 0x4dc35486ad1412 0x1fec3d6881d10ea) (w 0x34dc08189091166 0x22c09981c5039e 0x1eea01dc029011e 0x13647be40d9887a)) (q (w 0x3b9c3d2816d0b72 0xdd47298e8b06a2 0x19dc0e782b116ce 0x4ce33b8eb68207) (w 0x21241b6c6771db5 0xcfc33b83770652 0x17d4740801a86eb 0x4c781855910ce))) (q (q (w 0xcd42d9800d002e 0x3bcc54b8b710206 0xca413e439f855a 0x3bcc1cf827d86e6) (w 0xe7e08183750cee 0xd4c2e58a390b65 0x22c01d8375055a 0x265c72644d98052)) (q (w 0x3c0c38f8849191e 0x136413e8a41198a 0x34dc33b8b71073e 0xec0818375055a) (w 0x40e014808f0116 0x3b9a13ec63d1091 0x3a2c7818e011ad2 0xdd633b83531dd6))))) (q (q (q (q (w 0xdcc1b881cf056d 0xec014808b06ea 0x2df4491403b8206 0x390c6e043758652) (w 0xee01481030076 0x1fea081c55b031d 0x15ac268439f833a 0x1e4a26cce8b0c96)) (q (w 0x351c149879f026e 0x17d67c088ae8b67 0x17fe1cd85691749 0x19dc2688e8b03f6) (w 0x2a1c79587208cdb 0x291c07a81fd0b52 0xbe417b8bd7065e 0x19b6336803a8b53))) (q (q (w 0xddc34ec2ad1b81 0x3aa386ce43038a 0x370238fc38507de 0x1c341ae8e43067e) (w 0x1a7433680290116 0xcfe014866d1c86 0x390c19f869d06e1 0xdda19fc0290cda)) (q (w 0x1ba08dc2ad0236 0x55412886c91e4a 0xd4c08d8c3901d6 0x2a6429d871f0cee) (w 0x55431f406f96de 0xdd429d8d9f10a2 0x30f417e811d0cae 0xdc415682330456)))) (q (q (q (w 0xcfc54c806f06e6 0x19b45b78e43015a 0xa433b808b0076 0x1be0a380548077) (w 0x3312045c8450171 0x2dc401440ad84fa 0xca456e40b980de 0x2a5c0b640eb839e)) (q (w 0x3ae33b80ea828f 0x14e405c814713a1 0x160c037c06f0076 0x1b6a05cc9d100aa) (w 0xd4c5ba853905ce 0xec01480b913a2 0x51e7a98a528173 0x396213ec13313a1))) (q (q (w 0x2dc402a89a7088e 0xc0c04542e79c86 0x9f41738845133e 0x390c56e8e430a72) (w 0x1bc01d89d104fa 0xd72037c0b90052 0xddc1b881c50652 0x1bc6a8408b8cee)) (q (w 0xcbc523815880df 0x9f65498b2c8173 0x14e45ba852b09a1 0xb9e014806f0076) (w 0xa4173811b00dd 0x13c47a988028237 0x3bba181c27d0c72 0xc0c5554329932e)))))) (q (q (q (q (q (w 0x47417e4303908a 0xdcc119822b0cae 0x2dd418183531ba6 0x26e413e43039c86) (w 0xcfe42285391556 0x2a641a9841f031d 0x14e44cf8303067e 0x1bc1738b751c86)) (q (w 0x2b7401d811b0052 0xa41738e430236 0x28d417381470237 0x31fc0c7411b8236) (w 0x3a2c2b683a1152e 0x1aa20a3c53909a2 0xd0c7a582bd18de 0x1ea445783e900a6))) (q (q (w 0x24a442388e1123a 0xa32173c27d0fee 0x24643d58b170652 0xa3642282e71162) (w 0xb1c20f83351771 0x4e40c986a907d2 0x246404389290fee 0xec0a3806e85cf)) (q (w 0xc0e54b84d0828f 0x2394029834312e1 0x1fe449c892d1096 0x282430140539162) (w 0x26e0d5809a8653 0x19dc32886091741 0x13bc7d988c0867f 0x25ec504873b18be)))) (q (q (q (w 0x6ac04381950d52 0x267c56e8aab1376 0x386c07a82bd067e 0x8cc11582fd05ee) (w 0x2d541bb8335055a 0x390c29c81c516e2 0xcd408e8372867f 0x8ac740865705fa)) (q (w 0x28f43f2808b0466 0x390c40c882b0f2a 0x47461e8a1086eb 0x195c32882fd1652) (w 0x3aa08ec2330456 0xdc41bb835d0266 0x101c14640eb823a 0x2a74045822b05ee))) (q (q (w 0x14e407583751c86 0xa3454c82e687d3 0xdd407583e90f52 0x390c19f8a9d108a) (w 0xa40378539028e 0xdda075c03b0236 0x65a146c1c5127a 0x21c07a82bd0f12)) (q (w 0x8ac3d682fd05ee 0xcd40a28f031c86 0x2dc45aa83771166 0x47451a42e7838a) (w 0xb9c48d81470116 0x1bc40e85391256 0xec08d808f01d6 0x69c3e440298052))))) (q (q (q (q (w 0x6fc3df403b835a 0xf1c7c9406f835a 0x1b6446c408b8c46 0x3ae4648a4f0c6a) (w 0x22c56e86391b55 0x72429e826d0052 0x46e1ab8ef306e6 0x111c4b28b931cd9)) (q (w 0xd5c31a8c930f72 0x51e1ab8c92823b 0x111c4918b931091 0xd5c08e81470f52) (w 0x5c7458722823b 0x4c006884c85cf 0x18d43f0433f802e 0x4721e3c7d106eb))) (q (q (w 0x22c413411b8236 0x22e40c8a3d0c72 0xd7a08ec1a70f81 0x13421f4c4d106a6) (w 0xdc41b981d90556 0x20121f4c53d07d2 0x2462203c9371666 0x101c31a87f71666)) (q (w 0x18d407d87e0880f 0x101c07a8592883f 0x9b401483e91c0e 0xbe2203c53d0a56) (w 0xcbc52385839cf2 0xdc41b981d91d56 0x14e408d84068b27 0x29041af84d0880f)))) (q (q (q (w 0x101c045ca3d0116 0x46c295826d0052 0x1ef2203c53d0a72 0x1f92301c1a70342) (w 0x6ce30187bf0366 0x9b4014811b080e 0xac40ec411b8a7a 0x1342203c37306e2)) (q (w 0x25342c546039472 0x3ae08d80ea8b17 0x259208dc439151d 0x356408d863f8c6a) (w 0xdb6156836c8237 0x46a336c5f51edd 0x5bc752411b86da 0x358c3e080991292))) (q (q (w 0x46c775884909b2 0x14f4136802906a6 0xbe473f85a88237 0x13661b882851d56) (w 0xdc40ec82ab106d 0x9b4014811b06e6 0x38b41f4411b8a7a 0x14f413680290236)) (q (w 0x208429e808a8237 0x14f413680290236 0x14f413680290366 0x245431a89048117) (w 0xfa621c858a8237 0x9d219fc92f067d 0x136e36886b109b6 0x367a2d4c3570c05))))))) (q (q (q (q (q (q (w 0xdc40e485a9055a 0x22e045835706e6 0x163433b843915f9 0x10ec46a87a1055e) (w 0x22c6bb88c70872 0x3b9c77e408b81d6 0x115e3d8845681d7 0x28f42d4cf4b0f51)) (q (w 0x150c27789288c07 0x654043879e8d3b 0x1b660158a3c8d93 0x18d451e8ea50fc1) (w 0x1f8c752882a8e1b 0x1d14358870c8e47 0x18d464987b88e1b 0xac48c47478876))) (q (q (w 0x212e29e8e06906f 0x19b6482866d1031 0x2462426cf671251 0x1ac4336c66d0a72) (w 0x213e42685430e8a 0x21d63e78d45166d 0x22c43fc80fb0d45 0x4d443a85390fa6)) (q (w 0x213c3a286b10e1a 0x14f413680291096 0x3a4475287bc826b 0x9b401487230a0a) (w 0x141440246a38a7a 0x141448b470d943e 0x180c457484f8fea 0x180e34e87450d62)))) (q (q (q (w 0x5147a58b370f21 0x24b604381948d3b 0x1a7634e8f090d91 0x381c26086d90c05) (w 0x180e29e826d0052 0x1b2669b84db1bb5 0x16a645785a91031 0x7f417b8ad515b5)) (q (w 0x1174411824304e2 0x203c3ca8639104e 0x1b4435885a90d3a 0x9b401486770e8a) (w 0x1b6614286030a7a 0x1ea404d844714d5 0x26e45788191252 0x24f62a184ef10cd))) (q (q (w 0x12642518bbd15b1 0x180c36c809b127a 0x26e29e826d0052 0x7246df8747151d) (w 0x1342301c30306e6 0x26c3018539125e 0xdc41b981990392 0x259c28288008137)) (q (w 0x150c42784390c07 0x1b6425187c08db3 0x1b6629e826d0052 0xfa636c83e91209) (w 0x1f4c54e8b2b1231 0x9b401483e90a72 0x26443a43e98a7a 0xa46aa86b109b6))))) (q (q (q (q (w 0x1b66142853d04da 0x14e40958a9d00a5 0x4d4358866d0db2 0x14e29e83e90e8a) (w 0x35cc6c7827d1091 0x66404d840700a6 0x9b4014837306e2 0x111c78940538a7a)) (q (w 0x150c6cf85391eb6 0x43c01a857c8137 0x8cc17e82f701be 0x19dc02983710456) (w 0x14e29e826d0052 0x1344775843b0f61 0x213c6b484d8826b 0x72429e8543153a))) (q (q (w 0x9f61b882b106e6 0x3cd41f4c4d90b25 0x72413e84991096 0x14f41368029026a) (w 0x381a09ac37300a6 0x13bc2a18499177a 0x24a213ec53d10ce 0xada203c7e30946)) (q (w 0x14e419f837104fa 0x14f41368029026a 0x150c701891e84fb 0x9f40e48d8f0b26) (w 0xdcc09a8539067e 0x14c29e826d0052 0x9f67a18936826b 0x134221dc4ef143d)))) (q (q (q (w 0x136669b84db1042 0xdcc0e4802907d1 0x243404c84da87d3 0xa1413683e91042) (w 0xdc414284d906e2 0x72458b819487d3 0x1f4c48c859301f6 0x9b4014812b125e)) (q (w 0x43a26cc53906e6 0x24b2336c2f917ae 0x38843e087b101f6 0x1e4236cc84909a2) (w 0x1d1e0c98b37010e 0x9b401486d9056d 0x2e3448f46d98a7a 0x164c41087d90ffa))) (q (q (w 0x14e426c86d90392 0xa41b9837107d2 0xfa6358853d04da 0x1f047758ea51091) (w 0x41448a44d99ae6 0x1f3c07d8904820b 0x64c0c880990b27 0x4d41f487448db3)) (q (w 0x3b4c0c7413580a6 0xdc41158233187a 0x14e4178053026a 0x4d6708884f0a85) (w 0xfa670a84a31f15 0x192c4a4816f09b1 0x358c775856b0132 0x9b42688d731d16)))))) (q (q (q (q (q (w 0x136629e826d0052 0xc0c51e802b1091 0x2542015c4d90a72 0x2d7c28284af13ea) (w 0x3a2c2b687fd1a36 0xd4426888670f82 0x14f413680290056 0x2a32015c053066a)) (q (w 0x4746b944af8c66 0x14f413680290056 0x47615580c68057 0x136633b8eb70135) (w 0x1c7c54d88ed1bdd 0x14f42728f09097e 0xb240bc853b0cee 0x3b4c1bb84811c1a))) (q (q (w 0x8ac15e86570ca2 0xbe40fe822f0416 0x65409880f505fa 0x14f413680290db2) (w 0x47469b8351066a 0x3adc3a586c882f3 0x13643a286b102f2 0xac08e80530cee)) (q (w 0x5e424c852c82f3 0xaa0bcc02b023a 0xac08e809b06da 0x9b401481791096) (w 0x3d460841798a7a 0x5e43a286b1032a 0x376c015811d1a6e 0x26a0bcc02b023a)))) (q (q (q (w 0x3adc25180fb1332 0x4ac58b87d31232 0x14f413680290cee 0x1a742d4409b8a72) (w 0x101c2778afa8257 0xdb64bd873b09b2 0x4ac3ca8eb715b5 0xa433b809b06da)) (q (w 0x150a04dc53d04da 0x4ac4bd873b0876 0x26c51e8e07106e 0xd4408e81790a72) (w 0xcd429e826d0052 0x3b4a04dc02b00a6 0x4ae1158233187a 0x150c21c81330c05))) (q (q (w 0x1a8c4274133826a 0x1c8c48b4135909a 0x185c43f41799252 0x4d40bc836d8cc6) (w 0x1d1439e86b10f0e 0xcd413680290266 0x14c29e802b0136 0x38442ca83e88267)) (q (w 0x9b401481331c52 0xdb2099c53d0056 0x128c2a1873d0f0e 0xa449c87d31232) (w 0x4d629e8a9d04da 0x1f8c4948b8d100d 0x1cf4358878706da 0x4d415a85430e8a))))) (q (q (q (q (w 0xa40998539153a 0xd74520833504da 0x14c29e802b0136 0x4d6741818e8267) (w 0x14c015809b06ba 0x6f43df40538266 0x69c3c8409b8356 0x47404dc09b0f2a)) (q (w 0xa401580530366 0x3baa015c53d04da 0x3e9c33140538872 0x5e631f89228267) (w 0xad648b85170cc9 0xdb6045802b1aed 0xfa60c9872f1bd5 0x60c0c4848701e1))) (q (q (w 0x13665bc887e8877 0x18d446c820d1742 0xdb4272c677149e 0xac464808b0056) (w 0x17742c5402b8116 0x2f6c72d408b8cf2 0x3bac21c808a86db 0x69c6b9408b97c2)) (q (w 0x17742f48a94834f 0xac5ed452d8cf2 0x47456545a986c2 0x18fe2d48d9f0556) (w 0x43c34ec02d1541 0x83417e82f701be 0x196c04581130c7e 0x295a31fc3610056)))) (q (q (q (w 0x1b2674586a38f4a 0x22e1b0802b0115 0x2f821b6c36d0235 0x14b236cc3610056) (w 0xb32296c3610056 0x1c7e31c8ef31ea6 0x18d41b0802b06da 0x2f8431f808b0a5a)) (q (w 0x19b2045c3610056 0x14b654b82c7002e 0xac2968bdb0599 0x22c31c811306c2) (w 0x18d41b0802b06da 0x17a438f436d8db2 0x4d47418ed70cf2 0xd84015808b06da))) (q (q (w 0xd840158b9c8117 0xbdc2ba8614826b 0x22c5ed8d5886db 0x762045c3610056) (w 0xd741b983710556 0x22e36c808a83b3 0x18fe17b85751c79 0x31e15580c703b1)) (q (w 0x76646081451271 0xbda336c09d0855 0x5143cf46d9841a 0x6540c880870f56) (w 0x1c8e04c86808e3f 0x1f6628281370dd1 0x258a417c5d30829 0x10e442748378c66))))))))) (q (q (q (q (q (q (q (q (w 0x90c4b0484b8a86 0x25cc4b2484d9182 0x20de41b8964909f 0x4c0fd800d1d19) (w 0xbf411587a4925b 0xd4c51c8dd305f2 0xd840158678927b 0x20942f48d5292af)) (q (w 0xd8401586790bba 0xd0c043840092e3 0x256c6a388010f6a 0x1e4a4b9c9671176) (w 0x2606223879f0fb2 0x15ea4cbc0171b5d 0x19443048be118da 0x2e7c2c882fd05ee))) (q (q (w 0xac1818999841a 0x7243de49a386c2 0x1f7422387d90f22 0x2e743ed837317b6) (w 0x2f6c5f08e36934f 0x26be1b0802b0116 0x260436889d31181 0x212c69b89ab0e8a)) (q (w 0xa145ed8be112e6 0x2d541b98371039e 0x212e1b0802b173a 0x19e431f8a730f49) (w 0x18fe1b0802b1346 0x1e4419a80871085 0x1f6c0638243134e 0x2e7429e87c70fc6)))) (q (q (q (w 0xbdc15e82fd01ea 0x2f846cf47e3841a 0x7141bb82ad0556 0x18fc3f1884b06ba) (w 0x18fe1b0802b0116 0x3d3a3f1c1ab08ad 0x219c1218d2b0f1a 0xcd44a4858b1ac6)) (q (w 0x6641b98377050a 0x6641bb87e30562 0x36b431a87a88563 0xddc15882ad0556) (w 0x268c31f81990356 0xac61b0802b173a 0x201231fc4470f61 0x1ec64b2895f0fb2))) (q (q (w 0x1f8e3f681391161 0xc0a421c1931dde 0xac40c782b110ca 0x1aa45048aa28563) (w 0x26060e78a109097 0x12644d1cb9f0605 0x128456e49a78562 0x31c3e049ab9b5a)) (q (w 0x16a44d389ab0a7a 0x1982063c08b0562 0x34ac2de878d0c8a 0x219c2c58e6d0486) (w 0xa1415589491ac6 0x73c5aa8377066a 0x25b43d888be8c8b 0x24a43ec88ae8f63))))) (q (q (q (q (w 0x128449089230fee 0x26ac06386450f62 0x269c09a85a90562 0x3884155899e818f) (w 0x1efc0e283771ae6 0x3bc2158c0c70116 0x1e5456d8bbd16da 0x203c3f283431302)) (q (w 0x1efc1588a3d1056 0x209a063c0c70116 0x51c6d842b19da2 0x2d5404585a90fba) (w 0x3692045c0c706ae 0x19e4779881f0bbe 0x3bdc2c886c8828f 0xac5f0884e8c8b))) (q (q (w 0x346c0a3864506c2 0x31c4d783610056 0x1b343be8320818f 0x64c35486ad1412) (w 0x24842fa80990486 0x4d45f08a3b0236 0x19041b0802b0116 0x1fda09ac0c70c6a)) (q (w 0x22c31a81350342 0x18e4166408b818e 0x31c4328848818f 0x4d62d489570bd2) (w 0x51e5ac89850ff1 0x22e4b8808b0269 0x19e41b68013180d 0x83416382f91a36)))) (q (q (q (w 0x31c6ac4135987a 0x2f6c1b0802b17c2 0xd84015808b026a 0xac31a82008117) (w 0x15e2045c08b06c2 0x9ca063c20d0466 0x1ff42ac420193c6 0xdb631a8920859b)) (q (w 0x15663ee84a31245 0x22ba2d4ce131241 0x27e23bec7c70946 0x9b458047b1931e) (w 0x207e29a8f2e8fb3 0x32b2427c5dd16c9 0xb8c07e48658bc6 0x25261aa8d6281fb))) (q (q (w 0x20fa39bc5eb0e6d 0x177c724483f8bda 0x1dee33b877a8bbf 0x39fa4abc5e316ed) (w 0x17ac60a497181be 0x267e33b8d1c9303 0x38aa2b0c5611835 0x158c2c249a78bd6)) (q (w 0x1d562b687548b0b 0x2e424d5c1c31f11 0x6a479649af8352 0x16ce2d9874a936f) (w 0x1c0a4dccaf5190d 0x156c30741ef83de 0x26ee2ee8c768e07 0x3aa4e1cf151245)))))) (q (q (q (q (q (w 0xdb44af40eb8f4a 0x276e2de893e86db 0x36324f1c08b1469 0x27d631a8bdb1c46) (w 0x2f6c71187e71245 0x278c0ea863113ea 0x27d62868c7e8fcf 0x309a4fdc0fb16b1)) (q (w 0x3ec4a0819512de 0x24fc12187d517b6 0x9b409a88b3173a 0x25be3d680870c82) (w 0x1fec09b884b0325 0x1eb4043896f13d2 0x2e7449f819906c2 0x251c32081351166))) (q (q (w 0x25be1a187809097 0x73c0e487d50ff6 0x90c4a3881d1096 0x4d44598b9d127e) (w 0x18e44a186450c82 0x1f9c54b808b1236 0x16242ee8ac6826b 0x24f4004810e8c8b)) (q (w 0x30ac1978255058a 0x3a0c296484b86a6 0x24f61c3860e8a5b 0xa4c0ca86a70be5) (w 0x258c07d80870b7a 0x1f7c4b587b712ba 0x136c3b846a78c72 0x21c2de82930be6)))) (q (q (q (w 0x24a43d489211246 0x2f6c76985810d4e 0x1f9c32c81d50332 0x1a9e5ce81350562) (w 0x30dc6ec840d17c9 0x43c00784a70a1a 0x9d423181fd05fa 0x1ab411c86cd19d6)) (q (w 0x34dc31481930402 0x388c1428db30262 0x9b41a98dd31096 0x10365ce8ef30cb2) (w 0x3ec04382931521 0x18e43ef87b712c6 0xa4c1218200894f 0x248c45785f5010e))) (q (q (w 0x7f425387a91242 0x3bcc5ce840d1c36 0x7340cc82b10d4e 0x4d43f3865903aa) (w 0x1e344f385f2881b 0x1d2c2de8d2b0ee2 0x17f2253c243104a 0x129c6f685dd1c42)) (q (w 0x203c1a18b9d1046 0x1964296882b0fca 0xa4c1a18400894f 0x100645785f5010e) (w 0x43c2948e551541 0xbdc17e82c9087a 0x2a4435681fd0d9a 0x3c243cf8087032a))))) (q (q (q (q (w 0x22043de45f58a5a 0x80436781370d1a 0x1e42353c24313a6 0x1a9c043879312de) (w 0x286c17b474b8486 0x1aa40fe8a091097 0xd0c0438b591522 0x1ffc3d980fb026e)) (q (w 0x1a9a3a5c74b0fb6 0x1d2c3dd8961010e 0x17d629689730bea 0x90c3ad82930f65) (w 0x1aa450483210d4f 0x23bc1b88747066a 0x14b42fa82850b66 0x248420089228b67))) (q (q (w 0x16cc49487f70f52 0x2e740cc8bdb0a5a 0x10340ea81cd094e 0x4d63f381350cb2) (w 0x19e44cc856f0d45 0x2a5c20681351dee 0x109c45741358fce 0x10360d187928803)) (q (w 0x200c043819d19d9 0x109e41387b7126a 0x1032253cb5b0f7d 0x265a206c4a70336) (w 0x7ec2d1800d0026 0x4ae54b86410256 0x46a296c5891da5 0x18d405045b3887a)))) (q (q (q (w 0x16ce2d986308beb 0x16ca351c13b0dd1 0x79c6c145b397c2 0x7ec0068013002e) (w 0x12943ed41e79d16 0x16cc0bc46e99242 0x18c209ac13516ce 0x4d420845b3887a)) (q (w 0xe844fa8a1c826b 0x177409a43a18ada 0x17ac72e41358cf2 0x128445947478426) (w 0x2a0c4c044a1915e 0x23c3a5c2130bd6 0x1016202804c8fcf 0x21143d6839f1039))) (q (q (w 0x21162f5808e873f 0x4d609a88818cf2 0x24fa457c4ef0a85 0x1ed24aec7b3088e) (w 0x25ae4128d4717aa 0x280c18f8bf717bd 0x7544b5496f8dc2 0xd0c791496b8332)) (q (w 0x206c27d86a292e7 0x209440788230fca 0x1b0400182028d47 0xe0f186b30da6) (w 0xc2af85631be1 0x9dc13182d5043a 0x90c4e986970642 0x1ab45048aed0d9a))))))) (q (q (q (q (q (q (w 0x248a0f1c1450d52 0x2754411421d8c72 0x1f940d7879484c7 0x3c0a0d7c40d094e) (w 0x21d440b42d58c7e 0x128625088be881b 0x129e7828eed1035 0x18622afc1cd12d5)) (q (w 0xcb231fc09903c6 0x25ae3d282f704f2 0x38024cbc2051c2d 0x1bc408499983d2) (w 0x1d9c13b49d58076 0x53c4dc476784e2 0x26964d2836893cf 0x27a607681c30249))) (q (q (w 0x60a349c6931021 0x6b43f241838386 0x205a0dcc6930372 0x231a349c8c7035a) (w 0x27d646988cb1ce2 0x1c8641d81ad0e41 0x31c2500c0a10641 0x1b44bf4a1b8592)) (q (w 0xc461888b5c92ff 0x9ea4cbc2a3132d 0x17841518a21840a 0x39e0738b9a9447) (w 0x1852514c33b0641 0x205a515c0e301ca 0x1e82517c8231bd6 0x6de12087ef036e)))) (q (q (q (w 0x9063738b3d063d 0x84405385ed19a5 0x28c628b86608423 0x195a523c24b0665) (w 0x5545e24a4d8b32 0x5542714a518022 0xfac26f4a5387ca 0x26f41488a1689bf)) (q (w 0x4423184de942f 0x17a42ae87370152 0x118e14885f28153 0x137e5a383ef09b9) (w 0x1daa528c3eb14a1 0x326c44f40fd81fa 0xe7422d8b468ed7 0x26660f6899894cb))) (q (q (w 0xe2535c34d1605 0x2a8c44440398d36 0x315a536c89d0fd6 0x16f42d24a818b12) (w 0x3c741158ddc950f 0xe8a544ceff0b12 0x33f24a6c94d11ee 0x2a2e1c483870032)) (q (w 0x222a547c5cb015d 0x10f43c843098612 0x6a40cf8792952b 0x2a766ba88249533) (w 0x1cbc553c1450991 0x3c2c40e4aab930a 0x242204dc09b0faa 0x6b446946938d26))))) (q (q (q (q (w 0x6b44654aad927e 0x2ab44114ab19036 0xf547828878955b 0x206c0cf87f8957b) (w 0x1f240cd88109583 0x6943de4ac78fde 0x4ec1a188789593 0x22ca566c3d51597)) (q (w 0x6944624ad58872 0x2af61218abc95b3 0x1862558cab11255 0x2b7604786f112f6) (w 0x21ae18f886b0cc5 0x76e2de81db1bd5 0x28365818a0d1bd5 0x183a572c3290d51))) (q (q (w 0x20922b8c64f0ae2 0x73418c464f9b86 0x2bc658c837695df 0x2502564c19f1591) (w 0x16f456149db93b6 0x2bee1ea8b4c9587 0x23343fd819f1039 0xaa414041b98372)) (q (w 0xc343414afd8426 0x2c5e33386129603 0xd9258dcf05063d 0x270446a4365850a) (w 0x25be09d896e9383 0x1f9258fc981011d 0x2b1c56487bf0362 0x2c866e58916958f)))) (q (q (q (w 0x2cae403819f11b5 0x3c82596c13918f1 0x3ddc4da49ff93fe 0x3b6a4dac95b104a) (w 0x22142364b318bba 0x2cce3d2832e88db 0x358a10ac2151995 0x27644294b3d855e)) (q (w 0x1a40a481e896a3 0x2bea5aacead18fa 0x7b2571c73115c6 0x8246914b578292) (w 0x7a41964b5b8bd6 0x221423689d90292 0x2d762f58f7888db 0x251a5abc14d16ad))) (q (q (w 0x27fc58149db93b6 0x2d8612581e893ff 0x1e525b2cd3704e5 0x32825b4c7e5036a) (w 0x2db6448889717b6 0x2dce4a281ad1051 0x2dde44b81ad1019 0x3ab25bccde91045)) (q (w 0x3c825bdcc7d00d2 0x2a645b4497d92fa 0x2da60168ebc9533 0xe8c49ec3891279) (w 0x28745d586230ba2 0x3e407e880c96fb 0x2b2e27d8aca81fb 0x316a5bfc0371d5d)))))) (q (q (q (q (q (w 0x31fc2b38a151622 0x24f428d851f0a1a 0x18dc3f64b878c46 0x18de45888ad1172) (w 0x3c1a5c8c15d15e9 0x6525cac191130a 0x1fc4de4b9b8112 0x26414880590522)) (q (w 0x2ebe1a6866280ff 0x2ae617782eb1571 0x27c25d8c0750309 0x1c1a5dac089053a) (w 0x109a256c4a9095a 0xacc34681cd0152 0x20413a80b70d9e 0x14dc21481fd0aa2))) (q (q (w 0x213c142877f1106 0x310439b8a810af2 0x12c42ae85fd0bae 0x23ec4a88bbd19aa) (w 0x16242ee87771142 0x2c446318a8c8153 0x23ec4a880a90a82 0x2de3788c608153)) (q (w 0xa1458f42b392f6 0x3a22213c3691e42 0x43a3bfce230152 0xbf46758203003a) (w 0x1a0c4ee86bf0472 0xd141a48a7f0d9a 0x1ab40fe821f066a 0x3a9479589f1131a)))) (q (q (q (w 0x72c3ef880301f6 0x253c0cc877f03a2 0x2643bb88a110ba 0xa444138e231226) (w 0x7649280a912c6 0x167c24b844f07b9 0x161c38385f3093a 0xea420e84350862)) (q (w 0x1d4c35f82030002 0x97434486830e2a 0x1a2c366871b04e6 0x1ab410f82db0e4e) (w 0x3cac4f8898d0d56 0xa4404c80fb1d4a 0x87c16d8a32868b 0x9d41b4836b04d2))) (q (q (w 0x1a2c36686f10be6 0x9a614886ad12f6 0xe8c317851f0aa9 0x39a407a81290912) (w 0x3dd432b858104d2 0xd143ef81f70976 0x23e44a788fb12a2 0x258c320877710ba)) (q (w 0x388c48980990152 0x9a600e8925104e 0x12ec1a4ccbb0aa9 0x67c3ef880303ee) (w 0x23ec4a88269034a 0xed200ec01d104e 0x2d6c25b8d03006a 0x22845468269973e))))) (q (q (q (q (w 0x740478e230eee 0x7545b38a8c803b 0x258c00e88d71d0e 0x15ea00ece230152) (w 0x2a62c88b9f1646 0x342200ec01d031d 0x235a1d4c13715d6 0x1ddc450808b0522)) (q (w 0x11621eec01d1286 0x1ce222cc469091a 0x17a42148aa107d6 0x36a44a144698a72) (w 0x2e7c546449d803a 0x35721ffc49907fe 0x23c47d8981088e 0x235c00e89430116))) (q (q (w 0x26022c3c7771142 0x23c2c38963054e 0x228447d88d70116 0x161e00e89430eee) (w 0x167e00e86711285 0x1ddc45088fb1301 0xbdc12582d08c5f 0x1ddc450821314f2)) (q (w 0x1092168c0a50022 0x2da42bf855d0b5e 0xbdc67d8e550766 0x23ec2f682d10426) (w 0x167c168c7771142 0x258c1548f468b3f 0x250c31782d10b3e 0x1ddc4508d03003a)))) (q (q (q (w 0x167e0a88ea685a3 0x21c2d7cc270329 0x24008810e8c5f 0x250c0d688268ce3) (w 0x2a3235fc587003a 0x17742c485fd055e 0x114424b4715831e 0x1c0438286fb0756)) (q (w 0x50c49a44518126 0x42c2158469074a 0x7d418787df0052 0x10fc228875103de) (w 0x204049808d0886 0xdac1b4819505b6 0x1be435887250d16 0x253c3a2873b0e7e))) (q (q (w 0x1ddc450885d11f2 0x17a41ee86350b0e 0x209c1ff84391226 0xb4444180f50d7e) (w 0x2aea0a1c01d1286 0x24d2068c46b01a2 0x1c2429c867f027e 0x23e41d283ab0856)) (q (w 0x24d21d5c91310ba 0x4fe062813f08d2 0xc6c235c21f04e1 0x3d540f7834f03ea) (w 0x1a1c37d86eb0e9e 0x59409f80070cfe 0x1a2c1b5836905b6 0x1cac39486f90da2)))))))) (q (q (q (q (q (q (w 0x23406883ab092e 0x6440ca80810126 0x161c42e88f9129e 0x244c2f483dd0c6a) (w 0xb4444180f50872 0x50c21f84430a86 0x250c35f882707fe 0x1af41a74007803a)) (q (w 0x171c2348243126a 0x17cc138810b0cba 0xc3c114821f0fbe 0x1d443b181ef03ea) (w 0x253c04084510dda 0x1ddc450885d11f2 0x3d421c89130c6a 0x50c21f84430a86))) (q (q (w 0x744a1882707fe 0x1b3434586ab0e4e 0xda41b582db0d5a 0xf74003897b0de2) (w 0x161c35f82d11106 0x171c121834e81a3 0x1d842f98f4d0a06 0x15840fa86890dd6)) (q (w 0x87c12e86b70d6a 0xb6c0688a910b5e 0x1a2c378836b06d2 0x10fc00386ad12f6) (w 0x253c0a185430886 0x744a1885d11f2 0x18d435f80f50b0e 0x220c1ee882707fe)))) (q (q (q (w 0x249438a896305a2 0x3d1c1d684be800f 0xc542be84810226 0x17742c48bbd1de2) (w 0x1ddc492818f0c6a 0x1b740fe801d1286 0x2a4410f82db0d66 0x18bc12e89b7010e)) (q (w 0x1edc4d786bf051e 0x3d42c38827000e 0x253c42e82d11106 0x1e003849c803b) (w 0x1e003801d12c5 0x15c011821f1a01 0x64c13a82730196 0xb6c35886d1032a))) (q (q (w 0x3462ee8b4e803b 0x3b1a089c2290ac1 0x1ddc450800712a2 0x4fe23589dc800f) (w 0x1be41b5801d06d1 0x47c60e8184803b 0x484078411f8232 0x17c0c581890906)) (q (w 0x4860a680110662 0x3c820a1c1d10be1 0xa445244165869a 0x108414041ef89e2) (w 0xb4614989788453 0xc6e2a28a4d1429 0xd3e41f80a503d5 0xcce16280dd0665))))) (q (q (q (q (w 0x13321d5c2c505f2 0x2b8c42b43dd94be 0x11466168ad087ff 0x15fa234c3351605) (w 0x834054446b8426 0xae01588cc8153 0x257a241c58d189d 0x34682449d87aa)) (q (w 0x177405a45038026 0x329c18445618b12 0x161e1aa8f928613 0x1a222e3c1a51d49) (w 0x2d45d245f1852a 0x272235fc5890cbb 0xfa2375c14517d2 0x2e7c77546ed98ca))) (q (q (w 0x51c5ca88b08df7 0x1c06102899e828f 0x31fa384c1d506ed 0x14dc5c4851b0cce) (w 0x30fa38ac55b0a6a 0x46a392ca15008e 0x82400947298a6e 0x14dc2ad81f11d82)) (q (w 0x37e239cc24d0a6a 0x77633b8e5d03ba 0x21ca39fc5371e31 0x4741bb8d37053e) (w 0xa023a7c537039a 0x1c223a8c6771ac2 0x3bdc1ae47618556 0x34dc4398e931c4e)))) (q (q (q (w 0x1d8433b80810e9e 0xd723a7c5371dd6 0xddc2a481cd1486 0x31123bfc29f1d26) (w 0x14a454881fd0ab6 0x3ec59b86ad0d9a 0x1dfc04786e30346 0x3bac3b087a70e9e)) (q (w 0x51439489050cee 0x14dc4838817115a 0x3baa294c73f0a6a 0x14dc25d81d315e2) (w 0x1d3c29487ce8e9f 0x28c2294c7290a6e 0x185c48b855b067a 0x195c3288ef718ae))) (q (q (w 0x1644775474f91be 0x2cdc35487870e9e 0x1ca44828677034a 0x241c40b88ad028a) (w 0x14a4463873f0a6a 0x12ec37d45298a6e 0x14dc39485290f9e 0x1bee33b8c468a53)) (q (w 0x2d4239fc1a5166d 0xbe4338810f01ba 0x255c3048eb11cd6 0x315c31c891307b2) (w 0x195c32884bb096e 0x14dc48288df0cee 0x30f23a7c5290e52 0x1d3c31e88910ae6)))))) (q (q (q (q (q (w 0x1dfe29b89050a52 0x1ede29a84b1192d 0x224459c80e71b89 0x1edc32986250c7a) (w 0x1ca429b89050efe 0x2414663874f0a52 0x124c0c845298a6e 0x3a4c4b583708e9f)) (q (w 0x1ede54b8a728eff 0xb9c3efc6391519 0x3a2c0fd85ff1092 0x1ef407d8b9a8bff) (w 0x6640ea81d30f26 0x2176109808e907f 0xbf4439cc6d0cad 0x27c01f80c09107))) (q (q (w 0x3b9c02289e8813f 0x22142248e2f13f2 0x5c42f0891f11c6 0xd040cc82a9013e) (w 0x27e0cc8f3d1192 0x35fc209824d1565 0x2124022822f0186 0x23240ff87f706aa)) (q (w 0x17ec0cc809f06ee 0x27e2f082a90bfa 0x66404f83770041 0x69440c409f8552) (w 0xd041bb88c88683 0x27c3e882a90332 0x11260cc8c18813f 0xd0622483411191)))) (q (q (q (w 0x11240ffc1ff1191 0x30c0228848910b 0x32ec0a148f980ea 0x2fc0608413008e) (w 0x14dc47c80b091f7 0x238c48f802911f6 0x4b420984b29227 0x244c01f802d0186)) (q (w 0x19dc01485fb11f6 0x22143fb881900b6 0x247c47183410fa2 0x1124464809f0332) (w 0x66409e409f8806 0x27420ffc1ff027b 0x11409743419622 0x12ca201c1991092))) (q (q (w 0x100a224c545057e 0x6943e889f901da 0x232440c81ff0fee 0x148415f4403827a) (w 0x3b42248402857f 0x66448f88e313f2 0x1f4402d81ff0fee 0x4f44648819034a)) (q (w 0x32ec023812e81db 0x247c4718449030a 0x1d40d287d10332 0x206402d81ff0fee) (w 0x2742201c13d1192 0x155408f84bb05fa 0x2ec032833102fe 0x212447c822b0462))))) (q (q (q (q (w 0x66407680750806 0x1f440ff87f70042 0x4f44648819034a 0x12ec5d3857c81db) (w 0x19dc04f8555023f 0x30c017803100b6 0x6943e8803f0176 0x66409e88c91032)) (q (w 0x3ce4096417f81da 0x66405d802d02fe 0x6943e880ed007e 0x7fc09e88c91032) (w 0x1e40be814282ff 0x1fdc48f88e302fe 0x20640d287d103fe 0x4ba0bfc13d1192))) (q (q (w 0x3b401f817f0892 0x206402d81a50fa2 0x23240cc891f11c6 0x3b60ff87f7027a) (w 0x50c03c83950175 0xfc0cc891f11c6 0x232440c81a50fa2 0x7fc3fb80ed02e2)) (q (w 0x2ea0bfc13d0042 0x3ce40bb8127005a 0x1f4401f819902fe 0x5c44648819034a) (w 0x840ff87f701da 0xbc08f4177827a 0x2ec06185550062 0xfc0bb817302ea)))) (q (q (q (w 0x16c0d286770fa2 0x66407681711032 0x4f44648021013e 0x232401281ff0fee) (w 0x6ac40c4025827a 0x16e01287a91236 0x16c0cc8f390aa1 0x1fdc3e88b9702c2)) (q (w 0x1ea440c819d0346 0x27e424805b004a 0x2dc402a828d1639 0x6740d187f70fa2) (w 0x27c29b8819120a 0x16c01287a9123e 0x23240d4881880b7 0x16e01287a900b6))) (w 0x227204fc48701e5 0x76c9210c7a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,282280554095039643588122443815),(2,36271648783038509220282407),(3,1982578),(6,15302197383),(9,15302197387),(11,15302197395),(13,657604719695413264),(14,71946493676246668789299004826024402958),(16,12886425686),(18,9731489825),(19,60452784991338113027678348),(20,123160269013145),(21,8265145753304180457519),(28,4694442991860514126867617576783566700420407306),(29,864774697848676383),(30,12175328513094859710491),(36,7822338328240803946633),(39,12765709902292852490266),(41,113260972875873),(42,12483739734),(44,23878388113937700028153887),(45,704545),(55,83569393803297),(56,73450914515719344736247942),(63,34155069282441135797829663),(69,106115153797167),(71,1425454),(74,195614173281016867888986054670),(77,123155504037921),(79,121506505072786),(80,9150639005139001606187),(84,9187496475485122404486),(86,1491112),(87,71939794188743398680805580),(90,15973810371),(91,15200680102428179562528),(92,8043627195683594010770),(94,309517351944682983435171766286),(99,1071980968410489001),(104,16712081584),(105,18136064199188913963876366),(107,8117414157133615882380),(108,1134986279256989775),(115,14161469587),(116,66801195268999683409158331),(117,1139536063003844776),(118,15704965226),(124,100065758928919),(126,12215058455),(129,16644923619),(130,136355683876942),(137,36271648728984866989113378),(138,128108339847346),(141,16644685902),(142,106114214764689),(144,8117544776917985763467),(145,166029410197518),(149,1135044007845879985),(153,14020647024826014990396),(154,136354341593271),(159,50180385222982426264936842372453842978),(160,8966189605740598313094),(161,68917073743771113484394641),(163,86446239720617418101612566),(171,309519165923766794971811274812),(173,119859250954395),(174,107214867234971),(177,873798942822842502),(178,96718677764131256539545629),(182,1026940574358634652),(183,86747548824779654812786702),(184,842259452384034902),(188,16644964464),(193,56825306493165181198278796),(199,2031858),(211,92365486563353),(215,85772108693537),(217,85772108308513),(219,864776900026572833),(220,123158188490785),(236,9298140900131283918875),(237,309520072839559989372977274906),(238,74962256271198514574647462),(241,5821333838919109726230351664373774),(242,23757471843),(243,130857186214056),(244,873792345753075846),(245,873796743799586950),(246,124804368777350),(247,2292152473086569437636120713363485),(248,71032730835103358228185226),(249,37782510941182860168790047),(250,14905419600110310195234),(251,16711753881),(253,1597608),(256,14508844018487257410519054),(257,1324087979945549830),(259,8781442908838773792903),(264,70729798237272470224715911),(266,1071953480082661511),(268,819750800968704134),(270,16107069552),(275,9335174031211018813622),(276,71939314447281846440288422),(288,15791237168294584082458),(292,10994736881380184383498),(297,102266259726474),(298,128654538793098),(299,128655344099466),(300,1053944579064422538),(305,91282533294896190184472590),(306,25942769225122153478127861994331950864809295323162),(308,9187491971885495083177),(311,264946673867810079443064709137),(318,16644784218),(324,14020088509750865256508),(333,1094498968896159890),(344,1982494),(345,10588994084000791658528),(346,940910601039015841510602686524),(351,68009641239055374371422353),(352,1135044011536818345),(353,11289920813158069854226),(358,11275567132),(359,139104933011683),(360,11142342353119804121105),(362,1031447471245623409),(368,517249969341432039186687935647780430217282),(371,133605965381800),(372,86742825904327642453377050),(377,139104664576182),(384,123315045737123898500702274),(385,16711606440),(387,2914887322415409610766),(388,1116998272919207993),(392,11806461178465904492561),(396,75264044999740252650471581),(397,626472923923402159903175360681),(404,1032515439619671655611281924127),(409,842273747041968275),(415,14631108698),(416,8412728726838417309878),(418,10962522408212892592038465779626861628013003661337),(420,68917073725754515951714461),(423,512565815771121345115649622159),(431,1139547607406141609),(434,1441249191900184632),(438,16644915306),(442,136349643104280),(456,14794739153262386675778),(463,123155772473377),(464,1139544311757291745),(467,16644571200),(468,160950038533970314825782403086),(469,102816619511955),(471,9335169527061636006076),(474,113263121064070),(476,1914073277308387342),(483,16644243480),(492,113261912186958),(493,15906201768),(494,1878051077896093722),(500,264946977058585738679398121486),(504,981897982156300426),(505,1053955576194228362),(506,1053962173263995018),(507,1053962173398212746),(509,136904500248715),(510,1139547611231772854),(511,309519165923793816569373777949),(512,1116994972370542650),(514,72846562074686396581355654),(515,1134990677303369817),(517,9298276025712023183453),(518,708163969013839111175342243872),(520,2031784),(524,19647258430245742634549270),(527,1116976276310319127),(530,113813011087502),(531,96721223730091791860858912),(534,71939277553795349765021835),(541,56825417187140972361957516),(546,1080977172749623354),(549,16711606422),(552,601705659992725826765627555994),(554,7637672708777528352904),(555,11275468816),(556,34458075608697675058839570),(558,16309379102),(560,119860996235410),(561,13577312604388730609711),(562,133055538421906),(564,14020376745075893166172),(565,1071980969417171119),(566,73449401725068867697614982),(568,1080963971429089297),(571,119861331779730),(577,132506923409577),(581,73752592536779443454320793),(590,9150638968849547518027),(592,1117015865373171770),(595,119857236893723),(597,6752197464743073595422),(598,123314123386405014953541657),(599,16241721465),(601,8412728726838417309849),(610,7343049349592778218679346689310730),(616,15302320296),(617,76473561128674390548431036),(618,1121530463943221474),(620,9187573048223659794598),(621,130872971697813208642609166),(623,67103500542408132340056203),(626,8228112648619571208256),(633,16107044919),(635,16107618416),(641,8781677106465160364174),(643,2028478672963555933725056765018140),(645,11585379470010715684887),(648,1139544312226996437),(651,8855491110951476633678),(658,1099011914909302966),(660,131956496654414),(661,1139536614840287388),(662,138555177189617),(663,1094477526070509718),(664,1094477526070542490),(672,139104932995277),(684,1080947480969617497),(686,16242262243),(687,708174246322318525155548987471),(688,16712081603),(696,9187577560621595115719),(699,16644276252),(705,8043604672736178430090),(706,277331515939597768003812868140),(707,9335174031209676628125),(709,16107503728),(713,927825091356778519),(715,596759038434490535833037570217),(717,1117024664621220008),(719,8412701688745696755869),(721,12013863032),(724,1053965468308422745),(726,131406874632330),(727,14508844018487257410486286),(729,136349106446415),(731,1071985919098724522),(735,66801121247810366739685512),(736,16711573672),(738,71032583247640519492722845),(739,86441406191734919298015257),(740,616563056637872164009267445920),(745,138554573168874),(746,131957302051020),(747,9298280541963685757149),(748,138554573168844),(751,1121528812259319953),(760,1012665177679242374300435759121),(762,9150639005139001335851),(767,130856515125416),(769,9298239962829606887517),(780,86441553765684210439553055),(782,60754426100887966954143883),(783,132506721837142),(784,13724918087124272185396),(789,12885844032),(790,136355885498580),(791,14508844018487257410486289),(792,16644177936),(795,38884340952089902338576044580126580750),(799,2312459641490674747247342876098591),(802,16712081457),(803,136352327458880),(804,453120210480749292626196684832),(805,8707921672963121168558),(807,1080992561818869790),(812,1121520015226888345),(814,1071984269831291080),(822,8781650092015765037195),(823,1121529913449144499),(824,10201784459),(829,14351864145614343323654),(830,1013431976714248337),(831,14499438098204019736582),(832,14206428078128464511811598),(833,14315123789751604543522),(834,14942159955973048975366),(835,15089733908562725388294),(836,15089887040847405711394),(837,3481969),(838,3514655),(839,3547451),(840,10551929440373620023313),(841,1008919579114192929),(843,94904624852840169098043423),(845,3449113),(846,122059683455111),(848,3416349),(849,594281949061048159196651315230),(850,3547421),(851,594281947880267333963476230187),(855,16711876775),(856,3547423),(857,14499591230488700059682),(858,14647165183078376472610),(859,14794739135668052885538),(860,10551803340134145040398),(861,1801505829296980022),(862,3579078226246335963158),(863,9187564047074604990664),(867,11031603362225638146114),(868,1139547611231715496),(870,3481903),(872,3547439),(873,282280554095039643588122443794),(875,36272091640008663909163026),(876,12282380457),(877,1982646),(879,1094500068944986280),(880,3383611),(881,8855364976073895190575),(884,1053925883809448025),(885,27506087995559712257204238),(886,37389040611205208690875883326982537230),(887,80273610948675),(892,3547457),(893,1094503917034250410),(894,74962256325243357290086542),(895,14647165200672710262850),(896,8228121655819296432297),(897,134156727967954),(898,14942313105852063088706),(899,15052993570294320398402),(900,123708011577489),(901,8855306445777454497936),(902,9298275991627162722397),(903,11585037196439035723823),(905,80273610948709),(906,76473524266714740599529666),(907,52174511276858908223245567086349860904),(909,3481935),(910,3514703),(911,708167595791243854139286085654),(912,7084207325725359611937),(913,23878019120503932116525078),(914,344403642885958990736119397155331766427793),(915,3449175),(916,136354543165518),(918,12802603372845937917984),(919,2842911),(921,3514715),(923,127558516924591),(924,73450914538247790918066351),(927,10551929459065653248025),(928,3514721),(929,1080944184179867760),(931,9150666048727602815144),(933,12282364079),(934,123154966519841),(935,10551929468961325047834),(936,8412719706443076649102),(938,76473598089726430331551910),(939,2973999),(941,8855491099955487432747),(944,123708011520145),(946,1089973376687399081),(947,91281500304216125042147366),(949,1080977172481572918),(950,13355924648406880313355),(951,125356071018663),(954,297140974714950986839901093940),(955,1982519),(956,1053922586415644778),(957,1004403334030155911),(958,837753100084912186),(959,8412584595706281910447),(960,26296350451642499535708185),(961,119860996235443),(963,3416445),(964,1292566082363998234),(967,3383659),(971,927843781712404495),(972,11585118278274758623261),(973,8966117539901095518355),(978,15302287528),(984,133050705985670),(987,229),(992,11275534360),(993,1445724207648178236),(1004,1080969473349263407),(1007,16241721431),(1009,8043618171433854951451),(1011,12282363950),(1012,136904365957321),(1028,11806208973589243494429),(1029,1071980970021150855),(1039,1004423119869763607),(1046,9187564045425471922370),(1047,76171182126840291433988236),(1049,819735405792378934),(1051,136355684155504),(1052,12214992912),(1053,864771402066083904),(1055,5801326277998667512979586556354588),(1056,1053945679448522926),(1057,86446239720617418101612558),(1058,1957934),(1060,1376342),(1061,11585379528284899336218),(1062,9298212957725321977899),(1063,132506319249577),(1064,1008886590141939808),(1065,8633918497494601515146),(1066,1053958323832209555),(1067,104576695564619044209549341),(1069,1562766664964194318),(1070,12282290222),(1071,626471110534659224960098320523),(1073,136904835891339),(1074,133606435012778),(1075,16912810108),(1077,7708093149182888012823166202634266),(1080,1071984268556034183),(1081,1121523864390131863),(1082,5801279234161369998748403661799455),(1083,1794255),(1084,27808651491857247890653210),(1085,100617193595030),(1086,1139534415682314393),(1087,16712106153),(1088,1818670),(1089,9187523497083960484006),(1091,626472923923402159351607599249),(1111,12987070831177367224352),(1127,981884780364947479),(1142,32340979549720044529565710),(1143,8855274904080005603375),(1174,15302197415),(1182,16376553667),(1188,1139514620849135674),(1190,1080980472493310064),(1195,1094503917638238408),(1198,1053965467771609194),(1207,1022612225890252600466699935773),(1208,103366643605651),(1209,11585118260681968443421),(1210,1117015866715603057),(1211,1117024664017289336),(1213,3383583),(1214,10588940040805330313248),(1215,1071978770997797003),(1216,106664910258351),(1217,1292568831210160160),(1218,10551947470165694996502),(1219,708176663915671775896394014742),(1220,589330793994194933590863241416),(1221,1013423729169260689),(1222,19647110820264355939139598),(1223,1089951383434608727),(1224,8264979067335235330075),(1225,133606435258566),(1226,3383599),(1227,8892402600856377434251),(1228,623994324130717167960246534278),(1229,1071978770998050831),(1230,2892091),(1231,8228121655819296432294),(1232,8228094636420488282251),(1233,16711876791),(1234,19647258394225192691089440),(1235,124806382346407),(1236,130857723322563),(1237,68917073752772812697968785),(1238,34156139382775536758947882),(1239,2398346971400487747601),(1240,8781650099164000411787),(1241,1058448728514674830),(1242,326709956584929202385507594057951587049486),(1244,68916963058801972490772634),(1245,75264524164654729448087584),(1246,11806425149669892284448),(1247,76171292618135405923106970),(1248,8855301932278463569979),(1249,16242311280),(1250,12282380311),(1251,864770300876431424),(1252,10551947470165694996494),(1253,86441775180659589822799886),(1254,596759038582136555363808903362),(1255,16644489303),(1256,2031798),(1257,11142315338119512449038),(1258,105563317608481),(1259,1085473625283633206),(1260,8965991420966902775942),(1261,9298240005718076661856),(1262,50180385215554181418736295569766285346),(1263,1121528814138826838),(1264,109962371203209),(1265,1117015865843703855),(1266,1445688469694529562),(1267,68916963058801972490772619),(1269,139104396075240),(1270,123709823869088),(1271,1139547611231568050),(1272,19647258394216945615552526),(1273,1013431975439237273),(1274,856725237389638869256136818714),(1275,1121520017172856985),(1276,80273610948694),(1277,86441406101644783734988825),(1278,132504104542368),(1279,309519165923766780676683456544),(1280,6369290704535133481679323430084634),(1281,3383643),(1282,9335169524304802873450),(1283,76473745654672369502593229),(1284,3416379),(1285,2580767),(1286,309519165923766794971609792538),(1287,1134987379708313724),(1288,1135013221453004956),(1289,12765583798204147130397),(1290,9335079445721964413122),(1291,34154552733070276633559054),(1292,122060556427459),(1293,1094498968963309715),(1294,16980418780),(1295,16913465468),(1296,8781474434586324058281),(1297,1085468127255675049),(1298,12886392896),(1299,1490974),(1300,11584848044703789326362),(1301,133605830647955),(1302,100617260753046),(1303,104580717400684026562592794),(1306,16644833376),(1307,14315123807345938333762),(1308,16980418748),(1309,16644522042),(1310,2031646),(1311,123709622239385),(1312,1008912432088178718),(1313,139104933011672),(1314,133606032556210),(1315,842270998598467723),(1316,29319845722916825407553568),(1317,100065759387672),(1319,16241918016),(1320,8929224051203115540619),(1321,8191345281055344517259),(1322,1135039055814991889),(1323,1139547611231699122),(1324,133606502391978),(1325,19647258394225192422604814),(1326,15973753039),(1327,3416411),(1328,133606435078322),(1329,1085463727195668523),(1330,73450877617735296687448270),(1331,1139547611231748312),(1332,2744607),(1333,114852565058373786924490781),(1334,6369256027706776000641441565368346),(1335,8154433764212744593544),(1336,71939277553793149130899590),(1338,990912328639307915),(1339,127556637876399),(1340,100617059385486),(1341,999912929012080779),(1342,1134992872366907451),(1343,8929061886975671803965),(1344,75264524673635164821766338),(1345,15973507238),(1346,614054529363309102598229131288),(1347,13356005721448724906026),(1348,9187564047074604794030),(1349,133603750527158),(1350,16241721458),(1351,626470506440742849764356899020),(1352,14508844000472858901004302),(1353,29319845736439718850330655),(1354,684626315781464088),(1355,2040037),(1356,85771571175457),(1357,1085498366644265136),(1358,131951059656734),(1359,133605831188693),(1360,122059683381383),(1361,94905289007684416478355482),(1362,11806208971939372072977),(1363,12765561280206010277919),(1364,1634842402890383392),(1365,27808651527885493341773846),(1366,1053965470992777249),(1367,14056981996249688064074),(1368,1008926176184057889),(1369,138554371817676),(1370,8781650092012610896007),(1371,1445688469694595098),(1372,19647258443769185967489047),(1374,386269634417324117662334672943),(1375,2170465435547780508135207559380998),(1376,981870486714064929),(1377,896306371543924372040243961903),(1378,19647258394225192691040270),(1379,105563586494497),(1380,702645109115854879),(1381,4612095886679368613917),(1382,309517351981630540618521722909),(1383,1071985919098314891),(1385,133056477839526),(1386,1008908578696323130),(1387,9187523509178924023961),(1388,878307482668359705),(1389,131947905138705),(1390,97022716900882642953830431),(1391,932353984919879819),(1392,136355885498585),(1394,710651029405472784137509625887),(1395,932341341543014539),(1396,8781668105863512318086),(1398,3416427),(1399,75264044999740252650741917),(1400,1121515067424448672),(1401,1080949682140356636),(1402,122060489121946),(1403,20771479611373918284407259527203119136),(1404,1121524412534620214),(1405,109412398870107956041179215),(1406,8892402600856377237646),(1407,1080959577744744497),(1408,960678044181140015910979174434),(1409,14020088508102268911676),(1410,1080969468987310097),(1411,999912930287149198),(1412,68917073748282960992862402),(1413,7084252354570109820987),(1414,1026942225639629000),(1415,16175055055),(1416,9187505493132019597506),(1417,7084387452663326171179),(1418,8412728729038447247554),(1419,9335147006313444819122),(1420,136903694622889),(1421,11585257889863274291250),(1424,9298086840439994327101),(1425,119310837670022),(1426,133603213631638),(1427,133605831123122),(1428,138554908754137),(1429,9298023790048297885727),(1430,10551947467966604615705),(1431,6715398548333900587023),(1432,16174678185),(1433,1026924081684218010),(1434,999919527894032538),(1435,10551929440923711389721),(1436,1094498968359362743),(1437,264946977058585753522872246294),(1438,1085469776657129530),(1439,309504657042854804172140847118),(1440,1013431976714576017),(1441,1292566082363932698),(1442,8377184878184582828580199610146858),(1443,70730351792736862400528588),(1444,11806479192865420607517),(1445,23879015370781403396653070),(1446,13356005721448725102666),(1449,12986944727638752886807),(1450,73449401725068868234485894),(1451,1022419930287661190),(1452,10551803340134145040406),(1453,136902486646953),(1454,136904365695145),(1455,1099011914909311159),(1456,7158178969948368552070),(1457,102815746965565),(1458,11142761241211866308650),(1459,106114214789265),(1461,139101174235293),(1462,1008928376147591222),(1463,100616656593031),(1465,1117015860943790113),(1466,139101174210713),(1467,1008906376451637281),(1468,1053962164874338334),(1469,1094478076094898315),(1470,76473745663681218024734920),(1471,13356163207),(1472,1589839395724034140),(1473,73450914385104509913620614),(1474,1013431976445812881),(1475,9335174031211086225629),(1476,73450951463258936370118850),(1477,1121520017038639257),(1478,10551947485558790660121),(1479,11678318638),(1480,999919526887243932),(1481,132504104698025),(1484,10551929453568162258970),(1485,10551893412126692392977),(1486,1925342),(1487,16711876777),(1488,1121527164267061417),(1489,2434178864865468816020628893401122),(1492,1121529914053034197),(1493,1139547611231781084),(1494,8781713157805322133643),(1495,14020088509750529499165),(1496,66496823744058005491163275),(1497,1058469622188753101),(1498,279798327561780294207553060881),(1499,1630427866926506058),(1501,12765561280205473407007),(1502,16712081624),(1503,9298276039463033012434),(1504,16175161566),(1505,136905573965977),(1508,2515266397298923014271456770277404),(1509,123709823869144),(1510,123709823844559),(1511,1418702609883824188),(1513,1013431975707648145),(1514,10551893412126692425745),(1515,12282380423),(1516,123709555335328),(1517,1974494),(1518,12765709898993713274909),(1519,12765561280206010277917),(1520,1818831),(1521,12281298967),(1524,1292583126337929242),(1525,8296213655892576140887563882840074),(1526,123617277192009961460531234),(1527,1071978770997559371),(1528,4612172457219889520669),(1530,1441249191900184608),(1532,2312442300053332916468614301057042),(1533,66498742345056558871937164),(1534,132507124990121),(1535,8043708243427744768027),(1536,11806353092076122865689),(1537,14020088509751939129436),(1538,1085498367248244934),(1539,116009685147786),(1540,1085498367919333575),(1541,76171477315286115313942738),(1542,9298253519816232632522),(1543,133606502392010),(1544,12282306710),(1547,1085496717980950733),(1553,8670960626972128403595),(1556,130857051955366),(1557,1139516821147566234),(1559,986391685037965469),(1560,76473450479740094625972418),(1562,1058449279075721355),(1565,138554640253129),(1566,133603213631654),(1567,7969948290934929301640),(1568,9298244511517399384267),(1569,8412710713539151020189),(1572,8781695138456325701800),(1573,1139544862318362829),(1578,1080963975791517750),(1579,8781695138458674774210),(1580,9187505488733100589209),(1581,136905372664009),(1582,11806479192865622130720),(1584,11806479192865622065184),(1585,136905372663977),(1589,1080977172481187894),(1590,119310837670039),(1593,133606435135689),(1594,136905573990601),(1597,1067475172176052429),(1598,1094478076094898330),(1599,1099011914909565140),(1601,262473514905463726972644950026),(1604,10551947470165627813902),(1605,1058470172145868939),(1606,1071978770998051017),(1608,282280554205729115229634494482),(1610,819734304602578998),(1612,1094477525197996179),(1614,1080963972637048849),(1615,1080987069697146934),(1616,1080963972637253686),(1617,4612122915974116933661),(1618,819734303528837174),(1620,927841586380193809),(1623,14020088505352482938909),(1624,453113559839192391425502478367),(1626,114859759342597481028821024),(1627,37781330205425513064038426),(1628,122407096840658888262115334),(1629,8412728729037172129949),(1630,68917073752784910211891357),(1631,1639378441600868396),(1632,11806208973589042167833),(1633,1000285777286411089550051131417),(1634,12215189558),(1636,133605831155925),(1638,133606435135701),(1639,1071977121730609294),(1640,8191345260711358758966),(1641,71939720181062681064751242),(1643,1071984269831037097),(1644,927841582420713487),(1646,1094478076094660755),(1648,8596975459854200217740),(1649,837748703112060986),(1650,73450914538243391730843842),(1651,601707171482019217629267410998),(1652,96768768688297),(1654,10551947455322220896270),(1655,8412670174545703395522),(1658,66497856896835771717288075),(1659,123157516910679),(1660,19647258443765338347929626),(1661,873796744135131270),(1662,8966135548799832473746),(1665,12282355862),(1667,8781668101465398689926),(1668,11806208973588706598929),(1670,71939757254709658328088714),(1671,32644945066125572801159182),(1674,76473561110659443088392348),(1676,75263601827462591728287792),(1677,1876088),(1680,134706416558269),(1682,1071980967269425287),(1683,122059683872910),(1685,130872971751863002314694698),(1686,1121528814340161702),(1687,1013430876934185105),(1688,1121528814340243657),(1689,1080977173152276544),(1690,1080987069697228864),(1691,113259361722383),(1694,123158188392481),(1695,123152886259742),(1696,131956429406238),(1697,123152886317135),(1698,927843788289327131),(1699,1080966175620202523),(1701,12987070831177165439005),(1702,14631223386),(1703,16912924796),(1705,113257281757214),(1707,113257281757270),(1709,927847080649941007),(1713,12483625018),(1714,1071982067452338344),(1716,131956764057679),(1717,23878683284360327426474001),(1718,837748702038319162),(1720,113259362263070),(1721,1376286),(1723,12886278208),(1724,927847086019190848),(1725,1008911879311859776),(1726,824256600088977543),(1729,1071980969953902726),(1730,1094505567106941094),(1731,1094505567107219622),(1732,121510666330258),(1733,9334980339584811745358),(1737,1080983771161567322),(1739,132505715417264),(1741,27381350499),(1744,70730351788228314701971594),(1753,1139544862251368636),(1754,76473745663674069454127261),(1755,62568405207193859814269073),(1756,8781708649256550097071),(1760,131956429406352),(1762,1013432525933666450),(1764,1004399485672153223),(1767,71939720181063231424766118),(1768,1013431976446140561),(1769,139101174456496),(1771,136905372827824),(1775,1085498367650685097),(1776,132506721837225),(1777,123708011577497),(1779,71939646574234220350521511),(1781,12765628834750780792858),(1784,13355929156955920621615),(1786,8117274542246028476477),(1787,16711876809),(1789,8043735295270669844679),(1790,8043708269824413597895),(1792,9298240007917839073450),(1794,123155503849561),(1795,136354475475033),(1796,9187550505486041088054),(1797,106114617516192),(1799,9298212923638247186507),(1800,927825092632322126),(1803,1071953480082833547),(1804,131947905540126),(1805,133053390708902),(1806,76472675504782428916056208),(1807,68917073752778312739192985),(1809,1843407),(1810,15771516958),(1811,1071984816164249742),(1816,1818799),(1817,869294795520090166),(1818,123709756276893),(1821,9335115471768258035868),(1822,1135043461848514738),(1823,123159866613912),(1824,16712081644),(1825,106114214731921),(1826,16175055023),(1831,8781704123664945242278),(1832,1071985919300157646),(1833,132507124932784),(1834,12282093703),(1835,13356005721448725102634),(1837,1117024657037074511),(1840,869283245211238416),(1841,8781713157805590397102),(1842,134700376170642),(1843,932341339932188702),(1844,10551893420373096783894),(1845,12282380463),(1847,70730536269184798213693594),(1849,13355924648408021327914),(1850,9298244511517399384205),(1851,15101288623),(1853,1013430877135913114),(1857,133603213631657),(1861,1859752),(1863,138554908754131),(1865,106115489980585),(1866,8043694750228364476572),(1867,15101190319),(1868,8191345281055143190685),(1869,1071980420265492622),(1870,106113610686494),(1874,86441406191725022686732313),(1875,1026923530787553434),(1876,129758144315562),(1878,1094478076094898346),(1880,133603213631623),(1882,125356607856775),(1883,1121528814339891369),(1884,9187491977930661314694),(1885,9298262511619103187123),(1887,100617260589203),(1891,15302320278),(1895,76473745663669671273382044),(1896,942110),(1897,138555177189608),(1899,138555177189545),(1900,16308322334),(1902,7651278878),(1904,10551929462364255281166),(1906,100617059377302),(1907,15302221992),(1909,13825802318),(1910,981870484633411611),(1912,16712106225),(1913,139104932995265),(1915,139104933011688),(1916,16175186149),(1920,8633913996085943459883),(1921,15033761888),(1922,85768014356507),(1926,225322920576877649162462814222),(1928,136355684024416),(1935,12322780866295170981919),(1936,11806425149670160719904),(1938,138554573168781),(1939,1621361843598065703),(1940,8265069139324829949967),(1941,23878056036510077672480790),(1944,16711065689),(1947,109412398870107956040917039),(1951,138555110088899),(1952,1099011913835569335),(1956,8781474434036165386382),(1958,122408351372412926619615298),(1961,139104933011625),(1962,123315045737123898500644930),(1963,9298262516566905512115),(1964,12282175623),(1967,122059683405959),(1973,9335174031210079535316),(1974,134702188167317),(1977,9298239962829606625341),(1978,136905574064281),(1981,1121529913650045097),(1983,125356876300442),(1985,136900942626902),(1989,131947905597519),(1990,136905372328022),(1991,1013431976647196829),(1993,1139547611231649980),(1995,1418650926796947470),(2004,136905372819661),(2007,16712015958)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574829 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15e204ac0990129 0x17a442485910cde 0x22bc798828881e7 0x15419a83551a9e) (w 0x3ca08fc9d100b6 0xcbc11c827103fa 0x4c43fb811f0662 0x1e1c3a08191165a)) (q (w 0x1bcc37b897b132a 0x3534182836b0de2 0xa429c87d101fa 0x388c2f4891b0cf2) (w 0x274402d8095120a 0x9b402a88930eee 0x161c3fb40959032 0x13a427784f11252))) (q (q (w 0x92c1d981e881e7 0x2ccc1988cdd16b6 0x353c24c8ca2827b 0x5c477b86570fee) (w 0x27445ad85910766 0x1ddc02a8095011e 0x23c09e88491126 0x27444498777012a)) (q (w 0x5c602a88e3123e 0x13240c880ff08b1 0x1fdc221843f0272 0x280c3c38741023e) (w 0x1bc437986f712f6 0x5c419a83691492 0x16c48e84c10a76 0x2540478e310c76)))) (q (q (q (w 0x3fe48d88191126 0x3fc48c85391aad 0x246c04a808f1c62 0x25404789d11f06) (w 0x23c7c689d081ff 0x14e44828f8b012a 0x246c07f80f31232 0x2540478e3113a2)) (q (w 0x3ce449877700aa 0x155c5a68ef71251 0xf543af884916ba 0x248c6a68e23120a) (w 0x1ce40768faf0c3e 0x3cc7188535123e 0x224c3bb8095011e 0x1f4204ac05513a2))) (q (q (w 0x3fe18286570976 0x3fc1b586f90129 0x274402d80f31f5e 0xc41da40959126) (w 0x1d441e0842101e7 0x21241048b5b173e 0x207a07fc91f1c62 0x1d0448c8e691a96)) (q (w 0x1e343c583ff0d62 0xcd41a886610fee 0x315c2ab86091082 0x167402d88e3120a) (w 0x19dc30b8499011e 0x2e04457411f8b7a 0x14e448d8d4d09de 0x248c2de811f1c46))))) (q (q (q (q (w 0x3fc02d86771d6e 0x353c5cf849900aa 0x185c44987771dee 0x15ea08fc9d10ca2) (w 0x168420e8557074a 0x1ab40fe8aed0e36 0x3f47348f2b0d52 0x16c21c891b0976)) (q (w 0x2f6c49185bd173e 0x241404c8ef71a9e 0x23c08f86790bd2 0x1ddc04a88c901fe) (w 0x1aaa0b8c9d11126 0x39a43d487f70072 0x1f4407e8b411d32 0x247425d84b71612))) (q (q (w 0x16c47088e3108e 0x241424c89d1123e 0x350c02a86790bd2 0xf541eb83d31232) (w 0x241402c8171079e 0x2f6c33c89230bd2 0x23c02d8b9f023e 0x224c04a88c901fe)) (q (w 0x3ebc40c884913a2 0xa425f403993a2 0x31cc0b8ce2300b3 0x21242c88b9f18ae) (w 0x178c26a80ff0c4a 0xe4490855b173a 0x274447180951192 0x315a01cc8930eee)))) (q (q (q (w 0x2e7c1e0862502e2 0x2e742f1899309aa 0x224c3bb88e30ab6 0x232204ac9d10b22) (w 0x20641bb892300fe 0x388c2a485fd120a 0x1fe33b859100b6 0x23241b8811f1481)) (q (w 0x1646cb89230522 0x1644142805500fe 0x23c04a8b9f01da 0x1564e888930072) (w 0x1ddc02a86250ca1 0x1564e885911126 0x1ea41bb81d51a85 0xa4414989051192))) (q (q (w 0x2f6c33c89230bd2 0xe4142808f00aa 0x1fe5918b9e80ab 0x2d6c14084210062) (w 0x17ac7188b5d134e 0xe414289d100aa 0xf7c67740399092 0x2e1202ac4290856)) (q (w 0x19f450a80958972 0x18a43928b8a81ff 0x171208fc1d10ca6 0x153a0b8cc430a72) (w 0x1a9c4774173962a 0x108a0bac27504ee 0x21aa0bbc5390bd2 0x1c1a0bfc3430ab6)))))) (q (q (q (q (q (w 0x2c020ffc49b093e 0xda41b382950532 0x7c62ad81f084ef 0x2022144c4b71bed) (w 0xb1c41b428d833e 0x84c61e432f9cd6 0x2d6a1cac9c306a3 0x232a1e0cb9f18da)) (q (w 0x1a8c41543d39582 0x23640cf880487ff 0x16c211c6350807 0xee01d88cc8853) (w 0xdda138c29104e1 0x282c4b9412b8256 0x25cc09b8f968857 0x11663788f208893))) (q (q (w 0x440a988551b41 0x12e64f588ba890f 0x179c13f822b1365 0x14dc014427f849a) (w 0xa744c18bd489e3 0x161e0d48bb48a9f 0x3b5a2cecf75021d 0x36e22e2c5c1058e)) (q (w 0x18e44fc45fb8bce 0xb1416387b08c3f 0x1e942c88ad28cdf 0xb1c54b803505ea) (w 0x1bde3ec8b648d4f 0x1e92337c6a70cdd 0x26d449946a78b22 0x69401d47259002)))) (q (q (q (w 0xee4ea87d5103a 0xe741fac3f50849 0x1d4631c80068e83 0x1dde4bd81910561) (w 0x17223c5c5911d15 0x172665d8bd30396 0x15743d8c5dd1a59 0x2ef240fc2f5058e)) (q (w 0x172c75483e71862 0x19bc00a881f04a2 0x316408743e7952e 0xb1c1f3852c903f) (w 0x25044ed846287cf 0x15644a0452d919a 0x20de1a689fe8ab3 0x8dc24083c9097d))) (q (q (w 0x14b211bc6570ca2 0x92c53c43c98872 0x2a5c1e080128497 0x30fa1e0c08f0cde) (w 0x12ec3148657046a 0x12060cc8ac71eea 0x19d40c484130ba9 0x120461a8523029a)) (q (w 0xdcc1f3866f0b82 0x207c2aa44818332 0x53465d818900ee 0x155203bc0150012) (w 0x2b1c7ba84bb1eae 0x1204769858f00ee 0x2a5c33782c5058e 0x9203bc19906e6))))) (q (q (q (q (w 0xdcc03b8d3d0ea2 0x482012c2c70332 0x4c5cf881f0a4e 0x1de54b80150012) (w 0x3454090c64d15a5 0x19ca240c39d0a2a 0x207c63684810242 0x1e92090c0150012)) (q (w 0x484240ca97173e 0xbd43378a9700ee 0x1a9a03bc2c7058a 0xb1c03b8ed3152e) (w 0x486594859c80ef 0x145646a8f7306d1 0x25ec34586f10be6 0x2c8468c45278d5a))) (q (q (w 0x39a44888917118e 0x308c48345278a4e 0x1fd448b81390a2e 0x231a296c1911cd2) (w 0x24443fa891702ca 0x92446186c68b3b 0x16f42e18165086a 0x1b1a2e0c2610ac6)) (q (w 0x170c2e082490fe2 0x10d413085630b7a 0x43c0e887ba8ac7 0x145421e85550ac6) (w 0x1bc42ce80990b5e 0xc5c293852d12f6 0x149e028800901ea 0x14b64b3829111b5)))) (q (q (q (w 0x19dc29a82350bfd 0x43c0e8867d025e 0x3b4c2c085270fb2 0x2409086531d1e) (w 0x1dc32c810e8a4f 0x158e162866f0012 0x9446118e951d51 0xa4468c85bb0c9e)) (q (w 0x20443f2882b069a 0xf047b68527104a 0x3d5c747802507ce 0x4843298ebb08ce) (w 0xb14337800900ee 0x33d2293c563058e 0x3d5c2938489029a 0xb1c09086531d76))) (q (q (w 0x1dc3378009058a 0x6240e380f08243 0x534198805f0316 0x3b9c2ae80a8829b) (w 0x2a5c00482c704a2 0x17cc4e140a98cde 0x1f642c087770ed2 0x12ec08f86590cae)) (q (w 0x4c40878a9701ea 0x16ec0a680a90662 0xb1c33986750c52 0x19bc00a8009058a) (w 0x1dc01283e70782 0xa2450a40258242 0x5403b8121004a 0x1942012ca970cde))))))) (q (q (q (q (q (q (w 0x1de54b8d2110c6 0xfea054c029021d 0x240548a53103e 0x24ca08fca97002a) (w 0x4864a088010d7a 0x10e44bd84591199 0x1af4483414d9cd2 0x4840a687f51212)) (q (w 0x1f940f7881a8243 0x484412881d1022 0x12642e283530372 0x47c19a80f50902) (w 0xf04136802500ee 0xb1c162866f07ce 0xd5476b8ea680ef 0xc941938a9700ee))) (q (q (w 0x2e7a012c2c7004a 0x2a5c01280131d72 0x963378009058a 0x1de7348a691e3d) (w 0x153450a85990025 0x2429b8eb90cae 0x2a208fca97002a 0xbd45f080091342)) (q (w 0xb143378025023e 0x2b9c0548be08243 0x2409083250026 0x19bc012811f152e) (w 0xbf4012c5c5058a 0x486012844a823f 0x3c420a6c0251d8d 0xb1604781ef8116)))) (q (q (q (w 0x115a0f7c2c703dd 0xb5419742f5888e 0x23c3bf82a5053e 0x2e3a0f7c37103de) (w 0x2e4c1538f030116 0x168a0f7c37103de 0x288216aca8d0c66 0xb1c33b82d5053e)) (q (w 0xb1c0f78325058a 0x83418141ef8242 0x1342162c1ef05ee 0x7be0f782f7041a) (w 0x15b42b38b5f095d 0xb140f7895503f2 0x19dc1538e5283df 0x28e474984d0858b))) (q (q (w 0x183c2678c7e85ab 0xa7c3804327953e 0x267c4d48256865f 0xa7c1028e1704f6) (w 0xb146b4427b8cee 0x14ac29c890d09a2 0xb541ab827b09a2 0x24f44cf42c583de)) (q (w 0x134414f82050eca 0x162a16ac56b0cd2 0x359415382a505ea 0xb542b58e930cee) (w 0x267a162c2c503de 0xa7c10287651e7e 0x7bc04782c50822 0x156421c8e10858b))))) (q (q (q (q (w 0x23ac1978f0285eb 0x9b418182c48663 0xb121abc3311c16 0x43a162c33104da) (w 0x1dec17e8019038a 0x9ec19782d506ba 0xc0c749829f040a 0x7160f78357058a)) (q (w 0xe5c1ce80590cad 0x3adc17b85d9045e 0xa433b810f01be 0x2a6c2ec4059838a) (w 0x3b4c31284bf072e 0xbf411786570ca2 0x714014867700b2 0x1663208d1b09a2))) (q (q (w 0x1eb440e808711d9 0x192c045893f1166 0x8bc3288ed30c12 0xbe417e82bd03fa) (w 0xcd40f781c5011e 0x43c06f86d884f7 0x474014805904f6 0xd743208d1b09a2)) (q (w 0x1661b881c503de 0x1641058591046d 0x346c26881c50052 0x182406340598c82) (w 0x8cc16082f70ca2 0x134433b80590456 0x13441af86411a36 0x1663208d1b03de)))) (q (q (q (w 0x82e0e289e3011d 0x34dc548405980b2 0x4e43a78bdc846f 0x193a13dca0312f6) (w 0x1e1c332827b08ba 0x13ec3a886f10de6 0xb1c0348582858b 0xb1216acc7d1d5a)) (q (w 0x20a4408834d0266 0x1bc4379827b0f0e 0x2092099c4fb0c6a 0x289c40a842701a2) (w 0x20c2162c369050a 0x1adc41e8859084e 0x185c3108ef10ee6 0x199413584750aca))) (q (q (w 0x5ac0b48baf196a 0x4e413d869f0f0a 0x18d431c863d058a 0xd341b4822309f6) (w 0x11d45d1426b9692 0x5a45d78cb5050e 0x260434f8785011e 0x218447f813904f6)) (q (w 0x9ac41488a312a6 0x13ec31a86390c7a 0xd341b48223050a 0x2b2c453426b9692) (w 0x156c11c83cf16be 0x2352162ca59181e 0xb1446985bd1de2 0x199433185bb0c2e)))))) (q (q (q (q (q (w 0x229a162c8d909f6 0xb1419a834305aa 0x222c408827b0f0a 0x18f40b0813304d6) (w 0x4ce26086350ea2 0x16ec2de8e4111a9 0x64424984cc84d7 0x2e8436f427b8e66)) (q (w 0x234c162c5e30ab6 0x2364260875104d6 0x234431e888b0c6a 0x1304162875084d7) (w 0x18f4445863511b2 0x1ac413d42c591a2 0x9ee2d2875f0eba 0x17a4047863f118d))) (q (q (w 0x78c0c942d58bd6 0xf3c4cd8331828a 0x90c463827b0a6e 0x18e416a81450c7e) (w 0x3a6c46343578c7a 0x8e4036827b07aa 0x84c4698a7919a6 0x32ea13dc63d1116)) (q (w 0xb2417b43c18512 0x1d4405380a51076 0xf9e31e888b0426 0x27d41ea84910839) (w 0x297c38d83e7118e 0x2040c986a90d5a 0x23341ab886d04f6 0xc5c0a281f305aa)))) (q (q (q (w 0x234c26086390c7a 0x229c7418d7684f7 0x204413582c504f6 0x9ae3a8863d1116) (w 0x9ee32b858f0691 0x13242de87110079 0x123417086ff098e 0x10e421f84430936)) (q (w 0x1cd43a2878d0a86 0x226444686350c72 0xc6201ec4ef0c7a 0x44a162c88f0a52) (w 0x16f4089c5f3077a 0x1b1410180010492 0x87c35986b50d82 0x3c842d78a91068e))) (q (q (w 0x1ab43458291137a 0x60ca897b0de2 0x107210fcb5d0dbd 0x1d74358871d1dc2) (w 0x22741ea8afb0ebe 0x3a5c71888910e72 0x92631e889b0ea2 0x22443c384690279)) (q (w 0x2d4c09884390e7a 0xf435881950326 0x1d44124889709de 0x223c44d86351146) (w 0xa8c662413d8c7a 0x227c57c85fd0493 0x155c2ad889d027a 0x13043a885eb043e))))) (q (q (q (q (w 0x18f444d86351146 0x12ec07e8496827b 0x16ec2d0865f0986 0xe9445788971c82) (w 0x2ef42be86170932 0x1e34173822b1de2 0x7439587450ebe 0x17742c485fd050a)) (q (w 0x18d4451880d0982 0x226444d8831111a 0x1d442ad889d0aae 0x71c07c42d58c7a) (w 0x14a411e83190002 0xf457d8e57112e 0x227c148801d0ebe 0x155c2ad889d05aa))) (q (q (w 0x18d4451880d0ea2 0x226444d8831111a 0x2e7a07cc63d111e 0xd2c4f8423d947e) (w 0x225c11e80fd0002 0x2034148801d007a 0x20c444686351146 0x2a22000c63d1132)) (q (w 0x444f823d8bba 0x4f404780f905ce 0x228c40687510982 0x631e889b0c6a) (w 0x2cbc04c85df1121 0x3e62c88de1011e 0xecc1b4833508d9 0x2243af88910df2)))) (q (q (q (w 0xa8411c879d1cae 0xa04141889d050a 0x82413f8b5b0aae 0x226c3a885eb043e) (w 0x3e444f8081111e 0x4f631e86351146 0x2afc65c81010321 0xd1c1a589dd03ea)) (q (w 0x1be436886b106d2 0x225c29485c8843f 0xeb444e821f007a 0x228c3a8857d1b0e) (w 0x226c418888d0c6a 0x227c148888f1132 0x9fe31e88910bd2 0xf444b81cb0181))) (q (q (w 0x2264418888d043e 0x37d201ec2910c7a 0x36c1d18f25081e 0x2c9c4c489a50292) (w 0x8e412881e90c2a 0x156c7008b830fd2 0x83c116803d01da 0x17a413f81fd0456)) (q (w 0x26404982911122 0x227c09e808f165e 0x130410d859101f2 0x18d445187510cb6) (w 0x20431e888f1136 0x20343f58001198a 0x39c14d40018c7a 0xb9a01ec2c71672)))))))) (q (q (q (q (q (q (q (w 0x159c3a88c3d041a 0x13040008751007a 0x3a2a000c26b0266 0x136417340db841a) (w 0x194a07cc0db116e 0x3e43a8413d8c12 0x22fc31e88890982 0x358a07cc0010c6a)) (q (w 0x12ec32b420f909e 0xd143e38ad5043f 0x22fc41a880f115a 0x358a116c8b51152) (w 0x23c11685e91742 0x22fc10788bb0e6e 0x83e31e88890c6a 0x3e410785911ac5))) (q (q (w 0x9ac31a8001117e 0x257c6eb895a8003 0x158447b40f994b2 0x83c4c08e08841f) (w 0x23fc4c0420f8bd6 0xa1c047820f1146 0x227a107c285052e 0xd4c095422d81a2)) (q (w 0x2c4432b412b86e6 0x35941028e4e84a3 0x19045b385a284d7 0x10ac5ac427f85ee) (w 0x1ffc121862e852f 0x18bc41542d58f26 0x1c2a170c84d0f76 0x243a1a2c3770456)))) (q (q (q (w 0x34dc1008243173a 0x6640e688171a8a 0x1b8c0458909115a 0xd1e718808f17c2) (w 0x8cc77b8aef06b9 0xdcc38583451c36 0x242446f8a97068e 0x38c4047808b17c2)) (q (w 0x1e2435c4347826a 0x1fd440b8d451a6e 0xdc40cc81cd066a 0xaf41a388ad06ee) (w 0x23c5f0808b1212 0x8dc40b43479c62 0x7f41a28199046f 0xd1c17c82f701ea))) (q (q (w 0x38c40478be10dc6 0x7545b38eea868b 0x22c5f08909068a 0x8da1a2ce31011e) (w 0xa5a11bc1990dc6 0xbdc17e82bd01ea 0xd1e5878344852f 0xd261a28ef30269)) (q (w 0x243a1abc9fd1dd5 0x1aa45048aa3105a 0x205c6a28d370d72 0x6640ea81cd0fea) (w 0xd2448b813506ae 0x243446f808f068a 0x24221a4c347115a 0x23c1a383490116))))) (q (q (q (q (w 0xd1c153874a868f 0x5bc6c54345868a 0x73443a8d3706ba 0x378c3b0808f0332) (w 0x3bac1978b9313fa 0x22b446f88170bde 0xd1402c8537120a 0x5bc1568eea82df)) (q (w 0x5be1a280590a6e 0xd140b7852900b1 0x22c5f0890880b3 0x5be047805903de) (w 0x5bc0a6c14d1cd5 0x1640f78135152e 0x4d454b814c82df 0x5360b7852900b2))) (q (q (w 0xcbe0b785290269 0x205a08fc11f05ed 0x14a45f082370b26 0x75432c814d011e) (w 0x47c0fe816f0256 0x5362ee8059065e 0x53433c854903dd 0x16408f812b0d5e)) (q (w 0x7ba0b7c135029b 0x53402c816f0e52 0xdc01a852e80b3 0x5367458a44806f) (w 0x7a40f683871671 0x3842d68b3882df 0x7be59280110666 0x19e42f48e831dd5)))) (q (q (q (w 0x17842ca8dde846f 0xcce1518b30865f 0x29c20a6c14d1dcd 0xd5461743458cda) (w 0x20440ce87a0868f 0x12aa1a4ca990fde 0x17844cb4357821a 0xdc6311860e86bb)) (q (w 0x10b21dec19b13f5 0x17ac10a43e78bda 0xafe0e582be842b 0xe821fdc5eb19ad) (w 0x14e44d843a18ace 0x10b653a84de8857 0x2b32225c53914a1 0x14dc054445789f6))) (q (q (w 0xc6e0fc831a8153 0xea20fdc1fb0a05 0x241a243a9833e 0xb1644d82c4868b) (w 0x17a417e88730af5 0x11662c8820d0af2 0x2a02234c5db151d 0x260c0c944758ac2)) (q (w 0x38d2240c087051e 0xf7c73d4489838e 0x124e2f48cce87bf 0x291a255c28f0c5d) (w 0x82c09a44af82aa 0x82c29a81348417 0x131e687880e8987 0x33b40e6883f0fed)))))) (q (q (q (q (q (w 0x2ce451d44cf8332 0xdb40c7855b02fe 0x4e442b8bdd089a 0x1e1c50f857709f6) (w 0x133c3548a0914be 0x16413e86310112 0x28f40ea81cd0986 0x13d4382417f8416)) (q (w 0x98465f436d89f2 0x10dc1b642618b42 0xbf21b6c13907d2 0x834038855b1a4a) (w 0x130c02c841705ce 0x82c2a38a1d0cee 0x1c60c7817f026a 0x39ca21bc0fb0fa5))) (q (q (w 0x1d8c57681e504c2 0xf541b686a90e92 0x24743fb8921099e 0x18d447089190f52) (w 0x7340cc84c300b2 0x5fc32d8a3d03aa 0x17bc30080710416 0x2d2c24883dc82ff)) (q (w 0x33b41ea82618d52 0x24dc493895f0272 0x16cc0bc436d900a 0xdb40bf81d507bb) (w 0x82c0e68a3d00e2 0x63c02c84c30332 0x1c4044863080e3 0x82c0ea8a3d00b2)))) (q (q (q (w 0xd4c51c80ea80e3 0x1c44fe841081d7 0x17fa0bfc05907ba 0x19dc2618059082e) (w 0x4d4038817f16ce 0x1c209ac35f00e3 0x4d609a817f8606 0x8cc328860908b1)) (q (w 0xddc11582c105ee 0x2982105c07102fe 0x248c087875101ce 0xc8415e875b05f2) (w 0x84c504808f12e6 0xd0c14b86a9042e 0x157c4b388251a8e 0x196402c88011176))) (q (q (w 0x82c0e6819900e2 0x1d42073c059087a 0x14d43d4867103e2 0xaf411c82f9173a) (w 0x1b344b9832102ea 0x1ae435486ad1412 0x7f4109808f1a6e 0x398409b8343052e)) (q (w 0x39c3c9879f0f76 0x196429e8059082e 0x7340ea819900e2 0x8340bf40e78416) (w 0x1c4073811f02eb 0x84c0ea82b681cf 0x1c408f812b0456 0x4d2095c0e7026a))))) (q (q (q (q (w 0x39c09581f19ba6 0x47c115817e81cf 0x4ae09a807103e2 0x10f43d681c904fd) (w 0x207404c84490ff6 0xbf415e88b301ea 0x1c402c82f7023e 0x23c04589471282)) (q (w 0x1660ba812b01ce 0x39c02c81c51c61 0x164156817e80b3 0x166038805901a2) (w 0x1322038c6250ae1 0x2b944e5408b90b6 0x1740c640e7867a 0x230202ec15f02b6))) (q (q (w 0x20ac4b089390c7e 0xc4c45f412b922e 0x8cc67441358f8e 0xfdc20a415b87f6) (w 0x241c0a288ac82eb 0x18c0af417f902e 0x25841ea86ea82bf 0x245c41589391182)) (q (w 0x72603383f6838b 0x6e20f8ce0f1271 0x2362105c1990312 0xa743ca427f96e6) (w 0x19dc1034297904a 0x19dc5fe42078542 0xb06794881c856f 0x22221b6c0f51649)))) (q (q (q (w 0x203444a889d0c7e 0x26448843dd9122 0x269c6e74449904a 0x132614f84c38cee) (w 0x29f43f6834d1181 0x17602e8186899f 0xa0a26cc2a30f49 0x42c67d824f069e)) (q (w 0x93e6818e6b0426 0xa0e2d883db0b71 0x30fa1a7c3eb13cd 0x11fc4e643db8096) (w 0x8402c803888ff 0x23340da87ac8043 0x34f20dac1b70ff6 0x150a0dbc1991c16))) (q (q (w 0xcec58d43018602 0xeec13244df8fca 0x2dec12a8eac84cb 0x13e61508d7289eb) (w 0x2f4c03c853702e9 0x19f404a8b0c82eb 0x140e29b898b17b2 0x113409882c708a1)) (q (w 0x2fc40ab8a0d101e 0x1f941ea85bd069a 0x285465d881b1056 0x13a440a8821162a) (w 0x3b6414480591022 0x2a642818ac682af 0x1a8c099808f0332 0x32ec40d882b0fca))))))) (q (q (q (q (q (q (w 0x8dc1448b15142a 0x20440ab88170a52 0x289c51e845d00b2 0x209440a88211032) (w 0x177423f865682af 0x205441081570b12 0x2e32228ca3d0562 0xf6c50a445d8e5e)) (q (w 0x146c29181f90966 0x195c13e41f98a3e 0x151c28d8c3f0796 0x24bc50a85230a8a) (w 0x30fa1edc53511ce 0x148c2a285470a36 0x8e458b85b48a07 0xc8415e83cf104e))) (q (q (w 0x132c2268453145e 0x2f7c09d833b09be 0x13a43f2880f1022 0x28f2265ca030dc2) (w 0x2e226fc157170e 0x18e448f40b992e2 0x149e50a83a112a2 0x23cc2fd84690571)) (q (w 0x2241d483e91156 0xe1446288df0036 0xe2400780150032 0x18c215cc139050a) (w 0x1bc4684452b83ee 0x20443f2880f0996 0x18dc21e84b88997 0x8225cc79f0112)))) (q (q (q (w 0x234450a455f8ea2 0x1fcc50a4563918a 0x28522b2c5230ffa 0x12e22b3c8b71156) (w 0x203c2b383cb008e 0x13a429a8537115a 0x17c225cc5030a46 0xea43838311061a)) (q (w 0x252c42c89651012 0xea43ff430d9002 0xc342fe89eb050a 0xdfc2278bbb07a2) (w 0x22c52f843d0de2 0x224354897b07d2 0x19dc29583b717aa 0x148c1ed8f0509d2))) (q (q (w 0x22e28180470796 0x3424378896f0ea1 0x17f42fb82850cce 0x1fd429487a70676) (w 0x13a429b86770116 0x11c1e583db0a46 0x101414b408b8a06 0x22c3ca84cb050a)) (q (w 0xf2c02380430cae 0x148c29b86770096 0x8428183db0a8a 0xae450a40438972) (w 0x14dc33b8ef90bfa 0x114428f84e90a6a 0x298c047408b8aca 0xfa455e88790102))))) (q (q (q (q (w 0x3c1423488f307aa 0x263a14bc8df0712 0x13414b859b1486 0x285400780150032) (w 0x14d429b8569046a 0x148c2a2851f09d2 0xe844a8429788a2 0x19dc31c80b5142a)) (q (w 0x159419d82970042 0x8428183db0086 0x195c32340438972 0x151402185630796) (w 0x1592021c0210a06 0x11c2288563033e 0x247a023c5230692 0x3dfa14bc3a10fbe))) (q (q (w 0x285400a801902b2 0x148c29a8045052e 0x56628180470086 0x8d4045843d1299) (w 0x6446f804d0036 0x146c29b800f002a 0xf6c0ac85270a3e 0x5b2026c503008e)) (q (w 0x10c026839b0096 0x14d42918503008e 0x147c56b89d08087 0x2742023c04300b2) (w 0xf2c537404b80b2 0x151c0218545008e 0x3bb43f14047942a 0x7e414b8046809b)))) (q (q (q (w 0x27c09440478a8e 0x11c00780190222 0x1642a285470a46 0x16451340438086) (w 0x16431a8038808f 0x27e0cd8aaa8117 0x4a640287e1117e 0x27420acc0591a99)) (q (w 0x1641d082e715e2 0x7e629a85470a8a 0x22c4b484530251 0x13a4578837301d2) (w 0x56402c80fd0072 0x151c2a28043008e 0x14d4291851b0a3e 0x114c04f408b83f2))) (q (q (w 0x1f041668a8d1ac6 0x5640fc808b01d6 0x16401c80fd008e 0x10c29184e90a6a) (w 0x22e3a88848808f 0x1d440c788e30635 0x27e26f808b8116 0x3a669b85f50401)) (q (w 0x2cec4af40eb811e 0x18d413e841f1476 0xe8417341298042 0x14a20acc5350116) (w 0x3aa094c5350252 0x165c14282a3055e 0x4a415b8667127a 0x146c27485370cee)))))) (q (q (q (q (q (w 0x10c0238ac70a3e 0x840ac808b0742 0x14d4291809f009a 0x1184070852e8087) (w 0x14d44e88f41041a 0x56452180430a36 0xbfa023c5450116 0xb1c27a80b9040a)) (q (w 0x10c023866b13a2 0x56452185230a6a 0x2a0a021c5450116 0x22c33b8715041a) (w 0x290c4e8804302b2 0x58a021c5450116 0xaf43698bd7018a 0xda458d825b0ce2))) (q (q (w 0x201419d87810482 0x4d44a988ff126e 0x1aa4504868d0612 0x8459b897b0de2) (w 0xc2c1828ac7009a 0x1b4a023c313061e 0x301c06289ef129e 0xaf45eb82f7021e)) (q (w 0xda458d825b0ce2 0x1a3419d87810482 0x25ec37886a91412 0x22f2045c021166e) (w 0x200a04fc0431d9e 0x10c04f808b1d9e 0xc2c1828ac7009a 0x22e29a8047061e)))) (q (q (q (w 0x104c1428ce10ed5 0x15245888369140e 0x2eac5218ef70676 0x22843f58889111e) (w 0x10c50e85370cee 0x27e4bd86f1158e 0x27c0458ecf1269 0x2cdc0218305008e)) (q (w 0x2b1c29a804d0042 0x201414688be808f 0xcd453f8f930c6a 0x1bc4021804706ce) (w 0x1340108b3712f6 0x8431c8ac70a6a 0x22e31c8020808f 0x289446c84e50d91))) (q (q (w 0x22c46b809f8c6a 0x840218a1d008e 0x2e61af86c8808f 0x18f4062c7e10f8a) (w 0x1d440108a1d0c6a 0x11e0108043008e 0x3ae3fa833b118d 0x2ef2094c243121d)) (q (w 0x67c46241358976 0x5661a481430fe6 0x5e44e8833b084d 0x10c50e8a3b013e) (w 0x18d447f41f98042 0x15da120c0210403 0x25ec378824103f2 0xd6429a8f931086))))) (q (q (q (q (w 0x84211855f0086 0x157c02183591f26 0x74415080be83f3 0x2247c984130c62) (w 0x2042948099011e 0x10c1ac867503f2 0x2a2a120c0470abe 0x90431881431e92)) (q (w 0x2247c98a1d0cee 0x2042948099011e 0x157c021835903f2 0x287429a82e7008e) (w 0x165a0fcc55f0086 0x906151826b1516 0x165c0a1828501d1 0x564120808f0402))) (q (q (w 0x3e4c2e585d10c4e 0x19dc1ac86750ce6 0x840218a1d0a6e 0x157c0238535009a) (w 0x2874173404783f2 0x11c2af85350086 0x289c05c8a3c808f 0x287402380e98562)) (q (w 0x287407440478086 0x8240ee40e98086 0x56633b855b1cc6 0x776023805905e5) (w 0x1324047863d07b9 0x14d401085370ab6 0xb9c02c85250c02 0x11c50e853503ba)))) (q (q (q (w 0x12c02341f98086 0xddc15581ae8483 0x7e40cc82411eea 0x287429a81dd05ce) (w 0x843a88043008e 0x2047a4833e808f 0x2e6c0ca808f0f56 0x16446581a50b8e)) (q (w 0x19dc0bf8145112a 0x5fe01085350a6e 0x6be6bb80591989 0x356c3d08f49011d) (w 0x2dac0d780811116 0x2cdc0cb86910332 0x19dc07d817f0e7e 0x3a402380210a6e))) (q (q (w 0x2842ab815a82ff 0x95c1ea85a50b42 0x30443aa867112be 0x9f447f82e7041a) (w 0x3e4c2dd89d10236 0x18d450e86750ce6 0x834425415b8042 0x3d4c4e8827d028a)) (q (w 0x2bb40ad833505ce 0x14dc0bf86a91412 0x10c50e855f01d2 0x287431a80c50a6a) (w 0x18f42af80430042 0x2e43a840c58042 0x10c50e863d1112 0x31451d80c50042))))))))) (q (q (q (q (q (q (q (q (w 0x3160238b750173 0x1f40938045002d 0x61c0c6801101ba 0x2b841ce80ef00ba) (w 0x30444e8405d8c5a 0x38740e385550232 0x11c02180b9038e 0x71c339805d05ce)) (q (w 0x10c50e80470172 0x8040a1407d8a6a 0x62406b815e81d3 0x11407484130176) (w 0x19cc02e82e700fa 0x10c50e85350cea 0x11c05c81c70042 0x1f6079857c80bb))) (q (q (w 0x2ec06182330456 0x24f40a183970826 0x287429b86770cd2 0x11402381c70086) (w 0x19c20a40d78172 0x50c03c81750176 0x287429a80d70402 0x11c0e380210086)) (q (w 0x562033c0b9008a 0x50c29b84830b9e 0x2e40218a1d00ce 0x2222033c0210402) (w 0x161c07a81071822 0x304446740d7914e 0x3a6465858701ea 0x51404f81a90a9d)))) (q (q (q (w 0x18c401080d701d2 0x14d42948a9d02f2 0x27e0628043143a 0x155415b85d10965) (w 0x2e40e38043143a 0x804033809f008e 0x10c50e853505ce 0x17602e83350042)) (q (w 0x19e44581a90f39 0x2e2c010805d0ea1 0x11c05c81c70086 0x3b9c4a4832c808f) (w 0xc5c50e816d0f4a 0x10c0238b9f00bb 0xb3c7b5409f8a6a 0x83408f40b98a6a))) (q (q (w 0x11c3a88039018b 0x17404f84b10172 0x27e02380430a6a 0x80447140b9831e) (w 0x27c74189d081af 0x14d4021805d0172 0x67c4004043808e 0x10c5ce4047904a)) (q (w 0x20a425287be80bb 0x63c08f8020813f 0x9942a140b98ea2 0x1bc439d836906ce) (w 0xcec354897b0d42 0x3be07a8d0281d3 0x201445f81370322 0x228c5cc802081e7))))) (q (q (q (q (w 0x201445f813701e6 0xa41de87e081e7 0x26448a8537124e 0x22fc35c80f3011e) (w 0xb5c5fc40f3900a 0xd9c1b4825f0192 0x1a9437c816b02d2 0x56602c88388193)) (q (w 0x6c40da8f750f21 0x5843d782e30192 0xd946eb40c98f42 0x18c4064879d05ca) (w 0x1e6433186170c0a 0x1ed437c868f0f0a 0x28342dd87351406 0x115c09d8bf11bd6))) (q (q (w 0x1e841a684fb07aa 0xbb444b40c982b2 0x1b3402c897304ea 0x1aa435688cd1412) (w 0xa4c04386b90752 0x251c4a087fb103a 0x259a09dc0b3073e 0x25ec223873b1a96)) (q (w 0x2bcc56d80870d72 0x566059839f0276 0x11bc22083bb0b09 0x32bc331823b11ea) (w 0x14145518321088e 0x1e1c50481370686 0x295404386b90d52 0x4ec0ac8af315b6)))) (q (q (q (w 0x28aa059c0b3073e 0x2794146413b8ab6 0x6a424041598676 0x1b84285819082b7) (w 0x274451d813712f6 0x1a54204807282bf 0xb7433d816702d2 0x2a14049808d0202)) (q (w 0x23f439f81930322 0x19844b6407390c2 0x3e2049c5bb140a 0x184430b80930472) (w 0x90c05082bd0ab6 0x1aa45048321063e 0xa14145828700e6 0x1e141b483671e42))) (q (q (w 0x56c0af86f10d3e 0x2364171818f026e 0x23c49389d100b2 0x2f3c19040739476) (w 0x3e631988d88127 0x2c520adc5e31b09 0x6a4412415f812a 0x20320b3c8d50f6a)) (q (w 0x31cc1d1406780ce 0x440784169999a 0x5ae2f4887081e3 0x202a0b6c1450999) (w 0xb455a41758bd2 0x5d4758855c82ff 0xecc0ad818e830f 0x85c08f8187042e)))))) (q (q (q (q (q (w 0x1f840d28828830f 0x65e1f08d0c831b 0xbea0d7c5390d39 0x15a410b85910f4a) (w 0x6c6550802d02d6 0x3d6472a8741097d 0x5ac2c781b10a6e 0x85c0ad800910ee)) (q (w 0x4f417b416b8766 0x1d440b58175042e 0x208a09ec1870042 0x24108416b898e) (w 0x6d62f28bac8363 0x1ff20eec5e91919 0x7e64688821033e 0x80602c8e230371))) (q (q (w 0x25629a809502e5 0x10a207fc04301fd 0x2b240cc8bd90976 0x1fd43f283610372) (w 0x84655b8c5c82e7 0x154211dc6331009 0x3dc18a42418086 0x1b4c34286dd0c66)) (q (w 0x33416981f50d66 0x19842dd8dd681ef 0x1a0c13b82df1146 0x20c444c833d0cf6) (w 0xa5414c8285111a 0x96c080802084b7 0x1b84378878504b7 0x3dc59f831f010a)))) (q (q (q (w 0x226419e8317048e 0xa5414c888d1062 0x20c042825a84bf 0x1a3437887850326) (w 0x97c19086e70dc2 0x42212dc33d062e 0x1b5434c82c30c72 0x3dc342867f061e)) (q (w 0xc7c04280cd05a6 0x8fc4bd86e10326 0xda465b86f1048e 0x20c444c833d04b6) (w 0x9242fc40f7911a 0x162416c86610b76 0x8431c89cf0586 0x190c36b41098bda))) (q (q (w 0x1814239829d0be6 0x227c2de8b030cc2 0x33434286d50212 0xc7c4488083010a) (w 0x1e1c3458bd50326 0x1bcc37a897b0dc2 0x120404783170de2 0x20e4468831067a)) (q (w 0xd9c14e80f7113d 0x20e19e808318c2 0xa7444f80d113a1 0x25ec3788c61050a) (w 0x642041c0830322 0xcf404182e91572 0x21631e80388107 0x3a2c3d840cd85c6))))) (q (q (q (q (w 0xcf417440f7925a 0xbbc17582108213 0x84619e8109130a 0x1bbc3bc8af71075) (w 0x8fe50787430e26 0x3263d580c90f25 0x902123c5eb08d5 0x179c70042418a46)) (q (w 0x14d40144249849a 0x27cc58a8550849b 0x74c70f425b8a6a 0x99602c8a4e84bf) (w 0x29441d82c91cd5 0x99402c886d014e 0x39ac26c874a814f 0x16443688d104cb))) (q (q (w 0x1e8405388c7160a 0x1646bd40a780b2 0x9ac294897e84d7 0x2dfc67d843d118e) (w 0x21ec1198a771cd6 0x1e8446288d50576 0x84c053828114f2 0x9ae02c886d0bd6)) (q (w 0xa0413582a31aed 0x21b42f58213014e 0xa846bb40a780b2 0x1d2c053805910da) (w 0x3222053c05910da 0x178c0a041e383c6 0x9ae15e8e6a8283 0x9de2ad8c1719c9)))) (q (q (q (w 0x28da0adc15b000d 0x1f5214bc4eb09da 0x4743e0406f80de 0xac61948006855f) (w 0xade3ce80891121 0x89a15cc0590db5 0xae4779835300b2 0x1fb2113c05913a2)) (q (w 0x15b43d242b985aa 0xddc2a48b9e8577 0xb3630a80068587 0x1c52b856f1ded) (w 0xb4e6f38578859f 0x18ba16ac0430cf1 0x221a149c2930346 0xab46f142d78086))) (q (q (w 0xb764f78006855b 0x35da16fcc99000d 0x18d420184bb173e 0x2b1c40883170042) (w 0x12ec04a42e58372 0x55c5c58a3c812b 0x26fc02642e98332 0x2e243ff81db0262)) (q (w 0x5cc07f8b2b07a6 0x2f640fc8ac70fe6 0x6640dc8349033e 0x1554207809509d2) (w 0x3dd430b86250746 0x12ec31e87eb03ee 0x67c3f9857700b6 0x7e40cc804705d2))))))) (q (q (q (q (q (q (w 0x3fe0dc8ac70692 0x7e425d8c6301ed 0x28f20b9c1b9158e 0x5ce0b981db8852) (w 0x87c01e8573023d 0x229c0ed8095144a 0x5cc07f88c505ca 0x2b1c1a481f90332)) (q (w 0x4cc46d40958372 0x232429a80431196 0xae01580a681ff 0x25407f8173944a) (w 0x4cc48240ff8fde 0x76e48b89070fea 0x248c0478afd0f51 0x283404080990112))) (q (q (w 0x13ec01c892107d2 0x22609c8133069a 0x23c1348ee714f1 0x7e629b80810132) (w 0x24a40fc826119d9 0x25646a78a1f03e2 0x14d433b81390112 0x34439240898086)) (q (w 0xd341b48427050a 0x210c1b681948273 0x7e409c86f112f6 0x3534473827d1272) (w 0x76c07f8089125e 0x25429b85350086 0x1bac2488b4a8113 0xf543f584a703f2)))) (q (q (q (w 0x201c3ff863d0002 0x1ff42bb87f70ff2 0x14dc04a81db0112 0x20aa044c0430a6a) (w 0x1f9440c881b0266 0x14d404a80890273 0x25409c40898086 0x3ca09cc0430a6a)) (q (w 0x2002079c19303f2 0x98629689330266 0x98406880730aed 0xa143a5808f1e42) (w 0x3cc4bd86f106d2 0x394404a81db0c6a 0x133c01086770a6e 0xf4026804301fe))) (q (q (w 0x4e429a80890ab6 0x3ce2c682e680e7 0x353c6a681330fd5 0x10c03980390c7a) (w 0x1f22039c0950a6a 0x6fc0b940ff80de 0x69c15740ff81fe 0x14f40d9809b023a)) (q (w 0xa407f853d0052 0xa9462a409b8a7a 0x66402c8377054e 0x34207fc05b0c7a) (w 0x4ce21c889f0552 0x5cc02d863d16ed 0x4e629e809b01fe 0x4e43a584f91a79))))) (q (q (q (q (w 0x14f407f8173035a 0x28c29d409b8136 0x182408a40ff8052 0x4e617288a6822b) (w 0x69e29b867703cd 0x6ce3ca81a50f21 0x6cc0dd81a90f7d 0x8401e80388367)) (q (w 0x51419e831e8377 0x79e19e832083b7 0x1a130ca59000d 0x184c00342698c1e) (w 0xa9e2ad8006854b 0x1572154c9d9000d 0x182400342af8c02 0xba6306800685cb))) (q (q (w 0x1a176c607000d 0x116c00342ef8c46 0xbee300846485e7 0x1a182c45f000d) (w 0xb1c00343098c16 0xc363128006858f 0x1a165c2cb000d 0x2ce400342c98592)) (q (w 0xc565df80068623 0x1a18dcbab000d 0x2ea400343299816 0xd4e4c98006867f) (w 0x1a1acca9f000d 0x14440034361964e 0xdb6607800686cb 0x1a1b9cc7f000d)))) (q (q (q (w 0x3334003439b9992 0xe863cd8006873f 0x1a1d9c4d5000d 0x339c00343bd981a) (w 0xf4671e80068797 0x1a1e9c957000d 0x3ac400343db90be 0xfa661e800687bb)) (q (w 0x1a201ce83000d 0x18041d744059e7e 0x102677b8006875f 0x1a209ccfd000d) (w 0x290c00344239f26 0x11066da80068853 0x1a14dc29b000d 0x219400343fd87fa))) (q (q (w 0x114e7bd8006889f 0x4120c7c601031d 0x1c0c00341058c02 0x116e50d800688af) (w 0x1a225c6010895 0x2994003445f88da 0x11a65aa800688cb 0x1a235ca8b000d)) (q (w 0xb9c003446d8a62 0xdc61b8800685cf 0x1a237c93d000d 0x2df4003448394ce) (w 0xd461a880068973 0x1a263c6fb000d 0x8dc00344c998fa 0xc9e1938006846f)))))) (q (q (q (q (q (w 0x1a265c6011da5 0x5bc003414d829a 0x1356592800682df 0x1a0f7c1ef000d) (w 0x1c40034037806e 0x2e630080b880e3 0x1a0abc157000d 0x13d400344d98d92)) (q (w 0x39e073800689bf 0x1a09dc13b000d 0xf4003416982d2 0x5060a08006807b) (w 0x1a13bc277000d 0x25400344e59ea6 0x2260448006812b 0x1a079c0f3000d))) (q (q (w 0x454003407380e6 0x1e0dd8006822b 0x22ea0afc15f0cf9 0x1a5c46941bb9382) (w 0x13d64658811114e 0x4a27cc4990ca9 0x17ac37e44fb8542 0x142e3c286608a07)) (q (w 0x14464a28a131009 0x3c0a037c1bf00dd 0x8b2029c58b00a6 0x18e401c422d850a) (w 0x222c08e8cc48a37 0x6ac406411d837e 0x1146624523912e 0x225c0d0880c8a4b)))) (q (q (q (w 0x390c0d341a18fd6 0x6743ce889b0aa6 0x6640d0819b0f8a 0x1f1451f880d0fd6) (w 0x6843f5880d0336 0x222c0cf880c8337 0x15520cdc7eb0336 0x222a0cec4b30b7e)) (q (w 0x222a0d0cb771c66 0x6740d0452b96ee 0x226c05d80c100f2 0x6860cd8199111e) (w 0x6640bd836f0a55 0xafc259417b8336 0x222c721801686df 0x20cc06e836f16ee))) (q (q (w 0x4bc0cd888f1136 0x6840cc8125005a 0x5c0088110802f 0x6840cc8125005a) (w 0x222c4d58b76802f 0x66c447889b1c66 0x1e40ce817a824b 0x664447889b0186)) (q (w 0x5e09280170336 0x5a092c17d0aa9 0x6ac66840178a4a 0x5c3ce8199101a) (w 0x68600b806682f7 0x5ec291852104bd 0x5c3ce889b111e 0x331200bc1a10336))))) (q (q (q (q (w 0x2ddc445817b9c16 0x5c0cc84f10a6e 0x14ac0cc817a8343 0x6720bdc0170052) (w 0x11405d819d80f2 0x44451f812c8357 0x11415080b10022 0x97c0ce80c284bf)) (q (w 0x5ec0d580450342 0x226c44781990336 0x12cc0928126833b 0x8cc2be412580f2) (w 0xc401781250186 0x1140d5819d005a 0x66c0cc888f1136 0x5e00b817b0cee))) (q (q (w 0x1e7403382ad08e1 0x5ec0d08891002e 0x3946e24017998a 0x694384888a805f) (w 0x11600b87c5101a 0x38cc44581a51019 0x11600b87c5008a 0x1143ce81a31019)) (q (w 0x1e72022c0170f8a 0x11444b81bd023a 0x5e0cd80170f8a 0x2742022c31913a1) (w 0x32ec4e8858f0cae 0x226c44781cb0aaa 0x3961508cc480cf 0x85408ecb2316b5)))) (q (q (q (w 0x2c4403c80e5004e 0x226c03384bb096e 0x274429b81cb111e 0xf4c0e4882e80cf) (w 0x9c67080bf1662 0x12dc588854500f2 0x14dc02181cb0976 0x223c0e5827b0a6a)) (q (w 0x2013c9d11136 0x396719889d0c7e 0x32ec2c782d3054e 0x5c447889b0aaa) (w 0x9c448880d0cee 0x274403388690a6e 0x14d444a8043114a 0x392092c0390396))) (q (q (w 0x3f42d78239098e 0xa140928a3f1622 0x19c4348cd9004e 0x5c447889b13a2) (w 0xe429b8891101a 0x10c4528535112a 0x72c02280390c72 0xb12013c88f1136)) (q (w 0xa0a022c79d087a 0x322c0cb83e107f6 0xc342a683a30c9a 0x17a429b82a70766) (w 0xcf43e140678512 0xbbc45285bd18c2 0x2252072c0170c2e 0x496098814507be)))))))) (q (q (q (q (q (q (w 0x1bc4211833506d1 0x644041897b114a 0x2bbc445829d024a 0x226c25d8b1101fa) (w 0x146c4068017111e 0x14dc44f80270f3a 0x32ec033889d197a 0x2224447889b0512)) (q (w 0x2bba033c5370a36 0x19c65441278a6e 0x19e013879d113e 0x15f42fe822b1989) (w 0x17bc1d28af90bba 0x3443788bf482f7 0x2e6c452897b067a 0x12c407e8cbb0972))) (q (q (w 0x223c44d84bb096e 0x2034013879d002e 0x222c5de851b1122 0x17f20cbc0671112) (w 0x66e2ee858913ae 0x32f20cbc067032e 0x3ea444e419d98b6 0x12e409288a50106)) (q (w 0x12dc58884b10a96 0x49c4458319033a 0x1e7403381970a6e 0x5c447889b004e) (w 0x2744444851b101a 0x20e021887c80cf 0x1164e88045113d 0x112092c2491891)))) (q (q (q (w 0x66c0004045804e 0x5c2a88043114a 0x3312093c039062e 0x49c65d84b718c6) (w 0x226c4478e35112a 0x1164e8804500ce 0x3a645e480011129 0xc3c18583cf04ba)) (q (w 0x2a942558f1f135e 0x20c444c8e4510d2 0x222c033831702c2 0x25ec37887c5039a) (w 0x5c5cd86ad0e36 0x1140e380fd0f3a 0x9c4e8817b0072 0x2ef20b0c891101a))) (q (q (w 0x152c5de417b8a92 0x2744022817b02c2 0x22541768c7a82c3 0x4720823d1de2) (w 0x152c25c8039114a 0x67425b8b110962 0x27440b085371c8a 0xc5c00b888f1136)) (q (w 0x1140e6851b00ce 0x16f40b8889c82c3 0x9740008113112a 0x108c43482d1114a) (w 0xa24718868b0d9a 0x2634356833505b6 0x226c418819513e2 0xc5c4068017111e))))) (q (q (q (q (w 0x227c14e851b00ce 0x1e7402281cd1116 0x27443208537004e 0x71c01c80fd02c2) (w 0x9c74b8b2f008a 0x223c44d83c1101a 0x58444f8ca913a2 0x38c2013c0270f3a)) (q (w 0x302460240458086 0x5439088ea82c3 0x18e402d4171801e 0x65e31a827e82f7) (w 0x227a0cdc63d00b5 0x57c64a419d9a62 0xe8a0d0c89b111e 0x305c2e5836502c2))) (q (q (w 0x2ef44e84161854e 0x105c44d888f04ee 0x38ea0d5c439113e 0x25ca0dec5cb0a1a) (w 0xa340de88a51922 0xa5414c8a090de2 0x2f541d486a912f6 0x74c3ce82b71116)) (q (w 0x5c44c825b02be 0x3f420b889b111e 0x4dc29a80390202 0x6f644480270fd6) (w 0x14d40de81a1113d 0x68607e81ab112e 0x14a0d5ce2703f5 0x146a029c6510b22)))) (q (q (q (w 0x18e43e841bd80b2 0x73620589448393 0x7ee24c8bbd05e9 0x316a10ac3d5126d) (w 0x236a11ec6bf08ea 0x27b2124c4cf1616 0x143c50c425b8332 0x1c84428415d82ba)) (q (w 0x97e69e809d04bb 0xcec17084410fc9 0x90c5628335067a 0x8dc7128edd101e) (w 0xa3c1c38ed1147a 0x16440887950382 0x23c04080f50f6e 0xb473380a9082e))) (q (q (w 0x112c17d41c181c2 0x28f213bc417046e 0x9ee070810f027a 0x118423d86531479) (w 0xa36070853908ee 0xa3e1468a7b06ad 0xa442f98d2b0ee1 0x20942c085bd067a)) (q (w 0x10a419f86551056 0x20440478243147a 0x11ec1478edd00b2 0x203c23b846105f6) (w 0x384146835704ee 0xa562f48344851f 0xfac2f481c1199d 0x9ec1ab828f103a)))))) (q (q (q (q (w 0x70404e80548383 0x17a41c3828f05e6 0x3b4413d8357051a 0x55c2a641c18f6e) (w 0x28f40e081351d72 0xa3413d810d1da2 0x5145f4413581c2 0x1eac3cf871f0383)) (q (w 0x7060e0898484f7 0xfd2146c8cb114e 0xbec1ce828f82b6 0x14e40bf429988c2) (w 0xb40d7829882ff 0x3842f4857f03da 0x14e47c741af980e 0xa6412f84248533))) (q (q (w 0x2402c83eb0402 0x2b7c0c242998332 0x2412f8d3d00ea 0xa7602c80950332) (w 0x616030806b0309 0x11f40cc85550539 0x11dc6c4846105f6 0x29421242998532)) (q (w 0x6bc29b86710052 0xa740368a78853b 0x19c429b8029014a 0x6bc53d829d835e) (w 0x1fe41218a28855b 0x133446589311162 0x1343548a0914be 0x26bc14642b7828e)))) (q (q (w 0x62c0e1833504f6 0xab404782b7030a 0xf3c1f6806100d6 0xa6402c844d01ea) (w 0x11f46c481350ce2 0x6bc14e827708c2 0x78c465406181c2 0x23c04382430956)) (w 0x21e1f3829480d7 0x1860d7829d00c2 0x1841f58539010d 0x61835e))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,7084112724291507142688),(1,282280554095039643588122443815),(2,36271648783038509220282407),(3,124259444605014),(6,15302197383),(9,15302197387),(11,12214255649),(13,657604719695413264),(14,71946493676246668789299004826024402958),(16,1523798),(18,1121499123834839191),(19,123707273224246),(20,123160269013145),(21,1008928924963889216),(23,1013432525933666459),(27,896319142465953906),(28,1491030),(29,123158188458017),(30,1017933375104016498),(33,16980386015),(34,16980385967),(35,1080949679992610849),(36,7822338328240803946633),(37,2031809),(38,981886983817388059),(39,12765709902292852490266),(41,1121530463741804750),(42,589328375662899818322502107278),(44,1581239),(45,704545),(46,16980467937),(48,950373334117703831),(51,1013412182954844214),(53,296758128956378731826302703223449627836433),(55,1008889885924794401),(56,9187451443338951581810),(57,1013432524591038578),(59,23879015370789649801011222),(62,8781695127462417318031),(63,1121509570268962950),(65,139103321694361),(66,1490999),(68,8634089659020661194866),(69,1523827),(71,1425454),(73,37783211921946417352228890),(74,105563586183201),(77,14966071329),(79,1116976276444995614),(80,9150639005139001606187),(83,12281446446),(84,8228180197664971964550),(86,1491112),(87,71939794188743398680805580),(89,76171182081769100989030417),(90,15973810371),(91,15200680102428179562528),(92,12282282099),(94,309517351944682983435171766286),(98,136901748514985),(99,1071980968410489001),(100,539789010548616072404778049552),(102,55),(104,16712081584),(105,18136064199188913963876366),(107,2031811),(108,1134986279256989775),(109,15235211431),(114,41377191009803034058568380379126218800),(115,309519467786282299260091490318),(116,390660774542806199975480254115423709274138),(117,7600923335263932358715),(118,15704965226),(119,12282355735),(120,116558434312331),(121,1085495618603532402),(123,136905372762280),(124,136352327688256),(126,12215058455),(127,8265145767595819016335),(129,16644923619),(130,136353267212366),(132,86745039536134485736423450),(137,7464223873909382364845528995692578),(138,1103510017045618802),(141,16644685902),(142,9187455943087939199110),(143,136901748514982),(144,136901748514995),(145,166029410197518),(146,5111761503278835211111109202722984),(147,5050916746418396251843886842601526),(148,8634004010904221769771),(149,41875428490876228158232383763681501216),(153,75262347674063152295305270),(154,950373333110808606),(156,864793393506025505),(157,129203019341938),(158,136903090692231),(159,50180385222982426264936842372453842978),(160,1058459173270896754),(161,68917073743771113484394641),(163,86446239720617418101612566),(166,97868011864178),(171,1080987620459036702),(172,19647221536763092773609498),(173,129205905178738),(174,8302034752696185471131),(175,68917073752786559076343953),(176,626470506440742850863935537266),(177,873798942822842502),(178,96718677764131256539545629),(179,1080969473349779489),(180,8670996654669233143922),(181,579412157421000061594535968782),(182,12765556771658043711519),(183,56524034345510701504708722),(184,1008913531800797217),(185,123160269160512),(186,124258706972807),(187,120410416431302),(188,16644964464),(189,942113),(191,1071977121730191495),(193,56825306493165181198278796),(195,113812004331655),(198,1116976278525190177),(199,2031731),(203,1117015865775808545),(205,450593),(206,75264413984149777064788022),(208,4766908530817115286564888622915607),(211,125359426887848),(213,1071984819721068686),(216,8634008573885799587975),(217,83572547919905),(218,1062978719575564427),(219,1008902535140999201),(220,123158188490785),(221,8855301948774091194429),(222,1581171),(224,27506087995559712257204246),(226,5111746641952664570096724385988622),(228,10201489432),(230,9298276029017134923869),(236,9298140900131283918875),(237,94905288935630121780789279),(238,122059683872969),(241,2312459641489936854962546992660494),(242,23757471843),(243,11585118263981107396634),(244,873792345753075846),(245,873796743799586950),(246,124804368777350),(247,1076463127560872050),(248,9298212975317508284491),(249,37782510941182860168790047),(250,14905419600110310195234),(251,16711753881),(252,616563056637876647259539759119),(253,9187487468283786698841),(255,123314123386405015691821122),(256,113811735674913),(257,1324087979945549830),(259,1004398935513636999),(261,67707963330606158870315041),(263,540467693036642349),(264,309512515282083773737479692314),(266,9150566911256583331915),(268,819750800968704134),(270,16107069552),(271,136904768757913),(275,16980123835),(276,71939314447281846440288422),(278,1121496370290016305),(283,999901933895303246),(285,136349911769116),(286,1121528814340161742),(287,343044507442738779007729504566237886537760),(288,139103321718941),(291,124258102993071),(292,9298023806543120015419),(293,842273747377438859),(294,122610244763801),(295,589330490729569215776520609926),(296,9187523509180333392066),(297,102266259726474),(298,128654538793098),(299,128655344099466),(300,1053944579064422538),(301,123709823868961),(302,8265006116423945207841),(303,67707483715237151939543073),(304,129758144053362),(305,91282533294896190184472590),(306,132506453467311),(308,134155586912370),(309,12282355763),(311,264946673867810079443064709137),(312,11142342363015744405542),(315,67103168446958964111982731),(318,16644784218),(319,1117015865776078881),(321,1071985919098699944),(324,16711950537),(327,539804426566754242984521318514),(329,34153888587224431340994577),(331,117269494288334069109948482),(333,1017933374499733618),(338,134154512908402),(339,15772442738),(340,7158178972145177116786),(343,15705333875),(344,1032479775902164654429017956383),(345,10588994084000791658528),(346,940910601039015841510602686524),(348,38883691791175883850779100973625475094),(349,16443138216),(351,8301958157414907936913),(352,1008919572671488015),(353,9187491981232015016105),(355,102816619585650),(356,100617327632498),(357,102816350888050),(358,124258908258418),(359,1139547610962870386),(362,16980492513),(363,76473745596118425776169105),(366,1139547609016713330),(367,842266599142613106),(368,5111746632278970337649590316302358),(370,134705409581170),(371,125358956675186),(372,124808731189362),(374,134705409843314),(375,139104933027954),(377,120410819158130),(381,119860928594035),(384,8276094665860160089353458796740640),(385,16711606440),(386,120410684416114),(387,2914887322415409610766),(388,134704335839346),(390,136905641074802),(392,1017928977057505394),(394,9298276030116244635762),(396,75264044999740252650471581),(397,1139547610761887858),(403,1099002568859426930),(404,76171477279253468930523250),(407,136905372328105),(408,2312459641489936854962547059843086),(409,16174669993),(416,8412728726838417309878),(418,8781650092015765274763),(419,1139531114798792861),(420,105563586428961),(423,68916963058804721269842059),(424,102816619552882),(425,129208187142258),(428,124259646742642),(430,1085468127255666827),(431,1139547607406141609),(432,124259109585010),(438,129758144315506),(440,1139547610090717298),(441,1099002568523808882),(442,136349643104280),(456,14794739153262386675778),(458,1080966727188471920),(461,124259378307186),(463,129207180632178),(464,8191345281052122964082),(467,16644571200),(469,102816619511955),(471,9335169525961721348211),(473,1121530463406276722),(474,113263121064070),(476,1914073277308387342),(478,9298240006266491060338),(483,16644243480),(484,61149599567608199656958045518241062959),(485,559615093345517799776568885302),(488,1135043460707270770),(489,1058473469606953074),(492,113261912186958),(493,626466576841461219968848846962),(494,102816619225202),(500,102816619479154),(504,981897982156300426),(505,1053955576194228362),(507,1053962173398212746),(510,1139547610694467698),(511,623994323983066649779528654878),(512,1116994972370542650),(513,102816619503730),(514,138555109695602),(515,1134990677303369817),(516,139104932921458),(518,708163969013839111175342243872),(520,2031784),(521,8338874179505261527154),(524,19647258430245742634549270),(527,1116976276310319127),(529,1139547609687883890),(531,96721223730091791860858912),(532,139104932790386),(533,1071977672291770507),(534,8191345281055680200843),(539,8043465012764586795031),(541,56825417187140972361957516),(546,1080977172749623354),(548,1080977167783157775),(549,986402130398109811),(551,129206173646962),(552,123709890822174),(553,1121525511576952946),(554,7637672708777528352904),(555,134156190892146),(556,136904365760681),(557,1017933924591100018),(558,12802450262551355957273),(559,58639839069350577887559794),(560,119860996235410),(561,13577312604388730609711),(562,70730351792736862601855090),(564,58639839069354975934070898),(565,107214867447922),(566,842273747041992818),(567,16376160370),(571,119861331779730),(575,596759038582136555364144447682),(576,19647258389713345988214801),(577,1139547610493419634),(579,70730351788226114403811475),(580,123709756252313),(581,73752592536779443454320793),(585,120410416431246),(590,9150638968849547518027),(592,1117015865373171770),(595,119857236893723),(597,19646778751849431402987537),(598,123314123386405014953541657),(599,986391134678147211),(609,70730536273670254154342569),(610,7343049349592778218679346689310730),(612,846779546565034098),(613,138555177107571),(615,1135009371148263485),(616,15302320296),(617,76473561128674390548431036),(618,102816619348082),(620,1139547610224590962),(621,130872971697813208642609166),(623,8633923006042635354226),(626,139104932405362),(633,16107044919),(634,777497074875311477968066723887),(635,16107618416),(636,136905574121561),(637,1026918033564770443),(641,9150666048727065870478),(643,2028478672963555933725056765018140),(645,1855551773738893372),(648,856729468851143229779579912251),(650,792357796324581029851909455904),(651,8855491110951476633678),(653,1491059),(659,1139534415615557826),(660,131956496654414),(672,139104932995277),(684,1080987066072694873),(688,16712081603),(709,16107503728),(719,8412701688745696755869),(724,1053965468308422745),(727,14508844018487257410486286),(731,1071985919098724522),(739,86441406191734919298015257),(745,138554573168874),(747,9298280541963685757149),(769,9298239962829606887517),(780,86441553765684210439553055),(782,60754426100887966954143883),(783,80273610948723),(789,12885844032),(791,14508844018487257410486289),(792,16644177936),(799,2312459641490674747247342876098591),(802,16712081457),(803,136352327458880),(804,453120210480749292626196684832),(807,1080992561818869790),(814,1071984269831291080),(829,14351864145614343323654),(832,14206428078128464511811598),(834,14942159955973048975366),(835,15089733908562725388294),(836,15089887040847405711394),(838,3514655),(839,3547451),(841,1008919579114192929),(845,3449113),(855,16711876775),(856,3547423),(860,10551803340134145040398),(861,1801505829296980022),(862,3579078226246335963158),(863,9187564047074604990664),(870,3481903),(872,3547439),(880,3383611),(884,1053925883809448025),(885,27506087995559712257204238),(886,37389040611205208690875883326982537230),(887,80273610948675),(891,91282754745906969293742122),(892,3547457),(895,14647165200672710262850),(898,14942313105852063088706),(899,15052993570294320398402),(902,9298275991627162722397),(903,11585037196439035723823),(907,52174511276858908223245567086349860904),(909,3481935),(910,3514703),(911,708167595791243854139286085654),(913,23878019120503932116525078),(915,3449175),(918,12802603372845937917984),(921,3514715),(923,127558516924591),(929,1080944184179867760),(931,9150666048727602815144),(933,12282364079),(934,123154966519841),(939,2973999),(941,8855491099955487432747),(947,91281500304216125042147366),(950,13355924648406880313355),(951,125356071018663),(954,297140974714950986839901093940),(958,837753100084912186),(960,26296350451642499535708185),(961,119860996235443),(963,3416445),(965,16712016099),(967,3383659),(971,927843781712404495),(978,15302287528),(987,229),(1004,1080969473349263407),(1011,12282363950),(1012,136904365957321),(1039,616563056342643179739413627014),(1049,819735405792378934),(1051,309519165923766780675810918429),(1056,1053945679448522926),(1058,1957934),(1060,1376342),(1062,9298212957725321977899),(1063,132506319249577),(1065,8633918497494601515146),(1067,104576695564619044209549341),(1070,12282290222),(1075,16912810108),(1083,1794255),(1087,16712106153),(1088,1818670),(1089,9187523497083960484006),(1111,12987070831177367224352),(1174,15302197415),(1198,1053965467771609194),(1209,11585118260681968443421),(1210,1117015866715603057),(1211,1117024664017289336),(1213,3383583),(1214,10588940040805330313248),(1215,1071978770997797003),(1218,10551947470165694996502),(1219,708176663915671775896394014742),(1224,8264979067335235330075),(1226,3383599),(1228,623994324130717167960246534278),(1230,2892091),(1231,8228121655819296432294),(1233,16711876791),(1237,68917073752772812697968785),(1238,34156139382775536758947882),(1244,68916963058801972490772634),(1245,75264524164654729448087584),(1246,11806425149669892284448),(1250,12282380311),(1251,864770300876431424),(1252,10551947470165694996494),(1253,86441775180659589822799886),(1255,16644489303),(1256,2031798),(1257,11142315338119512449038),(1261,9298240005718076661856),(1263,1121528814138826838),(1264,109962371203209),(1272,19647258394216945615552526),(1275,1121520017172856985),(1278,132504104542368),(1279,309519165923766780676683456544),(1280,6369290704535133481679323430084634),(1284,3416379),(1285,2580767),(1288,1135013221453004956),(1291,34154552733070276633559054),(1292,122060556427459),(1295,16913465468),(1297,1085468127255675049),(1298,12886392896),(1299,1490974),(1302,100617260753046),(1306,16644833376),(1309,16644522042),(1310,2031646),(1316,29319845722916825407553568),(1317,100065759387672),(1321,8191345281055344517259),(1325,19647258394225192422604814),(1326,15973753039),(1327,3416411),(1333,114852565058373786924490781),(1334,6369256027706776000641441565368346),(1339,127556637876399),(1340,100617059385486),(1341,999912929012080779),(1345,15973507238),(1347,13356005721448724906026),(1353,29319845736439718850330655),(1354,684626315781464088),(1358,131951059656734),(1363,12765561280206010277919),(1364,1634842402890383392),(1366,1053965470992777249),(1367,14056981996249688064074),(1368,1008926176184057889),(1369,138554371817676),(1377,896306371543924372040243961903),(1378,19647258394225192691040270),(1379,105563586494497),(1383,1071985919098314891),(1388,878307482668359705),(1390,97022716900882642953830431),(1396,8781668105863512318086),(1398,3416427),(1400,1121515067424448672),(1402,122060489121946),(1403,20771479611373918284407259527203119136),(1407,1080959577744744497),(1409,14020088508102268911676),(1411,999912930287149198),(1415,16175055055),(1416,9187505493132019597506),(1417,7084387452663326171179),(1418,8412728729038447247554),(1420,136903694622889),(1425,119310837670022),(1432,16174678185),(1433,1026924081684218010),(1434,999919527894032538),(1438,1085469776657129530),(1440,1013431976714576017),(1441,1292566082363932698),(1442,8377184878184582828580199610146858),(1443,70730351792736862400528588),(1445,23879015370781403396653070),(1446,13356005721448725102666),(1451,1022419930287661190),(1453,136902486646953),(1454,136904365695145),(1456,7158178969948368552070),(1457,102815746965565),(1462,1008928376147591222),(1463,100616656593031),(1468,1053962164874338334),(1480,999919526887243932),(1486,1925342),(1487,16711876777),(1496,66496823744058005491163275),(1497,1058469622188753101),(1499,1630427866926506058),(1502,16712081624),(1504,16175161566),(1505,136905573965977),(1509,123709823869144),(1510,123709823844559),(1517,1974494),(1520,1818831),(1521,12281298967),(1525,8296213655892576140887563882840074),(1526,123617277192009961460531234),(1527,1071978770997559371),(1533,66498742345056558871937164),(1535,8043708243427744768027),(1536,11806353092076122865689),(1537,14020088509751939129436),(1544,12282306710),(1556,130857051955366),(1557,1139516821147566234),(1565,138554640253129),(1567,7969948290934929301640),(1568,9298244511517399384267),(1569,8412710713539151020189),(1572,8781695138456325701800),(1573,1139544862318362829),(1580,9187505488733100589209),(1582,11806479192865622130720),(1584,11806479192865622065184),(1589,1080977172481187894),(1594,136905573990601),(1597,1067475172176052429),(1601,262473514905463726972644950026),(1606,1071978770998051017),(1610,819734304602578998),(1614,1080963972637048849),(1615,1080987069697146934),(1616,1080963972637253686),(1618,819734303528837174),(1624,453113559839192391425502478367),(1626,114859759342597481028821024),(1629,8412728729037172129949),(1632,11806208973589042167833),(1633,1000285777286411089550051131417),(1634,12215189558),(1639,1071977121730609294),(1641,71939720181062681064751242),(1644,927841582420713487),(1648,8596975459854200217740),(1649,837748703112060986),(1659,123157516910679),(1660,19647258443765338347929626),(1665,12282355862),(1667,8781668101465398689926),(1670,71939757254709658328088714),(1683,122059683872910),(1687,1013430876934185105),(1689,1080977173152276544),(1690,1080987069697228864),(1691,113259361722383),(1694,123158188392481),(1695,123152886259742),(1696,131956429406238),(1699,1080966175620202523),(1702,14631223386),(1703,16912924796),(1705,113257281757214),(1709,927847080649941007),(1717,23878683284360327426474001),(1718,837748702038319162),(1720,113259362263070),(1723,12886278208),(1724,927847086019190848),(1726,824256600088977543),(1729,1071980969953902726),(1732,121510666330258),(1737,1080983771161567322),(1741,27381350499),(1744,70730351788228314701971594),(1753,1139544862251368636),(1755,62568405207193859814269073),(1760,131956429406352),(1764,1004399485672153223),(1768,1013431976446140561),(1784,13355929156955920621615),(1789,8043735295270669844679),(1790,8043708269824413597895),(1794,123155503849561),(1795,136354475475033),(1803,1071953480082833547),(1804,131947905540126),(1809,1843407),(1816,1818799),(1817,869294795520090166),(1818,123709756276893),(1823,123159866613912),(1824,16712081644),(1826,16175055023),(1831,8781704123664945242278),(1834,12282093703),(1837,1117024657037074511),(1842,134700376170642),(1844,10551893420373096783894),(1845,12282380463),(1847,70730536269184798213693594),(1849,13355924648408021327914),(1850,9298244511517399384205),(1851,15101288623),(1853,1013430877135913114),(1861,1859752),(1867,15101190319),(1870,106113610686494),(1874,86441406191725022686732313),(1882,125356607856775),(1887,100617260589203),(1896,942110),(1906,100617059377302),(1907,15302221992),(1909,13825802318),(1912,16712106225),(1913,139104932995265),(1920,8633913996085943459883),(1921,15033761888),(1926,225322920576877649162462814222),(1935,12322780866295170981919),(1936,11806425149670160719904),(1939,1621361843598065703),(1941,23878056036510077672480790),(1947,109412398870107956040917039),(1958,122408351372412926619615298),(1962,123315045737123898500644930),(1964,12282175623),(1967,122059683405959),(1978,136905574064281)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574829 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x236422780a10955 0x21e01086350c62 0x5943d080b3114d 0x310c15c82e10a2a) (w 0x175c1d687d9162a 0x21c214844f0f6e 0x1c9c37884970932 0x65404786ab12f6)) (q (w 0x20404e80a500ca 0xe9402c844d070e 0xfac249802107d6 0xf1422a8d3c80cb) (w 0x664100834f0a1e 0x1edc29c805900ca 0x1942f4842a80cb 0x14e413b80210c72))) (q (q (w 0x184070813501ea 0x2ce0e18bb080cb 0x11b47118b610051 0x4c40598147046e) (w 0xa20a3c4170322 0x50c11b81858496 0x6120a1c7b70042 0x61620b82371c46)) (q (w 0x28ec03480b30a21 0xa43298a79126e 0x702059c09d0a6e 0x194c49b8a3b17de) (w 0x6be04e847b089a 0x6ba100ca011475 0x164059865304fe 0x18d40c285e908f6)))) (q (q (q (w 0x113423e84771a5e 0x11841ce809d0286 0x105c1c38d8905f6 0x51c329827e8167) (w 0x16405987350d62 0x11dc697863508f6 0xe7404e814308fa 0xe1c6c482fb08c2)) (q (w 0x11dc5e640b3882e 0xf3c0e041439b12 0x23c13e8a3b010e 0x21e02c8a7b12fe) (w 0x140c0a3c2e91cd5 0x21c01484210426 0x16469e85e9089a 0x1ac24f8c82810f))) (q (q (w 0x28d455389530382 0x128431a827d0c62 0x1aac52f8727092e 0x84047871f0d52) (w 0x113420b808704ca 0x119c02883a505c6 0x1463db80591a7a 0x105c11b84210309)) (q (w 0x1ac329805080d7 0xbec23d80b30286 0x3d4032847708c2 0x38401a810f026a) (w 0xe1c0b1405180c2 0x384030803500a2 0x3840bf811080a3 0x133c453406180a2))))) (q (q (q (q (w 0x17a403040658492 0xcc004828e80c3 0x144088802d006a 0x184230839d05f6) (w 0x261c46c402d81c2 0x1f5c57b87c88067 0x16a43be84070f96 0xe8a01ac5590946)) (q (w 0x1edc3b740518f6e 0x1ae3db8b1080c3 0x175a043c7b70651 0x1edc00940b38f6e) (w 0x363db800c8027 0x3162088c7b71885 0x1edc3d241358f6e 0x5fe3db83da8287))) (q (q (w 0xc620c2c7b71d69 0x1edc4d541af8f6e 0x92e3db8ee68493 0x26e213bc7b709a1) (w 0x1edc599427b8f6e 0xa3e3db8b14851b 0x134a14ac7b71975 0x1edc17342998f6e)) (q (w 0xab63db859e853b 0x207a15bc7b71259 0x1edc26c42b98f6e 0xb463db847e858b) (w 0xd3a128c7b704a1 0x1edc02a42d38f6e 0x5a63db816880ab 0xb5a07bc7b701ed)))) (q (q (q (w 0x1edc0af42d78f6e 0x3ce3db80f282bf 0x7e20d3c7b7034d 0x1edc13241f98f6e) (w 0xb863db84fa84cb 0x582173c7b70681 0x1edc0d541618f6e 0xba65f683668357)) (q (w 0x3c820c2c185023d 0x22a461588c316c6 0x4c42d382390486 0x1bc45a681931202) (w 0x1b3c4ca8aed0d1a 0xbd61c0837d0d96 0x3d417882fd1119 0x2d8c4f842fb83fa))) (q (q (w 0xbee61588c305f6 0x8dc09e863311f9 0x18f4470430f91ba 0x1bbc187888d0633) (w 0x23940a9853902aa 0x23741bf837d099a 0x64c3548a5f060e 0xbd44e988a90262)) (q (w 0x274c454827505f6 0xbee17a82730472 0x14446863309a9 0x6542f980f505e2) (w 0x1d7c3c786b10ed2 0xbec48085bd169a 0xbd44e982751152 0xe2c1c6838106fa)))))) (q (q (q (q (q (w 0xdf40b642f1871e 0x6bc474416d86fe 0xde44098095035a 0x23a217ac1991186) (w 0x18d447e42fb8872 0x30a4028830d060f 0x2ecc21686ef042e 0x238429a837908ae)) (q (w 0x2234153845b0bc6 0xf8c686430f8632 0x56c614803700a2 0x178c1bc86ef042e) (w 0xc6444682a708b6 0xfbc5678e7a806f 0x178c18782f3006e 0xfbc141430f854e))) (q (q (w 0x14246148037041a 0x178c153830f051e 0xde18c888d06f2 0x204c04a809905e1) (w 0x29aa178c85302a2 0x30ec3f888f5155e 0xa3c286850f1202 0xe041bc837d09d2)) (q (w 0xc6444680591186 0x294c178430f91e2 0xa444788237058e 0xc6444680591186) (w 0xc6c48042f190de 0x144d685bb0b7a 0x169c3af86d104e2 0xa4417888a90486)))) (q (q (q (w 0xe2c1c6838106fa 0x223402c88c3071e 0x23f4478886f0632 0x213c176865085e3) (w 0x162472080f718f6 0x23f403582f111ea 0xdc1878bcb0c6a 0x14d418c888d06f2)) (q (w 0xde29a8e3111c2 0xbea178c87711b9 0xbc647a82f1006e 0x3ec03b430f97b6) (w 0xdec437824d0f96 0x99429c88dd06fa 0x6b417888e1061e 0x223402c88c31026))) (q (q (w 0xde01b88e90632 0x1de47e863511c1 0x1e0c1e8424d977a 0xe7c2e68e41010e) (w 0xdc1bc82a702d2 0x1e3c285424d849a 0x21bc19e8df10c2e 0x100c19788a91de2)) (q (w 0xe0472085bb01ee 0xc6444680591186 0x1dc12688f11202 0xbc62c48408849b) (w 0x23d203bc24d00ee 0xfa2126c07705f6 0x223401b803d0aea 0xc3e33c82fb8632))))) (q (q (q (q (w 0x107447481f91025 0x2d343ae871d0872 0xdf41bd82a711e2 0x23d418c888d0702) (w 0xb5412641f980ee 0xf417d81f91202 0xc3c01b8319111a 0xb7401682f883f3)) (q (w 0xc6444688dd058e 0x4480402d83f2 0x23a440981ad005a 0x238418781f90a52) (w 0xdc47280591186 0xc64446831700ee 0xa72016c8e1060e 0xbd437541f988a6))) (q (q (w 0x334c04084211026 0x239402c837f06fa 0x223401688a9006e 0x91c22c80130632) (w 0xc6444682130bd2 0x125c0d584f88027 0x39ac39380f505ca 0x8e42d387591a06)) (q (w 0xdf41bd80a514f2 0x22342f4837f0702 0x6a43d141ab8632 0x20405188130dd6) (w 0x23c400981ab19a6 0xdfc1be821303f2 0xdc47280591186 0xc64446802d1152)))) (q (q (q (w 0x204a009c8e10bd2 0x1d7439981ab82da 0xe041be82430b4e 0xdc472802d1152) (w 0x144164836083f3 0xa0c1f683e10dde 0x23c415387e908b2 0x17a4009886f03f2)) (q (w 0x238431a88fd027a 0x237418c888d06f2 0x240411c81e68027 0x164461804514f2) (w 0x23a439a868f028a 0x21bc03b88f50872 0x5b4398871b1e3e 0xb4454803711ca))) (q (q (w 0x22341be837b0026 0x6aa03bc8130632 0x20420e871914be 0xdf41bd801300ee) (w 0xb4454803711ca 0x4c31c88e08027 0x62c0e38e648027 0x8bc15b402d8312)) (q (w 0xaea01bc15b06a6 0x16dc0288c29041a 0x153203bc2a70bc6 0x4920b6c0430cce) (w 0x5b40438b9f01ee 0xa6c23080770826 0xf0c1f883730022 0x113c1308051075a))))))) (q (q (q (q (q (q (w 0xa9c2f185b702d2 0x37f203bc0370706 0x16dc0b4844f179a 0xe6401b83830bc6) (w 0x1de153807706b2 0xe0c1d683e100a1 0x21c32683d2824b 0xdc1538dfb04d2)) (q (w 0x2e7c14e416d80ba 0x37ec043416d82da 0x2bc1cb808782da 0xdc15385e3024a) (w 0x2ba092c36d00ba 0xe741cd8359179a 0x2be15385e3024a 0x2f341cc80f307a5))) (q (q (w 0x16ac02e839d077a 0xe6c1ac8077015e 0x21c01b40f3854e 0x94a043c0f300ba) (w 0x312414d803d0022 0xdcc11582790576 0x30a41e183bd0bfa 0xdc15385e3072e)) (q (w 0x1dc05785ab00ba 0x2974043403781e6 0x86201bc5e3006e 0x10ea02ecd0700fe) (w 0xb42a3829503ee 0x16401e835b00e6 0xc54030867900ba 0x44034805f08c2)))) (q (q (q (w 0x29741b98009002a 0xf41098258805b 0x17e01b825480bb 0xc9402f82090519) (w 0xa6c23084130656 0x17601b802d00ba 0x82412b82cb0299 0xdc016805d04aa)) (q (w 0x151c5088072805b 0xbe431e806680bb 0x360c01682df00ba 0xc24070802f0016) (w 0x14dc33b835908c2 0xb629a8327000e 0xc542a28b9f034d 0x82016c359005a))) (q (q (w 0x17646c802f8c6a 0xa6a02fc5910995 0xb1c0a8814916ae 0x2d0c0c8406187ba) (w 0x21fc17282f680d3 0x1de6a68459041a 0x195c2aa85990529 0x5a03fc0730976)) (q (w 0x2be02c80878c7a 0x68c40840e180b6 0x3ce0d987c90f42 0x1ac03c807d0175) (w 0x14dc0cc8677118a 0x47c513407d896e 0x1ac03c8bfb06b6 0x3cc03e81a5102a))))) (q (q (q (q (w 0x151411982310456 0x10c0cc8b190962 0xd6c08f808680fb 0x1f34035807917f6) (w 0x2c642a284b100fa 0x10c02d81990456 0x2c8c2be407d81e6 0x30c67089e10082)) (q (w 0x2ee25b806b00f2 0x4963e685370cee 0x30c01880750161 0x1242cc83cd0182) (w 0x15541868521052a 0x1f3409280318ca6 0xc2060c0730a6e 0x231405d80318a6e))) (q (q (w 0x1cc0cc8677034a 0xafa05dc0f30a6e 0x104058806301e2 0x1ac03c80c3017e) (w 0x2ec40a80310962 0x1cc079807d0182 0xec07081990a6e 0x2b643e6403181c2)) (q (w 0x81c08e4041902a 0x38401d853701e6 0x117c261406b8062 0x30c0c0845316ba) (w 0x10429082070092 0x1cc2aa8b1901e6 0xec329830d0332 0xc6070803100d6)))) (q (q (q (w 0x372407f825f0155 0x19dc0148e170502 0x30c0d4801a8093 0x5f40078015118a) (w 0x1242aa807f08a2 0x4bc61f812d01aa 0xc342cc82350466 0x194c57886af0cae)) (q (w 0x5c200dc0310332 0xa846db40498032 0xa40cc853b036e 0x6e018801b0976) (w 0x102425a878b06e5 0x227a018c42905de 0x5cc076800101ca 0x39ac01c8d4f0c7a))) (q (q (w 0x8cc3288b5d05ca 0x1dc14282a3053e 0x8a45ad406b8036 0xc403586770412) (w 0xa4229853b0052 0xc425d8b9e8063 0x834441857c8063 0x9a035c5910cee)) (q (w 0x1ac01c807d8c7a 0x1fe161853700e6 0x1ee155807d00f5 0x1ec03ec07d00e5) (w 0x2c8c00483f7082a 0x1ac2be82510072 0x14dc02185d3016a 0x195c2a2822b0cee)))))) (q (q (q (q (q (w 0x49a03dc07f0466 0xd6c1f480390c7a 0x27f473a807317f6 0x15242a284b100f6) (w 0x1fc11582330cae 0x10c01880770cee 0x67425f407b806e 0x227430b830d1806)) (q (w 0x16440b486511566 0x13bc457873d0f0e 0x19dc44b888f114a 0xe431e8e3f0932) (w 0x1ec018801b00ee 0x37c15c401b89ca 0x834608813d05ee 0x19dc2c880b500d6))) (q (q (w 0xc403d8e3f0036 0x1e3c739401b973e 0x1c5c4ce88ae8063 0x3c843ad80351296) (w 0x88c107874b011e 0xb8c62e8c61050a 0xcf418b853d00b2 0x1e1c3278664806b)) (q (w 0x2a4c4dd80350de6 0x26c2778641067a 0xd602c853d02e6 0x18d432d8a931052) (w 0xac03784ef0042 0x22ea03bc53d00b2 0x109c03b8a3b1de2 0x13bc331861708de)))) (q (q (q (w 0x14f402c802b00de 0x1cf43c387450df2 0x1ee00d829c80ef 0x130403b833d1476) (w 0x1de29e80590056 0x1fe01e80db07d1 0xe4203bc4c100ee 0x247435d87d10952)) (q (w 0x26e009853d1c0a 0x196c04d80350001 0x156421f83bb05c6 0x381c260801b01ee) (w 0xac03780770a86 0xd6277853d00b2 0x1be32b822f023d 0x1a203bc75b0b4d))) (q (q (w 0x4ec3ad815905d6 0x22ec41281310c76 0x11c0a981bb1002 0x3afa04dc14b11aa) (w 0x23c04d889f01c6 0x2ae29a815e8137 0x13da05ac05909ed 0x37405a809b145a)) (q (w 0x1ac2c5409b81c6 0x2ee29c8179016b 0x24c53b875b011d 0x259c1d6858f067a) (w 0x121430b82ef00a2 0x5e415383f309d2 0x2cd427384e1054a 0x6418282c908b6))))) (q (q (q (q (w 0x235445d809b0022 0x227c05d821d00b2 0x1dc047409389e6 0x163c3c28a770f1e) (w 0x4441e78663075a 0xe842738da109d2 0x185c2ab80110032 0xcf422d82a712b6)) (q (w 0xb2415282ef12ce 0x235404d8179060a 0x1c5a03bc8bb00b2 0x1a3c1b483670446) (w 0x14e405a40bb8df2 0x87427b817900ee 0x214a03bc0931a8e 0xb3415384f7072a))) (q (q (w 0x2c10e82a9060a 0x1dc04d80110032 0x1de0f786788017 0x27da049c01b034d) (w 0x4c342409b83a6 0x3060098686816b 0x1bfa06ac01317d5 0x4c38240db8026)) (q (w 0x37e009870681bb 0x1dd2070c0130cf5 0x4c28340e38026 0x3c60098f4c81cb) (w 0x7207bc0131ea9 0x4c256401d8026 0x47600981fe81ff 0x3a2092c0130601)))) (q (q (q (w 0x4c14b40e98026 0x49e19a84c88027 0x38ca030c06108d9 0x164015412d80b2) (w 0x4be2ee86be8057 0x2c3a09dc5e5049d 0x2744e3413d8a72 0xfac46685e9199e)) (q (w 0x52609e805911aa 0xa3c31a828911b1 0xfac01084e3002a 0x16429c8417046e) (w 0x97c30e41498292 0xb4c287874d0076 0x2429c8199012a 0xfac24940118022))) (q (q (w 0x5361f581dc8297 0x27fc4ae41538a72 0x2bfc562875b109a 0x138c2748081013a) (w 0x124c047853907d6 0x29ec032840f036a 0x54c0bf82d300a2 0x4f420b8237002a)) (q (w 0x139c17981490022 0x16429c83eb09c6 0x4f61d683448023 0x138c008814d051d) (w 0x4629c83eb002a 0x208c3d9848111a5 0x18e0318d268293 0x461f585390022)))))))) (q (q (q (q (q (q (q (w 0x294583414d8116 0x532052c3eb0a72 0xa3a008c0110896 0x29400a8539027a) (w 0x14e427140a58bd2 0x3272052c0a507d6 0x1e7420789d11c82 0xeb431e8051112e)) (q (w 0x52c04e801502ee 0x11e40088039014a 0xfac29c84e709c6 0x4629c83eb00c6) (w 0x14e46a7806b10cd 0xa542aa4063943e 0x7c40ec8b4a813b 0x4f60a7827a814b))) (q (q (w 0x191a0a5c40310cd 0x6320a6c02100b2 0x2820a9c0210c6a 0x107c01b806919a6) (w 0x240a9818f0c6a 0x395401085350cee 0x28f47ac8145042e 0x10c0a68a1f067a)) (q (w 0x3d44f840099476 0x14d4004827c829b 0x203c2e387c68013 0x193c0b54153915a) (w 0x18e4049415996f2 0x2600480210a6a 0x85c1f482170171 0xf5c3b640098012)))) (q (q (q (w 0xc7402b831e82bf 0x250412487dc80af 0x11c0b381ad034a 0x11e46a882511ee) (w 0x203a0b3cb1311a5 0x236a0b5c8a7035a 0x238a0b6c82b035a 0x11ac0f441718c7a)) (q (w 0x9642f18d0c82ef 0x7b431d888f048e 0x5f60f483850706 0x5f40bb824704a5) (w 0x5de0f4838303da 0x5de0bb861f02dd 0x7a40bb81711065 0x14d40ae8af482e3))) (q (q (w 0x286428c8b9082bb 0x4e221801282ef 0x17e02f80c506bd 0x7d44f882670cc9) (w 0x25ec3788cb517da 0x3160ca86a90f0e 0x22ca0bec3e504f5 0x5b44a3416b82d6)) (q (w 0x5fe0c688d882db 0x6c206fc68901bd 0x1640004181830e 0x381c0e4807a8313) (w 0x63602c8a4a8317 0x62c29c81fb0fa9 0x128c424418b9c0e 0x1264703806f0316))))) (q (q (q (q (w 0x62c25180390042 0x8403788488317 0x2e7c0c58f0280df 0x1ba0c5ce070932) (w 0x146c31c818f0932 0x1bc401886e880df 0x8e419a83670206 0x232403084690626)) (q (w 0x164004855700e6 0x8448c8007120a 0x14dc29a8039124e 0x62c021806f080a) (w 0xdc24e81c08063 0x27c0378401091a 0x14d449b8537122a 0x6244b641918316))) (q (q (w 0x14d425289370086 0x3ec0c889cf062e 0x62c01884a5013e 0x27e29a80928063) (w 0xc20c4c18b00de 0x62c03785350126 0x273a018c189078e 0x12940bf819180b2)) (q (w 0x24a0cec03100b6 0x62c29a819d00de 0xc41ba805a80df 0x11a2018c18900de) (w 0x3d426a406f86aa 0x1bc3fb86bd0127 0x61c08180351252 0x238c018853b1032)))) (q (q (q (w 0x63c0108919000e 0xbdc16480a8806b 0x31c106874b05fa 0x19dc08181750822) (w 0xd8c19c813e8153 0x28ec04782010142 0x43a081c86112a6 0x6046818e6b0592)) (q (w 0x2a617180a90206 0xce41df822501bd 0x2a420c811706d6 0x1a6c36686f11982) (w 0x25ec27684eb1412 0x2a4c35486ab0d5a 0x254c4308033028a 0x18d413e8a3b02e6))) (q (q (w 0x63c29d80590062 0x2012054c03501f6 0x435e814b00de 0xc5c02c863504fa) (w 0x2a40c3803d0712 0xc429d8a3d01f6 0x396a01ac035031e 0x58472d403d84ca)) (q (w 0x14e448a88ff0cee 0xa14598841080df 0x23c05080990b5e 0x14e448a806f04ca) (w 0x25dc493882901f6 0x2a601a8539031e 0x1cec66086890249 0x25ec143828b0de2)))))) (q (q (q (q (q (w 0x3ec04c8ea513e2 0xf404740df867a 0x22fc054806301be 0x236443089530062) (w 0x20a429c891500b2 0x300201ec927006a 0x137a054c9f11986 0x13fc06e80a9066a)) (q (w 0x10cc378873b0a86 0x264752897b085e 0xd1c4028351011e 0x2364430895300de) (w 0x3ec29c891500b2 0x1be16389271052 0x3c40a881270151 0x1bc439d85430e1a))) (q (q (w 0x264752897b0866 0x1bc0318351011e 0x245441480fb007a 0x249c4a9886111b2) (w 0x14e402c818f0062 0x100c4244031806a 0xc431a818f0042 0x6fc51a4031946a)) (q (w 0xc64e880310056 0xc429a818f006d 0xcd45548e72806b 0x18423485570472) (w 0xc4c31980070112 0x248402c80091192 0x844718919120a 0x14d402d8039124e)))) (q (q (q (w 0xd431c80078a6e 0x84c4cf403d8062 0x18fc658808f050a 0x1fc45f4063867a) (w 0x257c49b840500c6 0x14d4031c8a312da 0x20a429b89150086 0xf40bf863d11b2)) (q (w 0x6440188035000e 0x18d40188035000e 0xf1c0188035000e 0x23c1488f2a800f) (w 0x248c08f8e6b03fa 0xe409089df0063 0x8f401840358042 0x14ec0908035055e))) (q (q (w 0x8401c8677082e 0x1c02f88488063 0x1a01ec6390072 0x1c8c047405f80f6) (w 0x43c1d5823906a2 0x61408f82f903fa 0xe401082c7000e 0x24c02f8539120a)) (q (w 0x1be01e80390042 0x226003803d00f5 0x24e0e284910149 0x37a035c06b000d) (w 0x10e445d88591296 0x2a611f808e814b 0x14e4035c06b04ed 0x7cc00040df8112))))) (q (q (q (q (w 0x45e01380728207 0x37c00384e51989 0x49e01e806f0c7a 0x12fc0b48c3b1941) (w 0x194432b830d1c7e 0x1c2c88897111e 0x49c662863d02c3 0x45c02f85391122)) (q (w 0x37c037863d007a 0x289a06fced100df 0x17a035c06f00d6 0x17e03580df0a72) (w 0x9dc043406b82f6 0x17c003801b00b6 0x14d401d401b80d6 0x14a00dc05f0036))) (q (q (w 0x6c0038ef305de 0x1640b040078a72 0xe431e8891198a 0x1c29c801b00b2) (w 0x215a003c089007a 0x9c44887eb08ba 0x353431e8d4f01da 0x10c01b8039144e)) (q (w 0xf400d80590a6e 0x6a003c0070a6a 0x1e00387d1031a 0x1c01482130171) (w 0xf605a86c28037 0x146a029c9911255 0xccc6e0401b8036 0x2e005874280bf)))) (q (q (q (w 0xd4035c1211389 0x23244828819031e 0x18e400d85370042 0x19dc11e818e806b) (w 0xd4157801b0a6e 0xc40358020806b 0x63c31c8ed10c56 0xd4294801b0a6a)) (q (w 0x6e0bd851b0036 0x14dc33b800915d1 0x3415b8d828013 0x360068d828063) (w 0x6a018c6770061 0x42c0b8401b837a 0x3b945b7835d1446 0xa144cf4035800e))) (q (q (w 0x36ca035c2051962 0x4ec19a80c705ca 0x2dbc0358e6b0e96 0x9f454981cd0822) (w 0xac00d8635146a 0x99433b82131506 0x28ec01080070052 0xae29d801b00f6)) (q (w 0xac035c9cf0041 0x1be00d807a8057 0xae00d807b0055 0x1ec01581970041) (w 0xae0378a3d0036 0x1ec015805900d5 0x6c1a8402b8036 0x1c014802b13a2))))))) (q (q (q (q (q (q (w 0x1d1a015c01b00f6 0xc2037c2651d16 0x18f401040319d16 0xac29c803080f7) (w 0x81c0a08e4e8063 0x6c33b82090542 0xac29c80070052 0x1c014803100be)) (q (w 0x2242018c02b0a72 0x11b202fc1070342 0x7b40b7831109ae 0x42c26a40878036) (w 0xb1c2578d7d010e 0xac00380290036 0x22601889d1010f 0x21c01c863d1949))) (q (q (w 0x18f409940b58062 0x21c01c80070052 0xf640448031016a 0x21c01c802b0a72) (w 0x21c01c8cf70062 0x18d403140298062 0x840d380350a52 0x6c29a80370086)) (q (w 0x9b4053802905c6 0xa84261402b947a 0xac035403180de 0x28ec31f895e8057) (w 0x14dc31a811b04fa 0xa429a80370042 0xac04782e30036 0xae01089cf147a)))) (q (q (q (w 0x14841c481f700a1 0x12ec2aa802d0a3a 0x1cc0e380430056 0xae01480070036) (w 0x10c31e80271421 0x1c0e980590042 0xe2015c02b0052 0x14d403f403580fa)) (q (w 0xd4031c01b0052 0xae00d80290056 0xa400d809f13a1 0xc2015c02b00b2) (w 0x2400d8535006e 0x29c0d486310052 0x87a018c02b04da 0x240188f75022a))) (q (q (w 0x26014801b000e 0xc600d80350051 0x80424a83b90dc9 0x51419e83d503c6) (w 0x9f451d8a1f12be 0xac02d801b0c6a 0x26401480430a6a 0xdc02e82e3011e)) (q (w 0x2400d80290a6a 0xa429b811b0062 0x155408a802c8013 0x2425d8f75043e) (w 0x10c00d80070062 0x2601581990052 0x16c004806300f9 0x2600d80290056))))) (q (q (q (q (w 0x2cc0ab402d947a 0x10c00d8535006e 0xb425d85550012 0xac0cc8029000e) (w 0x1e015805b015e 0x1c5ed40099c8a 0x282413581da8037 0xa607789850d52)) (q (w 0x2e72015c1070041 0x72c120402d800e 0xd60038be08063 0x38c2021c01b02f1) (w 0xbc4ba4063800e 0x11450f406b8086 0x11651d806b0052 0x21343ed80830ffd))) (q (q (w 0x318478683130676 0x2644de8f2112be 0x114047863f0522 0xdc021897b0de2) (w 0x28ec171818f00d6 0x18645f18984808b 0x23a022ca3b008a 0x11408d406b84de)) (q (w 0x982022c9d104fa 0xb84669406f8b76 0x111c3dc80a30502 0x26f2039c5e90426) (w 0x23c0508291027e 0x109c19c833700e6 0x1ab44bd86cd0de2 0x23fc430895305c6)))) (q (q (q (w 0x234070801280e7 0x840478a930202 0x272c07a801f1a06 0x21844a280730066) (w 0x1140bc8a3b12a6 0x4e017802d0036 0xc474b806b0f71 0xcf419d896d100a)) (q (w 0x3d468180a0803f 0x25ec37089850642 0x257c00f84270de2 0x28ec017814511fe) (w 0x6c009803702f2 0x274413e8045031e 0x9240bf401380ba 0x18d451a863111fe))) (q (q (w 0x6a40d6809500b6 0x191c009818f000e 0x492009c01300b6 0xc2c344801f81fe) (w 0x1c33c4031885e 0x1160038c8c8067 0x23a035c50f04b5 0x1b46694073848e)) (q (w 0x282c100406d94f2 0x22fc09b833b0d72 0x47406e80c480fb 0x1fe247849b0a7e) (w 0x4a041c01b12ed 0xbe017808310ee 0x2162041c063011d 0x34ca043c1df04e2)))))) (q (q (q (q (q (w 0x1532044c8cd0036 0x122420f408d800e 0x28403e85af100a 0x5e431a80990522) (w 0x18c04780210236 0x6c009802f005a 0x38d411d405d80ba 0x4e203ec199033e)) (q (w 0xbc009807d1c6a 0x25203ec05d0332 0xbc02e807d00d6 0x2f02009c0350026) (w 0x3a40c9402f800e 0x11e003804680bb 0x7636881230039 0xcf40148add084d))) (q (q (w 0x242449589471282 0xb12035c8b311d6 0x1124073407d89ca 0xa64b38029011e) (w 0xcf421382b10de5 0xa421c88df122e 0x1f40358d93088a 0xa6009801b0116)) (q (w 0x106c175872d009d 0x259c08489cb130a 0x2612027c1450872 0x245c0a281090056) (w 0x31ac6c98445009e 0x4c00d808b00fa 0x84444b402b8052 0x22cc4958053128e)))) (q (q (q (w 0x22c03e80290056 0x310426e40298026 0x34459e8d6c8057 0x13e22288ad0026) (w 0x351c029c05d1001 0x252c42c84e90222 0x351c301805280bb 0x1c2029c94b10b2)) (q (w 0x56c614805105e6 0x10a40178999042e 0xa0c1f183ef02d2 0x178c153845908b6) (w 0xae003802a805f 0xac32e82ed1de1 0x17742c482f10166 0xbc1788c3b005e))) (q (q (w 0x1ae03e80128057 0x5f202ec43900b9 0x2c4038c007029e 0x70c06180bf007e) (w 0x10cc03f80a50fba 0x1ed4142828b00f2 0x14c19e8d6b158a 0x21644a589670eb6)) (q (w 0x10e41fc808f0132 0x26402e846500a2 0xbc0108063011e 0x22c009802b00d6) (w 0xfe0038029009e 0xa14524848f13e1 0x259c005833d1c2e 0x39bc735400b8872))))) (q (q (q (q (w 0x2040368cd3029e 0x8427485330016 0x2e00382130bd6 0xec40058147168d) (w 0xe641cb873714ee 0x150a005c0070b1e 0x2ec3a2842f00fe 0xcf4562828b050e)) (q (w 0x21644a589670eb6 0x1c5a029c4390132 0x57c1b380d51416 0x2ec5a2875f0de2) (w 0x1d24145828703ca 0x3dc19e80f1158a 0x252c4ad89670eb6 0x14c274809910b2))) (q (q (w 0x2c0478439000e 0xac035803f076e 0x841718013005e 0x2e014804f0116) (w 0x5dc12383bd0151 0x641c283930ac2 0xe240078383002a 0xa1405b400f800e)) (q (w 0x4bc2ab80d1168a 0x13a461d8007067a 0x245c04789bb0486 0xbc48782f11c8a) (w 0x21fc7754015800e 0x15c262401985de 0x1d2438882d903ca 0x13f407880db01c6)))) (q (q (q (w 0xad433084430a02 0x1bcc370878f0f0e 0xcf428b84270de2 0x544888019122e) (w 0xbc005890f1216 0x1904027808b001e 0x2e01484c10026 0xb0412186451589)) (q (w 0x244a3808f067a 0x23ac017893f05e2 0xcd42c782988013 0xa441218ac50812) (w 0xbbc031808f0582 0x3e475802f127e 0x38c07282d912e5 0x198423984350862))) (q (q (w 0x1bcc37087871606 0x276c19e84270de2 0x244a0800f128e 0x1304320802f127e) (w 0x242449d88eb1166 0xa4009800b0116 0x6c31e8c9e8013 0x3e00480210017)) (q (w 0x222444e863f1101 0x374200ac8951122 0x1ec00a4019800e 0x1c02c808b006e) (w 0x8e40378660802b 0x17c1d980690c2e 0x4dc5368343054e 0x1ae435487871412))))))))) (q (q (q (q (q (q (q (w 0xa644487eb19b2 0x3c0407e82930f89 0xff425d879d113e 0x229421482d71de6) (w 0x8431e80670052 0x16473b815d011e 0x2db404580150096 0x560038059019a)) (q (w 0x52014c30d1785 0x26a00ac00717c2 0x3046cd403f800e 0x2d0425b828e809f) (w 0x5a00cc0070032 0x16400a80538336 0x15e0038552802b 0x2d1202ec00709c5))) (q (q (w 0x1c7af405f800e 0x19e00381ae80c7 0x1bb2034c00704f5 0x1c243406b800e) (w 0x1be003823680db 0x1da02ac00700a9 0x1c09e4077800e 0x1e625d8056800f)) (q (w 0x98a03dc2a1011d 0x9b4420407f84da 0x1b6136806c811f 0x212006ce8b0019) (w 0x6464a409b80b2 0x16400a8a268033 0x19a04fcd35002b 0x78404340a18396)))) (q (q (q (w 0x16f41a58112810f 0x12d4179848a8147 0x17a402a830d0a26 0xe5c1688c4a80ab) (w 0x6544e48436814b 0x2a635c87bc814f 0x28a057c01502cd 0xd404f40a385b6)) (q (w 0x260048d40813f 0x54445800f1019 0x27a007c035019a 0xd400a800f0012) (w 0xd409488ac8013 0x3c0758cf8801f 0xd400a88ad17fe 0xd400a8d78813f))) (q (q (w 0x2ce21e80c88163 0x2d600a80131479 0x1fac19d897d0d71 0x2224013880d19b2) (w 0xd406680151116 0x22e4026806a816f 0xd440787971162 0x208c30c893080d7)) (q (w 0x33e4378824312f6 0xda05cc2911e42 0x1e043f7402f805e 0x229c40887c9015e) (w 0x2640544037802a 0x55c04640a99d4a 0x25ec20681530152 0x19401b8f210de2))))) (q (q (q (q (w 0x8401a80150852 0x20c05b808b005e 0x192057c009016a 0x2ee00a83350846) (w 0x33e402f80cf009d 0x24404b82430e1e 0x21c054807f1046 0x2654370840d02a6)) (q (w 0xa4479086f112f6 0x12dc14780bb006e 0xd405080ab015e 0x20c05b802f0042) (w 0xde0458009016a 0x143c14781f703ad 0x2d400a8057011a 0x18ba027c0370012))) (q (q (w 0x3c3e787a701f6 0x15e671800f806a 0x36202fcea51529 0x109c63083350846) (w 0x15c02f897b0de2 0xa3c6b8805f801e 0x2c402784b70976 0xd400a80370fb2)) (q (w 0x2dc045802f0042 0xde00480b50106 0x234a027c1d100f1 0x20446ad88cb0662) (w 0xd40668015114e 0x19429380ba80ff 0x129c05c4087802a 0x3c84378897b02a6)))) (q (q (q (w 0x2bc25b809f010e 0x8401a80a1009e 0xbc01b807f0522 0x22c00480b5016e) (w 0x1340a4404f8106 0xffc032806b0166 0x1fc1488015013e 0xd4214812b009e)) (q (w 0x2dc045802f019a 0xdc0418009016a 0x7dc0e3809c809b 0x15c15980a680cb) (w 0x15e01a8d370522 0x19402b8159102d 0x334214812b009a 0xdc03f82910042))) (q (q (w 0x2405a80b7005e 0x20c0278d370116 0xd46b8404d806a 0x15c293809280cb) (w 0x12ec032800f00be 0x13c69b804d096e 0xbc01b807f0522 0x20c05b808b0042)) (q (w 0x3e05a8009006a 0x34c3da80a11a8d 0x1d6c4b3833d1ad6 0x24045802f0852) (w 0x2354066889f016a 0x209448888bb002a 0xd400780830892 0xc0dd870e806f)))))) (q (q (q (q (q (w 0x3304143828b0142 0x1bc42d786810dee 0x1d6c4ad8a090d9a 0xbc35486ad12f6) (w 0x1f7431c80fb0b8e 0x2d400484bb0042 0x23544a580cd113e 0x209448888bb002a)) (q (w 0xd400780830892 0x2606b8003806e 0x19241b8833d1205 0x8401688f30c72) (w 0x22ac47b80730012 0xe1c1c1888f118a 0x33400a80030712 0x2b1a004c17b0007))) (q (q (w 0xd22007c06700f2 0x66400a8d3d00ce 0x32010c003016a 0x211442e87e700f6) (w 0xc00b8021006a 0x31d4088400d819a 0x60c10584f50232 0x1c3c0988335067a)) (q (w 0x37c43af868f0646 0x1f40b6855705ca 0x2ab4121803b0372 0xbe15e801502d6) (w 0x2b0c3c787690791 0x15ec03885811562 0x7dc01483b500a2 0x42c0f58075005e)))) (q (q (q (w 0x1a4c0b582fd05ee 0x16f47ac800d006a 0x1f40b6802d155a 0x8402381b90012) (w 0x2d406680170076 0x300a010c003002a 0x12f427486550c2e 0x53c003805d0b1e)) (q (w 0x2ac41e7845b04ba 0x3cdc56185a50aae 0x1d9c3658aed0f0e 0x90c2de802103fa) (w 0x5ac7ac802d155a 0x5b400680350d26 0x11c0dc800900fa 0x2d406680170076))) (q (q (w 0x540078003002a 0x1e00180b50332 0x205402080790025 0xc0cc80150092) (w 0x7a001c01b000e 0xc5c0014007885e 0x360aa80028013 0xa007c1510005)) (q (w 0xb1c0014013865a 0x5e1888002802b 0xa00fc3cb0005 0x100c001402187d2) (w 0xbe23680028053 0xa01bc2ad0005 0x1b40014041811e 0x60048000808f))))) (q (q (q (q (w 0xa004c06f0005 0x940014049823e 0x13626a8002804b 0xa027c2270005) (w 0x1840014051830a 0x17603b800280af 0x25b2001c14b0005 0x257a02fc95f150e)) (q (w 0x17e02f8915042a 0xda201bc24b006d 0x9c3f588a5069a 0x28407940619116) (w 0x46a64065958e 0xf2000c0391a9e 0x834024403d8196 0x296c0518a1680cf))) (q (q (w 0x53417f406b8522 0x3bac15b82910132 0x50c02083351aee 0x2fb4330404180b2) (w 0x88400287530c36 0x118c21a84311e4e 0x102002c5bd00d6 0x20c28d802d00ce)) (q (w 0x1ac02c80f880d7 0xf40c9406d8a36 0x914011897b0406 0x2b1452d89f10de2) (w 0x86c1d7833506d2 0x257c04c82e30082 0x8e148863310c2 0x254c011800512d9)))) (q (q (q (w 0x1dc43c6895f10c2 0xb8c04c84db0c66 0x146c03681050522 0x874035802d0106) (w 0x4a002c01b1da2 0x27c42d783350472 0xba2009c0f5004a 0x1c143828b0062)) (q (w 0x12003c6f10e76 0x1a2002c17b006a 0x3e2f4800f008a 0x132011c505106d) (w 0x240418e6901ea 0x2c01c4025800a 0x227c19a8f208017 0xb9c28f85410846))) (q (q (w 0xc600280830852 0x353c03081650459 0x1fac4bd86f10062 0x18f466c8027032a) (w 0xe407e8a2513a2 0x289c029800b0106 0x9d40fe80208017 0x8600280830522)) (q (w 0x10c00a82cf0065 0x1ab436680890042 0x2404180250132 0xc601d80050016) (w 0xf669f801b1049 0xc4002800b0012 0x232c01588d88063 0x232408186351a6a))))))) (q (q (q (q (q (w 0xc4001803b119a 0x132015c0050016 0x25044a580070026 0x48c01880030fba) (w 0x1b344bd802b0042 0x2404c80250d5a 0x20c005803b000a 0xac01080430036)) (q (w 0x9404c86ad0d9a 0x2c01d80090106 0x6c70c4003800a 0x24001803c800f) (w 0x82001c0050016 0x9404c86ad0d9a 0x4e00280090106 0x174028810f0099))) (q (q (w 0x191c010c0050016 0x19c2c540259192 0xc03280130036 0x10a001c00b004a) (w 0x18d40bf402b8026 0x2c001802b00b6 0x8451e4003804a 0x1403e40038006)) (q (w 0xe01a80028017 0x26c0014021809e 0x2a740ea8e9c804b 0x205c4128d53103a) (w 0xc600180330bba 0x1fac05e80191129 0x227c21c8897004e 0x336444888a5113a)))) (q (q (q (w 0x1642ee8031004a 0xcc041802d0042 0xd4001804b0006 0xe001805900a6) (w 0x15200cc0a50269 0x8600180050102 0xf3c00f875f176d 0x840078063003a)) (q (w 0x111c635879d0022 0x22942de80230fd6 0x226444f800b0522 0x6c0028083113a) (w 0xb404288971116 0x10e401a88908017 0x64241400f913e 0x4001800505de))) (q (q (w 0x225c00785dd0b12 0x3502000c00b010a 0x274400d8001006a 0x8e4006802e8003) (w 0x4340fe868102c6 0xc17c804901ea 0x240418099002a 0xac1d3400b800a)) (q (w 0x105c023800b001b 0x2e04180050012 0x42c14d85750065 0x5400182f90092) (w 0xb400080050016 0x22005c001001a 0x2c40e8005000e 0x1e02980018002))))) (q (q (q (w 0x1c005c0050051 0x18d4181827e801b 0x34003800100b6 0x12ec5cf80ac8003) (w 0x1e4e880010006 0x3600184bb1345 0x341d3801302f1 0x9ca007c0070002)) (q (w 0x18d4148805f0eae 0x8e401b83a702f2 0x25412080570016 0x6c007819900b6) (w 0xb4000800d082e 0x1c00480830132 0x3451e4009800a 0x60048001000e))) (q (q (w 0x73c1bb863d0259 0x16401c80030002 0xd400d8dc10002 0x16401f89d0800f) (w 0x60008003000e 0xe1c00040038712 0x223c0028016800f 0x1c0018001019a)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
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
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h40 h59 h79 h86 h90 h92 h95 h107 h115 h125 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u51 := (R u115 Z2594 115)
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
  have good : Claims4 f s2574829 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3957,(R u1 Z8 1),(R u1 Z8 1)⟩,Z934,(R u40 (R u34 Z1916 34) 40),Z2912⟩,⟨⟨Z300,Z4030,Z300,Z300⟩,(R Z1180 u95 95),(R u98 Z2157 98),Z3321⟩,⟨⟨Z525,Z4101,Z525,Z525⟩,Z1395,Z2343,Z3635⟩,⟨Z717,(R u34 (R u1 Z1669 1) 34),Z2647,Z3866⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3974 u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z974 18),Z2002,Z2989⟩,⟨⟨Z333,Z4047,Z333,Z333⟩,Z1214,Z2229,Z3452⟩,⟨⟨Z604,(R Z4119 u107 107),Z604,Z604⟩,(R (R Z1471 u31 31) u61 61),Z2370,Z3694⟩,⟨Z781,(R u98 Z1742 98),(R (R Z2721 u55 55) u61 61),Z3903⟩⟩,⟨⟨⟨Z173,Z3992,Z173,Z173⟩,Z1037,(R u40 Z2026 40),Z3071⟩,⟨⟨(R Z404 u104 104),Z4064,(R Z404 u104 104),(R Z404 u104 104)⟩,Z1247,Z2276,Z3500⟩,⟨⟨Z632,Z4137,Z632,Z632⟩,Z1509,(R u40 Z2450 40),Z3762⟩,⟨Z797,(R u98 Z1827 98),Z2762,Z3921⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4013,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1083 18),(R Z2112 u107 107),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u65 Z447 65),(R Z4081 u107 107),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1306 18),(R Z2325 u125 125),Z3589⟩,⟨⟨Z671,Z4161,Z671,Z671⟩,Z1606,(R u34 (R u18 Z2557 18) 34),Z3813⟩,⟨(R u18 (R u1 Z836 1) 18),Z1881,(R u127 Z2841 127),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3962 u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u115 Z950 115),(R u34 Z1923 34),Z2947⟩,⟨⟨Z309,Z4034,Z309,Z309⟩,Z1186,(R u98 Z2163 98),Z3328⟩,⟨⟨Z536,Z4105,Z536,Z536⟩,Z1404,Z2356,Z3644⟩,⟨Z721,(R u98 (R u65 Z1695 65) 98),(R u115 Z2678 115),Z3875⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3979 u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z985 18),(R Z2008 u104 104),Z3003⟩,⟨⟨(R Z347 u79 79),Z4051,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1218,Z2236,Z3462⟩,⟨⟨(R Z614 u92 92),(R Z4123 u107 107),(R Z614 u92 92),(R Z614 u92 92)⟩,Z1481,Z2376,Z3721⟩,⟨Z785,Z1764,Z2733,(R Z3907 u107 107)⟩⟩,⟨⟨⟨Z186,(R Z3996 u107 107),Z186,Z186⟩,Z1048,(R u40 Z2033 40),(R u59 Z3080 59)⟩,⟨⟨(R u1 Z414 1),(R Z4068 u107 107),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1277,(R (R Z2299 u47 47) u61 61),Z3536⟩,⟨⟨Z650,Z4144,Z650,Z650⟩,Z1514,Z2468,Z3773⟩,⟨Z817,(R u98 Z1840 98),Z2779,Z3925⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4017,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1094 18),(R u34 Z2119 34),Z3221⟩,⟨⟨Z460,Z4085,Z460,Z460⟩,(R u59 Z1350 59),Z2329,Z3596⟩,⟨⟨Z694,Z4165,Z694,Z694⟩,(R (R Z1630 u31 31) u64 64),(R u98 (R u82 Z2583 82) 98),Z3826⟩,⟨(R u82 (R u65 Z862 65) 82),Z1892,(R u127 (R u115 Z2849 115) 127),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3966 u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,Z960,(R u98 Z1949 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z316,Z4038,Z316,Z316⟩,Z1191,(R u59 Z2184 59),Z3341⟩,⟨⟨(R (R Z564 u79 79) u107 107),Z4110,(R (R Z564 u79 79) u107 107),(R (R Z564 u79 79) u107 107)⟩,Z1412,Z2361,Z3665⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 (R Z1729 u2 2) 34),(R u115 Z2682 115),Z3895⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3983,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1008 82),(R u40 Z2014 40),(R Z3017 u90 90)⟩,⟨⟨(R Z352 u79 79),Z4055,(R Z352 u79 79),(R Z352 u79 79)⟩,Z1228,Z2261,Z3467⟩,⟨⟨Z618,Z4128,Z618,Z618⟩,(R (R Z1497 u95 95) u125 125),Z2380,Z3738⟩,⟨Z789,(R u115 Z1782 115),(R Z2747 u125 125),Z3911⟩⟩,⟨⟨⟨Z194,Z4000,Z194,Z194⟩,Z1069,Z2068,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨⟨(R u1 Z424 1),Z4072,(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1286 u90 90),Z2306,Z3543⟩,⟨⟨Z654,Z4148,Z654,Z654⟩,Z1529,(R (R Z2485 u104 104) u128 128),Z3799⟩,⟨Z821,Z1854,Z2793,(R Z3929 u107 107)⟩⟩,⟨⟨⟨Z247,Z4021,Z247,Z247⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2132 34),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R (R Z509 u66 66) u90 90),Z4093,(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,(R u59 Z1361 59),Z2333,Z3614⟩,⟨Z701,(R (R (R Z1654 u92 92) u95 95) u128 128),(R u115 Z2623 115),Z3832⟩,⟨(R u18 Z891 18),Z1900,(R u40 Z2875 40),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3970 u79 79) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,Z964,(R u40 Z1959 40),Z2966⟩,⟨⟨Z320,Z4042,Z320,Z320⟩,Z1199,Z2223,Z3424⟩,⟨⟨Z595,(R Z4114 u107 107),Z595,Z595⟩,Z1453,Z2365,Z3682⟩,⟨Z777,(R u98 Z1736 98),Z2693,Z3899⟩⟩,⟨⟨⟨Z146,Z3987,Z146,Z146⟩,Z1023,(R u40 Z2019 40),(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z400,Z4060,Z400,Z400⟩,(R Z1232 u86 86),Z2267,Z3493⟩,⟨⟨Z622,Z4132,Z622,Z622⟩,Z1502,(R u127 Z2422 127),Z3756⟩,⟨Z793,(R u40 (R u34 Z1800 34) 40),(R Z2752 u125 125),Z3916⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4009,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1075,Z2088,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4077,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1297 18),Z2317,Z3572⟩,⟨⟨(R Z666 u79 79),Z4152,(R Z666 u79 79),(R Z666 u79 79)⟩,(R (R Z1547 u86 86) u90 90),(R Z2512 u51 51),Z3805⟩,⟨(R Z825 u79 79),Z1874,(R Z2805 u86 86),Z3933⟩⟩,⟨⟨⟨Z288,Z4025,Z288,Z288⟩,Z1156,(R u98 Z2148 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z518,Z4097,Z518,Z518⟩,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2338,Z3619⟩,⟨Z713,Z1659,(R (R u115 Z2642 115) u123 123),Z3854⟩,⟨(R u82 Z909 82),Z1905,(R Z2907 u128 128),Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3958,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z941 u51 51),(R u40 (R u34 Z1917 34) 40),(R u59 Z2914 59)⟩,⟨⟨Z302,Z4031,Z302,Z302⟩,(R Z1181 u95 95),(R u98 Z2158 98),Z3323⟩,⟨⟨Z529,Z4102,Z529,Z529⟩,Z1399,Z2344,Z3637⟩,⟨Z718,(R u98 (R u65 Z1689 65) 98),Z2664,Z3868⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3976 u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z981 18),(R Z2005 u104 104),Z2992⟩,⟨⟨Z336,Z4048,Z336,Z336⟩,Z1215,Z2230,Z3456⟩,⟨⟨Z606,(R Z4120 u107 107),Z606,Z606⟩,(R (R Z1473 u31 31) u61 61),Z2371,Z3697⟩,⟨Z782,(R u98 (R Z1745 u66 66) 98),(R (R Z2722 u55 55) u61 61),Z3904⟩⟩,⟨⟨⟨Z176,Z3993,Z176,Z176⟩,Z1038,(R u40 Z2028 40),(R u59 Z3073 59)⟩,⟨⟨(R Z405 u104 104),Z4065,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1259,Z2281,Z3505⟩,⟨⟨Z633,Z4138,Z633,Z633⟩,Z1510,(R (R Z2458 u47 47) u64 64),Z3763⟩,⟨Z814,(R u98 Z1828 98),Z2767,Z3922⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4014,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1087 18),(R Z2114 u107 107),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u65 Z449 65),(R Z4082 u107 107),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1341,(R Z2326 u125 125),Z3591⟩,⟨⟨Z679,Z4162,Z679,Z679⟩,Z1617,(R u34 (R u18 Z2560 18) 34),Z3816⟩,⟨(R u18 (R u1 Z838 1) 18),Z1886,(R u127 (R u115 Z2843 115) 127),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3963 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,Z951,(R u98 Z1936 98),Z2948⟩,⟨⟨Z310,Z4035,Z310,Z310⟩,Z1187,Z2166,Z3335⟩,⟨⟨Z541,Z4106,Z541,Z541⟩,Z1406,Z2357,Z3649⟩,⟨Z722,(R u34 Z1714 34),(R u115 Z2679 115),Z3878⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3980 u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z997 82),(R Z2009 u104 104),(R Z3013 u90 90)⟩,⟨⟨(R Z348 u79 79),Z4052,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1225,Z2240,Z3463⟩,⟨⟨(R Z615 u92 92),Z4124,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1490,Z2377,Z3724⟩,⟨Z786,(R Z1769 u51 51),Z2736,Z3908⟩⟩,⟨⟨⟨Z187,Z3997,Z187,Z187⟩,Z1063,(R u40 Z2034 40),(R u59 Z3081 59)⟩,⟨⟨(R u1 Z417 1),Z4069,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1280,(R (R Z2300 u47 47) u61 61),Z3538⟩,⟨⟨Z651,Z4145,Z651,Z651⟩,Z1515,Z2474,Z3774⟩,⟨Z818,(R u98 Z1841 98),Z2781,Z3926⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4018,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1095 18),(R u34 Z2122 34),Z3222⟩,⟨⟨Z472,Z4086,Z472,Z472⟩,(R u59 Z1351 59),Z2330,Z3602⟩,⟨⟨Z695,Z4166,Z695,Z695⟩,(R (R Z1631 u31 31) u64 64),(R u98 (R u82 Z2586 82) 98),Z3827⟩,⟨(R u82 (R u65 Z864 65) 82),Z1893,(R u127 (R u115 Z2850 115) 127),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3967 u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u115 Z961 115),(R u98 Z1950 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z317,(R Z4039 u107 107),Z317,Z317⟩,Z1192,(R u59 Z2186 59),Z3352⟩,⟨⟨Z565,Z4111,Z565,Z565⟩,Z1413,Z2362,Z3668⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1731 98),Z2690,Z3896⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3984,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1009 82),(R u40 Z2016 40),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z353,Z4056,Z353,Z353⟩,(R Z1229 u86 86),Z2262,Z3488⟩,⟨⟨Z619,Z4129,Z619,Z619⟩,(R (R Z1499 u95 95) u125 125),Z2381,Z3739⟩,⟨Z790,(R u115 Z1791 115),(R Z2748 u125 125),Z3913⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4003,(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1070 u86 86),Z2076,(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨⟨(R u1 Z426 1),Z4074,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1290 18),Z2307,Z3553⟩,⟨⟨Z663,Z4149,Z663,Z663⟩,Z1530,(R (R Z2486 u104 104) u128 128),Z3800⟩,⟨Z822,Z1855,(R Z2801 u86 86),Z3930⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4022,(R Z270 u2 2),(R Z270 u2 2)⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2134 34),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z4094,(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,(R Z1362 u31 31),Z2335,Z3615⟩,⟨Z702,(R (R (R Z1655 u92 92) u95 95) u128 128),(R u115 Z2624 115),Z3847⟩,⟨(R u18 Z894 18),Z1901,(R (R Z2881 u55 55) u64 64),Z3948⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z3971 u79 79),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z970,(R u40 Z1962 40),Z2971⟩,⟨⟨Z329,Z4043,Z329,Z329⟩,Z1200,Z2224,Z3434⟩,⟨⟨Z596,(R Z4115 u107 107),Z596,Z596⟩,Z1455,Z2367,Z3684⟩,⟨Z778,(R u98 Z1737 98),Z2699,Z3900⟩⟩,⟨⟨⟨Z159,Z3988,Z159,Z159⟩,Z1025,(R u40 Z2020 40),(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨(R Z401 u104 104),Z4061,(R Z401 u104 104),(R Z401 u104 104)⟩,(R Z1234 u86 86),Z2268,Z3495⟩,⟨⟨Z628,Z4133,Z628,Z628⟩,Z1503,(R (R Z2430 u79 79) u107 107),Z3758⟩,⟨Z794,(R u40 (R u34 Z1810 34) 40),Z2753,Z3917⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4010,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1077 18),Z2096,Z3177⟩,⟨⟨(R u65 Z441 65),Z4078,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1299 18),Z2320,Z3581⟩,⟨⟨(R Z667 u79 79),Z4158,(R Z667 u79 79),(R Z667 u79 79)⟩,(R (R Z1548 u86 86) u90 90),(R u115 Z2525 115),Z3806⟩,⟨(R Z827 u79 79),Z1875,(R u127 Z2834 127),Z3935⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u86 86),Z4026,(R (R Z294 u66 66) u86 86),(R (R Z294 u66 66) u86 86)⟩,(R Z1177 u95 95),(R u98 Z2151 98),Z3317⟩,⟨⟨Z519,Z4098,Z519,Z519⟩,(R (R Z1391 u92 92) u123 123),Z2339,Z3620⟩,⟨Z714,(R u34 (R u1 Z1663 1) 34),(R (R u115 Z2644 115) u123 123),Z3855⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90),(R u40 (R u34 Z1906 34) 40),(R (R Z2909 u104 104) u128 128),Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3959,(R u1 Z11 1),(R u1 Z11 1)⟩,Z948,(R u40 (R u34 Z1918 34) 40),(R u59 Z2916 59)⟩,⟨⟨Z305,Z4032,Z305,Z305⟩,Z1182,(R u98 Z2160 98),Z3325⟩,⟨⟨Z530,(R Z4103 u107 107),Z530,Z530⟩,Z1400,Z2345,Z3639⟩,⟨Z719,(R u98 (R u65 Z1692 65) 98),Z2665,Z3873⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3977 u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z982 18),(R Z2006 u104 104),Z2994⟩,⟨⟨Z342,Z4049,Z342,Z342⟩,Z1216,Z2233,Z3458⟩,⟨⟨(R Z612 u92 92),(R Z4121 u107 107),(R Z612 u92 92),(R Z612 u92 92)⟩,Z1478,Z2374,Z3716⟩,⟨Z783,Z1746,(R (R Z2724 u55 55) u61 61),Z3905⟩⟩,⟨⟨⟨Z184,Z3994,Z184,Z184⟩,Z1039,(R u40 Z2029 40),(R u59 Z3074 59)⟩,⟨⟨Z406,Z4066,Z406,Z406⟩,Z1273,Z2294,Z3521⟩,⟨⟨Z634,Z4139,Z634,Z634⟩,Z1512,Z2462,Z3764⟩,⟨Z815,(R u98 Z1829 98),Z2776,Z3923⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4015,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1088 18),(R Z2116 u107 107),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4083,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u59 Z1345 59),(R Z2327 u125 125),Z3594⟩,⟨⟨Z681,Z4163,Z681,Z681⟩,(R (R Z1628 u31 31) u64 64),(R u34 (R u18 Z2561 18) 34),Z3817⟩,⟨(R u18 (R u1 Z840 1) 18),Z1887,(R u127 Z2846 127),(R Z3940 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3964 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u115 Z952 115),(R u98 Z1937 98),Z2958⟩,⟨⟨Z314,Z4036,Z314,Z314⟩,Z1189,(R u59 Z2173 59),Z3337⟩,⟨⟨Z546,Z4107,Z546,Z546⟩,Z1407,Z2358,Z3651⟩,⟨Z723,(R u34 Z1715 34),(R u115 Z2680 115),Z3879⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3981,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z999 82),Z2010,(R Z3015 u90 90)⟩,⟨⟨(R Z350 u79 79),Z4053,(R Z350 u79 79),(R Z350 u79 79)⟩,Z1226,Z2241,Z3464⟩,⟨⟨(R Z616 u92 92),Z4125,(R Z616 u92 92),(R Z616 u92 92)⟩,(R (R Z1495 u95 95) u125 125),Z2378,Z3733⟩,⟨Z787,(R u115 Z1778 115),Z2739,Z3909⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3998,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1064,Z2064,Z3111⟩,⟨⟨(R u1 Z420 1),Z4070,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1282 u90 90),(R (R Z2302 u47 47) u61 61),Z3540⟩,⟨⟨Z652,Z4146,Z652,Z652⟩,Z1516,(R (R Z2482 u104 104) u128 128),Z3793⟩,⟨Z819,(R Z1850 u104 104),Z2782,Z3927⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4019,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1129,(R u34 Z2125 34),Z3223⟩,⟨⟨Z486,Z4089,Z486,Z486⟩,(R u59 Z1356 59),Z2331,Z3603⟩,⟨⟨Z698,Z4167,Z698,Z698⟩,Z1646,(R u98 (R u82 Z2587 82) 98),Z3829⟩,⟨(R u82 (R u65 Z866 65) 82),Z1894,(R u127 Z2852 127),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3968 u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u115 Z962 115),(R Z1955 u104 104),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z318,Z4040,Z318,Z318⟩,Z1196,(R u59 Z2190 59),Z3372⟩,⟨⟨Z588,Z4112,Z588,Z588⟩,Z1418,Z2363,Z3670⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1732 98),Z2691,(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3985,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1012 82),(R u40 Z2017 40),(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨Z374,Z4057,Z374,Z374⟩,(R Z1230 u86 86),Z2265,Z3489⟩,⟨⟨Z620,Z4130,Z620,Z620⟩,Z1500,(R u127 Z2411 127),Z3741⟩,⟨Z791,(R Z1794 u107 107),(R Z2750 u125 125),Z3914⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4004,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1072 u86 86),Z2077,(R (R Z3121 u92 92) u123 123)⟩,⟨⟨(R u65 Z434 65),Z4075,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u18 Z1293 18),Z2313,Z3560⟩,⟨⟨Z664,Z4150,Z664,Z664⟩,Z1536,(R (R Z2487 u104 104) u128 128),Z3801⟩,⟨Z823,Z1866,(R Z2802 u86 86),Z3931⟩⟩,⟨⟨⟨Z275,(R Z4023 u107 107),Z275,Z275⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2137 34),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z512,Z4095,Z512,Z512⟩,Z1381,Z2336,Z3617⟩,⟨Z704,(R (R Z1656 u95 95) u128 128),(R u115 Z2633 115),Z3848⟩,⟨(R u18 (R Z900 u2 2) 18),Z1903,Z2898,Z3949⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3972 u79 79),Z88,Z88⟩,(R u18 Z971 18),(R (R Z1984 u47 47) u55 55),Z2977⟩,⟨⟨Z330,Z4045,Z330,Z330⟩,Z1202,Z2227,Z3445⟩,⟨⟨Z598,(R Z4116 u107 107),Z598,Z598⟩,(R (R Z1469 u31 31) u61 61),Z2368,Z3686⟩,⟨Z779,(R u98 Z1739 98),Z2700,Z3901⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3990,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1027,(R u40 Z2021 40),(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨(R Z402 u104 104),Z4062,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1235,Z2269,Z3496⟩,⟨⟨Z630,Z4134,Z630,Z630⟩,Z1504,Z2435,Z3759⟩,⟨Z795,(R u40 (R u34 Z1811 34) 40),Z2755,Z3918⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4011,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1081 18),Z2100,Z3197⟩,⟨⟨(R u65 Z443 65),Z4079,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1302 18),(R Z2323 u125 125),Z3582⟩,⟨⟨(R Z668 u79 79),Z4159,(R Z668 u79 79),(R Z668 u79 79)⟩,(R (R Z1551 u86 86) u90 90),Z2539,Z3808⟩,⟨Z830,Z1877,(R u127 (R u115 Z2837 115) 127),Z3936⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),Z4027,(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,Z1178,(R u98 Z2152 98),Z3318⟩,⟨⟨Z522,Z4099,Z522,Z522⟩,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2341,Z3632⟩,⟨Z715,(R u34 (R u1 Z1666 1) 34),(R (R u115 Z2645 115) u123 123),Z3857⟩,⟨Z917,(R u34 Z1910 34),(R (R Z2910 u104 104) u128 128),Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3960,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z949,(R u34 Z1922 34),Z2946⟩,⟨⟨Z308,Z4033,Z308,Z308⟩,Z1184,(R u98 Z2161 98),Z3327⟩,⟨⟨Z531,Z4104,Z531,Z531⟩,Z1401,Z2351,Z3641⟩,⟨Z720,(R u98 (R u65 Z1694 65) 98),(R Z2671 u51 51),Z3874⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3978 u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z984 18),(R Z2007 u104 104),Z2997⟩,⟨⟨Z345,Z4050,Z345,Z345⟩,Z1217,Z2235,Z3460⟩,⟨⟨Z613,(R Z4122 u107 107),Z613,Z613⟩,Z1479,Z2375,Z3719⟩,⟨Z784,Z1751,(R (R Z2726 u55 55) u61 61),Z3906⟩⟩,⟨⟨⟨Z185,(R Z3995 u107 107),Z185,Z185⟩,Z1043,(R u40 Z2031 40),(R u59 Z3075 59)⟩,⟨⟨(R u1 Z408 1),Z4067,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1274,(R (R Z2297 u47 47) u61 61),Z3525⟩,⟨⟨Z643,Z4140,Z643,Z643⟩,Z1513,Z2465,Z3765⟩,⟨Z816,(R u98 Z1839 98),Z2778,Z3924⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4016,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1089 18),Z2117,Z3220⟩,⟨⟨(R u65 Z452 65),Z4084,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1349,(R Z2328 u125 125),Z3595⟩,⟨⟨Z692,Z4164,Z692,Z692⟩,(R (R Z1629 u31 31) u64 64),(R u98 (R u82 Z2577 82) 98),Z3823⟩,⟨(R u82 (R u65 Z859 65) 82),Z1888,(R u127 Z2847 127),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3965 u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u115 Z953 115),(R u98 Z1948 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z315,Z4037,Z315,Z315⟩,Z1190,(R u59 Z2180 59),Z3339⟩,⟨⟨(R (R Z560 u79 79) u107 107),Z4109,(R (R Z560 u79 79) u107 107),(R (R Z560 u79 79) u107 107)⟩,Z1411,Z2359,Z3661⟩,⟨Z735,(R u34 Z1716 34),(R u115 Z2681 115),Z3881⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3982,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1000 82),(R u40 Z2013 40),(R Z3016 u90 90)⟩,⟨⟨(R Z351 u79 79),(R Z4054 u107 107),(R Z351 u79 79),(R Z351 u79 79)⟩,Z1227,Z2242,Z3465⟩,⟨⟨(R Z617 u92 92),Z4126,(R Z617 u92 92),(R Z617 u92 92)⟩,(R (R Z1496 u95 95) u125 125),Z2379,Z3735⟩,⟨Z788,Z1779,Z2745,Z3910⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3999,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1065,Z2065,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4071,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1285 u90 90),Z2303,Z3542⟩,⟨⟨Z653,Z4147,Z653,Z653⟩,Z1525,(R Z2484 u128 128),Z3794⟩,⟨Z820,Z1852,Z2787,Z3928⟩⟩,⟨⟨⟨Z244,Z4020,Z244,Z244⟩,(R Z1150 u31 31),(R u34 Z2131 34),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z498,Z4090,Z498,Z498⟩,(R u59 Z1357 59),Z2332,Z3613⟩,⟨Z700,(R (R Z1653 u92 92) u95 95),(R u115 Z2621 115),Z3830⟩,⟨(R u18 Z890 18),Z1898,Z2859,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3969 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u115 Z963 115),Z1958,Z2965⟩,⟨⟨Z319,Z4041,Z319,Z319⟩,Z1197,(R Z2192 u47 47),Z3397⟩,⟨⟨Z590,Z4113,Z590,Z590⟩,Z1447,Z2364,Z3680⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1735 98),Z2692,Z3898⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3986,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1021 u92 92),(R u40 Z2018 40),(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z387,Z4058,Z387,Z387⟩,(R Z1231 u86 86),Z2266,Z3491⟩,⟨⟨Z621,Z4131,Z621,Z621⟩,Z1501,(R u127 Z2416 127),Z3745⟩,⟨Z792,Z1799,(R Z2751 u125 125),Z3915⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4008,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1074 u86 86),Z2083,(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4076,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1296 18),Z2315,Z3561⟩,⟨⟨(R Z665 u79 79),Z4151,(R Z665 u79 79),(R Z665 u79 79)⟩,Z1542,Z2488,Z3803⟩,⟨(R Z824 u79 79),Z1868,(R Z2804 u86 86),Z3932⟩⟩,⟨⟨⟨Z282,Z4024,Z282,Z282⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2145 98),(R u127 Z3260 127)⟩,⟨⟨Z517,Z4096,Z517,Z517⟩,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2337,Z3618⟩,⟨Z706,(R (R (R Z1657 u92 92) u95 95) u128 128),(R (R u115 Z2641 115) u123 123),Z3849⟩,⟨(R u82 Z901 82),Z1904,(R (R Z2906 u104 104) u128 128),(R Z3950 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3973 u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z972 18),Z1995,Z2978⟩,⟨⟨Z332,Z4046,Z332,Z332⟩,Z1213,Z2228,Z3451⟩,⟨⟨Z600,(R Z4117 u107 107),Z600,Z600⟩,(R (R Z1470 u31 31) u61 61),Z2369,Z3690⟩,⟨Z780,(R u98 Z1740 98),Z2710,Z3902⟩⟩,⟨⟨⟨Z172,Z3991,Z172,Z172⟩,Z1032,(R u40 Z2025 40),(R u59 (R Z3042 u51 51) 59)⟩,⟨⟨(R Z403 u104 104),Z4063,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1236,(R Z2271 u107 107),Z3498⟩,⟨⟨Z631,Z4136,Z631,Z631⟩,Z1507,(R u40 Z2446 40),Z3761⟩,⟨Z796,(R u40 (R u34 Z1812 34) 40),Z2757,(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4012,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1082 18),Z2109,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4080,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1303 18),Z2324,Z3586⟩,⟨⟨(R Z670 u79 79),Z4160,(R Z670 u79 79),(R Z670 u79 79)⟩,(R (R Z1552 u86 86) u90 90),(R u34 (R u18 Z2551 18) 34),Z3809⟩,⟨(R u18 (R u1 Z833 1) 18),Z1880,(R u127 Z2840 127),Z3937⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),Z4029,(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,(R Z1179 u95 95),(R u98 Z2154 98),Z3319⟩,⟨⟨Z524,Z4100,Z524,Z524⟩,(R (R Z1393 u95 95) u123 123),Z2342,Z3633⟩,⟨Z716,(R u34 (R u1 Z1668 1) 34),(R (R u115 Z2646 115) u123 123),Z3861⟩,⟨Z922,(R u34 Z1911 34),(R (R Z2911 u104 104) u128 128),Z3956⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

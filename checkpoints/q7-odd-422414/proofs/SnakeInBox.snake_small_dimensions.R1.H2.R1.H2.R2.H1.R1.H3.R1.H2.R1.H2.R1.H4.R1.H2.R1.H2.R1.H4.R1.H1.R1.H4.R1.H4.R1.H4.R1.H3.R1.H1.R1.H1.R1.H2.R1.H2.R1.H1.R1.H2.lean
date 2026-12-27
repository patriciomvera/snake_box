import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2261233 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1053955576194228362) (lf 3309875) (lf 9518817198302440800262)) (node (lf 30238247673875) (lf 5704933397) (lf 3424633) (lf 30238247673875)) (node (lf 88859811084653856798556166) (lf 12987084341976450695248) (lf 827422) (lf 88859811084653856798556166)) (node (lf 66524279136281) (lf 203417369460786) (lf 704579) (lf 66524279136281))) (node (node (lf 22541666230281) (lf 12322848423038629232654) (lf 3350935) (lf 22541666230281)) (node (lf 32437539397651) (lf 53332287348821) (lf 9664053264) (lf 32437539397651)) (node (lf 58827026554891) (lf 57731273252903) (lf 14630469667) (lf 58827026554891)) (node (lf 680003) (lf 1693423836756377656) (lf 15704342614) (lf 680003))) (node (node (lf 13624369291) (lf 123709085573325) (lf 3424599) (lf 13624369291)) (node (lf 1288046537603203086) (lf 136903761928345) (lf 10201022488) (lf 1288046537603203086)) (node (lf 26941189365777) (lf 132506789404873) (lf 14630469678) (lf 26941189365777)) (node (lf 127007083520135) (lf 3350935) (lf 16107044965) (lf 127007083520135))) (node (node (lf 79174434898054) (lf 1728595) (lf 3309929) (lf 79174434898054)) (node (lf 352291) (lf 51133398294557) (lf 123155772080156) (lf 352291)) (node (lf 1482805) (lf 129207784521898) (lf 15704342582) (lf 1482805)) (node (lf 15638143177) (lf 3440927) (lf 15638143177) (lf 15638143177)))) (node (node (node (lf 1335435) (lf 6241787981) (lf 3473719) (lf 1335435)) (node (lf 30238650327059) (lf 1777877) (lf 3219847) (lf 30238650327059)) (node (lf 3825541159) (lf 1859683) (lf 16241279006) (lf 3825541159)) (node (lf 33539064422427) (lf 133605831098546) (lf 119860592590926) (lf 33539064422427))) (node (node (lf 2885804043) (lf 113813011087502) (lf 3293509) (lf 2885804043)) (node (lf 50029859659795) (lf 66526426882121) (lf 9664380944) (lf 50029859659795)) (node (lf 4094009387) (lf 1612345298024710182) (lf 15704342563) (lf 4094009387)) (node (lf 1745097) (lf 1056863) (lf 123159932829786) (lf 1745097))) (node (node (lf 17043571204107) (lf 132505178595529) (lf 3318163) (lf 17043571204107)) (node (lf 1288081172555022350) (lf 12765570287955625001034) (lf 123155503644696) (lf 1288081172555022350)) (node (lf 62125695688721) (lf 136905372803273) (lf 15704342574) (lf 62125695688721)) (node (lf 5436416071) (lf 3514795) (lf 131957099724906) (lf 5436416071))) (node (node (lf 10035389090457605750792) (lf 63228026216531) (lf 3457387) (lf 10035389090457605750792)) (node (lf 1400995) (lf 6510338135) (lf 133051376877596) (lf 1400995)) (node (lf 1482931) (lf 1974477) (lf 548922) (lf 1482931)) (node (lf 58829040082955) (lf 3178789) (lf 58829040082955) (lf 58829040082955)))) (node (node (node (lf 1543626759) (lf 1679501) (lf 3277113) (lf 1543626759)) (node (lf 47832447049751) (lf 52232775720983) (lf 3408255) (lf 47832447049751)) (node (lf 7046897705) (lf 106994141370980030466244642) (lf 442403) (lf 7046897705)) (node (lf 1414163272302936090) (lf 1990837) (lf 128656685744206) (lf 1414163272302936090))) (node (node (lf 5033517067) (lf 62128917192783) (lf 3342663) (lf 5033517067)) (node (lf 85232590957988797898440714) (lf 53332287234073) (lf 128652524994576) (lf 85232590957988797898440714)) (node (lf 26941189349415) (lf 127008761233574) (lf 16241279011) (lf 26941189349415)) (node (lf 47834058006599) (lf 8657969249) (lf 133055537627226) (lf 47834058006599))) (node (node (lf 25840603750411) (lf 132506252353741) (lf 3539297) (lf 25840603750411)) (node (lf 15100780697) (lf 120410684874907) (lf 136349643374616) (lf 15100780697)) (node (lf 63225610018867) (lf 1117024664621220008) (lf 475190) (lf 63225610018867)) (node (lf 7047094345) (lf 3457297) (lf 136355548954736) (lf 7047094345))) (node (node (lf 5570224147) (lf 102157552558725185994768402) (lf 3457393) (lf 5570224147)) (node (lf 1482921) (lf 6376087631) (lf 376862) (lf 1482921)) (node (lf 1396146674501828646) (lf 1657395039200673872) (lf 15033172026) (lf 1396146674501828646)) (node (lf 99740291179273090748661770) (lf 3309863) (lf 99740291179273090748661770) (lf 99740291179273090748661770)))) (node (node (node (lf 4764917767) (lf 43435743043599) (lf 3506491) (lf 4764917767)) (node (lf 1269787) (lf 12617996333166656897046) (lf 3539327) (lf 1269787)) (node (lf 32438747504683) (lf 133056612294818) (lf 13825064995) (lf 32438747504683)) (node (lf 1423171021246464044) (lf 136355683926196) (lf 14630469718) (lf 1423171021246464044))) (node (node (lf 10403045515) (lf 62127843418129) (lf 3490127) (lf 10403045515)) (node (lf 10478164998020038606868) (lf 136903762026649) (lf 85772107743256) (lf 10478164998020038606868)) (node (lf 1360113478899417126) (lf 66527500754985) (lf 475182) (lf 1360113478899417126)) (node (lf 98530627489893313900199942) (lf 3227907) (lf 131956428636256) (lf 98530627489893313900199942))) (node (node (lf 43432789794823) (lf 132505178546321) (lf 3359079) (lf 43432789794823)) (node (lf 15100747921) (lf 120410617757850) (lf 10469457948) (lf 15100747921)) (node (lf 92487031301390908245950482) (lf 199018785882154) (lf 14630469686) (lf 92487031301390908245950482)) (node (lf 15638012103) (lf 3424537) (lf 15638012103) (lf 15638012103))) (node (node (lf 12013756563) (lf 133055135768722) (lf 3424627) (lf 12013756563)) (node (lf 56628540153895) (lf 6375989279) (lf 13825064990) (lf 56628540153895)) (node (lf 31339772813337) (lf 16175145169) (lf 16107044922) (lf 31339772813337)) (node (lf 129207314800843) (lf 3457327) (lf 129207314800843) (lf 129207314800843))))) (node (node (node (node (lf 1138823) (lf 1053962173263995018) (lf 3359031) (lf 1138823)) (node (lf 30238650343447) (lf 6241853525) (lf 3449251) (lf 30238650343447)) (node (lf 127004935774343) (lf 12987084341976450662480) (lf 15435874334) (lf 127004935774343)) (node (lf 11511308765289616048152) (lf 203417369329714) (lf 15704342595) (lf 11511308765289616048152))) (node (node (lf 40133852274697) (lf 114363102478534) (lf 3547567) (lf 40133852274697)) (node (lf 32437539397643) (lf 53332287348809) (lf 9664118800) (lf 32437539397643)) (node (lf 58827831861259) (lf 1612345848116297798) (lf 15033172003) (lf 58827831861259)) (node (lf 811075) (lf 13872528070709319761976) (lf 16107044950) (lf 811075))) (node (node (lf 42333143965709) (lf 132505178595533) (lf 3490135) (lf 42333143965709)) (node (lf 10551960965571011592206) (lf 1117012018828214424) (lf 113259898847256) (lf 10551960965571011592206)) (node (lf 62125695688749) (lf 132506789404841) (lf 15033172014) (lf 62125695688749)) (node (lf 113263121064070) (lf 3416479) (lf 16241279077) (lf 113263121064070))) (node (node (lf 1187857) (lf 50033618231379) (lf 3342697) (lf 1187857)) (node (lf 417827) (lf 53332555767837) (lf 126454307012636) (lf 417827)) (node (lf 3825639475) (lf 1974507) (lf 16107044918) (lf 3825639475)) (node (lf 1663051) (lf 3473695) (lf 1663051) (lf 1663051)))) (node (node (node (lf 1335443) (lf 14027432139) (lf 3506487) (lf 1335443)) (node (lf 47830836371475) (lf 52232775721043) (lf 3416479) (lf 47830836371475)) (node (lf 7046766631) (lf 63229100089443) (lf 16643981342) (lf 7046766631)) (node (lf 32439015923739) (lf 2040051) (lf 123159127523406) (lf 32439015923739))) (node (node (lf 5033287691) (lf 1712209) (lf 3342661) (lf 5033287691)) (node (lf 32437673615371) (lf 66526426882073) (lf 119856431841296) (lf 32437673615371)) (node (lf 4094042157) (lf 127558852821190) (lf 15704809578) (lf 4094042157)) (node (lf 1745101) (lf 25636634718) (lf 14630559834) (lf 1745101))) (node (node (lf 25840603766799) (lf 114912858284177) (lf 3375457) (lf 25840603766799)) (node (lf 10551960965571011592206) (lf 12765570287955625000986) (lf 128653061865496) (lf 10551960965571011592206)) (node (lf 11216124826914660876304) (lf 136905372803241) (lf 16107044910) (lf 11216124826914660876304)) (node (lf 5973286983) (lf 3547567) (lf 133056611369066) (lf 5973286983))) (node (node (lf 936828446616682632) (lf 50033618214931) (lf 3506539) (lf 936828446616682632)) (node (lf 1466531) (lf 6510338127) (lf 136349911810076) (lf 1466531)) (node (lf 31339772796967) (lf 1974445) (lf 13825065018) (lf 31339772796967)) (node (lf 58829979639883) (lf 3260709) (lf 58829979639883) (lf 58829979639883)))) (node (node (node (lf 2617368583) (lf 1695823) (lf 3309881) (lf 2617368583)) (node (lf 84023517438318590189256710) (lf 48934106488855) (lf 3441023) (lf 84023517438318590189256710)) (node (lf 15637749927) (lf 133606435250403) (lf 1335350) (lf 15637749927)) (node (lf 1414162721943142426) (lf 2040021) (lf 131955220676686) (lf 1414162721943142426))) (node (node (lf 80396297311661228071944203) (lf 53331750412305) (lf 3162443) (lf 80396297311661228071944203)) (node (lf 85772310036618) (lf 66526963769369) (lf 131951059927056) (lf 85772310036618)) (node (lf 26941189349391) (lf 1908841) (lf 16643981347) (lf 26941189349391)) (node (lf 56630687948871) (lf 3162371) (lf 136354072559706) (lf 56630687948871))) (node (node (lf 43432789794827) (lf 132505178579089) (lf 3162467) (lf 43432789794827)) (node (lf 1286289) (lf 14698561738) (lf 10469228572) (lf 1286289)) (node (lf 32439284424723) (lf 1925227) (lf 548918) (lf 32439284424723)) (node (lf 7047159881) (lf 3424531) (lf 136355683172466) (lf 7047159881))) (node (node (lf 3422773267) (lf 133605361361107) (lf 3482023) (lf 3422773267)) (node (lf 98967590600866) (lf 6376087583) (lf 442398) (lf 98967590600866)) (node (lf 1396146674501828630) (lf 1657395039200673840) (lf 827450) (lf 1396146674501828630)) (node (lf 99740291233316286277107722) (lf 3359023) (lf 99740291233316286277107722) (lf 99740291233316286277107722)))) (node (node (node (lf 11208351879) (lf 12322848423588720623686) (lf 3522875) (lf 11208351879)) (node (lf 17044376608787) (lf 12617996333166656798742) (lf 83572547584016) (lf 17044376608787)) (node (lf 58827026571307) (lf 827491) (lf 13825761358) (lf 58827026571307)) (node (lf 1423171020843745308) (lf 2039929) (lf 15033172054) (lf 1423171020843745308))) (node (node (lf 11476787339) (lf 62128917192777) (lf 3539279) (lf 11476787339)) (node (lf 17044242358287) (lf 136904298930377) (lf 10200793112) (lf 17044242358287)) (node (lf 1360113478899417102) (lf 108807456308923179341512744) (lf 548910) (lf 1360113478899417102)) (node (lf 98531217785703672605851654) (lf 3260675) (lf 133055940280416) (lf 98531217785703672605851654))) (node (node (lf 43433863536647) (lf 132506252353681) (lf 3424615) (lf 43433863536647)) (node (lf 1843353) (lf 53332555817045) (lf 113260167282716) (lf 1843353)) (node (lf 92487031319405306755432466) (lf 1630361895557480490) (lf 15033172022) (lf 92487031319405306755432466)) (node (lf 13490512009) (lf 3244315) (lf 13490512009) (lf 13490512009))) (node (node (lf 14161240211) (lf 1744981) (lf 3506547) (lf 14161240211)) (node (lf 30239724199943) (lf 1843297) (lf 704542) (lf 30239724199943)) (node (lf 66524279136309) (lf 16175136976) (lf 16241279034) (lf 66524279136309)) (node (lf 120410416439435) (lf 3506479) (lf 120410416439435) (lf 120410416439435))))) (node (node (node (node (lf 1335431) (lf 5436448843) (lf 3408183) (lf 1335431)) (node (lf 47830836387863) (lf 14564368595) (lf 3539321) (lf 47830836387863)) (node (lf 92370185240710) (lf 15101272273) (lf 15704342558) (lf 92370185240710)) (node (lf 33539064487979) (lf 1666395090623021106) (lf 16241279043) (lf 33539064487979))) (node (node (lf 1138699) (lf 114363102478478) (lf 3178821) (lf 1138699)) (node (lf 50031738724379) (lf 66526963769431) (lf 9664151568) (lf 50031738724379)) (node (lf 94569476931722) (lf 1612345848116297766) (lf 15033720928) (lf 94569476931722)) (node (lf 11953940565911115726914) (lf 16712016089) (lf 16241279062) (lf 11953940565911115726914))) (node (node (lf 918828892453707914) (lf 114912858316945) (lf 3391835) (lf 918828892453707914)) (node (lf 1288081172555055126) (lf 1794139) (lf 10201251864) (lf 1288081172555055126)) (node (lf 26941189333009) (lf 136904835915977) (lf 827438) (lf 26941189333009)) (node (lf 126457260597382) (lf 3449251) (lf 131956831289446) (lf 126457260597382))) (node (node (lf 44533509398543) (lf 63227757764691) (lf 3391851) (lf 44533509398543)) (node (lf 811043) (lf 53332555702301) (lf 128653330300956) (lf 811043)) (node (lf 4094074931) (lf 1925325) (lf 16241279030) (lf 4094074931)) (node (lf 50033081294923) (lf 3490079) (lf 50033081294923) (lf 50033081294923)))) (node (node (node (lf 89070240874630) (lf 1679563) (lf 3522871) (lf 89070240874630)) (node (lf 30238650327047) (lf 48934106587207) (lf 3359103) (lf 30238650327047)) (node (lf 3825606697) (lf 106993846205060452603936802) (lf 376867) (lf 3825606697)) (node (lf 1414163272303001642) (lf 16712098005) (lf 13825253454) (lf 1414163272303001642))) (node (node (lf 2885902347) (lf 53331750412365) (lf 3162439) (lf 2885902347)) (node (lf 50029859659787) (lf 66526963769429) (lf 123154966773776) (lf 50029859659787)) (node (lf 1417387) (lf 127558852821158) (lf 16107044899) (lf 1417387)) (node (lf 14228750536) (lf 8658034801) (lf 126458467762266) (lf 14228750536))) (node (node (lf 43432789811215) (lf 132506252353743) (lf 3490145) (lf 43432789811215)) (node (lf 10537345169) (lf 12765570287955624935450) (lf 131951596797976) (lf 10537345169)) (node (lf 1466419) (lf 132506789159081) (lf 16241279022) (lf 1466419)) (node (lf 7047028807) (lf 3383707) (lf 136355146301546) (lf 7047028807))) (node (node (lf 1812127763) (lf 63227757748243) (lf 3285391) (lf 1812127763)) (node (lf 1859747) (lf 6510338079) (lf 286750) (lf 1859747)) (node (lf 31339772796951) (lf 1679533) (lf 704570) (lf 31339772796951)) (node (lf 50033081278475) (lf 3309861) (lf 50033081278475) (lf 50033081278475)))) (node (node (node (lf 4764852231) (lf 44535523139655) (lf 3359035) (lf 4764852231)) (node (lf 10330573028832560988180) (lf 52232641470487) (lf 3473791) (lf 10330573028832560988180)) (node (lf 15637749897) (lf 128658297348258) (lf 475171) (lf 15637749897)) (node (lf 33539064504349) (lf 2039989) (lf 133054732320846) (lf 33539064504349))) (node (node (lf 11476770955) (lf 62127843434513) (lf 3342667) (lf 11476770955)) (node (lf 1286173) (lf 136904298930389) (lf 133050571571216) (lf 1286173)) (node (lf 26941189316623) (lf 66528037642343) (lf 16644333688) (lf 26941189316623)) (node (lf 47834057990151) (lf 3187075) (lf 126458870415456) (lf 47834057990151))) (node (node (lf 43433863536651) (lf 132506252353737) (lf 3309923) (lf 43433863536651)) (node (lf 1843357) (lf 14698561690) (lf 10469359644) (lf 1843357)) (node (lf 63225878470707) (lf 199018786078794) (lf 13825065014) (lf 63225878470707)) (node (lf 14027399367) (lf 3277079) (lf 14027399367) (lf 14027399367))) (node (node (lf 5570256915) (lf 133605361344659) (lf 3359091) (lf 5570256915)) (node (lf 1368103) (lf 6376054863) (lf 475166) (lf 1368103)) (node (lf 1396146674501730326) (lf 1657395039200477232) (lf 15435874362) (lf 1396146674501730326)) (node (lf 120410416455883) (lf 3408175) (lf 120410416455883) (lf 120410416455883)))) (node (node (node (lf 13355835527) (lf 12322848423588720623630) (lf 3277117) (lf 13355835527)) (node (lf 32437673631771) (lf 12617996332616565440534) (lf 85771570872336) (lf 32437673631771)) (node (lf 32438747488267) (lf 860261) (lf 704547) (lf 32438747488267)) (node (lf 581699) (lf 1693423836756508760) (lf 827478) (lf 581699))) (node (node (lf 13624270987) (lf 62127843385361) (lf 3342675) (lf 13624270987)) (node (lf 52228882915343) (lf 123709622395033) (lf 10200924184) (lf 52228882915343)) (node (lf 1360113478899384334) (lf 108807751456828358694338600) (lf 13825065006) (lf 1360113478899384334)) (node (lf 98531217821732469624815622) (lf 3293443) (lf 136354475212896) (lf 98531217821732469624815622))) (node (node (lf 43433863667727) (lf 8265082710607389065360) (lf 3457383) (lf 43433863667727)) (node (lf 1843345) (lf 53332555817037) (lf 10469687324) (lf 1843345)) (node (lf 98968060313746) (lf 15772442827) (lf 827446) (lf 98968060313746)) (node (lf 14564335817) (lf 3391773) (lf 14564335817) (lf 14564335817))) (node (node (lf 15944596496403) (lf 5973385299) (lf 3252619) (lf 15944596496403)) (node (lf 56628540203047) (lf 53332555800657) (lf 14630469662) (lf 56628540203047)) (node (lf 31339772715033) (lf 1990771) (lf 16643981370) (lf 31339772715033)) (node (lf 129207314768011) (lf 3522863) (lf 129207314768011) (lf 129207314768011))))) (node (node (node (node (lf 1204363) (lf 6241755211) (lf 3424567) (lf 1204363)) (node (lf 47832447000599) (lf 1745107) (lf 3187075) (lf 47832447000599)) (node (lf 1384489) (lf 15101264080) (lf 16107044894) (lf 1384489)) (node (lf 33539064487963) (lf 16309313715) (lf 13825130574) (lf 33539064487963))) (node (node (lf 1812062219) (lf 114363102445710) (lf 3195205) (lf 1812062219)) (node (lf 32437673615379) (lf 53332287348761) (lf 113259361976336) (lf 32437673615379)) (node (lf 1417261) (lf 1612345848116068390) (lf 15436374118) (lf 1417261)) (node (lf 1679561) (lf 16712007896) (lf 16643981398) (lf 1679561))) (node (node (lf 1171471) (lf 123709085573321) (lf 3490139) (lf 1171471)) (node (lf 1288081172555055118) (lf 51133398278219) (lf 119856968712216) (lf 1288081172555055118)) (node (lf 62125695688745) (lf 136904835915945) (lf 15435874350) (lf 62125695688745)) (node (lf 1646665) (lf 3482023) (lf 136354877866086) (lf 1646665))) (node (node (lf 26939175837705) (lf 63228026200147) (lf 3441003) (lf 26939175837705)) (node (lf 1368227) (lf 6510338139) (lf 131951865233436) (lf 1368227)) (node (lf 4094107701) (lf 1925293) (lf 16643981366) (lf 4094107701)) (node (lf 58829979623499) (lf 3522847) (lf 58829979623499) (lf 58829979623499)))) (node (node (node (lf 1105927) (lf 1712333) (lf 3178809) (lf 1105927)) (node (lf 47830836371463) (lf 48934106587159) (lf 3383707) (lf 47830836371463)) (node (lf 7046832169) (lf 106994141352965631956762658) (lf 1335342) (lf 7046832169)) (node (lf 1414163272303001626) (lf 1990869) (lf 126457662455886) (lf 1414163272303001626))) (node (node (lf 5033385995) (lf 53331750412361) (lf 3211591) (lf 5033385995)) (node (lf 50031738740763) (lf 66526963769417) (lf 126453501706256) (lf 50031738740763)) (node (lf 1417357) (lf 127558852591782) (lf 16107462768) (lf 1417357)) (node (lf 1630279) (lf 8658034785) (lf 131956025983066) (lf 1630279))) (node (node (lf 43433863553039) (lf 132505178595473) (lf 3514795) (lf 43433863553039)) (node (lf 1286297) (lf 12765570287405265141786) (lf 133051108442136) (lf 1286297)) (node (lf 32439284441139) (lf 136904835670185) (lf 16643981358) (lf 32439284441139)) (node (lf 5973352521) (lf 3391755) (lf 133057014022256) (lf 5973352521))) (node (node (lf 3422740499) (lf 63228026183699) (lf 3375473) (lf 3422740499)) (node (lf 10773348927599370633250) (lf 6376087639) (lf 1335326) (lf 10773348927599370633250)) (node (lf 30239992635415) (lf 1974385) (lf 14630469690) (lf 30239992635415)) (node (lf 58829174300683) (lf 3326245) (lf 58829174300683) (lf 58829174300683)))) (node (node (node (lf 2617434119) (lf 44535523106831) (lf 3391803) (lf 2617434119)) (node (lf 10330573028832560988168) (lf 12617996333166656897094) (lf 3506559) (lf 10330573028832560988168)) (node (lf 1400875) (lf 133056343859362) (lf 1335354) (lf 1400875)) (node (lf 33539064438813) (lf 1745077) (lf 136353267253326) (lf 33539064438813))) (node (node (lf 13624254603) (lf 62128917192781) (lf 3457359) (lf 13624254603)) (node (lf 10478020865789331144716) (lf 123709622493337) (lf 136349106503696) (lf 10478020865789331144716)) (node (lf 25841409253391) (lf 62129454243881) (lf 442414) (lf 25841409253391)) (node (lf 56630151012359) (lf 3195139) (lf 128657893703776) (lf 56630151012359))) (node (node (lf 25840603750407) (lf 123709085524113) (lf 3342691) (lf 25840603750407)) (node (lf 1253521) (lf 14698496154) (lf 10469425180) (lf 1253521)) (node (lf 63225610002451) (lf 199018786078762) (lf 704566) (lf 63225610002451)) (node (lf 14564270279) (lf 3293463) (lf 14564270279) (lf 14564270279))) (node (node (lf 82814444134824463330082835) (lf 119860996235410) (lf 3391859) (lf 82814444134824463330082835)) (node (lf 30239724216359) (lf 6376054815) (lf 548894) (lf 30239724216359)) (node (lf 1396146124410372118) (lf 13577380161131920359472) (lf 15704342586) (lf 1396146124410372118)) (node (lf 129207314784459) (lf 3440943) (lf 129207314784459) (lf 129207314784459)))) (node (node (node (lf 13356032135) (lf 12322848423588720590862) (lf 3309885) (lf 13356032135)) (node (lf 50029859676187) (lf 1777753) (lf 9663922192) (lf 50029859676187)) (node (lf 58827831894059) (lf 1892455) (lf 1335382) (lf 58827831894059)) (node (lf 614467) (lf 1693423836756508728) (lf 15435874390) (lf 614467))) (node (node (lf 11476885643) (lf 62128917192721) (lf 3359063) (lf 11476885643)) (node (lf 52228882882575) (lf 136904298930329) (lf 10200989720) (lf 52228882882575)) (node (lf 1360112928808026126) (lf 136905372803303) (lf 704558) (lf 1360112928808026126)) (node (lf 127007486189767) (lf 3326211) (lf 15704342629) (lf 127007486189767))) (node (node (lf 113809185431687) (lf 8855378520966094717072) (lf 3211625) (lf 113809185431687)) (node (lf 319523) (lf 53332555816989) (lf 119857237147676) (lf 319523)) (node (lf 133052988022946) (lf 15772246187) (lf 15435874358) (lf 133052988022946)) (node (lf 15638077641) (lf 3408159) (lf 15638077641) (lf 15638077641))) (node (node (lf 29139004497941) (lf 6241820755) (lf 3375481) (lf 29139004497941)) (node (lf 88858040197222780681601030) (lf 12987084341976450695256) (lf 15033171998) (lf 88858040197222780681601030)) (node (lf 66524279136297) (lf 203417369460818) (lf 13825065027) (lf 66524279136297)) (node (lf 981897982156300426) (lf 3178801) (lf 981897982156300426) (lf 981897982156300426))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x175625681490a85 0x175e11882eb0435 0x8922ecc1dd0359 0x4ea2edc22903aa) (w 0x123c22c45dd8096 0x177e24183f688b3 0x12022f0c0af0189 0x2bc2b844818906)) (q (w 0x1796189832a8bc7 0xe721f9c48f07e5 0x2bc2ba45e7866a 0x125c1d545e98b5a) (w 0x17b61f283c90bd7 0x12341d545ef8192 0x17ce23f85f1879a 0x12322fac48f08fd))) (q (q (w 0x12361d5844b091e 0x123c20a45f78606 0x141c11f849e882b 0x10a422483ec8bf3) (w 0xe822fdc1a501de 0xf1c22e45fd8be6 0x179a2ffc32908bb 0x17d420145e78be6)) (q (w 0x18060fc82d28beb 0x1766113820b0bb1 0x916122824b0359 0x4e2125c3cb07cd) (w 0x11cc1f143e781fa 0x6bc114460387f2 0x181e0d782268c0b 0x31a304c23f0605)))) (q (q (q (w 0x1764114460b815e 0x183608f813a8bb3 0x322307c603018d 0x7e427246118106) (w 0x4f2309c4df09b6 0x3241f183c707f2 0x185e28f800c8c2b 0x10da226c44f0899)) (q (w 0x113c21c443788e6 0x101a30cc3fb0873 0x186e0ba83c5878a 0x105a30ec2ef09f9) (w 0x18861ef861f8916 0x32292c5250019 0x124c1d545178a2e 0x188e0fa82d68927))) (q (q (w 0x6b2312c3c707f1 0xbdc2c346278482 0xbd427d462989f2 0x100a314c62905f2) (w 0xf242054403891e 0x1102315c3e502ea 0x18b61f084418906 0xf8221fc48f087d)) (q (w 0x144c006448f878a 0xfe423984948a27 0x18be09e83f98756 0x4f41fec3cb07f9) (w 0x155c15285668c63 0x10fc22546338ab6 0xf261e483e48c6b 0x6921f2c51f01e5))))) (q (q (q (q (w 0xf041f7451f884a 0x7ec16b43c181de 0xbdc17484fe87df 0x18de246830085d3) (w 0x111231cc61f0809 0x123c060463b8916 0x18fe21b83e28c7b 0x190627f83af0a15)) (q (w 0x190e1d683b10b79 0x19162ad83af0acd 0x14fa203c5df080d 0x1822efc4f105ee) (w 0x1861138223007a 0x166230ec61d09f5 0x187630e82f705e6 0x191e28582f70b4d))) (q (q (w 0x32287c50f0019 0xbb427d451b8a36 0x1412174c2e90b36 0xebc2e346498616) (w 0x44c1bd464b8b6a 0x125e22784968c9b 0x190c2dc83af0ba1 0x7740f0837a8b73)) (q (w 0xf1e1e384708c87 0x193e29f82a50a9d 0x16b2328c48308f1 0x89a2d6c55901fa) (w 0x101c09f46538456 0x195e24383b28cab 0x1966077800107d2 0xe7a090c11b0242)))) (q (q (q (w 0xacc1d0465b8666 0x197e24584768cbb 0x10141d0829102e5 0x11dc1e683c308fe) (w 0xe82148c3a908ea 0xa5414581730bea 0xa2e1d482910706 0xa461da83b30001)) (q (w 0x186a0e2c1d50389 0x71411242958302 0x122c1fa41c58452 0x153a1d9c4170453) (w 0x6b21dac57d023e 0x5540c943c38492 0xf2e1e5841a879b 0xc5a20dc1810cb9))) (q (q (w 0xf41b0431781da 0xcd41d1403b8076 0x11de144839888eb 0x604041863d02e5) (w 0x11a623984688beb 0xd6230dc155031d 0x122c232463d823e 0x198614382788cbb)) (q (w 0x119e23c848308cd 0x119223cc3cb0319 0x121c21942298452 0x119612683068867) (w 0x116a23ac3a908e9 0xe4112445b8906 0x6b2332c2d70cc7 0x101c09c46678512)))))) (q (q (q (q (q (w 0x19a615d81ac880f 0xb4a335c1d70359 0x18c4242466d80f6 0x189e12386268c63) (w 0x11d607e863108e9 0x69400086570849 0x53c0a98658884b 0x11d60a484748c63)) (q (w 0xf3212ac2550359 0xa1416943b38766 0x101e20381768caf 0xb52337c1d70385) (w 0x12c251467184e6 0x21406246738a6e 0x122c1ef467585ee 0x123624682fe8cef))) (q (q (w 0xb2433cc63b0921 0x7b4212467b8756 0x754197467d83ca 0x18840c8467f83be) (w 0xb4c02082008d03 0x123c064468385aa 0xcfc1bd468582e6 0x111633b84448d0f)) (q (w 0x98e13582630849 0x11cc135c4950755 0xaf415b81ac892b 0x19de199837a856f) (w 0x952334c2b50cd1 0x274062425184a2 0x89c00d806084ab 0x10602086628037)))) (q (q (q (w 0x7c41df84210869 0x17b406240618002 0x17b602685ee886b 0x152a247c48f02e5) (w 0x1a261d6866386c6 0x1a2e14c862d0191 0x10d2346c23106e1 0x125c221468f815e)) (q (w 0xeaa24bc29b0756 0x10ac0d244918922 0x1a4611583008857 0x11c2349c0910191) (w 0x110a238c371092a 0x24424b4443889e 0x64c1e58498892b 0x122c24843cb8756))) (q (q (w 0x1036211840c892f 0x108e1d581730932 0x88a34ac0870302 0x5da00ec225003a) (w 0x8c41804697881a 0x1a6e14f83068d33 0xe3c34ec3650359 0x1a8604880c48d3f)) (q (w 0xa62351c20f060d 0x7c0e146a58882 0x105a353c32b065a 0x125e0c88417892e) (w 0xb4a354c38b0a9d 0x2bc16646ab83ee 0x10a621481a48d5b 0x111a1d1c5f30745))))) (q (q (q (q (w 0x105c0c74447889e 0x105e2468542831f 0xb2a227c0910a6d 0x175a2f9c3ab0cf2) (w 0xccc1ce46798366 0x1abe2a786a70c9e 0x1282358c04d018d 0x3b418a46b3809a)) (q (w 0x4160738104862b 0x49218cc0ed0631 0x3ac0af40e981d2 0x576075815c824b) (w 0x6f20afc31d0675 0x67c0f941bd833a 0x7c60cf81f083e7 0x56a19dc31d0679))) (q (q (w 0x38c0ac415b81c6 0x3fe06f80fe82b3 0x402138c1a104e1 0x6740dd410181be) (w 0x6e60ce81b88377 0xc32187c0e5061d 0x394188430d81ca 0xcf617686108623)) (q (w 0x178220dc3af0835 0xec430445e185e6 0x1860cf80608c13 0x19f2090c0e10241) (w 0x6841314611833e 0xef61de800084c7 0x21dfc3bf0001 0xee400043b7876e)))) (q (q (q (w 0x61dd80008773 0x1da019c3cf0065 0xfa4077407787a6 0xf3e1f580ee8777) (w 0x692077c3ed01dd 0x12641d541a5884e 0xf4e24583dc8757 0xf62019c48b0065)) (q (w 0x120c03b43d98906 0xf4623983d080ef 0x10b21eec48708a5 0x12241db43e9890e) (w 0x69624481a4876f 0x21dcc47d0771 0x11b41e7400188da 0xf5e22483d6879f))) (q (q (w 0x10a21dec4490779 0x10841df43eb8892 0x39e073800c877f 0x32076c0ed0019) (w 0x13bc00640eb81d6 0x1086293800c87db 0x32213c52f0019 0x14ac00644298a6a)) (q (w 0x1600280f2801b 0x3ca004c00901e5 0x68c187400b8016 0xc360d1830c81e7) (w 0x3ca187c1a30621 0xc6c18640f38636 0xc3e18d830e861b 0x1252188c2f70d41))))))) (q (q (q (q (q (q (w 0x6bc111442d85ee 0x114e1c781ac8893 0x3ae004800501d5 0x13c2236c1eb0cf5) (w 0x17ac2218299010a 0x11f61de840088e7 0xe22241c20d05a5 0x18fc0634487850e)) (q (w 0x122e06384f08913 0x89c111803d0405 0x9ac2348354807b 0xefa24ac1eb0407) (w 0x1266064808f0116 0x8ac12d86b30439 0x149e184835489df 0x14ae07983bf08ad))) (q (q (w 0x2400580050a1d 0x14d606d82c28a5f 0x13411a84890439 0x135404f86748913) (w 0x19ee06d80d5097a 0x19f61f082ab0d49 0x114a227c44f09e1 0x6ac29a46a1841e)) (q (w 0x14d622986a1060e 0x264350c26105a9 0x14d61c585348d4b 0xb2c166826f0c21) (w 0x111416546b385e2 0x18441548296888b 0x31c045808f0432 0x17ac22183c9086a)))) (q (q (q (w 0x866248863b059e 0xf24154c67b09e1 0x19f2308c53f0bd6 0x13c4134867b010a) (w 0xdfa33dc0db097a 0xfac230467d8612 0xaac042868a88c3 0x135404f82188d17)) (q (w 0x14342a280d109e2 0x1ad604282988433 0x14fa35bc04d0191 0x19ee29a854d0cf6) (w 0x181e14d80470c0d 0x36c25e867509e1 0xb5404c83ab0496 0x19d60d6853f050e))) (q (q (w 0xb44020801d0a1d 0x184433a85408083 0xf8c21b84ee85a3 0x96c250804d018e) (w 0x13c4026868a89df 0xb42287c0db097a 0x9a429f42d18bbe 0x19d604285ee8c23)) (q (w 0x1ae61df84310375 0x1aee183820f05a1 0xcb20dec0150379 0x16421246bd81ea) (w 0x7ac185835480b3 0x6f235fc3630a92 0x69410e821b085e 0x12f2360c2af05fa))))) (q (q (q (q (w 0xb7c15984d5019e 0x17ac22683010606 0x1aca361c54f0462 0x27c21a80c70022) (w 0x128406684d509e2 0x14342a283010466 0xabc15682b3097a 0x17ac22684470792)) (q (w 0x1b02066c48d0a9e 0xd8c35f854903d6 0xb6c16e853b0a8a 0x124421c865d054a) (w 0x152c066854f0bd6 0x34c25042af8d86 0x17ac22683030466 0xabc06682df09aa))) (q (q (w 0x8740de821a819b 0xabe327848c837b 0x6d414d80110441 0x1afe2f285488d67) (w 0x175e14b82c70bad 0x151c07984950d7d 0x15141f584550a9a 0xe7419981b30a76)) (q (w 0x10e42eb81af0362 0x124c2f584410902 0x1aba24ac2db05ba 0x3cc22a83eb038e) (w 0x15240f583550612 0x84c29d854506c6 0x152c2a382db05ba 0xabc327853f092a)))) (q (q (q (w 0x124c240854f019a 0x15222ebc4910cba 0x98c014836306b2 0x1acc10d8221045e) (w 0x197421c8297058e 0x124c24885eb0882 0x12542a585d70366 0x153c28685450a7e)) (q (w 0x193c06682af05ba 0xd8c1b48682819b 0xa5c13085410426 0xb1e0d984930882) (w 0x125610482070435 0x86c0158011077d 0x33416345d7843e 0x17f2066c64f0a7e))) (q (q (w 0x117c1ce815f0222 0x57e2498481034a 0x6bc10a85270655 0x9fc0d682970682) (w 0x14ec2a2815f04f6 0x124c220854706de 0xda42a484910cba 0x153c117822d06c6)) (q (w 0xc0c066864f0a7e 0x3362f5844d0c9e 0x152c0afc2310bed 0x7ca066c64f019a) (w 0x69610f821b0056 0x12320f9c20706a9 0x872066c64f019a 0x764196421583c6)))))) (q (q (q (q (q (w 0x14c212427b8662 0xb5c03d8278858f 0x6ac0fb86ab08bf 0x7fc00382768a4f) (w 0x1aae04286b684ef 0x6cc14b46af8942 0x1afe0f182d68d6f 0x83422fc45f05a5)) (q (w 0x1ac2361c1ab0d83 0x13c4250809f088a 0x86406c84d505c2 0x14fc161826901a2) (w 0x150c16881ab0a9e 0x1b0c2a086bb019a 0x1534066854305a2 0x13c435584bc8433))) (q (q (w 0x12842f583c901b6 0x150c183825705c3 0xb5a222c219019a 0x9e4003807b0402) (w 0x1abc27842018d06 0x150c2f583c901ba 0xaf425e8279819a 0x8640668543088a)) (q (w 0x9e429f42198a7e 0x14fa13cc2bd097a 0xc1c12bc25705c2 0x3342a182190a6a) (w 0x150c10c853504f2 0x10cc28f40cd819a 0x6cc10381a5834a 0xa0c11886790546)))) (q (q (q (w 0x9e6230833a8433 0xb5c170c1e306a9 0x7c33783a6888b 0xa7200fc32b065a) (w 0xb1a230c26d0116 0x884132822f045a 0x1acc23082970436 0x86418042c78366)) (q (w 0x9ac21b83530606 0x86611885eb089a 0xcaa337c03f01d1 0x75c3534679868a) (w 0xae40d646a78656 0x14c02c42b98582 0x118416382210542 0x166116822f0366))) (q (q (w 0xa341a2867d003d 0x78c0fb821b035a 0x14fc22f83030426 0x152c11883930a9a) (w 0xccc1d3401f86c6 0x7a116c37103ef 0x17ac3288437089a 0x7e066849304d6)) (q (w 0x152c160c29f02bd 0xd9c3378360858f 0x151410c853e8cdf 0x151c1b1854b0a76) (w 0x7e2a08543003e 0xdd40e9810f04f1 0xcfc1d341d386e2 0x10e402c821a8433))))) (q (q (q (q (w 0xc8a02cc1b30886 0x33429f81b303ee 0x151c185849308b6 0xdc20fbc0cd0432) (w 0x9e61d382310666 0x152c2378543019a 0x15242f8854d03ee 0xcfc35341f7803e)) (q (w 0xb1e0668213058e 0x5c07f83bd07e1 0x10b414d81ef0216 0x164191832908c2) (w 0x143429d85450366 0x116c29f84430616 0xb1c2a385eb0926 0x150c2a681f7053e))) (q (q (w 0x7c2a4831909e2 0x7e33782d6802f 0xb4202cc5270a81 0x5c183805904ae) (w 0x6ac105845e80b3 0x3fe00b8541060e 0x42e249865106fd 0x3fc16881a90401)) (q (w 0x150400b821300b2 0x19a415a86c080b3 0x3342a0801700b2 0xd8c13c854a802f) (w 0x150c06685f108de 0x6a40d582d080b3 0xb441a7852e81ff 0xe9c1ca836506ce)))) (q (q (q (w 0x152a02cc0cd00b2 0x150c066833f0d1a 0x7de2f8846f0666 0xc2c19181b30a7d) (w 0x124c22d81f70a8e 0xccc02c85490a9a 0x1641d380cc80b3 0x164154801680b3)) (q (w 0x1662f583c90a7e 0x1620fbc30b0405 0x162100c0cd074a 0x1a9a101c6630582) (w 0xc6410080590426 0x1ada100c5430406 0x17ac221853f04d2 0x5c14f82010a8e))) (q (q (w 0x105a100c0590a9a 0xa7c2394203853e 0x14fc13482bf097a 0x153402c80cd0402) (w 0x20c0624017802e 0x3341c5801680b3 0x3360f18448802f 0x117a100c0470915)) (q (w 0x4b4074420b83ea 0x4b61c981ac81d3 0x7c628f843303e1 0xd4c0f882050601) (w 0x95e017853b0a8a 0x894023849909e1 0x5c29e850d0a76 0xb06185837e84f3)))))))) (q (q (q (q (q (q (q (w 0x92612182490259 0xb040e982c78a96 0x79c21582790456 0x14ec2a282570a92) (w 0xa8c1cd80170a7a 0x17c4237844b0542 0x123424986510792 0xb24165802f03c6)) (q (w 0x153413485eb088e 0x18020e9c5430a7e 0x6ac10541e7850e 0xe9c1a2812d04af) (w 0x80c00b853d04f3 0x7a160c1d30a82 0xb2618b801f83f2 0xc8c0d782e10445))) (q (q (w 0xc2c00b853d0666 0x124432e849308b6 0xb242a68549074e 0x5c29e85410a8e) (w 0xb042f8844b0d22 0x74e101854303a6 0xa6414b80190375 0x74c15785428377)) (q (w 0x10603d804083a7 0x80e0fc860105ae 0x26414b82010c09 0x7e430082d704c2) (w 0xce407c83248403 0x88e0f1822481f3 0xcba157c1bf0d3d 0x1e416a42c18666)))) (q (q (q (w 0x74e35481d28593 0x105c0e9839b0c9d 0x90c1e141d38a86 0x113c30380c885c3) (w 0x10fc100430189e2 0xc0c228844b0496 0x14f4101822b0a86 0x48c1ad4201802e)) (q (w 0x13c430585388247 0x60429b4203808e 0xca6221847a8647 0x8ac0d78203044d) (w 0xf242218303052e 0x14f42f885eb0896 0x14fc1348543002e 0x152a101c5410a9a))) (q (q (w 0xe9c19f833308e2 0x17c4237822c8673 0x42a19fc3630a96 0x151c19f85490616) (w 0xa7c17e864f0672 0x150429f82690406 0x42e2a681d30a86 0x80422f83930c9d)) (q (w 0x5c29e854303f2 0x19e20e9c53f0216 0x8ac1804201837e 0x112c1e484430606) (w 0x14fc2a185f10bd6 0x193a101c0170a7a 0x150c101829f04f2 0x9e600b853d0216))))) (q (q (q (q (w 0x18040f181f70a91 0x42c00b853d05a6 0x7de2a682790a8e 0xc0c222822b0081) (w 0x17c4248844b0cba 0x150c00f85490616 0xc5c00b853d0216 0x7dc2a682790a8e)) (q (w 0xc0610781ac83ef 0xdfc278828f0869 0x111404c81f70a7e 0x124432f830b0cba) (w 0x9e42a381d30a92 0x193a085c10b0a9a 0x80c2a1810b0716 0x188c02082d28217))) (q (q (w 0x9a414c404183ea 0x78c30882ce83a7 0x9a414b41f7844a 0x14fc33a84f08407) (w 0x13c404280c884f3 0x3fc31381f6851f 0x11c00b853d0216 0x1354278809f018e)) (q (w 0xeac125810b01aa 0x15342a085eb088e 0xce61b4866883ef 0x69c0eb83630079) (w 0xaec191854e867f 0xe8c29a82bd097a 0xf42f28547066a 0x5c29e80ff0c4e)))) (q (q (q (w 0x78414f854b034e 0x14d415d854f03ae 0xc1a01ec10b03ee 0x14f407f82bd8c4e) (w 0xf601e810b002e 0x14d401e833f060d 0x14f407f862703ee 0x12f201ec10b002e)) (q (w 0x89c02382b704f2 0xc1c02082d103ae 0x14f407f8627007a 0xdea00bc10b002e) (w 0xebc2a7803d874a 0x4b207fc3b10a96 0x7de1a4810b86d2 0xebc2a7827986f6))) (q (q (w 0x199a168c3b10a96 0xec42a581dd06d2 0x7dc1d3432385a2 0xebc2a783230693) (w 0xc8e2a183b10a96 0x1354250809f0911 0xdc606a80dd09e2 0xf0e19183a5060d)) (q (w 0xf0c1d383650cd1 0x15041b881eb0a92 0xeb42a783230a7a 0x1a8c12f4371802e) (w 0x1a121e1c30501ba 0x77c1d344178106 0xdc418283c38786 0xc8c2a583ad0a9e)))))) (q (q (q (q (q (w 0xce41834305802e 0x78433d43398646 0xce4183837b0a9e 0xc1400b83230a82) (w 0xdc621c846a8673 0x1522219c39304a1 0x27c27781eb0d12 0x153c06a84f109aa)) (q (w 0x150418283390866 0xc1600b83230a7a 0x153c2a5824904f1 0xc1400b83af0762) (w 0x13c422086b48493 0x153413482a907c2 0xafc29a853f097a 0x9242a185410576))) (q (q (w 0x19ec2a04279853e 0x9242a182790a9e 0xeb42a5824d067e 0xc1400b82790a9e) (w 0x150c18382490a86 0xe4c2a742798492 0x9342a58627075a 0x150c182801704f2)) (q (w 0xa1434142498492 0x9e61b48363035a 0xec42a580ff03ba 0x1b0207fc249002e) (w 0xaec33482b50a6a 0xa1607f85430492 0x1a0c29f82610a1d 0x128413c81a706c6)))) (q (q (q (w 0x153c1d6854b01ba 0x14f407f8543050a 0x152a07fc249002e 0x82a01ec3b1007a) (w 0xaec33482b50a6a 0x92400b803d0a86 0x904334403d81fe 0x152c121812c834f)) (q (w 0x7740d385430762 0xf607f8017007a 0x190c12680410ccd 0xebc1d685430a96) (w 0x5c07f803d0a9e 0xc1c2a1403d8492 0xf400b82d10083 0x152c01e834881ff))) (q (q (w 0x69e2a180170762 0x69c01e83c301fd 0x69e07f81a70866 0xf8c16984370429) (w 0x8ac287828f04c2 0x13c402680db097a 0x96c250853d0492 0x150c07f83ad0a96)) (q (w 0x5c0d3854f075e 0xb1c16840ff8a7e 0x10602081a78762 0x82e12082470259) (w 0x1060d385430082 0xeb42a184650a95 0x3fc020854f075e 0xb2a00bc017007a))))) (q (q (q (q (w 0xc4c1b0403d814a 0x3fe0f585588083 0x69e05380ab077d 0x1400580090a25) (w 0x1860158060842b 0x6b2121c66d05ad 0x3f42784249837e 0x4a6094865884f3)) (q (w 0xcac19881130209 0x15c408f85b6820b 0xa3e1d9813a850b 0xcba074c0e906c1) (w 0x52425242a983c2 0xb1e0aa8382856b 0x4e2165c65f0705 0x5540b842d187fa))) (q (q (w 0x68c18d8658860b 0xc8e19983728347 0x19da19cc0fd0b69 0x6fc154433f8456) (w 0xd2633483068553 0xd821d9c30b0701 0x17424f43c3841a 0x12c2534433809e)) (q (w 0x87a21fc43309f2 0xfe409f44458366 0x112602e85ee87f3 0x156a227c0fd0c5d) (w 0x24414c43398672 0x13e404e84da88a3 0x27427344618ad6 0x872235c5790a0e)))) (q (q (q (w 0xec434644718462 0x11e623c83aa88e7 0x145a23dc0db0ab5 0x12260058009000a) (w 0x2c002800907d9 0x70e13d81c28917 0x3ca24cc25106f5 0x7ac10d44a188ae)) (q (w 0x7b40f28262897b 0x7b60d5825c83cb 0xcb419581d50c99 0x9441834263869a) (w 0xd2e1a583a689ab 0xd2e1a583950915 0x77408544ef874a 0x42e277834b06f6))) (q (q (w 0xb321a5c1eb09f9 0x9640d644ef83d6 0x143608f835684b3 0x9dc13a81fd07d9) (w 0x143e003815c84ef 0x143c0ff82c907d9 0x70413b838902d2 0xd7c1e182af0352)) (q (w 0xd7c1e184530626 0x1ac21f41c18626 0xdec28341ff827e 0x127c219821f046a) (w 0x7fc1fd843900d6 0x6bc01d803509e2 0x7041b0811709f2 0x18a40ed81d903aa))))))) (q (q (q (q (q (q (w 0x1a7c13d80f5055e 0xc4c07440358626 0x122a01ac1c1006a 0xcc408983670722) (w 0xd618980350bca 0x8601180210bf5 0xee18585ff04d5 0x44e2be82ab0981)) (q (w 0x97a0e0c2b30975 0x132a0ecc1a90356 0x14220edc5b7054e 0xca41c24035806a) (w 0x15520ffc26903a6 0x155213bc5630462 0x1441df42af80ba 0xca61cb81ac8593))) (q (q (w 0x83e0ee820f0ccd 0x3aa1afc2f30d59 0xbdc22840eb8016 0x74e17781d288a3) (w 0x182a229c2f90d61 0xbdc34942f385e6 0x68e07281a28a1f 0x7c2289c3b10d31)) (q (w 0xeb42f341f1833e 0x14be17b868a8a2f 0x11c2101c2ef0405 0xbac289447185d6) (w 0x11b6178846c85d7 0xb5a289c30b0649 0x6cc193453583f2 0x14e622b830e8a6f)))) (q (q (q (w 0xd46196827b06a1 0x14004800b0851 0x70e0e183308853 0x16ec2d481d30b35) (w 0x14ee0f5835a8663 0xdfa022c2110089 0x2c076421184d2 0x39a076c0050012)) (q (w 0x8d42ca40e78016 0x7741d3437f896a 0x52424f41dd83be 0x140c1d9850483bf) (w 0x14f60aa81728767 0x2c00480050019 0x24002851a801b 0x3f42aa451b8016))) (q (q (w 0x83c1bd45418b1e 0x137a0fbc1f7074e 0x119c1c0420f813a 0x119e0aa830b0a1a) (w 0x83a2a1c65107c1 0x20c262420f815e 0x47c2b045458122 0x1429245478aa2)) (q (w 0x17da292c0090016 0x2bc2694549875e 0x27c26c454b814a 0x13d4042856c8a9b) (w 0x2142ab454f8982 0x10822a2c545097e 0x1086004800b000a 0x132a2f2c0db0981))))) (q (q (q (q (w 0x78c1ac45e781b6 0xb4616883aa8bf7 0x4a22ffc24f06f5 0xa609e81390052) (w 0x162094c189018d 0x18ac02c4605813a 0x1b40a981768c0f 0x184602e80c88c17)) (q (w 0xb0a163c269058d 0x12c27d46238512 0x19360fc85868c5f 0x193e0bf817b0781) (w 0x88a0fec1fd0c2d 0x2bc1384223808e 0x198e234835684e3 0xa42333c0cf09b9))) (q (q (w 0x27426e466d8156 0x18a40fc861c8cdf 0x1874057818e8ceb 0x137233bc4fb0b32) (w 0x32a33cc09d01aa 0xa4233dc1910c42 0xcd41cf467d811a 0x1a260c384228d0b)) (q (w 0xeea345c2df0079 0x36c262468d832e 0xb7c31b46918302 0x54c305818e8d27) (w 0x5c2305c3ab081a 0x5da34cc17f01ee 0x19b2353c13f0176 0x374254466d814e)))) (q (q (q (w 0x19f2355c04b0d53 0x3dc318467d8112 0x1ab608c811d01f6 0x3e223cc11f08f1) (w 0x54c31883bf0a72 0x14e61b185a281f3 0xf74357c30d0701 0x196c19646b18776)) (q (w 0xbc1ac465b8626 0x2ee05d84fa8d67 0x19be067866f09f5 0x2ec0ba8181098a) (w 0x3f435ac191027e 0x1aee19a85388d6f 0xc9200cc019064e 0x115c187c30f0d76))) (q (q (w 0x3e400c81750c9e 0x168435b811d0232 0x3f428e859d0b02 0xc9608f86b481f3) (w 0x4640bd80190cb1 0x1a640b88177023a 0x14742ce8581031a 0x55407c401981fa)) (q (w 0x116c19285a10032 0x182c30f83fd081a 0x3f424883ab0926 0x182e33781908033) (w 0x1664081827503f9 0x6b41f282cf04f6 0x1041e1836703c6 0x131430581170316)))))) (q (q (q (q (q (w 0xe2424382610836 0x17ac223814d0722 0x168418984930902 0x124430f83fd064a) (w 0x642cf83ab081a 0x19f427d4103875e 0xc960bd83bb03fb 0x5c40bb811d0232)) (q (w 0x1604081818d0d32 0x124430f851d0b3a 0x40e1d783ab081a 0x11541f2c0f30a19) (w 0x1684359860b877a 0x5ac356865b0322 0x14742ce858102a6 0x3ec07a859f06fa))) (q (q (w 0xccc1b985a28cb3 0x4c4189832d06c6 0x11e40c6866f8b42 0x167c08180f50cb2) (w 0x124432e861f0032 0x17c423784930902 0xc940bb4103875e 0x14742ce8581060a)) (q (w 0x1aba192c1550d32 0x29c27d465988aa 0xc9407d8659077a 0x11e40c6811d0232) (w 0x40c2d281550c36 0xeac30f865f081a 0x14742c080190922 0xba429f85570ada)))) (q (q (q (w 0x662cd85a7075e 0x13ea081c1430a71 0x32c27d432580a2 0xc9400886308197) (w 0x14742ce858102ea 0x4140df8586864b 0x3e29f800f00b6 0x9402a864d01d1)) (q (w 0x4e4081800f0c62 0x14742ce8581027e 0x6b429f85570ada 0xc4c1b2814d090e) (w 0x7e42388586801f 0x19dc1b0802583c6 0x5dc05d85a1022e 0x55430d8479031a))) (q (q (w 0x10341c585a5062e 0x12441d584390c3e 0x155c18f80fd0bd6 0x1560fb85a30762) (w 0xe0202dc38b0031 0x941b080e98612 0x63c0bb80bb0cee 0x103432f85eb0872)) (q (w 0x45c23c85a10756 0xec4248861f031a 0xc8c196402582aa 0x9407a813101d2) (w 0x187c32f846f031a 0x16940aa84910be2 0x15b402a859f00b6 0xec429f82e90aae))))) (q (q (q (q (w 0x166c00c81f70b46 0x15c02883bc8033 0x4ac08c8138804b 0x16e01284fa80ab) (w 0x16742c0817f01de 0x43c1cf40e98a3a 0x4fc09c80e9064a 0xebc0a78153030a)) (q (w 0x154240859b0b4e 0xd4c187410381fa 0x2ec09f410586fa 0x168408f81318796) (w 0x5dc3278457020a 0x116c02a810302e2 0xeac24983fd081a 0x14742ce85a7075e))) (q (q (w 0xe2c07e859b05d2 0x14fc2ab80190ada 0xeac1fe81308207 0x41408e81fc820b) (w 0x5dc34c817b0776 0x103402a83050263 0x169c1d783ab07fa 0x55428e859d0b02)) (q (w 0x6361d8837282ff 0xa420880810305 0x440c68337079e 0xa60b380fd027a) (w 0xa4099812909f5 0x1541828177020a 0xf241fe840d08de 0xec42f583ab0be2)))) (q (q (q (w 0x5fc1cd81f70b46 0x3f408185a502aa 0x15b428e859d0b02 0x166c174853f0aae) (w 0xac16740298032 0x43c00786310b32 0xc4c1c48261073e 0x111c28e859d0b02)) (q (w 0x53424984810bd6 0x10340ba80110272 0xff429f813f0aae 0x24a007c56d0756) (w 0xf5c01280818836 0x168428680f308aa 0x3a40ba8011001e 0x54c0c38185027e))) (q (q (w 0x197428e8581029e 0x124c240840d0922 0xebc1d583fd00aa 0x167c0bf85a50b4e) (w 0xba42cd80190052 0x3e2b685570a7e 0x154007813102e1 0x155c28e859d0b02)) (q (w 0x10341fe80190a7e 0x166c2d383af0756 0x14aa007c56d05d2 0x18341ac850d0056) (w 0xf741f240e98256 0x196c2d080e90776 0x53c0a9818502d6 0x167c28e859d0b02))))))))) (q (q (q (q (q (q (q (q (w 0xdf407b80fb01ea 0xc4c13d869e81d3 0x5cc036860a8207 0x4a6359851d0b02) (w 0x66a098c1970ccd 0xa44099c41d0142 0x131409883bb079e 0x4a40bdc18102f6)) (q (w 0xf2c08185a10d66 0x167c28e859d0b02 0xeac20684910cba 0x47c337412986fa) (w 0x19742cf80e90252 0x12041d583fd0922 0x3d42f8846f0926 0x202074c0f701f6))) (q (q (w 0x19641eb83bd0156 0x197c28e858100da 0xf2c24984810922 0x1aba040c3af02aa) (w 0x4c4327812988ae 0x2043448181098a 0x197c28e859d06a6 0xebc0aa83cb0922)) (q (w 0xab413880928103 0xf542fe83830836 0x1b41df8001087a 0x197c28e85810a7a) (w 0x12041d5840d0922 0x5ec0aa83af0926 0xf2c04085a10d66 0x197428e859d0b02)))) (q (q (q (w 0x16940aa83af0922 0x197c03883828003 0x19641de80cb0922 0x47c08e8189026e) (w 0x3a42d281550002 0x197c00780fb01ee 0xebc2f584910792 0x15b428e85810b4e)) (q (w 0x166c174853f0aae 0x1692000c0290032 0x3e2ab81550716 0xdca036c38b0001) (w 0x4a41e0810d0222 0x5dc0b38105023e 0x14742ce805502e2 0x10341fe84910cbe))) (q (q (w 0xec42f8846f0756 0x13ec06b854480ab 0x2ec09d81490952 0x16040d384fa8103) (w 0x74419d40938a3a 0x32e095837506e6 0x32c1e781330345 0x118c09483810d66)) (q (w 0x20434481670126 0x155c28e859d0796 0x197c0fb85a30736 0x17c423783ab07fa) (w 0x206248865d001e 0xefc0b380710a79 0xe041c1830d08ae 0x47c08e81190d62))))) (q (q (q (q (w 0x15407d80f70102 0x1034007806d0b4a 0x160424883ab0cbe 0x155c2b6851d0b3a) (w 0x14fc014801905d2 0x40fb85a30762 0x160402d40018b36 0x151427d400f8a3a)) (q (w 0x64433c84fa8033 0x5d2014c3f50c3e 0x187c20681910176 0x3ba02ac4910756) (w 0x168c0a18147001e 0xa409f813906c6 0x54c0a7851d0b3a 0x9ec243869c801f))) (q (q (w 0x3d407e859f0626 0x36c00c405b8b4a 0xeac036c40d02ea 0x1a12040c55700b6) (w 0x116407c409388fe 0x5541f98403082a 0x16841b185a30126 0x167c33a80408127)) (q (w 0x45c04080930b4a 0x5342d0805b001e 0x5d2007c55702aa 0x2f405f81910c72) (w 0xa409f805509f6 0x12c0604041823e 0x37402dc4a900ab 0x64420c80818792)))) (q (q (q (w 0x1040b784fb0cf2 0x3e2ab800f023e 0xa409f86ab09f5 0x1aac33d4029823e) (w 0xa40b784fb0cf2 0x168c1b185a1023e 0x155c00783a9075a 0xa60368556801f)) (q (w 0xe3c1d086270d35 0x12141d580418c52 0x152014c5a50052 0x37424284a90496) (w 0x3a40b784fb0082 0x61c2d2802901fa 0xa62ab8155001e 0x155c26285450c0d))) (q (q (w 0xdea020c0db09f6 0x9440d680558682 0x3f42cf8369071e 0xea41d685a30082) (w 0x169c00781870052 0x1a442ab81550b4a 0x429f85570ada 0x12c2fa400f8b4e)) (q (w 0x36c06e84c50952 0x155c27d867909f6 0x9341bd40298b4e 0x3c014853e8083) (w 0xe2c007c0010ada 0x14f4040840a8053 0x19e42ab80db0a8a 0x151402d406d89f6)))))) (q (q (q (q (q (w 0x106406d80dd0792 0x13ec33c85570c36 0x5dc07e86b080b7 0x197c1e2811f0232) (w 0x3041ef83e1051e 0x1aa40aa804b0292 0x36c262854502fa 0x1674036805b02ce)) (q (w 0x155c0fb85a30a3a 0xa42d284fb0cf2 0x429f856d001e 0x3e301813a8003) (w 0xa61b0803f05ad 0x1a201fc25304b1 0xd340d640238046 0x1a60ee830680b7))) (q (q (w 0xd62036c1eb0c79 0x11f40ad40818446 0x2ee1a185fe8127 0x2c61dc83db0161) (w 0x2f60648603027d 0x1ce07180730125 0x13ca049c04b0939 0x21c25d40bf855e)) (q (w 0xd3c28d40c18a8a 0xb8c21540cb835a 0x118421a40e985ca 0x2442ac40f98892) (w 0x81416641058b32 0xb7424886370c76 0x3ae0b480ea8223 0x173208ec0af0aa1)))) (q (q (q (w 0x19540bb4129876a 0x4ce07e85368263 0x24002800b084d 0x54e13284248017) (w 0x13920adc0fd0a25 0x33c2704171819e 0x17240fb85cc82f7 0x5fe0ef850682fb)) (q (w 0x6162bc811f0b91 0x6262b5805d09e9 0x114a0c6c2b50af1 0x27424e418f813a) (w 0x68e2358149094a 0x7762d980af0af9 0x12920efc1af065d 0x34c21f41fd8096))) (q (q (w 0x93606984ae8447 0x12c25580af0949 0x39a128c0c9018a 0xe8a004c009000a) (w 0x35c25240e7866a 0x9542f084de84a7 0x996307813a84b3 0x15b20edc1db0b41)) (q (w 0x112138c4c1054e 0xbd42224045825e 0xa3e17884bc825f 0x952156c2e70d15) (w 0x38c35642af85da 0x68e0d1817e856b 0x1122171c0e30c61 0xbc427742e785f2))))) (q (q (q (q (w 0x7fe17781fe85db 0xca20d4c1a903d9 0x34c25641ed86d2 0xaac24d42ef8096) (w 0x79c0ec42f1896e 0x76623b8399060e 0x47c0c281490961 0x15b4152857085eb)) (q (w 0x8e411e83ea85f3 0x8f617c857c8473 0xbe62a5820f09f9 0xe12182c231025d) (w 0xe22187c0e301ca 0x54a03cc07900f6 0x9cc313407b84da 0x9b60fa866882a7))) (q (q (w 0xfb2191c38f0c4d 0x140a192c61705ee 0x141a19dc59f05ee 0x19921a0c5a305ee) (w 0xbdc27a437383f6 0x36c25d43998ada 0xbdc2ab43a18302 0x60414543a989e6)) (q (w 0xbdc28484bb02aa 0xadc1d480010732 0xba412b86690c8e 0x95e17483070c52) (w 0xed625482f7093d 0x14240aa83a10515 0xea4000839905ee 0x90409682e90c8e)))) (q (q (q (w 0xba43148257048e 0xbdc26242418c3a 0xba40c080db0976 0x37400d42478752) (w 0xba416181d70552 0x74192401b8c52 0x7631483730486 0x7d414486430359)) (q (w 0xba41838629003a 0xe2403c815c84af 0x11d42ef407985aa 0x9d4192805f076a) (w 0x11c19d831500f2 0x91c1d485d90036 0xe4415b81fb0682 0x7d41c781ad03ae))) (q (q (w 0x18a4323829f003a 0xba4183824104ae 0x6606080188037 0xba431483230035) (w 0x9b400e401b8482 0xba400d8629060e 0x17c1c6862680bf 0x904174801b0c52)) (q (w 0x18040a9801c8037 0xba400d86290cea 0x1a0a00dc61d0482 0x8200ec1ab04e6) (w 0x8604a809700fe 0x123202fc01b0bd5 0x3f41fc40798036 0x6c31b407f8036))))))) (q (q (q (q (q (q (w 0x54e00d85f08183 0x57600d862b0189 0x6ae27c82310a0d 0x17220ebc6210325) (w 0x16ba120c5cd075a 0x165a123c5b3075a 0x10a212bc58b075e 0x141a136c525075e)) (q (w 0x16da13ac50b075a 0x5c08f8129075e 0xebc2d4428b8036 0xeb42e242a98b66) (w 0x33c26342b78b8e 0xba600d82fe8587 0xbde25780fd0945 0xbfe2e280fd0ac5))) (q (q (w 0x17ca192c01b0925 0xd2c282433b8036 0x31600d80c48683 0xa5a064c01b0191) (w 0x6c18142978036 0x31e00d80c68607 0x1822061c01b0185 0x6c166434b8036)) (q (w 0xa6e00d829a859b 0xa6214ec01b0539 0x6c16742998036 0x87600d821c859f) (w 0x86a10fc01b043d 0x6c110421b8036 0xdce00d85ee8443 0x9521ccc01b0c29)))) (q (q (q (w 0x6c21142558036 0xea600d86948743 0xeaa1dac01b0bf9 0x6c24843ab8036) (w 0x9ae00d826a8773 0x175a0dec01b0379 0x6c1e543c18036 0xf5600d84348797)) (q (w 0x6921ebc01b0929 0x6c00b41a58036 0x6ee00d81ba802f 0xf21edc01b0bed) (w 0x6c01d403d8036 0x16600d80588077 0x15221f6c01b0c09 0x6c23c43f38036))) (q (q (w 0x100e00d869287f3 0x113a168c01b05a1 0x6c08844118036 0x105600d84968223) (w 0x105a211c01b0bd9 0x6c28b44178036 0x99600d8264884f 0x2f2073c01b01cd)) (q (w 0x6c12c40bd8036 0x94600d825084b3 0x3e21d1c01b0745 0x6c0af40f98036) (w 0x10d600d868e82bf 0x173a00dc01b0c21 0x13a221ec3b103ee 0x110c14d444581aa))))) (q (q (q (q (w 0x151400c84f28893 0x113e07e81308033 0x114e06285e10a99 0x32222cc62f0951) (w 0x8340d64463809a 0x8dc237837488eb 0x11de31f821e846f 0x32223cc09d018d)) (q (w 0x1092007c04b001e 0x4e203ac27f00ea 0x26406141398212 0x120612583aa88fb) (w 0xad40ba44858186 0x124615a813c891b 0x1772249c11f0795 0x10f42e944958292))) (q (q (w 0x9a419d443d875e 0x125e13482ce8677 0x118a085c10b0a15 0x11223bc04d08ee) (w 0xde112806b006e 0x312022c619027d 0x98404c82990c5a 0x1ae106848305ae)) (q (w 0x10dc14c81e50439 0xf8c0da81b10882 0x134064847707c2 0x6c6351812c818b) (w 0x31a0dac15502ed 0x114c2b741e58096 0xf1c135420d84b2 0xa76221829c84b3)))) (q (q (q (w 0x17402f83c9018d 0xb2e16583b8878f 0x39607080e506b5 0xdea229c43704d5) (w 0x11a413544778686 0x89c0fa82488907 0xb32122c245044a 0x6041da424985be)) (q (w 0x128c0c784d6859b 0x63e06e80d509e6 0x4f409f82f50319 0x9f40158424876b) (w 0x44401e835f00e2 0xf240638011088e 0x73c04e83d500be 0x10aa01ec0c100f2))) (q (q (w 0x74a038c2a10546 0x73e15383030c6a 0x17a052c0a50491 0x120c1ad42498892) (w 0x16bc057857884fb 0xd7e34b83aa86b7 0x16ea1e5c1550795 0xaac15284cf01b6)) (q (w 0xbca224c1f70ba6 0x2442d242f38902 0x126e28483730907 0x12a6284848305cd) (w 0x3ec17181ef06b1 0x64c09f819701ee 0x187c32e86250322 0x27406383df07c6)))))) (q (q (q (q (q (w 0x170c2c280d509d2 0x16ec08f850900ba 0x159400b84a9087a 0x1a615d80688953) (w 0xc1c06e836504bd 0xdfc06285b084bf 0x6406e8527096a 0xa7c15f86690b4a)) (q (w 0xeb42e9806904be 0x142429885c30b9e 0xf2402f83630426 0x354274809d018e) (w 0x172c00b850900ba 0x33c27440c58952 0x92c26780c7013a 0x10f417383ab0106))) (q (q (w 0x1742b280c50b76 0x12d2062c0170a12 0x31c267804b01b2 0x15ec284809d07da) (w 0xeac12580170aca 0x14342e540d9888a 0xeec1ee80f306c6 0x3dc15a8191032e)) (q (w 0x5cc0ba814f01fa 0x16140fb85d30302 0x20c00b85310b86 0xf7c32e861f013a) (w 0x133c1f683e1078a 0x13a42b2850901b6 0xd941a4419181aa 0x12c0a4860d0b96)))) (q (q (q (w 0x189400b80dd096a 0x36c26783ed07c6 0x35427485650a12 0x173c1d685d30416) (w 0x3142ca80d90322 0x10f411640d98af6 0x133c1f684e88323 0x8fc25a80d701a6)) (q (w 0x6462b285090322 0x22404682c9018d 0x65e157809d01d2 0x8ec0cb80d309d1) (w 0xd2c1ed8079096a 0x170c2c28191053e 0x112c2b285090a62 0xeac125815308de))) (q (q (w 0xaba0c8c43d002e 0xeac12585090906 0x106c06784ce832f 0x6442e9819709d2) (w 0x54c23f857b0aca 0x3642dd843d0b9e 0x6bc224842c8323 0x12d412782270b4a)) (q (w 0x159428480470096 0x15ec0628595002e 0x64406c85bb087a 0x3642dd843d0936) (w 0x7e401440c58aca 0x36602582648053 0x6461c9866b074d 0x13fa0cbc04b0731))))) (q (q (q (q (w 0xa62105c5070762 0x8b619284410d42 0x32211fc25906ed 0x17540cb4085810a) (w 0xebc2b84259895a 0x95a12fc1290516 0x21c14d425783ee 0x1374025808484cb)) (q (w 0x216269849d0972 0xa2e00583ad0851 0x1162042c4790109 0x153a157c04b05e2) (w 0x12da042c0c9010a 0x36215dc4ad075e 0x16c24c42c9813a 0x6b432184d480b7))) (q (q (w 0xba615282e885e3 0x1d211bc3b1046d 0x68403d40758342 0x39e1d680e680f7) (w 0x8920afc3b102bd 0x13fa180c5db0602 0xd2602e843301ba 0xd2e1ac8229027d)) (q (w 0xdde23c809d0d01 0xeb4275809d0af9 0xeb4259437f88d6 0xeb4273441b896e) (w 0xeb42be442989d6 0xc0c19844338af2 0xe82198c443089a 0x13242de81810106)))) (q (q (q (w 0x15aa1d0c55b09fe 0x10f627c8589015e 0x156c264808307a9 0x112611980c0888b) (w 0x97201ec2df0079 0xdec1b4803f03aa 0x9761b8821c83ab 0x69216fc0910001)) (q (w 0x67e10d8207033e 0x87210dc2a50001 0x152c26c421d83d6 0x83c2b7809f813e) (w 0xdc608f8414841f 0x1562163c65f058d 0x5242e8411d823a 0x142c15584ba882b))) (q (q (w 0x816102835488b3 0xd562bb830b0ae9 0x1092235c11f07cd 0x99c29d802d036e) (w 0x88410281c904de 0x874236830b05da 0x9ac234843703d6 0xfca0dbc05f088e)) (q (w 0x2bc1674205854a 0x8442ce422184d2 0x84618d85ab0b86 0x9be259804b0a0d) (w 0x5f2167c33100bd 0xa0404a417d875e 0x20c00740218042 0x1640c0848e812b)))))))) (q (q (q (q (q (q (q (w 0x52400740598106 0x65e04181968503 0xf8c31284910591 0x11a404042ed88f2) (w 0x11c2040c26b06e6 0x24405e43318d7e 0x10de0c08174884b 0xa3a132c2ab04c9)) (q (w 0xb7428f428f88a6 0xe2c06242db85b6 0x13440fb84cc85bb 0xb2a229c3af0762) (w 0x11a60aa83cb0d4a 0x11b6251804d0aa9 0x13625b804d0b2d 0xfce28583f309fd))) (q (q (w 0xec419c825909fd 0xbfc0984259802e 0x5c12c826f0ac6 0x158c1d8855a84b3) (w 0x114e22984c88673 0x13f42d782810955 0x16bc1d885a88503 0x120e1d7830288e3)) (q (w 0x15842a8811f0591 0x123e00b84d70946 0xf541b9809d03f9 0xa12049c3730126) (w 0x97c0fb81850762 0x37425841fd802e 0x123402c425f8096 0xb7202cc09d0302)))) (q (q (q (w 0xf7c32f80fd0d62 0xeec33681370186 0x3ec070811901ee 0x47c2c185bf056a) (w 0x5f2061c0170a8e 0x7dc2e4417d8762 0xf841e28058850b 0x139428283ed0106)) (q (w 0x160c2df856101aa 0x4a42f3817d0b6e 0x5f42db8577050a 0x105c0bc80c280b3) (w 0x97c04182ed0732 0x139425882f50a0a 0x36c06a80dd0996 0x15dc2c185bf0ac2))) (q (q (w 0x16dc02c836f0482 0x544090405982fa 0x5cc07b80fb02ae 0xeb42b340c382ea) (w 0x8c1f541738ac6 0x2e4021827f0472 0x26c03b8199016e 0xf3c090841d00fa)) (q (w 0x38420b817901de 0x3dc1f0811b023e 0xf7c1e9839901f6 0x20c06483e307a2) (w 0x30c16e40238096 0xf841e2802302d6 0x20c02580c90732 0x1364252818d09ea))))) (q (q (q (q (w 0x36c06a80dd0982 0x15a40fe81850866 0x16408f85470ae6 0xe3c02d84888047) (w 0x3141c8836b06d2 0x3241f083c50186 0x1294094804b0302 0x36c06e81f70982)) (q (w 0x47c2b9856903fa 0x7f2011c02300b2 0x154401180830bca 0x13d2011c059023e) (w 0x8e0118059023e 0x1902021c17d0b6d 0x106a02cc6450122 0x35406e84290592))) (q (q (w 0x13342fa85d080ef 0xdfc20d81490096 0x36c06a80dd00ee 0x1f6219827502e6) (w 0xdac1b4805b01d5 0x4940a6838f00fa 0x49204dc1690046 0x26c05bc3950716)) (q (w 0x2de05b85b88137 0x113c170803f087d 0x98c1a6864b06f6 0xdac00080eb0122) (w 0x5341c3838f035a 0x2dc0fb86410c8a 0x2dc1b4809b0046 0x5a4092403f8136)))) (q (q (q (w 0x63c2a8403f807e 0x15c41d7857c8137 0x2e62878000816f 0x312061c04b06ed) (w 0xc2419640e18712 0x3d42a0865d06ae 0x20c06480bd07be 0x13e42aa80db0986)) (q (w 0x16441bd825b087e 0xca020c0230082 0x84171806703d2 0x14bc2b58461012e) (w 0x16342bf80010556 0x60420b84db0a32 0x3241f083d907be 0x3ec27c85550106))) (q (q (w 0x3c05e8141028a 0x130c253843f0106 0x13e406d80d501ba 0x8c2cb85550b22) (w 0x784311402183ee 0x10401080db08ca 0xca4136402183ee 0xce0fb836b06d2)) (q (w 0xd2a020c47700aa 0xdec1998327019a 0x3f409f83f708b6 0x10c01180410c96) (w 0x8412b81f70c8a 0xfec1e480b880cf 0x8c32580fd027e 0x190415d804b0c8a)))))) (q (q (q (q (q (w 0x4c204bc02103ee 0x24405b81550d7a 0x31418c83790002 0x19c04b86450046) (w 0x7dc32082bb0096 0x19c170838f0042 0x7dc32082bb0096 0x192a033c02104ae)) (q (w 0xe4406284670082 0x2dc12786450086 0x19c0fb802104ae 0x2f402380368083) (w 0x35c06984530106 0x2ec08a864b01fa 0x93c1b5804104da 0x8c32080670bfe))) (q (q (w 0x8412b81f70c8a 0xde02e86408043 0x4099833f025d 0xfdc1fd845b0872) (w 0x840118037027e 0x1060fb864501fa 0x2f2033c25d06b1 0x19fc07a800100b2)) (q (w 0xdc1c78641035a 0x11dc1b480210046 0x1060fb80410c96 0xa1c041847d05b1) (w 0x35c12584530c82 0x75410f81a90876 0x7dc3228213035e 0x4fc114835680b3)))) (q (q (q (w 0xaa204bc0fd0616 0x19c0f181eb00b2 0x11dc195822b03ee 0xdc04b864b0686) (w 0x8c02080c50632 0x7dc32280430042 0x3d421286408083 0x16600086450cfe)) (q (w 0x192c07e8045025d 0xcc322800100b2 0x7dc01080230456 0xe4413640458082) (w 0x192c04b80c506d6 0x10432280430046 0x11402a405983ee 0x104019404580b2))) (q (q (w 0x7dc0108037008a 0x3b424382f08067 0xfc1b583690722 0x70c21040378066) (w 0x24245805d012e 0x8c10a800d000a 0xc6406280210426 0xbc2002c36b006e)) (q (w 0x141b48033072e 0x3f423b8574800b 0x7ac033834b0456 0x15dc2a8856f0312) (w 0x1401082130046 0x3617d83488013 0xa1c0f182d301fd 0x19741b482f106b2))))) (q (q (q (q (w 0x8c2b0809b07be 0x2201bc0330042 0x1a0c062820f079a 0xf7c30f8287071e) (w 0x84c042836900b6 0x1406e80d501b6 0x8c010803300ba 0x1a0c1a04009806e)) (q (w 0xda41158067050e 0x84c1a184770932 0x7406240378a0a 0x16c036809709fa) (w 0x1414109836909ea 0x3f409f83f50cba 0x13cc01080370a06 0x8c01980050012))) (q (q (w 0x160198021001a 0x15c2004c0fd07c9 0x1382006c5790762 0x149200ec4e70762) (w 0xbfa005c00b0762 0x4fc09d82f70292 0x9d2010c0050046 0x8c06e841b0186)) (q (w 0x10a4019c0050b72 0x12b41d8826e806f 0x171201fc20b0096 0x164a020c5b50762) (w 0x2a022c58b0762 0x9ec1a381ad06da 0x96405e80f5065a 0x8c1c980d3007e)))) (q (q (q (w 0x166002820b072a 0x741f6809d03ad 0x82c011808300b2 0x3406281550632) (w 0x75c23c4059800a 0x35c00e803f013a 0x8c02c8453019e 0x3406281550416)) (q (w 0xf7a02cc38b000a 0x8c1068281058e 0x37406a806b000a 0xe2c062829f0cd2) (w 0x16415f80190002 0x12940c6800e80b7 0xafc00c805b01ba 0x3e02c80050046))) (q (q (w 0x5fc19680f5080d 0x55423380dd0a06 0xe94007801909ea 0xc6403481b1057e) (w 0x8c02c838b018a 0x254282400f800a 0x8c06e84b10292 0x36c26580050b92)) (q (w 0x123a007c00f0086 0x158c2518149016a 0x35426b4043800a 0x1419c80dd0086) (w 0x3e00784f3001e 0x9d4219802300ed 0x10e00780050b72 0x12c010860303c9))))))) (q (q (q (q (q (q (w 0x1f40c380dd0836 0x9d42198023063e 0x8600780050b72 0x19741ee80f306ad) (w 0x14b42e083df0776 0x10a40a481e5032a 0x37406a841b0346 0x41c21982410046)) (q (w 0x3c00285b904ea 0xda010c0210256 0x16e4021802101aa 0x8600780050866) (w 0xeec09f83dd0011 0x14b42e0865d0c4a 0x5140a483df07c6 0x12c06c81e5032a))) (q (q (w 0x10a413a803306fe 0x49c06e80d50836 0x5cc2dc80230516 0xe4400784330482) (w 0x260108005018a 0x794010c0dd0835 0xdfc0c984190792 0x10cc0aa85b90046)) (q (w 0x1400781730012 0x354002800f04ea 0x16002800f0b72 0x14041c0854307d9) (w 0x1a72004c1550636 0x3e1c9800500d2 0x5740cb81810829 0x5cc1bf841b0106)))) (q (q (q (w 0x1406e80d506c6 0xce1b182748047 0xd8c01bc3ad0999 0xcc011804389a2) (w 0x10a02cc00f000a 0x12021c005001e 0x24358405b86c6 0x187c32f81930232)) (q (w 0x10a41bf825507be 0x20c062815501aa 0x10cc1a882750626 0x10c07b80fd056e) (w 0x3d406f805b02e6 0x3c1a9816100b2 0xd9c1454009800a 0x16c00780050012))) (q (q (w 0xcc07a80228013 0x91a011c005001e 0x40c06281d9058e 0x3241ef80230002) (w 0xd8c21980f10106 0x24019804b00c6 0x1342004c005001e 0x240104023806e)) (q (w 0x141b181730046 0xa542e84009801e 0x20c064814907c2 0x106c13a804b032e) (w 0x5cc15b80fd01ba 0xd8c0118009001e 0x2606d8005001e 0x3e00283650571))))) (q (q (q (q (w 0xd9c0d6834f0015 0xe0408b83090786 0x55430f865f0326 0x27423c80c507be) (w 0x741ca838b0726 0xce4006820b007e 0x33c06b80050012 0x2e0fb800f074e)) (q (w 0x4b2007c3650009 0x3e1d3800f068a 0xd9430083670195 0x4134813308e2) (w 0xe2c062838304c2 0x1024202845d0cbe 0x82c041800502ee 0x3f41c9800b08a6))) (q (q (w 0xe5419c800f0082 0xe9c199800903ee 0x341c580c502aa 0x3e00481f70672) (w 0xd740ff845f08e1 0x31400480050612 0x1804022401d8002 0x114423881b304c2)) (q (w 0x102c22181d30536 0xcac02080fd02ee 0xd940c88001003a 0xe941c580c502aa) (w 0x20c006829f0512 0x2c22983390416 0x7dc002800f0012 0x2c1b185b88017)))) (q (q (q (w 0x1600b80050012 0x141d540098902 0x3600283728017 0x8fa007c005078d) (w 0x4dc1af401d800a 0x8600283cb02aa 0x8e00282b30599 0xc62019c1c10a15)) (q (w 0x14181403786fa 0x1061c780c4807f 0x312021c0050739 0x141ba404584e6) (w 0x16e1c680c480b3 0xc5a02ec37d0cc1 0x1403c406386fa 0x1a633880c480cf))) (q (q (w 0x10b2035c0050751 0x140a9406d800a 0x1e6002832480ef 0x17a03ec0050771) (w 0x14135405f800a 0x25600283d4810b 0xf6a04bc37d08bd 0x1401d409b800a)) (q (w 0x2de00280c08077 0xe7a05cc00507f1 0x1420140bb800a 0x30600282d0817b) (w 0xb9a061c0050821 0x1408840c9800a 0x33600284228197 0x3e206cc0050745)))))) (q (q (q (q (w 0x1421a40eb800a 0x1fe002807e81db 0xf2a077c0050675 0x140e740f1800a) (w 0x3fe002827c81f3 0xba201ec0050079 0x141164103800a 0x4460028484820f)) (q (w 0xb2a08ac0050491 0x142494119800a 0x49e00282cc824b 0xbca094c0050741) (w 0x14222412f800a 0x4ce00283708263 0x112209bc005036d 0xdf4108413b800a))) (q (q (w 0x31619180c4827f 0x506002837d059d 0xa3a040c0050101 0x142344145800a) (w 0x16002809282a7 0x198a049c43f0769 0x15d2042c0850616 0x1620aec5770076)) (q (w 0x58628384ff0bf2 0x5a62de82ad09d5 0x15420b5c0470ca5 0x56e2bb857502b6) (w 0x4920b9c0d309ad 0x195c04b417982aa 0x74c2208078812f 0xae015849682fb)))) (q (q (w 0x16ca0c2c04b0185 0x84088416982d2 0x44613481ba8043 0x17a0c3c65100f1) (w 0x5240c2418d853a 0x63e0048250830b 0x15f20b0c17f02c1 0x3f40da416982d2)) (w 0x63c28184f309ea 0xc7c079078a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,86),(2,702640709861367830),(4,287),(5,432),(6,2080555022),(7,43433863667738),(11,46),(12,1245207),(13,1288072927291629590),(14,62129386946608),(15,129207784661199),(16,34758794277445106609111062),(17,66526963490841),(18,122406174417886809864421391),(20,1058470171944542347),(21,104576326557677773400432651),(25,1116976276981882910),(26,129208119345182),(27,15705333875),(29,517972787932479526),(30,247617327665806401165731291165),(31,193520556769360),(32,1745010),(33,206716307046488),(34,120410819158130),(38,9150512881256066441231),(42,132506654998729),(44,202317723467824),(45,16711852146),(46,14161166451),(47,428),(48,262466865186225991416331493382),(49,15436898419),(51,6510313560),(52,120410818691186),(53,544983387359035417),(54,396364600662482975),(56,123314123386405015691821122),(57,282270278373146871828672757766),(58,2028471242300489109506482273075206),(59,413),(60,420),(61,2332724718724998253256490438705158),(62,416),(63,463901001343385614),(64,7674777838612730077206),(66,63229100089386),(73,91282754872015455441510438),(74,2080587798),(75,120411087519859),(77,6510280784),(79,85768014127131),(82,12765583798203610259485),(88,1825580289944514897476308764278790),(91,6510313552),(92,481918149437308975),(93,206716307046456),(94,53332421509149),(95,113253321924623),(96,26391433527334),(97,463901001410535438),(98,123709085573234),(99,157232243359758),(100,43433863667734),(101,53332421484570),(102,43432789852177),(108,66527433523256),(112,124258908258418),(114,199018785882147),(115,544997684231733304),(116,123314123386407213708361757),(117,927827288299659286),(118,50031738740758),(119,517964540790104090),(120,517946396431958042),(121,194621209362531),(124,34760196392146288641253398),(127,58830449360938),(128,10847144907794660253702),(129,1585333595798208599),(130,119852807479319),(131,986372986695770134),(133,132502694854686),(136,6937391256114866212516770131591240),(137,1116976276444995642),(138,48384350666774),(140,7718191154),(142,119850391560219),(144,2170465435547780508135207559380998),(145,13355924648406880313355),(146,481917599077490714),(147,66526359511065),(148,1117015863091527730),(150,16711778504),(151,50031738740750),(152,1008889885857407002),(153,481918149437284378),(155,19109822912281631034617071769791774734),(156,11142090152090762821673),(157,53332488609809),(159,203424281813093),(160,8265123192968470724630),(162,481935193277063238),(169,986351544272609322),(172,11289920813158069854226),(173,108207494967626950399967279),(174,8634112117636982063142),(175,62128917250127),(176,13577884625315765280798),(180,104581233990652157318070354),(181,113812741693455),(184,128653128974364),(185,9731227676),(188,4243233054552609906714),(189,123155570753564),(190,517963990832963606),(191,1080943078694838302),(194,4169428061659701960721),(195,371),(196,113253590360079),(198,47834259308566),(199,8486484137797715615766),(207,55497419007054343473973257905663180870),(210,454634856505781752285016908601761049657410),(211,123615100291544634567647238),(213,1080977166776803358),(218,11437499272096353927190),(220,12027664488512367419398),(221,846849518089030855946956030024),(222,827042477460455760500823244872),(226,1035941727305842822),(237,1053965468308422745),(238,1117012562408628251),(239,127558852329543),(242,1288055334031802385),(243,129207314849999),(246,16174874805),(248,262473514573395310948597170186),(249,1630361895557636173),(251,2040049),(256,1121523315976560841),(257,12618090910408166268998),(258,66526963753040),(262,1288149350664626198),(263,119857236664347),(268,136905372786904),(269,8120967257),(270,12322906976431257542670),(271,1504246261309030414),(272,104576326557677776622018591),(273,113260234137615),(283,1855545175393804336),(286,136354474958906),(289,14698496147),(290,8523382166934332252302),(294,126454374121488),(296,10552519474048621862934),(297,10268131344),(298,1288061931101593622),(306,12618117929805699014681),(312,83569393999930),(315,1080977166776803382),(316,56628540137502),(328,14351864145614343323654),(331,1540279456911474758),(332,1540279456911474710),(342,12765583798204147130397),(343,74959009274872694298632207),(350,123709555376335),(352,127006881923177),(353,119857304256536),(355,15385102521464531673143),(365,117269494288334069109948482),(366,2039922),(367,3691241495),(369,2028404386284037923462673126735878),(373,1585329197751697487),(375,8264848462943088795663),(380,119857236893723),(383,1080990361922691111),(384,116562125734030),(386,100949475365906288218857486),(390,194620672491619),(391,203417369329699),(392,1288077325875011610),(394,15705358563),(408,100953386305342292403806222),(414,10551974489564368805902),(415,16174096465),(416,1053962164874338334),(426,1053968764360220730),(429,1080983764852793371),(473,13651644583309428015134),(475,14499438098204019736582),(478,14942159955973048975366),(479,15089733908562725388294),(480,8296332496021207130562548075782162),(482,3449143),(484,3514655),(491,1504253408134668358),(499,11142297321521979711530),(500,3187015),(501,14942313105852063088706),(503,120410416038027),(505,1117015858796429342),(510,3547439),(518,3547447),(531,66528037625944),(533,15052993570294320398402),(539,11437526291493953937430),(540,3514703),(542,119860592492571),(543,113259361722383),(545,3514711),(547,3514715),(550,3514721),(552,12617969311018801094687),(556,1116976276444995614),(557,3449191),(561,1288072926217814033),(565,91277847448039477437923375),(566,927820691699654671),(569,1657386792259428431),(570,14228742344),(571,132506654998697),(572,1288061931101593614),(573,10268442678),(577,1585333595798175824),(581,98967590600734),(586,11142342353119804121105),(592,224308023312483),(647,1288077325875011598),(666,129207314800794),(670,11437499272096421175318),(672,1035941169227751463),(677,85768014356507),(726,1035947767102824487),(753,1008859099196284955),(756,1035947767907999771),(764,1080943081916342302),(765,199025228603434),(767,132506722099345),(768,129207314825423),(777,7490080713748104462364),(793,136354474958902),(804,1053905541636317214),(808,3449203),(814,3416427),(815,3416435),(822,117570471193471488694116358),(825,79168461332495),(830,117570471175457090184601610),(835,136905372786896),(838,960671695881713977011655163933),(848,14698102867),(851,6288294709540321106910483858055195),(860,2068998919981883390543564107759622)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2261233,get4 s2261233 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2261233 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x2e414881950d19 0x5e40aa80a30142 0x10da050c0f701f6 0x27409840a3810e) (w 0x3de06980d709c2 0xc84199832f0a05 0x99406c80f5035e 0x103425d81810146)) (q (w 0x3ee02f84430016 0x12ec27d801901f1 0x13ec22c80fa81f3 0x47c07f40fb8736) (w 0x13dc048818c8263 0x154c0d0819d0b02 0x6fc02081ac8323 0x14c05680c68327))) (q (q (w 0x65604e800e80a7 0x2ca0cbc0830129 0xa62059c2d70486 0x1b4000419980ea) (w 0xb433e419d835e 0x1ae20d0c191001e 0xa8c01380a9002a 0x5f40068095031a)) (q (w 0x120a054c19104d2 0xa9c01f418d854a 0x14c33e82da807f 0x26c03383c9045e) (w 0x512029c19100be 0x64417e82db0396 0x68e16080d8828b 0x26a0d4c0910129)))) (q (q (q (w 0x4820d8c115042e 0x6441de41218322 0x7060c883be836f 0x10aa0e1c19107d5) (w 0x64414841cb8322 0x74e0c883b6839f 0x6920eac1910781 0x6440d341a58322)) (q (w 0x960c88024834f 0x19b20ebc19105c5 0x64407441d98322 0x2c60c880b081d3) (w 0x1c2039c19100e5 0x64401e40718322 0x4de0c88136807b 0x2820f0c19105b5))) (q (q (w 0xc0e240a18322 0xe1f7803903f6 0x19cc25881790949 0x17c1e480c703ca) (w 0x19cc0634191802e 0xb4a0e2c3c90122 0xc240c3838504c2 0x5e40aa85050052)) (q (w 0x7ec2798099002e 0xc02014c3ef09ea 0xfbc01c80290082 0x71404a402983f6) (w 0x404c824500be 0xa41f780390006 0xc02282d28007 0x174169400383f6))))) (q (q (q (q (w 0xe00181fb000e 0x540e4820900e9 0xc4401f8067004e 0xf2403b844b067a) (w 0x17c22180870532 0xa60f78122800f 0x39c19985ff0a0d 0x77c10f403981b2)) (q (w 0x17c00e84390666 0xfe0e9842e803b 0x17626081790995 0x5e428280830041) (w 0x65c27a402180ba 0x8600b805d0042 0x158428281a90b41 0x17404e817080bb))) (q (q (w 0x41a02ec5770a0a 0xcfc06c40758132 0x1414003806c810f 0x132c2b085bf0a52) (w 0xbec02e81db0b42 0x4c00a803a800f 0xb401780fe8077 0xbe0868138805b)) (q (w 0x176045829303a9 0x662036c1b10019 0x72400a80270412 0x25400680670886) (w 0x5042d4805f022a 0x560be85210b56 0x72408883e903c1 0x19c04d84430406)))) (q (q (q (w 0x1c2db406780be 0x4040db83f081cf 0x4462f185a88203 0x702091c0910369) (w 0x32c038808b011e 0x4ba033c0670152 0x154408e80670056 0xc3c02f84470ab6)) (q (w 0xae134807d0cbe 0x24418880a90221 0x197c09f830f0056 0x9a402f807d0792) (w 0x33c26b402b8002 0x2a6152842680cf 0x142c2cb8463096d 0x4e602f82050792))) (q (q (w 0x142c2cb804d043d 0x26c10284390526 0x1562026c05f0272 0x14442a884d7007a) (w 0x94200403d8aba 0x79c15e413982b2 0x56618e84728283 0xa9403ac0750129)) (q (w 0x5f6000809102e3 0x884045820700c1 0x2008c01101de 0x3542ad40618622) (w 0x3be16f85508117 0x4020c3c0d5041d 0x3aa080c10901be 0x5c000809101aa)))))) (q (q (q (q (q (w 0x3540ca84d6832f 0x5c0cb85550aa2 0x128c06b84be832b 0x66606b84c0832f) (w 0x6a6115868704ed 0x14f4053810102ed 0x88c075410182aa 0x3ae00b82df001a)) (q (w 0x81411980d70945 0x6542ad80010032 0x6c607585670aaa 0x3412a817308d9) (w 0x154402f83c90362 0xf5c0e5417381d6 0xa84151829300ba 0x17c05b809b0872))) (q (q (w 0x14442ae85550002 0x6542ad81730352 0xa9c0cb405d81d6 0x174000806d019a) (w 0x3ac2aa81950ab6 0x444152801480bb 0x7740c38001012a 0x26a036c2df012a)) (q (w 0x67404dc00d02d6 0x2740bd8128819b 0xaba075c57102aa 0x1142094c0dd01b6) (w 0x26407581290d42 0x17c00680950886 0x5c16f806d0002 0x59c209818281d7)))) (q (q (q (w 0x14cc05c802f004a 0x55429e80a7023e 0x411e82a5054e 0x14d400380cd05f6) (w 0x2541e283fd0132 0x17403c800b001a 0x3ac00b82df00da 0x4d411b8070800f)) (q (w 0x86408081a70b5e 0x148414f81230026 0xac00a81110ade 0x9c000813f01aa) (w 0xb7c0068095041a 0x1dc02e8213063e 0x19441e2805f0792 0x912009c00700f2))) (q (q (w 0x12c25680158726 0x5a017c047002e 0xb7c06a80dd000a 0x73c207818280db) (w 0x2e406f810902ce 0x55429e80a70246 0x1c4129827080e3 0xa9c00b80570096)) (q (w 0x1b4073802f019a 0x9c04c85350002 0x4c16f800d012a 0x1c1cd8079078a) (w 0x36c015400780ba 0x12425140138ab2 0x10c0e8807b01ae 0x11c11381af052e))))) (q (q (q (q (w 0xae11585110aba 0xac017c47900cd 0x18cc10281030412 0x23c00c80db0ab6) (w 0x154403b847f0896 0x402f84430792 0xae003856700ba 0x10e08a81af0135)) (q (w 0x135c06a855b0c66 0xf242a8802b04aa 0x1c02e800100be 0x11c00a86728057) (w 0x4c06784d708f2 0x1544109831f0032 0xac02e805f0792 0xa9c0214013800e))) (q (q (w 0x3542ad80cf097e 0xf24009825509ae 0x1c2a8800100be 0x71c0d6400780ba) (w 0x7d413080450376 0x69c16b82d50862 0x64a009c2130132 0x11c112822703ea)) (q (w 0xa941158013018e 0xf24288831f040a 0x4e23d805f0886 0x89c02081bf08e9) (w 0x174102822b044a 0x15640978047000e 0x174009847b0aa2 0x23c2b38551000e)))) (q (q (q (w 0x22a009c0010032 0x47404e84d702e2 0x159c2a88001012a 0xae0768558802b) (w 0x1542009c0130029 0x5602f83c9005e 0xbe02382450ce5 0x1c009805b002a)) (q (w 0xf2009c01900ba 0x4c06d855b019e 0x26403440138032 0x1740068095005e) (w 0x15440158013000e 0x1a412240138026 0x12c04c817d096e 0x1742878311008e))) (q (q (w 0x2400080070026 0x3cc0984015802e 0x14d40f184570b6e 0x15c04c82d7034e) (w 0x24291850f0622 0x4c02e831f002e 0xae00a8001000e 0x4a40ce80c5044d)) (q (w 0x4c02e850f008e 0x2400380170002 0x2401585708013 0xa940664009802a) (w 0x4c00ac09100ba 0x67407a81a28057 0x131c15580a30302 0x2541e2820f01a2))))))) (q (q (q (q (q (q (w 0x16cc01585a900f2 0x4048800901da 0x54000402b8026 0x56015857d0026) (w 0x3442608113024d 0x542b88095013e 0x244015857d0ade 0x2600480130002)) (q (w 0x39407f81c10941 0x5603e865d023e 0x5407380d50c25 0x78c10980a7013a) (w 0x129402d8244802b 0x26416b8535002a 0x11c01380570096 0xc7c048800d012a))) (q (q (w 0x5c162801300ba 0x1e00080070012 0xb0c05780cf04e1 0x35408880cd054e) (w 0x40488095041e 0x1e003801300ba 0x1c08f80850abd 0x1254126400981ce)) (q (w 0x27417f80fd09c6 0x240aa81790d4e 0x1e41e280e7023e 0x26003800b07fa) (w 0x158c05482dd0acd 0x4e000855f0ab6 0x5600380170012 0xb5a013c2a70305)))) (q (q (q (w 0x50c0eb402b8bf6 0x264015402f828e 0x39c08f80150622 0x17c1e480170002) (w 0xba01ec07d0cba 0x1fc2d586a700ae 0x2ac1ad846b01fa 0xf1408f85e9015e)) (q (w 0x10600583fd00f2 0x2ec18e810f03ad 0x4ac0cd80b502d2 0x384060841f04c2) (w 0x5b4028802505ba 0x38c0a6814f02de 0x4cc0638089011a 0x111c0208095024a))) (q (q (w 0x1dc02f847f0792 0x47c0038315002a 0xf400b800901ce 0x3242a081768013) (w 0x62c01783e6802b 0x163c2c68593004b 0x32402b8535002a 0x26405582df001a)) (q (w 0x2c1fe8079078a 0xbe02f83c900c2 0x9201ec0af0209 0xf4006817700ae) (w 0x17a41ad85ad0b56 0x1e41e280af0156 0x184003800b07fa 0xf2400b8009005e))))) (q (q (q (q (w 0x12b2012c00700be 0x2fc198402f81ee 0x26408e801f0aaa 0x44000403d802e) (w 0x31c2aa801f0ab2 0x111c01e800f012a 0x18c02f83c90872 0x1444003801706a6)) (q (w 0x942ad80130ac6 0x942004c0070012 0x47c04c82df0056 0x1f432e805f0792) (w 0x17c1e48061002e 0x5c420780268023 0x764086800100ea 0x1464235814f02ea))) (q (q (w 0x163c21e80150a82 0x2c1fe8079078a 0x15c02f83c90036 0x4e00382df001a) (w 0xb7c009824f0101 0xf240088061023e 0x472008c01700be 0x197408f80990056)) (q (w 0x47c042401380fa 0x1c008855f002e 0x440098016802b 0x59409c80c68027) (w 0x4cc04a83c900de 0x54009805f024a 0x39c00b80110a22 0xd8c00440118012)))) (q (q (q (w 0xbbc00b40098022 0xb7c04e84e1001a 0xba008c0090ab6 0x17c00b83c903ca) (w 0x6e2004c0110012 0x2440468089007e 0x55c0a881208023 0xf14006817700ae)) (q (w 0xcdc04282df00f2 0x116c2bb857302b6 0x15d42a880fd00f2 0x20c0cc4013800e) (w 0x1c2ba8185094a 0x242bc80170aa2 0x1440b18072802b 0x340bb817500ae))) (q (q (w 0x4c00a801b812a 0x15442ba801701fa 0x15e40038079078a 0x2407740138012) (w 0x15442ba80fd0036 0x1c0048079078a 0x2b40c8401b802e 0x145410985ff0022)) (q (w 0xbf410e401f8aa2 0x15ac0c48053026e 0x15c428a8573003e 0x4c02f84390aee) (w 0x3f40ae81cd0666 0x116c0ad85750aa2 0x24003801b00f2 0x440168190803f)))))) (q (q (q (q (q (w 0x15dc28a82130bfe 0x5740e6833306aa 0x56c2ba855101fa 0x46003807908b6) (w 0xffc0a580e90275 0x68408780b10382 0x1fc061802d0236 0x442b58189001e)) (q (w 0x56c0ae81cd003e 0x15d428a857301fa 0x1e422d85770ae2 0x6c1aa801306de) (w 0x1544044808d000e 0x1292007c0170012 0x62402583330bfe 0x3400b800702b6))) (q (q (w 0x1e422d801b001e 0x63a007c0130012 0x14d4106801701a6 0x17c1e4801b001e) (w 0x1c00a80950132 0x1c0c48016800f 0x1e0048015001a 0x1e0038363001d)) (q (w 0x374002400981aa 0x11e2002c009000e 0x3bc16f84d70ce6 0x5c06e80d5000a) (w 0x16003805f0792 0xc241c282610c01 0x554078811706c2 0x7e427a80790ca2)))) (q (q (q (w 0xdac102810a800f 0x1fc0bf80650002 0x47c24f850308d6 0x162004c00509ea) (w 0x11bc2fc850702fe 0x1427f836300ee 0x6cc0ac819e801b 0xa8c150823105d6)) (q (w 0xa8c01d807a801f 0x7cc1c28001060a 0x57c17586490052 0x13e4281850702aa) (w 0x10e428084ed09ea 0x1e4328805f089a 0x6f2008c07d0cba 0x13f41a0814507d2))) (q (q (w 0x4e280805f0872 0x1a00ac00509fd 0x7e400282d70132 0xc413381f0800f) (w 0xab407880cb0476 0x134c2a580bd014a 0x6e02f84470a02 0x6c069800d09e1)) (q (w 0x13fc27a83530426 0x1c00284fd0a0e 0x17e40c68000800f 0x1402f844d01ae) (w 0x12ec0358000801b 0x13d40aa850b001a 0x8041d9400d800a 0x33c05981f5025a))))) (q (q (q (q (w 0x1403c8651006e 0x264010401b8006 0x400c82a7020e 0x13d40aa801b0976) (w 0x1c00284ff001a 0x34c17c8020801b 0x6e00284f501ae 0x2f426980cf01f1)) (q (w 0x3427e801b0bf2 0x1e003800509fe 0x1154146830d0709 0x3c15181c3034a) (w 0x134c05e82e50002 0x113421c8501019e 0x194403b846f00be 0x6ac05b828300f2))) (q (q (w 0x1427c850702be 0xa9c000400d86a6 0x13d40aa800d0976 0x1427c850702be) (w 0x36003800509fe 0x134c00b80a10125 0x13b428080d7019e 0x39c00583fd09ea)) (q (w 0x3e0028007001a 0x6e00b811f02a5 0x12ec15382b10026 0x13d4008831f001e) (w 0x2dc27c850702be 0x1400384ff0356 0xe2003c00d01ce 0x35c0b0400d8302)))) (q (q (q (w 0x1dc23780230976 0xb7400b80050a16 0xd8c003c015000e 0xff40048016801f) (w 0x2600780e70016 0x35c25d80330019 0xdac0fb810b0012 0x260028503000e)) (q (w 0x127c119804d0001 0x7dc00484f901ae 0xfca004c007000a 0x12ec0198181010e) (w 0xdac0fb810b0012 0x7b2004c005000e 0x8ac23b848b00aa 0x42c0fb821b07e6))) (q (q (w 0x1c1b58009000a 0xaac06c4007802a 0x1428183350002 0x141c06d84bb0302) (w 0x2600380050a16 0xe0fc80030165 0x13c40bf843f0185 0x140c06e80d50006)) (q (w 0xb1c16e4003800a 0x1f400184fd0002 0xe02001c00509ea 0x13d416e864902aa) (w 0x1e43288503000a 0x24001c0050006 0x9e40ba4009800e 0x36c25d80190302)))))))) (q (q (q (w 0x2c206850b0a06 0x240fb8007000a 0x36c07d850a8013 0x462006c005000e) (w 0x14279400f84d2 0x25c0a04007800e 0x1c002803503f2 0x3400d82dc8023)) (q (w 0x1400884f50a0a 0x3c00040098012 0x49c285400182aa 0x314183829f05ba) (w 0x13f406d84bb0002 0x1c004800509ea 0x4f407a801c8003 0x13c40a48235009e))) (q (w 0x3742838003093e 0x427c800703ee 0x14006800b07fa 0x509e6) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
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
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h55 h59 h61 h80 h95 h96 h97 h107 h110 h114 h125 h126
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u94 := (R u96 (R u95 (R u80 Z1635 80) 95) 96)
  have u92 := (R u96 (R u95 (R u80 Z1638 80) 95) 96)
  have u88 := (R u96 (R u95 (R u80 Z1640 80) 95) 96)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have u122 := (R (R u126 (R (R (R Z3226 u94 94) u110 110) u125 125) 126) u128 128)
  have u118 := (R (R u126 (R (R (R Z3227 u94 94) u110 110) u125 125) 126) u128 128)
  have u54 := (R u118 Z2753 118)
  have u58 := (R u122 Z2965 122)
  have good : Claims4 f s2261233 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1901 u97 97),Z3560,(R (R u1 Z18 1) u2 2)⟩,⟨Z515,(R u34 Z2126 34),Z3860,Z515⟩,⟨Z940,(R Z2459 u16 16),(R Z3973 u79 79),Z940⟩,⟨Z1404,(R (R (R Z2934 u58 58) u59 59) u61 61),(R Z4081 u107 107),Z1404⟩⟩,⟨⟨Z158,(R Z1984 u55 55),Z3613,Z158⟩,⟨Z624,Z2224,(R Z3900 u87 87),Z624⟩,⟨Z1039,Z2604,Z3997,Z1039⟩,⟨(R u34 (R u1 Z1668 1) 34),(R (R Z3094 u58 58) u59 59),(R Z4119 u107 107),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R u65 Z238 65),Z2039,Z3719,(R u65 Z238 65)⟩,⟨(R (R Z745 u16 16) u31 31),Z2269,(R Z3924 u93 93),(R (R Z745 u16 16) u31 31)⟩,⟨Z1185,Z2679,(R Z4024 u87 87),Z1185⟩,⟨Z1782,Z3328,Z4145,Z1782⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z2064,Z3799,(R (R Z347 u79 79) u87 87)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2336,Z3952,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1288,(R (R Z2752 u119 119) u125 125),(R Z4045 u91 91),Z1288⟩,⟨(R u98 Z1839 98),Z3463,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u34 Z1916 34),Z3577,(R u65 Z29 65)⟩,⟨Z524,(R u122 (R u98 Z2157 98) 122),Z3868,Z524⟩,⟨(R u18 Z972 18),Z2488,(R Z3978 u79 79),(R u18 Z972 18)⟩,⟨Z1455,(R (R Z2964 u123 123) u125 125),Z4104,Z1455⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z2010 u111 111) u119 119),Z3639,(R u1 Z206 1)⟩,⟨Z631,Z2231,(R Z3907 u107 107),Z631⟩,⟨(R u18 Z1081 18),(R (R Z2620 u55 55) u59 59),Z4007,(R u18 Z1081 18)⟩,⟨(R u98 Z1736 98),(R u63 Z3235 63),Z4124,(R u98 Z1736 98)⟩⟩,⟨⟨Z302,Z2043,Z3756,Z302⟩,⟨(R (R Z749 u16 16) u31 31),(R Z2297 u61 61),Z3931,(R (R Z749 u16 16) u31 31)⟩,⟨Z1192,Z2690,(R Z4029 u87 87),Z1192⟩,⟨(R u34 Z1800 34),Z3337,Z4158,(R u34 Z1800 34)⟩⟩,⟨⟨(R Z378 u16 16),Z2076,Z3806,(R Z378 u16 16)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u63 Z2388 63),Z3958,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u122 (R u82 Z1323 82) 122),(R u126 (R u118 Z2793 118) 126),(R Z4051 u93 93),(R u122 (R u82 Z1323 82) 122)⟩,⟨Z1862,Z3488,Z1862,Z1862⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u118 (R u98 Z1950 98) 118),Z3585,(R u1 Z99 1)⟩,⟨Z531,Z2177,Z3882,Z531⟩,⟨(R u18 Z985 18),Z2513,(R Z3983 u91 91),(R u18 Z985 18)⟩,⟨(R (R Z1471 u31 31) u61 61),(R u126 (R u122 Z2998 122) 126),Z4109,(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨(R u1 Z213 1),Z2019,Z3651,(R u1 Z213 1)⟩,⟨Z643,Z2241,Z3913,Z643⟩,⟨Z1130,(R (R Z2646 u119 119) u123 123),Z4011,Z1130⟩,⟨Z1751,(R u63 Z3272 63),Z4130,Z1751⟩⟩,⟨⟨Z314,Z2051,Z3764,Z314⟩,⟨(R u80 Z816 80),Z2320,Z3938,(R u80 Z816 80)⟩,⟨Z1239,(R Z2699 u114 114),(R (R Z4034 u91 91) u93 93),Z1239⟩,⟨(R u34 Z1811 34),Z3395,Z4163,(R u34 Z1811 34)⟩⟩,⟨⟨(R u1 Z421 1),Z2086,Z3829,(R u1 Z421 1)⟩,⟨(R u82 Z907 82),(R u63 Z2396 63),(R (R Z3963 u79 79) u87 87),(R u82 Z907 82)⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z2880 u54 54) u55 55),(R Z4056 u93 93),(R (R Z1363 u31 31) u59 59)⟩,⟨Z1875,Z3505,Z1875,Z1875⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1971,Z3595,(R u1 Z103 1)⟩,⟨Z618,(R Z2193 u59 59),Z3886,Z618⟩,⟨Z1025,(R (R Z2539 u97 97) u114 114),Z3993,Z1025⟩,⟨(R (R Z1522 u32 32) u62 62),(R u122 (R Z3015 u114 114) 122),(R Z4114 u107 107),(R (R Z1522 u32 32) u62 62)⟩⟩,⟨⟨(R u65 Z231 65),Z2027,Z3686,(R u65 Z231 65)⟩,⟨(R Z694 u16 16),Z2265,Z3918,(R Z694 u16 16)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2656,(R (R Z4018 u87 87) u93 93),(R (R Z1151 u31 31) u55 55)⟩,⟨Z1768,Z3321,Z4137,Z1768⟩⟩,⟨⟨Z318,Z2056,Z3784,Z318⟩,⟨(R u80 Z821 80),(R (R Z2327 u110 110) u125 125),(R Z3945 u93 93),(R u80 Z821 80)⟩,⟨Z1259,(R (R (R Z2724 u54 54) u55 55) u61 61),(R Z4040 u91 91),Z1259⟩,⟨(R u98 Z1828 98),Z3434,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z2114 u97 97) u107 107),Z3837,(R u65 Z449 65)⟩,⟨Z926,(R u63 Z2402 63),(R Z3969 u79 79),Z926⟩,⟨Z1397,(R u118 Z2897 118),(R Z4061 u93 93),Z1397⟩,⟨Z1892,Z3540,Z1892,Z1892⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1903 u97 97),Z3572,(R u65 Z24 65)⟩,⟨Z518,(R u34 Z2128 34),Z3861,Z518⟩,⟨Z953,(R Z2460 u16 16),(R Z3975 u79 79),Z953⟩,⟨(R Z1420 u32 32),(R (R (R Z2935 u58 58) u59 59) u61 61),Z4093,(R Z1420 u32 32)⟩⟩,⟨⟨Z159,(R (R Z2005 u111 111) u119 119),Z3620,Z159⟩,⟨Z626,Z2228,(R Z3901 u91 91),Z626⟩,⟨Z1043,(R (R Z2615 u55 55) u59 59),Z3999,Z1043⟩,⟨(R u34 (R u1 Z1669 1) 34),(R Z3096 u59 59),(R Z4120 u107 107),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨Z262,Z2040,Z3722,Z262⟩,⟨(R Z746 u16 16),(R Z2273 u107 107),Z3928,(R Z746 u16 16)⟩,⟨Z1186,Z2680,(R Z4025 u87 87),Z1186⟩,⟨(R (R Z1794 u97 97) u107 107),Z3331,Z4147,(R (R Z1794 u97 97) u107 107)⟩⟩,⟨⟨Z353,Z2065,Z3800,Z353⟩,⟨(R u18 (R u1 Z838 1) 18),Z2342,Z3955,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u18 Z1290 18),(R u126 (R u118 Z2781 118) 126),(R Z4046 u91 91),(R u18 Z1290 18)⟩,⟨Z1852,Z3464,Z1852,Z1852⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z1932 98),Z3578,(R u65 Z31 65)⟩,⟨Z525,Z2171,Z3875,Z525⟩,⟨(R u18 Z974 18),Z2499,(R Z3979 u79 79),(R u18 Z974 18)⟩,⟨Z1464,(R u126 (R u122 Z2992 122) 126),Z4105,Z1464⟩⟩,⟨⟨(R u1 Z207 1),Z2011,Z3641,(R u1 Z207 1)⟩,⟨Z632,Z2233,Z3908,Z632⟩,⟨(R u18 Z1087 18),(R (R Z2641 u119 119) u123 123),Z4008,(R u18 Z1087 18)⟩,⟨(R u98 Z1739 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4125,(R u98 Z1739 98)⟩⟩,⟨⟨Z308,Z2044,Z3758,Z308⟩,⟨(R Z750 u31 31),(R Z2299 u61 61),Z3935,(R Z750 u31 31)⟩,⟨(R Z1208 u32 32),Z2691,(R Z4030 u87 87),(R Z1208 u32 32)⟩,⟨(R u34 Z1801 34),Z3339,Z4159,(R u34 Z1801 34)⟩⟩,⟨⟨(R Z402 u88 88),Z2077,Z3808,(R Z402 u88 88)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u63 Z2390 63),Z3959,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1343,(R u126 (R u118 Z2794 118) 126),(R Z4053 u93 93),Z1343⟩,⟨Z1866,Z3493,Z1866,Z1866⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1958,Z3586,(R u1 Z100 1)⟩,⟨Z534,Z2179,Z3883,Z534⟩,⟨(R u82 Z1000 82),Z2525,(R Z3984 u91 91),(R u82 Z1000 82)⟩,⟨(R (R Z1473 u31 31) u61 61),(R u126 (R u122 Z3003 122) 126),Z4110,(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨Z218,Z2020,Z3661,Z218⟩,⟨(R (R Z665 u79 79) u93 93),Z2242,Z3914,(R (R Z665 u79 79) u93 93)⟩,⟨Z1132,Z2647,Z4013,Z1132⟩,⟨Z1763,Z3317,Z4131,Z1763⟩⟩,⟨⟨Z315,Z2053,Z3765,Z315⟩,⟨(R u96 (R u80 Z817 80) 96),(R (R (R Z2323 u110 110) u111 111) u125 125),(R Z3940 u79 79),(R u96 (R u80 Z817 80) 96)⟩,⟨Z1247,Z2700,(R Z4036 u91 91),Z1247⟩,⟨(R u34 Z1813 34),Z3405,Z4165,(R u34 Z1813 34)⟩⟩,⟨⟨(R u1 Z423 1),Z2096,Z3830,(R u1 Z423 1)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u63 Z2398 63),(R (R Z3964 u79 79) u91 91),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2881 u54 54) u55 55),(R Z4057 u93 93),(R (R Z1364 u31 31) u59 59)⟩,⟨Z1877,Z3536,Z1877,Z1877⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1979 u55 55),Z3596,(R u65 Z126 65)⟩,⟨Z619,(R Z2195 u59 59),Z3895,Z619⟩,⟨Z1027,(R u34 (R u18 Z2551 18) 34),Z3994,Z1027⟩,⟨(R (R Z1526 u32 32) u62 62),Z3071,(R Z4115 u107 107),(R (R Z1526 u32 32) u62 62)⟩⟩,⟨⟨(R u65 Z232 65),Z2028,Z3688,(R u65 Z232 65)⟩,⟨Z735,Z2266,(R Z3919 u79 79),Z735⟩,⟨(R (R Z1153 u31 31) u55 55),Z2670,(R Z4020 u87 87),(R (R Z1153 u31 31) u55 55)⟩,⟨Z1769,Z3323,Z4138,Z1769⟩⟩,⟨⟨Z319,Z2057,Z3787,Z319⟩,⟨(R u96 (R u80 Z822 80) 96),Z2330,Z3949,(R u96 (R u80 Z822 80) 96)⟩,⟨Z1260,(R (R Z2726 u55 55) u61 61),(R Z4041 u91 91),Z1260⟩,⟨(R u98 Z1829 98),Z3445,(R u98 Z1829 98),(R u98 Z1829 98)⟩⟩,⟨⟨(R u65 Z450 65),Z2117,Z3840,(R u65 Z450 65)⟩,⟨Z934,Z2435,(R (R Z3970 u79 79) u107 107),Z934⟩,⟨Z1398,(R (R (R Z2910 u88 88) u119 119) u128 128),(R Z4062 u93 93),Z1398⟩,⟨Z1893,Z3542,Z1893,Z1893⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u34 Z1906 34),Z3574,(R u65 Z26 65)⟩,⟨Z519,(R u98 Z2145 98),Z3864,Z519⟩,⟨(R (R Z964 u87 87) u91 91),(R u80 Z2479 80),(R Z3976 u79 79),(R (R Z964 u87 87) u91 91)⟩,⟨Z1452,(R (R Z2938 u59 59) u61 61),Z4097,Z1452⟩⟩,⟨⟨Z194,(R (R Z2008 u111 111) u119 119),Z3632,Z194⟩,⟨Z628,Z2229,(R Z3902 u93 93),Z628⟩,⟨(R (R Z1070 u87 87) u93 93),(R (R Z2616 u55 55) u59 59),Z4000,(R (R Z1070 u87 87) u93 93)⟩,⟨(R u34 (R Z1729 u2 2) 34),(R u122 Z3111 122),(R Z4121 u107 107),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R Z298 u66 66),Z2041,Z3735,(R Z298 u66 66)⟩,⟨(R (R Z747 u16 16) u31 31),Z2276,(R Z3929 u107 107),(R (R Z747 u16 16) u31 31)⟩,⟨Z1188,Z2681,(R Z4026 u87 87),Z1188⟩,⟨(R (R Z1796 u97 97) u107 107),Z3333,Z4154,(R (R Z1796 u97 97) u107 107)⟩⟩,⟨⟨Z363,Z2067,Z3803,Z363⟩,⟨(R u18 (R u1 Z840 1) 18),Z2344,Z3956,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u18 Z1293 18),(R u126 (R u118 Z2787 118) 126),(R Z4047 u91 91),(R u18 Z1293 18)⟩,⟨Z1854,Z3465,Z1854,Z1854⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u118 (R u98 Z1937 98) 118),Z3579,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z529,Z2172,Z3880,Z529⟩,⟨(R u18 Z981 18),Z2511,(R Z3981 u87 87),(R u18 Z981 18)⟩,⟨(R (R Z1469 u31 31) u61 61),(R u122 Z2994 122),Z4106,(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨(R u1 Z211 1),Z2013,Z3642,(R u1 Z211 1)⟩,⟨Z633,Z2235,Z3909,Z633⟩,⟨(R u118 (R u82 Z1109 82) 118),(R (R Z2642 u119 119) u123 123),Z4009,(R u118 (R u82 Z1109 82) 118)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z3269 63),Z4127,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨Z309,Z2045,Z3762,Z309⟩,⟨(R u80 Z814 80),(R Z2300 u61 61),Z3936,(R u80 Z814 80)⟩,⟨Z1235,Z2692,(R Z4031 u87 87),Z1235⟩,⟨(R u34 Z1802 34),Z3341,Z4160,(R u34 Z1802 34)⟩⟩,⟨⟨(R u1 Z417 1),Z2080,Z3823,(R u1 Z417 1)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u63 Z2392 63),(R Z3961 u79 79),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1344,(R u126 (R u118 Z2799 118) 126),(R (R Z4054 u93 93) u107 107),Z1344⟩,⟨Z1867,Z3495,Z1867,Z1867⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1959,Z3589,(R u1 Z101 1)⟩,⟨(R Z588 u16 16),Z2183,Z3884,(R Z588 u16 16)⟩,⟨(R u82 Z1012 82),(R (R Z2537 u97 97) u114 114),(R Z3985 u93 93),(R u82 Z1012 82)⟩,⟨Z1506,(R u126 (R u122 Z3004 122) 126),Z4111,Z1506⟩⟩,⟨⟨(R u65 Z226 65),Z2021,Z3670,(R u65 Z226 65)⟩,⟨Z671,Z2261,Z3915,Z671⟩,⟨Z1135,Z2652,Z4014,Z1135⟩,⟨Z1764,Z3318,Z4135,Z1764⟩⟩,⟨⟨Z316,Z2054,Z3773,Z316⟩,⟨(R u96 (R u80 Z819 80) 96),(R (R (R Z2325 u110 110) u111 111) u125 125),(R Z3943 u87 87),(R u96 (R u80 Z819 80) 96)⟩,⟨Z1248,(R (R (R Z2721 u54 54) u55 55) u61 61),(R Z4038 u91 91),Z1248⟩,⟨(R u98 Z1826 98),Z3427,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨(R u1 Z424 1),Z2109,Z3833,(R u1 Z424 1)⟩,⟨Z917,(R u63 Z2399 63),(R (R Z3965 u79 79) u93 93),Z917⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z2883 u54 54) u55 55),(R Z4059 u93 93),(R (R Z1366 u31 31) u59 59)⟩,⟨Z1880,Z3538,Z1880,Z1880⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z1982 u55 55),Z3602,(R u65 Z127 65)⟩,⟨Z621,(R Z2196 u59 59),Z3896,Z621⟩,⟨Z1037,(R u34 (R u18 Z2557 18) 34),(R Z3995 u107 107),Z1037⟩,⟨(R u34 (R u1 Z1663 1) 34),(R (R Z3092 u58 58) u59 59),(R Z4116 u107 107),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨(R u65 Z233 65),Z2030,Z3706,(R u65 Z233 65)⟩,⟨Z739,Z2267,(R Z3922 u87 87),Z739⟩,⟨(R (R Z1154 u31 31) u55 55),Z2671,(R Z4022 u87 87),(R (R Z1154 u31 31) u55 55)⟩,⟨Z1770,Z3325,Z4139,Z1770⟩⟩,⟨⟨Z320,Z2059,Z3789,Z320⟩,⟨(R u96 (R u80 Z823 80) 96),Z2331,(R Z3950 u107 107),(R u96 (R u80 Z823 80) 96)⟩,⟨(R (R Z1282 u91 91) u93 93),(R u118 Z2732 118),(R Z4042 u91 91),(R (R Z1282 u91 91) u93 93)⟩,⟨(R u98 Z1836 98),Z3452,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨Z460,(R u34 Z2119 34),Z3854,Z460⟩,⟨Z935,Z2446,(R Z3971 u79 79),Z935⟩,⟨Z1402,Z2912,(R Z4063 u93 93),Z1402⟩,⟨Z1898,Z3543,Z1898,Z1898⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u34 Z1910 34),Z3575,(R u65 Z28 65)⟩,⟨Z522,(R u122 (R u98 Z2151 98) 122),Z3866,Z522⟩,⟨Z970,(R (R (R Z2482 u110 110) u111 111) u128 128),(R Z3977 u79 79),Z970⟩,⟨Z1453,(R u122 Z2947 122),(R Z4103 u107 107),Z1453⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z2009 u111 111) u119 119),Z3633,(R u1 Z205 1)⟩,⟨Z630,Z2230,Z3906,Z630⟩,⟨Z1076,(R (R Z2619 u55 55) u59 59),Z4006,Z1076⟩,⟨(R u98 Z1735 98),(R (R (R Z3122 u92 92) u123 123) u128 128),(R Z4122 u107 107),(R u98 Z1735 98)⟩⟩,⟨⟨Z300,Z2042,Z3739,Z300⟩,⟨(R (R Z748 u16 16) u31 31),Z2281,Z3930,(R (R Z748 u16 16) u31 31)⟩,⟨Z1189,Z2682,(R Z4028 u87 87),Z1189⟩,⟨Z1799,Z3335,Z4156,Z1799⟩⟩,⟨⟨Z365,Z2070,Z3805,Z365⟩,⟨(R u82 (R u65 Z859 65) 82),(R u63 Z2385 63),Z3957,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u18 Z1299 18),(R u126 (R u118 Z2788 118) 126),(R Z4048 u91 91),(R u18 Z1299 18)⟩,⟨Z1860,Z3467,Z1860,Z1860⟩⟩⟩,⟨⟨⟨Z88,(R u118 (R u98 Z1943 98) 118),Z3581,Z88⟩,⟨Z530,Z2174,Z3881,Z530⟩,⟨(R u18 Z983 18),Z2512,(R Z3982 u87 87),(R u18 Z983 18)⟩,⟨(R (R Z1470 u31 31) u61 61),(R u126 (R u122 Z2997 122) 126),Z4108,(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨(R u1 Z212 1),Z2016,Z3644,(R u1 Z212 1)⟩,⟨Z634,Z2240,Z3912,Z634⟩,⟨(R u118 (R u82 Z1121 82) 118),(R (R Z2645 u119 119) u123 123),Z4010,(R u118 (R u82 Z1121 82) 118)⟩,⟨Z1746,(R u63 Z3270 63),Z4129,Z1746⟩⟩,⟨⟨Z310,Z2047,Z3763,Z310⟩,⟨(R u96 (R u80 Z815 80) 96),(R Z2302 u61 61),Z3937,(R u96 (R u80 Z815 80) 96)⟩,⟨Z1236,Z2693,(R Z4032 u87 87),Z1236⟩,⟨(R u34 Z1810 34),Z3363,Z4162,(R u34 Z1810 34)⟩⟩,⟨⟨(R u1 Z420 1),Z2083,Z3826,(R u1 Z420 1)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u63 Z2394 63),(R Z3962 u79 79),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1355,Z2859,(R Z4055 u93 93),Z1355⟩,⟨Z1868,Z3496,Z1868,Z1868⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1965,Z3591,(R u1 Z102 1)⟩,⟨(R Z590 u16 16),(R Z2191 u59 59),Z3885,(R Z590 u16 16)⟩,⟨Z1023,(R (R Z2538 u97 97) u114 114),(R Z3986 u93 93),Z1023⟩,⟨Z1508,(R u126 (R u122 Z3010 122) 126),Z4112,Z1508⟩⟩,⟨⟨(R u65 Z227 65),Z2025,Z3684,(R u65 Z227 65)⟩,⟨(R Z692 u16 16),Z2262,Z3916,(R Z692 u16 16)⟩,⟨Z1141,Z2654,(R (R Z4017 u87 87) u91 91),Z1141⟩,⟨Z1765,Z3319,Z4136,Z1765⟩⟩,⟨⟨Z317,Z2055,Z3774,Z317⟩,⟨(R u96 (R u80 Z820 80) 96),(R (R (R Z2326 u110 110) u111 111) u125 125),(R Z3944 u91 91),(R u96 (R u80 Z820 80) 96)⟩,⟨Z1251,(R (R (R Z2722 u54 54) u55 55) u61 61),(R (R Z4039 u91 91) u107 107),Z1251⟩,⟨(R u98 Z1827 98),Z3428,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨Z429,(R (R Z2112 u97 97) u107 107),Z3835,Z429⟩,⟨Z922,(R u63 Z2401 63),(R Z3967 u79 79),Z922⟩,⟨(R (R Z1367 u31 31) u59 59),(R Z2884 u55 55),(R Z4060 u93 93),(R (R Z1367 u31 31) u59 59)⟩,⟨Z1886,Z3539,Z1886,Z1886⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z1983 u55 55),Z3603,(R u65 Z130 65)⟩,⟨Z622,Z2223,(R Z3897 u79 79),Z622⟩,⟨Z1038,Z2594,(R Z3996 u107 107),Z1038⟩,⟨(R u34 (R u1 Z1666 1) 34),(R (R Z3093 u58 58) u59 59),(R Z4118 u107 107),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R u65 Z237 65),Z2031,Z3716,(R u65 Z237 65)⟩,⟨Z742,Z2268,(R Z3923 u91 91),Z742⟩,⟨(R (R Z1155 u31 31) u55 55),Z2678,(R (R Z4023 u87 87) u107 107),(R (R Z1155 u31 31) u55 55)⟩,⟨Z1778,Z3327,Z4143,Z1778⟩⟩,⟨⟨Z333,Z2060,Z3794,Z333⟩,⟨(R u18 (R u1 Z833 1) 18),Z2333,Z3951,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1283 u91 91) u93 93),(R u118 Z2736 118),(R Z4044 u91 91),(R (R Z1283 u91 91) u93 93)⟩,⟨(R u98 Z1837 98),Z3462,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨Z471,(R u34 Z2122 34),Z3858,Z471⟩,⟨Z938,(R Z2458 u16 16),(R Z3972 u79 79),Z938⟩,⟨Z1403,(R (R (R Z2933 u58 58) u59 59) u61 61),Z4079,Z1403⟩,⟨(R Z1900 u97 97),Z3545,(R Z1900 u97 97),(R Z1900 u97 97)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 138549069316126) (lf 155659) (lf 155659)) (lf 58827831877675) (lf 5436465225) (lf 66527500640313)) (node (node (lf 113810124972175) (lf 15435874371) (lf 113810124972175) (lf 113810124972175)) (lf 133602945163411) (lf 14430126230) (lf 3244331)) (node (lf 118209782145171) (lf 1414162721943142426) (lf 893029) (lf 3440993)) (node (lf 2214846481) (lf 117661570228358) (lf 139104396091597) (lf 9663963152))) (node (node (node (lf 4764917767) (lf 16107044899) (lf 4764917767) (lf 4764917767)) (lf 4094042157) (lf 114912791199888) (lf 208915598770236)) (node (node (lf 7674638256168252850316) (lf 14362124374) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12685090997) (lf 1794139) (lf 3506491)) (node (lf 32437673631771) (lf 4094074909) (lf 66528037642343) (lf 3342697)) (node (lf 88521290481808) (lf 99739700883462732043010058) (lf 132507057856689) (lf 86871619387416))) (node (node (node (lf 2885804043) (lf 15704899690) (lf 2885804043) (lf 2885804043)) (lf 11745452175) (lf 133605361361107) (lf 3514795)) (node (node (lf 14161207443) (lf 16241279077) (lf 14161207443) (lf 14161207443)) (lf 12416639127) (lf 138553096569036) (lf 3342661)) (node (lf 120407060603027) (lf 1433759) (lf 1925227) (lf 3391859)) (node (lf 98967590600866) (lf 7315497035) (lf 134706483716307) (lf 86871887822876))) (node (node (node (lf 95118293082253) (lf 138550679928886) (lf 95118293082253) (lf 95118293082253)) (lf 797232803100295312) (lf 1745107) (lf 3359007)) (node (node (lf 47832447000599) (lf 138555109113976) (lf 47832447000599) (lf 47832447000599)) (lf 136901614297257) (lf 193520355442768) (lf 3359063)) (node (lf 10551960966121102983182) (lf 1745101) (lf 68727060930667) (lf 3375485)) (node (lf 3288670247) (lf 43435743043599) (lf 112434676557187076642734132) (lf 138548935098396)))) (node (node (node (node (lf 1204359) (lf 12215148598) (lf 1204359) (lf 1204359)) (lf 129204361732267) (lf 62127843434513) (lf 1693419987324829752)) (node (node (lf 113811198697611) (lf 16643981379) (lf 113811198697611) (lf 113811198697611)) (lf 1482805) (lf 5973401685) (lf 3162419)) (node (lf 7896026205551422750854) (lf 12550824091) (lf 1612345848116297766) (lf 3162467)) (node (lf 2214830105) (lf 7047028807) (lf 1135037413930401964) (lf 102264245534736))) (node (node (node (lf 11208351879) (lf 16643981347) (lf 11208351879) (lf 11208351879)) (lf 11879686315) (lf 63227757764691) (lf 3129438)) (node (node (lf 1543675923) (lf 136353804124246) (lf 1543675923) (lf 1543675923)) (lf 16443154581) (lf 1558297154224209946) (lf 3375425)) (node (lf 32437673615379) (lf 95509714816837451367415836) (lf 66527500754985) (lf 3506539)) (node (lf 811043) (lf 129206509478091) (lf 1085497268139327664) (lf 100065759117336))) (node (node (node (lf 5033517067) (lf 16912859260) (lf 5033517067) (lf 5033517067)) (lf 7583703085) (lf 133605092909203) (lf 3211535)) (node (node (lf 7748434236364146507923) (lf 133056342933606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3825655861) (lf 138552693850268) (lf 3162443)) (node (lf 120409073868947) (lf 4094042145) (lf 1630362445917470762) (lf 3178869)) (node (lf 10846928731713944436742) (lf 1679563) (lf 134156727763122) (lf 100066027552796))) (node (node (node (lf 17043571204107) (lf 119859250413626) (lf 17043571204107) (lf 17043571204107)) (lf 63225878454323) (lf 1761367) (lf 3522847)) (node (lf 30238650327047) (lf 833265998702641304) (lf 193519952724000) (lf 3539287)) (node (lf 10805829775) (lf 56630687899719) (lf 68726792478765) (lf 3473789)) (node (lf 3288670217) (lf 12322848423038629232654) (lf 139104664576213) (lf 100066161770526)))) (node (node (node (node (lf 1335443) (lf 13825761358) (lf 1335443) (lf 1335443)) (lf 129205167022219) (lf 5436416017) (lf 16712106168)) (node (node (lf 6420178585566483398790) (lf 13825253454) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 4094107701) (lf 5973401625) (lf 3359031)) (node (lf 84122774184073) (lf 1548349) (lf 128108608643239) (lf 3408231)) (node (lf 2214797329) (lf 1663051) (lf 62129722695729) (lf 9664503824))) (node (node (node (lf 13356032135) (lf 12215238710) (lf 13356032135) (lf 13356032135)) (lf 15906250925) (lf 63227757748243) (lf 3227907)) (node (node (lf 5570224147) (lf 128657491050586) (lf 5570224147) (lf 5570224147)) (lf 31339772698647) (lf 120410617757850) (lf 3506497)) (node (lf 50031738740763) (lf 139100905971869) (lf 108807751488355205353373736) (lf 3342701)) (node (lf 1859747) (lf 129207314800843) (lf 1990771) (lf 119856968712216))) (node (node (node (lf 13624270987) (lf 117659958689846) (lf 13624270987) (lf 13624270987)) (lf 11216124826914660876304) (lf 1089988771796639890) (lf 3211543)) (node (node (lf 99516339658901) (lf 133056611369066) (lf 99516339658901) (lf 99516339658901)) (lf 8120639543) (lf 778271) (lf 3342667)) (node (lf 33537319477275) (lf 175925618933792) (lf 130307900137643) (lf 3252619)) (node (lf 127004935774343) (lf 14027432077) (lf 66528306159701) (lf 117658213859356))) (node (node (node (lf 43432789794827) (lf 131953878499386) (lf 43432789794827) (lf 43432789794827)) (lf 63225878437907) (lf 47834326425623) (lf 3260709)) (node (lf 84023517546404981246148614) (lf 33539064487979) (lf 106994141352965631956762658) (lf 3391835)) (node (lf 720663361889681550) (lf 56630687883271) (lf 110016382146554406048989228) (lf 3383707)) (node (lf 12416524455) (lf 114363102478534) (lf 139104933028021) (lf 117658348077086)))) (node (node (node (node (lf 1543626759) (lf 15435874339) (lf 1543626759) (lf 1543626759)) (lf 3288703019) (lf 114912858316945) (lf 68727329366077)) (node (node (lf 114909770817679) (lf 133054732320846) (lf 114909770817679) (lf 114909770817679)) (lf 7852236853) (lf 8120901705) (lf 3506487)) (node (lf 828750302635278472) (lf 8389107771) (lf 127558852821158) (lf 3539303)) (node (lf 88521357631633) (lf 58829979639883) (lf 1657386792527921200) (lf 133050571571216))) (node (node (node (lf 92368641532038) (lf 14362722390) (lf 92368641532038) (lf 92368641532038)) (lf 11879702699) (lf 102158438020455122562727954) (lf 3326211)) (node (node (lf 12013707411) (lf 138553095848026) (lf 12013707411) (lf 12013707411)) (lf 1396146124410372118) (lf 14698520733) (lf 3195205)) (node (lf 85232590831888008332066826) (lf 1532079) (lf 136905372803241) (lf 3457393)) (node (lf 1482915) (lf 981897982156300426) (lf 1666395641519816786) (lf 131951596797976))) (node (node (node (lf 7453250302387237781643) (lf 128655075131446) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 132503030849705) (lf 7852433491) (lf 3277083)) (node (node (lf 1237015) (lf 136355548954736) (lf 1237015) (lf 1237015)) (lf 8120639529) (lf 6376054863) (lf 3260753)) (node (lf 1302559) (lf 811075) (lf 1062978719843958954) (lf 3449251)) (node (lf 8486285992611741450374) (lf 1695823) (lf 68727597867093) (lf 128653330300956))) (node (node (node (lf 96216999387275) (lf 13825065027) (lf 96216999387275) (lf 96216999387275)) (lf 133602945179827) (lf 12617996332616565440534) (lf 3211559)) (node (lf 118208171548823) (lf 11584825526706189451290) (lf 133056343859362) (lf 3539291)) (node (lf 2214846493) (lf 127008023109831) (lf 132507057873069) (lf 3506559)) (node (lf 12416524425) (lf 113813011087502) (lf 1135043461982617780) (lf 128653464518686))))) (node (node (node (node (node (lf 548875) (lf 1425443) (lf 548875) (lf 548875)) (lf 58827831861259) (lf 62127843434569) (lf 1693419988130267224)) (node (node (lf 113811198713999) (lf 15704342595) (lf 113811198713999) (lf 113811198713999)) (lf 133603213598867) (lf 118211594469526) (lf 3309867)) (node (lf 118208171532423) (lf 12685107379) (lf 958565) (lf 3490145)) (node (lf 2214846481) (lf 126457663250566) (lf 139104396091565) (lf 10939924496))) (node (node (node (lf 4765048839) (lf 16107462768) (lf 4765048839) (lf 4765048839)) (lf 3288702989) (lf 131955422757008) (lf 16980549869)) (node (node (lf 7674638256168252850312) (lf 128657222615126) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12416622741) (lf 50033349713947) (lf 3522875)) (node (lf 50029859676187) (lf 8389107765) (lf 62129454243913) (lf 3359083)) (node (lf 319523) (lf 99740291179273090748661770) (lf 132507057660081) (lf 10200834072))) (node (node (node (lf 5033287691) (lf 16107552880) (lf 5033287691) (lf 5033287691)) (lf 792729753094504590) (lf 133604958691475) (lf 3547567)) (node (node (lf 12013756563) (lf 16643981413) (lf 12013756563) (lf 12013756563)) (lf 12282388631) (lf 119860996178076) (lf 3162439)) (node (lf 120407060603019) (lf 102266796621982) (lf 59930565173323) (lf 3424627)) (node (lf 1368103) (lf 7315529805) (lf 134706483585203) (lf 10469269532))) (node (node (node (lf 112710479126669) (lf 12482797626) (lf 112710479126669) (lf 112710479126669)) (lf 1466419) (lf 16443416787) (lf 3408159)) (node (lf 30238650327059) (lf 136901614297241) (lf 193520355442720) (lf 3408215)) (node (lf 10551960966121102950414) (lf 1736908) (lf 62129722712141) (lf 3391869)) (node (lf 3825541159) (lf 12322848423588720623686) (lf 139104933028083) (lf 10603487262)))) (node (node (node (node (lf 1335431) (lf 12482723875) (lf 1335431) (lf 1335431)) (lf 129204227498123) (lf 7583965261) (lf 136905641238713)) (node (node (lf 113810124955783) (lf 16912449603) (lf 113810124955783) (lf 113810124955783)) (lf 3825639475) (lf 66526426882133) (lf 3277107)) (node (lf 1253401) (lf 12550758555) (lf 1612345848116068390) (lf 3309923)) (node (lf 2214830097) (lf 5973352521) (lf 1135039063399170220) (lf 9664225296))) (node (node (node (lf 13355835527) (lf 16644333688) (lf 13355835527) (lf 13355835527)) (lf 12684992683) (lf 63228026200147) (lf 3162371)) (node (node (lf 1812111379) (lf 138552827412566) (lf 1812111379) (lf 1812111379)) (lf 1499191) (lf 12765570287405265141786) (lf 3408193)) (node (lf 50029859659795) (lf 139100906021045) (lf 66528037642281) (lf 3178861)) (node (lf 1368227) (lf 113813212455051) (lf 132506990543024) (lf 102264782405656))) (node (node (node (lf 13624254603) (lf 102266795671606) (lf 13624254603) (lf 13624254603)) (lf 3288670225) (lf 133605361344659) (lf 3244303)) (node (node (lf 15944596496403) (lf 136354877866086) (lf 15944596496403) (lf 15944596496403)) (lf 66524279136309) (lf 778331) (lf 3195211)) (node (lf 120409073868939) (lf 175925887434800) (lf 1630362445917274154) (lf 3277173)) (node (lf 10847144904496058220550) (lf 15906480331) (lf 133605831098546) (lf 102265050841116))) (node (node (node (lf 17043571204103) (lf 12483076154) (lf 17043571204103) (lf 17043571204103)) (lf 32439284424723) (lf 48934106587207) (lf 3178789)) (node (lf 47830836371463) (lf 1116994424628740248) (lf 1859683) (lf 3178841)) (node (lf 10671579287) (lf 56630687948871) (lf 68727060930637) (lf 3506557)) (node (lf 7046832169) (lf 114912858300615) (lf 139104664576181) (lf 102265185058846)))) (node (node (node (node (lf 89070240874630) (lf 14362001443) (lf 89070240874630) (lf 89070240874630)) (lf 6862972516324592599178) (lf 7583965201) (lf 136905574121656)) (node (node (lf 1187857) (lf 126457662455886) (lf 1187857) (lf 1187857)) (lf 3825639445) (lf 66526426882121) (lf 3408183)) (node (lf 6789122479188201341064) (lf 4094124085) (lf 128108608413863) (lf 3424615)) (node (lf 270361) (lf 50033081294923) (lf 62129722499121) (lf 126453501706256))) (node (node (node (lf 84122371432583) (lf 12483674170) (lf 84122371432583) (lf 84122371432583)) (lf 15906349229) (lf 63228026183699) (lf 3260675)) (node (node (lf 3422773267) (lf 131956025983066) (lf 3422773267) (lf 3422773267)) (lf 1396146674501828646) (lf 16980336853) (lf 3522881)) (node (lf 50031738707987) (lf 139100905906333) (lf 136905372803303) (lf 3285391)) (node (lf 10773348927599370633250) (lf 120410416439435) (lf 64329148555347) (lf 10201374744))) (node (node (node (lf 11476885643) (lf 119858981978166) (lf 11476885643) (lf 11476885643)) (lf 97318524526737) (lf 1089990970819895442) (lf 3490073)) (node (node (lf 117108525703317) (lf 136355146301546) (lf 117108525703317) (lf 117108525703317)) (lf 66524279136297) (lf 6376087639) (lf 3359055)) (node (lf 10478020867438799962132) (lf 581699) (lf 129207851638955) (lf 3375481)) (node (lf 127005875364007) (lf 1941709) (lf 66528306159669) (lf 119857237147676))) (node (node (node (lf 43432789794823) (lf 133053390143546) (lf 43432789794823) (lf 43432789794823)) (lf 92484965266054652776169490) (lf 12617996333166656897094) (lf 3309861)) (node (lf 87421443301523) (lf 33539064487963) (lf 106994141370980030466244642) (lf 3440987)) (node (lf 1318945) (lf 98530627489893313900199942) (lf 110016824881924623227781164) (lf 3408255)) (node (lf 15637749927) (lf 936862535504150670) (lf 136905641074869) (lf 119857371365406)))) (node (node (node (node (lf 2617368583) (lf 15436374118) (lf 2617368583) (lf 2617368583)) (lf 4094009387) (lf 132505178595473) (lf 208915598835820)) (node (node (lf 6493974569610265067656) (lf 136353267253326) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12416622771) (lf 5973286937) (lf 3522871)) (node (lf 828750302635262088) (lf 33539064504349) (lf 127558852591782) (lf 3178857)) (node (lf 88521357598865) (lf 50033081278475) (lf 1657386792527724592) (lf 136349106503696))) (node (node (node (lf 1138699) (lf 14631157850) (lf 1138699) (lf 1138699)) (lf 97318524510351) (lf 120410953392339) (lf 3350935)) (node (node (lf 14161191059) (lf 15435874405) (lf 14161191059) (lf 14161191059)) (lf 12416639155) (lf 16980336797) (lf 3227973)) (node (lf 85232590957988797898440714) (lf 1532063) (lf 131957033582760) (lf 3482023)) (node (lf 1417385) (lf 1053962173263995018) (lf 1666395641519816754) (lf 133051108442136))) (node (node (node (lf 9887797121271134789642) (lf 131953610063926) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 132503030849681) (lf 7852466261) (lf 3293467)) (node (node (lf 17044108140563) (lf 138554572243056) (lf 17044108140563) (lf 17044108140563)) (lf 8120639513) (lf 6376054815) (lf 3162451)) (node (lf 18144022454287) (lf 630857) (lf 129758144315562) (lf 3506553)) (node (lf 8486322021408760414342) (lf 44535523139655) (lf 68727597867061) (lf 131951865233436))) (node (node (node (lf 113809185431691) (lf 14362001475) (lf 113809185431691) (lf 113809185431691)) (lf 133603213615283) (lf 118211661586583) (lf 3309863)) (node (lf 118207768879239) (lf 1414163272303001642) (lf 133056612294818) (lf 3318163)) (node (lf 2214846493) (lf 118211393151111) (lf 139104127639757) (lf 3539327)) (node (lf 15637881001) (lf 1712209) (lf 2039929) (lf 131951999451166))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1425571) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 10994520700901422022666) (lf 7583965263) (lf 1693419988130267192)) (node (node (lf 96217938911371) (lf 16107044931) (lf 96217938911371) (lf 96217938911371)) (lf 6863008549520194945170) (lf 14430027926) (lf 3326251)) (node (lf 118209782145159) (lf 12685107371) (lf 1892455) (lf 3514795)) (node (lf 270367) (lf 126458200121478) (lf 132507057627309) (lf 11678122000))) (node (node (node (lf 13355786375) (lf 16241279011) (lf 13355786375) (lf 13355786375)) (lf 7315267629) (lf 1728595) (lf 16980549821)) (node (node (lf 7674638256168252833928) (lf 131955757547606) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16443187381) (lf 1558297154224275530) (lf 3277117)) (node (lf 50029725442067) (lf 8389107757) (lf 62129454243881) (lf 3391851)) (node (lf 352291) (lf 99740291233316286277107722) (lf 132506990739664) (lf 10939990040))) (node (node (node (lf 2885902347) (lf 16241770610) (lf 2885902347) (lf 2885902347)) (lf 1450033) (lf 133605361377491) (lf 3383707)) (node (node (lf 14161240211) (lf 16912449637) (lf 14161240211) (lf 14161240211)) (lf 828762948696850582) (lf 138553096568988) (lf 3211591)) (node (lf 120407194820755) (lf 4094107697) (lf 59930565173291) (lf 3506547)) (node (lf 56628540153895) (lf 5436448781) (lf 134156727894226) (lf 10940022812))) (node (node (node (lf 918828891648401546) (lf 113262180548666) (lf 918828891648401546) (lf 918828891648401546)) (lf 32439284441139) (lf 2007253) (lf 3440927)) (node (lf 47830836371475) (lf 136901614280857) (lf 193520355377184) (lf 3424599)) (node (lf 10551960965571011592206) (lf 1630279) (lf 62129722712109) (lf 3416479)) (node (lf 7046766631) (lf 12322848423588720623630) (lf 136905641320661) (lf 10940039198)))) (node (node (node (node (lf 1204363) (lf 12483584058) (lf 1204363) (lf 1204363)) (lf 129205167055019) (lf 5436448785) (lf 16712106216)) (node (node (lf 113811198697607) (lf 117661569302606) (lf 113811198697607) (lf 113811198697607)) (lf 4094074931) (lf 5973401673) (lf 3309875)) (node (lf 84628054252200188107210772) (lf 102816351084699) (lf 1612345298024710182) (lf 3342691)) (node (lf 2214830097) (lf 7047094345) (lf 1974385) (lf 113259361976336))) (node (node (node (lf 11208417415) (lf 16912449571) (lf 11208417415) (lf 11208417415)) (lf 15906218155) (lf 63228026216531) (lf 3187075)) (node (node (lf 1812127763) (lf 14630559834) (lf 1812127763) (lf 1812127763)) (lf 31339772796967) (lf 14698569931) (lf 3440961)) (node (lf 32437673615371) (lf 139100906021037) (lf 108807456308923179341512744) (lf 3244397)) (node (lf 1400995) (lf 129207314784459) (lf 132506722107568) (lf 113259898847256))) (node (node (node (lf 10403045515) (lf 12214362166) (lf 10403045515) (lf 10403045515)) (lf 7583703081) (lf 1089990970954121427) (lf 3326223)) (node (node (lf 46731190542357) (lf 138553901154406) (lf 46731190542357) (lf 46731190542357)) (lf 3825655849) (lf 778327) (lf 3244363)) (node (lf 6862900449933387776138) (lf 175925887434784) (lf 1630361895557480490) (lf 3309941)) (node (lf 127005338443943) (lf 1712333) (lf 2007157) (lf 10469531676))) (node (node (node (lf 43431850270727) (lf 126456320278586) (lf 43431850270727) (lf 43431850270727)) (lf 63225878470707) (lf 48934106587159) (lf 3195173)) (node (lf 47832447049751) (lf 1116994424628641944) (lf 63229100089443) (lf 3211609)) (node (lf 10671579279) (lf 47834057990151) (lf 68727060930605) (lf 3539325)) (node (lf 7046897705) (lf 114912858267791) (lf 134706483601589) (lf 10603749406)))) (node (node (node (node (lf 1105927) (lf 14630469667) (lf 1105927) (lf 1105927)) (lf 8633913990596238000266) (lf 101553901283135817486237712) (lf 16712007864)) (node (node (lf 82209907429036952849072140) (lf 128656685744206) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 7852204085) (lf 8120901717) (lf 3424567)) (node (lf 720660063086346376) (lf 4094124077) (lf 127008828350631) (lf 3457383)) (node (lf 270353) (lf 58829174317131) (lf 62129454063665) (lf 128652524994576))) (node (node (node (lf 92919001391241) (lf 1425475) (lf 92919001391241) (lf 92919001391241)) (lf 15906218125) (lf 102157552558725185994768402) (lf 3285391)) (node (node (lf 5570256915) (lf 133055537627226) (lf 5570256915) (lf 5570256915)) (lf 1396146674501828630) (lf 14698586269) (lf 3547567)) (node (lf 50031738707979) (lf 851282596235411612) (lf 132506789404841) (lf 3375473)) (node (lf 1384611) (lf 129206509461643) (lf 64329148424243) (lf 126454038577176))) (node (node (node (lf 13624369291) (lf 12214640694) (lf 13624369291) (lf 13624369291)) (lf 132503030849709) (lf 1744981) (lf 3522841)) (node (node (lf 117110136348821) (lf 138554169589866) (lf 117110136348821) (lf 117110136348821)) (lf 66524279136281) (lf 6376087631) (lf 3457359)) (node (lf 10478020867438799962124) (lf 614467) (lf 129758144512202) (lf 3408249)) (node (lf 127005338427527) (lf 1679501) (lf 68727329415253) (lf 10469810204))) (node (node (node (lf 9961593089371192508422) (lf 136351925076026) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 92487031301390908245950482) (lf 12617996333166656897046) (lf 3326245)) (node (lf 118207768879251) (lf 33539064422427) (lf 133606435250403) (lf 3473755)) (node (lf 18144022470681) (lf 98531217785703672605851654) (lf 139104396091627) (lf 3441023)) (node (lf 12416589993) (lf 114363102478478) (lf 1117027414004367540) (lf 10604027934)))) (node (node (node (node (lf 4764852231) (lf 15704342563) (lf 4764852231) (lf 4764852231)) (lf 3020251149) (lf 132505178579089) (lf 1711436585663037500)) (node (node (lf 7674566190327676371080) (lf 138552290541646) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12685058227) (lf 8120901657) (lf 3359035)) (node (lf 1269787) (lf 68723570860085) (lf 127008761233574) (lf 3211625)) (node (lf 88521223381137) (lf 58829174300683) (lf 1657386792259289136) (lf 138548129792016))) (node (node (node (lf 1006739467) (lf 1425509) (lf 1006739467) (lf 1006739467)) (lf 11879702695) (lf 133605092925651) (lf 3449251)) (node (node (lf 10403111059) (lf 15704342629) (lf 10403111059) (lf 10403111059)) (lf 101717107957911) (lf 16980287645) (lf 3260741)) (node (lf 87421711769739) (lf 1499311) (lf 136355080093864) (lf 3506545)) (node (lf 1482921) (lf 1679437) (lf 1666395641519685682) (lf 136349643374616))) (node (node (node (lf 86321394720907) (lf 133053121708086) (lf 86321394720907) (lf 86321394720907)) (lf 132503030833297) (lf 5973385237) (lf 3391773)) (node (node (lf 30238650343447) (lf 136355683172466) (lf 30238650343447) (lf 30238650343447)) (lf 136901614297269) (lf 6375989279) (lf 3277139)) (node (lf 17044242358287) (lf 696393) (lf 129207784521898) (lf 3187075)) (node (lf 8486322024707295297670) (lf 44535523139599) (lf 112434528969722038816768052) (lf 133051376877596))) (node (node (node (lf 96216999387271) (lf 14630469699) (lf 96216999387271) (lf 96216999387271)) (lf 133602810945683) (lf 14430126278) (lf 3326247)) (node (lf 118209782161559) (lf 1414163272303001626) (lf 827491) (lf 3375457)) (node (lf 2214846489) (lf 127007486173319) (lf 139104127639725) (lf 83572547584016)) (node (lf 8560118009301034123400) (lf 5436465229) (lf 66528306077785) (lf 133051511095326))))) (node (node (node (node (node (lf 1138823) (lf 12214255651) (lf 1138823) (lf 1138823)) (lf 10994736873683535806474) (lf 5436465169) (lf 1693419988130136120)) (node (node (lf 113810124955787) (lf 16241279043) (lf 113810124955787) (lf 113810124955787)) (lf 8929061900174174208146) (lf 118211594469526) (lf 3211569)) (node (lf 6715326495144419672198) (lf 12550824107) (lf 1612345848116297798) (lf 3539297)) (node (lf 2214830105) (lf 5973286983) (lf 1080994218401956012) (lf 100065222246416))) (node (node (node (lf 10134610055) (lf 16241680498) (lf 10134610055) (lf 10134610055)) (lf 7315365933) (lf 50033618231379) (lf 139104597409980)) (node (node (lf 1204243) (lf 133055269191766) (lf 1204243) (lf 1204243)) (lf 16443220149) (lf 1558297154224275482) (lf 3350935)) (node (lf 50031738724379) (lf 8389107741) (lf 66527500755017) (lf 3457387)) (node (lf 417827) (lf 120410416455883) (lf 132506990739632) (lf 11678187544))) (node (node (node (lf 5033385995) (lf 16644423800) (lf 5033385995) (lf 5033385995)) (lf 3288702993) (lf 120410953375891) (lf 3178765)) (node (node (lf 14161436819) (lf 131956831289446) (lf 14161436819) (lf 14161436819)) (lf 1515577) (lf 138553096503452) (lf 3342663)) (node (lf 120407194820747) (lf 4094107681) (lf 1630362445917470794) (lf 3539315)) (node (lf 56628540137479) (lf 14027432139) (lf 134156727894194) (lf 11678220316))) (node (node (node (lf 1171471) (lf 117660227125306) (lf 1171471) (lf 1171471)) (lf 63225610018867) (lf 1745045) (lf 3490079)) (node (lf 47832446984211) (lf 136901614182553) (lf 1585318751787155488) (lf 3490135)) (node (lf 10805829783) (lf 56630151028807) (lf 68726792478797) (lf 3441021)) (node (lf 3825606697) (lf 12322848423588720590862) (lf 136905641320629) (lf 11678236702)))) (node (node (node (node (lf 1335435) (lf 13825064995) (lf 1335435) (lf 1335435)) (lf 129204361715851) (lf 7583965257) (lf 136905574121656)) (node (node (lf 113811198828687) (lf 119860592590926) (lf 113811198828687) (lf 113811198828687)) (lf 7852171315) (lf 8120901719) (lf 3326259)) (node (lf 84628054252200188107210760) (lf 846779546229620890) (lf 128108608643271) (lf 3359079)) (node (lf 270365) (lf 7047159881) (lf 62129722695761) (lf 119856431841296))) (node (node (node (lf 13355901063) (lf 16912769148) (lf 13355901063) (lf 13355901063)) (lf 12685025453) (lf 50033618214931) (lf 3195139)) (node (node (lf 3422740499) (lf 126458467762266) (lf 3422740499) (lf 3422740499)) (lf 31339772796951) (lf 120410684874907) (lf 3473729)) (node (lf 50029859659787) (lf 139100906021021) (lf 108807751456828358694338600) (lf 3309933)) (node (lf 1466531) (lf 129206375243915) (lf 1085497268139327664) (lf 117657945423896))) (node (node (node (lf 11476787339) (lf 113261912113206) (lf 11476787339) (lf 11476787339)) (lf 7583703057) (lf 981902380739747986) (lf 3457297)) (node (node (lf 86321931657363) (lf 131957099724906) (lf 86321931657363) (lf 86321931657363)) (lf 3825655833) (lf 778319) (lf 3293515)) (node (lf 1286173) (lf 175925887369248) (lf 130307900334283) (lf 3342709)) (node (lf 127005875314855) (lf 15906513101) (lf 68727597867123) (lf 113260167282716))) (node (node (node (lf 43432789811215) (lf 128655343566906) (lf 43432789811215) (lf 43432789811215)) (lf 63225610002451) (lf 48934106488855) (lf 3227941)) (node (lf 47832446984199) (lf 1531963) (lf 106993846205060452603936802) (lf 3359067)) (node (lf 10671546511) (lf 56630151012359) (lf 62129722466349) (lf 3359103)) (node (lf 11879653543) (lf 113813078204559) (lf 139104933028053) (lf 113260301500446)))) (node (node (node (node (lf 1006706695) (lf 14631067738) (lf 1006706695) (lf 1006706695)) (lf 1417261) (lf 132505178595533) (lf 2072701)) (node (node (lf 114908697059465) (lf 131955220676686) (lf 114908697059465) (lf 114908697059465)) (lf 4094074901) (lf 5973385241) (lf 3473719)) (node (lf 828750302635278484) (lf 4094124061) (lf 127558852821190) (lf 3506535)) (node (lf 88521357631641) (lf 58829979623499) (lf 1657386792527921232) (lf 131951059927056))) (node (node (node (lf 83572548509830) (lf 13825851470) (lf 83572548509830) (lf 83572548509830)) (lf 8707709976289488486540) (lf 102158438002440724053245970) (lf 3293443)) (node (node (lf 5570453523) (lf 136354072559706) (lf 5570453523) (lf 5570453523)) (lf 1396146674501730326) (lf 16980336845) (lf 3178821)) (node (lf 85231410240267290920763402) (lf 1532087) (lf 136904835915945) (lf 3408241)) (node (lf 1417379) (lf 129207314768011) (lf 63228563054643) (lf 128653061865496))) (node (node (node (lf 13624500363) (lf 126456051843126) (lf 13624500363) (lf 13624500363)) (lf 97318524493969) (lf 5973385299) (lf 3244315)) (node (node (lf 954862087519248530) (lf 133057014022256) (lf 954862087519248530) (lf 954862087519248530)) (lf 8120639541) (lf 6376087583) (lf 3490127)) (node (lf 6936696433977169445004) (lf 680003) (lf 129758144512170) (lf 3424633)) (node (lf 6715398561535624495238) (lf 15906480269) (lf 68727329415221) (lf 126454307012636))) (node (node (node (lf 87420906365067) (lf 138550948364346) (lf 87420906365067) (lf 87420906365067)) (lf 92487031319405306755432466) (lf 12617996333166656798742) (lf 3162407)) (node (lf 87421443301511) (lf 32439015923739) (lf 128658297348258) (lf 3490139)) (node (lf 18144022470673) (lf 98531217821732469624815622) (lf 132507057873101) (lf 3473791)) (node (lf 15637815465) (lf 114363102445710) (lf 1135041812513849524) (lf 126454441230366)))) (node (node (node (node (lf 2617434119) (lf 15704809578) (lf 2617434119) (lf 2617434119)) (lf 7315234859) (lf 131955422773452) (lf 208915598835772)) (node (node (lf 7674638247921714299016) (lf 119861129461846) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16443154611) (lf 103972048106303450790821912) (lf 3391803)) (node (lf 17044376608787) (lf 68723570860061) (lf 1908841) (lf 3309929)) (node (lf 88521290514576) (lf 58829979607051) (lf 132507057856721) (lf 85772107743256))) (node (node (node (lf 1812062219) (lf 15436464230) (lf 1812062219) (lf 1812062219)) (lf 11745452199) (lf 118211795902611) (lf 3482023)) (node (node (lf 12013723795) (lf 16107044965) (lf 12013723795) (lf 12013723795)) (lf 12416639143) (lf 16980222109) (lf 3293509)) (node (lf 120407194837147) (lf 1499295) (lf 136355549880488) (lf 3359091)) (node (lf 1482925) (lf 5436448843) (lf 1666395090623021106) (lf 138548666662936))) (node (node (node (lf 112709673787531) (lf 136351656640566) (lf 112709673787531) (lf 112709673787531)) (lf 132503030800529) (lf 7852433429) (lf 3490077)) (node (node (lf 47830836387863) (lf 138554706460786) (lf 47830836387863) (lf 47830836387863)) (lf 101717107875993) (lf 5973352481) (lf 3342675)) (node (lf 10551960966121102983190) (lf 11953940565911115726914) (lf 1941613) (lf 3219847)) (node (lf 1384489) (lf 44535523106831) (lf 112434676543674628493180980) (lf 136349911810076))) (node (node (node (lf 113809185431687) (lf 827459) (lf 113809185431687) (lf 113809185431687)) (lf 133603213631667) (lf 118211594469526) (lf 3162411)) (node (lf 118208171532435) (lf 1414163272302936090) (lf 860261) (lf 3408225)) (node (lf 2214846489) (lf 127008023044231) (lf 130307900154029) (lf 86871082516496)) (node (lf 1400875) (lf 62127843434573) (lf 66528305946681) (lf 136350046027806))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf8a471c44508f9 0x239e20288e5899e 0x23a60d181a90a11 0x1c3a475c36508f9) (w 0x1dc433048ed8ee2 0x1aa2477c6a90cc3 0x4c40af48f18ee2 0x21d4265818511e7)) (q (w 0x24247ac8b70ffe 0x10641fa4091809e 0x1aca47cc08311ef 0x1d643ab46b38c86) (w 0x145a356c6ad11f7 0x1d6438048fd89ea 0x139c480c75711ff 0x241629086029207))) (q (q (w 0x241e457813110d9 0x58c484c6610df9 0x19143b786289217 0x243e3b886fc921b) (w 0x1bf4488c7710edd 0x139c48ac6291227 0x24664768752922f 0x1dfa34ec7710d39)) (q (w 0x1c5248dc7fb0826 0x247e286891d8c7e 0x18a4488c9110ea5 0x248e0f9853e9243) (w 0x1cd2492c02707ed 0x10641b149278ee2 0x24ae32186689253 0x1dea496c7790c51)))) (q (q (q (w 0x19a633486290c86 0x1f6a497c36507f1 0x4c40b04931862e 0x1fca49ac1851267) (w 0x245a49bc4cb09a2 0x24e64338875091e 0xd4427386010b39 0x180635486fd0e6a)) (q (w 0x24ee0d782830025 0x19ac344c75d0d11 0xaca13ac1b304ea 0xc641a5493d85a2) (w 0x165c493870e927f 0x249e20b83628e1f 0x3740b149418706 0xa6c142494382fe))) (q (q (w 0x8ac1168626928b 0x252634e86a8928f 0x61418c834d05f6 0x25362ba85a49297) (w 0x1bfa4a7c5750aa9 0x1d824a8c7630eca 0x1c1438149538c8a 0x13944abc6b112ab)) (q (w 0x256e39d86d492b3 0x1a5236bc7050dad 0x242427246958c7a 0x1d8c3b286aa92bb) (w 0x258626987f292bf 0x258e0a081430025 0x1bf44b2c7710ddd 0x25a632086a092cf))))) (q (q (q (q (w 0x198c34fc7650d3d 0x25a64b486f692d7 0x4a40bc8170025 0x2034009496d905e) (w 0xd7c31d86c0901b 0xde41f8496f8cea 0x25ce3ba862892e3 0x1334446808f1071)) (q (w 0x1fbc26d888c92eb 0x137426c87f092ef 0x51c009497792ee 0x1dc43484979828a) (w 0x25f6356860692f7 0xbf24bfc97b0d51 0x190434c498184c6 0x1b924c1c667056e))) (q (q (w 0x261e33289858eb2 0x19924c4c7710dc1 0x202400946658d2a 0x214416888a89013) (w 0x262e25b83629153 0x2636428848f10bd 0x1d8a4c7c9890df9 0x190433349918eca)) (q (w 0x190438184e48ccf 0x9dc31a868a8c83 0x1adc1af46358ce2 0x20be41781c09327) (w 0x18ee0d9863b0ce9 0xa4e1af82930d82 0xfe233ac5e30c21 0x255c1a7499588f6)))) (q (q (q (w 0x26662668866932f 0x2160438085106d 0x171a106c20d0ab5 0x13d42ab499b8bc6) (w 0x267e26684e4933b 0x1bf44d0c7710da5 0x26963b286f09347 0x16aa4d3c5e30c19)) (q (w 0xb1c30849a98b02 0x20dc26e87e69357 0x25864b087f0935b 0x258426d84d7113d) (w 0xc6418b87e092c3 0xd3c478876e935f 0xc5c43948f18c52 0x148428549b18fba))) (q (q (w 0x26d640280129367 0x1fc2408c8110025 0x1fda4dbc4cd09a2 0x13b43fc49b989a2) (w 0x13444dec7fd1377 0x270626887e4937f 0xea4104857f0ab1 0x270e21f84808aff)) (q (w 0x16b20ecc1ab03b1 0x169a0f7c1ef03e6 0x1c143bc49c58a7a 0x271e33481628ef3) (w 0x211a4e4c63f0e71 0x156a4e5c839091e 0x162a119c22b0466 0xd8421149cd879e)))))) (q (q (q (q (q (w 0x1c8e3b88722939f 0x6f417549d18ea6 0x1d643a142eb85da 0x1d0e3b8873e85db) (w 0x1d824e9c95f0699 0x1cd2391c5470e46 0x10ec1b147438e86 0x1d043b2869293ab)) (q (w 0x1cfe4a9873e93af 0x9b418f85bb0c3e 0x187c31e876692a7 0x3fc009463d8eae) (w 0xfec1fb47578206 0x27664a482fc8ecf 0x1d7431549db869a 0x6cc002866b13bb))) (q (q (w 0x27862e787fe93bf 0x234a3a0c7650e81 0x278440049e385a2 0x18b4315800493c3) (w 0x13a624e84e88c57 0xfe2316c9910e6d 0xb443de4737870a 0xb4441849e5859e)) (q (w 0x9c05e801293cf 0x190e32186a293d3 0x187a4f5c55f0c41 0x6c427c49ed863e) (w 0x27be34e876089f3 0x27ce30f89f185fa 0x16aa4fac3b107f1 0x1442ae49f78842)))) (q (q (q (w 0xb441a849f9809e 0x27f62ba855693f7 0x1fba31fc63f0d5d 0xec44ffc4cf09a2) (w 0xc5c4ed4a01926e 0x18fe31f873893b7 0x1e824edc26d13b5 0x13443f44a0389a2)) (q (w 0x281e13685be940b 0x4a504c4b31315 0x3d423f49c19382 0x282e26887e688ff) (w 0x1c9a506c4d10ff1 0x9b417e47278e76 0x1c963b28724941f 0x4a228c46308a1))) (q (q (w 0x1532079c0f701e6 0x190c17d40f789da 0x284e2af85a49423 0x1b6a50ac2450b59) (w 0x285e35b86db8eba 0x2272364c75d0d91 0x23c4da4a198b9e 0xec4258408b8116)) (q (w 0x28762b086209437 0x120450fc46106c5 0x288e22284b09443 0x1c4a512c5610b35) (w 0xde41fc4a278eb2 0x28ae02683f49453 0x14f2516c0bd0901 0x28be2d285ab03ee))))) (q (q (q (q (w 0x17da518c37b090d 0x28ce3068615054a 0x11f251ac3cd1441 0x17343064a3787d6) (w 0x28ee28f86149473 0x14ea174c29b05d1 0x28f6306861103f6 0x4a391c7230c41)) (q (w 0x1d8431047a58f4a 0x277435b46458c8a 0x277a35bc35f000a 0x17e24eec26504d6) (w 0x4a153c625054e 0x25bc0d941b5836a 0x20dc26c88388c4b 0x28fe32182fc92df))) (q (q (w 0x290641c84d31075 0x290e41882cf0f4d 0x138a522c4cf106d 0xd842634997932e) (w 0x1c1439e44c5898a 0x291e2228480898f 0x1104524c4650b89 0x29361d883f09497)) (q (w 0x293e30681fb0c21 0x189a31ac6350365 0xf242584305860a 0x136c06f815e94a3) (w 0x295628a84f894a7 0x58252bc7650cc5 0xc640c082fd12d6 0x18a4488860694b3)))) (q (q (q (w 0x138a52dc5cf1223 0x26943b94a5d922a 0x298631484a514bf 0xe6c35b4a638996) (w 0x13d42e24a658726 0xad4332816294cf 0x29ae193834c94d3 0x16224bec97d0699)) (q (w 0x19143774a6d87a6 0x268c2704a6f894a 0x29ce2b0854694e3 0x139a53ac5330b59) (w 0x1bc253bc477131e 0x12a44798a5794ae 0x109c35b4a798262 0x11dc23980e514f7))) (q (q (w 0x29ee2178a7a94fb 0x143428385250391 0x2a063bb862894ff 0x12a238ac7150e76) (w 0x29b2541c3990246 0x2a162d685a50462 0x2a1e37b87051259 0x2a2627183470c0d)) (q (w 0x1822545c12102bd 0x240e290849d1206 0x28aa546c379090d 0x2a2430f405580aa) (w 0x1d12515c48f0b9e 0x2a2637b85b90e0a 0x1b4201cc1f90071 0x141d186390d4e))))))) (q (q (q (q (q (q (w 0x1b462bd855483f3 0x131c3814a8f8752 0x14941268598898f 0x1afc37d86730366) (w 0x116c14c832506be 0x1cd43b0861b0c42 0x148c20785969523 0x2a4e222883a8a47)) (q (w 0x70254ac6650569 0x28f414d8a978af2 0x138a54cc611149e 0x165a47fc6e511fe) (w 0x14d428c4a9b880a 0x2a7e20084e6953b 0x1b9a550c17f0f4d 0x11dc3bcc6290ef2))) (q (q (w 0x2a9633488f29547 0x20ca553c7730c51 0x1f1a554c7e7154a 0x1d943b9432f865e) (w 0x2aae31487638ec6 0x17a44248aad8c36 0x1b041af4aaf8b9a 0xf8c35383fd0d83)) (q (w 0x149c0e48a650cfa 0x141c286842f0a52 0x1b9438986d508e6 0x1ddc27587590e76) (w 0x2abc31485c50eea 0x115441e8803106a 0x45c3d3467d86d6 0x2ace3b0861c9563)))) (q (q (q (w 0x7042c581d11539 0x17241618480953b 0x135c0bf8aa8956b 0x19a40af4aa98fce) (w 0x148438a8506956f 0x3f43d347159086 0x2ad62328ab49573 0x2a5e5278a971479)) (q (w 0x25143084abb84f6 0x2fc55dcabb157b 0x2afe2f285c90902 0x148428389190c11) (w 0x1a4248cc83f1086 0x243e15a84e3121e 0x1882560c0dd02fe 0x64c1a6895f92be))) (q (q (w 0x6144874ac38632 0x1f9c265883113ce 0x2b0c419490f84c6 0x24642ba88490676) (w 0x243c07c87a705aa 0x11f41b288310abe 0x139216ac48101b2 0xfd437e890f87f6)) (q (w 0x29a434880670ee2 0x20c44f38185056a 0x12743d380f90fce 0x132c24080d905aa) (w 0x172413185c509d6 0x201455f884708ca 0x20fa16ac83b156a 0x1c3c28347158e2a))))) (q (q (q (q (w 0x183248cc5210e1f 0x179451e8ab58b3e 0x186a55fc38507e2 0x17a442484e112a2) (w 0x1a5c15a4ac38b9a 0x1ce407682c70e76 0x25c2cb87e70226 0x108c29080810132)) (q (w 0x25e1fd883f1086 0x20ca04cc18314b9 0x1f9c19d81138632 0x1dac31080990d2f) (w 0x1e1427087030e0a 0x25c2ba841b1092 0x25e13183fb0abe 0x2fc00980850211))) (q (q (w 0x25c3d34739900a 0x4c49d80b91552 0x2aa63f380ed100a 0x1ec3c28183122d) (w 0x2aa61fd87e71552 0x70401b82eb03f9 0x15e42cf85a3012e 0x4c21180b904fa)) (q (w 0x1ce455480870102 0xf64402883103ba 0xde4e588471072 0x1ec3f380990f09) (w 0xdc1408013010a 0xf641b088050b92 0x157c1fd89cb1586 0x2afc1c283f107f2)))) (q (q (q (w 0xde41d82d51482 0x216283851f0c19 0x18a43ba87590e26 0x179454c85c8812f) (w 0x101438740b9900a 0x1c1437341dd8a42 0xbae0768aa285ab 0x20cc3b783190c89)) (q (w 0x1f9c2cfc33b0c52 0x20c4373c2eb0c8b 0x210c2ba884909aa 0x7762af836b03ba) (w 0x19a4075807302c9 0x13543f381310cfa 0x1882334c8330abe 0x19a233ec6290ec6))) (q (q (w 0x774155827f067e 0x2abc2e285c909d6 0x24ea334c55f09aa 0x272c33447398422) (w 0x28fa3b1c8471072 0x1f9c3bd81310632 0x1d8a51fc33f0c52 0x20dc1c1847d0172)) (q (w 0xde41f883b006e 0x1dea05cc3fb07c5 0x18a418087638c86 0xbf44f786209533) (w 0x4c0a58833063e 0x1f1c08e82630186 0x21242e4880512c6 0xdc25884b308ca)))))) (q (q (q (q (q (w 0xed400940378abe 0x11f42408383017e 0x2a8e490890492c7 0xcec3f34aa99086) (w 0xdc2a78a48955f 0x1a6e35a869a806f 0x2afe31482b50ef6 0x2b0e23e802f0901)) (q (w 0x28fe13f8a3f1065 0x290423285c904c6 0x2b1601b883b1586 0x2b1e1fa802b07e1) (w 0xfec564c91509c1 0x1b9a566cac71597 0x157c566883706d6 0x20e45208ac51062))) (q (q (w 0x1b9e41f80371586 0x2aee2f288051575 0x172455d82e30c21 0x272c24885e50f4e) (w 0xdc56188390012 0x9c1fc46e78dce 0x44a55dca3106f6 0x15d451e4113866e)) (q (w 0x2b1448c8846958b 0x108c03f83f906ca 0xd842af8ac707f6 0x24662ba8843107e) (w 0x20dc0ee8ac5108d 0x2a5a0eec83f1232 0xd943874919900a 0xfec211807f07f2)))) (q (q (q (w 0x20da387c521158e 0x2464423870f0cd2 0x17241b081dd04f2 0x17142758ac31072) (w 0xdc2ba88430bd2 0x272a0eec55f107e 0x17a456181dd147a 0x1b9c42480370aea)) (q (w 0x3b455f41dd9076 0x20c419d87e713ce 0x28fc1318805050a 0x211c42488391482) (w 0x17942f482631586 0x153c2e285cb0bda 0xdc004883b03ba 0xc242cf814c83bb))) (q (q (w 0x21242af8009000e 0x2b0c2e48839099a 0x12c425a84b308ca 0x292a01bc1dd006e) (w 0xde0ee80370a9e 0x7762cb84c709c1 0xde01b84f51491 0x153e561838308f9)) (q (w 0x1e142cfc0810fcd 0xfc456383848cd3 0x139448481608dcf 0x1e1409884130306) (w 0x4c043807b0fce 0x20141fa8ac700ce 0x84a387c8330996 0xd8a48cc04f0e72))))) (q (q (q (q (w 0x139201bc03707a6 0x614253896792ce 0x20cc3f38a3f8262 0x2a5e2658337067e) (w 0x1f9a562c1850fcd 0x3b40af4acd8306 0x2b463bc8472959f 0xde01b83d3143d)) (q (w 0x1842569c5210a0d 0x7c430a4ad58576 0x171a56bc5370a32 0x73c28c4ad98576) (w 0x9e42e34adb8a6e 0x11842274add8bce 0x1aee35d835e95bf 0x186a564c4051591))) (q (q (w 0xe02316c5970c5a 0x145c570c5190062 0x2b961be851c95c7 0x248e28b89230a39) (w 0x1b9a573c5330c19 0x138425283fb0722 0x1dc43ac86fd0de6 0x1a5a574c6e10dca)) (q (w 0x2bae17d83010262 0xdc2aa83a90a9d 0x13c1e683f495db 0x186a577c3a90ab6) (w 0x147c2c78a399472 0xfec1f883650a0e 0x1bf43b0871309c2 0x1dbc3ba87710eb2)))) (q (q (q (w 0x132c421883f0c52 0xc144a3821295e3 0x2bbc57888490bc6 0xc161d4855b100a) (w 0x19c04089c70fcd 0x104c26f83f50f0a 0x2a843f34aef87f6 0x4c3ab80f51543)) (q (w 0x6543c24af1900a 0x844387841915e7 0x2bbc2728af1001a 0x18a43b787710dfa) (w 0x120406c83a90996 0xea42ad8abb060a 0x2bb42758843006e 0x1c3e1c8855a860b))) (q (q (w 0xc161b183050a9d 0xfd402a89e90901 0xeb41e6854f100a 0xd8c182883b14a2) (w 0x27a61b28482860b 0x29ec53280e708f1 0x1c2c279850d038e 0xe6c1af86bf0df6)) (q (w 0x1384473848d0912 0x1bf437287130daa 0x1ddc3b887590e76 0xdac266876f0eea) (w 0x2bcc4cf439b880a 0xea437383fb0832 0xe6c3b888370dfa 0x200c41a86290ede)))))))) (q (q (q (q (q (q (q (w 0xd8c1de8541107a 0x1334418883f1086 0xcc04e439b9072 0x1f9c3c2897915db) (w 0x5ec0c680670f4e 0x267c1f3849102e6 0x1cec37e86d509c2 0x20143b787770ee2)) (q (w 0xdac2028629099a 0xf343e386e7106e 0x29441d684b907aa 0xd8c266839b1076) (w 0xe6e41f88391086 0x28f24bcc3a90dcd 0x16c41cd4aef8b9a 0x6c286439b860a))) (q (q (w 0x1c2c33d84f314fe 0x12241af86bf0df6 0x1b5427083e7091a 0x1d6439d86fd0e26) (w 0x1dbc3ba87770ee2 0x133441e8803106a 0x267a53fc40506d6 0x1bf41d486e707f6)) (q (w 0x29fc0c28771106e 0xcfc31487e70ede 0x210c1de85410b62 0x20e426682ab107e) (w 0xc161cd830506c6 0x29f4532812f0951 0x11dc217842701d6 0x1dcc3b286f108e6)))) (q (q (q (w 0xe6e3ba87590dca 0x141a4cfc5cd0c3d 0x4c42544a7d89d6 0x11dc4c784e094ff) (w 0x1c4c4758506931f 0x13ac31487750eb2 0xdc1b183a90aaa 0x211c29088eb8996)) (q (w 0x17240df85f895eb 0x4c0a480c30426 0x2bd441d8a5100a6 0x20141d48abb0ab6) (w 0x2bd630b8363006e 0xd9c57bc6bf06bd 0x13ac33985070df6 0x176c0f385c50366))) (q (q (w 0x18242ce85cd0bb2 0x1d6c38b873d120a 0x13842b687030e0a 0x1cf6202852103ba) (w 0x210c41f8af50a9d 0x1d5c240475b860a 0x18a23abc8050fce 0x13ac2e24af589ae)) (q (w 0x241428385cd15f3 0x1dc43ac87530e26 0x2bee290876f0eea 0x17142e5829f0bf1) (w 0x2bee57d862895fb 0x1b9a490c9210c11 0x1cf441b83a91596 0x20f440188351396))))) (q (q (q (q (w 0x134c41f8847077a 0xc1442183631072 0x272c39e4aff8eb6 0xf34373883712de) (w 0x1d6c57f883b075a 0x20fc41e8803106a 0x211c4218363077a 0x2bec41f473d860a)) (q (w 0x153a3adc8430996 0xc14423852111d6 0x1b9a475c83f1086 0x1d6a57dc3a9079a) (w 0x272c57d883706d6 0x20e441d8847107e 0x20ec47588491412 0xd8c39e88491412))) (q (q (w 0x179c2e44305860a 0x14e411481c11232 0xfd456385a50b56 0x1cf61d484170ab6) (w 0x24fc14a874d0bb9 0xcec30f86fb1066 0x9143f386970d7e 0x109c2d5839b06be)) (q (w 0x138423983fb0802 0x17ec41e8803106a 0x1d8437e86a909aa 0x1d64372876f0ee2) (w 0x794298439b8eea 0x13cc372c5070a1a 0x1afc37d870b0e3e 0xe6c246848906be)))) (q (q (q (w 0x18a43ba87590e26 0x20d42a7883906d6 0x15042d8883d1006 0x20fc2fd858d077a) (w 0xc1439e883709aa 0xe6e402803706c6 0x19a60c281950cd1 0x127424080f50f4d)) (q (w 0xdc20b8a2e8d7f 0x1cf61cd830506c6 0x153c4e58acb145d 0xc1401b84cb0e7a) (w 0x14e40e0439b8736 0xf3414e82330b4a 0x178c2e486270792 0x279c0ca834c8e7b))) (q (q (w 0xf34517475b867e 0xe6c424873d11d7 0xc141b18037100a 0xf944d184e48737) (w 0xcbc419473d80de 0x2992197c1310246 0x149c00f842f084e 0x141c28683e308e6)) (q (w 0x1dc438b86d30dc2 0x263c38186fd0e0a 0x16aa369c36b09c2 0x14c1e682130452) (w 0x156c4028a510616 0x285c1af46e1875a 0xe6c370883a8e2f 0xc1601b8363060a)))))) (q (q (q (q (q (w 0x156c10882c31579 0x2b0c05f89630026 0x28f21cdc8050902 0x9408a46e18bca) (w 0xfdc07980d3070a 0x63c33487a70f8e 0x5cc0c287e70326 0x11b425240f3900a)) (q (w 0x1dc434886ef056a 0xaec41883510d52 0x3cc52e8611058e 0x1b9c1228391076a) (w 0x1b8413185e50b56 0xdc2508a411072 0xc1c575883281e7 0xd32348c26303fe))) (q (q (w 0x263e34b89199356 0xb1c15d82b51061 0x129452e846d0c22 0x1bbc348855b0722) (w 0x1c143b886990d42 0x65427287030dfa 0x3cc1fd841b0f0a 0x20e437082630bca)) (q (w 0x3ce01b84a11482 0x147c1c880b90b49 0x1b5434885070ab6 0x1d6439d86a30e26) (w 0x1dec3ba87770d6a 0x3cc41b836b0c52 0x290441f88390dc2 0x1bda079c0370942)))) (q (q (q (w 0x25a425446ef8e0a 0x8cc093839105fa 0x293c3e381c11066 0x12f4188829d0606) (w 0x98c2f288050c4e 0x1bdc07988488def 0xe6c2508a41006e 0x17242e284eb006e)) (q (w 0x12c2079c3050bca 0x258c0098abd0296 0x2b0c30880bf0582 0x2b5455e439b8902) (w 0x156c25883070186 0x1c4e55788328def 0x20dc1b5896f012d 0xe6c41c86f70762))) (q (q (w 0x18a204bc83f100a 0x2a64419439b8ec6 0x12c40ff811d061a 0x20ea186c2630ab6) (w 0x172401b80f3012e 0xc142f285c509d6 0x3ce07682b4812f 0xc1237bcaa9107d)) (q (w 0x4bc53d475988ca 0x20453184a90fce 0x1b9c1fb87850722 0x13841fd84130816) (w 0x1dc43b286fd0de2 0xda41b8876f0ee6 0x210c38a862906ca 0x20fc41e8803106a))))) (q (q (q (q (w 0x1a5c3ad43699072 0x1c1435880990fce 0x106c27087850e06 0xdc1b48a2f07f6) (w 0x1a443874099908e 0xfec35186d507c6 0x1ddc51786b50e76 0xdac31487150ef6)) (q (w 0x1c4a1b4c83f108e 0x262348c123024e 0xdc1b488371396 0x171427585c9012e) (w 0xbf204cc8390eb2 0x20cc34883698736 0x12f418883030f8e 0xdc04c88490c4e))) (q (q (w 0x1d642e48263060a 0x271420d82608133 0xa141fa81bd0e2a 0x156c108804f0416) (w 0xb0c1b289630026 0x11f4561854f017e 0xdc40280990902 0x13ac2e48097108e)) (q (w 0xf8a04cc7590b8a 0x1c5451783fb14e2 0x211c1b5830d0722 0xc0e4e58839107e) (w 0x84c19f81bf0509 0xc1c02980c3029a 0xec425a855b0962 0x20dc2a78302861b)))) (q (q (q (w 0x201404c883b061a 0x172404b8305006e 0x25e3ac85c509d6 0x20ea04cc54f12dd) (w 0x26418683038996 0x20143ac85c9012e 0xee204bc305006e 0x2662ab855500ae)) (q (w 0xc164f382db1571 0x20f440188350da5 0x2bd448984e4861b 0x18a452f84a68737) (w 0x91428f85a68d47 0x1b561b583e28da7 0xd8a378c36b11cd 0x155452487038792))) (q (q (w 0x25e01b809709ea 0x16923acc37908f9 0x1bc0b0475b8a66 0x13de0d884f68ec7) (w 0x75a143c1af050d 0x6c427d41d78356 0x84e0d6821289f7 0x76a10ac1ad0429)) (q (w 0x6bc14241db8356 0x1dbe0d78944850b 0xa9a043c0870115 0x694103408b88ca) (w 0xa9e27f852c840f 0xdda296c5030bbd 0xd541d2437786a6 0xe8e1aa83a2874b))))))) (q (q (q (q (q (q (w 0x14ba1d0c3550741 0x13fc298452f89fe 0x177e28185e08a63 0x9da2eec5030bb9) (w 0x69c1394277834e 0x7260d181c884e7 0x15c22b9c5010ae5 0xd5c21c45718a02)) (q (w 0x10d61ab84348873 0x81221bc357086d 0x68c0e54205834a 0xdd61a983748397) (w 0x13c21b9c35306e5 0x6a427744f18352 0x13ce0d484f289df 0x26da2f0c4d11285))) (q (q (w 0x3d44e1477192ea 0x1dd626b88f28ee7 0x24d23bbc4cb0951 0x69c13a480589a2) (w 0x7e61aa81f884eb 0x2992479c4cd14ed 0x132c52e491386aa 0x250e1ab8a7a926b)) (q (w 0x2b021cdc4d10735 0x2c54e494589a2 0x18de31b800492c7 0x1231cc6390009) (w 0x18c4002462f8c5e 0x1631980048c63 0x6ca319c66b0365 0x19bc0d9466b8cda)))) (q (q (q (w 0x19be33881b28cdb 0xd7a0d9c6730365 0x1af41af46718d72 0x18a63bd862886bf) (w 0x193a32ec7650cb9 0x1c14329464f8e76 0x197e382865e8ca7 0x1c2232ac6b50ca9)) (q (w 0x1d7436146738eba 0x19de3ae86768d6b 0x1b2a33fc75d0cfd 0x1d7c31746b98ebe) (w 0x19ae3af866a8c5f 0x18c2338c75f0ce1 0x1d4433646318ea2 0x1aee3a886ba8cdb))) (q (q (w 0x1235ec7330db1 0x1ccc33740058e66 0xd7e399835e8cdf 0x1b3a32dc6fb0cb5) (w 0x1bec31b46c38df6 0x1b2e37d8af68c6f 0x1a12326c6a70c99 0x1a9c34746858d4e)) (q (w 0x18e635386388d1f 0x4a0d5c1ab0025 0x6c400941b98372 0x6b60d680128363) (w 0x4a0d7c1af0025 0x1f9400941b7836e 0x1b3e40d80128d4f 0x4a36cc8270025))))) (q (q (q (q (w 0x1f1400946fb9046 0x1c2641580128e0b 0x4a399c81f0025 0x2c0e040138f06) (w 0x3e00781c08017 0x13c2008c0110381 0xd6427741c186b2 0x13c61ac84f289df)) (q (w 0x13ba0e0c4fd0381 0x13f427844ef89fa 0x13ce267877089e3 0x29e239dc4db159d) (w 0x136c175475189ae 0x1d764cc893885d7 0x26d23afc3c90aa9 0xfc23b2c3f5009e))) (q (q (w 0x5741f4477186ca 0x26144ad84ab08f2 0x2a9c4b98a81134a 0x1e0e1e48a1e8ef7) (w 0x16b236ac3990da9 0x162411881bb0a7a 0x1f1615e876e8a7b 0x1f96007800b035d)) (q (w 0x171a40dc3170699 0x16aa40fc44f018e 0x1604517482387a6 0x149c2948624904f) (w 0x24e648686a89057 0x20c24b7c33f0fcd 0x18dc3464975867e 0x266609082fc8d1b)))) (q (q (q (w 0xe9c37349ab862e 0x285e2308a48938b 0x29062e384630b95 0x1622524c1610fcd) (w 0x297e2d285ad0462 0x210c53987271501 0x39431c4a659082 0x18ea538c16301d6)) (q (w 0x17945734a77864a 0x29ee21e875894f3 0xd4254ec42515f1 0x257c1a74aa99272) (w 0xd44356860892bf 0x16ac2d282450a3e 0x2af631c86de9573 0x3c008800b1369))) (q (q (w 0x2b3e21285c89583 0x210442185610cf9 0x2bd62998a8495d7 0x16b42af824512bd) (w 0x210a4afc5330b4a 0x1241d04af78ac2 0x10cc4894af98a92 0x135425384a915f7)) (q (w 0x2c061b283e295ff 0x186a581caab0c3d 0x24e41a64b058abe 0x2c1e4ad83e89273) (w 0x144003838507ed 0x2c2e37383bb1613 0x18b2586c5b50c3d 0x57c3f34b0f8abe)))))) (q (q (q (q (q (w 0x2c4e116858a9623 0x13e42aa8b158aba 0x2c5e23e875907d6 0xb1c18282db1561) (w 0x2c6606c84849563 0x16e258dc0e108e9 0x2c7e2758b1d8b9a 0x1cba590c6cb0e3d)) (q (w 0x2c8e11385710d96 0x2c96335871d054d 0x29ca593c0511369 0x173c276890513a2) (w 0x274618b8938920b 0x2ca62b6856b0c49 0x2b02595c5610b2d 0x1b1c1ba4b2d8542))) (q (q (w 0x10942404b2f8c72 0x2cce2e686109663 0x17343164b35858e 0xd4431f859c966f) (w 0x2a2654484a48c7f 0x2ce6301851f0b49 0x2cee25286f311f6 0x2cf64218ac9106d)) (q (w 0xd9459fc42508f9 0x2d0e4738b41894a 0x16925a2c9a112ca 0x25542c084e107f6) (w 0x14141534b47925a 0x19c42e2871d09ee 0x12941c683fd084a 0xd8c22a85e909c2)))) (q (q (q (w 0x180c28f81ed168e 0x244447d89a512aa 0xe644b98aa7125a 0x20dc41a883d1082) (w 0xe362c688451076 0x2cee1c883c71675 0x20fc51783fb0619 0xdc42384eb09ea)) (q (w 0x2cee59d8554861b 0x25c212830d0132 0x20dc423838d006e 0xe3641c88451076) (w 0x15342a3821f0ae5 0x1aec275872d168f 0x109c20083fd0b8a 0x255425284e1084a))) (q (q (w 0x2a9c49689a50e4a 0x163441a883d0732 0x1d7c04c4b498b9a 0x210401b830d0ebf) (w 0x20dc41c838d1692 0xc3642288491076 0xd8c27585e90b89 0x16942af85810a8e)) (q (w 0x1294270842507f6 0x1c944aa86030a3e 0x2a9c49688fb134a 0x265a1c6c39912e6) (w 0x16ac3e38245031e 0x189c1e684bf0622 0x2d041f149978b02 0x138437e89a112ca))))) (q (q (q (q (w 0x14d41178ac09683 0x2d041fd85a50b56 0x1c5c21b4b418c4e 0x2d420083fd1693) (w 0x255425284a909c2 0x157c2a387290dde 0xe361c688448e53 0xd8c59d84f511d5)) (q (w 0xdc04b8425087a 0x2114423838d1082 0x189c14e8b40871b 0x13ac27b83990e52) (w 0x25c2e285c91082 0x265c1b18455087a 0xc34234838d0b9a 0x20dc41a883d167a))) (q (q (w 0xc3642288491076 0x13821c6c39914c1 0x255423984a507b6 0x2a9c4968985134a) (w 0x23ae216872992e6 0xdda530c8371072 0xf944738377803a 0x70c28c4b3b880a)) (q (w 0x9b4304893d0a3e 0xcec41889e71066 0x1ada59ec7e7067e 0x7b41534b4180e6) (w 0x16cc153c9110c06 0x2d1c4b988fb09da 0x19c435d871d0e5a 0x1c941cc838d0856)))) (q (q (q (w 0xc14242471d954e 0x147c59e86090a1e 0x15d42d28a2f030a 0x10041fe871d1082) (w 0x23ec4aa84e107f6 0x25cc4968a5d0d36 0x212441a883d0c52 0xc164238ac91086)) (q (w 0xcfc419826d1061 0x20dc1828a60968f 0x1b1a182c83b061a 0x10cc01f801d0c72) (w 0x12a447383e51676 0x1202186c405094a 0x12fc1b14a6181f2 0x2d2e3e38b3b897a))) (q (q (w 0x19c0b84b4d82f6 0xd9425383e7023a 0x3e45308485084a 0x13945a7cb4d0fce) (w 0x269424e87a7080a 0x24b44aa86d7154e 0x2d4e25e87c696a3 0x109453087e71506)) (q (w 0x15d41b18841071a 0xaa43134b558b02 0xd3c1a883111562 0x91412f825d1582) (w 0xfec20385ab0f0a 0x137c5a742a989ca 0x210c5aa82a91563 0x12743d3883716a2))))))))) (q (q (q (q (q (q (q (q (w 0x2a9c4d286290d66 0x2d3e49689550dae 0x2d2a25fc4bf0131 0x2d3c41d4b4b8246) (w 0x1f9a5a7c8471396 0xf942728a6102b6 0x1b5c4aa84250952 0x2a9c496838d134a)) (q (w 0x2ac4272415b8732 0x24b44d286d712aa 0xe442524ab1954e 0x13d42128b518aaa) (w 0x2d3c4244b55812e 0x10942434305860a 0x1f1c1988626969f 0x2b04301818f0b9a))) (q (q (w 0x169412f825d0a3e 0xfec20387850b56 0x29744aa88fb09c2 0x2d5e424892d12e6) (w 0x2b025accb55145d 0x64c3d34b5b84ba 0x10041fe871c96bb 0x64c1a6471d89c2)) (q (w 0x2d864c8861a96bf 0xdc42285cf1559 0x79c3024b638abe 0x13ba5b2c52b0b3a) (w 0xa442dd86050a42 0x1c2c5b281b3051a 0x187c2b6856b0d96 0x272424c84950c36)))) (q (q (q (w 0x2b2417688fb1322 0x173c4b98aa71502 0xb2c15a4b65880a 0x244c0d980ad0166) (w 0x15b41b781e10392 0x165c2ce87150a12 0x19e4385852109e2 0x129c33886cb107e)) (q (w 0x126424a839316aa 0x1a6c51389a51392 0x2a9c5408ac914c6 0x2d8c202862912e6) (w 0x2d944228097084a 0x20f441a88031086 0x2a5c4184b679082 0x2d9e5b38846952f))) (q (q (w 0x2d945b4c5610c35 0x2dae55389910b9e 0x2dac25083d90609 0x20f441a8803108e) (w 0x2db60b984e496d7 0x1014496895516d6 0x11f4060845296d7 0x61434b4b6f890a)) (q (w 0x173c5b9c61f16e3 0x211c5538991060a 0xaa62ba82a896eb 0x186c30f82270ae1) (w 0xaa442485cf16ef 0x13941fe86bb0e5a 0xf6441a883d16ea 0x264431486b31086))))) (q (q (q (q (w 0x125424c89cb154e 0x2bfa154c841108e 0x48c55b81610032 0x6740cd87c70fce) (w 0x5cc27284070f0a 0x15c20cdc803107a 0x1cc31c45718e5a 0x1f9c1b2812f07d2)) (q (w 0x200c41a8a6108fa 0x1bbc1cc84a90dae 0xe342198425125a 0xaa40ad83fd0d82) (w 0x125424e87a70336 0x20d441e89cb0932 0x1bbc3338b6b0942 0x66e423892d12aa))) (q (q (w 0xaa6424857516ad 0x180c30d851f1425 0x23ec15485cf0e5b 0xfec553899112e6) (w 0xaa6496895509c2 0xa440f685690365 0x1b2c301861b0c3e 0x1c7421585cf14b6)) (q (w 0xff41548841071a 0x26440cd84e10802 0x25cc553895511f6 0x200c41a883d125a) (w 0x66e5b58843108e 0x279c30286d306a1 0xaa618c8833066e 0xb4369c0fd03ad)))) (q (q (q (w 0x25545b683048e3b 0x101425083d9125a 0x56c5b343059086 0x211c24e87a71396) (w 0xc161828843080a 0x1f9c09586dd086d 0xff453084a906be 0x2a9c0ad8425134a)) (q (w 0x20d441e8399071a 0x56c01b884082b7 0x123c24a849d0f4e 0x2d6221bc8450932) (w 0x2bca36ec4e507f6 0x2d6421e8363083a 0x255436e8aff812e 0x2114553892d134a))) (q (q (w 0x12743d3815b1082 0x10dc24c848f092a 0x211c0cd89cb060a 0xf941bb83e282b7) (w 0xdde0ad8ac8860b 0x212221bc0371089 0x11641b1861b0b02 0xff45a4855f08aa)) (q (w 0x12a427080b50802 0x24b44d2899112aa 0x21041cc838d154e 0x11a441a883d086e) (w 0x29744d28afe886f 0x210c21b8845154e 0x1b760cd815b06ee 0xff45a484591671)))))) (q (q (q (q (q (w 0x138405a83fb0802 0x23ec4d289550952 0xe344b98aa7125a 0x10dc36e88410732) (w 0x211c41a883d08d2 0xddc421815b0336 0x10de27a8afc86ef 0xdb423b801907d1)) (q (w 0x109404b88448dbb 0xdac0e04aff8e52 0xfc02283e90a9a 0x264c38586dd0c56) (w 0x138420083fd0d96 0x1c9436b89550952 0x2a9c4968985134a 0x2bfc420839912e6))) (q (q (w 0x20e4394842f084e 0x200c41a883d06ee 0x15520adc15b0336 0xa54296419b89ea) (w 0x10f42e243778c12 0xddc30147298bd2 0x10c00c863886ef 0x10e257fc3e707c6)) (q (w 0x2ce623984770162 0x2c421c8aff0dbd 0x21025abc47308ee 0x2ce41ed80370a8e) (w 0x264c38586db0382 0x20d441e84010d96 0xa9a5acc8450abe 0x2ce2153c97311f6)))) (q (q (q (w 0x109404b4b678e2e 0x25a5b5c84508e6 0x17125bac3630882 0x2dc21a4b79884a) (w 0x25a5bdc5bb0b72 0xeb42aa4b7d888a 0x10c1d24b7f8aee 0x2a821d2c3e707c6)) (q (w 0x2a86578810301f6 0x2c42578c4471369 0x2d6a588c0d901f2 0x63c3e34b818a6a) (w 0x2e1642484bb1707 0x23ec4c889551456 0x25cc553892d14ba 0x20e40ad883b108e))) (q (q (w 0x2e1e31d87209457 0xdc0cd83ad16e9 0x2dae1b28b6a9713 0x20fc4228b891075) (w 0x15a4148863a9717 0x187c30181ed0e42 0x23ec48882a70c36 0xa9e553899112e6)) (q (w 0x169428f82d90c11 0xf6c2a385690366 0x1c2c36d81c11672 0x17645ac86cb1326) (w 0x2e2c42082a70bb6 0x211c4018835107a 0x2b24421883902b6 0x25cc47d89851456))))) (q (q (q (q (w 0x10041fd8aa70e4a 0x24b44aa84e107fa 0x24441a3861e854f 0x2d9a5accaa71322) (w 0xa9c1b58b590bb2 0x56c4238835107a 0x261452e8a2b1072 0x13841fe840112e6)) (q (w 0x279a153c92d12aa 0x2e124b7c18512de 0x56c41d8a5d054e 0x25be4b78606854f) (w 0x2df4542850f08f9 0x25c27b4a2b888a 0x211422285c51456 0x185c5ac85cd0b9e))) (q (q (w 0x255427083fb14ba 0x210c52e8b85125a 0x20ec15388471592 0x254427142a782b6) (w 0x9b44f949518c3e 0x52c3e38833063e 0x20c4258811d0286 0x2b0c4da80fd076e)) (q (w 0x12743d386bf0902 0x1cfc5bd49f38b9e 0x1cbc36d84ef16ee 0x1cbe36589930e16) (w 0x10ec39783bd06c5 0x20d441e854113e6 0x20ec24a848f0932 0x1cbe28285cf0b1a)))) (q (q (q (w 0x18ac25a811f0f8d 0xec528807306c6 0x26d43f3811d07d2 0x2b0c5308b1106ca) (w 0x20d435f848108fa 0x47e24e87a71006 0x18a435985cf0551 0xc1426f897311f6)) (q (w 0x1b1436d8b7b0a86 0x157c2b386711326 0x264436b861b0c3e 0x25cc553892d05da) (w 0x20f4282872f1082 0x12542478499106a 0x27ca154c8450b9e 0x186c2af8555095a))) (q (q (w 0x1c5c5bd43058b9e 0xc1442084ed0ace 0x2a9c17689910c36 0xaa441f84f912e6) (w 0x20d441e88450b9e 0x125424784991076 0x58c1ee811e8553 0x1f9c24080d909ca)) (q (w 0x61424e87a714c2 0x20f430d85671326 0x1f9c24a8499106a 0x24ac24e87a714c2) (w 0x1b5c55389910c52 0x2afa08fc92d12aa 0x17342ff85c904c6 0x20c45be8841023e))))))) (q (q (q (q (q (q (w 0x111424080d901fa 0x56c41d89cb0552 0x211c153849d0f4e 0x2dec05b8abc823f) (w 0x17f40e385b90b76 0x20c4283850d0076 0x2b0c07e8365136a 0x20d435f848108fa)) (q (w 0x1e9c24a848f1006 0x282441d42a9893a 0x1c5e424815b060b 0x2824424411f823e) (w 0x20f42a08b650e5f 0x56c41d8803106a 0x211408f8843108e 0x28ae2e78b6893e7))) (q (q (w 0x1f9c0bd84bb0f8d 0x28ac38b4b5981f2 0x264442289f31082 0x211c08f8843154e) (w 0x27ce0a18a228e2f 0x239c0bd83910f8e 0x298455083650fce 0x1c5c222848108fa)) (q (w 0x24b436b895509ca 0x272c08f8843080a 0x12743d3815b1076 0x66a08fc847054e) (w 0x1c435b415b806e 0x66c1e48098854f 0xdfc242471789ea 0x2d9e4ae815e96cb)))) (q (q (q (w 0x26d25b4c6a906a1 0x3225bbc0fb01ea 0xb6449f4b7b819e 0x151417d4b85849a) (w 0x2e2e18c88f08a8b 0x11ca5c6c0eb1225 0x17fc30f4b8f86d6 0x12940958b8c9723)) (q (w 0x20fa5c6c4a708f2 0x9341a54b9391fa 0x176c2ec8b2905b2 0x165a5cac6210c3e) (w 0xffe1ff8b978ad6 0x1cb25ccc0d91661 0x129a396c99111f6 0x7fc17d4b9b9732))) (q (q (w 0x20c42af826d0aae 0xcec19f86451066 0x2a9c34f87e70d2e 0x12e425a8362973b) (w 0x2e8627c8b9c973f 0x2e8e0c78b9f0f8d 0x15542ae83d31625 0x2e962e6860e9627)) (q (w 0x26441a6861f058e 0x139438386ff0d66 0x81a4afc95f07f6 0x2d92340c66d0d02) (w 0x14cc4af4ba78206 0x2ea648a84e492bf 0x7d430a4bab880a 0xe943648992975b))))) (q (q (q (q (w 0x9b418b82fc975f 0xcec19f88331062 0x2ece0c784e49763 0x75a590cb210a5d) (w 0xcec5a34bb58062 0x14645da8516968f 0x2ede1c78624976b 0xfec2028af51085)) (q (w 0x18a4359898e9773 0x264434b861f0b9a 0x47c5d18bbb954e 0x2b5c5da4bbd9092) (w 0x24b44aa8bb2977f 0x173448c4bb3880a 0x20ec5048bbc9783 0x2b9c2318a32977b))) (q (q (w 0xafc5da4bc38a66 0xafe28c8ad70c2a 0x16940fa8b5b0841 0x10742d24bc58b4e) (w 0x39423c4bc78aee 0x7641624bc98862 0x114429c829f0012 0x184430a84630bee)) (q (w 0x3b43d3883105c6 0x11cc23c849101b2 0x109441f883906d6 0x11462bb855483b3) (w 0x10a420083fd054d 0x2f2423983e307d2 0x84a153c36b0dba 0x11ac2dc46dd80a6)))) (q (q (q (w 0x2f3624484e09797 0xfa424480711681 0x10041b58bc9054e 0x119451942a787fa) (w 0x2f3e2998ae71683 0xc2c36e4bd1823e 0x15542ae84b10af2 0x20e40ec82a70722)) (q (w 0x21144018835107a 0x153a0ecc4f9107e 0x2dfc1ec81d9143e 0x25cc4c2811f09f2) (w 0x7665e88a8112b6 0x76436ec18509c9 0x187a0ecc92d12aa 0x20cc50fc3191782))) (q (q (w 0x255436e4bc1866e 0x210c2028bd1925a 0x20ec5de81d917a7 0x2c7e58f860c83b3) (w 0x7625eac57b06c5 0x11f20ecc83b1412 0xc641a64af195e2 0x2c860f58b2097af)) (q (w 0x2f662cb859b071e 0x18aa5edc319069d 0x271c55b80b300e2 0x175c13485ba97bb) (w 0x20f4342863b040a 0x175430d46859006 0x86429286850d82 0x148c2a485970b36)))))) (q (q (q (q (q (w 0x10142b0839d072a 0x20d441e884314ca 0x24343b0873509da 0x2a9c392897305da) (w 0xa9c1f146859082 0xa9e1b582d50dae 0x183e2f882dd0c1d 0x7c0e486370cf5)) (q (w 0xbac23b839d03ca 0xa9c283850d1792 0x200c41a883d06d6 0x2f420e4c2d509da) (w 0x1b925efc11f1772 0x123424486cb0e3e 0xdac15381c9072a 0x13b44018835107a))) (q (q (w 0x121406c8bdc8393 0x141c4c9836506de 0x175428f83bd0802 0x16fc519836309ca) (w 0x1094230817b0b72 0x20e45cf854f0f8e 0x1bf451382ed0392 0x243449689730b1a)) (q (w 0x2f7c41f84ed0d0a 0xf644018835107a 0x2104422811f0bf6 0x20ec0ec8a091092) (w 0xeb436841c9977a 0xa9e2c9862083b3 0xe56319867f0409 0x19fe4b982ed0b71)))) (q (q (q (w 0x14142778b470b7d 0x1b2c3858ba10a82 0x25cc53182ed0726 0x12342168835107a) (w 0x21140e488eb0912 0x4ac48946858fce 0x1bbc5c684a706da 0x24b4531868505aa)) (q (w 0x12342168803107a 0x72442488eb0912 0x10945304685908a 0x64c2df87a70dcb) (w 0x2e745a38bbb09d6 0x1c7e4b982ed0fce 0x20e4424811f108a 0x2c145e24b8d8d0a))) (q (q (w 0x18542e685f306c2 0x21242998ae71466 0x1d845c683d917a6 0x244a582c11f121a) (w 0x26d41cd80150802 0xd8c2ea843f030a 0x157c2bb82110c36 0x4ac2aa855d1066)) (q (w 0x298c25383910262 0x200c41e854f084a 0x24343b0884907b2 0x21140e4892d0dde) (w 0x101436e45d589f2 0x1bf458285d51086 0x1a1441c8b8d121a 0x1a165cd815e8bab))))) (q (q (q (q (w 0xdb42028aff08f1 0x2cc57389131086 0x13bc2dc85bf0b9a 0x1b0421688030a0a) (w 0x20f41c986cb0e16 0xb74308436d906a 0x2c1656b8ac08dbb 0x2a24387c2290e1d)) (q (w 0x17c40fa84eb1582 0x169c30a82bf0b9a 0x10b42ba853315ce 0x1234244836c9513) (w 0xbb447584a7094a 0x25cc36b82d50dde 0x72408f842d125a 0x2f121b6c541108a))) (q (q (w 0x169430a85f1079a 0xf642ba853315ce 0x2ac43d348eb823e 0x13940b98ac90326) (w 0xdb441c890d0dfa 0x23ac42184050392 0x2eb42d3436d8baa 0x462475c5750a72)) (q (w 0x1d7a558c2e7006a 0xb9c5ae475f8aea 0x183430a85f11582 0x157c2be85970a3e) (w 0x2ecc25f87c6971b 0x101437e84e5171a 0x128427c875f1086 0x724486873507b2)))) (q (q (q (w 0xdb608f85d506da 0x17da25fc4f90aa9 0x175651e853b037a 0x10142b085b30c59) (w 0xe341cc884314ca 0x16ce42088450392 0xd9c02285670d6d 0x141c2a6854706de)) (q (w 0x16cc299883f09da 0x1bbc51387250eee 0x25cc553842b0866 0x20d441e838d125a) (w 0xe64422811f1006 0x16ce28f81c91082 0x157c2b08bc51085 0xd842e685f30c36))) (q (q (w 0x1d84519860d0c2a 0x210408f83d9121a 0x16ce1b688490b66 0x2b02316c3fb0c81) (w 0xc32198c3310666 0xe34564842d070e 0x1414299884311ce 0xe6408f8803106a)) (q (w 0x210449686ef0dae 0xc3642281c906da 0xdac41c8b3f0719 0x20fc276850706ca) (w 0x21144b98a27061a 0x147c0e4836d1082 0x19065a587e6861b 0x2c1259fcb4d0fcd)))))))) (q (q (q (q (q (q (q (w 0xe245904b058b06 0x1014473859b0b2e 0x20f42af8b051086 0x2c1628285fb106a) (w 0x169428b83fb1601 0xef45828b431086 0x10b4215883906c6 0xe3439a86d70dde)) (q (w 0x13ec422890d125a 0x7241b688410732 0xc3430685f10bde 0x4da580c5b3023e) (w 0xc3c32d832f0d22 0xbdc41982050d06 0x18342e685bb04c6 0x4740ff821f008a))) (q (q (w 0x10cc25485470a9a 0xe3437782ed0e4a 0x13b44968973154e 0x16cc1868b01107e) (w 0x21041cc8845023e 0x2bea0e4c1c906da 0xfec2d642058856 0x1de42168b8e861b)) (q (w 0xcbe1768972861f 0x138a1b6c3fb0b55 0x179c36e45b3830a 0x16ac12e87848dbb) (w 0x187a3bcc3fb080e 0x112c2e549d393a6 0xafe27a82be95f7 0x2b024afc31912bd)))) (q (q (q (w 0x157c3134b018b0a 0xcc61988b82960b 0xd762ee835d0a5d 0x30c15d83090509) (w 0x3740af42bb8536 0x2c860c984e68613 0x210c2e28561166d 0x153c5dc85330a1e)) (q (w 0x212442083d90a3e 0xf341b14b3788fa 0x2c825a6caf51687 0x2c8617187a70922) (w 0x284a5c1c4051655 0x1d84270861b07f6 0x17344868a138dfa 0x2b24421853315ce))) (q (q (w 0x157c5aa4b8f823e 0x10145c185971082 0x24b442187350dde 0x47c28f8533121a) (w 0xe1c1f14b9b8392 0x115c05a8b490802 0xe641c685670eee 0x186c2af8b551082)) (q (w 0x1b5c377860d0b9a 0x20f4486892d0ec2 0x47c0e485b1106a 0xe325c7cb9b171e) (w 0x2de642084f716f2 0xaf615e8abf1061 0x2d7656082e516b9 0x293c4248b8f0a75))))) (q (q (q (q (w 0xf342d5453b823e 0xf6c2728b5d0452 0x15542ad84eb0a0e 0x10f425283630722) (w 0x2de404b8037084a 0x7243088a4f0a76 0x243437e8839023e 0x25cc513892d0dde)) (q (w 0x147c4248b8f107e 0x10942e08b5087b7 0x153a5a8c0970a77 0x2d44420838d084a) (w 0xf6c2e6861b0abe 0x1d8441c81c907b2 0x2e3c49686ef121a 0x1bbc29d43db9092))) (q (q (w 0x1584420855f125a 0x24343b085cd0c36 0x158442080970392 0xf6c30685cd0c36) (w 0x24343b0811f0392 0x2d440e4453b9092 0x115c1c38b48971f 0x2d6a5d0c4e107c6)) (q (w 0x101c2d7878503ea 0x2d45d085af87f6 0xe641c685670eee 0x14ec4218b8f1082) (w 0x17342f3861b0abe 0x1bbc1ed860d0c2a 0x24b437e87610dae 0x16c441a883d121a)))) (q (q (q (w 0xf6e424811f0392 0x123424483930d95 0x1c2c2128473094a 0x16c42a084f10b8a) (w 0x6c35b453b89d6 0x10bc20083fd007e 0x1b543bb83e9084e 0x1bbc36b8399071a)) (q (w 0x2d425adc36b125a 0x14ec2e6861b0abe 0x141c2858b5b1082 0xb543778a2706d6) (w 0x24b44b9883f0ec2 0x20f428f8b9b121a 0x14ee0e48803106a 0x2e3a5a8c60d023d))) (q (q (w 0x2d442e6861b0abe 0x1bbc48687610a76 0x11ac05c4b5b925a 0x186c2af8a130b4a) (w 0xe342b088430ec2 0x186c5ad88410732 0x1d8436b8b510b9a 0xf6c29d890d125a)) (q (w 0x2df459b40b99092 0x2df441d43db888a 0x284e0e480b90a77 0x13dc2e582630579) (w 0x21042b08843169a 0x1794163861b1426 0xf6c30686150b9a 0x47c222848101b2)))))) (q (q (q (q (q (w 0x72405c883b1092 0x2dfa15ec90d0ec2 0x20fc5ba836b14fa 0x20fa1edc51f0a66) (w 0x1b341d2836b1712 0xffc5e6848d0d76 0xf6c42184051592 0x47c41a883d0a82)) (q (w 0x72405c883b1092 0x1b5c48687350dfa 0x20e44b98a27125a 0xd321edc51f057a) (w 0x18ec57f832309be 0xb8c41881c501ce 0xef410b86c10f4e 0x2b0424684890922))) (q (q (w 0xa6c239847906c6 0x171c16384250882 0x20d441e86110b8a 0x20ec424811f1006) (w 0xffe1b581c90172 0x157c2a1877907c5 0x17342f3861b1582 0xdac283850b07fe)) (q (w 0x14cc29c883f09ee 0xf6c4208b831086 0x21240e4811f0a3e 0x24343b087350d52) (w 0x289c49682d50dae 0xf6e15e883912e6 0xffe1b2836b1725 0x173430d856b175d)))) (q (q (q (w 0x2b245e6848d0c1a 0x47c41a883d080a 0x1d8437e80b91092 0x150449686d7121a) (w 0xaf441c83db07fe 0x1c3c5ae40b98392 0xfec0fa84e507c6 0x186c2af85a50b4e)) (q (w 0x210c30686150b9a 0x212408f83ff0172 0x24343b086fd0392 0xaf441c892d0dae) (w 0x158451c40b987b6 0x24343b08849023e 0x2e605c884107b6 0x16bc4248b7109c9))) (q (q (w 0x179c30d861f0abe 0x210c30686150b9a 0x1bf43b083db0172 0x212408f81c9121a) (w 0xaf60c28aae8173 0x2c121edc2c70c29 0x1cd427285970662 0x101448683ff8dfa)) (q (w 0x178c306851f149e 0x16be08f80b90392 0xcc4387c5830c4d 0x14cc5bc4a1396ba) (w 0x178c30685af1086 0x28e608f80b90392 0x15d431387791659 0x282451c883a8ef3))))) (q (q (q (q (w 0x284c48a84e50ef2 0x184452785af1086 0x47c0e480b90bc6 0x47e40f85c48173) (w 0x12940e4c3910ee1 0x16be4c4896508e6 0xfc4299850f1625 0x29223b8c3b10dce)) (q (w 0x1094258811d02da 0x1bf4495898908e6 0x5b603384e30e0e 0x7223bcc3790a2d) (w 0x138423984a507f6 0x24b437e82d50dde 0x72605c8837121a 0x207e03380871491))) (q (q (w 0xdd251cc42d0391 0x18e40fc86c706b6 0x129c0108047015a 0x259423a8473094a) (w 0x292627086fd1312 0x1f9c04380ff1385 0xfd403383631266 0x4c421287569387)) (q (w 0xe441da8777094a 0x1bf449589651386 0x2e441b84e30e0e 0x270e11682128eaf) (w 0x2cc253ec66907e9 0xe441da8a631542 0x13b42834aaf94fa 0x25c4582c365107e)))) (q (q (q (w 0x2c1423e4b2d87e2 0x298c582c4250eb2 0x210459bcb2d0722 0x24d44b98a27155e) (w 0x2d3642280b9106e 0x1e9c10887731369 0x13e41b185e10aba 0xfd4563897100ce)) (q (w 0x71c19289de8423 0xadc1a68267038a 0x2ddc3d38a43128a 0x1d64240883f01b2) (w 0xe441da84a5084a 0x1a14097812b0422 0xcdc19d88310fce 0x1acc495869b12ca))) (q (q (w 0x1d5c38386fd1066 0x200c41a883d09c6 0x178642280b9106e 0x210a3abc51f1699) (w 0x15542af85771522 0x84441f84f9077a 0x200c41a883d12e2 0x290c2db8abe8423)) (q (w 0xd9406c8b770a0e 0x1d6423e8481107e 0xe441da8a63084a 0x20cc19b88310422) (w 0x1394342838b0262 0x2cdc4208aaf1776 0x1d5c28f80b9106e 0x1bbc333890d0dfa))))))) (q (q (q (q (w 0x21144b98a27125a 0x1d5e0f086248423 0x1a1a4a2c5f30c21 0x1212128c2510cd6) (w 0x2122343c37b124a 0x16dc28342118422 0x20c42c78a63157e 0x2abc160839b0722)) (q (w 0x15844208b9d0aaa 0x185416385a51086 0x20dc3ac84f9107e 0x36423e83650172) (w 0x289c51984630902 0x1d8430d855f12e6 0x18342e68845121a 0x28f2108c8490422))) (q (q (w 0x16de1b1839b8bde 0x13e42aa857b0aea 0x12f41b1492592e2 0x12a434887c71487) (w 0x1a4649283910752 0x2cb41c88b050949 0x29741108bb6924b 0x99c0c2834d06a2)) (q (w 0x2d1c16087e71062 0x109421583bd0902 0x16e42dd836303ca 0x2dbc27683650a1a) (w 0x17342f782c7107e 0x147c30686150ef2 0x1a4442084fb124a 0x20dc4018835107a)))) (q (w 0x1aa410884a10172 0x289c49686ef121a 0x796422897305da 0x2ddc1c8807b07f1) (w 0x2dbc24289cf14c6 0x1d641bc8533084a 0x2118942 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(27,133606569500846),(28,101714490368134),(42,114363102093451),(66,13208990287230585815110),(67,113810124980367),(69,16645005501),(72,6420237140058287759494),(75,133606435078318),(76,8707921672962785788108),(92,11677712463),(121,11437373169657520209951),(123,13355960682153647882282),(137,100616991907901),(143,9003105606939157643476),(173,1094503917571096750),(182,4442347883569136461903706632798240),(205,1094504467595583690),(213,91819019944070),(214,94018043199622),(215,98416089710726),(216,124804368777350),(217,14905419600110310195234),(218,92918531571846),(219,95117554827398),(220,99515601338502),(224,194621209362531),(228,6419890326049582145618),(229,1324114368224616454),(235,819750800968704134),(236,1139539913509396685),(237,1035927981128999046),(238,4169450606599028277328),(242,75264561463530622320099419),(247,132505111175335),(252,262466865186225991416331452422),(258,2332724719933924086383570313297926),(259,1342130966025822218),(262,1062978718233223343),(264,41377130288879471954484860752227410011),(265,837765199746654346),(266,1053944578930204810),(281,129206173802669),(296,277328793864097631546246447120),(313,11289668611578937106450),(314,282280554095039643588122443794),(315,11289920815357093109778),(322,837769598330101906),(323,1089973376486105234),(329,16617053857906804222971012032785301525),(339,14020088508100523819057),(340,503677390357038353105453648501876542095449),(349,12416606363),(350,12550783009),(351,9187573052624995147950),(362,3514711),(372,833265998635532440),(373,396364600662482975),(374,3449203),(385,14631157855),(386,16979968090),(388,86441664338047417159204889),(390,132506721845329),(391,34760417766588171598618703),(407,3039326),(408,1139514621251878945),(430,7545947725658798511526516850327592),(431,14794739153262386675778),(436,423371354281492506),(438,132506990280785),(441,12027664488512367419398),(442,12027736546106405347334),(443,931043344219167655751412547668),(454,481936843282726991),(458,247605539200120032794440384522),(461,1139547611030405333),(464,12175256455500821782538),(465,12175328513094859710474),(466,6775141880085588885621298107613254),(493,16712007737),(511,8356979228115261837182263853039696),(538,12470404365078758055954),(539,76171477315286115515269330),(540,12470512453668838203410),(552,1085496717980836042),(575,968389381894381715),(607,1090000867968205002),(610,16913219740),(611,3023201),(628,1585333594656866329),(631,194620672491619),(632,194621209395299),(633,14362468447),(635,15705358563),(636,16242229475),(637,16242262243),(657,1657386792527913033),(662,13724936101522781667380),(663,13282196222757367775272),(664,13282196226605859799080),(669,1094503916497125466),(670,623996742093045890855978270924),(674,94904698711896048877920306),(679,126458267320526),(696,14610325769466728251436),(697,13429788193594314162220),(703,8670987641972487217325),(719,932340790109265950),(727,1022601344229719502698173882450),(729,193520355442719),(731,1139547611030405324),(746,76171514204273412220436692),(750,13724918087124272185396),(751,13724936103172250435636),(752,329432381613077724039401858954739835404320),(768,124523824041331083014701088),(775,1139547610493149365),(786,2028448957264014187371642338213922),(788,3539038),(789,14351864145614343323654),(790,235859270680608),(791,14499438098204019736582),(792,14647012050793696149510),(793,14315123789751604543522),(794,2312442300355490579888528234397714),(795,14942159955973048975366),(796,15089733908562725388294),(797,15089887040847405711394),(798,207266331394108),(799,4169432579003828797472),(800,1139506373840298011),(801,3547451),(802,783695061887729694),(806,3350799),(807,3481873),(809,3514649),(810,3547417),(813,3318043),(814,3416349),(815,3514653),(816,3383583),(818,2547999),(819,3514655),(820,113811131588641),(821,14499591230488700059682),(822,14647165183078376472610),(823,14794739135668052885538),(824,14499591248083033849922),(825,3187043),(826,139104933011640),(827,3186983),(830,68726725263420),(831,522480785271013458),(832,262473513392650549699564290058),(834,856740953314108936306192277530),(835,118211460325511),(836,3186995),(838,11326598117525976858630),(839,3350835),(842,3449143),(843,95665900724254),(845,3547447),(846,3383611),(847,3416379),(849,51683154083866),(851,711649014735487006),(854,3088705),(857,3547457),(858,3187015),(859,2028448957264014187361744988487686),(860,3219787),(861,14647165200672710262850),(862,3285329),(863,7933045803284232609881),(864,15052993570294320398402),(865,3318091),(868,3187019),(869,14942313105852063088706),(871,1035908187906162790),(872,1139539913509281994),(873,64986183027920525952475270),(874,826976288808761382545797021775),(875,3514703),(876,1089951383434608754),(877,3187027),(878,136905506611381),(880,1121529913986040021),(882,118208171548755),(883,1035945575999725770),(887,3514715),(888,12322934004626561294410),(891,72544035462844520277459032),(893,1080944184179867760),(897,1736907),(898,702641815480746012),(900,1116972981198831736),(903,1139544862318100653),(905,11677417502),(906,72544035462844519069499462),(907,8966180598543021719758),(910,7932883670400454828183),(911,616565171888905383121242538014),(913,4612172466017593278524),(914,3416427),(915,3481963),(916,1139544311555875029),(918,1042471552487252477534620516440),(919,14698266748),(921,1053922586415644778),(923,8486466158039661658246),(924,8966176068551625236614),(925,10551929453568162258970),(926,28412708595820633774088209),(927,3121523),(928,3416435),(929,3039601),(936,3357640720225304567830),(939,16617053857906804222948496783695994914),(940,127008023134415),(941,1121528814205984976),(942,9150548933140145455136),(943,9335137998015014060238),(945,86441664446133808216096785),(946,62871780481830026556358790),(947,113812742193233),(951,837771247731761298),(952,623997044103121842982836895951),(953,118211795427475),(954,10551947470165694996502),(955,190221619118106),(956,1044962122311327951),(957,232760233658150531925342208031),(961,1728715),(978,684627416971264024),(994,837771247530205330),(1010,810746350761476242),(1026,1288079525166702606),(1028,819735405792378934),(1030,837749804301860922),(1032,927821796849270862),(1035,981864992377716826),(1037,1441184320109936669),(1039,708164270802527116120000036890),(1041,132505111470256),(1043,9335169526511208890573),(1045,20106703344301110340738612848971055138),(1047,1135006073687965820),(1108,1117010367546572857),(1137,133605361377478),(1138,1504246261309063238),(1139,1504264403250921542),(1140,196819561537571),(1141,1139547611097555113),(1142,3383655),(1143,2629919),(1144,51681073430560),(1145,3247018814125625311254),(1146,86447346669393529881427990),(1147,932357836364718222),(1148,932357836364963985),(1149,3449209),(1150,1094503917638443206),(1151,188572553117728),(1152,3088737),(1153,299615645461918801333137440793),(1154,309521584070648513799190675530),(1155,8486484160886587252763),(1156,2892063),(1157,13023824671998182866958),(1158,3383390),(1159,193528073011232),(1160,544999332895195192),(1161,2028466290842674116885172300431366),(1162,2891870),(1163,51682952740896),(1164,1441288786331271200),(1165,1080950781651853342),(1166,3481959),(1167,1914086473058533414),(1168,544992735825428536),(1169,1117024664487215302),(1170,487341842902834687700838536808164980670555),(1171,132505379938511),(1172,116562259992721),(1173,3547423),(1174,3506270),(1175,113813010628679),(1176,1080949679992578107),(1177,86441664500191847218667534),(1178,6107627552),(1179,14631026783),(1180,51681073496096),(1181,1094477525801844870),(1182,1396182408629731366),(1183,1441220604195176496),(1184,8892366588004559020166),(1185,2028466291749516060052333485178886),(1186,136903493353653),(1187,139104596893867),(1188,2629947),(1189,4611951761595084128287),(1190,1139543212648366288),(1191,1139543212648317130),(1192,4612208487667115458592),(1193,37783212025550099502784541),(1194,3514721),(1195,2892097),(1196,176477925146656),(1197,3481935),(1198,157786227474464),(1199,75264524642054433837375520),(1200,119861130018911),(1201,623993417178057513059625566343),(1202,3383643),(1203,190771576307744),(1204,2842939),(1205,2580767),(1206,1134987379708313724),(1207,13872735236292984111137),(1208,1040449725382910154),(1209,3440734),(1210,11678244918),(1211,117661569892447),(1212,8671005660219488985293),(1213,3383607),(1214,4464634531777025081376),(1215,2629943),(1216,1414228693312036890),(1217,1292563883072208918),(1218,3449175),(1219,2810143),(1220,3383639),(1221,16980336852),(1222,1117010367546597430),(1223,96723253146693016312086558),(1224,3416445),(1225,14315123807345938333762),(1226,7933050325029493072014),(1227,76473561187213487377203288),(1228,11584825526706189361181),(1229,1139547611231699122),(1230,1094504467595583658),(1231,208923651973180),(1232,3383631),(1233,2892111),(1234,3416411),(1235,139104933011688),(1236,1139543210836205744),(1237,1414162721943052317),(1238,113261375897695),(1239,138548934582331),(1240,1089973374874959933),(1241,13208413754460270542886),(1242,95667310641286),(1243,14362591327),(1244,126454441230431),(1245,8633787858466026315806),(1246,8929278060856559296542),(1247,8929278060856559296607),(1248,711649014735487071),(1249,1067455377946534026),(1250,8486488679886492393677),(1251,423355959239426062),(1252,3481969),(1253,136353804566617),(1254,1135039063399211180),(1256,423370804324204573),(1257,563013729122713632),(1258,120410953375948),(1259,3039543),(1260,1445688469694595098),(1261,34758794281953104350126106),(1262,16616688732438838669006218255830958086),(1263,2028404384168011861222355525255174),(1264,9298275992726473170974),(1265,1117021357562339383),(1266,136349642858551),(1267,100067236061241),(1268,118211594076231),(1269,208923115102268),(1270,1711436585662636061),(1271,3121467),(1272,1715904447336824858),(1273,8966104026352293486731),(1274,1058466322848465038),(1275,8892393606303452627088),(1276,129207784038539),(1277,1441218404903419936),(1278,1139543212648317098),(1279,13825720415),(1280,129206240657503),(1281,86871619919896),(1282,100066162106422),(1283,13651108582383788974135),(1284,2072795),(1285,11678236767),(1286,128653464518751),(1287,11585073225236054728730),(1288,1950091627960090666),(1289,626472924513770006962043682849),(1290,132506722107441),(1291,16309305557),(1292,9298086821201158496334),(1293,1058466323049865370),(1294,1711436585461702716),(1295,14020966784797604536352),(1296,14430077078),(1297,1094495120404332698),(1298,13577366650333239574576),(1299,3449191),(1300,1040449725315760270),(1301,14020088512500852465771),(1302,118211594117267),(1303,1117025214578606288),(1304,968389382498336903),(1305,1135044011537268948),(1306,14430118038),(1307,968389382633021643),(1308,6419984903291225702487),(1309,16711614569),(1310,136905574187238),(1311,3468397758508832350239),(1312,133605831123122),(1313,16980213917),(1314,13825851487),(1315,133605361377430),(1316,144296673138196000615835450481984007585826),(1317,133605831172309),(1318,1058466322915647686),(1319,16712106153),(1320,120410617782426),(1321,10551929440923711389721),(1322,133056142303399),(1323,2842911),(1324,309513421755047010233657466894),(1325,4612231017210527285304),(1326,6308954144),(1327,9298244509318241714380),(1328,118211594150041),(1329,6107578442),(1330,72544183036799307769167946),(1331,1099011915513651410),(1332,232749654376493142173167042574),(1333,1441220603993653277),(1334,138554371817644),(1335,37782916783065481228140604),(1336,67962582286409492337299852447543574538),(1337,13356005721448725102666),(1338,1121528813870252208),(1339,123617277192007761833295906),(1340,1121529914053157077),(1341,1094501717474189519),(1342,936862535503953953),(1343,12765570287404728147999),(1344,3473502),(1345,104576031423285595509874717),(1346,1135039612953886928),(1347,2842718),(1348,42041886283447405597153564729530867799),(1349,86441664356061815668711446),(1350,1040449725517127830),(1351,1139539913509298381),(1353,1094492921112412250),(1354,1292563883072307222),(1355,783676368445112374),(1356,423370803921633306),(1357,1657386792527921231),(1358,134156726853715),(1359,12986931214640310984736),(1360,968369587530842145),(1361,4464634545523806421080),(1362,3468397745861227175958),(1363,3407966),(1364,51680804995104),(1365,3121246),(1366,68727262249054),(1368,9187239745015581425809),(1369,1855551773738893372),(1370,1121530463809020113),(1371,423355959239458838),(1372,72846488431799447536992288),(1373,968389382498762887),(1374,12507189738243388162054),(1375,423369154989801494),(1376,98967724851368),(1377,14430126215),(1378,11678236705),(1380,62128715923535),(1381,14026522712),(1382,95668115087377),(1383,134156727500883),(1384,423386749323591750),(1385,13208413754460270772294),(1386,136905573720243),(1387,136904701657257),(1388,1099011914909294775),(1389,1121523315976364201),(1390,1121529913046130869),(1391,119861130453138),(1392,8560329705974331457735),(1393,1044962122311319758),(1394,1040455772629418119),(1395,136905574195431),(1396,849296388080537470112052740178),(1397,8855491093359290466364),(1398,62870046267194771252543623),(1399,136905305669749),(1400,8080642287067997487238),(1401,11678122017),(1402,9298280541963685781712),(1403,1080959576470036587),(1404,7343049349592778218679346689310795),(1405,1094498968963268755),(1406,9298276039463033012434),(1407,67963555842068352477073370509482319890),(1408,8892398109351713554600),(1409,68727262134332),(1411,15680155844453767626766),(1412,8486466158589753516171),(1413,70730646931632093585334476),(1414,14020088509200169664563),(1415,8744319704671007342672),(1416,708166688654197874973787553818),(1417,1135039063265132746),(1418,76171182140359338062610634),(1419,5111766455643455185869535104852172),(1420,14430027799),(1421,103366625961301253300871193),(1422,1666466560019808338),(1423,13651712138410866925650),(1424,871585050115298285863272374352),(1425,2271899778577775247328590166507581),(1426,2271889873848535090615370251567138),(1427,914326391666892934),(1428,20771479616325677961960456857401491490),(1429,13577366650333239771216),(1430,7261635015195971207121345381752936),(1431,2068998919981883390543564107759622),(1432,14429634643),(1433,16711614581),(1434,16711065657),(1436,6937420966373282454330931436748870),(1437,2072733),(1438,7626953603621189809933618831360030),(1439,139099899150369),(1440,1135044011738677480),(1441,1736913),(1442,124829523484120598442532938),(1443,95668182868019),(1444,2312442308819152052944432278290450),(1445,1139506369343512603),(1447,118210788769875),(1449,139102516527132),(1450,856727958136946414661168513115),(1451,31243321877580584061201579937868077580969868541986),(1452,76472638732899167748939809),(1454,9187311810307475963937),(1455,175925887434777),(1456,229256563949676),(1457,8744815132516660748382),(1458,127008022642823),(1459,3468348191421851975702),(1460,226503153811488),(1461,846822018605690297845050703959),(1462,193524851785808),(1463,1089990971021230278),(1464,95665900724257),(1465,1711463524301963297),(1466,1094503916765806766),(1467,968369587665166474),(1469,63475173277808086433841299),(1470,1094503916765896878),(1471,1085496717980950733),(1472,72846377854950238275879057),(1473,13577366650333239771215),(1474,11806479223655571611689),(1475,13318999609771288756258),(1477,563001634427633696),(1478,7464553207068070204574869410676769),(1480,14020088512499107201081),(1482,63144820480378256494269469948987801634),(1483,13577366650333038248013),(1484,14429085719),(1487,1794205),(1489,14698266657),(1490,136904768422005),(1491,127008022716551),(1492,6308888608),(1493,62128715849760),(1495,3724368744495445259213762556098501381221564482),(1496,11585338992043653046298),(1498,8560329705972183711912),(1503,9187523510829667762350),(1504,114859759901093869917282336),(1505,9298280542513911357651),(1507,1085496718383489169),(1508,103367400751573946060759059),(1509,111829918476946138467065927),(1510,1585318751720087632),(1511,1135044011537342695),(1512,6308888607),(1514,139104127639764),(1515,1441220604195176480),(1516,500915584819737903048603529145222177587266),(1517,1441220604195110944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bf427281850e3d 0x7941fd8845121a 0x1bac24f42c19092 0x2dbc1b984550d6a) (w 0x141c0118365070e 0x20fc27686918a12 0x211441b851f0422 0x1e9c23484a10bf6)) (q (w 0x18342e68b728423 0xb0410888408dd7 0x1bac2708973144e 0x1bf427281931092) (w 0x24343b081e507f6 0x11845b742118172 0x1b42160c75906f2 0x1b465b7836307d6))) (q (q (w 0xe6c3088a4f1425 0xb0427c86d10bde 0x121438e851c8da3 0x1c761bc87790a6e) (w 0x1f9a348c4690d21 0x17342dd8185168e 0x13b4348851f0c1a 0x210427d871d107e)) (q (w 0x1e9c2fd88450da2 0x139410888370326 0x1bf451382ed09c2 0x7941fd890d12e6) (w 0x26d20f2c0b90942 0x242108c07f00f6 0xfe42ac8027010e 0x109421f84a50722)))) (q (q (q (w 0x1552048c47d090a 0x2594048c09107d6 0x2e441b84e50dfa 0x157c5b0469187f6) (w 0xfec27286910dfe 0x264c36483a28d23 0x65403087848da3 0x1f1c5ae80d302ae)) (q (w 0xc440a88611149e 0x186c31083630b9a 0x5460b9811d1092 0x165c2aa851f163d) (w 0x15d425f471f971a 0x54438f88431512 0xef41e083bf09ca 0x20d441e85410da2))) (q (q (w 0x11c1c88845085a 0x18ac077897482a3 0x11e453880ad0fce 0xfd453e836500ce) (w 0x20dc401883507e2 0x2cac42144bf8172 0x2efa38fc51f0a66 0x1c7e38f86151642)) (q (w 0x18ac28f83710a0d 0x16fc2e680b30c1a 0x177a1b8c4ed0b72 0xa3e2dc85bf051e) (w 0x2b9c4bac5ef06c5 0x2f644218417139f 0x1c7c424828f0a86 0x12fc1fd8371107e))))) (q (q (q (q (w 0x264c360835f0e96 0x54442084fb072e 0x20dc4018835107a 0x122424685fb0172) (w 0x24343b087350dfa 0xbb451382d50cce 0x28e424887a712e6 0x129425380470722)) (q (w 0x2114216892d0dde 0x9b40c2871282a3 0x1844590828f9062 0xdc62dc85bf0b9a) (w 0x2d74198857d0c4d 0x7940a88838872f 0x60c48584e482a3 0x8440b787850fce))) (q (q (w 0xfc41fc83fb00ce 0x36405c88370762 0xe9c4878b2c83cb 0x147c37e8a270326) (w 0x24344b987a706c6 0x210427d871d0ef2 0x111c21d848503ca 0x211441c875906f2)) (q (w 0x183225fc0b9106e 0x28243b887139682 0x1cec5d887e68e3b 0x12c45cf811d0f8e) (w 0x124458d47718762 0x263c34b899e8f8f 0x1bfc4c887070d66 0x11e4033892e9217)))) (q (q (q (w 0x109448580ed02c6 0xec45e088310ee2 0x24ac35980b9106e 0x1bf44c487070c86) (w 0x21245d186ff1322 0x54441d8845097e 0x1dc45d184e48ee3 0x20dc38e83fb1412)) (q (w 0x20ec25f84690172 0xb8c5df471d82a2 0x93431d47718c2a 0x1b0411085d71217) (w 0x158420585990c36 0x147c299884315d6 0x122424887a70ee2 0x200c41a883d091a))) (q (q (w 0x1bf439a871f0ec2 0x166238fc841121a 0x210c57585610692 0x1e9c3b8851f0a66) (w 0x1cd438f8a5d0326 0x28244248841121a 0x211425f871d09f6 0x12c225fc1511076)) (q (w 0x26d410984470616 0xc2e34383f5009e 0x2ad438ec46506c5 0x1c7e50483cf139a) (w 0x15542ae822d0616 0x297c57b47718762 0x28cc2e683610c36 0x243e42488410c1a)))))) (q (q (q (q (q (w 0x141c1d9836515e1 0x24be34384ed165a 0x24bc28f8a09121d 0x18e24e6c8451082) (w 0x16fc418803b04de 0x109407e8aa10d8e 0x8c23e848506e6 0x141c2848365070e)) (q (w 0x1b1e41c8803106a 0x21242dc8b591661 0x147c30686eb0b9a 0x13840c987a70d8e) (w 0x2972375c83909ca 0xfec4e64a719542 0x1d8451382ed0dd6 0x13b448689730dfa))) (q (q (w 0x20dc41c87711082 0x1bae422883b0172 0x2ad23b8c3b10dcd 0x1c7c3b849cd88ca) (w 0xec42aa855d045a 0x18645e5471f89f2 0x914334834f14ba 0x29942a3855f0b56)) (q (w 0xd941f883f70722 0x2124487851f0a0e 0x1aa427680b9106e 0xbb4513890d0ec2) (w 0x2104553872512e6 0xcc41a74619908a 0xffc31385930622 0x1862198c55f0d52)))) (q (q (q (w 0x243419846199412 0x11a438f86188663 0x20ec41f84f90dd6 0x16ea30cc0b9106e) (w 0x18542e68b21051e 0x11ac283851f0c1a 0xfec27284e106e2 0x1bf451382ed0c32)) (q (w 0x2104276890d12e6 0x13e437584690e3e 0x54441d84bf107e 0x54642280b9106e) (w 0x25c43438b2707ed 0x11c368428f86f2 0x1d64223828e86e3 0x18660b187e6897f))) (q (q (w 0x1212375c3b11625 0x1d641bc828f0182 0x20e44e58a38851f 0x20dc0a8828f0e3f) (w 0x1862487c8450172 0x186603380d902de 0x20e44e5842d1491 0x141448783fb0582)) (q (w 0x2e441b8803106a 0x211441d854102a2 0x212421f8bd4921f 0x18645b189b50902) (w 0x15542ae8a7d009e 0x2e441b868707ea 0x120435f8a7092e3 0xed425289b5084a))))) (q (q (q (q (w 0x20dc34389710722 0x24b437786670172 0xed4550848492e3 0x165c2af855507d6) (w 0x20dc4b883fb09ca 0x272449689550172 0x13e4290871f1502 0x211c421890f107e)) (q (w 0x243e41d884502a2 0xb0605c82c1106d 0x1cb637f872d0e01 0x1574027c04f07e9) (w 0x2a842f04971876a 0x26d421f84810d7e 0x15d41b1884912e2 0x211c3438a2f0aee))) (q (q (w 0x178627c80b9106e 0x242348c5cf0d21 0x259434888490aea 0xd8c0ca84e50dfa) (w 0xfec20d84170f0a 0x211c16084f90bc2 0x211441d80b9106e 0x54441d890f0e3e)) (q (w 0x2d8c2aa4091908a 0x20dc1d884bf09f2 0x111c0f242c18172 0x20dc1bc8759090a) (w 0x2c3c2aa41e58172 0x79441f84f90a42 0x21142e782c107f6 0x2e441b83b1108e)))) (q (q (q (w 0x5b2160c72f1086 0xfc41fa83650cd2 0x5b641c80b9106e 0x20dc1d889cb1596) (w 0xb040a884bf8172 0xc2a160c09102a2 0x2bcc272430b8762 0x255418583fb0836)) (q (w 0x21242e7861b0ed6 0x15742af85790aea 0x211c0f284f90aaa 0x2441d8884502a2) (w 0x12fc16080b9106e 0x20da048c1510122 0x1e9a0f2c0b9051e 0xb0624e848516ee))) (q (q (w 0x1a12185c3a908a1 0x212459e81951696 0x1de428f86030b9e 0x259447d80b9106e) (w 0x1bf4380892b0d36 0x211442384e10e0e 0x106c3c283fb1076 0x7940a883791246)) (q (w 0x2e441b809109f6 0x1e9c00386d283cb 0x114624e82c1090a 0x105c1b1843b0eb1) (w 0x11440f2828f1246 0xde43bc851d03e6 0x24427d8151108e 0x20ea0f2c0b9106e))))))) (q (q (q (q (q (q (w 0x20e40b684519472 0x19a41fb416d908a 0x1d84515872e897f 0x11444208843121a) (w 0x187c2d986968bc3 0x1cb430187551322 0x212452f85cf0a3e 0x5b41d385e11412)) (q (w 0x20e422880b9106e 0x173c30f416d908a 0x272c565816c88a3 0x2440a8884703ca) (w 0x79648084e282db 0x19c401186c506e5 0x103c20585d10a12 0x210c38a86f70a42))) (q (q (w 0x20fc05c8835107a 0x2bca2f0c973144e 0xe443f383f50102 0x28bc2af8547030a) (w 0x297427085e10d0b 0x1bf427680b9106e 0x20fc5538725121a 0x24922f0c469108e)) (q (w 0x2e441b88430a42 0x25cc513892d0dde 0x1a4641d8845107e 0x10942518b110901) (w 0x17f42af85b90a8e 0x1a443428925145e 0x20ec2f0849d0f4e 0x199c27680b9106e)))) (q (q (q (w 0xbb4513892d0dde 0x20fc553872512e6 0x24ba342c845108e 0xaa421285b90bfa) (w 0x20dc34284a10bc2 0xbb451384ed0172 0x2114423883f12e6 0x1e145308acc8553)) (q (w 0x210c2dc841b084a 0x1e9c36385210bfa 0xfec27084e5093a 0x2e441b84690552) (w 0x289c48686fd09da 0x211c41f897305da 0x8642a442a9908a 0x78c0d985650b32))) (q (q (w 0x174c30485090d96 0x1484207840b0ba2 0x20d441e88430dee 0x1d4c39a84ed1006) (w 0x1c944b98a27121a 0x12fa2b2c83f154e 0x1ada2e8c4e107f6 0x151c2a483bf0092)) (q (w 0x147c29385a50abe 0x141c2148431003e 0xd94286847308ee 0x13841fd85650ba2) (w 0xaa441c89cb14ba 0x20dc4018835107a 0x243437e84ed0172 0x25cc513892d05aa))))) (q (q (q (q (w 0x211c41f8aa70e4a 0x2440b688451082 0x924485404982a2 0x14a40e285088123) (w 0x5b6076816282a3 0xfd2154c03716a9 0x174610885658722 0x25c212844914c6)) (q (w 0x20dc024853b0bc3 0x104c3c283fb0172 0x14ee421891509c2 0x1a1604b844306c5) (w 0x842348c37d136a 0xea434883f70d0a 0x1a1627a815b12e2 0x141a35fc33f1589))) (q (q (w 0x19141fb858f06ca 0x13c41fd81850cd2 0x72421386cb0e16 0x15042d88835107a) (w 0x102c27180b9106e 0x25cc51384e1081e 0x20ec1d88a7c8d8f 0x212429d88390d8e)) (q (w 0x1e14342883f09c6 0x13841fd88430826 0x2e441b8049122a 0x29cc54e84a48a77) (w 0x1c843a7835c8d0b 0x166c0f582210c76 0x17721aec2990b2e 0x1a12363c6cb0e9a)))) (q (q (q (w 0x112441d82110aca 0x186c2e685c5088a 0x2a9c3b086ef0e4a 0xa3c27b890d125a) (w 0x21042b080b9106e 0x167c1fb46d39086 0x11cc23a836501da 0x186c14c86c708b2)) (q (w 0x2434496876105aa 0x20f435f883115d6 0x158405c8837106a 0x1b4c41c88431082) (w 0x104c205840f0f0a 0x245427184e107f6 0x1242d888490a76 0x293c1cb453b9086))) (q (q (w 0x178c48a84e30c22 0xfe40438640872f 0x259425284a70722 0x112454983790dfa) (w 0xd8a2cfc759084a 0xa3c3c2841914f6 0xa3c51e46d3832a 0x20dc48a84e107f6)) (q (w 0x211c29d85e30172 0x741ba471f8092 0x3b4175813102ca 0x18321bac92d0cce) (w 0x2041fb872d8a1e 0x19c436283750fce 0x72421284270b8a 0xfec2f18835107a)))))) (q (q (q (q (q (w 0x20c4282840f0816 0x138420987850d7e 0x20dc15e88331086 0xc1448a84e30172) (w 0xfdc1b28ad0857b 0x31c10880b9106e 0x13dc2e285c7084a 0xfec2098785057a)) (q (w 0x1c7c41c891509c2 0x211c29d85e3072e 0x210c02480b9106e 0x13841fd828e857b) (w 0xdd605c8837122a 0x20e404b84250391 0x11dc07587e6872f 0x18e4040c3650102))) (q (q (w 0xe441cf83f107ea 0x17343c286c10d0a 0xfec209840b081e 0x1bbc39284e10c36) (w 0x10bc37e876105aa 0x24344968aa7084e 0xe5c42085610392 0x210c4018835107a)) (q (w 0x20e405c88371092 0x14ee1d8815a872f 0x1b240e08af914c9 0x103c2ec89930ce6) (w 0x1c94270861b0816 0x243455386fd0ec2 0x20ec29d88410ac2 0x20f42828375072e)))) (q (q (q (w 0x16c405c8837106a 0x12415e88491086 0x17841a38aea872f 0x18241fd84130f0a) (w 0x243437e875309c2 0x148405c8837126a 0x1bda342c843107e 0x2df427b85c50b9a)) (q (w 0x2124342883b088a 0x1a161cb8049057a 0x6cc31082210b31 0x1b2c0f18b290d93) (w 0x13ac205840f0a12 0x289c2e284e10c12 0x1bf439a87530ec2 0x109421385cd0bb6))) (q (q (w 0x72437b890d12e6 0x14844018835107a 0xfc238fc843107e 0xb5427083fb16d6) (w 0xec4486892d0dfa 0x16c405c88371076 0x8840f3863a8e5f 0x103c36085990c12)) (q (w 0x176439a87530816 0x243457581dd0bb6 0x1cbc42085610dee 0x148434288390e3e) (w 0x20f44248397107e 0x210c0248803106a 0x259415441dd857a 0xea42aa42a98dfa))))) (q (q (q (q (w 0x25c425f8691006e 0xaa427184e107f6 0xaa605c883709ea 0xfc41fa80811285) (w 0x163c2a38391073e 0x19cc3a581c106ee 0x103c3c2899306be 0x13841fd84130816)) (q (w 0x1bf43a982d50e4a 0x24344968aa7084e 0x20f415488410392 0x210c2d88803106a) (w 0x2e441b85050c2e 0xaf41ba83051072 0x1822040c04903ba 0x1afc486875313ce))) (q (q (w 0x20fc290891509c6 0x20615e80811086 0xd7414c840b0d8d 0x1b4c27241c18c36) (w 0x298a0eec28f07f6 0x20ec04b82a9884a 0x56e0ad853b0722 0x243439a87610381)) (q (w 0x56c420856115d6 0x16c44018835107a 0x122424685051086 0x212448a81dd1072) (w 0x129a0adc0b9106e 0x116c36341c19662 0xed41fa42bd8532 0x1e1410889b5060b)))) (q (q (q (w 0xd761fd84130d0e 0x10f41afc5e50b89 0x188415e861a86eb 0x2bcc49485e0857b) (w 0x112421e835d09ca 0x20e45be883b012e 0x210c02480b9106e 0xe5e531883a86ef)) (q (w 0x11ac1f883910762 0x1c2c278850706ca 0x102c15e86cb0b1e 0x150441a883d07f6) (w 0x113a213c489091a 0x14ee25080970dc2 0xd8c1c884190dcd 0x25c212844314c6))) (q (q (w 0x20dc0ca87850a76 0x10645ba453b8172 0x17861d8821107ea 0x20ec2f0844b012d) (w 0x13940ca87850a76 0x25cc3b08a27084e 0x211c42185b1121a 0x11a405c8837107e)) (q (w 0x21240ad891506ee 0x19ba213c0490102 0x166c3a585250442 0xa6420585dd0b2e) (w 0x148c30d82bd08b6 0x243457587350ec2 0x20fc21388410ac2 0x20d441e884902b6)))))))) (q (q (q (q (q (q (q (w 0x210c02485b11006 0x167c0ee415b8102 0x1240ad80b9106e 0xacc07781ca83bb) (w 0x18ec33d828d056a 0x9341a686cb0d82 0x1a542cc84df0816 0xcc4354873507fe)) (q (w 0x20d441e890d12e6 0x183428f82c71006 0xb8c4188489091a 0x1e9c1728ac1042e) (w 0x20e452786110922 0x204421850503ba 0x211c024815b0bc6 0x211c0ad85e3147a))) (q (q (w 0x17f42cb415b8092 0x2aac486861b0e6a 0x2f443f341dd8ac2 0xa3c24283fb01f2) (w 0x272c24e87a706f2 0xcc605c88370bf6 0x56c247891506ed 0x58c34b43778102)) (q (w 0x142c1b98021003a 0x19c40d986c503c2 0x102c11085db0d96 0x165c2cc861b09be) (w 0x1cd43b08667144e 0x2434496897315d6 0x21241bb88410ac2 0x12644018835107a)))) (q (q (q (w 0x148405c8495091e 0x210c0408331107e 0xf041b8402182b6 0x1bbc2cb84a7094a) (w 0xdc6486892d0e6a 0xd8c1bbc3a911ed 0xd741b843ff8422 0x109422284491076)) (q (w 0x20d441e8541012e 0xd7629080b9106e 0xdca1b8ca61167d 0x150c38a85090046) (w 0x1b141b88425094a 0x13942cb85630ce2 0x20fc2908835107a 0x243439a86fd1086))) (q (q (w 0x25cc513892d0dde 0x71c03a43718172 0x20c401d850b02c6 0x3f45bb83650fce) (w 0x120423e8a6101b2 0x11242e884a4884f 0x1b043268427084a 0x137c209840b0f0a)) (q (w 0x20d441e837107f6 0xd744208521091e 0x210c24c8495107e 0x289c49686ef0cce) (w 0x272c24e87a712e6 0xcc405c88370bf6 0x56c0108a091076 0x1692010c0490102))))) (q (q (q (q (w 0x17043bc40818796 0x56e2998ae70eb2 0x156c20b86870ec9 0x112421e803706c6) (w 0x12941c88331812e 0x65427186fd12ca 0x10f422483ff0f0a 0x2df404b883b084a)) (q (w 0xdc6224848086bb 0xffe03d82111542 0xeac55083711369 0xd8c213c3ff07ea) (w 0x1a1c0ca83750f0a 0x243437e84e107f6 0x56c1ae84f714ba 0x2e441b80210092))) (q (q (w 0xafe29982be86bb 0x1bf41fb866909c5 0x2ba423985af06ca 0x2dd4212883b1072) (w 0x137e15f8979012e 0x263c23a80ed152d 0x20ec2f286b31312 0x1c1c37e8195084a)) (q (w 0x1e1404b8b7506c6 0xfec20d841709c2 0x20e405c883709be 0x179c0fa8b0089bf) (w 0x18542d285ad14be 0x47a291c53315ce 0x27142d98697133e 0x11042e2453b86c2)))) (q (q (q (w 0x17943738b090776 0x1d8429d856386c6 0x148c27b890d0dfa 0x212405c883709be) (w 0x84024835d1596 0x26d41da833086bb 0x249c04b84490d0e 0xe5a198c097087a)) (q (w 0x12042a18425088a 0xfd41b286190a0e 0x115c5a4439787e2 0x20ec4da84a5014e) (w 0xe5c1c883a70756 0xaf42af85a50a3e 0x20d441e84e50716 0x1bf434384690b62))) (q (q (w 0x1bbc333890d0ec2 0x20fc4b98a27125a 0x211c198884102b6 0xe5e1de80b9106e) (w 0xe5c0ca84270f09 0xe5e05c88370d0e 0xe5c1bac37506c5 0x56c19884f71092)) (q (w 0xe5e05c8837108e 0x13dc1cb841706e9 0x2e441b815b0662 0x2dc41a5415b908e) (w 0x1be416386b306a2 0xe4412284a50c22 0x10942d5883b0bca 0xdc5ba83630dce)))))) (q (q (q (q (q (w 0x20dc15f8979012e 0x71c31c42bf8172 0x44c34b8831025e 0x142c08f85cd0c3e) (w 0x1694217846b0a3e 0xe441e584a50952 0x271437386c11076 0x20d441e8361077a)) (q (w 0x20e4244848d1006 0x1bbc5138563107e 0x243449689730ec2 0x212415f852309ee) (w 0x2e441b884702b6 0x18cc059862a857f 0x92c15a803f00d6 0x3b439d81630646))) (q (q (w 0x263c1a68351042e 0x24ac34d88311582 0xb1c17182e50d66 0x13943088a4f0e0e) (w 0x1e141b181950bca 0xafc1fd841b082e 0x56c41c84910f4e 0x20d441e884906ba)) (q (w 0x2e441b80491006 0x16b20adc021108e 0x118404b42bf83ea 0xd7427b8a1686bb) (w 0x178c573841706c6 0x293c5098a5c86bb 0x189a1bac5e30c22 0x2b041cbc5ab045e)))) (q (q (q (w 0x171c1b1829b0b02 0x184419884f70e52 0xd742f18ae7149e 0x2b042c18396884f) (w 0x20e424887a705ca 0x293c1ae8375084e 0x211c0ad85e30c22 0x2e441b80210092)) (q (w 0x26d4014851c82b7 0xd8c21e809686bb 0xe5e076877486eb 0x1d64147843d124d) (w 0xec1de86b6851f 0x26d41b1801f01c6 0x31c21e82b3056a 0x171c2e2883104c6))) (q (q (w 0x18842e685ff0226 0x28bc2af86450c36 0x17ec4018835107a 0x2a9c4c889730d2a) (w 0x126424a83fb0d0e 0x1bf427b84e309ca 0x20dc1478331121a 0xf2c29e41138172)) (q (w 0xffc51783f5084f 0x44c0ca87850836 0x20dc198828f0bf6 0xfda089c8490172) (w 0xd8c348844306ba 0x25c27a830b12e2 0xcc601b828f945e 0x105c5ba81c91075))))) (q (q (q (q (w 0x20dc04b84250662 0x17ec4e588390172 0x72614e8284812f 0x297a198c63d12dd) (w 0x17342e2850f0102 0x6141fa86970662 0xd2a040c8490cd2 0x182434b851f142a)) (q (w 0x1acc3a989e7030a 0x109423986e91312 0x1afc25f83650102 0x20e405c883714ba) (w 0x212404b85fb1396 0xcc62138a2e8103 0x2e441b80810dce 0x272c56580970bf6))) (q (q (w 0x272c52e40818bf6 0x1240898080812f 0x207a040c15b0042 0x112441d80870c82) (w 0x24ac30c8487088a 0x14416084e30e0e 0x2e441b83f707e2 0x13dc39483628227)) (q (w 0x28bc01b82c18b02 0x2e441b811306f2 0x1d6427b40378bf6 0xd8c1ba843d0e52) (w 0x2e441b8037082e 0x44e2ba828e806f 0xde2fd8037012d 0xfdc108844908fd)))) (q (q (q (w 0xde41608a2e812f 0x25e20d8113012e 0x16ac51785eb1701 0x106c2c089970b4a) (w 0x63c5a941139396 0x1e1404b811306c6 0xdc0c981950f4e 0x20405c88370bf6)) (q (w 0x86024802102b6 0xe9c283851f14bd 0xde1fb83f506ca 0x1532024c37d07f1) (w 0x2f454640818406 0x10943ac4097818a 0x44e16a87448173 0x56e29b82e70c29))) (q (q (w 0xd42147c9810b91 0x1aa427386090b2a 0x25cc486895511f6 0x131c2ce42c1925a) (w 0xdd6216847486bb 0x25f21bec3b31369 0x25a417f43ff8b9e 0x1694311860c884f)) (q (w 0x11fe2f8861088d7 0x12fe1e6871d0c4d 0x2ca2263c64305fd 0x129a26fc5db0bb2) (w 0x13d44914523824e 0xb406081aa8a77 0x150e37284a68a7b 0x88c1e2845d0525))))))) (q (q (q (q (q (q (w 0xa4e0aa815303ce 0x111c24383ef0961 0x121e16d885e88bb 0x2f6a2b1c0f90f51) (w 0x12742b1459f92b2 0x15722b1c85f131a 0x12bc1fc45af89ea 0x1212257ca3106f6)) (q (w 0xec442945b386f6 0x4a409686388b83 0xb5c191834c8ba3 0xd3414a861e8bc3) (w 0x4bc31b46198646 0x10744d4463d8256 0x19161d488f88c83 0x2c008800f1011))) (q (q (w 0x19a61a088308c9b 0x1fa2342c08907f1 0x16c452a46918cd2 0x1afe0e685188d2f) (w 0xdb21ffc31907fd 0x23c1fb436d8abe 0x1b4e1e383ba8d8b 0x2c52370c1f303b5)) (q (w 0x2bea372c19b09ea 0x171a373c8091276 0x29ca37bc27b0bce 0x1544044715953a) (w 0x135c0b0471f817a 0x234505472f8246 0xfe402689c10eab 0x27fc4db809706f2)))) (q (q (q (w 0xdec3aa83f8809b 0x27c204bc9ff136e 0x1d562e4862104c6 0x1d962ad8b170abe) (w 0x282c0e182450485 0x23b44e4850d144a 0x285c3b08769137e 0x1d9450684f7143a)) (q (w 0x52c02987eb063e 0x26e44e0836507da 0x11f456188010f82 0x2e7c08e804d017a) (w 0xfec25884651412 0xd8c21d84810ff6 0x28dc4db89ff126e 0x26dc1b1843b13fe))) (q (q (w 0x27fc20c841b126e 0xfb60418a0a809b 0x106602689ff07ea 0x1fe1bd807f07ed) (w 0x1c6416386b314d5 0xde19880370c22 0x2e7c23287c10312 0x292c4df87731406)) (q (w 0x280427b83a706c6 0x282440083791372 0x13403f89c107ee 0x26dc4ff84190766) (w 0x6264ff83ed126e 0x27fc02683ed07ed 0xcc623e89b6809b 0x24da1f6ca2d1381))))) (q (q (q (q (w 0xc9c3e047659412 0x292c4df8b9f0e46 0xde44dc84f706c6 0x24dc1d38391136e) (w 0x1d94400856113fe 0x280450681890ff6 0x292c57e41898832 0x127448287fd088a)) (q (w 0x13220cc8010ffe 0x2f4258404d8312 0xdec49b89c10902 0x6264db89ff0662) (w 0x27b42e6891913c1 0x1c6438886b31322 0x280a388c801063e 0x3f44aa83fb09d2))) (q (q (w 0x1fec502876b150a 0x2784290895313da 0x141c28f87130ffe 0x6341b288010e22) (w 0x24dc4db8b9f0f82 0x26fc3fe804d0efe 0x13a62588936831b 0x1fac1b18a170319)) (q (w 0x1540a583cd0902 0x141427b893709d2 0x6244db89ff0662 0x1fec51e84188313) (w 0x1f044df80370a0a 0x20045cf8a1708ca 0xe4428284f7141a 0x280c0c883ef07d6)))) (q (q (q (w 0x27041d383630ee6 0xdec49b81890766 0x1dfc4ff89b70662 0x9b42dd4037809a) (w 0x6362ea8a328313 0x14842dc87430b2d 0x282a198c7ff13c2 0xeac1fa83eb8112)) (q (w 0xdec4e0894106c6 0xdc21d84470a0a 0xfbe4ff89b7126e 0xfc41d986871381) (w 0x249c4ff8937136e 0x10ec22389ff07de 0xfbe4db8937006e 0x24dc222843b0319))) (q (q (w 0x104c1988505136e 0x20042b0804d0efe 0x26fc1f787fb141a 0x26dc49b84450ffa) (w 0x25c201bc037084a 0xdec4e08363079e 0x28044ff8555136e 0x29341e78362809b)) (q (w 0x10ec27c8555009a 0x27fc4db8447088a 0x1d52026ca01126e 0x1fac27c855f063e) (w 0x14c0a5855d0ab6 0x2f41b189c108ca 0x47455d8481079a 0x2e7c3e08a010962)))))) (q (q (q (q (q (w 0xcc649b89ff136e 0x12c4198805507d9 0xdc500804d1576 0x24dc4ff89b71002) (w 0xfac4e040378a0a 0x1b32026c3f9012e 0x282401b40978cda 0x1d643fb4037926e)) (q (w 0xcc64db89ff006e 0xdc3fb83790099 0x26dc198844713fe 0xe9c1b14037926e) (w 0xcc421d8037009b 0xde4db89ff126e 0xcc623e853d0909 0x108201bc4d1006d))) (q (q (w 0x2fc0d743eb878e 0x12c42308b4287db 0x106614f828487df 0xfda274c5cb0b8a) (w 0x11142e5453d8da6 0x171414f85ca8bab 0xa142e546d3888a 0xda369c4450da6)) (q (w 0x7cc0eb47118682 0x1ec228bc5170a3a 0x62c1a747198326 0x33c08b418b862e) (w 0xc0e38883028e47 0x1d0e2ae89c30aa9 0x1d562678711106d 0xda3b2c3790a39)))) (q (q (q (w 0x5bc01b4087810e 0x21e043875482df 0x21c0a2845d09e5 0x5bc01b87550606) (w 0x45c21d80d6810f 0xb1c16787a514c2 0x35c0c789da81af 0x6c40dc86d30db2)) (q (w 0x35e404880d0e0a 0x1c4406b84af106d 0x47419d833f099e 0xc0c0b88147027e) (w 0x143206bc037010e 0x35c41c413f86ca 0x20e206bc4cd0e22 0xfd20b7c4cd0e22))) (q (q (w 0x2654258433b87de 0x40c4da83b3028e 0xdc06b816f106e 0x21c26783030e22) (w 0x5c407f883881af 0xdc04380d7028a 0x21e26683030e22 0x35e31383d30985)) (q (w 0xfd2081c26d0b79 0xf342114303946a 0x12be3a085bc88bb 0x59e01b8167010d) (w 0xdf2279c26d0565 0x20ec2408303088e 0x1c440b384cb0b66 0xc0e1bc848482cf))))) (q (q (q (q (w 0x59e38881671489 0xa6014802b0a39 0x21c01b816902cd 0xfec2b2403782de) (w 0x59e2998518810f 0x5a6132831d05f5 0x32e09280cb02a5 0x189a092c4ed0b75)) (q (w 0xa6c3f2857d065a 0x31c3088a4f0ede 0x5be2f185c70b8a 0x9962ab83cb0ab9) (w 0x11d218ec9ad0041 0x4843ed437d81da 0x155a1e5c8710ff6 0x3b453444758af2))) (q (q (w 0x1c1601b80208acb 0x18443b787118672 0x1d562e385c5018e 0x1da618c8a110c51) (w 0x1de6007800b0db1 0x44007800b1019 0x2c00786a68f0b 0xf3c2c447a58022)) (q (w 0x181a3d3c5a70b5a 0x13d428e47b183ca 0x207e27a85189007 0x155a2fac4650be9) (w 0x225a419c2090afa 0x169a41ec4070826 0xe641f1483f8aea 0xd9458386f487c7)))) (q (q (q (w 0x286444c46f5894a 0x210e2f186269083 0x215a423c8ff06e9 0x26444f5484989da) (w 0x161e1e9858691db 0x189a47bc5cd159d 0x2b0c08345878b0e 0x8b43d248f98902)) (q (w 0x24062bc855a91ff 0x1082482c20908e9 0x7d42d3442186c2 0x243e20284e49217) (w 0x245612e825f0f49 0x169a35ac6b50c65 0xcac31349198a66 0xefc3ab432b8be2))) (q (q (w 0x139428485470442 0x24743938351069a 0x2a0424d86b30dfa 0x63c52e8629121a) (w 0x26f416382e50f42 0x1fb43f186f70c22 0x1fe401b82890fea 0x1fdc27b860d0a3e)) (q (w 0x1284261845515ce 0x2cec3f987c1029e 0x157c1e985f11412 0x1832195c32b0aea) (w 0x188c48547578be2 0x188e29c8a4f0c2a 0x16ea15fc539057d 0x188c3d2432f865e))))))))) (q (q (q (q (q (q (q (q (w 0x26f4197432b8656 0x14643f487f704da 0x185427d81f105c2 0x1ff42e6853911d6) (w 0xdc19587eb0bc6 0x12445a442e1949e 0x9b41e280cd0716 0x5540a984e509c6)) (q (w 0x255417e85230196 0x1ac434e89650cba 0x49c1a686a90d56 0x2cec3f987c1062e) (w 0x1fa401b81931412 0xb1c17282dd0f42 0x17c430887f50fda 0xcac3f582e10f4a))) (q (q (w 0x3361cc84a88197 0x114c5b780090705 0x13d456c875485c3 0xa1400687428657) (w 0x1e940e7c1cf039a 0x17142e585e70e72 0x14dc28c432f89ea 0xea41e9819a8c47)) (q (w 0x157410787e68cbb 0x14d40e785189217 0x1b9411687390f4a 0x73e27a819b0aba) (w 0x1974372ca1706c5 0x12041c0465d89ea 0x2406380bf0cba 0x6ec19e82128e73)))) (q (q (q (w 0x19742a88716924b 0x1e9410487e6925f 0x17b41428925126f 0xeb41b184410b8a) (w 0x15c27a8739125e 0x242274307860e 0x112435347398702 0xeb439c492586fe)) (q (w 0x2904492892f86c6 0x13d402b83070b96 0xedc35343078cba 0x994372493b8896) (w 0x73a183c30709ea 0x10f439485c50bda 0x73e27a83611482 0x1b9627a83071215))) (q (q (w 0x24940e78bd515f9 0xc1c0cd84f506fe 0x1ce42bd8afc839f 0x285a39cc4f506c6) (w 0x1b940e7873909ea 0x1ce6183819b0cba 0x17142f685e912c5 0x1aea485c3610882)) (q (w 0x11cc366848b0926 0x1cd44d08989074a 0x27c3bf84090b2e 0x14fc57e81f7084a) (w 0xf5c1e7857b0ff6 0x242c1b183bd16fe 0xe0428f8029004a 0x1fb43f8897715c6))))) (q (q (q (q (w 0x1fbc1b285410fea 0x8b42af87ff0cba 0x13d4183855d0336 0x73a012c7390942) (w 0x1ce40128a2300a6 0x9627a83070aba 0x9940cd853711fd 0x24941b1892f15c6)) (q (w 0x179c2f2865d09ea 0xc41974029804a 0x8b43d285370a32 0xf2401284f50336) (w 0x179c2f2836304ca 0xa601484f5004a 0x27e2e382790ea9 0x2b5414241cf89ea))) (q (q (w 0x13d42e285c7018e 0xc1c13f8754860f 0x13d401485c7039e 0x251c4ce4025804a) (w 0x9e456d87a50afa 0x13d42f1816f0b8e 0x73e2f283628053 0xd8a012c6e50049)) (q (w 0xc1e29f827f8aee 0x9e42e38a410bce 0x82c0cd85170f4a 0x7cc0038057041e) (w 0x9447e84f50a3a 0x31c0ea86a68417 0x1bdc2e285c70426 0x75410942798bce)))) (q (q (q (w 0x171c063827b0d4e 0x17b4183427b8b8a 0x8b43d2827904f6 0x23f427a851d03e6) (w 0x84a183c20b004a 0x1812197c1d3066e 0x129437988fb05a2 0x24ec22487f312c2)) (q (w 0x1fa43f381d50d4e 0x17ac57e8425065e 0x9ec3ff85cd0bda 0x13d428e81bf04f2) (w 0x82c01288fd0a3e 0x24dc183819b0722 0x23f427a851d03e6 0x1d3c296419b804a))) (q (q (w 0xa42ba853e8417 0x9447e851d03e6 0xa627a819b0aae 0x6fc0e983390509) (w 0x162c1b18a410fce 0x9942ab80250a3a 0xa601484f50336 0x155c0148a1704fd)) (q (w 0x2902014c4f50336 0x11d413f87a504fa 0x9447e851d03e6 0xa427a819b0aae) (w 0xd8c2f2853a83a7 0x99401280c70b8a 0x74c01484f50336 0x945208362804b)))))) (q (q (q (q (q (w 0x9627a819b04ca 0xfd2014c3b107e9 0xb3c554419b8106 0x247c54041d38326) (w 0x12443de427989da 0x31c143427b891e 0xe8a143c29f0b86 0x3f43f84307812e)) (q (w 0x2fc1618418865f 0x290421e84810b8a 0xf5e01287fc8587 0xc22204c5390f4d) (w 0x6543bf417582ea 0x10144274309830a 0x34408d441990b6 0x846041821088eb))) (q (q (w 0x1f92245c4d714fd 0x136c1be44938022 0xdd6269837486fb 0x2a0a269c2091201) (w 0x135436a451989aa 0x14ee26e87628a5b 0x24ca29fc4cd1799 0x136c5e4457b89ae)) (q (w 0x5b626d816c8b2f 0x2d222e1c4d11259 0x140c36345eb86ae 0x19761aa86d08bdb) (w 0x1022187c4d5061d 0x140459444098376 0x167e265859e8d77 0x20aa26fc50109bd)))) (q (q (q (w 0x13743bd46c789fe 0x133626687c689bb 0x2b22366c4cf121d 0x13541c646d1899e) (w 0x1b5618b88f0871b 0x192e318864b00e9 0x1b9652085f90b8d 0x1bce00380090299)) (q (w 0x1bde47e84f515c1 0xcea39cc4ed0a11 0x144c37047638762 0x101c3ce40318062) (w 0x1484470477b913a 0x15c10947c7919a 0x14ba3f2c5570aaa 0x224353452f970e))) (q (q (w 0x9942c547e7811a 0xe0428e482b8aae 0x23fe1cc854c8703 0x1e820f2c1e50c11) (w 0x10b42dc432f865e 0x17d62fa870e8b73 0x2c00780110361 0x242e00881aa9203)) (q (w 0xe52231c4630bed 0x19bc35245f78436 0x636232818c8d4b 0x122487c5210c09) (w 0x11142e24049811a 0x24962228ac2923f 0x1b02497c99f0c21 0x17bc30849338122))))) (q (q (q (q (w 0x1cfe39f8450926f 0x187a49dcaab08a1 0x1d8447bc4a711ee 0x2506496890d0dde) (w 0x2d5a4a3c36b0fdd 0x943fc495386d6 0x9b415a40258ffa 0x14c02b8a2292b3)) (q (w 0x3c005873292c7 0x2c0d6496f8022 0x2c40849718022 0x1852408c011001e) (w 0x12fc2d549778a72 0x4843e949798b02 0x263e2998bb492fb 0x189a4bec13112f9))) (q (q (w 0x3743d7460b8c16 0x127452e47af81da 0x1f024cac0370f56 0x21424cbc1270262) (w 0x1ebe3d787a901be 0x3c008800b0d9d 0x1de600887788d9f 0xada4cec41b0b59)) (q (w 0x4840ba499f81da 0x26a61f6848082eb 0x26b6167817d0699 0x140c0f182950365) (w 0x3d407d81ac852b 0x40e2168102936b 0x2aa24dbc00d0509 0xb9c40849b985a2)))) (q (q (q (w 0x109c25449bd85ca 0x8d411880a0937f 0x27063598bda846b 0x29da4e1c2db16bd) (w 0x102c5cb49cb8646 0xa9e1538ba893b7 0x2a7a4f3c3b70ab9 0x75457249eb8932)) (q (w 0x27c600f81ca93db 0x5a24ffc0af04ed 0x19dc0e5416983fe 0x1c9c2a44a018c66) (w 0x1ec1d983f49407 0x282e096862a940b 0x188e27a81cd0c45 0x18422b8c66d0ae1))) (q (q (w 0x280c540466d85ca 0x131c3144a0d8ac2 0x27164e28362898f 0x284626881851271) (w 0x1fc23b4c0370ed1 0x2842509c3191422 0x1fc418c88a99152 0x15dc1d4855a942b)) (q (w 0xc6401b8b029433 0x284c16386110b9a 0xeb42ad4a13942a 0x14cc30a4a158aee) (w 0x284e50988669457 0x113e2e58a41089d 0x23da509c3411425 0x139247bc991134a))))))) (q (q (q (q (q (q (w 0x50450d4a2d8826 0x28d6074862a9463 0x1ada51bc1ff0485 0x117c05480190716) (w 0x139430f83c5007a 0x54c0b0815f09c6 0x199c4aa876102aa 0xbf4350869d0cbe)) (q (w 0x2a6268831f0242 0x54e268813116cd 0x22aa1e2c535107d 0x24ca22fca131676) (w 0x178c4544a398816 0x29160338a369153 0x129c21288a90b91 0x227c0988961150e))) (q (q (w 0x178c52748a98fe2 0xc5c50488a892c3 0x117c3e88a131156 0x11642ef445f90ce) (w 0x19de33b86329153 0x229a4bbc2e712ed 0x219c131826d08be 0x4844ec445f90a2)) (q (w 0x3a401e862a93b3 0x484545816101c6 0x199c0aa82230c66 0xb2417e86a10cbe) (w 0x21ec1a7834d059a 0x48442888131142 0x1fc459d87d113b2 0x2cec3e8403d806e)))) (q (q (q (w 0x219c22f803d062e 0x1fc40c28a131156 0x11741fa403d8682 0x14341c4853082ab) (w 0x4a450542238a12 0x28d222ec6330713 0x1264270445f81c6 0xf601e88388a63)) (q (w 0x1f462dd88a90b7d 0x18ec339874f09de 0x13d40b746738c66 0x13bc2e985ba82df) (w 0xa12277c70b0366 0x15d42d54813818e 0x22a63d787f090a3 0x82e31d845b0415))) (q (q (w 0xf24ecc13111ed 0xcea505c839067a 0x27e62ae89f900a6 0x2766098898113b1) (w 0x127a509c3990915 0x156a24fc6710dda 0xd8a376c2290462 0xd8a2c2c5ab0b0a)) (q (w 0x29262c28a35883a 0x189a52ac0610141 0x16fa52fc2a50542 0xf042b94a6589da) (w 0x29ae39082228783 0x20e2028c0510771 0x1fc60c287f10682 0x9da41cc2d10f91))))) (q (q (q (q (w 0x195c09d42778d1a 0x14e442d413b8c62 0xd5c23c464d8c9a 0x2cc13b468d86a6) (w 0x92c1a84277834e 0x1cea53bc2cd14e3 0xca253dc0ed152a 0x1a9614683298d4a)) (q (w 0x4ea53ec2c90c65 0x1e5a53fc07100e6 0x1e3641e878d080a 0x16b241ec5370a35) (w 0x2a0e20d853904be 0x121e4f284870f51 0x11a43d780e10f41 0x25c600789708f53))) (q (q (w 0x129a336c5f10cd9 0x24b455b86ef08da 0xb443c3446d94ba 0x147c18649e58f36) (w 0x10141ae86cc861b 0x1cae315872a86bb 0xd5c43e838d1105 0x1b04190863a9513)) (q (w 0x4c42364a8d869a 0x2a46131836888db 0x2a4e44781270f9d 0x1ffc3f482d11271) (w 0x227c07688529273 0x1cbe333872e913f 0x186c30f83c31645 0x2a5e1728900952b)))) (q (q (q (w 0x12a252ac25d14a9 0x2a9c5d489a5077e 0xa7e14f8492953b 0x212a52ac41b14a9) (w 0x14d42d64a9f8262 0x3c632880f09543 0x19462be83331085 0x272554c0d1022d)) (q (w 0x9b41b4409d80ba 0x18c432b8136955f 0x1b3442d4137816a 0x14c620085308c63) (w 0x8162548205094d 0x12a617285e70c21 0x195e168848f0c11 0x143255dc4670229))) (q (q (w 0x10431b4ac386d6 0x22542b08896958b 0x20e641c87de958f 0x2b2642782d11135) (w 0x1f3a565c0d30235 0x10b42df4acd831e 0x63c36a4acf84da 0x18603082368dab)) (q (w 0x1d6a11bc4290d6d 0xe7c25544298b02 0x8a44b84ad1825e 0x14643e541f783ee) (w 0x44227422990de 0x243c43a4ad58926 0x113a56cc86d10e2 0x15ec400444f8926)))))) (q (q (q (q (q (w 0x5ec5454adb90ee 0x23b647685aa95c3 0x1e82572c1930f71 0x113a574c1850326) (w 0x205a227c0111202 0x2bae008800f0016 0x2bc63d6849d1135 0x101c3cd849d0ef9)) (q (w 0x2bc627184e515e2 0x12763df849d11c1 0x6460c181910f41 0x6443bf817f0ef9) (w 0x227456386208323 0x1d0e1d887428efb 0x1f92563c4931335 0x261c3ba47e58aea))) (q (q (w 0x101448b4af386ea 0x2b6e56d88b895ef 0x2be643b81311171 0x248a57dc3cd0981) (w 0x2c485492386f2 0x1484490490b801e 0x28962098a249603 0x2c1654587750fa5)) (q (w 0x2c4a583c5611559 0x28744594b09875a 0x1eac2488866961f 0x2c464ca88748923) (w 0xa52047c08f0fcd 0xaac3d442958346 0xf8e26a83e28f53 0x2b823f3c4cb0a45)))) (q (q (q (w 0x135c5684ae189a2 0x27ae26789ea89af 0x14ba516c4cb1459 0x6fc2fa452f89fe) (w 0xe560d283948beb 0x15922fbc1a50bed 0x14042b844db89b6 0x13462688b668acb)) (q (w 0x2772054c17b0151 0x132c4234571834e 0x276626589d8908f 0x332267c4cf0a61) (w 0x97452440cd89aa 0x132e2658b028a63 0x8124eecb7f1611 0x13644a9420589aa))) (q (q (w 0x1366116897089ab 0x21ea4a3c9470fed 0x123c43349538d1a 0x22ae24788aa90cf) (w 0x2c620f2c1e510e9 0x8ec1fa4a4986ca 0x1aec30d423b8ab6 0x266618f89988c37)) (q (w 0x2b4646c848f1149 0x1fca433c86710e9 0x20aa581c99712fa 0x64c3d54b09835a) (w 0x1ee418c89c29627 0x824e1c8db10e2 0x1ec1824b15867a 0x279e10789e6860b))))) (q (q (q (q (w 0xcbe06c8ab7065d 0x1f0258bc43d0b91 0x1fba58cc18f030a 0x6143fb4b1b830a) (w 0x2c860c286a6963f 0x2b160d980191589 0xb5c16c821902c2 0x1b5450884c70cce)) (q (w 0x2c8e18b892d156e 0x103c22b828b1265 0xd3452e8a9d06d2 0x1b540938ba90fce) (w 0x1bbc48686a9062e 0xc641534933925a 0xa9e48687611716 0x702593c4bb0fbd))) (q (q (w 0x2adc06c892d0dde 0x69c0d485be8383 0x13e02b804e9653 0x29c2532c42d14c9) (w 0x209c1b14a7185b2 0x27f411585f4904f 0x27f437245f58fca 0x6c40d681b9035e)) (q (w 0x9d610c8274835f 0x82372c2d904a1 0x3142e547e58682 0x106c18240c38186) (w 0x2cb650b84c09657 0x281211bc431046d 0xc644ec4a058836 0x17a458b4b318d3e)))) (q (q (q (w 0x2c5e21e84808bd3 0xa0614084490b95 0x147259bc43b0a9d 0xb65b2837f005a) (w 0x28f23d4c7a91151 0x3fc1b8418d831a 0x6c40db8b0881ff 0x293c17485c69153)) (q (w 0x10f42a742e98c22 0x2c3e58788b09613 0x121259ec0371271 0x1fe2015c02b004e) (w 0x2cfe3f987ef071a 0x2d0601b8131094d 0x28725a3c06f0f39 0x25545784b498632))) (q (q (w 0x2bc601b8bdb0d62 0xd3412288ed0d55 0x2bc618c848715e2 0x2bea5a5c02b0705) (w 0xdc5b64b4d8842 0xdc0ca84e496a3 0x2d5609881c096a7 0x1e5a5abc3191679)) (q (w 0x1e5e18c8195143a 0x1e525acc1950f1d 0x6143f94b5b832a 0x2d7e0c287f896bb) (w 0x1e7a5b0c25b0639 0xbd450e479f82fa 0x1d842a580cd16c7 0x24b448687270dde)))))))) (q (q (q (q (q (q (w 0x152e01b85611502 0x2972587c319161d 0x284c3fd4b67806e 0x2a444a04a139166) (w 0xdc3f24941806e 0xdc58a8ac88fcb 0x2db618c894096d7 0x2b9a47bc98111ed)) (q (w 0x10941c649818bce 0x1dec5a9879c96e3 0x143c07a84e88ef7 0x2d025a9c47d0902) (w 0x2a1e01b8425150e 0x2bc45438b530a9d 0xc245a682ef16ae 0x9144e04a878fca))) (q (q (w 0xf4c5a085ab0df2 0x285c21284c1167e 0x2a1c57a84f70a9e 0x2d343f28309150a) (w 0x1e3c2038ba89383 0x1f9418489c1111e 0xdc010833d006e 0x2a1e01b8b8a9383)) (q (w 0x2d5c578c1311281 0x2dce18c8af516a7 0xf342608a7916a5 0x2a1a5a9c31916e6) (w 0xf341e985ab048a 0x2d4c27b8a170982 0x2dce01b8b1496a7 0xf341e98b610b55)))) (q (q (q (w 0x2dd627b8a170982 0x2d4e3f28b7316a5 0x297450889911721 0x2dd252ec037154e) (w 0x1fcc52e88b712be 0x27043f2831916a6 0x157c33e495f806e 0x17aa33ec0370b56)) (q (w 0x4cc2a384cf0ace 0x250459f872512aa 0x13ac3ff8aa7125a 0x130422a8a1714f2) (w 0x1fd42d8867d079a 0x96c01b87f90732 0x270418e87e508d2 0xc643f2895f1636))) (q (q (w 0x245456e8342863b 0xf4c2d58a2f04b6 0x13dc50b84c1079a 0x27041778185063a) (w 0x1e9a18ec7e512be 0x19f62998a790a62 0x1f944af831d16b9 0x13d41e98b2c863b)) (q (w 0x23b437f495f8e2e 0x101c2cf84e5048a 0xdc18c87ef0efe 0x1194321828e8b3f) (w 0x1884260876d08c2 0x23da147c55f07a6 0x2f6c35486ab0d3a 0x4c414785ab048a))))) (q (q (q (q (w 0xdc18c8b4d0b3e 0xdc58a8b568b3f 0x100430c85ec8dff 0x1acc4c8845b07fa) (w 0x2a9c26589351752 0x1e92476c0370c52 0x16b42d585390af2 0x1bfc2fd88ec91ef)) (q (w 0xc642d887ed0fde 0x2706230854e8dff 0x2d842d583cd0982 0x1bfc098828f0fca) (w 0xc744af87e50b3e 0x7844ef428f8632 0xd2c284836f044a 0x17f42ff84eb0a0e))) (q (q (w 0xfec1e684e10132 0x176c310855f145e 0x255451381350266 0x250426586b31322) (w 0x18a4553892d12e6 0x1fb43fa83190ffe 0x4ce01b87f70fc6 0x96c48a86dd0685)) (q (w 0x156c028824286df 0x14241e682090386 0x147c27585ab0f4a 0x293c3aa855f05ca) (w 0x173431086110c1a 0x25cc2658991144e 0x257c3fb833d154e 0xf3447b4051806e)))) (q (q (q (w 0xd0c23086dd0982 0x4cc1b780510a9e 0xc744af82ef15d2 0xa3c58d83090632) (w 0x14618c8af10fca 0xdc203895d0a75 0xa3e1ee848a8267 0x28444c882c7125d)) (q (w 0x208a18ec037154e 0xc7445b436f879a 0x1fcc5ae831914ba 0x2d02028c7e500a2) (w 0x2bea18ec131084e 0x28ba213caf514f2 0x2b6a2cfc3cd07a6 0x2ea449589a5051e))) (q (q (w 0x22e41778629154e 0x22740c280371002 0x14602887e51002 0x152a147c3190ef9) (w 0x1f6c3ec854b8732 0x1bfe5558b0e8dbb 0x1e345d4879716b5 0x1df601b8aa71322)) (q (w 0x15842128a6115c9 0x133c5ca478d871a 0x140440e88cf11a6 0x29844e147978c42) (w 0x158421287fb11b2 0xc643108797071a 0x2554098828f1512 0x24b45b686b31322)))))) (q (q (q (q (q (w 0xdc1778629154e 0x1bfe01b80510dfe 0x1e5e18f81271281 0x1b422a5c54b1425) (w 0x77601b840503ba 0x208e2428b4b02e1 0x1fec4e180f9032e 0x203c18348f785de)) (q (w 0x245626784de860f 0x23a448a492f9032 0xd54183892f0a42 0x4d42a78425094a) (w 0x15ac2b685db0a02 0x4c447b8b85006e 0x2504310861f023a 0x26444d286290d66))) (q (q (w 0x289c4968955154e 0x4d618c803712e6 0x1ef4183c0f91045 0x5cc0c9811d0ffe) (w 0x2a9c15389411662 0x4d446c80370632 0x150402884c512be 0x71415b41358dfe)) (q (w 0xd9c1d247bd85a6 0x1c5c0d988af0d86 0x100c2af856d0bb6 0x2e54310861f06b6) (w 0x1acc4c886d7170a 0x15043148aa7125a 0x223c40a88ad10fa 0x22dc45980370632)))) (q (q (q (w 0x4d609a80510dfe 0x16c4467878d11d9 0xdc55389910c42 0x5c403b873286b7) (w 0x64c3db80f916ca 0x6641ad8561054e 0x264418c862101fe 0x1fe2153c037154e)) (q (w 0x1b743be82a70a96 0x26944c8828f1512 0x2a9c3cb811d0262 0x4d42fd805116da) (w 0x187a147c95f006e 0x264409a831915de 0xdc028828f154e 0xa3e05f87c4826b))) (q (q (w 0xa9e331869f13b1 0xd6e306850f0b89 0x2d721b3c46508fa 0x255401086cd0682) (w 0x223c4af8b0f0ed6 0xdc09a80511166 0x100e01b8ba8874b 0x12141c1802b15d9)) (q (w 0x2d745ac871901f2 0xf341ea840302e6 0xe942a784610982 0x4d4459888f080a) (w 0x259c245413580a2 0x21821d2c037030a 0x1acc19f8351059e 0x1efc3ce8707049e))))) (q (q (q (q (w 0x5cc0cb819916a2 0x23541cc83a51002 0x65e45c889d080a 0x1efa0ccc0371689) (w 0x1dc0c9817101f2 0x66437e877b0d9a 0x2e9c4b6813d032e 0xe641d2880101fe)) (q (w 0x13144af840511aa 0x4d446d88b9113a 0x474183407780a2 0x5cc0c984a70f7e) (w 0xdc5538ba9134a 0x3e451f880081f3 0x22e42a78405084a 0x14409a88db113a))) (q (q (w 0x1e7a028c03700ee 0xab4286407782f2 0x223c20288b281f3 0xe3429187d881ff) (w 0xdc55389a5006e 0x1eb416d89d0826b 0x4f601b889b0f9e 0x1fe424080d91609)) (q (w 0x265c09a80cd084a 0x24b43338aa7134a 0x2c6c0e04135806e 0x5c601b89970fde) (w 0x5c409acb190269 0x130c54885e882e3 0x4cc3c78b610c82 0x1fcc0c7831712fa)))) (q (q (w 0xdc0b8888f0fa6 0x225a099c7e500a2 0x203c3e78b1b1266 0x4d401b889110f2) (w 0x223c5d588b2826b 0x1f940998b19026a 0x2fc2e54133806e 0x4ca09ac48109d2)) (w 0x142099c0511676 0x260c0af41719676 0x3d408a4193806e 0x197819e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(16,1425502),(18,1040418382992457758),(20,1058466322915647630),(21,14429577351),(22,127008761372807),(24,128106460790951),(27,95),(28,101714490368134),(30,117660227911766),(36,1040445326933483655),(38,120410752016587),(39,114363102224523),(40,9298253507720262565947),(42,114363102093451),(48,71333560125763489681875089),(59,85772107784223),(63,968388282986668167),(64,13355924648406880313355),(66,13208990287230585815110),(67,113808983597131),(69,16645005501),(71,932341339932188702),(72,15089945614031377539106),(75,12212194965348715659298),(76,8707921672962785788108),(78,62870046285209169762017416),(79,1121530463943147701),(84,309515235402071392051897032733),(92,127008023109715),(97,133605830647955),(101,9335174030106943537182),(102,1558304301049831450),(107,9335151499467107565724),(120,118477903405421912725274630),(121,11437373169657520209951),(123,13355960682153647882282),(124,108202661326179745518772275),(127,1080983771161509969),(129,111829918476942290041921591),(137,3039575),(143,9003105606939157643476),(146,13651113095330943262770),(153,8966171581996844302395),(154,8966135551550222188726),(155,1683603422718953213516427619811334),(157,1825580289944514897476308764278790),(158,74961001577310487155531808),(159,1612398074918617126),(168,13208413748962376736809),(169,3357667741823068790806),(170,1080977723579564174),(173,136904701190297),(179,1121528813870399654),(180,11585325462549315379253),(182,10551929453568162258958),(183,9335174031210683621558),(184,8966099522752934551611),(186,86441664356074460052430873),(196,13651113095330338922551),(197,1441184319573041169),(198,1135044011537334502),(200,86871620321313),(201,16926990787607296603275286),(203,7932820613957418115208),(205,936862535503962257),(213,91819019944070),(214,94018043199622),(215,74962367019223544285446278),(216,124804368777350),(217,14905419600110310195234),(218,92918531571846),(219,95117554827398),(220,99515601338502),(228,851282596369686674),(229,1324114368224616454),(231,136905641320652),(233,51680737886233),(235,819750800968704134),(236,1139539913509396685),(237,1035927981128999046),(238,563016481458970703),(242,614074478373506850685553410080),(247,132505111175335),(251,128105185681579),(252,262466865186225991416331452422),(258,7017998479299016757760075512365062),(259,1342130966025822218),(261,2515308503280075520234416035397666),(262,1062978718233223343),(264,113809252556943),(265,837765199746654346),(266,1053944578930204810),(273,891425031574052344718489354278),(276,856725236208822013031818412063),(281,129206173802669),(282,8744693534779314937998),(283,19109680895795185690677187267669344262),(285,71335294263840300300902575),(296,277328793864097631546246447120),(306,129207784546474),(313,11289668611578937106450),(314,2312442299146564760276648040136722),(315,282270278373146871828672757766),(316,4243233078744483151910),(317,136349643120727),(319,132507057873108),(320,1094498968694874259),(322,837769598330101906),(323,134704335896755),(327,102266997989527),(329,25942769221037435847080815516898551768567796441114),(330,1819518574713471015),(335,134702188298408),(339,86749393237969451354644511),(340,14160715850),(349,12416606363),(350,63140865398124028221031240494364557378),(351,1121528812326559913),(352,4464621024278556901408),(353,1094498968695120058),(362,3514711),(368,73148498570861901959028942),(372,9187577560622265974936),(373,396364600662482975),(374,3449203),(385,127008023109782),(386,1058460275534078091),(388,10604380193),(389,1085496717980852429),(390,132502963167313),(391,4243215057748501389391),(398,3357676749573891375135),(404,2515266397298923014271456770277404),(405,9187577560622870356153),(407,453133812519664054371885465624),(408,118210788909194),(413,986402131404865678),(429,9187577560622601748679),(430,508963937799503904),(431,1121529913046376658),(435,9187573050424830894290),(436,423371354281492506),(438,132502963200081),(439,16174915760),(440,133605092409491),(441,12027664488512367419398),(442,12618090910408166268950),(443,1058459725644046478),(446,12617969311018801094687),(448,8523413693231168536710),(452,117570471193471488694116358),(454,58829979664463),(458,30225285546889652440727562),(459,86441553801713007995387935),(461,1139547611030405333),(464,12175256455500821782538),(465,12175328513094859710474),(480,13429788193594314154028),(482,9335137998015349260457),(485,8855274911783164182555),(491,1058472916629209118),(493,16712007737),(497,12322906976431257542726),(501,114912791191696),(502,98416425255046),(503,120410550648986),(511,37783396492985339040170016),(513,655392),(516,9298280541963685331113),(524,1080977172481056822),(528,117112015798416),(531,76171514208777561670738138),(532,9335174030110903369933),(538,12470404365078758055954),(539,76171477315286115515269330),(540,12470512453668838203410),(551,8966099522201434030248),(552,1711436585998639164),(558,16616688732437931716369072554770653190),(559,117570471175457090184601610),(561,1135041812513841332),(565,1139547611097530576),(566,3468397761256201912351),(570,6789217058629136621704),(575,139104932528309),(579,136351656902713),(581,1558295503815794719),(584,963872585039945786),(585,98968060395688),(590,1135043455740772441),(591,2434136767347830231678982132613144),(596,136905506594969),(599,1878064824006098994),(607,139104060317884),(610,16913219740),(611,423371354281426970),(613,68727262109756),(614,1540278906819895321),(615,193522167308361),(616,360305564456271894),(617,1085496716369977517),(618,3813882065134531181969828853543102339344777250),(619,12765628834200420605963),(620,130304208887976),(621,26296202859679909463449614),(622,27506272499040244306853919),(623,2535600817311215543840439949131810),(628,8966135548799832473746),(631,549957784193497929607120731413282958934050),(632,194621209395299),(633,11437499272096421175334),(635,15705358563),(636,16242229475),(637,16242262243),(651,8523413684433464967302),(652,12765628834200219279389),(657,12765570287405265018909),(662,100949254004974105169363023),(663,297137347494716228791800496162),(664,132505379643537),(669,10551893412126692425745),(670,70730204160228680669446282),(671,193519885656144),(673,104580016212773578419691546),(674,94904698711896048877920306),(679,126458267320526),(689,9150404803113427607606),(690,277331515939561726010775109666),(696,2028404386284037923462673126735878),(697,13429788193594314162220),(701,10551947470165694996494),(703,8670987641972487217325),(706,1085484072388919469),(707,9335151511563211866284),(715,12618090908207934595091),(719,136355616964813),(727,1094503917571096746),(729,118211392749703),(731,1139547611030405324),(732,13651113095330339184727),(736,8670902071378999722038),(737,3506207),(744,123615100291544634567647238),(746,1094498968963571890),(750,13724918087124272185396),(751,13724936103172250435636),(752,1441220608355901472),(757,282280555275775397087943393298),(758,297140974714950986839901093940),(762,626472622208528154501192302766),(763,30225396254380090508771338),(768,124523824041331083014701088),(773,9335174027362258354361),(775,1139547610493149365),(780,1711543788650274848),(781,63140865388220204789723465664258441250),(785,9187573052624927580329),(786,2028448957264014187371642338213922),(788,3539038),(789,14351864145614343323654),(790,235859270680608),(791,14499438098204019736582),(792,12987588791862953426976),(793,14315123789751604543522),(794,2312442300355490579888528234397714),(795,14942159955973048975366),(796,15089733908562725388294),(797,15089887040847405711394),(798,122407096840658888262115334),(799,4169432579003828797472),(801,3547451),(802,1058459725644292241),(805,193138594659002634868287946758),(806,75264229273503114548084790),(807,3481873),(808,9335174031210683146397),(809,3514649),(810,3547417),(811,1693419987324821559),(813,3318043),(814,262473514573395310948597170186),(815,3514653),(816,3383583),(818,2547999),(819,3514655),(820,12215115830),(821,14499591230488700059682),(822,139104932503705),(823,14794739135668052885538),(824,14499591248083033849922),(825,4125806661722910743014263376384913609589063714),(826,139104933011640),(827,10884029392041627942946),(830,623997044398305785206686482577),(831,522480785271013458),(832,262473513392650549699564290058),(834,932356186829086859),(835,118211460325511),(836,3186995),(838,1540282755446235158),(839,3350835),(840,12214255646),(842,3449143),(843,124807925784691),(845,3547447),(846,3383611),(847,3416379),(849,51683154083866),(850,2515266397298923009767857142906908),(851,711649014735487006),(854,3088705),(857,3547457),(858,12064621012759039246370),(859,2028448957264014187361744988487686),(860,3219787),(861,2535581007851665260734022372622370),(862,3285329),(863,1044962122311000233),(864,15052993570294320398402),(866,936862535235526815),(867,2454431560583041301546289728946210),(868,549959450738272593770551726788949766897698),(869,14942313105852063088706),(870,193521630437408),(871,1035926881885814886),(872,7584022607),(873,73450582456316567458594962),(874,51681006321693),(875,3514703),(876,1089951383434608754),(877,3187027),(880,1049465169229701254),(882,2454448890835900699883448677187600),(883,601707171482019217629267410998),(885,9298240006267967594703),(886,129206173704365),(887,3514715),(888,12322934004626561294410),(889,837756402579759239),(890,60147527923586310206996494),(891,8966176093294126874830),(893,1080944184179867760),(897,1736907),(898,174),(900,1116972981198831736),(903,1139544862318100653),(904,187),(905,138555177189608),(906,896342341883292443312474710090),(907,8966180598543021719758),(910,2007244),(911,62871780391747587306209334),(913,6789122481387425939603),(914,3416427),(915,3481963),(916,1139544311555875029),(917,13466420430076284846086),(918,1121530463137849543),(919,15827716260403152658446),(921,1053922586415644778),(923,8486466158039661658246),(924,13208386729564038815782),(925,10551929453568162258970),(926,28412708595820633774088209),(927,1670904189352304700),(928,3416435),(929,71032730817082911062605962),(936,3357640720225304567830),(938,1121530463943147702),(939,139104932921525),(940,127008023134415),(941,1121528814205984976),(942,9150548933140145455136),(943,9335137998015014060238),(945,1058466322848104590),(946,1040455773166624934),(947,113812742193233),(948,68723436568618),(951,837771247731761298),(952,8671005662968670716111),(953,118211795427475),(954,10551947470165694996502),(955,190221619118106),(956,1089970077414260850),(961,1728715),(962,837768498281513018),(978,810742502202261534),(979,9298244509318241452204),(980,7896026205551489114135),(983,963870386016215063),(984,4464634535077439012896),(990,11437526317883373985814),(995,9298276032309361516649),(1000,921139219441970303187357696050),(1010,159),(1011,1558295504352665629),(1016,14362001441),(1025,1094503917571063974),(1026,1288079525166702606),(1028,819735405792378934),(1030,837749804301860922),(1032,927840490828922958),(1033,950361788171845811),(1035,981864992377716826),(1037,1441184320109936669),(1039,1094503917638443174),(1043,9335169526511208923344),(1045,9298240006267967209642),(1047,1135006073687965820),(1049,1139539913509036205),(1052,1116992773615460380),(1054,1121523314097201318),(1055,1139543212648366256),(1056,9298248997517256466510),(1057,1139547611231781052),(1059,4243161012903637942294),(1060,8486321992267675230262),(1064,1139543212648169648),(1075,1117010367815032890),(1103,8043744286519219970071),(1108,9298240006262598221958),(1109,1135024762164027481),(1137,133605361377478),(1138,1504246261309063238),(1139,1504264403250921542),(1141,1139547611097555113),(1143,2629919),(1144,51681073430560),(1145,3247018814125625311254),(1146,86447346669393529881427990),(1148,7933045807683017572498),(1149,3449209),(1150,1094503917638443206),(1151,13355924648408021327914),(1152,124806650757288),(1153,299615645461918801333137440793),(1154,1085496717980590253),(1155,8486484160886587252763),(1156,2892063),(1157,98967590600871),(1158,3383390),(1159,13872496542763753201720),(1160,544999332895195192),(1161,2028466290842674116885172300431366),(1163,51682952740896),(1164,1121528814205984944),(1165,1080950781651853342),(1166,3481959),(1167,1099011914909573335),(1168,544992735825428536),(1169,9150666051479267893455),(1170,133605361377415),(1171,132505379938511),(1172,116562259992721),(1173,3547423),(1174,3506270),(1176,1080949679992578107),(1177,2292159901633610199596233245589533),(1178,6107627552),(1179,139104932765880),(1180,74960116142570261306408990),(1181,563016481593081916),(1182,1396182408629731366),(1183,1441220604195176496),(1185,2028466291749516060052333485178886),(1186,136903493353653),(1187,8486430102296889712670),(1188,2629947),(1189,4611951761595084128287),(1190,1139543212648366288),(1191,1139543212648317130),(1192,4612208487667115458592),(1193,1540348726613663766),(1194,3514721),(1195,2892097),(1196,11437499272096421175318),(1197,3481935),(1199,9298253517067185242318),(1200,139104933011625),(1201,1094495120404078731),(1202,3383643),(1204,2842939),(1205,2580767),(1206,1134987379708313724),(1207,1053941280395296874),(1208,98967590625448),(1209,3440734),(1210,139104933028044),(1211,136905372278937),(1212,1139543210634739888),(1213,3383607),(1214,981870484633411611),(1215,2629943),(1216,1121529914053157045),(1218,3449175),(1219,2810143),(1220,3383639),(1221,16980336852),(1222,1117010367546597430),(1223,75264524642109965081100456),(1224,3416445),(1225,14315123807345938333762),(1226,837753101695270944),(1227,711654509138894875),(1228,11585118260681968443421),(1229,1139547611231699122),(1230,1085495067438088337),(1231,11437373169657520111647),(1232,3383631),(1233,2892111),(1234,3416411),(1235,139104933011688),(1236,968389380619190406),(1237,1414162721943052317),(1238,1441184869798633497),(1239,138548934582331),(1240,1089973374874959933),(1241,13208413754460270542886),(1242,968367938397724810),(1243,837769598330101899),(1244,544987235649716256),(1245,8633787858466026315806),(1246,9187406391946964574286),(1247,28413114401664562478006298),(1248,126458267345102),(1250,8486488679886760837327),(1251,423355959239426062),(1252,3481969),(1253,15089999657227509891106),(1254,1121528814272946385),(1255,1139547611097522380),(1257,563013729122713632),(1258,120410953375948),(1259,3039543),(1261,1657393389933232205),(1262,1135036313882026189),(1263,2028404384168011861222355525255174),(1264,9298275992726473170974),(1265,1117021357562339383),(1266,1116992772810154000),(1267,1058470171944280203),(1268,118211594076231),(1269,1585333594590093344),(1270,1040455772629491847),(1271,3121467),(1272,1324114368224616471),(1273,8966104026352293486731),(1274,1058466322848465038),(1275,8892393606303452627088),(1276,8670987648569691422859),(1277,1441218404903419936),(1278,1139543212648317098),(1279,11289920815357093109783),(1280,252569993078367505851036745734),(1281,1914089222441812010),(1282,1085487920612253835),(1283,13651108582383788974135),(1284,2072795),(1285,14362820694),(1286,4612194984015730294826),(1287,11585073225236054728730),(1288,4026990623),(1290,1085496717511073962),(1291,16309305557),(1292,1085496716705767594),(1293,1058466323049865370),(1294,1711436585461702716),(1295,14020966784797604536352),(1296,14430077078),(1297,1094495120404332698),(1298,13577366650333239312401),(1299,3449191),(1300,1040449725315760270),(1301,136905372786872),(1302,1585329197348552721),(1303,1117025214578606288),(1304,8670956118424497135763),(1305,1135044011537268948),(1306,132505379938449),(1307,792729752825872427),(1308,2292159898610926742703633380810786),(1309,16711614569),(1310,136905574187238),(1312,133605831123122),(1313,16980213917),(1314,792729752825061391),(1315,133605361377430),(1316,14428987415),(1317,133605831172309),(1318,1058466322915647686),(1320,120410617782426),(1321,10551929440923711389721),(1322,72845418363038630533013646),(1323,2842911),(1324,309513421755047010233657466894),(1325,4612231017210527285304),(1326,563016477901586463),(1327,139104060121269),(1328,118211594150041),(1329,6107578442),(1330,111829881547431942942285874),(1331,1099011915513651410),(1332,232749654376493142173167042574),(1333,1010267275345448851108805279782),(1334,138554371817644),(1335,37782916783065481228140604),(1336,1441218403963764753),(1337,13356005721448725102666),(1338,1121528813870252208),(1339,1441182120080048145),(1341,26296202859679909463449626),(1342,117269494108169190139822114),(1343,14955417426364607916704153666395979791),(1344,3473502),(1345,1121528812259319953),(1346,1135039612953886928),(1347,68723436552224),(1349,86441664356061815668711446),(1350,3568255358670103675185909465260822270727946269),(1351,1139539913509298381),(1353,8043708243427744768027),(1354,63140865388219903370051411937302478914),(1355,9187500967539139477657),(1356,423370803921633306),(1357,1657386792527921231),(1358,423388397919535130),(1359,6863008500583537827867),(1360,1085494517749383337),(1361,4464634545523806421080),(1362,3468397745861227175958),(1363,3407966),(1364,6789217058629136621718),(1366,68727262249054),(1367,4243174508307478405146),(1368,9187239745015581425809),(1369,1855551773738893372),(1370,1121530463809020113),(1371,423355959239458838),(1372,72846488431799447536992288),(1373,959354691829022856),(1374,12507189738243388162054),(1375,423369154989801494),(1376,98967724851368),(1377,13208332681419566997542),(1378,16616688715104353277841031299877453839),(1379,76473745663672969002844328),(1380,1117005969499996217),(1381,7859141725703172726920),(1382,113260167282721),(1383,111829881506892948957519927),(1384,1117024663345430617),(1385,13208413754460270772294),(1386,73450582451812417672675496),(1387,136904701657257),(1388,931005871798895159290219675704),(1389,708177872841491411418101317646),(1391,119861130453138),(1392,1288061931101593622),(1393,1044962122311319758),(1395,136905574195431),(1396,10604445729),(1397,981883686357368922),(1399,136905305669749),(1401,284753715345052498618726211606),(1403,508958440845598752),(1404,9298140900131283918875),(1406,9298276039463033012434),(1407,67963555842068352477073370509482319890),(1408,4464621029226762141752),(1409,981871590654828571),(1411,563013732679901278),(1412,1094501167718375630),(1413,70730646931632093585334476),(1414,14020088509200169664563),(1416,1116994972370288672),(1417,102264782405665),(1419,133605092925590),(1420,10604478497),(1421,113260301500449),(1422,1666466560019808338),(1423,126454441230369),(1424,711649014735487009),(1425,164713282846391456426037659677582652817426),(1426,2271889873848535090615370251567138),(1427,1139547059864403996),(1428,203417369329699),(1429,1085496716705276043),(1431,2068998919981883390543564107759622),(1433,16711614581),(1434,16711065657),(1435,1035948325248606414),(1436,6937420966373282454330931436748870),(1437,2072733),(1438,9150404802557564420126),(1440,1558295504352665631),(1441,1736913),(1443,9297807599670978142223),(1444,1711436585461702715),(1447,118210788769875),(1450,7932523340091818770463),(1451,74960116142587303669530654),(1454,119857371365409),(1455,128653464518689),(1457,114852565058373784709718043),(1458,127008022642823),(1459,720928),(1460,226503153811488),(1461,136353266909241),(1463,1089990971021230278),(1464,116005658124367),(1465,183),(1469,63475173277808086433841299),(1471,1085496717980950733),(1473,13577366650333239771215),(1482,63144820480378256494269469948987801634),(1484,14429085719),(1487,1794205),(1490,136904768422005),(1492,6308888608),(1495,3724368744495445259213762556098501381221564482),(1505,9298280542513911357651),(1507,1085496718383489169),(1511,1135044011537342695),(1515,1441220604195176480),(1517,1441220604195110944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c8c55b80af06d1 0x4f20ccc037062e 0x4f601b8a930a86 0x24e41a682db065d) (w 0x2a943e087ff062e 0x129c212848101b2 0x2a9c31489a50d66 0x70601b899708d2)) (q (w 0x13d41e987290985 0x2dcc42942db8e2e 0x1b3441387da860f 0x26944aa813d0a46) (w 0x130c1e68aa7125a 0xdc2a7842508c2 0x209c36688b2827b 0xb441a686b112aa))) (q (q (w 0x22dc3e98853062e 0xf3419f813d111e 0xb6c2a784610986 0x66209ec0510266) (w 0x22dc3e987f312fa 0x70443e88ad102a 0xdc5aa413d827a 0x1fbc20287fa8333)) (q (w 0xcbe16b86328383 0x2c6209ec1710279 0x4f609e81718fca 0x4f219fc0791641) (w 0xcaa09ec0511676 0x8cc19a432b8bc6 0xbbc06b87830542 0x2cec23086750bc6)))) (q (q (q (w 0x19d4099832b0a9e 0x11d2028c051027a 0x167a06bc2850ede 0x61c3e0413385b6) (w 0x1c5203bc0770f42 0x2c1c1c687250b9a 0x4f601b8399154e 0x21a20c3c4070e79)) (q (w 0x1b409b42338672 0xf9425280cd007e 0x139437e89a112ca 0x1b601b8399080e) (w 0x33209bc037030d 0x1bbc1fe85eb0256 0x2ea41c684950932 0x61e01b89350b86))) (q (q (w 0x1fac0c3842710e9 0x21ac2d884690682 0xd043f5418790de 0x1444328187030a) (w 0x1c1402882330672 0xbbe21289e8830f 0x1bd2195c4950bd5 0xdc2408485084a)) (q (w 0x65409b806c874b 0x13041b7825b0f12 0x219443788630732 0x13140a780511016) (w 0xce40c384f7142e 0x20ea036c0370042 0x14403688690672 0x4de19c802080db))))) (q (q (q (q (w 0x14720c3c1cd1079 0x21ba0eac37f03aa 0x21dc4388865027a 0xdc0368051026e) (w 0x20ec028823300db 0x2c4c4ca406d80da 0xf4c1e4820c826f 0x8363668870827b)) (q (w 0x1fac11c818506de 0xf241e983410ab6 0x1bf401b88650042 0x27042608051121a) (w 0x8ce01b806d12be 0x1304119813d0041 0xdc036895f1382 0x138c1fe832a80db))) (q (q (w 0x29843f5818509ca 0x1bbc26780cd016a 0x24b409b84250dfa 0x11a443a838d121a) (w 0xdc432886f10d6 0x1b345738870819b 0x1fac28c89650dfa 0x2dc42e241378682)) (q (w 0x8209ec86f09ee 0x21a43e5818f026e 0x4f459d80370bc6 0x1b42d880cd0bc6) (w 0x144437886510d2 0x12643598a8c8043 0x1c1c124824d092a 0x1484366835d03ca)))) (q (q (q (w 0x202c1de813310e2 0x21d4431886b10ca 0xb6c43687cb031e 0x33601b805100da) (w 0xb6c06689c10985 0x212c168802100da 0x1b2066c05110ea 0x2142066c0cd1676)) (q (w 0xd3411786b10c5a 0x210c52f8311066a 0x19d451e82c70aea 0xdc2f187cb031e) (w 0x84066816f1676 0x86388806d00a2 0x20c2028c339106d 0x6143ff406d8672))) (q (q (w 0x4ce0c287e8819b 0x2b1a09bc0370d45 0x2dcc010413d9202 0x153c4e082e08043) (w 0x210444d41e58042 0xbf44f78450845f 0x19c0e182428467 0xd440b182b7048a)) (q (w 0xdc359892b0d36 0xcae01b87b085b7 0x58a0afc03702bd 0xdc2394163806e) (w 0xd7601b84e6866b 0x5821eac03709c5 0xdc0b24161806e 0x109e01b84a682cb)))))) (q (q (q (q (q (w 0x1392239c0370949 0xdc2704475806e 0x11de01b8476894b 0x12aa23cc03708f1) (w 0xdc30044a7806e 0xf9601b83e48957 0xfa21f3c03707cd 0xdc4e343e9806e)) (q (w 0x130e01b8a688983 0x2962262c03714dd 0xdc52d44cf806e 0x138e01b8a8a89c3) (w 0x2afa272c0371205 0xdc48644e7806e 0x146601b89108a1b 0x25ca291c0370c51))) (q (q (w 0xdc5534543806e 0x15b601b892c8a97 0x2bfa2cfc0371501 0xdc54c45e9806e) (w 0x18a601b8b388c03 0x2eba316c037156d 0xdc48b4641806e 0x9e601b82788d47)) (q (w 0x74a33fc0370cfd 0xdc55141d3806e 0x1b7601b8aac8d87 0xda237ac0371275) (w 0xdc4df4369806e 0x5d601b81748dff 0x283238ac0371371 0xdc4784717806e)))) (q (q (q (w 0x11b601b846c8e33 0x131a39ec0371539 0xdc34644c7806e 0x1b5601b86d48d1b) (w 0x2c023b7c037155d 0xdc583477b806e 0x1e0e01b89208efb 0x25423c6c03712a5)) (q (w 0xdc57b478f806e 0xb0601b82c08f2f 0x24ca3cfc0371549 0x1cbc2b64037806e) (w 0x1eb616a84768e5f 0x1ea63d787a90fd1 0x47e08f85e715a9 0x1ebe2bc86ed0b55))) (q (q (w 0x1c123d8c2550e09 0x49c37f47b78472 0x1bfe4c38478824f 0x109a3e2c00d11f1) (w 0xeea411c663134a 0xfdc1fa83850f8a 0xeee1c88472870b 0x14ba3e2c06f02c5)) (q (w 0x89e2ce859b044e 0xec427d83310ec9 0x90c382433186f2 0xcc61d983308ecb) (w 0x11d2418ca4907cd 0x2e64253483b9212 0x1ff41a08844907b 0x125c24d86c09083))))) (q (q (q (q (w 0x23b65b9885c91d3 0x4840c588ef02c1 0x23de1d986d891e3 0x18441628337050d) (w 0xb161fe8474850f 0x58219bc3c7083d 0x36c31c48f98242 0x24262f78ae69207)) (q (w 0x29d2486c9a308e9 0x2462118c75b0462 0x7b429749118af2 0x434055815e8a5f) (w 0x61442040ab81b6 0x15b44aa84a481b7 0x24ac29144a5891e 0x22d248ac1651083))) (q (q (w 0x1d845ca49178262 0xc64291850d0d66 0x27603d809c9243 0xfe2496c9910a95) (w 0x10b4253453d8a7a 0x44e0898478925f 0x129a499c0cb0ffd 0x1cac2b9493994ae)) (q (w 0x1c4e2d887128ae7 0x25c2395c3c90771 0x2c2a49dc2e705ca 0x21442d58a750b02) (w 0x25042d0860a9283 0x254613688708c17 0x254e136813114f5 0x1c1215fc2bf0c29)))) (q (q (q (w 0x8042b9461584b6 0x2b9c2a745738406 0xb86170844c92bb 0x2ad2226c53315c5) (w 0x23ac27d495f8bde 0x23ae29c89a715ae 0x160c48c8255106d 0x2b9c2f888eb1022)) (q (w 0x1d6c2c083629023 0x1d6e4848811124e 0x1522408c50d16d1 0x1c941a6816105ea) (w 0x4c0c086a91256 0x1434291854b0f0a 0xce40338083011e 0x2c00780110486))) (q (q (w 0x184427682c71582 0x6ac4cd85ef0ef2 0x124c4b786cf06c6 0x2404008800f0016) (w 0x16042ba85a109b2 0x11ac29c855f0b06 0x1b140c080ca8357 0x16ec156836506a2)) (q (w 0x289c17685090a0e 0x193428685430d52 0x147c30885cd067a 0x124c4cd877909da) (w 0x27f400587331582 0x3c00889711202 0x204217ac58d0a72 0x4c17a82c7032a))))))) (q (q (q (q (q (q (w 0x2c3678ac104b6 0x11ac29c8011001e 0x1ec40d585ab048a 0x16aa0d5c1ab0b56) (w 0x10b421342f58f62 0xe1403384c0884f 0x3643f280cb00ee 0x2cec23089410902)) (q (w 0x184416e81bf1412 0x16041b185a10be2 0x11ac0d5866d0aea 0x2824305868714be) (w 0x6ac2f886110542 0x10b423c407788d6 0x1de3ad80768357 0xd3416ec50d0d51))) (q (q (w 0x106c1888309070b 0x24dc493446b80ee 0x11ae03b846b058e 0x11ac25f895f124d) (w 0x15d425f407780ee 0x124e3f2807688d7 0xf1e2aa83c70131 0x20da028c05110c9)) (q (w 0x223225fc493067a 0xd9406c84710906 0x147c163850709ce 0x150c513860d0c22) (w 0x16ec2df85cd084a 0x150c176889304da 0x124c3ad84bf109e 0x146249889900a2)))) (q (q (q (w 0xa12238c3fb0805 0x26f4063870f065a 0xba42e285c70cda 0x124c25f86750bc6) (w 0x2264276805085d3 0x224c2a084f705d2 0x1caa028c75b0926 0x15d42aa80571412)) (q (w 0x14444a82e993fa 0x2cec566432d8926 0x210c1638311069a 0x15d419684f90cea) (w 0x14343548051112a 0x167a028c75b0926 0xb5423c432d9392 0x124e257854a8907))) (q (q (w 0x12be0d281a90a99 0x129c0b283e108f1 0xf8620d85aa82cb 0x11e603e80330145) (w 0x296031841d0149 0x167a01ec7110079 0x143455944bf8e4e 0xfd22e3c5610b43)) (q (w 0x11d2305c929009a 0x2bc31a46c58826 0xd3415982b7051a 0x93412486b30d36) (w 0x18d2367c8110a46 0x10141ae470f851a 0x6fc2f885868e57 0x1d6e1278a248e67))))) (q (q (q (q (w 0x88a3bcc1eb1649 0x1b5c2b64837855a 0x10b41cc84a6911b 0x23ae429884f10b2) (w 0x1ada49bc92d0c41 0x122c05884570086 0x64377873d0fce 0x18b42b6866702c2)) (q (w 0x100c5b3838b0242 0x6410089de8d6f 0x18b40b082ff0082 0x152c34f856d0cce) (w 0x122424686c08fcf 0x14b6446852c9283 0xdac3d6c7ad0ad9 0x88414b89de92bf))) (q (q (w 0x2ac08681e9002e 0x5e0b1810f06a2 0x1b72055c319126d 0x92c197410d8b9e) (w 0x43e1a7834d048e 0x206a0f4c9430669 0x5c1a6429782f2 0x40408286fa802f)) (q (w 0x41625f854c8203 0x21c2197c2d110e9 0x171a25fc8b30262 0x9b430045c78632) (w 0x24de4b589988dbb 0x250e4ac897f17ad 0xd541ac85471105 0x23240e388ec92cf)))) (q (q (q (w 0x246189809091db 0x21cc16887151422 0x1b041a087fd0672 0x209446088870816) (w 0x125424c885d01b6 0x1dcc381496f91ba 0x1c0e1fa804f0db2 0x15c419d89170c01)) (q (w 0x1b6401d805700a6 0x7fc38189290ee6 0x91412487bb0486 0x2304443863f09ca) (w 0xce4439808301b6 0x148416883410ffa 0x141447681c311ba 0x15e19e885d038a))) (q (q (w 0xb4406d896f0581 0xcf402b885d11ba 0x3ec27287ba80af 0x36c03f85b307f6) (w 0x4741d9833a8e07 0x64e3cf8193116a 0x117c31983131421 0x1dcc36c803b0326)) (q (w 0x209446088871252 0xcf442e808301b6 0xd043fe833910e6 0x1b6648e859e8327) (w 0x23b61fb83651366 0x15c27287bb0326 0x18fc12682490106 0x36c19e885d05a2)))))) (q (q (q (q (q (w 0x23b20c9c8dd0a42 0x20c02b819307f6 0x2374168870311ba 0x129a02bc33d10ba) (w 0x22d437c81310172 0x154c06c83b105b6 0x28a418184fb0722 0xb4402b88c91246)) (q (w 0x217404180db11ba 0x1ff419c8873067a 0x129a02bc58d0682 0x198c3ac89a5084a) (w 0x36445a87750262 0x28a418183910662 0xce4439808301b6 0x63205cc3410ffa))) (q (q (w 0x20f20c9c9290736 0x237a198c7750262 0x23441b1839b0b8e 0xcc445a8029074e) (w 0x163406d8a3d0b9a 0x269449583f50722 0x2e40c9854b0a46 0x21cc041858d00ae)) (q (w 0x15e1a087fd0672 0x13c11685510429 0xde437080b98486 0xfd41fb85ad0b56) (w 0x235c20d825b00fe 0x20c19e833900ae 0x12ec5a488de80af 0x22d43ee802911a2)))) (q (q (q (w 0x1ff439d83970242 0x36c19e834110ba 0x66423688a68053 0x22d43f287fd01b6) (w 0x26c418c88df0976 0x1fe06d871910e6 0x138c0c9c4b50fb9 0xe5c0768929116a)) (q (w 0x15c04188a70052 0x21743f287fd01b6 0xc4c0d94029867a 0xa4366889880af) (w 0x148c37e87611256 0x21143cc80db0a1a 0xa6439807f049e 0xfd41fb80310171))) (q (q (w 0x96c041899d07c2 0x1c1403fc41b067a 0x58205cc02911ae 0xb3418a821588ba) (w 0x1c6449580e90592 0x8b629184c11022 0x16cc19d844711ed 0x229c45a811d0902)) (q (w 0x364076857b02c2 0x36c29184c11256 0x18ca198c7e50ffa 0x57422f82fd0626) (w 0x139c1c48a7c874f 0x190c2b883a70c5a 0xc5438c43a78a46 0x1aa453b83a7048e))))) (q (q (q (q (w 0xcc4034806b0a1a 0x36c41288c1110e 0x582198c7e50ffa 0x130449580e90712) (w 0x91c18986330a46 0x23044438351069a 0x29dc3f287fd104a 0x91c10a43e181b6)) (q (w 0x1304116892b01d2 0x230444382c90a46 0x1f943fe80db104a 0x217406d8a7707c2) (w 0xcc403382dd067a 0x21cc382833d10ba 0x157205cc0b90f32 0x2f5a10ac3b5041e))) (q (q (w 0x28544ea42dd85ba 0x1cc1d343318902 0x8b418a82cd00e2 0x1434354834f06a2) (w 0x4840c988b4845b 0x120445341938262 0x64c0af873b01b2 0x2174291892b08c2)) (q (w 0x64e06d87e50ffa 0x1ff4116824506dd 0x230441280db0fca 0xbc41a640db910e) (w 0xdbe0f081e70566 0x217406d819306c5 0x2e444c8845067a 0xa6439802911ae)))) (q (q (q (w 0x81a05cc3b113f1 0x1bfc0b640db8d06 0x2e0c400419381da 0x81e3fc87ef0ff6) (w 0x22c20d5c36b0355 0x21042bd4125824a 0x11765b9885e87c3 0x212a104c2090e09)) (q (w 0x24dc27144e596e6 0xbf45868b408aa3 0x198c34f89a51322 0xfda2b8c57b0262) (w 0x123c1ea45c78106 0x1a0e29c85ac8c7f 0x1712370c4bb1631 0x7644ee45c58bc6))) (q (q (w 0x1a060d2868083b3 0x23c237cc0c70901 0x13fc3bc46ff82f2 0x8de1ab82368e07) (w 0xda2b9c1a50ae5 0x1aa41a74037831e 0x1be20c7c1630cc2 0x123c19546f9817e)) (q (w 0x1de61e988428657 0x18fa3ccc2d10fd1 0x1f761a687bb92ae 0x17223fecb471001) (w 0x17941ad428f851e 0xc64153880486b7 0x16ac0fb85a4854f 0x7de1328577078e)))))))) (q (q (q (q (q (q (q (w 0x1fbc447813110c9 0x20964db8212878f 0xa0e22482830b95 0x20f60c184070805) (w 0x212a42ec7990ffd 0xb4446c432f865e 0xb445eb487390b6 0x1c6244cc8b7110f)) (q (w 0x3d406448a7849e 0x1f2c1938876916b 0xefc32e48c9935e 0x155426c855c8cbb) (w 0xc6413688de89b3 0x7f2468c2ff0602 0x1fda46bc1cd04b2 0x1c1246ec85701da))) (q (q (w 0x1f9457448339066 0xede1db89f291bf 0x1a0a476c40510e1 0x179c04f468384b2) (w 0x18641128632813f 0xd3c1a681e70c42 0x23c610c86808bcf 0x23de17e82fb008a)) (q (w 0x282a149c38b0525 0x1e9248bc48f124a 0xa1a12bc25304ae 0xb8c24284810a26) (w 0xd043fd40fd81fa 0x21644fd88d2850f 0x464151811485c7 0x48c4cb87ca8547)))) (q (q (q (w 0x57a289c97d10d2 0xc5c3e748239046 0x24de54f88529247 0xf1209ec9610279) (w 0x5e43ed496184b2 0xf0c2a341798ff6 0x78c284496f877e 0xf3c53a41ed83da)) (q (w 0xaec30845099232 0xfbc2f284410b92 0x30a15dc3b1124e 0x26a452040c389ea) (w 0x2dfc0fb43ef887a 0x21bc276886c83ef 0x2126424885892e7 0x1c124bec48f0d45))) (q (q (w 0x1b5c1f442418482 0x260e044870487d3 0x1a124cac0830e09 0x11ac4a64997876a) (w 0x1d8c5cf86f29333 0x268609884a68de7 0x22b446085b91141 0x1fe22dcc50309fa)) (q (w 0x22863fb87f314ca 0x1c12460c6850e09 0x13c2ad4215842a 0x2f450d49a3876a) (w 0x13c02c40bd8182 0x1ec02a83ab00be 0x100c2c980aa80b3 0x17fc265405f950e))))) (q (q (q (q (w 0x64a4d4c38516ce 0x186a4d7c36500ce 0x1f9a16bc2d705b2 0xabc30dc855109a) (w 0x92c14581a5015e 0xe1426383690c5a 0x1722145c319150e 0x2572045c1c90116)) (q (w 0x291c0b58a51039e 0x24040b3416b888a 0xa3c30841c99216 0xd8c21e85e50902) (w 0x16ac11d8212839f 0x28641d485770f5e 0x14e415f4213882e 0x14e6396847c857f))) (q (q (w 0xd8a147c28f0c25 0x143c09a436786ce 0x143c141472d88fa 0x2aa396c47d0e5a) (w 0x1ac1c447af8ac2 0x15223f3c16302be 0xa2485c1a50352 0x2e43a140298672)) (q (w 0x18b405884a68e87 0x129e2b686ef0256 0x12c41c8890d07c9 0x47441d816087cb) (w 0xbcc15a43e587ca 0x148c34d80dd0c5a 0xa60148844921b 0x592422c4050805)))) (q (q (q (w 0x23a20b2c42f01ca 0xb441c2442f9206 0xa6431248e99396 0x1814110838b092a) (w 0x150c47d834d0f06 0x2d9a312c50d0d52 0x10340d986cb092a 0x178453882470822)) (q (w 0x2142208c50d0d52 0x2341fc446b88d6 0x139a046c3b106f6 0xdee316838505e6) (w 0x240e23284610b91 0x2a1a1f1c88d07c5 0xbfa446c24f0302 0x20c43e249b18d02))) (q (q (w 0x96c4ce47c580de 0x200e40180289063 0x2aa3bcc7790051 0x1754014499d8abe) (w 0x1e1c037884e8bab 0x1e6c037889a936f 0x26f638d82229373 0xbf22e5c5cb0051)) (q (w 0xa218dc31b04d2 0x5e438c437186e2 0x2c324dfc8711262 0x14341b481370ec2) (w 0x8c44c081c89387 0x95e0c282569303 0x1faa4a2c2e51289 0x16724e3c801127e)))))) (q (q (q (q (q (w 0x8942b2432d865a 0x59609581649393 0x27464388ad310d9 0x79c13682c911ed) (w 0x276627a809e93ab 0xa2222c4450051 0x1724014427d84fa 0x13d627a80288b93)) (q (w 0x114a27dc5b109f5 0x178c01444538b62 0x10f621e80288bc7 0xa2220c4410051) (w 0x112c01444438886 0x112622480288897 0xa22f2c5e50051 0x16c427c49dd9446))) (q (q (w 0x277e2d88a3289f3 0xa24f4ca4b0051 0x10dc01449ef95fa 0x27ce2d88b6e886f) (w 0xa2394c7290051 0x290401448fd91fa 0x27ee2d88bce93f3 0xa2471c8e30051)) (q (w 0x1d5401446d38da6 0x1b9e37380288eab 0xa24cdc99b0051 0x249401446f78dee) (w 0x247e48f8028924b 0xa2421c8430051 0x13a401442c38586 0x258e4b1802889d3)))) (q (q (q (w 0xa2506ca470051 0x5bc01446758cea 0x16be2d7802882df 0xa2311c6230051) (w 0xa040144a1394ce 0x17d62d885f48503 0xa20d7c1af0051 0x4d401440218042)) (q (w 0x19463288028826b 0x8ba0c6c5b10319 0x16c45e1422f8b62 0x113e2278028942f) (w 0xa2170c5b105c1 0x1714014411f823e 0x269e4d380288b8b 0xa2231c5b108c5))) (q (q (w 0x19f4014481f903e 0xd6e1ad80288cfb 0xa21afc35f0051 0x27c014413d827a) (w 0x23462d888d0813f 0xa248bc9170051 0xaec01443b7876e 0xa0e14180288577)) (q (w 0xa2153c2a70051 0x5ac01440c38186 0x22e045802882d7 0x16e21b3c3670051) (w 0xa3c01445b18b62 0xfbe1f78028851f 0xa22dccb170051 0x1cb40144a199612))))) (q (q (q (q (w 0x240e48180288e5b 0xa20e7c1cf0051 0x12a401449819302 0xa64ec80288953) (w 0xc5417c8219069d 0xb3416482af0c66 0x21c217cc6430d66 0x13b447f49d99262)) (q (w 0x288e167838491ff 0x2896354897b12b1 0x280e2cf84ed1405 0x1872519c48f116d) (w 0x9e44364a3f8632 0x148439c4a4190de 0x1d9e0338766948f 0x219251cc40f1471))) (q (q (w 0x139a524c8710f2e 0x74428d4a4b84da 0x1e5c42d41d186fe 0xdd44c2854286ff) (w 0x2616021892e8a37 0x1e7a099c6690265 0x19a609987e90f52 0x212c09982dd10c1)) (q (w 0x11ae188846a85bb 0x293e35589910c39 0x14252bc3fb0949 0x2cec0b84a5987b2) (w 0x296e3f2830882e3 0x297e4cf84f30fd5 0x1f3c43283170709 0x1c8441b87d094c3)))) (q (q (q (w 0xb34337863b0e96 0x255423a466f8592 0x1ab41a6474b8d62 0x100a356c2d10c0a) (w 0x160c2d583fb02e2 0xb1c33a45838f62 0x45c01c8aba906f 0x27c4159403988ce)) (q (w 0xf843f449f1856a 0x4a533c84b10a6 0x2cec58c40138306 0x29a6247877a8307) (w 0x1b4c2ea80bf1419 0x27a452883628bab 0x249437346d3888a 0x1b4e36985d50296))) (q (q (w 0x51c1fd84d10fd1 0x2f408e88090e3e 0x4cc3ac84f71436 0x36449286d3088a) (w 0x13d42a746e7941a 0x1c7e22286e70da6 0x29be33189910c3d 0x1fa442d816b0ac5)) (q (w 0x24ac4aa84e30d9a 0x187c3c7876d0ed6 0x213c50680d90266 0x2e7c3e4831f0dce) (w 0x2d9a0b5ca0910c2 0x98c05487e90ac6 0x5ac2e685c9051e 0x213440388551096))))))) (q (q (q (q (q (q (w 0x143c50684450266 0x28244308b9f0f92 0x1c7c47186d309ee 0x4cc201406d80da) (w 0x261c0b040a9880a 0x18e436d80710c52 0x3ac36089930ba2 0x4cc31f416b81ca)) (q (w 0xd8a18fc06d007a 0x12ce27a8b7f0966 0x1734301851f0ded 0x23ec19a84251426) (w 0xc7c37e87011312 0x13d4226885f131a 0xc7e1ec806d007a 0x25f44f583fd02d5))) (q (q (w 0x201c42a885f131a 0xf42508133109a 0x5ae2b6895500da 0xd7c2f284eb0109) (w 0x289c22a844102d6 0x26dc1f340858a86 0x16941ec83fb083a 0x15dc27585070a3e)) (q (w 0x289c042836316fe 0x215c2b685430dae 0x212c054885b063e 0x216c0998796810b) (w 0x214036803d08de 0x2448285168153 0x27e450984e9053e 0x2a45bf83630882)))) (q (q (q (w 0x13d440188fd03e6 0x2141b2836b10ae 0x213a042c06d007a 0x1e12054c13306fe) (w 0x275c567416b85ca 0x123448941f389e6 0xc7e1768542853f 0x72219ac9a50a95)) (q (w 0x9545158ae7054a 0xb441a6425584b2 0x148c359834a86ff 0xf9e4968a1c8697) (w 0x280a20ec7bb06fd 0x14a430245178ac2 0x158e4ab83508a53 0x1696168848f0581))) (q (q (w 0x166a314ca390805 0xfca2cdc413049e 0x24e21f9c07b1252 0x15b2369c7750262) (w 0xe4436944838906 0x1b6e45588e08da7 0x9c01784ad07f1 0x2b7c5b980c10212)) (q (w 0x8441fb402f8182 0x10f423d80c11252 0x1e7c4064211805e 0x22440b80130672) (w 0x1c1406080d9011e 0x23e01780fb0422 0x4c3cf87111019 0xfe41da86a7102e))))) (q (q (q (q (w 0x30406c80fb011e 0x23e108802f08f6 0xfec10881910805 0x23c083802f0d0e) (w 0x1c12047c0c116e6 0x11844f94107932e 0xbc23d808f0423 0x6b40d8855c811f)) (q (w 0x27d41d88027020e 0xbc23d80c1011e 0x1a9c5908162811f 0x30406c8067004e) (w 0x11ec2b6866707f2 0xbc23d88c1005e 0xed619c8862820f 0x14f2083c4ad020d))) (q (q (w 0x11ec06086a7004e 0x9e047802f020e 0x1094239839107f1 0x15b437787f308f6) (w 0x9c4c1802f020e 0xbc23d8210804f 0xfec23a4211820e 0x130437e806707ee)) (q (w 0x11ec01380d90a1a 0xeac1b14475805e 0x84421e830907e6 0x84623a802f08f6) (w 0x4e00980fb0321 0x4c26080670a79 0x41c23d80c101b2 0xbc1088027011e)))) (q (q (q (w 0x1c14041853c8027 0x23c08382110026 0x4e3f2802f08f6 0x3442fc80d70b91) (w 0x9e0ab84670222 0x1b6a017c4530041 0x23e30286090b9e 0x2a12068c30b03ed)) (q (w 0x2af421c40d7879a 0x257c2418457016a 0x18b401f807306d6 0x3b43c640b58982) (w 0x4c181410790f6 0xdb44b341118eb2 0x152c36b872511ca 0x15041aa83530ada))) (q (q (w 0x15b403783e88323 0xd541a983410fda 0x1c140c8825b0f16 0xd043f6419190f2) (w 0x1cec179834c83ef 0x2222108c0f3030a 0x84416382d11456 0x1ba4359892b0d36)) (q (w 0x1fb4108c0ed0d1a 0xc0e38888630fca 0x644181811110f5 0x24ac27183b48323) (w 0xc0e076868d0dd2 0xc5c12382c91361 0x1aa40c58a77052e 0x23e433186610d3e)))))) (q (q (q (q (q (w 0x5dc19c88630242 0xe001887f00de 0x10ec2e685cf1425 0x147c13f888b0d5a) (w 0x16b42d588511112 0x5de0c8888314ea 0x10ec24080d909a1 0xc5c0bb83fb146a)) (q (w 0x218c090825b02f6 0x21f20bbc7cd0672 0x218c0908177026e 0xc3c583570672) (w 0xc0c43d81910f9a 0xc72001c7cd02f6 0x21f418c826503fe 0x13d416185d506c6))) (q (q (w 0x5de19c886306ae 0xc645eb89d517b5 0x1d1c35986430317 0xd640bb826d0b7e) (w 0x218c155835710fe 0x5de0c888830672 0xd441bf824508d5 0x2cec445427f85a2)) (q (w 0x281a001c00302ee 0x218c0bbc35706b2 0x221c53a88888607 0x12cc4f4888b146a) (w 0xe5c43e830309ea 0x1e2c12d833910c6 0x1bc359892b0e82 0x1a340c986e90dc6)))) (q (q (q (w 0x614001887b01da 0x644441835706a6 0x444108887a8007 0xe1da800310f2) (w 0x1be1ab83551341 0x13d45bf871d123d 0xe00188348323 0x1fb40c9c3411069)) (q (w 0x1bcc39b40038006 0x2e7c3e642118762 0x1acc037829710fa 0x1fb42b685230dde) (w 0xc0e19c88630682 0x5da18ec06f03ed 0xdb64318177863e 0x1842181c3031069))) (q (q (w 0xce441a43ab8bca 0x289c51d8506876b 0xd4c16888890a86 0xb1c001888106b2) (w 0x6143f640038606 0x1540bd84708607 0x2f45cf814d0f9a 0x5642228a0d1436)) (q (w 0x21f419a806e80ab 0xce44318055029b 0x1bbc0374055906a 0x218c2ea814c80df) (w 0xaac02a84f7076a 0x120a02ac83503ee 0x21ec0c987ed01da 0x1561ab835300aa))))) (q (q (q (q (w 0x1540a6c3b506d9 0x41e08381f680ab 0x163c4d380ab1115 0x141c47288890a3e) (w 0x167c513895b15a6 0xd641aa83530a86 0x22040bb805510f2 0xce44318003110a)) (q (w 0x112c50d4055906a 0x12ec3e640c38186 0xb441a087ed052e 0x164c2014177906a) (w 0xd0418883030e32 0x157c0bb88891086 0x167c359872712ce 0x20d41da88630a46))) (q (q (w 0x1fb20bbc003110a 0xd042b6886300de 0x1754083406f8672 0x1bbc16a831d10fa) (w 0xce443184f50ada 0xaac41a8055029a 0x5dc037887c80ab 0x167c3938a731116)) (q (w 0xd540a680551106 0x20d4001888506b2 0x13d419c85d48007 0xc19e884c80ab) (w 0x11041af4003906a 0x41e221835e80df 0x536038812f02c1 0x5de2498b3509cd)))) (q (q (q (w 0xd320c9ca350b55 0x20420fbc15f11de 0x16fa0c0c24f0302 0xd8a177c50705de) (w 0xec44ee43038e52 0x6542b186c4863b 0xc1a48628866b 0xde4175803c8693)) (q (w 0x13d4016435386ca 0x11241f7843686ab 0xd8a1abc4f5001a 0x83c38243598b72) (w 0xd7e27a835904ca 0x8fc0eb81bb1049 0x1cb42e5881f04fa 0x6b422482830502))) (q (q (w 0xd64132835506be 0x7459741bb89ea 0x120c246803f0256 0x10b428d84c10c5a) (w 0xe1c30141d78006 0x182132c5270a0e 0x2b0c40c40618666 0xd7213ec1a30352)) (q (w 0x10844ef4281891e 0xad4332815e8507 0xd5622b84728667 0xe121aecb7310b5) (w 0x2b1447c435f93b2 0x199c134821903ce 0xda4263835f137e 0x22fc410856d0c5a))))))))) (q (q (q (q (q (q (q (q (w 0x27643ed88710ff6 0x18b21b6c00302f2 0xabc1b4437981da 0x2764438862d06be) (w 0x474382833d10b6 0x5040bc87fb0292 0x4042404145828a 0x5263f287fa8203)) (q (w 0x17221afc17f0ff5 0x294450680bf0e3a 0xf2a05fc44b028a 0x3b43fd862d173e) (w 0x2fc45287e50ff6 0x6143fd40bf90b6 0x2fc1dac7e5070f 0x1a8a05fc71116e6))) (q (q (w 0x15421efc7ad07be 0x98c5cf87db02f2 0x282446d41798ff6 0xd043fd80ed02f2) (w 0x2dcc382885b10e2 0x341f68481114a 0x18da004c0c70012 0x3cc15c8295038e)) (q (w 0xdb2063c00301da 0x45c3dc41798796 0x139c0b9835f058e 0xcea131c7fb0982) (w 0xd7e0a28067095a 0x2fc438826d04c5 0x216c076835f0176 0x3041a087fb067a)))) (q (q (q (w 0x1c1419c8447114a 0x1d8c4d78a4c8177 0x98e34f854a8183 0xae400d81850981) (w 0x18cc1c485430d2a 0x22fc41082cd0592 0x292c00188710ff6 0x286c467820104da)) (q (w 0x98c17e82fb10e2 0x1f9405f826d01b2 0x2ec25d88db0632 0x250a131c871028a) (w 0x1ee416780dd02fa 0x2fc13180c9019e 0x243f287fb10e2 0x51405d84bb11b6))) (q (q (w 0x2fc05387e502f2 0x3d424040bb86ba 0x1c1419c80ba8193 0x2638880088177) (w 0x18e44a083fd0805 0x1304096807307be 0x6140bec0030c5a 0x225c45f8821014e)) (q (w 0x3b438888710176 0x26aa131c7fb114a 0xd721a0cae112d6 0x34080426384c6) (w 0x1f6a080c263088e 0x1ee40ba835d973e 0x216c2b686670ff6 0x22d4067817882eb))))) (q (q (q (q (w 0x514053810102ea 0x2405f871110e2 0x263f28263088e 0x2f5a05fca251035) (w 0x3d41b841018e96 0x12fc1368332828b 0x3b40fb417590e2 0x22920bcc85b10e6)) (q (w 0x2dcc42d818506f2 0xf52131c7e50ff6 0x1cec1afc6610dfa 0xd7e1af815e86db) (w 0x1dda1b8c0c90f71 0x198c2f589a5077e 0x126c0af882309a2 0x3d43dc817f092e))) (q (q (w 0x22fc053848101b2 0x11a43f287fb1166 0x57e00482630892 0xdc40bf80dd06bd) (w 0x216c131844902be 0x57e3f287fb16e6 0x18da002c0030009 0xc31c417f8006)) (q (w 0xd7e00186ca84c7 0x1b021b8c0031325 0xc33843bf8006 0xfce001862a87df) (w 0x17a2210c0030c5d 0xc15e44378006 0x10e600185ec857b 0x1aea21ec0030c81)))) (q (q (q (w 0xc31e44438006 0x114e00184de8897 0x1b1a22bc0030ba1 0xc26a44678006) (w 0x117e001845e88d7 0x4ea1c4c0030711 0xc54a413b8006 0x9de001827688e7)) (q (w 0xda23ac00314fd 0xc49040378006 0x126e0018572892f 0x5a1d3c003074d) (w 0xc11640178006 0x127e001849e845b 0x1ada256c0031281 0xc32544d58006))) (q (q (w 0x138e0018a3889bf 0xb5a149c0030525 0xc3f342d78006 0x149e00186248a37) (w 0x10ba208c0030821 0xc05a442f8006 0x2d64ff82b68007 0x144a03fc33900fd)) (q (w 0xbc56f451382b2 0x5ee0bd84d4805f 0x186a26ac121098d 0x9c43f488590266) (w 0xda43b781a704d2 0x70c0ed8a4103be 0x1c62138c365000e 0x9c42a8c243048a)))))) (q (q (q (q (q (w 0x47434284f90172 0x2c6419c8a091192 0xecc5148b7300a6 0x9c60a181470112) (w 0x76c2c585a30485 0x240c14281bd037e 0xf3427b84c90ab6 0x50c50482710baa)) (q (w 0xfd4006800700a6 0x2241d98a290672 0x2241d9833b16e6 0x1c4c0188550837b) (w 0x52c0a188c900a6 0xc4220835a8063 0x2dcc1fa86851686 0x1c04481bd0e6e))) (q (q (w 0x50c0a38b190766 0x1de1ec80768063 0x23ca018ca090061 0x67c01c87a904f6) (w 0x1a141b28a05124e 0xecc04483f507f6 0x2c64003800d0212 0x6f401e8031028e)) (q (w 0x1fe2006c14316e6 0x1b6c1f389e303ee 0xf4479898d15a2 0x21743ee87fe8073) (w 0x21641f388608213 0xe4084817901da 0x2824464800d007a 0xfec34283650062)))) (q (q (q (w 0x6f41d9808907ea 0x2c640a5811d16e6 0x162a006c143028e 0x90c2d186ed1412) (w 0x156c2d78697079e 0xfd4342800d0172 0x14c1d980890e6e 0x22419d81bd000e)) (q (w 0x221c46940078766 0x3646a885910de 0x3040b683fb1075 0x1e00387048063) (w 0x100414c82210e05 0x14643c18a111022 0xdc201cc18512fa 0x1b6439c405387e6))) (q (q (w 0x15dc4d182128113 0xf7c26040b9882e 0xc9416c86328183 0x1aa42f087191022) (w 0xe7404041098a1a 0x18cc22f82868103 0x208445f88710626 0xbec02282fc8287)) (q (w 0xda4157862c828f 0x2474176866e8297 0x150c40884ed062a 0x1c5454387190b3e) (w 0x5e641088bf119e 0xf8418a80410d01 0xb3413683690dba 0xdbc1d3419f8592))))) (q (q (q (q (w 0xf84354869b0406 0x6f628685230dba 0x208445f88c702f2 0x6f411641bf919e) (w 0x22fc0df8111112e 0xe120dec8cf1042 0x3a445981bd062a 0x12fc53d8a0b02ea)) (q (w 0x18ca0dec87104da 0x10b408941bf87e6 0x44e27584f5159e 0xcfa0edc4f509d1) (w 0x6143f5407d80fa 0x84e0c2880083ef 0x4ca08dc2e70235 0x174590427196e6))) (q (q (w 0x25dc2f981c880bb 0x240426c427b95ce 0x6b40868356850b 0x754109855f041e) (w 0x3344a785550aba 0x7562698ae904f6 0x83c121851508f9 0x118424080fb0372)) (q (w 0xa140ea877300fa 0xc2457484d304b6 0x6d410782428373 0x14d40cb81d100fa) (w 0x5cc0dc8035039a 0xc2412d8b1915d2 0x123c16384e0836b 0x1fc4109881f11ae)))) (q (q (q (w 0x6d40e683c50a6a 0xd4069811b019a 0x2ba418482591632 0x1f8c4e441b582e6) (w 0xd2c05583fd0bb6 0x129428c82eb0632 0xb7c099833903ee 0x20fc0fe8213058e)) (q (w 0x123c0ef85410b1a 0xd4069811b019a 0x5cc57482591632 0xc240418b1b06d6) (w 0x7ec0da8b1f0fe2 0x2ba401a8acb03e2 0x6d60b983091632 0x46c0668a570145))) (q (q (w 0xc2401a8b1901a6 0x46e12c817315d2 0x1e45cf83b90369 0x2c6401a80a50106) (w 0x5cc574830904b2 0x26a03cc7f10236 0x45403e80fb00ba 0xd40698079032e)) (q (w 0xc2412c8b1915d2 0xd4052836302e6 0x9641848ae91632 0x25a4213405d82e6) (w 0x10141f2407985fe 0x1234244891280fb 0xc3c216816509ba 0x1bbc16a866706d6))))))) (q (q (q (q (q (q (w 0xfa42b640a58ada 0x254442d411b86d6 0x6e61c7852e836b 0xd3c1a8872b0522) (w 0x2b9a0e6c6a90dfa 0x137a0e8ca2b054a 0x25241bf41d58082 0x1c0c30241f1941e)) (q (w 0x1c6432f829283f7 0x170c5b384031422 0xefc1cf826283fb 0x1cf43bb80190866) (w 0x48c397862d026e 0x7e2091c56d0dde 0x1ddc09b80430866 0x7e62b686ef101e))) (q (q (w 0x812107c25f1541 0x3c2102c16100e6 0x15ec3ba80730842 0x12541b840f1829a) (w 0x199c0a6845f16ce 0x100410242598ada 0x97e2b686ef0cce 0xc4c18a81e104a1)) (q (w 0xa1e1bf8715127a 0xa8a129c2530611 0x28c2148c0fb0066 0x94c3824293888e) (w 0x28c1e8809a84a7 0x296c0198ae88137 0x94c00540338fca 0x26c148811903ea)))) (q (q (q (w 0x454069802b06c6 0x2c64574803301f6 0x2e3f281730612 0x84a015cb9f1631) (w 0xaa019cb190976 0x24a41fa402b8fca 0x28e18c86f48137 0x34e3b783471495)) (q (w 0x9b42e7873f0b79 0xc6424081bb084a 0x11ec05181da822b 0x7dc574811501ea) (w 0x28e3f282130266 0x27ec08ac3cd083d 0x33407a847b03b6 0x2c1c18b730146))) (q (q (w 0x45208cc7e515d2 0x46424081bb142e 0x2c1c180a3019a 0x2d7a051c7e516e6) (w 0x2d741fd80a307c6 0xd943f28b1b0056 0x118423e40a382e2 0x46606c8a4a822b)) (q (w 0xac051802f08f9 0x1212017c0a3022a 0x2ba4051802f01ea 0x2cec109402f8fca) (w 0x14843c18499092e 0x2c640668b7310ba 0xe1c0c287e30fea 0x2bbc26540a3963e))))) (q (q (q (q (w 0xe6c10981158632 0x24a40888b5d0146 0xac18481f70836 0x1c12017c02f0fca) (w 0x18c1b140a380fe 0x2c84050877303b7 0x2c0b9804f0472 0x13e18480831632)) (q (w 0xd8c22480591641 0x2d7c27682c3026a 0x9142cc855f0aae 0x13ac19e804f0486) (w 0x14844d98ad30386 0xfdc1b2807f070e 0x143439a800b0106 0xbc1848543144e))) (q (q (w 0x1c143f28b1f019a 0x1c8a027c7e515d2 0x155c1d78b21136a 0x4342af85550132) (w 0x2c0b9890f058e 0x1d4c58c84f911be 0x13c58f802b0a1a 0x1fe3f280cd0b9e)) (q (w 0xbc03f8a2f070d 0x334109810d0abe 0x9b4138407f8fca 0x2d7c27685bb0133) (w 0x3342e7854b0e82 0x7dc58f821300fe 0x843f281830fca 0x1df2027c02b009e)))) (q (q (q (w 0x84c51e83870b9a 0xd40078b3b14aa 0x1ec182809d16be 0xc2458c8ae902e6) (w 0x3c0a28b20801f 0x2ba400580210952 0x14c4172801080f7 0x3d40678773022e)) (q (w 0x1644a2836280ff 0x2a0c03f8b21001e 0x2c640058b3b031a 0x1ec0b98ae90612) (w 0x1f94017802b03ca 0x156c5af400f809e 0xa84008822b071a 0xd421280c502ae))) (q (q (w 0x5cc0cb8481022e 0xac5ae80cf01ea 0xf2408887e51636 0x1dcc1b1806307a6) (w 0x2c643f28309001e 0x1dbc09940118fca 0x8ca017c71301fa 0x4c401780cd0132)) (q (w 0x84c0fb831916ba 0xac08880211676 0xbe3f28b19001e 0x87c2eb824d0d01) (w 0x132c1f3832d0ed2 0x3f4099826d0156 0x1fd418c87130a3e 0x3344fd83870382)))))) (q (q (q (q (q (w 0x7dc18c802f0dea 0x44590803b16ba 0x8459d82130016 0x2c64007802b0222) (w 0x95c382400b8fca 0x1f940058ae8801f 0x116c21c400b8e22 0x270c4d486190802)) (q (w 0xc6420189350c3e 0x1aa42a589910e7a 0xd7c36440118a1a 0xbe2ec89db08a6) (w 0x180c017840f0949 0x1cd43a982d30596 0x152c28687831322 0x1f945af402f891e))) (q (q (w 0x18b45cc8136806b 0x1660bf80da809f 0x1bf43cf82c504b1 0x98c256407b8a1a) (w 0x266039845680ff 0x1e0a04ec0d91419 0x233a062c6a3061a 0x181428f85950b5a)) (q (w 0x2882067c3fb048a 0xadc06c86270b02 0x123c45185230d36 0x36e2e788d50b9a) (w 0x784293840d04a1 0x174c1a488cf01b6 0x88420180cf0bfa 0x125417183850622)))) (q (q (q (w 0x1aa415588bd103a 0x33e2fd850d0ea6 0x36e00d801d04f1 0x11602280470209) (w 0x10da07ec26d0571 0x1c1208bc0e508de 0xc4574135830e 0xc645114137902a)) (q (w 0x65e1fd8ab8830f 0x5820f2c315069d 0x211c4344045808a 0x294c097801683eb) (w 0x1acc4958655059e 0x1ba4425880b10d6 0x87e06f837515e6 0x194c33386a9002d))) (q (q (w 0xccc34c897b025a 0x21a4167826d12b2 0x87c40a88ad10a6 0x5fc33d401781be) (w 0x10b443440df8396 0xd144ea421f84da 0x1dfa119c9590457 0x7042038a7504b6)) (q (w 0x2aa211cc7ef07f6 0x14cc418424385ca 0x3f607680fc84af 0xa4607682330459) (w 0x1ffc42e82c10ff5 0xa9636284de8547 0x12b407280eb04c5 0xb0e5b381d70e7a))))) (q (q (q (q (w 0x219c519846d0ffd 0x1c6a165ca0b091e 0x1aa40c542d387e6 0x62e2a5869f0a1a) (w 0x22e4430839710ed 0xf82171c33905bf 0x212c49b82c3130a 0x1d04594856d0dde)) (q (w 0x75a161c42d0a96 0x16c459482c301da 0xf4216854b0e82 0xb9639d88ea8587) (w 0x201c425817b0f91 0x18b4076889f10aa 0x2d9a175c5131416 0xc6420e42ff891e))) (q (q (w 0xbe290802e860b 0x2002186c7af0425 0x246c201430f80be 0xce612d8192865b) (w 0x21d43ff84cf0f35 0x21643d7885a867f 0x21442743579096 0x19dc4f8408581da)) (q (w 0x45e08b84ac86b7 0x1c321b8cb571001 0x214a1bac4f104c6 0x201c42587c902f6) (w 0xf743bb417b90aa 0xe3633381610806 0xe5e2a5856d134a 0xebe28981591632)))) (q (q (q (w 0x1f4c359831706fd 0xebc2918869116e 0x2dcc0ac8b1902f6 0x12540398052875f) (w 0x91412c80c50982 0xcbc43a881113d6 0x24dc162886b1016 0x5344aa81310256)) (q (w 0x962029c56d0cce 0x21ac43a884b13d6 0x9662b68955058a 0xa1a1c6c38d0ad9) (w 0xc940fd43b384da 0xcf4029838c83f7 0x14e382854b134a 0x24543bb83dd0949))) (q (q (w 0x2694098813301da 0x1fc40ac80cd0a96 0x7dc382833d0016 0xeba029c15900a6) (w 0xdfc18341339676 0x22e429183190d66 0x2d7443488b70266 0x283a029c15900a6)) (q (w 0x4ce42f88e10632 0x7c2183c85511e1 0x6ec50543af8632 0x213a1dcc0d901da) (w 0xb0a1e2c89b04fe 0x14141e283cf8222 0x2dcc29186b300a6 0x78410183a6878b)))))))) (q (q (q (q (q (q (q (w 0x1b7427980e9062a 0x1e7c1f081f10e2a 0x226c44a884f1592 0x22444078865078e) (w 0xf46291869b02b2 0xf441efc505079d 0xf160298b73078a 0x22721f1c1111415)) (q (w 0x219444d884f110e 0xcbc270887687cb 0xf3c1f243e990ea 0xf145b985230d66) (w 0x15a1e2c0530a0a 0x5fc0878a71062a 0x2cec530405787e6 0x43e0298b731592))) (q (q (w 0x1a4035828d04ed 0xe14260862d09ce 0x44459d82ea879f 0xe12087c10f16e6) (w 0x227418c8b731592 0xbae087805310ca 0xbaa1fbc86707a9 0x7ac31a42eb8222)) (q (w 0xc941a880f30cae 0x176c359869b11f6 0x1c1c380841d0256 0x219c1fb836d0656) (w 0x21d4405886b1416 0xf1443b884b065e 0x282a195cb73021e 0xbac195836d88da)))) (q (q (q (w 0xcae088889e85d7 0x22e408883051415 0x22dc5b98853021e 0x14c175888f10d2) (w 0xbae0ac8b1a821f 0xbaa0cdc3910335 0x56418480530146 0x99c1a44053821e)) (q (w 0x1c5412c838509ce 0x212c1978871092a 0x202c524886510ea 0x117c319410f90d6) (w 0xc4c020824d05d7 0x8b41f0879f062a 0x236413683690c02 0x4c4461882910be))) (q (q (w 0x1ec24c8b66860b 0xe5e098839680f7 0xebc4918b3b1139 0xe5c44d884f03e2) (w 0x14c5b9810f0262 0x223c42288b2821f 0x43e029810f078b 0x12aa1fbc6f510c1)) (q (w 0x219a1fec24f0826 0xcbc160441b8222 0xf641ef441d90ea 0x10721efcb73021e) (w 0x16941f1441b8836 0xf7c45b88b310a6 0x6145b9810f00a6 0xf7e07683e2821f))))) (q (q (q (q (w 0x2dcc1f1c07b10b5 0x22fc4108871112e 0x107e02988d91166 0x73620281cd0b39) (w 0x107a048c091077d 0x135c26f4427908a 0x38c2f586ef112a 0x15b40c080190772)) (q (w 0x22441f0879f0e7a 0x126424a8865101e 0x213c56485a50582 0x56421383c71136) (w 0xf14087841f16e6 0x106c438410f80a6 0x14e5b9810f00a6 0x14c087811106d9))) (q (q (w 0xee62d28a0a80a7 0x214c168832b06f5 0x2dcc0298869116e 0x1bd2029c185021e) (w 0x2192087c8771192 0x2792195c789107a 0x2dcc4088ac9107a 0x12dc2ba89f7048a)) (q (w 0x87402d441b80a6 0xbec04a82c50c8e 0x1a74327895508be 0x1aa435786b1025a) (w 0xc645ed833f031e 0x238413684070dfe 0x20a442f879b1372 0x1c54430405b82b2)))) (q (q (q (w 0x16e02d8095950e 0x16e02d80951135 0x199c0c7c45f0a35 0x8ac16486a10c66) (w 0x16210ec24b048e 0x8744a1894b01d2 0x91c19f812d0252 0x1e6c4dc88e104da)) (q (w 0x564461882910be 0x24ac36b87c4843b 0x27c219fc5230ada 0x107e33d84ef13ae) (w 0x2d94240844712d9 0x3a420f817f0076 0x130c50580d901c6 0xb44123824b09b6))) (q (q (w 0x20b4462879d04da 0x1f22125c50510c2 0x14c53788f9173e 0x173c195831916e6) (w 0x109c16889d2884f 0x14c12583190b9e 0xcac20d805b043a 0x250a125c54116e6)) (q (w 0x1ff416883af02ba 0x8740ac824b136e 0x2dcc195841b00b6 0x62c44e405b8a82) (w 0x16c448884f043b 0x106c1958b730a82 0xc642e789d280b7 0xcae38a88748497)))))) (q (q (q (q (q (w 0x1d4c24c832303f5 0x202c28683e9070a 0x21d443b85cf065e 0x14144258a090656) (w 0x7ee5b9858d00a6 0x238446185410315 0x2644228432b90be 0x8942d043af8d56)) (q (w 0x2f6c5eb81e704a2 0xc642e783af0bc2 0xebe42a880710c2 0x1a744d58b9f0fc1) (w 0xb4413683510d52 0x13cc34d85228837 0xc54189825103c2 0x20b416880930b1a))) (q (q (w 0x5fc20f4427918a 0xbec00f81e10432 0x25ec34e893d12b2 0x4a4213837f0d52) (w 0x9b42a08505025a 0x107e462882d05a2 0x584468807100b1 0x1a6434986670d3e)) (q (w 0x3a412881e109e6 0xccc18a831301c6 0x231420d841f03e2 0x24c2c68541105a) (w 0xb4412582d104da 0x7ec504832b075e 0x16345b9805b0126 0xc644e9405b80a6)))) (q (q (q (w 0x2b24117889d0657 0x2dcc0fd8a0900b6 0x2114432405b80a6 0x8be02d81fb90e2) (w 0xe120e6c7350399 0x1d0411586730626 0x152c124824d0c86 0x2364136822d0a46)) (q (w 0xcce461882910be 0xebe0ac84bb0795 0xebc0f884bb1261 0x185c199805310b6) (w 0x2dcc42285050a82 0x1f3a199c22f00b6 0x9b434e89ab0976 0xdfc25d8922875f))) (q (q (w 0xcf442783af0d52 0x14c199889b0e0a 0x62c4704333845e 0x236a1d7c8c310be) (w 0x15041d788730496 0x201c16b88608497 0xd6a1e5c2d10bfe 0x9b441688c50626)) (q (w 0xf2c16e8bd7070a 0x1d8434d8249049a 0x25424c84950d52 0x92c3cb850d0a46) (w 0x15042828b73075e 0x16e199822f00b6 0x1c1419e818b109d 0xccc02d8891113a))))) (q (q (q (q (w 0xd6a02dc22f0a82 0x8be18a8313049a 0x219c5b9832f0071 0x14142c681911416) (w 0x21d4405805b00a6 0xcf402a875c8497 0x92c43884050e0a 0x12b202ac05b00a6)) (q (w 0x1cc37e8457058a 0x1304060850d0c5a 0xcce46188290497 0xccc060c48f0181) (w 0x6445058b73010a 0xcce02a805b00a6 0x9340388073074d 0xf2e11684c10492))) (q (q (w 0x73635481e50399 0x20a442f83cb11b1 0x282c04280c11186 0x14c1998b730baa) (w 0x15602a805b09ea 0x282c5b587bb17ad 0x14c2598191113a 0xee2060c89b10ca)) (q (w 0x225c5b9884f0baa 0x13d402a889b0182 0xc202ac05300b6 0x1f7a018c067084a) (w 0x3b41a0805b973e 0x217c13681111416 0xbfc50540c190ea 0x1c120f2c1110323)))) (q (q (q (w 0x79406040498092 0x306029805516e6 0x1d0c4f680c30359 0x1c06084f50b5e) (w 0x61402980550762 0x21d4504810e80ab 0x283c1fb81328183 0xe1432188390242)) (q (w 0x30450488c90a46 0x92a060cb7300a6 0x20a442f80c381da 0x1bf41f2863f1186) (w 0x302087c50d0d52 0x3060c28053173e 0x26aa17fc4ad07a9 0x21d442f87df04da))) (q (q (w 0xcfe203833e8667 0x218441688c50765 0x13fc2808a9a8767 0x8be117837e8773) (w 0x27ac1df849507a9 0x80417d43bf858a 0x69c3b4882c87ab 0xc5c0a5829687ef)) (q (w 0x101e28686a90242 0x564066805300b6 0x16e5b9885f10ea 0x106e0768a0d1415) (w 0x2ac30f83c30871 0x14343b083190806 0xb245b3848d0912 0x24f21e1c0ed06f6))))))) (q (q (q (q (q (w 0xefc0f0868f016a 0x8844aa869504a2 0x170c2a1833f0646 0x282443b87151422) (w 0x2194405886b0b1a 0x219c01c40b59096 0x219419780b51416 0x2dcc02d85051016)) (q (w 0xe62c680c100a6 0x1b4168809d06f5 0x107e0748162816b 0x2dcc01c80b50321) (w 0xe602980c100b6 0x43e5058b73021d 0x21c2213ca0900a5 0x2194437887703ba))) (q (q (w 0x77405a810e83bb 0x16c0608053084e 0x61402a803916e6 0xe40f2805a8073) (w 0x2643164039830a 0x20c30540538982 0xfc05984de80b7 0x21a411488648107)) (q (w 0x213c49b838c8133 0x15b43778b7310a6 0x13e419e85f4816b 0x43e18b84d48183) (w 0x43c10c853b0dc9 0x1b5409082970636 0x199c28686a90f92 0x213c29186430ada)))) (q (q (q (w 0x12ec403885f10aa 0x163405a84e516e6 0xe427c82e8816b 0x1f4c3ea807a821f) (w 0x1b742038923034a 0x144c04c8333141e 0x190c2b686ef0556 0x864352407b8a46)) (q (w 0xdfc47f815109ce 0x21b44b982590e2a 0x219443a886f065e 0xaac434886b1016) (w 0x150c513850d0d52 0x53c01c854b0e4a 0x20f4143407b80f6 0xe5c40a88ad116e))) (q (q (w 0x150c34a850d0d52 0xf44447409984da 0xaac03d809903bb 0x6cc162835e80f7) (w 0xa342dd40998642 0x2640f2c3290ba6 0x2d9c0a88221092a 0x25cc38a837f13d6)) (q (w 0x202c432887510da 0x1bf4354861710d6 0x150c1768a270a1a 0x20407181be8133) (w 0xc4c18a81c5038e 0xdfc49e84ed06f6 0x1f643e187d51072 0x1aa415583330fae))))) (q (q (w 0x190c2a186950a1a 0x1f3c203826d0a46 0x1ec04c84070976 0x2d4087854b0e4a) (w 0x2662c686170072 0x2cec43485130eed 0x212c13f86a912ca 0xec41c888750182)) (w 0x26401c84f9129e 0x16b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2312449737668424247267662166745110),(2,1805962143481282566),(3,14698537099),(4,131956093378672),(5,1761313),(6,792357796619918102712984354848),(7,810745250310135841),(8,4612095889428147601434),(9,14161666199),(11,4422025862301046253849942012715033),(16,119861197521010),(18,1040418382992457758),(19,188591442872195216207427061292494920106301537737867378),(20,1121525515335147634),(21,1794081),(22,127008761372807),(23,309521583996816497658714054690),(24,39050514746358367654208947192691163167),(25,120407127457825),(26,15704342561),(27,4169414570652834480157),(28,136354945515551),(30,14362787926),(34,86442144147048117584379915),(36,127007486197895),(38,120410752016587),(39,968323949811458074),(40,139104932995150),(41,123615579906890551083130902),(42,1117021915707818015),(43,53171574250564517535711672885842100230),(44,32038157726939636452900870),(45,986404880519651473),(46,8892389085659046068257),(47,68727060520992),(48,76473265746556739791331473),(54,986406528108871734),(55,1121520566727778418),(59,1139547611097325726),(60,34759975013188160801030170),(61,337598992326523045656825698608656568025119),(62,66196436765362096076742670),(63,247614909666638241569009909766),(64,13355924648407215857675),(65,23575935203518019092471814),(66,4766908536861892264854642502131735),(67,113808983597131),(68,517972787999858726),(69,74961149299900563212877938),(70,8670956121173276352647),(71,931007081019790585770514645048),(72,2292159898610742275260147975987234),(74,9297978734806208741408),(75,12212194965348715659298),(76,626472622171477013421330006047),(77,954876934013198478),(78,120410952581143),(79,136904365744242),(81,16174932113),(82,2332732150294538076734308196016134),(84,1080977172481114166),(85,8389492795),(90,5132063720829809605103812308369439),(92,1085496716705767610),(93,1080984320984899696),(94,1058466322848080019),(95,34758794281953104350126102),(96,626472622171607642004545527923),(97,247614304908503979427350446111),(98,8892123343588780605472),(99,421969577030705656456758333513648002187274),(100,118211594100883),(101,9335174030106943537182),(102,136350046027809),(103,579392512634829878631049125920),(104,1085496717980836020),(105,4243016879569996300310),(107,1135039612953886925),(109,517972787932028935),(111,30829084315358019092299782),(120,389298149470488493894053819065873750753298),(121,11437373169657520209951),(123,13355960682153647882282),(124,108202661326179745518772275),(126,93695994163116321102151711),(127,1080983771161509969),(128,562993937846304800),(129,111829918476942290041921591),(130,58830449360938),(131,1121520566324584562),(132,117270416733627991049125920),(134,68727597850732),(136,15503909071),(137,4766938253766190357717882698653718),(138,9187559539070152171579),(139,55497297285360226941985524556241297431),(140,680106769611423799),(141,463918595677175822),(143,616562451916671906465533198450),(145,19109822904851270420577158891187724317),(146,916146359274931756155043266610),(147,3357640720776872411165),(153,777502516148259315945191202842),(154,136904701427881),(155,4665493985154719288114523450630166),(157,222846737750257574251306500102),(158,1139547607003398258),(159,1612398074918617126),(161,39880612835046621321395870992745816074),(162,118207768846450),(163,1414163272303001611),(164,16107044894),(165,18136064266755552825303066),(166,10551947481160811274251),(168,13208413748962376736809),(169,3357667741823068790806),(170,1080977723579564174),(173,136904701190297),(175,1080944732324888602),(176,1288047087694594062),(177,1288047087694561294),(178,856757880895007686586643243027),(179,1121528813870399654),(180,11585325462549315379253),(181,75262495293066586417733690),(182,10551929453568162258958),(183,9335174026812368273522),(184,2072609),(186,39881261899389527615064919489227513878),(187,9186996507748172447766),(188,4868357695575536308212293714706464),(189,8043618185734082969631),(190,2028456385810464504892163100950546),(191,1823976541990764550),(192,62126165319697),(193,16979836961),(195,562982392705581081),(196,13651113095330338922551),(197,37783175091530654948974624),(198,1135044011403034739),(199,7890565455356656166736593024065546),(200,117660227412000),(201,1085497266796888209),(203,72846488039968137544138784),(204,968323951623405599),(205,936862533691777099),(207,19109802622441665846501988808920391706),(213,103367400792108542871592982),(214,94018043199622),(215,74962293205176722878677106),(216,124804368777350),(217,14905419600110310195234),(218,8855274924974552252467),(219,95117554827398),(220,297137347494792792734781767714),(221,1058472920454709362),(222,39881586497192807100286866479332458527),(223,247603725516224686323537100806),(224,1080977170870444062),(228,9187564043223227007144),(229,1324114368224616454),(230,8356649896469834601653363630424096),(231,1121514518406971506),(232,136905372786869),(233,3691380761),(234,23575640055607891937320966),(235,2332729671694228797331117286088726),(236,129207784661197),(237,116558769823885),(238,41210814492983770222041689563295121439),(242,4125806661889064227630887024434692113775738908),(244,465522895143708307142464802077541291606022),(246,1612345298024603689),(247,132505111175335),(248,36574249064727902658232346),(249,284755831075917288663650066470),(250,539798076422185381665695858710),(251,102265185058849),(252,4178461136601171623328002953306118),(253,1080977172749303840),(254,30225359252794556111101978),(258,470998318052152864109543248671212799516698),(259,911200040096166714917453103134),(260,15772000427),(261,2515308503280075520234416035397666),(262,12987588794061976715296),(263,1085494517749325969),(264,581901339779394358797111902350),(265,138549069316129),(266,129207784562827),(270,5111677286176934997575028611407904),(271,65893319875754501448589363),(273,891425031574052344718489354278),(275,500915584819723041118006952914951292125218),(277,777461105199692869254003482673),(278,247611886318976968973818789919),(279,29233489526839273614888698357685578835960189435936),(280,1121528813870252205),(281,6369444173131509922946491580030998),(282,8744693534779314937998),(283,2332724718724998253256490438705158),(284,75264155594610461047922718),(285,71335294263840300300902575),(288,1400975),(289,9187293788211378331798),(293,247614304908503967882344128534),(296,277328793864097631546246447120),(297,97318390186017),(298,1121528813869998255),(299,9187564043225038971025),(300,41209840848156351547838317052777717783),(303,2332724719933850299384732802342938),(305,1841990940500246534),(306,113652235457531251960594505),(312,442401),(313,11289668611578937106450),(314,2312442299146564760276648040136722),(315,34456525915544701768908806),(316,517972787932479526),(317,9187564043225441599641),(318,1612415116274950179),(319,96723400707168341942788128),(320,1585333595127021600),(321,76171514159220371703857267),(322,1058456975187476648),(325,450647957179610338971116322833),(327,75264635327069211141005426),(328,3501638965414092419356260011880152476537847839),(329,8670956121173276205203),(330,1819518574713471015),(331,1441184320109928477),(335,16617195866965004942089304557700136966),(337,74962256073004388922425374),(338,7139687978509574490378925498253318),(339,4612199478816646881294),(340,14160715850),(349,75264524660120517112094834),(350,7707625170669437038700102599409736),(351,136905372598441),(352,544997683224838176),(353,36225803781362843976263949142540419103),(354,193519348719648),(357,74961444560395731638886432),(361,1625818158386462726),(362,3514711),(363,7707625170971742303089255634116642),(365,1072108970797892674968132771862),(366,1135009372893020214),(367,5801393134317497750423480742182943),(368,8486484175187554713715),(369,5801393134317350144945693674176543),(370,470998320466051795553780915749505871372314),(373,2028377149487147582856308617043978),(374,3449203),(375,7505377983404543734616880419979314),(378,132506990543021),(380,71952335094390630085134960507564015639),(383,15054128486197249015840),(385,1139534964968751218),(386,41210936098283714778547633101478297631),(387,450642212826580781818586660874),(388,10604380193),(389,1085496717980852429),(390,9297870644020326653985),(391,9297870644017105207326),(398,8670956121173276180594),(399,371),(405,563013729055604768),(406,1080950781651451934),(407,1116994974383554617),(408,8892389109851388985494),(409,777501304935043455967577399327),(410,62126165458961),(411,131955422773451),(412,1085497266796880017),(413,986402131404865678),(415,968317352741691409),(416,265739867886166038),(420,34155844131263923389603874),(421,4026990640),(425,69823103931107737904537631),(426,1558295504822640714),(427,8855491099960185692214),(428,118211191423090),(429,51509653890049997393332488773183012898),(430,131956093091868),(431,1824012830304206920),(435,9187518998432873807986),(436,32989308665882),(438,7896044183110117752863),(439,792375319070627035314632597536),(440,76171477040524195503800350),(441,12027664488512367419398),(442,34458297014635613919461382),(443,1058459725644046478),(444,391843406298734618),(445,2176968032515577339926),(446,12617969311018801094687),(447,1441218405239021600),(448,8523413693231168536710),(450,4026990624),(451,131951999451169),(452,14351832620417824284678),(458,30225285546889652440727562),(461,1139547611030405333),(464,12175256455500821782538),(465,12175328513094859710474),(466,7932775541672294039566),(467,136122750940485778154724214206602305159174),(469,136903493353586),(471,623996739915803103572584259616),(473,435612942355255766498880383385895665139728),(474,16107044897),(475,8670956121169920614514),(476,202317723639887),(477,190229135450194),(479,15054128497742993547296),(480,13429788193594314154028),(481,309521281802183002012665511967),(482,1080983771161509920),(483,8043708259925788049435),(485,2292159897098957734867316498489366),(487,282267860447734166629275320337),(490,11585037196439035723821),(491,1058472916629209118),(493,16712007737),(495,8523328109434951163927),(496,409860003831472142),(497,326701314635453922598103384828266613571615),(498,792357796619792001923417751584),(499,68727060914236),(500,76171477058551791911370810),(501,114912791191696),(502,98416425255046),(503,1769969634775760968),(505,1751918947952836614),(507,138542424866851),(510,1855549574513688593),(511,37783396492985339040170016),(513,655392),(515,265742616732360733),(516,9298280541963685331113),(520,309521583517102044509360095249),(524,1080977172481056822),(525,66195551488298987227963415),(526,74960263824619689279438880),(527,10551785325735635435527),(528,1769933346462318598),(532,9335174030110903369933),(535,2028461336663004930983957629059078),(538,12470404365078758055954),(540,36272091640008665385730100),(542,55497419007053436558229603100800909382),(545,309519165997517732022256468002),(546,120410953375858),(548,118211661160562),(549,14942272545964605792262),(550,9187564043226314358990),(551,8043744285425212391538),(555,15089702383366206349318),(558,16643981366),(559,14351814606019314769930),(561,1135041810433212531),(563,299613227610234533879222730786),(565,465561775529117575924051373723523234783266),(566,409875398806208543),(568,1712160),(569,7707625169460437423101978996252744),(570,1825612476385536330874805383479311),(571,1540279456911376406),(572,62870636662092568835793031),(575,139104932528309),(577,47834259308566),(579,136351656902713),(581,1558295503815794719),(584,963872585039945786),(585,63779392602162),(589,2515296122368783587787465577086982),(590,1135043455740772441),(591,297135835857889432578000748568),(594,8120885328),(595,409868250168680467),(596,136901345615986),(598,1837523629521952844),(599,199018785882147),(607,8855419042361449373723),(608,17594266599438),(610,4612172457220426514492),(611,32989308600346),(613,68727262109756),(614,1540278906819895321),(616,360305564456271894),(619,12765628834200420605963),(623,23575307942155871548686342),(624,563016481593032760),(625,34155844131274918505881634),(627,30790016974870),(632,194621209395299),(633,11437499272096421175334),(634,129208120270962),(635,15705358563),(636,15436898419),(637,15705333875),(644,1121528813870227632),(646,413),(649,981886983817388059),(651,4612203994514123972650),(652,66528238829624),(657,432),(660,13872496542763081728041),(662,3948067152569081397327),(664,132505379643537),(668,9187577554025263587538),(669,10551893412126692425745),(670,8634058125027579117706),(671,193519885656144),(673,420),(674,94904698711896048877920306),(677,416),(679,126458267320526),(690,277331515939561726010775109666),(694,428),(696,309519769796236659144075239438),(703,8670987641972487217325),(705,16980517037),(706,1085484072388919469),(707,9335151511563211866284),(715,12618090908207934595091),(717,202317723697169),(722,544997683157721120),(728,1666451723256750181),(729,118211392749703),(731,1139547611030405324),(732,118211795402866),(736,8670902071378999722038),(737,3506207),(738,1139547610090717298),(739,936862535235526801),(741,124258908258418),(746,8338914727845095194738),(750,13724918087124272185396),(751,13724936103172250435636),(752,1441220608355901472),(753,139104933027954),(754,136905641074802),(755,960756330244797695200460029984),(763,30225396254380090508771338),(775,1139547610493149365),(778,16174686353),(780,1711543788650274848),(785,9187537021625127215218),(790,17594266632214),(792,12987588791862953426976),(793,14315123789751604543522),(794,2312442300355490579888528234397714),(797,15089887040847405711394),(799,193522167373856),(801,3547451),(802,1058459725644292241),(806,75264229273503114548084790),(808,9335174026808475754610),(811,1693419987324821559),(813,3318043),(814,262473514573408822846990909450),(819,3514655),(820,64684246675877801239207990),(821,14499591230488700059682),(822,139104932503705),(823,33801217365467661710479232388333880489371964375074),(825,4125806661722910743014263376384913609589063714),(826,139104932528242),(830,623997044324487282061497999474),(831,63779392733266),(833,1121528812326477993),(835,118211460325511),(836,3186995),(839,3350835),(840,12214255646),(842,3449143),(845,3547447),(846,3383611),(847,3416379),(849,5906235424),(857,3547457),(858,12064621012759039246370),(860,3219787),(862,3285329),(863,1044962122311000233),(865,544999334170386520),(870,193521630437408),(871,2312474499490454489182211777249312),(872,7584022607),(873,61356343022191452939870230),(875,3514703),(877,1135043459901522009),(878,517946396431958042),(880,139102919049249),(885,9298240006267967594703),(886,129206173704365),(887,3514715),(888,12322934004626561294410),(891,8671014676764995207282),(892,14429872275),(893,1080944184179867760),(898,174),(900,1116972981198831736),(903,2312442301262406305528384630046738),(904,187),(906,66524144861216),(907,563012083009732650),(908,4026925088),(914,3416427),(916,1139534964968824946),(917,1585329197147611168),(921,9335174029561348718773),(923,8486466158039661658246),(925,10551929453568162258970),(926,50032946708506),(928,3416435),(929,8670987648569691291822),(936,3357640720225304567830),(938,1121530462801936498),(939,139104932921525),(941,1657393389933256721),(943,9335137998015014060238),(945,1058466322848104590),(946,96768433111182),(947,113812741693455),(948,68723436568618),(951,517946946456313882),(952,8671005662968670716111),(953,118211795427475),(954,10551947470165694996502),(956,1139547608681250930),(957,544997684231733304),(958,68727262290027),(961,66527433523256),(962,837768498281513018),(972,819742001720664094),(975,409860003831472150),(978,810742502202261534),(979,9298244509318241452204),(980,963870386419859479),(983,68727060914235),(984,16174686381),(987,1450155),(990,11437526317883373985814),(995,9298276032309361516649),(1000,921139219441970303187357696050),(1010,159),(1016,14362001441),(1026,1288079525166702606),(1028,819735405792378934),(1030,837749804301860922),(1032,3758489632),(1033,950361788171845811),(1035,981864992377716826),(1037,1441184320109936669),(1043,9335169526511208923344),(1045,9298240006267967209642),(1047,1135006073687965820),(1049,139103993348269),(1051,139104931954745),(1052,1116992773615460380),(1055,1139543212648366256),(1056,287),(1057,1139547610761625714),(1058,7583948832),(1060,8634112154473641828406),(1070,1116992773749678110),(1081,1117024661197946937),(1091,11806479223651947700256),(1094,563012079787958289),(1100,792356586586802898517040226336),(1103,8043744286519219970071),(1104,7505070978810781734718419558088734),(1107,62126433763345),(1108,9298240006262598221958),(1124,138550948626493),(1128,94909974516707936260407322),(1134,8486322015906839584791),(1137,120410953269362),(1139,1504264403250921542),(1140,1012672735531866478068896120864),(1142,1080966170586767418),(1146,86447346669393529881427990),(1147,6368939089060312379133258705018920),(1152,124806650757288),(1154,1085496717980590253),(1155,8486484160886587252763),(1156,1139547611097522389),(1157,199018853261347),(1158,18438295717155610491609113),(1160,9187564045425672847533),(1161,2028466290842674116885172300431366),(1163,8080511648040630501465),(1164,1121528814205984944),(1170,120410952753266),(1171,132505379938511),(1172,116562259992721),(1173,3547423),(1175,12765664862997775466522),(1177,9335137963375833579550),(1178,6107627552),(1179,8043618185727237677083),(1181,1121498023584948377),(1182,1396182408629731366),(1183,1441220604195176496),(1187,8486430102296889712670),(1190,1139543212648366288),(1191,1139543212648317130),(1193,284753715308032908034016804895),(1194,3514721),(1195,2892097),(1196,11437499272096421175318),(1198,9187577559522016379086),(1200,9335137998015349252265),(1201,986406527370879090),(1206,1134987379708313724),(1207,1630361895557537869),(1208,98967590625448),(1209,8634112156672665083962),(1210,139104933028044),(1212,1139543210634739888),(1213,3383607),(1215,2629943),(1216,9187564043225106022514),(1221,16980336852),(1222,1117010367546597430),(1223,75264524642109965081100456),(1226,13892722831),(1228,1139543212648366268),(1229,1139547610090455154),(1230,15905824827),(1231,11437373169657520111647),(1235,139104932921458),(1238,1441184869798633497),(1245,8633787858466026315806),(1246,960749673774033640112840310822),(1248,126458267345102),(1249,4612203982416341590042),(1250,8486488679886760837327),(1251,96723363565939879458504734),(1252,277331515939561726011110653986),(1253,15089999657227509891106),(1254,1121528814272946385),(1255,1139547611097522380),(1256,886437612163849164542370693178),(1262,986406529451376754),(1263,1135044010866016371),(1264,9298275992726473170974),(1267,1058470171944280203),(1268,124259512524914),(1269,1585333594590093344),(1270,1040455772629491847),(1271,9298276030116244635762),(1273,981902930495455347),(1277,1135044011470151795),(1278,1139543212648317098),(1280,252569993078367505851036745734),(1281,517973337956999210),(1284,2072795),(1285,14362820694),(1286,120410952876146),(1288,4026990623),(1290,1085496717511073962),(1292,1035946126091075698),(1293,1058466323049865370),(1294,1711436585461702716),(1295,14020966784797604536352),(1299,3449191),(1301,136905372786872),(1302,1585329197348552721),(1306,132505379938449),(1307,792729752825872427),(1310,136905574187238),(1311,1711436585663037499),(1313,16980213917),(1314,792729752825061391),(1315,108203325485551235583762470),(1318,1058466322915647686),(1319,1445724207648178236),(1320,120410617782426),(1323,14026743895),(1324,139104932995279),(1325,1179681),(1326,563016477901586463),(1327,767579045237236939775961128998),(1328,7600896313666168094752),(1329,6107578442),(1330,111829881547431942942285874),(1331,65893320177534707198853134),(1332,544997684231725112),(1333,1010267275345448851108805279782),(1334,138554371817644),(1336,1441218403963764753),(1337,13356005721448725102666),(1338,1121528813870252208),(1339,1441182120080048145),(1341,26296202859679909463449626),(1347,68723436552224),(1351,1139539913509298381),(1355,9187500967539139477657),(1357,1657386792527921231),(1368,9187239745015581425809),(1380,1117005969499996217),(1383,111829881506892948957519927),(1385,13208413754460270772294),(1387,136904701657257),(1388,931005871798895159290219675704),(1389,708177872841491411418101317646),(1395,136905574195431),(1396,10604445729),(1397,981883686357368922),(1399,136905305669749),(1404,9298140900131283918875),(1409,981871590654828571),(1416,1116994972370288672),(1420,10604478497),(1421,113260301500449),(1422,1666466560019808338),(1423,126454441230369),(1427,1139547059864403996),(1428,203417369329699),(1429,1085496716705276043),(1433,16711614581),(1434,16711065657),(1435,1035948325248606414),(1437,2072733),(1438,9150404802557564420126),(1447,118210788769875),(1454,119857371365409),(1455,128653464518689),(1457,114852565058373784709718043),(1459,720928),(1465,183),(1469,63475173277808086433841299),(1471,1085496717980950733),(1487,1794205),(1490,136904768422005),(1507,1085496718383489169),(1515,1441220604195176480),(1517,1441220604195110944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f22087c317024d 0x7fc429810f1676 0x253c1d8839113fa 0x1f7a060c0c109f2) (w 0x1aa413f88b7021e 0x2cec28983010d3a 0xec405a80c104da 0x27f44a781ff0722)) (q (w 0x2d604c803909f2 0x202c43581230f95 0x53c0f240c190d2 0x31424a84990182) (w 0x5441bf82450442 0x2dcc425832f0e2a 0x21bc405886b0c2e 0x148c359897310da))) (q (q (w 0x150c1768a2710ea 0x3065048039016a 0x4142a384a70935 0x43e3cf83e10032) (w 0x10bc1c78469093d 0x1a8c22a85070596 0xfe41fd892706ca 0x43c1c8839f07ea)) (q (w 0x19c00c8a270e4a 0x13b42a1854b0e7a 0x234c09883e10f3e 0x230c41488b71196) (w 0x48e2c6803902b2 0xe44093c47107e9 0x152c39e8725021e 0x21644248a6700ce)))) (q (q (q (w 0x5645b98853126e 0x2642c686170072 0x1c12087c0c1016a 0x1b7403381e5946e) (w 0xa1e09883e10453 0x49427685fd05dd 0x70c0678287115e 0x3b449e80c51416)) (q (w 0x289c176824501b2 0x150c38a837b0d2a 0xe409182d104da 0x43c05a80990c2e) (w 0x48459340998182 0x30625d8332816b 0x262062c63f1415 0x174c1a440999412))) (q (q (w 0x1c541bf8ad9092a 0x43e425832f083a 0x1434354875316e6 0x21ac405887510e2) (w 0x213a091c0990072 0x1bf404c8b730c62 0xc1444d42cb8a1a 0xee431942e9916e)) (q (w 0x5641e384bf0712 0x58452286dc8603 0x68c00f81e10602 0xdec18983150386) (w 0xb441bf893d048a 0x9b438282e90e2a 0x1aa404c82cb0556 0x15b4333850d0e6a))))) (q (q (q (q (w 0x162165c5430d2a 0x1dbc0718041062a 0x645b9885f0dba 0x22dc47a813107c2) (w 0x15b433381591052 0x1bbc021848a85d3 0x1ae41d140438ada 0x137c03a84a70c92)) (q (w 0xff400c80430603 0x216c1f0879f0e7a 0x14344038853126e 0xe2445686328087) (w 0x8a40b043058262 0x68c00f81e1060a 0xdec18983150386 0xb441bf893d048a))) (q (q (w 0x2dcc021826d0e2a 0x199c28686a905d2 0xf642a186950ada 0x48c2a080990596) (w 0x10e0388160803f 0x2802091c24f0669 0x92412680e90626 0x1c541e5837f127a)) (q (w 0x22ec40c885704da 0x1a5428686a91126 0x282400f42298a86 0x185c03d885a803f) (w 0x774366801f0132 0x7c28686fd16e6 0x21d4087887080f7 0x1d4c354886b1016)))) (q (q (q (w 0x29dc1d3410f8a1a 0x1b74100820309be 0x4c41f080e901c6 0x22dc46988f510be) (w 0x1aa40ac88c31052 0x7762b686670a1a 0x6f643981bd10b5 0xec1c884a709bd)) (q (w 0x19c1ec853d07f2 0x299c56980db06ca 0x215c40388531092 0x150c513815910b2) (w 0x43c0ee81bd07fa 0x143403d83d916e6 0xb2e04c8039003e 0x1b740b0820309bd))) (q (q (w 0x3a407180cf060a 0x93416083130346 0xdfc49e82b50492 0xb2c136871505a2) (w 0x43c0ee81bd07fa 0x1aa403d83d916e6 0x1a542b686670a1a 0xe404c801f0a86)) (q (w 0x2364366889a80f7 0x50a087c50d0dfa 0xe140a88081062a 0x21cc42d84ed06f6) (w 0x289c44b88c7119e 0x1c142a587250a86 0x1b3442741438072 0xbba0dec50d0dfa)))))) (q (q (q (q (q (w 0x282c06c80cf09da 0x169415a80cf8582 0x14840de826d05a2 0x7ec08781430452) (w 0xbb4513869516e6 0xe404c801f0a86 0xa6435a8372821f 0x2b6424c80230492)) (q (w 0x54438a837f0b4a 0xcbc20e89d1148e 0x21c443689731096 0x21ac405887510de) (w 0x289c28687530d52 0x190c06040238a86 0xb4411740c18a46 0x206442b826d0e2a))) (q (q (w 0x143435488c71176 0x282a0a1c5430d2a 0xdec07980d90b66 0x21cc0da885b0df6) (w 0x1c2a186950176 0x11c42e387048177 0x1e1c4248ad306ca 0x289c0a1850d07fa)) (q (w 0xdea0dac0390a86 0x9b416885a5019e 0x50c05d8521036a 0xf645b980230182) (w 0x150c1768a27021e 0x1ec01c8099003e 0xcbc29488e8803f 0x173c1df8b731096)))) (q (q (q (w 0x21d443b886d10ca 0x1d4c37e886b1016 0x8e01c801f0a1a 0x94431983890a75) (w 0xc4c18a81c703c2 0x20b4136837f127a 0x1ee4668861118a 0x187440382d91391)) (q (w 0xb1418c8bd70bc2 0x25403d85cf110e 0x8c5b983e5075e 0x1d8437e86a90b1a) (w 0x1a542b686670a1a 0xe42a0801f0a86 0x22dc09889c28047 0xcf442f407b91c2))) (q (q (w 0xc6403d87430316 0x1504461887511c2 0x125424c847280f7 0x14343b08403126a) (w 0x15542af810c8133 0x173c04c88690762 0x150427c886b10ee 0x1041b782ea8133)) (q (w 0xdfc4688313062a 0x1e7c5b9809510c2 0x2be4462882d15b6 0x143435481591172) (w 0x150c34a856d0cce 0x297205dc5230c86 0x33e05d80c18632 0x3a4087c3890c65))))) (q (q (q (q (w 0x234453882470626 0x21841d9837f0466 0x28fa0a1c8c5105a 0x157c0ff81430b9e) (w 0x2dcc2aa855d012a 0x1ec04c80cf0762 0x1d84354854109f2 0x190c2a186950a1a)) (q (w 0x163400f80390a46 0x23440640238046 0x181203dc0070526 0x1d8424a849905ae) (w 0x173c28686c30ea6 0x21c443b886d0a42 0x2ea04cc80b10ea 0x1bf4366889d0dd6))) (q (q (w 0x13e447088db0a1a 0x62c22e40bb8132 0x26405d80c11186 0x8c2a0801f0072) (w 0x159c20884148047 0xefc084810d0806 0x1a2c34786890d7a 0x119c4b784028177)) (q (w 0xfa43028325092a 0x9cc15582d106fe 0x9942dd80b70176 0x289c17687250bc2) (w 0x163435989550ea6 0x19fc28685430a96 0x26429185cf0ada 0x21bc43b886d12e6)))) (q (q (q (w 0x266435880b10ea 0x18ec14386df0869 0xc540e180e308b2 0x3cc2df85bb0626) (w 0x13cc0a8824509ce 0x25413682d106fe 0x289c1768b7310c2 0x13b42a186b30d36)) (q (w 0x231441688d50a46 0x8c04c88cd11c2 0x152205bc039003e 0x94205dc2010ad2) (w 0xb240968633031e 0x1c1419e885f0266 0x190c39281e70176 0x152c54383850cce))) (q (q (w 0x234c2b684ed0a46 0x163446188291196 0x8c04c80b70632 0x2dc0608039003e) (w 0xe400f80230132 0x23c06c8b4e816f 0x9b416884e70b7e 0x2b4c1b28b7310c2)) (q (w 0x235446d84ed0f8e 0x14343a988cd11c2 0x23e2a182ed144e 0x1d844698a1d11b1) (w 0x23c18c8a5d0a1a 0x7c01c8099016e 0xf04082401f8046 0x1d3c3e882f10a92))))))) (q (q (q (q (q (q (w 0xc4c18a863b0e62 0x1522011c54305da 0x222047c201044a 0x204401181eb03c2) (w 0xd3204cc4ed070a 0x79205bc55f149e 0x25e452140c1848a 0x1c541bf82450622)) (q (w 0x21d42898b731096 0xd22067c50d0d52 0x1c541bf8ad90532 0x12545b9884b065e) (w 0x2be406784bf16ce 0x1aa443a880b10d6 0x33e01c850d0ea6 0x24f2082cb73126d))) (q (q (w 0x3a41828109838a 0xdec110831305e6 0x205438a82d106fe 0x1a5428686a90262) (w 0x22dc45781050a86 0x33e01c80cf0262 0x2382082ca0910ed 0x9fc27b40b5816a)) (q (w 0x2dcc062806d0baa 0x43628686fd0d52 0x432099c0ed06f5 0x6ba086c01f0072) (w 0x245c27b80c9076e 0x12d45b389ef093a 0x1b6c5b340c9888a 0x48408687e10192)))) (q (q (q (w 0x7c0678105016a 0x282406740c98072 0x22c0258026821b 0x3d45b9896d033a) (w 0x1e742228a0d13ba 0xff436d849d122e 0xa013c8db16ce 0x1f82025c11b02ba)) (q (w 0x1434064810d004e 0x33c0828121016a 0xd8a013c11d003e 0xc442dc808b92f2) (w 0x1cec1bf82451416 0x1c1419e884b0e2a 0x199c28686a910ee 0x2d631680d90ada))) (q (q (w 0x93412482990415 0x1c541c2877b15b2 0x21c45b9884b065e 0x7c2868753016a) (w 0x21d4405886b004e 0x209a05ac03910da 0x32627b8729124e 0x1c41268249074d)) (q (w 0x117c17c40cf845a 0x18b4291818100d2 0x101c59d87de820b 0x2d44708b7310be) (w 0x914188808a821b 0x1434354871506fe 0x1cf44f581e88117 0x213c1b58071131a))))) (q (q (q (q (w 0x1cec46e8855100e 0x5640108a0b113e 0x6416a850d0dfa 0x18b42b6866702c2) (w 0x48601c801f16e6 0x32606480b906b1 0x31202bc06900ad 0x1bf406c81210192)) (q (w 0x7c01c850d0c5a 0x22fc1f188b2818b 0x143437e86cd1042 0x125424c80908193) (w 0x2d9c39e83851022 0x223c5648891101e 0x3145b980c9112e 0x24601380b5021a))) (q (q (w 0x38c01d805709bd 0x22fc42d815f0df6 0x32600c83d91042 0x1e4c090c37706b1) (w 0x2a3c181414381b2 0xff40a18ad309d6 0x12142d983650192 0x150c513850d0d52)) (q (w 0x15b4333816100ce 0x3220a1c62d01b2 0x26a064c0d90b66 0x205a04dc7930792) (w 0x13c403a803b09ae 0x1094224870b0c92 0x1264240835f07de 0x2b4c27e8b67092a)))) (q (q (q (w 0xd8c1b283bd0136 0x1bbc1ec85b3090a 0x19c2a18a270ada 0x14341fe80d90032) (w 0x50c27b87290192 0x2d408680c5003e 0x1434354862d0122 0x2dcc2b6866702c2)) (q (w 0x4340c880270072 0x24a40ed80a08077 0x1e742dc819d0042 0x282c3f080570f7e) (w 0x101c07180dd048a 0x2dcc430809505be 0x64354866701b2 0x14342b6862d00ce))) (q (q (w 0x231441688b907c2 0x9c00f810d0076 0x106c42f403b816a 0x28340c8405781b2) (w 0x36400f803b00ae 0x9e0138b730c5a 0xe1201dc3390e09 0x4c45b9885f0296)) (q (w 0x9c43a8319116e 0x1d61ec802080af 0x112407a86f916f5 0x1e244388b2b035e) (w 0xfec208868709c6 0x24d42018b11092a 0x47428686a90bc2 0x21a4405886b0a26)))))) (q (q (q (q (q (w 0x1c544438075078e 0x14343548159126e 0x202c12c886880eb 0x131c16c83068123) (w 0xc6404a8bd7110e 0x17842a080710122 0x584316850d0d52 0x199c00f805700ea)) (q (w 0x9c30b8b730ada 0xd8c1d481268123 0x2441f280d90b72 0x1d4316816100ce) (w 0x14342b686a90cce 0x7c013861716e6 0x71c13b407580ae 0x1cec4cf80f3025e))) (q (q (w 0x21b4434884b065e 0x9d2048c01f0072 0x18b41b484c701ca 0x221c16c893710aa) (w 0x24418c809517ae 0x199c34a85e116e6 0x14342b685430d52 0x7c02b80751416)) (q (w 0xad202bc0270c2e 0x18ca03ac7bd0e1e 0x3a422f82770212 0x13c097812b00ea) (w 0xcbc2f0837f064a 0x21d443688691096 0x150c34a886b1016 0x9c01c850d0d52)))) (q (q (q (w 0x226203ac01f16e6 0x214a04ac9370262 0x10400c84df01e2 0x5840a581a7015e) (w 0xa2c3168369098e 0x2f5c243810b012a 0x199c23480750632 0x1434354800d0ada)) (q (w 0x2dcc02b80270c2e 0x21d42f08090801b 0x1d6236885280af 0x282c02b80950e76) (w 0x1aa43338695001a 0x2dcc286856d0a86 0xc9c2f3400d804e 0x2b407583f30276))) (q (q (w 0x12840258003008e 0x11e28687610d52 0x12e28185010c39 0x139c26080b308e9) (w 0x202c30b84c9029e 0x270443280d91096 0x283452884f7063a 0x9c01c84450baa)) (q (w 0xcbc00f800d0942 0x1c3a02bc11d16e6 0x1a5419280b30f7a 0x3b42a1838509ce) (w 0x7c01380571416 0x21b443a880b10d6 0x2dcc197884b0072 0x7c04e862d00af))))) (q (q (q (q (w 0xde45054091801a 0x212c02b8091012b 0x3d4384405796e6 0x20e41db8a0d01f6) (w 0x1754203888709ee 0x1aa418c838500da 0xf0c42f40918a1a 0xe1424380911416)) (q (w 0x9c5b980570632 0x18fc00f800d0072 0x244505850d0dfa 0x15c18c8385090e) (w 0x7c013800d16e6 0x3641ac400d8072 0x28544e084c8803f 0x1d8a013c963076e))) (q (q (w 0x5b402bc11d00ce 0x21c3a840918e76 0x13c505408782a6 0xc5b980848137) (w 0x61400640858942 0x1c641888998801b 0xa0a04ec83f048a 0xf6c40840ad8a66)) (q (w 0x2740568a75048a 0x28d2057c00d0a66 0x2ce4a6860d0bde 0x2cc05ac9fb0019) (w 0x2be0068533015e 0x344e783cd0851 0x7bc11e82608167 0x2cc056823114ea)))) (q (q (q (w 0x3405784fb02ce 0x96c307898e815b 0x8c453a820f0392 0x242451a40b38a66) (w 0x13ec05680b50166 0x2602056c00d015e 0x1c12057c00d057e 0x11c405740b384aa)) (q (w 0x22fc12f40ad815a 0x3fc25f88971042 0x10141e3804e815f 0x2b407f8159015e) (w 0xb0c20280ae816b 0x141407f8705067a 0x2be20180ad016a 0x1dba05ac24d06a1))) (q (q (w 0x236c438885b0632 0x23b443240c5897e 0x4c401080948193 0x25620c80ff0192) (w 0x100a06ec02106d9 0x3c65b98095812a 0x3d644b805f1139 0x107a05ac2cd0169)) (q (w 0x2bc07840fb80e6 0xaa42a740f1815a 0x6ac2608a0b07ba 0x3fe2b682d50806) (w 0xe0c22a80151225 0x153c24283a505c2 0x282c07580a48213 0x3fc06c815d0212)))))))) (q (q (q (q (q (q (q (w 0x1bbc20082050256 0x21942b684030cce 0x296435880b10da 0x28d42d58577039d) (w 0x296052886881ff 0x22b4429818b1171 0xb7c0cc8a0a8213 0x6439e81f90022)) (q (w 0x4243cf83e10262 0x13e42a0875f014a 0x213a008c56d0cce 0x12240728b29053e) (w 0x10b4076892f16ce 0x66400c8a0b0b62 0xf143cf83e10262 0x1bbc176801103f6))) (q (q (w 0x2dcc078856d0a86 0x1e2412d80fe8023 0x3964328a19067e 0x282c0b2807f16cd) (w 0xb140a680fb01ca 0x1bf433382d50dde 0x2194425850d0ada 0x1fe435880b10d2)) (q (w 0x11b407fc89f026d 0x26a084c0211416 0xf1c427879f01da 0xd0c03f8109111e) (w 0x345b980f102b2 0x2dcc00880950022 0x4c4172809a8023 0x1fe2b686ef0cce)))) (q (q (q (w 0x10944ae4095814a 0x282c21880c68137 0x4942df85cd0136 0x9b42768081011e) (w 0x223c42988b1045a 0x2544578815115a 0x150c1768695014a 0x23e006854b0e4a)) (q (w 0x23c0fd807f0789 0x1fe0088b7301e2 0xdac07684ad08ed 0x3ec13180211416) (w 0xb5425382c5029a 0x15b41cc86fd0cce 0x2194425886f0a1a 0x23e435880b10da))) (q (q (w 0x3fc505409581ba 0x8604a888f0042 0x2dcc078801100fe 0x2b9c23184808023) (w 0x27427d844c80ff 0xb1c51540958a66 0x115c17f409b97ae 0x22fc12582c501d6)) (q (w 0x11c453a40a59042 0x219419f87890c2a 0x37404a89fa81bb 0x14244e740dd801a) (w 0x27427d8167047a 0x246204ec5330686 0xc6416385cd016e 0x21845158ae704aa))))) (q (q (q (q (w 0x1fc1638118816f 0xd0c05b8a2b03a2 0x3740068159013a 0x22742a0829080ff) (w 0x13ec43088c5105a 0x1a54321844d0136 0x150c29180950d52 0x37403f8a0b0a1a)) (q (w 0xb1411b407f801a 0x3ec246848300e2 0x2d9c1b580ed02da 0x202c43688651096) (w 0x199c28686fd10d6 0x13f43e840718ada 0x4a4164874f02fa 0x3b439d80f300a6))) (q (q (w 0x1a542b6866704da 0x4204ac54305da 0x86438c409b9412 0xe740e285f7072a) (w 0xa2450185470112 0x16b43c2855f0a3e 0x96c34181930a62 0x25cc3828a3510d6)) (q (w 0xcfc5bf878910de 0x21b4432884b06c6 0x942044cb3709f2 0x7b4298864d0512) (w 0x21244ef8a870176 0x218442c82dd0f0e 0x163442b8855100e 0x94204ec543144e)))) (q (q (q (w 0x2ec0f380dd8592 0x1e545438bd709da 0x1e743c987910f02 0x235207fc50d0d52) (w 0x19ba084c8bd0316 0x280c27680990402 0xbb451388cd118a 0x372085c90b0a86)) (q (w 0x1da402581e70432 0x42c18c8a8717ae 0x64c2af81091216 0x27413680ff04b6) (w 0x16342fd836316fe 0x13e428687610d52 0x2cdc044833f0e0a 0x2f5c59a85ba813b))) (q (q (w 0x213c44e84ed04da 0x2dfc04e88951126 0x1aa459b808906c6 0x13e42a182ed0a1a) (w 0xc64025824a8113 0x14343b080ed012a 0x115c0218262812b 0x92c256859701d6)) (q (w 0x21545b3836b058a 0x1bf413e809510ae 0x15b416a86670a1a 0x302021c543144e) (w 0x2a1c3b480670386 0x2274136816d01fa 0x282c0388043109e 0x1a54392809b0112)))))) (q (q (q (q (q (w 0x15b42a1854b0cce 0x4400685fb00fe 0x109458e404396e6 0x119429c4071947a) (w 0x83203fc3630876 0x20b2044c50d0dfa 0x6940d4881d0e2e 0x30607a8864813b)) (q (w 0x106412582c5022d 0x215442588070152 0x1b5c28686fd109e 0x68c04a40a98ada) (w 0x150c34a808901fa 0x218402f885a81bb 0x86408740eb9096 0x1da43b782cd0592))) (q (q (w 0x236c116831917ae 0x14343548821117e 0x9b42b6866701f6 0x3040758089108a) (w 0x3d65b980430136 0x111429980d706cd 0x35e2ea84f51412 0xd8c528811d09a1)) (q (w 0x364287828f0bca 0x17542228a0d11c6 0x24940d840c98192 0x2741dc80ce81ff) (w 0x199c07d835d00fa 0x14342b684070e6a 0x1f627a8a09088a 0x227444b87af1129)))) (q (q (q (w 0x13d406b80c900fa 0x4403685d51412 0x1f600680f516e6 0x14cc12d86f70cf9) (w 0x1f2416382968193 0x282a06bc4bb0cea 0x6941fb40a98152 0x22405283b9019e)) (q (w 0x3b431684c100e6 0x30428687350dfa 0x282c05680a91412 0x1ce5b9801100fa) (w 0x218203ec0d71095 0x1aa4425807d143e 0x37a03ec50d0ec2 0x4a415c81e30346))) (q (q (w 0x6c044c26d12b2 0x1d9c35140a5807e 0x172a054c3530982 0x3ca009c01307da) (w 0x2d8c28b40ad858e 0xa6429281be8183 0x16fc2dd82ef0162 0x150c1768a2705fa)) (q (w 0x2c606c85230c86 0x30628687610181 0x80c2dd85030161 0x9b436e84ed0436) (w 0x3a42a182ed0ede 0x102c20140b18c5a 0x10410d8058819f 0x1dbc36e80e3034a))))) (q (q (q (q (w 0x13c45740198032 0x1660d483748083 0xbe005802f0fe1 0x282c2ea808f10d1) (w 0x23e27b884b01da 0x298a06bc4711499 0x28b443840df885a 0x100a085c8690f12)) (q (w 0x1b343fd410d8382 0xfec0cd410f8fde 0x26ec2dd41178e0a 0x44451e87f70b9a) (w 0x171208cc54305da 0x282a092c99b1026 0x36417741278baa 0x1a6c4dd826d12b2))) (q (q (w 0x150c1768a270a46 0x26ec4f08188826f 0x1c1209dc7eb0fee 0x15fc3824143847e) (w 0x5463228704829b 0x1c120a9c9050e09 0x8ec382415d8c46 0x5964f3870482bf)) (q (w 0x1c120b3c2db0e09 0x1afc382417d88f2 0x23604687048313 0x1c120c7c9ed0e09) (w 0x8e4382419184ae 0x66617187048327 0x1c1202ec05d0e09 0x324382419b92c2)))) (q (q (q (w 0x39607287048193 0x1c1205bc0b70e09 0x1ec382405b80b6 0x67600587f080f7) (w 0x1fd43f1802f1001 0x5de2168176805f 0x13d20d4c9750c21 0x6ca0d5c4eb159e)) (q (w 0x33c1af82490532 0xd4405a860506fe 0x1d4c0ce84950932 0x1434534877b0d52) (w 0x1fec29087f50fc6 0x1ffc3fb82ab10ba 0x60c13f40cf801a 0x1ffc067850d0d52))) (q (q (w 0xbc1c240cf801a 0xbe3f588010632 0x12941fd899d0b51 0x67412286570a3e) (w 0x14341c2834b0ea6 0x200418c802f0ff6 0x1ffc3fb885d019e 0x1f9400682ab0fd6)) (q (w 0x123c0cb8280805f 0x147c52b894c819f 0x5820cbc48f0f06 0x12a409e41618032) (w 0x2a3c2db413d8ca2 0x71c04141af89f2 0x60439d816d01e6 0x24ac3f5886d10e2))))))) (q (q (q (q (q (q (w 0x20e0d185230d36 0x10b4241801d0549 0x19c3b188690256 0x5b4076811d007e) (w 0x202c3f588710e76 0x148c495850d0dfa 0x4ae155803d07b2 0x12fc256856f0b35)) (q (w 0x137c2d88b67060a 0x68c00d876308ae 0x47401f812900ce 0xf6439d816d01fa) (w 0xba0d8c2ab007a 0x1de40e741b5835e 0x6fe41b8384837b 0x1b3a0dec1bd0622))) (q (q (w 0x202c43588710106 0x2d9c24483488107 0x4cc3f187f50ff6 0xe1440880830626) (w 0x6d40de803d106e 0x20e01782ab07b2 0x143437e809b021d 0x2ac43d240838106)) (q (w 0x5dc5ae410f8486 0x5cc08780d90dc2 0x614419826d033a 0x7dc574830909f2) (w 0x4f401780831632 0xbc0418ae91632 0x13f42dd40838fca 0x1f943f5410f8a06)))) (q (q (q (w 0xd8c22a84e282ef 0xc8c3c481510806 0x202c50888110302 0xc020c0c87710d6) (w 0x100c43484130816 0x19c08e803f0ec6 0xac40e384c10c5a 0xf64436880b0a82)) (q (w 0x124c28f8ba4836b 0x12041b284250a16 0x1a6c15c80d9090a 0x7462a18a270a46) (w 0xd8c49a8455093d 0x21a4207840b02a2 0x4743b184030216 0xabc260862d00ce))) (q (q (w 0xb1c16781b503a2 0x3d409584690302 0x255443585fb0fd6 0x21b401780830ada) (w 0x582095c7e510e2 0xc4c07486330712 0x2844408837b0442 0xbb408785231256)) (q (w 0x18b20b0c26d0a86 0x18cc15881c70712 0x6c438c831503a2 0x58416382c90456) (w 0x233446d80f5016a 0x43c0c58801105a 0x24ac34d864305da 0x148c2a186a90e6a))))) (q (q (q (q (w 0x20c01785410a1a 0x4ae3f2812b04da 0x7fc1c8855f0ab1 0x10b43b48a630156) (w 0x9b4109819d16ba 0x7fc4ce85568303 0x9b40dac2130ed2 0x4ac27c808303ee)) (q (w 0x64316412b8fca 0x62c4008adb15f2 0x150c49582ed021e 0x7f200cc26d0a46) (w 0xc7446487cb023a 0x746435880b00f6 0x7440edc0910079 0x199c09582ab03a3))) (q (q (w 0xd520eec0830ada 0xfd415e84430722 0xfec207840b0c32 0x21a44ca8403126a) (w 0x4ac2fd81dd0216 0x2554377886b1016 0x1d8404188770ada 0xbc28686a9016a)) (q (w 0x7763f581fb10e2 0x1c149808d12d9 0x200420387e103b6 0x76e291892b0556) (w 0x15e0a580570981 0x15c3fb813f01ad 0xb2447b82ad055e 0x2a1c5eb804b03ce)))) (q (q (q (w 0x1bac27581db0632 0x14343b086a90a82 0x150c51385230c86 0x364090879c80af) (w 0x19c3168105007a 0x236c56d8af905be 0x20c400882d118a 0x148c495812b0556)) (q (w 0x48600e850a81af 0x229c05584df0b22 0x52c01f84bf120e 0x2a1c2a18a270982) (w 0x14343548bd70632 0x78e02f87fa827f 0xab4157826b027e 0x79c16488f7034e))) (q (q (w 0xc645438bd70096 0x15041ec805701ae 0x1d8435481dd0106 0x15e29186430a1a) (w 0x1bf446d86cd1139 0x48444940d78a1a 0x2ac1e584df0b22 0x2a1c2a18a27111a)) (q (w 0x4b426087610096 0x14343548bd70296 0x16453541218632 0x231c44b80fb00a6) (w 0x24ac0a5812d0242 0xab40d38543144e 0xb2447b826b055e 0x2a1c0f385230c86)))))) (q (q (q (q (q (w 0x1d8402586a917ae 0x35c0f183190a1a 0x4408640538a82 0x17ec02b805281af) (w 0x774095802f0106 0x1d8c0188a1a80a7 0x14e3f280528063 0x2c18489950421)) (q (w 0x4545ae40578fca 0xbc04181f70426 0x15e3f2805300ae 0x1234055856b0879) (w 0xe1c0e0853f08d6 0x12c0ce836b030a 0x1bf42a084a10632 0xb5436b850d0ec2))) (q (q (w 0x9f458f82130ada 0x6742a18a271636 0x156c0b48438822b 0xe441c9855f091a) (w 0x1bc405586d10a7e 0x6141c381c10996 0x190c28686fd033a 0xc642b686d70a46)) (q (w 0x84c58d811516ba 0x20c2fd8b1f03ee 0x15c01780530256 0x232431040538fca) (w 0x157c048803d00f6 0x28241d888770aaa 0x24ac28687610556 0xa840ab40578a46)))) (q (q (q (w 0x1dcc0d080650c22 0x203405185f301aa 0x54c10a83630f0a 0x47428986870616) (w 0xfec15f8869009e 0x13e43f580570806 0x1972032c053005e 0x1cec2448a63025e)) (q (w 0xe2c032803d085a 0x15c4348403126a 0x1504155886b0fd6 0x13e4291892b07b2) (w 0xf6402881da80af 0x29642a080190316 0xbb4136810f00a6 0x1f9402b802f0a86))) (q (q (w 0x1d843548a1e80af 0x24ac0e840658a1a 0x14c1ec80510a46 0x1ee3f582ab005e) (w 0x159419282250e31 0x18641c5840d057a 0x1ec4348403126a 0x1504051878914ee)) (q (w 0x1d84354858d0bf6 0x21dc435880b0a1a 0xf64029802f00a2 0xf203dc0570fca) (w 0x2be40cc862d003e 0x148c495880103b6 0x14c1ec80b900a2 0xd8a00fc2ab005e))))) (q (q (q (q (w 0x2f5c16380838756 0x2e428686a9003e 0x1ec02b802f00a6 0x57c2d5401f8fca) (w 0x15e2bb84170752 0x15541b189cd0ee1 0xbd203dc4f90762 0x2f424040b98af2)) (q (w 0x23421d855d035a 0x1312046c0070762 0x15742ab83910abe 0x7d206ac1ff017b) (w 0xf43d5849101c2 0xaec3b840e18556 0x113c1fd80b8822b 0x20c16382e70202))) (q (q (w 0x19c04340b98952 0x28c52d4101854e 0x1faa00fc053003e 0x2cdc1b140438086) (w 0x200441680948243 0x48401e818b113a 0x150c176810f1412 0x2dfc2fd85410556)) (q (w 0xbc021826d09f2 0x6d204ac053003e 0x2540fb826d1412 0x64021409589f2) (w 0x13e404a875f0a82 0x7da090c01f00a6 0x2543af81210302 0x25627c801f00a6)))) (q (q (q (w 0x150c176810f0439 0x1f9404a412184da 0x394042803c812b 0x202c43688650fd6) (w 0x2e7c3e740858fca 0x39600f87ef080e 0x1754013814501fd 0x2f5c41740279412)) (q (w 0x2dfc04182c705ce 0x3fe504809f02a6 0x200446680ed0005 0xe2a18a2704fa) (w 0x23dc3fb894701f1 0x12c16682c90186 0xc18c8a8717ae 0xf413e80ff09d6))) (q (q (w 0x1d843548541004e 0x289c29186430a1a 0x21407284a10a86 0x1f941558a09003e) (w 0x9e04a802f00a6 0x12e54381d30f7d 0x1efc167890d1359 0x30e28686a91002)) (q (w 0xe2402c82ad1379 0x3ec47b812d0252 0x1e8416682c90296 0x2f5c3da87a30f66) (w 0x12c06181870632 0x16342fd8541004e 0x190c495850d0d52 0x3942a18a270a46))))))))) (q (q (q (q (q (q (q (q (w 0xaac504801f010a 0x25401780530fca 0x160c00880ca804f 0x16603288008097) (w 0x9c02580110fd6 0xbc02987e5003e 0xd344bf80f2804f 0x4e400286588097)) (q (w 0xda40a380e701de 0x16291864309ce 0x1f9404f81530f49 0x20c2bc8a96810b) (w 0x141c28f8bc70b4e 0x61402e808509d6 0x150c51386150fca 0xc245748b1b06d6))) (q (q (w 0x1f94013819d163e 0x7c0178053012a 0x1ffc24782a2803f 0x15401e87e5004f) (w 0x7c08882ab003e 0x7c02a810c805f 0xd6a017c02f0fca 0xc5418981e10346)) (q (w 0x1a6c1c2881109e6 0x150c176810f0a46 0xc540a3405384da 0x72c33c84210cd6) (w 0x39c29585d314be 0x146434f869b01de 0x152c29184e70f06 0x674282848f04da)))) (q (q (q (w 0xaac3ff8799005e 0x1fd43f187eb0ff6 0xbe3f2801f00aa 0xcaa02ec957019d) (w 0x1e6459d880113c2 0x9fa042c2ab0ffe 0xffc400857500ba 0x7fc198405d891e)) (q (w 0x364581869d05f6 0x206c05f81f10d52 0xf404287c1062e 0xaac3ff879900ba) (w 0x1384400405d84da 0x1740ce848f032e 0x1fac15587ff0f32 0x1f94017801f00aa))) (q (q (w 0x1543f283d6805f 0x16ea017c02f003e 0x17618f80559666 0x21600f81110135) (w 0x2563c2895315d5 0x1eaa04fc66d005d 0x5e01e8491002e 0x22b440a80b50ce5)) (q (w 0xc5409887410d52 0x12c53d869312f6 0x27c00b826d12b2 0x3b40ba80950512) (w 0x15041558085007a 0x2b5c30b85fb0a0a 0x256419801f005e 0x282404a80530fd5))))) (q (q (q (q (w 0x21a204ac01f0a0a 0x1a6c17682c30362 0x150c33383d90e6a 0x170c057850d0a46) (w 0x27e00f85050556 0x2bac142842d0da5 0xf4076847f0f0a 0xbc56b82ab010a)) (q (w 0x2161638833003e 0x2824042847f0f49 0x2b5c4198095058e 0x2ba042c02f003e) (w 0x14e204ac01f0222 0x2fe1b185ef08c2 0x18b435480b5097d 0xf4076850d013e))) (q (q (w 0x254144809f8556 0xb240b340cf9412 0xf40768523013e 0x282404a82090556) (w 0xbc0ad8016813f 0x19ca00bc2ab003e 0x205418a83130e82 0x44c0258693115a)) (q (w 0x150400b826d12b2 0x3b430b85fb0a0a 0x77c1558095007a 0x7c017813506ca) (w 0x27c480853707b6 0x214017801f019e 0xb3c02940179412 0x12e282866d0f42)))) (q (q (q (w 0x141429b83db00a5 0x2fc1e4855a812b 0x254480857d0412 0xeec2ad404b8096) (w 0x56c480857d0412 0x1bbc26687a10cda 0x6ac216874505aa 0x1fac3f9804b007a)) (q (w 0x7c0428a09002e 0x72200bc2ab005e 0x14cc2c1819b0eae 0x1f9400f802f002e) (w 0x19b40c287a4802f 0x1f9456b883315d2 0x12e00b801f005e 0x24042be820900c1))) (q (q (w 0x2c64336800f02b6 0xbc3f2830915d2 0x19fa007c017003e 0x150c17685bb043e) (w 0x3e007804a802f 0x17ec3f580dd10c9 0xb34339404b805e 0x62c18a8053105a)) (q (w 0x12c136810f05f6 0x17ec00f85050a82 0xbb42918643001e 0x2982030c02f0a86) (w 0xb1c0048b9f11ce 0xf401686111152 0x3c37582ab00c2 0x1b5c00f836502ca)))))) (q (q (q (q (q (w 0xe02004c02f0ada 0x2c1848ae902fa 0xd8c2f9800902e6 0x25c428e8289066e) (w 0x2b5c0a187b70722 0x162c0ff85550fca 0x3c01786eb1056 0x3c01789fb003e)) (q (w 0x12c2004c1d9003e 0x1b742df811d084a 0xb62a182ed04da 0x242030c0f50fd5) (w 0x1f94042c7eb03ee 0xec42ad81ff005a 0x12a048c5231256 0x374400404b83ee))) (q (q (w 0x17ec2a081210316 0x12c136810f001e 0x256017854305da 0x13ac0ff85530059) (w 0x56c54b8610805b 0x9b457485bb0b9a 0x2443f2804b012a 0x1fc01e858b09d6)) (q (w 0xaac00f800f0012 0x12e017854305da 0x12a03fc1f700c1 0x7c007802f13f6) (w 0x54412081548097 0x24602583ad0ab6 0xb6005802d03f5 0x12e43f28b190129)))) (q (q (q (w 0x156c048802d007a 0x12c1d680090556 0xb63f280608013 0x2602583d30011) (w 0x2450a87b70a11 0x2600f802f0096 0x62025c0df10d1 0x24600780198a82)) (q (w 0x1f940c040958fca 0x6ac3f28b5c813f 0x3c00f8095013e 0x108a04ac54305da) (w 0x143c1f883f9132a 0x24ec00b85cd0c26 0x15542ad87ab09d6 0x12c2168391099a))) (q (q (w 0x15b416a809510d2 0xf4007858b0012 0xaac017801f0222 0x2563f281f68097) (w 0x1f94007801903f5 0x27e02580090033 0x2d7205fc7e500fd 0x33e0ce81810356)) (q (w 0x7c2a182ed0fca 0x27c05f800f0012 0x1ac225404b8096 0x1fac1ef84d102c6) (w 0xd3c19287e50366 0xb2416686b31256 0x104c091824f0e0e 0x21dc43487890216))))) (q (q (q (q (w 0x7c405886b10e2 0x2402581510122 0x54452d87e5001e 0x73446d404b8096) (w 0x43c0c5822b105a 0x484029864305da 0x9b428685230a86 0x150c17680ce80d7)) (q (w 0x2fc3f2800f003e 0x2402580198032 0x28ac0ad816a8097 0x12c088800901c2) (w 0x24204fc01f005e 0x1f9404f80098012 0x12c00f819114b6 0x29d204fc07f005e))) (q (q (w 0x2ce20183fb0166 0x2600487e5013d 0x27e299827b13bd 0x2ba2004c7e50011) (w 0x3c00487e5013e 0x26017801f0096 0x1f82025c8410109 0xc407681410682)) (q (w 0x12c13680ab1002 0x4443f281b7007a 0xec42ad80490abe 0x3c00f82ab000e) (w 0x1faa018c0090412 0x21a43f281110586 0xf6400f85050556 0xc404840498062)))) (q (q (q (w 0x1aa018c7e50092 0x14142fd802d0a82 0x7c017800f0062 0xb43d88910805b) (w 0xb6004801f005e 0xfac376402b8056 0xc6118891104ba 0x13ac28883db03e5)) (q (w 0xc643b281c3017a 0x84c129842d132a 0x8240ce8b5d0612 0xbc00f80950fca) (w 0xac0168009001e 0x3c0158018801f 0xbc004800f0062 0x5341b14009803e))) (q (q (w 0x4c0dd8107023e 0x5740c782151152 0x3e0b784f50dd6 0x7c00482ab005e) (w 0x242a0802500e6 0x92009c7e5003e 0x7c0048541030a 0xd8a009c7e50026)) (q (w 0xa43aa80d10bca 0xbc00484f50026 0x4da004c2ab003e 0x9c3fd803d0a42) (w 0x1ffc3fb87eb10ba 0x4e00482ab001a 0x660098a090319 0x2241c8820101ed))))))) (q (q (q (q (q (q (w 0x4b400d8737074e 0x5b439d80fd00ce 0x148c34d892b01da 0xaac01e854b0e4a) (w 0x150c176826d021e 0x13b405d87d0803f 0x2241648749074e 0x1cec0798389025a)) (q (w 0x1a6c49580ed02da 0x43c2a587250a46 0xc3c2a182ed04da 0x1434354809d016a) (w 0xc3c3fd40258212 0xa61a48810804f 0xab4133842b070a 0x173413c85bb0cfe))) (q (q (w 0xd844f98a3d06ca 0x202c2a182ed0b6e 0x21bc4b9886d10d6 0xae43488710012) (w 0x36c225874d0bbd 0x1cec133837d08b6 0x2994216801702da 0xaac30b802b007a)) (q (w 0x15b416a85231256 0x202c2fd854305da 0x24437897310da 0x45c539401790d2) (w 0x5c43b810b0806 0x25cc43788710fd6 0x152c392850d0dfa 0x5e00c80130012)))) (q (q (q (w 0x5844588131033d 0xbb4136810f103a 0x2bbc2dd402b8a86 0x150c176826d09da) (w 0x38c07481d4805b 0x1dd440286dd020a 0x24ac01688af120e 0xbb4136810f0a46)) (q (w 0x1aa405a802b0a86 0x1b72016c0090a1a 0x2ca425788150946 0x2d4015802d034a) (w 0x150c176850d0d52 0xae004854b0e4a 0x12fc04c83450edd 0x208446388cf02f2))) (q (q (w 0x9b4087854b0e4a 0xb6004854305da 0x185c01683d90055 0x46401e402b8bf6) (w 0x4c155802b1142 0xbb400b826d0032 0x2be2015c0090a86 0x2404e80b10182)) (q (w 0xb44838040805b 0x7c00a8024805b 0x27405a802d007a 0x1aa41558109018a) (w 0x4c2fd80090a1a 0x9c01580170032 0x6406b80170056 0x31c09680d28027))))) (q (q (q (q (w 0x1a6c07680fd0346 0x56136819d0a46 0x2ec00a87af0ff5 0x10c42dd854b0e4a) (w 0x150c17684ed0b7e 0x2d74019819d04da 0x2c7c04a84ed159e 0xbb4009819d16be)) (q (w 0x6e2009c0090a86 0x1f9400940178492 0x343f2813a8027 0x5b4052873a8033) (w 0x18200fc0fd01da 0x1f94012c0130222 0x75c5048868804f 0x1fac03080ed07b2))) (q (q (w 0xf440580130a0a 0x9e01387e50556 0xaac01c87e510b9 0x2ba015c50500a6) (w 0xd142a2402d9412 0x1fec39a8a9b039a 0x1fe430885cd0b76 0x147c01687e30fde)) (q (w 0x190c286811107b6 0x9b42a182ed0a46 0x141402982d1058e 0x4c013802b0012) (w 0x1fcc5998102805b 0xf42a182ed096e 0xf400f81a90556 0x1a6c49582ab005a)))) (q (q (q (w 0x141402982c70a46 0x1f9400980270056 0x1df2013c7e50306 0x7415c84830b6a) (w 0x203405384df0036 0x75c01f8869000e 0xf4076816d0e76 0x1d6c1ec818f004a)) (q (w 0x141427d82ab00fe 0x148c34d892b0e6a 0x9c43b886f1016 0x1fac004850d10e2) (w 0x1cc00940078026 0x81c00b872a8037 0x1f8c3fd87ef150e 0x4c282801b1002))) (q (q (w 0x2428687350dfa 0x187200bc2c905a2 0x1fec18c85611666 0x44401e801f1002) (w 0x14343b082ab002e 0x424291869b1256 0x14c16380270012 0x4c003802b0a0a)) (q (w 0xc341c340078fca 0x2540138009006a 0x5da003c7e5000e 0xa743994013801a) (w 0x24155899b024a 0x2b401e4017800e 0x6e15581110cea 0x1c3c2a480010729)))))) (q (q (q (q (q (w 0x6c2af8217051a 0x6fc18888430b0e 0x21bc435880b00e6 0x152c39285230d36) (w 0x178c28686a9016a 0x4c00b84f709d6 0x5dc003800910e2 0x2d9c22d85dc8003)) (q (w 0xc8c4e5874f0efa 0x202c00985fb07ce 0x143435480b510d6 0x21c40008877000e) (w 0x604a800910de 0xa2009c00d0291 0x1f8c3fa84950626 0xa8c59e885d0ffe))) (q (q (w 0x1f94155800d0002 0x6e0b880138026 0x13dc00083df06f5 0x1c41b8009002e) (w 0x7e41b8122803b 0x3c2012c01d0035 0x5c27b80251412 0x16a012c01b0012)) (q (w 0x206c3f982c70756 0x1f8c59d87c1006e 0x1f9428686a90fea 0x9c0c98402804f) (w 0x401287e5065a 0x1c004801709ee 0x743fd40258036 0x943f287fb00e6)))) (q (q (q (w 0x6c004801709ee 0x200200bc7e50306 0x1f94186401b8fca 0x400b8013006a) (w 0x4e00983b50012 0x22e200ec4b500b5 0xaac2ea8af9009e 0x2400b84f7000e)) (q (w 0x27a4026833a804b 0x1cec16f8067023a 0xaac012803d02da 0x148c49584f7000e) (w 0xf2012c009002e 0x227425085d50006 0xaac01280110007 0x2427b8017000e))) (q (q (w 0xf0c093402582b2 0x2f5c0a5805f097e 0x1c15580250632 0x13dc00985fb0002) (w 0x96004850d0d52 0x9e01280170035 0x4013805f0291 0x89c38c4025804a)) (q (w 0x12343ce824f0826 0xb7c05482c9003a 0x1f8401e80ed0266 0xaac03984070222) (w 0x141400985fb0002 0x24ac39a882d004a 0x143435480b50a46 0x5c00d801711b6))))) (q (q (q (q (w 0x17ec00383c28037 0xf40a480010026 0x9402f82ab0222 0x522003c0010036) (w 0x9402f800700e6 0x84a003c0010036 0x1ebc1da40138fca 0x5c00380350026)) (q (w 0x22a000c0010012 0x2cf418b87c1097a 0x343f587ff0556 0x1e0b887e50002) (w 0x266c092829b0ce9 0x5e3f280ca8027 0x68c0e2809902c1 0x148c34d84f300a6))) (q (q (w 0x9b4087854b0e4a 0x19ba00dc54305da 0x1dc04d401d87aa 0x1c2fd85831266) (w 0x8c00e40258002 0x289c291864309da 0x9b4087854b0e4a 0x76166854305da)) (q (w 0x2b9a011c7e50049 0x13ec0c481c90be2 0x1c29985830012 0x9629989a70002) (w 0x5a013c0950045 0x1a6c013826d01e6 0x160c011819d0a46 0x2c7a00bc001000e)))) (q (q (q (w 0xbec3f281a5003a 0x9c1368017068e 0x42c685230c86 0xd400385fb0c2e) (w 0x13dc00980230012 0x9400380090556 0x62003c001000e 0x24003854305da)) (q (w 0x24ac0348044802f 0x9bc27340198a46 0x88c0e3817f08be 0x272c0d986330e42) (w 0x1aa41a68323064a 0x8e2a18a270a1a 0x58c11180db05a5 0x17413782af055a))) (q (q (w 0x29dc00c8023058e 0x1fac02180a30f12 0x24ac28686a90b1a 0x17ec2a18a270a46) (w 0x21ac4058001002e 0x21b4004897310de 0x8e3f2800710ee 0x1aa45eb801b1001)) (q (w 0x74466401b8a1a 0x42400d8065105a 0x8c3f285fb0b1a 0x5c00480070002) (w 0x4e200dc095002f 0x9e43b782950cb6 0xdac18c8015000a 0x2c6c218827d0102)))))))) (q (q (q (w 0x28c05d85bb0b7e 0xc242768a65029e 0x1f941098b1f1632 0x5c01a819d0002) (w 0x1c942a182ed144e 0x9b400480070a96 0x112c02740058036 0x7842ea81b310d2)) (q (w 0x3cc15980e9007a 0x1a6c27b82ab09ce 0x14435880b0a46 0xd3419283231022) (w 0x21dc004850d0d52 0x38c31a4015800e 0x14343548a77079e 0x71404782b6802f))) (q (w 0x5c3c482510146 0x20441918325002a 0x142c682ab069a 0x148c34d850d0d52) (w 0x21b4435880b0012 0x56000800710ee 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16107651127),(1,2810206992347559017934477883863157941295570976),(2,126456320385079),(3,16980066359),(4,15772106807),(5,1761313),(6,16644522015),(7,75264487766638966628335730),(8,981897980946939935),(9,9335174021861546049650),(10,69520097077876165903122463),(12,3948044602131592912907),(15,1139547602573729809),(16,4746653365566620219455362654535711),(26,15704342561),(29,132506990575761),(30,14362787926),(35,2442101759366151978968425057591092927604711451),(40,139104932995150),(42,13651712112015071526962),(43,132506923425997),(44,9298280496322207547422),(47,68727060520992),(50,136897586749472),(54,986406528108871734),(55,1121520566727778418),(56,111834825873892274584051810),(58,65893172175685727096668191),(60,34759975013188160801030170),(61,5050916749441079879894717387341939),(62,616560335115751791075000582175),(65,136902889373810),(67,62567150450233997135175702),(70,8670987648570228383951),(71,38884584341005147117950902971840847895),(74,12482723873),(75,12212194965348715659298),(81,16174932113),(85,8389492795),(89,136905372786720),(91,623997044324473744316728524832),(92,338961285213533793600521621701396613521440),(93,13356005718149585920045),(97,76168156491464247265910816),(100,623997044324473761918780317810),(102,136350046027809),(106,71032730393680767435112491),(117,9298239979326978572320),(122,927843785537486879),(128,512544959402277899779556237334),(136,15503909071),(138,616566986015756821276210618482),(141,463918595677175822),(153,3209999211993493667871),(158,9335174026807401980018),(187,12482723870),(189,8043618185734082969631),(200,1121528813870243985),(206,704545),(215,76473745650167121278787699),(222,9335174015814231539744),(231,1121514518406971506),(264,581901339779394358797111902350),(265,138549069316129),(266,129207784562827),(282,8744693534779314937998),(288,1400975),(296,277328793864097631546246447120),(312,442401),(325,450647957179610338971116322833),(351,136905372598441),(353,36225803781362843976263949142540419103),(366,1135009372893020214),(374,3449203),(388,10604380193),(427,8855491099960185692214),(440,76171477040524195503800350),(445,2176968032515577339926),(461,1139547611030405333),(464,12175256455500821782538),(469,136903493353586),(516,9298280541963685331113),(550,9187564043226314358990),(566,409875398806208543),(596,136901345615986),(635,15705358563),(636,15436898419),(637,15705333875),(646,413),(652,66528238829624),(657,432),(662,3948067152569081397327),(664,132505379643537),(673,420),(677,416),(696,309519769796236659144075239438),(706,1085484072388919469),(729,118211392749703),(732,118211795402866),(736,8670902071378999722038),(746,8338914727845095194738),(778,16174686353),(790,17594266632214),(801,3547451),(811,1693419987324821559),(820,64684246675877801239207990),(840,12214255646),(904,187),(914,3416427),(962,837768498281513018),(975,409860003831472150),(979,9298244509318241452204),(980,963870386419859479),(984,16174686381),(1010,159),(1028,819735405792378934),(1032,3758489632),(1047,1135006073687965820),(1060,8634112154473641828406),(1070,1116992773749678110),(1171,132505379938511),(1179,8043618185727237677083),(1183,1441220604195176496),(1221,16980336852),(1226,13892722831),(1250,8486488679886760837327),(1251,96723363565939879458504734),(1268,124259512524914),(1281,517973337956999210),(1284,2072795),(1285,14362820694),(1325,1179681),(1334,138554371817644),(1420,10604478497),(1421,113260301500449),(1423,126454441230369),(1454,119857371365409),(1465,183),(1517,1441220604195110944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x1e1200bc7b10b09 0x249c15f80170952 0xb1c16787ab0756 0x340008005002a) (w 0x1754023803c802b 0x23c01088650c5a 0x2427b82ab002a 0x21b4435880b000a)) (q (w 0x560bb800710ee 0x1c155800d06e1 0x12a400b882e8037 0x16e40108927002f) (w 0xf406c84090baa 0x2044099837b048a 0x1400484f70556 0x760038001002a))) (q (q (w 0x20c20b82bf002d 0x1400083ab000e 0x5c0018020802f 0xaac061801d058e) (w 0x1400484f7000e 0x52001c0150036 0x5400d800300ca 0x54003801b00b2)) (q (w 0x249c4e240038fca 0x5e04a8002802b 0x176c12885690155 0x123c49f81eb0a32) (w 0x1f8c3fa80930cae 0xc2410980cd10ba 0x1d4c354858d0556 0x1f9401a819d0a1a)))) (q (q (q (w 0xc00480070002 0x29b200bc017001a 0xc24037803b0a62 0x2840318588803b) (w 0x46c2d58067046a 0x2d74296839907f6 0x28c30a8b1b003a 0x13dc58c8309163e)) (q (w 0x1f9401a819d02e6 0x2400380050002 0x1faa001c0170006 0x163f2800d0036) (w 0x176c12882170f4d 0x123c28f81eb0c0e 0x1d4c2c681950cae 0x271c122819d0a1a))) (q (q (w 0x1ffc3f187f51002 0x1aa400682ab10ba 0x2400380010a1a 0x322002c7e5000a) (w 0x200bca5b0322 0x6e00180050166 0x1f9422681910611 0x2427d801b0016)) (q (w 0x2600080050006 0x2400d800b002d 0x140008003000e 0x45b987e88003) (w 0x1f94002c00d0007 0x2602f8860800f 0x6bc005c00101d5 0x262a00bcb73000e))))) (q (q (q (q (w 0x120200dc0070736 0x364236803d00e2 0x212c00d88530f3e 0x1c2a182ed1092) (w 0x2c00087e9002e 0x19a200bcb730fca 0x844429817b027a 0x13dc3f4884b037a)) (q (w 0x1c00080170026 0x265400f87868037 0x216c00380170036 0x1f945b9800b0002) (w 0x216c50480088017 0x2416188528013 0x442587e90222 0x2dcc005850507b2))) (q (q (w 0x282403a40098fca 0x442581111416 0xd5c43040178016 0x2c004800f002e) (w 0x43488001000e 0x4138400796e6 0x413880068013 0x2e02b807a800f)) (q (w 0x16cc240843f1011 0x234429808701b2 0x10b406a8078801f 0x282c0058853126e) (w 0x212c4308319001e 0x1441b184f9042a 0x3402b800107b2 0x17042ae400b800e)))) (q (q (q (w 0x2c03382410ae2 0x144430831909f2 0x1c3f4800d07b2 0x402005c0011096) (w 0x45442980b90f52 0x2184425800b039e 0x341ec805700a2 0x1f9400080070fd2)) (q (w 0x3e02880b68017 0x4425800707b2 0x34348400b8016 0x2e000800b002f) (w 0x159c1d08269012d 0x2ec501854d05f6 0x6c17b80548037 0xa2c16381e70262))) (q (q (w 0xbb43928bdb0632 0x1aa443082dd0c86 0x148c2a1854b0032 0x212c424850d00a2) (w 0x215c42c8855100e 0x5200cc00d0002 0xa2c49b89e900da 0x1e1c00c801310c2)) (q (w 0x1c1ec800d0146 0x427b88591096 0x2e00086910016 0x1c1ec800f002d) (w 0x2dcc00580011096 0x1f2003c00104e2 0x45b9801101ea 0x240018005000e)))))) (w 0x7110fca 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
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
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h23 h32 h48 h55 h59 h61 h95 h97 h100 h108 h110 h112 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3980,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1032,(R u48 Z2016 48),Z3091⟩,⟨⟨Z335,Z4091,Z335,Z335⟩,Z1277,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3521⟩,⟨Z554,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3760⟩,⟨(R u32 Z785 32),(R (R Z1794 u97 97) u100 100),Z2793,Z3898⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4009,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1087 18),(R (R Z2059 u100 100) u112 112),(R (R (R Z3201 u46 46) u61 61) u64 64)⟩,⟨⟨Z403,Z4116,Z403,Z403⟩,(R u82 Z1325 82),Z2276,Z3595⟩,⟨Z621,(R u32 Z1512 32),Z2652,Z3800⟩,⟨(R (R Z828 u96 96) u112 112),Z1874,Z2898,Z3919⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4029 u23 23),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u95 Z1169 95),Z2096,Z3337⟩,⟨⟨(R u65 Z447 65),Z4147,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u95 Z1373 95),(R (R u110 Z2376 110) u112 112),Z3641⟩,⟨Z651,(R u127 (R u95 Z1599 95) 127),Z2700,Z3835⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u34 Z1911 34),Z2946,Z3940⟩⟩,⟨⟨⟨Z287,Z4049,Z287,Z287⟩,(R Z1229 u96 96),(R u110 (R u98 Z2148 98) 110),Z3460⟩,⟨⟨Z522,Z4167,Z522,Z522⟩,Z1429,(R (R u48 (R Z2456 u46 46) 48) u64 64),Z3716⟩,⟨(R Z748 u31 31),(R u98 Z1739 98),Z2755,Z3873⟩,⟨(R u18 Z971 18),Z1971,Z2991,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3984,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1053,Z2021,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z342,Z4099,Z342,Z342⟩,Z1288,(R u48 Z2224 48),Z3553⟩,⟨Z564,(R u95 Z1485 95),(R (R Z2616 u55 55) u59 59),Z3765⟩,⟨(R u48 Z790 48),(R u34 Z1802 34),(R Z2804 u114 114),Z3902⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4013,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1103 82),Z2067,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4122,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1334 82),(R (R Z2300 u46 46) u61 61),Z3614⟩,⟨Z630,Z1525,Z2656,Z3808⟩,⟨(R u18 (R u1 Z840 1) 18),Z1881,(R Z2908 u119 119),Z3923⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4033 u23 23),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u32 Z1197 32),Z2106,Z3384⟩,⟨⟨Z455,Z4155,Z455,Z455⟩,(R u32 Z1395 32),(R (R u110 Z2381 110) u112 112),Z3661⟩,⟨Z663,(R u32 Z1620 32),(R (R Z2722 u55 55) u61 61),Z3842⟩,⟨(R Z938 u23 23),(R u110 (R u98 Z1936 98) 110),(R (R Z2961 u123 123) u125 125),Z3944⟩⟩,⟨⟨⟨Z302,Z4055,Z302,Z302⟩,Z1242,Z2170,Z3467⟩,⟨Z529,(R Z1441 u96 96),(R (R u48 (R Z2461 u46 46) 48) u64 64),Z3724⟩,⟨(R u95 Z758 95),Z1754,Z2762,Z3877⟩,⟨(R u18 Z982 18),(R Z1984 u55 55),Z2997,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3994,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1069,(R u48 Z2029 48),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z347,Z4106,Z347,Z347⟩,(R u18 Z1299 18),(R u48 Z2230 48),Z3572⟩,⟨Z593,Z1500,Z2624,Z3786⟩,⟨(R u48 Z795 48),Z1852,Z2872,Z3910⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4017 u23 23),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1115 82),Z2080,Z3321⟩,⟨⟨(R u1 Z421 1),Z4128,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1349,(R (R Z2328 u111 111) u125 125),Z3618⟩,⟨Z634,Z1545,Z2673,Z3817⟩,⟨(R u82 (R u65 Z866 65) 82),Z1892,Z2912,Z3930⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4039,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1205 u23 23),(R Z2114 u97 97),Z3424⟩,⟨⟨Z497,Z4159,Z497,Z497⟩,(R u32 Z1401 32),(R u63 (R u48 Z2392 48) 63),Z3670⟩,⟨Z674,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2736,Z3854⟩,⟨Z953,(R u98 Z1944 98),Z2968,Z3950⟩⟩,⟨⟨⟨Z315,Z4061,Z315,Z315⟩,Z1254,Z2185,Z3493⟩,⟨Z536,Z1452,Z2512,Z3735⟩,⟨(R Z772 u111 111),Z1766,Z2776,Z3881⟩,⟨(R u82 Z998 82),(R (R Z2005 u111 111) u119 119),Z3004,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4005,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1077 18),Z2041,Z3195⟩,⟨⟨Z388,Z4111,Z388,Z388⟩,(R u18 Z1306 18),(R u48 Z2240 48),Z3578⟩,⟨(R Z616 u108 108),(R u32 Z1504 32),(R (R Z2642 u119 119) u123 123),Z3792⟩,⟨Z805,Z1866,(R (R Z2881 u55 55) u64 64),Z3915⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),(R Z4023 u23 23),(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,(R u95 Z1157 95),Z2089,Z3327⟩,⟨⟨(R u65 Z440 65),Z4132,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1367 u31 31) u59 59),(R u110 Z2364 110),Z3633⟩,⟨Z640,(R u127 (R u95 Z1594 95) 127),Z2691,Z3829⟩,⟨(R u82 Z903 82),(R Z1900 u97 97),(R (R Z2933 u59 59) u61 61),Z3936⟩⟩,⟨⟨⟨Z244,Z4045,Z244,Z244⟩,Z1215,(R u34 Z2125 34),Z3446⟩,⟨⟨Z512,Z4163,Z512,Z512⟩,(R u32 Z1412 32),(R u63 Z2399 63),Z3692⟩,⟨Z724,(R u34 (R u1 Z1669 1) 34),(R Z2749 u119 119),Z3861⟩,⟨Z966,Z1958,Z2977,Z3956⟩⟩,⟨⟨⟨Z329,Z4079,Z329,Z329⟩,Z1265,(R Z2196 u59 59),Z3500⟩,⟨Z545,(R Z1468 u31 31),(R (R Z2538 u97 97) u114 114),Z3741⟩,⟨(R u32 Z780 32),Z1789,Z2783,Z3885⟩,⟨(R u82 Z1010 82),(R (R Z2010 u111 111) u119 119),(R Z3017 u114 114),Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z3981 u23 23),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1043,Z2017,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z336,Z4093,Z336,Z336⟩,Z1280,(R (R Z2220 u108 108) u123 123),Z3524⟩,⟨Z556,(R u95 Z1474 95),(R u34 (R u18 Z2561 18) 34),Z3762⟩,⟨(R u48 Z786 48),(R (R Z1795 u97 97) u100 100),Z2794,Z3899⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4010,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1088 18),(R (R Z2063 u100 100) u112 112),(R u110 Z3220 110)⟩,⟨⟨Z404,Z4119,Z404,Z404⟩,(R u82 Z1328 82),Z2294,Z3596⟩,⟨Z622,(R u32 Z1513 32),Z2653,Z3801⟩,⟨(R u18 (R u1 Z833 1) 18),Z1875,Z2901,Z3920⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4030 u23 23),(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1178 u119 119),Z2100,Z3339⟩,⟨⟨(R u65 Z449 65),Z4149,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u95 Z1379 95),(R (R u110 Z2377 110) u112 112),Z3642⟩,⟨Z653,(R (R u95 Z1600 95) u96 96),Z2706,Z3837⟩,⟨Z917,(R u34 Z1917 34),Z2948,Z3941⟩⟩,⟨⟨⟨Z288,Z4051,Z288,Z288⟩,Z1235,(R u98 Z2151 98),Z3462⟩,⟨Z524,Z1430,(R (R u48 (R Z2458 u46 46) 48) u64 64),Z3718⟩,⟨(R Z749 u31 31),(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u100 100) u114 114),Z2756,Z3874⟩,⟨(R u18 Z972 18),(R Z1979 u55 55),Z2992,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3985,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1059,(R u48 Z2025 48),Z3112⟩,⟨⟨Z344,Z4101,Z344,Z344⟩,(R u18 Z1290 18),Z2226,Z3559⟩,⟨Z565,(R u95 Z1487 95),(R (R Z2619 u55 55) u59 59),Z3773⟩,⟨(R u32 Z791 32),(R u34 Z1810 34),(R Z2805 u114 114),Z3904⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4014,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1107 82),Z2070,Z3317⟩,⟨⟨(R u1 Z411 1),Z4123,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1341,(R Z2302 u61 61),Z3615⟩,⟨Z631,Z1533,Z2665,Z3810⟩,⟨(R u82 (R u65 Z859 65) 82),Z1882,(R (R Z2909 u119 119) u128 128),Z3924⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4034,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u32 Z1199 32),Z2109,Z3385⟩,⟨⟨Z460,Z4156,Z460,Z460⟩,Z1398,(R u63 (R u48 Z2385 48) 63),Z3663⟩,⟨Z664,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z2724 u55 55) u61 61),Z3847⟩,⟨(R Z940 u23 23),(R u98 Z1937 98),(R (R Z2964 u123 123) u125 125),Z3945⟩⟩,⟨⟨⟨Z305,Z4057,Z305,Z305⟩,Z1247,Z2172,Z3488⟩,⟨Z530,(R Z1443 u96 96),Z2488,Z3725⟩,⟨(R u95 Z762 95),Z1763,Z2767,Z3878⟩,⟨(R u18 Z983 18),Z1985,Z2998,Z3965⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3995,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1070,(R u48 Z2031 48),(R (R Z3121 u108 108) u123 123)⟩,⟨⟨Z353,Z4108,Z353,Z353⟩,(R u18 Z1302 18),Z2231,Z3574⟩,⟨Z612,(R u32 Z1501 32),Z2630,Z3787⟩,⟨(R u48 (R u32 Z796 32) 48),Z1854,Z2875,Z3912⟩⟩,⟨⟨⟨Z172,(R Z4018 u23 23),Z172,Z172⟩,(R u82 Z1120 82),Z2083,Z3323⟩,⟨⟨(R u1 Z423 1),Z4129,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1363 u31 31) u59 59),(R u110 Z2361 110),Z3619⟩,⟨Z637,Z1546,Z2678,Z3823⟩,⟨(R u18 (R Z900 u2 2) 18),Z1893,Z2920,Z3932⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4040,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1211,(R Z2115 u97 97),Z3437⟩,⟨⟨Z498,Z4160,Z498,Z498⟩,Z1403,(R u63 Z2394 63),Z3680⟩,⟨(R Z694 u46 46),(R u34 (R u1 Z1663 1) 34),Z2745,Z3858⟩,⟨Z961,(R u110 (R u98 Z1948 98) 110),Z2969,Z3951⟩⟩,⟨⟨⟨Z318,Z4062,Z318,Z318⟩,Z1256,(R Z2191 u59 59),Z3495⟩,⟨Z539,Z1453,Z2513,Z3737⟩,⟨Z777,Z1768,Z2779,Z3882⟩,⟨(R u82 Z1000 82),(R Z2006 u111 111),Z3007,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4006,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1081 18),Z2047,(R (R (R Z3198 u46 46) u61 61) u64 64)⟩,⟨⟨Z400,Z4112,Z400,Z400⟩,(R u82 Z1316 82),(R u48 Z2241 48),Z3579⟩,⟨(R Z617 u108 108),Z1506,(R (R Z2645 u119 119) u123 123),Z3793⟩,⟨Z808,Z1867,(R (R Z2883 u55 55) u64 64),Z3916⟩⟩,⟨⟨⟨Z194,(R Z4024 u23 23),Z194,Z194⟩,Z1158,Z2091,Z3328⟩,⟨⟨(R u65 Z441 65),Z4141,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u95 Z1368 95),(R u110 Z2365 110),Z3635⟩,⟨Z643,(R u127 (R u95 Z1595 95) 127),(R (R Z2696 u100 100) u114 114),Z3830⟩,⟨(R u82 Z906 82),(R Z1903 u97 97),(R (R Z2934 u59 59) u61 61),Z3937⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4046,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1218,(R u34 Z2131 34),Z3447⟩,⟨⟨Z513,Z4164,Z513,Z513⟩,(R u32 Z1413 32),(R u63 Z2401 63),Z3697⟩,⟨Z726,(R u34 Z1719 34),(R (R Z2750 u119 119) u125 125),Z3863⟩,⟨Z967,Z1959,Z2978,Z3957⟩⟩,⟨⟨⟨Z330,Z4081,Z330,Z330⟩,Z1268,Z2211,Z3505⟩,⟨Z547,(R (R Z1469 u31 31) u61 61),(R (R Z2539 u97 97) u114 114),Z3756⟩,⟨(R u48 Z781 48),Z1790,Z2787,Z3886⟩,⟨(R u82 Z1011 82),Z2011,Z3071,Z3977⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3982 u23 23),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z1044 u23 23),(R u48 Z2019 48),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z340,Z4095,Z340,Z340⟩,Z1282,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3525⟩,⟨Z558,(R u95 Z1475 95),Z2594,Z3763⟩,⟨(R u48 (R u32 Z787 32) 48),(R (R Z1796 u97 97) u100 100),Z2795,(R Z3900 u23 23)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4011,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1089 18),Z2064,(R u110 Z3222 110)⟩,⟨⟨Z405,Z4120,Z405,Z405⟩,(R u82 Z1329 82),(R (R Z2297 u46 46) u61 61),Z3602⟩,⟨Z625,(R u32 Z1515 32),Z2654,Z3803⟩,⟨(R u18 (R u1 Z836 1) 18),Z1877,(R (R Z2906 u119 119) u128 128),Z3921⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4031 u23 23),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1182,Z2102,Z3341⟩,⟨⟨(R u65 Z450 65),Z4151,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1391 u123 123),(R (R u110 Z2378 110) u112 112),Z3644⟩,⟨Z657,(R u32 Z1617 32),Z2707,Z3840⟩,⟨Z926,(R u34 Z1918 34),(R (R Z2959 u123 123) u125 125),Z3942⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4053,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1236,(R u110 (R u98 Z2160 98) 110),Z3463⟩,⟨Z525,Z1436,(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3719⟩,⟨(R Z750 u31 31),Z1746,Z2757,Z3875⟩,⟨(R u18 Z974 18),(R Z1982 u55 55),Z2994,Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3986,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1064,(R u48 Z2026 48),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z345,Z4103,Z345,Z345⟩,(R u18 Z1293 18),(R u48 Z2228 48),Z3560⟩,⟨Z588,Z1490,(R (R Z2620 u55 55) u59 59),Z3774⟩,⟨(R u48 Z792 48),(R u34 Z1811 34),Z2859,Z3906⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4015,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1109 82),Z2076,Z3318⟩,⟨⟨(R u1 Z417 1),Z4125,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1343,(R u110 Z2307 110),Z3616⟩,⟨Z632,Z1535,Z2670,Z3813⟩,⟨(R u82 (R u65 Z862 65) 82),Z1886,(R (R Z2910 u119 119) u128 128),Z3928⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4036,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u32 Z1200 32),(R Z2111 u97 97),Z3390⟩,⟨⟨Z472,Z4157,Z472,Z472⟩,(R u32 Z1399 32),(R u63 (R u48 Z2388 48) 63),Z3665⟩,⟨Z665,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z2726 u55 55) u61 61),Z3848⟩,⟨Z950,(R u110 (R u98 Z1942 98) 110),Z2965,Z3947⟩⟩,⟨⟨⟨Z307,Z4059,Z307,Z307⟩,Z1248,Z2174,Z3489⟩,⟨Z531,(R Z1445 u96 96),Z2499,Z3726⟩,⟨(R u95 Z764 95),Z1764,Z2768,Z3879⟩,⟨(R u18 Z985 18),Z1991,Z3001,Z3967⟩⟩⟩,⟨⟨⟨⟨Z88,Z3997,Z88,Z88⟩,Z1074,Z2034,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z377,Z4109,Z377,Z377⟩,(R u18 Z1303 18),(R u48 Z2235 48),Z3575⟩,⟨(R Z613 u108 108),(R u32 Z1502 32),Z2636,Z3789⟩,⟨(R u48 (R u32 Z797 32) 48),Z1855,Z2878,Z3913⟩⟩,⟨⟨⟨Z184,(R Z4020 u23 23),Z184,Z184⟩,(R u82 Z1121 82),Z2086,Z3324⟩,⟨⟨(R u1 Z424 1),Z4130,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1364 u31 31) u59 59),(R u110 Z2362 110),Z3620⟩,⟨Z638,(R Z1547 u96 96),Z2680,Z3826⟩,⟨(R u82 Z901 82),Z1894,Z2922,Z3934⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4042,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1212,Z2117,Z3439⟩,⟨⟨Z504,Z4161,Z504,Z504⟩,Z1404,(R u63 Z2396 63),Z3684⟩,⟨(R Z695 u46 46),(R u34 (R u1 Z1666 1) 34),(R (R Z2747 u119 119) u125 125),Z3859⟩,⟨Z962,(R u110 (R u98 Z1949 98) 110),Z2971,Z3953⟩⟩,⟨⟨⟨(R Z323 u23 23),Z4063,(R Z323 u23 23),(R Z323 u23 23)⟩,Z1259,(R Z2193 u59 59),Z3496⟩,⟨Z542,Z1455,Z2525,Z3738⟩,⟨Z778,Z1769,Z2781,Z3883⟩,⟨(R u82 Z1007 82),(R (R Z2008 u111 111) u119 119),(R Z3015 u114 114),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4007,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1082 18),Z2053,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z401,Z4113,Z401,Z401⟩,(R u82 Z1319 82),(R u48 Z2242 48),Z3589⟩,⟨Z618,Z1507,(R (R Z2646 u119 119) u123 123),Z3794⟩,⟨Z814,Z1868,(R (R Z2884 u55 55) u64 64),Z3917⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4026 u23 23),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u95 Z1160 95),Z2093,Z3333⟩,⟨⟨(R u65 Z443 65),Z4143,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1370,(R u110 Z2374 110),Z3637⟩,⟨Z646,(R u127 (R u95 Z1597 95) 127),(R (R Z2697 u100 100) u114 114),Z3831⟩,⟨(R u82 Z907 82),Z1905,(R (R Z2935 u59 59) u61 61),Z3938⟩⟩,⟨⟨⟨Z275,Z4047,Z275,Z275⟩,Z1224,(R u34 Z2132 34),Z3452⟩,⟨⟨Z518,Z4165,Z518,Z518⟩,Z1424,(R u63 Z2402 63),Z3703⟩,⟨Z735,(R u34 Z1720 34),(R (R Z2752 u119 119) u125 125),Z3866⟩,⟨Z969,Z1962,Z2989,Z3958⟩⟩,⟨⟨⟨Z332,Z4083,Z332,Z332⟩,Z1271,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3506⟩,⟨Z548,(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3758⟩,⟨(R u32 Z783 32),Z1791,Z2788,Z3895⟩,⟨Z1021,(R u48 Z2013 48),Z3085,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3983,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1046 u23 23),(R u48 Z2020 48),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z341,Z4097,Z341,Z341⟩,Z1286,(R (R Z2222 u111 111) u123 123),Z3546⟩,⟨Z559,(R u95 Z1484 95),(R (R Z2615 u55 55) u59 59),Z3764⟩,⟨(R u32 Z789 32),(R u34 Z1801 34),(R Z2802 u114 114),Z3901⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4012,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1094 18),Z2065,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z406,Z4121,Z406,Z406⟩,(R u82 Z1332 82),(R (R Z2299 u46 46) u61 61),Z3613⟩,⟨Z628,(R u32 Z1516 32),Z2655,Z3806⟩,⟨(R u18 (R u1 Z838 1) 18),Z1880,(R (R Z2907 u119 119) u128 128),(R Z3922 u23 23)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4032 u23 23),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u32 Z1196 32),Z2103,Z3372⟩,⟨⟨(R u65 Z452 65),Z4154,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1394,(R (R u110 Z2379 110) u112 112),Z3651⟩,⟨Z659,(R u32 Z1618 32),(R (R Z2721 u55 55) u61 61),Z3841⟩,⟨Z937,(R u98 Z1932 98),(R (R Z2960 u123 123) u125 125),(R Z3943 u23 23)⟩⟩,⟨⟨⟨Z300,Z4054,Z300,Z300⟩,Z1239,(R u110 (R u98 Z2161 98) 110),Z3465⟩,⟨Z528,Z1440,(R (R u48 Z2460 48) u64 64),Z3722⟩,⟨(R u95 Z756 95),Z1752,Z2761,Z3876⟩,⟨(R u18 Z981 18),(R Z1983 u55 55),Z2995,(R Z3963 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3993,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1065,(R u48 Z2028 48),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z346,Z4104,Z346,Z346⟩,(R u18 Z1297 18),(R u48 Z2229 48),Z3561⟩,⟨Z590,(R Z1498 u125 125),Z2623,Z3784⟩,⟨(R u48 (R u32 Z793 32) 48),(R u34 Z1813 34),Z2871,Z3908⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4016,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1113 82),Z2077,Z3319⟩,⟨⟨(R u1 Z420 1),Z4127,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1344,Z2320,Z3617⟩,⟨Z633,Z1536,Z2671,Z3816⟩,⟨(R u82 (R u65 Z864 65) 82),Z1888,(R Z2911 u128 128),Z3929⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4038,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u32 Z1202 32),(R Z2112 u97 97),Z3395⟩,⟨⟨Z486,Z4158,Z486,Z486⟩,(R u32 Z1400 32),(R u63 (R u48 Z2390 48) 63),Z3668⟩,⟨Z671,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2732,Z3849⟩,⟨Z952,(R u98 Z1943 98),Z2966,Z3949⟩⟩,⟨⟨⟨Z309,Z4060,Z309,Z309⟩,Z1251,Z2179,Z3491⟩,⟨Z532,Z1447,Z2511,Z3733⟩,⟨(R u95 Z767 95),Z1765,Z2769,Z3880⟩,⟨(R u82 Z997 82),Z1997,Z3003,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3998,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1076,Z2040,Z3177⟩,⟨⟨Z386,Z4110,Z386,Z386⟩,(R u18 Z1305 18),(R u48 Z2236 48),Z3577⟩,⟨(R Z614 u108 108),(R u32 Z1503 32),(R (R Z2641 u119 119) u123 123),Z3791⟩,⟨Z804,Z1860,(R (R Z2880 u55 55) u64 64),Z3914⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R Z4022 u23 23),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,Z1126,Z2088,Z3325⟩,⟨⟨(R u1 Z426 1),Z4131,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1366 u31 31) u59 59),(R u110 Z2363 110),Z3632⟩,⟨Z639,(R u127 (R u95 Z1592 95) 127),Z2682,Z3827⟩,⟨(R u82 Z902 82),Z1898,Z2932,Z3935⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4044,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1214,(R u34 Z2119 34),Z3445⟩,⟨⟨(R Z510 u66 66),Z4162,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u32 Z1407 32),(R u63 Z2398 63),Z3686⟩,⟨Z718,(R u34 (R u1 Z1668 1) 34),(R (R Z2748 u119 119) u125 125),Z3860⟩,⟨Z964,(R u98 Z1950 98),Z2972,Z3955⟩⟩,⟨⟨⟨Z328,Z4064,Z328,Z328⟩,Z1260,(R Z2195 u59 59),Z3498⟩,⟨Z543,Z1464,(R (R Z2537 u97 97) u114 114),Z3739⟩,⟨Z779,Z1770,Z2782,Z3884⟩,⟨(R u82 Z1009 82),(R (R Z2009 u111 111) u119 119),(R Z3016 u114 114),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4008,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1083 18),(R (R Z2058 u100 100) u112 112),(R (R (R Z3200 u46 46) u61 61) u64 64)⟩,⟨⟨Z402,Z4114,Z402,Z402⟩,(R u82 Z1323 82),Z2247,Z3591⟩,⟨Z619,Z1510,Z2647,Z3799⟩,⟨(R (R Z827 u96 96) u112 112),Z1872,Z2897,Z3918⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4028 u23 23),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u95 Z1166 95),Z2094,Z3335⟩,⟨⟨(R u65 Z446 65),Z4145,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u95 Z1372 95),(R u110 Z2375 110),Z3639⟩,⟨Z648,(R u127 (R u95 Z1598 95) 127),(R (R Z2699 u100 100) u114 114),Z3833⟩,⟨(R u82 Z910 82),(R u34 Z1906 34),(R (R Z2938 u59 59) u61 61),Z3939⟩⟩,⟨⟨⟨Z277,Z4048,Z277,Z277⟩,Z1227,(R u34 Z2137 34),Z3456⟩,⟨⟨Z519,Z4166,Z519,Z519⟩,Z1428,(R u48 Z2453 48),Z3706⟩,⟨(R Z747 u31 31),(R u34 (R Z1729 u2 2) 34),Z2753,Z3868⟩,⟨Z970,Z1965,Z2990,Z3959⟩⟩,⟨⟨⟨Z333,Z4087,Z333,Z333⟩,Z1274,(R (R Z2218 u108 108) u111 111),Z3517⟩,⟨Z551,(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3759⟩,⟨(R u48 Z784 48),Z1792,Z2789,Z3897⟩,⟨Z1023,Z2014,Z3087,Z3979⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2577934 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16241361010) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637749897) (lf 132505178595473) (lf 8389615731)) (node (lf 5301723143) (lf 8855234388183685070992) (lf 66526426767385) (lf 3342691)) (node (lf 118207768879239) (lf 102816283967642) (lf 106993846205060452603936802) (lf 1597603)) (node (lf 6509830169) (lf 15638077641) (lf 7584211051) (lf 14362894422))) (node (node (lf 2617434119) (lf 6862972516324592599178) (lf 12470386349580669698066) (lf 1056831)) (node (lf 97317584773263) (lf 8929061900174174208146) (lf 14832787659) (lf 117657408552976)) (node (lf 119309428007063) (lf 1515681) (lf 495453140528185382) (lf 16643981347)) (node (lf 319523) (lf 8634004080183119200394) (lf 132506789224625) (lf 13825253454))) (node (node (lf 110512261177481) (lf 61026049810471) (lf 14832804051) (lf 3195139)) (node (lf 10134659219) (lf 279253416822489110) (lf 15101305037) (lf 113259898847256)) (node (lf 10537361547) (lf 1679561) (lf 132506789404873) (lf 133052584837166)) (node (lf 1876141) (lf 4058707078566841499718) (lf 1099011914909499570) (lf 14362312790))) (node (node (lf 7453250302387237781643) (lf 62125695688721) (lf 119311441748167) (lf 3309875)) (node (lf 99516339658901) (lf 136901614280857) (lf 4722803383716721393744) (lf 113260167282716)) (node (lf 8117288054694580748428) (lf 118211393151111) (lf 130307900334251) (lf 12214829110)) (node (lf 8486322024707295297670) (lf 62128917192783) (lf 1990839) (lf 16242221170)))) (node (node (node (lf 1597575) (lf 58827026571307) (lf 132506252353737) (lf 8255332411)) (node (lf 96216999387271) (lf 32439284424723) (lf 136904298930391) (lf 3285391)) (node (lf 963870386017198226) (lf 12550840477) (lf 8929260084949279064226) (lf 14362632278)) (node (lf 53328528777233) (lf 15638012041) (lf 7449960551) (lf 15435874371))) (node (node (lf 13355786375) (lf 8633913991695749628042) (lf 14295916691) (lf 909407)) (node (lf 114910844559497) (lf 1482931) (lf 14765670602) (lf 128652524994576)) (node (lf 7969714099905612644488) (lf 581699) (lf 15638257863) (lf 100067235512366)) (node (lf 1368227) (lf 14027432139) (lf 132506722107568) (lf 131955220676686))) (node (node (lf 900812294652502150) (lf 4058562945784431820814) (lf 16443449557) (lf 3211529)) (node (lf 10403111059) (lf 828762948696850582) (lf 123709890928797) (lf 126454038577176)) (node (lf 837755303000948874) (lf 1876173) (lf 136905372803241) (lf 12214362166)) (node (lf 30239724216359) (lf 114912858300615) (lf 68727597867061) (lf 128657893703776))) (node (node (lf 95118293082253) (lf 11879702697) (lf 14430134423) (lf 3350935)) (node (lf 1237015) (lf 9150418326558640242840) (lf 123709890961617) (lf 126454307012636)) (node (lf 1812127759) (lf 8486466154191170060422) (lf 129758144512170) (lf 117660227125306)) (node (lf 7046766631) (lf 53331750395921) (lf 1117025763931635894) (lf 131956831289446)))) (node (node (node (lf 1335443) (lf 90068884532266470469812234) (lf 8855446076609906966728) (lf 4722929499901061333084)) (node (lf 113811198697607) (lf 92487031319405306755432466) (lf 123709622493337) (lf 83572547584016)) (node (lf 48929945346057) (lf 102266662387868) (lf 1876195) (lf 15435874339)) (node (lf 10805813393) (lf 13893214411) (lf 7449927727) (lf 16107724912))) (node (node (lf 11208417415) (lf 11611234445) (lf 16309182611) (lf 8658067577)) (node (lf 7674638256168252850312) (lf 1482901) (lf 14094516378) (lf 9664692240)) (node (lf 7969822190145161560200) (lf 1630403) (lf 15504007335) (lf 113261375242286)) (node (lf 10773348927599370633250) (lf 15906513101) (lf 549502933931933746) (lf 123159664394326))) (node (node (lf 5033517067) (lf 96218744414351) (lf 9003002018649834406036) (lf 3326229)) (node (lf 14161240211) (lf 66524279136281) (lf 6510338127) (lf 136349643374616)) (node (lf 88521223397517) (lf 47834058006599) (lf 9150634525732254580904) (lf 123157516910646)) (node (lf 100617059377319) (lf 114363102478534) (lf 1103514964915290292) (lf 15033401440))) (node (node (lf 1171471) (lf 16174686383) (lf 53332287348809) (lf 3293509)) (node (lf 47832447000599) (lf 549473243359494186) (lf 123709823844560) (lf 136349911810076)) (node (lf 423372451980984334) (lf 7047028807) (lf 1941613) (lf 128655343566906)) (node (lf 12416524455) (lf 123709085573325) (lf 576527280542384184) (lf 131957099724906)))) (node (node (node (lf 2617319431) (lf 102816082649227) (lf 8855446076609906933904) (lf 563017031416119388)) (node (lf 927837190414786694) (lf 102816619585683) (lf 136904298930329) (lf 100065222246416)) (node (lf 101715094462613) (lf 4228309039) (lf 1892455) (lf 16107044899)) (node (lf 123705863905425) (lf 15772278987) (lf 62129722695761) (lf 1015875))) (node (node (lf 84122371432583) (lf 15906250925) (lf 6241820755) (lf 8658034785)) (node (lf 5570224147) (lf 30239992635415) (lf 68725987057741) (lf 95667712540696)) (node (lf 3959660571) (lf 630851) (lf 66528037642343) (lf 15369355310)) (node (lf 1417385) (lf 1695823) (lf 16309313747) (lf 128657222615126))) (node (node (lf 13624270987) (lf 96768768655502) (lf 423386749323591750) (lf 3326245)) (node (lf 10182981059645284720658) (lf 12416639129) (lf 778319) (lf 95667980976156)) (node (lf 14832378013) (lf 127007486189767) (lf 4501501009324950700074) (lf 128655075131446)) (node (lf 127005875364007) (lf 113813011087502) (lf 2040023) (lf 15705350250))) (node (node (lf 5301739535) (lf 11879653521) (lf 53332287332377) (lf 3293523)) (node (lf 5838921751) (lf 12550824107) (lf 123709555343520) (lf 12214255651)) (node (lf 2214830105) (lf 14564270279) (lf 132507057873069) (lf 12483264570)) (node (lf 11879653513) (lf 132505178595529) (lf 16712016089) (lf 133057014022256))))) (node (node (node (node (node (lf 1138823) (lf 16644014200) (lf 1138823) (lf 1138823)) (lf 8560118009301034123400) (lf 132506252353741) (lf 8389615723)) (node (lf 5301985295) (lf 1466419) (lf 123709622509781) (lf 3211625)) (node (lf 118209782145171) (lf 1532085) (lf 106994141370980030466244642) (lf 13825064995)) (node (lf 6509830161) (lf 14027399305) (lf 7584211047) (lf 15033172035))) (node (node (lf 9597689991) (lf 8633913991695816810658) (lf 12470512450370236071954) (lf 1007727)) (node (lf 114909770817679) (lf 3825639475) (lf 14832787611) (lf 123154966773776)) (node (lf 119309428007061) (lf 1450145) (lf 495452590436827174) (lf 16644333688)) (node (lf 352291) (lf 6241755211) (lf 132506990739664) (lf 15369617486))) (node (node (lf 756688309946753158) (lf 61026049777679) (lf 16443416787) (lf 3293443)) (node (lf 10403094675) (lf 101717107859607) (lf 15101304989) (lf 117657945423896)) (node (lf 12550643867) (lf 1745097) (lf 132506789404841) (lf 136351119769646)) (node (lf 1876149) (lf 3468348217263261270030) (lf 2007157) (lf 15033213024))) (node (node (lf 24740957921293) (lf 11879702701) (lf 14564384979) (lf 3211577)) (node (lf 117108525703317) (lf 12416524441) (lf 4722803383716721393696) (lf 117658213859356)) (node (lf 2214813719) (lf 127007486173319) (lf 130307900137643) (lf 12482797626)) (node (lf 1384489) (lf 53331750412305) (lf 1892567) (lf 16644874360)))) (node (node (node (lf 1204363) (lf 32438747488267) (lf 123709085524113) (lf 8255266875)) (node (lf 113809185431687) (lf 63225878470707) (lf 123709622509721) (lf 3252619)) (node (lf 963870386017198214) (lf 12550774941) (lf 8929278099347788546210) (lf 15033172003)) (node (lf 88521223381137) (lf 8560262142083443769480) (lf 7449960527) (lf 15436636262))) (node (node (lf 10134610055) (lf 3288703019) (lf 133604958691475) (lf 909375)) (node (lf 6493974569610265067656) (lf 12148170901) (lf 120960373571738) (lf 131951059927056)) (node (lf 7969822190145161576596) (lf 614467) (lf 15638257831) (lf 102266258800686)) (node (lf 1400995) (lf 14832738507) (lf 1085497268139327664) (lf 133054732320846))) (node (node (lf 1812062219) (lf 4058562945234340462606) (lf 14564368533) (lf 3227913)) (node (lf 12013723795) (lf 1515577) (lf 123709890863261) (lf 128653061865496)) (node (lf 1286173) (lf 1876181) (lf 132506789159081) (lf 13087719478)) (node (lf 30239724199943) (lf 114912858300559) (lf 134706483601589) (lf 131956428636256))) (node (node (lf 774704907479523466) (lf 97318524493969) (lf 972895731106496662) (lf 3178821)) (node (lf 1677910023) (lf 1531963) (lf 123709890961569) (lf 128653330300956)) (node (lf 279240770828025870) (lf 1646665) (lf 1062978719843958954) (lf 123157785346106)) (node (lf 3825606697) (lf 62127843418129) (lf 2039929) (lf 133056342933606)))) (node (node (node (lf 1597587) (lf 102816082665643) (lf 8265082710607389065360) (lf 576529479968391276)) (node (lf 783705509597364358) (lf 100617462112403) (lf 136903762026649) (lf 85771570872336)) (node (lf 3246879176145877778452) (lf 4228341815) (lf 1908965) (lf 15436374118)) (node (lf 123705863938193) (lf 129206509478091) (lf 7449731119) (lf 16241279043))) (node (node (lf 13355901063) (lf 15906218155) (lf 8929188018558074372242) (lf 8658067569)) (node (lf 7674638256168252833928) (lf 2007221) (lf 1810525) (lf 85772107743256)) (node (lf 1269787) (lf 1663171) (lf 15503777959) (lf 117659421818926)) (node (lf 1384611) (lf 14027432077) (lf 549502933931802674) (lf 14362124374))) (node (node (lf 9597722763) (lf 792729753094504590) (lf 1761367) (lf 3178789)) (node (lf 14161436819) (lf 11511308765289616048152) (lf 794719) (lf 10201563160)) (node (lf 10805813403) (lf 56630687948871) (lf 9150666052578913616040) (lf 12214640694)) (node (lf 96218610196615) (lf 936862535504150670) (lf 1117027413064843444) (lf 15435874405))) (node (node (lf 1140973579) (lf 132503030849681) (lf 66526963769431) (lf 3342661)) (node (lf 3691175955) (lf 549473243359494170) (lf 1013430876934635680) (lf 10469998620)) (node (lf 423372451980951566) (lf 5973352521) (lf 68727060930667) (lf 131953878499386)) (node (lf 11342766217) (lf 132505178595533) (lf 576527280542253112) (lf 133056611369066)))) (node (node (node (lf 1543626759) (lf 129205167055019) (lf 8855446076609772716176) (lf 1056891)) (node (lf 1187857) (lf 133603213598867) (lf 136903761928345) (lf 102264245534736)) (node (lf 119307280507029) (lf 516151) (lf 61029808136231) (lf 16107462768)) (node (lf 15100813465) (lf 13893197963) (lf 132507057856721) (lf 1597564))) (node (node (lf 92919001325703) (lf 1417357) (lf 7852433491) (lf 8657969249)) (node (lf 3422773267) (lf 279253966913945638) (lf 53332555702301) (lf 100065759117336)) (node (lf 3959644179) (lf 11953940565911115726914) (lf 108807456308923179341512744) (lf 126455514972206)) (node (lf 1482921) (lf 61028331806791) (lf 16309313715) (lf 131955757547606))) (node (node (lf 11476885643) (lf 96218677297294) (lf 423386749323591702) (lf 3309863)) (node (lf 10182981059645553156114) (lf 16711622839) (lf 1843297) (lf 100066027552796)) (node (lf 10537312397) (lf 113812943986823) (lf 4501501009324950503466) (lf 131953610063926)) (node (lf 127005338427527) (lf 1712209) (lf 2039991) (lf 16107044965))) (node (node (lf 43433863553039) (lf 16174686377) (lf 66526426865689) (lf 3342675)) (node (lf 100615582834835) (lf 12550824091) (lf 1013430876934635680) (lf 12215148598)) (node (lf 2214830097) (lf 15638012103) (lf 130307900154029) (lf 13825065027)) (node (lf 15637815465) (lf 114912858284177) (lf 16712016057) (lf 136355548954736))))) (node (node (node (node (lf 1204359) (lf 1400875) (lf 123709085556881) (lf 8389615675)) (node (lf 96216999387275) (lf 32439284441139) (lf 119311441764505) (lf 3309929)) (node (lf 819738705199775878) (lf 1532077) (lf 133606435250403) (lf 13825761358)) (node (lf 18143888220177) (lf 15638143177) (lf 7584211023) (lf 15033983072))) (node (node (lf 10134560903) (lf 8633859947400709554314) (lf 14430150867) (lf 1007711)) (node (lf 114910844559503) (lf 7852204085) (lf 14832722075) (lf 15369109520)) (node (lf 119309428007049) (lf 12416589985) (lf 128108608643271) (lf 1015843)) (node (lf 417827) (lf 6241787981) (lf 132506990739632) (lf 126457662455886))) (node (node (lf 900803498022609030) (lf 4058562945784431853606) (lf 14295916693) (lf 3326211)) (node (lf 12013707411) (lf 12416639143) (lf 14832803997) (lf 123155503644696)) (node (lf 12550627475) (lf 1876169) (lf 128108608430249) (lf 11677958190)) (node (lf 1026919682631073954) (lf 4058707078566841499662) (lf 68727597867123) (lf 15369764960))) (node (node (lf 9887797121271134789642) (lf 97318524526737) (lf 14564384967) (lf 3277113)) (node (lf 810733705035423890) (lf 16711622825) (lf 4722803383716721328160) (lf 123155772080156)) (node (lf 2214813711) (lf 7896134315035445444742) (lf 129207851638955) (lf 13087752250)) (node (lf 3825541159) (lf 62127843434513) (lf 1892535) (lf 1876092)))) (node (node (node (lf 1335435) (lf 58827831894059) (lf 132505178546321) (lf 68727732084829)) (node (lf 113811198713999) (lf 63225610002451) (lf 119311441666201) (lf 3187075)) (node (lf 963870385950048390) (lf 1482909) (lf 827491) (lf 15033720928)) (node (lf 10805813401) (lf 1663051) (lf 7449960495) (lf 15704342595))) (node (node (lf 11208351879) (lf 11879686315) (lf 16309215443) (lf 778303)) (node (lf 7674566190327676371080) (lf 1515701) (lf 14765670554) (lf 133050571571216)) (node (lf 7969822186296669536392) (lf 680003) (lf 128108608413863) (lf 11677491246)) (node (lf 1466531) (lf 15906480331) (lf 1990771) (lf 136353267253326))) (node (node (lf 5033287691) (lf 97318524510351) (lf 16443482325) (lf 3244301)) (node (lf 14161207443) (lf 66524279136309) (lf 1008927826794610844) (lf 131951596797976)) (node (lf 51129237069837) (lf 1026937276964864194) (lf 9150666052579048063144) (lf 113261912113206)) (node (lf 56628540203047) (lf 114912858267791) (lf 136905641074869) (lf 133055940280416))) (node (node (lf 918828891648401546) (lf 132503030849705) (lf 1777753) (lf 3195205)) (node (lf 3691192343) (lf 32439015923739) (lf 123709890896033) (lf 131951865233436)) (node (lf 423355958903881742) (lf 5436416071) (lf 129758144315562) (lf 15369453626)) (node (lf 7046897705) (lf 53331750363153) (lf 66528305946681) (lf 136354877866086)))) (node (node (node (lf 873787397950750854) (lf 129204361732267) (lf 8855378520966094717072) (lf 576529479968391260)) (node (lf 927820697673220230) (lf 102816485367955) (lf 136904298930377) (lf 10939924496)) (node (lf 88520954929301) (lf 4228341807) (lf 1941733) (lf 15704342563)) (node (lf 15100813469) (lf 15772262603) (lf 1974385) (lf 16241942642))) (node (node (lf 13356032135) (lf 1450157) (lf 1744981) (lf 8658067553)) (node (lf 1812127763) (lf 1499191) (lf 68725987057749) (lf 10200834072)) (node (lf 1946378259) (lf 1728707) (lf 1044962122311188646) (lf 123156980039726)) (node (lf 1417379) (lf 15906611405) (lf 549502383035138098) (lf 15369683030))) (node (node (lf 10403045515) (lf 96768768688294) (lf 48934106587207) (lf 3195173)) (node (lf 7748434236364146507923) (lf 12416639157) (lf 6376054863) (lf 10469269532)) (node (lf 10537361557) (lf 56630687883271) (lf 1925227) (lf 15369420854)) (node (lf 127005338443943) (lf 114363102478478) (lf 2040051) (lf 15436914790))) (node (node (lf 1140973575) (lf 11879686289) (lf 53332287348761) (lf 3342667)) (node (lf 47832446984211) (lf 549473243359428634) (lf 123709823844512) (lf 11677319203)) (node (lf 423372451578298382) (lf 5973286921) (lf 68726792233005) (lf 133053390143546)) (node (lf 15637749927) (lf 114912858316945) (lf 576527279736946744) (lf 136355146301546)))) (node (node (node (lf 2617368583) (lf 129204361715851) (lf 1728595) (lf 1056879)) (node (lf 2951695242168969052172) (lf 8929061901273753084066) (lf 9150593986187843240136) (lf 13087408144)) (node (lf 88520954929289) (lf 516143) (lf 495453140528414790) (lf 16241279011)) (node (lf 15100813457) (lf 129206509461643) (lf 132507057856689) (lf 117661569302606))) (node (node (lf 92919001391241) (lf 1941677) (lf 6241853525) (lf 3162371)) (node (lf 5570256915) (lf 279253966913945622) (lf 68725987057693) (lf 102264782405656)) (node (lf 3959644171) (lf 1646787) (lf 108807751488355205353373736) (lf 128654538260526)) (node (lf 1876137) (lf 44535523106831) (lf 16309182643) (lf 133055269191766))) (node (node (lf 13624369291) (lf 1450033) (lf 423386749323493398) (lf 3309867)) (node (lf 86321931657363) (lf 12416622745) (lf 53332555800657) (lf 102265050841116)) (node (lf 14832345237) (lf 127008023060679) (lf 4501501008774590709802) (lf 133053121708086)) (node (lf 6715398561535624495238) (lf 53331750412365) (lf 1990887) (lf 16108003440))) (node (node (lf 3154239499) (lf 132503030800529) (lf 66526963769417) (lf 3318163)) (node (lf 118207768879251) (lf 12550758555) (lf 1859683) (lf 12482723875)) (node (lf 6509830173) (lf 13490512009) (lf 1067481769849749676) (lf 13826023502)) (node (lf 12416524425) (lf 132506252353743) (lf 16711884985) (lf 16107143280))))) (node (node (node (node (lf 1335431) (lf 32438747504683) (lf 132505178579089) (lf 8255332459)) (node (lf 113809185431691) (lf 63225610018867) (lf 123709622509769) (lf 3342697)) (node (lf 963853893275631750) (lf 1532061) (lf 8634112179769926238370) (lf 14362001443)) (node (lf 53328528777241) (lf 14564270217) (lf 7584210991) (lf 1876163))) (node (node (lf 11208302727) (lf 8633913990596238000266) (lf 16309199059) (lf 1007679)) (node (lf 97317584773261) (lf 522448346657734676) (lf 14161633435) (lf 126453501706256)) (node (lf 6789122479188201341064) (lf 12349472928) (lf 128108608643239) (lf 1335420)) (node (lf 811043) (lf 7315628109) (lf 132506990543024) (lf 128656685744206))) (node (node (lf 900812294115631238) (lf 4058562945784431853582) (lf 14832836821) (lf 3350935)) (node (lf 14161191059) (lf 12282290327) (lf 14832738461) (lf 15369175064)) (node (lf 12550627467) (lf 1745101) (lf 136905372803273) (lf 102266795671606)) (node (lf 1368103) (lf 4058707078566841466894) (lf 68727597867093) (lf 126458870415456))) (node (node (lf 112710479093899) (lf 132503030849709) (lf 14430134471) (lf 3309881)) (node (lf 954862087519248530) (lf 16711622809) (lf 4722803383716452892704) (lf 15369207836)) (node (lf 2214780943) (lf 8486430125394151096454) (lf 129758144512202) (lf 113262180548666)) (node (lf 2751782921) (lf 62128917192781) (lf 1761463) (lf 128658296356966)))) (node (node (node (lf 1597579) (lf 58827026554891) (lf 132506252353681) (lf 70926889558125)) (node (lf 113811198697611) (lf 92484965266054652776169490) (lf 136904298930389) (lf 3219847)) (node (lf 1253401) (lf 1417373) (lf 860261) (lf 1876131)) (node (lf 123705863938201) (lf 12175202411205714526218) (lf 7449927759) (lf 15705071722))) (node (node (lf 13355835527) (lf 1417387) (lf 14430134419) (lf 576527829895462974)) (node (lf 7674638256168252850316) (lf 12416622741) (lf 14765605018) (lf 136349106503696)) (node (lf 7969822190145161576584) (lf 811075) (lf 15504007367) (lf 13087653934)) (node (lf 1859747) (lf 14832771277) (lf 549502933931933778) (lf 13825441870))) (node (node (lf 2885902347) (lf 97318524477583) (lf 14832803989) (lf 3178773)) (node (lf 12013756563) (lf 66524279136297) (lf 6510338135) (lf 133051108442136)) (node (lf 414348759850450956) (lf 1630279) (lf 8855486620552901755048) (lf 117659958689846)) (node (lf 88859811084653856798556166) (lf 113813078204559) (lf 1117027414004498612) (lf 136354475212896))) (node (node (lf 918828892453707914) (lf 11879702673) (lf 53332287348821) (lf 3260741)) (node (lf 5838675991) (lf 67623924949019) (lf 123709622460577) (lf 133051376877596)) (node (lf 423372451980984342) (lf 5973286983) (lf 129207784521898) (lf 126456320278586)) (node (lf 11879653543) (lf 62128917192721) (lf 576527280542384216) (lf 15436054630)))) (node (node (node (lf 1105927) (lf 129205167038635) (lf 8855446076609906966672) (lf 576529479968325724)) (node (lf 927837190414786698) (lf 133603213615283) (lf 123709622395033) (lf 95667175669776)) (node (lf 84122774184073) (lf 516155) (lf 2007269) (lf 15704809578)) (node (lf 10805780625) (lf 13758980235) (lf 62129856946257) (lf 16644595832))) (node (node (lf 9740205152083657170950) (lf 11879686285) (lf 5973385299) (lf 8658034801)) (node (lf 3422740499) (lf 31339772698647) (lf 53332555767837) (lf 10939990040)) (node (lf 1946378251) (lf 1859779) (lf 1908841) (lf 11677769774)) (node (lf 1482915) (lf 8707854109071898132620) (lf 16443662547) (lf 126458199326806))) (node (node (lf 11476787339) (lf 96768768688270) (lf 48934106488855) (lf 3309861)) (node (lf 1220629) (lf 12416639145) (lf 778327) (lf 10940022812)) (node (lf 10805813397) (lf 118211393167559) (lf 4501501009324950700106) (lf 126456051843126)) (node (lf 100617059360903) (lf 114363102445710) (lf 2040039) (lf 15704342629))) (node (node (lf 3154255887) (lf 16174686381) (lf 66526426882073) (lf 3162451)) (node (lf 3691175943) (lf 4501284809600976371738) (lf 123709823778976) (lf 11678277678)) (node (lf 1318945) (lf 14027399367) (lf 132507057873101) (lf 136351925076026)) (node (lf 12416589993) (lf 123709085573321) (lf 16712114409) (lf 15704490090)))) (node (node (node (lf 4764852231) (lf 129205167022219) (lf 63227757764691) (lf 1056863)) (node (lf 2951695242168969052168) (lf 8929043885775664726162) (lf 9150562459341049888920) (lf 113259361976336)) (node (lf 101715094462601) (lf 1515697) (lf 495453140528414758) (lf 16241680498)) (node (lf 1008894837687255184) (lf 15772246155) (lf 132507057660081) (lf 123159127523406))) (node (node (lf 110511187435657) (lf 1433647) (lf 14564368595) (lf 3187075)) (node (lf 5570453523) (lf 279253966913847318) (lf 15101305045) (lf 13087473688)) (node (lf 10537361555) (lf 1679555) (lf 136905372803303) (lf 131953073193006)) (node (lf 1482925) (lf 61028197523471) (lf 133605898215603) (lf 136353804124246))) (node (node (lf 13624500363) (lf 26941189333009) (lf 423386199232135190) (lf 3277107)) (node (lf 99516339626131) (lf 16711622837) (lf 53332555800609) (lf 13087506460)) (node (lf 14832345229) (lf 127008023109831) (lf 130307900334283) (lf 136351656640566)) (node (lf 8486322021408760414342) (lf 53331750412361) (lf 1990871) (lf 16241279077))) (node (node (lf 3154239495) (lf 16174686353) (lf 66526963769369) (lf 3260771)) (node (lf 100615582834823) (lf 102816351084699) (lf 63229100089443) (lf 12483584058)) (node (lf 2214797329) (lf 14564335817) (lf 1080994217999302828) (lf 14362001475)) (node (lf 15637881001) (lf 123709085573265) (lf 1121530463204868280) (lf 136355683172466))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x201635182610e69 0x201e2c185850f49 0xf52404c37f0699 0x1cea405c3d906ee) (w 0x1cfa406c7e90b0e 0x203640685830b22 0x148a407c077048d 0xfd41ea4811839a)) (q (w 0xd3240ac08d1027 0x14e42f7448d891a 0x20662c1862e902f 0x202240dc3990951) (w 0x207e1eb881d8752 0x20861fa83fb0699 0x912411c21b04b5 0xf6c2734825839a))) (q (q (w 0x20a61a783d6904f 0x1fa2415c5370bdd 0xf62416c5810b12 0x834123481f903e) (w 0x20c623984e6905f 0x20ce0d6829b0029 0x20d61bd852d0aa1 0x18c441bc5390be9)) (q (w 0xd9c1f9834c9073 0x1642b6483b86ee 0x3b40b9483d84ae 0x210618d8181107f) (w 0x210e37083990dd5 0x2072422c3fd0b45 0x12b427a84f7087e 0xc1c3bc4847895e)))) (q (q (q (w 0x212e16e81c49093 0x13e2426c49709f1 0x1c2400a484f87fa 0x9ec19348518f02) (w 0x215620484f890a7 0x1bfc09f81410029 0x5242bc1430eca 0x5242cc7270f36)) (q (w 0x5242dc70d0f0a 0xd3237fc7650dfe 0xd7c1e8485d87ee 0x2176260885c90bf) (w 0x1232425c2e31095 0x76412a448d890a 0x218e1f8834c90c3 0x1e72432c4d70f81))) (q (q (w 0x4c0a4486789ae 0x13644334869801e 0xd34387801490cf 0xccc19a84a88e1f) (w 0x21b62f987ce90d7 0x21be3a586fb0029 0x1d443a784730ebd 0x21ce173813090e3)) (q (w 0x6c4331868f0ca9 0xc0c13481c48cab 0x21d625f834c8cc7 0x1d5437d86630e51) (w 0x1cca37dc2350e8e 0x1da43da87090cc6 0x1c9c4254663846a 0x71243bc3050fca))))) (q (q (q (q (w 0x1f94393874504c6 0x21ee300861490f3 0x21e643c82690e89 0x1c263da87090389) (w 0x71243ec66b0675 0x1962393c7e50e4e 0x12ba323c1b10c8e 0x86c12a46598736)) (q (w 0x2206282856890ff 0x1ff2441c4cf09c9 0x1d0a442c7af07fa 0x18cc31887fb04e2) (w 0x18d431887ce910f 0x18dc31d87ce9113 0x1b4c31986cc9117 0x113c0ae80e6911b))) (q (q (w 0x135c399488f8562 0xf4402c80929123 0xcc41b4489387ae 0x225e26b87b4912b) (w 0xf4419983ab0699 0x160c3c8489989ee 0x304447489b8f16 0x227e18b872a913b)) (q (w 0x136439848a1863a 0x22961cd84a89147 0x96a453c4d70f01 0x180431748a983b2) (w 0x169c11982549157 0x1eb2456c3fd04ce 0x135c3df48af89b2 0x1bdc39780149163)))) (q (q (q (w 0x1e742c787b69167 0x1df43828014916b 0x135c26987b08e0b 0x22e626987c6916f) (w 0x1f3445dc4ff0f91 0x134c3e248bd89a6 0x23062638160917f 0x230e047821904ad)) (q (w 0x16a2462c31d0491 0xe042a8483b9076 0x1fc2463c5a70b4a 0x962464c5890b06) (w 0x1ba2465c1d104d2 0x1fea466c76f0272 0x222e44587cb0c72 0x233e1bf83850b51))) (q (q (w 0x23463f8858d0e7d 0x23442c385810e79 0x1742b6850a91a3 0x11cc3a148d3801e) (w 0x16343e448d58e66 0x8f42b648d78e6a 0xec42bf48d9845e 0xd1c20d48db8a2a)) (q (w 0x17142f948dd8686 0x23861b183d691bf 0xba2471c20d05e9 0xbca472c1b9037e) (w 0x18942d848e78516 0x1562475c4ff11d3 0x16943e548ed8ae6 0x18a431288ec91df)))))) (q (q (q (q (q (w 0x16941d8857c91db 0x23c60de81ff0b52 0x23ce198833508d5 0xe441e7848d08d5) (w 0xf3e21780fd0962 0x17ca47ac41d0b5d 0x15cc30848f788fe 0x23ee47a84b091f3)) (q (w 0xf6247ec28b0b61 0x111c23548ff86c2 0x240e15683109203 0x15f2482c3db07ad) (w 0x177c3f549078a2a 0x17743de49098bc6 0x20da484c9090f6e 0xa2c16048378c3e))) (q (q (w 0x2436102824a9217 0x18b4314820d0495 0x24461178224921f 0x15c48849138602) (w 0x1a3431e49158602 0x6c40008653122f 0x246e104820f1233 0x92a48ec5370be1)) (q (w 0x7140f1891b9236 0x216c00b83050606 0x1dac48a8055028a 0x1f34487828d050e) (w 0x1e0c3e1870d0f8a 0x8fc038862d0c52 0x243e2698283034a 0x243e48784d30f91)))) (q (q (q (w 0x243e48785df116d 0xaea48fc3cb0b51 0xafa487c62d121e 0x5141e786c501da) (w 0x13643cf87850c5a 0x248e47e876a9243 0x244047885b1242 0x1f3426c85c50f3e)) (q (w 0x134c3e887350f9e 0x22fc2ec85df117a 0x243e4878625116e 0x23b42be85a70f95) (w 0xc04102824d045e 0x23a4141828b0ed6 0x22fc25883910796 0x17643e785c50f92))) (q (q (w 0x216c21787cd0fa2 0x13643cf808f0122 0x177c45e84d30e6a 0x23a648781cd116e) (w 0x23b60a288e70ed5 0x23c42d88e90266 0x1f3426c879f0122 0x22dc2ef84d30e6a)) (q (w 0x18b4312890f039a 0x22dc2f188b891d3 0x175c3df48e991d2 0x24243e087b70b8a) (w 0x1d442f388b6921f 0x246a474c8e909a6 0x1dac0a28015002e 0x18b4314828b051a))))) (q (q (q (q (w 0x1f0c3c1870b00e2 0x16c402a870d0f0a 0x23b442d47838c4a 0x23b6099862d0c4a) (w 0x24439a81cd0f05 0x1e7c27f805511da 0x24543b5478389b2 0x18942d882830516)) (q (w 0x23b63e484ff0e1a 0x23b4048808f10b5 0x13643cf8783079e 0xb3c16682d10d8a) (w 0x1f3c3e387cd0b8a 0x17642f185df0ea2 0x1f443e488b70bce 0x1e0e47487850f8a))) (q (q (w 0x1efa474c387008d 0x1eda476c7ed0bc6 0x23b647685d70bb2 0x24562ea85d90f79) (w 0x24543ff85df0f7d 0x1d3c2f087bc9237 0x179c2ef875c9243 0x134c3c149219242)) (q (w 0x18fc31e80008f07 0x18fe1bb88948c7b 0xb04168828b1235 0x13fc2ac4925857e) (w 0x23de16888f6924f 0x16a2494c5730c2d 0xcc1eb492b84e2 0x24be2e285b2925b)))) (q (q (q (w 0xafa498c28b05e1 0x18fc1ea493385a2 0x81417a463f87b2 0x8b4113493584ae) (w 0x133249bc25b04b2 0xa0c15e49398882 0x6a40d5825a9277 0x157249bc937127b)) (q (w 0x6ec188493f89fe 0x187c30a49418372 0x250e25684b30c4a 0x1f3c2e2862511e9) (w 0x23d62ef87cd0bb2 0x5ac12d80770e69 0x21b24a2c0e90062 0x11b424686c505a2))) (q (q (w 0x18b430f894508d6 0x1f3c2f387510f0a 0x13643cf83610bb2 0x25160e682be90db) (w 0x1004351817b10d9 0x155c10285730f96 0x171431486250aba 0x177c3e685d90f9e)) (q (w 0xd841ec838d07ae 0xf641c884d90f3e 0x51c372885b06c2 0x250c09981450286) (w 0x1f342ec87cf0b8a 0x13643cf88f50bbe 0x1f3c3e685c51246 0x18943e887c90ea2))))))) (q (q (q (q (q (q (w 0x22fc2ec85e70f06 0x178c45c85df117a 0xb442f94783916e 0x1e0e269878290db) (w 0x15fc45cc3f90699 0x119c21283b507a2 0x5245ec4b1095e 0x92a45fc02b0192)) (q (w 0x12cc30848f5839a 0x1422233c4670952 0x1842491c1af0a22 0x1742b74943897a) (w 0x15c4309494780b6 0x252e1cc83d89293 0x1f324a6c5710c2d 0x17642ef87cf0b8a))) (q (q (w 0x189430f8466929f 0x159c2b887d1129e 0x248c26c879f0732 0x178c26987850bbe) (w 0x12a2233c783116e 0xfe41a684251202 0xf4445f83b111b6 0x159c119846707b2)) (q (w 0x1e7c4a383990ade 0x178c2ef84d91246 0x1c343c28783116e 0x22f2233c4d30f8a) (w 0xe642b785670466 0x1c362f185df1246 0x16942d383810825 0x1c3426c879e917b)))) (q (q (q (w 0x1e0c3c287c508ce 0x1642b7446789a6 0x119c45b478380ae 0x22de0e6824888cf) (w 0x96245fc1cd0575 0x86c12b4901806a 0x254614582ba929f 0x254e3a885db0f9d)) (q (w 0x25562ed85d90e9d 0x14224abc28b0b69 0x14224acc5d70baa 0x12c24adc5e10bca) (w 0x23d24aec145085e 0xaf24afc62d0c52 0x258e168896181da 0x4c24680fd08d5))) (q (q (w 0x259e14582bc92cb 0x25a623580e9057d 0x95a4b5c1450959 0x95a4b6c22f046a) (w 0xc40ef496f83de 0x25c612b825b03de 0x10ca4b9c05b04b5 0xfe41eb49758886)) (q (w 0x23b427f891a92ef 0x25ee2a085a292f3 0x25f631486250ab9 0x25fe19983350961) (w 0x25f233bc68d0ced 0x17143d7468d871a 0x217625f885c92fb 0x13c24c0c4f509f2))))) (q (q (q (q (w 0xe64258498387fa 0xc040d58912930b 0xdf41bd82029227 0x2626102855a930f) (w 0xd324c5c5c30be1 0x120c243898d8722 0x264621684b0931f 0xd324c9c35f07b1)) (q (w 0x130425449958982 0x266629c85f0932f 0xf424cdc4470699 0x7ec2a8499d86ae) (w 0xd324cfc5a30b4e 0x24ca4d0c483090e 0xff42d349a38c5a 0x269e24a834c934b))) (q (q (w 0x11aa4d4c3790699 0x34c25649ab9342 0xeac25649ad8602 0x26c62b88610935f) (w 0x12844d549b38b46 0x12fc4ca49b58756 0x26e603d8246936f 0x268a4ddc2cb0579)) (q (w 0x262c22849a3839a 0x26f61cc83d09317 0x26fe312861f0c2d 0x236a431c3f710c5) (w 0xff41e848db847a 0x1afc35b80149383 0x270e15683268d6f 0xcec00089170cd5)))) (q (q (q (w 0xa1414489188cd7 0x246615985d2922f 0xd320d9c1b30029 0xebc27a49c58812) (w 0xd1c24f89c789f2 0x98412449c98682 0x273611a83269397 0x273e27b837f09e9)) (q (w 0x1cca4e8c43f0951 0xda24e9c73109aa 0x14442834987930e 0x6f4020834c8a0f) (w 0x27561f784e68083 0xd4c39888631379 0x1ce439785050e76 0x1dc34c49d7869e))) (q (q (w 0x12c24edc72913b3 0x3bc0b749af935e 0x101427b49dd89ae 0x178c28449df833a) (w 0x4e44ee45098bbe 0x12a402e83a093c3 0x64c20a49e3895a 0xd1c1a184f109ea)) (q (w 0x15f61da857c93cb 0x16922b2c5650601 0xf841e249e784f6 0x15cc2ab49e98b0a) (w 0x16a24f5c6030b02 0xc5c0b749ed8a7e 0x125c248834c93df 0x269e24789a693e3)))))) (q (q (q (q (q (w 0x15f24e2c4031389 0x27ce2d485a30472 0x20741a683b10ad5 0x1e40b8456b86fe) (w 0x27de09c816e93eb 0x5ec35949f9862e 0x8c02449fb8d22 0x96a024c0b3015e)) (q (w 0xb444940af92de 0x1541ea496f87ae 0x7f402349fd80ba 0x27fe406862e83fb) (w 0x1172500c39f0add 0x1e40b94a0381e2 0x281e3188744940b 0x5ba504c0f908b9))) (q (q (w 0x139a505c31b01f2 0x11fc2714a0d87be 0x284613c8326941f 0x1b62509c4b309c5) (w 0x12f42714a1582fa 0x286636c817d142f 0xcea50dc58f0c5d 0x181431746738ce6)) (q (w 0x131450a84e2943b 0xc6c3944a158966 0x288640b873e943f 0x1cfc40685390a39) (w 0xc6c4b04a238e76 0x28960c184e692c3 0x80a513c4fd0a39 0x66c27a4045808a)))) (q (q (q (w 0x212e42583269453 0xf02510ca210e75 0x28a435c4a2b86a6 0x235423b8735145b) (w 0xd4c3984a2f88da 0xbc1e84a319446 0xf6c2704a3387aa 0x16a40ff8326946b)) (q (w 0xff45194a3784f6 0x119c46a8a149473 0x177c25484bf0e6a 0x11dc5164a158baa) (w 0x28243944a2d88da 0x28f639988d51477 0x1cd425f8a2d1475 0x1cc44e98353147a))) (q (q (w 0x1ccc3a18a150732 0x1cec2f085df0baa 0x17543a14a158bba 0x285650a8a3b940e) (w 0xda61e88a3306d1 0x117251fc48909e1 0xeb42544a4181de 0x1cbc50a834d076a)) (q (w 0xd4c22c4a158e72 0x12f40be84e49487 0xed41d884f0948b 0x2926213834c948f) (w 0x212a525c38d0781 0x60434b86b904fe 0x1ce437b81770306 0x212e46a84e28def))))) (q (q (q (q (w 0x290a526c17709cd 0xda439889d3145e 0x1cbc1d683b50762 0x28be3a187330e76) (w 0xb44527c19b0d71 0x28bc5244a518e52 0x285420e872f0e72 0x28562ea85df0bba)) (q (w 0x1d12517c0ed02dd 0xe4c1b44a538c66 0x295e1a6886314ab 0xcea4cbc395132d) (w 0x28d41b446718ce2 0x14e431b85ee946b 0x148c0f4853c94b3 0x9fc34b41e98a3a))) (q (q (w 0x51c2584a5b8306 0x14e423b85ee94bb 0x206c25f873494bf 0x1ca2530c733099e) (w 0x6e44634a6381f2 0x296e39c86f714b6 0x28b4532c3531411 0x1d0c2f08729097e)) (q (w 0x177c39987310baa 0x292c2544a2d8e76 0x13dc22384f89497 0x29a625f881a94cf) (w 0xd4c51e4a2d945a 0x1cec2ef87330baa 0x12cc51a4a3d8bc2 0x28f4398881b0732)))) (q (q (q (w 0x28b439a88d50e5e 0x28c2516c5df0baa 0x12a427e83af06d2 0x1cec39783950ace) (w 0xebc2544a318e66 0xd34518899f0752 0x28543978739145a 0x28b62ea87430bbe)) (q (w 0x119c4e98a6114ad 0x177c516872f0e72 0x17742ea8743140e 0x28c6319862e945b) (w 0x28d618d82db0e51 0x248a51ec0790d2d 0x6bc2834923866e 0xa860d682a08a0f))) (q (q (w 0x7820eec1a903b9 0x145c2e841e18352 0x142e0d7850a8ba3 0xa7a1b2c33106c9) (w 0x6ac110429f835a 0x88e0d582228443 0x892113c1ab044d 0xcd421942258356)) (q (w 0x77e0d481de8867 0xd9a41ac5131069 0x145c2e743678662 0xa760d6829c8b9f) (w 0x8a22e9c5170ba5 0xccc1d042298356 0x2076199881c8743 0x153a2a6c5130a99)))))))) (q (q (q (q (q (q (q (w 0x144c2a9454f8a26 0x15fe28a857e8aa7 0x25d22a8c5130aa1 0x6bc4ac4975866a) (w 0x256e0d7895a92b3 0x142248cc44d1231 0x143c29d4509835e 0xe3e195838e8a77)) (q (w 0x14f2108c1a30421 0x694148453d8a1e 0xa3e0d2828e8523 0x1082211c32d0845) (w 0x6840e74421865a 0x14060d38500839f 0x2102281c1a70a05 0x18e447b484189a6))) (q (q (w 0x24460d5891091ef 0x275249ec93d12e1 0x25fc38649718c76 0x275618989248e1b) (w 0x261a471c60511c5 0x13244f249878662 0x234e0d788d293cb 0x258a189c3130581)) (q (w 0x25fc1e749638636 0x295e18d82bc879f 0x2782530c4cf08b9 0xccc4da49e1862e) (w 0x29ae26c89f4936b 0x20ea269c4d302dd 0x11d4501483b8662 0x29be451817294db)))) (q (q (q (w 0x2538c89102e5 0x191400046438c86 0x632080008c8b 0x6c2320c6530361) (w 0x19b419d41b18cae 0xcee337833a8ca7 0x194a000c68f0001 0x1a2c32546538d1e)) (q (w 0x195e344867e8c97 0x19e219dc6890675 0x19f4321466d8cfa 0x19be33e86708c87) (w 0x1912328c6690ca1 0x6a400a46458cd2 0x6de0db80148353 0x520d7c1af0029))) (q (q (w 0x6b400a41ab8356 0x6d60da8014835b 0x52334c7130029 0x1c6c00a46718e3e) (w 0x19f636b80148cf3 0x5233fc7230029 0x1a5400a46898e2e 0x1e00381c4802b)) (q (w 0x712006c00d0389 0x1c040e240118022 0x14061978500838b 0x1402281c32f0a05) (w 0x143428145018a1a 0x1a2e19b85068a07 0x20d2285c5110a15 0xcdc4ac468f83ea))))) (q (q (q (q (w 0x1b5e19b895a8d2b 0x142228bc5171231 0xcdc0d74509866e 0x7163c381c4835f) (w 0x19c2334c78b0cd1 0x1e4433c46718f2a 0x19f636f867c8cf3 0x1a2233fc7970cfd)) (q (w 0x1a7400a46898f1e 0x1c0626b8a0a802b 0x27a218ac31511c5 0x16c469471389a2) (w 0x1c6e0bc89e08e2f 0x282238fc18314d5 0x1354521472389ae 0x1ce43978a48906b))) (q (q (w 0xe542b348d3945a 0x285446985b911c7 0x16243174919945a 0x6e42a885a892b3) (w 0x267c4adc9070472 0x3400381ac93c3 0x19b6336866093d3 0x282600580d11225)) (q (w 0x1982505c07914e1 0x277435c46618c86 0x28b607c845a942b 0x116a521c0f108b5) (w 0x294c39f4a4981de 0x29ce1c8836894a7 0x28560bb819b1429 0x170407882d11275)))) (q (q (q (w 0x260424884490d72 0x1cbc2838739142a 0x1ccc2f087291232 0x109c2ea87430bbe) (w 0xc6c099891913c6 0xd3425f8427095a 0x1784394872f0e72 0x281e50387429277)) (q (w 0x1d1450ac6030c5d 0x1cf42c483f113a6 0x178450f85df1232 0x1a5c07c8a0a9233) (w 0x1cc40bb849f0332 0x246453984f709e2 0xd1c51d84c1143e 0x175439487331276))) (q (q (w 0x1cec39785e10bbe 0x24ee07c8a569233 0x18ba4e9c8d10c5d 0x8e44834a0b8b16) (w 0x27e251dc5a30b52 0x28f41e24a7581de 0x13da51ec3db081e 0x132c2028a778326)) (q (w 0x29ee0bd816e94f3 0x22ca53ec6450cf5 0x29fe0068011000e 0x5ca540c53f13e5) (w 0x180c4e94a8381f2 0x4cc20e84ac950b 0x2a1e07789dd08b6 0x2772544c3a90951)))))) (q (q (q (q (q (w 0xff427b4a8b82ee 0x24662ee8918951b 0x1ae2547c4ff0b5d 0xb442f84a9185b2) (w 0xb7c1728a7e9527 0x1ce443a4a958e72 0x11dc52448758e5e 0x1ca254cc6b9152f)) (q (w 0x8cc2bf4a9b945e 0x2a7e2b3856f153b 0x2882550c5850c5d 0xb40d44a218b8a) (w 0x179451087449547 0x1ae42f3873308ee 0x1d0427a8a1f0336 0x1cea510c8751232))) (q (q (w 0xc6c3948a590bca 0x2a9e2e28a58954b 0x1d0c3a085c51549 0x288423687450e7e) (w 0x1162510c7431232 0x11dc1a98a4b083a 0xf6c35c85e70e66 0x13d427887310336)) (q (w 0x179439d862b1306 0x28ac3984a4b943e 0x18ac27b83db07fa 0xe3450f85e50e76) (w 0x1e40b64a2b8952 0x1174038882882db 0x15c427f85569053 0x1cc440d899f0e7a)))) (q (q (q (w 0x13bc34b80ef02da 0x4cc5158177033a 0x12a425686b9071a 0x120c21f84910e66) (w 0x287c2f2873b1496 0xd34313862b1442 0x1d0c43a872f0e72 0x274a0b6c9190e82)) (q (w 0x288640d873d0c0e 0x2a6a515c477149d 0x10540cc86b90bce 0x21d427a817709e2) (w 0x26ac074816e9497 0x12b40998a4b0792 0x1ce41a684250952 0x13d40bb84f10e5e))) (q (q (w 0x2a1c35c4a4b90ea 0x28ac0bb84150332 0x13d42788a4b0e66 0x181c3174a4f90ea) (w 0x66c52486b89537 0x28ac5278a21083a 0x21d427a8a4b0e66 0x22ca510c9190e82)) (q (w 0x28ae25389fd1466 0x28860b68a210e85 0x103c34b817713e9 0x260c39884ad0266) (w 0x27d643a84f109ea 0x27d420e819b1531 0x28f24fac87509ea 0x178c1c6873b0b1e))))) (q (q (q (q (w 0x27d439984250952 0x28844c184f10e62 0x21d43978739069a 0x5ba4fac16d0e86) (w 0x1d12510c0ef02f2 0x1cfc2c28a3d9156 0x5fc4ee4a498e62 0x13dc1ff86971497)) (q (w 0x2a2c25681331492 0x1ca2524c4ad0266 0x163c39d85e510da 0x1d1430085c50c5e) (w 0x288436c486d8e62 0x21b41fe84f7032a 0x12b435c81331492 0x120c21f84910e66))) (q (q (w 0xd340b689f508da 0x1d0c43a872f0e72 0x3920b6c9190e82 0x52429c898b0606) (w 0x179c064873b14a2 0x65444889ab0bc6 0x17439c872f0336 0x260c39f84a90792)) (q (w 0x13d425688a309e2 0x262c21288909317 0x26ae2b986129317 0x5b44c584831121) (w 0x21d43978739069a 0x8d4140416d8e86 0x2a8439f4281864e 0x27d62ed8a1e9317)))) (q (q (q (w 0x3bc0b94a2182da 0x10741c684a89493 0x1ae4078845f0782 0x1cc42c783531452) (w 0x1cec24784f107b6 0x1ccc2ed87290bae 0xe6454f4a298bb2 0x29460998700949f)) (q (w 0x260c51ec80d1479 0x1d0451085d71452 0x5b424788751232 0x21d63978739069a) (w 0x1cf2510c5790b49 0x17644484a0b9416 0x168a43ac16d10ea 0x1ce453f4a299056))) (q (q (w 0x14ee0f6853a94ff 0x168a545c4fd0b69 0x169254cc37b06ee 0x16a254fc5a70702) (w 0x6c3224aa584fe 0x6e1e383c1009a 0x116422e80b90845 0x108c00d867a809b)) (q (w 0x6e22c845d0172 0x17ca05cc3ad0741 0x194c34185ef0a76 0x165439687370783) (w 0x194e2e284b90a77 0x15e446a86f709cd 0x1d0446a865307be 0x1cf42ee87450e86))))))) (q (q (q (q (q (q (w 0x286c39d862f0b16 0x17141ed8a288ca7 0x11740b383c28d07 0xf0e2e2853a82cf) (w 0x59a29dc8d509cd 0x107429d84a9071a 0x1a0c1e1835108b2 0x12e446a87330966)) (q (w 0x17743a287430e82 0x59e3298a1b0e76 0x262c0b384b50e89 0x16bc05f842082cf) (w 0x17141e043518b62 0x14ee2bb88e28787 0x194e2c785e30e75 0xc34006416782ce))) (q (q (w 0x59e0b3862e8d07 0x155a329c6530c5d 0x11621d3c3a70746 0xf7c1ee83c3083e) (w 0x1d14270858f0776 0x18bc3a1872d0e6e 0xf0e0b38aa10e66 0x1d042c785dd0e75)) (q (w 0xf0e329862f0786 0x177c3a085c50c29 0x1d0c1e188d502ce 0x171447c41678e8a) (w 0x51c1cf84ae8787 0x194e300874487bf 0x139a0b3c1670e82 0x17740b348e387c2)))) (q (q (q (w 0x178453287289453 0x1ccc46a8a290e76 0x50c50c4a2982ce 0x2996154829e9433) (w 0x177c0b34aa98602 0x34421941679452 0xe544cb8a29895e 0x1ae2555c3470982)) (q (w 0x13c4236849710da 0xd0c39c872f138a 0x2ab6259887a90db 0x28ea557c9c509ed) (w 0x2aac43a4ab1870a 0x2ace50581670e6a 0x1cd43a183b910d9 0x1714556874102ce))) (q (q (w 0x1d1455987430e82 0x1ca41a98a0290db 0x1ae42ee85e10e76 0x2464501c46d092e) (w 0x2ace23b8722955b 0x2ab427c819b0d72 0x1ca42ee873b06a6 0x102439987430bc2)) (q (w 0x2ab60b387351232 0x21b22f6c5ed0c29 0x34c504486d955a 0x262a556c4331413) (w 0x2274098486d90da 0x1e41e3489d825e 0x13e41ed840b0d2e 0xd4c50181670e6a))))) (q (q (q (q (w 0x188c39985dd0e76 0x21b430087411232 0x21b60b387350e8a 0x1a5c077807914dd) (w 0x5dc0cd819d0d72 0x1cd41dc873310da 0x120c27a486d82ce 0x8b40354a03955e)) (q (w 0x159c38b8151014e 0x12bc1db856d0b4e 0x1ae20183950aee 0x5b44d0840909e1) (w 0x1ce43978a0300d6 0xd042a08a3a80d7 0x18040358a0a814f 0x1cd443687450e82))) (q (q (w 0x1cd443a84c102ce 0x179c394406b82ce 0x1a5c03c817301da 0x5dc0cd819d0d72) (w 0x21b4035848710aa 0x18044c581670e6a 0x5ca035c7450e82 0x177c035415181d2)) (q (w 0xe84257406b90da 0x5b625e84e482cf 0x1ac50d85d70e75 0x131c262834c876f) (w 0x21b613f83268e2f 0x159c2b783b51539 0x282e1f084e49317 0x5c250dc2e71139)))) (q (q (q (w 0x10742544a9d8266 0x2ade2bb8566956b 0x15bc2bd805b0441 0x124c1a6457b8ace) (w 0xb9c19344938936 0x111c1d788088937 0x2ae62bb85a29013 0x29fa55dc13905e9)) (q (w 0x28a42544abd83ee 0x27c08881729453 0x2b0609f84ac957f 0xede3a08653076d) (w 0x21d2329c2b30ba1 0x2ae2561c343068e 0xdfc0534ab9938a 0x2b1e1c689ea958b))) (q (q (w 0x1cf2564c3af0699 0x15e455e4a15942a 0xeda55ec5a30b52 0x28a2035c06b0baa) (w 0x293c4c583b7868e 0x206c21f8a289597 0xf441bc8368959b 0x2b4621f881a959f)) (q (w 0x2b3c1bf8809069a 0x203439e853b0732 0x1a5439d862f0b12 0x1d1430085d70bb2) (w 0x1ac39887390e5e 0x1c40b84ad38e82 0x2b5e1c88a2895ab 0x22ca56cc2330441)))))) (q (q (q (q (q (w 0x206a56dc08b010e 0x290a56ec44d0886 0x6242724a4388ea 0x181c4ac418987de) (w 0x2b2a570c73d15bf 0x2a940494acb8732 0x2b560998ad495c7 0x28cc2a3805715c5)) (q (w 0x1cbc1b4856f07aa 0xc9c0fc804695c7 0x2af42e885fe95cb 0x88452784cd0612) (w 0xd0c1bd80571452 0xda41e883d50682 0x15bc2b382330e5e 0x176456544cd8732))) (q (q (w 0x1ce434a806b0e62 0x2b9e38b84ae957b 0xd3456e8a950bfd 0xec455e83f90b36) (w 0x159c2b78233099a 0x1ac398872f0732 0x1ce434a85d90bae 0x175c39d8ae115a6)) (q (w 0x15c1ea44cd8e82 0x2af61ce856f152b 0xf42568c44715a1 0xe4c55b4ad386b2) (w 0x12bc0688a2a956f 0x21ea515c3991036 0x256439d487b8b8a 0x1d0c43d874495bb)))) (q (q (q (w 0x1842266c741099a 0x165e2e284e10b2e 0x1cf2570c3ab1335 0x10c456d4a85950a) (w 0xfbc25883d50d2e 0x1cac2708a1907b6 0x1cc41cc89ff0c0a 0x1cae50a873f00d6)) (q (w 0x2b6c459839d07a9 0x2b6c1fd83d706b6 0xf541fa88d29433 0xfd61cc8adb1432) (w 0x234e21881450961 0x168a409c3931025 0xe4c1e84a19875a 0x22e61f988b895d3))) (q (q (w 0xd341fc85471475 0x2bb61fc899c95d7 0x256639e860312b1 0x18f252ac34114a9) (w 0xe4442f4aef8176 0x256e1d6895a95e3 0x267a579ca191475 0x150c4f3495b92b6)) (q (w 0x20a6414817295eb 0x1caa57bc29b0601 0x1754425472b901a 0x212e39a84cd0bbe) (w 0x212c52d85790ded 0x175446a87450e56 0x1cd426685dd0bbe 0x177439d874512b2))))) (q (q (q (q (w 0x234445544cd899a 0x17bc1b88a608def 0x165439687370782 0x12cc4138a2a8783) (w 0x1ac3988735099a 0x248c2bd8a4e8e57 0xe6425781430bc6 0x1b6425986f70af7)) (q (w 0x1cd42668745097a 0x209e3a0806b0e62 0x2b6c425c36307b1 0x3440a088dd1166) (w 0x2b2c2578a291246 0x22ce515881b0732 0x1ac398882713a6 0x133425e86d90966))) (q (q (w 0x1d143a086010e6a 0x15bc2bc8220904f 0x23542eb89230ace 0x50c0a084250e56) (w 0xfcc1fc84af069a 0x1cbc515881b0732 0x12f436c84b30e72 0x1ac3988735099a)) (q (w 0x296e2e285ee91bb 0x1d1430085e315b9 0xf0256dc7330e7a 0x1d0c2e285e514c6) (w 0x12e425a85190bae 0x237456d8735099a 0x2b743a088270e8a 0x1d1446e873d0c02)))) (q (q (q (w 0x2bba1e0c741104e 0x16d40b9816f0096 0x7a422a845706aa 0x175c39d84ff0b12) (w 0x11c443e866f0d0a 0x114c1e0847311aa 0x165446e873d15b6 0x1bd43968737104e)) (q (w 0x1cd426684b9096a 0x7a63a287410c02 0x7a21aac5cf08a1 0x10c456043c18bbe) (w 0x173e2ee81e888af 0x173c39d872b12b1 0x175446a45cf8e8a 0x1cd40f483c10b9e))) (q (q (w 0x7760f781dc83d3 0x1bda1e0c9710d2d 0x1cc426684b31456 0xc3c53f45cf80d6) (w 0x5dc2e7830d146e 0x1d140f484bd0db2 0x173e3a08735099a 0x100437b857b1165)) (q (w 0x1cc40c186970b9e 0x1b640f484b300d6 0x1cd42668745097a 0x173e2ee857b8e82) (w 0x115c34b83f51429 0x1cc425e86d90af6 0x12cc39a874500d6 0xfd439e8589099a))))))))) (q (q (q (q (q (q (q (q (w 0x115c0f481830d2e 0x15ec25984bd0db2 0x1cc439a84cd0e8a 0x7a62e7873b00d6) (w 0x29c21fac4c309ed 0x122439984cd81de 0x173e0ca84f68af7 0x5dc2308ad50955)) (q (w 0xe4427b83d107aa 0x2b0c43189a10982 0x1ce4035873103d2 0xe644e9466f8e5e) (w 0x21d41bc868587a2 0x2b0c43184c10deb 0x1ce4035873103d2 0x1bde3a286010e5e))) (q (q (w 0x1ae41ea80710af5 0x218c4d384990722 0x1ac39881e91586 0x1cae0bb872f0e72) (w 0x2b0c1a0819b093d 0x13dc39586f503d2 0x7a456188630dee 0x1cbc39c806b0e62)) (q (w 0x1bd63a2866f0c02 0xe141bc89bd1475 0x1ce4561886310ea 0x15ec35c46f78e5e) (w 0x130427b81770932 0x15ee1c883d500e2 0x1bdc395c4c115ad 0x7a4561866f0dea)))) (q (q (q (w 0x19be2d6806b0e62 0xf444da807102a1 0x2b0c431835707ae 0x1cbc39c806b0e62) (w 0x7a4260887502ee 0x28f41ac86848deb 0x130443a87450c02 0x2b0c431866f09e2)) (q (w 0x1ac398872f0e72 0xe64571468583d2 0x1cbc2eb8aeb1246 0x2a6239bc5ad0e72) (w 0x218c1cc83d11362 0x180439787391586 0x11542f748278b8a 0x162427f851d0b5e))) (q (q (w 0x29c4f9873b0a6e 0x1d0c2e288270e7a 0x1a1437a87330e6e 0x13c425984c110ea) (w 0x2b0c431866f09f2 0x1ce4035873103d2 0x11563a286010e5e 0x2a1228ec1771491)) (q (w 0xde437b83d10732 0x1ac3988ac310c6 0xd043a2872f0e72 0x7a422a87411232) (w 0x13c437a84f88cdf 0x1ce456188630cde 0x7a403587310e5e 0x11542ea87408d0b))))) (q (q (q (q (w 0x13f44eb8a228deb 0x24641a085dd149e 0x1cc456184550e82 0x1a1439981e900d6) (w 0x1bd64e986f50e86 0x5dc0cd84cd0d71 0x218c1ea80710e66 0x1bde39787391586)) (q (w 0x17840388a830e51 0xe644f9837b07ae 0x1a1439986f50dee 0x5dc22a87411232) (w 0x218c33784f109f2 0x1cc439787391586 0x1cca342c1e900d6 0x1ca41ab80711506))) (q (q (w 0xe642f083d107aa 0x5dc34286030e7a 0x2b0c431866f09f2 0x1cbc39c806b0e62) (w 0x11543a089190e8a 0x1304514406b83d2 0x11564d3848903d3 0x168a28ec51d0e65)) (q (w 0xc4a337c34d076a 0x18d43a243138516 0x133237ac06b0d0b 0x2abc34b817700f2) (w 0x13044ef87330d72 0x269c2448499091e 0x18cc318873f0e86 0x1cd43a287390e5e)))) (q (q (q (w 0x133603587310dea 0x18d439a857b134d 0x1ac3a287390e5e 0xfc44d3457b899a) (w 0x1bd434287348deb 0x1ac39c872f0af6 0x13360358a07099a 0x18c43a185d90a39)) (q (w 0x1cc403c819b0d72 0x1cd43a2819d0d2e 0x1cd427c806b0d0a 0x1476266806b0d0a) (w 0x176439980ef14dd 0x5dc0cd86b900f2 0x103c25f869709ea 0x18cc39a873f138a))) (q (q (w 0x1ce439787450c6a 0x147439884cd00d6 0x2b8a28ec06b140e 0x175c1cc89230bb2) (w 0x18cc39f85d515d6 0x13c425f84c10e8a 0x1a1439a87390e5e 0x15ec1fe8a528af7)) (q (w 0x147450386850e6a 0x5b2035c06b099a 0xc1c45044cd87de 0x15ee50b86d88a3b) (w 0xc9a342c9f500d5 0x12f430a46f7949a 0x5dc0c883c08e63 0x5dc03586210af6)))))) (q (q (q (q (q (w 0x12f428e86d88783 0x1cde25e86168af7 0x237a39ec4fd0a3d 0x188443d48278c42) (w 0x60454887289167 0xfbc27248dd8636 0x9e40be86978d2e 0xc0c1838a7f0db2)) (q (w 0xc9c11a86211142 0x4aa48cc06b0af6 0x246439f49598562 0x1ac31084e29233) (w 0x1d1439a891902ee 0x1ae40cb8696936b 0x1884342874308fe 0x1cfc4da817700d6))) (q (q (w 0x1a163a287351232 0x176c3a1847f0781 0x63435c831b0e52 0x246434284bd0db2) (w 0x1cd43a2873f00d6 0x188446e84e28783 0x15ee035857b00d6 0x11fc35c82d9143d)) (q (w 0x1ac2bd8a350e86 0xf063a287350782 0x1d322bdca13095d 0xe6c342c7590b16) (w 0x8141234697873e 0x246610d830091bb 0x1d7a4dac5050add 0x18143a349d388fe)))) (q (q (q (w 0x24a6301892893af 0x27d609d813d0c89 0x281e26584c90699 0xc0240ac3931029) (w 0x344374a158552 0x26c2511c7550022 0x9c446749b18b8a 0x164c39485850eb6)) (q (w 0x164c13887289457 0x1d6c2d485850eb6 0x93c0ee4a358b0a 0x14d43ad85a9005a) (w 0x1d2c3ac850b0b02 0x93e4de874c83bb 0x16243ad8ac50ead 0x28ac12787590b02))) (q (q (w 0x772515c37906fe 0x1d642c487570bba 0x1d642c5874d07ae 0x10fc54e84ac83bb) (w 0x60c2f1849d088e 0x1c4314862b0ea2 0x1d5c0ee853f0d32 0x28ac2c0875b0b12)) (q (w 0x163439483d7011a 0x28de3ac858b0e9a 0x263251eca671131 0x1d3451587550e96) (w 0x9c412a498d8b16 0x10fc2568145044e 0x22b451e84eb131a 0x21bc51587550a56))))) (q (q (q (q (w 0x1642c687290122 0x162c3a683d707a2 0x1d5c2c0875b03ba 0x77651b87590b12) (w 0x296a4c6c0071445 0x952511c61d08da 0x14dc5114a378a56 0x1d742c987291256)) (q (w 0x1d5c2eb875f0ec2 0x7744de874d0b1e 0x1d5c2c7824e9257 0x93e49581dd0bba) (w 0x24ae2c28ae90e99 0x24ac511cad10699 0x93c3ad85850e9a 0x1d2c3aa8a2b03ba))) (q (q (w 0x93e044825883bb 0x177425484631451 0xd1c495c58f0eae 0xea43a587551012) (w 0x20242544a3d83ba 0x28f41a6843f03ba 0x29363a587551456 0x21bc09f8a450db5)) (q (w 0x16942af853503b6 0x9cc34b86290c3a 0x175c3af85c51056 0x163c3ab84ad0c3a) (w 0x164c39485850eb6 0xf6c23687510826 0x1d74526843f0772 0x1d842c787570bba)))) (q (q (q (w 0x20245158a3d069a 0x1a5e3a5875503ba 0x1aec34c81331495 0x27c420784ad0e9e) (w 0x202431586971342 0x10fc2c2875b03ba 0x1d545158a3d069a 0x9cc12b46978e96)) (q (w 0x2442c387289057 0x3441f9886f0eb6 0x12bc40f834d00aa 0x28ac56883991036) (w 0x1d2c3aa81dd1012 0x96234bc6970e9a 0x289434c481f8b42 0x1d4423686290802))) (q (q (w 0x1d341ed861d07fa 0x1d642c0875b0b16 0x207a0eec1dd0d2e 0x23c1ec46978a56) (w 0xd3421f88a4903f 0xf544048a2b07e6 0x28963a58755011e 0x206c21985050ad5)) (q (w 0x1d641af821d15a2 0x1d6c2c185810eae 0x1d2c1ea8809144a 0x23c00581dd0eaa) (w 0x2bc0ef825a8ad7 0x15ae1cd856a944b 0x1d2c2b685771445 0x1d641ce8a2b0eaa))))))) (q (q (q (q (q (q (w 0x1ca42c685870eb6 0x1d641ce8a950ad6 0x28f62b587290b1a 0x1d6c51e83f31445) (w 0x1ca42c685870eb2 0x28ac3aa874b0ad6 0x15dc34a899e8ad7 0x160c3ad8ab707e6)) (q (w 0x168a51ec7550eae 0x2adc1f985770a4a 0x29362978566948b 0xd7c2828393076d) (w 0x177456543b7876a 0xd7c1c98a4d076e 0x7745158a3d148a 0x1d3c52086ba876f))) (q (q (w 0x1d543a589a113e2 0x7741a7862908da 0x28f601a825a8a0b 0x1d543a583b71445) (w 0x7a41a643b79456 0x7a421884a883d3 0x14141a383910982 0xd7c51587550e96)) (q (w 0x16243ab836310de 0x15ac0ee83b70eb2 0x1416223899483d3 0x1b6c0be8a170ec1) (w 0x187423684ad027e 0x1d5c1b1886f0c52 0x15ac1db87590b12 0x10fc0ee81e90ea2)))) (q (q (q (w 0x1d545158391069a 0x34425449958e96 0x21bc4ca8a23895e 0x1d642c4875706c6) (w 0x15ae2b581dd076e 0x111c4048a810939 0x1d543a581e90ad6 0xd7c2c0875b1456)) (q (w 0xedc3ac85890eae 0x9cc12c41e983ba 0x163c2eb8756876f 0x1d3224ec1e90e9a) (w 0x1bda2b5c1e9146a 0x18a430e85f30596 0x11b42ee875d0b8a 0x12743af858f0eae))) (q (q (w 0x104c13983db0ec2 0x1ca426d8a2b0ad6 0x1d342c2875b0b26 0x1d5c0ee852903d2) (w 0x12760f4874d0b1e 0x16143ad85770b4d 0x1ca4138858b0eb2 0x15ae2c2875b0b26)) (q (w 0x1d5440483a91255 0x12741a3856b0e96 0x169224ec1e90e9a 0x164c394852904e2) (w 0x163c3ab85850eb6 0x15ae0ee81e90e9a 0xbc01a827104b1 0x15ac2bb89a106ca))))) (q (q (q (q (w 0x1d6c394849d0ea2 0x162c2c285930eb2 0x28ac0ee81e90e9a 0xe82017c7550e96) (w 0x17a20eec4b10436 0x127a0f4c5070b82 0x1d544c6449d939e 0x15ae1ff84f68a0f)) (q (w 0x9e437bc2e3064d 0xf5c1d589a89257 0x25543af43ab87aa 0x141a4aac47f08ea) (w 0x1224c6c30f061a 0x12605982010712 0x952100c1f503bd 0xc0c283499583aa))) (q (q (w 0x8ec03649a9860a 0x17743ae406d82c2 0xb7417185069457 0x29061ac834c946b) (w 0xf42522cab112b5 0x8142ae4a4d87f2 0x99c4634a5384b6 0x1542574a638372)) (q (w 0x29c606581ac94df 0x12c425784411591 0x2aa2542c3771503 0x6a412d4a918432) (w 0xed42bf4ac18356 0x15bc56c8566958b 0xf6454283d49593 0x2b561cc856e950b)))) (q (q (q (w 0x148256bc2610d35 0x13fc28f4521839a 0x8341784ad9839a 0x2b7611e857e95b7) (w 0x29742198441095d 0x2bbe25984ae95c7 0x10ca2adc38d0ab5 0x7343e34af98882)) (q (w 0x25de1ad897695f7 0xfe451d837b07ad 0x2bfe264886295fb 0x3c44994b0189f2) (w 0x13d437a84f69267 0x18945474b0388ce 0x2c161bd8894951f 0x2252150c2a90541))) (q (q (w 0xeb42b74b0786f2 0x18cc50e4b098ad2 0x20c03b869e9617 0x2c3e31d88e2961b) (w 0x3b4588c08302e5 0x2bee57d87509627 0x2c563b381390dc1 0x2c5e3b981390dd9)) (q (w 0x15a258cc5790ad1 0x1dda56ecb0915ba 0x1ab258dc7470bb6 0x1c3384b1d84de) (w 0x1a58fc7e1001a 0x89a590c26904c6 0x2c9612a8b23845e 0x1db400680070dfd)))))) (q (q (q (q (q (w 0x2ca618d8506964f 0x1c0d581a904a9 0x2a8a0d4c1c5001a 0x2a8e12b825500aa) (w 0xb7416c83051651 0xc5c3a34b2b85c6 0xb645958b2d8636 0x2c9e0088b269657)) (q (w 0x6a250fc31d143d 0x51455141a98022 0x22ce25e88b2965f 0x16942d483b1120d) (w 0x2cce1f184e49663 0x95259ac5390e79 0x1ea259bc1f703e2 0xf1a59cc3e307de))) (q (q (w 0x231a59dc62d0c56 0x16a259ec1c10af2 0xf8c0b64b3f938a 0x2d060f881de82db) (w 0x2d0e25889af0741 0xc643a84b4581a6 0x12f45074b478e6a 0x25f64be87aa9693)) (q (w 0x209a5a5c6210be5 0xa7c180482788fe 0x1d3c18c8732969b 0x2d461a9874c969f) (w 0x2cac37dc6fb064d 0x8fc175831b0d76 0x3345a14b53943e 0x2d5e18d886e96ab)))) (q (q (q (w 0x7a25acc21b0add 0x2cdc0d44b5b8bba 0x1d425aec3050606 0xc6c3ad4b5f8636) (w 0x2d8e172832696c3 0x13d25b2c4b312d5 0x2d225b3c4b308da 0x2cc25a4c62d0c42)) (q (w 0x211a5b4c2550436 0x24a43aa874b0966 0x2cdc10d82fd0eb2 0x7fc5b48b610c42) (w 0x287c18289a903e2 0x5e43af8b490ea2 0xc1c4d486db16c6 0xbac37d831b16a6))) (q (q (w 0x1d8418d8a1f047e 0x9a459446fb8636 0x287c18186fb04c6 0x9a41818b288df7) (w 0x147a5a4ca1f04c6 0x74c1274b538a72 0x1014205834c96d7 0xac0188258880b)) (q (w 0x2dbe10a8b1896db 0x2dc61cf8141095d 0x661ba8019006d 0xde20b83410831) (w 0xdd612c8057044d 0x7dc0f881b9166e 0xcf44e280a6882f 0x14fc2d244198686))))) (q (q (q (q (w 0x2dd64e284f096e7 0x18525bbc1430959 0x161c3174b798966 0x2df61cc83d496f7) (w 0x22243e886391005 0x235646a87349113 0x2dfe3bb84770d79 0x179c3a184770e65)) (q (w 0x1ca639486b90bb6 0x2e0635d85e70d85 0x2e0e3af84770d75 0x231a5c2c3810aa5) (w 0x1b125c3c1c1047a 0x1f3a5c4c47308ee 0x2e265c486d108ea 0x2e2e3d8847f0d85))) (q (q (w 0x1efa5c6c2d7064d 0x1e725c5cb891716 0x1b2a5c7c6c108ea 0x1f325c8c7c908ea) (w 0x9525c9c6cf08ea 0xe0c0234b9580ae 0x20f610e883c972f 0x21525cacb9504b1)) (q (w 0x2c325ccc34113e2 0x9625cdc3fd081e 0x2bf25cec1fb03ea 0x15245984afd8682) (w 0x28be0bc8a2e973f 0x29825d0c2510601 0x12cc2564ba386a6 0x9ec13b8506974b)))) (q (q (q (w 0x2ea62618846974f 0x2eae27b848310c5 0xc525d6c9a109f1 0x4e41794baf8272) (w 0x38607081309763 0x20ba5d9c0830e99 0xb84070482f8b1a 0xcdc28540e18926)) (q (w 0x142e288869485c3 0x142234ac5110dad 0x113432945098a22 0x194e37d8b2c889b) (w 0x28d22bec5150af9 0x65c49546d785b2 0x2b861998ae0946b 0x27a200cc1e70031))) (q (q (w 0x18c443d41e78022 0x24a6319892893d3 0xf02516c4d71459 0x135c54143c188ce) (w 0x2c3e2688b0e9507 0x278a505c63b1415 0x133c5364bb590d6 0xf0e30383c294db)) (q (w 0x2a021d5c4470755 0x6e459e4a8192fe 0x2ede0dc8b9e967b 0x18ba070c1c301c1) (w 0x18cc3084bb98c62 0x29ce1a08a729777 0x2a5a550c63b1541 0x18d43984a9789ae)))))))) (q (q (q (q (q (q (q (w 0x292626b8a48977b 0x139a5dfc5811461 0x123c22a4bc18c72 0x165e314859688ab) (w 0x25e04b80030131 0x26608480050215 0x290a084c1c503cd 0xc6c541410b899e)) (q (w 0x282e2688a0a83cf 0xeaa1e1c6370785 0x70453143ab9012 0x298e0058a909487) (w 0x2a82548c6011771 0x180c5df4aa189a2 0x165e30e8596977f 0x248a5e1c8711781))) (q (q (w 0x1bca5e2c5310b76 0x2c9a5e3c7d102fa 0x140a44b278eda 0xe645424bc98006) (w 0xd429682009797 0x18b43108a16979b 0x1ebc1f186b0979f 0x1a4c1f186e097a3)) (q (w 0x2f56119822697a7 0x2f525ebc56300be 0xf425eac255172a 0x17942f38095160a) (w 0xc4415482c90056 0xb5c16a81a897b3 0x2e542b18bd897b7 0x241a5ecc25904aa)))) (q (q (q (w 0xb5453f4bdd8682 0x14542d24bdf85ae 0xd4c3f74be18a26 0x2f544634be38f5e) (w 0x179434a82c516de 0x290a5f2c2d717b6 0x2f9e11e822f10c2 0x2fa60ec81d1118d)) (q (w 0xac16485e10541 0x2f742a842a1800a 0x189c310873097bb 0x2fae02f863e8e63) (w 0x2ef25f6c05b1545 0x17c1104bbd8b8a 0x1e7a5f7c5690ace 0x15fa5f8c6a307ca))) (q (q (w 0x2b025f9c5691612 0x2c840068bf58022 0x2fde1318269038a 0x2c8400680110cd1) (w 0x19fa5fcc26904c6 0x1f8c003800d0022 0xc1ce863e97f7 0x1ef42e287c097fb)) (q (w 0xda423283d097ff 0x169c4f0895b148e 0x2f840ce809507fa 0x3006009800504e2) (w 0x5b6316862102d9 0x1e0c02a8bc50601 0x2d2e23f8b4a978b 0x30040cf808d1685))))) (q (q (q (q (w 0x2da45db85430a96 0xc0446581d10436 0xc1418183070022 0x300e005827117c2) (w 0xc3c59281d1164d 0x2c1388317061a 0x301610a8254964b 0x9c45f08bdb0586)) (q (w 0x232c40d80948587 0xc340ac830f164e 0x9c45b68191164a 0x32c0668c030016) (w 0x56618b80fb0192 0x2c9618b8bcf0ef1 0x1dac23a81590dba 0x300c35e876902ee))) (q (q (w 0x32406580cd0206 0x2f62081c31701f6 0x9545ea82150586 0xb1c13885a70b52) (w 0x232c1598b2682b3 0x271404a845112da 0xc5c1fe84ed09de 0x5640ce827117c2)) (q (w 0x300c0818195033a 0x4c1388b6d01f6 0x33406580c90016 0x86c60040c18182) (w 0x152c2a48b9d0a86 0x40e00589a90602 0x2cb418d82710b52 0x564276896a82b3)))) (q (q (q (w 0x2cb406680cb0192 0x77412b41598182 0x67c20380a30802 0x2cb406680c90016) (w 0x2edc5e1875e83bb 0x3f44d483010436 0x9c431683db03ba 0x2cb40bb80cb0192)) (q (w 0xc6c06081590ea2 0x15244388bce83bb 0x1d4407e89a90ec2 0x15244e98bce8587) (w 0x1aec203c9a90ec2 0x1d440ee85a90586 0x9c418d86db02b2 0xc1c0608b2d02ee))) (q (q (w 0x2f9a060c0c1165a 0xc9c3298bdb05b6 0x2f9a0acc27117c2 0x2e520eec2710bb6) (w 0x9c45b686ff058e 0xb0e18b81590182 0x6ca4e9c473179d 0x9545ca82fd12fe)) (q (w 0xb0c18181a903a2 0x9c45b68be103ba 0xa7a0eec1590182 0x16418183011322) (w 0x3c10c82571546 0x774596886f021a 0xc6c1388b6d0182 0x2ccc3a640c182b2)))))) (q (q (q (q (q (w 0x77631686211186 0x1d74345842b0b81 0x27a410d82f91172 0x2e743af8255012a) (w 0x169c57a854903ea 0x185c2e185710b4a 0x2f8431386210c2a 0x12f40ee8b570026)) (q (w 0x26a43b0818d0db6 0x65c34c819b0ea2 0xc6c0ac8177165a 0x5b43a641dd84e2) (w 0x7740e982590122 0x1d4436d89a90ec2 0x65c0cd818d0d32 0x2cb40ac817704e2))) (q (q (w 0x18844a6416d8636 0x77618d87610c4e 0x169c20183a11501 0x256a0eecbe103ba) (w 0x12cc25783a10752 0x67c2a5854303ba 0xc1c17e8203176e 0x5b40ac8be10642)) (q (w 0x9c459682550436 0x96404880230112 0x26a4001827103a6 0x67a011cb2d0636) (w 0x2cb20eec40107fa 0x40c5af42c3860e 0x16a420382fd05f2 0x9c416186db03ba)))) (q (q (q (w 0x5b435d815902ee 0x2cb410c8b570636 0x2e744d441038046 0x2cb40ac819d012a) (w 0x1d421d0c31b0046 0x5640bb83a1080e 0x1b6c0b686bb165a 0x84c1388b310636)) (q (w 0xc1c0818b2d0432 0x7d45984103965a 0x2cb418d89a9060a 0x40e138810304aa) (w 0xe862d481f51351 0x9540ac831b0146 0x2cb4081821b04ae 0x2f1412a440784e2))) (q (q (w 0x40c10d827104ae 0x7741d0442b965a 0xb0c203842b012a 0x40c10d825504ae) (w 0x9c4596816d0046 0x6a2011c1590636 0x744081c3050606 0x8c1388be104aa)) (q (w 0x40c0e882c882db 0x5b41098bdb05f2 0x8c060827117c2 0x2fa42e2894882db) (w 0x176c3bc87750eee 0x2f8431386210bc2 0x5b418b802304e2 0x9c45f08be48743))))) (q (q (q (q (w 0xfe40c68044880f 0x158c1e883110b36 0xf2c2b3442b845e 0x261c215894d8b4e) (w 0x179c1498227164e 0x1794164822f0d2a 0x24404686ff080e 0x2e5412c8255062e)) (q (w 0x2c943b5429384e2 0x6440ce8b7f0dba 0x179c04a8769032e 0x9640bb83170542) (w 0xe841498271172a 0x564060802302da 0x8cc2f288c68183 0x2f840608bdb05ae))) (q (q (w 0x9c41d082550046 0x29fa060c0230bb6 0x176c50f4159863a 0xc0c450416d8182) (w 0x9ec0ac42938182 0xe8614980c104ee 0x1b6439a88b30e89 0xc1418e8bde880f)) (q (w 0x30450f88a1064e 0x66c46a442b8742 0x14dc2f788d58e52 0x1d042e285e71662) (w 0x188418e87430e8a 0xc140b68a1f056a 0x30421583a11142 0x2c9618e87448857)))) (q (q (q (w 0x2b0c43a854b167d 0x2f0e39781bd1556 0x17145e187310e69 0xc743a186d90e82) (w 0x287c310842b0bce 0xe84592851d02da 0x30450f85e10182 0x304450830502b2)) (q (w 0x235452c40c18526 0x5b62888bda82b3 0x1f8c3f085c50fc9 0x21642e28b1e8527) (w 0x1c00680110cfe 0x440d743a18526 0x10ae2888007001a 0x1fca28ec4ff0b69))) (q (q (w 0xc6c3ac47319252 0x235618d86da9143 0x2406048890107b1 0xc6c3ae85c50ebd) (w 0x17042ee868a964b 0x2f1618d874c9787 0x1a625c1cb830e9d 0x3045b083e50636)) (q (w 0x2b3c19883d097b3 0x1d5a5edc4ef159f 0x2444254be58636 0x2f9e0a28af69097) (w 0x26540e9892316ae 0xc8c5948255107a 0x15a437d83050606 0x20f650f8b2d0436))))))) (q (q (q (q (q (q (w 0x2d842b885731142 0x6745af4c018182 0x2cb437d83e117b2 0x2525ecc0c116c2) (w 0xb437d819d14de 0xed42af825704aa 0xc145f9883d0afe 0x20f60608b2d143e)) (q (w 0x235441e873716bd 0x30043138621060e 0x2cb437d8323165a 0x20f65a48b2c8e6f) (w 0x2d5c4ca8be71245 0xc0c0488bf31652 0x20f44618257060a 0x3045968a1f0e6e))) (q (q (w 0x13fc18d875c8e6f 0x5145964a6f9142 0x24a45b28b2c9693 0x2d845a4830101a6) (w 0x2d5c39b88a10182 0x2cb446182570122 0x2d8239bc83d143e 0x20f645080c11252)) (q (w 0xc6c34c80791675 0x2c9659286129677 0xd4c3ab85dd0bae 0x189c310874f1676) (w 0x1bec0ce8bd91802 0xc6c39b8bc5165a 0x4dc09a86449677 0x177c2ec8b24826f)))) (q (q (q (w 0x300431386211676 0x2d7c25e8a0a9677 0x2f1416188d51676 0x2cb437d81770e6e) (w 0x20f2161c0c116c2 0x287c59682c30436 0xfbc4aa84e68e6f 0x6440c686990d76)) (q (w 0x188439b84bd11aa 0x2d8437d81770c5a 0x12ba41ecb2d0182 0x189c39b84b30ab6) (w 0x22841028c010c56 0x2cb450f82c30436 0x1cde53785588ab7 0x18ac31385d717ca))) (q (q (w 0x86c45082051802 0x2c941618b2d143e 0x235660086270c42 0x184c20e85c31785) (w 0x23542ea8b8308b6 0x300431686270c42 0x3bc22982ff0436 0x2d7c37d819b0d76)) (q (w 0x287c161855b107a 0x177c39b455b965a 0x814600862b0c4e 0x1d3c2f18be51142) (w 0x2cb4161821b0ab6 0x50c25742c3943e 0xb0e18d82c28ab7 0x62631686210311))))) (q (q (q (q (w 0x96a39bc39f14b9 0x61c5e7483d8112 0x22865ee8b30830f 0x296246ac41d1749) (w 0x9ec4d24a6f88ee 0x2c961348994934b 0x15bc3c183cb0129 0x6e1a9801a9677)) (q (w 0xe644de833106d1 0x13d40fc889c9693 0x2c925abc19b064e 0x66c1934b5f8436) (w 0x13ac2ff4b6585c6 0x18042d84bc3889a 0xc5c37d86bc978b 0x2f6626b86c2979f))) (q (q (w 0x12cc2ec89e90da1 0x2f642ef86cf0da6 0x2f9626c86c097bb 0x1b1c00680110d6d) (w 0x1a2235bc6c7000e 0x1f64008800d000e 0x4400381aa97cf 0x3400387049803)) (q (w 0x952601c7a30022 0x1d32603c27b03a6 0xbd2604c7a5039a 0x163456c4c0b862e) (w 0x16442c687e695b3 0x227e44f806a981b 0x2b6a607c317105d 0x1dc4624adb862e)))) (q (q (q (w 0x20745144c11839a 0x239e30488e69827 0x1eaa60acbe10351 0x181c3b84c1780f6) (w 0x3b43614c198c12 0x8343ac4c1b81f2 0x18e45074c1d8e8e 0x283e23387cd0d9e)) (q (w 0x34008800710b5 0x254618b8950983f 0xc016822704ad 0x1af407787689843) (w 0x1aec077874e9847 0x6043514c259836 0x3400a4c2782fe 0x307e3e28c1e9853))) (q (q (w 0x3400880070cd1 0x4458f4c2b8faa 0x30b620085a8963f 0x30be4f9855f0b45) (w 0xafa585c3171615 0xc5c1794c3181f2 0x30d60e689329867 0x6aa144c2890581)) (q (w 0x1e7a61bc0fd0202 0x22ac3e64c398106 0xc5c3174c3b8fa2 0x30fe233862e987b) (w 0x20bc3ac81cd0fcd 0x16343d3482f8492 0x1e044f84c418b26 0x122c3da86e30996)))))) (q (q (q (q (q (w 0xd4c2c783c69887 0x193c06d8112988b 0x44e0e9825881b7 0x17fa327c07702e1) (w 0x18c42e187bf064a 0x15c430286170c32 0x13e45ba84b31532 0xd341bd85a906f2)) (q (w 0x1ed43c089c51382 0x18661f38672864b 0x2c2a118c231044d 0x12d43394a9988ce) (w 0x11f450644b58972 0xb3c1668646941b 0x1ef45ff88fc859f 0x95a47ec7c10c0a))) (q (q (w 0xe645114c47843a 0x312e1cc8a329893 0x3136043839b07a9 0x28e2627c13d0c79) (w 0x8cc5984c518732 0x103c2d34c5396e6 0x9b4133870898ab 0x31663028c3c98af)) (q (w 0x1e041b483430649 0xe4c2b64c5b87fa 0xe542b64c5d8aee 0xdec4de4c5f8aee) (w 0x318e1cc886698c3 0x1012632c3ff09f1 0x319e27c84f50992 0x12c2634ca7913e2)))) (q (q (q (w 0x23c4288431153a 0xe64480863f00e2 0x160c3dc87bb04e2 0x177448488b50b12) (w 0x18a42d68769062e 0x31ae1878708953b 0xc3c636c2e30e11 0x6544234c6f864e)) (q (w 0x4cc09c86e30986 0x246a638c7810f6a 0x31ce2d68c590c62 0x31be0c6830d18dd) (w 0x2a763b48a9d18e5 0x2602639c3f114e5 0x275263ac19b13e2 0x5aa4eac25b038e))) (q (q (w 0xbd410289d500e2 0xbd6302874f062e 0xbd249ac3171269 0x31cc63a86c3184a) (w 0x119c43385dd18e2 0x1da43c087b5153a 0x27561fe89ec85eb 0x240a54ec6051865)) (q (w 0x31de637832712da 0x2b2c27e890f1789 0x160c2c287b90f3a 0x1ef413887bb0b02) (w 0x9640e38924921f 0x1b0c612884100e2 0x1b8a492c74f062e 0x181418b8c6f1762))))) (q (q (q (w 0x1d3c1458925178b 0xbce63882f2924b 0xc5c48789250f62 0x1da43a7828b0c0a) (w 0x98c384490f8f7a 0x2496637830d04d2 0x2a62395c3470e55 0xc5c13887bb05e6)) (q (w 0x1d3c487828b0c0a 0x94a487c7690f7a 0x21041608071038e 0x249410286c3184a) (w 0x30cc09c86e305e2 0xa2c30283170f62 0x243c179874f0f7a 0x1d3c1458605062e))) (q (w 0x31aa129c7690f7a 0xbd412942f3861a 0x1b8c49286c284a7 0x1b8a17ac17d0302) (w 0x1a84384817b061a 0x243e134826f04c6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,1188999232510689289),(13,155187038290210930435637096831234848866338),(17,132503366393919),(23,119309226336310),(27,1080987069898670224),(32,7822338328240803946633),(34,4706014259679983407852216439144582),(36,70427603630808318149271692),(38,102158438038471720364048454),(53,95663820357678),(54,544755278406032920444406988938),(75,113261375783055),(76,117659959230615),(83,1085496168560591049),(87,96218677321870),(92,1067481768373346442),(96,1974335),(109,64469342855604394662855955021918552082),(112,616555801939071663091001532552),(129,1026923531190263976),(132,1026919683100868776),(133,436896998114123801),(137,792729753027199111),(155,15089733908563463725062),(168,680095224940462094),(172,41210408735839370917675113593449136174),(179,8634067131677480796298),(182,8375655076012326510764),(195,4612122915973982560281),(196,4169401060403976577041),(212,8412526042313250930856),(213,873792345753075846),(214,873796743799586950),(215,124804368777350),(216,14905419600110310195234),(217,873791246241448070),(218,873793445264703622),(219,873797843311214726),(226,107214464712872),(231,10847144907794660253702),(238,8892272009660383592600),(239,1035927981128999046),(240,1035927981531652230),(243,47832447057934),(244,5030641767175432444328564204421298),(254,900821639964467334),(256,1049465169229701254),(264,10994736881380184383498),(272,837765199746654346),(273,1053944579064430763),(274,1053937981860438154),(275,1053944578930204810),(276,1053944579064422538),(280,1053944578862850186),(295,792729752825897095),(297,64684394357929428638154784),(320,8855265913380808163472),(324,2287662007757119340563),(327,11289668611578937106450),(328,11289920815357093109778),(329,136355684065397),(334,1089973376620331187),(335,1089971177462849682),(336,6863017558367844556935),(353,12214837311),(359,123617129618052973334986786),(368,16242262243),(377,117659019747414),(378,963866534034980897),(393,517946396431925270),(394,563008781253206042),(402,40047557445083829817525800724370997307),(413,14794739153262386675778),(424,102158733285470935664214100),(426,614091407615175588478832771220),(434,963883583378350214),(435,1035941177416278150),(436,69521130771167260737863874),(442,70729023428980979902275750),(455,1486230763086635018),(464,9150675030637351862389),(467,4501501008774590865485),(469,8412710712440109154446),(475,1085463728604979342),(480,131956429144110),(481,4612231017211802509404),(487,68916704750315353595338895),(495,129207381745803),(506,123709018079389),(514,8412728724089973784721),(515,67706266067984954748821550),(523,1053944579802652841),(524,8892384612849704247497),(528,1522263958689046546),(529,1522279351851835410),(533,124806650757288),(537,1089988771796639890),(550,16443654365),(554,75264561522086766211317954),(555,133605428011155),(563,1835103),(582,8412692696941886718105),(585,9187505488733100589209),(589,136901010129049),(590,614086269680446730454357508248),(602,123315045737123898500644930),(614,316950433158321369037293199377),(617,436883250863095830),(640,194620672491619),(641,194621209395299),(642,8412728729038313029826),(643,819754099772031030),(644,1859799),(645,2040035),(651,16645005533),(654,4501523526773063172146),(656,4058752127206894788655),(669,132506923581645),(670,13282196226605859799080),(678,1117024664621465768),(679,1080992019110232232),(680,1117020816129196200),(681,1117024664621220008),(685,120959836577949),(690,8670992143371883397274),(693,1013430876330262673),(701,61056436064227560790884384),(702,130307833176236),(703,131957301805228),(715,2535603294400293739227754827317336),(743,123709823778973),(744,134706416484532),(745,136355885252788),(758,38690238463192242145927225),(780,1010193227901060127682560852034),(798,14351864145614343323654),(799,8486466158039661658246),(800,14315123789751604543522),(801,14942159955973048975366),(802,15089733908562725388294),(803,15089887040847405711394),(805,3252489),(807,3468267134874963623953),(808,3350805),(809,12215124031),(810,11548112178695171801122),(811,3285347),(812,120960171851915),(816,11326598117525976858630),(817,963867632808181806),(820,1035908187906162790),(821,2028448957264014187361744988487686),(822,2777395),(823,596757225045801650684908077250),(824,1089951383434608754),(825,15052993570294320398402),(827,3187027),(828,1080944184179867760),(830,702641815480746012),(831,1116972981198831736),(833,1026915284316037259),(834,1053955574717079606),(836,1053922586415644778),(837,15705358563),(838,914289554805743658),(839,136355079839911),(842,1859767),(843,8892380109248801398926),(859,810742502202212376),(875,101716369547318),(890,75264044999737504878420162),(891,96768365953177),(893,102816552321087),(895,837749804301860922),(896,47832447057946),(898,927821796849270862),(900,963869287847886934),(902,1058471271187734682),(903,64080595611984007657504902),(905,508960089509019662),(907,1026942224498704541),(909,47832715468825),(911,436892598725197841),(913,48384350666807),(915,98967590600828),(916,783709904019308590),(917,1089994819244777677),(920,8929278042715355750492),(923,129206710657163),(926,1022377595532795942),(961,129207784038539),(1026,8264925050529462878257),(1027,126457662546031),(1028,1026942225639678146),(1029,113813011112078),(1030,131956831797359),(1031,4058562945784431853585),(1032,4058747620858488348719),(1033,1058459725644046478),(1034,1058459725644292241),(1035,4722911482203815600216),(1036,4722915984153504366654),(1037,129207381934287),(1038,1026940026280878283),(1039,932356186829086859),(1040,8412670175645416308881),(1041,1058448728514674830),(1042,33249260347934903160397866),(1043,37783396492990287110930457),(1044,515045621722267501875347849238),(1045,1085463728873414798),(1046,131956831281259),(1047,4746653354682745509547569660157966),(1048,38690090776634818042658848),(1049,8965991420966902775942),(1050,463919145969926223),(1051,4464621029226829250616),(1052,4612231016111619637304),(1053,596757225119620152176533700742),(1054,788223404419457159),(1055,3468267139273010126862),(1056,53330005139470),(1057,914316493377355804),(1058,1085497268139466959),(1059,8412728728487013384346),(1060,10537107514),(1061,1040445326933483655),(1062,1013424278857842841),(1063,1085491219751624864),(1064,963850593868234838),(1065,132503500562592),(1066,1085491219751575712),(1067,86322065752122),(1068,80273610948732),(1069,1008886590141939808),(1070,8412728729037776216258),(1071,1040449725382910154),(1072,1040432131049119914),(1073,8412728724089973891266),(1074,14362312799),(1075,14362984543),(1076,107214867234971),(1077,1802435),(1078,132503500488849),(1079,819735405792378934),(1080,9150593984536427307062),(1081,9187451414198067822728),(1082,8301953677456122576942),(1083,102816753590396),(1084,98967925784622),(1085,576529479901274204),(1086,14315123807345938333762),(1087,1058448728581857446),(1088,1094504467595583658),(1089,4722803382616874156064),(1090,1013424823445880910),(1091,1116990023025008686),(1092,16644833409),(1093,136355549806721),(1094,131951596937240),(1095,14832279698),(1096,117659421892654),(1097,7674777888649368436870),(1098,1035945575462789254),(1099,15369683039),(1100,564568667813843078033297686688),(1101,131956831969391),(1102,8154433759264942268552),(1103,102266259095598),(1104,614091106010991057464523587752),(1105,113261375381550),(1106,120960373612683),(1107,14362894431),(1108,1040432130981970062),(1109,4722929496052367867966),(1110,8892344067255361183910),(1111,136353267253343),(1112,136353804124255),(1113,4612231017210728407069),(1114,1035945575864721494),(1115,33249260347934903160397838),(1116,8892357580805304344770),(1117,8634085096041432768608),(1118,72846488503903778604712080),(1119,3800308533151081578543),(1120,7563885732483294199948),(1121,932347939015483531),(1122,495422350444249102),(1123,74962293209726508034556072),(1124,131957099716711),(1125,100617059377294),(1126,1035930179346415643),(1127,132505715417264),(1128,131957100232815),(1129,133604220297363),(1130,10335526995),(1131,1053965469784858720),(1132,15772237997),(1133,16108069073),(1134,6309281903255759478798),(1135,4722929499351238246456),(1136,1040445877024571527),(1137,38689795628729638756933664),(1138,1116994424628682904),(1139,517948045967941658),(1140,977373487780929670),(1141,4280162597888548659250),(1142,8053899350),(1143,8707908161061572706400),(1144,8892384587557446713513),(1145,118761685803158),(1146,33249260347934903093248014),(1147,544999333096251417),(1148,38690238463189494776291420),(1149,7453178227199268773986),(1150,73147907838138049511252023),(1151,968387732895285383),(1152,932356185352691847),(1153,102266997932188),(1154,113812742193233),(1155,130307833036972),(1156,7651246166),(1157,4243030392569378160662),(1158,6309281903255692296206),(1159,963867638781100065),(1160,128654538793098),(1161,8633918497494601515146),(1162,16711041110),(1163,16616688732438838669006218255830958086),(1164,1058448728716075162),(1165,8053997654),(1166,1049409090042626104),(1167,8892375592454631850127),(1168,7651115062),(1169,16242229475),(1170,963866538062061654),(1171,36876480744838482845556778),(1172,68727060914268),(1173,92919471218833),(1174,936862532081139847),(1175,4612235524110098776114),(1176,4501523502031098535978),(1177,4464503913093844484121),(1178,6494042121954065342490),(1179,8633913992245169733770),(1180,1008927826727501980),(1181,47832514355250),(1182,8486322025257252348046),(1183,36876480744837932821069866),(1184,12483633308),(1185,38690238463189494440665117),(1186,3800308533151081553942),(1187,129207784136843),(1188,1067423488820592756),(1189,129206509420686),(1190,72846488553454369823391887),(1191,1058448728581857422),(1192,517946396499173414),(1193,123153356161078),(1194,819708464468508697),(1195,4501523521823851372599),(1196,7969822201690503454870),(1197,614091105900292577526392905928),(1198,118211057508499),(1199,3800457151388492054542),(1200,30790016974873),(1201,66524144877593),(1202,68916704763853643288092819),(1203,4243030392569445408790),(1204,534855084482612822847412166694),(1205,120960373448851),(1206,11745468558),(1207,7674777888649368625296),(1208,4169401061505165950993),(1209,788221204657979531),(1210,1103514963975757970),(1211,1085481323139809415),(1212,65977879126102),(1213,1085497268072218825),(1214,1089984367642452046),(1215,1597594),(1216,8412728726288862822560),(1217,1085491220020134095),(1218,129206710821018),(1219,569517102945257209550647640198),(1220,6309335972843594014794),(1221,1080993118353596618),(1222,100066833702966),(1223,68917073730266362789060802),(1224,133605092835482),(1225,1040449725315760270),(1226,1040428282691272873),(1227,129207717478605),(1228,4722911482203815600184),(1229,8412710712439907877058),(1230,968388282987135177),(1231,74962293209726508034818248),(1232,8412728726839155589314),(1233,36573806500493921026777110),(1234,1085497267669557417),(1235,9187505493132019597506),(1236,102816552386614),(1237,4722929499901061374059),(1238,990894733768474771),(1239,14094540954),(1240,71633577741666679998275676),(1241,596757224307513005136652697692),(1242,1094503917571096746),(1243,1026944424931295426),(1244,33248374904215516744073233),(1245,833200019615399958),(1246,129206576603334),(1247,68726725271644),(1248,1085491219147604166),(1249,12148146336),(1250,8892357587952331268290),(1251,123709555318944),(1252,9150598488137598763160),(1253,34156212967058508257304590),(1254,12349448352),(1255,123709823721632),(1256,120960843423946),(1257,37783396411919996259926045),(1258,9187564043226247192752),(1259,837769594638655542),(1260,819734300642893839),(1261,819750799357165583),(1262,391847254589390873),(1263,123709823754385),(1264,614091105900292577526392914120),(1265,8634067133876638679234),(1266,8855450584058294812829),(1267,132506990739625),(1268,68727597850716),(1269,563012083009732682),(1270,1121528813870252208),(1271,423370802713542678),(1272,8412728726838417309849),(1273,8892384613399460028624),(1274,15089733922307694616582),(1275,3468267141472033415190),(1276,423370802713567254),(1277,702645114417455128),(1278,114363102093451),(1279,72544035462848368970809406),(1280,129207784259723),(1281,72846193360509896198996128),(1282,3468343704314966097937),(1283,8412728729037172129949),(1284,1053958323832209555),(1285,508960090381475872),(1286,38690090776634817505730592),(1287,73148276912643758413807648),(1288,101166412464273),(1289,8154037394664548139040),(1290,102816485294234),(1291,38690238350587407785787421),(1292,1085495067505434827),(1293,9187473962983000055944),(1294,4722929493302514794555),(1295,12215238719),(1296,1085496718383251629),(1297,14765605011),(1298,8486322025257252274310),(1299,1022377595532795974),(1300,1089992070465749194),(1301,127005807755318),(1302,48384350765111),(1303,3468267139272808808473),(1304,4612235519711716819006),(1305,114363102478471),(1306,11342651537),(1307,1049465718582927530),(1308,1085491219147604103),(1309,1085496168627699916),(1310,896312544523829383),(1311,1121520017039089872),(1312,69823878752919380542677186),(1313,9150670557827942441133),(1314,5030634339535196795101158823264459),(1315,130307229155533),(1316,391847254589382670),(1317,391847254186729489),(1318,1085481323207401670),(1319,1080993118353481932),(1320,85217990074400),(1321,433329189410821919893816623178),(1322,71032878368518053767520450),(1323,30790016974870),(1324,544999334170386520),(1325,4722929499351238377560),(1326,115462278439051),(1327,38690090862213657396961305),(1328,436897548205604886),(1329,8929066404873044705419),(1330,133053122240658),(1331,123709354016928),(1332,1058469621786099919),(1333,355818457570426897),(1334,436896997308817433),(1335,4464634545523806363673),(1336,873796744135131270),(1337,8486466158589753532610),(1338,3468379731462717677593),(1339,1013430876397346961),(1340,123708816728209),(1341,3468267124978956288017),(1342,12507189738243388162054),(1343,810743601982406702),(1344,1026935627563204762),(1345,391847256132943886),(1346,8412647653798116016270),(1347,66494388463055062129967129),(1348,120960373629133),(1349,1022384193340588082),(1350,1085491220020060320),(1351,4280162597888548659282),(1352,4612231017211601076286),(1353,4722911482203211227161),(1354,936862535503929483),(1355,66526292623385),(1357,4722884457307113766974),(1358,68723436568602),(1359,132506990485680),(1360,549501283456376894),(1361,7158129430352400441490),(1362,132506722107537),(1363,4612231017211802476632),(1364,8929066404872709161106),(1365,1090000317541171405),(1366,73148646126798443791212718),(1367,72846193360509895997669536),(1368,8892384605151780503753),(1369,544983388365709337),(1370,14765604947),(1371,1085496717980852429),(1372,596758131887771846590951170242),(1373,549473243359428637),(1374,1058470171206344843),(1375,1906766880251053822288073121210382),(1376,7158124910807975280774),(1377,1013427025824710702),(1378,131957301944492),(1379,914299451417124962),(1380,8670987639222433071242),(1381,8929305124793776521423),(1382,73148683047310937955098826),(1383,8486479672687237652682),(1384,129207180632271),(1385,1040445877025063113),(1386,129207784562858),(1387,6862837375892594237487),(1388,4243233079294842822703),(1389,549497982371119151),(1390,131957167767722),(1391,4722884455657577889854),(1392,1026942225639629000),(1393,73147908202978552159813771),(1394,7379526379785851838598),(1395,8412625134700467560602),(1396,1058460275534569670),(1397,616566985978854322080776290498),(1398,1085485721589465289),(1399,13557252189),(1400,1040449725382910157),(1401,1085496168627699915),(1402,132506990731433),(1403,1094477525197996179),(1404,1089992620221554834),(1405,8486511180284925698087),(1406,1085496166949920910),(1407,68917073748277462763585693),(1408,564568668145920500156685615261),(1409,75264044977214008176410719),(1410,1049465171377447046),(1411,1035947225669755014),(1412,129207784546474),(1413,563012083211026491),(1414,113259361722383),(1415,508960090113040416),(1416,3468343704315972812822),(1417,28412671625760848335863833),(1418,927843788289327131),(1419,1080966175620202523),(1420,1085496717980573866),(1421,102262634922038),(1422,1089968428347703312),(1423,8929251051358054056050),(1424,1026919682966675591),(1425,128655344099466),(1426,127005338452137),(1427,837768498281513018),(1428,819754099772031039),(1429,12416393279),(1430,12483739711),(1431,7158178970498392998043),(1432,1085496168627437740),(1433,38689205319407381053177873),(1434,8375366807148838051878),(1435,101716571013289),(1436,1080977166776803345),(1437,71032730772026571004960902),(1438,9150670557278186635437),(1439,72846340947976033335263408),(1440,1035929631335964806),(1441,1053957775351300234),(1442,8634004066435935133834),(1443,1008906383766847551),(1444,8671005660219488985288),(1445,4464634536725028732953),(1446,73146911988722732079726738),(1447,963870387493060671),(1448,7600878270131204579382),(1449,4464621033075656900646),(1450,8634004052691838460042),(1451,1013428675763576985),(1452,1058470170803527855),(1453,5030641769895663112414069523923122),(1454,8412557572458511982762),(1455,1058472918575866025),(1456,131953610063935),(1457,136901010202784),(1458,123706870669465),(1459,123705796304985),(1460,72846340763301508094984358),(1461,792729753027223687),(1462,96768768532615),(1463,1085496717980590253),(1464,129207381500043),(1465,1121528814205984944),(1466,72846193360509896266252482),(1467,120960373448861),(1468,995365894782664820),(1469,4722915984152900124719),(1470,129206576603278),(1471,9150422813659485626426),(1472,83568655515672),(1473,9150548930945954291766),(1474,1117024664621293736),(1475,9150670554525783662760),(1476,1117015863091470423),(1477,1117015867252736089),(1478,100617126486176),(1479,7896134288640320413774),(1480,8634085116382599127127),(1481,8929233021562488823895),(1482,96768768655499),(1483,941344690761965702),(1484,72846193360499449428967577),(1485,1085491219280551951),(1486,128104850071694),(1487,9187564044872226013353),(1488,6899884020519520125071),(1489,3800466176732373311510),(1490,14094123101),(1491,1085467577835462710),(1492,8412728714191080497306),(1493,564568668109031520007813087392),(1494,68917073721255315042222240),(1495,563008781253206045),(1496,549473243359494173),(1497,927841582420713487),(1498,1053963273178300620),(1499,1121528814071316649),(1500,4612235524109763330110),(1501,4612235521361185701980),(1502,4612235524110098898973),(1503,563012083009699902),(1504,4464548966684519170080),(1505,75264561540101164989087905),(1506,64684025292416074845216818),(1507,123155772309537),(1508,102265051635847),(1509,8670996649171003588750),(1510,128106460790951),(1511,819743103312715800),(1512,927820696397815889),(1513,7600761199081552486428),(1514,8744810635517526139046),(1515,130305752514731),(1516,117657945497624),(1517,69521536640073127620591777),(1518,121506236194840),(1519,833266548055834670),(1520,16175112368),(1521,1035941172315086919),(1522,113259898986520),(1523,1053941280395296874),(1524,614091105974070521880817033383),(1525,69521130766643865874161798),(1526,7158129430351393734795),(1527,8707921672960638042284),(1528,8265069165717538734161),(1529,1080993118353195178),(1530,4624869764775942602002249773301894),(1531,1026919682966675598),(1532,8486529193589360418918),(1533,1116991675178483832),(1534,8671005660219421343883),(1535,1089988765688963158),(1536,68915929865476964667949194),(1537,927840490828922958),(1538,1058442681200779430),(1539,1085463728873611399),(1540,8486430115490425069607),(1541,67074169061402),(1542,128658296397871),(1543,481917598943272974),(1544,4058747597217511890961),(1545,73148424792893906021417169),(1546,8892141388229699272872),(1547,8929151935873978343439),(1548,128655343706227),(1549,117657945169943),(1550,8633913996085943459883),(1551,1008905284121591904),(1552,70729023428980979902242951),(1553,963872585039691799),(1554,117659959230487),(1555,123154966257689),(1556,564555065922452710034360025104),(1557,1035926881885814886),(1558,1085495067438088337),(1559,72846340947977133450985675),(1560,391847256200241190),(1561,67074169126938),(1562,36573806464468972835561497),(1563,7932973744041330139274),(1564,1008919572671488015),(1565,73148276804551318835019838),(1566,576527829895462971),(1567,1008876693463351358),(1568,128656685785135),(1569,8302030247994227081244),(1570,3800452665383265624078),(1571,1058442681200525451),(1572,129207381909651),(1573,129206576603271),(1574,114363102011531),(1575,117570471193471488425607174),(1576,1085496717913743495),(1577,75264524655624065786445995),(1578,1085497267669303441),(1579,8892294512816187367510),(1580,576529479162904635),(1581,40047658884367133403066093822995513403),(1582,1085496716705767594),(1583,132506923409578),(1584,1058474019497042121),(1585,129206979223647),(1586,1013428677307007121),(1587,68917073725751215135105169),(1588,68917073626653331433922705),(1590,7896039728446342111318),(1591,963867087817875542),(1592,1013427569674379291),(1593,8486515701484189491394),(1594,8412728721340859170969),(1595,529894558358796969765200052310)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577934,get4 s2577934 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577934 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x77a54ccc2512cd 0x31dc12a80890bba 0x31bc481822f16ca 0x5dc17a87b1064e) (w 0x31bc371817b0d42 0x302a044c253121e 0x31c412a8c6b840a 0x1b8c17981f10c0a)) (q (w 0x1da404486c302f2 0x243c19382f50f62 0x1da2044c25302ee 0x1ef41458a99178a) (w 0x243c19382cb0112 0x1d3c18b825302ee 0x13343d840898ed2 0x16a2129c63308ce))) (q (q (w 0x4cc5d442f586ee 0x18f607b863c899b 0x2ec2487c3f113e1 0x16a254cc605062e) (w 0x13d21c4c3890706 0x16b44844bb193e2 0x49c01388e8978b 0x23a615682b10256)) (q (w 0x13c2637c02d0401 0x182461e4c7790c6 0x31ee2c487b698f3 0x13d263ec547167d) (w 0x239a63fcaaf091e 0x124420248e7862e 0x28ba640c4f509ee 0x1f02641c139062e)))) (q (q (q (w 0x164431740898112 0x1ccc2c888ec990b 0x66427c48ed8bd6 0x32262eb87b6990f) (w 0x147c29183710a79 0x233c1da834c86e3 0x12fc4e2453d8b4e 0x323602485aa9917)) (q (w 0x242255dc3171575 0x18143a783171262 0x1ccc2c887c10ed2 0xe644da49318112) (w 0x323c4a887bc991f 0x1d3c49882050482 0x1edc2c687b90ed2 0x1ccc2c9879d0b22))) (q (q (w 0x323c47e4c918112 0x81c16786810a02 0x1ecc6488931040a 0x1ee43b4874f0e0e) (w 0x1e742c887b70b1a 0x1efc04487330b26 0xbc618b82f0859f 0x9fc61648fd8516)) (q (w 0x22447682ce9263 0x1ec431a8a1c859f 0x1da418b84670f82 0x4ec62742cf859e) (w 0x30bc4b78534943b 0xc9413f854106b2 0x310c265853d093e 0x65453384f909ee))))) (q (q (q (q (w 0x1f043c087b50dc6 0x1e741fe85910f6e 0x1ccc2c387bb0b26 0x25be09c88e6864b) (w 0x177447687bd064a 0x1ccc3a785910f6e 0x23b63028c0a864b 0x1da41678c2f98e2)) (q (w 0x18c462c4c4f8f82 0x18f6079863c991f 0x73462d8b530f75 0x15bc3db8c7309fa) (w 0x323c4338c63136a 0x313c102820d0f72 0x1ccc3a787810f7e 0x22416783250f82))) (q (q (w 0x13044d34b538ed2 0x6746328b03189f 0x1a1c28183709607 0x97c64486470d02) (w 0x16b438387b30492 0x72448b425f8bd6 0xdc6103820b0396 0x15242bc89c30e11)) (q (w 0x6742078aa50b4e 0x92412e825f0d42 0x18bc31987bb06e2 0x1c1c3d9877f050a) (w 0x81c302874f062e 0x2a7212fc20d0f72 0x30bc12f868798e2 0x1f04167832516a6)))) (q (q (q (w 0x97e04487330ed2 0x67440989a718c9 0x20c03b879d0d42 0x2a763c087b500e2) (w 0x73462d89cb0f75 0x26d435087b718e6 0x97c4338c631606 0x81410687b9153a)) (q (w 0x1e043da8b53185e 0x1f04399874f062e 0x1da404482cf064a 0x97e26089f08113) (w 0x1ef414586870f81 0x1da416780890e9e 0xb3e4d388548113 0x269a192c9a709f1))) (q (q (w 0x1a1e27b84f90996 0x26d603f807d0c85 0x14f22b5c19d0ad5 0xff42d4453d888e) (w 0x1e0c02d8a849397 0x2c144de4a9d8ade 0x8b411c856c9607 0x8e65f48254845b)) (q (w 0x16a25a9c60b1879 0x2062206c541081a 0x2d9c52c4be9862e 0x7fc2d24b6793d2) (w 0x29de2618a76985f 0x13d262dc54b0699 0x313c27c4c71934e 0x6646404c4f89ee)))))) (q (q (q (q (q (w 0x32061c181288333 0xaa40dd88e90591 0x1bbc2e286f291d3 0x20b446487e69913) (w 0x1fcc2c587aa905b 0x1eb41f188829193 0xa42441c4e308e6 0x11cc50b46618cc2)) (q (w 0x32462c68a9a991f 0x117a649c09104b1 0x198264ac329065a 0x2eda05dc1a50176) (w 0x18043f946618436 0xd4c4084c978c06 0x326638087609023 0x2dca41ec21b1079))) (q (q (w 0x5ca64dc23d046a 0x24412d4c9d80ee 0x32862c9879e993f 0x1a4a651c07103cd) (w 0x11cc3574ca580ee 0x1ea2441c88309c6 0x20c2653c58b0b02 0x20c2654c6f117a6)) (q (w 0x32a425e880317a2 0xf8435548319106 0x1d8234fcb390d3e 0x712161c2c30636) (w 0x16443d248838606 0x11cc3fd4b398b26 0x32a627284e307de 0x1f220c4c4bd0311)))) (q (q (q (w 0x180c3b04cab8c06 0x32be31987ca995b 0x16a2658c1e70ea1 0x9f6200854904fa) (w 0x2c62132c26504ad 0x346004cb3842e 0x4dc3394c01838a 0x22de2c888b6996b)) (q (w 0x1ea258fc7e1163d 0x2e265bc5930b0e 0x1ef205cc05f0ac6 0x12dc3394cb98c02) (w 0x79c01744b78976 0x14861a985208977 0x193265dc1390e01 0x44614464b8c96))) (q (q (w 0x18143b9464d800e 0x38c0b04c298ffa 0xf409344c5898a 0x32f62b98bba807b) (w 0x32fe223844f0251 0x3400380110cf9 0x1c00886789983 0x8f45984cc3801a)) (q (w 0xccc5644cc58b4a 0x2042663c337001e 0xb4a408c59309fe 0x8f42d246558caa) (w 0x332e0be86dc9993 0x134a666c6070fed 0x11cc5304ccf8272 0x60c3494cd186a6))))) (q (q (q (q (w 0x18143b84cd382fa 0x2f4450b8bd299ab 0x4e45354bd189ce 0x182c301877897a7) (w 0x18ec31a87fc99af 0x1dcc10687f099b3 0x33760cb886c99b7 0x1dca66fc0830ecd)) (q (w 0x18143934ad795ae 0x18144004ce1964e 0x18043ba4ce38c12 0x1b92671cce30ef2) (w 0xe7c0d94ce582f6 0x32743504ce78666 0x6040be86b299d3 0x330e3ee8cc299d7))) (q (q (w 0x2922676cb1502dd 0x1a943264cef8106 0x33ce03b869a99e3 0x277264ec0ef1939) (w 0x1bc267ac6c1162a 0x12f43764cf7897a 0x9fc6614cf98ffa 0x33dc4014cfb84ea)) (q (w 0x193e32786a099ef 0x2d8a67ec1dd0b4d 0x1a4267fc2790322 0x214a680c1830302) (w 0x2a4458f4d0385ae 0x341e1868b1e9a0b 0x292266accd719a9 0x6444364d0980ee)))) (q (q (q (w 0x34361cc8ac89a17 0x2a1a687c5e51019 0x16642f74d118966 0x17943f745998c22) (w 0xf6c41445ef8b22 0x604543461189ce 0x33b2414c1811426 0x20a2509c31d1622)) (q (w 0x2002414c31d08ea 0x262a543cc97199a 0x16fe25784b10b7e 0x325e66b8cd50fed) (w 0x33363938d0517f5 0x1ab2341c30f0d05 0x16a21f1c7ab07c6 0x2a64378452d8a5a))) (q (q (w 0x2ffc52c4cd59006 0x1fda66bc7bb0f6e 0x3212676c779041a 0x1f043db8d058c02) (w 0xad42f385e51242 0x1efa414c829063a 0x300a689c5e70bb6 0x27fa471ccc311c6)) (q (w 0x87c2b74d15847e 0x3466606862e9a2f 0x9ec68dc5431661 0xc743174d1d8372) (w 0x13862cc84e09a3f 0xc342ccc30f1985 0x1a94186864c9a43 0x348e0c18cd30c9b))))))) (q (q (q (q (q (q (w 0x138a692ccdd0d51 0x338c3174d2799ee 0x1b243028c849a53 0x20a418e86bd0da6) (w 0xe844a48bee9a57 0xc9c187827b0e4e 0x338c11f818d061a 0x1ba45de87ec9293)) (q (w 0x347c2c887ef0fd6 0x338c4ff894919c6 0x8fc69585e10d2a 0x25262ed85e5063a) (w 0x26aa4ffca990dd1 0x1fbc3f587e70b8a 0x325c68c4d2b8fd2 0x252618e85e51292))) (q (q (w 0x17943648591187d 0x1af4302831d09b6 0x252441482d90da6 0x179c5fe8ac89293) (w 0x330261fc5e50732 0xc7468a4d1984f2 0x34b645586ce9a2b 0x200c3ff8d050fd9)) (q (w 0x179418e85e10bb6 0xc742f08d2c9a5f 0x179436485910da6 0x2be439b48299052) (w 0x2842696ca8707be 0x6ac2b74d31832e 0x34d630087269a67 0x18bc1818d37963e)))) (q (q (q (w 0xc142f08d39863a 0x323c3db4d3b9292 0x34ec2c887ef0dd2 0x17944a483071a5e) (w 0x1b9c6604c8f8bce 0x1fac5de86e89983 0xc1c18e8c850fde 0x34bc2f285e11292)) (q (w 0x12bc49c84b0977b 0x24e61cc856f05fa 0x1f02418c5eb1061 0x20c44908c858c02) (w 0x2a1c29d89391063 0x34bc26d82b5177a 0x17844918949060e 0x323c51a85e70bca))) (q (q (w 0x262c51449399052 0x20c25dec347072a 0x20343178a871596 0x179c6478a351272) (w 0xad418385e11246 0x34bc4a4831d047e 0x334a418c5e51052 0x24e64a48831060e)) (q (w 0xc9c18183051a31 0x24e40be83070dce 0x20a416c883102ee 0x34dc31748299292) (w 0x1b3423a87ba9063 0x25265c887b89273 0x19fc5c8c4bd13d1 0x323e33888590cfa))))) (q (q (q (q (w 0x1dda664c2771991 0x1af43bc8775104e 0x1ec3d64827862e 0x305c3564d198d5e) (w 0x8e0118a1e982f 0xbda50fc27919f5 0xd1420c42f7862e 0x2fe63ea8bf88833)) (q (w 0x29ca622c4d51889 0xd2455c4a73867e 0x295619f8a549573 0x28ba150c02d0541) (w 0xcf45cc4a2f8636 0x2d5e1718b569733 0x250a268c4d11419 0xcfc63949438c6a))) (q (q (w 0x31ce0058d2c941b 0x2b6a463cbe1118d 0xab44744adb8c16 0x31f61a18c7c91d3) (w 0x31a21b8c1a506e1 0xc6445b4c698316 0x14862c78520916f 0x20ea573c97f15cd)) (q (w 0x18e42f9483b97c2 0x34b62c9824699f7 0x17c2417c317105d 0x69448b4d2f8c62) (w 0x245e26c8b10834b 0xb02267c4cf1951 0x5fc55f4b118632 0x32a65438d2a957f)))) (q (q (q (w 0x28c2695c589127d 0x135400d4a318c02 0x135619f8ab88037 0x30c255cc3451731) (w 0xc5c4b34b998636 0x134631c84d092cf 0x31f2618cc7319c5 0x188c2cb4c73867a)) (q (w 0x20be606882e8b2f 0x245a29ecbe10a79 0x14ec5de4c7d863a 0x181e3038d2a977b) (w 0x250a695c3db0b51 0x1c9c1d08cc10ae6 0x250e5438be71986 0x10cc220834702cd))) (q (q (w 0x8cc60041679686 0x34f661e8b269a77 0x1ee43dd8261181d 0x2e3613c8b8c9a7f) (w 0x2dea6a0c07b1889 0x34143e84b7b8c02 0x1f342f287c71052 0x2922682c31d1052)) (q (w 0x1efa6a1c6d3161a 0xc7435786d1193a 0x18045658d42993b 0x345618e8d15150e) (w 0x350e3568d090d9d 0x1a5466b831d1a2a 0x1b3266bcc9d0bca 0x11dc36786d316f6)))))) (q (q (q (q (q (w 0x32d43274b7b863a 0x33a455f80eb07d6 0x11ec240807704c2 0x1dfc37186a10f76) (w 0x2dec36187070f66 0x3ae18e8c9d19ae 0x17943538d090d91 0x1b4a1f5c31d0b22)) (q (w 0x347c30086b11a12 0xc746a1831d07d6 0x16442f287b687d7 0x1f043de86010c5e) (w 0x66c1f5c31d07d6 0x17840bb8d05033a 0x1dbc1a9876688f7 0x193e2f287c68903))) (q (q (w 0x1aa25bdc8291875 0x30ee1068cdb04c2 0x13e464eca67093d 0x335e4e48415196b) (w 0x34f266dcb7f0ed1 0x233c64e4ce999c6 0x32760bf8692919f 0x2fea674c2d719d1)) (q (w 0x2dea682c30d061e 0x5e43794b7b863a 0x34f60bc86ec9a2b 0x3ac4fd88ab1a29) (w 0x3442455c31d060e 0x1c240bc89e908ee 0xc0c66086b70e4e 0x34465c68305060e)))) (q (q (q (w 0x350e182830317f5 0x11ec4558b8d1a22 0x10745bb48ab863a 0x5fc0758a970986) (w 0x1ffc3de86cf0d5a 0xc141818b1e81d7 0x22ac0758b8d1a23 0x13da075cb7b08f6)) (q (w 0x27a43cb48ab9826 0x22ac25985050f36 0x6f45ab84970922 0x20c618183051062) (w 0x1244455c5051155 0x1e5458f8b57092e 0xc1418188310fc2 0xc7423d8b7b01d6))) (q (q (w 0x13e2075c23f1a1e 0x338c68f483193e2 0x3ae11f8d0f01d6 0xfaa5bdc2d51999) (w 0x330435b817904fe 0x2dec19383070606 0xc740758d03060a 0x5e464e4b7b88f6)) (q (w 0xfae1f58b8d93f6 0x2dee18e8b7b1a51 0x304e27a8491155d 0xc9c11a8d391a51) (w 0x3ac6818b7b05b2 0x193a5bdc31d08f6 0x233c27c4c9d8b22 0x224a467c40f04fe))))) (q (q (q (q (w 0x32d41a28379000e 0xc34601884f07fa 0x1fb2449c8cf061e 0x224c1f54d0f8bca) (w 0x20a411f8c9d119e 0x164c075847b1a06 0x1f544f843eb96f6 0x179442783fd14aa)) (q (w 0xc0c0e28be71806 0xb6419382351a06 0xff45bc84f69127 0x1df4555834c919f) (w 0x17bc2e288cf1882 0x4c424881c30c46 0x2ae447480ff008e 0x193c44983110562))) (q (q (w 0x16344148327046a 0x11ec68185930b22 0x2dec1f582d919ba 0x17943f545ef81d6) (w 0x17be5bd85910bde 0x1c9c1d088cf1805 0x17bc6874893861a 0xc9c11a864f1126)) (q (w 0x164c2c883eb05b2 0x3ac6818b7b0c46 0x3ae2ed847b1052 0x31121f5c86912fd) (w 0x11ee03d83e587ca 0x17be34d876f0ece 0x1eba327cc950efd 0x11ee35887ef08f6)))) (q (q (q (w 0x562075c5e101d5 0x1cfc3a1873b0b8a 0x6ec13488790e82 0x41c0468b5482b3) (w 0x323c42d4829833e 0x2db4414889381f6 0xbe418382fd0592 0x232c5ca8255044e)) (q (w 0x5640dc83c103a2 0xb5c15a80eb0bca 0x1cec3948aa69053 0x1d0439f87430e8a) (w 0x233e2b989268e53 0x20b4543893f1951 0x249c4f487f6924f 0x200439887f8924f))) (q (q (w 0x12cc1c689270e63 0x1fb2493c96b0962 0x200c3fd87f5119e 0x41c06689270ffe) (w 0xbe417e82c916da 0x1ca40e88255040a 0x20a45b281950622 0x2a1c2f2882d02b2)) (q (w 0x6e40dd80eb056a 0x29bc39d410785ae 0x17140cd85e50d72 0x1cfc1e087430e66) (w 0x3ac13488790e82 0x2b2c04a41598376 0x86c18882a10322 0x74412c8255172a)))))))) (q (q (q (q (q (q (q (w 0xb5c0dc81bb0782 0x74443f47299246 0x1ae42e28a5e9053 0x1d0c3a287330e76) (w 0xc4441487410e7e 0x3ac3948b65032a 0x56408381b90376 0x133c35741078bca)) (q (w 0x1ada0acc7cf0f7e 0x1daa394c3a11696 0xc5c3b9869b12e2 0x1da4239876a919f) (w 0x233e18b88cf124f 0x201c3f4858f0f51 0x24fe565862f100f 0x29ba52acce31246))) (q (q (w 0x1cec35c8a5f8b8a 0x1cfc3a187450e66 0x1714369473b8e82 0x1dcc52f876e8e8b) (w 0x1af43b487790eea 0x20b45438c3d14bf 0x1dbc5bf8aa69697 0x1da43bc87750ee6)) (q (w 0x297c3bb4b79862e 0x29ac56587a494bf 0x248c40c88cd0d4e 0x2c5c5254b7b99c6) (w 0x2dec3dd86ab0d9a 0x1b72525ca5f062e 0x1dcc3b5869b0312 0x13820c4c3170ef2)))) (q (q (q (w 0x1c9c66184bd08e6 0x307c66087090742 0x13861838303060a 0x1de43b589d30db9) (w 0x5dc31783170ed2 0x18424e9c82d150e 0x1adc471831701de 0xc3c5c58c1f164e)) (q (w 0x274c0c682f3061a 0x1846543817709c2 0x200c3e78cf70c2d 0x1fec3fa85731a0a) (w 0x184654386111006 0x1dd43b588b30db9 0xc5c31384e10ef2 0xc1410d8bf289c3))) (q (q (w 0x248c270893e9167 0xc5c52a44e199c6 0x1386270818d14be 0x160c6718c3d0eed) (w 0x22cc27087fb0fda 0xf042f289230c22 0x330a270c10701d6 0x2f9c1d087271356)) (q (w 0x18465438303060a 0x27e43bb48e39696 0x1bc436880ef1a86 0x29fa471c8e30f7e) (w 0x274e18183051166 0x292a52acacb100d 0x238e49188e313a6 0x227c181830514fd))))) (q (q (q (q (w 0x6742f288e293a7 0x41c27081950336 0x1f3a083c17701d6 0x209c3b544e19a4e) (w 0x16243f54827862e 0x31ec3dc4a4b8fe6 0x1d04203806a94bf 0x54416444078e86)) (q (w 0x232c12a807105f2 0x2f84060810303a2 0x41c0bb80eb080e 0x54618383230642) (w 0x1af2203c8a1118d 0x1de43b586dd030e 0x163c3cf4187862e 0x163c3d747438f8e))) (q (q (w 0x18bc5e887429143 0x184c25e8c888e87 0x1daa53fcce30c2e 0x1ec436286e50e36) (w 0x333a53fc57114fe 0x1bcc369877901de 0x138453f87d10f82 0xc8c0bb88c7030e)) (q (w 0x41c0a889411716 0x166c1fc8044830f 0x261c4a6856307a2 0x2e541508095044e) (w 0x6a40e888cb04aa 0x61c0c8830d061e 0x1794491832317c2 0xc840758151113e)))) (q (q (q (w 0xa844494045820e 0x61e12c8b950592 0x18fa270cce30e85 0x2b523a1c2570ac6) (w 0x13843a182511246 0x8f4203818703ae 0x19f20c3c5e5118e 0xa8407d86ff1576)) (q (w 0x9645ca82c9040a 0xe2402340fb84aa 0xe24163812c8713 0x61c23680fb03ae) (w 0x8f418882a90562 0x6340608941118e 0x227c2f28045032e 0xc84191815119c6))) (q (q (w 0x116083817701d6 0x2544e081dd12b5 0xbe41648b6d130e 0x2cc412a8b950a96) (w 0x179441481d11196 0x65419083050206 0x9c45f0819d0336 0x77458285a881f7)) (q (w 0x158c15080951382 0x54612a8259172a 0x7742d4868f1379 0x17145118670830f) (w 0x74630b86130966 0x1b4c3d780791491 0x1dda0eec7c10d62 0x1efc37886d10e36)))))) (q (q (q (q (q (w 0x77467181d08543 0x1ac10e85630542 0x7462b880eb0182 0x74412b87830129) (w 0x101c0a881d7030e 0x250449188c7047a 0x9c407d83210bca 0x66c0ce80c100d6)) (q (w 0x5dc0838045032a 0x22cc308404581d6 0x248c0a8c269020f 0x20b43948ccc830f) (w 0xb2c16b8c1f17f6 0x270c19383051166 0x29620c3c923030e 0x250c60f41d188e6))) (q (q (w 0xc1413483031166 0x248c0c382d9064e 0x1142f283070782 0x62449f418781d6) (w 0x18ba0c4c92319c6 0x1a8a150cce3119e 0x562163ccd319ca 0x20b415087cf19ee)) (q (w 0x9bc2f28189058e 0x15a4416862e82b3 0x8bc11e8ce31246 0xb641178861104e) (w 0x270c19383110596 0x29645fc415982b2 0xc346618bfb0742 0x98c13481591716)))) (q (q (q (w 0x7445fc41898bca 0x348460f8bfb0742 0x17940c48925061a 0x6260ac826904c6) (w 0x17942c187d50351 0xc3c16b8ce91986 0x5640c489c3064e 0x11407583c1030e)) (q (w 0x544075873a82b3 0x12cc1e141519246 0x5462f28150830f 0x274c5ab84971155) (w 0x3ac39787391586 0x2f9a0c4c04502b2 0x34dc49188b31356 0x8d418182691986))) (q (q (w 0x62413483a10bca 0x54411a830310f2 0x5b4083415181d6 0xc9c18282d717be) (w 0x41e02280eb02a2 0x20640a8c1790dd1 0x338c47189fb1a7a 0x17945bc826904de)) (q (w 0x5b608380eb113e 0x1b44357818511c5 0x9bc134816d0de2 0x3ac083889f0bca) (w 0x2fec1d08a6e82db 0xbcc5fc86b71986 0x98c134816d061a 0x3ac083889f0bca))))) (q (q (q (q (w 0x1dd4553877282db 0x2c5c53d41898ef2 0xc5c40c86ed0d56 0x4c20c4cce30312) (w 0x29ea0e8c4f9172e 0x1a9c3b788cd062e 0x74423681890dd2 0xac447480e901fe)) (q (w 0x98c13782690622 0x2d9c58f40ff85b2 0x348443c8bf90742 0x9a40ac80ff061a) (w 0x41c44f85e504c6 0x3fe022816d01d6 0x1bc4074817b13ed 0x1abc18b830d11d2))) (q (q (w 0x5b407f8b1b17f6 0xad4134826f04c6 0x3ac083889f008a 0x18bc52a882c81ff) (w 0x5665bc8ce31246 0x1fec3f68be90eed 0xb640838ce302b2 0x179402280ff064e)) (q (w 0x9c44e18c1481ff 0x8e2083cd0313a6 0xc1444f823d045e 0x3fc08381c104ee) (w 0x1ba2022c0eb008a 0x1edc3b786c914ea 0x1162f0804481d7 0x3fe3e884730f81)))) (q (q (q (w 0x9c44a08b87080d 0x1dc42c4876e82b3 0x1ba42c486ea82db 0x74603b86a88313) (w 0x1f2a11ccd3d0d99 0x18043fe42a1900a 0xb6630088028593 0x1eba179c1790dc9)) (q (w 0x14e46154389961e 0xf0666183a10be2 0x13862b6824d07a9 0x12a2022c5e70089) (w 0x984407442d885a 0x1b3c0bc86ee8c23 0x1dd45d787f28d1f 0x162c3d247298dde))) (q (q (w 0x1ce645087ee8e5f 0x3c199809307b1 0x330239dc0090662 0x2e3413a86b702f2) (w 0x1dcc2c1876e8e87 0x1f2c2c187c6904f 0xbc610282f090c3 0x307a1bac37504a9)) (q (w 0x224e3848bfb08e6 0x1f2a44fc6090ee5 0x22863fd87bb08e6 0x2a5a455c9270eed) (w 0x9a419348cb883a 0x1dac30587c8919f 0x23a60e3893691c7 0x24963fd85830fd9))))))) (q (q (q (q (q (q (w 0x311a493c05f04ad 0x6ac5f94085810a 0x250e1f08c44927f 0x28024c3c21b15a9) (w 0xe6431f49ab843a 0x27de02f8a9493a7 0x1d9a4fdc5791485 0x4b2500c76f0b1e)) (q (w 0x1f9a521c37906fa 0x32e43e0472f8e5e 0x29be13685a894ab 0x120253ac8b907a1) (w 0x34ca240cbe30c0a 0x163c3d34a7b90d6 0x18fa397c72f0b12 0x1eba53fc05d00aa))) (q (q (w 0x337c0418a958c0a 0x2c6e2008b7c9587 0x218a5a5c4011899 0x135c3dc4b67884e) (w 0x2dee1c889a696f3 0x2dfe1cc8a811379 0x248a5cbc59f1385 0xe644a58ac906c6)) (q (w 0x1dc69f4baf8006 0xff44bb895a97a3 0x219c44b84671472 0x15ac1d58c6497bf) (w 0x2f443504be9833a 0x2f7c26b876917d2 0x17942ed88970012 0x119c34a8c3f1122)))) (q (q (q (w 0x130c2e74bdf90ce 0x2f443468a388b9f 0x1da435084ff041a 0x2de426b89210f6e) (w 0x22442f282b508ce 0x34345ef88670116 0x1a3634a88670006 0x2f2456881531301)) (q (w 0x24dc5be8bcb10c6 0x119c34681d70122 0x219c44b80090006 0xd44336828e82a7) (w 0xf0c1518439017e 0x2ffc2f885af11d6 0x1eec27f853910ca 0x187c26b89210f6e))) (q (q (w 0x176c45882b50c4a 0x17845bc815305d6 0xc1400340bf8bca 0x2784579854b0606) (w 0x225c05f8a3907fa 0x179450681530bb6 0x15ba05fc46710ce 0x1a540ebc39905fa)) (q (w 0xe6451983f71502 0x225c4338153017e 0xa4c52c40bf88ce 0x26843f187d50fba) (w 0x1e8a0a9c46d08ce 0x13643d2428f89b2 0xf0e26c87a886a3 0x2423388631465))))) (q (q (q (q (w 0x2fe2f380be8cdb 0x1eba346c4d90e09 0x2a9c3de48eb89b2 0x28e626b88509243) (w 0x1eea553c4d70f6d 0x13fc4f54bd189ae 0x2b1c0c38a2297bf 0x219426b87bd09fe)) (q (w 0x17845bc85db1162 0x2fc51c8bd1154e 0x219c2f089231596 0x2c0a38ae2830f) (w 0x12bc25f8432958f 0x29fc571c4670962 0x61c2f0800b0736 0x61e2f38867017e))) (q (q (w 0x10e2a680430715 0x13fc5f4c4d90f55 0x13643d34bf993d6 0x12a420e8a8e982b) (w 0x30542e28bf9071a 0x71c5ca4bf997d2 0xcc419983d0987f 0x187c1498816988f)) (q (w 0x3c0098678902f 0x18943148556989b 0xd1c1d68a288aaf 0x27f42f08ae298f7) (w 0xff405f8a390736 0x2912571c18708ce 0x229c4d38bdb18c6 0x119c1fe8a73112e)))) (q (q (q (w 0x14146318ab0948b 0x229c42784f7159e 0x119c1fe8a73112e 0x2bf40ce80928a0b) (w 0x29144c184bf069a 0xff453988a70a0a 0x2cfa5edc89708ce 0x26f40498b050142)) (q (w 0xff405f8bdb13a6 0x2b8c0058897114e 0x14145228983097e 0x562571c467030e) (w 0x29144c184c301f6 0x119c0c385db0a0a 0x93459f40fb95c6 0x274c4de856f160a))) (q (q (w 0x2b8c34a80fb18c6 0x14145228983097e 0x61c23383fd017e 0x12a205fc897114e) (w 0x3ee23389c108c2 0x61e4ad851315e5 0x256e51d851313c1 0x2bca05fc5e7017d)) (q (w 0x2b3c1cc8187070a 0x144c28a85a293a7 0x179c05f886693c3 0x2b8e1bd8366817f) (w 0x12ba05fc5e5017d 0x2dea5edc39b13fa 0x10bc4b54b7b8666 0x3c009868c9913)))))) (q (q (q (q (q (w 0x325626c8766991f 0x32765da839f0951 0x1d323b4c4d70ed1 0x323a26cc0bf09b2) (w 0x237c4754c8f8012 0xb442368be90c3e 0x22bc278848b17ca 0x13644338467147e)) (q (w 0x278e54489e291bf 0x2f92544c2cb12cd 0x136423382d10336 0x10944e283c297cb) (w 0x119c46f89e317f2 0x17644578c8f051e 0x23ac43385e306a2 0x2684231899691bf))) (q (q (w 0x1a34064846a88c7 0x2f22346c86706ce 0x278e23382eb032a 0xc0c1908203000d) (w 0x25a414780350052 0x158c59788a3039a 0x18b42cd859f0af2 0x323c5f284d910ce)) (q (w 0x228c5cd895e8053 0xa42b482050436 0x102434689e3192a 0x13d4278835109b2) (w 0x265c64e84a9095a 0x26641e1402988ce 0xd4430f8029006b 0x171423384f517ca)))) (q (q (q (w 0x10944e280348053 0x219c30f85c50052 0x13c41a88c8f051e 0x23ac23384f517ca) (w 0x178c45788df08c6 0x2fa464785090bb2 0xa62338867051e 0x259a346c333131d)) (q (w 0x205c3ee48a381da 0x278434648178faa 0x54a07dc46701f6 0xf420a9c5e30722) (w 0x21ac0a984a908c2 0xa407d8467147e 0x1d3a07dc46709e2 0x184a46fc0bf09ae))) (q (q (w 0x1714309c6250c3e 0x263e30f8a5a92d3 0x263c4ccc4d71211 0x291451d85190a6e) (w 0x1b3a4c7c86508da 0x14dc2fa82d112d2 0x23841b1802d0a6a 0x15cc17088df0c3e)) (q (w 0x24824b4cb7917a2 0x25a4553892189ae 0x11b451c898f17a2 0x21ac4d388b113e2) (w 0x3ec43288970e56 0xa4452846709ee 0x2fc26b808892d3 0x263c4b58968931f))))) (q (q (q (q (w 0x2e84504496981f6 0x344069853507ae 0x2f42068c379070a 0x34455389d31242) (w 0x25a421f8433093e 0x22c44f8846d131e 0xa4395886b134e 0xb84432889708ce)) (q (w 0x318c56640d181f6 0x13c407d80d10052 0x178c40b40d188ce 0x11b424489a10fc6) (w 0x2f7c3ab40fb88ce 0x1d6c3ac87610eba 0x1dc0b54817817e 0x1cfa490c62d02d7))) (q (q (w 0x1aac27f892114a6 0x189431487e90fe2 0x5ae0b586a68e7f 0x248643a898904b5) (w 0x187c3f3857302d6 0x119c31286290c5a 0x15cc27f855682d7 0x155c54986ca8aaf)) (q (w 0x171430f816b0a72 0xfdc1ff83fd0e7e 0x21d20b5c46707e2 0x1b4c27f89a314a6) (w 0x187c0b587f70fde 0xfc41fb86250c52 0x15cc490416b88ce 0x1b3c3f988011346)))) (q (q (q (w 0x205c0b587f90fd6 0x18a430f81050062 0xfdc1fe80bf0c4a 0x5ae074846707e2) (w 0x4540db83550e1d 0x25e44f541158202 0x5ac3fd88030fea 0xf2423580c9022a)) (q (w 0x12a4099838d0796 0x114c1fb88a5095a 0x5dc43583f101f6 0x119c06883fd0bc6) (w 0x2a3c3ea41158052 0x218c3f082930fb2 0x178c08a841d084a 0xa423380d110d6))) (q (q (w 0x10942888862822b 0xfc41fe881b149e 0x13d42ec811482d7 0x5ac1fe83f101f6) (w 0x119c014886b01a2 0x45626b8bfe81f7 0xff45e885730c25 0x2194014846701a2)) (q (w 0x3ec5bc88b1022a 0xd561cd8ac682d7 0x107431285af1331 0x146427e80291036) (w 0x4540b58acb1246 0x119c06883fd1162 0x175c0b5c0fb0052 0x135e26b89148793))))))))) (q (q (q (q (q (q (q (q (w 0x2f44254838d0aae 0xa4068886507fa 0x2a9c5bc846702d6 0x1da22abc0fb0792) (w 0x184e46f862512ae 0x19d449483a7071d 0x68c028828d0c8a 0x27ac2ac85b50656)) (q (w 0x5c2b986250c52 0x13fc30983551472 0x155c20e842909ae 0xee45bc83c9154e) (w 0x218c1fe8bd111be 0xa443580d110ca 0x119c0b580fb112e 0x2b2c2eb892280a3))) (q (q (w 0x3ec1fe816b00a2 0xa6014846701a2 0x66c5ec40518bbe 0x34646f846705a2) (w 0x2f4207dc5dd0051 0x3ec55389d31072 0x219c23384f701a2 0x11b402888651162)) (q (w 0x288c5198a3881f7 0x2f620b5c86717b6 0x1774553883705a2 0xff41f88bd113e2) (w 0x21ac233846d01f6 0x237c44b88670052 0x39207dc0511162 0x11440f480c30556)))) (q (q (q (w 0x17c42e181950336 0x12b42ee8aa70a72 0x13d443180d1084e 0x21ac05f861f09e2) (w 0x2f4445888970052 0x119c43380fb1306 0x34601485d500a2 0x318c40d8b6702d5)) (q (w 0x3440288867112e 0xa6014846710d6 0x2f94028c5d9115d 0x130464789a109f2) (w 0x34614784670052 0x12cc312861f1365 0x171430f891d0052 0x178c1a8803511d6))) (q (q (w 0x23ac5f4861f0b8a 0x226201ac05101a2 0x13ac24389a10662 0x1464f084bf0982) (w 0x2f7444c82d10ea9 0x13ac245848708ca 0x562068c0bf08ce 0x67404982710206)) (q (w 0x11ac2a5802b01cb 0xf5c250839b15e6 0x130c1ab8aed137a 0x119c27c85eb0052) (w 0xcc44de40fb93c2 0x278407d895b069a 0x119c01484bf0982 0x31d45ee40fb8bd6))))) (q (q (q (q (w 0xf441c6881705a2 0x178c25f834d06ae 0x142423384c1149e 0xb440cd86c682b3) (w 0x3ec62381590eaa 0x2fc2f180d109f2 0xd42338029097e 0x1f8c3cb834c81a3)) (q (w 0x39207dc489090e 0x39626189f30a96 0x1fec0acc573137d 0xe6c235802b01ca) (w 0xf441eb87f50942 0x200c1a68357137a 0x17642f18c470fc6 0x12cc06880fb09f2))) (q (q (w 0x119c01484bf0982 0x54c1e840d1806a 0x12240288465188e 0x146014803508ce) (w 0x278401480e508cd 0x13044f0834d01cb 0x311c2338029097e 0x26f42f185d909f2)) (q (w 0x128423583d70056 0x2bb41cd805106ae 0x12fc26089e1069a 0xd462384670052) (w 0x7041e087e281f7 0x1cc20a9c1c3037a 0xc420b5c61f10f6 0x13fc2ae82050602)))) (q (q (q (w 0x5ac40087f70fde 0x67402181bb0372 0x130c25986250c52 0xd3423384f90052) (w 0x12fc260861f02a6 0xa4252838d08ce 0x311c1eb802b14e2 0xe2a021c3d10736)) (q (w 0x259408e81b30a9a 0x11ac015804308d6 0xf44250839b07ae 0x54c25f834d06ae) (w 0x187c0688509149e 0x17642f18c4701f6 0x1304028803509f2 0x1fd2021c02908ce))) (q (q (w 0x10c40187fb02b2 0x14242ec80fb149e 0x119c26084b3006a 0x14e451340358052) (w 0xd62ef80348087 0x11ac61b8a9317b9 0x262c2b484a1073e 0x2eec2b88573182a)) (q (w 0x22bc1a885c50a72 0xddc28485d90bc6 0x23ac4e2834d0786 0xa3c5f484d9191e) (w 0x130425986250c3e 0x119c01a84e9097e 0x32f43ec40518052 0x18943ee87e50526)))))) (q (q (q (q (q (w 0x1e3c2e28cbc81a3 0x1e6c62687950f2e 0x293c068885d0012 0x1441fe85090bb2) (w 0x119c26084b30c4a 0xd62ef80350052 0x2f42028cc25057d 0x26f45bc841911f2)) (q (w 0x22c42f4811506b2 0x12cc05f86250c3e 0xd34433885d10ca 0xa425f84c1112e) (w 0x2fe01a88a708ce 0x284068c24d0125 0x2df43368abd0ade 0x21745758c730732))) (q (q (w 0x260428584bf069a 0xa426080bf134e 0xd444b8867114e 0x12cc49440fb88ce) (w 0x219c5658b79022b 0x3ec5e880bf0a16 0x2fe014803510ca 0xa443284b3137d)) (q (w 0x8343b440fb806a 0x1c448829712be 0x237c072827704e2 0x2bf40388b79154e) (w 0x18542e185c10736 0x152c07d85710b4e 0x187c28288650966 0xdec4e084a10c4a)))) (q (q (q (w 0x225c1a6885d13e6 0x119c45384bf0982 0x1a2c014803510ce 0x2f42072c0bf0bba) (w 0x21945bc80e5022a 0x15ba072c029006a 0x24a068cabd01a2 0x16e425889fd04e2)) (q (w 0x2df441d80a101a2 0xd344de837b0cda 0x2b3c4c084bf0982 0x2fc2ee80e50732) (w 0x219c453802910ba 0x2862338035112e 0x2845e88043149d 0x2a9c07289bd069e))) (q (q (w 0x130431488b10bba 0x229c014889710ba 0x2fc233803510ce 0x2ed2014c0bf0baa) (w 0x303a01ac347084e 0x11dc360404380e2 0x2fe0da893e8143 0x2fa068c42f1685)) (q (w 0x8dc03740bf835e 0x2892072c0ad0162 0x239448140fb8432 0x1e441a64115864e) (w 0x3c44b3411d8fba 0x100c4db8bb082a7 0xabc07341598812 0x159a0b5c129025e))))) (q (q (q (q (w 0x2aac4d341b58762 0xa36014862e83d3 0x1ff2147c9c305d1 0x1fc2149c6370c62) (w 0x1b2a155cca70b0a 0x2f542d342af85a2 0x1d1c45b876e8657 0x18c431987fa86a3)) (q (w 0xe3e53586b086ab 0xe9e6808c270d89 0x2c2a1d8cd23183d 0xa427143c18052) (w 0xf260148b328787 0x267a201c27b16c5 0x307a1dac3af076a 0x1066201830f061a))) (q (q (w 0x119665382ab0f4d 0x30f2233c40b09f1 0x98445b44778052 0x13660ca868689af) (w 0x1c9a149c2931005 0x1392271ca35061a 0xc3c27144e58052 0x233a271c6b10da6)) (q (w 0xc3c215850585c6 0x321a2abc18d061a 0xa40b745718816 0x170e139840c82df) (w 0x52309c02913dd 0x674233461f82f6 0x1896076816e88cf 0xa4a314c27916c5)))) (q (q (q (w 0x5e4360429386aa 0x5e431243558dc2 0x18b60dc8d1a8c4b 0x5c2127c1db049d) (w 0x20cc48941718052 0x1e7c31a87ae8c5f 0x19d65ce85528cdb 0xa43ad8b130d99)) (q (w 0x1cc610c81aa8e1f 0x1cfe3f481cd0eb5 0x1da666c8caf0fa1 0x5c240bc029145d) (w 0xa441f48378106 0x20ee07689169073 0x1eb241fca6b0d31 0xa40b9486592fa))) (q (q (w 0x1166014845882e7 0x5d2273c02909cd 0xa422e41758052 0x117e014845e88bb) (w 0xf1222dc02908b5 0xa41e343c58052 0x219e0148970878f 0x27e243ac0291521)) (q (w 0xa45dc487b8052 0x136014804c9123 0x1aa44bc02918f1 0xa45df406b8052) (w 0x22960148ade9133 0x2a6a453c0291781 0xa45a948af8052 0x237e0148c829163))))))) (q (q (q (q (q (q (w 0x3162475c0291461 0xa464848f98052 0x245e0148a049207 0x206248ec029157d) (w 0xa407548198052 0x24860148a1681d7 0x284a083c029020d 0xa432749298052)) (q (w 0x11601480448c9f 0xa32014c0290af5 0x18d4400457b8b12 0x1ab46088740927f) (w 0x31cc12e827f04e2 0x176c3ae87e10c3a 0x26da4adc5d70fd6 0x28624afc7950fc2))) (q (q (w 0x25961fe89a70bf2 0xda44b2895f1305 0x1f842ec85d712b6 0x29224adc3fd0f2a) (w 0x1e40cd86cf0c42 0x256c3d5819d0d5a 0x313a4afc91502ee 0x257e4af87950fc2)) (q (w 0x246c2eb8c450fd5 0xf6c4ad87ab0bd6 0x4e40b8496592be 0x1ab403c896492d3) (w 0x256c3d5895f081e 0x2b3c4f08b7a92b7 0x169a4afc48907fa 0x9c40354965847a)))) (q (q (q (w 0x3c422e497197c2 0x25f60e68b1092f3 0x26263108cef0f5d 0x263e2bc822d0b4d) (w 0x16aa4adc5d512b5 0x26660dc81f70afa 0x5ca4d1c35308bd 0x21ac63f49b38c42)) (q (w 0xfac11e8882937f 0x13b44db85490b4e 0xc8c63981951786 0x278e1c683c487d7) (w 0x17646128b0d1365 0x5dc0cd819d0bb6 0x1e9448b86a693d7 0x10744d149ef8c42))) (q (q (w 0x30042e682b108a2 0x3114038825712da 0x2dd40ca80891282 0x1ac4f783db10d6) (w 0xfac278862113d6 0x66c2ec8c250b5a 0x175c0bb819d0646 0x252228c95b0bb6)) (q (w 0x2da44a783df03a6 0xc140818549176e 0x2242288cf48b9b 0x18844f5806b0b9a) (w 0x6540bb85d90bb6 0xfac191819d0336 0xfac4c1895b0b5a 0x17fa1f5c95b0b5a))))) (q (q (q (q (w 0x26fc27c844d0b42 0x256c2d683eb064e 0x27cc1818ac887d7 0x2b8427481c5001e) (w 0x100c6648271136e 0x114624a8327137e 0x168c4358c7b134d 0x17e422884ef09d6)) (q (w 0x17644ad85ad07d6 0xb40ef43eb8a16 0x13ae19083ea88a3 0x215466481c5136d) (w 0xb7c2fd84eb137e 0xfae1f585fd05ca 0x1a940358d410f45 0x9fc13883db07fa))) (q (q (w 0x1f545f089e10f6a 0x18842ec85d707d6 0x13ae1a9897887d7 0x260a277c35308b9) (w 0x2754623895f136e 0x6a22e6cc7307fa 0x95a2fcc2e505be 0x5ca2fdc25518de)) (q (w 0x1dc350495f80ee 0x330c319872692f3 0x275617282df137f 0x95401685d703bd) (w 0x26b455449eb84ae 0x7d45e1886b165e 0x9541f589d513d6 0x2dec63b49ad860a)))) (q (q (q (w 0x6cc31f84ad0852 0x2e7408987af1786 0x175c4bf807100f2 0x1ac439381730fca) (w 0x23ea4f5c1770c42 0x15742ac838d0c1e 0x1fa427f861d0c36 0x175c4f586330fe2)) (q (w 0x84c4ea830305fa 0x26b4102821b0432 0x66c61283eb033a 0x157631988008ab3) (w 0x17541f585590ff2 0x5fc0b945598646 0x13d247dc0790c1f 0x130c27a49ad936e))) (q (q (w 0x27be099816e93d7 0x13e24fcc07102e5 0x20c1e349fd8a7a 0x10e405e866a940b) (w 0x28260ff8b1e8cd7 0xa32509c5870519 0x9e458f4a178b26 0xb8c16e8b1e9433)) (q (w 0x341a517c327144f 0x20240984a3184f2 0x28c45174a3382c2 0x1b3c35686ef061e) (w 0x5dc0c0818302fa 0x4a440480b29473 0x29160388174947f 0xc9a01ec03d163d)))))) (q (q (q (q (q (w 0x18dc1464a199432 0xc74041817494a7 0x2a3e29e84f694b7 0x2ca548c27f081e) (w 0x294c3fc415f82be 0x2ddc6714a538ffe 0x18dc022865314a6 0x1eac2c287ff0ff2)) (q (w 0x10141ff8809087e 0x29e40bb8c67134e 0x1f843ca8a390f9a 0x28c40af46538ff2) (w 0x194c65a84f7070e 0x26844d38a91061e 0x1e543f08a7918ce 0x57e51c87cd02ee))) (q (q (w 0x1b3c0af817f0d59 0x194e2ed804482bf 0x9220afc15f0d1d 0x164c6198c0b06e2) (w 0x1e4c3ef87ab182e 0x1a3e4db84f686e3 0x5dc55c87950fc2 0x5640af8a390f9a)) (q (w 0x1f340bb87950fc2 0x12aa0acc15f1472 0x37427b8433103a 0x5ec377815d02aa) (w 0x1ab42458491024e 0x1f8413c8b5703f2 0x28e43e6832702be 0x13040cc415582ee)))) (q (q (q (w 0x4ac0bd89f10d5a 0x2c7c18682b10dde 0x1f84193823502aa 0x28e43e681770f2a) (w 0x28fc0cc415582be 0xc3c377817b0d5a 0x48c092831f0476 0x1f340bb87950fc2)) (q (w 0x57c0aa8a271472 0x1ab420589b68247 0x1f8418786ef02f6 0x48c27a84f90f2a) (w 0x1f340bb8155144e 0x2aa091c15f1472 0x4e40bd86ad148a 0x8ec18787750dde))) (q (q (w 0x289c08f831f060a 0x3a40af81771656 0x204c4f840ab8246 0x1c404187ab18ca) (w 0x200409c81750e52 0x1d04688831d0eea 0x5ec3568b1d04f2 0x57c3ca87e10dde)) (q (w 0x2ac193812301d2 0x4960bb8a390f9a 0xecc519813306e1 0x132c3ae84f707e2) (w 0x27c408d8741008a 0x9a40fc86330932 0x2c7c400831716ae 0xc1c186877519c6))))) (q (q (q (q (w 0x97411a812518d2 0x1f8409180ab064e 0x28e43e681770f2a 0x2ae0ac87f902be) (w 0x48e3ba83c11001 0x2fb2092c5850519 0x245c3d541558016 0xdfc1bc89bc82b3)) (q (w 0xc742c3861082bf 0xdc60a28b548563 0x2b721d9c3db114d 0x772308c5690af2) (w 0x16b422a41dd8c42 0x1ca62d68aaa88ab 0x2076006800717e9 0x89c001808f17d5))) (q (q (w 0x96c0354a318446 0x170434a8b5a9467 0x39e07381288d2b 0x4a6005805f1699) (w 0x28e600780130029 0x16a2522c5d90f01 0x1dc0b845478a8e 0xd46417835094a7)) (q (w 0x1eba417c9f904b1 0x8541324a918c66 0x2a4e20085a684cb 0x86c1388b5d064d) (w 0x2a9e4bc81709537 0x26542938a210e11 0x2aae10d8c5704aa 0x11255ec6f70205)))) (q (q (q (w 0xc9c16d87bf0c62 0x5dc044827f0f82 0xb8c0bc86c2957f 0xc1c3848ac78dc6) (w 0x9fc18289c3064e 0x22255fcabf02ee 0x1eec3e086330ca6 0x2b361818abf957e)) (q (w 0x9e41938307158d 0x2afc1828acd0e12 0x60c3d84abf82ee 0x222563cabf0d42) (w 0x1eec31b8045060e 0x124462187bf155e 0x5dc3da87810932 0x5dc4f5814b158e))) (q (q (w 0x285c3ce414b958e 0x52c0bd86e2942f 0x1b0a0a5cabf0d42 0x2afc350814b02fe) (w 0x2ae45038c128297 0x2b1e0a584e4957f 0x39e1a1837f01cd 0x2b3618183050e11)) (q (w 0xa32567c6030519 0x2b7e3e086030c66 0x952553c133154d 0x2462228c25708a2) (w 0x9e45664af3965e 0x2c460ce8b0b864e 0xa04423825f16ad 0x1ed43c087b10336)))))))) (q (q (q (q (q (q (q (w 0x2c4e300828c84bf 0x1b8c12984db04bd 0x30940b883070266 0x2d3c2ca814b02e6) (w 0x1ccc4bc86a10112 0x4dc30c42538f82 0x13941b9847900fe 0x12f4490817302de)) (q (w 0x309431d86e30f82 0x65c3d881910d86 0x2241298b111616 0x52c3bf87070f66) (w 0x2902129c733169e 0x20841ea83d70722 0xd341ac89bc84bf 0x11e6069829e86e7))) (q (q (w 0x31b22b8c4970ae1 0x1443a7461985ba 0xc1430c82cb169e 0xa32028c2530112) (w 0x21d43de4619969e 0x1440e687b70bba 0xc845668b630f7e 0x2d3c3a78089063e)) (q (w 0x1f0412987330b0e 0x94e285856880a3 0x1d3a18fc1db193d 0x273c1a6463b8636) (w 0x15ac0ce89df006a 0x1ee42c08ade806b 0x160c59a463b8c76 0x17743db8bf31236)))) (q (q (q (w 0xc1410d85950b5a 0x1c1e04480510c76 0x2b345f98b5f1245 0x18ec38383050436) (w 0x1c1e04480510b2a 0xbac10d866304a9 0x71c0448051047e 0x14d2028c63b0e0e)) (q (w 0x18ee12c85a9079a 0x1eea383cacd0111 0x1c1a3d9c05104e2 0x22410d87b3132a) (w 0x29060c78abe8e0f 0x1c1c3d9862d1599 0x18b602887bb0112 0x1c1e31685eb0bd1))) (q (q (w 0xe343ce88b50789 0x1c42b783db0796 0x17ec12b8bb70b52 0x2edc56643c588a2) (w 0x9c41e282710436 0x1eec04487070f7e 0x2bca1e2c62d00a2 0x2aac3c087b30552)) (q (w 0x86c02887bb1246 0xf1604483c505c2 0xf143998b4f142d 0x12f42ad86e28c5b) (w 0x52c553455b8966 0x18661e286188e0f 0xff43d883db158d 0x1ece02887bb0c5a))))) (q (q (q (q (w 0x16343dc83990c59 0x18661e287330c32 0x18643d9855b0f81 0x22431683fd0f62) (w 0x156e52a80510f76 0x2b3230cca550519 0x1eec2d4862d84f6 0x156e2ad808900a2)) (q (w 0x2b323d9c58d0519 0x1443dd855b0a86 0x164430c455b8112 0x1ccc5a7855b0f6e) (w 0x15f463d43c5878a 0xfac3d8455b920e 0x186631886350f7e 0x1443dd83c50f82))) (q (q (w 0x1e761e4879c878b 0xa4428186570cbd 0xaec15f851f016e 0x180c3d940b7839a) (w 0x15b41cc88bc8523 0x2d243ce465798be 0x1ec40a586570b36 0x25e425e890d0d42)) (q (w 0x1b0c5b28cdd0f62 0x152c3e0861905a2 0x9ec0ff85490f7e 0x150c3db81cd0b22) (w 0x1ee43a780510f76 0x17c42e480b68caf 0xbac3a786570b22 0x1f0430c83c50b5a)))) (q (q (q (w 0x2242a487bf0a6e 0x1443dd85430f6e 0x2b3418386e30522 0x1443dd87c10c32) (w 0x297c56740b78112 0x150c2fd821b0f72 0x18641758663159a 0x1ac02887bb0f82)) (q (w 0x1eec0118089016e 0x1644412402380a2 0x14431687ba816f 0x66c61242918112) (w 0xb0416583270c5b 0x73418c82910576 0x1b8a15dc2830e9e 0x52c27284bd060e))) (q (q (w 0x195e2d4861907b6 0x1eec3e082bb0f62 0xa44011808900a2 0x1eec32b87c08577) (w 0xa44011808900a2 0x8144bc824a8caf 0x197e04d87070602 0x1a84331c40f1549)) (q (w 0xaec32b87b10cbe 0x8c04480510f76 0x1d3c0e685910632 0x2a6a15dc3c5178a) (w 0x95c2d487b50146 0xa440118cc50436 0xaec39980510f76 0x55404a46578112)))))) (q (q (q (q (q (w 0x16ec3c1465f84ae 0x195c32f89191066 0x86c12a8257005a 0x1e041e28023198a) (w 0x1ccc14880510f76 0x21422ddc0890576 0x16a446183cb11a6 0x86c12a8257005a)) (q (w 0x1eec1e28023198a 0xaec399829100a2 0x6a2011c5bb0112 0x1d82028c30b0612) (w 0x2ac2044c75f0c62 0x2f4c36d42918812 0x6740ca82bb8d32 0x1bec3a3430982ee))) (q (q (w 0x30ec56b430b862e 0xda21e2c2490496 0xcdc345899f0abe 0xda6284850b0a22) (w 0x16ee23784710ce5 0x1d8432bc6351241 0x177417085348cbf 0x1a862948b048ce7)) (q (w 0x21f2361c58f0519 0x2b821f6c3e907da 0xf541eb86fb86f2 0x1cce3c889b68e0f) (w 0xf5c27b86fb09f1 0x3bc47d46fb87aa 0x1884329474f8c42 0x176c14980448f03)))) (q (q (q (w 0x1d7405581e68f07 0x1ec628b84ac8f3b 0x15f22dbc5d50b6e 0x1754444457d847a) (w 0x160451b88ee8f6b 0x1cd23dbc7c911ae 0x254c228828b15b6 0x209618b88ae8e6b)) (q (w 0x21463108653168d 0x1ede3e487b71049 0x22243db857b0f8d 0x8f418b82350f92) (w 0x175c39a47b7845e 0x8bc3db85eb0bb6 0x1cd611a87c90372 0x1daa3dbc8510519))) (q (q (w 0x1eda39ac735060a 0x11dc3b547b78b12 0x6e43db84510426 0x16242f087b5046a) (w 0x1cd43e685dd0f8e 0x180c3e847358f92 0x265239ac7c90e6a 0x246434a47b584da)) (q (w 0x4c0a284310b6e 0x135e03b84d68f6f 0x1ef2412c4730785 0x163423b48518bc6) (w 0x22d62eb87fe915f 0x117a461c0f910a1 0x256c3ff48ef81f2 0x243631986310ff2))))) (q (q (q (q (w 0x1ba490c13902dd 0x254e05880b300a6 0x1d724bcc3991539 0x285e310831b0ca6) (w 0x28de13b827b163d 0x104252ac19314cd 0xe64405441193ca 0x95c0f788229017)) (q (w 0x230c3f541ef8436 0x15162a2838a93cb 0x49c09583871335 0x14f6404853c9337) (w 0x42252fc31d02e5 0x4cc4bf4a9d84ce 0x2aae17f897e954f 0x1b22558c80d0519))) (q (q (w 0x1f1a55fc7c70302 0x31f43cf48bb9176 0xf0c46a845a958f 0x1b4c30086ce91ab) (w 0x29e40c98c70959b 0x24e43e54ad7940e 0x1a7c5f887ca95b7 0x2b7e10d85688d3f)) (q (w 0x2bce3bc89690de5 0x2c2e3b786050fdd 0x1df24fcc9f904ad 0x257c34d4b11988e) (w 0x6741378326963b 0x14d42b086729657 0x2bd40ea8543132a 0x2bd618d81748ac3)))) (q (q (q (w 0xfcc53a852f06d1 0xd041a38ab70726 0x29fe0018a7e86d3 0x2ade31086530585) (w 0x2cce198833307b1 0x2cd61ec83a907ad 0x1f2c40285871189 0x1acc68486e2900b)) (q (w 0x2a443d446938d26 0x2d1e31887269523 0x25a43494b4d97f6 0xd6c1cc81868d27) (w 0x22241fe83d507ae 0x22541cc8afc969f 0xff41eb83d5169e 0x24344004b4f9112))) (q (q (w 0x5cc3498c22921b 0x5dc0ce819b032a 0x1a4e444807100d6 0x2d3c34989d3109d) (w 0x1794329888907fa 0x1e0c55b85e70bb6 0x194e44486528d27 0x34243df49d38bb6)) (q (w 0x1eb25a7c6af0da2 0x2d560228b538c62 0x1a4c5adc7af0bb6 0x6a416288ac8d27) (w 0x9c45f082d505ae 0xb1616d80451112 0x272c2ed8c610aa1 0x173420342d587fa))))))) (q (q (q (q (q (w 0x169c11e894105aa 0x17944e983fd032a 0x2f845ad82c5064e 0xb163c1869304e2) (w 0xb561818b471a85 0x18643578d090da1 0x176c0228ab70c62 0x2d2216bc7830bce)) (q (w 0x22144e582db8a96 0xc8c16a82d70f5e 0x66c0ce81770b2a 0xb143c185e70bca) (w 0x278216bc5db008a 0xb5c4e945cd87fa 0x2adc03582c5060a 0x33f42f3855a85af))) (q (q (w 0x66c2ed8b550ab7 0x1e0c13d89d3032a 0x18642ad87ae8c33 0x176c0228b4d04f6) (w 0x1e0c4e981950336 0xc1416b83030ab7 0x20a42ad42d7858a 0xb5c138830305aa)) (q (w 0x1143c182c5060a 0xc1416a42d78bb6 0x11416b8d030ab7 0x17842ed8783058a) (w 0xb5e17e8b2e858b 0x11aa30ccc5b167d 0x145469d46938942 0x22b62398cfa9053)))) (q (q (q (w 0x2a1a4a0c5e1150d 0x180c5f349d38baa 0x21e611f887904d2 0x2f9c17181790d95) (w 0x34543694b3f8dd6 0x2cfa5a3c30710ee 0xc141818b470c06 0x1aa259fcc97060e)) (q (w 0x1bac5f3827902f6 0x9e40bd86b0968f 0x2d1c30186f30e4e 0xc141838b3f064e) (w 0x2cfe64b81770606 0x2d1e344860310b1 0xaaa060c0c116c1 0xd1c26a42ab8772))) (q (q (w 0x28162c98a0489ab 0x2da0aac00f02a9 0xc5c4b440b78632 0x18e631c804492d3) (w 0x2ea21b8c00b06e1 0x2f8429e4b5592fe 0x27ce4f089f28a7b 0x91a4cfc9e1133d)) (q (w 0x164447a4247863a 0xed61a083b491eb 0x257a4ccc1ff1331 0x71440e4b5b863a) (w 0x17602e8128903b 0x39a094c5df0f6d 0xd241b440e78706 0x306060870e86d3))))) (q (q (q (w 0x1042335c32d0cd5 0x163c00d44118686 0x1c3e4ea82928037 0x24ba31cc5eb0c71) (w 0x18dc40c47b78c02 0xc6618c88f49033 0x4a21dac3490769 0x3c4bc41298536)) (q (w 0x10461a3841091eb 0x8a308c21b0c21 0x177c011492f8e02 0x2cfc4a08a870e02) (w 0x4cc4a0875912f3 0x180c4bc876093ab 0x25e6099894113aa 0x275617182dd000d))) (q (q (w 0x1a525aeccad0eb1 0x1ec63cd8a870f62 0x21dc44e8383136d 0x1f940cd84f509f2) (w 0x2a5c36948778f36 0x28b423680ff10ee 0x200c3d8841d08a6 0x2d744bc8453192e)) (w 0x1ec654385d51282 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14499438098204019736582),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,1188999232510689289),(13,2312449737063961360003637638086690),(17,14362787926),(20,7453178230496528367648),(23,119309226336310),(26,73450877644759643297693841),(27,1080987069898670224),(30,40212879281571180919325734689263722610),(32,7822338328240803946633),(33,644073574545883183),(34,16644497536),(36,70427603630808318149271692),(38,12470512452569527910470),(40,8412557567510642491549),(46,8929138465216331677835),(53,11677450286),(54,544755278406032920444406988938),(66,1058442681200550027),(68,136351656714294),(75,113261375783055),(76,117659959230615),(80,7600743172038122463310),(83,1085496168560591049),(85,16241279009),(87,96218677321870),(91,463901001410535466),(92,130305953980587),(93,282270278373146871828672757766),(95,8855495607955443761286),(96,72542264476329302072614944),(104,8634044613675988443274),(109,64469342855604394662855955021918552082),(112,616555801939071663091001532552),(114,515044717463179285298995609736),(115,517519691585273118271856623762),(117,69521130672060028032958496),(125,69520134529876093897367686),(127,1008923972597653593),(129,1026923531190263976),(131,1085468127054266414),(132,1026919683100868776),(133,436896998114123801),(137,792729753027199111),(138,74960263824654328728354968),(142,1080980472493310064),(145,1089973372056379502),(146,576527830096666686),(148,1117026310801449107),(155,15089733908563463725062),(165,14362001441),(168,1035913683047555097),(169,4243142982560129671193),(170,96768768565387),(172,73147612658687877933350929),(175,129207180583113),(179,73148646126795141430788234),(181,534854175943384603354314457224),(182,1053968769125048378),(183,34087008157718),(184,34087008157710),(185,34087008124942),(186,34086605471758),(195,74962293200719307437859016),(196,1053968767111782428),(204,8412728728487013326993),(210,2028404386284037923462673126735878),(212,8412526042313250930856),(213,873792345753075846),(214,873796743799586950),(215,124804368777350),(216,14905419600110310195234),(217,873791246241448070),(218,1058470171273437386),(219,873797843311214726),(226,107214464712872),(231,10847144907794660253702),(232,1053921484755820559),(235,1058470171139072155),(238,64685132092567346037620768),(239,1035927981128999046),(240,1035927981531652230),(243,47832447057934),(244,616567288247202721032985821378),(247,1058448728514699406),(254,900821639964467334),(256,1049465169229701254),(264,10994736881380184383498),(272,837765199746654346),(273,1053944579064430763),(274,1053937981860438154),(275,1053944578930204810),(276,1053944579064422538),(278,129206173704365),(280,1053944578862850186),(284,1080949682677350433),(291,495422350444281870),(295,1040428282691068039),(297,136905037275306),(303,69823878752919379871146126),(306,1058442131310518414),(318,1121528812259319953),(320,8855265913380808163472),(324,2287662007757119340563),(326,70376932360254),(327,74960226931166181846155416),(328,8892384609550430994633),(329,16644964481),(334,1089973376620331187),(335,1089971177462849682),(336,8855446057364291846193),(341,131957099716687),(343,8633760840166997958711),(344,62125561430033),(349,450657327719861502288828219424),(353,1491007),(354,1499214),(355,123155772473377),(356,131949650665584),(359,616566985757479877998930313376),(362,1116995523469181057),(363,873801143859667099),(364,136347697217651),(365,596758131924674335890042642601),(368,16242262243),(376,94016431939634),(377,1008892084880678937),(378,1085495067035623600),(379,549471593488007194),(388,68008792693288696231190582),(389,100066296062006),(393,517946396431925270),(394,563008781253206042),(396,463901001343385614),(399,1040445325121503367),(402,75264044999732556740444320),(405,72846414644858892733243558),(413,14794739153262386675778),(424,70730646787499302584705038),(426,927827295346475041),(434,963883583378350214),(435,1035941177416278150),(436,1085496716705767618),(440,1053955575052951699),(441,581901642342881649133088243906),(442,8633913992795529773222),(452,7600617066851046457376),(455,5313220783017015115802),(464,9150675030637351862389),(467,123155504037921),(469,8412710712440109154446),(472,8264952087524081270817),(473,941318849084194848),(474,1117025214175879373),(475,1085463728604979342),(480,68727060938811),(481,576514084792107040),(482,4868357717035150229519525099126798),(483,495439944778039310),(484,4722803382616336891921),(487,68916704750315353595338895),(495,129207381745803),(497,8929151952371149709393),(498,4169428079254035374094),(501,136905372737665),(502,117269494288329120636485649),(506,123709018079389),(513,136905372278944),(514,8412728724089973784721),(515,74962293200719305290121384),(518,1085494517279621265),(520,8855410050012112601245),(523,1053944579802652841),(524,9187564039373594009696),(528,1522263958689046546),(529,1522279351851835410),(533,124806650757288),(534,133605428486346),(537,1089988771796639890),(550,16443654365),(552,8486322025807343861928),(554,75264044999737504408551539),(555,133605428011155),(556,48384350765126),(557,48384350765078),(558,48384350666774),(559,47834259308566),(561,8670996659068152242370),(562,131957100494959),(563,123709555286161),(571,70376932360251),(572,1089987120515678387),(573,69520835334986069527158831),(576,8486430117692468551751),(582,8412692696941886718105),(585,9187505488733100589209),(589,136901010129049),(590,614086269680446730454357508248),(602,123315045737123898500644930),(603,123314123386407213708361757),(605,8006706644150860906510),(610,7859033637662647066764),(614,8412728714191080497179),(615,614090799757528876717321748497),(616,544988886527975456),(617,436883250863095830),(618,1085496718383653069),(619,508963386433069073),(620,9187505493131415535773),(624,71335294263840300300902575),(625,86319984476176),(626,576514084792041504),(627,576514084523606048),(629,3800425643785434095641),(631,463919145969901590),(640,194620672491619),(641,194621209395299),(642,96218610139289),(643,819754099772031030),(644,1859799),(645,2040035),(651,16645005533),(654,4501523526773063172146),(656,3837386685927263756335),(662,8892371089404491858087),(669,132506923581645),(670,1085489020795371696),(674,69823436013043914066174088),(675,1121528812326690992),(678,1117024664621465768),(679,1080992019110232232),(680,1117020816129196200),(681,1117024664621220008),(683,124806315090073),(684,616562149537521436536150958209),(685,136351992578177),(686,133049564938353),(688,8892371083905390207145),(690,8670992143371883397274),(693,123709823770769),(696,123708548259985),(701,576527829694210110),(702,15906717917),(703,131957301805228),(715,309521584070648515997811310680),(716,1080962877890994288),(731,16443662490),(733,123314123386405015691821122),(735,8966198612939584725146),(737,1085494517279613073),(742,132506520920271),(743,15101198493),(744,134706416484532),(745,136355885252788),(758,38690238463192242145927225),(759,569514684613822455750634979375),(764,9187505471139035340972),(765,8597218666330316988586),(771,517972787932512298),(775,279236922268852238),(776,1058470169796796589),(777,32437740716054),(780,596756016009261034817843495081),(783,5387097863744825597981),(786,279253415413104665),(788,136900540366993),(790,1013427576117665815),(791,601709588411321238805166506118),(796,12281913441),(797,596757225156504630374375481510),(798,14351864157160289263626),(799,8486466158039661658246),(800,14315123789751604543522),(801,14942159955973048975366),(802,15089733908562725388294),(803,15089887040847405711394),(805,2203913),(806,774711505421729808),(807,14361845782),(808,3350805),(809,16644833463),(810,297135834677144667480610062360),(811,563003285641101341),(812,120960171851915),(815,6715051740376267489309),(816,75264524443924093216317609),(817,132506722246801),(820,1035908187906162790),(821,2028471242300489109506482273075206),(822,123159127793742),(823,596757225045801650684908077250),(824,1089951383434608754),(825,1053969871657287846),(826,9150666052577034363022),(827,3187027),(828,1080944184179867760),(830,702641815480746012),(831,1116972981198831736),(833,125355601141899),(834,1053955574717079606),(835,75264044999732556069077149),(836,1053922586415644778),(837,15705358563),(838,8412728726839155613899),(839,8412728721890346549408),(841,8154433776310258548886),(842,614092012926716688527108096178),(843,8892380109248801398926),(847,1080987069696835665),(848,128107467563142),(859,810742502202212376),(865,576527829425578046),(875,101716369547318),(890,75264044999737504878420162),(891,96768365953177),(893,8412728721890816032910),(895,837749804301860922),(896,47832447057946),(898,927821796849270862),(899,8412710712440176369806),(900,963869287847886934),(902,1058471271187734682),(903,131953811882113),(905,508960089509019662),(907,1026942224498704541),(909,47832715468825),(911,436892598725197841),(913,48384350666807),(915,98967590600828),(916,1058469621853167731),(917,1089994819244777677),(919,128658297176175),(920,7158178969948368552070),(921,8855464099805516071024),(922,128657894252640),(923,129206710657163),(924,126457662636143),(925,113812541128848),(926,1022377595532795942),(927,8855473083357954695207),(929,6641625096038930120737),(930,684613671666475032),(935,581012185988407313),(948,16107962497),(960,1499199),(961,1966263),(974,1089971173032910862),(984,1053940177662074967),(985,576527829693874223),(986,1085494515534741673),(987,563016481592983602),(1026,594278925122996459962341048334),(1027,131956832059503),(1028,1026942225639678146),(1029,129206509445262),(1030,131956831797359),(1031,4058562945784431853585),(1032,34760565381070958293868591),(1033,1058459725644046478),(1034,1058459725644292241),(1035,30238516133913),(1036,549505682576826430),(1037,129207381934287),(1038,8412526041763293757582),(1039,932356186829086859),(1040,8412670175645416308881),(1041,1058448728514674830),(1042,4722911471757045719072),(1043,1080990366889271354),(1044,130304208887976),(1045,1085463728873414798),(1046,131957100691567),(1047,6494042135144178122774),(1048,68917073689727917956006041),(1049,8965991420966902775942),(1050,463919145969926223),(1051,355818458577109018),(1052,279253415614423054),(1053,2914864817062730268697),(1054,8670811983992216232071),(1055,55011437810577314846867482),(1056,53330005139470),(1057,914316493377355804),(1058,1085497268139466959),(1059,8412728728487013384346),(1060,10537107514),(1061,1040445326933483655),(1062,1013424278857842841),(1063,1085491219751624864),(1064,133056410042454),(1065,132503500562592),(1066,1085491219751575712),(1067,86322065752122),(1068,80273610948732),(1069,1008886590141939808),(1070,8412728729037776216258),(1071,1040449725382910154),(1072,1080990369439408224),(1073,8412728724089973891266),(1074,1117025762320228430),(1075,508960090112655377),(1076,107214867234971),(1077,1802435),(1078,132503500488849),(1079,819735405792378934),(1080,9150593984536427307062),(1081,9187451414198067822728),(1082,563016481593212990),(1084,8633886971747521364091),(1085,32437740740630),(1086,14315123807345938333762),(1087,1058448728581857446),(1088,1094504467595583658),(1089,107214934474920),(1090,1013424823445880910),(1091,1116990023025008686),(1092,16644833409),(1093,136355549806721),(1094,131951596937240),(1095,14832279698),(1096,563017031751680062),(1097,74961665921321318558793817),(1098,1035945575462789254),(1099,70376462598203),(1100,68727060914238),(1101,131956831969391),(1102,8154433759264942268552),(1103,1080966173405634672),(1104,9150666047630171045977),(1105,517946396499173401),(1106,576523981403512894),(1107,544988887132012576),(1108,1040432130981970062),(1109,9150593984536695742522),(1110,544999333096513592),(1111,576527829693849647),(1112,70376127029307),(1113,1080993118353318063),(1114,133056410091634),(1115,463901001410535438),(1116,8892357580805304344770),(1117,8634112177563386011744),(1118,72846488503903778604712080),(1119,3800308533151081578543),(1120,7563885732483294199948),(1121,1089998111067529239),(1122,495422350444249102),(1123,9150670557827942449320),(1124,1089999766509469807),(1125,116006597615641),(1126,1035930179346415643),(1127,101166815191200),(1128,131957100232815),(1129,133604220297363),(1130,46548366858543641076695062),(1131,1053965469784858720),(1132,15772237997),(1133,16108069073),(1134,6309281903255759478798),(1135,32439284244505),(1136,1040445877024571527),(1137,1053965470590263392),(1138,1116994424628682904),(1139,63225878470682),(1140,8633913992243559088167),(1141,563013182924111934),(1142,68723436503066),(1143,47834259308599),(1144,8892384587557446713513),(1145,118761685803158),(1146,1058471271925932171),(1147,544999333096251417),(1148,70377133686843),(1149,355818457100632081),(1150,549502380417671210),(1151,968387732895285383),(1152,932356185352691847),(1153,576523981403177007),(1154,113812742193233),(1155,130307833036972),(1156,7651246166),(1157,4243030392569378160662),(1158,133056007512178),(1159,68917073730263064254103705),(1160,128654538793098),(1161,8633918497494601515146),(1162,16711041110),(1163,355818457570394129),(1164,1058448728716075162),(1165,8053997654),(1166,26901551244726859519369230),(1167,8892375592454631850127),(1168,279255614637711382),(1169,16242229475),(1170,1117024664419237999),(1171,914327493124669579),(1172,7600896313664087523350),(1173,92919471218833),(1174,936862532081139847),(1175,963870379506663450),(1176,132506722099345),(1177,4464503913093844484121),(1178,6494042121954065342490),(1179,8633913992245169733770),(1180,8855401009271242760281),(1181,47832514355250),(1182,8486322025257252348046),(1183,133049564938337),(1184,15704973435),(1185,4169428084752130891790),(1186,3800308533151081553942),(1187,129207784136843),(1188,8634085150470546735193),(1189,129206509420686),(1190,72846488553454369823391887),(1191,1058448728581857422),(1192,517946396499173414),(1193,515044718053547161499015979144),(1194,819708464468508697),(1195,4501523521823851372599),(1196,7969822201690503454870),(1197,1121528813466951794),(1198,118211057508499),(1199,279249017567887377),(1200,30790016974873),(1201,66524144877593),(1202,132505111232685),(1203,517946396499173398),(1204,32437740740622),(1205,120960373448851),(1206,11745468558),(1207,63225878470685),(1208,132506519584814),(1209,788221204657979531),(1210,1103514963975757970),(1211,1085481323139809415),(1212,15704744059),(1213,1085497268072218825),(1214,463901001544753174),(1215,1597594),(1216,8412728726288862822560),(1217,1085491220020134095),(1218,129206710821018),(1219,1058470171139072175),(1220,62264439528618605265813529),(1221,1080993118353596618),(1222,100066833702966),(1223,1085496716772851885),(1224,133605092835482),(1225,1040449725315760270),(1226,1040428282691272873),(1227,129207717478605),(1228,8892384607350803603625),(1229,4624936620792319960538468557439124),(1230,968388282987135177),(1231,9150670557827942711496),(1232,8412728726839155589314),(1233,463918595878543382),(1234,1085497267669557417),(1235,9187505493132019597506),(1236,102816552386614),(1237,129207784300683),(1238,8412728726288393060512),(1239,14094540954),(1240,71633577741666679998275676),(1241,70920647655438),(1242,14942159963120948363279),(1243,1026944424931295426),(1244,33248374904215516744073233),(1245,833200019615399958),(1246,129206576603334),(1247,1080962878159519873),(1248,1085491219147604166),(1249,12148146336),(1250,8892357587952331268290),(1251,123709555318944),(1252,9150598488137598763160),(1253,1085495068646301872),(1254,12349448352),(1255,123709823721632),(1256,120960843423946),(1257,16712024187),(1258,1026922431410020487),(1259,837769594638655542),(1260,819734300642893839),(1261,819750799357165583),(1262,391847254589390873),(1263,123709823754385),(1264,16175112400),(1265,914291202865094670),(1266,1089933788831997975),(1267,132506990739625),(1268,68727597850716),(1269,123709554950301),(1270,1121528813870252208),(1271,85216312164374),(1272,8412728726838417309849),(1273,1085496168627806416),(1274,15089733922307694616582),(1275,114363102224523),(1276,6494042137343201378326),(1277,9150670557278186627245),(1278,72846082662024456953004192),(1279,8486204904174585864242),(1280,1035941176476033082),(1281,72846193360509896198996128),(1282,43985767284783),(1283,8412728729037172129949),(1284,8929273572105506881650),(1285,508960090381475872),(1286,1035951623716331725),(1287,73148276912643758413807648),(1288,101166412464273),(1289,576527830096527407),(1290,102816485294234),(1291,16241279039),(1292,73146801299246691850002546),(1293,9187473962983000055944),(1294,14351864159359312551942),(1295,98967925956720),(1296,1085496718383251629),(1297,14765605011),(1298,8486322025257252274310),(1299,1089972826193207410),(1300,1089992070465749194),(1301,127005807755318),(1302,48384350765111),(1303,8929016859778578849906),(1304,70730646913613845308473515),(1305,765703205648056366),(1306,11342651537),(1307,1090003613055852658),(1308,107212048482320),(1309,1085496168627699916),(1310,896312544523829383),(1311,310374242490502703344517289643383903584392),(1312,8892357587951122882713),(1313,7416487435122425118868),(1314,16711704662),(1315,130307229155533),(1316,391847254589382670),(1317,1089999768120082543),(1318,1085481323207401670),(1319,1080993118353481932),(1320,85217990074400),(1321,279249017567920145),(1322,1013427028106649745),(1323,30790016974870),(1324,544999334170386520),(1325,43433863626774),(1326,115462278439051),(1327,25840670916622),(1328,436897548205604886),(1329,8929066404873044705419),(1330,133053122240658),(1331,123709354016928),(1332,1058469621786099919),(1333,355818457570426897),(1334,436896997308817433),(1335,1085495067505189033),(1336,873796744135131270),(1337,1035945575999725773),(1338,72846193301955953345216706),(1339,123709018054801),(1340,123708816728209),(1341,71032730821583759226257542),(1342,12507189738243388162054),(1343,1035945575932190859),(1344,1026935627563204762),(1345,391847256132943886),(1346,8412647653798116016270),(1347,16242262139),(1348,833229156942012438),(1349,1022384193340588082),(1350,1085491220020060320),(1351,72846082644010058443522208),(1352,131955220815950),(1353,1085497266461343889),(1354,113257952690235),(1356,68723436568605),(1357,8892389114797312303264),(1358,72846193157825370428661928),(1359,132506990485680),(1360,549501283456376894),(1361,7158129430352400441490),(1362,132506722107537),(1363,1597467),(1364,8929066404872709161106),(1365,107214934532267),(1366,73148646126798443791212718),(1367,72846193360509895997669536),(1368,8855473078960982540350),(1369,544983388365709337),(1370,14765604947),(1371,63),(1372,1085491218744606873),(1373,67074169061405),(1374,8412557567510642426009),(1375,1035951069798907937),(1376,7158124910807975280774),(1377,927843786074480655),(1378,131957301944492),(1379,8265069139324829958166),(1380,8670987639222433071242),(1381,8929305124793776521423),(1382,133051108515864),(1383,576529479163011134),(1384,129207180632271),(1385,1040445877025063113),(1386,129207784562858),(1387,75264044999728158022541457),(1388,4243233079294842822703),(1389,8855446079355061403737),(1390,131957167767722),(1391,1062978719843836079),(1392,1026942225639629000),(1393,1049465170840576134),(1394,7379526379785851838598),(1395,1026931779137937562),(1396,1058460275534569670),(1397,616566985978854322080776290498),(1398,1085485721589465289),(1399,13557252189),(1400,1040449725382910157),(1401,6862891425135704932366),(1402,30238314774542),(1403,1094477525197996179),(1404,1089992620221554834),(1405,8486511180284925698087),(1406,1085496166949920910),(1407,68917073748277462763585693),(1408,564568668145920500156685615261),(1409,71032989121043388664766598),(1410,1049465171377447046),(1411,1035947225669755014),(1412,129207784546474),(1413,126456320450662),(1414,113259361722383),(1415,508960090113040416),(1416,13960241230),(1417,576529479498580030),(1418,927843788289327131),(1419,1080966175620202523),(1420,1085496717980573866),(1421,1085496716705276046),(1422,56220363553628550863257622),(1423,1089970077414260850),(1424,1026919682966675591),(1425,128655344099466),(1426,127005338452137),(1427,837768498281513018),(1428,819754099772031039),(1429,123707407589521),(1430,12483739711),(1431,7158178970498392998043),(1432,1085496168627437740),(1433,13893132430),(1434,113813212414094),(1435,101716571013289),(1436,126457662529583),(1437,71032730772026571004960902),(1438,9150670557278186635437),(1439,15704481825),(1440,1035929631335964806),(1441,1053957775351300234),(1442,8634004066435935133834),(1443,1053922586415644795),(1444,8671005660219488985288),(1445,132505043869835),(1446,1116991675178483841),(1447,614082942625356781739716239392),(1448,7600878270131204579382),(1449,1117005965943611470),(1450,1026944420837302426),(1451,123709555024025),(1452,1058470170803527855),(1453,25840670916625),(1454,128655075270710),(1455,1058472918575866025),(1457,136901010202784),(1458,123706870669465),(1460,72846340763301508094984358),(1461,792729753027223687),(1462,96768768532615),(1463,1085496717980590253),(1464,129207381500043),(1465,1121528814205984944),(1467,120960373448861),(1470,129206576603278),(1471,8670996649171406602394),(1472,83568655515672),(1473,9150548930945954291766),(1474,1117024664621293736),(1475,9150670554525783662760),(1476,1117015863091470423),(1477,1117015867252736089),(1478,85772108693537),(1479,7896134288640320413774),(1480,563016481593106461),(1481,8929233021562488823895),(1482,96768768655499),(1483,1085497816351416480),(1484,47832514355238),(1486,128104850071694),(1487,9187564044872226013353),(1489,3800466176732373311510),(1490,14094123101),(1491,1085467577835462710),(1492,8412728714191080497306),(1493,564568668109031520007813087392),(1494,68917073721255315042222240),(1495,73148682988747097684164743),(1497,927841582420713487),(1499,1121528814071316649),(1502,1090000317608280269),(1505,75264561540101164989087905),(1507,123155772309537),(1508,102265051635847),(1509,8670996649171003588750),(1510,128106460790951),(1511,819743103312715800),(1514,8744810635517526139046),(1515,130305752514731),(1520,16175112368),(1521,1035941172315086919),(1523,1053941280395296874),(1527,8707921672960638042284),(1529,1080993118353195178),(1531,1026919682966675598),(1533,1116991675178483832),(1534,8671005660219421343883),(1536,1026919682631098536),(1537,927840490828922958),(1538,1058442681200779430),(1539,1085463728873611399),(1540,8486430115490425069607),(1541,67074169061402),(1542,128658296397871),(1543,481917598943272974),(1545,72846193360509894789431449),(1548,128655343706227),(1549,117657945169943),(1550,8633913996085943459883),(1551,1008905284121591904),(1552,70729023428980979902242951),(1554,117659959230487),(1555,123154966257689),(1556,131953878589552),(1557,1035926881885814886),(1558,1085495067438088337),(1559,1085497264984948905),(1560,133055269396603),(1561,67074169126938),(1562,36573806464468972835561497),(1564,1008919572671488015),(1567,96768768434215),(1568,128656685785135),(1570,463918595744325646),(1571,13960339651),(1572,129207381909651),(1573,129206576603271),(1576,1085496717913743495),(1577,75264524655624065786445995),(1578,1085497267669303441),(1582,1085496716705767594),(1586,1013428677307007121),(1587,68917073725751215135105169),(1589,94016431939610),(1594,8412728721340859170969),(1595,68917073743777711762563266),(1598,43433863675926),(1599,75264524628598618993475744),(1600,65289705903524282327285908),(1602,117655999504470),(1604,120960708993171),(1605,8892357587952935248066),(1606,596758433233548811791408177292),(1609,932341891634348167),(1611,15704998011),(1612,819723307741085722),(1613,136905372786861),(1616,1008919573678522415),(1617,78620920307744),(1618,702640709861343247),(1621,1053965466496622688),(1624,8264961052936457420814),(1625,1085496717980688557),(1626,74961702814824861019668632),(1627,131955220668463),(1629,391845606865502237),(1631,8154420235271450837128),(1632,810742502202245148),(1633,1080962878159519856),(1634,132506856521904),(1635,129205704016046),(1637,837755299107913761),(1640,4464575989931483717654),(1641,85771571437601),(1642,1116978477548396594),(1643,5030631860934444735308793803636880),(1645,9150548933144977547322),(1646,132503500431505),(1648,837768498281513083),(1649,16241868923),(1651,1058457524204880006),(1653,85772108308513),(1654,1053944575707963435),(1656,810742502202146832),(1657,837748699420811279),(1660,1080949679992873053),(1663,136900540342417),(1669,132503500464273),(1670,8670987641971212140682),(1672,133053457694834),(1673,12281905238),(1674,85770228736025),(1675,1058470170803527819),(1676,9150512881256066572303),(1678,132506856513705),(1681,774711504548929569),(1682,8892384587006146854928),(1685,132506721845329),(1686,2914864813214439653390),(1687,563016481660272696),(1688,101166412406929),(1690,810742502201974899),(1696,3800421136337515962385),(1697,136351992578168)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577934 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a0c0418a850f4d 0xc04489805700be 0x25e464b8b3f0c4e 0x1e3c3ec894116ba) (w 0x21de11f87b10c06 0x1e9a2dbc5b70b81 0x2440894a979346 0x10c45a38a970227)) (q (w 0x1a2c3f385b7083a 0x300410c80f9150e 0x21e43d886030fb2 0x25e4180822f0606) (w 0x1ac64b894116ba 0x20ba54bc62710ee 0x300443c8a9703aa 0x1ac180822f0606))) (q (q (w 0x1ec430187d910ee 0x2cfc313897901f2 0x1ec64a08b5d192e 0x1ec401185df150d) (w 0x32ac3e847b19282 0x1fd43018802905f 0x21e6239845a90ef 0x1a5634a83370b81)) (q (w 0x25e63ad8b0f0ea1 0x13d21adc35b07ad 0x1ec1254a97832a 0x2d860518412967f) (w 0x2d9e0bb808312d1 0xb145b3829109f1 0xa4c329862100d6 0x1bcc3bc8291808a)))) (q (q (q (w 0x1f941a68c8b0986 0x18c43cd84c1097e 0x2d9e32980450526 0x772119c233118d) (w 0x231e2f381dd8c62 0x2dd60bb819b033a 0x152e13d854b0b55 0xc0c2be83050e4e)) (q (w 0x1e6c1a68c8b16ce 0x130425f86310fca 0x16ae32980450526 0x322c6a1857d0a95) (w 0x130425f87e3069a 0x11414985ab0f2e 0xa443bb454b8ca6 0x1bc41a68c8b0a96))) (q (q (w 0x12fc2d587e30f2e 0x11414984c10986 0x15f454f42918ca6 0x9c45f08797136e) (w 0x194c02282930522 0x5dc0cd88c68a97 0x26dc29e885508ce 0x2f842a586310f36)) (q (w 0xb141dc829104e2 0xa4632980450526 0x119c0bb819b03b9 0x9c45b7853d020e) (w 0x248c16283b9047e 0x1e6c2f385e10bca 0x6740ee41078c62 0x26220eec1770336))))) (q (q (q (q (w 0x1b4c13f86b1030a 0x77427c8ab90a7a 0x26dc4e2810700d6 0x1f943cd86f30f82) (w 0x188416283b90c62 0xa442f384c3097e 0x41e32980450526 0x9fc3578185169d)) (q (w 0x2ae429e86d1110e 0x200c2f3862109f2 0x27144db84c30de2 0x41c3f184bf0f2e) (w 0x77632980450526 0x674368874f0d5d 0x41c68981dd0336 0x41e3298045058a))) (q (q (w 0x1b44162874f1a25 0x67435780450336 0x1d3c16241dd8ca6 0x103c3578a030f7e) (w 0x13d424886d109ee 0x11414981dd155e 0x194c3cb87e3020e 0xee45ba84f483bb)) (q (w 0x1d3c3694291858a 0x280c55787c10922 0x1ac2248c79b0fca 0x2dd427b8491081e) (w 0xa4c0ee86310522 0x194c02282c50772 0x18c43574045820e 0x8f464641078d62)))) (q (q (q (w 0x18c43bc41dd8476 0x176c022423b8eee 0x1bcc31986ec808b 0x1f44302876a8523) (w 0x1f3445d851e858b 0x152e0ce886c8923 0x1b12248c4910f8d 0x2afa179cceb05e6)) (q (w 0x20da2bec1770a0a 0x85422845ab8266 0x1400580948ca7 0xafc15180ba8e9f) (w 0x3b463e47bf8582 0x112622485d290db 0x1ea22e9c0451659 0x9b454e48878106))) (q (q (w 0x1eb42c787ec9177 0x12bc57c84b0918f 0x2a7618682c69313 0x15ba54fc0710631) (w 0x27da414c5671052 0x121c2784af987fa 0x3e43ab499f933e 0x71c0e68a32965b)) (q (w 0x275e4eb87609467 0x111e22388090cdd 0x1af2337c0450045 0x1d9a5a7c6d30c0a) (w 0x18143b24a95952a 0x5dc2824b678f36 0x1a6c30286b096eb 0x1b7430286f296f3)))))) (q (q (q (q (q (w 0x2e6e2ea8ce296f7 0x11645168b511659 0x2dd41d34b2d88b6 0x2dd60a18ba896a3) (w 0x2e860cc8571136d 0x1a1e343840b15ad 0x1a3a56bca870519 0x103c208468f8ae2)) (q (w 0x2eb44d083ff080a 0x160c3ea441194f2 0x2ec62c786c094f3 0x3c009861f0cf9) (w 0x5ec660461f8012 0x153a5dcccf1176b 0x1dc25ddc3810b42 0x1baa5dfc7730b02))) (q (q (w 0x2bd25e0c6a902f6 0x1044a94bc581f2 0x20fc3a6404184f2 0xa4241fc16f01f2) (w 0x179436d495387d6 0x26823dbc7b70516 0x11436d44d589aa 0x15ba359c6b305a2)) (q (w 0x86c5e8c3370666 0x3d607a828897a7 0x7b60f681e50a3d 0xa261a688b90a8d) (w 0xd3205bc20d016d 0x15ba2a3cad102be 0x9340354ad18a12 0x8142b18319129a)))) (q (q (q (w 0x81418c494d80e2 0x84632e821097b3 0x13ce27983db1889 0x148a32ec8331231) (w 0xeca291c1cd0b22 0x1c5c40d4bdb88e6 0xd0c5e584271792 0x29561ff8a5497bb)) (q (w 0x213a5efc473114d 0x15362a68551070a 0x1aaa22cc47308b1 0xac496455180ee) (w 0xe744fb856c925b 0x3340648984873b 0x2f9631a87f693ef 0x3ee001808f01f5))) (q (q (w 0x77a5f4c5711359 0x9e01381f30c72 0x160c0f9c5e30dd1 0x86c18f867c97d7) (w 0x1edc37443df87be 0x288c1ef86dd0b06 0x1ba4375881b083a 0x160436c86e11086)) (q (w 0x23ac2c385850b06 0xa321efc6f10966 0x18dc23986e317d6 0x1b6637286010de2) (w 0xf7c36c85970519 0x1bc430086370dca 0x29a4431837287bf 0x2b2c27e85af083a))))) (q (q (q (q (w 0x1b7c37385ad0e56 0x161437085c50c02 0x1bac2c186e90b2a 0xf7c4758beb0b02) (w 0x243c27a43738de2 0x81417b43df89ee 0x13f624484f885ef 0x263c2d384e10441)) (q (w 0xfcc62e83930aee 0xc3418780108443 0x165e191810289c3 0x16be4a7830317ed) (w 0x1b6613883e50ee5 0x1b8e1178c9b0bf5 0x6a23dbcbe10b2d 0xc9c4e1830503fe))) (q (q (w 0x24cc3e7484397c2 0x17ea475c7510d8a 0x7fc5fd42338466 0x2872487c3271386) (w 0xc5c0b9816f00ea 0x10460c98410931f 0x24fc400860d0785 0xf243e6460d8156)) (q (w 0x289c66e819b0d5a 0x1d7430d886d0d9e 0x2d825f5c0ab008a 0x13b429e846b06ee) (w 0x10bc64480cb0b52 0x2cbc55483010bf6 0x1ac10d85af04e2 0x189c3ca87e117d6)))) (q (q (q (w 0x32cc2f183b9008a 0x2a1c67185090a76 0x1ab430d83c889db 0x280c6458bac8793) (w 0x2d8618386ee8b5f 0x2ac1e48beb897a 0x23dc23f860c8793 0x344419382e3159a)) (q (w 0x16bc3e683c904fe 0x1d7440087950fc2 0x13b21e4cce3008a 0x13b6671880117d6) (w 0x75e3d581d70e19 0x14243f08ce309da 0x75a276c7cd150e 0x246c3f08ce30792))) (q (q (w 0x2a1c284853b08a6 0x2d645ad874083af 0xf2628480ab150e 0x338c1e4839902b1) (w 0x1ab454380ab0c4e 0x66c36780ed033a 0x75c27680450eba 0x248c5af8d1082b3)) (q (w 0x283c3ff41d79166 0x2e4c48d43c98a92 0x1f3449f83c3141e 0x183650b828c89db) (w 0x279248dc985150d 0x279650b8173116e 0x1d72507c0ed16b5 0x98403b804513ca))))))) (q (q (q (q (q (q (w 0x66c43686ce93cb 0x1ab44f287409727 0x31f43d54beb82ee 0x13942598c8897db) (w 0xf8c5f680f90f7a 0x5dc022875d127e 0xf8c5c987cc87c7 0x5dc022875d0f56)) (q (w 0xc142a48b1e87c7 0x1b3c4b082d10ffe 0x1143ae819b1396 0xc1c0cf4b93946e) (w 0x2a0c48a4bed821e 0x2fc6022875d142e 0x2fc43ff85ed0cad 0x34c48d8801174a))) (q (q (w 0x1bbc3e6893f019e 0x230c45f87ea8bdb 0x1b3c0c685ed14ae 0x1fe41f18b9317da) (w 0x1d7450b817717d6 0x1dc14a8283008a 0x1b3a1f1c7410d5a 0xc9c1658a2712c2)) (q (w 0x27943fc8a37060a 0x17b605580450eba 0x2b920fcc1f9064d 0x22fe093812b070e) (w 0x1d0435683e30bd9 0x289a1f1c2950506 0xc1401e45ed860a 0x286201ec1970bda)))) (q (q (q (w 0x3b450b89bb060a 0x17b6022875d0d9e 0x67425684b309d9 0xf8c01e85ed02ee) (w 0x32c14a80d3018a 0x195a01ec283019e 0xf453240c588e6 0x34c4688403d808a)) (q (w 0x294a067c305144e 0x33c35643e382f6 0x2d843a08a1707c6 0x1e7418c890887c7) (w 0x1ab403b80450eba 0x1d040678301040a 0x33e01e83e30266 0x1143ae8a171071))) (q (q (w 0x277c4d343e38d9e 0x33c1f144ed89ea 0x285c4f743e38156 0x17457786168bdb) (w 0x2a1c3f989130ae6 0x20042f68bcb0606 0xf43ca87e10aba 0x1d7407680710ff2)) (q (w 0x20c05587ab008a 0x33c367874107c6 0xf6c1e485a880bb 0x20e21e4c7cd09ca) (w 0x285c41d43e380ee 0x2ac36780450eba 0x18622b9c741019e 0x15cc3d545ed84f6))))) (q (q (q (q (w 0x60425e83c88ae7 0x1bbc06786cf0f9a 0x344413d8801060e 0x150c16d43c980ba) (w 0x272c1fe89130e1a 0x9ec1e4857315f2 0xf43f083011a22 0x4cc312403d80ba)) (q (w 0x285c18386ef007a 0x33c36780450eba 0x24fc48687cc807b 0x2d5a01ec03d00bb) (w 0x432440cf8932 0xb6e51b83268003 0x20c02288410eb9 0xe8c1b7887c8793))) (q (q (w 0x1c4c5058a05087a 0xdbe04183e1161e 0xc3c1868a2705b5 0x1bbc0c6836f0ff2) (w 0x3dc0b88969143a 0xf2436780ab02e6 0x1f7c3c9871d0106 0x1dd4022875d142e)) (q (w 0x304a16dc741007a 0xa321b7cab9136e 0x285c6718593121a 0x1d0401e82db0f9a) (w 0x130416789b685b7 0x23d468642cf98fe 0x1d0450b83e28747 0xf2605580450eba)))) (q (q (q (w 0x285c3fc855d0519 0x10f63f9858d150e 0x24c4685830d1411 0x1bbc5e5830f087a) (w 0x5cc46f813300e2 0x285c3ca87e102de 0x3b405580450eba 0x1d743a083c90d5a)) (q (w 0x1eac01e8775008a 0x236421543c985b6 0x252c4de80a51386 0xe8c51a89230a5e) (w 0x1fca052c1970732 0x17450b87410f66 0xf2436780a5150e 0x1f8401e82db0f56))) (q (q (w 0x83403b8318814b 0x1fac49183a30fe6 0x1143ae87410fc2 0xb6c3d5803d0eea) (w 0x242201ec0a50d5a 0x1d0450b80771506 0x1ab405580450eba 0xf601e8519014a)) (q (w 0x29648484730ffd 0xb6e1cc8aed136d 0x13da1e4ca8f109d 0x2a1c306443d93fa) (w 0x15ce4f184b08abb 0x2aa2312c93f0c19 0xf410c800b008a 0x2ac50b89ef0c93)))))) (q (q (q (q (q (w 0x178c086471381d2 0x1c7601e8a4b1152 0x150c0ea826d0c75 0x16043fc8d110a87) (w 0xb84464863b9496 0x285c146803d0fe6 0x1fe23a0ca87127e 0x160449685350b42)) (q (w 0x1fcc17088c91496 0xf45b680310066 0xc401588228f67 0x29c406489188fbf) (w 0x1d043ef80c98ce2 0x1c4e01e87950e26 0xf43ef87950191 0x248a324c6490193))) (q (q (w 0x1544a388230a62 0x32601e80c90c92 0x324464808f0e39 0x192601e82190016) (w 0x1f34324890d0c19 0x18360648a870e26 0x183433880c906e1 0x2434064855c86e3)) (q (w 0xdc431d87130f9a 0x3243f982e1007a 0xdc406487b286e3 0x1f3448680c90aba) (w 0xa32064c1230e26 0x338c02eca1700ba 0xdc62988b6e8247 0x1bbc09c89350079)))) (q (q (q (w 0x14c6191877519c6 0x14c42aec07112d1 0x14c63ba86ef02ee 0x14c2296c52d07ad) (w 0x183601e87e10b2e 0xf7a0ebc1d70079 0x654298463b8336 0x285c03881708a63)) (q (w 0x19c638384f88c93 0x5ba37dc3fd0df5 0xf2389ca171186 0x7d41ba471d84e2) (w 0x23b440047418372 0x9640e387be8f67 0x5cc038804b00ea 0x1d650b803d0f26))) (q (q (w 0x1e723c9c4731169 0x175c05247bf80e2 0x14fc62940a58a32 0x1f7e0c685048a7f) (w 0x208e12c8bcd07ad 0x1a864de86a10b51 0x338c540821b165d 0x56448086a107f2)) (q (w 0xe6401e87950fc2 0x75c67143f9950e 0xfe654383f903af 0x11e42d483db0ae5) (w 0xc0c038830103ea 0x86c081887f165e 0x1e543f08ce3129e 0x1eac022803d150e))))) (q (q (q (q (w 0x2a1c0eb862507f2 0x11e44c241d78c4a 0x2c7a0faca87008a 0xf418183f984d2) (w 0x75e0eb8235846a 0xe641b0809107b1 0x18940eb8ce28ae7 0x189641185a883af)) (q (w 0x2c8a1b8c37104a9 0x1fe42a187e100a2 0x292c17087f30b02 0x14601e81d71192) (w 0x1ffc2f180c50f79 0x1fe405588010a7e 0x75c52587f30b02 0x2982028c0510dde))) (q (q (w 0x1ef41a788c30f26 0x7642f183d90eba 0x1445ca808f00be 0x75c52588c9007a) (w 0x1c43ce885080a3 0xf412a81d904ae 0x14602881d71496 0x2e42c285a50ff1)) (q (w 0x14ac4a580290f56 0x1c412c82570a66 0x24243ae80f902e6 0xf450b85e5014a) (w 0x1440eb893f0156 0x1f845e5405f8a32 0x163c3d580510f2a 0x2960eb805f0fd6)))) (q (q (q (w 0x2d640168201123d 0x16a205cc87f129e 0x7664a683cb0bf6 0x1c341a182890bd1) (w 0x1ecc09c86ef15ce 0x2940ec856f040a 0x1f843ae80b90eea 0xda4491803d142e)) (q (w 0x160c3fc858f0f56 0x1440eb805f0fd6 0x18e43ff40518f2a 0x1dd2028c0510bb6) (w 0x95c4a782050f66 0x2ac5258649007a 0x17e0eb80510266 0x2ac2f287130eb9))) (q (q (w 0x17c0288133014b 0x1faa02fc71d00a3 0x17c3fc8583014a 0xe64116405f83ae) (w 0x9c43fc40a580a2 0xc0415483f88173 0x4cc028803d0436 0x29320ecc0a500be)) (q (w 0x15fc491822d86b2 0x934263856d0ade 0xe645e584af15ce 0x7643ba81390dde) (w 0xf43ca87e1014a 0x17e02f813300a2 0xf40eb85850171 0x17e02f87ab00a2)))))))) (q (q (q (q (q (q (q (w 0x17c3f985810171 0x146028803d03ae 0x335a02fc1db1079 0x99c1b840a5939e) (w 0x149c2b440b9842a 0x65430641d78b4a 0x76602887cd064e 0x7540ec82cb1731)) (q (w 0x1d74428803d038e 0x1efc12c4369808a 0xf4428804506d2 0x1bba11ac23506d3) (w 0x2ac50b830d1242 0x1143ae885101f2 0xda41348263163e 0x8d611a8775007a))) (q (q (w 0x20c202eca8700b9 0x12542f443698336 0x32434985e886e3 0x8d449185eb1316) (w 0x10243fc837706fe 0x2452064c0510f9a 0x1fe411a87eb07ca 0x273c03c80c90ffe)) (q (w 0x1ab41fb87ab0812 0x32602887cd0816 0x1f3401e88b30a61 0xdde11a892300a2) (w 0x1443e684090192 0x172064c05d056a 0x17b4228437f86ee 0x86c1a1834104e2)))) (q (q (q (w 0x1e543f0837f0246 0xad411a80510f9a 0xdc21bfc03d00ba 0x1e543f08855175a) (w 0xad411a80510f9a 0xdc61bf80c90682 0x1ffa1fcc8b319c5 0x1fe41fc83251032)) (q (w 0xd04064837f06e2 0xf450b87950fc2 0x248c3f580510f9a 0x2062064c05d046a) (w 0xd0611a87eb142e 0xbac0768075102d 0x48c36786ef0d5a 0x2ac0cd8195033a))) (q (q (w 0xf413880510f9a 0x281c50185e880eb 0x1d45178a9b022a 0x32415a87950fc2) (w 0x8d402887cd13f6 0x1fe401e827100ba 0x13d2055c5eb0682 0x17a4231815906ee)) (q (w 0x1f843ca89b7046a 0x17ac05580510f9a 0x2ae064805d056a 0xacc2ec81e90bfd) (w 0x98c2a78b1f05be 0x1e543f0827104d2 0x32402e8235007a 0x1443e680ab0ffe))))) (q (q (q (q (w 0x114410a85f88193 0xf411a87e103b2 0x2d8c03a83768247 0x17415a80c90246) (w 0x2c1202ec0ab0ffe 0x86c1e88531175a 0x2442fd85770ac6 0x9c431289cb0b4e)) (q (w 0xad401e87950fc2 0x163c3d583fd1496 0x160c3fc80510f9a 0xf611a87eb00ba) (w 0x1d72028c59d0bf5 0x257a01ec03d008a 0x1d1452c405d82fe 0x2ba4230899680eb))) (q (q (w 0x1b0436386bf1342 0x1b4c30188908157 0x1b243658589156e 0x268457884890da2) (w 0x1b1c35f86c110c6 0x1b0443180ab0906 0x2ae24186c70d7e 0x177c36880750079)) (q (w 0x1d624486c908da 0x27141da8577133d 0x268424480750d9a 0x178c24186c70d7e) (w 0xc6c3c086ba80eb 0x2ac2c5828d0193 0x18c403a86cb0c06 0x1d624486d10da6)))) (q (q (q (w 0x1b243658589159d 0x2ae36986d10c62 0x114c055831b1701 0x177c566828c8157) (w 0xc6c36886d30c62 0x2b7a091c5e70d76 0x1424259803d1362 0x1ac36089830bbe)) (q (w 0x48c31185910b1e 0x2ac2f386bb0636 0x1b4431886c900ea 0xb6c4c140ab8da6) (w 0x48e03a86bf0d8e 0x18c409186c30d81 0x1b4c18b86c90da2 0x48e05586bd169e))) (q (q (w 0x18c4091857b0d95 0x2d3c36486d10da6 0x176405586bd062e 0x264401e40ab8bc6) (w 0x5662c088b08247 0x177c31b80c915ad 0x1b442f186c90b06 0x1ae2064c0ab0d9a)) (q (w 0x1b2406488b309ae 0x11435d85e30a12 0x26b2064c0ab0d9a 0x1afc363819d08ce) (w 0x324348407580ea 0xf203ac5d900ea 0x1b242c185df112e 0x18dc03a86bd0bc6)))))) (q (q (q (q (q (w 0x176436880ab0d9a 0x3262ef803c8157 0xf20ecc5dd0079 0x163447c41e98baa) (w 0x2341cc8992846b 0x1ae436586c90d82 0x161c2c085830b0a 0xd065d886c885b7)) (q (w 0xb6c36685e3185a 0x5dc5e781ff051a 0xc3418786b704f2 0x1adc13c8327008a) (w 0xc1c187830d169e 0x1b140bb86d30c6a 0xb6e3628ceb074e 0x1d321b8c6350da5))) (q (q (w 0x1b121bbc69900f2 0x60c3e7437186e2 0x133c3e7437f8d5e 0x23aa1dac88b0d5e) (w 0x3c43ad43f995f6 0xbcc38044098d9a 0x1a8c03b880488c3 0x4e4679448395f6)) (q (w 0x5cc652816f02e6 0x1144518758898f 0xfac3fa452785a2 0x1f243f887f70c62) (w 0x18cc3fb453197ca 0x18d467645318a62 0x150e298820d0ed6 0x153e3cd86310f2d)))) (q (q (q (w 0x158e0e181bd1699 0x158c4d084c11405 0x122414983050a9e 0x9ec4cc83268af7) (w 0xa4c1828303169a 0x18cc39945df89d2 0x26da2f6c5df092a 0x26fc0de85ed0f36)) (q (w 0x177c24a89cd07d6 0x177e18185df0bfa 0x1eb468c8c450fd9 0x22146a087ee8bdb) (w 0x103c08385ed0c62 0x7fc4e584f707b6 0xc145a68d1d04f6 0x11401182930b2a))) (q (q (w 0x3c44a28c2a8bdb 0xc1435b85070bae 0x17f624c80450c42 0x1bd408e86330f35) (w 0x125454884f707e2 0xb942fe43f1891e 0x177c18182cb0bda 0x123e022857b0046)) (q (w 0x1ac4078818518f9 0x11431987610da6 0x61402280c08bfb 0xfc42fe86cd0d56) (w 0x26fc14881bd04f2 0x30624c80450046 0x30ac2758a8d1805 0x100c5d386b70bae))))) (q (q (q (q (w 0xc0c23684990182 0x1142bd80230bbe 0x123c1838327139a 0xa4c13d8b4c8183) (w 0x123c19389cd0182 0x2d4c3d740c18606 0x13e464584f4891f 0x15ee0de84030a9e)) (q (w 0xb7c28388111855 0x2eec27c45df808a 0x17f6193844d0bfe 0x33c4615807b09e6) (w 0xc142ef854b0606 0x300a279c95b0b5a 0x156c2eb84f30606 0x213c18285310af6))) (q (q (w 0x30bc19344f38182 0x241c2ec855b04f6 0xc142798023138e 0x8a279c0c1008a) (w 0xa4c022854b8bb2 0x11340fd85fe8ab7 0xc1438783270bfa 0x1aaa226c2930bae)) (q (w 0x1d6a2bdc6b10c66 0x183602287610c66 0xa4c2ea844d09e9 0x1dca060c0c109e6) (w 0x33b411d8633059e 0x83406087650eda 0x18d439340c18a62 0x13ce181844d983e)))) (q (q (q (w 0x1da444483050806 0x1e42060c0c10a86 0x20e231bc79b0c66 0x188431986cd0aa2) (w 0x15441f186d28aa3 0x15462bd860d0c42 0x1d231cc62112bd 0x1542324cc2501da)) (q (w 0x1da40ce819b02ee 0x67458e45518182 0x14c410686210a86 0x1fba349c0c102ee) (w 0x1b42350c7c70c6a 0x66c356c6d30c62 0x66c03a46b99112 0x3040bb863880eb))) (q (q (w 0x1b0e31a86a28c73 0xc0c226827b173d 0x15443498889060a 0x1b0e36186b08d27) (w 0x1a4c0ce83eb020d 0x18e62a880c10c72 0x1a4e02283eb0111 0x1b1e3a886350ec1)) (q (w 0x2222349c0450d26 0x8c07680750bb2 0x1544349863901f2 0x1af203ac0450182) (w 0x3b403a85430336 0x3042a886930c72 0x13ca03ac531041a 0x11436340c1860a))))))) (q (q (q (q (q (q (w 0x2c32298c0f909e7 0x2222a1c07107ae 0x1ae40838b5b01da 0x1546022817707d6) (w 0x2aa31cc6330da5 0x2584044469381da 0x1ff235cc0450d72 0x2ac61246c79532)) (q (w 0x18cc3f446cf81da 0x11404446d18fde 0x2a4c11e844c8113 0x19b4361827f04fa) (w 0x1b0e444808300ee 0x1bbe3b586350ef1 0x1b92389c61b11f9 0x1bbc55d86f30c6a))) (q (q (w 0x1d430d8303061a 0x1c74361824a8e3b 0x13cc2eb86a1039a 0x1d4310861d1112) (w 0x270c5c38b4c8e3b 0x1c740cd8b650936 0x239447847338a32 0xb3a3a2c04505d2)) (q (w 0x1c4c3aec7550e96 0x1d4022874512b6 0x1d1615683210e3a 0x8ec3b2876d059d) (w 0x1ccc38e83210e8a 0x1cce38e8551064e 0x1db65f0853d18fd 0x114324c64916b5)))) (q (q (q (w 0x330467886b7030a 0x11417382e51352 0xc9c1818305060e 0x1dd638e85510e66) (w 0x7fc4e58b3f091d 0x22416a8107039a 0x1ccc18283270eea 0x1d4310861d0aa2)) (q (w 0x18c43f647338e3a 0xb5468e87758fde 0x213a3c0c3eb060a 0x23f43ab476d8eda) (w 0x186c4ad85d70ede 0x1ccc3c08075008a 0xdbc08a47938e3a 0x114487830f0f2b))) (q (q (w 0x331438e87810a9e 0x1e4c318873317c2 0xf261fe83c88f3b 0x1e740ca8abb0de1) (w 0x8ec03a861b0c62 0x1c7439987810f26 0x65455d86f28f3b 0x1143ca47ab8c36)) (q (w 0x1e5611d87ab0a9e 0x1e54186830f1699 0x1dd468e8be10f3a 0x1d439987810f26) (w 0x2d943a247338e3a 0x270c18788490e4e 0x1c74399819d064e 0xc4450185ec8f03))))) (q (q (q (q (w 0x17b638e81b91332 0x1142f6836f05d1 0x77439347938e3a 0x1e043c9849b0806) (w 0x1f943cd89c3064e 0x1c74399840f033a 0x177c27e802283bb 0x1db44f683271806)) (q (w 0x7145a68be712b6 0x1c74207819d008a 0x13f60ce89c2838b 0x13f40e2823d18a9) (w 0x17b20e2c71d0e66 0x67419384030a9e 0x1c7439984fd081e 0x1dda27ec1c5037a))) (q (q (w 0xc9c2018b650e8a 0x18c438e8733033a 0x13f418381c503ba 0x7760ce8550838b) (w 0xb3a27ec3fd07a9 0x175c2a8878b0faa 0x177e0e2827f0e3a 0x15442ef81cd0eb9)) (q (w 0x11438e81c504fe 0x974310861d048a 0x1fd2122c075038a 0xb522efc7f70c62) (w 0x9140e2827704f6 0x188430e89b885ab 0x9fc083807504ba 0x1c1a2f6c245038a)))) (q (q (q (w 0xff442784f70086 0xb5411d85ed091e 0x154412285630bbe 0x71412e827f04ee) (w 0x27043be40438e3a 0x1dca0e2c3310666 0xa4457989690c66 0x1da43108177032a)) (q (w 0x1fdc31987f0848b 0x1c3c50889be85ab 0x1da40ce83050606 0x102407886388bbf) (w 0x1cfa2f6c60d008a 0x1dc2bd463984c2 0xffc338856a8e0f 0x67438382448e3b))) (q (q (w 0x15ec32480430ed2 0x1140bb819b033a 0x91602187690c1a 0x1ff458b83150ee5) (w 0x1b4c46f8778862b 0xc1414883150c66 0x2d8c24d89bf061e 0xb5430682931386)) (q (w 0x2a4218ac2450086 0x303c03880830e3a 0x188430e880f0af6 0x10c16a876900ea) (w 0x1d618a825d048a 0x5ec52f80f90ab5 0xb562ef857b0e0e 0x18343f280750ef2)))))) (q (q (q (q (q (w 0xb543b9455b8086 0x156c31987dd00ea 0x283a03ac0430c1a 0x2d5c14042d582fe) (w 0x1b342adc49905ce 0xa4c11f809b05aa 0x91402187690c1a 0x26c343857a8137)) (q (w 0x1da431b82930fba 0x10c03a8291048a 0x177e18689be8137 0x19261498cff04ea) (w 0x15ec16a855b0da5 0xa4404d86330c92 0xa4c11f831500ea 0x91402187690c1a))) (q (q (w 0x6f40e089be8087 0x175c2fe40758386 0x1dcc31987788137 0x10c11f8ac8848b) (w 0xb56199800f066e 0x18dc20183051105 0x11b427742d585aa 0x2a4218ac4f507e2)) (q (w 0x15ec1ed88631a82 0x12fc24a8467064a 0x17b418a89b70982 0x1d436885d90046) (w 0xfac16a80450bae 0x1a446128b5a85ab 0x6740bb80450156 0x1c1c41c431585aa)))) (q (q (q (w 0x5dc1f583150c42 0xfac30682d5033a 0x2d3417489cc85ab 0x1bec2474315808a) (w 0x41c124807100f6 0x18744e1825d04fe 0xb5414981c30c42 0x6741f18106864b)) (q (w 0x224356832502ee 0x127a192c2d50c42 0x13e4533897b0bc6 0xb542a78c8b05aa) (w 0x22142a884f687c7 0x8a1f8c59500f6 0x153c0228a0302a6 0xf8a0a9c08905a2))) (q (q (w 0x9fc62a43e38386 0x1ae41f181528aa3 0x70c181823b0516 0x177401e86ad05a2) (w 0xb5404481cd0eea 0x123c442867082a7 0x9fc207843c87c7 0xf8c03d81070ab7)) (q (w 0x1c42ca82d50a9e 0x103c1f8810680f7 0xb540ee807b09ee 0x1ae415c89b280f7) (w 0x10f215cc08902ee 0x32d21f1c59b0b3a 0x270c2cf84f906f2 0x8ea1bcc5350bc6))))) (q (q (q (q (w 0x22414583f18606 0x2eb401180f1057a 0x153c15ec0450c42 0xb5435680890386) (w 0xae42ee8b97007a 0xb440a9857700f6 0x1ab402181c30c62 0xc9404481cd0eea)) (q (w 0x70c15e407b85aa 0x13d20a9cb970112 0x8ea15ccaaf13a2 0x1bc4181818510f6) (w 0x13a45528107061a 0x13e20c2c2d50d5a 0xadc15c8185172e 0x153c1bc855f02a6))) (q (q (w 0x1dd435681c70386 0x1ec1928089039a 0x54e021857705aa 0x18840a981771071) (w 0x54e16a80890d5a 0x157c27e86631a31 0x54c03881dd06f2 0x7343ba8043038e)) (q (w 0x1ec16a83250112 0x1bc446f83f082a7 0x153c0a983e3032a 0xb5403d86ad0112) (w 0x2240e6877503b2 0x32d20a9c2d5064a 0x178c0ee89c30b42 0x2240e687750a82)))) (q (q (q (w 0x187446e418585aa 0x15b20eec25d0c42 0x123c68c81dd13c6 0x16942d183db07fa) (w 0x1ec0a98551030a 0xc9402182d50c3a 0x335203dc2d50526 0xa2c4e686b905a2)) (q (w 0x8bc1878881007a 0x15e41828b3d0476 0x2243568b4d04ee 0x11403d82e90526) (w 0x10f203dc2d50086 0x1720a9c40f033a 0x1ab4044862101da 0x1ec13d8153020e))) (q (q (w 0x17616a854f0526 0xdba03dca89064d 0xa4c2a781538336 0x7042b1418580ba) (w 0x4aa0c2c18503bb 0x11c0028025111e 0x13e444e80a90706 0x66c24d8b5709ea)) (q (w 0x1740c282e70932 0x1e1431a879a808f 0x2a613b8a2080bb 0x11c27986c303cd) (w 0xacc226840302ee 0x6160228023008e 0x8ee17282df0899 0x10c2fb80a90309))))))))) (q (q (q (q (q (q (q (q (w 0x242c37741858bb2 0xae627981cd0c42 0x8fc4f380c117dd 0xaf602180470a16) (w 0xdc427585470cd9 0x2ef415e85150926 0x17642ea850b0046 0x10c02285ff08da)) (q (w 0x8ec2eb86a100ba 0x17602384f3030a 0x14c418180470571 0x17542ec803d0046) (w 0x1a8402e8549089a 0x17602380450bae 0x10c0c2c22f1631 0x14dc30e873d00ba))) (q (q (w 0x2dcc35081cd0152 0x10c02e857904ee 0x11c3b4804709e6 0x306a021c0471112) (w 0x157412b40478d26 0x2a6023817280bb 0x210c66242b980f2 0x1c40bb80a8857b)) (q (w 0x272c4d2882307c6 0x2242a7804507fa 0xa4c138888916ca 0x2a6310804300d6) (w 0x2cac0bb82b9020d 0x22245b28089064e 0x10c035829304e2 0xae6054848f0c42)))) (q (q (q (w 0x103c083804711f5 0x123c15c81ff0b52 0x22245b286ad0152 0x1ac14982710112) (w 0xc52054c6210086 0x1ac14982711386 0x2a605486210086 0x1e424783fd0c49)) (q (w 0x9c4444804500e2 0x1884021806b0526 0x5dc0ce810702e6 0x22444480470152) (w 0x153c44481530c42 0x13d2044c29303ba 0x26e04485d50136 0x2cea054cc9b08a1))) (q (q (w 0x16a45db80a30a16 0x22402285fb08a2 0x9c412b8255005a 0x175c310804300d6) (w 0x2a411d41078112 0x11408383270806 0x10c03582710112 0x2a604483eb0c42)) (q (w 0xa44083c8df0489 0x1c3c446830f060a 0x183404483270936 0x17642ac41538152) (w 0x11c4fc41dd8622 0x1ac0a981770336 0x18343b486210086 0xc4c12241538152))))) (q (q (q (q (w 0x98c4df860d0606 0x10c035815304d2 0x12642448c250c42 0x11404480a90ed2) (w 0xa4e2eb80888477 0x9a405482630bbd 0x1884021806b02a6 0xb562ea80888573)) (q (w 0xc0c519855d0489 0x5ec13189bf0c1a 0x9bc2bd82b90522 0xb5401e823b0da2) (w 0x10c035815304d2 0x8ee05482930c42 0x1c3c04482b30bfd 0x54c1348263137e))) (q (q (w 0x2a4310804300d6 0x17f427d42b38476 0x8ec1598bbb0646 0x98c387829305aa) (w 0x2a43b4815304d2 0x224310804300d6 0x183418181068153 0x6544a9888d03ba)) (q (w 0x10c03580450336 0x8bc3b480890c42 0x9a404d41078152 0x8bc3878107064e) (w 0x2a4310804300d6 0x1984060409b8ed2 0x10c03582710152 0x30604483eb0c42)))) (q (q (q (w 0xf406087130ddd 0x13cc054820505aa 0x26e044809b07d6 0x1564148871b0489) (w 0x10c0358327032a 0x223402280230c42 0x22404d87690932 0x30447e86ee820f)) (q (w 0x22430d83eb09e6 0xb5401e80a9040a 0x41c117870e8183 0x22406087690912) (w 0xa42060c09b0152 0x3004122830d0e36 0x1d413180a904d2 0x223402284890046))) (q (q (w 0x22404d87690932 0x10c03580c104e2 0x1d460083030c42 0x304138826904c6) (w 0x1884021806b0152 0x2dd203ac28d0087 0x2bdc01e4089832a 0x2a648c806a8137)) (q (w 0x30636586030da5 0x41e3d786030f4d 0x2f8c0a9c6030fcd 0xbca083c10706a6) (w 0x9bc24d41dd861e 0x49602181248477 0x2982122c9c31805 0x3bc23a8173077e)))))) (q (q (q (q (q (w 0x99c602428d8c56 0xa4e02184768523 0x225a159c0831805 0x20c3be42b98086) (w 0x10c65b889685ab 0xc960218b12862b 0xf21b8c5e10079 0x172c01e4297852e)) (q (w 0xefe2e0803c86f3 0xf21f1c5ad0ba1 0x16b417043eb9066 0xfc62dc803c85c3) (w 0x139a14fc5ad053d 0x10c1e1444d8086 0x11de02185f28787 0x17c2247c0430be9))) (q (q (w 0x109c01e44e78086 0x10ce2d68432884f 0xf2218c4310079 0x10c30b44e98b7a) (w 0x139602184e489d7 0x17a2279c0430c29 0x16b414e450b8b5a 0xa6e14d803c853b)) (q (w 0x248a298c5ad12e9 0x16b451445418b5a 0x153e469803c8a93 0xf22a8c5ad1595) (w 0x16b4554445788ae 0x157e2d68a628ab3 0xe822b1c0431149 0x16b45e143a18b5a)))) (q (q (q (w 0x15ee2d6872a8adb 0x133a2dcc0431205 0x16b467144cf8086 0x16fe2df803c8b7b) (w 0xa22e0c5ad1861 0x16b45d740298086 0x10b6216803c8b97 0xf22e8c5ad14c9)) (q (w 0x16b443245d58c5e 0x177e2d68aac8bbb 0xf20b3c5ad02cd 0xd401e45e18d2a) (w 0x4a6094803c806b 0x23522f4c0431049 0x16b424845ed8086 0x17c62d68a868923))) (q (q (w 0xf22f9c5ad1599 0x16b44c445b78b6e 0x17de02188ae8beb 0x2ac22fec0431425) (w 0x197401e460d8086 0x11e62d684788c2b 0xf230bc5ad1235 0x16b40fa403d97ba)) (q (w 0x566021815883eb 0x1d2021c0430469 0x29e41a64235996e 0x201c4148393023a) (w 0x2c341e2411d905a 0xaf613882bc8727 0xbd21e2c80700e9 0xbd6235836715c6))))) (q (q (q (q (w 0xd9e3b3858b0ee1 0x1cbc2d6cab700e9 0x18ac2c6806a8c37 0x1d642c0875a8b1b) (w 0x18860cd80468c3b 0x1d2315c0711209 0x12cc1e1462f905a 0x18ce0be86ea8c63)) (q (w 0x1d8231ac8d100e9 0xbc192c2c3064a 0x192618580748c6f 0x19761ed84b309c9) (w 0x1d42330c30f0dad 0x66434c466d82fa 0x5f40bd86bb0ea2 0x1b6c3a5875502f2))) (q (q (w 0x19b633686da8333 0x1d2c3aa880917d1 0x1aec0bd869902ee 0x1d540cc868f02f2) (w 0x5e435d817b0d32 0x5dc336874b0db6 0x66451a898c8333 0x1a1e4eb80748cdb)) (q (w 0x18ec3ad81250e99 0x275c0c187511482 0xc2c3a58755060e 0x19b434c819902ee) (w 0x66426180368d1f 0x4c2349c68f0cda 0x290420983830cc2 0x19b40cc81770d26)))) (q (q (q (w 0xebc3aa874b1012 0x60c3a843af8d1e 0xebc57f86990827 0x19b40cc874b0eaa) (w 0x132c1b443af8d1e 0x1d5434783af0826 0x19b434c81990e96 0x1d440bb89ea875f)) (q (w 0x19b434c81990306 0x198651587568997 0x18dc245802307ca 0x29043ad83770996) (w 0x19b434c81830ea2 0x1d343aa874b0332 0x218c0bb84f68997 0xebc07187550e96))) (q (q (w 0x281a347c4cb0332 0x1d54431868f109a 0xebc07181770e96 0x1a6420984cb0332) (w 0x5dc32443af8cda 0x2244eb4413805e 0x6643a587550826 0x6660bb819913d6)) (q (w 0x1aec0cc81810ea1 0x232c0114199875e 0x104e0bb89c2875f 0x2dda265c19318cd) (w 0x132c202843f1012 0x1d82324c7550e96 0x1d1c3ad802f0782 0x1d2c265840f0c92))))))) (q (q (q (q (q (q (w 0x64e0c983f50eaa 0x2dda1e0cab70d0d 0x8c26183c11196 0x2a5a1e0c6bb0ebe) (w 0xfd626181951756 0xf061e0874b0eaa 0x2a5a265c5e31849 0xf061e084c3005e)) (q (w 0x8c0cc82c31491 0xc2e0ca830a8587 0x1d2324cb0109e9 0x6544f5466d8b1e) (w 0x192231bc6370d0f 0x13660ca84d90dea 0x281a347c63703d1 0xf7e1ef8649092e))) (q (q (w 0x1d2c3aa83c1031e 0x29aa324c68f0783 0x6643a58755099a 0x64c34c874d0616) (w 0xb0c35d430b8c92 0xddc229830b031e 0x3220c7c6490326 0x63e0c780230c6e)) (q (w 0x2f3448383ad07a5 0x9642008c2d1526 0x14dc2474193811a 0x6e410984508587) (w 0x4ac0fe8cbe8617 0x15d4275412b889e 0xb74171801083fb 0x1b9a1d6c0131336)))) (q (q (q (w 0x4c2247c7c502fa 0x32266c9d50072 0x19f2275c2dd05c6 0x522bac85b02fa) (w 0x1d200ac85b0306 0x161c14946498636 0x1b6a347c6090cfb 0x2e8415d469390f6)) (q (w 0x1d543a58199031e 0x19dc02642bb862e 0x2f7c26883dd10fa 0x1d243a9875f10e2) (w 0x136c06480230332 0x17a421c8834809b 0x6643af8871009a 0x7a426d80c90046))) (q (q (w 0x1d42026c1d90eae 0x30943a3804d0576 0xd4c330404d8192 0x1360648023009a) (w 0xaee09f814110dd 0x1dca14ec2a90539 0x25e43a642a98b0a 0x49a18bc8710332)) (q (w 0x2e3c3cf403b8076 0xf7623c8b42824f 0x163c08e88450f45 0x144c1a583450a22) (w 0x70461587870a2a 0x1d2268c1c3037a 0x6f40e186619a6a 0x175c26886778382))))) (q (q (q (q (w 0xc6c3aa44d183d2 0x34b2268c5db09a2 0x70c5f0825d0566 0x1ac10281c1037a) (w 0x164c03545db8f46 0x1a562e682710f46 0x16043d18a4f0fb1 0x16541a485110b0a)) (q (w 0x1f8a356c6770d43 0x1e8a35cc4d11032 0x2b7c527806b0a42 0x1ae467086030fb2) (w 0x32461580230a72 0x144415a86ad03b2 0x13443f185150692 0x70c0e081bd0e4e))) (q (q (w 0x19841b843498b2a 0x6f435083490eaa 0x176a1a4c1c30382 0x180c3ec856915be) (w 0x1c9c28a851119c2 0x17340e181c1037a 0x1d2268c3490fba 0xd243ee8be10d2a)) (q (w 0x25c21a4cab709a2 0xd14288811d0b22 0x70461587870696 0x19dc268c1c3037a) (w 0x27a2290c1e90bae 0x1c9c1d08a5909ba 0x1f8c0e181c1037a 0x1f141ed89e10fba)))) (q (q (q (w 0x180c03a44dd8692 0x13740648b490fb2 0x6f439383451856 0x1e8c29081c30382) (w 0xf6c4f087dd07c2 0x7621f0c3490f8a 0x6f41f084dd8cc2 0x1c221f0c1c30382)) (q (w 0xf8433b80c917be 0x7040de83490f8a 0xf8629087e30386 0x178c3ec85510f45) (w 0x4742c0858503b2 0xd2c1a285110fba 0x4760e181bd0f0e 0x7040e18893114d))) (q (q (w 0x4742d183db037a 0x1f143f185150a26 0x13441f043458692 0xd2c2f183448697) (w 0x1a921a2c52107c2 0xd243e2827f0306 0xd1408e834b97c2 0x7040de84dc823b)) (q (w 0xd1208ec11d0386 0x338440c434b8696 0x30ac1a587dd060e 0x70c0de81c1023a) (w 0xd141a4848f0fc6 0x114594411d8a42 0x4740e081bd0386 0x6f62618b76823b)))))) (q (q (q (q (q (w 0x70643484c310d5 0x70e08e83691719 0x7421a2c11d07bd 0x31d20e8c06b0b1a) (w 0xcc04c8335166a 0x114066810d0056 0x2b643544349823a 0x131a1a5c6990d4e)) (q (w 0x1ac48885d10602 0x5dc0c685a11926 0x2adc17381310bfe 0x94018800301d2) (w 0x26424983d9094e 0x11144a58531066a 0x24b421983430836 0xcc0158b350692))) (q (q (w 0x47402280cd021a 0x8940df829e804b 0x18ba0dfc5591226 0x2adc2f880250802) (w 0xcc015892d1296 0x7a402280cd021a 0x89607f8802804b 0x2adc27487b100e9)) (q (w 0xcd421388b9105a 0xac019894b125a 0x47402280cd021a 0x9601280450a16) (w 0xf7e3fa88790f91 0xf862008a351709 0x6fc22d82931155 0xf8420d86970b1a)))) (q (q (q (w 0xe042eb802307be 0x9433981d90be2 0x24b41ec8b35094e 0xc04c841d01d2) (w 0xac019894b0062 0xd2402280cd021a 0xae0c086bc804b 0x218a012c4690049)) (q (w 0x66c31d84f90882 0x1a22018c11d066a 0x12c20dfc6690ac6 0x96012839b0282) (w 0x1234033818d1181 0x46c0a0811d001e 0x1140018105021a 0x47c0c681f880cf))) (q (q (w 0x46e0228003020a 0x46c08fc11d0d05 0x4c418784ea8237 0xc082818d0236) (w 0x46e08e8067008a 0x9220fcc18d1399 0xe2c1a783c71812 0x7ee022825d03f6)) (q (w 0xe4c1a886390695 0x32dc5868b710192 0x7ec10185370ba6 0x47c001804503c2) (w 0x174c0358b0d196e 0x13d434f8037060e 0xd742a241e1831a 0x13d401b811f03c2))))) (q (q (q (q (w 0x88c0304037831a 0xdc1a68b71072e 0xc1c187800f012e 0x1644934037823a) (w 0x434282803680c3 0x4640338025031a 0xc08280e3022e 0x56c0ae811f008a)) (q (w 0x46408f8d310236 0x11400181050236 0x47420840258282 0x19e1718852806f) (w 0x414012811f031a 0x1d2012c0450006 0xc3c0d440978b7a 0xe542a44105823a))) (q (q (w 0x4741a64117868e 0x46e08e88468233 0x1c3208fc11d1301 0x4741e7415b823a) (w 0x78608e886282bb 0x27120fdc11d1341 0x4744d34203823a 0xd1e08e89f08447)) (q (w 0x32008c11d0021 0x474003400d823a 0xd2608e8aea800f 0x1c5a1a5c11d1405) (w 0x474249434d823a 0xd7608e845486a3 0xeaa1c5c11d0de9 0x4745424393823a)))) (q (q (q (w 0x42608e8108872f 0x10121d5c11d1641 0x47442e43c7823a 0xf7e08e88b8879f) (w 0x6a21f0c11d15c1 0x4745fb41a9823a 0x40e08e8102880b 0x3002208c11d18e9)) (q (w 0x474573441b823a 0x115608e84628867 0x2dfa231c11d14e9 0x4743464469823a) (w 0x123e08e89b6891b 0x2072249c11d147d 0x4742fc44a7823a 0xd608e803489a3))) (q (q (w 0x2a6a26ec11d16a9 0x4744104511823a 0x145608e8c8a8a27 0x1862290c11d11e9) (w 0x4745d44531823a 0x152608e89d48a8b 0x2dd2144c11d0511 0x47422345a1823a)) (q (w 0x135608e84d4888f 0x97a2d1c11d1175 0x4745e5425f823a 0x174608e86708b9b) (w 0x31da2e9c11d1579 0x4742cb45db823a 0x138608e84e08b2f 0xdba2fcc11d0c75)))))))) (q (q (q (q (q (q (w 0x4741d1436f823a 0xf608e803c8747 0x151a167c11d059d 0x4742d74547823a) (w 0x13b608e84ec8b5f 0x22230cc11d1741 0x4741b44089823a 0xfd608e83f486d3)) (q (w 0xeb226cc11d09b1 0x47426643ad823a 0x47608e84ea899b 0x1145db853f03bd) (w 0x14fe44c87d089d7 0x18e602286490ea1 0x18e231dc735183d 0x1f243e58581105e))) (q (q (w 0xaf420b863a8c93 0x192413889c3064e 0x7a44b786e48c77 0x1b8c3b58c1f061a) (w 0x1d445db8cc50b2e 0x1926138863b008a 0x171424882b709cd 0x79c0b980230192)) (q (w 0x101c29b8b9d00e2 0x1d4418d87d1198a 0x114138863b02ee 0x1f1c2c486490f9e) (w 0x8bc2fd42b78f92 0x1141388cc5056e 0x1dac2ae86e4856f 0x5dc182830f12da)))) (q (q (q (w 0x31ac02e44918c76 0x1dac18686e50272 0x20bc68e8597183e 0xadc138863b02ee) (w 0xc6c29f405d8922 0x1f2402e87cb0ea2 0x29f4211405d808a 0x13bc22f8437017a)) (q (w 0x5bc025808106a6 0x534032408182e6 0x62032c09d02e2 0x68401080b50002) (w 0x9240b98171013e 0x61308867123a 0x8fc2c6820f048d 0x192c032402184c2))) (q (q (w 0x219c27281110032 0xac4104809f02e6 0xc7400083390492 0x84130823f0b1a) (w 0x3e4327400180e2 0x9c466240198efe 0x1f7c18681048043 0x178c00c406584e2)) (q (w 0xcbc3048956813b 0x32400c409f865a 0x1dea04fc09f0033 0x1e6430083990cda) (w 0x1e2404f876316b2 0x6604e80190a82 0xca400c85230e59 0xc6c04e8789065e))))) (q (q (q (q (w 0x1e3430187988033 0x1e342c480750032 0x2adc04e87890032 0x2764c385f08033) (w 0x1d2204fc48f1305 0x126a00cc019008a 0x130c27d40b5832e 0xe640da8c4a817b)) (q (w 0x16bc5e34111949e 0xbd20a6c79b02ee 0x32cc393827b0a7a 0x1464485e30a82) (w 0x28542ac80cb08f2 0x179c3cd85bd0602 0x32e2f883990c02 0x17c4065850915b9))) (q (q (w 0xe642d587ae8197 0x2cbc139838e836b 0x2b740a681b500d6 0x32c09981430a12) (w 0xe543cd85bd0c4e 0x18042f883990f5e 0x1fba065c5f115a2 0x1d840a6c1cd0bc6)) (q (w 0x189c10d806b0bce 0x16f406585f10c02 0x23fc04187ae836b 0x188c0da824b00e2) (w 0x189c10d806b040a 0x18043cd895d0356 0x32c2f885bd043e 0x20c0a6824a836b)))) (q (q (q (w 0x179c3b086230f5e 0x32c10d806b040a 0x6d41cc86270b7a 0x3452065c6010be2) (w 0x522044c79b0112 0x3920a6c4af1446 0x285425340e5870e 0x6d610d81ef12da)) (q (w 0x194a0f7c3990245 0x1c8c01142098372 0x7ea107c34f06be 0x6c3f7421f93be) (w 0x11b40ec83db086a 0x13d427b87af0232 0x15ac4ef85bd139e 0x1f4435880890986))) (q (q (w 0x1e6c392818102fe 0x345400c87c102ee 0x1f4401b86b08037 0x1e6c68a818102fe) (w 0x183200dc01b0113 0x178c0114249847e 0x19b2139c0f904c3 0x27fc3f742b1956e)) (q (w 0x8ee0cb823a856f 0x1f2c2298adb0051 0xc6e58b816e85eb 0x178c18ec7010f75) (w 0xa2c36386ec8653 0x1d6c0a2813f0ee6 0xcbe2c885ac865b 0xce655b889f00e9)))))) (q (q (q (q (q (w 0xe641afc2f70add 0x227c099882d100e 0x1d6c0a287730516 0x227c1498541008a) (w 0xc721c7c1450ee6 0x1143ad81330192 0x1864355431d871e 0x8e40be817b0f96)) (q (w 0x4fc18e838f8dda 0xcb40ec431d8026 0x1f2a18ec31d0bca 0xcb61c781810986) (w 0xc7420489390bd9 0xfb2204c0c90f76 0x330a1f6c019131e 0x38409881f7046e))) (q (q (w 0x62c01f80b1015a 0xd3406e83ed0d56 0xf6c2378071162e 0x13941e1817302de) (w 0x1dcc25987db0e32 0x3e455b801306a2 0x12b44d787cb0812 0x3243dd8431063a)) (q (w 0x32ec37640ad8eb6 0xc7425680ad0986 0x3243dd87730862 0xfc43940ad8eb6) (w 0xd4406e81830d56 0xd3426186cd0f96 0x2b40bb838f065a 0xc7425689af0026)))) (q (q (q (w 0xb8c2cc40ad8862 0x3740c8813105ba 0x1a424940e1807e 0xb8c0908a1f1986) (w 0xc9a034c19105ba 0x384034830d143e 0x64400980dd007e 0x3e419685ec807f)) (q (w 0x1aac0c184ce80d3 0xd3403486cd007e 0xc7425684b30026 0x22843e587bb0862) (w 0xe3c43d403f8192 0x1dcc009803f0dda 0xfe06487bb01f2 0x130c376838f1975))) (q (q (w 0x12b4009803f0ee6 0x3243dd8431063a 0x12b425985e8807f 0x38611a806a80d3) (w 0xdc43ad80ad007d 0xfac2b285b6807f 0x12c401f8013000a 0x2b6005831d0862)) (q (w 0x2b42db81d90d15 0xfc009800507d6 0xfe005831d0862 0x2b622e83bd0899) (w 0x486022829d007d 0x18d2098c5e3100d 0x62e18e8985156e 0x9a417c89950c5d))))) (q (q (q (q (w 0x7d40c583051986 0xc744c28121052a 0x62e55b803f01a6 0x1ac10288870631) (w 0x150418288b317e6 0x1d6c01f85e30fd2 0x2c0c58b430532 0x2adc090831d01a6)) (q (w 0x2d0c10d80e08323 0x2adc18e80d30016 0x221c1c78a8281c3 0x7d655b801300d6) (w 0x7d42b48b5f0a81 0x330c2bf80e1060e 0x26bc14a803f060a 0x2c5a182990eb6))) (q (q (w 0x16b2070c31d01a6 0x3843dd41f5996e 0xb24090818b0322 0xb2401f40e1807e) (w 0xaac2c980a88317 0xc1c1c740a9956e 0x24642eb860c8323 0x2adc18e80e10316)) (q (w 0x8d655b856283ef 0x1c411bc19103cd 0x8d43f44299872e 0xfc0fb87f10bae) (w 0xc74009829883ef 0x175c2ed88a08533 0x10a42508a2d08da 0xa763dd8013083a)))) (q (q (q (w 0xf3c1c78ca307ad 0x18ac0f341bd837a 0x6f43e5819109ca 0x7dc45041918966) (w 0xd3c1ac845d091e 0xa6414e896b0322 0x1d6c3dd801301f2 0x2c5458d0c8323)) (q (w 0x6f620e803f113e 0x261401f86170c69 0xfc44f863483ef 0x6f44c24299956e) (w 0x1dcc145831d0532 0xe0c1e841bd807e 0x12ec1658a43025a 0x1aac0c1893b05ea))) (q (q (w 0x130c1cb87cb011a 0xa6615a84a1069a 0x1f2a155c5350fd1 0x4c0f381830bf2) (w 0xbd6355842f0f76 0xbd455b860f0d99 0x10bc3dd80f90d56 0x173412f882c85eb)) (w 0xe3c0f3432d811a 0x1eec06382f50532 0x10a419680cd085e 0x66c013063a))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,354085007338062996816653451281),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,8264798949741574537249),(12,67),(13,68177975582745),(16,132506856521903),(17,14362787926),(18,86321797415051),(19,1035919732711039073),(20,909811793634459680),(21,837753100084658209),(23,119309226336310),(24,1013428677575827609),(26,8634089657371527880818),(27,1013428126678753425),(29,55616823422429918951276679),(30,581896201401849055313717682290),(31,131951261270128),(32,4300385880692871759829917903323281),(33,68726657867823),(34,183),(35,123705259122711),(36,70427603630808318149271692),(38,6863008513229599457303),(40,72846525437937515333279914),(46,128657894269024),(47,8671010148973494280327),(48,111612242813067),(50,132502896484505),(51,132502493855897),(52,7748326131827590488096),(53,11677450286),(54,544755278406032920444406988938),(58,8188182590),(61,6493974553112019918870),(64,2312449736761434676120109074087958),(66,1058442681200550027),(68,118205821755417),(75,102262299803710),(76,117659959230615),(77,842266599142613106),(78,8338860669255665279091),(79,8892344072205311213762),(80,7600743172038122463310),(82,5030631860934666132269773872103568),(83,1085496168560591049),(84,8855279426377773604943),(85,123709487775768),(86,29319698144468330805903375),(87,96218677321870),(90,136901010071697),(91,3948067134974747607087),(92,1085496718316134573),(93,282270278373146871828672757766),(94,1013428677374115997),(95,8855495607955443761286),(96,128653062004760),(98,4612231007314452414493),(100,1761394),(101,14429413491),(102,39881119974533918882176460368522919950),(103,136904298537113),(104,8634044613675988443274),(109,64469342855604394662855955021918552082),(112,131953409024112),(114,4401797928711388312316342732701834),(115,517519691585273118271856623762),(117,69521130672060028032958496),(122,3210012724441643270163),(125,8486434621845811880075),(127,1008923972597653593),(129,102816149790888),(130,810744701695361181),(131,8634112167668318134343),(132,98968060395688),(133,436896998114123801),(136,1080993118353481863),(137,932341891634372743),(138,74960263824654328728354968),(139,1058466873074098291),(140,116561924391106),(141,1013430875457847450),(142,101716369547403),(143,1013428677307285664),(144,1080966177163993200),(145,118211057238130),(146,67077793243198),(147,8265105228602035347534),(148,1116995523670335602),(149,4482947376886669760739649415938182),(152,131955825426543),(155,15089733908563463725062),(165,14362001441),(166,990902981179441290),(168,1035913683047555097),(169,1053968765031506022),(170,96768768565387),(172,7584178235),(173,129207046365338),(174,7933032281490637086863),(175,129207180583113),(179,70730056581745549841088627),(181,534854175943384603354314457224),(182,1053968769125048378),(183,34087008157718),(184,34087008157710),(185,34087008124942),(186,34086605471758),(194,132506923581613),(195,74962293200719307437859016),(196,1053968767111782428),(197,131951261343856),(199,123707273224246),(200,594281042219204088273524908144),(201,596757828733772546724802691217),(204,12214255649),(210,2028404386284037923462673126735878),(212,810744701695393960),(213,873792345753075846),(214,873796743799586950),(215,124804368777350),(216,14905419600110310195234),(217,873791246241448070),(218,1058448728514576526),(219,873797843311214726),(222,72543186966689464305188919),(223,70730646607331134005993534),(224,123708145877147),(225,68009752117698541332332577),(226,132506252238926),(231,10847144907794660253702),(232,8633859932003519414287),(235,72846488553457116522037415),(236,1892466),(238,123156913389601),(239,1035927981128999046),(240,1013426478418354370),(243,47832447057934),(244,2039922),(246,495452590436720681),(247,1058464123824849010),(249,118207969804316),(250,131955220758575),(251,594274695100248057506429796414),(252,101166680875161),(253,1013429227600052418),(254,563017029805252653),(256,1049465169229701254),(257,1085491219483205826),(260,8671005642625155195053),(263,8523328116590300037175),(264,14905446625006609326090),(271,8302025744398761345169),(272,8892389103253648261258),(273,1121520016837673154),(274,1117015867252506713),(275,1053944578930204810),(276,1053944579064422538),(278,1085494517682487497),(280,1053944578862850186),(281,5030634339232965133009376467329192),(282,7718396007),(283,72542707355813058596757518),(284,1080949682677350433),(285,136900942962833),(290,7600851286472028061774),(291,495422350444281870),(292,1080990362593902639),(295,1040428282691068039),(297,136905037275306),(303,8523350638987289174158),(304,15503638614),(306,1058442131310518414),(313,127005807271959),(318,1121528812259319953),(320,8855265913380808163472),(324,75264524556531128277156016),(326,4095614081361433067545),(327,74960226931166181846155416),(328,1085496714558021798),(329,8188182587),(331,102816485367922),(333,102816350888050),(334,4868350297859867555172843143430199),(335,819754100241612915),(336,8855446057364291846193),(340,1080966172600033338),(341,72544109484050330292191334),(343,8633760840166997958711),(344,8188125263),(345,7600869300870536617999),(347,1035913683047768114),(348,7718420539),(349,819741454247182390),(350,1085496165607530656),(353,128101225529400),(354,123157785567328),(355,123155772473377),(356,131949650665584),(359,1121528813467484320),(362,113262784274447),(363,873801143859667099),(364,136347697217651),(365,1008924524231794712),(368,15705333875),(376,94016431939634),(377,123155772538913),(379,770182610449481754),(388,68008792693288696231190582),(389,8486344547104082747565),(393,517946396431925270),(394,1080977167984582703),(395,74962256262186367517638710),(396,463901001343385614),(397,72542412068296289117536278),(398,131951798411376),(399,1040445325121503367),(402,100063276548150),(404,8855477548470849765402),(405,72846414644858892733243558),(407,8188125231),(412,1080966172868739182),(413,14794739153262386675778),(416,1035941174194331672),(418,8301967184955530518681),(419,1013429226861772953),(420,75264524655613069059784898),(421,8892344074404871291040),(422,121509458231453),(426,927827295346475041),(429,936862535436583047),(430,9187491977934084259955),(431,71032730740474979629285402),(434,963883583378350214),(435,1053955574985515066),(436,1013424279059447961),(439,1085491218274844825),(440,1499250),(441,74959156763271189135605788),(442,8633913992795529773222),(443,927841588460568591),(444,134704470073458),(447,1117015862554853409),(452,7600617066851046457376),(453,9187491977934554128578),(455,1080970573666713633),(457,995414828553617550),(459,932356186560479374),(462,1062978718636040331),(464,9150395803062139527283),(465,1058470171139063982),(467,123155504037921),(469,98967926202503),(470,547231158927339049012495024275),(471,963886330948821017),(472,8264952087524081270817),(473,941318849084194848),(474,614090803299515423445540855840),(475,1085463728604979342),(479,1099002567986659442),(480,9150598484287764537398),(481,53332488683552),(482,1080990368231538750),(483,1013426478418247825),(484,8892344067256636276896),(487,1013431426220679362),(494,579418204780693711235117564019),(495,1085484072456282306),(496,121510599155912),(497,134704402956403),(498,4169428079254035374094),(501,7158178972145177116786),(504,15235440754),(506,1013428127551471773),(508,5030607101830246737927361733836847),(513,136905372278944),(514,98967926202510),(515,74962293200719305290121384),(518,1085494517279621265),(520,1013423729303634073),(521,12148146209),(523,1053944579802652841),(524,9187564039373594009696),(525,98967590625448),(528,1522263958689046546),(531,14295916658),(533,124806650757288),(534,120960709116018),(536,14161174642),(537,111064097464474),(542,8892344067806392090784),(547,8892375600152152965314),(548,136355885293748),(550,53332220182560),(552,8486322025807343861928),(554,1058469622054576322),(555,120956816351346),(556,544988887064920134),(557,48384350765078),(558,48384350666774),(559,47834259308566),(560,8264843990132471554074),(561,8892285520462017511618),(562,131957100494959),(563,123709555286161),(564,1058459725308936346),(571,66528238829624),(572,950359589014364275),(573,69520835334986069527158831),(576,8486430117692468551751),(577,594280740356571468950361866287),(582,1013429227600077003),(583,123709890822338),(589,136901010129049),(590,614086269680446730454357508248),(595,810744151738220686),(602,123315045737123898500644930),(603,123314123386407213708361757),(610,7859033637662647066764),(611,56220806644783688360132630),(613,127005808066583),(614,65288340659811394471993479),(616,1121498023853416620),(617,436883250863095830),(618,72846451646454874437771458),(619,508963386433069073),(620,1121520016166502557),(622,123705796829338),(624,11275575443),(625,86319984476176),(626,53332488618016),(627,66528238960696),(628,14161436786),(629,75264524655593275434262662),(630,9187491979582814552209),(631,463919145969901590),(633,68727664967772),(638,1085491219147604110),(640,194620672491619),(641,194621209395299),(642,96218610139289),(643,819754099772031030),(645,1117019165787865203),(648,1085496715363344544),(649,954878033860771985),(650,1085491220087185602),(651,16645005533),(654,4501523526773063172146),(656,129207784562827),(659,70726625077493879655555097),(662,72846303964405995347959950),(664,72846082621489861283414185),(669,132506923581645),(672,15436898419),(673,936857583808274447),(674,1013416579524960410),(675,1058465223336886466),(676,101716369547399),(677,16711598166),(678,74961998034796980729086112),(679,111063224967282),(680,8855495625552193773683),(681,1117024664621220008),(683,124806315090073),(684,6899902032168378056819),(685,1085491218274844817),(687,6899902034917157068915),(688,8892371083905390207145),(689,63229100089406),(693,123709823770769),(694,75264192573692291899990131),(696,123708548259985),(697,1058464123825021063),(698,8264843986837359869985),(701,1013427577795747955),(702,8486511176441534398497),(703,131957301805228),(710,11677851755),(715,102816082624673),(720,1013416581336924317),(721,1085466478256726191),(726,999534),(727,8892344071655354024096),(731,1017928976453288050),(732,63229099753519),(733,123314123386405015691821122),(734,12483256435),(735,8855495612355704995954),(736,117657073311859),(737,1085494517279613073),(741,71032029692171177501450355),(742,1058459724905922702),(743,15101198493),(744,8302030243050049241230),(745,842269899086889113),(746,579414578187675272741955616882),(750,1117005965138223182),(751,70730056608798486438461555),(752,74962403881174953736159346),(756,544988887400505376),(758,5682034072250747191318),(759,569514684613822455750634979375),(760,15704481907),(761,83571139043352),(762,963881381267652723),(763,67077390426159),(764,1013430876330541209),(765,8597218666330316988586),(766,67077793103919),(771,517972787932512298),(774,1080990366084055102),(776,1058470169796796589),(777,32437740716054),(778,581890458266250536891381235826),(779,945869731537051763),(780,123708078497937),(781,128658297176186),(782,1080992565644091446),(783,107212853870625),(784,123705863102487),(786,72845455409661261185933454),(788,136900540366993),(790,1013427576117665815),(792,121502545149984),(793,1053928081825996833),(795,1013409982253522998),(796,123153490493536),(798,14351864157160289263626),(799,8486466158039661658246),(800,14315123789751604543522),(801,14942159955973048975366),(802,15089733908562725388294),(803,15089887040847405711394),(806,774711505421729808),(808,3350805),(810,297135834677144667480610062360),(811,563003285641101341),(812,120960171851915),(814,121510061416480),(815,6715051740376267489309),(817,132506722246801),(820,1035908187906162790),(821,2028471242300489109506482273075206),(823,1753174),(825,1053969871657287846),(826,9150666052577034363022),(828,1080944184179867760),(830,67077793079343),(831,1116972981198831736),(834,1053955574717079606),(835,15101264029),(836,1053922586415644778),(837,15705358563),(839,63229502382127),(841,6715317436811363745814),(857,702645112874147868),(859,810742502202212376),(871,1013409981917487127),(875,101716369547318),(876,3772966469947422752747315773186062),(891,96768365953177),(895,837749804301860922),(896,47832447057946),(898,927821796849270862),(911,436892598725197841),(915,98967590600828),(916,1058469621853167731),(919,128658297176175),(920,7158178969948368552070),(923,129206710657163),(924,126457662636143),(925,113812541128848),(926,1022377595532795942),(928,8634125667475641458857),(929,6641625096038930120737),(935,113259563843727),(961,1966263),(984,15704932475),(986,1085494515534741673),(987,8892172913427090833569),(1007,96218610114713),(1027,131956832059503),(1029,129206509445262),(1030,131956831797359),(1033,1058459725644046478),(1034,1058459725644292241),(1036,549505682576826430),(1037,129207381934287),(1039,932356186829086859),(1043,1080990366889271354),(1045,1085463728873414798),(1046,131957100691567),(1047,128657893843040),(1051,355818458577109018),(1055,62266394973562412032327706),(1056,53330005139470),(1061,1040445326933483655),(1063,1085491219751624864),(1067,86322065752122),(1068,80273610948732),(1069,1008886590141939808),(1071,1040449725382910154),(1072,1080990369439408224),(1075,508960090112655377),(1077,1802435),(1078,355814610286411801),(1079,819735405792378934),(1080,9150593984536427307062),(1082,563016481593212990),(1083,136355146326136),(1085,32437740740630),(1086,14315123807345938333762),(1091,1080977167783157775),(1098,1035945575462789254),(1100,68727060914238),(1101,131956831969391),(1102,8154433759264942268552),(1103,1080966173405634672),(1104,9150666047630171045977),(1109,9150593984536695742522),(1110,544999333096513592),(1113,1080993118353318063),(1115,463901001410535438),(1118,72846488503903778604712080),(1119,55616491349509745386061958),(1122,495422350444249102),(1123,1117019165250486383),(1125,116006597615641),(1126,1035930179346415643),(1127,101166815191200),(1128,131957100232815),(1131,1053965469784858720),(1132,15772237997),(1133,16108069073),(1136,1040445877024571527),(1137,1053965470590263392),(1139,63225878470682),(1140,8633913992243559088167),(1143,47834259308599),(1145,118761685803158),(1147,544999333096251417),(1152,932356185352691847),(1155,130307833036972),(1163,355818457570394129),(1164,1058448728716075162),(1170,1117024664419237999),(1172,7600896313664087523350),(1173,92919471218833),(1175,963870379506663450),(1176,132506722099345),(1177,4464503913093844484121),(1179,8633913992245169733770),(1181,47832514355250),(1182,8486322025257252348046),(1184,15704973435),(1185,4169428084752130891790),(1188,8634085150470546735193),(1189,129206509420686),(1192,517946396499173414),(1194,819708464468508697),(1196,7969822201690503454870),(1198,118211057508499),(1201,66524144877593),(1202,132505111232685),(1203,517946396499173398),(1204,32437740740622),(1205,120960373448851),(1206,11745468558),(1207,63225878470685),(1209,788221204657979531),(1211,1085481323139809415),(1214,463901001544753174),(1215,1597594),(1218,129206710821018),(1221,1080993118353596618),(1222,100066833702966),(1223,117570471193471488761184273),(1225,1040449725315760270),(1227,129207717478605),(1230,968388282987135177),(1233,463918595878543382),(1237,129207784300683),(1242,14942159963120948363279),(1246,129206576603334),(1248,1085491219147604166),(1249,12148146336),(1251,123709555318944),(1252,9150598488137598763160),(1253,1085495068646301872),(1255,123709823721632),(1257,16712024187),(1259,102266796204086),(1260,819734300642893839),(1261,819750799357165583),(1262,391847254589390873),(1263,123709823754385),(1265,914291202865094670),(1267,132506990739625),(1268,68727597850716),(1269,123709554950301),(1273,1085496168627806416),(1274,15089733922307694616582),(1275,129206509035667),(1277,9150670557278186627245),(1280,1035941176476033082),(1286,1035951623716331725),(1290,102816485294234),(1293,9187473962983000055944),(1294,14351864159359312551942),(1295,98967925956720),(1297,14765605011),(1298,8486322025257252274310),(1301,127005807755318),(1302,48384350765111),(1304,70730646913613845308473515),(1306,11342651537),(1308,107212048482320),(1309,1085496168627699916),(1310,896312544523829383),(1314,16711704662),(1315,130307229155533),(1316,391847254589382670),(1319,1080993118353481932),(1320,85217990074400),(1321,279249017567920145),(1322,1013427028039540881),(1323,30790016974870),(1325,43433863626774),(1326,115462278439051),(1331,123709354016928),(1332,1058469621786099919),(1333,355818457570426897),(1334,436896997308817433),(1335,1085495067505189033),(1337,1035945575999725773),(1339,123709018054801),(1341,71032730821583759226257542),(1343,1035945575932190859),(1348,833229156942012438),(1353,1085497266461343889),(1354,113262180917326),(1355,123709823844509),(1358,123157450194977),(1359,644071375254183978),(1360,549501283456376894),(1361,7158129430352400441490),(1362,132506722107537),(1363,1597467),(1365,107214934532267),(1369,544983388365709337),(1370,14765604947),(1371,63),(1375,1035951069798907937),(1376,7158124910807975280774),(1377,927843786074480655),(1378,131957301944492),(1379,8265069139324829958166),(1380,8670987639222433071242),(1384,129207046324394),(1385,1040445877025063113),(1386,129207784562858),(1389,8855446079355061403737),(1390,131957167767722),(1391,1062978719843836079),(1402,30238314774542),(1405,8486511180284925698087),(1406,1085496166949920910),(1409,71032989121043388664766598),(1410,1049465171377447046),(1411,1035947225669755014),(1412,129207784546474),(1413,126456320450662),(1414,113259361722383),(1415,508960090113040416),(1416,13960241230),(1418,927843788289327131),(1419,1080966175620202523),(1421,1085496716705276046),(1425,128655344099466),(1426,127005338452137),(1427,837768498281513018),(1429,123707407589521),(1430,8486430115491096485970),(1431,7158178970498392998043),(1432,1085496168627437740),(1433,13893132430),(1435,101716571013289),(1436,126457662529583),(1440,1035929631335964806),(1441,1053957775351300234),(1442,8634004066435935133834),(1443,1053922586415644795),(1444,8671005660219488985288),(1445,132505043869835),(1447,102264782938136),(1448,1008902535140999201),(1451,123709555024025),(1452,1058470170803527855),(1454,128655075270710),(1457,136901010202784),(1458,123706870669465),(1459,13087752315),(1460,72846340763301508094984358),(1461,792729753027223687),(1463,1085496717980590253),(1464,129207381500043),(1467,120960373448861),(1468,102264246067216),(1469,102265051373596),(1470,129206576603278),(1473,9150548930945954291766),(1474,1117024664621293736),(1476,1117015863091470423),(1477,1117015867252736089),(1478,85772108693537),(1480,563016481593106461),(1485,16711630971),(1486,128104850071694),(1489,3800466176732373311510),(1497,927841582420713487),(1498,6641602578040792293393),(1499,1121528814071316649),(1500,6641602578040793202721),(1503,1080992565912526906),(1504,1053928084376207393),(1506,47832447008782),(1507,123155772309537),(1508,102265051635847),(1512,15772180650),(1513,129205704024239),(1514,8744810635517526139046),(1515,130305752514731),(1516,770172164820557838),(1517,941318849084186656),(1519,544988887064903712),(1523,1053941280395296874),(1529,1080993118353195178),(1533,1116991675178483832),(1534,8671005660219421343883),(1539,1085463728873611399),(1540,8486430115490425069607),(1541,67074169061402),(1542,128658296397871),(1548,128655343706227),(1550,8633913996085943459883),(1551,1008905284121591904),(1552,70729023428980979902242951),(1554,117659959230487),(1555,123154966257689),(1556,131953878589552),(1557,1035926881885814886),(1561,67074169126938),(1562,36573806464468972835561497),(1564,1008919572671488015),(1567,96768768434215),(1568,128656685785135),(1571,13960339651),(1572,129207381909651),(1573,129206576603271),(1576,1085496717913743495),(1586,1013428677307007121),(1589,94016431939610),(1598,43433863675926),(1600,65289705903524282327285908),(1602,117655999504470),(1604,120960708993171),(1611,15704998011),(1612,819723307741085722),(1616,1008919573678522415),(1617,78620920307744),(1624,8264961052936457420814),(1626,74961702814824861019668632),(1627,131955220668463),(1631,8154420235271450837128),(1632,810742502202245148),(1633,1080962878159519856),(1635,129205704016046),(1637,837755299107913761),(1640,4464575989931483717654),(1641,85771571437601),(1645,9150548933144977547322),(1646,132503500431505),(1651,1058457524204880006),(1656,810742502202146832),(1660,1080949679992873053),(1663,136900540342417),(1669,132503500464273),(1674,85770228736025),(1675,1058470170803527819),(1678,132506856513705),(1681,774711504548929569),(1682,8892384587006146854928),(1685,132506721845329),(1687,563016481660272696),(1688,101166412406929)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577934 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19ca14cc4a1072d 0xf5c1608381038e 0x12bc1c8811906b2 0x1c42e6882d0532) (w 0x3e42148013019a 0x2adc21787bb063a 0x71c1c082aa819b 0x16d416083d709fe)) (q (w 0x107407c845f069e 0x1ec43f8842f0f76 0x4c2e682e101a6 0xaae55b803f063a) (w 0x1d6c2f2851d0fd1 0x1ec43f8841d0556 0xfc18e85cd01a6 0x10a400983910232))) (q (q (w 0xbd62b187e88557 0x4c2e687f10bca 0x2adc038803f063a 0x181c14e87e8865b) (w 0xa2c3b98301040a 0xe34155832d0eb6 0x17343f880d3085e 0xfc18e801300e2)) (q (w 0x4c0388299095e 0x3342d64299863a 0xfc3b9889f0516 0x1d6c11b80450eb6) (w 0x1eec0098299008a 0x328c2e640cd885e 0x1d6c2ef838f046f 0x4c3dd8045060e)))) (q (q (q (w 0x10bc214803f063a 0x3340de4299819a 0x336022875b0532 0x6f655b831d03ee) (w 0x3b43b98967007d 0x48406a80dd0d9a 0x2d8a0fbc31d019a 0xc3c661826902ae)) (q (w 0x1b340fb82d10ff6 0xc7406a80df01ba 0x3560de8121019a 0x26416885d90ff5) (w 0x26606a82b50d9a 0x2640c6850509c1 0x130c2fc4099837a 0x3a404c896681bf))) (q (q (w 0x2663b9803f01aa 0xa4a06ac82d0b59 0x261430b8329105a 0x2641c78b170ee6) (w 0xfc18e80cd0026 0x2643c1875a8133 0x1fc40c882f48133 0x3344c280990f06)) (q (w 0x26655b803f063a 0x1fc401f85e305e9 0x264066831d130a 0x2a403a4099956e) (w 0x2adc18e80990f52 0xae203ac0e10316 0x2a62f28773100e 0x33601f80750671))))) (q (q (q (q (w 0x1d404c80a9007d 0x48655b83c481c3 0xc6a0abc1950a89 0x1d6c07c8157071e) (w 0x1d418e801301c2 0x2102070cab70f76 0x604022875b015a 0x1ea43668adb01de)) (q (w 0x462056c7cb0f76 0xd3425681170852 0x175c40340ef8026 0x11720c5c8a10132) (w 0x64607c844d0776 0x6f617182dd1985 0x6f41c7818d064d 0x1aac1378255042a))) (q (q (w 0x71c0c581910306 0x1f2c3dd87a90026 0x1ac23280e1015a 0x2adc04c80cd196e) (w 0x1dcc14580f90582 0x2adc01f80750f76 0x2b4054875a815b 0xfe01f80750132)) (q (w 0x26401f81310199 0x1d655b8c34807f 0x13e427a84c903c1 0x2b64438af48153) (w 0x92a066cab702dd 0x2adc0b940e1956e 0x5be55b81708263 0xafa0b8cab702e9)))) (q (q (q (w 0x2adc1604173956e 0x62e55b89dc82eb 0x1c7a0decab710e9 0x2adc26941f7956e) (w 0x92e55b8aa0842b 0x191214cc0190c85 0x6419d429d8032 0xafe00c887c8557)) (q (w 0x1aa160cab714d5 0x644fa406b956e 0xc6e55b8a4885eb 0x4da18ecab71131) (w 0x2adc49941378032 0xcb600c84b48653 0x18f219cc0191369 0x640d2433b8032))) (q (q (w 0xd4600c8a1c834b 0x12da1c6cab70b71 0x6405d43bb8032 0xf1655b89168177) (w 0x294a1f6cab71031 0x642dd4409956e 0xc2655b83088847 0x3d2214cab7107d)) (q (w 0x2adc2fe40f5956e 0x124655b860c886b 0x263a1b9cab706e5 0x2adc26344938032) (w 0x49655b81248943 0xfe225acab7106d 0x2adc0df43f9956e 0x25e55b8096837f)))))) (q (q (q (q (q (w 0x2020e8cab703a1 0x92200cc019156e 0x4cc0664081956e 0x12de01f86788493) (w 0x9225dc08f0cf1 0x7a409440258016 0x131e022862c8253 0x1562267c5890b59)) (q (w 0x1144c644d3808a 0xc26022830889c3 0xdd2082c7df0209 0x6e402043759842) (w 0x45602281148083 0x2c2298a7f0be9 0x16b227dc3710736 0x179c3374509981a))) (q (q (w 0xe5a27dc5e509f6 0x289228ec00f0736 0xe6c4c9800300b6 0x3c1cb84fb011e) (w 0xe5a291c08f0736 0x207c007853312e6 0xc04785230c7e 0x3e4189408f8736)) (q (w 0x148e07c861c8627 0x16b2299c5810dd5 0x17c42d6453d8c06 0x1aa2a2c8d10a7f) (w 0x135c3e344838906 0x158e2f880808abb 0x11643e5855d0d45 0x16a222cc37f00d6)))) (q (q (q (w 0xb9c08e845904ee 0x5dc04783a7025e 0x13ec08680230332 0xf345838b05069e) (w 0x2254005841d06fa 0x47628e80870006 0x4be0bb816b1719 0x4bc05e811d0961)) (q (w 0x2254583834306fa 0x5dc043839b079a 0x13ec001800b021a 0x60c16240bd8a3a) (w 0xc1c248810d96f2 0xe9c16384c508c6 0x5dc28e8053010e 0x23c00780bd0736))) (q (q (w 0x1364222849c817b 0x130c2558161152e 0x14c1cd800f068a 0x14e05e81770a3a) (w 0x17e41e784c106d1 0x2f40298b8d023b 0x14e28e8087001e 0x2c02985f503b1)) (q (w 0xe8c28440538736 0x134c2de85e30a82 0x15c047806b0016 0xe6c02981230a3a) (w 0xf3c26081c280a7 0x309409840578986 0x131c09840bd892e 0x1c402980bd09f2))))) (q (q (q (q (w 0x123c1e784fb0a3a 0x148205ec00f0cb2 0x267405e412f87e2 0x3c32c848f079e) (w 0x303429f40bd8736 0x1ac2a0852102c3 0x178c1cd8123011e 0x1d641f780008247)) (q (w 0x665186990eb6 0xd240f388710785 0x3c00083df14e6 0x14c28e808700e2) (w 0x12cc0918023017a 0xe6c25884af0882 0x32c4047806b09f6 0x2f4029851d00e2))) (q (q (w 0x76427d81230046 0xe6c091800b0bea 0x2c2fa84b1025e 0x5c2000c39b0246) (w 0x2b445fe405380ee 0x402a805b0736 0x1aa411a86a680b7 0xb1c31f80c90812)) (q (w 0xe6c0018b4b09fa 0x402a81410266 0x21e047806b00b6 0x102435485f70d35) (w 0x1d1a05ec06b1832 0x3e43ac875b02b2 0x4cc0648023019a 0x40a3805b010e)))) (q (q (q (w 0x8d43b7412389f6 0x1dc2097cc190bee 0x48c60c812f0526 0x16c047806b181a) (w 0x29fa091c001028e 0x1dc20acc0010192 0x56460c867d025e 0x16c0438123071e)) (q (w 0x504047806b001e 0x1daa02dc001028e 0x1b7434d817d07fe 0x21e57a829300ee) (w 0xe6c5a584fd058d 0x48e00080550282 0x51c09985bd010d 0x48c1c7858707aa))) (q (q (w 0x23c035800f0282 0x264c011819901f2 0x402a839b00b6 0x76402d408789f6) (w 0x1d1a043c0870247 0x1ac3808c1d1816 0x8c0438133011e 0x1541cd805b1326)) (q (w 0x51c0918c1909f6 0x14bc29040878002 0x15402d83d9010e 0x29ea000c39b0002) (w 0x40d780011892 0xef422e40559446 0x1a1c379405b8262 0x1e6c30c408782f6))))))) (q (q (q (q (q (q (w 0x1bcc2648a96811f 0xd1c04786b102f6 0x21c358408f8f36 0x4642b8879b068e) (w 0x1ff2043c08f0f36 0x295420787af024a 0xf1c53b408f94ce 0x3454358801b011e)) (q (w 0x1e6c04386d302fe 0xe74110408782ee 0x5ba047c3f30aee 0xe9433541238266) (w 0x4cc10a412586da 0x506038816e825f 0x566466858f1629 0x5ae3d682d10d81))) (q (q (w 0x270c2d481ff05d1 0xe6402a4221864e 0x9c411042359896 0x1c142c286788443) (w 0xc3c0338d228687 0xd1626d83a702ee 0x33c21a4c1830d55 0xdf6186830f0a0a)) (q (w 0xe7616e82e319e1 0xe9c0bb818306f9 0xd242c3806b09b6 0xd3440d4349868a) (w 0xc3c32643a5883a 0xd261a48cd2877b 0xf3629a85d70ce9 0xa2c0e380f902e9)))) (q (q (q (w 0x9642ce856687df 0xcf41e68535126e 0x6bc1f783330662 0x1bfc43781d90356) (w 0x1afc66e8094879b 0x10263cb82cb05a2 0x216462385c51a5e 0x159c3cb85370b36)) (q (w 0x159a222c1af0666 0x154c0dc87410afe 0xcfc199833d035e 0x545ef41b98bae) (w 0xcf604689c110b6 0x171419e840909cd 0x111419583db10b2 0x175c29b87970372))) (q (q (w 0xf34128824d0a6a 0x6ac1998331035e 0x2b2411441b9856a 0x6e42f1866e8453) (w 0x6ac19981af0452 0x6e42f2874a8373 0x1e420dcc1d90356 0x16042c58229838a)) (q (w 0x6e417e897e856b 0x6fe0df81b98356 0x1ac198894b05a9 0x18042d6433d80e2) (w 0x6fc19e8318879b 0x6e4334820510de 0x6fe02281ab00d6 0x6fc1b88bd910dd))))) (q (q (q (q (w 0xb5403581b90cd2 0xcf61dc81ab00d6 0x21bc1028a9f1665 0x6e433481bf06e2) (w 0x6ac19e877d00d6 0x5fc2e986be837f 0x5ba19ec69d02ee 0xc3c1134409954e)) (q (w 0x187c19e81c5149e 0xcfc0d78409002a 0x6fc3be808d049a 0xccc19883d90356) (w 0xf62113c1ab0efa 0x1df4113824d80e2 0x89e0d583330662 0x9bc5958b4104b1))) (q (q (w 0xac4334433d808a 0x25fa0dcc1b9044e 0x2d9c0dc41c18382 0x2aac3d842278356) (w 0x6ac1138bd30372 0xa2c4b141ab837e 0x10bc09f89848373 0x136c0c082da837f)) (q (w 0x2ae05586c4844f 0x15320dec1bd0ef1 0x111c1f0827b10be 0xd2c21e84870912) (w 0x69216dc3fd109e 0x30cc60582070416 0xb6c1fe8b10834b 0x29143cb42db8772)))) (q (q (q (w 0x176408a433f88a6 0x32208ac03704de 0x7c45b4823906e6 0x5e4660862903fe) (w 0x2ac0448115060a 0x5dc156826f044e 0xba2044c0371656 0xcfc0d585eb166e)) (q (w 0x224004800f0026 0x2260228b2b055a 0x137208ac17f0d39 0x9541028c0b0266) (w 0x7c41838b790d36 0x5fc1de8269064e 0x2e3411380ab02ee 0x259c06440898112))) (q (q (w 0x2ac67f87cf05a2 0x342a0f8c3070ed6 0x8e60228419051e 0x160c147c5e30f8d) (w 0x8e406487cb0572 0x3b4183876b03e2 0x2241d382f304de 0x2ac022819902ee)) (q (w 0x2bec0b94089844e 0x8e657d817483e3 0x1f2a174c2270c71 0xb1417485871a16) (w 0x2240358227060e 0xa3e2c8828e85d3 0x11415c81d903e1 0xc1c3b541f1851e)))))) (q (q (q (q (q (w 0x3b417482cb03e2 0x89c05580450332 0x8a20f8c08900d6 0x32415c85930b0e) (w 0x7c401b83070eca 0x123a01bc08900d6 0x2ac17981790dbe 0x119a0f8c037044e)) (q (w 0x87c27a4229890e 0xa3e114848f043f 0x5e436f81f1043d 0xdc179822902ee) (w 0x2e3201bc2270156 0x7c601b83a70986 0xea40fa80cb0859 0x13d427b834b03f6))) (q (q (w 0xe9c08a83f503e2 0x2240358037171a 0xde0bb82270156 0x1bb2044c48b13d5) (w 0x1ac2055c6f306e6 0x2ac0bd86af13d2 0x13d425985d9022b 0x5dc01b80890916)) (q (w 0x187c28a84f883e3 0x5dc27a81f10112 0x22606480370916 0x103c2f18c650241) (w 0x122c06480cb09f2 0x2260bb80370112 0xda0f8c33b15e9 0x1c9a0fdc1771256)))) (q (q (q (w 0x11da10fc30d061e 0xb2c1738bfb0742 0x307c06484df064e 0xdc0bb830d061e) (w 0x2fea113c1fb0112 0x87c06480b513d2 0x7ec01b830d061e 0x1a3c06440b5844e)) (q (w 0xc1c1868a1f164e 0x2d4137827500d6 0x5f460f40b583f6 0x2d40fd821f9982) (w 0x18cc3e441fb8112 0x8a60e38174844f 0x30cc035816304aa 0x664665828b0086))) (q (q (w 0x25bc3b54043808a 0x89c02181638dca 0x7ca021c0450332 0x278c46c41f38b1e) (w 0x1b840f988e702ca 0xf6c0b1817d1996 0x66454980430b4e 0x8bc1828275008a)) (q (w 0x2d40448bc7047a 0x1aa021c1fb0196 0x2ac376823b0d1e 0x2d401b817d1996) (w 0x58c02181fb060a 0x1140cc81fb060a 0x10e06480b50112 0xdc02182dd19b9))))) (q (q (q (q (w 0x7ce0be86ec82c7 0x1f2a0fdc4130085 0x10d403541f383e6 0x58c0f981fb04de) (w 0xb120b1c089016a 0x2d40b18b7b02fa 0x10e02183030112 0x72c320835103e1)) (q (w 0x231410582070392 0x10c54e40b5848e 0xec00341638112 0x5201dc1010a92) (w 0xb1c01b80fd004a 0xec2012c0890086 0x3f6163830f05c6 0xc3c01d8025117e))) (q (q (w 0x10c163803702ee 0x307a012c1630112 0x9ec1638277068a 0x1c00680148077) (w 0x4061a485ac802b 0x5dc01d86f70029 0xb1c01b802501ba 0xc3c0b180890086)) (q (w 0xee0448043058e 0x7263e881830d61 0xa9a00ac1f90029 0x2d416682850b92) (w 0x1f0c3e5876b0b0e 0x37400a40b58e16 0x10c1638163004a 0x2d200ac0370112)))) (q (q (q (w 0x66408086a300ee 0x40205ac10d008a 0x10c1638307021a 0xdfc05a82a10112) (w 0xc1c0bb850500d6 0x17641638037002a 0x10c01280d70076 0x58c07e40158112)) (q (w 0xdc00a80890086 0x5604480430392 0x3282012c4650b59 0x7940ba40378302) (w 0x161401f83428077 0xc3451a8be68087 0x60435486cb061e 0x22626d82270306))) (q (q (w 0x2e7417e815d0d11 0x843db85fb0226 0x178c02280fb057a 0x25bc3b8402184e2) (w 0x1bac02287590042 0x1cbc416806b00ca 0x8629f85e3181a 0x32205ac32f00d5)) (q (w 0x22438040218042 0x1143ac80210f72 0x19940fe82aa81af 0x13ca06ec2d30caa) (w 0x116a06ec0dd054a 0xf0a07ec41f08de 0x843dc808908e2 0x40401d80dc8203)))))))) (q (q (q (q (q (q (q (w 0xa2c3fb80fd021e 0x1ee407c85f10ee2 0x1f5c02287590042 0x843dc85e90e2a) (w 0x1dc4145893b0112 0x843dc80450eb2 0x1aa411d806a8077 0xafc17a849300fe)) (q (w 0x1f5c38a84710846 0x843dc80f90112 0x19aa06ec0450eb2 0x406226836d003e) (w 0x1d6404480dd0e01 0x1ee423987f5008a 0x3e43b880fd0042 0x843dc80450eb2))) (q (q (w 0x3763fb803b0972 0x4f4516810108b9 0x3e404480dd0e02 0x1f5c38a80210f72) (w 0x12e402287590ee2 0x2240f387f70076 0x1143ac80210f72 0xfa469287f08077)) (q (w 0x18c0a740dd87ce 0x78c69886470d52 0xc1406c830317ce 0x1d643eb8715050e) (w 0x1bac328810f008a 0x740ba4063860e 0x18c07c81e7003b 0xc1c3758135026e)))) (q (q (q (w 0x1d64044871508de 0x8401d87b9008a 0xb9c3fa406381ae 0x2241e1847300c6) (w 0x22b2031c0210f72 0xb2c17387f50b8a 0x35e01087f70f72 0x139206cc0890785)) (q (w 0x35c06c842301ba 0x1ee404487d700c6 0xc1c37540638042 0xec3fb8063097a) (w 0xcb417a87008077 0x1a2408c801706d6 0x1e9c213839b0722 0x31f422b84ad095e))) (q (q (w 0x1e3c3eb871500d6 0x12cc3dc80f90112 0xb8c46784bd0dd6 0x1d64187830d17ce) (w 0x1dc40c68021008a 0xec25e86eb060e 0x1ee407c80890492 0x5e02287590042)) (q (w 0x1fda031c1330bd9 0xec0f44017802e 0x843dc84730fea 0x8400b80d88043) (w 0x136c2ec8948802f 0x5c365847f0fea 0x1c447481748043 0x1842fa403b8262))))) (q (q (q (q (w 0x1f9c13881d902aa 0x22458784ef0fe2 0x43d3800b0042 0x5c36587b901e2) (w 0x14fa005c0450eb2 0x178c06480618e5e 0x1aa2005c0010016 0x9c413787f110ce)) (q (w 0x2c8c22840d78112 0x14fc4168bb70206 0x1140f485d701ae 0x16a206cc00b0042) (w 0x1f9c1f687f10766 0x8406c87f501ae 0x1fd416882c30112 0x1143ac80170d96))) (q (q (w 0x3762f1802101b2 0x1b2a07ec5270ee1 0x1143ac80170216 0x3f40a184608203) (w 0x40420e84ad0266 0x76406e87b909b6 0x5c36580d90fea 0x22431880450eb2)) (q (w 0x8cc51840fd8042 0xca2080c5fb0e82 0x4042d28bd5038e 0x1a2408984068217) (w 0x142c0858129060a 0xfb427787f10f4e 0x3c407e87e701ae 0x2c01080dd0f72)))) (q (q (q (w 0x5c36580d90fea 0x295a005c0450eb2 0x1b2c16887b901e2 0xa0c0228759002e) (w 0x3643fa80c90f62 0x3032005c00b0be2 0x1ac4e985ad0bae 0x3b410a40218016)) (q (w 0x8447b87f481af 0x5c36580450eb2 0x1fc1a880da81b3 0x2c03580890e2a) (w 0x843fa847f05a2 0x1b2c022875901da 0x17242e3813b002e 0x35c09887f701b2))) (q (q (w 0x1d6407680210fea 0x22400b86cb008a 0x2c18387708017 0x12f43fb400b8dd6) (w 0x1fd423f83c30016 0x22400b86cb0042 0x5e133806a8017 0x1aa010c21300d5)) (q (w 0xb4449d40d792da 0x36e28d832881b3 0x1aa02dc05b0899 0x1c409840dd836a) (w 0x1e84381812481e3 0x7c02d83c3089a 0x116c06681310096 0x13bc3cf801f88ba)))))) (q (q (q (q (q (w 0x1e9402d87c681fb 0x13bc3cf40fd81fa 0x43e32b86da8217 0x49602282630411) (w 0x196a094cb5900d5 0x16b209ac1cf0532 0x99c1854137904e 0x68c0d080e0829f)) (q (w 0x5561e286ae81c3 0x58e3ad85830ead 0x1bb20d1c22f0351 0x5543d641b58a66) (w 0x1343a6415588e6 0x55407e404d81f2 0x1fb400c87ac82ab 0x3f607e84730e42))) (q (q (w 0x1a020e4c3c50d31 0x1aa0e5c503053a 0x2acc35e41cf84ae 0x7c6038817083c7) (w 0x1b6a0f9c5e31155 0x17dc03541f98c6e 0x7f604884ba83f7 0xa2104c47d0775)) (q (w 0x8b404f420b825e 0x123c1e78ad2813f 0x8b41a682348427 0xf4210ac3990802) (w 0x24da113c35907f6 0xf52117c09103b6 0x8ce1c883f31946 0x33211dc0c90cdd)))) (q (q (q (w 0x5d2031c47300c6 0x29dc375423d85da 0x97e046825e848f 0x14fa0b6c16d0b59) (w 0x1c043374267905a 0x9de245866e84eb 0x8ea13dc1e70cdd 0x268c3d6428781f2)) (q (w 0x63c3a842a181f2 0x9d60648274854f 0x2f7c25983db0469 0x61c27e42ab8bd2) (w 0x19fa0c3c3fd15fa 0x26142e684310122 0x173215fc0010f2e 0x132161c13300e2))) (q (q (w 0x200a166c01906e2 0x4d2174c7770c0a 0x123a09ac1e50342 0x55a0d0c4f508ce) (w 0x33449481e58266 0x6740d042ed8382 0xc2e04b81d88343 0x1ad2196c05d00d5)) (q (w 0xcee38c86d500ca 0xdf219fc00b11c5 0x5d21a2c691031a 0xa2c4b3813b026a) (w 0xd2e0cd811e826b 0x4e436d8063054d 0x1d7c3a3866f019a 0x309403286da854f))))) (q (q (q (q (w 0x114098896906a3 0x1d6430e858d06d7 0x19bc15580450616 0x18921b6c0450ebe) (w 0x18742c6827117b6 0x1d821b9c0450eb2 0xaec1bec6db1722 0xdcc4a585cd06c6)) (q (w 0x1d2c3af836d00e2 0xaee337830b008a 0xfbc49b427b84f6 0x4005858d06db) (w 0x4bc2e643738616 0x9ec0388b3306e6 0x4be33782bb01f2 0xd2c1e084cb0d25))) (q (q (w 0x114017874b0ea2 0xaee02e88d684f7 0x9ea157c2af0fe9 0xc2c097866f03ce) (w 0x7441fe82468697 0x21ec1b688d10b1a 0xaec13d80f90002 0x4bc33780710616)) (q (w 0x29442e641d18696 0x7440f380711666 0x19bc185812f04f6 0xecc296412f83b2) (w 0x11cc0f38071126e 0x9c402287470002 0xc2c3b8858d177e 0x71c19486bc83a3)))) (q (q (q (w 0xff41e4832b0336 0x163413881d10ed6 0x1d941858771177e 0x5320e8c0450e8e) (w 0x1ca41098547152e 0x7441cc82ab0ed6 0x76433787650002 0x4be2f1812f0eee)) (q (w 0x746038822904b1 0x3e4138828b03ce 0x1143428c4100d6 0x4bc185836708ca) (w 0x79c12181748427 0x164c3a680f90516 0x4e40fb4229808a 0x1b5c66e86db0d32))) (q (q (w 0xdf20fbc04500ca 0x93c1b2856109c2 0x7dc61281c90b86 0x1d7c18b80b904e2) (w 0x2e626d80450e9a 0x1c0409ac13d0269 0xa2c28c81e7003a 0xc2c097822901f2)) (q (w 0xc2c114806b0172 0x2e63378213025e 0x1d9c3a388ab0321 0xc2c02284db0172) (w 0xdba05cc66f025e 0xdac03541918336 0x16142c983770eb6 0x1d2c3a687510342))))))) (q (q (q (q (q (q (w 0x1b02017c045005e 0x1eb43cf81910372 0x6e62c98cb70efa 0x7263cf85850f95) (w 0x3e4145801d0269 0x760dc81e70e02 0x4d65c480650dc9 0xba050c0a10f59)) (q (w 0x198a00ec66f003a 0x1e412c869b0a56 0x1ac13881e700e2 0x1dac2c285930ee6) (w 0x2e400e87670e8e 0x4bc1858519008a 0xaa43b3401d8cde 0x7642f1801c805f))) (q (q (w 0x22c42b401d8bae 0x83c113894b08d2 0x1dac66581830d36 0x2e61cc819903e6) (w 0x5dc3948547023d 0xae405c412f802a 0xd2404585ca8373 0x161c04c87cb0cf2)) (q (w 0xe8c19b812f0372 0x1ac00e80450002 0xe2c27b41b98a8a 0x6e20f9c11f091e) (w 0x2a741d841b98bae 0xc9c134826f04c6 0x8c412b41f782ee 0x97c137808d098a)))) (q (q (q (w 0x60c117869b10ae 0x1dac05c802b1996 0x5dc02282b90eca 0x2e600081b9003a) (w 0x160459980991581 0x8bc1a48089011a 0x542a8800100ba 0xe9c0638c808133)) (q (w 0x57c1138985137a 0x5dc1a6813f06b2 0xeb2063c9f70732 0x2054132825f089e) (w 0x31c17982c7011a 0x212c02a81af13ee 0x5dc19b82e10732 0x175c05c40c78002))) (q (q (w 0x6e400e80c70132 0x1d94097853e8133 0x2e600e80990572 0x1b2a063c13f09b9) (w 0x6d45e081790c32 0x16043c78689018e 0x6e40bb822f096e 0x2e400e80990002)) (q (w 0x4fe0e0812e8173 0x26600e80990172 0x14141d8826f0351 0x2e60bb830f061a) (w 0x2342b583ff0ba1 0x6d60bd80aa82bf 0x92a0dcc0990629 0x1d9c3b9876b0b7a))))) (q (q (q (q (w 0x1dda0dcc0990372 0x83e15c81bd837a 0x161437080b90d81 0x93c0428343007e) (w 0xd240be818104de 0x7410781c908ca 0x175c0dc806b0132 0x16f404c81f48373)) (q (w 0x13b424a848e8393 0x31c1aa420f8342 0x93c04283430086 0x11940bb826f0c32) (w 0x13dc4e784148087 0x12cc2618114810b 0x1ca40e08043010a 0xae4232801502ee))) (q (q (w 0x740dc81c900d6 0x25a021c5d70132 0xbe04c8043005e 0x10e2c6808911ad) (w 0x100449885251379 0x1a8c0998052812f 0x25c16383490866 0x3e41cc83a3045a)) (q (w 0x1140cc80150296 0x7415c804300d6 0xc3c2664053805e 0x3bc2568705087e) (w 0x38c5b8801502ee 0xc4c1208c0a812f 0x45c08c80970266 0x9fc370840d069a)))) (q (q (q (w 0x1e7c360834902fa 0x52c6638053006e 0x1140cc8609002a 0xae4021806b0b26) (w 0x7da01bc01d005e 0x66407c80371512 0x7400a814b008a 0xdc2eb81bc806f)) (q (w 0x164c10a876680a7 0x1a6c03580530086 0x332c01581830172 0x7401b87650ed6) (w 0x123c27b4037805e 0x4fc1fe81c5014e 0x11da021c1770772 0x1eb42ee816b0142))) (q (q (w 0x14e0e282cf0322 0x164c035827100f5 0x5dc021805280f7 0x1140cc80150296) (w 0x3e40bb82b900f6 0x540a580450332 0x10e01b802f003a 0x1a6c36e840f14ed)) (q (w 0x64435e817f02f2 0xbc01b80538eca 0x1f2200ec01d0086 0x182c19f402f8112) (w 0x7600e81d8806f 0x1f22021cc970b59 0x133c3ab400b8016 0x20b401b85ac80f7)))))) (q (q (q (q (q (w 0x28f45124089803a 0x10ec210409787b2 0x30aa04cc5b50b62 0xc34187818d0a0a) (w 0xb7c0ee86b68143 0x29e0fb82e705ca 0x19a40df82370cdd 0x201c00085cd0122)) (q (w 0x1e2c3ab88cd0b5a 0x4cc044801d008a 0x1c42e6879e818f 0xfc0fe85cc81c7) (w 0x16b42c188071136 0x22400e8133018e 0x1504145835e818f 0xaac33740ef8732))) (q (q (w 0x3bc0f489250192 0x11400e8163100e 0x16b404480c710c2 0xaac1c440c7803a) (w 0x19bc5cd822505d2 0x182404480c90ffa 0x31c16280c70c0a 0x3be6048174818f)) (q (w 0x31c248411598fa 0x69c0e54117803a 0x58e40682b8827f 0x5ae0f78ac30261) (w 0x3be0f3808301dd 0x19bc07782ab05d1 0xbbc0998b9b02d6 0x1f1a077c609050e)))) (q (q (q (w 0xbbc14380ef12fa 0x182414340ef8c12 0x11407780cd022e 0x74063806b0112) (w 0x13463e40ef822e 0x32433782ab0e9a 0x2e6c07787510ebe 0x31c03581170c12)) (q (w 0x18fa063c089008a 0x3be04683991202 0x45e1a4880704de 0x58e0b180150526) (w 0x5ae3f4824b0f49 0xd3c5e483a508bd 0x1734405894b0c7e 0x16b20bfc3991666))) (q (q (w 0x54044801d022e 0x8f418c4117818e 0x740b541a7839a 0x22c21881ae82d7) (w 0xe8c00085cd130a 0x25fc0d386a702d6 0x52c07c813302ca 0x2240b181830332)) (q (w 0x31c00a811700d6 0xb4a0b5c01d008a 0x199c28f81ed0a72 0x3d41428339027e) (w 0x1c0c604817502e6 0x296c02280ad0f4a 0x3e457a807d00fe 0x5ac57a807102fe))))) (q (q (q (q (w 0x58c08b806b101a 0x7404485550302 0x66400a814b01f2 0x69a056c045018e) (w 0x540a580f902ca 0x2b443085ac822f 0x28455f40ad803a 0xb1a050c01d119a)) (q (w 0x2e6c1744163868a 0x52c4a18a9482d7 0x17320b2c165002a 0x30a40b2808d16ce) (w 0x2b404480a102c6 0x31c0c081830266 0x1ac4be8b0a8143 0x52c07c801d0142))) (q (q (w 0x31c0228199002a 0x2b416280ad05de 0x11cc240845c8143 0x58c137816b01de) (w 0x52c07c81830302 0x740228199002a 0x43405640ef858a 0x74585410d818e)) (q (w 0x46401e889482c7 0xf6599880b1296 0x5c40388ac31026 0x52c07c801d021a) (w 0x2840228199002a 0x2b430480ef00d6 0x1b22044c089018e 0x26427f88cd00ca)))) (q (q (q (w 0x3b419d82f50cf6 0x742ca80f901ee 0x28609d81390516 0x28401d8c3f02e9) (w 0x2c01dc28b04e2 0x82427240a18112 0xa743f68189089a 0x1cc2ec806507b6)) (q (w 0x1c4435386c90c4a 0xa4c2c4872f0fa6 0x3b4337816f00e2 0x184c07c80f301ee) (w 0x224138800b0142 0x11403d801d008a 0xf12039c00b003a 0x28635387a5050e))) (q (q (w 0x32433781e902a9 0x2b600e8073050e 0x95c4b680c91461 0x9c4056813100e2) (w 0x2240398287003a 0x7a461282a6815b 0x4e436d80c900ca 0x34ac5ef40c7808a)) (q (w 0x19bc0f4875f0202 0x7402282710192 0x1a6406382c10e9a 0x2240228073015a) (w 0x1cbc200862480e7 0xec0b780710526 0x1ec00e804504e2 0x1bc201dc01d008a))))))))) (q (q (q (q (q (q (q (q (w 0x25b4359837509d6 0x5cc1658d0b19ba 0x1c41db882b038e 0x189203dc2710262) (w 0x1ea046c401011a 0x1ee13a8139050e 0x28d44e1896d0a0d 0x5bc6128071032e)) (q (w 0x33413880450192 0x1cc01d807b018e 0x2c0fd800b0112 0x1ce0e881308077) (w 0x740ac80650681 0x1714168847680f7 0x25412b40ad88fe 0xa40d48bd7180e))) (q (q (w 0x17643378475061a 0x1ec39c80ad118e 0x4941388159117a 0x15044d5853b0266) (w 0xa22063c089003a 0x261428584af0882 0x25fc063815b0732 0x22413880450a76)) (q (w 0x31e00e85410266 0x134439c80ad118d 0x2340ac807b1a16 0x2241388045018e) (w 0x16b400e803b024a 0x1e9406d8a6c815b 0x7403d88c7051a 0x31e15582be80f7)))) (q (q (q (w 0x7a4064866f00f6 0xec09985ad015a 0xbdc12b407b8112 0x9c4145816f00e2) (w 0x1ec13a807b0112 0x2b6158874c80f7 0xac401483990e99 0x2554099801d0eae)) (q (w 0x4e436d80650d76 0x1ec044803b008a 0x2b46358ad48053 0x1ec3ab803b008a) (w 0x7402285410052 0x19432f86da815b 0x21c40668045184a 0xa405681e90192))) (q (q (w 0xa6044804500f6 0x1ee03583a31671 0x108421b84390785 0x7ac0d882a50b66) (w 0xc6445b8951040e 0x2642868501039a 0xbd414c86810cf6 0xa2c07b816901c2)) (q (w 0x45204cc13b027a 0x262056c06b0746 0x155403d80ad01f2 0x266145854100d6) (w 0xc34033830f1855 0x164436482b7031a 0x1ac076828b0526 0x33400e80290112))))) (q (q (q (q (w 0xa401d80450132 0x7a407e4099803a 0x1c4337801d0b9a 0x331c06481330262) (w 0xec0148099050e 0xee04c8287019a 0x1ac04cc32f0ead 0x11400e80290076)) (q (w 0x2c02e81fa8053 0x1b1407680728077 0x1143a8827100ca 0x1cc03d85ac80e7) (w 0x742a081390dca 0xec02287510516 0xa2c61980890052 0xee01480450ea2))) (q (q (w 0x8cc549830f120d 0x1dc05b86a304ba 0x4c4035866f1872 0x224005805d0192) (w 0x4e4372801d0f8e 0xa43a8803b050e 0x232c4c24073808a 0x2e2c33784ef0f3e)) (q (w 0x7a406486c50f9e 0xa1c00e87c700ca 0x4c203dc0450ea2 0x1ec0358c7d01c6) (w 0x4e4372828700e6 0x1d443c280890266 0x1ce01d8029008a 0xa402282750ea1)))) (q (q (q (w 0x1142014c03b00e6 0x7dc4e184170346 0x5dc00e804504e2 0xa4044800b03f6) (w 0x2e2c27786c08077 0x15f45a882e3011a 0x29c09289c30352 0x3e40bb827103ee)) (q (w 0x1140cc80150296 0x26f41bd8b4880e7 0xd2459c84011262 0x1cc03580150b5a) (w 0x22401481810076 0x7b40d2403b803a 0x302407a8173027e 0x29e02287a50f42))) (q (q (w 0x2c41bd80391129 0x9fc200893107ae 0x540bb8abf0d4e 0x147c28781a4815b) (w 0x3d40b9813f03da 0x1f405380ad039a 0x2bd4038808300fe 0x66400a814b01f2)) (q (w 0x45c605407d808a 0x2c02e806b041a 0x1763e380450332 0x11403d84190a15) (w 0x45c035407b803a 0x4cc09c86e500f6 0x540cc81770112 0xec02e87c7008a)))))) (q (q (q (q (q (w 0x42a03dc01d0052 0x309c0bc8135011a 0x7dc039812509a2 0x540a580f904e2) (w 0x1ce3e380450332 0x2bd4145807700f9 0x1cc03585910472 0x1f1c02e855500f6)) (q (w 0x52c0cc80f90076 0x740228029002a 0x3e41a840298112 0x3fc02d403b808a) (w 0x18145cd82e9152a 0x32433781390076 0x31c04480290c12 0x19bc01b8b9b0266))) (q (q (w 0xee01486090192 0x3e43af82ab0099 0x3243378b9b008a 0x182401d80cd00b7) (w 0x19ba01dc029006e 0x275a026c0c9009a 0x114064866f01f2 0x2c2c4be89d680bb)) (q (w 0x174035801d008a 0x16a02ec60905de 0x2b0c0b8405b8c12 0x17402d80cc80e7) (w 0xee01480370076 0x1b4a02dc2c50051 0x27ec4e18311020a 0x18145cd801d04e2)))) (q (q (q (w 0x5dc0448029006e 0x17602d803b0302 0xa4177897d02c5 0x66400a814b01f2) (w 0x1ac022805b0076 0x3e4039407b80ba 0xec0cc80150296 0x174035804500b6)) (q (w 0xf202ec07b0052 0x174047860903e2 0x52c0cc80f900f6 0xdc02d803b002a) (w 0x7402280890052 0xa400e816c8053 0x5cc15180ba806f 0x12c0e6807f02ea))) (q (q (w 0xa400e81368077 0x8ac14c82108097 0x5a418c88b7009e 0x56a027c0f301ee) (w 0x12d202dc16f0266 0xda027c06b009e 0x3e43378a0100b6 0x742d680450e8e)) (q (w 0xb8c096405b8052 0x15cc0a480c303be 0x19400e804502b6 0x12142ec8777004e) (w 0x95c12c83df043a 0x1af402d80710c4a 0x3a407c80ed0cde 0xdc3b587470eca))))) (q (q (q (q (w 0x16440358a0104e2 0x12c00e876f0b5a 0x4c2013c029008a 0x9c025c0cd0586) (w 0x743b285ad1402 0x2d2013c0370052 0x9c665802b0172 0xa43b5801d0ede)) (q (w 0x19bc2de80c8804f 0xa4022874701f2 0x9240f74037804e 0xdc2de82ab0cde) (w 0x9c5cd87770ed6 0x16f4013405b8052 0x19bc4558ba280bb 0x1d9c01b805d0192))) (q (q (w 0x743b7876b00b6 0xde01480271736 0xe8a02dc027192e 0xec098405d8e7a) (w 0x2e4015403b819a 0x196014876b1996 0x19403581cd00b9 0x1dbc3b985390c46)) (q (w 0x1d1c5cd8777003a 0x9c014805b008a 0x1ee668876680cb 0x1ddc00e876f00ca) (w 0x540a580f91736 0x1dac02d80450e8e 0x9c64b80270052 0x24c429b805c80b7)))) (q (q (q (w 0x1d1c03581cd0c46 0x3e434d807b008a 0x60c665802b0172 0x1dbc01b80150296) (w 0x1dac0228747003a 0xa40138b9b0eee 0x9e0138c9700b6 0x47a014c3610255)) (q (w 0x11c310866f0916 0x1d94015c02701f2 0x12c01bc0450e8e 0xb744ac404b8eca) (w 0x742828125164e 0x19bc245862101d2 0x1143a3804701f2 0x1bf42aa804f004e))) (q (q (w 0x1143a3801d0ede 0x2dac15681a8809f 0xcf4595826f024a 0xf14038806b0d36) (w 0x1d9c027813118fa 0x12e00e80270096 0x2c9c03c86d91385 0x66c30c85050d36)) (q (w 0x743b78765004e 0x19bc0f18776809f 0x3243378353009e 0x1d1c00e876f024a) (w 0x293a027cb9b008a 0x16e1cc8567148e 0x16c1ae84550a15 0x9c02283990382))))))) (q (q (q (q (q (q (w 0x11aa02dc01d0a82 0x23cc1fb81e10052 0x122c27c84f50062 0x11c310866f02be) (w 0xa6074802701f2 0x104401e8c2501e1 0x7402281c1141a 0xc6013805b0192)) (q (w 0x283461283cf06d1 0xac0c780c9029a 0x704000801d008a 0x63c349403d804e) (w 0x201c15c804a80b7 0x114026801d0062 0xbc412d405d8062 0x1c41458175038e))) (q (q (w 0x1ac09c81f90262 0x9c02282ed019a 0x1b8436a801880cb 0x186426e80a100f7) (w 0x33409980270336 0x1ec075407d803a 0x324337807d02ae 0x7406681330272)) (q (w 0x1ee03280270382 0x1d3406482cd0cdd 0x19403d87570df2 0x174032c01d008a) (w 0xf2018c04b0062 0xf6022804d0732 0xc402586090191 0x7045288156809b)))) (q (q (q (w 0x4e45bd405d804e 0x19bc02ec0cd00ba 0x12c304803d009a 0x9c022805b0062) (w 0xc40258609007a 0x24c13889ca8063 0x123c2a3846706f6 0x2df44de82350982)) (q (w 0x12e1fe800118a2 0x103c0ce80491549 0x26ac0ab869b00de 0x4cc03c827116de) (w 0x21b4066813100d6 0x1d1c35e8767008e 0x9c0e0804b0322 0x742a0853b008a))) (q (q (w 0xc243a640498062 0x11461280470b5e 0x14ec02480650322 0x704025801d0a82) (w 0x8ea024c0270062 0x1bf43b787670032 0xc40e0804b003a 0x194024803d004e)) (q (w 0x7040258049007a 0x16f400cc031004e 0xc402580268093 0x1d9c66d84ee809b) (w 0x19bc5cd801d0ede 0x3244eb866f00ba 0x9c022803d0322 0x13402480190062))))) (q (q (q (q (w 0x9a00cc01916ce 0x740908019025e 0x9c167850a8063 0x11400c801502ee) (w 0x151a018c031003a 0x7401ec11f141a 0x6400a8177004e 0x13600e81208093)) (q (w 0x141416e8bb50739 0x130c1c18b8d113a 0x13e427a89c7082a 0x124026405b82ee) (w 0x12a45eb89e6809b 0x14540ff8b37084e 0xc9c4e181a90406 0x11413881250442))) (q (q (w 0x9c1678191003a 0x2bd202ec01902ee 0x156c5868b8d03ca 0x1340c8805d00d6) (w 0x52c07c8177004e 0x11400c8199002a 0x2fca018c0490062 0x155c18685050836)) (q (w 0x4c0d58bd08093 0xc4026c009001e 0xc402787668063 0x13c3028086809f) (w 0x16f45cd86191392 0x640bb8015007a 0x13e018801d004e 0x12626180490149)))) (q (q (q (w 0x13dc1f888db0acd 0xd1c2608997072a 0x13c02d8049171a 0xc45cd81250b7a) (w 0x640bb8015007a 0x1ca024c01d004e 0x52c07c81570266 0xf401880450332)) (q (w 0x9c00c8177002a 0x5e45a7404f803a 0xc400c804f16f6 0xbbc4be88cc80b7) (w 0x13c1c785ef02e2 0x1ac02d8619161a 0x5dc013803d0092 0x540a580f9003a))) (q (q (w 0xc402280190332 0x181400d8b4e807b 0x64013819100a6 0x9c0e0803d0062) (w 0x334099806c8033 0x15ac4e4849f0896 0x2a41fa802b139e 0x65426180df09b2)) (q (w 0x40228027031e 0x1304072848e8063 0x6741ff8c650ad6 0x9c09884a100e2) (w 0x2cb2018c0310002 0x21423683a9156a 0xf602284f509ee 0x7400c8c9701a9)))))) (q (q (q (q (q (w 0x32d41c289f28093 0xb6c08f82cf09ee 0x17ea027c3fd0322 0xcac4e5862504a2) (w 0x6400e804504e2 0x25a2029c02707fa 0xdc01586db13b6 0x6741fe85cf0062)) (q (w 0x124029806b009e 0x2e3401380450032 0xff42e7804f033a 0x9c02481910032) (w 0xac39780428057 0x9da00ec01d0032 0x2f2015c04701f2 0x6406682870052))) (q (q (w 0xf4c01580f08033 0x12aa014c3ff18ca 0x4cc09c86df0986 0x62018c333066a) (w 0x1d2c19983310052 0x743b28031008a 0x1c45994019804e 0x540a580f915ea)) (q (w 0xc4022874b0032 0x66013801d0eca 0x3a401588f30cdd 0x1d9401880cd0e02) (w 0x1a7413782568053 0x6ac52d807900d6 0x1c400780090026 0x5dc00c877c8057)))) (q (q (q (w 0x52c07c8af50056 0x1d2c0188029002a 0x114013801d0eca 0x89443387fc8033) (w 0x9bc035401d8d62 0x47c24a81f2804f 0xae10d806a8053 0x1aa018c09100d5)) (q (w 0x74c035403783b6 0x11e12a806a8087 0x1aa024c25900d5 0x9c4035405384da) (w 0x17610c806a80b7 0x1aa032c23f1019 0x754035406d84d2 0x1ee135806a80e7))) (q (q (w 0x234203ec26300d5 0x24f4035407f847e 0x21e057806a810b 0x1aa044c23f0501) (w 0x157c035408d9582 0x2461d5806a811f 0x1aa049caa300d5 0x20ac03540a1880a)) (q (w 0x29e5ce806a814b 0x1aa054c10300d5 0x26ac03540ad965e 0x2c611f85d4815f) (w 0x1aa05ac5fb00d5 0x246403540b7894e 0x2ee308806a8173 0x1aa05ec50500d5))))) (q (q (q (q (w 0x2b7c03540c38a22 0x3363da806a818f 0x1aa06dc31f00d5 0x44c03540df85ae) (w 0x38e2d1806a81c3 0x1aa072cb6b00d5 0x185403540eb8b2e 0x3be07d806a81db)) (q (w 0x1aa079c8b300d5 0x17c035405180a2 0x3d65e9806a80bf 0x1cea07bc29100d5) (w 0x1cc403540fb847e 0x3fe0a7806a81fb 0x1aa080c19300d5 0x2740354103857a))) (q (q (w 0x416537806a813b 0x1aa085c23f0905 0x25c035410d964a 0x1ae0af806a812f) (w 0x75a089c0150295 0x262c02a41158af2 0x27a02ac3990222 0x178c39483990a8e)) (q (w 0x1fe03f85ac813f 0x12b2088c2b50f1d 0xffc5884117884e 0x6207dc3b901f6) (w 0x1504079411f85d6 0xe7c2df41218032 0x2b402180ed0172 0xc0c215806d008e)))) (q (q (q (w 0x64079802b060a 0x6ba095c121024b 0x25c2a781290062 0x6401580ef0732) (w 0xe64094854106e2 0xc1c00c40978032 0xc0404783dc81df 0x62096c019142a)) (q (w 0xa5c00c4135852a 0x4e61818018826f 0x6209dc2170031 0xfac00c402b8056) (w 0x4fe0a38018827b 0x620a2c1450031 0xbfc00c41438286 0x52617d8018828f))) (q (q (w 0x620a5c3010031 0x17400c40218042 0x536182801880bb 0x620a7c29b0031) (w 0xbf400c415585f2 0x5662a7801882af 0x620afc96b0031 0x297400c409b8136)) (q (w 0x23e047801882c7 0x620b2cb770031 0x2a400c41698e6e 0x2b605680188153) (w 0x62058c0b10031 0x2e400c416b9a2e 0x2ee05d80188173 0x62061c0c30031)))))))) (q (q (q (q (q (q (w 0x322400c40c7818e 0x37e06f801882db 0x620b8c5590031 0x168400c41298252) (w 0x3ae075801882eb 0x62076c0ed0031 0x17c00c40f381e6 0x5fe50a801880bf)) (q (w 0x6207ac0f50031 0x3fc00c40fd81fa 0x40e081801881ff 0x6204ec09d0031) (w 0x37400c418992ba 0xee08f803a8033 0x35c043c087016d 0x1c406bc17f016f))) (q (q (w 0x37638081e70266 0x35208fc12b04cd 0x10c42db418d8256 0x1b6a09ec0fd027a) (w 0x63e3af8761018a 0x32401184e900d1 0x20bc3d88877028e 0x7a408f812b031a)) (q (w 0x1ec0724069823e 0x32406e802281cb 0x47c095818d16ba 0x14f45e3406980d2) (w 0x4ac017882d01de 0x250406a402f80d2 0x29a017c12b005e 0x2cc4285819f02ba)))) (q (q (q (w 0x40c07780a90202 0x16b2034c0ff00b6 0x1a407e40dd8f62 0x12b2034c02b005e) (w 0xd8421283d70cba 0x14e02980e08203 0xe4408c81010a15 0x1a40188977072e)) (q (w 0xa843f64069805e 0x8c596887108e6 0xcb4034861a8203 0x101a034c02b0f62) (w 0xbc07f805300b6 0x1a60ab8068823f 0xf7c4bb8a730231 0x6ac080812b8062))) (q (q (w 0x10742188427065a 0x32402e802f0b6e 0x406015868b00d2 0x1c2138379077d) (w 0x14e06480530256 0x4040a281ab0c36 0x3fc345806900ba 0x1a601587b1005e)) (q (w 0x1a2080c02b0a7d 0x16c06f406982aa 0x28c06140df8296 0x640b8874f154a) (w 0x4ae02d80ac8147 0x31c0aac0510146 0x25c034802f0a82 0x5a41f8816a82bb))))) (q (q (q (q (w 0x24c02180ed19ce 0x53c0718109008e 0x3fc0ae80df026e 0x412049c069005e) (w 0x21c25880b50796 0x52c06980e30022 0x3fc0b8812d02fe 0x21e0a0808681a7)) (q (w 0x3fc043811f036d 0x34c0a2813f0266 0x186c049802f00d2 0x58a049c0930be2) (w 0x10c0d9805909d2 0x38c0848047039e 0x24c06f8137029e 0x10e01780ff00d2))) (q (q (w 0x40c0bb80c3005d 0x10e017804302ee 0xac04b815504a5 0x1a6021802f03d2) (w 0x24e02d8bb70151 0x114017804300d2 0x6b401880b6805f 0x10e04d817f0296)) (q (w 0x20b4034c14701b9 0x2de01582668153 0x4c206fc12103d1 0xf5c235807101d2) (w 0x12341e7848f06ae 0xbc217818902da 0x352074c0fd0a16 0x27404b80e901a6)))) (q (q (q (w 0x61c06a40d38a82 0x25c04e80d30062 0x3f204ec541005e 0x14c2068c02b01a2) (w 0x25425f8ac500f6 0x31c05d816d0022 0x5c40bf80191612 0x1ee04780d1025a)) (q (w 0x142a030c02b00c1 0x2742a0802f00f6 0x274030817080f7 0x462030c07b000a) (w 0x45a03dc1e106b6 0xc403d408f897e 0x1a2c064813d141a 0x23c00080970086))) (q (q (w 0xfc40574043805e 0x244023407b82d2 0x5fc03d80ed005a 0x4f200cc02b0032) (w 0x13a40a5402d80ba 0x18400c868b005a 0x12c402c80d6813b 0x26c0a581ad013a)) (q (w 0x18400c868b005a 0x41c4778b5c80b3 0x107406480230c36 0x6402c80031686) (w 0x272a001c0610086 0x4e40484059816a 0xc41b083d680c3 0x2440a280fc8123)))))) (q (q (q (q (q (w 0xbc05b83fd0a16 0xac2f8861b0006 0x142c26a84f08123 0x129407980510b3e) (w 0xbc2b780c7015a 0xc40db409b8a82 0x99c07f8187010e 0x51409f8133005e)) (q (w 0x186c00180910136 0xc048809b0be2 0x25c05480028123 0x51402980fc8137) (w 0xc04d81470042 0x14e04b868b0122 0x4cc09c814d010d 0x492029c0530006))) (q (q (w 0xac09540878122 0xac09580028137 0x1cbc0344087810e 0x2b40018053010e) (w 0x9c21440698006 0x4cc064802300d2 0xe00180530122 0x4e405080070129)) (q (w 0x2b4013806d00fa 0x25c285801900f6 0x660158003002a 0x14e00180150a15) (w 0x1a620d80bd1719 0x2e32021c0530085 0x5450681430822 0x10c0bb802f00d6)))) (q (q (q (w 0x3945c640438006 0x4e4016841b017a 0xb60bb814d01de 0x2f45c683c70081) (w 0x1304016814b0212 0x3bc09c808f0236 0x1a2c0178177029a 0xb600180530032)) (q (w 0x128c28b81490bc1 0x2140734035806a 0x130424780710386 0x44c07c803d15ea) (w 0x40c09980430332 0x2e340ab8139028a 0x5400c8053006a 0x50c001802f02ee))) (q (q (w 0x1640514003805a 0x37c063805b00a2 0x1504001802f0056 0xf8c221815e8033) (w 0x29c2ff80fd0ada 0xc8c09c832101c2 0x4c4038802901d6 0x17642638a0d0446)) (q (w 0xc30d802f0052 0x15b2016c0190be2 0xc8425680470402 0xa400284790646) (w 0x4b40b8817f0296 0x64001802f005a 0x37a002c00303d2 0x99c00cc0030136))))) (q (w 0xc00c8093000a 0x7a40014005800a 0x286c5c64005800a 0x13d424783830816) (w 0x660bb817509f2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1695883),(1,1117019164445687854),(2,1035934579137298464),(3,98967590600839),(5,15705309290),(6,98967590600843),(8,98967590600851),(10,1761313),(11,132503030833198),(12,1121520016770482209),(13,68177975582745),(14,614090803299830688615743889440),(15,7600495455916540559382),(16,11611234350),(17,14362787926),(18,131957100494970),(19,11879456814),(21,15771983918),(23,126458871169070),(24,113809051148334),(27,127004801294382),(29,4206321549807121072150),(31,16107331696),(32,524949448326766570594991571089),(34,183),(36,96768164479022),(37,1085496717913743554),(38,1925315),(39,8892384609549759824032),(42,131957167767759),(43,8302030242499420880929),(46,11476754478),(47,1058472915756965934),(48,11879374894),(49,544988887064510486),(50,131956831281199),(51,132502493855897),(52,445710404262487462938814038049),(53,1013423726350442542),(54,11879653422),(57,127004935774254),(58,4464575984431777832985),(63,131957099806767),(64,131956831371311),(68,8855265910081736278063),(70,7157994304219489812526),(71,123709353574514),(76,1035927978041065519),(79,72846451641951274139140211),(82,1085460978416599086),(83,128104447197230),(85,1117024659453141020),(86,873795096142897198),(88,70729318477786623937232943),(92,129204562903086),(95,8855495607955443761286),(96,128653062004760),(97,132506923040814),(98,4612231007314452414493),(100,1761394),(101,14429413491),(102,1085494515199189038),(103,136904298537113),(107,93468824289326),(108,544983387359035417),(109,1040445324785672238),(110,15704932462),(113,1085466478256726062),(117,11275608110),(119,157),(120,9596829718),(122,15772180526),(123,1085496714423746606),(125,123708951257135),(126,873792345753042990),(128,94015962595374),(129,132506855931950),(132,98968060395688),(133,72544035688058038629695535),(134,127005002899502),(135,55011880739619910470516768),(136,128657961541743),(137,704545),(138,72846451641924333822361767),(140,116561924391106),(141,1013430875457847450),(142,123708951249049),(145,10402136078),(147,8265105228602035347534),(148,129207784521774),(149,1085474174233960494),(150,70729761325762776061075502),(151,8670983138372121157665),(152,2147663886),(154,12148170899),(156,181),(157,15772000427),(159,1269899),(161,1286299),(162,1269907),(164,1466523),(165,11946770586),(166,173),(168,1035913683047555097),(169,1053968765031506022),(171,1400987),(172,13557194866),(173,129207046365338),(176,128658296430639),(178,14765670557),(179,70730056581745549841088627),(183,2147696654),(184,819748601005752435),(185,30790016876566),(186,123708078555293),(191,12148097178),(194,132506923581613),(197,47830903504921),(199,74960116133564713131229216),(200,132506252230809),(204,12214255649),(208,123709555228817),(213,94018043199622),(215,124804368777350),(218,9150666010240131276817),(236,1892466),(240,1013426478418354370),(243,47832447057934),(244,2039922),(250,131955220758575),(261,909780456948629526),(263,1121520015293808785),(271,8264952087524081369121),(273,1121520016837673154),(290,7600851286472028061774),(294,113813011087375),(304,15503638614),(313,127005807271959),(318,1121528812259319953),(327,1013428126678778001),(335,819754100241612915),(341,8670902026293318705184),(343,9150638986442740015159),(345,7600869300870536617999),(355,123155772473377),(356,131949650665584),(362,113262784274447),(364,136347697217651),(368,15705333875),(377,123155772538913),(395,74962256262186367517638710),(396,463901001343385614),(397,47830903496718),(398,8389533803),(402,100063276548150),(404,544983387358937113),(407,8188125231),(417,8855364977177434046575),(419,1013429226861772953),(426,927827295346475041),(439,1085491218274844825),(452,7600617066851046457376),(454,7718395951),(455,1080970573666713633),(457,995414828553617550),(471,963886330948821017),(474,614090803299515423445540855840),(479,1099002567986659442),(481,53332488683552),(483,1013426478418247825),(486,8389550190),(498,4169428079254035374094),(504,15235440754),(508,614087780985137541250898649135),(513,136905372278944),(515,74962293200719305290121384),(520,1013423729303634073),(525,98967590625448),(531,14295916658),(532,7600878292671192629274),(533,124806650757288),(538,8188207151),(548,136355885293748),(557,48384350765078),(562,131957100494959),(572,950359589014364275),(573,69520835334986069527158831),(583,123709890822338),(589,136901010129049),(602,43433863675930),(619,508963386433069073),(625,86319984476176),(626,53332488618016),(644,128658296487983),(645,1117019165787865203),(649,954878033860771985),(657,8855491097756397395991),(671,15704416366),(672,15436898419),(673,936857583808274447),(677,16711598166),(681,1117024664621220008),(685,1085491218274844817),(689,1080992568865349679),(698,8264843986837359869985),(701,1013427577795747955),(726,999534),(736,117657073311859),(742,1058459724905922702),(760,15704481907),(761,83571139043352),(780,123708078497937),(782,1080992565644091446),(788,136900540366993),(811,563003285641101341),(825,1053969871657287846),(836,1053922586415644778),(871,1013409981917487127),(875,101716369547318),(896,47832447057946),(915,98967590600828),(929,6641625096038930120737),(984,15704932475),(1037,129207381934287),(1068,80273610948732),(1077,1802435),(1079,819735405792378934),(1080,9150593984536427307062),(1083,136355146326136),(1136,1040445877024571527),(1175,963870379506663450),(1176,132506722099345),(1189,129206509420686),(1202,132505111232685),(1249,12148146336),(1252,9150598488137598763160),(1260,819734300642893839),(1263,123709823754385),(1301,127005807755318),(1306,11342651537),(1308,107212048482320),(1309,1085496168627699916),(1320,85217990074400),(1323,30790016974870),(1332,1058469621786099919),(1379,8265069139324829958166),(1390,131957167767722),(1402,30238314774542),(1409,71032989121043388664766598),(1414,113259361722383),(1421,1085496716705276046),(1436,126457662529583),(1442,8634004066435935133834),(1443,1053922586415644795),(1451,123709555024025),(1458,123706870669465),(1473,9150548930945954291766),(1474,1117024664621293736),(1477,1117015867252736089),(1478,85772108693537),(1497,927841582420713487),(1500,6641602578040793202721),(1506,47832447008782),(1507,123155772309537),(1554,117659959230487),(1557,1035926881885814886),(1564,1008919572671488015),(1573,129206576603271),(1598,43433863675926),(1602,117655999504470),(1612,819723307741085722),(1627,131955220668463),(1631,8154420235271450837128),(1646,132503500431505),(1660,1080949679992873053),(1678,132506856513705)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577934 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x88c24789df1719 0x5d400c84950932 0xbc001800502ee 0x2e406e4003808a) (w 0x142c0800a800b 0x122002c03f0172 0x3094039806d01e2 0x15ec09c84110836)) (q (w 0x1400185e30042 0x3bc09c80688033 0x5dc03581770042 0x154a002c0050032) (w 0xf5c29a8381014e 0x3f401b83630062 0x2e400182e1000a 0x372002c00303b2))) (q (q (w 0x52c05c800508ca 0x6ec5c28672800b 0xdc1b1803111c2 0xac00180fd053e) (w 0x2c2c0803e8033 0x16041578a568053 0x1b4014803f16ca 0x148c00c81350836)) (q (w 0x178c01181010c3a 0xc01080050506 0x178c0b340198056 0xac00c800300ba) (w 0x1740158019168a 0x1600181d9000a 0x5fc0b8814d0021 0x7640028003021a)))) (q (q (q (w 0x3ac08140058006 0xac00280031a3a 0x660c787508023 0x40a010c52907ad) (w 0x45407b402982ee 0x2e40bf810901c6 0x440018005019a 0x5e00b89648057)) (q (w 0x5a016c0110295 0x11e408484b10796 0x334096817f01ae 0x440018005005a) (w 0x1600181d90056 0x6bc094401182ae 0x36c1cc8145027e 0x4400280178006))) (q (q (w 0x4fc0a280be8057 0x10a4011402d800a 0xc016805f0bc6 0xae01580050266) (w 0x36c2f1892f10dd 0xc0a2813f004a 0x17c400880050266 0x25404640258056)) (q (w 0x9409580048057 0xc7434440258022 0x51409f838f10b2 0x5c00180db0286) (w 0x5e00280250022 0x4fc05680270055 0x440568061028a 0x40a002c005002e))))) (q (q (q (q (w 0x940bb80050186 0xc2f2800303b2 0x152001c0030bae 0xc2b180058a82) (w 0x1f4423983888023 0xb6464286010592 0xc6200bc0810196 0x6640be87c71872)) (q (w 0x142a00bc0ab002e 0xc00b819d051e 0xb2200bc011040a 0x32c642860108f6) (w 0x3bc00b40258102 0x460018011004a 0x2b1c63e8127003d 0x28d42ec8023184a))) (q (q (w 0x94314819d02ee 0xc09d841b000a 0xc032853f0022 0x142a08adc800b) (w 0x1600180650a7e 0x1d843f784d70d61 0x16b40ad8b388023 0xc284850b0006)) (q (w 0x1ebc13e86b0802f 0xcbc001401f8e4e 0x9e0f3854a804b 0x1dc3d2827d0d4d) (w 0x9461580270106 0x1400b81850006 0x26400185090a82 0x100c28540178006)))) (q (q (q (w 0x15040c280251856 0x5c00a8177000a 0x7a00bc0030a12 0x142c0f3808300ee) (w 0x61430080cb190a 0x321200fc5f10a82 0xa012c0cb03ce 0x18043b0401f803e)) (q (w 0x1400b801f002e 0x1c9c03385f2803f 0x7c0bb86010036 0x1400b85f1030a) (w 0x1a9a002c1390a82 0x48c03880771636 0x4cc00184b50f4a 0x204001832f000a))) (q (q (w 0x326464240178006 0x4cc00b86010196 0xaac3af4017800a 0x53424d8406803f) (w 0x9e0cb827f00ce 0x5e001801702c1 0x4c2015c70104c1 0xbe00b802d84e6)) (q (w 0x1d6a018c5d7002d 0x18040fa4035886a 0xbc00180830f5e 0x20c1e687ae806f) (w 0x91201ec02f0006 0x1b040cb8a35029a 0x178c011827f0652 0x1eb401b803d0486)))))) (q (q (q (q (q (w 0x2c3400b80830062 0x2162017c003005e 0x17344a5814506c6 0x32c2e0802500e2) (w 0x1732012c6010be2 0xb4038802b0266 0x1fc015c017005e 0xc00b802f004a)) (q (w 0x10040108930804b 0x1abc03186a28043 0x4c403880770042 0x14a42a181308043) (w 0x15ec0278a3b033a 0x3e42eb802107fa 0xbc01585e30046 0x860128003002e))) (q (q (w 0xc3a685930649 0x180401a40258042 0xae01080030ec2 0x178c01185d7003d) (w 0x1d6200fc09f0ea2 0x94015801f071a 0x11400180170042 0x60c27180aa802f)) (q (w 0x5c3e8818102fa 0x1ac200fc6010bae 0x1b4c30c8175036a 0x5dc300801f0036) (w 0x1ac200dc5d7002e 0x16b200fc6d30c32 0x6e0018cb70036 0x222010c14d043d)))) (q (q (q (w 0x270c010402585ce 0xb1c179827f146a 0x156c5c6402b82ee 0x5dc077802b06de) (w 0x3bc015402d802e 0x6e016801a8057 0x92016c3cd178d 0xc1078b8d019e)) (q (w 0xf3400f402582ee 0x94055817902f6 0xc59c8143005a 0x7e00b801b000a) (w 0xdbc1aa808315e9 0x66407c81770286 0xac09980030226 0x5c00d8005003e))) (q (q (w 0x161c1e64005808a 0x5c001838f178e 0x17c403f401b81de 0x14001801b025e) (w 0x15c27b401b802e 0x6c01583fd0ab6 0x1600b8177000a 0x14064401783d2)) (q (w 0x7e00281d88037 0x1463e803b0f49 0xc6c35d40258006 0x3094012402b9766) (w 0xac00f80450036 0x114001801b0046 0xb60a987ee8057 0xc1fc83990415))))) (q (q (q (q (w 0x3094011801f0056 0x6c00b8b8b008a 0x30414180d8805f 0x8c01788770f62) (w 0xc600b80450036 0x6bc53481e11895 0xe6402a815907e2 0xc400280010096)) (q (w 0x1d401640318056 0x8c01888770182 0x7c02280030036 0xbc284402d802e) (w 0xbe016801f0006 0x16b409882430651 0x5c00186c90fda 0x8c367802d003e))) (q (q (w 0x114002802f0192 0x1401d8002805b 0xbc367802d0063 0x3241d7402d808a) (w 0x195c25986db02ca 0x682017c47f0786 0x1c44ec84ad0726 0x62c098841d0266)) (q (w 0x8c6128b8308b6 0x1d8401787510192 0x5c01686bb0ebe 0x11400280030056) (w 0xac07782f28057 0x1d0c03780b2805b 0x4640208387001a 0x5400b89c9078e)))) (q (q (q (w 0x3bc5c6814d0342 0x36016802b02ee 0x5ca017c1510d91 0x10ac13c83270596) (w 0x109c0478149077e 0x5c6128449001a 0x2e340a681a1002a 0x5dc077802f039a)) (q (w 0x664016800503b2 0x4e400180450056 0x5607c8024801b 0x1d443e380f90061) (w 0xae07c803a804b 0x1a643ad83e50e99 0xc43f6402d8eae 0x79a017c0f900c6))) (q (q (w 0x5418b40318566 0x6c011801f002e 0xc436b4015808a 0x3374033814d05ba) (w 0x340cb8003002a 0x56022801b0046 0x3451a81390041 0x79a00ac01501de)) (q (w 0x8c0018015161a 0x8c00c80450036 0x3bc02280170036 0x5600a80ef058e) (w 0x109c0198cbf1035 0xe404585131296 0xe640ac81af1896 0x340cb800500aa))))))) (q (q (q (q (q (w 0x2c200cc0150002 0x86002800314a2 0x28d40a68139000d 0x40108007801a) (w 0x11400c8023002a 0x3bc0c740018036 0x11400b80230002 0x43a840218036)) (q (w 0x2f1a000c0450042 0x4077838f063a 0x1b6a000c0190016 0x1400186e90056) (w 0x12f4008400b808a 0x46022800319f2 0x7400880c50769 0x5c00f810b0016))) (q (q (w 0x114001801b0046 0xb1a005c0ef0002 0x6000800b01de 0x100449880071605) (w 0x3240ec800d004e 0x43a003c005002a 0x1140f4876110e2 0xba005c0050192)) (q (w 0x32401181e903b2 0x3bc0058045000a 0x40778007058e 0x3bc00382c7004a) (w 0x4064802303b2 0xb2000c045000a 0x186406480230322 0x11400680050002)))) (q (q (q (w 0x3408e8000800f 0x11451580068017 0x2ee2003c00b000a 0x13040a6834716ae) (w 0x79c57a81330236 0x2c586800701f2 0x3bc30c80c90046 0x66c02280050006)) (q (w 0x600680010272 0xcd400040038012 0x1e1988000800b 0x2004c00f0001) (w 0xccc000400b8026 0xc00581aa801b 0x44c25a400f8012 0x3400284b10266))) (q (q (w 0x142588133178a 0x1143a54011801a 0x43be82d50022 0x407a8b468023) (w 0x4e004800b0006 0x50c259857509c9 0xc3c284b110d6 0x3400080090016)) (q (w 0x4c2d64015800a 0xc00480110686 0x29451c40178016 0x6e02680008033) (w 0x1df403880790031 0x3c0018001002e 0x50c2ba816e801f 0x2c00184b10266))))) (q (q (w 0xe002800d0012 0x12c4099802902dd 0x3c00680050036 0xa002c0170022) (w 0x934002800101f6 0xe0068007000a 0x34002800707a1 0xc009400587b6)) (q (w 0x1600280148007 0x1400d81110001 0x30b5a 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h15 h79 h94 h95 h96 h109 h111 h123 h125 h126 h128 h184
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2577934 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4166 u126 126),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1012 82),Z2047,(R u63 Z3125 63)⟩,⟨(R u15 Z318 15),Z1231,Z2243,Z3774⟩,⟨Z547,(R (R Z1499 u95 95) u125 125),Z2511,Z3992⟩,⟨(R u15 Z784 15),(R u98 Z1837 98),(R u63 Z2808 63),Z4082⟩⟩,⟨⟨(R u1 Z102 1),Z1070,(R Z2086 u45 45),(R u63 Z3236 63)⟩,⟨Z387,Z1286,(R u109 Z2307 109),Z3907⟩,⟨Z601,(R u96 (R u94 Z1644 94) 96),(R (R Z2619 u59 59) u179 179),Z4013⟩,⟨(R u18 (R u1 Z833 1) 18),Z1901,Z2904,Z4106⟩⟩,⟨⟨Z186,Z1142,(R u98 Z2148 98),Z3319⟩,⟨(R u65 Z434 65),(R (R Z1367 u59 59) u155 155),(R u109 Z2357 109),Z3928⟩,⟨(R u109 Z653 109),(R u98 Z1735 98),Z2679,Z4031⟩,⟨(R u82 Z912 82),(R Z1979 u167 167),(R Z2963 u125 125),(R Z4123 u126 126)⟩⟩,⟨⟨Z244,Z1192,Z2198,Z3560⟩,⟨Z497,Z1436,(R Z2456 u176 176),Z3949⟩,⟨Z719,Z1790,Z2733,(R Z4049 u126 126)⟩,⟨Z969,Z2019,(R u127 (R u123 Z3057 123) 127),Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1027,Z2054,(R u63 Z3137 63)⟩,⟨Z332,Z1247,Z2255,Z3823⟩,⟨(R Z561 u79 79),(R u94 Z1532 94),Z2538,Z3996⟩,⟨Z792,(R u98 Z1841 98),(R u63 Z2817 63),Z4091⟩⟩,⟨⟨(R u65 Z118 65),Z1075,(R u109 Z2097 109),(R u63 Z3244 63)⟩,⟨Z398,(R u94 (R u82 Z1319 82) 94),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3913⟩,⟨Z613,(R u34 (R u1 Z1663 1) 34),(R u123 Z2628 123),Z4017⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1932 98),(R (R Z2910 u119 119) u128 128),Z4110⟩⟩,⟨⟨(R Z191 u66 66),(R Z1154 u151 151),(R u98 Z2157 98),Z3352⟩,⟨(R u65 Z443 65),(R Z1388 u95 95),Z2368,Z3934⟩,⟨(R Z665 u79 79),(R u98 Z1740 98),Z2691,Z4036⟩,⟨Z922,Z1985,Z2978,Z4136⟩⟩,⟨⟨Z287,(R u96 Z1213 96),(R u123 Z2212 123),Z3613⟩,⟨Z512,Z1444,Z2472,Z3955⟩,⟨(R u15 Z735 15),Z1796,(R (R Z2748 u119 119) u125 125),Z4054⟩,⟨(R u18 Z974 18),Z2026,(R u123 Z3068 123),Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1048,Z2058,(R Z3198 u190 190)⟩,⟨Z345,Z1260,Z2262,Z3895⟩,⟨Z574,(R (R u94 Z1551 94) u126 126),(R u98 (R u82 Z2577 82) 98),Z4005⟩,⟨(R u96 Z817 96),(R u109 Z1880 109),(R u63 Z2824 63),Z4096⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1108 82),(R u109 Z2109 109),(R u63 Z3265 63)⟩,⟨Z404,(R u94 (R u82 Z1331 82) 94),(R (R (R u109 Z2328 109) u111 111) u125 125),(R Z3917 u126 126)⟩,⟨Z617,(R u98 (R u65 Z1689 65) 98),(R u123 Z2635 123),Z4022⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1943 98),(R (R Z2934 u59 59) u185 185),Z4115⟩⟩,⟨⟨(R u1 Z213 1),Z1167,Z2166,Z3420⟩,⟨(R u65 Z450 65),Z1404,(R u63 Z2390 63),Z3938⟩,⟨Z699,Z1751,Z2697,Z4041⟩,⟨Z948,(R (R Z2005 u111 111) u119 119),(R Z3016 u126 126),(R Z4140 u126 126)⟩⟩,⟨⟨Z300,(R u96 Z1217 96),Z2228,Z3639⟩,⟨Z522,(R (R Z1469 u30 30) u157 157),(R (R Z2482 u111 111) u128 128),Z3959⟩,⟨(R (R u15 Z748 15) u143 143),(R u34 Z1802 34),Z2753,Z4060⟩,⟨(R u82 Z998 82),Z2039,(R (R Z3093 u59 59) u188 188),Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1063,Z2062,(R (R Z3202 u30 30) u190 190)⟩,⟨(R Z351 u79 79),Z1273,Z2268,Z3901⟩,⟨Z594,(R u63 Z1571 63),Z2594,Z4009⟩,⟨Z821,(R u109 Z1892 109),Z2871,(R Z4101 u126 126)⟩⟩,⟨⟨Z172,(R u82 Z1115 82),(R u34 Z2122 34),(R u63 Z3270 63)⟩,⟨(R u1 Z421 1),Z1355,Z2343,Z3922⟩,⟨(R u15 Z621 15),(R u34 Z1715 34),Z2652,Z4027⟩,⟨(R u82 Z906 82),Z1958,(R u123 Z2952 123),Z4119⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1180 u95 95) u119 119),(R (R Z2191 u59 59) u171 171),Z3496⟩,⟨(R Z483 u2 2),(R u96 Z1426 96),(R u63 (R u15 Z2402 15) 63),Z3943⟩,⟨(R u94 Z713 94),Z1778,(R Z2722 u181 181),Z4045⟩,⟨Z961,(R (R Z2010 u111 111) u119 119),(R u127 (R u123 Z3050 123) 127),Z4144⟩⟩,⟨⟨(R u15 Z309 15),(R u96 Z1225 96),Z2236,Z3704⟩,⟨(R u15 Z531 15),(R u94 Z1478 94),(R (R Z2486 u111 111) u128 128),Z3983⟩,⟨(R u15 Z778 15),(R u98 Z1827 98),Z2783,(R Z4064 u126 126)⟩,⟨(R u82 Z1008 82),Z2043,(R u123 Z3105 123),Z4162⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4167 u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1021,Z2051,(R u63 Z3126 63)⟩,⟨(R u15 Z320 15),Z1235,Z2250,Z3794⟩,⟨Z554,(R u96 (R u94 Z1527 94) 96),Z2513,Z3993⟩,⟨(R u15 Z786 15),(R u98 Z1838 98),(R u63 Z2811 63),Z4085⟩⟩,⟨⟨(R u65 Z115 65),Z1071,(R Z2089 u45 45),(R u63 Z3238 63)⟩,⟨Z388,(R u18 Z1290 18),(R u109 Z2309 109),Z3909⟩,⟨Z607,(R u96 (R u94 Z1646 94) 96),(R (R Z2620 u59 59) u179 179),Z4014⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1910 34),(R (R Z2906 u119 119) u128 128),Z4107⟩⟩,⟨⟨(R Z188 u66 66),Z1148,(R u98 Z2151 98),Z3325⟩,⟨(R u65 Z437 65),Z1375,(R u109 Z2359 109),Z3929⟩,⟨(R u109 Z654 109),(R u98 Z1736 98),Z2680,Z4032⟩,⟨(R u82 Z914 82),(R Z1980 u167 167),Z2965,Z4133⟩⟩,⟨⟨Z261,(R u96 Z1210 96),(R u123 Z2199 123),Z3582⟩,⟨Z498,(R u96 Z1437 96),(R Z2458 u176 176),Z3950⟩,⟨(R u15 Z725 15),Z1791,Z2736,Z4051⟩,⟨Z970,Z2020,(R u127 (R u123 Z3061 123) 127),Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1037,Z2055,(R u63 Z3139 63)⟩,⟨Z333,Z1248,Z2256,Z3854⟩,⟨(R Z563 u79 79),(R u94 Z1534 94),Z2539,Z3999⟩,⟨Z814,Z1850,(R u63 Z2820 63),Z4092⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1077 18),Z2100,(R u63 Z3245 63)⟩,⟨Z400,(R u82 Z1322 82),(R (R u109 Z2324 109) u111 111),Z3914⟩,⟨Z614,(R u34 (R u1 Z1666 1) 34),(R u123 Z2629 123),Z4018⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1936 98),(R Z2911 u128 128),Z4111⟩⟩,⟨⟨(R u1 Z205 1),(R Z1155 u151 151),(R u98 Z2158 98),Z3353⟩,⟨(R u65 Z446 65),Z1394,Z2370,Z3935⟩,⟨Z671,(R u98 Z1742 98),Z2692,Z4037⟩,⟨Z934,Z1988,Z3001,Z4137⟩⟩,⟨⟨(R Z294 u66 66),Z1214,(R Z2218 u111 111),Z3632⟩,⟨(R u15 Z517 15),Z1447,Z2474,Z3956⟩,⟨(R (R u15 Z745 15) u143 143),Z1799,(R Z2749 u119 119),Z4056⟩,⟨(R u18 Z981 18),Z2027,Z3071,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1051,Z2059,(R (R Z3199 u30 30) u190 190)⟩,⟨(R Z347 u79 79),Z1264,Z2265,Z3896⟩,⟨(R Z588 u140 140),(R u63 Z1566 63),(R u98 (R u82 Z2583 82) 98),Z4006⟩,⟨Z818,Z1881,(R u63 Z2826 63),Z4097⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1109 82),Z2114,(R u63 Z3266 63)⟩,⟨Z405,(R u94 (R u82 Z1332 82) 94),Z2329,Z3918⟩,⟨Z618,(R u98 (R u65 Z1692 65) 98),(R u123 Z2640 123),Z4023⟩,⟨(R u82 Z901 82),(R u98 Z1944 98),(R (R Z2935 u59 59) u185 185),Z4116⟩⟩,⟨⟨(R u65 Z221 65),(R Z1176 u95 95),Z2170,Z3488⟩,⟨(R u65 Z452 65),(R Z1420 u32 32),(R u63 (R u15 Z2392 15) 63),(R Z3939 u126 126)⟩,⟨(R u94 Z700 94),Z1763,Z2699,Z4042⟩,⟨Z949,(R Z2006 u111 111),(R Z3017 u126 126),Z4141⟩⟩,⟨⟨(R u15 Z302 15),Z1218,Z2229,Z3641⟩,⟨(R u15 Z524 15),(R (R Z1470 u30 30) u157 157),(R Z2483 u111 111),(R Z3960 u126 126)⟩,⟨(R (R u15 Z749 15) u143 143),(R u34 Z1810 34),Z2755,Z4061⟩,⟨(R u82 Z999 82),Z2040,(R (R Z3094 u59 59) u188 188),Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1064,Z2063,(R u63 Z3232 63)⟩,⟨Z353,Z1280,Z2269,Z3902⟩,⟨Z595,(R u63 (R u15 Z1572 15) 63),Z2613,Z4010⟩,⟨(R u96 Z822 96),(R u109 Z1893 109),Z2897,(R Z4102 u126 126)⟩⟩,⟨⟨Z175,(R u94 (R u82 Z1119 82) 94),(R u34 Z2125 34),(R u63 Z3272 63)⟩,⟨(R u1 Z423 1),(R (R Z1363 u59 59) u155 155),Z2344,Z3923⟩,⟨(R u15 Z630 15),(R u34 (R Z1729 u2 2) 34),Z2670,Z4028⟩,⟨(R u82 Z907 82),Z1964,(R u123 Z2953 123),Z4120⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1181 u95 95) u119 119),(R (R Z2193 u59 59) u171 171),Z3505⟩,⟨(R Z484 u2 2),(R u96 Z1427 96),Z2435,Z3944⟩,⟨(R u94 Z714 94),Z1779,(R Z2724 u181 181),Z4046⟩,⟨Z962,Z2011,(R u127 (R u123 Z3051 123) 127),Z4145⟩⟩,⟨⟨Z310,(R u96 Z1226 96),Z2239,Z3706⟩,⟨Z541,(R u94 Z1479 94),(R Z2487 u128 128),Z3984⟩,⟨(R u15 Z779 15),(R u98 Z1828 98),Z2789,Z4079⟩,⟨(R u82 Z1009 82),Z2044,(R u123 Z3106 123),Z4163⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1023,Z2052,(R u63 Z3128 63)⟩,⟨Z329,Z1236,Z2253,Z3799⟩,⟨(R Z559 u79 79),(R u96 (R u94 Z1528 94) 96),Z2525,Z3994⟩,⟨Z788,(R u98 Z1839 98),(R u63 Z2814 63),Z4086⟩⟩,⟨⟨(R u65 Z116 65),Z1072,(R u109 Z2091 109),(R u63 Z3239 63)⟩,⟨Z389,(R u18 Z1303 18),(R u109 Z2311 109),Z3911⟩,⟨Z611,(R u96 Z1649 96),Z2623,(R Z4015 u126 126)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1916 34),(R (R Z2907 u119 119) u128 128),Z4108⟩⟩,⟨⟨(R Z189 u66 66),(R Z1151 u151 151),(R u98 Z2152 98),Z3327⟩,⟨(R u65 Z440 65),(R u123 Z1376 123),(R u109 Z2362 109),Z3931⟩,⟨(R u109 Z663 109),(R u98 Z1737 98),Z2683,(R Z4033 u126 126)⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1982 u167 167),Z2966,Z4134⟩⟩,⟨⟨(R Z272 u2 2),Z1211,(R u123 Z2204 123),Z3585⟩,⟨(R Z506 u66 66),(R u96 Z1438 96),(R Z2459 u176 176),Z3952⟩,⟨(R u15 Z726 15),Z1794,Z2745,Z4052⟩,⟨(R u18 Z972 18),Z2021,(R u127 (R u123 Z3062 123) 127),(R Z4152 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1038,Z2056,Z3183⟩,⟨Z336,Z1251,Z2258,Z3866⟩,⟨(R Z564 u79 79),(R u96 (R u94 Z1538 94) 96),(R u34 (R u18 Z2551 18) 34),Z4000⟩,⟨(R u96 Z815 96),Z1852,(R u63 Z2821 63),Z4093⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1103 82),(R u109 Z2102 109),(R u63 Z3246 63)⟩,⟨Z401,(R u94 (R u82 Z1325 82) 94),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3915⟩,⟨Z615,(R u34 (R u1 Z1668 1) 34),Z2630,Z4020⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1937 98),Z2912,Z4112⟩⟩,⟨⟨(R u1 Z207 1),Z1158,(R u98 Z2160 98),Z3375⟩,⟨(R u65 Z447 65),Z1398,(R Z2381 u126 126),Z3936⟩,⟨Z680,(R u98 (R Z1745 u66 66) 98),Z2695,Z4038⟩,⟨Z935,Z1991,Z3007,Z4138⟩⟩,⟨⟨(R Z296 u66 66),Z1215,Z2223,Z3633⟩,⟨(R u15 Z518 15),Z1464,Z2476,Z3957⟩,⟨(R (R u15 Z746 15) u143 143),(R u34 Z1800 34),(R (R Z2750 u119 119) u125 125),Z4058⟩,⟨(R u18 Z985 18),Z2029,Z3087,Z4156⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1053,Z2060,(R (R Z3200 u30 30) u190 190)⟩,⟨(R Z348 u79 79),Z1267,Z2266,Z3899⟩,⟨Z592,(R u63 Z1568 63),(R u98 (R u82 Z2586 82) 98),Z4007⟩,⟨(R u96 Z819 96),(R u109 Z1886 109),Z2859,Z4098⟩⟩,⟨⟨(R u65 Z130 65),(R u94 (R u82 Z1113 82) 94),Z2117,(R u63 Z3267 63)⟩,⟨(R u1 Z417 1),Z1341,Z2341,Z3920⟩,⟨(R u15 Z619 15),(R u98 (R u65 Z1694 65) 98),(R Z2643 u119 119),Z4025⟩,⟨(R u82 Z902 82),(R u98 Z1948 98),(R (R Z2938 u59 59) u185 185),Z4117⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1177 u95 95) u119 119),Z2172,Z3489⟩,⟨Z455,(R u96 Z1421 96),(R u63 Z2399 63),Z3941⟩,⟨(R u94 Z703 94),Z1766,Z2700,Z4043⟩,⟨Z950,(R (R Z2008 u111 111) u119 119),(R u127 (R u123 Z3045 123) 127),Z4142⟩⟩,⟨⟨(R u15 Z305 15),(R u96 Z1222 96),Z2230,Z3670⟩,⟨Z528,(R (R Z1471 u30 30) u157 157),(R (R Z2484 u111 111) u128 128),Z3981⟩,⟨(R (R u15 Z750 15) u143 143),(R u34 Z1814 34),Z2773,Z4062⟩,⟨(R u82 Z1000 82),Z2041,(R (R Z3096 u59 59) u188 188),Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1065,Z2064,(R u63 Z3234 63)⟩,⟨(R Z377 u136 136),Z1283,Z2270,Z3905⟩,⟨Z596,(R u63 (R u15 Z1573 15) 63),(R (R Z2615 u59 59) u179 179),Z4011⟩,⟨(R u96 Z823 96),Z1894,Z2898,Z4103⟩⟩,⟨⟨Z184,(R u94 (R u82 Z1120 82) 94),(R u34 Z2128 34),Z3317⟩,⟨(R u1 Z424 1),(R (R Z1364 u59 59) u155 155),Z2345,Z3924⟩,⟨(R u15 Z632 15),(R u98 Z1730 98),Z2673,Z4029⟩,⟨(R u82 Z909 82),Z1965,(R u123 Z2954 123),Z4121⟩⟩,⟨⟨(R u65 Z238 65),Z1182,(R (R Z2195 u59 59) u171 171),Z3524⟩,⟨Z486,(R u96 Z1432 96),Z2446,Z3945⟩,⟨(R u94 Z716 94),Z1780,(R Z2726 u181 181),Z4047⟩,⟨Z964,Z2013,(R u127 (R u123 Z3055 123) 127),Z4146⟩⟩,⟨⟨(R u15 Z314 15),Z1227,Z2240,Z3756⟩,⟨Z542,(R u94 Z1481 94),Z2488,Z3985⟩,⟨(R u15 Z781 15),(R u98 Z1829 98),(R Z2804 u126 126),Z4080⟩,⟨(R u82 Z1010 82),Z2045,(R u123 Z3107 123),(R Z4164 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1025,Z2053,(R u63 Z3135 63)⟩,⟨Z330,Z1239,Z2254,Z3800⟩,⟨(R Z560 u79 79),(R u96 (R u94 Z1529 94) 96),Z2537,Z3995⟩,⟨Z790,(R u98 Z1840 98),(R u63 Z2815 63),Z4090⟩⟩,⟨⟨(R u65 Z117 65),Z1074,(R u109 Z2096 109),(R u63 Z3240 63)⟩,⟨Z393,(R (R Z1311 u30 30) u154 154),(R u109 Z2320 109),Z3912⟩,⟨Z612,(R (R u96 (R Z1657 u95 95) 96) u128 128),Z2624,(R Z4016 u126 126)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1922 34),(R (R Z2909 u119 119) u128 128),Z4109⟩⟩,⟨⟨(R Z190 u66 66),(R Z1153 u151 151),(R u98 Z2154 98),Z3328⟩,⟨(R u65 Z441 65),(R u123 Z1387 123),(R u109 Z2364 109),Z3933⟩,⟨(R u109 Z664 109),(R u98 Z1739 98),Z2690,Z4034⟩,⟨Z917,(R Z1983 u167 167),Z2977,Z4135⟩⟩,⟨⟨Z282,Z1212,(R u123 Z2210 123),Z3586⟩,⟨(R Z510 u66 66),(R u96 Z1439 96),(R Z2460 u176 176),Z3954⟩,⟨(R u15 Z729 15),Z1795,(R (R Z2747 u119 119) u125 125),Z4053⟩,⟨(R u18 Z973 18),Z2025,(R u127 (R u123 Z3063 123) 127),Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1039,Z2057,Z3188⟩,⟨Z342,Z1256,Z2261,Z3868⟩,⟨Z565,(R u96 (R u94 Z1540 94) 96),(R u34 (R u18 Z2557 18) 34),Z4004⟩,⟨Z816,(R Z1874 u45 45),(R u63 Z2823 63),Z4094⟩⟩,⟨⟨(R u65 Z127 65),(R u94 (R u82 Z1107 82) 94),(R u109 Z2103 109),(R (R u63 (R Z3247 u59 59) 63) u191 191)⟩,⟨Z403,(R u82 Z1328 82),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3916⟩,⟨Z616,(R u34 (R u1 Z1669 1) 34),(R u123 Z2634 123),Z4021⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1942 98),(R (R Z2933 u59 59) u185 185),(R Z4113 u126 126)⟩⟩,⟨⟨(R u1 Z211 1),Z1161,(R u98 Z2161 98),Z3412⟩,⟨(R u65 Z449 65),Z1403,(R u63 Z2388 63),Z3937⟩,⟨(R (R Z697 u30 30) u142 142),Z1746,Z2696,Z4039⟩,⟨Z940,Z1997,(R Z3013 u126 126),Z4139⟩⟩,⟨⟨(R Z298 u66 66),(R u96 Z1216 96),Z2224,Z3637⟩,⟨(R u15 Z519 15),Z1466,Z2479,Z3958⟩,⟨(R (R u15 Z747 15) u143 143),(R u34 Z1801 34),(R (R Z2752 u119 119) u125 125),Z4059⟩,⟨(R u82 Z997 82),Z2031,(R (R Z3092 u59 59) u188 188),(R Z4157 u126 126)⟩⟩⟩,⟨⟨⟨Z88,Z1058,Z2061,(R (R Z3201 u30 30) u190 190)⟩,⟨(R Z350 u79 79),Z1268,Z2267,Z3900⟩,⟨Z593,(R u63 (R u15 Z1569 15) 63),(R u98 (R u82 Z2587 82) 98),Z4008⟩,⟨(R u96 Z820 96),(R u109 Z1887 109),Z2862,Z4100⟩⟩,⟨⟨(R Z165 u2 2),(R u82 Z1114 82),(R u34 Z2119 34),(R u63 Z3269 63)⟩,⟨(R u1 Z420 1),Z1349,Z2342,Z3921⟩,⟨(R u15 Z620 15),(R u98 (R u65 Z1695 65) 98),Z2647,Z4026⟩,⟨(R u82 Z903 82),Z1955,(R u123 Z2941 123),Z4118⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1179 u95 95) u119 119),Z2179,Z3495⟩,⟨Z459,(R u96 Z1425 96),(R u63 (R u15 Z2401 15) 63),Z3942⟩,⟨(R u94 Z709 94),Z1777,(R Z2721 u181 181),Z4044⟩,⟨Z960,(R (R Z2009 u111 111) u119 119),(R u127 (R u123 Z3049 123) 127),Z4143⟩⟩,⟨⟨(R u15 Z308 15),(R u96 Z1223 96),Z2233,Z3697⟩,⟨(R u15 Z529 15),(R Z1473 u157 157),(R (R Z2485 u111 111) u128 128),Z3982⟩,⟨Z777,(R u98 Z1826 98),Z2782,Z4063⟩,⟨(R u82 Z1007 82),Z2042,(R u123 Z3099 123),(R Z4161 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1069,Z2067,(R u63 Z3235 63)⟩,⟨(R Z378 u136 136),Z1285,Z2273,Z3906⟩,⟨Z599,(R u96 (R u94 Z1643 94) 96),(R (R Z2616 u59 59) u179 179),Z4012⟩,⟨(R Z825 u79 79),(R u109 Z1898 109),Z2901,Z4105⟩⟩,⟨⟨Z185,Z1129,(R u98 Z2145 98),Z3318⟩,⟨(R u1 Z426 1),(R (R Z1366 u59 59) u155 155),(R u109 Z2356 109),Z3927⟩,⟨(R u109 Z651 109),(R u98 Z1731 98),Z2678,Z4030⟩,⟨(R u82 Z910 82),Z1977,Z2958,Z4122⟩⟩,⟨⟨(R u65 Z239 65),Z1188,(R (R Z2196 u59 59) u171 171),Z3559⟩,⟨Z491,(R u96 Z1433 96),Z2448,Z3948⟩,⟨(R u94 Z717 94),Z1789,Z2732,Z4048⟩,⟨Z967,Z2016,(R u127 (R u123 Z3056 123) 127),Z4147⟩⟩,⟨⟨(R u15 Z317 15),(R u96 Z1228 96),Z2242,Z3771⟩,⟨Z546,Z1490,Z2499,Z3986⟩,⟨(R u15 Z782 15),(R u98 Z1836 98),(R Z2805 u126 126),Z4081⟩,⟨(R u82 Z1011 82),Z2046,(R Z3123 u128 128),Z4165⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2514488 : Store4 := (node (node (node (node (node (lf 90119) (lf 12685058197) (lf 15906472108) (lf 90119)) (node (lf 12013723795) (lf 106115557073053) (lf 3424537) (lf 12013723795)) (node (lf 12953313437) (lf 1504253957890457670) (lf 3309929) (lf 12953313437)) (node (lf 15906250925) (lf 5973286937) (lf 131951999451166) (lf 15906250925))) (node (node (lf 22541666230281) (lf 101167352037526) (lf 203417436569682) (lf 22541666230281)) (node (lf 30238247673863) (lf 12027664488512367419398) (lf 3408175) (lf 30238247673863)) (node (lf 1368103) (lf 132505178595473) (lf 3187075) (lf 1368103)) (node (lf 35737416622121) (lf 778271) (lf 131954281152576) (lf 35737416622121))) (node (node (lf 11745239179) (lf 136901614297269) (lf 66527500640313) (lf 11745239179)) (node (lf 118208171532423) (lf 5973286921) (lf 3473729) (lf 118208171532423)) (node (lf 1035927981531652230) (lf 6241853525) (lf 100065222246416) (lf 1035927981531652230)) (node (lf 106114751783057) (lf 127558852591782) (lf 136355548954736) (lf 106114751783057))) (node (node (lf 927828394321723526) (lf 1548467) (lf 208914994659388) (lf 927828394321723526)) (node (lf 10671595675) (lf 6241787981) (lf 3424599) (lf 10671595675)) (node (lf 1342097980676988938) (lf 119311441748167) (lf 131951596797976) (lf 1342097980676988938)) (node (lf 100617462112403) (lf 136904835915945) (lf 100617462112403) (lf 100617462112403)))) (node (node (node (lf 1204363) (lf 1499191) (lf 1657386792527921200) (lf 1204363)) (node (lf 7748434236364146507923) (lf 175926223011888) (lf 3359007) (lf 7748434236364146507923)) (node (lf 10537345169) (lf 5436465229) (lf 3285391) (lf 10537345169)) (node (lf 26941189349415) (lf 136903762043033) (lf 131953073193006) (lf 26941189349415))) (node (node (lf 2885902347) (lf 66524279136309) (lf 2007157) (lf 2885902347)) (node (lf 47830836371463) (lf 127008023060679) (lf 3522863) (lf 47830836371463)) (node (lf 56628540203047) (lf 1728595) (lf 3416479) (lf 56628540203047)) (node (lf 62125695688721) (lf 193520355475544) (lf 126457662455886) (lf 62125695688721))) (node (node (lf 13892722823) (lf 136901614297257) (lf 1693419987324829752) (lf 13892722823)) (node (lf 7896026205551489900690) (lf 14564335817) (lf 3178821) (lf 7896026205551489900690)) (node (lf 7046832169) (lf 16443416787) (lf 1179664) (lf 7046832169)) (node (lf 132504104607917) (lf 62129454243913) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 1187977) (lf 1400987) (lf 3187075) (lf 1187977)) (node (lf 10671579275) (lf 15906480331) (lf 3408225) (lf 10671579275)) (node (lf 95669055742090) (lf 118761685926038) (lf 113260167282716) (lf 95669055742090)) (node (lf 1482805) (lf 1117020816129196200) (lf 1482805) (lf 1482805)))) (node (node (node (lf 4764917767) (lf 1396146674501828646) (lf 132507057856689) (lf 4764917767)) (node (lf 117110136283283) (lf 106115490054320) (lf 3178789) (lf 117110136283283)) (node (lf 86871888822416) (lf 62127843434513) (lf 3506545) (lf 86871888822416)) (node (lf 166029410254886) (lf 761941) (lf 1490998) (lf 166029410254886))) (node (node (lf 1269899) (lf 66524279136297) (lf 958517) (lf 1269899)) (node (lf 118207768879251) (lf 963883583378350214) (lf 3326259) (lf 118207768879251)) (node (lf 127005338443943) (lf 118211795902611) (lf 3441023) (lf 127005338443943)) (node (lf 62126769446953) (lf 1892455) (lf 126458199326806) (lf 62126769446953))) (node (node (lf 11745353867) (lf 136901614280857) (lf 136905574121656) (lf 11745353867)) (node (lf 10330573028832560988168) (lf 15638012041) (lf 3359055) (lf 10330573028832560988168)) (node (lf 15637749927) (lf 16443416725) (lf 85772107743256) (lf 15637749927)) (node (lf 132504104607889) (lf 66528037642281) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 1812127763) (lf 4362575917) (lf 3326211) (lf 1812127763)) (node (lf 8117414155484147122316) (lf 14027432077) (lf 3514795) (lf 8117414155484147122316)) (node (lf 7315234859) (lf 5973401685) (lf 131951865233436) (lf 7315234859)) (node (lf 3825639445) (lf 199018853187658) (lf 3825639445) (lf 3825639445)))) (node (node (node (lf 1630343) (lf 101717107957927) (lf 132506990543024) (lf 1630343)) (node (lf 17044108140563) (lf 1745101) (lf 3162407) (lf 17044108140563)) (node (lf 1417385) (lf 5436416017) (lf 3252619) (lf 1417385)) (node (lf 11745452199) (lf 14832795804) (lf 113262583201856) (lf 11745452199))) (node (node (lf 112711552868493) (lf 66524816023577) (lf 16443408564) (lf 112711552868493)) (node (lf 100615985488019) (lf 7047028807) (lf 3211577) (lf 100615985488019)) (node (lf 127005338427527) (lf 14363025554) (lf 83572547584016) (lf 127005338427527)) (node (lf 132503030849709) (lf 1612345298024710182) (lf 1966192) (lf 132503030849709))) (node (node (lf 13892837511) (lf 7084382990303170461848) (lf 7852630077) (lf 13892837511)) (node (lf 7969822186296669536392) (lf 13826089098) (lf 3277139) (lf 7969822186296669536392)) (node (lf 15637749897) (lf 12617996333166656897094) (lf 113259898847256) (lf 15637749897)) (node (lf 3691421747) (lf 136905372803303) (lf 3691421747) (lf 3691421747))) (node (node (lf 5570453523) (lf 12953559197) (lf 3514795) (lf 5570453523)) (node (lf 1302683) (lf 1695823) (lf 3457383) (lf 1302683)) (node (lf 11879686315) (lf 66526426882073) (lf 113260301500446) (lf 11879686315)) (node (lf 16443154611) (lf 925805) (lf 16443154611) (lf 16443154611))))) (node (node (node (node (lf 141838208024582) (lf 16443220149) (lf 1974385) (lf 141838208024582)) (node (lf 14161207443) (lf 1581121) (lf 3244315) (lf 14161207443)) (node (lf 10671562897) (lf 14027448519) (lf 3342697) (lf 10671562897)) (node (lf 15906349229) (lf 8120901657) (lf 136350046027806) (lf 15906349229))) (node (node (lf 900812294115631238) (lf 100617260679318) (lf 203417436569650) (lf 900812294115631238)) (node (lf 47832447000599) (lf 12027736546106405347334) (lf 3440943) (lf 47832447000599)) (node (lf 30239724216359) (lf 132505178579089) (lf 3219847) (lf 30239724216359)) (node (lf 62125695688745) (lf 6376054863) (lf 136352327729216) (lf 62125695688745))) (node (node (lf 13892722827) (lf 106115288719529) (lf 1693419988130267224) (lf 13892722827)) (node (lf 118209782210711) (lf 14027399367) (lf 3506497) (lf 118209782210711)) (node (lf 3825541159) (lf 5973385237) (lf 105562780467216) (lf 3825541159)) (node (lf 132504104607919) (lf 15503769766) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 927837190414745734) (lf 1548459) (lf 208914457788476) (lf 927837190414745734)) (node (lf 10537361555) (lf 5436448781) (lf 3490135) (lf 10537361555)) (node (lf 11745468587) (lf 119311441748119) (lf 136349643374616) (lf 11745468587)) (node (lf 12148170899) (lf 136905372803273) (lf 12148170899) (lf 12148170899)))) (node (node (node (lf 9799024774) (lf 31339772796951) (lf 1657386792527724592) (lf 9799024774)) (node (lf 99516071190675) (lf 175926222979120) (lf 3440927) (lf 99516071190675)) (node (lf 12953297049) (lf 5436465225) (lf 3375473) (lf 12953297049)) (node (lf 1360113478899417126) (lf 977398781112287384) (lf 105565330604086) (lf 1360113478899417126))) (node (node (lf 5033385995) (lf 35737953558569) (lf 991349) (lf 5033385995)) (node (lf 47832447049751) (lf 127008023109831) (lf 3162419) (lf 47832447049751)) (node (lf 56628003266567) (lf 5839167571) (lf 3359103) (lf 56628003266567)) (node (lf 35737416605713) (lf 193520355475536) (lf 131955220676686) (lf 35737416605713))) (node (node (lf 11745353873) (lf 136901614297241) (lf 136905641238745) (lf 11745353873)) (node (lf 7896026205551489900678) (lf 15638077641) (lf 3293509) (lf 7896026205551489900678)) (node (lf 7046897705) (lf 14832836821) (lf 126453501706256) (lf 7046897705)) (node (lf 132503030833297) (lf 62129454243881) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 1450129) (lf 103366039781530) (lf 3227907) (lf 1450129)) (node (lf 51131384569883) (lf 13758980237) (lf 3440993) (lf 51131384569883)) (node (lf 1417261) (lf 118761685827734) (lf 117658213859356) (lf 1417261)) (node (lf 3825639475) (lf 1117024664621220008) (lf 3825639475) (lf 3825639475)))) (node (node (node (lf 4765048839) (lf 1396146674501828630) (lf 132506789224625) (lf 4765048839)) (node (lf 117110136348821) (lf 178126521466952) (lf 3195173) (lf 117110136348821)) (node (lf 105563720712336) (lf 7583965261) (lf 3539313) (lf 105563720712336)) (node (lf 97318524510375) (lf 761933) (lf 126456051843126) (lf 97318524510375))) (node (node (lf 1400971) (lf 66524279136281) (lf 136905641074869) (lf 1400971)) (node (lf 118208171548823) (lf 1035941177416278150) (lf 3424567) (lf 118208171548823)) (node (lf 127005875314855) (lf 14363033811) (lf 3473791) (lf 127005875314855)) (node (lf 62126769446929) (lf 57731273252903) (lf 131955757547606) (lf 62126769446929))) (node (node (lf 13892837515) (lf 136902151184553) (lf 136905573990584) (lf 13892837515)) (node (lf 14563877015) (lf 8560262142083443769480) (lf 3457359) (lf 14563877015)) (node (lf 12416589993) (lf 9003002018649834406036) (lf 86871619387416) (lf 12416589993)) (node (lf 7084346957107568115856) (lf 13282160193960348811304) (lf 7084346957107568115856) (lf 7084346957107568115856))) (node (node (lf 3422740499) (lf 4362575901) (lf 3350935) (lf 3422740499)) (node (lf 1288081172555055126) (lf 15906611405) (lf 3539297) (lf 1288081172555055126)) (node (lf 4094042157) (lf 5973401673) (lf 136349911810076) (lf 4094042157)) (node (lf 12416622771) (lf 199018853187626) (lf 12416622771) (lf 12416622771)))) (node (node (node (lf 11208417415) (lf 101717107859607) (lf 132506722107568) (lf 11208417415)) (node (lf 17044108140551) (lf 14228750536) (lf 3162411) (lf 17044108140551)) (node (lf 1482921) (lf 7583965201) (lf 3375481) (lf 1482921)) (node (lf 96768768688294) (lf 14832730268) (lf 117660629778496) (lf 96768768688294))) (node (node (lf 112711552966797) (lf 66524279021593) (lf 2039929) (lf 112711552966797)) (node (lf 118208171532435) (lf 5973352521) (lf 3350935) (lf 118208171532435)) (node (lf 819750800968704134) (lf 5973385299) (lf 85771570872336) (lf 819750800968704134)) (node (lf 106114751783081) (lf 128108608413863) (lf 2031736) (lf 106114751783081))) (node (node (lf 13892968583) (lf 9150449853405433594024) (lf 7315628093) (lf 13892968583)) (node (lf 1269787) (lf 1679437) (lf 3293523) (lf 1269787)) (node (lf 1400875) (lf 12617996333166656897046) (lf 117657945423896) (lf 1400875)) (node (lf 3691405331) (lf 132506789404873) (lf 3691405331) (lf 3691405331))) (node (node (lf 12013707411) (lf 12685058205) (lf 3547567) (lf 12013707411)) (node (lf 1302679) (lf 12322848423588720623686) (lf 3539303) (lf 1302679)) (node (lf 15906218155) (lf 8120901717) (lf 117658348077086) (lf 15906218155)) (node (lf 12685090997) (lf 132507057627309) (lf 12685090997) (lf 12685090997))))) (node (node (node (node (lf 1138823) (lf 16443154581) (lf 62129454063665) (lf 1138823)) (node (lf 14161240211) (lf 35738222010417) (lf 3293467) (lf 14161240211)) (node (lf 12953313433) (lf 114363102478534) (lf 3391851) (lf 12953313433)) (node (lf 8707709976289488486540) (lf 136903762043093) (lf 105564793733166) (lf 8707709976289488486540))) (node (node (lf 1138699) (lf 1515577) (lf 203417436438578) (lf 1138699)) (node (lf 30238650327059) (lf 118211393167559) (lf 3457327) (lf 30238650327059)) (node (lf 56628003282983) (lf 941365585509941392) (lf 3375485) (lf 56628003282983)) (node (lf 35737416622097) (lf 6376054815) (lf 117661569302606) (lf 35737416622097))) (node (node (lf 10671497351) (lf 106115288719513) (lf 1693419988130267192) (lf 10671497351)) (node (lf 118209782145159) (lf 14564270279) (lf 3522881) (lf 118209782145159)) (node (lf 7046766631) (lf 14564368595) (lf 113259361976336) (lf 7046766631)) (node (lf 132503030849681) (lf 1908841) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 1225023082331250700) (lf 1466539) (lf 3129438) (lf 1225023082331250700)) (node (lf 10537361547) (lf 7315628109) (lf 3318163) (lf 10537361547)) (node (lf 11611234443) (lf 119311441649815) (lf 100066027552796) (lf 11611234443)) (node (lf 12282388627) (lf 136905372803241) (lf 12282388627) (lf 12282388627)))) (node (node (node (lf 2617319431) (lf 31339772698647) (lf 1657386792259289136) (lf 2617319431)) (node (lf 117108257235091) (lf 12953559225) (lf 3490079) (lf 117108257235091)) (node (lf 12953297041) (lf 7583965263) (lf 3457393) (lf 12953297041)) (node (lf 166029477404714) (lf 1117012018828214424) (lf 113261912113206) (lf 166029477404714))) (node (node (lf 5033517067) (lf 35737953558553) (lf 8121131061) (lf 5033517067)) (node (lf 87421443301523) (lf 118211393151111) (lf 3277107) (lf 87421443301523)) (node (lf 10847144912192706764806) (lf 5839151123) (lf 3383707) (lf 10847144912192706764806)) (node (lf 62126769446957) (lf 193520355442768) (lf 136353267253326) (lf 62126769446957))) (node (node (lf 13892837521) (lf 106115288703129) (lf 136904835801273) (lf 13892837521)) (node (lf 7896026205551422750854) (lf 14027399305) (lf 3342661) (lf 7896026205551422750854)) (node (lf 11879653543) (lf 16443449557) (lf 131951059927056) (lf 11879653543)) (node (lf 106114751733905) (lf 66527500755017) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 1712273) (lf 1548349) (lf 3260675) (lf 1712273)) (node (lf 10478164998020038606868) (lf 14832771277) (lf 3473761) (lf 10478164998020038606868)) (node (lf 3288703019) (lf 118211594469526) (lf 1277980) (lf 3288703019)) (node (lf 4094074931) (lf 7315677227) (lf 4094074931) (lf 4094074931)))) (node (node (node (lf 1237127) (lf 1396146674501730326) (lf 132506990739664) (lf 1237127)) (node (lf 954862087250813074) (lf 1679561) (lf 3309861) (lf 954862087250813074)) (node (lf 105563586494608) (lf 5436448785) (lf 3391859) (lf 105563586494608)) (node (lf 11879702699) (lf 761885) (lf 131953610063926) (lf 11879702699))) (node (node (lf 1663115) (lf 66524816023605) (lf 16645005524) (lf 1663115)) (node (lf 118207768879239) (lf 1035945575462789254) (lf 3473719) (lf 118207768879239)) (node (lf 100617059360903) (lf 117661972979858) (lf 3506559) (lf 100617059360903)) (node (lf 106114751783085) (lf 1612345848116297798) (lf 136353804124246) (lf 106114751783085))) (node (node (lf 13892968587) (lf 136902151184537) (lf 1121530463204868280) (lf 13892968587)) (node (lf 12416393353) (lf 5302214667) (lf 3490127) (lf 12416393353)) (node (lf 15637815465) (lf 1761367) (lf 100065759117336) (lf 15637815465)) (node (lf 8855234388183685070992) (lf 13282196222757367775272) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 5570224147) (lf 12953559221) (lf 3449251) (lf 5570224147)) (node (lf 157236471259162) (lf 15906480269) (lf 3408231) (lf 157236471259162)) (node (lf 3288702989) (lf 8120901719) (lf 100066161770526) (lf 3288702989)) (node (lf 12685058227) (lf 199018181902378) (lf 12685058227) (lf 12685058227)))) (node (node (node (lf 13355901063) (lf 101167352135846) (lf 1085497268139327664) (lf 13355901063)) (node (lf 30238650343447) (lf 1630279) (lf 3244331) (lf 30238650343447)) (node (lf 1482925) (lf 132505178595533) (lf 3424633) (lf 1482925)) (node (lf 1450033) (lf 778327) (lf 1572928) (lf 1450033))) (node (node (lf 918828891648401546) (lf 94300641405253634983526424) (lf 66528306077753) (lf 918828891648401546)) (node (lf 118209782145171) (lf 7047094345) (lf 3375425) (lf 118209782145171)) (node (lf 1035923583082487942) (lf 6241820755) (lf 86871082516496) (lf 1035923583082487942)) (node (lf 97318524493969) (lf 15571148998) (lf 131956831289446) (lf 97318524493969))) (node (node (lf 13892968607) (lf 9150418326558640242840) (lf 208914994790492) (lf 13892968607)) (node (lf 17044376608779) (lf 5436448843) (lf 3342675) (lf 17044376608779)) (node (lf 3154485291) (lf 12617996333166656798742) (lf 1245208) (lf 3154485291)) (node (lf 1378131176279400466) (lf 132506789404841) (lf 1378131176279400466) (lf 1378131176279400466))) (node (node (lf 14161191059) (lf 12684992669) (lf 3383707) (lf 14161191059)) (node (lf 10671595673) (lf 1504253957957607498) (lf 3178857) (lf 10671595673)) (node (lf 12685025453) (lf 5973385241) (lf 1294366) (lf 12685025453)) (node (lf 12416622741) (lf 16108069068) (lf 12416622741) (lf 12416622741))))) (node (node (node (node (lf 1204359) (lf 9002857885867424759956) (lf 1657386792527921232) (lf 1204359)) (node (lf 14161436819) (lf 175926223011896) (lf 3490077) (lf 14161436819)) (node (lf 12953313425) (lf 1712209) (lf 3457387) (lf 12953313425)) (node (lf 1433647) (lf 136903762043081) (lf 1425454) (lf 1433647))) (node (node (lf 2885787659) (lf 35737953558581) (lf 203416228479026) (lf 2885787659)) (node (lf 30238650327047) (lf 127007486189767) (lf 3506479) (lf 30238650327047)) (node (lf 56628540153895) (lf 1080978823225868432) (lf 3391869) (lf 56628540153895)) (node (lf 62126769446959) (lf 6375989279) (lf 1687630) (lf 62126769446959))) (node (node (lf 11745239175) (lf 136902151184567) (lf 1693419988130136120) (lf 11745239175)) (node (lf 7895918115861830975622) (lf 15638012103) (lf 3547567) (lf 7895918115861830975622)) (node (lf 3825606697) (lf 14832804051) (lf 117657408552976) (lf 3825606697)) (node (lf 106114751766673) (lf 66528037642343) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 1225023082331250696) (lf 1466523) (lf 3162371) (lf 1225023082331250696)) (node (lf 10671579283) (lf 14832738507) (lf 3375457) (lf 10671579283)) (node (lf 11745452171) (lf 118761685926086) (lf 105563585773596) (lf 11745452171)) (node (lf 100067639189650) (lf 1080992019110232232) (lf 100067639189650) (lf 100067639189650)))) (node (node (node (lf 2617434119) (lf 30239992635415) (lf 132507057856721) (lf 2617434119)) (node (lf 99516339626131) (lf 12953526449) (lf 3522847) (lf 99516339626131)) (node (lf 12953264273) (lf 5436465169) (lf 3482023) (lf 12953264273)) (node (lf 166029477404710) (lf 1810525) (lf 117659958689846) (lf 166029477404710))) (node (node (lf 1155211) (lf 66524816023607) (lf 958549) (lf 1155211)) (node (lf 100615582834835) (lf 127008023044231) (lf 3309875) (lf 100615582834835)) (node (lf 100617059377319) (lf 1522263958689046546) (lf 3408255) (lf 100617059377319)) (node (lf 35737416572945) (lf 843875) (lf 1753174) (lf 35737416572945))) (node (node (lf 13892968593) (lf 136902151184565) (lf 136905574121688) (lf 13892968593)) (node (lf 1253401) (lf 15638143177) (lf 3162439) (lf 1253401)) (node (lf 12416524455) (lf 16443482325) (lf 136349106503696) (lf 12416524455)) (node (lf 132504104607913) (lf 66527500754985) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 1204243) (lf 4362575925) (lf 3293443) (lf 1204243)) (node (lf 10478164998020038606860) (lf 15906513101) (lf 3490145) (lf 10478164998020038606860)) (node (lf 4094009387) (lf 1777753) (lf 126454307012636) (lf 4094009387)) (node (lf 4094107701) (lf 6644391979) (lf 4094107701) (lf 4094107701)))) (node (node (node (lf 1368199) (lf 1396146124410372118) (lf 132506990739632) (lf 1368199)) (node (lf 1237015) (lf 1745097) (lf 3326245) (lf 1237015)) (node (lf 160532187676712) (lf 7583965257) (lf 3424627) (lf 160532187676712)) (node (lf 11879702695) (lf 14832795852) (lf 136351656640566) (lf 11879702695))) (node (node (lf 112710479093899) (lf 66524816023593) (lf 16645005492) (lf 112710479093899)) (node (lf 118209782161559) (lf 5973286983) (lf 3522871) (lf 118209782161559)) (node (lf 127005875364007) (lf 14228807826) (lf 3539327) (lf 127005875364007)) (node (lf 97318524526737) (lf 1612345848116297766) (lf 1884262) (lf 97318524526737))) (node (node (lf 11745353863) (lf 136901614182553) (lf 136904768684216) (lf 11745353863)) (node (lf 14564139161) (lf 13691871370) (lf 3162451) (lf 14564139161)) (node (lf 15637881001) (lf 48934106488855) (lf 105563317338136) (lf 15637881001)) (node (lf 1466419) (lf 13282196226605859799080) (lf 1466419) (lf 1466419))) (node (node (lf 5570256915) (lf 12953559213) (lf 3482023) (lf 5570256915)) (node (lf 157236471259158) (lf 8707854109071898132620) (lf 3424615) (lf 157236471259158)) (node (lf 7315365933) (lf 5973401625) (lf 105563719991326) (lf 7315365933)) (node (lf 12148170901) (lf 1941613) (lf 12148170901) (lf 12148170901)))) (node (node (node (lf 13356032135) (lf 101167352135830) (lf 7852417075) (lf 13356032135)) (node (lf 47830836387863) (lf 56630687948871) (lf 3359023) (lf 47830836387863)) (node (lf 12081004712) (lf 132505178595529) (lf 3449251) (lf 12081004712)) (node (lf 35737416622125) (lf 778319) (lf 126456722931776) (lf 35737416622125))) (node (node (lf 10671497355) (lf 106115288719541) (lf 66528305946681) (lf 10671497355)) (node (lf 100615985488007) (lf 7047159881) (lf 3440961) (lf 100615985488007)) (node (lf 1035927981128999046) (lf 7852433491) (lf 95667175669776) (lf 1035927981128999046)) (node (lf 132503030849705) (lf 15571148966) (lf 136354877866086) (lf 132503030849705))) (node (node (lf 783713206245867654) (lf 9150449853405299277976) (lf 208914994790460) (lf 783713206245867654)) (node (lf 1270030489893355530) (lf 6241755211) (lf 3359063) (lf 1270030489893355530)) (node (lf 3154468875) (lf 12617996332616565440534) (lf 126454038577176) (lf 3154468875)) (node (lf 12282405043) (lf 136904835915977) (lf 12282405043) (lf 12282405043))) (node (node (lf 10403111059) (lf 106115557138589) (lf 3490065) (lf 10403111059)) (node (lf 10671595665) (lf 1504253957957607494) (lf 3211625) (lf 10671595665)) (node (lf 11879686285) (lf 8120901705) (lf 126454441230366) (lf 11879686285)) (node (lf 16443187381) (lf 16108069036) (lf 16443187381) (lf 16443187381))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x170e0d481b30b09 0x170c29f81a70a85 0x170e164829a8a7f 0x128a244c52d0911) (w 0x157a2e2c4f70a3e 0x14b425e45c78706 0x17041c185608b93 0x131623d84c48b97)) (q (w 0x130a2e3c5c70b7d 0x1736246828b08f2 0x12fc2e7c51f0a39 0x127a2e8c28b088a) (w 0x147c275449f8a5a 0xe841d644eb8a3a 0x174e1e384428a3b 0x3dc2eac48909cd))) (q (q (w 0x11922ecc51d0baf 0x147223ec47d0a56 0x14b4295451d8baa 0x176e23284e70bab) (w 0xc6c2a545dd875a 0x139424a45df8b7a 0xa4c2f0c1170996 0x179623b84f88bc7)) (q (w 0x147407945e78772 0x17562ea851a8a3b 0x11122f4c5d308ca 0x5441f545eb8a36) (w 0x14ac296850a8bdb 0x17c623d848e8bdf 0x144423fc4f108fd 0x17d6094818a8be7)))) (q (q (q (w 0x11922fbc1a70515 0x11ec29b45358a6a 0xeb2247c48f08ca 0xe742d745f98636) (w 0x17f61d0857c8bf7 0x12aa2ffc4410819 0x8bc10844ab8a42 0x106c17784168c03)) (q (w 0x68c1e884088c07 0xb0c164836a8347 0x18161ec841687a3 0x13ba303c38908ad) (w 0x130e261860989e2 0x1352269c50f09a5 0x11d425944d589e2 0x38c072800a88eb))) (q (q (w 0x182e15583048967 0x169a298c53108c9 0x1292306c00b00a6 0x13040c7860f88ee) (w 0x138628f84e08983 0x144a26fc52d09bd 0x14ca289c40d08f6 0x129623284a50a1e)) (q (w 0x11ec2544611831e 0x184e09b822288f7 0x18562c783750b2d 0x123230bc5290a4d) (w 0xe24229447988f2 0x12e42918492891b 0x132414944b9822e 0x45c23984968c33))))) (q (q (q (q (w 0xa4c0f885e088e7 0x63c24f84e683e3 0x127e2618288892f 0x2a2f0c0530015) (w 0x166230dc0e901ce 0x70c148461d8bc2 0x134629684d08c3f 0x17e182803500bd)) (q (w 0x119414485c90a55 0x3da310c2730b93 0x12e411e45cd8b9a 0x12e61988368847b) (w 0x106420b82cb07d1 0x189624780f68c47 0x1432313c1e5043d 0xf6c169450d88ee))) (q (q (w 0xa6419342d3863e 0x47412e4629852e 0x694145462b8232 0x694260828a8c5b) (w 0x145e28f85168983 0x106c20b82ef0801 0x74a318c1570c5f 0x4a42db415382a6)) (q (w 0x41412e46338b22 0x18de29084668c6b 0x18e608b80030922 0x160a31dc15d02be) (w 0x14a428a463d8856 0x11a423380028a2b 0x8b4117856288cf 0x18fe1cf85a688d3)))) (q (q (q (w 0x64218fc31f0535 0x4a41dc46418252 0x11de23b84b48c87 0x12d618d81a90819) (w 0x141a322c22f0aed 0x11dc27c45078a1e 0x141223bc3b90422 0x90c14844f98a52)) (q (w 0xbe402c860c8a0b 0x135a306c63f0a1f 0x6942a644d78a42 0x61c0d386478b12) (w 0x191e29f86468c93 0x168a325c3f908c5 0xfe4205464d8466 0x13de28f84f68c9f))) (q (q (w 0x87a2e2c5c50771 0x1872328c13d029e 0xfa230ec59900b2 0x194e20a841902aa) (w 0x88a32ac2ad06d9 0x46412f465783ae 0x115c0ff843884bf 0xebc2cf4659889e)) (q (w 0x8941e284568cb7 0x114c0ab83e68cbb 0x183c0c6465f889e 0x12a628984a88cc3) (w 0x1322289c6510445 0x132614980030c6e 0xea231bc2c50561 0xa641cd449f893e)))))) (q (q (q (q (q (w 0x13c428843998732 0x113c0ab84528737 0x11942ea84468a23 0xea2328c42b0bab) (w 0x8ec06846638bb6 0x9cc14340218042 0x8ee179840081a3 0x106a332c3f907e1)) (q (w 0xaac1b6466787b2 0x19ae00b805e8cd3 0x101a1cdc39b09dd 0xefa1e4c3c9062e) (w 0xeb2277c13307ba 0x13a41d4466d8616 0x1192274c5270a52 0xe54331466f8a5e))) (q (q (w 0x149c294852e8ce3 0x14a622e852788ca 0xeaa266c4cd0525 0x1194295852d09ce) (w 0x138e27884e28a57 0x14dc25bc4c7096d 0xda2263c4650426 0xc12296c367003a)) (q (w 0xacc1b3452f8032 0xc341d5452d8a5a 0xc1429782b48ce7 0x87c00d813c8a5f) (w 0x17bc2324675843a 0xefc0a784568bdf 0x7c158414f87c2 0xf0a33bc3bd077e)))) (q (q (q (w 0x113a2f6c3bd0bda 0x5441f3467987b2 0xa4e26582928cf7 0xed41dc814507ad) (w 0x132e1558366828b 0xbfa33ec3d90829 0x91c229467f853a 0x191e14186468d03)) (q (w 0xb4a306c60d0bf9 0xe8428e42d3854e 0x11be23780028743 0xa238c4710005) (w 0x11b4001446b88d6 0x11b624881168007 0x45a248c493022d 0x14dc2324117892a))) (q (q (w 0x119629984648927 0x121a240c51f0901 0x1484267448789e2 0x12662908498892b) (w 0x124224dc5210935 0x146423544918a46 0xe284800288d7 0x136a242c4e50909)) (q (w 0x139423744cf89ca 0xa4e272829288df 0x11c2258c4bb0961 0xa1422244718976) (w 0x185c28d840908be 0x1194337847d0a1a 0xbce17984188977 0x12f226dc2bb0bc5))))) (q (q (q (q (w 0x17bc20544e588fa 0xc1401a82d689e3 0x106c0c084008a13 0x9c42394519882a) (w 0x147e2f784068a3b 0x3ca290c4e50515 0xfe427840f3891e 0x13c604b836a891f)) (q (w 0xf4a291c0170015 0x108a299c49109fe 0xf6433b453783ae 0x1a0e12384568bc7) (w 0x1172342c01906d9 0x20c19b468787f2 0xef2344c36b06ce 0xb0c20a468b87b6))) (q (q (w 0xb7c17d468d858e 0x82c0ee42fb85c2 0x1a4618685dc8d1f 0xdaa349c30d0759) (w 0xb7c1f84695853a 0x11cc28143f185ca 0x13a627484608d2f 0xefa34cc42b0d0d)) (q (w 0xea234dc3c3058e 0xabc1b5469d872a 0x1a860fa81e68d3f 0x2a351c4bd0515) (w 0x1892058c0b50162 0xaa434440b5813e 0x91c14842a9852e 0xef400f813a8d4b)))) (q (q (q (w 0xdbc229401f877e 0x19fe33f836a8d4f 0xa6a354c3e30535 0xef21c2c387070a) (w 0x31434f46ab87be 0xef416286768d3f 0xd2c17685c28d5b 0xa5c1f186588b87)) (q (w 0x1abe21c845287c7 0xb2e14b82cb0cb1 0x108224dc49b02c1 0xebc358c5310a2e) (w 0x1ad60f282228d67 0x3ca35bc2030871 0xc1c20d40f381b6 0x1aee18384188d73))) (q (q (w 0x72e1fd81cb0839 0xa4220ec26f050d 0xaac1de46bd84ee 0xc14162852e8d7f) (w 0x1b0e1cd840a8d83 0x1b1621881d90845 0x1182046c08d0111 0x13ac1d444618856)) (q (w 0x6b40d8847289d7 0xf3c09383b6835b 0xf3e05580f6824f 0xa441e2819d0811) (w 0xba420a46c788a2 0xc7e18e831e8d93 0x1462152c2a50a11 0x13ac22445198d92))))))) (q (q (q (q (q (q (w 0x12b625681dc89d7 0x1afa364c3750759 0xd1419b46cb87b2 0xdac04184ca8d9b) (w 0xb3c2f646cf8556 0xa9c35546d1877a 0x1b4e17483048d57 0xeb422484050515)) (q (w 0x11f430485cf097a 0x103236ac5350a62 0xc6c2fc86d78736 0x77425884cc8db3) (w 0x1b6e1ec83bc8963 0x10e236ec25308ad 0x1b8622886df869a 0x1b0e18d86c30bf1))) (q (q (w 0x872371c20308a1 0x20c00546e584c2 0xab41b546e78036 0xb8c1a181f08dd3) (w 0x3bc076814702ea 0x9cc1ca849e81db 0x5d611c859681df 0x7c62cb83830aa9)) (q (w 0x11b211ac2350839 0x45a171c19f0342 0xefa1a1c19f0342 0xfdc35d441d8262) (w 0x1aee0a8813e893f 0x63a375c1310335 0x79a376c47b0242 0x1b9c1b546ef83f2)))) (q (q (q (w 0x54005436786ce 0x11ec0c646e78102 0x12a6254818e8de3 0x1954379c6cd06d5) (w 0x2040054655855a 0x1bde16282b28deb 0x18e237cc36d06d2 0xa442ce46fb82de)) (q (w 0x1bfe09b82208dfb 0x1c062fe805d0c7d 0xef41e181510275 0x1c1615583c28e07) (w 0xdb2383c2ab0e05 0x49431c47098de6 0x145421246398256 0x1c3638085868e17))) (q (q (w 0xdaa387c1c90d79 0x962388c2cf058e 0x114c28881fb051a 0xda400c86f68a23) (w 0xdbc34a46f786da 0x5c00c83c28d2b 0x1c5621584448e27 0x190238bc38d06d1)) (q (w 0xa922e2c1290b8a 0x1bf2152c29507a2 0x11ec0c7819d034a 0xee423b84fb044a) (w 0x16441b68129053a 0x75c13081e5010e 0x1342a4870d01f6 0x16ea1e8c5fd0c7e))))) (q (q (q (q (w 0x47c22f83e50856 0x106413a827707ee 0x6942dc859d0836 0x9b40c7819d0352) (w 0x13d4135847b0c2e 0x17141dc815b09f6 0x152407c829d0606 0xf442fe863f009a)) (q (w 0x106223bc70d0252 0x6a42dc831d0da6 0x85227ac70d033a 0x157411282a10142) (w 0x18641c48451092a 0x10bc1e282b90b76 0xee41db84290856 0x145423a84f70842))) (q (q (w 0x13d40c784a10946 0xca41a2829b05b6 0x4a423b836d06d6 0xebc1e885130b22) (w 0x1c342a485b7054a 0xbe407d83550e02 0x17f431f8059009a 0x28631f87050c1a)) (q (w 0xaac38082090e05 0xa862fe863f00b2 0x167412382a50719 0x87c11280d70982) (w 0xd1404382a10b22 0x2c09086690d9e 0x3ec02c80530142 0x18fc02685490e1a)))) (q (q (q (w 0x79428942a18bfa 0x2c38082a10282 0x3ec02c80530142 0x16e2050c63f0bfa) (w 0x2e400542a18836 0x2fc37a42a5817e 0x17ea16dc221043a 0xf641df40a18142)) (q (w 0xf460908656871b 0xad20c2c185023d 0xebc2114477858a 0x128e14f82fe8943) (w 0xbf2260c3110819 0x69c2cc44f5861a 0x6ec0da811e89f7 0x66c01885228b8b))) (q (q (w 0x148e0f3826a8063 0x2a2fdc163023d 0x98c0cd45fd80ae 0x18fe02885fc8c1b) (w 0xac2320c0e90015 0xc6c2d546578d36 0xe0c2a846cf861e 0xe0c2ae46d38ae6)) (q (w 0x1c441f446f58b76 0x1c0609a82228dfb 0x1c3601f80450015 0xa5414c83370e2d) (w 0x1c5e1ca856c8e23 0x1c6613580810a45 0x47a38dc3af0b25 0xb3c33d471d8372)))))) (q (q (q (q (q (w 0x115a38fc45108a6 0x10e41a682970cf6 0xb8426d467b8e3e 0x101c0b9814703de) (w 0x51e204845f08ba 0x2a0b9c1930439 0x1a3a170c0430092 0x11b20f5c1eb00e6)) (q (w 0x1c1594407892a 0x147a22ec3370d12 0xb3c1f5449587f2 0xefa226c44d02ae) (w 0x1c19a44db87c2 0x91c35e42b18562 0xad41738508866b 0x91c10e42e78a5e))) (q (q (w 0xebc2f384648a3f 0xdd41bb85628bcf 0x16d41c1855a8d1f 0xddc2d247218d1e) (w 0x4d406347238ab2 0x1c9e019819a8e4b 0x189a394c3e50c5d 0xa641c546278172)) (q (w 0xc8c0e5472b852a 0x1c0606287008397 0xf3a396c3870551 0x46439443a5874a) (w 0x1a4e1cf8692879f 0x32606480070195 0x19ca065c39f09e9 0xc3c17f44f5873e)))) (q (q (q (w 0x1a12339c39d053e 0xebc1db4685802a 0x1cbe31582908e53 0x1cc629d830f0ad1) (w 0x1002399c23f0521 0xf143174735852a 0x1ce60fa821e8e6f 0xdaa39dc3030785)) (q (w 0x54110473d8566 0xfa639a83e88e7f 0xfae1df869b07d5 0x114234dc69707a9) (w 0x4d4005473587b2 0x15400542db85b6 0x7e410f474180b6 0x195c1e1474388a2))) (q (q (w 0x1b0e1fc86c28caf 0x442306c1510c19 0x9d408f43218642 0x72419a474584ee) (w 0x14160e785048e8f 0x19a3a4c0b7043d 0x4dc1f545f38be6 0x1d360ef811e8e97)) (q (w 0x10e23a7c1b50d79 0x10ac2cb47518692 0x71c0e6874c8ea7 0x9e4071826a8eab) (w 0xe6e1cd864e81c7 0x1cfa3abc1ad0999 0x77c21c473f802e 0x1d6e1fd84188eb3))))) (q (q (q (q (w 0x87a3aec6e50d49 0x1d7e0f2826b00fe 0x18ba3b0c0b70aa5 0x2f410f43e987d2) (w 0x1d9609b821c8ec7 0x87c11081330e99 0x149e29384608ecf 0x1da61d783c7076d)) (q (w 0xf943b5c6e10d05 0x1dbe0dd86ea8edb 0x114436fc6df08ad 0x1dce12983e10ee3) (w 0x16da3bac3d9003d 0x2742ad4777875e 0x2842ee455b8156 0x155404f858e8ef3))) (q (q (w 0x2742af455b8ab6 0x284295458f8252 0x1df61b286ac8ef7 0xa223bfc0ab0429) (w 0xf8436e4781834e 0x1a9e21486a68f07 0xbe019802f0309 0x616324853f0b41)) (q (w 0xb6a290c22f0a41 0x97a324c0510c4e 0xe44149425f823a 0x1476137851c8f0b) (w 0x1e1e1c983910999 0x1e12336c37f0cd9 0x141c1f947858726 0x1e2e38986568f13)))) (q (q (q (w 0x189226dc13109b5 0x5ec317478d812e 0x6cc260478f8c0a 0x1e4618785468983) (w 0x28418d83950a55 0x1e5639086628f27 0x187a233c0a708cd 0x106a3cbc1f503e6)) (q (w 0x1d5a166c2d1059a 0x5c35d47578626 0xee415c83d68d77 0x2942334799876e) (w 0x1e6e0ce818e88cf 0x1aa23cec55b0af5 0x1aa620c841b07f6 0x1b9a3cfc7850a01))) (q (q (w 0x4dc37f821d0e4e 0x1c7c0fc867a8dcf 0x1c7e18385dc8dff 0x1e62393c0af0015) (w 0x1e8e23987a18a06 0x1e9613d827d023d 0xeac1ba830f0b59 0x120c06f47a78752)) (q (w 0x6bc145448388d6 0x1ea61398568835f 0x1eae0c1817d0c09 0x1e9c1d483750a9d) (w 0x15cc39886c88f4f 0x123a364c7a7072a 0xb4401147a78636 0x1514186854c85a3)))))))) (q (q (q (q (q (q (q (w 0xdd42e046cf8d9e 0x1eb61d583a90636 0x1d623d7c3e10781 0xc3c2d347b1869e) (w 0x15523dac3ad0f67 0x155a0bac46902ea 0x154a234c4690c9a 0x154e1aa855b0146)) (q (w 0x1cd422b834d0eb1 0x69c2e4455587b2 0x17be2f7840c8c9b 0x1502308c1290c21) (w 0xa1c0d2854f045e 0x1b5c27a47b78512 0xbb419246d7861a 0x1eee13985708f73))) (q (q (w 0x1472376c6ed0441 0x9cc29347bd846e 0x124c04b86ec8f7f 0x89411046ed8c4a) (w 0x1f060c7828b0242 0x16423e1c3d908ad 0x19d23e2c5af0156 0x13942fb47c78e9a)) (q (w 0xa1c2fb87ba8f93 0x1f3628e87868f97 0x16aa3e7c1a70a41 0x8bc2d647d187f2) (w 0x60c31747d38b1a 0xcac2644183882e 0x1f5609487288657 0x1f5e08d811d03a9)))) (q (q (q (w 0x4423ecc1c90521 0x16b20e8c29103a2 0x14e23edc5590706 0x1f6c187854f0706) (w 0x10623eec3a90756 0x5543b543218642 0x172a3efc2430236 0xea41d587db061a)) (q (w 0x1f8e38b86628fc3 0xc7c1c582a70cd5 0x1a0c0fc8433043a 0x1cd41ec810d0ed6) (w 0x1e7c1e942a7848e 0x110c01083ad057a 0x12242e7848109ce 0x1762010c0f70916))) (q (q (w 0x6a436144818d9e 0x742244c5490b72 0xf643b58203054e 0x3c2153c2470e6a) (w 0x1766140829102fe 0x1bd43da46c38222 0x9fc08f479f8a92 0x1f9e368836a8fcb)) (q (w 0x1f8a3f4c0db01e1 0x9fc39947e3821a 0x9fe08e81d50222 0xf6436d83650d05) (w 0x10ac01086628fd7 0x33c2da87210a8e 0xc8414087e48043 0x17c209840f0522))))) (q (q (q (q (w 0x61c01082ab0d7e 0x6c04b80b5019e 0x8202fc4030762 0x1daa010c3b10e0a) (w 0xc7a140c2470e86 0xaac335836b068a 0x1c84328440f8cd2 0x19442dd47e58b6a)) (q (w 0x1f9e15587e68fdb 0x1fbe21585d30add 0xaac36882a90bd9 0x17b638f841a8553) (w 0xd3416287eb0715 0x1cd436d821f0d06 0x91c162c55507b2 0x1f8c2ed879e869b))) (q (q (w 0x17a1c5c0cf069a 0x100c05a80210436 0x8604b80cf069a 0x77c13087d9023d) (w 0x1c122aac21f00bf 0x155411287e5081e 0x61c1c587e30042 0x86067834d016a)) (q (w 0xe2e12387470f8d 0x17b202fc05f0ce9 0x1f9408f86fd0392 0x1e3402f8225047e) (w 0x841c580b5019e 0x1d5419a4021830e 0x175c1d4405f8e9a 0x1204207c10d0e2e)))) (q (q (q (w 0x1b642d94481812e 0xcd4384819d0a8e 0xf141dd81e500be 0xa0410f87670442) (w 0xbc43f44555848e 0x9e41d0809505da 0x4441838629064e 0x2f4207827f0cd6)) (q (w 0x1aac2d782ab0e0a 0x61c2aa80970902 0x1d343aa86bc812b 0xc9e010848084ff) (w 0x11ec1d0c79b0521 0xeb408884f304f2 0x884090827f0d9e 0x8943f6440f843e))) (q (q (w 0x254193840f0903 0xc9e01080cf016a 0x16ba207c2a90b5d 0x103c19344f38fce) (w 0x8405a80cf012a 0xa5c16786ae812b 0x19d40ef876b07ce 0x10ac2e94327848e)) (q (w 0x103e2a785df0a9a 0xc9c240827f0ce9 0x8404a81870912 0x90c08d876c8043) (w 0x1f7c33d875c812b 0x1206121827f8236 0x87c0a682610521 0x84121878d0442)))))) (q (q (q (q (q (w 0xd3406786f48043 0x13221a6c021019e 0xc0417f82dd0056 0x26c07a836b053a) (w 0x1f6c31280970132 0x1c841c0837d06de 0xe2c37a4099819e 0x840678187069a)) (q (w 0x10cc1dd868885bb 0x1a0c3a6811f0a3e 0x3c21a6c24708a6 0xd3c1a8811101ca) (w 0xcd421c81c702fe 0x2c1a6811d04ee 0x114c2d7869f017a 0x1b0a0bfc24706de))) (q (q (w 0x99c3d8875906a2 0x5fc10f876700be 0x1bd41b7824708a6 0x17e05a8021019e) (w 0x109a05ac2ab06d5 0xab428981d7075e 0x1e341b4836b0652 0x11e426a85150132)) (q (w 0x1c842e385350cde 0x61c16e805f064e 0x17e010836f019e 0x841c180950b75) (w 0x1e0c37a409980be 0x4842f3417f86de 0x1e341b58221053a 0x5fc24087210b8e)))) (q (q (q (w 0xdbc02f82430132 0xa9a010c0cf0042 0xf74317405f8d96 0x5fe08c81cf0133) (w 0xe2a010c0210af9 0x8943284095812a 0x741b2863684cf 0x1a0c3be8280854f)) (q (w 0x17e36d83d900be 0xf6434180d30501 0x1f5c10186a481a7 0xab61e384b48503) (w 0x128216ec3c70bdd 0xc6c32743358856 0x6743d38538869b 0x91c13c8291021a))) (q (q (w 0x840c3805f0ac2 0x198c353852886a3 0xfe41a88551072a 0x840c3805f0ac2) (w 0xe54325405f848e 0x149413682790aa2 0x15843ef847d0d4a 0x158c02f8095064e)) (q (w 0x1d9a02fc021030e 0xd46122870f0f1a 0x16e41bec3f90a51 0x198c1b784530852) (w 0x16ec122810b0e2e 0xc9a1a8c05f06a2 0x9140c3809504fe 0x17e1a8805f0b76))))) (q (q (q (q (w 0xe82010c0210ab9 0x1d2411082610242 0x11ec1ba85af016e 0x1c5c02f84930cc6) (w 0x8601082450216 0x17e0998155077d 0x1774207831b0b71 0x15aa13fc47d0a36)) (q (w 0xdd42a385b30f26 0x15f21a8c43b04fe 0xe5439840218042 0xe2e33185dd0703) (w 0xe2c3ee83950da5 0x16ca1c5c47d09ce 0x15c21d0c56106ee 0x16e2240c53b0636))) (q (q (w 0x19c424044898c96 0xddc2b544818bba 0xa0422844a18aa2 0x10ac2f442818ed6) (w 0x91c1628094896b 0x61c0828795058b 0x147e01081010e2e 0xdbc1b582ab0715)) (q (w 0x1c5c28f80c30cc6 0x8408282c50202 0x61c0c2438b830e 0x14ee1048552830b) (w 0x1d0a1d1c3a30945 0x46c3b944a38482 0xe7e1cf866c8a8f 0x18922a6c1fb0e71)))) (q (q (q (w 0xe743d643a7874e 0xe761ce86c88aa3 0x252164c2c90595 0xe2a04ac2c501a6) (w 0x4f2069c021020e 0x984148873f039e 0x14aa0e7c221043e 0x90c14786fd0d72)) (q (w 0x147c06181cf0e2e 0x8404a80d30202 0xcd42de4095830e 0xc6c20740d38b82) (w 0xb163908480839f 0xc9c3ef81510eb9 0x41c08082c50502 0x61c0108095020a))) (q (q (w 0xa7417f87d082a3 0x103420583c5077a 0x41408382c48597 0x3ec01043278202) (w 0xe2e24b83a8866b 0x1c8c14c86290a11 0xe8434086d70872 0x1af40ce838b06de)) (q (w 0x1d9c0ef81210776 0xf1419a821f0442 0x41408383270502 0x40438b8187012a) (w 0xb120a8c1510042 0x41c0828151048e 0x54604a80210202 0xbfc09e82cb0b55))))))) (q (q (q (q (q (q (w 0xa4414e819d029a 0x134428682610e12 0x14c36784e709da 0x87c0f2873f0016) (w 0x1e7c08380c30442 0x41c39f800b00a6 0x30c10f81e5020a 0x19ec1dd8708858b)) (q (w 0x77c0f282c50502 0x41c061821f0442 0x64017800a8503 0x30c388870907fa) (w 0x18c2798512805f 0x61c003800903ca 0x90c061802f06aa 0x4140838247047e))) (q (q (w 0x61c140828d051e 0x860a880950042 0xbe34280190de5 0x16aa04ac17b023d) (w 0x5a20a8c5bd0ce6 0xab42dc428182f2 0xab62db85490b76 0x16da071c1e501c5)) (q (w 0xe8a162c35d053e 0x6ec2c342cb8622 0xcd609786e4864f 0x8419382910b0e) (w 0x41c13f43278486 0x2a13fc1050e42 0x15c135838b83ca 0xe860b1805101f2)))) (q (q (q (w 0x153c2a8831b0735 0x1c5c1a885b50b82 0x87a1a8c1c1033a 0x5cc3af821d0e4a) (w 0xa3c1a8810b0e9a 0x1c841334173836a 0x5cc14882450b76 0x842c3832704fe)) (q (w 0x842c383270e96 0x6d600184ac82e7 0x1d12133c1470889 0x5ce0b9827f864e) (w 0x66c10c80f904d5 0x8fc311811f02f6 0xa3e282861f0386 0x1c5c27543278b0e))) (q (q (w 0x894036841b078a 0x161c08881d10386 0x1c840b98021064e 0x187c2c341d18b76) (w 0x9aa1a8c245064f 0x74410c80e30062 0x188c08f817b0336 0x161c30f81c3047e)) (q (w 0x840b983510a0a 0x8fc2fd819a83a3 0x161c30f81370386 0x5cc0e880210a0a) (w 0x74619a874482e7 0x188a0b9c27f02e5 0xb34011427f87d2 0xb3601085868047))))) (q (q (q (q (w 0x6a62de81a90a95 0x77c19ac12f023d 0xd463a7821f0442 0x90c14683a1023d) (w 0x5cc0618351047e 0x1da42bf4351859a 0x3cc135439b8b02 0x4840c9839b04ea)) (q (w 0x77c10f821d012e 0xe6e29884f70b8a 0xa4413a83350dc9 0x3ca1cdc74f0736) (w 0x1d1410f826b012e 0xa42079c1bb0e9a 0xfcc0ad80f303a2 0x16fc2c183af07f2))) (q (q (w 0xb343a7839b0b82 0x3ce33784f906a2 0xda413580850061 0x17140cd821b0432) (w 0x9dc328836f02e6 0x8fc121811f02c6 0x21616680f3044a 0x11aa0ddc29d09e1)) (q (w 0x3d407b80710136 0xfcc0168161093a 0xebc1fc816b0cca 0x16fc2b18583023e) (w 0x8fc12180850b82 0x19bc2f884f901e6 0xb340c383510926 0xb343a78334810b)))) (q (q (q (w 0x1d2405b822103be 0x2160b98085048a 0x1522079c7170c95 0x17c37341618636) (w 0xb343a581738486 0x1d141474085810a 0x14aa121c6490486 0x16ec2158529093e)) (q (w 0x21416681c30e2e 0x74614681d0848b 0x1d0403080e504d5 0x66c07181350432) (w 0x188c1228095021a 0x744282861f0e66 0x21416682430386 0x39602e832481c7))) (q (q (w 0x5cc373823f0bf5 0x70c07181370336 0x16ca042c085059a 0xee2071c5c106ea) (w 0xca414e842707a2 0x1d8a0b9c36906d6 0x73c2ee41d183ca 0x1c520e7c5310b9e)) (q (w 0x171c2e5851b078e 0x168211fc65108fa 0x157a121c59f096a 0x90c11c8561096a) (w 0x2f428942438ca2 0xfe40a3424583ca 0x110421f837b0b96 0x8fc121850b0a4a)))))) (q (q (q (q (q (w 0x1fba0a3c08508fa 0x11f428d86710212 0x73e2dc8147039e 0x99a11fc08b01b1) (w 0x167c1e3842b07f2 0xf1c1fc84ba8487 0x1e1c34c42678b62 0x1d24112828b035a)) (q (w 0xda4194842503ae 0x8d42158267016e 0x12f41bf837506de 0x19bc28a847d0a4a) (w 0x142c1bd80850486 0x6b623e85250a36 0x2dc1b483290d65 0x6b42de842b01c6))) (q (q (w 0x16ec0a381cf06de 0x1694081879081c7 0x14ac33183750e42 0x18b20a3c71700a6) (w 0x1442c381ad89ca 0x3f42ae85490472 0x2142ce814701fe 0xd1439e41478afa)) (q (w 0x73e37b8337052e 0x15f400480c300a6 0x1e42584147828e 0x110c2118421079a) (w 0xfc411a83910856 0x12f428d851709f2 0xebc298866f0cc6 0xdd42db820908fa)))) (q (q (q (w 0x90e042859d0b5e 0x6940d682250dd9 0x5cc36686f884cf 0x16dc2d383a7012e) (w 0x13dc00483af0086 0x99c2a485310a2e 0x90c2db80850b3a 0x1c5c3df4147828e)) (q (w 0xe4419742678ada 0x9b42578527099e 0x75c03c826b03ba 0x14c428b84230d62) (w 0x12f411a83af0856 0x161c0b3820908fa 0x16741218355028e 0x12c20a3c5b7010a))) (q (q (w 0xe442218423079a 0x198c1f8842b046a 0x173c1d7806f0412 0x11f425e85310a2e) (w 0x90e2db866f09f2 0x1bd42d7872702e5 0x145c121836f06ea 0x16dc1d7853109ee)) (q (w 0x2142ce81470016 0x5ce11b81ae828f 0xc1414a82e90ca5 0x4bc0cd41af8a12) (w 0x10ac2744243837e 0x16742598266851b 0x16ec0a3c147010a 0xa3e196832a84cf))))) (q (q (q (q (w 0xba166c0070ca9 0xb1c1594305800e 0xb1e29d879c8567 0x16542de81290c01) (w 0x1600282d68657 0x1652195c32b0b11 0xcb62c685410982 0xf3a19ac3d90d59)) (q (w 0xd461ec83bf029a 0x11a42c5439b8eea 0xa5414b83968743 0x4a42528190852f) (w 0xbb417943978142 0xbce1fc858085db 0xa2a1d1c0a10cc5 0x2841d443b982ea))) (q (q (w 0xf4605085c88753 0xfa62a581290a81 0x1eba04cc1190131 0x4e41e143f18262) (w 0x59c00543fd855e 0x4a42c7857e881f 0x10fe05087c8884b 0x11a62de81290b29)) (q (w 0x11ae2de83970b29 0x16b21a7c34f0cbd 0x2f400544818856 0x3da24bc2230e02) (w 0x2841ac40f78142 0xeb605083ac86b3 0x17e207ac0a101e9 0x2841d5449d8142)))) (q (q (q (w 0xd76050835c8757 0xd6a1afc0a106bd 0x28417e435b8142 0xbfe05082fe85fb) (w 0x1892180c0a10601 0x2842e6449f8142 0x12b60508620894b 0x131a258c0a10ca1)) (q (w 0x28423e44b58142 0x12ee05085d488fb 0x14c2249c0a10925 0x28433744c18142) (w 0x133e0508534898f 0xbea232c0a108c9 0x28433f42fb8142 0x3be05080ee89a3))) (q (q (w 0x179a24ac0a10929 0x28435844e58142 0x13ae050852889d3 0x1482276c0a10a4d) (w 0x28424744f18142 0x13e60508610891f 0x1f72282c0a10f69 0x2843f0451f8142)) (q (w 0x149e05087ce8a43 0x82294c0a10c99 0x2841be40218142 0xb1605082c486fb) (w 0x1e7a295c0a10d39 0x28433845318142 0x21605080848a6b 0x51a146c0a10519))))))))) (q (q (q (q (q (q (q (q (w 0x2840d641478142 0x38e05080e2835b 0x1b5229dc0a10d21 0x28416e45518142) (w 0x286050826685bb 0x99e39a83d90dbd 0x94c37083e50db9 0xd722a9c11b07ca)) (q (w 0xb1c2ba455589c6 0x5c09f42c78ab6 0x94c127811e827f 0x15ae35d819a8ab7) (w 0xc122c4c1210f31 0x6ec17f4305802a 0x9660ff82588377 0x1d8a261c4c30759))) (q (q (w 0x2f425c41e183c2 0xeac172840a817b 0xc4e18984e70a16 0x115a062c0c50dd1) (w 0x1dc264436586ca 0x50c37d4077867a 0x6340388029001e 0x11ec07b80f5031e)) (q (w 0x199a19ec1ef0be2 0x18b20c0c67d0302 0x52c34d44b98986 0xa2c19e82888987) (w 0x11ec3e0433d898a 0x185c263458d898a 0x16c626284928b1f 0x1dfa2e2c15b04d5)))) (q (q (q (w 0x87a245c48b08ea 0x4dc1e145c98492 0x174e0c785868b9b 0x94612b8251023d) (w 0xe1423b80050d81 0x5d41d040058a12 0xe8622e833284af 0xa1a22ec47d0d45)) (q (w 0xb0c1de44778b62 0x143423242c38cee 0x17563e985988b63 0x119422e850d0bfd) (w 0x163e2c7845e8baf 0x133c2edc47901e9 0x177e38584c68bbb 0x115a2f3c1fb0dc5))) (q (q (w 0x119212cc44f04b2 0xfe42c745e98a0e 0x4fe09f819a8b1f 0x79a2f6c47d09cd) (w 0xc6c1d545ef810e 0x17ee19e84928bf3 0x6cc1a645ff834e 0x14ce0a48532869b)) (q (w 0x133a2f5c47d0bd5 0x1d14148461189aa 0xf142e846178ab6 0x105620c8415033a) (w 0x17aa2dac7150b69 0x13dc26045d18856 0x936126861e8bd7 0x1332196c32d0b15))))) (q (q (q (q (w 0x1dea310c37106e6 0x15542674623872a 0x10ac2754555853e 0x189604b849e89d7) (w 0x15f21fac5e907e9 0x62a2f4c35d0f8a 0x6fc375418b834e 0xb3e16783e68c53)) (q (w 0x161a034c06901b1 0x1c740cd40218042 0x123a121c1df0486 0xddc29c462d861a) (w 0x160417984088c6f 0x1926312857c85e7 0xc1c3bc464b81f6 0xcde1a483368c9b))) (q (q (w 0x16aa1a4c36f0745 0xcdc22944fb89f6 0x142c179464f8d9a 0x1dc2179c47d093e) (w 0x1bfa328c24907ca 0x92432882210ece 0x77e32581df023e 0x130a328c31105fd)) (q (w 0x65c39942bd857a 0x874097811f04ea 0x91c010874f03be 0x192c1104021810a) (w 0x77e1f2841a810b 0xda210ec0070489 0xd542f44245810e 0x51e21d8146848f)))) (q (q (q (w 0x912133c11d04cd 0x19142ba40818102 0xd560cf8532848b 0x1282167c2cf08a1) (w 0xe8a250c7790c46 0x15721c0c7790702 0x19161d685e986ee 0x194e2ae809d0b21)) (q (w 0x26609d814d0131 0x1baa0a6c2330975 0x18220ec41d02aa 0x44a25dc0070012) (w 0x9142c14655816e 0x168411785c08cbf 0x14ec2e046638b2a 0x16040d9853c8cd7))) (q (q (w 0xa7c1ac466d8aee 0x1684186859886b3 0xd2e1a5834e8cdf 0xf420efc1bf03bd) (w 0xc2c3c3434f8c8e 0x1d821d6c3a9075a 0xaec07646718186 0x1194269830081db)) (q (w 0x1574116859c8577 0x19f60d3840a8ceb 0x222335c66b0b59 0x50c1db40c98192) (w 0xbbc333414b8296 0x17cc20646058c0a 0x1de2160c2bf0582 0x140c1eb45f386ea)))))) (q (q (q (q (q (w 0xf1e1e387d48cff 0x10320acc15905a1 0x842ce42d18b62 0x1a060d2833c8b63) (w 0x161a341c2730add 0x1a042a4468580b6 0x16c42c380590afa 0x1d3202dc05b0926)) (q (w 0x886110822302ae 0x16a323c64708b9 0x1a0424940498092 0x1a06271835a80b7) (w 0x1a462a1849d0b41 0x175e0d385d70ef1 0x55e1df815707d5 0x96234dc1010e2d))) (q (q (w 0x1c5c3bd4259854e 0x14ae1ba852a8d3b 0x8e611c83830971 0x188c23b848701d9) (w 0x3b61ca84cf0a6a 0x188a243c1930c5d 0x92c10f44b9861a 0xc341ab82fe8a6b)) (q (w 0xf6416143578a76 0xf643c7469f8302 0x1a9611784768d47 0x1e14149837b0745) (w 0x6ac18c8315022e 0x11f425e823502e6 0xf6418183bc862b 0x17432b43198cce)))) (q (q (q (w 0x163e215858e8d4f 0x70c0c1872f0c5d 0x6ec07b46ab8042 0xd76347835c8377) (w 0xefa347c49d0a91 0x163c2d046af8242 0x14fe29f85d28d63 0x45c1ea81710be9)) (q (w 0xb9415f82930a02 0x1434307867d081a 0x18340c14171834e 0x18c21eac1c30e8a) (w 0xb2407245d38232 0x106c20b86ab05de 0x3960e18105020e 0xf642ad81630ad5))) (q (q (w 0x147a177c1c30042 0x1c5c02e847d09ce 0xf5430f80e505de 0x3960808107020a) (w 0x1a72177c6cf0d39 0xf5608386cf0202 0x1902072c05d01ca 0x11da20bc0e700ae)) (q (w 0xdbc282451f845a 0x187e39b84448c1b 0x125636784950b71 0x18c63bc830f0a91) (w 0xdbc31885050a89 0x1bdc15983310d12 0x11f4273849507b2 0x1112159c3c50176))))) (q (q (q (q (w 0x12562cc87d30902 0x1742282c47d0a35 0xacc2dd8631845e 0x12c02e8057078a) (w 0x14ca159c0e50b3a 0x6ac0d9826f075e 0xca4278847709d2 0x111c1b782bf06d2)) (q (w 0x15142408505092a 0x2ec2ce804b00ba 0x6ae21d80e50412 0x134418384050541) (w 0xdbc25841b3833a 0x133c27884d50366 0x2ec2ce81ab0ba2 0x1de20d5c2b301ca))) (q (q (w 0xdbc1c286030d9e 0xda419886588367 0x11740ce81b28543 0x1740d585bb0542) (w 0x39405d859d0096 0x181c33a41ab8566 0x6ac112822f0b76 0x17f4072859d0566)) (q (w 0x9ac136847681cb 0x79435a82250332 0x2ec2c881d10b62 0x105c02b80e50016) (w 0xc1c1d540e580a2 0x5d60ba845c8357 0x6ce23283af0f11 0x1194283877707e5)))) (q (q (q (w 0xace1ba85ba8543 0xfce0ad83f70541 0x3c21d0c3a10a59 0x64c351408f811e) (w 0x121c1df4193871a 0x24e04980f0882f 0x16ea243c6090a61 0x64c1fb871709d6)) (q (w 0x254389800b011e 0xfcc0b4841707ba 0x8ec20082f507fe 0x5ec019826904c6) (w 0x102c15e8408811f 0x5ee18b8756812b 0x8ee2cf87d50b15 0xaf61e283d90659))) (q (q (w 0xe8a17ac22f050d 0x1a34345432d871e 0xfce0d087a2871f 0xffe08c8163027d) (w 0x19441d983c10b3d 0x11ec26a83c50a7e 0x61424984cf05a2 0x150c18885850806)) (q (w 0x11431f80170032 0x1abc29f40198c3a 0x124c168847b078a 0xc442c28403030a) (w 0x64005803f0a86 0x167a188c61d0c7e 0x16c42c5831109f2 0x64005803f030a))))))) (q (q (q (q (q (q (w 0x66201863f0b0a 0x12c2188c3450665 0xcca1a2c5bb0466 0x25c2c64347868e) (w 0x19e40ff811e8767 0x7fe0df81b90f86 0x41c36781010941 0x4c435343c1820a)) (q (w 0x100613a811f00ae 0x9ac204c1f30521 0x6640cb811f01f2 0x100402b86570262) (w 0x15c35340f980ba 0x9ac0f1863e832f 0x10060cc80570c36 0x2b420bc6750429))) (q (q (w 0xc440058089012e 0x14342f38453057a 0x186c260846508ea 0x80c0fa82010242) (w 0x1c5c27641f583f6 0x9b43d281f50b76 0x4c409b811f0802 0x15c028804b032e)) (q (w 0x168a07cc0f900ba 0xcd41f141978d62 0x3e42c341f58bc6 0x8061fc81b281f3) (w 0x181a0bdc17b0ef5 0x67427c42bd8496 0x11940d286608623 0xb8617085770a7a)))) (q (q (q (w 0x8f2200c0210ca9 0x183c0f7818f024a 0x11940d683d102de 0x100406382e1019e) (w 0x54104857f028e 0x20c3a08587034a 0x31e01085770a7a 0xa8c0b78143080d)) (q (w 0x6340c783730026 0x183c0f7835b06be 0x11940d683d109c2 0x14f419481a50982) (w 0x15ec1d880210aee 0x12a2009c587012e 0x1afc0908581078a 0x8e42c187050d96))) (q (q (w 0xd430583070ce2 0x31c00a80130016 0x14f40108577034a 0xbe404187410b0e) (w 0xd604183388027 0x31400580430025 0x189401a83630106 0x4c00a80cc8027)) (q (w 0x11542c140158106 0x8541e2843d044a 0x1d042c381290faa 0xca419b83af09d2) (w 0x130427b8493096e 0xd8c04180970afe 0xd60098575002a 0x1c1400d87410e0d))))) (q (q (q (q (w 0x540098083006a 0x197c21f40138c4a 0x4a00ac5810aee 0xf94303401381f6) (w 0xd60e4875a8037 0x1642021c6f10925 0x9fa041c55d068a 0x10a436340c58ba6)) (q (w 0x336106845c818f 0x4e26580130169 0x182a05ac58d0925 0x3da067c0130b86) (w 0xd8415840fb812e 0x111c2168532824b 0xcc4046418d8892 0x6b61c183a2811b))) (q (q (w 0x2400380ff00c5 0x1e0433184768393 0x10fa11cc47d097a 0xb7211ec5ab0baa) (w 0x69c2cb8593061a 0x13d41a0817084ff 0x149c115866b061a 0x119421f81ef04fe)) (q (w 0x8f411c84cf0c12 0x1eea0b8c5b90506 0x8e4331864701fe 0x3d213fc1870506) (w 0x5423381910052 0x8540f682e304fe 0x11d430784790656 0x1194267823909e2)))) (q (q (q (w 0x16540c384690982 0x9fe14186630b82 0x127c1d2809709e5 0x9fc26784790b2a) (w 0xed415b844284ff 0x3942c34283879a 0xa8e07e839c81cb 0x12841c0830f0c6d)) (q (w 0xade08786ce8563 0xf4a16ec61105fd 0x17140c842e18a06 0x124c23b847b04da) (w 0x26604c814085f3 0x506251824106c9 0xca61f484e50a95 0x1ca217fc69505fd))) (q (q (w 0xa4c280432b8bd6 0x133c20f86808527 0x8cc051814d096a 0x111c20f8212829b) (w 0x3b41e84213845e 0xa7c15d40ed84e6 0x7bc15f84c28467 0x139c144828b0d26)) (q (w 0xe1433c4289897a 0x99c31742bb8c0a 0x42c2b4426787b2 0xbf416f877a866f) (w 0xb7e26784d50612 0x103420581770511 0xa26373858682ef 0xbf60ce84190309)))))) (q (q (q (q (q (w 0x161a025c04b0b0d 0x1042c3404f809e 0x7160e285868083 0x166433782ff0a75) (w 0xfd217fc4cf09aa 0x85a014c0290056 0x3bc2ce43398156 0x6e42c340ef8ada)) (q (w 0x58e0b18586868b 0xd6a1afc3f10b0d 0x173c23a84e10426 0x138416285a68427) (w 0x28e2c884c10146 0x8ca0efc1df0b0d 0xd6414780f50056 0x138426982fb0616))) (q (q (w 0xe8c3bc80a90be2 0x155424984c108ca 0x84c2dd40a9853e 0x6e60dc83fe8427) (w 0x127a119c3170ef1 0x122c1d2428f8156 0xbee0eb8210858b 0x11b20ddc36f0375)) (q (w 0x11cc310430b88ce 0xc241c983aa86b3 0x17c426a81ba8613 0x6ee24984cf0ef2) (w 0x6ea1adc5cd0b0d 0xdec1d641bb861e 0xd8e184839f099a 0x161a1b2c1090ae5)))) (q (q (q (w 0x7fc0a94047808e 0x1a7c19a86670f86 0xa2a0a9c3d90586 0x7820d8c22b0362) (w 0x1d441b441e18482 0xaee30282bb070a 0x2a2161c38707c5 0xd5c24f43358c42)) (q (w 0xf421abc4cf09aa 0x5de23e850b02ee 0xcba175c2eb01e1 0xcfe2138423067e) (w 0x32a119c37f0465 0x171a015c0f50056 0x1c8a065c36f0026 0x161a158c3810562))) (q (q (w 0xde40a6405d80ba 0x7060e08586829b 0x4ea097c12f0b0d 0x4d42c3413b830e) (w 0x4e609c8586826b 0x18a02bc0570b0d 0x66c2c34063830e 0x6fe0df85868337)) (q (w 0x5a20e1c1c30b0d 0x61c0e94169830e 0x59e0b3858683a7 0x161a09bc1370b0d) (w 0x6642c3405180a2 0x15602a85868333 0x161a0cac1950b0d 0x6f42c341318262))))) (q (q (q (q (w 0x6de0db8586837b 0x4f20eac18703a9 0x61c00f413d830e 0xde60c38512803f) (w 0x1c1a1bfc1870e05 0x1bac2c34383830e 0xc60188586870f 0x161a1c9c74f0b0d)) (q (w 0x1e5c2c342db85b6 0xeb60c387d6873b 0x8721dac74b0b0d 0x61c1cd421d830e) (w 0xf3626d85868737 0x161a1f8c3fd0b0d 0x15ac2c343f5892e 0x936126858687fb))) (q (q (w 0x161a1ffc6130b0d 0x61c140413f827e 0x100631485868503 0x161a203c7650b0d) (w 0x61c1a742438486 0x2660c38098869f 0x191a205c41d0b0d 0x61c29f440d830e)) (q (w 0x103e2078586883b 0x161a0ffc1ff0b0d 0x64c2c341b98372 0x61e0c381c88327) (w 0x127a0e4c76f0b0d 0x1ab40a7420b8416 0xebc2de414f87c2 0xa3e14785ae87c3)))) (q (q (q (w 0x2561fc82710129 0x17d21ebc69707ad 0x16ba20fc15d033e 0x108c214848d074a) (w 0x130428b84930be2 0x116c0d584188853 0x4fc0ad81b307ee 0xa1c22e819d079e)) (q (w 0x4fe23e84e7097a 0xa1c22e826f07e5 0x130427b847d097a 0x8ae11587a2850f) (w 0xb821f9c3450d51 0xd342a442e18a3a 0xe1405e829a885b 0x6942c640bd8586))) (q (q (w 0x2560f78094887b 0x110e0d380b90169 0x69c21f865d05a1 0x69c2eb817685a3) (w 0x1e141a14177861a 0x11e02381468893 0x157a22ac30f0be5 0x116e2ac85390ce6)) (q (w 0x109a21ec43d0a91 0x29403980750e36 0x1684076857080e7 0x165c295856480eb) (w 0x11ce2f883a4884f 0x4be124812f0109 0x108638d87530841 0x14c2245c3af0b7d)))))))) (q (q (q (q (q (q (q (w 0x16e224ac10b021a 0x15f2150c2a107f2 0x36c24985f101ea 0xc6c3118482892f) (w 0x127c2a48071014e 0x1994016804f01ea 0x16e42db83af0402 0x141c24985f10b22)) (q (w 0x1862016c57d08ca 0xe441e4816d0936 0xac10083f90c5a 0x16e42db830909ea) (w 0x139c24985f10b4e 0x133c26a847d0a16 0xb6016816d8afa 0x9e42dd871708c1))) (q (q (w 0x70c062832704da 0x1dea062c47d0a4a 0xc5428e82830f0e 0xbd41d7842b02e6) (w 0x16dc2ce854909e2 0x146c24984c50b76 0x5ce23285e508fa 0x5ca18ac3c50e29)) (q (w 0x5ce0dc80c5009e 0xe460dc83fd0c5d 0x5ce2c881730059 0xf3c2ad8745064d) (w 0x82c21443278386 0xebc09f82250cea 0xc9c2ce857d0b6e 0x164401681730372)))) (q (q (q (w 0xd8c093851c82e7 0x16ec2db82f5075e 0x124c26285910b4e 0x11942f2847d09ce) (w 0x6e4062820b8b3a 0x1642062c173005a 0x124c2f885af074a 0xe84219811e8793)) (q (w 0xb0c1c4801b091a 0xf2409f82250cea 0xc9c2c885b70b3a 0xb4062857d0372) (w 0x1a14050401b82e6 0x11542d7402d8036 0x11c18285a70a92 0xb400d85bb028e))) (q (q (w 0x1674027842c805b 0x16e4010847d0a16 0xa6418e83f2808f 0x47c1208084818b) (w 0x4fe09781630332 0x1240a3c0550015 0x2f4062811e82e7 0x11c097817303c2)) (q (w 0x27c29a855c808f 0x15424f838b012e 0x11c024857d0b5e 0x5b4023c01b005a) (w 0xe417682f680ab 0x2f408f832307f6 0x10416c800b03c2 0x169c0dd8549038a))))) (q (q (q (q (w 0x51201cc305025e 0x2a41b883730526 0x16bc1d78309053e 0x11f427385a70b6e) (w 0x15f401c84650bca 0xb402a84030876 0x17400dc0470036 0xe60838530805b)) (q (w 0x11f4273820b020a 0xe8a016c01b005a 0x11e38b81030e42 0x2a02ac0570141) (w 0x27e07480e700ae 0xb601680550035 0x8fa02ac3770145 0x654128811f0046))) (q (q (w 0x12b42ce4023881e 0x77c0118391033a 0xc1c36787310372 0xe0438b836f0ef6) (w 0x12c22d810501fa 0x15426784d5005a 0x6c07285af00ba 0x2b4028800a8047)) (q (w 0x16bc02a80230aba 0x8e00d805d01ca 0x8a051c0550ab9 0x1522011c01b00ae) (w 0x2a6187855d0206 0x1672056c62705b5 0x9b4056822508ee 0x4fc010838b04d6)))) (q (q (q (w 0xb4011805100ae 0x6e00d809f0036 0x16da011c2010afd 0x23421a402d8402) (w 0x89413681e3040e 0xf4408f80b10116 0x6740df83b90516 0x11f425e816702c6)) (q (w 0x1a8420481e680a3 0x8e011858080af 0x2362cb858f0b29 0x167c2cc82cb0a85) (w 0x1ea428f8558815b 0x6f40db874c818b 0x66c09a838a81d3 0x91a020c0e90082))) (q (q (w 0x133c27185af0566 0xa740cc83c281d3 0x3a600d82a901d2 0x1c5c29082b70755) (w 0x3a42678609092a 0x131417a85ba81d3 0x4d62c8812f8926 0x51600d8315077d)) (q (w 0x47c0f487cd02f5 0x15441bd81450262 0x131400d81b10466 0x8bc23e851b0926) (w 0x4d42dd85b909e2 0x3a40b1859d0b22 0x1d14097819681d3 0x9ac136840b011a)))))) (q (q (q (q (q (w 0x994046c01b01d2 0x17cc0b085b881d3 0x16ec15485af009e 0x125438b412f8036) (w 0x704098c6cf0756 0x4d6267860900ae 0xe4c315810f0261 0x182409a81e3023e)) (q (w 0x724046812f099e 0x1642098c0e90036 0x16742dd81358c02 0xfac0908493096e) (w 0x4c404681d70036 0x79c0de84ba8263 0x4bc098811b070e 0x236074808d0036))) (q (q (w 0x24c06783470191 0xc7418f82d7007a 0x58c00d804f0642 0x1a7201ec08f02ce) (w 0x3c2049c307021a 0x44419287b905e2 0x1c4c207803d0126 0xf6c0fe808f0832)) (q (w 0x18bc148824d073a 0x5fc0e1811f0e8a 0xf60b1808d0036 0x159430a83950519) (w 0x66438240938b2e 0x10640cc873a8193 0x2340478195019f 0x1a942ce40e98036)))) (q (q (q (w 0x187a098c591025f 0x58c23e80510a36 0x10ac00d83f1081e 0xf4046859d045e) (w 0x1672028c5910b76 0xf142dd85910c62 0x23c1c780510cee 0x3a401e808d0036)) (q (w 0x16ec1368130807b 0x9ac00d84010e8a 0xa6a028c03d011a 0xd4c169831f006a) (w 0x43c06b83990976 0x10dc12e80d50216 0xa44043807b023e 0x70c02b8745073a))) (q (q (w 0xf400d808d0802 0x844090819a806b 0x124c27884b7033a 0x16742c885bb045e) (w 0xf4028803503ae 0xf606d80f4806b 0x15f42678479006a 0x15f41628590806b)) (q (w 0x55c02f828880a3 0x6c01a8137076a 0x173c1ae85b480bf 0xa2c25e84bf09be) (w 0x89404780cf033a 0xfd404b8657015e 0xa7400e800b080e 0xd6c3a683c50442))))) (q (q (q (q (w 0x58c0b384ef077e 0xd402f81370b62 0x104420a401d8036 0x12941df863d0826) (w 0xffc2038097044a 0x66c12185bb033a 0x17c09b85b1003a 0xa4200ec01b006a)) (q (w 0x10cc1994035849e 0x17e0f182070112 0x21e24f866d05e5 0xb1c128808b00bd) (w 0xefc1e28087012e 0xd40648199009e 0x6c1e6811f04c6 0x81a043c01d02c6))) (q (q (w 0xdac1b6844b00fa 0x1cac229407d83c6 0x24404582050536 0xef41ef807d00be) (w 0x98c0b183cd023e 0x22202fc01b003a 0x115c10286ad06c2 0x78c02f83bb08a2)) (q (w 0x6c00e83cd023e 0x17e043864902c6 0x1f61de844d06d5 0x1f41dd81250cb1) (w 0x1f639680890662 0x2261de844d06cd 0x1f404483bb04b1 0x9440fe80510b5e)))) (q (q (q (w 0x59c090805f044a 0x47c131803503c6 0x740b1801b079a 0x194c24f4051810e) (w 0x814034805f8afa 0x58c1e6811f08a6 0x17a034c01b003a 0x2c402f407d8712)) (q (w 0x17a034c16700d2 0x18403e806904a2 0x59c04380510cae 0x58c00d801d081e) (w 0x1c4c00d4051832a 0x19a2028c26900a2 0x9f413587190bde 0x17e155835f023e))) (q (q (w 0x42c2be82c7093d 0x162c1a6854080c3 0x11f4239850b0b2a 0x184034c57d0926) (w 0x7402f85af009e 0xd2202fc0510036 0x6c00980618e2e 0xe4c12a81108027)) (q (w 0x4c2d7804f00d2 0x74028840b023e 0x114a009c05f0036 0x7ec101804f80c2) (w 0x78c135827b00bf 0x14400e81470026 0x1863d285228027 0xec034c32d01e1))))))) (q (q (q (q (q (q (w 0x741b4838506de 0xce42c8403b84fa 0x124c25b807d8afa 0xec2d786570242) (w 0x1c640eb85ef00f6 0x18408f827d04d6 0x4c028801b0816 0x149413684888077)) (q (w 0xea2030c71708fa 0x1c642f7836906de 0xec38b806104d6 0x21e267860900a2) (w 0x14401d806104d5 0xec0eb807c8077 0x12dc2d786570242 0x4c00d8493010e))) (q (q (w 0xe1401b80688077 0x74229836f0016 0x195c090807c806f 0x124c25b80370b5e) (w 0x78c0fb81f903e6 0x6c13d826b03ae 0x4e00980510076 0x9ac0fc81f3009d)) (q (w 0x7401d801300be 0x6c389849700a2 0x1c6403f80308027 0xb2418c85e30576) (w 0x47c0c087ab068a 0xc600d819306a2 0xde0fc81f30e69 0xdc13584b301dd)))) (q (q (q (w 0xc9c0ce81ff06de 0xc408e85e70c5e 0xf641df81930272 0x4e00d801d0026) (w 0x8411180410225 0x4dc042813f0496 0x192c009801b003a 0x191200ec09f0027)) (q (w 0x182407f86cf01fa 0xbbc07285af099e 0xde009804b00ba 0x46400986350e1d) (w 0xee01b811d0062 0x9b413e812f0125 0x75c09a859c8083 0x124c25b804104d6))) (q (q (w 0xd140cd81210b76 0xec07280f902c6 0x3e408e801d0062 0xdc00980e50036) (w 0x39402e878a803b 0x6c00e81370026 0x4c016846a8027 0x163c2dc401b82b6)) (q (w 0x1a6200ec26d0b76 0x34c08685bb0e2e 0x149400e826b03ae 0x76260851708fa) (w 0x4c23e850b0559 0x3ca00ec01b003a 0x16e413c802d84da 0x94c0e682908063))))) (q (q (q (q (w 0x84421284b4806f 0x8942c884c108ea 0x47c0e386bd0077 0x9ac08781d7006e) (w 0xc623e85250062 0x9b423e852501e5 0x1dc201bc5b904f2 0x106129829102aa)) (q (w 0xd2c1f3843908a1 0x42c01d85d9052e 0xfe406386868077 0x16f2025c2550e2e) (w 0x12c35e85950622 0x47c01d811104aa 0x148c0eb807b0082 0x1494018803704d6))) (q (q (w 0x6c00e847d0a16 0x9fc0b8401b8026 0xf1c2c5401d8b42 0x1794018c59f0b46) (w 0xcf201bc01308ca 0x5401b803b834e 0x7400d80130926 0x56009801b002a)) (q (w 0x11c40ec84dd067d 0x1cc05380ab0c76 0x8041e5815f093e 0x17942cf823b0cb6) (w 0x124c01d801d88ca 0xdc2ff858a806f 0x63a01dc4c70a2a 0x15d42bb8129034e)))) (q (q (q (w 0x1194307803b0afe 0x76411382108077 0x107c11582868083 0x11d4020804f87c2) (w 0x1194260860f0bca 0x16542de84690b42 0x10ec00d80130076 0x68431d4015802a)) (q (w 0x127c27c8073014e 0x130423a80410a2e 0x111c15f82e08037 0x12f428d82f5088a) (w 0x8a4108403b845e 0x49c08b404183b2 0x57c0ae83af08de 0x127c1cb8073014e))) (q (q (w 0x10428b84650bca 0x14626084750252 0x11c43d0405d8026 0x1cc053814902be) (w 0x145c24f84f9072e 0x179409483b70982 0x174245805f88ca 0xcba02ec0130806)) (q (w 0xafc1e984fd09ae 0x12c422285df0676 0x146c091820d041e 0x1112030c42b08fa) (w 0x64431d82310292 0x1a60308041031e 0x127c1d28073014e 0x11f428d84cf08f2)))))) (q (q (q (q (q (w 0x145c23a84650c1e 0x1742df842b0982 0x9aa02ec4030026 0x193420d407d8306) (w 0x13e410a819d0882 0x76c1cb863b0022 0x190c2118041078a 0xebc09487d5024e)) (q (w 0x1742bf863d0b06 0x145c23a84650bca 0x1da02ec0130982 0x7b4276845f05ca) (w 0x139203bc079036a 0xa403b812b0022 0x133c23c849f01ea 0x130428b84230a4a))) (q (q (w 0x146c23285e50506 0x1e63a9807788fa 0x15d4210871b0b2e 0x130428b805d0b26) (w 0x17a03fc0150026 0x10ec02fc403075e 0x42434140878026 0x8ec02d84770a96)) (q (w 0x114c1e2822504aa 0xe241b48751089e 0x25c04e85af0abe 0x133c23c849f074a) (w 0x21c00984650bca 0x5240ae83d6810f 0x1b14044c4f9072e 0xebc3ea86430572)))) (q (q (q (w 0x179428b80870afe 0x100c00984650982 0x5600a807f0876 0xae40a484710cfd) (w 0x1394195818f0022 0x5600a859080ff 0xeb408787690ac5 0x78c10b8057013a)) (q (w 0x8040ad826b03ae 0x130423a84650bca 0x170202bc12904ea 0x15e02b805180a2) (w 0x57c236846701ed 0xfe40d182a102ba 0x7a402b85bd0b7e 0x11f428584cf08f2))) (q (q (w 0xd403583ac80af 0x15e13a8057010f 0x1442608517006d 0x7400d818a806f) (w 0x130428b84650c1e 0x13c2d0401b8252 0x4a401b843b0036 0x11942f2860f03d2)) (q (w 0x17dc11780948037 0x16f42cf81a70a52 0x142c25e80570036 0x9d4043401b88fa) (w 0xde0d384f8803b 0x1da42c1801d0aee 0x6c2bf85810252 0x4c2c884650bca))))) (q (q (q (q (w 0x9d401a401b802a 0x57c091830a803b 0x10c0c7849f02ba 0x7a400984650c1e) (w 0x374084856e806b 0x3d404e84670abe 0x152c2678479093e 0x742cf805b05c6)) (q (w 0x7a402e8035033a 0x15fc009801b002a 0x13e00984f9006b 0x15dc0d0819f0f45) (w 0x67400e805f075e 0x7a402e843b009e 0x179400d8403002a 0x4c01a812908ca))) (q (q (w 0x5740398638806b 0x10c0c7849f02be 0x130428b84650c1e 0x162c0cf8638809f) (w 0x7a421d801d00fe 0x1082028c19d0806 0xa4028859700f2 0x127c07a804f00e6)) (q (w 0x183c267847903d2 0x164c260851708ca 0x6c01a871b0aea 0xea00ac0150026) (w 0xf400a401b8856 0x18ea01ac4cf08f2 0x10ac093842303b6 0x145c36283970112)))) (q (q (q (w 0x4a427282b90982 0xee23285e50faa 0x18bc10a82250e1d 0x13e401d819d0022) (w 0x4a427284c108ea 0x11942f287d5078a 0xeaa01ec3af0806 0x182427c84050f0a)) (q (w 0x4a427282b9099e 0x1b14011815d022e 0xf2c2608517075e 0x11942f287d50b02) (w 0xf400980350afe 0x8e00980350afe 0xec12280110429 0x145c36284750112))) (q (q (w 0x4a427282b90982 0x100c23285e50faa 0x160201dc57f075e 0x8c2bb803b006e) (w 0x8e00980350afe 0x17c401180f50ae9 0x5600a80db0926 0x8e00987130705)) (w 0x170201ac0cd031d 0x17ec0d381a10036 0x3788fa 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(2,9187514495932623872204),(9,46),(10,15436529822),(12,864778549428363328),(13,124523824036831880427266088),(14,136902151151792),(15,1044962119358152751),(16,1581239),(17,127008023109814),(20,6576889867),(21,12323713132859117264907),(22,208919894130801),(23,118207567511687),(24,886440030015515448934595559471),(26,11142126184736139632663),(27,74962255712665289227624479),(28,12987624833861763195032),(32,1396182408629755942),(33,3221610538),(35,1117010366003642513),(36,13893034119),(37,940945660219641401607409836145),(42,1035941176207400985),(48,2454448891441433534356737453383698),(49,927820697337643055),(52,34348745503863196991340285744674289554310704545798),(58,1080969474155085850),(59,299616552156301528352661299231),(62,8892375576509901258906),(63,6125584839765956149476921488588810),(64,118761685672083),(65,136351656902744),(66,12349530278),(71,1941675),(74,911160140858051884759569080368),(76,1085467576962695215),(80,136354878382214),(81,1035941176207933527),(84,87416610873368),(86,827013467078185193479372202048),(90,824241199543353391),(94,9187564034428744687763),(98,7600761203478323798071),(101,9150553448289477115993),(104,175926222979101),(113,136355549855927),(118,4362313754),(122,19193389082),(125,19194372127),(157,819747502366441519),(158,1035920284480225327),(160,9187523502031762809013),(165,1612345298024603689),(166,66526292402201),(167,1121523315171246249),(168,100954161410918088182521873),(169,75264524642103369622093968),(172,128102769434758),(180,94569476735023),(184,74962256289203565623779375),(186,1116992773347090480),(187,508962838288015407),(191,132506654875817),(194,1080969473349263407),(195,927828944950026287),(198,7626485626316221622787699097608236),(212,8855473062466562695215),(213,23624032348),(214,8120926233),(215,9150670554527931424966),(217,7248601130),(229,1085495067303846033),(231,8486470661086043586694),(232,118209849516179),(233,7084346956007787855919),(234,8855234387083904811055),(240,1121514516997644435),(245,168229104672791),(248,1116992773347287094),(250,1121528813870301390),(265,127248592495864880902365206),(270,1035946124077326383),(281,8121098313),(282,175929981149237),(284,74962256118053577792389167),(286,614090802635648843658031538223),(299,1116998272919207993),(303,1116998273120706712),(307,1121528813870055600),(320,97318255804463),(323,2434166482140456085735161138085926),(327,14361747487),(337,106394622638976871993311319),(338,100615985488010),(339,119310837670039),(344,7896134290843035107415),(349,75264524642103917632946326),(350,1121523864993980569),(352,4169365025010559090705),(353,136905372655817),(358,118211392749703),(359,75264635363109005356892328),(360,9187451388354644942895),(366,5369356358),(367,647245),(369,1747432393037717551),(371,69521389052606440527167622),(373,66498484158208914511577236),(380,6567734480321101815846),(381,1396214294534086694),(382,8707800057076181770287),(383,72543482204676532011409472),(384,183623744045126),(386,1761415),(393,226506979254320),(404,8486322008208110379024),(410,15053007082742671310879),(411,927847636378697756),(414,1950094376000938015),(415,13652112885100960956434),(417,1819489987075645487),(420,1777756),(423,1080943079768686639),(426,277330306866150151540777033775),(427,62128246087711),(428,3283912300072813297704),(433,224323995377743),(434,1116976829959176220),(444,8486326530504804843567),(446,7785554012),(447,1040440377788645423),(449,8523364149785365889071),(453,100617327558790),(454,136905372786854),(461,1121528813870039087),(463,193522167308361),(464,8486475169637634523336),(465,753752),(466,157236001693727),(467,5301854230),(468,23623073880),(469,23623073872),(473,15975704562301630013463),(480,1080981572139098271),(487,136905372336297),(488,4362567728),(490,131955221340319),(496,131956831289443),(497,136905372664009),(500,8486322008206566809616),(518,1080943079768653871),(523,11437846100394952146966),(526,11142698190821445197862),(531,12987624820665140043830),(542,15975704609037316792367),(543,62126769504303),(545,6752224484140136276015),(548,3431418692620765241391),(558,4362534960),(563,1751930493697449994),(567,222652312666118),(568,224851335921670),(571,4362567736),(572,3514655),(573,3547439),(574,413),(575,3514641),(576,136353267228750),(577,126115634181390342),(578,3318043),(579,1932180593409458320),(581,136354877866083),(583,7583957040),(584,216057524879400),(585,432),(588,3186983),(590,193521630511121),(591,253974),(593,1121523862846480534),(597,3186995),(598,4362469405),(603,3547447),(604,7583948829),(608,420),(610,3547457),(612,3099395317538511470598),(614,224306009833544),(615,428),(618,3514703),(628,7785431122),(629,8121057372),(630,8120926268),(631,132506654793897),(634,193521630543951),(635,3449191),(637,8855365002462174257199),(644,114363102494918),(647,13892837522),(648,9187577545776375971992),(651,3449203),(652,132506722107595),(654,224854490456104),(657,6936795525814429106322),(660,62126769537071),(662,8486475169637500305608),(663,8486466158589753508040),(664,1585403422101930128),(667,203421664575586),(669,7584022607),(675,136904701386921),(678,103916131229846),(681,136905372475561),(708,891425033308082321392344514600),(710,15975704609032015052847),(728,1499200),(740,1121496924475957398),(741,1117024659184681049),(749,28789956634),(750,253978),(752,113810124980358),(756,10201276503),(758,353),(760,3547423),(764,193521630543889),(765,35737349513247),(767,62126769430559),(772,3514721),(774,193528610799633),(779,1121502421899903144),(781,10671579270),(790,7583948848),(793,126456051392551),(796,31131758528153741401669642),(797,1918673076490464280582),(801,13208332681418425950255),(802,193524247748688),(805,151),(807,136903359135890),(811,1040449175492542598),(813,126456722907200),(817,9150666030035837517881),(819,1121528813870252208),(829,9187559539074112323751),(833,1035913683047817277),(839,193523711090776),(840,12987588797364873920576),(842,118207567044679),(845,12953313373),(859,16443408573),(871,131955220938833),(873,1116978479696125980),(877,136905372786886),(887,134702389682322),(891,1035946125889749142),(900,118210788769938),(902,10671505553),(905,1892487),(907,1278045),(912,136353804386393),(920,927827294809628700),(952,136904768422068),(957,753744),(972,891425031574052344718489354278),(978,12684951709),(980,927827290380312637),(981,1121528813870096557),(985,13825089553),(987,96723215973965195295293487),(990,1842038772410589241),(997,11806997156850951454767),(998,418874352126631976),(1000,131955220652110),(1002,1612345848115945519),(1011,9150666051478529630358)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2514488,get4 s2514488 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2514488 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xdac14e830d05b9 0xee2d085570712 0x120c171822701a1 0xa7418082d508ce) (w 0x69c2b0838906d6 0x2740528097006a 0xb4025403d814e 0x1494285855d0216)) (q (w 0xf401d85b908fa 0x16bc07a84c509aa 0x2742678479074a 0x124c23d849f012e) (w 0x120a016c5a70026 0x135423c84b90056 0x127c05380a5099e 0xae267847901ea))) (q (q (w 0x170401dc42b00d1 0x11f428d84b70056 0x294249847b0762 0x11e41d2849f014e) (w 0xcda015c013099e 0x1564275845f01d6 0x1f4424085ad0b32 0x127c07a809d0056)) (q (w 0x11f429284cf08f2 0xb400983b1006e 0xec2d1402b802a 0x11ec23e851b096e) (w 0xb605380a50926 0x124c26280d106c9 0xee31d8190806f 0x153c01b8227041a)))) (q (q (q (w 0x29c04e80a50ac6 0x127c01a81a1034a 0x6c009849308f6 0x11f41d880350342) (w 0x124c23d8013093e 0x104118863a8037 0x10ac03084450322 0x5fc00f83c50b76)) (q (w 0x12dc1d8801b005a 0xe6c201847d0a36 0x294249847b0026 0x11e41d2849f014e) (w 0x15f400a802b099e 0x6c011828e8037 0x562c8857d002a 0x14ec16e80970d29))) (q (q (w 0x21200dc30d074e 0xe9a00fc2490266 0x69c011c4930766 0x168400d85988057) (w 0x16641ab859a805b 0x166400d80378b42 0xf601585b08037 0x10fc294850b0129)) (q (w 0xf42cc84fb08fa 0x4c00a80210762 0xb401b403d8876 0xdf421784cc805b) (w 0xc5c0a587cd0a3a 0x123c1d7831309ee 0x11f4260843f0a52 0xb40d3802b0b52))))) (q (q (q (q (w 0x4c00a8021007a 0xdf411b87cc805b 0x120421f85290466 0x8400d802b0b5a) (w 0x6e0098015005a 0xaf405b83bb06d5 0x6c2dc402b8712 0x17c407d858c8037)) (q (w 0xde03b84e8805b 0x842bb81a70c59 0x6c2bc85810026 0x176c253401b802a) (w 0x5e4135818f01b6 0x86c10c82bb033a 0x50408f87710f56 0x7c36d81f50242))) (q (q (w 0x6c00a83d9071a 0xcd419f403d8026 0xc23881d709b2 0x1fc090812b0446) (w 0x145c04b80710052 0xe9c2ee82df08f6 0x167c32d84930982 0xe21d80210b32)) (q (w 0x9bc14380290c71 0x11dc0cf8071075e 0x214090807e8083 0x1041d782250052) (w 0x17741d380710876 0x16dc249847b0046 0x4b401d40418806 0xee0d082e30932)))) (q (q (q (w 0x18e411184310a6d 0x1c4014807f0242 0x67c24f80f5012e 0x11ec2678479075e) (w 0x12e26085170926 0x124404284ff0b11 0x9c413782250296 0x13dc21d83d108ba)) (q (w 0xebc025804f8982 0x100c00180410b52 0x54009803d0876 0x112427640038036) (w 0xe7c1aa8445050a 0x11f428d84cf0c12 0x10ac24984c5046a 0x6441f78422807b))) (q (q (w 0x4400781dd0602 0x46171803b0956 0x16c4011803d0b75 0x6c1d880030806) (w 0x37a011c013002a 0x13540084041872a 0x11ec2608517099e 0xfb427540118926)) (q (w 0x3c21180410322 0x1c401d81dd0002 0xd0c24284c10a2e 0x127c07a82e30956) (w 0x11ec2f882350bf6 0x4c000c493098a 0x842cc83b10412 0x8c00185ad0856)))))) (q (q (q (q (q (w 0x196c01b400f802a 0x8242cf85a30856 0x3c00980150042 0x7ac23b40238006) (w 0x10c413784af0846 0x1fc095863908de 0x122c19e8029033e 0x11ec26085170b7e)) (q (w 0xe9c2ee80710926 0x124c008833c8053 0x461d385dd00e2 0xde21583af006d) (w 0xa421582350022 0x16b2008c493098a 0x8c00885a9006e 0x8240098003001e))) (q (q (w 0xe00d8403002a 0xf41e887bd08b9 0x3e267860906c6 0x11da001c0030af9) (w 0x2140d9822508b2 0x13fc3cc81210312 0x13dc21d84310922 0x13c0d0819f0982)) (q (w 0x6e2d880148023 0x8e00985ff0b71 0x10fc29481a70129 0x4c23e850b0876) (w 0x99c10c807c8053 0x64406d819d02b6 0xf6423d80f5005a 0x4c011838d0242)))) (q (q (q (w 0x5426784790926 0x4429b40238036 0x25c2de83e106f2 0x130428b849f0bfe) (w 0x4f408d867a8023 0x4c21f8225010a 0x1240088012806f 0x26c025855e8023)) (q (w 0x11dc137834308de 0x9404282250496 0xde41e7838b027a 0xb404b8071033a) (w 0x10ec009849f01ea 0x100c24984cf08f2 0x12400d80230022 0x9aa008c0150006))) (q (q (w 0x10ac000401b8432 0x82400985b10b76 0x600880150762 0x5400080490141) (w 0x62be80110006 0x1c22001c24b0109 0xdbc1684011855e 0x16942d9859b0a76)) (q (w 0x8e0318012802b 0x1582012c4f50f51 0x1dec062822d061a 0x167438b87cb0b22) (w 0x4c24984c50206 0x1662016c00101fe 0x53c09d403b8972 0x614021403d8cae))))) (q (q (q (q (w 0x56c377826a8083 0x106153804108a6 0x193c020860d06d1 0x11742a4826d044a) (w 0x133c2ce8609069e 0x8c004837f030a 0x1c22016c02d0026 0xb400382af0182)) (q (w 0x1c4c009803d0002 0x960128528805b 0x1c5c26786090b72 0x4c000859d01fe) (w 0x46c1678452807b 0x24020c5230dde 0x9b4112826b0046 0x10c1a7840d02b6))) (q (q (w 0xf40c2802d0b3a 0x104135404b8026 0x10340ad826d044a 0x1c2ce8043069e) (w 0xb401e81850096 0x1824012402d8026 0x1c5c2ce84cf00ea 0x4c01680db01c2)) (q (w 0x69c2dc40258002 0x1682016c0c30b1a 0x124c061802d05fe 0x167401485b8805b) (w 0xec2b340298762 0x61c10f82250f96 0xee0f285b90172 0x54200cc0190b41)))) (q (q (q (w 0x1b3c2a48015006e 0xb42ce800b007e 0x131401d84cf09aa 0x401280290926) (w 0x2b42d040158026 0x1140c2858d0b36 0xb426a8015017e 0x4c01484cf0926)) (q (w 0xa00ac0250002 0x178400a40038056 0x50c1ac40258002 0x10c0c7868f02de) (w 0x11f42d785b90626 0x124c23d84cf0c12 0x9c264402b83de 0x1941608341001a))) (q (q (w 0xc6c2fc849d00ce 0x11ec20e83e90626 0x11f4021847f0c12 0x1340c284cf0926) (w 0x5400985b900de 0x16400080250052 0xb32006c0150002 0x110c2f040258182)) (q (w 0x16e402480278026 0x3400a80010b3a 0xec40bb823c801b 0x40c2e5401582e2) (w 0x11740c2819f031a 0x5433185c1073e 0x16740b8823d0762 0x146c26786090002))))))) (q (q (q (q (q (q (w 0x56009800d08fa 0xa6004810300c5 0x130427b83830061 0x168400a800d0026) (w 0x155c0818690805b 0xdd4267814d0c12 0x162c2d1802d0b5e 0x18ca016c00d0002)) (q (w 0x2ec0d3818f0fce 0x11ec029800b0b72 0x3400080130926 0xaa018c02d002a) (w 0x69c21f81750206 0xb401882390b72 0x16400680010026 0x169a00ac001002a))) (q (q (w 0x4c07183b102ee 0x16e42ce8015001a 0x400a859d004e 0x61405a400d8b72) (w 0x1c05f8019008a 0x540008013001a 0x561cd8012801b 0x16442db8129082d)) (q (w 0x25c0598493096e 0x40098015039e 0xfdc17e4019801a 0x1cc413984ad08c6) (w 0x149438b877b060e 0xc3c322402788fa 0x3f4015c5590a72 0x182402a802d804e)))) (q (q (q (w 0x54c2d7859d099e 0x4c00c800b007e 0xe8200cc00d0002 0xcc416187170692) (w 0x3fc03686670dee 0x2405d806300d6 0x16bc00a80a28063 0x4c00c80290062)) (q (w 0x155a00cc00d0002 0x1b4c06885a3035a 0x14c407f87170746 0x1314267860904ae) (w 0x9c2ce40318926 0x4c01880fd0206 0x20a00cc0190002 0x40c15140318e42))) (q (q (w 0xba01bc5af0062 0x1672003c0070182 0x182402a8045005a 0x16bc0068015099e) (w 0x400c8013000e 0xb42f68036805b 0x1e00c8001000e 0x14c200cc0ff008d)) (q (w 0x6c3b8402d8546 0xcc08a84a30f4a 0x7c001838d07b2 0x30c0e7800b0e1a) (w 0xf640e5811e8007 0x78405e80630b92 0xc00481e5043a 0x4061800d0026))))) (q (q (q (q (w 0x153c00785448007 0xec4249858d034a 0x16c406181cf0e1a 0x47c2a6826a801f) (w 0x74412f84ef02d2 0x240f28029043a 0x4c0618003001e 0x3400384030002)) (q (w 0xfc21e859c8007 0x124c32583790716 0x1c000801303ea 0x166a007c003001a) (w 0x14c401680fd004e 0x3c00c84cf0c12 0xe00080130006 0x1174007c1a50a91))) (q (q (w 0x5c042859d044a 0x4c0038003008a 0x13400040038002 0x5e319818e800f) (w 0x1674007849308f6 0xbec17c400f8706 0x694142854107d2 0x3a00cc493096e)) (q (w 0x1e0018013000e 0xa040e9817d04d5 0x146417483e50832 0x3e15a85090a5e) (w 0x1614a800507c5 0x1ec175401b801e 0xb9c007850904c2 0xc1c00282b50a5e)))) (q (q (q (w 0x16bc00981150c8a 0x18e2007c00d002a 0x5ac0f7868302be 0x11741e88043031e) (w 0xba41f282fd023e 0x14bc0f185090a32 0x6ac002801b056a 0x167400780fd0e2e)) (q (w 0x18240068013002a 0x1bc249847b099e 0x1c029804d0016 0x1062002c0010006) (w 0x84a007c08f0502 0x364213836f006a 0x96c0d2817501fa 0x9ac0f1807b0a92))) (q (q (w 0xc0c1ee8159001e 0x9b404c837f077e 0x133c304859d0f6e 0x1304249847b098a) (w 0x5a00dc04d00a6 0x6c2ce87b70032 0x14c026800b000a 0x124c262847b0c96)) (q (w 0x400980070b5e 0x402c8003001a 0xa9400040058006 0x14001800100a6) (w 0x89417c859c800f 0xe2c111821f0242 0x4009800700a6 0xc02c8003000a)))))) (q (q (q (q (w 0x39c00840038002 0x1e076856c800b 0x1672002c0c10009 0xc06d80e1000e) (w 0xddc05440038002 0xeac1d485af0b4e 0x1e38b84cf0c12 0x151c006c1d50c2d)) (q (w 0x9dc291401182ca 0x3400bc021023a 0x133a006c5470022 0x41c011800d090e) (w 0xc00081050026 0x133c3048038801b 0x414010800d002a 0x2006c0030002))) (q (q (w 0xf540004011820e 0x67400e40158006 0x56c0b2811f0086 0x193c1a4852c8033) (w 0x6400b811f049e 0x154c00581010e2e 0xc00680150586 0x41c29880130002)) (q (w 0x408284cf0c12 0x41c031400b8006 0x4009800b0012 0x414018400b8006) (w 0xc010800103ea 0x154082802a801b 0x41e08011001a 0x2c2d7847d09ce)))) (q (q (q (w 0x2e18280030042 0x41c08281010561 0xc000800b0b5e 0x36000861b0017) (w 0x1c2414e87b30651 0x30408387170ef6 0xc0108013000a 0x400580e701c2)) (q (w 0x2c0708007001a 0x143c00040058002 0x10143ea4007800a 0x18cc0c781a90ef6) (w 0x124c23d85b90b22 0x2e38b84c109ee 0xcc413586b70a21 0x841b48081001e))) (q (q (w 0x190c0f840098012 0x32c0d783af053a 0x1dec1b783070012 0x8426084f70746) (w 0x40405d87170016 0x1641c18107000e 0x840008013020a 0x186a003c0050006)) (q (w 0x140008007004a 0x16bc2f483a2800b 0xc08280050d36 0x2) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h29 h31 h45 h48 h55 h59 h62 h71 h80 h109 h112 h125
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u81 := (R (R Z3998 u45 45) u109 109)
  have u93 := (R (R (R Z4055 u29 29) u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u97 := (R (R Z4084 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u114 := (R (R Z4126 u45 45) u109 109)
  have u121 := (R u127 (R u125 (R u93 Z3163 93) 125) 127)
  have u117 := (R u127 (R u125 (R u93 Z3165 93) 125) 127)
  have u53 := (R (R (R Z4128 u45 45) u109 109) u117 117)
  have u57 := (R (R (R Z4130 u45 45) u109 109) u121 121)
  have u113 := (R (R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117) u121 121)
  have good : Claims4 f s2514488 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u82 Z1331 82),(R (R (R Z2804 u114 114) u117 117) u126 126),(R u1 Z8 1)⟩,⟨(R u65 Z446 65),Z1540,Z3434,(R u65 Z446 65)⟩,⟨(R u80 Z806 80),(R (R Z1984 u7 7) u55 55),Z3799,(R u80 Z806 80)⟩,⟨(R u82 Z1115 82),(R u48 Z2241 48),Z3977,(R u82 Z1115 82)⟩⟩,⟨⟨Z158,(R (R Z1392 u95 95) u123 123),(R (R (R u57 Z2933 57) u59 59) u61 61),Z158⟩,⟨Z520,(R Z1768 u33 33),Z3538,Z520⟩,⟨Z917,Z2047,Z3866,Z917⟩,⟨Z1187,(R u63 (R u48 Z2392 48) 63),Z4075,Z1187⟩⟩,⟨⟨(R u71 Z329 71),Z1424,Z3091,(R u71 Z329 71)⟩,⟨Z556,(R u34 Z1814 34),Z3617,Z556⟩,⟨(R Z969 u81 81),(R u34 Z2128 34),Z3901,(R Z969 u81 81)⟩,⟨Z1216,(R (R Z2645 u119 119) u123 123),Z4163,Z1216⟩⟩,⟨⟨(R u71 Z348 71),(R u125 (R u93 Z1480 93) 125),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R u71 Z348 71)⟩,⟨(R u93 Z647 93),(R u34 Z1916 34),Z3719,(R u93 Z647 93)⟩,⟨(R (R Z1044 u17 17) u29 29),Z2198,Z3936,(R (R Z1044 u17 17) u29 29)⟩,⟨Z1264,Z2682,Z1264,Z1264⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1341,(R (R Z2881 u55 55) u64 64),(R u65 Z28 65)⟩,⟨Z455,(R (R (R Z1630 u16 16) u31 31) u64 64),Z3460,Z455⟩,⟨(R u80 Z814 80),(R u48 Z2013 48),Z3823,(R u80 Z814 80)⟩,⟨Z1130,Z2259,Z4030,Z1130⟩⟩,⟨⟨(R u1 Z211 1),Z1398,Z2965,(R u1 Z211 1)⟩,⟨Z530,Z1780,Z3543,Z530⟩,⟨Z935,Z2064,Z3875,Z935⟩,⟨Z1192,(R (R u48 (R Z2458 u16 16) 48) u64 64),Z4108,Z1192⟩⟩,⟨⟨(R u71 Z333 71),Z1429,(R (R Z3096 u59 59) u64 64),(R u71 Z333 71)⟩,⟨Z561,(R u98 Z1836 98),Z3632,Z561⟩,⟨(R u18 Z983 18),(R u98 Z2151 98),(R (R Z3908 u45 45) u109 109),(R u18 Z983 18)⟩,⟨Z1223,Z2653,Z1223,Z1223⟩⟩,⟨⟨(R u80 (R u71 Z384 71) 80),(R u125 (R u93 Z1493 93) 125),Z3318,(R u80 (R u71 Z384 71) 80)⟩,⟨(R u93 Z658 93),(R u98 Z1937 98),Z3759,(R u93 Z658 93)⟩,⟨(R (R Z1072 u81 81) u117 117),(R (R Z2219 u111 111) u123 123),Z3949,(R (R Z1072 u81 81) u117 117)⟩,⟨Z1288,(R Z2697 u114 114),Z1288,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1363 u31 31) u59 59),Z2898,(R u1 Z103 1)⟩,⟨Z495,(R (R Z1654 u95 95) u128 128),Z3488,Z495⟩,⟨(R (R u80 Z825 80) u112 112),Z2021,Z3831,(R (R u80 Z825 80) u112 112)⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),(R u62 (R u48 Z2341 48) 62),(R (R Z4040 u45 45) u109 109),(R (R (R Z1155 u7 7) u31 31) u55 55)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1403,(R u62 (R u57 Z2972 57) 62),(R u71 (R u65 Z231 65) 71)⟩,⟨Z542,(R Z1794 u97 97),Z3561,Z542⟩,⟨Z950,Z2094,Z3883,Z950⟩,⟨Z1200,Z2594,Z4118,Z1200⟩⟩,⟨⟨(R u71 Z340 71),Z1436,(R (R Z3119 u123 123) u128 128),(R u71 Z340 71)⟩,⟨(R Z590 u16 16),(R u98 Z1841 98),Z3680,(R Z590 u16 16)⟩,⟨(R u82 Z1000 82),(R u98 Z2163 98),Z3918,(R u82 Z1000 82)⟩,⟨Z1228,Z2665,Z1228,Z1228⟩⟩,⟨⟨(R u1 Z417 1),(R u62 Z1515 62),Z3327,(R u1 Z417 1)⟩,⟨Z722,(R u98 Z1944 98),Z3763,Z722⟩,⟨(R u18 Z1083 18),(R u48 Z2224 48),Z3957,(R u18 Z1083 18)⟩,⟨(R u18 Z1302 18),(R (R (R u53 Z2721 53) u55 55) u61 61),(R u18 Z1302 18),(R u18 Z1302 18)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z1369,(R (R Z2909 u119 119) u128 128),(R u71 (R u65 Z127 65) 71)⟩,⟨Z513,(R u98 Z1739 98),Z3498,Z513⟩,⟨(R u82 Z906 82),(R u48 Z2029 48),Z3854,(R u82 Z906 82)⟩,⟨(R u71 Z1167 71),(R (R (R Z2378 u109 109) u112 112) u126 126),Z4067,(R u71 Z1167 71)⟩⟩,⟨⟨Z289,Z1413,(R (R (R Z3016 u114 114) u121 121) u126 126),Z289⟩,⟨Z550,(R u34 Z1802 34),Z3582,Z550⟩,⟨Z962,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3895,Z962⟩,⟨Z1212,(R (R Z2620 u55 55) u59 59),(R (R Z4129 u45 45) u109 109),Z1212⟩⟩,⟨⟨(R u71 Z344 71),Z1441,(R u62 Z3195 62),(R u71 Z344 71)⟩,⟨Z615,(R (R (R Z1904 u97 97) u109 109) u117 117),Z3703,Z615⟩,⟨(R u82 Z1012 82),(R Z2191 u59 59),Z3928,(R u82 Z1012 82)⟩,⟨(R u57 Z1239 57),Z2678,(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨(R u1 Z426 1),(R u93 Z1529 93),Z3337,(R u1 Z426 1)⟩,⟨(R u80 (R u71 Z752 71) 80),Z1958,Z3789,(R u80 (R u71 Z752 71) 80)⟩,⟨(R u82 Z1103 82),Z2233,Z3969,(R u82 Z1103 82)⟩,⟨(R u82 Z1323 82),(R u62 (R u53 Z2755 53) 62),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1332 82),Z2859,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z447 65),Z1606,Z3445,(R u65 Z447 65)⟩,⟨(R u80 Z808 80),(R u71 Z1991 71),Z3800,(R u80 Z808 80)⟩,⟨(R u82 Z1120 82),(R u48 Z2242 48),Z3979,(R u82 Z1120 82)⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1393 u95 95) u123 123),(R (R (R u57 Z2934 57) u59 59) u61 61),(R Z190 u66 66)⟩,⟨Z522,(R Z1769 u33 33),Z3539,Z522⟩,⟨Z922,Z2053,Z3868,Z922⟩,⟨Z1189,(R u63 Z2399 63),Z4077,Z1189⟩⟩,⟨⟨(R u71 Z330 71),Z1425,(R (R Z3092 u59 59) u64 64),(R u71 Z330 71)⟩,⟨Z557,(R u98 Z1826 98),Z3618,Z557⟩,⟨(R u18 Z972 18),(R u34 Z2132 34),Z3903,(R u18 Z972 18)⟩,⟨Z1217,(R (R (R Z2646 u113 113) u119 119) u123 123),Z1217,Z1217⟩⟩,⟨⟨(R u71 Z349 71),(R u125 (R u93 Z1482 93) 125),(R (R u62 (R Z3201 u61 61) 62) u64 64),(R u71 Z349 71)⟩,⟨(R u93 Z650 93),(R u34 Z1918 34),Z3722,(R u93 Z650 93)⟩,⟨(R u93 Z1051 93),Z2200,Z3938,(R u93 Z1051 93)⟩,⟨(R u93 Z1267 93),Z2690,(R u93 Z1267 93),(R u93 Z1267 93)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1344,(R (R Z2883 u55 55) u64 64),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z488,(R (R (R Z1631 u16 16) u31 31) u64 64),Z3463,Z488⟩,⟨(R u80 Z815 80),(R u48 Z2016 48),Z3826,(R u80 Z815 80)⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2271 u112 112),Z4035,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z212 1),Z1399,(R u62 (R u57 Z2966 57) 62),(R u1 Z212 1)⟩,⟨Z531,Z1789,Z3553,Z531⟩,⟨Z936,(R u57 Z2067 57),Z3880,Z936⟩,⟨Z1196,(R (R u48 (R Z2459 u16 16) 48) u64 64),Z4110,Z1196⟩⟩,⟨⟨(R u71 Z334 71),Z1430,Z3111,(R u71 Z334 71)⟩,⟨Z563,(R u98 Z1837 98),Z3639,Z563⟩,⟨(R u18 Z985 18),(R u98 Z2154 98),Z3912,(R u18 Z985 18)⟩,⟨Z1224,Z2654,Z1224,Z1224⟩⟩,⟨⟨(R u80 (R u71 Z387 71) 80),(R (R u93 Z1494 93) u95 95),Z3321,(R u80 (R u71 Z387 71) 80)⟩,⟨Z681,(R u98 Z1938 98),Z3760,Z681⟩,⟨Z1076,(R (R Z2221 u111 111) u123 123),Z3950,Z1076⟩,⟨(R u18 Z1290 18),(R Z2699 u114 114),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1364 u31 31) u59 59),Z2904,(R u1 Z104 1)⟩,⟨Z504,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3489,Z504⟩,⟨(R (R u80 Z828 80) u112 112),(R u48 Z2025 48),Z3832,(R (R u80 Z828 80) u112 112)⟩,⟨Z1156,(R u62 (R u48 Z2343 48) 62),Z4044,Z1156⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z1404,Z3007,(R u71 (R u65 Z232 65) 71)⟩,⟨Z545,(R Z1795 u97 97),Z3575,Z545⟩,⟨Z952,(R (R (R Z2111 u97 97) u109 109) u121 121),Z3884,Z952⟩,⟨Z1202,Z2604,Z4120,Z1202⟩⟩,⟨⟨(R u71 Z341 71),Z1438,(R (R Z3120 u123 123) u128 128),(R u71 Z341 71)⟩,⟨(R u80 Z598 80),Z1850,Z3684,(R u80 Z598 80)⟩,⟨(R u82 Z1007 82),Z2166,Z3919,(R u82 Z1007 82)⟩,⟨Z1229,(R Z2670 u50 50),Z1229,Z1229⟩⟩,⟨⟨(R u1 Z420 1),(R u62 Z1516 62),Z3328,(R u1 Z420 1)⟩,⟨(R (R Z747 u16 16) u31 31),(R u98 Z1948 98),Z3764,(R (R Z747 u16 16) u31 31)⟩,⟨(R u18 Z1087 18),(R u48 Z2228 48),Z3959,(R u18 Z1087 18)⟩,⟨(R u82 Z1316 82),(R (R (R u53 Z2722 53) u55 55) u61 61),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1375,(R (R Z2910 u119 119) u128 128),(R u65 Z128 65)⟩,⟨Z517,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3517,Z517⟩,⟨(R u82 Z907 82),(R u48 Z2031 48),Z3858,(R u82 Z907 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R (R Z2379 u109 109) u112 112) u126 126),Z4068,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z293,Z1414,Z3071,Z293⟩,⟨Z551,(R u34 Z1810 34),Z3613,Z551⟩,⟨(R Z964 u81 81),(R u34 Z2119 34),Z3896,(R Z964 u81 81)⟩,⟨Z1213,Z2630,(R (R Z4131 u45 45) u109 109),Z1213⟩⟩,⟨⟨(R u71 Z345 71),Z1442,(R u62 Z3197 62),(R u71 Z345 71)⟩,⟨Z618,Z1905,Z3704,Z618⟩,⟨Z1023,(R Z2193 u59 59),Z3929,Z1023⟩,⟨(R u57 Z1251 57),Z2679,(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨(R u65 Z440 65),(R u93 Z1532 93),Z3339,(R u65 Z440 65)⟩,⟨(R u80 (R u71 Z755 71) 80),(R Z1979 u55 55),Z3792,(R u80 (R u71 Z755 71) 80)⟩,⟨(R u82 Z1109 82),(R u48 Z2235 48),Z3970,(R u82 Z1109 82)⟩,⟨(R u82 Z1325 82),Z2795,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1334 82),Z2878,(R u65 Z24 65)⟩,⟨(R u65 Z450 65),Z1617,Z3447,(R u65 Z450 65)⟩,⟨(R u80 Z809 80),(R (R Z2005 u111 111) u119 119),Z3803,(R u80 Z809 80)⟩,⟨Z1126,Z2252,Z4019,Z1126⟩⟩,⟨⟨Z194,Z1394,(R (R (R u57 Z2935 57) u59 59) u61 61),Z194⟩,⟨Z524,Z1777,Z3540,Z524⟩,⟨Z924,(R Z2059 u112 112),Z3873,Z924⟩,⟨Z1190,(R u63 Z2401 63),Z4103,Z1190⟩⟩,⟨⟨(R u71 Z331 71),Z1426,(R (R Z3093 u59 59) u64 64),(R u71 Z331 71)⟩,⟨Z558,(R u98 Z1827 98),Z3619,Z558⟩,⟨(R u18 Z974 18),(R u98 Z2145 98),Z3906,(R u18 Z974 18)⟩,⟨Z1218,Z2647,Z1218,Z1218⟩⟩,⟨⟨(R (R Z377 u7 7) u16 16),(R u125 (R u93 Z1491 93) 125),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R (R Z377 u7 7) u16 16)⟩,⟨(R u93 Z652 93),(R u34 Z1922 34),Z3756,(R u93 Z652 93)⟩,⟨(R u93 Z1057 93),Z2205,Z3944,(R u93 Z1057 93)⟩,⟨(R u93 Z1273 93),Z2691,(R u93 Z1273 93),(R u93 Z1273 93)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1349,(R (R Z2884 u55 55) u64 64),(R u1 Z91 1)⟩,⟨Z489,(R u80 Z1644 80),Z3465,Z489⟩,⟨(R u80 Z817 80),(R u48 Z2019 48),Z3829,(R u80 Z817 80)⟩,⟨(R (R (R Z1153 u7 7) u31 31) u55 55),(R Z2275 u112 112),Z4038,(R (R (R Z1153 u7 7) u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z213 1),Z1400,(R u57 Z2969 57),(R u1 Z213 1)⟩,⟨Z539,Z1790,Z3559,Z539⟩,⟨(R Z941 u17 17),(R u57 Z2080 57),Z3881,(R Z941 u17 17)⟩,⟨Z1197,(R (R u48 (R Z2460 u16 16) 48) u64 64),Z4112,Z1197⟩⟩,⟨⟨(R u71 Z335 71),Z1432,Z3117,(R u71 Z335 71)⟩,⟨Z564,(R u98 Z1838 98),Z3641,Z564⟩,⟨(R u82 Z997 82),(R u98 Z2157 98),Z3914,(R u82 Z997 82)⟩,⟨Z1225,Z2655,Z1225,Z1225⟩⟩,⟨⟨(R u80 (R u71 Z388 71) 80),Z1500,Z3323,(R u80 (R u71 Z388 71) 80)⟩,⟨(R Z694 u16 16),(R u98 Z1942 98),Z3761,(R Z694 u16 16)⟩,⟨(R u18 Z1077 18),(R (R Z2222 u111 111) u123 123),(R (R Z3951 u45 45) u109 109),(R u18 Z1077 18)⟩,⟨(R u18 Z1293 18),(R u53 Z2707 53),(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1366 u31 31) u59 59),(R (R Z2906 u119 119) u128 128),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z509 u66 66),(R u98 Z1735 98),Z3495,(R Z509 u66 66)⟩,⟨(R (R u80 Z829 80) u112 112),(R u48 Z2026 48),Z3835,(R (R u80 Z829 80) u112 112)⟩,⟨(R u71 Z1158 71),(R u62 (R u48 Z2345 48) 62),Z4046,(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z1407,(R (R (R Z3012 u114 114) u121 121) u126 126),(R u71 (R u65 Z233 65) 71)⟩,⟨Z547,(R Z1796 u97 97),Z3577,Z547⟩,⟨Z960,(R (R Z2112 u97 97) u109 109),Z3885,Z960⟩,⟨Z1210,(R (R Z2615 u55 55) u59 59),Z4122,Z1210⟩⟩,⟨⟨(R u71 Z342 71),Z1439,(R Z3121 u123 123),(R u71 Z342 71)⟩,⟨(R u80 Z608 80),(R u53 Z1868 53),Z3686,(R u80 Z608 80)⟩,⟨(R u82 Z1009 82),Z2170,Z3923,(R u82 Z1009 82)⟩,⟨Z1231,(R Z2671 u50 50),Z1231,Z1231⟩⟩,⟨⟨(R u1 Z421 1),(R u93 Z1527 93),Z3333,(R u1 Z421 1)⟩,⟨(R (R (R Z748 u7 7) u16 16) u31 31),(R u98 Z1950 98),Z3786,(R (R (R Z748 u7 7) u16 16) u31 31)⟩,⟨(R u18 Z1088 18),(R u48 Z2229 48),Z3964,(R u18 Z1088 18)⟩,⟨(R u82 Z1319 82),(R (R (R u53 Z2726 53) u55 55) u61 61),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1389 u95 95) u123 123),(R Z2911 u128 128),(R u65 Z129 65)⟩,⟨Z518,Z1746,Z3521,Z518⟩,⟨(R u82 Z910 82),Z2040,Z3860,(R u82 Z910 82)⟩,⟨Z1182,(R u63 (R u48 Z2388 48) 63),(R (R Z4069 u45 45) u109 109),Z1182⟩⟩,⟨⟨(R Z296 u66 66),Z1418,Z3086,(R Z296 u66 66)⟩,⟨Z554,(R u34 Z1811 34),Z3614,Z554⟩,⟨(R Z966 u81 81),(R u34 Z2122 34),Z3897,(R Z966 u81 81)⟩,⟨Z1214,(R (R (R Z2641 u113 113) u119 119) u123 123),Z4154,Z1214⟩⟩,⟨⟨(R u71 Z346 71),Z1444,(R (R u62 (R Z3198 u61 61) 62) u64 64),(R u71 Z346 71)⟩,⟨Z620,(R u34 Z1906 34),Z3706,Z620⟩,⟨(R u53 Z1027 53),(R Z2195 u59 59),(R (R Z3930 u45 45) u109 109),(R u53 Z1027 53)⟩,⟨(R (R Z1256 u17 17) u29 29),Z2680,(R (R Z1256 u17 17) u29 29),(R (R Z1256 u17 17) u29 29)⟩⟩,⟨⟨(R u65 Z441 65),(R u93 Z1534 93),Z3341,(R u65 Z441 65)⟩,⟨(R u80 Z804 80),(R (R Z1982 u7 7) u55 55),Z3793,(R u80 Z804 80)⟩,⟨(R u82 Z1113 82),(R u48 Z2236 48),(R (R Z3971 u45 45) u109 109),(R u82 Z1113 82)⟩,⟨(R u82 Z1328 82),(R (R (R Z2800 u114 114) u117 117) u126 126),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1337,(R (R Z2880 u55 55) u64 64),(R u65 Z25 65)⟩,⟨(R u65 Z452 65),(R (R (R Z1629 u16 16) u31 31) u64 64),Z3456,(R u65 Z452 65)⟩,⟨(R u80 Z811 80),Z2011,Z3806,(R u80 Z811 80)⟩,⟨Z1129,Z2257,(R (R Z4024 u45 45) u109 109),Z1129⟩⟩,⟨⟨(R u1 Z200 1),Z1395,(R (R (R u57 Z2938 57) u59 59) u61 61),(R u1 Z200 1)⟩,⟨Z529,Z1778,Z3542,Z529⟩,⟨Z926,(R Z2063 u112 112),Z3874,Z926⟩,⟨Z1191,(R u63 Z2402 63),(R (R Z4104 u45 45) u109 109),Z1191⟩⟩,⟨⟨(R u71 Z332 71),Z1427,(R (R Z3094 u59 59) u64 64),(R u71 Z332 71)⟩,⟨Z560,(R u98 Z1828 98),Z3620,Z560⟩,⟨(R u18 Z981 18),(R u98 Z2148 98),Z3907,(R u18 Z981 18)⟩,⟨Z1222,Z2652,Z1222,Z1222⟩⟩,⟨⟨(R (R Z378 u7 7) u16 16),(R u125 (R u93 Z1492 93) 125),Z3317,(R (R Z378 u7 7) u16 16)⟩,⟨(R u93 Z656 93),(R u98 Z1936 98),Z3758,(R u93 Z656 93)⟩,⟨(R u93 Z1063 93),(R (R Z2217 u111 111) u123 123),Z3946,(R u93 Z1063 93)⟩,⟨(R (R Z1285 u81 81) u121 121),(R Z2696 u114 114),(R (R Z1285 u81 81) u121 121),(R (R Z1285 u81 81) u121 121)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1355,Z2897,(R u1 Z102 1)⟩,⟨Z491,(R u80 Z1649 80),Z3467,Z491⟩,⟨(R u80 Z820 80),(R u48 Z2020 48),Z3830,(R u80 Z820 80)⟩,⟨(R (R (R Z1154 u7 7) u31 31) u55 55),Z2329,Z4039,(R (R (R Z1154 u7 7) u31 31) u55 55)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z1401,(R u62 (R u57 Z2971 57) 62),(R u71 (R u65 Z221 65) 71)⟩,⟨Z541,Z1792,Z3560,Z541⟩,⟨Z948,(R (R Z2086 u33 33) u45 45),Z3882,Z948⟩,⟨Z1199,(R u57 (R u53 Z2499 53) 57),(R (R Z4114 u45 45) u109 109),Z1199⟩⟩,⟨⟨(R u71 Z336 71),Z1433,(R (R Z3118 u123 123) u128 128),(R u71 Z336 71)⟩,⟨Z565,(R u98 Z1839 98),Z3642,Z565⟩,⟨(R u82 Z998 82),(R u98 Z2160 98),Z3916,(R u82 Z998 82)⟩,⟨Z1226,Z2656,Z1226,Z1226⟩⟩,⟨⟨Z406,(R u62 Z1513 62),Z3325,Z406⟩,⟨(R Z695 u16 16),(R u98 Z1943 98),Z3762,(R Z695 u16 16)⟩,⟨(R u18 Z1081 18),Z2223,Z3955,(R u18 Z1081 18)⟩,⟨(R u18 Z1299 18),(R u53 Z2719 53),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1367 u31 31) u59 59),(R (R Z2907 u119 119) u128 128),(R u71 (R u65 Z126 65) 71)⟩,⟨Z512,(R u98 Z1736 98),Z3496,Z512⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u48 Z2028 48),Z3837,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u71 Z1161 71),(R (R (R Z2376 u109 109) u112 112) u126 126),Z4048,(R u71 Z1161 71)⟩⟩,⟨⟨Z282,Z1412,(R (R (R Z3013 u114 114) u121 121) u126 126),Z282⟩,⟨Z548,(R u34 Z1801 34),Z3579,Z548⟩,⟨Z961,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3886,Z961⟩,⟨Z1211,(R (R Z2616 u55 55) u59 59),(R (R Z4127 u45 45) u109 109),Z1211⟩⟩,⟨⟨(R u71 Z343 71),Z1440,(R (R Z3122 u123 123) u128 128),(R u71 Z343 71)⟩,⟨(R u80 Z610 80),(R (R (R Z1903 u97 97) u109 109) u117 117),Z3697,(R u80 Z610 80)⟩,⟨(R u82 Z1011 82),Z2179,Z3925,(R u82 Z1011 82)⟩,⟨Z1235,(R Z2673 u50 50),Z1235,Z1235⟩⟩,⟨⟨(R u1 Z424 1),(R u93 Z1528 93),Z3335,(R u1 Z424 1)⟩,⟨(R (R (R Z749 u7 7) u16 16) u31 31),Z1955,Z3787,(R (R (R Z749 u7 7) u16 16) u31 31)⟩,⟨(R u18 Z1094 18),(R u48 Z2230 48),Z3966,(R u18 Z1094 18)⟩,⟨(R u82 Z1322 82),Z2753,(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z1390 u95 95) u123 123),(R u57 Z2922 57),(R u65 Z130 65)⟩,⟨Z519,Z1763,Z3536,Z519⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2043,Z3861,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1184,(R u63 (R u48 Z2390 48) 63),Z4073,Z1184⟩⟩,⟨⟨(R u71 Z328 71),Z1421,Z3087,(R u71 Z328 71)⟩,⟨Z555,(R u34 Z1813 34),Z3616,Z555⟩,⟨(R Z967 u81 81),(R u34 Z2125 34),Z3900,(R Z967 u81 81)⟩,⟨Z1215,(R (R (R Z2642 u113 113) u119 119) u123 123),Z4156,Z1215⟩⟩,⟨⟨(R u71 Z347 71),Z1446,(R (R u62 (R Z3199 u61 61) 62) u64 64),(R u71 Z347 71)⟩,⟨(R (R Z643 u29 29) u45 45),(R u34 Z1910 34),Z3716,(R (R Z643 u29 29) u45 45)⟩,⟨(R u53 Z1039 53),(R Z2196 u59 59),Z3934,(R u53 Z1039 53)⟩,⟨(R u93 Z1262 93),Z2681,(R u93 Z1262 93),(R u93 Z1262 93)⟩⟩,⟨⟨(R u65 Z443 65),Z1538,Z3397,(R u65 Z443 65)⟩,⟨(R u80 Z805 80),(R (R Z1983 u7 7) u55 55),Z3794,(R u80 Z805 80)⟩,⟨(R u82 Z1114 82),(R u48 Z2240 48),Z3975,(R u82 Z1114 82)⟩,⟨(R u82 Z1329 82),(R (R (R Z2801 u114 114) u117 117) u126 126),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)

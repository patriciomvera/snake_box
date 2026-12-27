import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2577808 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 12214640694) (lf 155655) (lf 155655)) (lf 15906349229) (lf 6241755211) (lf 4722875450107926216752)) (node (node (lf 11879456911) (lf 133055537627226) (lf 11879456911) (lf 11879456911)) (lf 133603213598867) (lf 5973385299) (lf 70376529690716)) (node (lf 32437673615379) (lf 106115288703129) (lf 423388948615282714) (lf 3342691)) (node (lf 30239724216359) (lf 576496490592534576) (lf 1941733) (lf 12214255646))) (node (node (node (lf 11208302727) (lf 128655343566906) (lf 11208302727) (lf 11208302727)) (lf 792729753094504590) (lf 14027415751) (lf 63779392733234)) (node (node (lf 7748434236364146507923) (lf 16242221170) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16443154611) (lf 9003002018649834406036) (lf 8658034801)) (node (lf 981886983751221386) (lf 103916399648939) (lf 6241869901) (lf 102264245534736)) (node (lf 7046832169) (lf 1646787) (lf 108807456308923179341512744) (lf 11678277678))) (node (node (node (lf 900812294652559497) (lf 14362001475) (lf 900812294652559497) (lf 900812294652559497)) (lf 62126769446929) (lf 16174948557) (lf 1117027414004498644)) (node (lf 1237015) (lf 101717107859607) (lf 1777753) (lf 3195173)) (node (lf 12953297041) (lf 4362575925) (lf 995415378645057692) (lf 105563317338136)) (node (lf 58827026571307) (lf 963880284776317062) (lf 495454789460115498) (lf 835619))) (node (node (node (lf 918828892453707914) (lf 16644595832) (lf 918828892453707914) (lf 918828892453707914)) (lf 8855301943827363070096) (lf 50033618214931) (lf 576527280542253112)) (node (lf 963870385950048390) (lf 66524279136281) (lf 123709622509781) (lf 3309881)) (node (lf 1368227) (lf 4362592315) (lf 15101305049) (lf 102265050841116)) (node (lf 8633913991695749628042) (lf 15638077641) (lf 132507057873069) (lf 119858445107246)))) (node (node (node (node (lf 1335431) (lf 131953610063926) (lf 1335431) (lf 1335431)) (lf 61026184060971) (lf 5436448781) (lf 132507057856689)) (node (node (lf 1812111379) (lf 15033221216) (lf 1812111379) (lf 1812111379)) (lf 8929061900174174208146) (lf 5973385237) (lf 63778922922044)) (node (lf 50031738740763) (lf 136902151184553) (lf 121510733439131) (lf 3309933)) (node (lf 56628540137479) (lf 12953526449) (lf 57731273252903) (lf 1597470))) (node (node (node (lf 13355835527) (lf 12885450816) (lf 13355835527) (lf 13355835527)) (lf 96218677297294) (lf 114362766901390) (lf 16443662515)) (node (node (lf 10182981059645284720658) (lf 16107044966) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 16443220149) (lf 423386749323591750) (lf 8657969217)) (node (lf 270231922305826828) (lf 846779546229620890) (lf 6510321741) (lf 123154966773776)) (node (lf 11879653543) (lf 1876169) (lf 132506789159081) (lf 12483584058))) (node (node (node (lf 5033517067) (lf 15033172035) (lf 5033517067) (lf 5033517067)) (lf 106114751783081) (lf 14027399313) (lf 2040051)) (node (lf 30238650327047) (lf 12282388631) (lf 66526963769431) (lf 3326245)) (node (lf 15100747921) (lf 4094074909) (lf 6510338079) (lf 119856968712216)) (node (lf 90068884532266470469812234) (lf 7047028807) (lf 129758144512170) (lf 16107044899))) (node (node (node (lf 9731956875) (lf 15369683030) (lf 9731956875) (lf 9731956875)) (lf 63225878470707) (lf 133605092925651) (lf 16712016089)) (node (lf 396347555212083208) (lf 35737953443865) (lf 123709622509721) (lf 3178821)) (node (lf 10773348927599370633250) (lf 4228341815) (lf 1859683) (lf 117658213859356)) (node (lf 7315234859) (lf 1663051) (lf 1067481769849749676) (lf 11677777966)))) (node (node (node (node (lf 1597579) (lf 12482797626) (lf 1597579) (lf 1597579)) (lf 4058562945784431853606) (lf 14027432139) (lf 132506990739632)) (node (node (lf 12013707411) (lf 136354475212896) (lf 12013707411) (lf 12013707411)) (lf 7852171315) (lf 14832804051) (lf 909407)) (node (lf 120407060603019) (lf 9150418326558640242840) (lf 120960977617050) (lf 3252619)) (node (lf 100616656707719) (lf 614467) (lf 495453140528185382) (lf 827422))) (node (node (node (lf 7305658333200028598407) (lf 123158187999296) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 26941189333009) (lf 1712209) (lf 1099011914909499570)) (node (node (lf 117108257235091) (lf 133056611369066) (lf 117108257235091) (lf 117108257235091)) (lf 31339772698647) (lf 119311441748167) (lf 3260675)) (node (lf 414364153013239820) (lf 846779546229620890) (lf 123709890978005) (lf 133050571571216)) (node (lf 12416589993) (lf 1026937276964864194) (lf 1925227) (lf 1597603))) (node (node (node (lf 13624270987) (lf 1597542) (lf 13624270987) (lf 13624270987)) (lf 132503030849681) (lf 132506252353741) (lf 1990839)) (node (lf 100615582834823) (lf 35737953558581) (lf 66526426882073) (lf 3162411)) (node (lf 123155772539024) (lf 106115557187757) (lf 1843297) (lf 128653061865496)) (node (lf 102816082649227) (lf 7047159881) (lf 7584194667) (lf 16643981347))) (node (node (node (lf 11745222795) (lf 133055269191766) (lf 11745222795) (lf 11745222795)) (lf 92487031319405306755432466) (lf 133605361377491) (lf 8658002013)) (node (lf 7969822186296669536392) (lf 94300641436780481642561560) (lf 136903762026649) (lf 3342661)) (node (lf 1417385) (lf 4228309023) (lf 1053967672365564066) (lf 10469818396)) (node (lf 4094009357) (lf 15772262603) (lf 7584210991) (lf 136351119769646)))) (node (node (node (node (lf 1105927) (lf 123157785346106) (lf 1105927) (lf 1105927)) (lf 97318524510375) (lf 14832771277) (lf 1990771)) (node (node (lf 14161207443) (lf 15705350250) (lf 14161207443) (lf 14161207443)) (lf 7852236853) (lf 16443449557) (lf 1056889)) (node (lf 837755303000948874) (lf 279256166205636650) (lf 53332555817037) (lf 85771570872336)) (node (lf 819750800901554310) (lf 1663171) (lf 62129454243913) (lf 16107044894))) (node (node (node (lf 756688309946753158) (lf 128655746220096) (lf 756688309946753158) (lf 756688309946753158)) (lf 35737416605713) (lf 53331750363153) (lf 8121131061)) (node (node (lf 117108525703317) (lf 136355683172466) (lf 117108525703317) (lf 117108525703317)) (lf 279253966913847318) (lf 14430134471) (lf 3178773)) (node (lf 8117414155484147122316) (lf 4362575931) (lf 121510733389981) (lf 10939990040)) (node (lf 15637881001) (lf 12027736542807803314182) (lf 61030076801067) (lf 14631067738))) (node (node (node (lf 15944059559947) (lf 16107724912) (lf 15944059559947) (lf 15944059559947)) (lf 132503030800529) (lf 1728595) (lf 66528305946681)) (node (lf 819738705199775878) (lf 35737953558553) (lf 66526963769417) (lf 3277107)) (node (lf 319523) (lf 106115557138589) (lf 576514084926357592) (lf 10469228572)) (node (lf 6862972516324592599178) (lf 14564270279) (lf 7584194605) (lf 105564793733166))) (node (node (node (lf 360314359609671692) (lf 15369715802) (lf 360314359609671692) (lf 360314359609671692)) (lf 133603213615283) (lf 8043744303020015894674) (lf 8657805373)) (node (lf 50029859676187) (lf 106115288719529) (lf 136903761928345) (lf 3342667)) (node (lf 1876141) (lf 35738222010417) (lf 893029) (lf 136349911810076)) (node (lf 12684992683) (lf 15772246155) (lf 1974385) (lf 13087719478))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15369420854) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15906218125) (lf 7315497035) (lf 4722875450107926020144)) (node (node (lf 14026940559) (lf 136354072559706) (lf 14026940559) (lf 14026940559)) (lf 6863008549520194945170) (lf 7852433491) (lf 70376529690684)) (node (lf 50029859659795) (lf 136902151184565) (lf 423388948615217178) (lf 3211625)) (node (lf 56628540153895) (lf 106115557171377) (lf 2007269) (lf 12482723870))) (node (node (node (lf 13355786375) (lf 131953878499386) (lf 13355786375) (lf 13355786375)) (lf 96768768688294) (lf 14027415695) (lf 63779392602162)) (node (node (lf 1220629) (lf 16643981413) (lf 1220629) (lf 1220629)) (lf 12685090997) (lf 1761367) (lf 8658034785)) (node (lf 1286173) (lf 103916399648923) (lf 51133398229021) (lf 105562780467216)) (node (lf 3825541129) (lf 1679555) (lf 108807751488355205353373736) (lf 12214255651))) (node (node (node (lf 2885787659) (lf 14362894422) (lf 2885787659) (lf 2885787659)) (lf 106114751783085) (lf 14027432081) (lf 1117027414004498612)) (node (lf 30238650343447) (lf 12416639143) (lf 53332287348821) (lf 3227941)) (node (lf 15100780689) (lf 35738221912093) (lf 1008927826794610844) (lf 10201096216)) (node (lf 58827831894059) (lf 1646665) (lf 130307900334283) (lf 1335398))) (node (node (node (lf 1171471) (lf 119861129461846) (lf 1171471) (lf 1171471)) (lf 1466419) (lf 102157552558725185994768402) (lf 576527279736946744)) (node (lf 1253401) (lf 35737953542169) (lf 119311441764505) (lf 3326265)) (node (lf 1400995) (lf 4362592311) (lf 15101305041) (lf 105563585773596)) (node (lf 3288703019) (lf 15638143177) (lf 130307900154029) (lf 123156980039726)))) (node (node (node (node (lf 1597575) (lf 133053121708086) (lf 1597575) (lf 1597575)) (lf 61026184060967) (lf 7315628109) (lf 132507057660081)) (node (node (lf 3422724115) (lf 128657893703776) (lf 3422724115) (lf 3422724115)) (lf 1482805) (lf 6241820693) (lf 1056879)) (node (lf 102814874558611) (lf 136902151184537) (lf 121510733373595) (lf 3342701)) (node (lf 88859811084653856798556166) (lf 106115490054320) (lf 61029808136231) (lf 14362001438))) (node (node (node (lf 11208417415) (lf 13087801408) (lf 11208417415) (lf 11208417415)) (lf 1450033) (lf 13960298638) (lf 16309313747)) (node (node (lf 10182981059645553156114) (lf 16241279078) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 9002857885867424759956) (lf 423386749323591702) (lf 8657838145)) (node (lf 414347110381682700) (lf 103366643826858) (lf 6510321693) (lf 9664512016)) (node (lf 12416524455) (lf 1745101) (lf 1117024664621449384) (lf 12886237248))) (node (node (node (lf 13624254603) (lf 15033983072) (lf 13624254603) (lf 13624254603)) (lf 132503030849705) (lf 16175079633) (lf 2040023)) (node (lf 47832447049751) (lf 12282290327) (lf 53332287348761) (lf 3162407)) (node (lf 15101075609) (lf 4094009373) (lf 6376087639) (lf 123155503644696)) (node (lf 102816082665643) (lf 5973352521) (lf 129758144315562) (lf 16107462768))) (node (node (node (lf 96216999387271) (lf 14362132566) (lf 96216999387271) (lf 96216999387271)) (lf 63225610002451) (lf 133605361361107) (lf 16712016057)) (node (lf 396347555212066824) (lf 66524816023593) (lf 119311441666201) (lf 3227973)) (node (lf 1384611) (lf 4228341807) (lf 63229100089443) (lf 119857237147676)) (node (lf 4094042157) (lf 12175256454401242972170) (lf 1080994217999302828) (lf 128654538260526)))) (node (node (node (node (lf 1335443) (lf 13087752250) (lf 1335443) (lf 1335443)) (lf 4058562945784431853582) (lf 14832738507) (lf 132506990543024)) (node (node (lf 14161191059) (lf 835685) (lf 14161191059) (lf 14161191059)) (lf 4094107701) (lf 16443416787) (lf 909375)) (node (lf 120409073885339) (lf 9150449853405433495704) (lf 120960977551514) (lf 3187075)) (node (lf 100617059360903) (lf 680003) (lf 495452590436827174) (lf 1875998))) (node (node (node (lf 1122313) (lf 12885729344) (lf 1122313) (lf 1122313)) (lf 35737416622097) (lf 53331750395921) (lf 2007157)) (node (node (lf 99516339626131) (lf 136355146301546) (lf 99516339626131) (lf 99516339626131)) (lf 30239992635415) (lf 14564384979) (lf 3285391)) (node (lf 12684861595) (lf 102816283967642) (lf 123709890977997) (lf 136349106503696)) (node (lf 11879653513) (lf 1630279) (lf 61030211084363) (lf 14362001443))) (node (node (node (lf 11476885643) (lf 15704342595) (lf 11476885643) (lf 11476885643)) (lf 132504104607917) (lf 123709085556881) (lf 1761463)) (node (lf 118207768879239) (lf 31339772813337) (lf 66526963769429) (lf 3244331)) (node (lf 123158188490896) (lf 106115557187741) (lf 53332690051161) (lf 131951596797976)) (node (lf 129205167055019) (lf 5973286921) (lf 7315742797) (lf 16644333688))) (node (node (node (lf 11745222791) (lf 136353804124246) (lf 11745222791) (lf 11745222791)) (lf 102816619602099) (lf 120410953375891) (lf 8658001981)) (node (lf 1269787) (lf 106115288719541) (lf 136904298930377) (lf 3293511)) (node (lf 1482921) (lf 4228243487) (lf 1089996469384528034) (lf 128653330300956)) (node (lf 7315365933) (lf 129207314784459) (lf 7449960551) (lf 102266795671606)))) (node (node (node (node (lf 2617319431) (lf 12483076154) (lf 2617319431) (lf 2617319431)) (lf 97318524510351) (lf 15906513101) (lf 64329148424243)) (node (node (lf 12013756563) (lf 16107044965) (lf 12013756563) (lf 12013756563)) (lf 12416622771) (lf 14564368533) (lf 1056881)) (node (lf 981870491076804746) (lf 279256166205636634) (lf 6510321755) (lf 9663922192)) (node (lf 1384489) (lf 1728707) (lf 66527500755017) (lf 16241279006))) (node (node (node (lf 900803498022609030) (lf 131954281152576) (lf 900803498022609030) (lf 900803498022609030)) (lf 62125695672337) (lf 62127843385361) (lf 112434528969722038816768052)) (node (lf 117110136316053) (lf 279253416822489110) (lf 14430134423) (lf 3277077)) (node (lf 10537345169) (lf 4094124085) (lf 123709890928797) (lf 95667712540696)) (node (lf 15637749897) (lf 14430052551) (lf 495455339820105802) (lf 15033172003))) (node (node (node (lf 24740957921293) (lf 16241279043) (lf 24740957921293) (lf 24740957921293)) (lf 132504104607889) (lf 63227757764691) (lf 66527500640313)) (node (lf 963853893275631750) (lf 66524816023607) (lf 53332287234073) (lf 3326259)) (node (lf 352291) (lf 106115557073053) (lf 576514084926357584) (lf 10940022812)) (node (lf 8633913991695816810658) (lf 15638012103) (lf 7315497005) (lf 11677491246))) (node (node (node (lf 360314359609671688) (lf 14630568026) (lf 360314359609671688) (lf 360314359609671688)) (lf 133602810945683) (lf 8929188018558074372242) (lf 7852630077)) (node (lf 50029725442067) (lf 106115288719513) (lf 9150562459341049888920) (lf 3162451)) (node (lf 1876149) (lf 4722659250934311747632) (lf 958565) (lf 286750)) (node (lf 15906218155) (lf 129207314768011) (lf 62129856946257) (lf 117659958689846))))) (node (node (node (node (node (lf 1138823) (lf 12214648886) (lf 1138823) (lf 1138823)) (lf 1433647) (lf 6241787981) (lf 4722875450107657584688)) (node (node (lf 7674638247921714299016) (lf 15033213024) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8929061901273753084066) (lf 6241853525) (lf 70376529559612)) (node (lf 32437673615371) (lf 136901614280857) (lf 423388398255423514) (lf 3342697)) (node (lf 30239724199943) (lf 12953559225) (lf 61029942616163) (lf 12885426206))) (node (node (node (lf 10134610055) (lf 133053390143546) (lf 10134610055) (lf 10134610055)) (lf 96768768688270) (lf 13624729743) (lf 63228495937586)) (node (node (lf 15944596496403) (lf 16644874360) (lf 15944596496403) (lf 15944596496403)) (lf 12416622741) (lf 48934106587207) (lf 8658034753)) (node (lf 51131384569877) (lf 103916399583387) (lf 6241869853) (lf 117657408552976)) (node (lf 7046897705) (lf 1679561) (lf 136905372803273) (lf 12215148598))) (node (node (node (lf 2885804043) (lf 14630469699) (lf 2885804043) (lf 2885804043)) (lf 97318524526737) (lf 15101206729) (lf 1103514964915290292)) (node (lf 47830836387863) (lf 12416639127) (lf 66526426882133) (lf 3260709)) (node (lf 15101075613) (lf 4362575917) (lf 6510338139) (lf 13087473688)) (node (lf 58827026554891) (lf 5436416071) (lf 130307900137643) (lf 15704342563))) (node (node (node (lf 25840603766799) (lf 123159664394326) (lf 25840603766799) (lf 25840603766799)) (lf 32439284441139) (lf 102158438002440724053245970) (lf 16712114409)) (node (lf 48932092846103) (lf 66524816023605) (lf 123709622509769) (lf 3309885)) (node (lf 1466531) (lf 4362592303) (lf 15101272273) (lf 10469531676)) (node (lf 4094009387) (lf 15638012041) (lf 132507057627309) (lf 11677769774)))) (node (node (node (node (lf 1204363) (lf 136351656640566) (lf 1204363) (lf 1204363)) (lf 61026049810471) (lf 6241755149) (lf 132506789224625)) (node (node (lf 5570453523) (lf 131956428636256) (lf 5570453523) (lf 5570453523)) (lf 3825639475) (lf 7852433429) (lf 1056863)) (node (lf 120407060603027) (lf 9150449853405433594024) (lf 120410684874907) (lf 3285391)) (node (lf 100617059377319) (lf 1597507) (lf 495453140528414790) (lf 14630469662))) (node (node (node (lf 13355901063) (lf 117660629778496) (lf 13355901063) (lf 13355901063)) (lf 26941189365777) (lf 13960265870) (lf 16309313715)) (node (node (lf 86321931657363) (lf 16643981414) (lf 86321931657363) (lf 86321931657363)) (lf 1499191) (lf 423386749323493398) (lf 3162371)) (node (lf 414364153013288980) (lf 103366643826842) (lf 6241820701) (lf 128652524994576)) (node (lf 11342766217) (lf 1876173) (lf 1080992018976014504) (lf 1597475))) (node (node (node (lf 10403045515) (lf 1876163) (lf 10403045515) (lf 10403045515)) (lf 106114751783057) (lf 15101206673) (lf 2039991)) (node (lf 100615582834835) (lf 828762948696850582) (lf 66526426882121) (lf 3309863)) (node (lf 15101075601) (lf 95507501207548606221221916) (lf 6376087583) (lf 15369175064)) (node (lf 129204361732267) (lf 7047094345) (lf 129207784521898) (lf 16241279011))) (node (node (node (lf 9731956871) (lf 128657222615126) (lf 9731956871) (lf 9731956871)) (lf 92484965266054652776169490) (lf 120410819158163) (lf 1121530463204868280)) (node (lf 10268893333) (lf 66524816023577) (lf 136904298930389) (lf 3260741)) (node (lf 1417379) (lf 4228341791) (lf 106993846205060452603936802) (lf 123155772080156)) (node (lf 3288702989) (lf 12175328511995280900106) (lf 7584211051) (lf 131953073193006)))) (node (node (node (node (lf 1597587) (lf 117660227125306) (lf 1597587) (lf 1597587)) (lf 4058562945784431820814) (lf 15906480331) (lf 132506722107568)) (node (node (lf 10403111059) (lf 1876070) (lf 10403111059) (lf 10403111059)) (lf 3825639445) (lf 14295916693) (lf 778303)) (node (lf 120409073868947) (lf 9150449853405299277976) (lf 120410617757850) (lf 3219847)) (node (lf 783718705347707014) (lf 811075) (lf 1908841) (lf 835614))) (node (node (node (lf 22541666230281) (lf 15369502784) (lf 22541666230281) (lf 22541666230281)) (lf 62126769446959) (lf 62127843418129) (lf 8121131123)) (node (node (lf 117110136283283) (lf 133057014022256) (lf 117110136283283) (lf 117110136283283)) (lf 279253966913945638) (lf 14564384967) (lf 3326211)) (node (lf 14832345243) (lf 1548349) (lf 123709890977949) (lf 85772107743256)) (node (lf 15637815465) (lf 56630687899719) (lf 61030211084331) (lf 14362632278))) (node (node (node (lf 13624369291) (lf 15705071722) (lf 13624369291) (lf 13624369291)) (lf 132503030833297) (lf 132506252353737) (lf 136355683942582)) (node (lf 118209782145171) (lf 66524279136309) (lf 53332287332377) (lf 3326251)) (node (lf 123158188458128) (lf 103916399665309) (lf 53332690051153) (lf 133051108442136)) (node (lf 129204361715851) (lf 7047028745) (lf 7315742765) (lf 100067235512366))) (node (node (node (lf 783705509597364358) (lf 123159932829786) (lf 783705509597364358) (lf 783705509597364358)) (lf 100617462112403) (lf 133605361344659) (lf 8657936477)) (node (lf 17044376608787) (lf 101717107974297) (lf 123709622395033) (lf 3342663)) (node (lf 1876137) (lf 1581121) (lf 827491) (lf 131951865233436)) (node (lf 7315234829) (lf 15772377291) (lf 7449960495) (lf 105565330604086)))) (node (node (node (node (lf 4765048839) (lf 15369453626) (lf 4765048839) (lf 4765048839)) (lf 97318524477583) (lf 15906611405) (lf 63228563054643)) (node (node (lf 14161240211) (lf 16108003440) (lf 14161240211) (lf 14161240211)) (lf 12685058227) (lf 16443482325) (lf 1056865)) (node (lf 981886983818403986) (lf 279256166205571098) (lf 53332555816989) (lf 95667175669776)) (node (lf 3825541159) (lf 1859779) (lf 66527500754985) (lf 16643981342))) (node (node (node (lf 900812294115631238) (lf 133053792796736) (lf 900812294115631238) (lf 900812294115631238)) (lf 35737416572945) (lf 62128917192721) (lf 134706483601589)) (node (lf 810733705035423890) (lf 101717107957927) (lf 14430036119) (lf 3326229)) (node (lf 12953297049) (lf 4094124077) (lf 123709890863261) (lf 100065759117336)) (node (lf 8560118009301034123400) (lf 13490512007) (lf 495455339820105770) (lf 15033720928))) (node (node (node (lf 42333143965709) (lf 16241942642) (lf 42333143965709) (lf 42333143965709)) (lf 7084346957107568115856) (lf 63228026200147) (lf 576527280542384216)) (node (lf 963870386017198226) (lf 31339772715033) (lf 66526963769369) (lf 3211577)) (node (lf 417827) (lf 851282596235411612) (lf 576514084926324816) (lf 95667980976156)) (node (lf 8633859947400709554314) (lf 13490512009) (lf 110016382146554406048989228) (lf 13087653934))) (node (node (node (lf 360314359609655304) (lf 128657491050586) (lf 360314359609655304) (lf 360314359609655304)) (lf 102816619585683) (lf 8929206032956583854226) (lf 7852499005)) (node (lf 50029725442059) (lf 136902151184567) (lf 1794139) (lf 3318163)) (node (lf 1026919682631073954) (lf 576496490592567352) (lf 1876195) (lf 1335326)) (node (lf 12685025453) (lf 8634058123378647646346) (lf 62129856946225) (lf 119858981978166))))) (node (node (node (node (node (lf 1204359) (lf 128655075131446) (lf 1204359) (lf 1204359)) (lf 26941189349415) (lf 7315529805) (lf 132507057856721)) (node (node (lf 1204243) (lf 15369764960) (lf 1204243) (lf 1204243)) (lf 8929043885775664726162) (lf 7852466261) (lf 70375992688700)) (node (lf 50029859659787) (lf 106115288604825) (lf 121510733439179) (lf 3244397)) (node (lf 56628540203047) (lf 12953559217) (lf 61029942616135) (lf 548894))) (node (node (node (lf 11208351879) (lf 136351925076026) (lf 11208351879) (lf 11208351879)) (lf 96768768655502) (lf 13960298694) (lf 16443662547)) (node (node (lf 29139004497941) (lf 15704342630) (lf 29139004497941) (lf 29139004497941)) (lf 12685058197) (lf 52232775721031) (lf 8657969249)) (node (lf 51131384569869) (lf 102816351084699) (lf 6510321749) (lf 119856431841296)) (node (lf 7046766601) (lf 1745097) (lf 136905372803241) (lf 12482723875))) (node (node (node (lf 2885902347) (lf 14631329882) (lf 2885902347) (lf 2885902347)) (lf 132503030849709) (lf 16174948553) (lf 1117027413064843444)) (node (lf 47832447000599) (lf 12282388647) (lf 53332287348809) (lf 3309861)) (node (lf 12953264273) (lf 4362575901) (lf 6510338135) (lf 117657945423896)) (node (lf 90068884478223274941366282) (lf 5973286983) (lf 129758144512202) (lf 15704809578))) (node (node (node (lf 96216999387275) (lf 14362124374) (lf 96216999387275) (lf 96216999387275)) (lf 63225610018867) (lf 120410953392339) (lf 16712114393)) (node (lf 396347555212083220) (lf 66524279119897) (lf 136904298930391) (lf 3350935)) (node (lf 1859747) (lf 4362592287) (lf 123709823844560) (lf 13087506460)) (node (lf 3020251149) (lf 8560262142083443769480) (lf 1080994218402152620) (lf 15369355310)))) (node (node (node (node (lf 1335435) (lf 105565599039546) (lf 1335435) (lf 1335435)) (lf 2287612463763440320526) (lf 7315496973) (lf 132506990739664)) (node (node (lf 10403094675) (lf 133055940280416) (lf 10403094675) (lf 10403094675)) (lf 4094074931) (lf 14564368595) (lf 1056831)) (node (lf 102814874558603) (lf 9150449853405433594008) (lf 120960977617098) (lf 3309941)) (node (lf 96218610196615) (lf 581699) (lf 495453140528414758) (lf 15033171998))) (node (node (node (lf 13356032135) (lf 119859653066816) (lf 13356032135) (lf 13356032135)) (lf 35737416622121) (lf 13557612686) (lf 16309182643)) (node (node (lf 99516071190675) (lf 131957099724906) (lf 99516071190675) (lf 99516071190675)) (lf 31339772796967) (lf 423386199232135190) (lf 3187075)) (node (lf 414364153013288972) (lf 103366643761306) (lf 6241755165) (lf 131951059927056)) (node (lf 15637749927) (lf 1876181) (lf 1117020815994978472) (lf 1335363))) (node (node (node (lf 11476787339) (lf 835651) (lf 11476787339) (lf 11476787339)) (lf 132504104607919) (lf 16174948497) (lf 1990871)) (node (lf 118207768879251) (lf 1515577) (lf 48934106505241) (lf 3326247)) (node (lf 105563586494608) (lf 106115557187765) (lf 6376054815) (lf 10201382936)) (node (lf 129205167038635) (lf 5436416009) (lf 1941613) (lf 16241680498))) (node (node (node (lf 11745239183) (lf 131955757547606) (lf 11745239183) (lf 11745239183)) (lf 92487031301390908245950482) (lf 133604958691475) (lf 8658002029)) (node (lf 10268893321) (lf 66524279021593) (lf 123709622493337) (lf 3293509)) (node (lf 1482915) (lf 4228309039) (lf 106994141370980030466244642) (lf 15369207836)) (node (lf 7315267629) (lf 14698520779) (lf 7584211047) (lf 133052584837166)))) (node (node (node (node (lf 873787397950750854) (lf 119859250413626) (lf 873787397950750854) (lf 873787397950750854)) (lf 4058562945234340462606) (lf 13758980237) (lf 1085497268139327664)) (node (node (lf 12013723795) (lf 15704342629) (lf 12013723795) (lf 12013723795)) (lf 7852204085) (lf 14832836821) (lf 70376126922814)) (node (lf 120409073868939) (lf 1531963) (lf 1810525) (lf 83572547584016)) (node (lf 819747502366670982) (lf 1630403) (lf 66528037642343) (lf 15704342558))) (node (node (node (lf 40133852274697) (lf 12885737536) (lf 40133852274697) (lf 40133852274697)) (lf 62125695688721) (lf 62128917192777) (lf 8121131093)) (node (node (lf 99516339658901) (lf 136355548954736) (lf 99516339658901) (lf 99516339658901)) (lf 279253966913945622) (lf 14564384919) (lf 3350935)) (node (lf 14832607389) (lf 35738222026781) (lf 121510733455517) (lf 10200793112)) (node (lf 12416524425) (lf 56630687883271) (lf 59930564976683) (lf 14630469667))) (node (node (node (lf 13624500363) (lf 16107044931) (lf 13624500363) (lf 13624500363)) (lf 132504104607913) (lf 8855446076609772716176) (lf 2039929)) (node (lf 118209782145159) (lf 35737953558569) (lf 66526426865689) (lf 3162419)) (node (lf 1335331) (lf 103916399599773) (lf 4722803383716721393744) (lf 136349643374616)) (node (lf 129205167022219) (lf 14027399367) (lf 7584194637) (lf 102266258800686))) (node (node (node (lf 1187857) (lf 14630559834) (lf 1187857) (lf 1187857)) (lf 102816485367955) (lf 8929206034056162730178) (lf 8657936445)) (node (lf 32437673631771) (lf 136901614297269) (lf 136904298930329) (lf 3162443)) (node (lf 1482925) (lf 35738356260921) (lf 860261) (lf 133051376877596)) (node (lf 11879686315) (lf 14698504331) (lf 7449927727) (lf 12214362166)))) (node (node (node (node (lf 9597689991) (lf 12483084346) (lf 9597689991) (lf 9597689991)) (lf 96218744414351) (lf 15906480269) (lf 63779392733266)) (node (node (lf 14161436819) (lf 16241279077) (lf 14161436819) (lf 14161436819)) (lf 12148170901) (lf 14832803989) (lf 1056833)) (node (lf 981886983818403978) (lf 279255615845777434) (lf 6241869909) (lf 100065222246416)) (node (lf 3825606697) (lf 11953940565911115726914) (lf 66528037642281) (lf 11677319203))) (node (node (node (lf 900812294652502150) (lf 136352327729216) (lf 900812294652502150) (lf 900812294652502150)) (lf 62126769446953) (lf 15101206733) (lf 136905641074869)) (node (lf 954848893111279762) (lf 12416639155) (lf 972895731106496662) (lf 3178789)) (node (lf 15100780697) (lf 4094124061) (lf 1008927827197329612) (lf 102264782405656)) (node (lf 1400875) (lf 14430036103) (lf 495455339819909162) (lf 1876131))) (node (node (node (lf 918828891648401546) (lf 16643981379) (lf 918828891648401546) (lf 918828891648401546)) (lf 8855234388183685070992) (lf 63228026216531) (lf 576527280542384184)) (node (lf 963870386017198214) (lf 66524279136297) (lf 66526426767385) (lf 3277113)) (node (lf 811043) (lf 864795044384964764) (lf 576514084792107088) (lf 100066027552796)) (node (lf 8633913990596238000266) (lf 14564335817) (lf 132507057873101) (lf 117659421818926))) (node (node (node (lf 9731956873) (lf 131956025983066) (lf 9731956873) (lf 9731956873)) (lf 133603213631667) (lf 1744981) (lf 7315628093)) (node (lf 50031738724379) (lf 101717107875993) (lf 423388948615282762) (lf 3309923)) (node (lf 1368103) (lf 576496490592567344) (lf 1908965) (lf 11677319198)) (node (lf 15906250925) (lf 5436448843) (lf 4722875450107926216784) (lf 123157516910646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22ee11b82410fb1 0x22ec38e82350e45 0x1fa4037872a9177 0xec245ec5ef0be2) (w 0xf5c21548bf87be 0x22ec30248c1885e 0x22a42f887e89187 0x17bc2fb87ec918b)) (q (w 0x8cc1c048c5918a 0x23260c38592918f 0x232e44485971121 0x1d2466c4dd0e9d) (w 0x233444448cf809e 0x9041c048cd915a 0x234e084881891a3 0x1972275c4eb0761))) (q (q (w 0xbb41c048d58b2e 0x23662a4855c91af 0x236e43d8109103d 0x2376454843d0e55) (w 0x1a5a46fc43d0e35 0x5fc2c748e18bde 0x23961fa850e91c7 0x239e0128051002d)) (q (w 0x23a62168411117d 0x110e22184490761 0x842224c1d30451 0x10c42ae48eb830e) (w 0x23be13f832a91db 0x1dd2478c2350701 0x165432e48f3866e 0x23de21e855c91eb)))) (q (q (q (w 0x1e1247cc36b0fb1 0x22a247dc7f506e2 0x10ba47ec5ed0be6 0x165c46148e991d2) (w 0x15142a4878c9187 0x21d42a6878e91ff 0x70c10948ff91fe 0xd941b087d69203)) (q (w 0x59414080169207 0x1b5e38986d6920b 0x9be0b4826f0d7e 0xdea483c3db0b5d) (w 0x8d4108437b8672 0x242e2cb85909213 0x1a64486c5970cc5 0xf5c22083b0921f))) (q (q (w 0x89402885ca9223 0x245619c837c9227 0x245e09e813f1061 0xdfa48cc44b0c1d) (w 0xc040be491b86ce 0x210c3da8016923b 0x24861b0837e923f 0x1e32491c5490ab5)) (q (w 0xda43c149258a96 0x4340888016924f 0x204c3d488171253 0x211c3dc80169257) (w 0x44c085810f0f73 0x1eac00b492b9256 0x212c00b492d9056 0x1ea400b492f8f7a))))) (q (q (q (q (w 0x1adc37847a99026 0xec2498c6c9073e 0x2472499c533088a 0x138c275491d860e) (w 0x20c42a3882c89c7 0x47c006811c89d7 0x47e21f83b0823b 0x5408c4935906a)) (q (w 0x153c41649378022 0x1efc00b49398f0a 0x143a49dc3b10f7f 0x224249ec3990736) (w 0x9a415d493f8cc2 0xd841b687849283 0x38604a80e09287 0x1e963fc87a5002d))) (q (q (w 0x20b43fd82db10e5 0x1fec264880c928b 0xb6c44849478ffe 0x1b024a4c7ff1062) (w 0x1b760b486dd0e2a 0x252e1a7824902f9 0x1f7a4a6c5310761 0x205443487b51296)) (q (w 0x1acc36c494b83fa 0x5f2359c6c504e2 0xe7a3dac8690f6a 0xb2c114494f8dd2) (w 0x5a435b86c892a3 0xe7c14a86f10d6f 0x254e1b187808d93 0x25562a785470f1d)))) (q (q (q (w 0xd441c581f70655 0x1f8c0e8892e92af 0x256e0e9822292b3 0xe2a4aec1d30b95) (w 0x1a6441f495f849e 0x117c28049618d3e 0x1a7434c889092c7 0x259e34d875292cb)) (q (w 0x25a63bf854f0fbd 0x10b4213805100e9 0x25b61cb83c092d7 0x25be3c9854f10d1) (w 0x21624b8c4ad0fbd 0x1f5a4b9c8510bde 0x1e0a4bac77f06da 0x25de4ba837306d6))) (q (q (w 0x218a492c9250f15 0x2496492854f0a9a 0x210a4bcc3f70a1d 0x21ea4bdc7890a9e) (w 0x25fe455897d88be 0x1dfa4c0c3470eb9 0x1f624c1c78506ca 0x260e4c1836706e6)) (q (w 0x91c30981fb0445 0x153444149858896 0x153c43949878f3a 0xd9c1c049898f3a) (w 0x1e843ee80169317 0x21942a4878a931b 0x15243ca498f92aa 0x15ac3cb49919112)))))) (q (q (q (q (q (w 0x15ac44549938f36 0x264c2a4888f132b 0x1d64295855e932f 0x152444349998f1e) (w 0x15243be499b8f26 0x744112499d8f7a 0xdcc10a499f80e2 0x244648886149343)) (q (w 0x18520cac1610329 0xf842d749a3835e 0x22ba4d2c6130c22 0x89a4d3c5f30bde) (w 0x1dc24d4c18d0492 0x26ae40f879501ee 0xd3c4d6c2730655 0xf7c1f18614935f))) (q (q (w 0xf7c20884569363 0x1fb24d9c42d085e 0x1faa4dac8af0bea 0x26d64da85f10bda) (w 0x26de3ef84c90fe1 0x26e63b6852510e9 0x26ee0fc82010b95 0x26f62c0841b0bd5)) (q (w 0xae24dfc6350cc1 0xd1c1be49c1818e 0xc724e2c76d1387 0xc3a4e3c33f0386) (w 0xc42187c31302e6 0x231a189c17102ee 0x14524e4c6950d1a 0x27124e5c3e908b2)))) (q (q (q (w 0x272439489c58276 0x27124e6c6950d1a 0xcba4e2c6950d1a 0x106c2f481130396) (w 0x223430a861111fe 0x9042ca88190eda 0xcd419c83470456 0x1ca41be83810cbe)) (q (w 0xc3c4e687e3138a 0xb3c34a868d1062 0x223c31a8653110e 0x22444aa88650c9e) (w 0xcbc04d8286938b 0x19410b49cd8656 0x6fc0e587e3030e 0x1ef434a8691139a))) (q (q (w 0xc6a4e7c8890ffe 0x274e19f89d184d2 0x1db44e7881901ee 0x245c180891d0f1e) (w 0x1ffc44387bd0d2a 0x245e1c28375111e 0x222448ec56b0c41 0x273e44886351116)) (q (w 0x245c47f811302a1 0x130425f491780ee 0x10bc015850d127e 0x24bc03783bf044e) (w 0x23fc189811503ba 0x14c48b8729028e 0x9a440c832d0656 0xe241c289cf04c6))))) (q (q (q (q (w 0x1ef4167868d138a 0x223c31a86530ffe 0x22444aa88650c9e 0x24fe2e885bc922f) (w 0x106c2f449558d22 0x5d40dc86150c22 0x106c2d78614938b 0x5ec4d285e9074a)) (q (w 0x273e32989c5061a 0x10b24eac3bf0859 0x45400b83bf00e6 0x275e2a488ff0f12) (w 0x17444ecc5970bfd 0x26444eec79913b7 0x277e348868d0f2e 0x26444c9893f0f31))) (q (q (w 0x6fc2a486910f2e 0x119c25f49e18c9e 0xec427180d3077e 0x4542238441002e) (w 0x7744eb88ff0f12 0x5ec151832d00a6 0x15244e781b1061a 0x194c1878163122e)) (q (w 0xc324ebc91713c2 0x237a4f0c17102ee 0x1e743cc89df00de 0x6ac0ee89cf044e) (w 0xa1c186800d0362 0x245c2a489d70536 0x194c4f0864f02c6 0x145425c842e861b)))) (q (q (q (w 0x15c02788df91fe 0x278418681df00a6 0xc364c781630ca6 0x14ac4e7c3470d09) (w 0x109427184be93af 0x11cc067851507de 0x1dfc4e4871a93c7 0x279e039806d13cb)) (q (w 0x5c034807113c9 0x27963c489e313ce 0x12fc4f4c4590c3d 0x1e6c31a83bf01a6) (w 0x27ae3c484e30c9e 0xa6c142835f1399 0xec405885370142 0x33c28884bf0776))) (q (q (w 0x138c4f5801708e6 0x23fc46f83f707de 0x15243c4899d1336 0x27944c7864f0ca6) (w 0x26744cd88ff059e 0xa164c785490f0a 0x275a4e6c54913cd 0xfbc4f549e58d1a)) (q (w 0x24a41df89cd085e 0x18d414289e50eb2 0x27844c889930f36 0x1e14329864f061e) (w 0x23fc4cd899d0f12 0xb3c186879d131e 0x1982142c9170a92 0xc3e39b830d89ba))))))) (q (q (q (q (q (q (w 0xefc21783ef13d6 0x193c3cd86350d1a 0x174434049cd8a92 0x10b4223879913c3) (w 0x145c29b83b10776 0xfbc00b84730a22 0x273449488df07ee 0x26744cd88ff0d1a)) (q (w 0x193c3cd86350f12 0xc3a46fc549131e 0x1a341fb801713c6 0x2772187c5490f12) (w 0x106421883b1088e 0x27363c486910d1a 0xc3c4eec9e90a29 0x1e6c31a87891252))) (q (q (w 0x27324f2c5490c9e 0x1454289842708ce 0xf9c23383b0939b 0x197c2608595097e) (w 0x1a341f784230cc2 0x9a431049e78f12 0x44c4f7c78313db 0x7c01289e7139a)) (q (w 0x23fc46f89e5077e 0x194c3c0899d1336 0x193c3cd86351322 0x150a46fc549131e) (w 0x12fc28784970832 0x94213861f08b2 0x23fc0268075077e 0x12e428a49e5931e)))) (q (q (q (w 0x1b44f249cd939a 0x2674026801700e6 0x27b43c181150f12 0x194c3c0864f0f36) (w 0x10ba4f2c8ff131e 0x279408b8017077e 0x266c47f89cd022a 0x1e0c4c88789133a)) (q (w 0x193c3cd863513da 0x27364c786530f02 0x1cdc21884dd0abd 0x1a341df89eb085a) (w 0x5f24f2c52b0a92 0xa8c1c189df138a 0x33c04b8313065a 0xa1421684bf0862))) (q (q (w 0x11cc2888543092e 0xfbc4f28017022a 0x27341fb87891336 0x1d644f68783133a) (w 0x18d4167879711be 0x193c4c9879b0f3a 0x263c32987811322 0xa1647f89170a92)) (q (w 0x2841c1c2630c41 0x150c24f8285097a 0x5c23981150a22 0x1e244ce899b13ca) (w 0x1e6c31a89ed0f06 0xfbc1fb86530f02 0x264c46f8759139a 0x1e5c4c789910c9e))))) (q (q (q (q (w 0x245c2a482cf0f3a 0x454187428591fe 0x7c4f3430f800e 0x1094187801711ce) (w 0x1e0c4e683f7050a 0x1e6c31a88df13da 0x193c3c089911326 0x26743cb87890ca6)) (q (w 0x1e744c788ff1336 0xa1648b8549059e 0x10b224fc497097d 0x193c45a48e78862) (w 0x15fc483491790de 0x277e2c085e8920f 0x279e435864f1155 0x27ae348868d13b5))) (q (q (w 0x27c614d82a30659 0x85a4f9c33f0d0d 0x27d634a86910386 0x263a4fbc1f903b9) (w 0xa1614289f98c96 0xcb4199804f13ed 0x27ee38986ac93ef 0x27f60b480030d7e)) (q (w 0x197a0e2c1c1038a 0x71410b49ff8b2a 0xd3c0be819b1403 0x20c44ab81dd0656) (w 0x6403687291392 0x13447f8115125e 0x9ac133881913ee 0x1ef4443888f13ea)))) (q (q (q (w 0x1a543488849110a 0x5741028063050a 0x1b400b4a0384c6 0x26743c4871b022a) (w 0x1e0c199804d11fe 0x640e24a058a92 0x134102878700ea 0x6fc131815d0666)) (q (w 0x281e2a48782838b 0x8c450387910389 0x8540df8a0500ee 0x27d41358267042e) (w 0x98c03186950d22 0x280c2a4879b0a92 0x222c2a48796838b 0x193c4c741c5838a))) (q (q (w 0x108c30a41c5838a 0x280e31a879c93eb 0x71634a81c50569 0x27b44e6830f140d) (w 0x1c446f8635002e 0x1dfc3ce879b00e6 0x23fc2a487970f12 0x193c325899d1336)) (q (w 0x30c15c430f931e 0x1a5408a89e30e96 0x27b440c48df9096 0x1c449788df139b) (w 0x2244447863500e6 0x265c18787e30f1e 0x23fc4cd864b0c9e 0x22320e2c1c5131e)))))) (q (q (q (q (q (w 0x7e44aa85e90c26 0xcb419981bf0436 0x188413182691032 0x266c28a83ef0846) (w 0x192c44886351116 0x1cc4978473111e 0x265c18787e300e2 0x61c4c788ff0c9e)) (q (w 0x274c40c48df838a 0x255649481150eda 0x1c449788df01e6 0x212c3f1888f00e6) (w 0x26743278997061e 0x7140c3898f11fe 0x1e020e2c9910d2a 0x15240e2830f8ca6))) (q (q (w 0x194c4c748df931e 0x7160e288df0ffe 0x85246fc2e10e95 0x6450049d38456) (w 0x9ac40c8115002e 0x18c34a869104d2 0x212c44288490f76 0x2806310804d0f7a)) (q (w 0x212c34a8955125d 0x28024aac0f30f7a 0x255403987e3030e 0x20624aac56b009a) (w 0x1884131826913ee 0x27de445856b0f7a 0x27dc0398071125d 0x1d2c47f895513c6)))) (q (q (q (w 0x18d416f82d505c2 0x1ffc4488889111e 0x263c329864b0c9e 0x71442588871116) (w 0x1cdc4f1801685ab 0x1c44cd899d0f12 0x5c08a89ee92ab 0x23fc4ce878912aa)) (q (w 0x25562a4807300e2 0x1a344f7c3350d09 0x27dc4e9838a93ef 0x61c09e87590a56) (w 0x1a443bf87850e6e 0x152403182850d2a 0x195c32a895505b6 0x7141708619055a))) (q (q (w 0x7164c8856b05aa 0x22b4142c64b10d5 0x263c325879c92ab 0x7160e282d50a92) (w 0x274e45982db1071 0x1e5c0e289f91405 0x21c20e2c2d50a92 0x21ca4fbc6490c96)) (q (w 0x27e64fb88b90c9e 0x7144c7864f0f35 0x21c20e2c2d50a92 0x202a500c7fb0ca2) (w 0x280650086530c9e 0x1a12502c2630599 0xc3c4c74a07867e 0x71616a8549038a))))) (q (q (q (q (w 0xb5635786ad0005 0x10bc21583d712d9 0xd440fb838a861f 0xaea0f0c1e103ba) (w 0x10f430146ad84c6 0xc36170830c8d5f 0x1a12504c24f0c29 0x17443434a0b8c6a)) (q (w 0x283e016842c941b 0xc62508c6350c45 0xb8415c4a1384d2 0x6fc18e4a158d2a) (w 0x7dc0ef4a17844a 0x150a50cc229044e 0x98c15b4a1b8922 0x5840b18228943b))) (q (q (w 0xb6c3ab4a199432 0x15ac2e04a1f85b2 0x95c1ae838a9443 0x28960b881731447) (w 0x289e41381c30fe1 0x28a63ea82db0fb1 0xe0c34689ef0659 0x27a21c1c5110a2e)) (q (w 0x223c32588910c6a 0x237c33049ef8c9e 0x237e42584c109c6 0xb843f181870571) (w 0x34c015874b0452 0x6fc46f84bf0182 0x1a54348868d0b82 0x224431a86530ffe)))) (q (q (q (w 0xfa4327888f0c96 0x10bc1f783bf085e 0x45408b892f077e 0x192c44886350706) (w 0x27344f7864f111e 0x1ffc448888f0c6a 0x192c32981c51116 0x193c4cb899b11fe)) (q (w 0x198246fc98f1322 0xfbc4f249cd85c2 0x5c3ac83bf085e 0xe0c08a8113022e) (w 0x23fc31082690f06 0x194c3c0899d1336 0x192c3ce86350f12 0x27a432785490f36))) (q (q (w 0x15243ce879b0c6a 0x193c4c8899711be 0x7160e2898f0c96 0x44c494807303b1) (w 0x15542a985131332 0x18d434686810a2e 0x173c3cd864b0f3a 0x173402785c703f6)) (q (w 0x1e242b988ff07ea 0x193c4cd899d0a92 0xec22a9c1c5131e 0x109c2f58555888e) (w 0x144c25c8467083a 0x25400b48df8a2a 0x61c10b4929804a 0x265e28b86809323)))))))) (q (q (q (q (q (q (q (w 0x10bc4ccc4b90a1e 0x171c31a85cf0aa6 0xfd42b9879d0f36 0x26743c4864b0c9e) (w 0x1a344c788ff1336 0x1a1a2a9c549038a 0x15f42b9499b8b9e 0x14ac340499d82ce)) (q (w 0x14c02a85cc93cb 0x28ae2e7868293df 0x172a516c3f5085d 0x223a517c1bf1336) (w 0x192c32788910c6a 0x28c434689989463 0x23fc1fa85c70b9e 0x154c425864f133a))) (q (q (w 0x143a4ccc1c5131e 0x111c1d88467093e 0x109c494841b137a 0x171c0fd8999085e) (w 0x26744f783f50b9a 0x212c0e2898f0c9e 0x23fc2a988870f7a 0x171c0fd88de893f)) (q (w 0x193c4ce83f50b9a 0x221c47f849f0f7b 0x7162a981c51096 0x127e02780510b99) (w 0xe020e2c1c5131d 0x18cc310455385b6 0x23fe017822691bf 0x8924c7c33706f9)))) (q (q (q (w 0x9a415a499983a6 0x28ce16d87849463 0x28d6326864b0ff5 0x28de41582db10c1) (w 0x15ca51cc2690c49 0x19442b94a3b8c92 0x4542398514947b 0x1a543488990947f)) (q (w 0x290e0c382149483 0xb84522c0c3056d 0x138c06784be948f 0x9a415b4a49802a) (w 0x293612787989497 0x293e3f185490efd 0x892528c1150a21 0x892529c1f903fa))) (q (q (w 0x295e0cb8a558352 0x296650c80530451 0x11ea52dc46b0a1d 0xbe41c54a5d8926) (w 0x2986223842c94bf 0x298e4aa856b13f1 0x157a532c9e90a21 0x1a442e0455f887a)) (q (w 0x29a619a837e94cf 0x1452535c5cf0c1d 0x1bea536c3990736 0x29be37486fb8e26) (w 0x1bda533c3e914cd 0xfac37486f78e26 0x14c449943eb873e 0x29c622585669267))))) (q (q (q (q (w 0x198a539c3f50a29 0x1a344684a758b2a 0x8ac30148d18d2a 0xf741ed81bc94ef) (w 0x1fb4119872e94f3 0x1a3448648bb9176 0x29f60df85be94f7 0x20fa53fc6330cbd)) (q (w 0x11c428a4a8185c2 0x2a162e886029507 0x24d641584451269 0x12c41d885330acd) (w 0x24d421384670776 0x2a1e41a882b08ce 0x159a544c5330761 0x143a545c4e10a62))) (q (q (w 0x194c49c4a8d8a66 0x2a4619f8762951f 0x197a549c5310a1d 0x15343c24a958b2e) (w 0x2a4c54cc82f152f 0xec2549c1c5126a 0x15344178a8b151a 0x20ac21387850776)) (q (w 0x24e454981c5106a 0x2a6e1dd84269527 0x2a6254ec4671531 0x7145498939150e) (w 0xfbc54583b0950f 0x1534418882f1517 0x10841dd87850a92 0x2a1c49c88351056)))) (q (q (q (w 0x15c52b81989527 0x139421183e68333 0x2a1c5498939038a 0x2a3c0cb81ad035e) (w 0x108c5454a578f56 0x15242a68831105e 0x2a1c49c88351056 0x144252bca570f0a)) (q (w 0x138429884bf012a 0x20bc239842d126a 0x1e142a4854d1062 0x5c52b8a931272) (w 0x2a1c0cc882b0f56 0x6663d58a8f14ae 0x12fa52bc17704c1 0x24e449a84e1153a))) (q (q (w 0x6640158a879526 0x9c549842d038a 0x25342b341998332 0xfbc25a84210776) (w 0x10b42708934929b 0x20d4415894d097e 0x18d4503494d838a 0x25364a68a989517)) (q (w 0x7142168a9d1269 0x16ba25cc94d0972 0x25363078613036a 0xec225cc4b91271) (w 0x184a547c4e109ca 0x13cc1d84a938896 0x2a7e31a861e953b 0x20da550ca8f097d)))))) (q (q (q (q (q (w 0x2a962e08aa38ad6 0xfbc2838aa11271 0x20ac41a84251532 0x27c2884aa78972) (w 0x2a3c49c4aa98666 0x2a641f78aa70ace 0x12e421188351056 0x5c418a44b9838a)) (q (w 0x2aae2e78680954f 0x141c5504aad8c1e 0x230c41d4aaf8826 0x12cc49a85669187) (w 0x24e425c850f08ce 0x24d42134ab1838a 0x2ac65588a989567 0x20ac49a84911541))) (q (q (w 0x2ac40e28419106a 0x2aca55ac4b9084e 0x13ac2a5882f0a62 0x12e45588ab5105a) (w 0x13ae2988a888973 0xcd419f832d101d 0xeec275882e9513 0x20ac3c289390a9a)) (q (w 0x24e2558c4b9106a 0x12e45588567096a 0x15243c244b9950e 0x180225cc4b91062) (w 0x61c50a4a878b2e 0x113422588c2942b 0x20fc0e286910d1a 0x10c441b82050c96)))) (q (q (q (w 0x109c1fa8a989187 0x230e25c84bd1186 0x18d41c189ed101d 0x1fd425c84bb0a16) (w 0x15ac325883f0ca6 0x20bc327883d106e 0x285406987408707 0xe0c2888095125a)) (q (w 0x12e425d80c107ee 0x192c41f86530fea 0x20bc4618839106e 0x143c2b184269187) (w 0x12f40e2882f1186 0x230e54b84b90976 0x10bc28a80711251 0x44c069814e9253))) (q (q (w 0x108c04a8a59125a 0xe0c2b38511089a 0x24a41fa83f71072 0x1f643c2854d105e) (w 0x12f425d84b71186 0x6643d5882b038a 0x1a3434341998972 0x6660cc89388707)) (q (w 0x47a25bc5d10bfd 0x112c21344b9888a 0x1d1439c80168977 0xc4fd86e8897b) (w 0xaa432346e9873e 0x5ae0b580168c8f 0x85222ac4550761 0xcca39cc725046e))))) (q (q (q (q (w 0x24c40b447ab84fe 0x218c07f87689187 0x1f7c2a587e09253 0x1f5416c873a9263) (w 0x27ee53c83c09273 0x174450ac5250d0d 0x15c62be857094b3 0x1fc254bc3371241)) (q (w 0xfd42134a998c92 0x2ace51482b69563 0x230a359c6b302d1 0xbac246840f03ea) (w 0x4bc342868705ca 0x15620fac37d025a 0xce418d440f8a2e 0x1a7434b4ab586da))) (q (q (w 0x15ca55cc545156f 0x3e40fa45738c9e 0xc720fac6a5068e 0x1a7c4e14abb81ee) (w 0x2af6352837c9387 0x18422f4c41d0bd1 0x17442dd4abf84ae 0x4242814ac18bda)) (q (w 0x13d427783b09587 0x8ac2ca8614958b 0x2b1e17683810cc6 0x115254ec4ed1539) (w 0x7fc2f4445588a2 0xcaa564c6150c1e 0x198a565c2a10552 0x2b3e2cb8acd89ba)))) (q (q (q (w 0x2b4606284cb0959 0x140a569c2671185 0x29541144ad58a36 0x154026842a94ab) (w 0x2b66462869695af 0x10de2cc84370bfd 0x12b22ccc0c70959 0x13742ac4adb8196)) (q (w 0x2b7e28d855895bb 0x1a02570c1a90329 0x14ac2ac4ae38a36 0x1bc6378839e95cb) (w 0x1632573c8d50fd9 0x173c5714ae98b2e 0xdc45224aeb8c66 0x2bb6218855a948b))) (q (q (w 0x2762577c51b0aad 0x2bba578c7ed118a 0xf0421389b70862 0x198a577c6490fba) (w 0x12ec5784af385c2 0x19243f88aef0fc6 0x24c41e084270862 0x1fa42e787dd0c9e)) (q (w 0x14943ae4aef8fc2 0x2bd62b4858c95e3 0x103a01dc03b0379 0x293c3278649136e) (w 0x293e28785310fc6 0x2b9c3f44aef95de 0x1f8c2b3844b15cf 0x1f8432487f115d6))))))) (q (q (q (q (q (q (w 0x2bae24e84990c66 0x260c51489c30eb9 0x1cec0a5813f0fb2 0x2bac4db84d10fc6) (w 0x1fc432787df0ca2 0x2b7c3f04aeb8c92 0x2bde3f1864f1262 0x1f5457cc3710efd)) (q (w 0x194457ec69715f7 0x31c17082b695ff 0xc6a580c4ef0e76 0x1d74581c33f01fe) (w 0x1f5c58084a10a76 0xfe400b89050122 0x1f7c3ea87dd0f42 0x98c32487f10c9e))) (q (q (w 0x2c06328863115f6 0x2bda582c4310bfd 0x170c57587e11602 0x52403a4af795de) (w 0x23141fc844b085a 0x1f8c39d8afb0d2e 0x24c457b89b709a2 0xf043ef865115de)) (q (w 0x19243f887dd0c9e 0x2ad2577caef07ea 0xa42134af78212 0x10c42ab4b018856) (w 0x2c2653887e2960f 0x2bae24e88e515d5 0x24c4585c9b715bd 0x1f843f1864f0c92)))) (q (q (q (w 0x165c5828b00961b 0x1fa42e787ed118a 0x2c3e57786490fe2 0x2c3c588c44b1601) (w 0x140a587cb0d15de 0x231457e4b138a4a 0x1654579873a962b 0x2acc12b86150296)) (q (w 0x1dfc34987d50196 0x1f9c3d0827902fa 0x1fc432787df0ca2 0x2ace22582630c92) (w 0x2bc60a28af11585 0x2bc43ec8a2906f5 0x16bc30a822b0efe 0x2acc3eb828302e6))) (q (q (w 0x17842258aff0d26 0x1c3f387a1162a 0x1f8432487f10ca2 0x1f62141c64f1262) (w 0x14ec0a5875d03ea 0xdc456c8a710a2e 0x1344266873b0efe 0x170c31882830982)) (q (w 0x24c45868b0f07d2 0x1f943cf87db0fc2 0x193c3ef86510faa 0x2bbc57586490fe2) (w 0x7d41fa8a4f03eb 0xa0e34c8a9883eb 0x18cc34041f583ea 0x109c58083c08f43))))) (q (q (q (q (w 0x293e26085588783 0x12b254cc4e70acd 0x9fc3ea4ab3818a 0xf02575c97706e2) (w 0xec420d84150c9e 0x7d63f387dd03ea 0x13fa577c1090a01 0x14ac2ad4af18a8a)) (q (w 0x107420d8566961b 0x2c5e1f484fe961f 0xe7a58cc9b70ab1 0x42418e46eb8dd6) (w 0x2c76013842c9637 0x1f7420a841b0781 0x2bc628d8af0963f 0x7ec590c5cd07d2))) (q (q (w 0x1cea591c7e70bd6 0x1f5451482e10296 0x1f8c58285669453 0x123c24887e11646) (w 0x165c58f83b108d6 0x1f743f387ed118a 0x7d431584590b9e 0x1fc434c864f0fd2)) (q (w 0x1a645854b058c92 0x1f844988b090fe2 0xec4235848f0922 0x193c3248b050bbe) (w 0x7d63ee87e703ea 0xf02582c51b0ab5 0xec425c8b0987e2 0x2c7e07985029617)))) (q (q (q (w 0xe7a546c3f31519 0x153434b46ef8dde 0x2c1c1e04b2386e2 0x1972592c3f1160f) (w 0x155a593c5970d42 0x29bc1cf4b298d46 0x2cae08b851494df 0x4e2596c0ff0a05)) (q (w 0x134432e4b2f80be 0x112c4a64b318b2e 0x2cd60a589829667 0x1f8a575caeb0efd) (w 0x24c42a388e50a62 0x146c5944b378fbe 0x2ce619a838a9653 0x1dfc4628b230fa9))) (q (q (w 0x14c44724b238ca2 0x1f845998b229677 0x19240fa87e71676 0x2cf61a9832c9667) (w 0x1f8c4db84311651 0x253432787f11666 0x2c8c3f381f50c92 0xfd428b8b0683eb)) (q (w 0x1f8c4db87dd11ca 0x1f8432786491666 0x193c58541f583ea 0x1f9c3ee81f5160f) (w 0x1f7428d8b249647 0x143c20c83c0964b 0x1f7459287e107e6 0xec459187e3136e)))))) (q (q (q (q (q (w 0x193c3ee87e703ea 0x2cdc58541f58c92 0x2c8e3ee87e7038a 0x7d2592ca290cbd) (w 0x1fc434c864f1646 0xbb455e41f58c92 0x2ca607c85009647 0x2672599c2d90701)) (q (w 0x59c2b8499d873a 0xa260b282888ae3 0x11e2320c5830c81 0x160c32244798736) (w 0xa1e0b282868c8b 0x76223ec39b08f9 0x58c0ed41d982c6 0x77e0b181de83b7))) (q (q (w 0x11da0eec16303b9 0xe6c23d44778736 0x65e0b0819688f7 0xff2321c5830c85) (w 0x15fc2d543fd8732 0x16b62bf85ac8b57 0x179a2f5c5810bd5 0x15fc2d745e78b02)) (q (w 0x22ee1ba88ba8b5f 0x28ea52ec39b14b9 0x59c51e4a3b82ce 0x191e24e8646947b) (w 0x2be22b9c1670ae5 0x56c0e34af986de 0x16862bb85a0838f 0x7221f6c39107d9)))) (q (q (q (w 0x15dc2d141c982b6 0x18ee2bd863a8b47 0x9b2138c15d04e1 0x15e42ee426d82ba) (w 0x118e1c984628bbb 0x62a232c39308c9 0xe3c1dc415982b2 0xee60af856c8317)) (q (w 0xc322b6c15f0add 0x151456a430d8d46 0x23de35388f68adf 0x7821bdc36106f5) (w 0xd1c54441e182c6 0x9be0ae826e9513 0x27ea3deca6d0f79 0xda415d49fb872e))) (q (q (w 0x291e1b88a4686d3 0xada4f1ca6d13c5 0xdb455d4ad586e2 0x2cde35585589577) (w 0x2b7a557c399155d 0x15245684b3f8a8a 0x2d062a2850095a3 0x1a5a488c3971221)) (q (w 0x1a8c5674b438d3e 0x16662658598959f 0x157a4b8c96912e1 0x1ad4001455f8d4e) (w 0xe35880028d6b 0x5a2358c6bf02d1 0x1b0c0b446bf8d82 0x1b0e36281688d83))))) (q (q (q (q (w 0xe7a0b4c6c702d1 0x1c4c365439f8dda 0x1b1e38986d08d8b 0x1b0235fc7150d7d) (w 0x1c4437546c18e22 0xe38680028d97 0xe7a361c70d0d85 0x1bf4379439f8e1a)) (q (w 0x1bae37e86ee8da3 0x1b3a35ec6e70d79 0x1b9c36a46cf8dce 0x1b6e37386da8dab) (w 0x1ad2371c6e70dc5 0x58400b46b58dce 0x5be0b7801682c3 0x5a0b3c167002d))) (q (q (w 0x58c00b415782ae 0x5960b2801682c7 0x5a0b6c16d002d 0x1df400b46e78f5e) (w 0x1bbe3e180168ddb 0x5a379c7cf002d 0x1d6c00b46fd8f96 0x1c463e980168e1b)) (q (w 0x5f200bc7c7002d 0x3c0be40098012 0x4e009817c801f 0xee20bec7b102f9) (w 0xe542b643b9872a 0xee62ba83b88adb 0x1efa2b6c5750ad9 0xe742b84713909a)))) (q (q (q (w 0x1d6e0d789068e2b 0x28f23bec39d1475 0x160c32347af873a 0x15ce1ce85728c8f) (w 0x55a0b3c39d02cd 0xe3437341578f5a 0x5f6426817c8dcf 0x1bba376c7890dd9)) (q (w 0x217437946ef90a2 0x1bf642c86fc8de7 0x1c42386c7670e19 0x215400b471190c2) (w 0xdee34f837a802f 0x2b0a1b5c36b138d 0x1a7459f47678a9a 0x1ec62a78ada8f5b))) (q (q (w 0x1fc434c8a711629 0x123c49886510c92 0xec4235849108d2 0x7d60fa87e70fba) (w 0x11a626684c50dd5 0x1f740fa83ab160d 0x17cc4ed41f58fce 0x1852262c1f50fd6)) (q (w 0x277c0ff81710b5e 0x1fb23dfc94d099b 0xde432f44c5898a 0x5923e1c6010d06) (w 0x13123e3c00f0012 0x1a5a228c43108a2 0x107430947cb8be6 0x1f4e1e588c28f9f))))))))) (q (q (q (q (q (q (q (q (w 0x241e2cd859d1185 0xcb24e3c05303b9 0xce449049db8236 0x28f6084831a9477) (w 0xf02561c69b0fd9 0x17cc57f4adb87de 0x1fac32789310fd2 0x1fc434c8aff83ea)) (q (w 0x112c2624b078c92 0x19243f887e90862 0x18c40638a1c898b 0x28a427784990e76) (w 0x1f7c2b884c50ace 0x7d432487f10c9e 0xec4298846b15f2 0x1f5458387dd0fce))) (q (q (w 0x19243f886990ca2 0x131634c87f083eb 0x2b6c32484510fe1 0x193c0fa828315fe) (w 0x2b520fac7e90fba 0x26d434b42838196 0x109c02883fc88a3 0x7fc4ef44ef885a)) (q (w 0x1fb257cc60f0c2a 0x1ada57fc7eb1582 0x26041bf4345868a 0x2c1e49c83809303) (w 0x3c00980091319 0x2d162b5861e962b 0x2bf25a3c2e10cbd 0x3e44b187df0ca6)))) (q (q (q (w 0x2c9257ec75d0efe 0x165c57e89310ca6 0x14ec28b88c50fda 0x1fbc31a85310fc2) (w 0x1f743f383b103ea 0x2aac4a64afd8fd2 0x7d43f786350a2e 0x1fc42b18afd0fce)) (q (w 0x2c96594877e95fb 0x2d263ef8b2988be 0x14ec3ae85170c96 0x1f9c1d885310fc2) (w 0x2bf40fa87ef0fba 0x2d3630d85009697 0x14c45a5864b1261 0x2bf43ee87e70762))) (q (q (w 0x2bf62e786129263 0x3fc2804b4b8d0e 0x144b6842c969f 0x2c0a5a8c3fd00a2) (w 0x3fc19f8685169a 0x134406284aa969b 0x2d5639d877f16a7 0x14944e74b57827e)) (q (w 0x167c46149cf8c6a 0x2d660fd85ea8b3f 0x2d525adc5c70b9a 0x194c3ef845f166a) (w 0x7d43f78ad915f6 0x18d45734b558fe2 0x2d7e013816096bb 0x258a5b0c2ed137d))))) (q (q (q (q (w 0x1d743bf80f90a4a 0x24325abc45f16ae 0x1bac3844b6385da 0x2d960f987098bba) (w 0x1f7a5b3c93114e1 0x2d545b384e116ae 0x1fc43ee87e70762 0x2d725aac1f50fde)) (q (w 0x1cec32987df09a2 0x7d43f78afb166a 0x2da631a8b2696af 0x16ea5abcb570fe1) (w 0x25343f585cf0ad6 0x143c1f4856511ca 0x2d5c3f48a71091e 0x1f743f383b10d26))) (q (q (w 0x1f840fa87ef1262 0x2c044c64b5796aa 0x2b625b5c50d15ae 0xf40784b6d96ae) (w 0x2d9e5b38b6c96df 0x1a5c5b6c5f30fd1 0x123c4728b718fd6 0x2d543f08b5716ce)) (q (w 0x24c43ee87e70762 0x1f842a6877e96ab 0xd3c12f838a96af 0x2f40b98177054a) (w 0x2f453f84a0817b 0x1fa451481190b2e 0x25a45508653012a 0x1f9c3ee814b028a)))) (q (q (q (w 0x1fb4287842100aa 0x14442b3844d14e2 0x34c4c640bd96ae 0x1f744b48aa11492) (w 0xbb446842a58fce 0x2f43ec82a50e76 0x113421087ed0e3a 0x143c288805514e2)) (q (w 0x25a205ec56716ae 0x2f65ab80bd08ce 0x25a2152c5d10d05 0xec45aa80bd09c2) (w 0x1fc449887dd0fce 0x23462928a06817b 0x281e2ec85d71185 0x2f4514c64d15f5))) (q (q (w 0x1d742928b2494ff 0xfa42874aa1828a 0xfd45ad4b2588b2 0x29fc5388ad896ab) (w 0xec405e84ed1262 0x1842498c7dd0fce 0x14945a64a7f8bc2 0x24c43258968969b)) (q (w 0x149428040bd817a 0x5144c1493181f2 0x2c563f38b1496af 0x1772232ca6f08c9) (w 0x29be340868503e6 0x18825adc7070bb9 0x1c1c5374b678ad2 0xf5c30746cb8d96)))))) (q (q (q (q (q (w 0x96c30a470787b6 0x177c1f985c694df 0x102c20085ba96e7 0x278631a89e096eb) (w 0xcb2366c6cd02b1 0xa741434b778226 0x2dee199832f16f3 0xcba5bec2e1159d)) (q (w 0x27423d4b7f821e 0xfcc5468b818a26 0x2be25c1c3ab0a66 0x2d0c3ec4b8587c6) (w 0x73c2f54b878296 0xec25c4c5cd0b8e 0x2d6229bc5390a6e 0x14e62e385cd083a))) (q (q (w 0x1b4e36086d3038d 0xe2a5acc64b0fbd 0x177c2e34b8b85fa 0x178c02981d8971b) (w 0xec22f1c5c70b9a 0x22fa278c4f909e2 0x183a27cc4970832 0x6c458a48bf8bbe)) (q (w 0x2e065c0850e971f 0xcac197809b050d 0x2e4e3258b809723 0x9725cac2a90c89) (w 0xeac05e4b9783ee 0x26742e34b99874e 0x2e7621886149737 0x2b0245fc455117d)))) (q (q (q (w 0x10641d84b9f87d2 0x1a042188a6a9743 0x2e3a535c51b0aae 0x2e3e30786150bc2) (w 0x23125d1c3510715 0x2e961f8899d171a 0x2d5429c83ab1701 0x23942478b80974f)) (q (w 0x2db65b687ea9753 0x12a21f5c04907d5 0xf641e044a988be 0x123c4724bab884e) (w 0x2ebe52787e2975b 0x7625d8c3ef1701 0x15ac2c64bb383f6 0x2ed621383b30fd2))) (q (q (w 0x1bde4a786f707d9 0x2ede24e849311c9 0x2e9a5dcc43d0ab5 0x29bc03a4ba787ea) (w 0x2ef6319866c9777 0x1f641c08681059e 0x13c488822b1776 0x2c041d385a50b9e)) (q (w 0x171c2e684270856 0x2efe3f387dd0782 0x25b4016802301e1 0x1df458b8bbe9783) (w 0x1f7c56c845f0fce 0x13c5dd4b178c96 0x17342158b010b4a 0x2c5a5ddc7dd0782))))) (q (q (q (q (w 0x1f2c3f54b1795da 0x2c5e3f48b17177f 0xd545c786450cd9 0x27c1968b550a86) (w 0x2e040ec81150a2a 0xe9c1ed804f131a 0x109c2158b01074a 0x171c0fd87dd0782)) (q (w 0x144a2a1c3f50b9a 0x2bb42a14b8f8a6e 0x1f843f3877d0c96 0x1f8c3f78baf162e) (w 0x23d4535454396e2 0x13c2154a6b8c6a 0x2eb258bc3f90b9a 0xfc45c64bad892e))) (q (q (w 0x76451f898c971b 0x17340fd8b171602 0x2daa51fc3f50b8e 0xfd44728513013a) (w 0x28fc53587e096d7 0x15cc5ae85570862 0x1fbc2a187f10fce 0xb7c5034a3f8fc6)) (q (w 0x1a14340865f0526 0x1e7c3ed87e50c6a 0x134c26c86530faa 0x29ae3f487ed0b2e) (w 0x1a0436584070ab5 0x18d42fc87db0fca 0x134c26c85b10fe2 0x150c3f88a3f14d6)))) (q (q (q (w 0x163a365c7e30fde 0x2b4a2cec59d0306 0x1a0431085d50ba6 0x1364269859d0c6a) (w 0x1fa42b585f30ab2 0x1f6c3cf86530faa 0x1f8c36587eb0fca 0x16763f785430fe2)) (q (w 0x18d42ab85fb0d01 0x1fc43f686970ba7 0x150c2ce89b70fde 0x165455646cb8fc6) (w 0x18d42ab865d0862 0x26dc3f787f10d96 0x150e3f185430b3a 0x121c375870f0c75))) (q (q (w 0xf6c21342998532 0x1a1c14c8680890f 0x11d408a85148533 0x18ee20a860e8b3b) (w 0x1552365c3f1084d 0x169457c45558882 0x2a6a387c3b1088e 0x95c58a4a3f888e)) (q (w 0x2a6e1d28b0894d7 0x2be2266c4150999 0x13344a64aad8c76 0x2b4e1408332899b) (w 0x150c32786491631 0x98c31245438fc6 0x16f421b83ea9613 0x1f6c3f2856b15fe))))))) (q (q (q (q (q (q (w 0x1fac3f685d1136a 0x10de1d988e687d7 0x2d521f5c3eb0fd1 0x144c089899d0bc6) (w 0x149c28b83eb07ea 0x1f84295875d0a52 0x1fbc3f185430a36 0x178e4ce8ba687d7)) (q (w 0x2dac218855d0fc5 0x7623f2c5430a2e 0x26742e385cd0bc2 0xfd428981130222) (w 0x1f84295875d0a2e 0x239e3f185430a36 0x2dc257fc6350cb9 0x12821f5c3eb11ce))) (q (q (w 0x193c1f546438c86 0x1fa43f28bbe91cf 0x150c3f1851b0fc2 0x150c32489b68a87) (w 0xfae3f183eb11ce 0x1c722a1c41b0761 0xef421647e591ee 0x2c6622f84aa91cf)) (q (w 0x1fa43ea858715e5 0x13fc22f87ef0ca2 0x3143f8869712e2 0xfaa2c3c7df0efe) (w 0x24141964af38286 0x2f0e0628b18975f 0x2a3c34b8ba516d9 0xfac30c8bc30fbe)))) (q (q (q (w 0x2e9626087dd0fce 0x1fc434b8ac71189 0x2e943f781f509e6 0xfac5cc84b90fc2) (w 0x1cec26087dd0fce 0x3141d98970974b 0x139c1f787df084e 0x13043f387dd153a)) (q (w 0x2d843f84bc58efe 0x1f642b384c1178a 0x12e409f873b028a 0x2d863ee87e71732) (w 0xe941f18af908a1 0x2d843f781f516d6 0x4fc3ec877f174a 0x2e6425c8567028a))) (q (q (w 0x2d863ee87e707d6 0xcc245dc8bb160d 0x183c1fc85c5120a 0x1fbc32888bb15f2) (w 0x1d9c3eb84ff08be 0xeec1ed83bd0fbe 0x12e4215842d07d2 0x2f43ee87e71732)) (q (w 0x11f425f47d787d6 0xeec4b58007004a 0xfa41d984ba9177 0x1a5c27f84af118a) (w 0x22ec3ef80c508be 0xfac5cc84b90c32 0x1dfc3f087dd0fce 0xdf41a082709177))))) (q (q (q (q (w 0x1f5449c86d915aa 0x118408386510006 0x643b384ff0a06 0x1f6c213896b07d2) (w 0xfac5cc84b90f3e 0x3143f787dd0fce 0x1fc2001c77f0e76 0x233c26885cd0efa)) (q (w 0xef44b888c515f2 0xc1d9842507b6 0x193c3ef80c50d2e 0x1cec3eb88bb0fde) (w 0x4dc09f87d90efe 0x1f842b08145026a 0x145c29e8535017a 0xfac5cc84b916c2))) (q (q (w 0xe57987dd0fce 0x139c3f8894d16b9 0x1f9c1f58b990972 0x1fc2230c4c10fba) (w 0x10544a646d995ce 0x18d455584608f3f 0xfac27384e50fe2 0xc3ae87e10a4a)) (q (w 0x1d743f085251692 0x192c3f844618006 0x1fb42e387eb13c2 0x2c3c3ae87e10a4a) (w 0x15042098619133a 0x12e423085670006 0xfac3ee87e71732 0x22ee30c8b9a8faf)))) (q (q (q (w 0x22ec3f58b6d1769 0x2c3c3eb860f0b2a 0x159c00185410826 0x1f9c5cc84b908c2) (w 0xf023ebc3eb0fba 0x159c2a08413074a 0x1f9c5cc84b908c2 0xc1f587d70fba)) (q (w 0x26745b98bbe88c3 0x1fc431a86d90fd2 0x1f9c1f584e7151e 0x1b6626086190fba) (w 0x1f5e21383f508a1 0x114245dc0bd07b2 0x1f9c1f58a9d1706 0x2e1a467c6190fba))) (q (q (w 0xe945c184fb136a 0x22ec30c83eb1732 0xfac5cc84b9119e 0x118436c87dd0fce) (w 0xf645588af89177 0x2e6425c80bd07c6 0x2ec2467c7dd0fce 0x22ec46789398a66)) (q (w 0x18641f58b990db2 0xfd45b846d988c2 0x12e41dd84271177 0x2f43ee87e71732) (w 0x1f624dac3eb0a66 0x2eec11589819302 0x1c3c4ce861507ea 0x18643f387dd0b4a)))))) (q (q (q (q (q (w 0x109c555870695cf 0x1f9c5cc84b907ea 0x1972579c6350fba 0x15ac2c6861f094a) (w 0x2b243f485950be6 0x1fc431a8af30fd6 0x2b644da87df15ce 0x159c28b8533017a)) (q (w 0x2e6425c84610db2 0xc3ee87e707d6 0x109c1f4858688c3 0x139427a83d90e76) (w 0x14942b384c109e6 0x2e6425c87e10a82 0xc3ae87dd0fce 0x11843f781f5074a))) (q (q (w 0x233c3eb44a587d6 0x1f9c5cc84b907b2 0x1fbc0fa83a50fba 0x161e25283eb08c2) (w 0x161c2b389b50949 0x1f743f38b990972 0x3144b8458787d6 0x52c39d877f09a2)) (q (w 0x185411589810fbe 0x12e421383b307b6 0x22ec3ee87e71732 0x161c56c86490fe2) (w 0x1fbc25281f50006 0x2e02001c3eb08c2 0xfae54e84e70a66 0x9b613686db0de1)))) (q (q (q (w 0x1f8a230c6490fdd 0x9a452244a58d3a 0x1b6622f84fe8b0f 0xa36dc25314d5) (w 0x2a843ec47d78d3a 0x139c3ef845f0d3e 0x1fc427981f50fde 0x1f8c3f080030d32)) (q (w 0x2ca43ae41f58fae 0x1fc43f08b59028a 0x7d453885170d32 0x1a7c3ec869b0fda) (w 0x11843eb87e30006 0x7d600186990fe2 0x2b6a1b4c26906d1 0x1f8c2798a9d09ce))) (q (q (w 0xc3f387dd0d3a 0x10fc54e446183ea 0x1f7423084a50faf 0xc26280030fce) (w 0x26743258bba88c3 0x1f64324870f07ea 0x14cc34d869f0fda 0x1f9c3ee85670a62)) (q (w 0x2b0a252c69d0fc6 0x1a743f184a50896 0xc0fa8461098a 0x7d621e8b0c8007) (w 0x1d72230c35312ed 0x2bac3f744a595ca 0x1f9e2958684898b 0x22ee349868f0c05))))) (q (q (q (q (w 0x1a3c25281410fc9 0x15a42c744a58006 0x233e34789be8fcb 0x16f24b8c68f1415) (w 0x18dc5034981837e 0x105c02f46398c72 0x1c765dc871c882f 0xc4dac68f0ab1)) (q (w 0x28a40014a6b8fc6 0x1cec0a3871c9453 0x1a3c51487f109ba 0x1f8c3f68a6b0006) (w 0x1fc426e84a48e3b 0x1dfc1b887d50c9a 0x14ac3ae813d0e76 0x1f8c3f680030e3a))) (q (q (w 0x1c7617d8afa894b 0x144a514c1d30ae1 0x7441974a6b881e 0x102424486c89543) (w 0x4bc096819f03da 0x10262958b3683db 0x156a244c2ed1019 0x74c19946c98a3a)) (q (w 0x2b9e26e880c9587 0x1572542c5ed1509 0xdfa575c4cb0a8e 0x41435a4af3846a) (w 0xd041be4b078202 0x1bc1124b2985ca 0x14f429d83b0966f 0xcca5acc5671693)))) (q (q (q (w 0x10b25aec32f053a 0x3c3d24b618c16 0x2aaa5b5c8030026 0x2be44044aab8c6a) (w 0x109c1fa88070bda 0xf8c1d2851b0ffa 0x293a5b6c3df07b2 0x293e5b686910d16)) (q (w 0x1e043fa82ed1315 0x20142fb87d5049e 0x2db634586150456 0x2dc640485ef1009) (w 0x17cc4024b6d96da 0x2db439e4b87900e 0x1ffc54e84f5101a 0xe941f183df149e))) (q (q (w 0x88a27ac8030ff2 0x1a2c56f4a4f849e 0x245b54b6d8d22 0x2ec6334860e974b) (w 0x177c54e8adf0ffd 0x130440187f91762 0x2ec65c386910d16 0x2b8e31a868b15c5)) (q (w 0x1cf43fd8bc30f01 0x2b8c3ff8ac5151e 0x200c3fc85cf0bbe 0x202c5c386910982) (w 0x1a2c2608afe95c7 0x2b8c30785951016 0x1ff2571cbb1101a 0x2b8e5c38ae31562)))))))) (q (q (q (q (q (q (q (w 0x92c30a81af0445 0x1714318827b16d6 0x19244a685e10b86 0xec43d28499091e) (w 0x10b41f883f900e6 0x13d440187f9084e 0x17dc3ea8b8715c6 0x1f9a571cb71100a)) (q (w 0x9441124aff8672 0x2ec60e9832e96d7 0x10c4348868b0ab9 0x2ed622587ff0982) (w 0x2eee571844b16e1 0x146c348868b0aad 0x2b8c5dd87ff0862 0x17c43ea45578982))) (q (q (w 0x11043d2880900e6 0x23a41d8804d013a 0x2eb41fa88e50a26 0x200c57184f909ea) (w 0x155c3fe48e98ff2 0x91c112455791d2 0x17b45da880891d3 0x155e2ab880715c6)) (q (w 0x11e2571c071085d 0x65c1144bb5891e 0x1df44a64bbb94aa 0x20245c684410bbe) (w 0x13d440188050bde 0x2f162e28228977f 0x2db25e3c02f0451 0xec45d687fd0982)))) (q (q (q (w 0x2efc3fc880309ea 0x10940178bc49793 0x112c1e0894d12da 0x20242ab8a9d151e) (w 0x20142fb87d50bde 0x1fe440184f5177e 0x13d45e487fe89eb 0x144c04e850e89eb)) (q (w 0x13d627a8b868aaf 0x2efe27688bf1539 0x14425e2c251044d 0x19525e4c497091e) (w 0xff22b8c5710c62 0x9e41954bcb8822 0x2e964018ba4979b 0x20325e7c2810659))) (q (q (w 0x28d626e84cb146a 0x16ba5e8c06f044d 0x2f4e1ed83c10c96 0x2e925eac1af032d) (w 0xcaa5ebc351069e 0x15625ecc32f0136 0x1a341be4bdb8d3a 0x70c2de4bdd8d2a)) (q (w 0xefc036842c97bf 0x2e165c284cc97c3 0x16f25f1c447084d 0x6fc2e04be58b9e) (w 0x91c4d24be78452 0x81c2de4be982e2 0x1a4434686010b1e 0x2fae16c837c840f))))) (q (q (q (q (w 0x7f45f6c29d06bd 0x2fc604b816497df 0x145428984911741 0x10b21ebc3d71743) (w 0x15ac2c94bcb9796 0x8ee11d816897e7 0xdf25fac2411475 0x2fde34a868d143e)) (q (w 0x8a25fcc6350619 0x1ca25fdc16302c2 0x1a5415c4bfd889e 0x30061f485c097ff) (w 0xd3c1434c03885e 0x171a602c32f0666 0xe025d9c5cd1766 0x61c5ff4c07928a))) (q (q (w 0x10bc1eb842a97ff 0x30261fa85cc87af 0x172a605c2370e41 0x1ac2606c3e90b9e) (w 0x8d459946c78d8e 0x115e20c8456981f 0x2e8a608c1870b21 0xce43d44c1384a6)) (q (w 0x30565f881630666 0x189260bc5d10b7d 0x17aa4e5c5c11396 0x12442894c198402) (w 0x16fa60dcb2b08f6 0x13445934c1d87d2 0x3086248847a983f 0x2982611c1871111)))) (q (q (q (w 0xf6c2164a61877a 0xc62612c44715f2 0x8cc1bf4c2784c6 0x30ae2b585bc9853) (w 0xa22616c3db12d9 0xf644b64c2f853a 0x16402d89fc9863 0x172420a85cc93fb)) (q (w 0xdcc1b787809867 0x308e61187fe986b 0x172261bcae50ee9 0x1a6c2ff4c398bc2) (w 0x159c09a85409877 0x172460c832e987b 0xdcc2624c199866 0x30fe32887ee898b))) (q (q (w 0x3106398824d1079 0x228400780090de5 0x92412180089887 0x92412187c6988b) (w 0x88c0fc81de988f 0x243d44c498716 0x1e02625c81d001e 0x18d44684927924e)) (q (w 0x58c0b08222989b 0x313e0be800f0012 0x22628c793001d 0x1c4c6274c538f26) (w 0x2e941b88c5318a2 0x1c4c3c980128e27 0x1bb2389cba506e2 0x88c013804d17b2)))))) (q (q (q (q (q (w 0x1a3c2ad4c51844a 0x31441974c538d2a 0x2d7a62ac1cb18a3 0x2d7e1128223009a) (w 0x315e1b887f90396 0x315a62cc45f1681 0x315419781cb17b2 0xbec38983510396)) (q (w 0x1c72389c3070602 0x1c4e38982fb186a 0x249c1b8836d0fe5 0x1c4e17d87130e3b) (w 0x2bea625c0131895 0xe243894afb986a 0x30d65ec8b5e8e27 0xcba627c013189d))) (q (q (w 0x315e0e58c35986a 0x316e3c48793189e 0x23ee47d836712a5 0x11f6284849108f9) (w 0x1e4c004800f0dd9 0xcaa4a9c7930026 0x7dc0fe8c5d857e 0x88a62fc9530f06)) (q (w 0x72c62f8c618586 0x197a62fc78312a6 0x250c62f4c638d1e 0x23ec17f82f51306) (w 0x4c4964c5f8e26 0x72c0e8800918cb 0x1a3c54a4c67906a 0xbfc6338c5c98d3)))) (q (q (q (w 0x250c407898305ea 0x1c4c62f836711f6 0x240078c6498d7 0x91c5af4c65906a) (w 0x88c15e832898db 0x31ac0fe8c6098df 0xd9c4078c6718ca 0x23ec17a82ff18be)) (q (w 0xbd638989431306 0x277a17fc52b12e1 0x1c4e30886150836 0x20b262fc45f0c3d) (w 0x27c28a4c678992 0x23e647c880e98d7 0xafc2e482010655 0x25c2638c1cf0f5e))) (q (q (w 0x2d9c2e449718a4a 0x31d62cb87e498e7 0x88a63bc2a30655 0x317263cc1b10356) (w 0x124423c4c7b83f6 0x8a40e68a1888f3 0x72c529832e98fb 0x31de14d8c7698ff)) (q (w 0x6ae0d881ab0441 0x2692640c1930451 0x3162641c1790bc2 0x243441d4c858a3a) (w 0x322634a88f6990f 0x185247cc90311f1 0x2b3c411490388aa 0x206428e8760959f))))) (q (q (q (q (w 0x32362958a0a9917 0x2211dc6eb0475 0xcb2647c3030612 0x1daa648c9f1050e) (w 0x1564649c51b0a56 0x325e31a8730992b 0x198264cc6351101 0x13744674c9b8d1e)) (q (w 0x1fec1b787de919f 0x327e3248286993b 0x20124dac6951369 0x2ee438f4ca18ad6) (w 0x2ee634a868f049a 0x4c1a782770651 0x328e10d82430492 0x32963d283710dd9))) (q (q (w 0x329e4a983711749 0x1502654c1d30b99 0x26e2655c3a5074e 0xdc43ff49b99926) (w 0xdc43cc4cad8f1e 0x280c64d4caf9012 0x1e743cd84dd1963 0x1a543478adc9967)) (q (w 0x1744347868295bb 0x2f645148630996b 0x32de00a8bcf013a 0x32e611181d30e25) (w 0x11e265dc4311601 0x11e6318864f0a12 0x89a284c5970b1d 0x254a65ec0250056)))) (q (q (q (w 0x315265fc24b048e 0x1eba660c20103fe 0x73461c4cc38f26 0xa4c20287d2998b) (w 0x1a042ff81eb033e 0x1f4e34d86010d06 0x331e1fd81110a25 0x1812311c6230f35)) (q (w 0x13c0ef46058be2 0x11542b34cc9844e 0x33364c986209997 0x2cca667c45f169d) (w 0x32dc0ee4cd18d56 0xcac19680530236 0x257c57d4cd384f2 0x1e6a66ac2730536))) (q (q (w 0x44c2884cd78c62 0x336e34d84b699b3 0x1e7266ec51b0f19 0xbbc3c08cdf8c9a) (w 0xfd42154ce185ba 0xd467080ea99c7 0xdc03e40eb824a 0x3ac35b86f10876)) (q (w 0xd2c1a4814b0e6e 0x1dec297852d024e 0x13043cc87910f0e 0x1134037842a806f) (w 0x1a7434f883080fb 0x496121822481d7 0x1cfa093c9b70fc5 0x1f7a21dc82709a2))))))) (q (q (q (q (q (q (w 0x193432987f109a2 0x1d1a4dbc7d50e76 0x1e2a670c73d0ca6 0x339e38e8ce58ca6) (w 0xdb467384d10f39 0x339e1b68737062e 0xc5c673864d0e39 0x5e410089a499cf)) (q (w 0x1324268874a99d3 0x1d5c265889099d7 0x13743a34ceb99d6 0x137439b4ced90ca) (w 0x16b4306822499df 0x33b44394cf187c2 0x132c3a84ced99d6 0x13c1114cf39116))) (q (q (w 0x238e34988e299eb 0x19343298c67107d 0x1e74264878a98cf 0x52c3c7864d0ca6) (w 0xdb43c2892719ce 0x1d62493c31706c2 0x51c09e871b03ea 0x244e0ea891283eb)) (q (w 0x254a673ccf5044d 0x254a67ac25704a6 0x89a67bc3090606 0x309267cc1b5035e) (w 0xff44604c25874a 0x169c3894cfb874a 0x33fe1b8879699fb 0xbcc62781cb18dd)))) (q (q (q (w 0xcb2637c38b05f2 0x1a4c2c94d0184ee 0x1fec1b1882c9a07 0x145c28889b89a0b) (w 0x1be636a86f89a0f 0x172a684c1d31595 0x1a9c3024d0b837e 0xdae07b836a8c0b)) (q (w 0xcfc686c0f70635 0x344631982aa9a1f 0xc6c34280a304c6 0x2402689c33f025a) (w 0x15f43be49018bea 0x1ebe2be87ae8efb 0x2e522b9c57d0ae5 0x27423e4d15893a))) (q (q (w 0x105e025841688fb 0x28ea2f4c5810bd1 0x1a6c5424d178d3e 0x1f1e00987c6950b) (w 0x283268cc6991415 0x152c58c4a0d8d36 0x24c62a689309a37 0x2ca2252c1c50949)) (q (w 0xe5c5e94b298d32 0x31c60bc8c7097a7 0x258a2ccc5470b31 0x1a644df49638a96) (w 0x11961c984649a3b 0x1bda68fc64b1299 0x1aa45fa46f78722 0x2e865368ba097eb))))) (q (q (q (q (w 0x320a607c363181d 0x5c467e4c8382e2 0x348e34c86969a43 0x273a56dc3a515b5) (w 0x153c5a949cf8d32 0x349634f868496a7 0x1412503c579140d 0x15142ad4d278a96)) (q (w 0x34ae34e87e69a53 0x2f0a31cc5790c71 0xd8c5994bc38a9a 0xd861b086969667) (w 0x2aca483c577120d 0x1a945b14ab38a9e 0x2fce2f98bf296c7 0x3342696c6a30ab9))) (q (q (w 0x13b41f54cd186c6 0x7d635381f487d7 0x1f0a2e9c6910ba5 0x1a9456347c38d32) (w 0x34be2a28558958f 0x37606e800701bd 0x12a206fc17d0f8d 0xa0465b44a98a96)) (q (w 0x2f7e2fa8bde8f8f 0x2fa24f0c6a113c1 0xa7466a4be982f2 0x335634e8b0c996f) (w 0x28a251dc6ab1475 0x1a7c1b04a298016 0x152e2a586d886c3 0x2f3a2e9c68b0ba5)))) (q (q (q (w 0x192408a85110c8e 0x2bec0e98cfa8db3 0x14c31387a50db2 0x1b66314832d0656) (w 0x1ffc698c9471a59 0xef42168431088a 0x193c34a880d0db2 0x18b44ce46d98c92)) (q (w 0x312e40e8c4a9a67 0x46600280070231 0x1f269ac3670d2d 0xd1c692407d87ea) (w 0x2ba62f78ae89a6f 0xf5a69cc5251a31 0xbc5ea4d3b87ea 0x34fe18b871c9a7b))) (q (q (w 0x350634a868f15c9 0x15c6a1c1fb03bd 0x249c6a04d458b8a 0x88c6738d429a8f) (w 0x3526179838a9a87 0x943298c2d084d 0xe2c1ae829d059a 0xbe41798c4e9a97)) (q (w 0x88c2e28d4a9a9b 0x32ac6654d4b844e 0x277a6a8cab11a9f 0x146c62c4d53874a) (w 0xbe41798b149aab 0x15fc2c086109aaf 0x356e0b981949ab3 0xb0c6628d431349)))))) (q (q (q (q (q (w 0x29d43084d5d8f5e 0xbe46ae8d4c9abf 0x25dc1b687931abb 0x358618b8d3f1286) (w 0x26926b1c20117d1 0x1ebc2e34d65831a 0x30ba6b3c2270846 0x1c01282cd0ca2)) (q (w 0x339c6b381de985f 0x1e4c3098d650446 0x280c3414d679ac6 0xcd434786510f36) (w 0x35841c58d670b9e 0xdb469f894312ee 0x354c2d74d61862e 0x34fc3268d609aa7))) (q (q (w 0x1f9e34787e69ac3 0xc3a6b3ccfb12d9 0x193469f4d6980ae 0x1e7448687949ad7) (w 0x249c1b6868f0f32 0x3222486cd6b1ac2 0xdb46b08799124e 0x2e9c468878c9913)) (q (w 0x1e3c0a287591406 0x1ebc347871b1912 0x250c1c581f903be 0x1e6c67383170446) (w 0x35ac69f86530ca2 0x23465e8836d1ac2 0x234646882cf1219 0x24363c7814d0e35)))) (q (q (q (w 0x34aa485c6931215 0x322619f8bd18c6a 0x242e1b6890b0f39 0x17fc30084350475) (w 0x1a3c59386370c72 0x242c1da85970d26 0x5fc49382ef05ce 0x1e643c8877b0f0e)) (q (w 0x1e546b5879d1ac2 0x1c6c0a5873711a2 0x198c1b68943029a 0x1e742cb89270d1e) (w 0x35843cc87951ad6 0x23dc38d423b86da 0x1e3c6a387590282 0x250c49386950476))) (q (q (w 0x33941b68d610f32 0x283211dc36d1a7e 0xc5c4bb42e78a4a 0x76211dc23b05df) (w 0x10d62e485c700ae 0x20fa2ffc22b1509 0x117c69346378c9a 0x1cc03886ec91a3)) (q (w 0x34ae5018b269217 0x19443cd8795124e 0xdb469f864d0f3a 0x283e0398a0e924f) (w 0x230269fca030c41 0x2e9c4414d4787ea 0x172461985ea9ac3 0x22ac2cb88b89ad7))))) (q (q (q (q (w 0x35be0098bfa9adb 0x9240be8c45001e 0x4c3884d718486 0x35ce4528009001e) (w 0x35d600283f9061d 0x35de43a8d1b10c9 0x18d44384d79911e 0x35f6328883c9af7)) (q (w 0x171a6bfc6531059 0x29344a14d818c16 0xdb411d82ef124e 0xe1417c8c5a8477) (w 0x8ec3c1824f05e6 0x88c19082cc85df 0x2e8c1a78c4f031a 0x93c6ac82ef12be))) (q (q (w 0x109a177c23b0f06 0x133458783c1096a 0x356422586130f7e 0x2d2a1b6c015049e) (w 0x14ac19a89278d1e 0x257c1a98759049e 0x3c24a1c23b0f06 0x155405880a1091e)) (q (w 0xd4c03781511286 0x540dd8321064a 0x169c2d4836d195a 0xd3c5d18c4f1972) (w 0x88c0e9895f1ab2 0x93c11d8783044e 0x93c113890b05de 0x13469983328163)))) (q (q (q (w 0x2c34656448f893e 0x6bc30a84310896 0xd4c62787590162 0x1a3c4af8ba3069e) (w 0x1e0c1278d590d2a 0x3142058c2ef0476 0x137464d42ef83a6 0x72c636832e9287)) (q (w 0x2b32526c00b000e 0x35644d24b0d8b2a 0x316e6a9824f18a3 0x33dc17787130372) (w 0x8ec3c1838518aa 0x2c60588c55849e 0x32ca636c0950235 0xdb41708cad0c9e))) (q (w 0x1c4c69085a90f3a 0x25404b833303a6 0x93c5d1834f12a6 0x1cdc3c08c5512be) (w 0x8ec3c180b101ba 0x1bb 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,95663820357678),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,1053922586415644778),(27,39881403953032608964980188781387948049),(29,4706014259679983407852216439144582),(62,1058469622188466321),(88,8892199934473420660766),(94,8301953677456122576942),(110,596745436321752754696873304094),(111,1026919683100868776),(112,963870386218524806),(117,15033958529),(140,102265051635847),(142,119859250954395),(143,8412728724089973833922),(146,869290946961162382),(147,9150593984535890436142),(171,80273610948643),(172,10847144907794660253702),(176,873790146729820294),(177,873792345753075846),(178,873796743799586950),(179,124804368777350),(180,14905419600110310195234),(181,873791246241448070),(182,873793445264703622),(183,873797843311214726),(190,107214464712872),(197,1468229558448218118),(202,95668787273862),(203,100066833784966),(204,12885680192),(213,833262149740863630),(226,1835103),(227,10994736874783114616842),(228,10994736881380184383498),(236,837765199746654346),(237,1053944579064430763),(238,1053937981860438154),(239,1053944578930204810),(240,8633945522390900760714),(246,1115162498626862568999740453831568170053509146),(250,7121132325323791908894),(259,279807093823697199881435996207),(285,516155),(310,16617053857906804222975521130776256530),(311,282280554095039643588122443794),(312,11289920815357093109778),(321,391843957598208031),(322,16710942806),(323,1089971177462849682),(324,1089973376486105234),(332,21270082103994065810871279140353933378),(338,576524531562012732),(362,14351864145614343323654),(371,508965587872350237),(375,8670816494189584703518),(378,12416393279),(383,4464630033125401395229),(390,544999333096251417),(391,117661301325958),(393,1116994424628682904),(418,123616354697178089397747746),(432,60479448293435),(436,517946396431925270),(437,481917598876033053),(438,614091105900270044134086402195),(445,35738087784496),(449,59380003995708),(463,14794739153262386675778),(476,194620672491619),(480,963884683024203970),(491,8412701696993644462222),(501,616567287988934789903635005634),(502,1486246156249423882),(510,1053962173263995018),(516,436900846807556125),(519,995365892903387224),(523,111611974123661),(538,8707921672960638042284),(539,9530122311),(541,9150422813659485626426),(545,1026937277300359313),(548,1058448728514674830),(552,8855491093359491792958),(554,8892357587952331268290),(555,8855446083207178027152),(560,869298643609559103),(561,12470404365078758055954),(562,282280555275775397087943393298),(564,122408203798455938494070850),(571,1089990970954121427),(572,73753441132047226266411154),(573,1089988771796639890),(574,133055739748507),(579,128107064934601),(580,9150404751430072582169),(583,1058448728178942091),(591,129207784038539),(594,1080987068824666158),(596,517963990832963654),(603,4722875450107859107920),(604,1026944424327389378),(605,132506252296390),(606,684627416971264024),(610,806239998461861919),(614,74962293200718207926231240),(625,8412692696941886718105),(629,8412728729038447247554),(631,1053962173532438726),(632,9187505488733100589209),(634,119309226336310),(636,1026942225639678146),(644,4464621033075656900646),(667,8412710713539151020189),(668,1080993118353596618),(673,8744783628215627874498),(677,517964540790104138),(681,4722911454162846146608),(682,1085492868750647490),(683,120960977551507),(687,508960090381549585),(694,194621209395299),(695,53332421459994),(696,614092012594585221007691661490),(697,1859799),(707,4243016880121228550169),(716,436896997308817433),(718,1094495119531794579),(719,164715443065075300034506988143020549177378),(720,13282160193960348811304),(721,13282196226605859799080),(725,136355549880488),(726,131957033337000),(727,136355079848104),(745,36574249303447273030254680),(750,13429734148749316948012),(753,1090003066991370454),(755,131957302050988),(756,130307833176236),(757,131957301805228),(767,97314363236432),(770,4169432588351288246319),(785,1089934887001407518),(795,105565398171712),(796,299616854756740847033538379810),(797,1085495067505434827),(800,136355885498580),(801,614091407615175588478832771220),(802,134706416484532),(803,136355885326525),(854,806178421851078678),(855,38689795687284131097870353),(856,14315123789751604543522),(857,2312442300355490579888528234397714),(858,15089733908562725388294),(859,15089887040847405711394),(862,3350805),(863,14499591230488700059682),(864,14647165183078376472610),(865,14794739135668052885538),(866,3186983),(867,11031603344631304355874),(868,4722803383716654219293),(869,129206576586950),(870,14905428604010761609222),(871,3350823),(872,3318087),(873,2150183021712667094620374800023562),(874,3350827),(875,3186995),(876,4969792052509211202360703766224950),(877,8892199937224012578862),(878,11548112178695171801122),(881,3350841),(883,80273610948675),(884,2028448957264014187361744988487686),(885,14942313105852063088706),(886,80273610948638),(887,80273610948710),(888,15052993570294320398402),(889,1089951383434608754),(891,32040223946946570214768650),(892,2711851),(893,3187027),(894,1080944184179867760),(899,132506990485703),(900,2271899778577775247328590166507564),(902,702641815480746012),(903,75264524655621865488351426),(904,1116972981198831736),(905,1085496168627437740),(906,1917155),(910,12483739711),(924,4340792216068984735397028978540558),(941,136355079839911),(947,414381198463688735),(958,2040035),(975,74962293173685614844403912),(976,134698765221980),(978,819735405792378934),(980,837749804301860922),(981,1094477526070542490),(982,6510305368),(983,1859767),(984,396364600662482975),(986,963869287847886934),(988,981864992377716826),(990,1058471271456235674),(991,74962293200718207926239432),(993,36574286196934871431839809),(995,9003105586046356021395),(997,576519583088492606),(999,1085489020191482032),(1001,157909795828088391869641032558293968953378),(1003,9187505493132019638466),(1010,1022377595532795942),(1011,522470887317274653),(1117,508966136889991216),(1118,78622665596944),(1119,596758131887771846590951170242),(1120,13557637262),(1121,2028448957264014187371642338213922),(1122,16107552879),(1123,4722659250934043238417),(1124,4058747620858488348719),(1125,1117015860474355808),(1126,1117015863091576921),(1127,4464630033125401362457),(1128,517963990765748250),(1129,8264979067335235330075),(1130,4722911482203815600216),(1131,4722911454162846089241),(1132,576514084523606047),(1133,981886980193509403),(1134,1080943082252017745),(1135,134697892724786),(1136,576522881623375934),(1137,752158319288533055),(1138,129207382008018),(1139,114362699333767),(1140,1085463729074946190),(1141,33249260347934903160397866),(1142,941322697374941272),(1143,1094478076094898346),(1144,4722875425365827190831),(1145,8855139778499468304443),(1146,1049409090042626136),(1147,508960090515767313),(1148,105565599940671),(1149,12886392895),(1150,16107036779),(1151,896313094615187591),(1152,3947882487389555646478),(1153,72846340947976033335263408),(1154,8965991420966902775942),(1155,2454431560583041301546289728946210),(1156,34156212980577554080808998),(1157,96217066496030),(1158,106109314777104),(1159,544997684231733304),(1160,8892375604000108110000),(1161,1062978716488294539),(1162,576496490592559160),(1163,131949046661206),(1164,132506990739681),(1165,576496490458251295),(1166,522480785875066930),(1167,963850593868234838),(1168,576496490458341424),(1169,576514084792041503),(1170,14631485535),(1171,8892267489013694718012),(1172,8043744272225300602907),(1173,707150362641645626),(1174,864771402066083904),(1175,1008886590141939808),(1176,50033282244637),(1177,8412728729038447321282),(1178,1013426478418231360),(1179,107214867234971),(1180,8929237562002467619021),(1181,64080595611984007657504902),(1182,14765744323),(1183,508967238213845034),(1184,4243030392569378160662),(1185,4464634536725028732953),(1186,9150548936445525671993),(1187,9150593984536427307062),(1188,9150593972441799458873),(1189,64684652643872754857623598),(1190,9150670557827808493768),(1191,14315123807345938333762),(1192,824254950485975182),(1193,98967590600734),(1194,8053899350),(1195,869297544769192109),(1196,67706745750898610778406958),(1197,1058448728581857446),(1198,1062978718233223343),(1199,1085473625686343855),(1200,16644571265),(1201,517964540790104090),(1202,16644833409),(1203,131951596937240),(1204,117659421892654),(1205,936857585822335110),(1206,117661167575174),(1207,15369683039),(1208,4464630029826866511901),(1209,16107724911),(1210,102266258841646),(1211,12483674175),(1212,120960977617035),(1213,14362894431),(1214,981847947531182163),(1215,1089990963436904531),(1216,770176016668516450),(1217,12886327359),(1218,1085491216999882918),(1219,136354072559711),(1220,136353804124255),(1221,576496490189815839),(1222,783706608773414958),(1223,4722659250934244638749),(1224,33249260347934903093248014),(1225,1089999759597133854),(1226,8634085096041432768608),(1227,121504625754220),(1228,1058448728581857422),(1229,130300718579772),(1230,1982691),(1231,102816149790859),(1232,4058499894839288782862),(1233,1085481871218122919),(1234,9150670557827808231592),(1235,131957099716711),(1236,869295345141883022),(1237,102265051201563),(1238,846779546565255338),(1239,869297544702107818),(1240,132505715417264),(1241,8855446081007416115342),(1242,53332488683583),(1243,783709904019308590),(1244,123159933321309),(1245,129206173802669),(1246,131957301846188),(1247,576527280475144248),(1248,3210012722792375828505),(1249,35738289111069),(1250,8892384587557446713513),(1251,1053937981860438171),(1252,427877702486581265),(1253,542264285094298315371699388458),(1254,4722911482202137485337),(1255,544998782937866269),(1256,4243030393119402549274),(1257,9150639008432972570679),(1258,118211459793031),(1259,576524530487926813),(1260,38690090848701209583083600),(1261,65893393987040002136227978),(1262,8080583716079693357154),(1263,130307833036972),(1264,544998784414605404),(1265,68916852360296740290715791),(1266,576524531226386461),(1267,7651246166),(1268,116006262300770),(1269,4464621031426389434448),(1270,522480785270726711),(1271,129207784136843),(1272,102816753819802),(1273,576520132105822237),(1274,1085495067169652879),(1275,16711041110),(1276,8053997654),(1277,64684873982283097050497158),(1278,16616688715103144019930474951534026758),(1279,1049409090042626104),(1280,7651115062),(1281,136347294523422),(1282,828762947891413043),(1283,279807395206457740615961870370),(1284,1085495067505336495),(1285,576527280475177020),(1286,62129588371516),(1287,114360954577031),(1288,66528171671602),(1289,4243030393119402549290),(1290,576520132038721565),(1291,53199193063014718004224026),(1292,8633913992245169733770),(1293,1008927826727501980),(1294,806178421918326806),(1295,1116976274834137143),(1296,4243246591742992531498),(1297,596745436469367255078037430428),(1298,8892199940523017183388),(1299,9150422825756194070571),(1300,1022419931495751815),(1301,130300718776380),(1302,129207314727054),(1303,8670879512143136784427),(1304,4243030392569445408806),(1305,864757652734271518),(1306,819708464468508697),(1307,1116999922856960055),(1308,517967838720778295),(1309,53330676506672),(1310,3357586677581344030751),(1311,132505581207753),(1312,3800457151388492054542),(1313,33249260347934903160397838),(1314,252231819058208793),(1315,544965794837291033),(1316,68916704763853643288092819),(1317,4243030392569445408790),(1318,8892177423074032197767),(1319,1085473624813813926),(1320,990912328639144083),(1321,103915594293390),(1322,96218677321870),(1323,8855301946026721869968),(1324,4722875448457517563933),(1325,1094495670428672202),(1326,1103514963975757970),(1327,869298094457880745),(1328,132504641192071),(1329,65977879126102),(1330,8117553765420777758818),(1331,914289554805743658),(1332,851250702679785520),(1333,66196141802131443843579992),(1334,14698438810),(1335,1085495067505336465),(1336,132506252443864),(1337,129207314825370),(1338,1049409090042396728),(1339,6530723924975274524752),(1340,7416487435123968778406),(1341,4464621029226829250616),(1342,770176016668516426),(1343,1085496718383251629),(1344,9150449786876590481433),(1345,1094495120404332698),(1346,62129588273200),(1347,38690090848701209583083568),(1348,864788995325272093),(1349,4722911481652650139677),(1350,1058469622188753101),(1351,8412728726839155589314),(1352,864776894657568827),(1353,132506990682288),(1354,4722911482203815600184),(1355,576496490391142429),(1356,1121520017039089872),(1357,1058463574136561858),(1358,9187505493132019597506),(1359,66528171802706),(1360,846779546028163211),(1361,864754357555191872),(1362,58032682588093941432188970),(1363,9150449853405299318936),(1364,8117553783566343815315),(1365,1067423488552099932),(1366,1085496168627699915),(1367,564568668145934015354218528918),(1368,129207314809030),(1369,396364600662286361),(1370,292766414727798810),(1371,60479649857598),(1372,60479649833022),(1373,270248416054075421),(1374,544971293200973880),(1375,1085497268139204777),(1376,62129588420682),(1377,1058448728716075162),(1378,8412728726838417309849),(1379,72845455022300008735555609),(1380,8892384613399460028624),(1381,134702725243050),(1382,4722911475605671706649),(1383,594267438372170602137740836889),(1384,436896997308620825),(1385,1094477525197996179),(1386,252231819058208790),(1387,13959913611),(1388,1080959576671240254),(1389,986405980098633922),(1390,544988887400308761),(1391,576514084926349400),(1392,97318457368710),(1393,111063963394187),(1394,576514084926324765),(1395,9150404769024406110233),(1396,544997684231815238),(1397,576514084456497177),(1398,941322697374941276),(1399,3468402267056396263455),(1400,53332421525578),(1401,4722875425365827223599),(1402,1022377595532795974),(1403,409863304178450463),(1404,1085496168627699916),(1405,12215238719),(1406,132505111232621),(1407,4722888953757096697885),(1408,13960298631),(1409,409861654911008797),(1410,576514084926349392),(1411,123615100291544634567647238),(1412,98414009008210),(1413,71032804631084653700776130),(1414,8596759265627917975577),(1415,130307229155533),(1416,132506252296327),(1417,423388397718183962),(1418,810743601982406702),(1419,129207784571019),(1420,4243174525351855054870),(1421,3357586677581343965215),(1422,114362498211975),(1423,698109625463693386),(1424,8670987621624273657938),(1425,544971293200973849),(1426,120960976576587),(1427,544999334170386520),(1428,66524816064565),(1429,986403780672577675),(1430,3468402267055859392541),(1431,4462635249165255837419295248351370),(1432,38690090862213657396961305),(1433,576496490122706969),(1434,123706736320575),(1435,96768768688273),(1436,106115221553213),(1437,1058469622188777682),(1438,869297544366366874),(1439,70375254483032),(1440,436899747497394202),(1441,60479448293438),(1442,522480785875066962),(1443,4722911482203211227161),(1444,8412728729037172129949),(1445,8892267489016110874684),(1446,38689869402193483700592669),(1447,3468402267056396263453),(1448,70730204191756627243262152),(1449,544983389170819097),(1450,1080993118353580236),(1451,123706736353343),(1452,68917073725758914401157277),(1453,14610325769466728251436),(1454,102816485294234),(1455,7158129430352400441490),(1456,1085497815613186190),(1457,4464621029226359300121),(1458,2271899778577775247328590166507581),(1459,124802355322930),(1460,544998784414572632),(1461,1085463728873414798),(1462,61029405646936),(1463,4381495706021261461097490666356870),(1464,131953610055734),(1465,1085496717980950733),(1466,495454789460271181),(1467,986391685037965469),(1468,1089975025887764626),(1469,8929066404872709161106),(1470,4464621029226963197977),(1471,846779545692643467),(1472,8929215044004330766538),(1473,8929282601297611768013),(1474,614091105900283564279824220363),(1475,128655075172406),(1476,8855495625551522644155),(1477,1121502422705299632),(1478,132506923581645),(1479,68916852301775236653883546),(1480,8929070911221921120426),(1481,9187568540778157998282),(1482,134706416484541),(1483,7084346957107501006992),(1484,1013427025824710702),(1485,133056746578122),(1486,132506721845329),(1487,111608014397538),(1488,8412701700842472407194),(1489,869297544769175725),(1490,819754099772031030),(1491,8929305124793776562390),(1492,73148683047312037668110538),(1493,977398780843868354),(1494,129207314882773),(1495,73449401725068866288173190),(1496,1058449279075868826),(1497,8670987639222433071242),(1498,981904030141407378),(1499,134705946779861),(1500,3914955717180496657575112484577334),(1501,819751350858530950),(1502,1121523865061097589),(1503,616566986015765833424005963970),(1504,65289890366482862352572564),(1505,4243161012903637934105),(1506,1085463728604979342),(1507,896312544523829383),(1508,120411087610010),(1509,8634058122828555862154),(1510,1094478076094881962),(1511,1094478076094660755),(1512,544998783340478493),(1513,1049453075944235176),(1514,128105319817350),(1515,7121294495598012334134),(1516,103366643761299),(1517,53332622934104),(1518,52231164887096),(1519,486447590205251631),(1520,118211459817607),(1521,132504708784326),(1522,1067413592007786538),(1523,52896629566744125372121162),(1524,1117025214578155693),(1525,4722659250934311739417),(1526,864795044317855900),(1527,864795044317896860),(1528,873796744135131270),(1529,517972787932479526),(1530,62126769528849),(1531,9150269659934462804023),(1532,544998783340437529),(1533,7158124910807975280774),(1534,1085490669525139472),(1535,3800457151938784780310),(1536,914291204677189674),(1537,7305550224816390029354),(1538,73147133372170714242826386),(1539,5030567478077582940749641472786480),(1540,129207784661162),(1541,6862837375892594237487),(1542,129204025663563),(1543,4722875425365357355033),(1544,4058752127206894788655),(1545,1085473625619234989),(1546,480367284458357021565262503997),(1547,508967238213648426),(1548,8855495625550381531290),(1549,599229175598864247485581377675),(1550,914291204744372266),(1551,4464634545523806363673),(1552,1089992620221554834),(1553,1008906378531954727),(1554,132506856267918),(1555,806178422186795050),(1556,4722659250934311673873),(1557,4243246592293017018410),(1558,128107467563142),(1559,57128607994349596349423751),(1560,119311374540934),(1561,129207784546474),(1562,7158183480145401471146),(1563,72541305137551079327383640),(1564,1085496717980573866),(1565,508967238281003088),(1566,68010121106633110146613403),(1567,100616991817774),(1568,8929021365024385925136),(1569,8929034874177625145458),(1570,8412584591307564245127),(1571,564559297937638673671957897362),(1572,579414275919371929030627737738),(1573,837768498281513018),(1574,4722911481652583030813),(1575,8412526042313250930856),(1576,1117025214578163880),(1577,53332488618047),(1578,8892199939972656521246),(1579,7158183480145401471149),(1580,4243188036700694306842),(1581,614091105900306069081606684840),(1582,846779546699489450),(1583,522480785270988887),(1584,833266548190077098),(1585,544999333566079032),(1586,864790096045736000),(1587,864791740279365696),(1588,4464634545523806167096),(1589,986399381082292371),(1590,981870491076845706),(1591,564558995521747856673916444826),(1592,1058448729185902765),(1593,8707921642169614360626),(1594,8375366807148838051878),(1595,102816753819818),(1596,101716571013289),(1597,8744603470485026955437),(1598,6862977020473640075402),(1599,842269349196808334),(1600,824254950485901447),(1601,1117025214511055021),(1602,4243188036150669582362),(1603,594269252019235509207277502520),(1604,544998783340470301),(1605,8264979100320718872634),(1606,4722911481652985692189),(1607,9187505475537685807239),(1608,73146948904731627220058258),(1609,119857237205085),(1610,8043483048054488809560),(1611,1089950282781990928),(1612,1089990964712218714),(1613,544999332492337208),(1614,963870387493060671),(1615,1121496374854443154),(1616,819718361281486902),(1617,564558995484809328130700501135),(1618,819735405792378943),(1619,819754099772031039),(1620,1058470170803527855),(1621,121510666248348),(1622,123157516910655),(1623,131953610063935),(1624,74957865446135186430820382),(1626,522479686363111484),(1627,8892199941072571752511),(1628,72846340763301508094984358),(1629,13557096529),(1630,96768768532615),(1631,1085466478122491934),(1632,1067455927769473054),(1633,15235211294),(1634,1085496717980590253),(1635,1058466873409249419),(1636,70729023428980979902275750),(1637,72846193360509896266252482),(1638,73148645685392346746077214),(1639,34760085716187645504610333),(1640,436884901674221593),(1641,4949509652880304352908220803940508),(1642,53332622835741),(1643,9003029036946714148894),(1644,990912328639144093),(1645,508967238213894224),(1646,119853277749278),(1647,12281905182),(1648,83568655515672),(1649,129207314808974),(1650,12281626654),(1651,96768768655499),(1652,9150670531985795293352),(1653,1117015863091470423),(1654,1117015867252736089),(1655,684613670324084766),(1656,8597124086889448800398),(1657,8634085116382599127127),(1658,1085473625149415454),(1659,1121502422503882782),(1660,128104850071694),(1661,1053962173062168714),(1662,9187564044872226013353),(1663,128649974505527),(1664,846779546430816403),(1665,463924642387058726),(1666,963875885588070463),(1667,1008921775722152029),(1668,1103511113872875695),(1669,129758144315435),(1670,2287666513556575346717),(1671,279255615845687325),(1672,6936804533563976482933),(1673,3813548622129587178053340458360858),(1674,134706416558269),(1675,4362559536),(1676,66528171753532),(1677,517963990832963606),(1678,66528171720760),(1679,8892393618398818992328),(1680,1121528814071316649),(1681,66527836225598),(1682,63777848959036),(1683,409875400350056474),(1684,576514084792131664),(1685,74957865446148933010784286),(1686,544988887534731344),(1687,576514084792131672),(1688,5030592243527460624716451784818742),(1690,576521231751716895),(1691,63777848959005),(1692,544998782937825309),(1693,8670996655768073355406),(1694,128106460790951),(1695,1116955936083558430),(1696,53332220043293),(1697,8744810635517526139046),(1698,130305752514731),(1699,129207314751630),(1700,869298094457921712),(1701,21651113657702556637281890608794168138860649037980),(1702,68915892994512863035252908),(1703,4888625283148087812209751237345436),(1704,328071252409107388622535564216763174895772),(1705,9150652542330122633384),(1706,517967289569173530),(1707,7121276478999942758446),(1708,16175112368),(1709,99517480624262),(1710,5030634337720442817448982340829359),(1711,72846488287688109966688312),(1712,614091408353130926967228399706),(1713,1117025211424039085),(1714,614091105974070521880817033383),(1715,70730204191751675279655046),(1716,963864338032058502),(1717,1080993118353195178),(1718,1117025756146180201),(1719,4624869764775942602002249773301894),(1720,8412584591307564245134),(1721,1116991675178483832),(1722,129206978723979),(1723,67707889642668919767105558),(1724,73148277209932459902959638),(1725,1089988765688963158),(1726,105565398122560),(1727,105565397893184),(1728,8892389113699277291697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577808,get4 s2577808 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577808 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c465e899f1949 0x32ce127823b0f06 0x1f9c3198a0319ad 0x74c6568d210e2a) (w 0x26406e83330296 0x2c46598095012e 0x2e8c1a78953066a 0x257c1a98759049e)) (q (w 0x37611d878318aa 0x1e3c3cd8a030fcd 0x169c2d4836d0ca2 0x339c65c81d30dda) (w 0x32f406e818d0446 0xd3c1a989530eb2 0x31544af8ba3066a 0x93c11d87830162))) (q (q (w 0x341c04189268163 0x34842d4836d02a2 0x26a40c681d31972 0xd3c1a980130666) (w 0x3564637833506a2 0x63462540dd849e 0xe141ac835b1892 0x350c6af49278476)) (q (w 0x257c41382cf0582 0x93c34789271716 0x35440a84cb001a 0x249e11d80cd0e7e) (w 0xb045c5c1cd0445 0x31261278d591a9a 0x239440b851b1369 0x249c624895f026e)))) (q (q (q (w 0x37439f88150996 0x25404b809901aa 0x1d82493c23b019a 0x206426589271a82) (w 0x35406e873f102a 0x33404a80970132 0x31246a540d58476 0x18541118d43039a)) (q (w 0x112c165824f0c26 0x33406e80d5028a 0x35604c8097012a 0x16a42d381d306d9) (w 0x3764af8bd70666 0x3741b6c3850659 0x2c41b8824f0c2a 0x25c04a844b0e3a))) (q (q (w 0x113c0a8492781aa 0x3484698880c936b 0x257c5eb833303a6 0x10c44da82f5019e) (w 0x25c04a824f0d2a 0x35449387ff0e3a 0x35024dac0b106e2 0x257c5eb85a7128e)) (q (w 0x31263ff82f5019e 0x2f5c2d38ae71a81 0x1cf41b68ae792be 0x1ffc4da86151892) (w 0x2c41b8875f124e 0x1c7404b8095049e 0x35438e8b3d01aa 0x1ea204bc097012a))))) (q (q (q (q (w 0xb041118ce70396 0x32f46ac823b1a9a 0x19346b140d5849e 0xb0604b80d512be) (w 0x350201fc3e5007d 0xb2c673436d8992 0x93c65e823b0f52 0x248c4ac42cb812e)) (q (w 0x1ee4218814b0a4a 0x194c53687bf01b6 0x1c342d485a70746 0x32e419281d302d6) (w 0x313c0c6822319ce 0xb04165834f06a6 0x81434780d512be 0x25c1278cbd1ab2))) (q (q (w 0x267c3d240d58162 0x32f404b80d50e3a 0x25e0588371049e 0x202c38a846f0c61) (w 0x34640e983210aaa 0x169c0d7880d0446 0x18cc2e786110c26 0x356434786850d0e)) (q (w 0x14ac4cf8ca5002a 0xcd45eb813d0ebe 0x52c3ff82f512be 0x93c05883710e3a) (w 0xb06039822681ab 0x2f5c06a82cb831e 0x1c7412782f512be 0xb2a06ac0b106e2)))) (q (q (q (w 0x1a3c566446f849e 0x269458789de924f 0x32b43318d590982 0x74c65c8595124e) (w 0xb3c39e868f0446 0x35645268c8f101a 0x2f5c4af80d5049e 0x2c41b8871d08de)) (q (w 0x93c62d8712924f 0x249c013822503a6 0x93c6ac8a4d191e 0x1c742378bd712be) (w 0x542237c0b106e2 0x182493c44f0896 0x316c30a4061883e 0x4c18180d5124e))) (q (q (w 0x744652824f1ab2 0x2f5c4af81cb08de 0x107e05883710e3a 0x5143898b0d0ffd) (w 0xc0c167880d083e 0x1a3c5eb801312be 0x35439e824f1ab2 0x32940e580b106e2)) (q (w 0x107e237871d03a2 0x93c1a989c512bd 0x32b24dac71d0396 0x2b9c192832101ba) (w 0x249c30a81b912be 0x93c20f89b50ebe 0x2c41b880d50e7a 0x11bc38e81d1194a)))))) (q (q (q (q (q (w 0x1c74026832e81bb 0x107c5ec8ca4883f 0x894237871d06a6 0x2f5430a441f849e) (w 0x88c20f824f124e 0x11bc06a824f01ba 0x93c247822481bb 0x123e38e80dd03a6)) (q (w 0x2f6449389a317ad 0x88c20f848f194a 0x35423780dd03a6 0x2c41b8824f0e3a) (w 0x3566aa86f28163 0x257c06ec2bd0655 0x107e12780b10446 0x11be1a8834f189d))) (q (q (w 0x3564111818d083e 0xb3220fc0b1049e 0x257c190846f031a 0x356420f81cb1a9a) (w 0x107e0588097049e 0x209c6b286351455 0x1a3c328864d104a 0x8ec058824f1ab2)) (q (w 0xb0c4af8335083e 0x35646ae448f8162 0x4f401d49a3849e 0x109c1ae8607088e) (w 0x171a4dac1f90b8a 0x26d4526c6130846 0x9d40ef8c4b13f6 0xb340fc87af0ca6)))) (q (q (q (w 0x1bc3d489a312be 0x89c111823b00e6 0x107c247824f19ce 0x2c432680970162) (w 0x33d41b98b14812f 0x25c3268afa84eb 0x123e1b986ec883f 0x26bc4d1c9c70659)) (q (w 0x26324dac34f02ee 0x3e462c448f891e 0x2540ca82cc931b 0xbc51649c7800e) (w 0x3441668027159b 0x123c4da813d0236 0x14c0b982f3138e 0x26bc65b834f065a))) (q (q (w 0x123e04b8afb12ee 0x2b9e3208a5d1675 0x2fc298849511c9 0x44c0a88ae70556) (w 0x19441c5825b083e 0xcb44e389b50ca6 0xbcc4bb8cb7069e 0x123c04b8afb02e6)) (q (w 0x1e3c6aa878a891f 0x1f7a573c79b0f1a 0x1fbc3f087e31aaa 0x46c5ab8ae706e6) (w 0x3cc02989c7091e 0x194432989af065a 0x5cc1a782f3196e 0x123e04b8afb12ee))))) (q (q (q (q (w 0x326c16786db0715 0x1fc43f184dd0c6a 0x326a36dc7ef0e76 0xe2c50184dd059e) (w 0x1e6c39b879d0f1e 0x25c36d837319ea 0x297a36dc48f083e 0x95c13a4a5f84ae)) (q (w 0x9d6247809704a6 0x2b9e3ae82ff0fc5 0x355c586c37312a5 0x2cee247809715f6) (w 0x150405e89b10acd 0x2e6422a86130bca 0x1f740bc868f028a 0x29d430a45e586e6))) (q (q (w 0x1374476868f14eb 0x1a5434785e50fc6 0xdcc39d87f1059e 0x9d420f809705ea) (w 0x5e44d245e59676 0x1e6c501868091db 0x7ec292832b04fe 0x5143ac88ed0b9e)) (q (w 0x9d457d89770d1e 0x107c04b8b3b070a 0x1b6a2f2c5e50f1a 0x179404b8afb0ca2) (w 0x2c522f2c2f5070a 0x17945d186db961a 0x9d4247809712ee 0x1d744b88c3e8bcb)))) (q (q (q (w 0x23b61b987f10fc2 0x19443cd8a030d09 0x23b43c687590a4a 0xbe41c5833508c2) (w 0x25c57d868f0bca 0x1e3a2f2c275083e 0x1a142e7852b1526 0x1d643cd8a030d06)) (q (w 0x118419a841f0d1e 0x23b604b82750716 0x25c64db8b35024d 0x194c38985950cba) (w 0xdcc3f887ef0c6a 0x2bec156868f11da 0x9d44bb8ba3083e 0xc945d048ed812e))) (q (q (w 0x17941fa84470b9a 0x2c364ce809712ee 0x2d5e3ca83730fd1 0x23b40ba8b0d0715) (w 0x2cd43c74b0d84ea 0x2f5e26884c90e6e 0x2f5c58688f50c29 0x1e743cd878b1406)) (q (w 0x9d420f868f06e6 0x23d604b8afb0ca6 0x2e6405e85a91205 0x1f763ee81751706) (w 0x18d43ee87e70fc5 0x23d43f8875d0fde 0x2bec34788ed0ca6 0x118419a85e5083e))))))) (q (q (q (q (q (q (w 0x194404b82750716 0x2e8c36d809715f6 0x9d4247809712ee 0x123e501866088c3) (w 0x17962258c7b0c25 0x9fc3cd89931a7d 0x26940fd832b04c6 0x2d5c20f8c8302f2)) (q (w 0x11841c282f91676 0x25c4bb8afb04ea 0x9d44d246db86e6 0x118417c8b3b02f2) (w 0x9d620f809715f6 0x131431a891d16ad 0x178419587eb04c6 0x1dfc3f8827503f6))) (q (q (w 0xe1417c8b3b0db6 0x25dc57d841f08c2 0x137c2cf4097812e 0x9d634786610cbe) (w 0x1fb43298971164d 0x2bec5ab87f1055a 0x11862928962883f 0x193420f44c581f2)) (q (w 0x5a220fc09715f6 0x18d43f7459f8696 0x107c32686510fe2 0x18d4450441f95f6) (w 0x18d462146db914a 0x2400780130e22 0x374110475d8db6 0x90c0e58c6081bb)))) (q (q (q (w 0xbe4328875d0443 0x1f7620f82f305fa 0x2252110c221083d 0x107e347889d152a) (w 0x1c443778c690df9 0x1f8e004800f0026 0x25c3f1841f1149 0xbe417e82f3059e)) (q (w 0x37a110c2210fba 0x90c5d1441f84e6 0x1f8e31a88b48fbb 0x220a476ca0d1161) (w 0x220247ac7790a4a 0xe2a4b8c7770a4a 0x25de1a789af0432 0x1d7a54accff100d))) (q (q (w 0x1c6a586c75906e2 0x32bc349868f0d5e 0x5146568141012e 0x1abc38f4b3b91f6) (w 0x5146568b3b06e2 0x17641a58b0d0282 0x32bc349868f03d6 0xa1a0f5c8fb012e)) (q (w 0x27c238834d0516 0x44c66c86e5065a 0x14a43fd87fd0dd6 0x136c26a85170a36) (w 0x1a3c47b855b0996 0x1fdc19a823b0d2a 0x1c7c39e843d1002 0x7ac04b8caf06ea))))) (q (q (q (q (w 0x514656813d0282 0xd2e38e88fb161a 0xdc438d843d18a5 0x51465681410696) (w 0x23ec04b8caf161a 0x63c4858226869b 0xa7c048895302c6 0x144c1cc84170272)) (q (w 0x7440e58b3b0456 0x1e34089832f065a 0xd3428b851b0cfe 0x514656834b06e2) (w 0x2bec47d8b0d0282 0x1ff21a5c3350e3a 0x30721a6c78d06e2 0x1a4c1978513037e))) (q (q (w 0x18bc31144d58e3a 0x136e22c867d04c6 0x1a3c1158cbb0c05 0x23ec04b8caf0d26) (w 0x323c13a879c8c47 0x7ac04b8caf059e 0x19f4296852f0692 0x1e443bd87870f26)) (q (w 0x14ac656814b0e6e 0xe2a357c8fb0696 0xcac0e586af0c46 0x23ec57d850d09b6) (w 0x135408b8115194a 0xcd428b867f152a 0xd2c292834d0e3a 0x19fc3498a7c89b7)))) (q (q (q (w 0x159c25084b88c47 0x311c01b82a1053e 0x30d43c985170456 0x143c1f486230656) (w 0x25c57d871b09b6 0x45449e88fb029a 0x14ac6568a9509aa 0x1c7419a85170cfe)) (q (w 0xde1a58525069a 0x1882250c93d1869 0x311c13c880b1942 0x2a5419582630942) (w 0xdc44018115127a 0x136e3498c1c8943 0x125624a84930555 0xaac3138b930c81))) (q (q (w 0x136c2878495017e 0x52c0918389188a 0x2fe0df83711006 0x136e03988ff085d) (w 0xb3c64782751019 0x72c19380bf0716 0x200439e88030942 0xdc1b887f70f46)) (q (w 0x135408b8115194a 0xcd404b8caf15f6 0x14bc28b834903d6 0x52c33f867d0a5a) (w 0x2a54292834d11f6 0xd2c2958cad0e3a 0x17ac2b98b82806f 0x2fe0e9895d0b9a)))))) (q (q (q (q (q (w 0x202a0f5cc730f35 0x7ae0f5837118e6 0x9e405f83f30bd6 0x98c1218249194e) (w 0xcac5ec832f16be 0xd3449e803703a6 0x14ac292867d195a 0x25c38e8afb0a2e)) (q (w 0xde1a5833511f6 0x202c05fc6351019 0xd26501879a84eb 0x7ac250c27506e2) (w 0x329c2e482790efa 0x2d7c12182490bd6 0x1c7404b8afb07e6 0x7ae131839911f6))) (q (q (w 0x2a742b38cf10cd9 0x280c48583f387de 0x13561cc8afb0f36 0x9d41cc807307e5) (w 0x329457d84d506e2 0x9e463b82a10d02 0xdc347817302f6 0x2a542e881170a16)) (q (w 0xcac5ec832f03d6 0x25c657871d066a 0x295465341eb91f6 0x2bec47d8073024a) (w 0xcbc08b8ca503d6 0x49619a871d17b2 0x7ae18482490715 0x6fc0e98c171529)))) (q (q (q (w 0x2bec34981250543 0x23ec04b8caf0e3a 0x15408d412587d2 0xa841f9cbd9065e) (w 0x32bc57d8693024a 0xd2c0918335012e 0x4961f4871d11f6 0x2a52150c4a10d01)) (q (w 0x13562e785d112ba 0x1a4c3478a770715 0x25c65784d50a5f 0x327a2f5c335024a) (w 0x2e42311c32b17b2 0x2bec38e8ca70396 0x16b41f084868cff 0x2eac1cb8426890f))) (q (q (w 0x47a372c5650d5f 0x10bc460842b072e 0x19b4565863f0436 0xc0c1c584870dca) (w 0x1924325867f02f6 0x25c38e8afb03d6 0x47e09288fb066a 0x1c7457d85eb11f5)) (q (w 0x1e843e344878862 0xe244cf84db194a 0xcd43478655090e 0x32bc09284d5006e) (w 0x1c7457d88fb012e 0xdc44024487823e 0xa8632782a08bd7 0x135401b868f090e))))) (q (q (q (q (w 0x23ec04b8caf024a 0x121e08f871d15f6 0x32aa2f5c5eb0f29 0x19fe32a896d0b3a) (w 0x159a150c68f0541 0x329415086af0cfe 0x2c04215842700e2 0xdc1a58123090e)) (q (w 0x25c657812509aa 0x47c38e8afb11f6 0x454635832c823f 0xa864ec880c824b) (w 0x136a243c1d31869 0x334c19686310a1a 0x72c0c78ca704f2 0x329411282271452))) (q (q (w 0xbbc4cf87c71216 0x2cda177cafb0e3a 0xbd467b81510396 0x2bec38e88fb0716) (w 0x18cc17784a089ab 0xd2c091811f09aa 0xdc3478681066a 0x9340fa815085df)) (q (w 0x32bc57d869505de 0xd2c09188fb012e 0x65a177c11f195a 0x1fec4068be103d6) (w 0x89c39e84cb09ba 0x10f438f806f028e 0x2ee42ac855b0862 0x1a5434782ef06e2)))) (q (q (q (w 0xcd447d8097195e 0x2bec08f8cad006e 0x25741fa83f2806f 0x173c2e88a9503a6) (w 0xcd41a58123006e 0x25c6578afb0e3a 0x9e44ce403791f6 0xcac5ec8c35188e)) (q (w 0x15f457d88fb0e3a 0x329458f8ad2823f 0x88c0c78525133a 0xd4c1c38ca7161a) (w 0xd3408f8351069e 0xfa434a83f907ea 0x74c2e4895d0732 0x174454a871d0b9e))) (q (q (w 0x2bec47d8097195e 0xe641d18b8885df 0x47c6b5434b873a 0x2bec1a58243070e) (w 0x47e38e88fb012e 0x2b4c08a8a150699 0x35ac5868ca5133a 0x8941a8835300e6)) (q (w 0xd2c08f899f186a 0x25c38e8afb0d1e 0x47e177803711f6 0x264c2b583711015) (w 0xb9c1a644d5952a 0x25c657871d022a 0xd32173c03711f6 0x1c7428b852514a2)))))))) (q (q (q (q (q (q (q (w 0xb9c199809f141a 0x2a5401b8097195e 0x8940398ca5023e 0x23ec1a98b0d133e) (w 0x32945ec8afb0e3a 0x1c744cf822500e6 0x28d447b42e795f6 0x32b41b8871f0e7a)) (q (w 0x1a5409e81451676 0x8ac1778097195e 0x19fe47d8afb049a 0x47c54a80371419) (w 0x47e47d8097195e 0xbc21684311175 0x45c65280730452 0x14941a68bd9065e))) (q (q (w 0xbbc04b8caf023e 0x23ec38e83870456 0xb9c33f8b0d15f6 0x29405389fc823f) (w 0x32ba052c12f025a 0xdc47d8097141a 0xb8463140a7952a 0x32bc250879d0b2e)) (q (w 0xb9e3c088fb012e 0x1c7408f81d3014d 0x28d42ae40a795f6 0x4f438f873d087a) (w 0x29c2958b0d0282 0x25c65786950d1e 0x2a742b840a791f6 0x10b41f7850d096a)))) (q (q (q (w 0x24f465280731602 0x14942b3834d022a 0x200c0e981d10a2e 0xc9c2188145161a) (w 0x1c740538cad023e 0x13ea250cafb11f6 0x329432780730db2 0x199c24c81150c82)) (q (w 0x14942508567069a 0xdc1928a0d0a2e 0x47c0e98a9503a2 0x52c0a28b0d15f6) (w 0x25c657871d0862 0x12660538cad11f6 0x14941a68c1d0a25 0x6fc17786930a2e))) (q (q (w 0x2bec08f81d3152a 0x23ec38e8145161a 0x283424c80a7195a 0x2a5401b8097195e) (w 0x23ec57d811f03a6 0x13542de40a78e3a 0x6fc17786930bd6 0x1c7457d81d3152a)) (q (w 0xa842f54499823e 0x1a4c34784990c92 0x29c1778097195e 0x7d465640a791f6) (w 0x25c65786950296 0xa86053837111f6 0x13743ce8cf70715 0x19fc38d8cad11ee))))) (q (q (q (q (w 0x1a541a98141028a 0x72c47d8097195e 0xdc438e8afb023e 0x10c42974499814e) (w 0x124c67c866c8943 0x144428984b90846 0x12841a78325194e 0xbbc04b8caf19ee)) (q (w 0x1e4c57d811f0396 0x1c7449e80a706e2 0xb9a249c8fb0ace 0x13443c585eb0c9e) (w 0xdc426084930f3a 0x19241f542e7814e 0x29c1b887930926 0x165c2f54493927a))) (q (q (w 0x124c3ce82e10cc6 0x1494656834d05ce 0x28341f485170a56 0x1a3c24c8b0d0b7e) (w 0x23ec04b8caf0d26 0x2a540df82ef006e 0x2bec38e811f03a6 0x1cda01bc0a706e2)) (q (w 0x29c1b880370542 0x19443268348806f 0x47e65a8796814f 0xccc20f8357065d) (w 0xd5413983288543 0xd4c085832885cf 0xd26676855885df 0x17221a6c1930dd9)))) (q (q (q (w 0x1e0c0e98cc11986 0x255c4a944938476 0x126611d8783136a 0x128604b8cbf1305) (w 0x25426ac04d0dd9 0x1ebc6b544fb804a 0x8ec3c185e703a6 0x260c12588fb02e2)) (q (w 0x1a4c4c985bc8a5f 0x32c22dfc7970ba2 0x19443cd879d059e 0x1cdc326879d09a2) (w 0x23ec329878b05ea 0x1e645f286108bcf 0x1e5c4c986630b2e 0x6e40d8898312b6))) (q (q (w 0x1e0c349868f05f2 0x1e5416182cf0476 0x194c3c584d10ca2 0x17ae3ce82f50e6e) (w 0x1e644a981cf0b7d 0x17ac2f3809705e6 0x8ec3c186510f2a 0x31e44c145e7837e)) (q (w 0xd4418a45eb85f2 0xcac63b85eb12a6 0xdc32682bf0bce 0x179e17a823b0f06) (w 0x17ae39b84d119c9 0xfca320c4d11a35 0x4437646678a16 0x134529467f8016)))))) (q (q (q (q (q (w 0x43c17346958666 0x1a5634a832a85cf 0xcca08fcd6b023d 0x193401b46d9812a) (w 0x194469c879a8e3b 0x42c08a87590f1a 0x1e745ec8333066a 0x1e0c01b827d0e3a)) (q (w 0xd344c1477b8476 0x8ec3c18353021e 0xd446b5434d806e 0x6444c18499012e) (w 0x1e3408b86ed0326 0x1c743ce85e71a72 0x19443cd87af066a 0xccc1a68759006e))) (q (q (w 0x6463bd823b0f06 0x1e621a6c02509a9 0x260c04b8351023e 0xb34053834d0452) (w 0xdc2f387af0322 0x1e0c19983350ef6 0x1dec485411f8476 0x1e5448e87968323)) (q (w 0x280c13181910892 0xdc08f827f0f36 0x64638e823b0f06 0x107c3ca84931999) (w 0x1e4c5018191031a 0x9fc3cd82630e3a 0x8ec3c18037023e 0x1e0c5b38c188323)))) (q (q (q (w 0x280c4c180970476 0x1e5a1a6c71d0f36 0x280c3cc834d054a 0x1e6c0c88983012e) (w 0x47c131827f0646 0xdc11d87830d1e 0x1e6208fc3350e3a 0x18d419a8097196a)) (q (w 0x1e0c65f8c348323 0x260c08f867f0476 0x1e0a191c77b012e 0x47c01b823b135a) (w 0x47c19543238646 0x1e6a1a6c23b0f06 0xdc08f88ef199a 0xd34131823b0f06))) (q (q (w 0x35ac0ff85c88933 0x1e4611b871a89ab 0x135408f85e70715 0x23bc4ce87850932) (w 0x8ec3c18037023e 0x14bc5af43238646 0x1e4c249841f0b92 0xcbc3bd867f006e)) (q (w 0x260c08f823b0f06 0x98c1918375199a 0x23bc3cd899d069a 0x8ec3c18037023e) (w 0x23bc3cd8a030f2a 0x1e0c01b811f0e3a 0x16fc3cc411f8476 0x8ec3c181d3037e))))) (q (q (q (q (w 0x6f2191c795023e 0xc8c2508227003e 0x9f420f82c70dda 0xdc2f3879304e6) (w 0x1e0c08f81d10396 0x13ec166401f8476 0x12840c68227069b 0x72c01b85e712a6)) (q (w 0x124e11d8783023e 0xdc2f3821f0699 0x28c688434d823e 0xbb426880e70cc2) (w 0xb3406080d10e6e 0xdc2f3868f0326 0x1c4a051c9830f0a 0x1bb404a82cd0432))) (q (q (w 0xdc2f384930146 0x47c0e981d10396 0x260c11d8783065a 0x19343ce801f0646) (w 0x260c01b86530f16 0x25447182cc803f 0x33e44a980a30dda 0xdc2f3832d069a)) (q (w 0x47c4c181d10396 0x1e743ca823b0f06 0x1cc67c40a38b2a 0x28c13e841f0dda) (w 0x1e543c58993003e 0xdc3c9864d0ca6 0x260c0e981d10396 0x7e08f823b0f06)))) (q (q (q (w 0x1cdc17684d1091d 0x1e2c32680d10f3a 0x1a3c0c98653059a 0x260c3c280370bce) (w 0x47c00f83210f36 0x326a051c23b0f06 0x1cdc17684d1014e 0x28c3768785019a)) (q (w 0x8ec3c1898303a2 0xdc326879d023e 0xd366a987128147 0x8642df87991aca) (w 0x72c0df8793031a 0x47c11d878303a6 0xb32247c0370c9a 0xdc2f3848f0146))) (q (q (w 0x1e0c4c1801f0642 0x347200fc11f0476 0x7c3ca40a389a2 0x194401b86530f16) (w 0x194401b401f806e 0x654566811a891f 0x2040a0832d138e 0x8640d481dd04be)) (q (w 0x8ec3c1838b03ee 0x25c08f80370bce 0x2f5c59341a9803e 0x6343ca86530f16) (w 0x7e41a78a0312a6 0x1e0c38e879d0352 0x1e6408f80370476 0x123c3cd801f012e))))))) (q (q (q (q (q (q (w 0x124e2f58b268353 0x7c04b8799019a 0x1934501879d0f2a 0x3442494499806e) (w 0x1e6450184990dda 0xb34247879b012e 0x19343ce8795003e 0x6a601b85e70352)) (q (w 0x9fc00f80970645 0x8ec3c180370352 0x1e2c5eb8d2a8647 0x193432987950f3a) (w 0x6a413f879b0646 0x1e6401b823b0f06 0x10aa0d4c01f012e 0x1e6a027c04f00ae))) (q (q (w 0xdc19686510322 0x75c3cb8053003e 0x47c11d87830352 0x6fc2df87948323) (w 0x75c00f80970f32 0x47c01b827f0352 0x337c0c8823b0f06 0x95c549401f806e)) (q (w 0x64651585c8823f 0x1e520d4cb690f31 0x108c2e6427f8bde 0x123e08a8b5e8647) (w 0x14ac34e81c515d9 0x124e3c783530eb2 0xfd455883970781 0x1e2c26485588933)))) (q (q (q (w 0x1e6c34e84a18c9e 0x18542d3879d1a32 0x14ac0e283350926 0x254c12b83530eb2) (w 0x124e3c78351069e 0x1e2c26581f50e6d 0x1e6a0facbdb0c96 0x7d43ce8d190942)) (q (w 0x14ac34e81c5066a 0x1e641a987590f1e 0x158433641f58926 0xb844e044939a2a) (w 0x13ee1a38c288943 0x14be3a3854f0e6d 0x1cfc19683351a31 0x192c3ab863513da))) (q (q (w 0xfdc0128bf119c2 0x109c2168aaf0a16 0x1d542b584a30a2e 0x2ac43a8874f0c9e) (w 0x14c41d8852f0776 0x71429987450e9a 0x1d242a687368b7f 0x7142b185bf0bcf)) (q (w 0x17ae31a8d368b7f 0x1d3400780130979 0x230a33fc74d0012 0x2400b41a38346) (w 0x1c7644c8013001e 0x58a3bdc1cb17b1 0xc723d0c0130012 0x17d445347a38476))))) (q (q (q (q (w 0x25d400147c78bee 0x230e07b876a9177 0x2682471c23b1201 0x42446148ef80ca) (w 0xdbc0c38a309187 0x5fc0df822291ff 0x32c06187469203 0x1fcc0e1880692eb)) (q (w 0x27063518696935b 0x3c0098009125d 0x27f611d8a3093db 0x1401381df0449) (w 0x3fc0848758942b 0x1e0c06288149453 0x3143fd4a2b8e7e 0x1d3a518c9750e7a))) (q (q (w 0x27b253bc1870186 0x2437749ed910e 0x29f644a800f0026 0x268254ac0131885) (w 0x2b360328aaf830e 0x2bb6390881f0f06 0x22b2586c4d11785 0x1a5a58fc80d030e)) (q (w 0x113c30a4b37838a 0x2d5e06582b89677 0x8425b3c23b0635 0x61c2504b89837e) (w 0x33c06981629727 0x2eae2fb86969733 0x8cc4c54bb99112 0x2f6e1b3801e97af)))) (q (q (q (w 0x2f7a5f0c373003d 0x5dc5534bdf8ba2 0x1fec5188a4a954f 0x63c1134be58476) (w 0x51468b882c982f 0x12ec1ed86150456 0x20b41c4866c983b 0x1a6434f863310e6)) (q (w 0x1da419f86870d12 0x145c38385cf183a 0xf6c30a83d91996 0x210c22a84bb0762) (w 0x1943c5445590d2 0xd061a083448d13 0x30d21a2cba71249 0x1140e447078402))) (q (q (w 0x14a429386f0808b 0x30761fd85cc8393 0x11610880450429 0x1972108c94506f9) (w 0x85626c855d079a 0x247a1e6c1d10d29 0xfa43b346958216 0x310e1758a06987f)) (q (w 0x155a622c0710449 0x2e7c2134c4787ea 0x314e0398a189893 0x31560398193044d) (w 0xc5262cc3f51601 0x336218acc7918ee 0x35ec34149e993d2 0x2c6e11d8b1a98b7)))))) (q (q (q (q (q (w 0xb52108c6490421 0x8ac68b4c61820a 0x31ae1fa8b1098d3 0x21c2637c23b0d2d) (w 0x251455e4a139426 0x20b419c823b10e6 0x1a7c11d837c98e7 0x1b045ad4c7b8672)) (q (w 0x2d6e470886e8d83 0x284c639c64918e5 0x20b419c87fb0476 0x91c3da4a13837e) (w 0x1a7c48a4c9f8496 0x284e5098814922b 0x210c1e083a708a9 0xfc42e544558896))) (q (q (w 0xf6c5584ca58bbe 0xfd451e8862994f 0xce411d899d0b9a 0x249251ec87104d2) (w 0x28f43fd4cad87ea 0x1e2c639886d105a 0x11345fa8724947b 0x2b6c298870e97eb)) (q (w 0x210c434844b14e2 0x159c28b8a0c98e7 0x13dc639886f17ea 0x1d1c1b081c5124a) (w 0x17cc63d894505b2 0x16c4416833910d6 0x20545098a3d0ff6 0x284e2f9886a86c3)))) (q (q (q (w 0x140a51ec2db18f5 0xd722dbc6870b6e 0x31e4518895f027a 0x65c15c817302e2) (w 0xc740df8a4f02fe 0x285c084823b00e6 0x20543fd823b0212 0x28bc18e4a4f849e)) (q (w 0x155c28a851701e6 0xc3c038891f08ea 0x293c43183f509b6 0x17bc436886f049e) (w 0x205411d89e70be6 0x1192517c68b0c32 0x28bc1b044658796 0x43428a4a2f8f16))) (q (q (w 0xc3c038891f08ea 0x2db443183f509b6 0x51409e886519da 0x17bc436886f049e) (w 0x186432489e70be6 0xffc2408464949f 0x15bc28085590ab6 0x1c4039891f010e)) (q (w 0x424348868b10ce 0x293c3b444658a36 0xd8440a8a2f067e 0x8ec69189f88903) (w 0x5143b44a2f8c32 0x28ba5b6c0f7149f 0x2b6a5fac8150902 0x60c31c4c73887e))))) (q (q (q (q (w 0x197c15c860109be 0x93c437859714f6 0x8ec3d988410456 0x285a26fc68d0ff6) (w 0x240415c46018476 0x1d1c51884df063a 0x2db443589f90296 0x1fec11d8bf5038a)) (q (w 0xd8424086190f16 0x28bc40a44df902a 0x18e40a281c48c73 0x120426f833f0ed2) (w 0x65a240c361102a 0x140c0b983e909b6 0x11941138a5306ba 0x14ac40a80f70d22))) (q (q (w 0x266c4d244658ed2 0xfd44dd835d02e6 0x2194295846510c6 0x4f419a87690296) (w 0x21bc3a3824f12be 0x17cc2f782e110da 0x1a2c32489e713f2 0x1e2c1b087fb10d2)) (q (w 0x119624082cf0c32 0x1d1c31c814b0389 0x120423289f905c2 0x119630c83610ff6) (w 0x21aa240c33f149d 0x93c26fc86f0bde 0x4f468687688c73 0x240415d499b8476)))) (q (q (q (w 0x8ec4cd8a310632 0xc6a480c7fb04d2 0x18e4480431b96da 0x2f92480c871102a) (w 0x21c41c5813d059e 0xcfc3b48639102a 0x18e640a8901066a 0x2192480c3ab1271)) (q (w 0x8ec49cc1c5156e 0x9a411d831b1337 0x21c43fd878b0c72 0x51449c431b902a) (w 0x18e418d833f0ed2 0x119440a878b0476 0x6fc3d1431b86c2 0x18e634d8b3688cb))) (q (q (w 0x343a49cca1310d9 0x152458249a58476 0xa6c4af45498d3a 0x18644f349bb853a) (w 0x88c01381969427 0x9c5ea4a17844a 0x29ee2d28902945f 0x21b24e8c23b13a1)) (q (w 0x115c2154ab78f96 0x8d468b44579182 0x164c1e485a2960b 0x10741d843c98b1e) (w 0x21aa2d1c6131362 0x2f963ef8b378bee 0x8ec18c4bf58636 0x2cea657c2690633))))))))) (q (q (q (q (q (q (q (q (w 0x266c40a4cb184b6 0x404630499b97ea 0xcfc07b89d08203 0x21ba527ca4f17eb) (w 0x2a4e2e785d11526 0x1e2c4cd8b6d0f45 0x2054240881506c2 0x31ba240c99b06c2)) (q (w 0x14244374b6d8d32 0x31cc2b4818708aa 0x249465685cd10d6 0x6fc0e1886d16da) (w 0x1fec42188730902 0xc6c4cd8be50fbe 0x21c218dc649102a 0xc6c3c587fb149e))) (q (q (w 0xc6e1b088151336 0x2a121b0cb370d2d 0x8ec61344818862 0x266e518878a8a13) (w 0x159a24bc4970b45 0x27423c45a38982 0x112c30a44798c62 0x2cde328831a949f)) (q (w 0x34625b6cabd10e5 0x8ec5b64be58a36 0xf5a5b6c8150672 0x309e2e6849f00a6) (w 0x34625f2c33917c9 0x8540e44c618672 0x345c34181ef0d6e 0x210419c86ab1a32)))) (q (q (q (w 0x21940e287b310ce 0x35ec4388873102a 0x2db417582e5166e 0x7fc2e5421590e6) (w 0x193410a46ab83ee 0xc6a10ac82d0636 0x4fc3a34b378c9a 0x85411d8abd05da)) (q (w 0x2db641688150672 0x2c4a659c23b11c1 0xfa41fa88631252 0x2db454d876908aa) (w 0x205410a88430896 0x205434f823b16b6 0x21ac55b886b105a 0x20b440a869f0476))) (q (q (w 0x32b422a492990e6 0x205410a89251706 0x26741a2831b0ca2 0xd16494831b0ca2) (w 0x2b1453885170705 0x210c4348c731526 0x8ac1768747124a 0x85411d8d1706fa)) (q (w 0x20b440a83390d3e 0xd14436892910e6 0x17443288c5a842b 0xd14436821510de) (w 0x20b440a83390d3e 0x1da210ac31b10e6 0x193410a4345939e 0x114c54e42158636))))) (q (q (q (q (w 0x24a631a877688ab 0x2a4e47e89a7114d 0x220a55bc51b1105 0x1f2c4564b138f5a) (w 0x2d6e0e587128f97 0x2dfa5b6c2330aa5 0x26e42ac4b7f83a2 0xccc0fc835e9707)) (q (w 0x13245724c5b865a 0xe3c1c984ae996b 0x246e119891a996f 0xe0265fc1d31a41) (w 0x1e6211ec2d7047a 0x1c452a4cc184fe 0x333628d86849987 0x74c1978bed0665))) (q (q (w 0x334e039822897db 0x5f266bc46f12bd 0x132445b4cd9869e 0x337e2ad8559087a) (w 0x1852672c69b1119 0x33c622785a704b2 0x9160e582450449 0x122650f84890e79)) (q (w 0x287e50f8a810e81 0x128c51880c70e6d 0x33d60e78c389503 0x1e860be800f0f41) (w 0x33de009800f0235 0x1a5a67fc0cb1a35 0x17dc5214d0d8f8e 0x95412c80de9487)))) (q (q (q (w 0x96628e8d2e84ab 0x2a524d1c9a30655 0xb6c38f4a959142 0x146c6944d0f8e66) (w 0x345628d887e9a23 0x46a694c51b0e4d 0x3e443f4d2b809a 0x33dc1994d2f8eea)) (q (w 0x8244904cf78f42 0x972104c109063a 0xce4104425d836a 0x15dc32e42098d2e) (w 0x101c5b2431d8af6 0x62a2bbc6810d0a 0x82c15c4b65878e 0x1a5608786949a63))) (q (q (w 0x46a699c4c90f59 0x33da69fc005000e 0xd040e44cf781be 0x1400381209a83) (w 0x353608487f29a97 0x976309825d0c1d 0x24ba513ca271165 0x8226a9c10f0216)) (q (w 0x1bba104c3670d3e 0x254a6aac011002a 0x1ed26abc35706aa 0xb6c6b94d5d86aa) (w 0x4c3864d5f974a 0xdfa6b1c00f0012 0x4c37e4d8386ca 0x21f26c2c00f0012)))))) (q (q (q (q (q (w 0x1b741784d878a36 0x1ab6356832a8dbb 0x1e620fbc1f70f41 0xdac3ce47918f22) (w 0x97a1b5c8270ef2 0x208a6c4c17302ee 0x25c2524c0b9816 0x363619f87a29b17)) (q (w 0x1ee26c5cd8b0005 0x363e009800f0012 0x36461c5825b02a1 0x363a6c2c89d1b09) (w 0x14ac3bc4d8f90f2 0x365629587749b27 0x345669488f71a29 0xd22694c9270c25))) (q (q (w 0x132c3a743499372 0x36661fa8bb29b2f 0x8143d787c7162e 0x1a5a6cdcbe10d2e) (w 0x10c46cd4d9d97c2 0xd646c74d9b8aba 0x17dc43d4d8f86b6 0x366c28d8be10d2e)) (q (w 0x35d26cdc4cb0ab2 0xfd45d9849f893e 0xd3c5bb8d909b3f 0x178420f87a105e6) (w 0xfd42e385cd0b02 0x38c2a887af1a1a 0x2e9a5bbcbe11b36 0x2ddc228c4510f5e)))) (q (q (q (w 0x19442518be1040a 0x368659f887a96ef 0x22d26d1c6970bee 0x368a6d2c87f1632) (w 0x2dde2658be116ee 0x13343df83a30781 0x54453785a90932 0xe2c3268353124e)) (q (w 0x114417c817504ae 0x368c25180e30aa2 0x132c5f082050ca2 0x2d02228cd9b16ee) (w 0x3482537c51b0212 0x348c6b94b7784ae 0xdae1b588b29b37 0x2c9a322c49d0c89))) (q (q (w 0x21bc4358da79af6 0xd826d4c87319da 0x11462288be10ca6 0x2c9a4dac2731369) (w 0x1ccc46e872f192e 0x209c567881e9b57 0x36b66458816959f 0x15626d7c1470e59)) (q (w 0x23dc3994db19b26 0x2eac3a74db3916e 0x11462288be11b6b 0x2eca6dbc02f0329) (w 0x2ece1fa86531aea 0x36e610288c51b39 0x19346ddcbab1159 0x58c2e64dbd97c2))))) (q (q (q (q (w 0x1dc465a886a9b7f 0x4f46de8d9d0bee 0x358a228c65308a2 0x10f46ca476f8ede) (w 0x32d62ac855d1b56 0x32d4264863910dd 0xe2a31cc6570aa2 0x73c26a4cb5869e)) (q (w 0x286c28a4ba39746 0x5c45114a1b8a26 0x358e6378c4a9447 0x1c6638c843d0ee9) (w 0x20526caccf310d9 0x1c626dec73f0996 0x208a38cc55d15ca 0x1c426e0c72111ee))) (q (q (w 0x370e379870d17a2 0x209a567cacf0e7d 0x8ec39f8825119e 0x35cc3ae89429b8b) (w 0x233c3884dc78cfe 0xfa25ec6f3097a 0x80c030403f8376 0x2c60588afa80c3)) (q (w 0xc7a101c2ad1501 0x8ec581431f8476 0x2a061d18ada919f 0x2a6a45fc3ad117d) (w 0x9c6174a9b8746 0x2bee1b18bea95b7 0x2792478c6a911e1 0x1a8454349e58d3a)))) (q (q (q (w 0x2c0e1d18c72950f 0x8f2463c365118d 0x2f84110423d86c6 0x271e04d89c68443) (w 0x1b02384c5790e11 0xe9c53d46c18af2 0x2db61b28b6c94f7 0x2e3a521c36f1485)) (q (w 0x35644884b8f94da 0x2fae35186609223 0x33321b1c3630aa5 0x151c66f45538d3a) (w 0x2c662a28b188a8f 0xcba2a2c5450d91 0x8ec5a646678cce 0x2d3611d8d128d93))) (q (q (w 0x23ea617c5f31441 0xe8c45f40b18162 0x22fe1b88b568747 0x2a1a525c23b1495) (w 0xe8453d4a878bde 0x2d5e3528b6c94f7 0xd8a4bbc2f312ed 0x356424b43638d4a)) (q (w 0xcac2c080de892f 0x2792352c9af0b92 0x36143ae876f0ba2 0x10f46d549af8e3a) (w 0x2db60fd87a093cb 0x209c39f8dad15b9 0x238a56ec5510476 0x238e436886f046e))))))) (q (q (q (q (q (q (w 0x11465f084511771 0x26ac43d84610ee1 0x21ec1d98ab09773 0x1d3c2258bc31566) (w 0x36e42fb87950f8e 0x17dc4554c739b3a 0x2f846398ccd8d2e 0x31cc2688db498e7)) (q (w 0x36ec5f0836117c2 0x19445f084510296 0x174454344518c9a 0x1dd469c887e950f) (w 0x31ce21d881497c3 0x34e266fc6c910fd 0x333c4134d13867e 0xb32667c88311ea))) (q (q (w 0x1de26adc29d1ab6 0x9f41774ccf999e 0xd641ad8d7285df 0xd441a78d729b3b) (w 0x366e1798d9a9b57 0x21026d6c93714d9 0x8046b54cb7996e 0x21b426887509b6b)) (q (w 0x1fac54387e89b73 0x8ac12487ed0fe2 0x36ee03781508fd7 0x3346e1cdc3125d) (w 0xb3465e8dbb1b93 0x88c0ef832106a6 0x12940c689a919ce 0x1fac1c5833502e2)))) (q (q (q (w 0x2da26ddc2f908a2 0x1fb43f887e9136e 0x296444049b78fde 0x165c32e89290c6a) (w 0x2f865f088b494b3 0x22ac3b88d3910f5 0x1dcc69c887c9b97 0x34e43a44dcd9162)) (q (w 0x296426887350eaa 0x29665f08dcb1b9a 0x21ac5f0c5d11855 0x2a4c438886f10da) (w 0x23b647688b49857 0x294428b8dcb9a32 0x22b252ccc2b14b2 0x22e445b88b317c2))) (q (q (w 0x32f406d809914b2 0x88c0df8321059a 0x5141ae89b7031a 0xe2c19a8dbb0296) (w 0x11441568a930fd6 0x1fae17c817102e6 0x2cd439d8c1f0fd1 0x12943f887df0c6a)) (q (w 0x9243f787ed0006 0x27946d249b788a2 0xb3252ccd790aba 0x29640608a2b0a12) (w 0x2e9c67683351b52 0x74c1ae813d0282 0x12940c68223037e 0xbe41c5817102e6))))) (q (q (q (q (w 0x6344ad4509933a 0x1cec31a8b309457 0x1fb43f887df0fd2 0x5141ae8a2b0fde) (w 0x5cc22885090296 0x26dc1c587eb02e2 0x2b7440c450985f2 0x26de13e81648fd7)) (q (w 0xb3c4f68dc71b35 0x1fae11d87ea94b3 0x276a4d7c243135d 0x221a4edc2cd019a) (w 0x90c20f8273135e 0x8640e889da935f 0x22344f0888a93b7 0x276c1954add911e))) (q (q (w 0x151c39949af935e 0x20922a3c89110e6 0x1d8440b8815131a 0x8ec00f89af1032) (w 0x18e456e498d9372 0x26e40a88547131a 0x263612683891526 0x1b6c450891d1129)) (q (w 0x22224d7c263083e 0x276e446888b150e 0x8ac4ed8d150ab1 0x36cc4484add99da) (w 0x263409e8ced15ba 0x1bc06e498d849a 0x1fac6914add8396 0x2c623f5ca9315ba)))) (q (q (q (w 0x1e743ab8883018a 0x1fac45c889110e6 0x33b4549815114b2 0x157c3f147eb85f6) (w 0x19fa2afcc9b192e 0x157a4a1c75d1286 0x2da4444455f9a2a 0x348a56ec88f111a)) (q (w 0x157e5498add0abe 0x5042af8b131121 0xb3c17d8ced0fd6 0x14244c68d490716) (w 0x22622afc451094a 0xcb43f5c41f135e 0x1a5c11d8dc10226 0x2a4c67689db02a2))) (q (q (w 0x263612682430456 0x4f41c5824d0e31 0x165c21e8c3a8e33 0x21b443587250ba2) (w 0x2a4c38c84c910de 0xb3238cc38b049a 0x25dc08a895901a2 0x206420f832d0656)) (q (w 0x90c38c888713da 0x276a38cc4a50716 0x4f438c823b0c72 0x157c5498509131a) (w 0x12941c5824d0456 0x4f4675471988a2 0x1ccc2a38d9311ee 0x1c644488873116e)))))) (q (q (q (q (q (w 0x1144252838b049a 0xcbc0e589428a8f 0x348c11d8acf0226 0x1c661678a9302a2) (w 0x374033806b0979 0xb3c52c81cb0ef6 0xb3c6e282fb05e6 0x2a4c38c869705f6)) (q (w 0x19e17d838905e6 0x18d469188cb18c5 0x2a4c033888f111a 0x5044f24067859e) (w 0x22dc2ac855d1b26 0xbec67680671122 0x1294284855f0a8e 0x74c352406788a2))) (q (q (w 0x1c8447b881881bb 0x21fa25ec23b1046 0x15642ae851b13ca 0x33b456e854799da) (w 0x205426488188abf 0x12f611d84bd0d4b 0x18e45c184c909bd 0x2064626876c89bf)) (q (w 0x137e26f888f10ea 0x2e9c25e855f027a 0x32cc45644bd933a 0x37425e8827116e) (w 0x26741c58243049a 0x74c1a58c34897b 0x27b463888188697 0x250c6388dc48abf)))) (q (q (q (w 0xbcc167823b0abe 0x2e9c2a3455f85f6 0x17bc6914547933a 0xd2231cc88d1112) (w 0x18e42a38141174e 0x12f417d899d0abe 0x114425280670a12 0x22443d68d608693)) (q (w 0x12f417d8ced0692 0x11442528509133a 0x18d460f406780ce 0x1f7c3f4873b0693) (w 0x12f63f787ed0fe2 0x74408d80950599 0x157e195832d0432 0x300a31cc481141d))) (q (q (w 0x18e445488b50ad6 0x229a31cc02d1526 0x18e445888af16d2 0x1c66543874e8c73) (w 0x1c642688a8710d5 0x21bc26887528e33 0x36c31c8db90e32 0x86410d8115059a)) (q (w 0x157c195832d037e 0xe2c3ee822b0fd6 0x157e22884bd0442 0x1d3a31cca930d2d) (w 0x18e238cc86b09a2 0x52c0a285090abe 0x2604195455f80ce 0x174445287dd083e))))) (q (q (q (q (w 0x18e411086968c73 0x22dc45988ad0ad6 0x114425e855f1172 0x2a4c033814b0a12) (w 0x207c21d8b68897b 0x10ee40a88251046 0x157e5498d230476 0x157c31ccc6f104d)) (q (w 0x19c0a58a93097a 0x97e5d1825e897b 0xe2c12f87dd01b9 0x90c1a542218442) (w 0x88400140dd81ba 0xd2440f40dd81ba 0x1cfc40a88251046 0x2e9c5dc4221904e))) (q (q (w 0x267447088ab10d6 0x1dd45d38cde84bf 0x8ec4ce825f116a 0x12f406e82218442) (w 0x5142848451133a 0x19e033814d0296 0x1dbc3ae87e70d2d 0xd4c1a7835113da)) (q (w 0xdb43b040dd866a 0x1a5c11d88151032 0xd6c6b1425f9526 0x2a4c06e825f06b2) (w 0x22446c9868684bf 0x22dc45985d11b3a 0x1d8212fc33504be 0x374412881905fe)))) (q (q (q (w 0x37619a823b0d26 0xbfe1a881d31ad5 0x17bc5d38da11111 0x22321a4c99d0d2e) (w 0xd266768349186e 0xd240a38ba709bd 0x27b206ec99d01ba 0x5041ac835b0a8e)) (q (w 0x333a06ec0dd027a 0x367443988b9174e 0x267412f82ff01ba 0x19c2848451094a) (w 0x1d741528d8481bb 0xcd41a783510e3a 0x97c637843a84bf 0x36ac31c425f9526))) (q (q (w 0x2c5212fca9304be 0x8841a7835105fe 0x5140a5899d04be 0x1144284806701ba) (w 0x9140418a7480cf 0xb3c1798d59189e 0x362c0a88d91049e 0x33b40338a5f08a2)) (q (w 0x8866d8889081bb 0x362a06ecced01ba 0x1e22122c2fb12be 0x1a5442e87451786) (w 0xbbc1948b5f1256 0x88c06e8193057a 0x31446ac8c4f03f6 0x362c4af824f05e6)))))))) (q (q (q (q (q (q (w 0x9146768a5f062e 0x22aa06ec45100ce 0x26fc12fc8b10be6 0x1f2c45942a59a46) (w 0x313c2f08097054a 0xb3c1798c511ab2 0x37445d895f049e 0x19c1228ced14be)) (q (w 0x2b9c00140dd88a2 0x1a1a122c7f10fde 0x173c06d80991a0e 0xc841928613059a) (w 0x26a4111808300d6 0x35640a8846f031a 0xcd40338451048a 0x3741a98387070a))) (q (q (w 0xb3465e8dc881b7 0x6341118ce70642 0xcd46c58d5908de 0x36c1a98387070a) (w 0x36e06e806708a2 0x1a0a122c34d18a1 0x2062152cae51252 0xa943c7876d1576)) (q (w 0x1bc2e78225037e 0xcd4628822102a2 0x33b422888bb070e 0x3741c280db144a) (w 0x111c01d422180ce 0x29342e284270c0e 0x339c56d81df13f6 0x313c0c689a90446)))) (q (q (q (w 0x8840a0835906b6 0x22ec4ce83871ab2 0x3741c2845101b6 0x2b6c6e4403b80ce) (w 0xcd41138ce7059a 0x8942e2830e8443 0x16bc1d38476854b 0x108c08e86150142)) (q (w 0x267406685cd07ea 0xa9410f80711b86 0x91419a82210326 0x3144100835d054e) (w 0x3144100835d1376 0x22ec01d813d144a 0x3741c2838701b6 0x317201dc06708a2))) (q (q (w 0x257c6a48c4f0396 0x36e1278d5914be 0x27ec25d89270999 0x16a419082cd197a) (w 0x28ac0c687130446 0x36c1c2835108de 0x93c6ac814b028a 0x88c0fd8be881b7)) (q (w 0x257c6a48c4f0586 0xc1278d5914be 0x3760338451012e 0x12ec4938c2d0c29) (w 0x88c11385c515b6 0xe9c4d88d4e823b 0x1d6c2d78ab10742 0x8866ac89270c2a))))) (q (q (q (q (w 0x1a1c34185251251 0x1bca177c6831932 0x88408e42fb8aae 0x28946288201048a) (w 0x93c06d80dd070a 0x5140a580970006 0xee22880670076 0x35d2033c51713c1)) (q (w 0x194401d409780e2 0x289467482448077 0x207a06ec24f12be 0x1dca08ec8210be6) (w 0x21f2110c7710be6 0x1caa17fc87b0be6 0x10aa1a4c8a9046e 0x165c53e434d8902))) (q (q (w 0xdb66c2875d0cbe 0xe862e5821b0855 0x143a21dca070fa5 0xcd43d1444788e2) (w 0x11de686800288a3 0x12060b982f91445 0x207a01dc6530075 0x2222252c8230bde)) (q (w 0xc6225ec88d0bde 0x332411144df837e 0x35cc26489ec8a13 0x145c47245478f6a) (w 0x223231cc4590abf 0x1c8645b886f0992 0x1e32352c6a5104d 0x1e823aeca291186)))) (q (q (q (w 0x17bc456476f8396 0x2da4412477b916e 0x21fa3e5c823103e 0x58c6b547d38aa6) (w 0x20ec5b4883c8fbb 0xd5c19447e7906e 0x7c1b387e68fd3 0x8045ec47eb8076)) (q (w 0x232e0878c948fe3 0x172c21581ff1379 0x7541fc8071044a 0x1bf42f786ee83ff) (w 0x319c1b2812691c3 0x319a093c5510ca6 0x1fae01d87eb17b6 0x250e3798b690ddd))) (q (q (w 0x30624acc7eb15b1 0x1fac691497793de 0x17341fa8da09303 0x267454985ef03a6) (w 0x25da4c0c9591302 0x1fc437e497783a2 0x25dc0e985c91ad6 0x1fc45498d228fe3)) (q (w 0x1fac4ce89591302 0x256632987208fe3 0x165c3e18c430cbd 0x21044358d7b1652) (w 0xec3298c670f66 0x25de26c84d30992 0x25dc2f7865310d5 0x1fac3f889590992)))))) (q (q (q (q (q (w 0x2b623f5c6510aa2 0x1fc63f5803b11f2 0x23e611d8bdb101d 0x145c28d8c4710f5) (w 0x7fc45589430ba6 0x23e434b8a930bde 0x174e01d87eb0fe2 0x14e61fa85390aad)) (q (w 0x2a4c0ff86fd0fa6 0x174c3f183390d2e 0x23e44ce87cb0fce 0x174e01d87eb0fe2) (w 0x1f2e26486530429 0x19443f5803b0ba6 0x1f4e2648d7e8ba7 0xcbc196827d02c5))) (q (q (w 0x1fae0ea8c1c8fcf 0x1fc60e9827d0665 0x1a5c41f83670f39 0x22dc45685ef0076) (w 0xfd418745d38ba6 0x1e5c4858d749287 0x342fb85f30efe 0x194c00f86970f2a)) (q (w 0x1d8c07c8c848eff 0x25661b3883d105a 0x20e422f856b153d 0x25de41b883d105a) (w 0x24e44c0c4c915bd 0x194401d89771a6a 0x19444ce877f093e 0xd9c17f869692ef)))) (q (q (q (w 0x26744bb882f093e 0x1dfe3bf803b0ca2 0x25de41b85f31071 0x17aa3bfc6530efd) (w 0x15624c6c76b1372 0x27c46ad47d38fa6 0xec0938ade9353 0x36824dfc697135f)) (q (w 0x26fc2fb886b0992 0x26be4d780030ca6 0xec5ed851b0fa5 0x26fe10c82448fa7) (w 0xccc2e6839902c9 0x1a5a4edc7f103a6 0x278656f84c91272 0x279637785f3002d))) (q (q (w 0x26bc4ed87d313c1 0x1944329877f133a 0x26be2fb8d228fa7 0x20bc43d8bdb0fc2) (w 0x9b23f0c7d30076 0x149c32e86210b36 0x15645ba86351652 0x21dc4228317055a)) (q (w 0x9b643d856b010e 0x9b4264865310c5 0x1f844ed887d05fe 0x1ee45ed899d1102) (w 0x1f4c01d882f0efe 0x13246d1426d8ca2 0xdde1bb8c9a8b37 0x203c41286350aa6))))) (q (q (q (w 0xeb43cf477f8476 0x1e7e2778427074a 0x24b43d48be50de5 0x1f864c082148fa7) (w 0x34924c0c26d0076 0x194c4c04a078672 0x1a0c0f789069303 0xce468b8b290cba)) (q (w 0x156420285270c6a 0x88a293c23b0aba 0x20ba483c24b031a 0x21ec3db88450a4e) (w 0x1324511c881102e 0x9b44c0803b042a 0x306a136c6510ca6 0x1f9a4c0c057001a))) (w 0x145c4f44a599542 0x15ac57285590ec6 0xec41e88371072 0x13d3))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,95663820357678),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,1053922586415644778),(15,516126),(27,1491007),(29,1116998822741934174),(31,128103306305670),(34,6044430440735662447284741625708582),(39,13960044683),(48,130302598029450),(51,995362045820805227),(62,1058469622188466321),(75,129206978994315),(81,544998782669357081),(82,136128234229114510654125435729395507666950),(83,12281880606),(88,16174727231),(94,8301953677456122576942),(95,1116992770998689846),(106,599207109898444887042378358810),(109,614091105568179107362720112815),(110,614091105900125921248825172124),(111,1026919683100868776),(112,963870386218524806),(117,15033958529),(128,117570471193471488694116358),(140,102265051635847),(142,128655343607866),(143,1085497267669442729),(146,986399381686542483),(147,74960485190085709130309695),(171,80273610948643),(172,10847144907794660253702),(176,873790146729820294),(177,873792345753075846),(178,873796743799586950),(179,124804368777350),(180,14905419600110310195234),(181,873791246241448070),(182,873793445264703622),(183,873797843311214726),(190,107214464712872),(197,1468229558448218118),(200,8670987621626354237500),(202,95668787273862),(203,100066833784966),(204,12885680192),(209,16617053857906804222971016431100248073),(212,8854982154164328136734),(213,833262149740863630),(226,1835103),(227,10994736874783114616842),(228,15052993577442286829634),(236,837765199746654346),(237,1053944579064430763),(238,1053937981860438154),(239,1053944578930204810),(240,8633945522390900760714),(245,1121502422705234089),(246,1115162498626862568999740453831568170053509146),(250,1008912432088178718),(251,1026919682966642856),(255,131957167349899),(257,83568722632727),(259,279807093823697199881435996207),(260,3468397749161574129695),(264,4929155430059324588629905216356412),(266,117660630597718),(272,128653330341916),(285,516155),(286,576496490122649617),(290,9150670556724806910120),(298,8892357563211104788625),(300,576514084724998173),(302,72846488431838485972091024),(303,133056611369071),(310,5030577378876781139035488554590302),(311,282280554095039643588122443794),(312,11289920815357093109778),(314,1117025760709615670),(319,7584210974),(321,391843957598208031),(322,16710942806),(323,1089971177462849682),(324,1089973376486105234),(332,21270082103994065810871279140353933378),(336,68915671624569631903293594),(338,71637525745748511116345478),(352,96768768655495),(357,96768768680071),(362,14351864145614343323654),(371,6899906541816393212043),(375,73148055569733121169260604),(378,12416393279),(381,73148129640476875603099762),(383,128657491091546),(390,544999333096251417),(391,117661301325958),(393,1116994424628682904),(394,74960485208106160188899480),(396,32989308665898),(397,117660227911766),(398,70376865177688),(399,32438948806682),(401,1058470171273150607),(416,15089887047995372142626),(418,64683287278532441164922945),(420,1080943082251624495),(421,8855495604659660652719),(422,909805197638590512),(432,7895782975982809890863),(433,66524816007216),(436,517946396431925270),(437,9150639005137793646639),(438,5030636817226819168647758891393080),(443,4464634531777360683069),(445,35738087784496),(449,59380003995708),(463,14794739153262386675778),(464,8707921663066107158703),(465,8892389116998885998797),(476,194620672491619),(480,963884683024203970),(484,891353100192628361903986769958),(486,842270998598623371),(491,8412701696993644462222),(501,616567287988934789903635005634),(502,1486246156249423882),(505,8043694750228364476572),(510,1053962173263995018),(516,436900846807556125),(519,995365892903387224),(523,111611974123661),(527,8412557571359201657000),(538,8707921672960638042284),(539,9530122311),(541,10597147012494286574803678717766713693091251159074),(545,1026937277300359313),(547,1094495670428688586),(548,1058448728514674830),(552,103907808591898),(554,75264044999737504878313617),(555,8855446083206707806350),(560,517963990765379610),(561,12470404365078758055954),(562,94012271190042),(564,122408203798455938494070850),(567,68915893012529460567990440),(571,1053937978907017278),(572,9003105606939358675099),(573,1089988771796639890),(574,133055739748507),(576,8892199940522950074524),(579,8670843516337842946223),(580,1116992773347090489),(583,66195846802871445708161179),(585,75264561540101164989128888),(586,7859263338288086687922),(587,8892326058356624605360),(588,1058466323318309064),(591,129207784620171),(592,4464503913093844484121),(594,131953878491194),(596,517963990832963654),(603,4722875450107859107920),(604,1026944424327389378),(605,132506252296390),(606,131956428628064),(610,517963990765395997),(614,74962293200718207926231240),(618,1080993118353236138),(621,111062486999175),(623,94012271190066),(625,8412692696941886718105),(629,8412728729038447247554),(631,1053962173532438726),(632,9187505488733100589209),(634,119309226336310),(636,1026942225639678146),(637,4722659250933439111185),(644,8633913992795529773222),(659,174244678769688889533779866071085519167522),(663,117657945497624),(667,8412710713539151020189),(668,1080993118353580179),(673,8744783628215627874498),(674,576514084724932637),(675,74961665921321318558793817),(676,53332421509151),(677,517964540790104138),(681,63778184716348),(682,1085492868750647490),(683,120960977551507),(687,129207314825309),(694,194621209395299),(695,53332421459994),(696,614092012594585221007691661490),(697,1859799),(699,21270000969403286584138252188721414210),(707,4243016880121228550169),(716,436896997308817433),(717,539780547219202434674060673071),(718,1094495119531794579),(719,122105197404640455812202525),(720,13282160193960348811304),(721,123709823778905),(725,136355549880488),(726,131957033337000),(727,136355079848104),(731,316944992291134308759518928922),(735,121506236194840),(745,74962256077494797095149662),(750,13429734148749316948012),(753,1090003066991370454),(754,596755107949724661954672722093),(755,119856968753176),(756,130307833176236),(757,544998783004975133),(767,97314363236432),(768,6494042121949904592922),(770,4169432588351288246319),(785,9187325328253854843050),(795,105565398171712),(796,129207313866835),(797,1085495067505434827),(800,4464630029828476837910),(801,614091407615175588478832771220),(802,134706416558260),(803,136355885326525),(819,8154375214670621786268),(831,810742502202212376),(836,963817602411536399),(842,7896048723000072126550),(850,9150593984536695742522),(853,129206173704365),(854,56826413369817163788238870),(855,119311374614730),(856,14315123789751604543522),(857,2312442300355490579888528234397714),(858,15089733908562725388294),(859,15089887040847405711394),(862,3350805),(863,14499591230488700059682),(864,277331515939561726010775109666),(865,14794739135668052885538),(866,3186983),(867,11031603344631304355874),(868,4722884448509946716189),(869,129206576586950),(870,14905428604010761609222),(871,3350823),(872,3318087),(873,2150183021712667094620374800023562),(874,3350827),(875,3186995),(876,842270998262898835),(877,136355684065397),(878,2434136759790973803798492227059736),(881,3350841),(882,123709622501578),(883,80273610948675),(884,2028448957264014187361744988487686),(885,14942313105852063088706),(886,80273610948638),(887,80273610948710),(888,15052993570294320398402),(889,1089951383434608754),(891,32040223946946570214768650),(892,2711851),(893,3187027),(894,1080944184179867760),(899,71636012991137276994363562),(900,277331515939597768003812868140),(902,702641815480746012),(903,75264524655621865488351426),(904,1116972981198831736),(905,1085496168627437740),(906,1917155),(908,963853891262005337),(910,1053941280395296874),(912,9150666047630171045977),(924,4340792216068984735397028978540558),(941,136355079839911),(942,119857236893723),(947,414381198463688735),(951,8412557569709665771688),(957,136355548954735),(958,2040035),(959,599221014316199339558848626751),(968,1080943078694838302),(975,9150670556727625777350),(976,1026919682631098536),(977,32989308600346),(978,819735405792378934),(980,837749804301860922),(981,1094477526070542490),(982,6510305368),(983,1859767),(984,396364600662482975),(986,963869287847886934),(988,981864992377716826),(990,1058471271456235674),(991,74962293200718207926239432),(993,36574286196934871431839809),(995,15704383535),(997,7084387494448593641561),(999,1085489020191482032),(1001,4908818549279227511540999864983643),(1003,9187505493132019638466),(1006,594282251587687005627819835526),(1008,529896372116249582556431499355),(1009,1090003059340124272),(1010,1022377595532795942),(1011,58639839069354975732777094),(1012,6899884019420209848474),(1013,1058470171944280203),(1016,8670811988390866796691),(1117,102266259095598),(1118,78622665596944),(1119,391843957598109727),(1120,13557637262),(1121,981870484633411611),(1122,16107552879),(1123,576496490189807633),(1124,4058747620858488348719),(1125,539798380129609517343355682904),(1126,1117015863091576921),(1127,50031738896413),(1128,517963990765748250),(1129,8264979067335235330075),(1130,4722911482203815600216),(1131,4722911454162846089241),(1132,576514084523606047),(1133,981886980193509403),(1134,1080943082252017745),(1135,134697892724786),(1136,1080944184179867759),(1137,594281948913023793312689168398),(1138,129207382008018),(1139,114362699333767),(1140,1085463729074946190),(1141,33249260347934903160397866),(1142,8929305124236503515196),(1143,4058499894839288782865),(1144,508942496181977135),(1145,8855139778499468304443),(1146,1117012564825276509),(1147,508960090515767313),(1148,12886425663),(1149,12886392895),(1150,16107036779),(1151,4243215040154167599151),(1152,1089994819580379341),(1153,72846340947976033335263408),(1154,8965991420966902775942),(1155,1085468127255675049),(1156,34156212980577554080808998),(1157,96217066496030),(1158,106109314777104),(1159,544997684231733304),(1160,1085495067773821104),(1161,1062978716488294539),(1162,35738289135672),(1163,131949046661206),(1164,132506990739681),(1165,4722659249833927499793),(1166,522480785875066930),(1167,963850593868234838),(1168,576496490458341424),(1169,576514084792041503),(1170,14631485535),(1171,132505178177688),(1172,1089956879851757596),(1173,707150362641645626),(1174,864771402066083904),(1175,1008886590141939808),(1176,50033282244637),(1177,8412728729038447321282),(1178,1013426478418231360),(1179,107214867234971),(1180,128657222656086),(1181,64080595611984007657504902),(1182,14765744323),(1183,508967238213845034),(1184,4243030392569378160662),(1185,1058466323317768326),(1186,9150548936445525671993),(1187,9150593984536427307062),(1188,9150593972441799458873),(1189,64684652643872754857623598),(1190,9150670557827808493768),(1191,14315123807345938333762),(1192,824254950485975182),(1193,98967590600734),(1194,8053899350),(1195,869297544769192109),(1196,599227663629725774890781892639),(1197,1058448728581857446),(1198,1062978718233223343),(1199,1085473625686343855),(1200,16644571265),(1201,517964540790104090),(1202,16644833409),(1203,131951596937240),(1204,117659421892654),(1205,936857585822335110),(1206,117661167575174),(1207,15369683039),(1208,1089990967061004381),(1209,16107724911),(1210,963853886832238615),(1211,128655746261056),(1212,120960977617035),(1213,14362894431),(1214,981847947531182163),(1215,1089990963436904531),(1216,73148092724462485924692107),(1217,12886327359),(1218,1085491216999882918),(1219,136354072559711),(1220,136353804124255),(1221,576496490189815839),(1222,67707889381463441189584961),(1223,4722659250934244638749),(1224,33249260347934903093248014),(1225,1089999759597133854),(1226,8634085096041432768608),(1227,121504625754220),(1228,1058448728581857422),(1229,963870386016665623),(1230,1982691),(1231,102816149790859),(1232,4058499894839288782862),(1233,8633923006042299809964),(1234,32438948716573),(1235,131957099716711),(1236,467997858884264306003884032134),(1237,102265051201563),(1238,8633913996085943459883),(1239,544992186069401647),(1240,132505715417264),(1241,8855446081007416115342),(1242,8633945524040772264110),(1243,7158178974346951868550),(1244,123159933321309),(1245,1085473625216540847),(1246,131957301846188),(1247,614091105900044848758078636199),(1248,544996034561687614),(1249,35738289111069),(1250,8892384587557446713513),(1251,6789226073525710971027),(1252,427877702486581265),(1253,542264285094298315371699388458),(1254,4722911482202137485337),(1255,544998782937866269),(1256,517946946456313882),(1257,9150639008432972570679),(1258,118211459793031),(1259,576524530487926813),(1260,38690090848701209583083600),(1261,581900129672843494267743715462),(1262,8080583716079693357154),(1263,130307833036972),(1264,579420620639818823070816886846),(1265,68916852360296740290715791),(1266,1053922586415644783),(1267,7651246166),(1268,2765621836833337925439938382556137595660337216),(1269,4464621031426389434448),(1270,1008905284121591904),(1271,129207784136843),(1272,102816753819802),(1273,576520132105822237),(1274,1085495067169652879),(1275,16711041110),(1276,8053997654),(1277,64684873982283097050497158),(1278,517946396499173414),(1279,1049409090042626104),(1280,7651115062),(1281,136347294523422),(1282,828762947891413043),(1283,63777848959035),(1284,1085495067505336495),(1285,576527280475177020),(1286,62129588371516),(1287,114360954577031),(1288,66528171671602),(1289,16308289622),(1290,70729023428980979902242951),(1291,819751900950118568),(1292,8633913992245169733770),(1293,8265127745504016564378),(1294,806178421918326806),(1295,1116998270905163831),(1296,4243246591742992531498),(1297,40213568913212496078602161649328275544),(1298,8892199940523017183388),(1299,9150639005139001606187),(1300,85768014356507),(1301,8670811988390934077609),(1302,129207314727054),(1303,128105319817359),(1304,963870386016215063),(1305,864757652734271518),(1306,819708464468508697),(1307,1116999922856960055),(1308,517967838720778295),(1309,53330676506672),(1310,66524816039991),(1311,132505581207753),(1312,3800457151388492054542),(1313,463901001410535438),(1314,252231819058208793),(1315,544965794837291033),(1316,68916704763853643288092819),(1317,517946396499173398),(1318,8892393622247847624847),(1319,132506722246832),(1320,990912328639144083),(1321,103915594293390),(1322,96218677321870),(1323,8855301946026721869968),(1324,58639839069354977142194310),(1325,1094495670428672202),(1326,1103514963975757970),(1327,1085473625686335657),(1328,132504641192071),(1329,65977879126102),(1330,8117553765420777758818),(1331,914289554805743658),(1332,851250702679785520),(1333,66196141802131443843579992),(1334,14698438810),(1335,436899197137412127),(1336,132506252443864),(1337,129207314825370),(1339,5608057922228349820951),(1340,7416487435123968778406),(1341,9187564041576979701936),(1342,98967590600806),(1343,1085496718383251629),(1344,120410886242509),(1345,1094495120404332698),(1346,62129588273200),(1347,544997684500291632),(1348,864788995325272093),(1349,4722911481652650139677),(1350,1058469622188753101),(1351,8412728726839155589314),(1352,864776894657568827),(1353,16108044399),(1354,1089970077414260850),(1355,576496490391142429),(1356,1121520017039089872),(1357,129206979264717),(1358,9187505493132019597506),(1359,66528171802706),(1361,864754357555191872),(1362,58032682588093941432188970),(1363,1116998273120706712),(1364,8117553783566343815315),(1365,1067423488552099932),(1366,1085496168627699915),(1367,33249260316405857410867214),(1368,129207314809030),(1369,396364600662286361),(1370,292766414727798810),(1371,1117012562409168989),(1372,60479649833022),(1374,544971293200973880),(1375,1085497268139204777),(1376,62129588420682),(1377,1058448728716075162),(1378,8412728726838417309849),(1379,72845455022300008735555609),(1380,8892384613399460028624),(1381,134702725243050),(1382,33249260316405857410867217),(1384,436896997308620825),(1385,1094477525197996179),(1386,252231819058208790),(1387,13959913611),(1392,97318457368710),(1393,111063963394187),(1394,576514084926324765),(1396,544997684231815238),(1397,576514084456497177),(1398,56220363769801333514043439),(1399,3468402267056396263455),(1400,53332421525578),(1401,4722875425365827223599),(1402,1022377595532795974),(1403,409863304178450463),(1404,1085496168627699916),(1405,576496490458308633),(1406,132505111232621),(1407,4722888953757096697885),(1408,13960298631),(1409,123709756719309),(1410,62126769528879),(1411,123615100291544634567647238),(1412,98414009008210),(1413,71032804631084653700776130),(1414,4464630029828476887065),(1415,130307229155533),(1416,132506252296327),(1419,129207784571019),(1420,4243188036150737166358),(1421,409860555399315487),(1422,114362498211975),(1423,1116992771199459367),(1424,8670987621624273657938),(1425,544971293200973849),(1426,120960976576587),(1427,544999334170386520),(1428,66524816064565),(1429,986403780672577675),(1430,3468402267055859392541),(1431,4462635249165255837419295248351370),(1433,576496490122706969),(1435,136903560478806),(1436,106115221553213),(1437,132506721845393),(1438,869297544366366874),(1439,70375254483032),(1440,436899747497394202),(1441,60479448293438),(1442,522480785875066962),(1443,4722911482203211227161),(1444,8412728729037172129949),(1445,8892267489016110874684),(1446,465521072037303122320762839066),(1447,3468402267056396263453),(1448,70730204191756627243262152),(1449,544983389170819097),(1450,1080993118353580236),(1451,544971292731105297),(1452,68917073725758914401157277),(1453,72846414752945833545949355),(1454,102816485294234),(1455,7158129430352400441490),(1456,1085497815613186190),(1457,4464621029226359300121),(1458,1468229559589068806),(1459,32989308665882),(1460,544998784414572632),(1461,1085463728873414798),(1462,1067478468093370536),(1463,4381495706021261461097490666356870),(1464,131953610055734),(1465,1085496717980950733),(1467,1121528814071455913),(1468,1089975025887764626),(1469,8929066404872709161106),(1470,4464621029226963197977),(1471,846779546028187787),(1472,8929215044004330766538),(1474,614091105900283564279824220363),(1475,128655075172406),(1476,6309281903255759478822),(1477,1058442681200779430),(1478,132506923581645),(1479,8412701696994047139994),(1480,8929070911221921120426),(1481,36573806464468972835561497),(1482,134706416484541),(1483,7084346957107501006992),(1484,7932973744041330139274),(1485,133056746578122),(1486,132506721845329),(1487,111608014397538),(1488,8412701700842472407194),(1490,819754099772031030),(1491,8929305124793776562390),(1492,73148683047312037668110538),(1493,576517383460995119),(1494,129207314882773),(1495,73449401725068866288173190),(1496,1058449279075868826),(1497,71032730817071365989187726),(1498,981904030141407378),(1499,134705946779861),(1501,819751350858530950),(1502,1121523865061097589),(1503,616566986015765833424005963970),(1504,65289890366482862352572564),(1505,4243161012903637934105),(1506,1085463728604979342),(1507,896312544523829383),(1508,120411087610010),(1509,8634058122828555862154),(1510,1094478076094881962),(1511,1094478076094660755),(1512,544998783340478493),(1513,1049453075944235176),(1514,128105319817350),(1515,4722659247634904244241),(1516,103366643761299),(1517,532543),(1518,52231164887096),(1519,508965588342104111),(1520,4243260104191410757674),(1521,132504708784326),(1523,52896629566744125372121162),(1525,544999333096521784),(1526,71031476294353117611524250),(1527,864795044317896860),(1528,873796744135131270),(1529,517972787932479526),(1530,517946396431867933),(1531,9150269659934462804023),(1532,544998783340437529),(1533,7158124910807975280774),(1534,1085490669525139472),(1535,3800457151938784780310),(1536,914291204677189674),(1537,7305550224816390029354),(1538,73147133372170714242826386),(1539,5030567478077582940749641472786480),(1540,129207784661162),(1541,8855274904080005603375),(1542,129204025663563),(1543,4722875425365357355033),(1544,4058752127206894788655),(1545,1085473625619234989),(1546,480367284458357021565262503997),(1547,792729753027199111),(1549,599229175598864247485581377675),(1550,1058470171944239243),(1552,1089992620221554834),(1553,1008906378531954727),(1554,132506856267918),(1555,71032804635591001436078219),(1556,4722659250934311673873),(1558,128107467563142),(1559,517972787932512298),(1560,119311374540934),(1561,129207784546474),(1562,7158183480145401471146),(1564,1085496717980573866),(1566,68010121106633110146613403),(1567,914281307998478367),(1568,8929021365024385925136),(1570,96768768688267),(1571,129207382007955),(1572,936857581728391266),(1573,837768498281513018),(1575,8412526042313250930856),(1576,1117025214578163880),(1577,8633913992245169700999),(1578,100617126535303),(1579,7158183480145401471149),(1580,129207314808967),(1581,7084391996402779259034),(1583,522480785270988887),(1584,544998783004975163),(1586,864790096045736000),(1587,864791740279365696),(1588,11878801467),(1589,1085496717913841799),(1590,981870491076845706),(1591,70376126922811),(1593,9150548933144977547322),(1594,8375366807148838051878),(1595,102816753819818),(1596,101716571013289),(1597,4362559544),(1598,6862977020473640075402),(1599,842269349196808334),(1600,824254950485901447),(1601,1117025214511055021),(1603,594269252019235509207277502520),(1604,544998783340470301),(1605,8264979100320718872634),(1606,4722911481652985692189),(1607,9187505475537685807239),(1608,73146948904731627220058258),(1609,119857237205085),(1610,8043483048054488809560),(1614,963870387493060671),(1615,8892294512816187367510),(1616,819718361281486902),(1617,564558995484809328130700501135),(1618,132506923409578),(1619,1058474020235247817),(1620,1058470170803527855),(1621,121510666248348),(1622,129206979223647),(1623,517946946456313898),(1624,132506721984657),(1626,869297544769216688),(1627,117654052954134),(1628,72846340763301508094984358),(1629,13557096529),(1631,75264524443924093216317609),(1632,16107036702),(1633,96218677321867),(1634,1085496717980590253),(1635,1058466873409249419),(1637,72846193360509896266252482),(1638,8928800655106197930031),(1640,436884901674221593),(1641,96218677297287),(1642,53332622835741),(1643,596756014828556813113423683752),(1644,7195099487391207227560),(1645,508967238213894224),(1646,119853277749278),(1648,83568655515672),(1649,129207314808974),(1650,131956428775520),(1651,96768768655499),(1653,1117015863091470423),(1654,1117015867252736089),(1655,684613670324084766),(1656,136905372278929),(1657,8634085116382599127127),(1658,1085496717980688557),(1659,68916815340722098231640220),(1660,128104850071694),(1661,1053962173062168714),(1662,9187564044872226013353),(1663,4243161012903638130719),(1664,846779546430816403),(1665,463924642387058726),(1666,963875885588070463),(1668,1103511113872875695),(1669,129758144315435),(1671,9150404794861318774800),(1672,70375254483024),(1673,544998782937817117),(1675,4362559536),(1676,66528171753532),(1677,517963990832963606),(1678,66528171720760),(1679,8892393618398818992328),(1680,1121528814071316649),(1681,66527836225598),(1682,63777848959036),(1683,409875400350056474),(1684,1085497264380805272),(1685,981870491076804751),(1686,544988887534731344),(1687,8855419025868774957083),(1688,33549979142802918573727766),(1689,66526963785815),(1691,63777848959005),(1692,544998782937825309),(1693,8670996655768073355406),(1694,128106460790951),(1695,119857237680263),(1696,2028481148842970340628111674376226),(1697,8744810635517526139046),(1698,130305752514731),(1699,129207314751630),(1701,119859250946183),(1702,6863008500583537827867),(1704,328071252409107388622535564216763174895772),(1705,8264983604474263158880),(1706,13087326310),(1707,851283145185796126),(1708,16175112368),(1710,64684505060910222651138134),(1711,74960116241692341310070841),(1714,614091105974070521880817033383),(1715,70730204191751675279655046),(1716,963864338032058502),(1717,1080993118353195178),(1718,1117025756146180201),(1719,4624869764775942602002249773301894),(1720,8412584591307564245134),(1721,1116991675178483832),(1722,129206978723979),(1723,67707889642668919767105558),(1725,1089988765688963158),(1726,105565398122560),(1727,105565397893184),(1728,8892389113699277291697),(1729,576496490458251311),(1730,1080962878159519856),(1731,1053962166686457949),(1732,1080963428250927248),(1734,32438411829274),(1735,8043649714780571410522),(1737,1116978477548707933),(1738,8634085150470546735193),(1739,684603224963620951),(1740,8670987648568281907338),(1743,8670987648570161053870),(1747,73147907838146296989548630),(1749,9150454359204419666040),(1750,120409610993820),(1751,1053948425945301008),(1754,8855504637700055998634),(1755,109413085282471),(1758,7896044216647773003834),(1759,71032730740514567887077510),(1765,8929305124236973277244)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577808 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x276c1fdc3fb1835 0x260c5d547f18fe2 0x27a432987f10fb2 0x18d441b899d04da) (w 0xec633803b107a 0x1bba4f4cbdb0fb3 0xb1c11449af935e 0x306c02880570666)) (q (w 0x6344df4057801a 0xccc16781cb059a 0x279413e8099157a 0x174c3ec85110d2e) (w 0x9b45368a59066a 0x27a423b8057081e 0x2604197405784da 0xfea207ca6d0fce))) (q (q (w 0x2b8430843fb801a 0x17141668195035e 0x145c28885130132 0x18d455e8685059e) (w 0x26bc666827d0666 0x103c19a83fb0006 0xec02b87f11306 0x1f64136899d0ba6)) (q (w 0x49c23b40578ca6 0x2992093c0570076 0x34642b583fb8a2e 0x21ac4388d7b10da) (w 0x49c52c83350ca6 0x15c264826d14da 0x194c2648360824f 0x1f6402b8bdb0006)))) (q (q (q (w 0x276c0e98c1c80af 0x9b44ce812700ae 0x144c2e7899680af 0xe9c26641278b8e) (w 0xfd40934361875e 0x203c11d869712ee 0x49e4ce883d0c6a 0xfec31a83771415)) (q (w 0x209441086350ad6 0x3c21bbc23b103e 0x155457c83e507c6 0x26423680930762) (w 0xfbc1fb80170127 0xf962f988990ea2 0xfbc1fb809313c9 0x144c1f288950e9e))) (q (q (w 0x145c16782ed0a22 0x47419c8559157a 0x24e1bb8a6d1a46 0x156428b83f50a25) (w 0x9b402b81270126 0xec3e5803b0ba6 0xf74078405780ae 0x194402b409387b2)) (q (w 0x49e125861480af 0x20ba136c10b1929 0xdde5ed801f12b2 0x247a1eec8cb00ad) (w 0xdda06ac7b901aa 0xf9607980d50216 0x20bc440892b1319 0xc5c2a883e513c2))))) (q (q (q (q (w 0xec1ee83e58ca6 0xddc5a143dd80ae 0x194c264882d1272 0xf7402b803b021e) (w 0xdde02b803b07ca 0x205a1eec9cf0441 0x1ee21f2c23b0efe 0xf944f043fb8fa6)) (q (w 0x288c329803b06ee 0xddc3e583770076 0xd1c5e843778076 0x1c34379892d081f) (w 0x11de0898115022e 0x2b5a3bfc52b0ec5 0x149a3e9c55d0862 0x24b437386ef02ae))) (q (q (w 0x2bfa0abc7a90de6 0x4744bb82210c6a 0x55c086869704be 0x1f2c23b87d311f2) (w 0x15c01d837708ee 0x3cc13680d486ef 0x21c206ac99d13de 0x218c34a882d068a)) (q (w 0xec32980d50992 0x323206ac05706ee 0x1c34379892d068e 0x27bc06a8113022a) (w 0xddc4ce80570076 0x26744f7805681ab 0x166c10a426d86ee 0x9be0f1826e868b)))) (q (q (q (w 0x87c10c82a51ac9 0x2af416782cd0322 0x220440b86350672 0x22ec3f0882f10f2) (w 0x174c1bb899d068a 0xfec04a809b07ca 0x15c01d80d504da 0x35401d87cb0ca6)) (q (w 0x86649e8dbe8323 0x20f43b1877f1515 0x157c342426d901e 0xa964eb87610672) (w 0x9b41528ae51251 0x27bc0ab809d021a 0x3540c887cb133a 0x15e02b803b06ee))) (q (q (w 0x3563ca85f30f2d 0x1540abc04d061d 0x9b6049896c8323 0x2daa02bc65100ad) (w 0xfa451042a580de 0x1c4541830e868b 0x11ac25c437787ee 0x1e5c2a7886c87cb)) (q (w 0x11de1f78a9c87f7 0x149e1fa8ba11561 0x28641fa8b11174d 0x1e2c03288e28abf) (w 0x174e60083d68b37 0x1a563c18bdf0f31 0x1e6c3ca856b12d2 0x153c3d78bb307f6)))))) (q (q (q (q (q (w 0x298426646e78ca2 0x25bc0e28b110896 0x5342cd87248e1b 0x193438686e7102a) (w 0x7143d78bb312d2 0x1e6c2b586948dcf 0x2c42386c3fb0a9e 0x15ac386877f9802)) (q (w 0x1e0c3cd87950386 0xfec37382150a9e 0x19443d786911766 0x1a52373c969038a) (w 0x1e540e1856b0efe 0x1a442a787830f36 0x1a560e2865112d2 0x70c2cd8a671621))) (q (q (w 0x21ac40a87250ad6 0x7141fd86951402 0x1b9c0368969055a 0x166e3d780051b32) (w 0x166c0c980730abd 0x140e287af0ca2 0x1a44253858c8abf 0x81e2e88206894f)) (q (w 0x165c4b483fb1326 0x153c3cc89890f2a 0x1e6454387948b1b 0x19342c6459b8a9e) (w 0x165c103458d8ca2 0x2804435886f0ad6 0x19344c482ad0b1a 0x1972103c96907f6)))) (q (q (q (w 0x29c5568595094e 0x1a342a787951326 0x2c44328864d1312 0x17922c6c1c50896) (w 0x304c2f2c35104a6 0x66234ac9b50012 0x14d43b486951a6e 0x16a41f18ccb0a2e)) (q (w 0x1efc5568d7b06c2 0x81c588844b0b1a 0x19344c4896f0016 0x71458186510abe) (w 0x21ac5f0886e840f 0xab4348859b1402 0x6fc1fd864d1312 0x64c113822b19a6))) (q (q (w 0x1efa1b0c20700e6 0x1cc1b0844b14c2 0x19340e28b03040e 0x1ebc5aa420792de) (w 0xfd45888b01087e 0x2c9a103c1c5040e 0x229444a889d0db6 0xd8626081c5151e)) (q (w 0x1dba2afc19318a5 0x163611382290362 0x2c0e284b91601 0x249432982068b37) (w 0x21ec2a68794840f 0x1e4c2a688788d2b 0x81e32982068dcf 0x1d821bbc19106ed))))) (q (q (q (q (w 0x744199470d9a6e 0x1c36503870c8edf 0x1dfe376854d0f71 0x1e4e43f854d0f31) (w 0x6a63ca81a90f35 0x1bb648f854f0dd9 0x1ee6435854f0f29 0x1f2e437854f0f31)) (q (w 0x280c253c4a7164d 0x153c2cb879b1326 0xb0c6a147d39312 0x264c05384a68fb3) (w 0x2b02253c5970a9e 0x19c2ab47e18ad6 0x129c438856b173e 0x19441fd864d1312))) (q (q (w 0x1bb43e587b9124a 0x19444ce8ba7040e 0x45c60d44a7924a 0x14c423d47e7801a) (w 0x11ee0e285150a26 0x249400683f70322 0x129e10384a70ca2 0x2da40d4854d1101)) (q (w 0x1e5a0d4c7930d2a 0xf9a3f8c87d0a9a 0x1e6a01cc5ab0072 0x129a45dc8810a9a) (w 0xe6421344a78ca6 0x1b6c46a48cb872e 0x5437e48d58d1a 0x543bf48e38022)))) (q (q (q (w 0x1a442dd477f8022 0xeac20a8b8091f3 0x2b5c328847a92b3 0x112c10386ed07ee) (w 0x11ee49284a7038a 0x2a743728cad1709 0x112c540896f12f6 0x1c324c0c925038a)) (q (w 0x14d428b879b1406 0x199c10a854f038a 0x34a4122820103f6 0x5340a480810332) (w 0x30b42d4807517c6 0xec429a8af9184a 0x25ec4c08a710a62 0x24940e2844b1502))) (q (q (w 0x204481498d92de 0x250c5588075185a 0x81c3268651131a 0x344b7897b0896) (w 0x2604538853108f6 0x26360e28925094e 0x93c06e87d91a51 0x29c429a814b01b6)) (q (w 0x129c32689251302 0x1a1206dc98d038a 0x153c3c180a70672 0x29e0cc868d042a) (w 0x2840e580af0f41 0x334053827d0666 0x141c28580db029e 0x30b42d4806f17c6))))))) (q (q (q (q (q (q (w 0x11ec1038af9184a 0x14c41d885350a2e 0x2a044bd898114e2 0x24944c6896f0896) (w 0x240a050c4a7038a 0x2ac42e68c2d0436 0x1ebc0508cad1286 0x26045388531131a)) (q (w 0x129c0e2844b040e 0x2864b7897b124a 0x71425d84b10a1d 0x13342bf8aac814f) (w 0x2be42bf87be815f 0xeec4a6841d01b7 0x194c05042078f3e 0x2bc1f18aac8143))) (q (q (w 0x183a1f1c6af07ea 0x144a23dc57f0b02 0x11da253c3f715ae 0x11cc52844778732) (w 0x1e442a78724899b 0x1e0a3c8c7cb046e 0x6623dfc8150a9e 0x12cc54647d98296)) (q (w 0xfbc54744b3951e 0x235444e49038732 0x11ec48148d5912a 0xd82053c1c5014e) (w 0x12c4213436187de 0x2a6449e83610a1e 0x7142b380a7038a 0x1e042a787fa814f)))) (q (q (q (w 0x153c3cd43618142 0x1ee43e98da68963 0x262426089810f96 0x25bc480893d153a) (w 0x2ea2480c1c5014e 0x159c0538901195a 0x235445240a7838a 0x71426084e7151e)) (q (w 0x202c3f0880491ab 0x1f860508809100e 0xb845ff8be70fd9 0x22a445787530ad6) (w 0xd2454247ed8d22 0x2f42ff82268693 0x71434688a70692 0x17442b588f8817b))) (q (q (w 0xd245a387508693 0x18d434680bd0b2e 0x113422584310fda 0x2f60e2843f088a) (w 0x22d46b684b71161 0x36401587e1017a 0x10c405086910d1a 0x2f606081c50896)) (q (w 0x3b40b786431275 0x298c56040d381a6 0x34c05e88b71166 0x108c21084bf012a) (w 0x25e4288850f07d2 0x10fc46a84a3088a 0x714053844b127a 0x22645a28894817b))))) (q (q (q (q (w 0x119c25c88a10db6 0x29c49e80bd08b2 0x15f425c40bd838a 0x112c4728b5508ce) (w 0x192c05e40d3887e 0x71449e80a701a6 0x35ec31a84b0817b 0x3661fb87e681a7)) (q (w 0x21c41a48b251689 0x29c22587cb0fa6 0xfec4c480d3038a 0x178c05e87b9017a) (w 0x2f40e280a70896 0x1c942a7871a81a7 0x10fe25889f681db 0x1f2c28783e90692))) (q (q (w 0x71406980a70896 0xd2605e87b907f6 0x12c61b08a390f7d 0x8ac3c884db12d1) (w 0x323c2d6866c896f 0x108c2868c7f182e 0x90425b89690332 0x1bb4542822b0f22)) (q (w 0x10fc2b584b101b2 0xd2422c846d14ba 0x111421883fb0f72 0x3b425c844b0f96) (w 0x24f405387d7089a 0x71406980bd12de 0x29c05e844b0bc6 0x15343fe40a7838a)))) (q (q (q (w 0x179a05ec0a10f02 0x29c426084e9139a 0x2f449281c50d1a 0x29c45d89870c6a) (w 0x34c2d181a881a7 0x2a3a069c987038a 0x2a3a0d4c39907e2 0x12ec4a683970bbe)) (q (w 0x6a653884e50352 0xd2640b854d0f05 0x179a069c0a701a5 0x71417082db0fb2) (w 0x1a3405ec65f017a 0x22ec31a86950b2e 0x34c2258793130e 0x249432580a7038a))) (q (q (w 0x2c3bf40a7814e 0x113632780a681a7 0xb6c0cc814b0a5d 0x12c61b081c505c2) (w 0x1ee41f1890f0f95 0x130422689890962 0x155c58086ec87c7 0x27ac3dc44a7894e)) (q (w 0xf8c218844b0f96 0x11344c483fb038a 0x10c44ec87b887c7 0x2624348868d0ace) (w 0xf8c53887cb0ba2 0xf8e22683fb038a 0xf8a25bc2031335 0x129a1f1c0a70c92)))))) (q (q (q (q (q (w 0x25bc65688e507ca 0x71449e83e3089a 0x193c49243e3814e 0x712053c0a707c6) (w 0x11bc06e43e38ac2 0x53403a895f049e 0x1e9406785be81bb 0x3740cc82db05da)) (q (w 0x2ab425f85a9004a 0x2ac4216850707ee 0x14d405083bb147e 0x71432b82cf014e) (w 0xe5c55843e588f6 0x11ec1f280db0762 0x71405385310a66 0x1f642df43e58cae))) (q (q (w 0xfa43f082e105b6 0x14c41d883bb084e 0x15cc0e2853316aa 0x20d40a5874c889b) (w 0x5e44018d5f05c2 0x232c226817b02ea 0x28432b83e307ca 0xec21f2c1c5014e)) (q (w 0x139c27288a510c2 0x2b242d480dc889b 0x2ce41c140dd8a6a 0x22dc01c85d10492) (w 0x287c0a6807501ba 0x12fc0128711019e 0x10b4459850707ee 0xec41dd8ab1084e)))) (q (q (q (w 0x192c465880d114a 0x145c05083e5089a 0x71405385310a66 0xf8c05343e5859e) (w 0x1a3413a865e87c7 0xe2412242758142 0x71405080dd0626 0x2fda06ec47b014e)) (q (w 0x66438689291512 0x8040fd844d865e 0x53c0408613048a 0xec429a851701ba) (w 0x29c298853308f6 0x2f72253c8cb038a 0x52c5248199182a 0x192c1f28275094e))) (q (q (w 0x2ab42d485950a16 0x10b40128bf11562 0xf8c1dd8507097e 0x11ec1d88a3f07ee) (w 0x71405385310a66 0x2bf41c142759196 0x3740a78a890102 0x9d43bc8711019e)) (q (w 0x12fc2d4802517e2 0x141c28583f7155a 0xeec51f8ab1085a 0x14cc28b847b0762) (w 0x29c1f185350a62 0x33e465864b038a 0x5d40bc836d1149 0xcd46e5427582f6))))) (q (q (q (q (w 0x6de12481b70716 0xe2c19a8a0b11d9 0x1a340db83e70372 0x53403a80390492) (w 0xe60e280a70a2e 0x5c41af81dd0899 0x1fc1f385ab02e6 0x14d401c814f00de)) (q (w 0x1a3428b82750762 0x142c0e285310a66 0x10b40128bf1014e 0xe621383f71196) (w 0x3bc0b585ab07cd 0x1f82077c4bf1492 0x9407783e90072 0x141c1fb842d097e))) (q (q (w 0x14c41d883bb084e 0xf942b98b5504ea 0x192c46580cf0d1a 0x29c0e2853307c6) (w 0xcfc19688268073 0x22cc2e88383066a 0x2fc401c8779116e 0x142c1fb84bf004a)) (q (w 0xeec213842d0a0e 0x33c5aa82750762 0xf8c2b9864b1196 0x14cc28b868d07ca) (w 0x29c0e285350a62 0x33e2cb8af48073 0x336a01cc64f0071 0x225444c80ef8b2e)))) (q (q (q (w 0x6de348889d114a 0x21846aa80ef10a9 0x6dc499800b11c6 0x112c2b9864b16aa) (w 0x29c0e285330d22 0x1d6201cc0390862 0x71429a87690a9e 0x12c2077c039014e)) (q (w 0x28432a41b78072 0x86c03a41dd8072 0x2c5c2e6808104eb 0x29ec1fa8ce30b36) (w 0x14c41d889330e1e 0x29c29981dd0efa 0x71401c896f12f6 0x36409286ec86db))) (q (q (w 0x27cc50687bf066a 0x174407785170d1a 0x7743be8ba707f6 0x29c01c836d0f96) (w 0xfec2b583bd173e 0xdb43e5877d174e 0xec40ee843f0f72 0x25ec4b785310a66)) (q (w 0x31240538039038a 0x1f2c5d383fb0ad6 0x10fc3be87b906da 0x29c4b7893303ba) (w 0x36601c897b038a 0x1bb41bb8c1112d1 0xd8434883b3077a 0x14c4299896f0762)))))))) (q (q (q (q (q (q (q (w 0x3644bd81c5014e 0xe43e587b90b2e 0x27cc2ce87be83bb 0xe428b868d03ba) (w 0xdb606c80ef014e 0x52c039831103c1 0xcbc0cc890504f2 0x1efc19a83470c62)) (q (w 0x1a044f986870c66 0x3bc28b80a10d1a 0x16a461280d90e2a 0x12ec1fb850b0a0e) (w 0xec44998ac907b6 0x29c298853312de 0x28601c81c512f6 0xcbc13c82530f41))) (q (q (w 0xd1c3df8199065a 0xe44b78335067e 0x1efa0f0c0d901de 0x25a413c8a410386) (w 0x374129824f0012 0xfec3dc83610296 0x18c41fb8c2500c6 0x184c0f086850c66)) (q (w 0x16a428580a10b9e 0x12ec283868d0a2e 0xec44998ac907b6 0x25ec298853312de) (w 0x1c540538039038a 0x9ec06f40dd81b2 0x25a403982470dda 0x18c406e81991392)))) (q (q (q (w 0x3b40f086850c66 0x2842e786130102 0x12ec283850b07ee 0x2b2461283db0b52) (w 0xec449985170d1a 0x29c298853312de 0x26240db897b038a 0x28606c87150072)) (q (w 0xcd42858bcf0f7d 0x774506836d13e6 0x36407785170d1a 0x2843e585d11312) (w 0x376053803907f6 0x6fc0398a4112d1 0x1efc318832f120a 0x1a044f983350c66))) (q (q (w 0x142c1fb8063141a 0x374213842d0a0e 0x1c5405087cb0ba2 0xd8428b868d07f6) (w 0x25ec053896f1266 0x3643dc80ef038a 0x9d42e640a18072 0xdec0cc40dd962e)) (q (w 0x1d42ce824f0f7e 0x18ac28a8ad70dda 0x2444115808101ba 0x166c6718989036e) (w 0x14cc1d88ab107b6 0x36405083f50a62 0x25bc4bd80a71266 0x2d52076c1c50072))))) (q (q (q (q (w 0xecc07687cb019e 0x26243dc80a11562 0x25bc49985330d22 0x71401c897b014e) (w 0x81a01cc0d90c92 0x249405381c50896 0x29a050c0390dce 0x1e4c01c87f100ce)) (q (w 0xe445d89870142 0x1a345558d1e80cf 0x1b9c22580a70a2e 0x28601c81c5124a) (w 0x17140e781d304b9 0x349419c8349065e 0x4dc0a281430332 0x145c61e8cab0c6a))) (q (q (w 0x1b9c547844b014e 0x28fc1d381c501a6 0x2e340508039124a 0xe449285731176) (w 0x1a3431a80bc8143 0x22ec01c87930b2e 0x261c34a80670142 0xe4492864f0072)) (q (w 0xe601c89250c96 0x19e0b3816d0fb9 0xe02050c5070acd 0x7445dd40a78912) (w 0x227442c83b0817b 0x34e20d85c6819f 0x1fd206cc0390d2d 0x350c30940ed943e)))) (q (q (q (w 0x1a6434d88b681df 0x6de01c8aee8333 0x2cb20e2c0390ab5 0xe42ac41cf8072) (w 0xe941d3853e83bb 0x81e634861283c3 0x184c2d385e112a5 0xe4637425d8c2a)) (q (w 0x9ee20c87ce84eb 0x1caa11bc2371485 0x1a7c41d43498482 0xe428043618d36) (w 0xdde479883a86db 0x2bca1bdc9310f05 0x1a7c417438386ca 0x205c1bd876087c7))) (q (q (w 0x1cac0c3871e86f7 0x9e40e580de87cb 0xfee5bf8bae87cf 0xf9e19783e70659) (w 0x59a20cc03909fd 0x58c195441b8216 0x2dfc1fd89050216 0x106e087841a87f7)) (q (w 0x30d221fc1d102c5 0x11361be822b066a 0x129e45481871011 0x2702258c69d19c9) (w 0x10c42a244e58072 0x11341c044ff8c2a 0x140601c855c889b 0x140a283c03911ed)))))) (q (q (q (q (q (w 0xe425645038072 0x12be01c84ae895b 0x1412255c0390955 0xe45a145058072) (w 0x14be01c8d228a1f 0x3352299c0390d91 0xe4001453f8072 0x102601c84088007)) (q (w 0x34b22a6c039169d 0xe42db454f8072 0x82601c82088ab3 0x32da2adc03915c9) (w 0xe401d455d8072 0x15e01c80568077 0x320201cc03914d5 0x17cc06c459b804a))) (q (q (w 0xf0420a8b508b47 0x1fba2d5c44b0c26 0x93c398879b159a 0x8ac34f883d04b6) (w 0x202c450868b14f6 0x140a2d6c8ab0c9a 0x1ddc440879b01f2 0x228428b8b4909d6)) (q (w 0x18ea2dbc3e910ba 0x16fe2258a9d0cd2 0xf042df85b714e1 0x2174450864b0b5a) (w 0x12dc3c045ad8896 0x1a7c41644b79462 0x1abc23d84768b6f 0x1d0223bc4e70896)))) (q (q (q (w 0x93c00145d18d3e 0x1a7c41a45e39ab2 0x17fe34f882a8bcf 0x12b231dc525039d) (w 0x1aac3094643818e 0x1a7c3c2468d8bc2 0x16b632485ac8d23 0x21ac3ca82831009)) (q (w 0x338c58880dc8d2b 0x29c42b18ac907ea 0x3761c5814d0efa 0x18342b388cb09d5) (w 0x3761c580dd0b4a 0x184c6d6820119b1 0x124c2b184eb0b4e 0x29c41c38a7b028a))) (q (q (w 0x37606e85ad0c32 0x183c49e89591539 0x37433485650ac2 0x37632585ad0c32) (w 0x3743358389149d 0x1586225847a81bb 0x13ac2b340dd81ba 0x1a5e33586108ac7)) (q (w 0x1aae0fc81fb0716 0x1aac50a8c8f19ad 0x35640cb8027044a 0xc0c66b46c99a42) (w 0x88c3558c4f03be 0x356469086c919ce 0x232c2e283c08d57 0x19b2364c44b1a52))))) (q (q (q (q (w 0x192c36446db977e 0x356453d81450296 0xc0c62746ab8d56 0x2f5452746c98612) (w 0x1aac1118225004e 0x88c51782248d57 0x1da446788148dcf 0x117c1bd46ed90c6)) (q (w 0x14942a6437b902e 0x1e343ac878308be 0x274432687fc8a9b 0x1534461876b067e) (w 0x1c3606e81450b5a 0x145c3bfc3e90831 0x13041d98a710976 0x16b422f8d1b095e))) (q (q (w 0x37438688168f23 0x31449887348e1b 0x1534386845f0f22 0x3742d6814b028a) (w 0x30fa2a6c64b166e 0x2abc435470d8a4a 0x1c923c8c78b0ff6 0x169c52746898d12)) (q (w 0xe1c1a78d5919ee 0x1e4e2a680dd028a 0xfcc08d8d3f02ad 0x3740a28bd9065e) (w 0x84a0abc54d0c96 0x1e321f9c68f0d16 0x145c2a5872700ca 0x10ac1f485bf14e2)))) (q (q (q (w 0x18c22588cb08f6 0x8ac0ab81bf07e6 0x3740a687930716 0x55e2a68c130b5a) (w 0xaec381861d0791 0x8c416986bf1262 0x1e4415c821703c6 0x1fec4358689030e)) (q (w 0x1da439287470f16 0x55c3d9886710c6 0x5340a286570d16 0x193425b80dd0bf2) (w 0xc325814b0b5a 0x2db430840dd8d1e 0xe143358b911ab2 0x37418483030712))) (q (q (w 0x16b430c854d0c9a 0x37412786aa81bb 0x1a6c6c240dd8c9a 0xfce184830302af) (w 0x1dd43cc84c510dd 0x3012262c69b10fe 0x124c49e848f1552 0x13141c58a17035e)) (q (w 0x88c06e814507e6 0x5dc1a88b908927 0x19bc4ee44938926 0x1a2c2e085bd07d2) (w 0x1a6c45788a90ad6 0xfcc1c58325098a 0x124c0df81d30396 0x22d21f9c0dd028a))))))) (q (q (q (q (q (q (w 0x192406e83f30d36 0x1a6c26288b487e7 0x131634589ca8927 0x188433986710149) (w 0x5942b582dd0032 0x3cc08b88af0506 0x2f6419784d504c6 0x226c42b87c90656)) (q (w 0x13122a6c69b10b2 0x13160df8263064e 0x2940c182dd0571 0x642de86750cee) (w 0xcb4079811517f6 0x744457856b098a 0x15340df821b03a6 0x1d4c397886f1152))) (q (q (w 0x215c44d880910b2 0x22d43e487750f32 0x1a2c3be869b0926 0x3740a681450d1e) (w 0x19241c3814b096e 0x14ac0e240a587e6 0x145c0e241838eee 0x1a6034842c87e7)) (q (w 0x1ba2249c1130541 0x2a52044c48b0112 0x362245c3070602 0x193401d44c58d36) (w 0x16f612f80d88a9b 0xf661ef83d91561 0x321a2dfc1930891 0xc230ec2cf0d1e)))) (q (q (q (w 0x10425683b3058a 0x27c408a892d14c2 0x7441288bc3105e 0x20f430e8229044e) (w 0x5cc17b883f0ca2 0x203c4c1883711f6 0xbd43a080c50476 0x203c41a858d0f0a)) (q (w 0x1632020c9830476 0x104268883f05ee 0x260c11d880f106a 0x10617a874111f6) (w 0xb1631a8b271075 0x10ba17bc27d0db1 0x19043a0458d9796 0xb3432680cd107e))) (q (q (w 0x1634039892d04fa 0x20b427e883d03a2 0x23ec4c1818d0ca2 0xb3230ec23b101e) (w 0x330c496827d05ee 0x23ec4c1818d19a6 0x1872337c23b101e 0x24b413e82cd0182)) (q (w 0x23ec0c6858d00e6 0x203c33781d109fa 0x18761d989830476 0x9f416680c1095d) (w 0x20f422f8073125a 0x260c0e888fb0ca2 0xb32060c23b101e 0x20dc016856b1612))))) (q (q (q (q (w 0x30467d858d12da 0x7440e988390c3a 0x20f427e845f0cde 0x23ec4c1818d0ca2) (w 0x306416823b101e 0xc9c0b280730ba5 0x20ac41a82cd04fa 0x6fc47d818d0d26)) (q (w 0x260c11d880f03a2 0x92c26882c48ba7 0x193441b89fb107e 0xb449680cd0e82) (w 0x260c0c68651107a 0x174a162c82d11f6 0x194441e82c51546 0x744060882f11f6))) (q (q (w 0xb164c1823b101e 0x260c34980731805 0x144429a8c5a8ba7 0x15c08a80991062) (w 0x1a3c16485d3125a 0x203c0e881bf02e6 0x193441f89830476 0x6cc01842c991f6)) (q (w 0x9f40b28073182e 0x20dc2b582c9059a 0x20bc41e882b058a 0x63432888390182) (w 0x8ec40781d111f6 0x19ba018c66f1306 0x8ec407803103a6 0xc647d86531306)))) (q (q (q (w 0xb9c08787e918c9 0x20ba060c23b101e 0x20fc19a81171a72 0x19343b1832b0666) (w 0x30611d880f0182 0x15ac312845f1afd 0x15441785cd1072 0x98c4ce8837022e)) (q (w 0x203c0e8883d0182 0x23ec01889830476 0x188431a8636821f 0x80448988390ad6) (w 0x43c1508a5917de 0x98c41b80051056 0x74441e80c1083e 0xc441a88fb1306))) (q (q (w 0x23ec328823b101e 0x10bc1f48aa48183 0x334c039802d037e 0x20e441e86930326) (w 0x43e4c188fb0ca2 0x86c41b8345061d 0x6ce4c181bf0d26 0xc431b86570489)) (q (w 0x260c11d880f0396 0x24fc41d42a191f6 0x6cc41b856b0542 0x20e441e8693037e) (w 0x1944087892d05ee 0x23ec329823b101e 0xbdc2cd892c821f 0x8ec407810f03a6)))))) (q (q (q (q (q (w 0x20fa087c8fb1306 0x1c44a841b380ae 0x8ec407810f03a2 0x334a087c8fb1306) (w 0xa8613e8165058e 0xcd44178d390ec5 0x64c0b081150216 0xa8416683330656)) (q (w 0x194441e864d107e 0x203c4c1810f0182 0xa8647d882b0476 0x24cc49a846d14a1) (w 0x340c1d9858d085a 0x87c0b080571062 0x15ac166817f0326 0x74c0e58839083e))) (q (q (w 0x194441f883d0542 0x43c41b80c10c9a 0x1a3c41588350062 0x23ec4c1823b101e) (w 0x6e45278c868063 0x20bc08a89f118ca 0x2a9c167868f1786 0x193441f84d10f0a)) (q (w 0x10410d82f50e82 0xc41618653105a 0x20dc11d880f1306 0x30647d8651107a) (w 0x1c06080571061 0x193418a883f0d1e 0x260c01882f511f6 0x24b2060c23b101e)))) (q (q (q (w 0x20b402080c100e6 0x23ec4c186530586 0xafc19940418062 0x260c02081d1009a) (w 0x8ec40788fb0062 0xca402a834c8183 0x8ac4748a531076 0x23ec11482bd044a)) (q (w 0x1040e880310182 0x43e4c1823b101e 0x20d40878c77001d 0x74401880c10356) (w 0x260c11d880f0082 0xaf41e68c64821f 0x43c41c844918ee 0x1040e880c10356))) (q (q (w 0x23ec4c1823b101e 0xedc37440318062 0x192441e4041899e 0x43e327882c8183) (w 0xa0a0d5c3f30a25 0xecc55942a184d2 0x19343fa42bd8976 0x17442608d1b018e)) (q (w 0x139c2db869f09ee 0x3ac4b083610b5a 0xf8c1f782bc857f 0x16dc27b85d1057e) (w 0x25842ff8a9d09ce 0x3ac1b084c10bce 0x18641f542bd8d22 0x6c432286da857f))))) (q (q (q (q (w 0x86c5cb42c582e6 0x338c040c5cd0102 0x20421542c787ea 0xf8c22f85170efe) (w 0x2b242ff82c5058e 0x179c538899d149e 0x112c4b085ad0c32 0x2060758361057a)) (q (w 0xf8c162c3e90a95 0x2042d284eb0782 0x17fc2258a710a2e 0x25841b085ad0bce) (w 0x2062db82bd01d6 0x3e00780091add 0x2064b0864b0101 0x10ac042804b00c1))) (q (q (w 0x140388d688097 0x2e42030c1db03be 0x1df42e4408598ee 0x76e1f488d081d7) (w 0x3ec07e85230081 0x141420c8d1b095e 0xc14336404188be 0x117c07f8d2681f7)) (q (w 0xaf61ed84ee81fb 0xb2631887af0ae1 0xb9e0f981e90f45 0xc7a076c48901d9) (w 0x169430a42f584d2 0xc56084850485ef 0xc2194c7c701b1 0x20406c434597b6)))) (q (q (q (w 0xd862f9888a869b 0x11321e6c24718ad 0xb6c45f43e383a6 0xfb437c81c687d7) (w 0x2041a280d887db 0x11b6227861287e7 0x122632681990a99 0x3572267cc071059)) (q (w 0x10f40e244f786ae 0xd441218c348a47 0xd443da454b8396 0xc0c1c54571869e) (w 0x1a9c2f880d88b37 0x1a222dbc7df193a 0x1d1a2e8c7df029a 0x20b43448c0f0292))) (q (q (w 0x16dc43285d10102 0x290a2dbc7df0ff6 0x1f7c3fd882d046a 0x219435380d88ba3) (w 0x17c464e85d1029a 0x16dc39c85b70fbe 0x17c464e87fb030e 0x3622dbc86b0fbe)) (q (w 0x20443585d18bde 0x7f450b45d39a0a 0x1fec1b8878a8bcf 0x21b42f684c48bff) (w 0x31d22ffc5ff098b 0x21ac6b589f90bde 0x152c0e985f90c32 0x210c2e985b70bfe))))))))) (q (q (q (q (q (q (q (q (w 0x26746b5461d8636 0x1874421854b03a6 0xc6c2fc85b70bfe 0x334c48f45d38ba6) (w 0x252c5d88bd9009a 0xc5c0e984490446 0x5fc18d85b7040a 0x1e2c1b884c50ba6)) (q (w 0x34141a644c58ff6 0x13522ffc5ed098a 0x74c11185f90efa 0x174c2ff886d02fe) (w 0xf8a2e9c31b0b6e 0x17fc43685d3128a 0x13140408d05105a 0x1316421831b0b6e))) (q (q (w 0x16de30887070e25 0x195c41689451385 0x17fe32b86548ba7 0x21942788cd10e8d) (w 0x2b2c30486db0cda 0x210c61985c918ee 0x187664f822b10d2 0x187231bc93901b1)) (q (w 0x21cc437863703a6 0x348419186148c3b 0x191650b86e7044a 0x18da337c4c510de) (w 0x1874337867183a6 0x1fec0408d05105a 0x17fc43984c50636 0x1b242b8838a8c3b)))) (q (q (q (w 0x21a40e981cb1a42 0x18741278645049e 0x21bc18d85ff10e6 0x2faa2ffc99d098a) (w 0xb6c55e461d85c2 0x4ec5ab87248c8b 0x19be2fa80d88277 0x21ac339c5f701b1)) (q (w 0x17fe2ff87df193a 0x19d64ef85e912b1 0x1a7443980dd10c9 0x17fc33bc0810d32) (w 0x8442ffc4c510de 0x21bc33b80d88423 0x1a7e2fb8691898a 0x19c437346ab90d6))) (q (q (w 0x21bc33b83171296 0xc6c3558003098a 0x21bc33b86368ce3 0x19dc1084637898a) (w 0x20b419a84c510de 0x131443780b10ce2 0x1b240e982448163 0x257c1e68c350372)) (q (w 0x210c6828c9d049e 0xc6c262886f10d2 0xf362e982118162 0x1fec1e6813b0ed1) (w 0x34c406c413b905a 0x19dc3fd8a31014e 0x20b410884c510de 0x21cc09d878b128a))))) (q (q (q (q (w 0x30d40e986368277 0x844058831b1086 0x1f7c108869e879b 0x17fa1e6c86b079a) (w 0x17dc47545d38c92 0xcac0df89e70c6f 0x94c338c7b504f2 0x17fc30c87fb0276)) (q (w 0x2c418d84c510de 0xf340da822b0422 0x93c26740b18ba6 0x8ac2e980b10006) (w 0x21bc33b8211079a 0xd8c43940b1898a 0x1fec127882d0c92 0x8ac2ff84c510de))) (q (q (w 0x94c2b886708277 0x17fc30c87fb04ae 0x8ac18d84c510de 0x6d609d87df193a) (w 0x8ac19581bf0c6d 0xf3650985fe8423 0x21bc33b8a690421 0xc6c262882d0456)) (q (w 0x1fec1e681b5193a 0x290a0dac13b0fbe 0x6d413c82550d12 0x8ac09d87df079a) (w 0x21bc2ff88690ff6 0x1a4209dc31b098a 0x284c3fd85f706de 0x2d6c2db41b58bfe)))) (q (q (q (w 0x218c2a287688423 0x21942ce83330216 0x293c2118905123e 0x18542188677133e) (w 0x74c1118225004e 0x210c2ff80b10422 0x1f7c09d84c510de 0x1e72058c31b036a)) (q (w 0xc044af413b8d32 0xd5c1aa8c4e836b 0xc6e34c880c84ab 0xaf21abc9b10b5d) (w 0x12d43cf42bd874a 0xf042098b50879b 0x1e8c2e78d0a898b 0xf02267c33f13e6))) (q (q (w 0xe7438a894d0b86 0x15c62b9877d0afa 0x16de26184c70de1 0x1d7c2e1c69d0ab5) (w 0x17fe19c87a28ba7 0x73a338ca8f14e1 0xe9c48841cf8a3a 0x1a466c4838a8d13)) (q (w 0x36234fcbdb131d 0xb6c40746ab9526 0x1d9c3b046d9904e 0x1442374c7590ed6) (w 0x18a4313832d0c8e 0x19ac1c546278c92 0x191e34d85d08c53 0x8da321c4d10c85)))))) (q (q (q (q (q (w 0x13240ee423780ca 0xfe40ea85cc8de3 0x1be606584ae83ab 0x1a6445a85ad1171) (w 0xdc400f45ad8d36 0x1c961fa8c268e0f 0x1c9e405864d1171 0x291204dc09b1a55)) (q (w 0x1fc078473985b2 0x125e27c849680ff 0x88c27cc24701bd 0x3623a3c273120e) (w 0x26544444769918a 0x1cac1a3891a8f23 0x1e4e04088370ee2 0x1ece06c83650061))) (q (q (w 0x159621685651365 0x1caa3d9c0810f65 0x20441b87951236 0x1efe0e985c88f73) (w 0x11bc0e586c90715 0x11042b847cb844a 0x6422b8c3a5171a 0x153401b4191800a)) (q (w 0x36401bc68f068a 0xe5c1cc842e8f9f 0x10bc208842c8fa7 0x1f5e34c8d728823) (w 0x6560ca8db71639 0x1cd43a480fd0ea9 0x3f63768ab30e7e 0x1ba65b3833f0dd1)))) (q (q (q (w 0x31cc53888c30a2e 0xb3413180fd0982 0xfd40a581450712 0x16bc057813b0c2a) (w 0x10b41d9802d077a 0x2594225842b07d2 0x5141fa854081fb 0x29c41d283a7184a)) (q (w 0x10ac07e8c3112da 0x3f64b2844b085a 0x30c44b68cab14e1 0x230c37440298052) (w 0xdee1bd8824877b 0x230c1de867916cd 0x221bdc6ed06f6 0xb3417983891906))) (q (q (w 0xfa4012837b04c6 0xa4213879f12d6 0x534225819508f6 0xa64b2813b028a) (w 0xa46cf869906d5 0x3f44b28003028a 0x15344b2844b032a 0x194c328864d0f5e)) (q (w 0x1532014c489006e 0x51407ec64d12ca 0xa624480290902 0x2d9c0db861b0aa5) (w 0x26120cac51b0212 0xbcc17c8c4f0586 0xec4b2824f1ab2 0xf6c6a842c385fa))))) (q (q (q (q (w 0x19342d783a71362 0xbf62258a4f1ab2 0x120417e864d0489 0x51446586130402) (w 0xb0c4af80fd0896 0xa62448029049e 0x46c031844b19c5 0x14c4e381bf0426)) (q (w 0xe2c196832b0456 0x36aa109c00314be 0xfa402042c38d32 0x12641e0847f1106) (w 0x22b406285a90762 0x217c43087570ef2 0x2e3452788a30fa2 0xec34c86770896))) (q (q (w 0x12246ac86530c9a 0x5140a583870586 0x193401d813b0052 0x84c2b0841e8083) (w 0x1a2c2d6804114be 0x3f40a2864d0076 0x267401b80291826 0x19d42d540418912)) (q (w 0x34a443086530b52 0x193401d8699149e 0x95c07e81450296 0x193401d87d70912) (w 0x304c02089b5018b 0x312020c4890052 0x257c1a782c31456 0xa46098041049e)))) (q (q (q (w 0x106326803b0912 0xbe417985e50fad 0xa407e80410076 0xa6328864d0912) (w 0x20f201dc4c90a01 0x10641c8837123a 0x22ca062c5a70c29 0x1b453040fd8c96)) (q (w 0xb0e2c08b6c8427 0x25aa179c4c917d5 0xeac1d1406980d2 0x37606e808085f3) (w 0xe0a17ec3a914f5 0xdbc31b436b8d52 0xe0e353852286f7 0x15a15ec3e10579))) (q (q (w 0x10744ac40578d46 0xd961b289088747 0x125a1dec64d0c45 0x11ec56443e19ab2) (w 0x120623d894c883b 0x85a244c8cb0781 0x112c0d4437386e6 0x125e2fb89908353)) (q (w 0x6ca1b8c3710571 0x5f400741b38102 0x2960528080801f 0xf320bec15b0da5) (w 0x1403443cd8c96 0x148e351855a80d3 0xdfa177c69905dd 0xd9c2a6c3750102))))))) (q (q (q (q (q (q (w 0x15e32b805686cf 0x125a1b2c5f106c9 0x44392436f86de 0x156e19a8366892f) (w 0x18c22b0c20113bd 0xe7431845e58c4e 0x45c3b742c98592 0x188e51987808be3)) (q (w 0x62a313c4590df1 0x150c215418b8b12 0x7ec62845439182 0x18de22f81b68b13) (w 0x19fa33ac6990e65 0x1a644134677961a 0x19fe34d87748cf3 0x1a8e3b889a50f29))) (q (q (w 0x14ac289892b0ec1 0x1d22353c4fd0a2e 0x14040e284cb0a36 0x1b4e26a82248d53) (w 0x1ba639f82ed104d 0xdc2376c1cd142d 0x1dbe0c387258186 0x1e723ecc69d0f1d)) (q (w 0x1b643f946238c46 0x20ec16d88b68db3 0xd1c3b047dd9012 0x92c27c47df8672) (w 0x144c610851489f3 0x7ce0f986c08fc3 0x296a2cfc2930b3d 0x2ac41fa84b91266)))) (q (q (q (w 0x6fc031836e8fcf 0x32a42e685430006 0x150e1f883ab0b8e 0x1fa62e382c30b99) (w 0x26723f6c5f504e9 0x17bc41b47f18c32 0x10846c047fb9076 0x20140658794902b)) (q (w 0x85401480b09087 0x31612580c4842b 0xc6402381e302f9 0xf2c0f6404796ce) (w 0x218e2fb87b283db 0x18522b1c4770ac5 0x173c240486993fe 0x12a407284ae90e3))) (q (q (w 0x17bc1a440e588be 0x12a62f788948693 0xcaa45dc7c70005 0x1d8204dc32f0136) (w 0x230c40b80f91452 0x233e22c8b529187 0x235627a8a371589 0xd32268c4d1158d)) (q (w 0xb64417434d8052 0x35343fe48e38e92 0x23b606e867e91d7 0x77217cc2f9151d) (w 0x24841be81c503da 0x17320f6c3370476 0xcde0e9839d0732 0x13cc58548f387c6))))) (q (q (q (q (w 0x12d436544ed89da 0x6742c744b5951e 0x155417b41a5834a 0x1a7434044f38762) (w 0x23de65088068d97 0xf665d683d90761 0x1732044c3cf0111 0x86c00143cf8ae6)) (q (w 0x6fc2e2836f149a 0x17dc464436f80c6 0x23e632887f49193 0xc404086730005) (w 0x1cc00148fb906e 0x240641b80310bee 0x2ac421883f50355 0x20d441587e71062))) (q (q (w 0x1ecc00141ab8102 0x240401880730fcf 0x23e637c88f88063 0x24b2313c6270fe9) (w 0x29cc484c04d021a 0xecc47c490f8062 0x243c22c81ab8356 0x23e63c280311212)) (q (w 0x145422c81ab0f09 0x11d453941ab80a2 0x6ae01881ab125a 0x239428b8081099d) (w 0x11d408a880f07ea 0x6ac079804d125a 0x43c01888f90ec6 0x43e33988368063)))) (q (q (q (w 0x3620d5c34f1799 0xa41f944cf92ee 0x10b422787fb11f3 0x2426014892d00da) (w 0x1fec2fb8bc50005 0x242401780d9106e 0x24b40368081006e 0x1fb441c49098052)) (q (w 0x243e29b88e48fdb 0x1fb640780810fd9 0x34ec235890f0231 0x117c18a4119874e) (w 0x244e264854e921f 0xa3f6c0290fd9 0x24b401b87ed0abe 0x4243c247ed8052))) (q (q (w 0x117c6be491b8052 0xfd4417891b0a0a 0x1fb4014880f07d2 0x117c060883e9237) (w 0x20c428d81b70de2 0xa404082611622 0x30412587fa8183 0x203c040803701b2)) (q (w 0x334c0e68073044e 0x1fb4014892d0326 0xa441787851236 0x1fec3d788148183) (w 0x3046718a2d01b2 0x64c1138081006e 0x1fb4014892d00e6 0xc040810e8183)))))) (q (q (q (q (q (w 0x30401488fa821f 0x98603985be8183 0x3044968037021e 0x133c014882d1212) (w 0x3060148081006e 0xa404082cf0701 0x22b2087c2270456 0x1d42267c74f11ae)) (q (w 0x133c61788b311ae 0x344016842f07d2 0x20401b8273059a 0x8ac66981bf0052) (w 0x19341308073044e 0xb416644cf8326 0x19443f0842f064e 0x16fe0c98cd300e6))) (q (q (w 0x133c007824b0d55 0x72c0148081006e 0x984039822719a6 0xdc08785bd0326) (w 0x1cc0c980290102 0x16fa087c65104c2 0x30bc1f48381059e 0xdc45088951132)) (q (w 0x334c0df80290102 0x1cc0c982270456 0x43e087865104c2 0xc01480810651) (w 0xca601b80c1021e 0x1dc2267c0370fcd 0x133c2fb872b09f6 0x44c01b80030102)))) (q (q (q (w 0x43c19483f50fc2 0x43e32880c10052 0x338c4ce844f174d 0x1aaa194c06d0ca2) (w 0x133e01b80290102 0x22ea27dc329089e 0x10b401788f9178a 0xca40368037099e)) (q (w 0x1c002810f09f6 0x227c62f8866821f 0xca62bd857510ee 0x133e3a7813f0ee1) (w 0x2cfa27dcb53139e 0x21ec45688890992 0xdc13086aa8b7f 0xdc3b480290102))) (q (q (w 0x21aa355c0290102 0xa404085f70b7e 0x22b401d88888b7f 0x13ec3ca403b90d6) (w 0x21ac45588ad12fe 0xd342fb85bf10f6 0xc3268651006e 0x1400380c1006e)) (q (w 0x2bc580434d821e 0x151c2a789ec89f7 0xb3c16682731ae6 0x112c01480810702) (w 0xb453084fb0862 0x8ac12582610b1a 0x72c3558073044e 0x43c1a6819319a6))))) (q (q (q (q (w 0xdc00280070182 0x23143d9410f8c9a 0x9ce33988aa84c3 0x8263ca820910f5) (w 0x1e7a144c6510511 0xa24166434d8aaa 0x13ee002855e8513 0x172a2a3c2350c09)) (q (w 0x29ca027c3f9009e 0x2f204ac099012a 0x295a04cc00500e2 0xecc37c40bd82e6) (w 0x157e33e81dc87f3 0xb94175865b0875 0x16fe6da85c88877 0x762302c1bf063d))) (q (q (w 0x177c34686130742 0x7662208ca507e2 0xd6e1ac835b0025 0x11ba32dcd971111) (w 0x6ac4ce4673870e 0x26641278d710da6 0x192c058467d83a6 0x5c40e58a168d1b)) (q (w 0x1b4e01487130d57 0x356433981b5189d 0x34841858c13036b 0x251c291880c8ed3) (w 0x26c47445238ebe 0x13f409e81cb06a2 0x16cc0e2888a8137 0x3e430985030862)))) (q (q (q (w 0x36434382210b9e 0x7d427e89b9006e 0x6d40dc895f066a 0x4f43b489650136) (w 0xc4c122409b8da6 0x257c0dc80290136 0x26c0a886d306a6 0x257c0e586c88137)) (q (w 0x26c6908673142e 0x91204dcd590052 0x1b4c0dc8d590d92 0xc4c0e586e68627) (w 0x2d2a189c6d30052 0x169c67c89650106 0xc4c4af83350ce6 0x1b4c04d81411372))) (q (q (w 0x2242041cd5909fa 0x26e3ff874b0942 0xdca0a0c5890dcd 0xd2a189c18700ca) (w 0xd2e0e985bf09aa 0x135601b869d01b1 0x170a139c03704e5 0x10c462c44fd8992)) (q (w 0x9ce13987ee8b13 0x16b634e85ad111d 0x125c6cc427384e6 0xfd462c82fa8ce7) (w 0xfd451f84ea8da7 0x1ebe1bf883c8ed3 0x1f9e34e825f0f9d 0x1122041c24f0105)))))))) (q (q (q (q (q (q (w 0x1a1a012c02b004a 0x16b43e747ed92e2 0xcfc30082728fdf 0x20943bb879b01ee) (w 0x1ebe12787ae8c03 0x12e240ac22b152d 0x2394671888f092a 0x2d3428b89710a56)) (q (w 0x17b445889a504c6 0x35c41c48387116a 0x1f3c40a883d049e 0x9cc42e88a10c02) (w 0x1ddc3cd80f70b5a 0x1c417d4495904a 0x25c445883f500e6 0x2a545a685ed0a2e))) (q (q (w 0x90c1c48387116a 0xdfc41e824f0492 0x16b413980370456 0x2e82124c777067e) (w 0xfd4447809d088a 0x25c429588e50da6 0xbee3bb88a10a2e 0x5f403d80350ea9)) (q (w 0x10c2fd85fd0296 0x4bc343888f03ce 0x17b445882fb0706 0x16b41398205113e) (w 0x1b5438540358eee 0x1742da81c70bba 0x4bc34381e70086 0x71c17d825e838f)))) (q (q (q (w 0x1cc4379803505f7 0x9c102806f00e2 0x1e8c0df82490446 0x16b406c833f01ee) (w 0x202c1328273006e 0x1ddc03189a50052 0x90417d40358f36 0x1bc03887310de6)) (q (w 0x9c01a883d06fe 0x1e8c0df82490446 0x1e6c07b849501b2 0x16b41398205006e) (w 0xd64128777067e 0xfb2124c22b0f5d 0x140c0f3804300ba 0x2e6a021c12f0f46))) (q (q (w 0x9d2097cd4b07ea 0xfd43f641e78bde 0x32a43df85cf0102 0x4cc19a8273133a) (w 0xc3426e855e84cb 0x22e43aa8145111e 0x257c40586c90916 0xcfc41e87770052)) (q (w 0x22843d183350672 0xd217dc5ad04e6 0xe2618b8387828a 0xe241f6c5ff1079) (w 0x1bcc4de812e8713 0x331c2ab85130da6 0x145c28d888107ea 0x22c40c185ad038a))))) (q (q (q (q (w 0x310445a843d150a 0x9cc1158243049e 0xe2444785ad062e 0x7342de412f86ea) (w 0x9cc01b8171142e 0x4bc2d682fb0052 0x4bc0f388b4825f 0x4be1f685ad1156)) (q (w 0x60e13980370491 0x14220e6c2ed1171 0x20920f3c171035e 0xdc42e83e318f6) (w 0xbee16d824984e6 0xe2616b82eb0e4d 0x10b21f6c19300ad 0x10ba21ec2271a7a))) (q (q (w 0x122e1fa83bf00e6 0x125645a85ef1155 0x4ba21ec43d0c29 0x34ec0df88810212) (w 0x9cc42e88a1044a 0x27d2284c7e70f36 0x2664654802717aa 0x1b9c30a402792b6)) (q (w 0x19521b7c36f0846 0x2e3c3de83a709e6 0x3dc08487771102 0xdbc2e681bf025e) (w 0x202c01388250a12 0x1e6c13980371142 0x17bc45a8571133a 0x21743f384d51156)))) (q (q (q (w 0x315402b88b88a13 0x9cc284855f8c9a 0x157e2af82728a13 0x6fc112836f0b99) (w 0x202c0138825025e 0x3cc13980370abe 0x22d412f899d0a12 0x4be26a88ab0bde)) (q (w 0x10340f883d30345 0x1e403d81c5090a 0xe246a040798a02 0xe0444f885b0f9a) (w 0x8ac01b824f107a 0x1cc421c869d0306 0x68e097827304a2 0x93c41e83890701))) (q (q (w 0x4bc115803704e6 0x196434041f18d3a 0x1a7444f885b0532 0x68c0ee81f103e6) (w 0xe0403c84390866 0x227c42d87cd0306 0x16c4115869d006e 0x1cc4127883d0bf2)) (q (w 0x92c54a828b04a2 0x1e60978273048e 0x26742e4802f16c1 0x2dfc08584490de6) (w 0x20943bb81d31762 0x60c19a8d17068e 0x93c41e822b0d3a 0x1e4031812f04e6)))))) (q (q (q (q (q (w 0x140203cc4d5092a 0x97a097c4ad086e 0x10a03cc4d500f2 0xbec45c41a3867e) (w 0xdd40408afa83e3 0x35b422a873083e7 0x22845428cdb0482 0x10c403c888f10ba)) (q (w 0xbee01b86468533 0x2bec3aa436f9156 0xd441e813f0672 0x1e44478825070e) (w 0x4d45d843898b5a 0x1b9c0e9838687a7 0xab4139824f149e 0x22d403c888f04be))) (q (q (w 0xe1e45587ef0bde 0x7c2206c6090dcd 0x2a546848c770db6 0x33d420680270496) (w 0x22841c481d30f7e 0xab44ce827310ba 0x17bc45a825f0d16 0x1e444788ab0fde)) (q (w 0x1d520f8c387107a 0x22842608ac5158e 0x1e4447803710ba 0x7c44058029107a) (w 0x22e45b18754870f 0x21744508a9d158a 0x20f44558079111e 0x13040f8880b0052)))) (q (q (q (w 0x10de2e888b48713 0x97a1b7c36f1169 0x2a7427387ef1536 0x1e4447885d1142) (w 0xd1c1d182ee88ab 0x13a409f85cf0eee 0x2b1c1d287550902 0xa441e8037070e)) (q (w 0xdbc26081f11016 0x115445c8079111e 0x345c1a5882486df 0x1cc414c82411162) (w 0x22d42f7838908a6 0x22ac03c888f04e6 0x202c014883d133a 0xdbc225836f03e2))) (q (q (w 0x209214cc079111e 0xd1c19c877707a6 0xa441e8273066a 0x29c412f81f11016) (w 0x1e444782990fde 0x1d5427981cc86df 0x2174450813f0a76 0x9ec12f883d0492)) (q (w 0xa4040836f0306 0x1fbc53881f11016 0x73603c888f0532 0xd45f68265090d) (w 0x60c30985e1039a 0x202c014808110ba 0x112c12f827303e2 0xdbc03c888f0fde))))) (w 0xa404088ab086e 0xd601b81f11016 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,11677450286),(4,1026919682631073927),(7,8412526041763293757582),(9,1026919682631073939),(11,1053922586415644778),(15,516126),(18,1058448728514551943),(19,72846451619412383603490991),(20,1581239),(24,8966176086144683466816),(26,1982578),(27,63),(28,8080583716080498516056),(29,9150593984532803534928),(31,128103306305670),(32,8929278079549129097266),(33,2150163226459581846168317674602513),(34,6044430440735662447284741625708582),(35,2150183024130998385228195511517224),(37,71636529450420747830935688),(39,129758144364683),(43,100614307520609),(48,1053959973032525995),(51,8855495607955443761286),(52,114362498269323),(62,1058469622188466321),(63,65288783350142316842197135),(64,1572993),(65,72846414716920335800066139),(66,8929070911222122463402),(68,136128400686889749762659555718424179056646),(73,7416487435122425118868),(74,129207314342035),(75,129206978994315),(76,102816552444043),(77,614085966046746478339783376934),(80,8302021240249109840075),(81,544998782669357081),(82,75263934269716972233416833),(83,74960116115567355575648304),(87,9150670556726954647752),(88,14362787926),(94,1080969475833340048),(95,1116992770998689846),(96,963870935370252352),(98,1121528812326477993),(103,1080980472493310064),(105,1058470171273437386),(106,15704383518),(108,8590835774),(109,9150670556726954655944),(110,136905372737665),(111,1026919683100868776),(112,963870386218524806),(114,4243161012352741482521),(117,136905037275306),(118,1116998272919207993),(119,72846414644858892733243558),(125,9187577554574280925337),(126,128657289838698),(128,117570471193471488694116358),(135,117660295028871),(140,4929207434422672393059918133969031),(142,128655343607866),(143,1085497267669442729),(146,986399381686542483),(147,1085495067505189033),(151,5239451831018036322326),(157,16644055070),(160,614091105863182888007342858408),(171,1080962878159519873),(172,10847144907794660253702),(176,873790146729820294),(177,873792345753075846),(178,873796743799586950),(179,124804368777350),(180,14905419600110310195234),(181,873791246241448070),(182,873793445264703622),(183,873797843311214726),(190,262473513392659557448776220682),(197,12027750053606685204486),(200,14362566795),(202,4243188036148857888799),(203,100066833784966),(204,16644964481),(209,262471096979924913833499639825),(210,495452590436720681),(212,74962293205221808694591703),(213,1094480824873951402),(217,9150449852302700060736),(218,596745436506224711679658492057),(219,414381199000559647),(226,70375254491216),(227,21269919837284759182570430624704970769),(228,15052993577442286829634),(231,436899196600541213),(234,129207784300683),(236,1085496716571394186),(237,914293952382427162),(238,70375254491224),(239,1053944578930204810),(240,123160135155913),(243,8634125667475641458857),(245,1121502422705234089),(246,21269676413707194483981201634377310234),(249,35738154885145),(250,1008912432088178718),(251,1026919682966642856),(255,131957167349899),(257,83568722632727),(259,1085497266527543355),(260,981840798222344239),(264,72846414752949682574852271),(265,132504641216647),(266,14362820694),(268,581900130890490747562029564038),(272,128653330341916),(283,4169428061659701960721),(285,516155),(286,576496490122649617),(290,9150670556724806910120),(298,68915745429563624255717533),(300,576514084724998173),(302,75264524660114467851730974),(304,131954281660463),(310,64684873982270451391561862),(311,2312442299146564760276648040136722),(312,11289920815357093109778),(314,8590835771),(317,132505983885488),(319,7584210974),(321,391843957598208031),(322,16710942806),(323,1089971177462849682),(324,56221839838157080735432850),(336,4243142982560129671199),(338,132502896590993),(350,128658498601161),(351,616563056637858651560983674995),(352,96768768655495),(353,130304208887976),(354,914293952449568855),(355,71032730817083461221097640),(356,74962403921718345767469234),(357,96768768680071),(362,14351864145614343323654),(371,59927343505434),(375,8929206002164217774140),(377,544999333096513592),(378,517946396431958042),(379,1121528812326690992),(380,596758131887771846591286796482),(381,925799),(382,1121528813467541680),(383,128657491091546),(390,544999333096251417),(391,117661301325958),(393,33249260316405307319509009),(394,409872651033993247),(396,32989308665898),(397,136351656714294),(398,70376865177688),(399,32438948806682),(401,1058470171273150607),(404,133055538446437),(411,129205704024239),(416,15089887047995372142626),(418,1572927),(420,648580476197937201),(421,1080993118353318063),(422,614091105900283564829848420546),(427,9150670556177802592424),(429,8412584596254762442899),(432,1053965465556934752),(433,66524816007216),(434,508942495175229478),(435,35738154827807),(436,517946396431925270),(437,62126769537071),(438,50583642456090),(440,252231818252902422),(441,4058495388490882342926),(443,8855301932278463569979),(445,463901001410535466),(449,62128917282833),(463,14794739153262386675778),(464,8707921663066107158703),(476,194620672491619),(478,1121499673859096746),(480,963884683024203970),(484,891353100192628361903986769958),(486,8892384605702140387536),(487,129207046324394),(491,8412701696993644462222),(492,8670996655769617268930),(494,70727916376605588380672065),(496,1085489020795371696),(497,581890458266250522592830537784),(498,819734300173066256),(499,73450656103665879947215002),(501,4464503914743111925791),(502,824254950284402785),(505,1572974),(508,896264160105914399),(509,73449401725068867697614982),(510,1053962173263995018),(516,53332220059677),(518,8892398124745010569386),(519,544998783340519453),(520,13758939278),(523,111611974123661),(524,50583642456138),(525,1022419930287661190),(526,1085496168627806416),(527,8412557571359201657000),(538,8707921672960638042284),(541,1349352994306930768643205905765763459246923810),(542,8892267492317867663502),(543,7158178969948368552070),(545,1026937277300359313),(547,1094495670428688586),(548,1058448728514674830),(550,480377258981920638682880524344),(552,103907808591898),(555,8855446083206707806350),(560,517963990765379610),(561,12470404365078758055954),(562,94012271190042),(564,122408203798455938494070850),(566,132506990280849),(567,68915893012529460567990440),(571,1121528813467689177),(572,9003105606939358675099),(573,16175112400),(574,133055739748507),(576,1117025214578426056),(579,8670843516337842946223),(580,117661704470728),(581,1058466323385147527),(583,66195846802871445708161179),(585,68916852234211894783967389),(587,1058471271926030475),(588,1058466323318309064),(591,129207784620171),(592,4464503913093844484121),(594,131953878491194),(595,1080963973643624487),(596,15368855663),(597,48384350765078),(598,48384350666774),(599,47834259308566),(600,16107962497),(601,71032804631087402815512770),(602,71032804631086303169609922),(603,117659959230487),(604,1026944424327389378),(605,132506252296390),(606,131956428628064),(610,70730314890238766813348034),(614,990912328974688403),(615,123701903458328),(616,72845455022299458979741721),(618,901217),(621,111062486999175),(623,94012271190066),(625,8412692696941886718105),(626,66527836250174),(629,8412728729038447247554),(630,75264303267669734277693634),(631,1053962173532438726),(632,9187505488733100589209),(633,75264524628591471094153392),(634,119309226336310),(635,7896057746692873887830),(636,8892357563211104788655),(637,1053944579668435079),(638,66526963752989),(639,72846340713735518679687197),(640,70375254458448),(641,50583642390554),(642,50033282596890),(643,62128917250065),(647,7382507582),(657,74961665921322416996098102),(659,8670996655768476369050),(663,8121073726),(665,576523980329410589),(667,8412710713539151020189),(668,1080993118353580179),(671,6510215197),(673,4766930825827929530130866299715639),(674,576514084724932637),(675,4169432588351288385583),(676,53332421509151),(677,873804443132747949),(678,35738289143856),(679,66526963761232),(681,63778184716348),(682,1085492868750647490),(683,120960977551507),(684,38689574245281104958677018),(685,103908211294239),(686,14361845782),(688,130307833036989),(689,616566985757479886245737332930),(690,1080983220869267598),(694,194621209395299),(695,53332421459994),(696,16175161549),(697,1859799),(699,21270000969403286584138252188721414210),(707,4243016880121228550169),(708,129207314210897),(710,1053962172860842122),(716,436896997308817433),(717,1121502422705283248),(718,1094495119531794579),(719,122105197404643204591271965),(720,13282160193960348811304),(721,70375925669950),(725,596757829398017483857330716848),(727,136355079848104),(731,123314123386405015691821122),(735,1080993118353334442),(737,6510280733),(744,70376328323134),(745,819740900598677558),(753,1085493417230188590),(754,73450582456313818746601626),(755,6973689011213270597800),(756,130307833176236),(757,544998783004975133),(760,986391134678147211),(770,94012204007450),(782,4464634536726706446361),(785,1116998272918429726),(787,63777921354098959068954655),(788,1121524413273440432),(795,4243165518152532975647),(796,129207313866835),(797,50032745603101),(800,4464630029828476837910),(801,544983388365709337),(802,544971293200973879),(803,7584145470),(813,1008889886260535383),(819,8154375214670621786268),(823,70375925334063),(824,72846193360509896199078082),(825,8670996659618042036398),(826,136349106577424),(827,3651259630811307626136686509613087),(828,136351925149754),(830,8670996641473952604302),(831,131951865372700),(836,1085495067035623600),(838,16711598166),(840,72542670466868099532832912),(842,963870382660976690),(843,1121528814205608112),(847,576496490391207965),(849,85768752554034),(850,9150593984536695742522),(851,66196141946249930454310970),(852,8043465033655979270224),(853,842273197689004205),(854,56826413369817163788238870),(855,119311374614730),(856,14315123789751604543522),(857,2312442300355490579888528234397714),(858,15089733908562725388294),(859,15089887040847405711394),(862,3350805),(863,14499591230488700059682),(864,277331515939561726010775109666),(865,14794739135668052885538),(866,3186983),(867,11031603344631304355874),(868,75264044855604722401665196),(869,63778922963036),(870,14905428604010761609222),(871,3350823),(872,3318087),(875,3186995),(876,9150449853955188408377),(878,2434136759790973803798492227059736),(881,3350841),(882,123709622501578),(883,1049438780548047018),(884,9150422813657874776121),(885,14942313105852063088706),(886,8670789466544439402664),(887,80273610948710),(888,576527279267217495),(891,32040223946946570214768650),(892,391858252256043039),(893,3187027),(894,1080944184179867760),(899,516151),(900,277331515939597768003812868140),(902,914280756094951453),(903,75264524655621865488351426),(904,1116972981198831736),(905,1085496168627437740),(906,1917155),(908,963853891262005337),(910,1053941280395296874),(912,9150666047630171045977),(914,252231818252902425),(924,292764215704543257),(931,596756014607177867081553363110),(941,136355079839911),(942,119857236893723),(947,414381198463688735),(948,596758131740184381003839234242),(951,3800281511003024515097),(957,136355548954735),(958,2040035),(959,111606604980306),(968,1053965465825337440),(969,7084252365018020306975),(975,9150670556727625777350),(976,1026919682631098536),(977,32989308600346),(978,819735405792378934),(980,837749804301860922),(981,1094477526070542490),(982,6510305368),(984,396364600662482975),(985,12885803055),(986,963869287847886934),(988,864770300137930799),(990,1058471271456235674),(991,1062978719843836079),(993,36574286196934871431839809),(995,15704383535),(997,616563055457122893113695993998),(999,1048686),(1001,1597582),(1003,1116991675178483841),(1004,15033442334),(1006,9150666030035837517881),(1007,102265050898493),(1008,8929210537655118545042),(1009,1090003059340124272),(1010,1022377595532795942),(1012,1058470170803470504),(1013,1058470171944280203),(1016,1859699),(1021,131954281144384),(1057,100062403944471),(1073,12885745711),(1076,72845455270019982232027192),(1080,1117025212699312237),(1118,78622665596944),(1119,391843957598109727),(1120,13557637262),(1121,981886983817388059),(1122,16107552879),(1123,576496490189807633),(1124,463924642386993199),(1125,1704131),(1126,1117015863091576921),(1127,950326047667380249),(1128,517963990765748250),(1129,8264979067335235330075),(1130,41210692815860634072146269447096492089),(1132,576514084523606047),(1133,981886980193509403),(1134,1080943082252017745),(1135,134697892724786),(1136,1080944184179867759),(1137,8043645190834743615543),(1138,129207382008018),(1139,114362699333767),(1141,8043618185727237677083),(1142,1121520012743417884),(1143,4058499894839288782865),(1144,508942496181977135),(1145,71031291772843339282890808),(1146,1117012564825276509),(1147,1053942376081154102),(1148,1499246),(1150,16107036779),(1151,4243215040154167599151),(1152,864769752597127232),(1153,8412728727938801524939),(1154,8965991420966902775942),(1155,1085468127255675049),(1157,96217066496030),(1158,106109314777104),(1159,4243161012353009934367),(1160,1085495067773821104),(1161,66526963753040),(1162,35738289135672),(1163,131949046661206),(1164,132506990739681),(1168,576496490458341424),(1169,576514084792041503),(1171,132505178177688),(1173,707150362641645626),(1175,1008886590141939808),(1176,50033282244637),(1177,8412728729038447321282),(1178,1013426478418231360),(1179,107214867234971),(1180,128657222656086),(1182,14765744323),(1184,4243030392569378160662),(1187,9150593984536427307062),(1188,9150593972441799458873),(1191,14315123807345938333762),(1194,8053899350),(1195,869297544769192109),(1198,1062978718233223343),(1199,1085473625686343855),(1201,517964540790104090),(1202,16644833409),(1203,131951596937240),(1205,936857585822335110),(1206,117661167575174),(1209,16107724911),(1210,963853886832238615),(1211,128655746261056),(1214,981847947531182163),(1221,576496490189815839),(1230,1982691),(1232,4058499894839288782862),(1233,8633923006042299809964),(1234,32438948716573),(1235,131957099716711),(1236,467997858884264306003884032134),(1237,102265051201563),(1238,8633913996085943459883),(1243,7158178974346951868550),(1244,123159933321309),(1245,1085473625216540847),(1250,8892384587557446713513),(1253,542264285094298315371699388458),(1255,544998782937866269),(1256,517946946456313882),(1257,9150639008432972570679),(1258,118211459793031),(1261,581900129672843494267743715462),(1263,130307833036972),(1265,68916852360296740290715791),(1266,1053922586415644783),(1270,1008905284121591904),(1271,129207784136843),(1272,102816753819802),(1273,576520132105822237),(1274,1085495067169652879),(1276,8053997654),(1278,517946396499173414),(1280,7651115062),(1281,136347294523422),(1282,828762947891413043),(1283,63777848959035),(1284,1085495067505336495),(1287,114360954577031),(1288,66528171671602),(1291,819751900950118568),(1293,8265127745504016564378),(1294,806178421918326806),(1298,8892199940523017183388),(1299,9150639005139001606187),(1302,129207314727054),(1306,819708464468508697),(1308,517967838720778295),(1309,53330676506672),(1310,66524816039991),(1311,132505581207753),(1314,252231819058208793),(1315,544965794837291033),(1317,517946396499173398),(1319,132506722246832),(1320,990912328639144083),(1321,103915594293390),(1322,96218677321870),(1324,58639839069354977142194310),(1328,132504641192071),(1332,851250702679785520),(1334,14698438810),(1335,436899197137412127),(1336,132506252443864),(1337,129207314825370),(1339,5608057922228349820951),(1340,7416487435123968778406),(1342,98967590600806),(1343,1085496718383251629),(1344,120410886242509),(1345,1094495120404332698),(1352,864776894657568827),(1353,16108044399),(1355,576496490391142429),(1358,9187505493132019597506),(1359,66528171802706),(1365,1067423488552099932),(1366,1085496168627699915),(1368,129207314809030),(1370,292766414727798810),(1371,1117012562409168989),(1372,60479649833022),(1374,544971293200973880),(1375,1085497268139204777),(1376,62129588420682),(1377,1058448728716075162),(1378,8412728726838417309849),(1381,134702725243050),(1384,436896997308620825),(1385,1094477525197996179),(1386,252231819058208790),(1393,111063963394187),(1396,544997684231815238),(1397,576514084456497177),(1398,56220363769801333514043439),(1400,53332421525578),(1403,409863304178450463),(1408,13960298631),(1409,123709756719309),(1410,62126769528879),(1411,123615100291544634567647238),(1414,4464630029828476887065),(1415,130307229155533),(1420,4243188036150737166358),(1421,409860555399315487),(1423,1116992771199459367),(1424,8670987621624273657938),(1425,544971293200973849),(1427,544999334170386520),(1428,66524816064565),(1429,986403780672577675),(1431,4462635249165255837419295248351370),(1433,576496490122706969),(1437,132506721845393),(1438,869297544366366874),(1440,436899747497394202),(1444,8412728729037172129949),(1450,1080993118353580236),(1452,68917073725758914401157277),(1454,102816485294234),(1455,7158129430352400441490),(1458,1468229559589068806),(1459,32989308665882),(1463,4381495706021261461097490666356870),(1464,131953610055734),(1465,1085496717980950733),(1467,1121528814071455913),(1468,1089975025887764626),(1469,8929066404872709161106),(1470,4464621029226963197977),(1471,846779546028187787),(1475,128655075172406),(1476,6309281903255759478822),(1477,1058442681200779430),(1478,132506923581645),(1479,8412701696994047139994),(1481,36573806464468972835561497),(1482,134706416484541),(1483,7084346957107501006992),(1484,7932973744041330139274),(1486,132506721845329),(1488,8412701700842472407194),(1490,819754099772031030),(1496,1058449279075868826),(1498,981904030141407378),(1499,134705946779861),(1501,819751350858530950),(1502,1121523865061097589),(1504,65289890366482862352572564),(1506,1085463728604979342),(1507,896312544523829383),(1508,120411087610010),(1511,1094478076094660755),(1513,1049453075944235176),(1514,128105319817350),(1515,4722659247634904244241),(1516,103366643761299),(1521,132504708784326),(1525,544999333096521784),(1528,873796744135131270),(1529,517972787932479526),(1530,517946396431867933),(1532,544998783340437529),(1534,1085490669525139472),(1540,129207784661162),(1541,8855274904080005603375),(1542,129204025663563),(1545,1085473625619234989),(1553,1008906378531954727),(1554,132506856267918),(1556,4722659250934311673873),(1558,128107467563142),(1559,517972787932512298),(1561,129207784546474),(1564,1085496717980573866),(1566,68010121106633110146613403),(1570,96768768688267),(1571,129207382007955),(1573,837768498281513018),(1575,8412526042313250930856),(1578,100617126535303),(1580,129207314808967),(1581,7084391996402779259034),(1584,544998783004975163),(1586,864790096045736000),(1588,11878801467),(1589,1085496717913841799),(1590,981870491076845706),(1593,9150548933144977547322),(1595,102816753819818),(1596,101716571013289),(1597,4362559544),(1598,6862977020473640075402),(1599,842269349196808334),(1601,1117025214511055021),(1604,544998783340470301),(1605,8264979100320718872634),(1608,73146948904731627220058258),(1609,119857237205085),(1617,564558995484809328130700501135),(1618,132506923409578),(1619,1058474020235247817),(1620,1058470170803527855),(1621,121510666248348),(1623,517946946456313898),(1624,132506721984657),(1626,869297544769216688),(1628,72846340763301508094984358),(1629,13557096529),(1631,75264524443924093216317609),(1632,16107036702),(1633,96218677321867),(1634,1085496717980590253),(1641,96218677297287),(1646,119853277749278),(1648,83568655515672),(1649,129207314808974),(1651,96768768655499),(1653,1117015863091470423),(1654,1117015867252736089),(1655,684613670324084766),(1656,136905372278929),(1657,8634085116382599127127),(1658,1085496717980688557),(1659,68916815340722098231640220),(1660,128104850071694),(1662,9187564044872226013353),(1663,4243161012903638130719),(1664,846779546430816403),(1671,9150404794861318774800),(1672,70375254483024),(1673,544998782937817117),(1675,4362559536),(1676,66528171753532),(1677,517963990832963606),(1678,66528171720760),(1679,8892393618398818992328),(1680,1121528814071316649),(1684,1085497264380805272),(1687,8855419025868774957083),(1689,66526963785815),(1692,544998782937825309),(1693,8670996655768073355406),(1694,128106460790951),(1695,119857237680263),(1696,2028481148842970340628111674376226),(1698,130305752514731),(1699,129207314751630),(1701,119859250946183),(1705,8264983604474263158880),(1707,851283145185796126),(1708,16175112368),(1715,70730204191751675279655046),(1717,1080993118353195178),(1721,1116991675178483832),(1722,129206978723979),(1723,67707889642668919767105558),(1728,8892389113699277291697),(1729,576496490458251311),(1731,1053962166686457949),(1734,32438411829274),(1735,8043649714780571410522),(1737,1116978477548707933),(1738,8634085150470546735193),(1751,1053948425945301008),(1758,7896044216647773003834)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577808 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e63a687450969 0x17cc0c1c0370a5d 0x139c3ab874f0ea2 0x7c63278034839b) (w 0x1d1425c80790399 0x338203cc4e10e9a 0x92625181cd8e0e 0x1d3c12fc5a30ea1)) (q (w 0x128c0e687570d32 0x1c1c2978756839b 0x1efa132c6530e7a 0x15cc28b80351556) (w 0x17dc0018a710c9e 0x194c39e870704ca 0x1a643a78079039a 0x281c3a042658eae))) (q (q (w 0x1d246898735028a 0x1d3453887690a2e 0xd43ab80790e8a 0x97c132873f0c9e) (w 0x8ec3a787570d32 0x7c203cc2650e7e 0x192c3ab80790c6a 0x1d3c2f7850e80f3)) (q (w 0x9243a080790ea6 0xd2c11b873a8477 0x1cf42b9874f039a 0x1e43a9823b0052) (w 0x8de0a6823a839b 0x8dc38b81cd0e6d 0x17443a741cd8c96 0x1e43a986a10492)))) (q (q (q (w 0x1eca03cc64b0eae 0x192401a423786ea 0x92634e874a8477 0x1ab212fc3030555) (w 0x61c2fb8373037e 0x26e611809a84cb 0x22bc34c80dd1165 0x9ce34d869d1116)) (q (w 0x70c14cc69d1031 0x1a64430436f84e6 0xe2650e832a870f 0x20221d1c69b0e5d) (w 0xe9604080290d36 0x1a421e9c69d13d9 0x8141de80810606 0x1a6c44d4437837e))) (q (q (w 0x115634d879888a7 0x125625b80c30399 0x1c141e4856b0475 0x22a415c82d30d6e) (w 0x1a2c34d8753094e 0x114c32b81c102b6 0x115424a868f0336 0xd3c1a88157074a)) (q (w 0x9cc0a5814d086e 0x66404080290962 0x5346058aec82af 0x1a2c0ab89ad06de) (w 0x9cc0e180810052 0xae40c3881e82af 0x37439f8a2705c2 0x204347836f0296))))) (q (q (q (q (w 0x55c13981c3040a 0x37434c8b1e886f 0x98c195835302a2 0x6fc0148a450572) (w 0x1dc040843702ae 0x1baa253c0e30d1e 0x12bc02e852d076a 0x2344fc8129025a)) (q (w 0xcd4359808b01ea 0x2c7c456838b0576 0x18640d58d7304ae 0x1a3c0e181bf0052) (w 0x5a40ab84371826 0x1de413981c102b6 0x1760408965028a 0x2c7c456856b0791))) (q (q (w 0xd404080290d16 0xb3c17085f900ba 0xb4c35b870502ae 0x129c16e82730382) (w 0x1a74444405d82b6 0x8ac4d08187011b 0x3740a883530716 0x1a2c25382cf00ba)) (q (w 0x1dc040843702ae 0x212202ec0e300ca 0x217a094c0dd0d3a 0x4a60ab81290d32) (w 0x374169c69d1109 0x55c02e86991146 0x308c15c405d8252 0x4a604080290d1e)))) (q (q (q (w 0xaec381828d0d7d 0x1e4461181a50792 0x4a432480351112 0x56c014868f0d16) (w 0x195c2fc82730382 0x2040ab80dd05a6 0x1a643ab41298d3a 0x2044b2814b034b)) (q (w 0x7360a581cc8383 0x17602e81290381 0x96c094c69d0e51 0x55c040834f0716) (w 0xf4c12b8cfc8383 0x25940408c130382 0x7060ab843700ba 0x70416783850711))) (q (q (w 0x6fc21b80810d1e 0xb761a783d28383 0x7040a680dd0ce9 0x1760ab808100ba) (w 0x20401480dd0635 0xe1634e87fe8383 0x70604080290382 0xf21c4c64b12c9)) (q (w 0x12fc07880930046 0x30c0e683888127 0x70402e80cb0162 0x736040802902ae) (w 0x7341b7814b0e7d 0x704040805d0186 0x17613981c302ae 0x1740ab80dd0275)))))) (q (q (q (q (q (w 0x2041a882dc82af 0x55c02e87d88383 0x204014838480bb 0x70e06587d882af) (w 0x1a3c15d41cd82ae 0xb76061807884e7 0x85a1a8c0f7063d 0x22a210bc68f0d16)) (q (w 0xa418d436f8d36 0x2ddc4b2431b8102 0x32bc11d43858102 0xcd40ab896500ba) (w 0xe261c281c10532 0xe2c115837b0119 0x2041c489650606 0x18a21bdc15700ba))) (q (q (w 0x25942d383d304a6 0xed61bd83890102 0xb0c47f80850531 0x94c1c58611059e) (w 0x23401a838507a6 0xe241bd83b50c92 0x25940ab80810052 0xdee34e876c810b)) (q (w 0xc6c33a83130275 0x174189c68b01ba 0x1a644564385810a 0x2141c280dd0713) (w 0xed60a68080870b 0x85a042c085070a 0x112c215405d80ba 0xe5c1cc84ba842f)))) (q (q (q (w 0x10de2b58034870b 0x16bc1d383db0699 0x129e30c8654869b 0xa41c5814b0621) (w 0x19422a43118102 0x61c1b744b58746 0x12c40a684b500ba 0x17604283a50102)) (q (w 0x259a042c69b1045 0x16fc13244e181ba 0x15a42b68269010a 0x1adc38087050792) (w 0x6fc15d82b9051a 0xdcc3e48231045a 0x30c0c3869b1342 0xe8c25a845506de))) (q (q (w 0x16c4347868b08a6 0x37432b84e100ba 0x3741d28081029a 0xa3614d838a84cb) (w 0x8ac12d88ef0ce9 0xa6e0cc80810d16 0x2021b7c44b0331 0x163c1c443a3996a)) (q (w 0xe8c33c82690ada 0x1c041b786150b2a 0xb3c17088a30d6e 0xdcc0ad82bb0572) (w 0x30c14d8231045a 0x19d409d88ef00ca 0x66418d81a5029a 0x16c4040868f0d16))))) (q (q (q (q (w 0x8b6145826500ba 0x99418d81870711 0x94c641422d845a 0x17411687d70102) (w 0x34fa116c2650332 0xecc199896b1562 0x6fc15d859104c6 0x5141898187144a)) (q (w 0x293c2ca81b90712 0x1a2c09d80c30896 0x69418d82050d1e 0x8b40408257076a) (w 0x8b6132805d0332 0x8b6116814b0101 0x8b4032844f0251 0x99634e88748463))) (q (q (w 0x29fa14dc69d1095 0xaea189c08104a6 0xd74134813d0406 0x55c040868f0532) (w 0x2a40964203845a 0x3cc35d89b901c6 0xccc3618bb7124e 0xaec131826b04ce)) (q (w 0xdcc0f1815b037e 0x1a3c34582311342 0x61c23f82d300ba 0x1f64116837b02ae) (w 0xd4c0e1822d006a 0x66c04681870406 0xcd41548b9507a6 0xa4058822d02ae)))) (q (q (q (w 0xf4a0adc0350102 0x70e04083090606 0x96c09488ef0fb1 0x61c345838b0456) (w 0x199418981c3011a 0x8b4040815700ba 0x1854324815a8253 0x4a415483d304ae)) (q (w 0x17411686650626 0xa62094c64b0102 0x55c0c3868f1282 0x9cc131825e82b7) (w 0x5ec1d881cd0936 0x10d41e983df0382 0x61c1028abf0c1e 0x2c43368157011a))) (q (q (w 0x192c3be85710052 0x20414d81290386 0x992101c05d045a 0x92406383d91a36) (w 0x15c4101858109e2 0x192c32480b1006a 0x174014866d0982 0x55c09481c30536)) (q (w 0x56a063c22d0102 0x2e240754129845a 0x4a41d1822b0c12 0x192c01a80b1039a) (w 0x31c2d383d30c92 0x1a2c0e1808d030e 0x55c02e80290d1e 0x30e2063c22d0102))))))) (q (q (q (q (q (q (w 0x94c02e838b03f2 0x1a2c3f28081018e 0x2340c383130b2a 0x8b40ab805d018e) (w 0x56e34587e48253 0x192414c89fd0069 0x4a4167815b19ea 0xc4c2ca808d030e)) (q (w 0x8b402e8157018e 0x8b44b2822d0962 0x23616e897480bb 0x13042738d1b0161) (w 0xfd410d88c0818f 0x6e452741299812 0x93c4b28145144a 0x1a3c02e80030332))) (q (q (w 0x93c527415b8102 0x17400181990373 0x70e4b280810d1e 0x12240e6c3cd161d) (w 0x2bc06d85e90aae 0xb2c225811f02c6 0x6bc3738ce703a6 0xa40ad81c30b52)) (q (w 0x204127838712ca 0x1a3c02e80030332 0x293c1ab811f82e2 0x1740018199049e) (w 0x56e34789650102 0x17140d7cbd3084d 0x88c0ad85670bd2 0x23408f82b902fe)))) (q (q (q (w 0x112c0a28d290636 0x6641278965149e 0x204347805d0006 0x1e8c0df8a1682b7) (w 0x1de4413833501ee 0xb3c170895f0746 0x47c014817702b6 0x93c0a2831b034a)) (q (w 0x1a3c02e80030332 0xc420adc9650102 0x34a40ad87d70402 0x1740018199049e) (w 0x2040a2811f0d1e 0x2044b2814b12ca 0x3743ec411f8276 0xc8a09dc11f08aa))) (q (q (w 0x285c30a8d210efa 0x89408f80290dce 0x1a3c02e8003049e 0x192c052415b8102) (w 0x56c0a284b0814b 0x192408f41778102 0x5dc5fa867e8333 0xe9409d8199006a)) (q (w 0x294042413b82b6 0x47c014813b010b 0x17400180810962 0xd42052c15b0d1e) (w 0x21405281bf04d2 0x23b40148649006a 0x47c2588455028a 0x204347805d0006))))) (q (q (q (q (w 0x32fc0e04085874a 0xc040824f014a 0x47c06e868f00ba 0x4ec65782988277) (w 0x6fc19a8199006a 0x21406e8157014a 0xb0c34b40dd823e 0x93c05281eb0606)) (q (w 0xc04280dd12be 0x47c040868f00ba 0x1702040c0d900bb 0x22cc2f9864f086e) (w 0xfa445681bf03a6 0x2161df8073085e 0x12fc286867d0b19 0x14127824d0aca))) (q (q (w 0x1cc4308b5f085e 0xefc669802b114a 0x138c05340a5800e 0x21842c6850d097e) (w 0x10bc2088005006e 0x20fc03988a5077e 0x17bc30140dd80ba 0x1efc2e7860b116e)) (q (w 0x8ac2b980a501ba 0x2146698b5f0056 0x10c400388ad10c2 0x1741df8073085a) (w 0x16ec33d8620810b 0xd4134856b13a2 0x13ec2f9864f101a 0xfa407988ad1166)))) (q (q (q (w 0x209c1df8073085e 0x2945168120814b 0xefc0398007000a 0x2943298084814b) (w 0x2962d188b2810b 0x93c41f8a6917b1 0x8ac06c85ef116e 0x37602e80370446)) (q (w 0x32a41f488f50a05 0x13fc448411f9106 0x26743288bd5149e 0x220c3bc821d023e) (w 0xdfc41f411f80ba 0x2eec11280290456 0x47e02e8037023e 0xcd408f85d1116d))) (q (q (w 0x374003803717b2 0xdc07980a500ba 0x22b402e81150216 0x47e55b889081bb) (w 0x17bc28188b70896 0x10bc21680d907d2 0x1c440398cd3005e 0xdc07984a30322)) (q (w 0x36602e8883115a 0x26745f98ca91165 0x19440bf83b3006a 0x15404c822915c6) (w 0x29202ac8ad00e2 0x362090c05d006e 0x2144398121145a 0x334c0178073115a)))))) (q (q (q (q (q (w 0x2f6202ac0550e22 0x20fc1158367066a 0x229406e82231946 0x1e7466180730e22) (w 0x150c052408594aa 0x21cc3ab80f109c6 0x218445280cb0186 0xaec02e8091006e)) (q (w 0x2184199826317e2 0x5fc3ce8c79006e 0x2b4c4ce88ad035a 0x2954039871101ba) (w 0x2140c6880d1986 0x9f42f38d72810b 0x3745ec833316ba 0x1cc0b64091810a))) (q (q (w 0x35cc0fe8a53188a 0x2144308b5d065e 0x24402a40858122 0x2b4c01a4055810a) (w 0x22cc2f988ac810b 0x29619c89d08123 0x67c13482d1008d 0x3761238b8a81b3)) (q (w 0x9d2090c3390329 0x33bc3ce413b80ba 0x56e238803482af 0xd20b6c6510069) (w 0x18f401a417784f2 0x6663188034831b 0xd20cfc9050069 0x18b401a41a58c56)))) (q (q (q (w 0x70602e8380835b 0x14020e1c619050d 0x1740ee41eb80ba 0x7f602e866083bb) (w 0x1972101c05d0cc5 0x17432f421d80ba 0x8c62358034845b 0xd2124c4750069)) (q (w 0x174340425f8c5e 0x9ce02e868684cb 0x71213ac05d0d05 0x17434241c580ba) (w 0x9f6140803484f3 0x2482140c05d06f9 0x174491428780ba 0xa6e02e898a8533))) (q (q (w 0x2362161ca830069 0x17429942d380ba 0xc0e2ce803485bb 0x2a5a188c05d1665) (w 0x186423e431380ba 0xc8e23c80348637 0x32421a8cbcf0069 0x18643f143578c32)) (q (w 0xd9e02e855886bb 0xc7212cc05d04b1 0x174463431d80ba 0xdce02e857686df) (w 0x2f5a11ec05d0479 0x1746c1437b80ba 0xdfe02e854486fb 0x27ca177c61905dd))))) (q (q (q (q (w 0x17401c438180ba 0xe1e02e87ce8073 0x29a1c4c3fb0069 0x111c01a40a780ba) (w 0xe9602e844c8747 0x2de21dac3e70069 0x1eac01a43c98c32 0xb26164803487a7)) (q (w 0x2baa1ecc05d0d3d 0x1741f143df80ba 0xf9e02e86f087c7 0x1021fdc05d0d51) (w 0x18645bd40418c32 0x109e2f280348823 0x1f8221ac05d1851 0x17447944378c32))) (q (q (w 0x113602e8868888f 0x34420f6c05d03d9 0x6ac01a445380ba 0xc601880348357) (w 0xca201dc05d0075 0x1740e343298c32 0xd608c8034838f 0x19ba08cc05d025d)) (q (w 0x343c391405d80ba 0xdde1bb8822825f 0xfc406784a90761 0x772067ca930fd2) (w 0x5c44e244559372 0xd4421f832e88d7 0x11c62e7827286a3 0x149419f83670f45)))) (q (q (q (w 0x10c40e240ff81fe 0x21d4264888286cf 0x2ce059813888eb 0xa23cc33904e9) (w 0x23223ec6930bea 0x173c13a447f8296 0x12a627a83868937 0x10c4258c5170389)) (q (w 0x73e1f481ce896b 0x245217bc25105ed 0x1f52270c7f501da 0x13bc4028bb10bee) (w 0xff458044e78776 0xc5bf83891762 0x2c425b864106f6 0xdc39e87f909ce))) (q (q (w 0x1fca1c4c7810ffa 0x30f409b838909c2 0x14f429a853b088a 0x1c7c3fc88031692) (w 0x13d401b880d0286 0x29a1c4c0ed0fea 0x29c43fa88090482 0xdc0a1871f028a)) (q (w 0x5141c4424189ea 0xd12120c3870482 0x20243238345828a 0x31a43f94389900a) (w 0x201c1208bb105fa 0x2042fb85f30faa 0x29c45a48135026e 0x200c0a2813f0fea)))))))) (q (q (q (q (q (q (q (w 0x201425483450ff2 0x105421441378712 0x2cec2368d3d13be 0x9060378227089e) (w 0x209c40c86d905e5 0xe262fb8080868b 0x9ca222c75d13a1 0x10c40f544e18bb6)) (q (w 0x43408887a489cf 0x13be2648d1c8223 0x8b21b7c2d906dd 0xcdc24344f58b2a) (w 0x14063ef8a9089ff 0xea42be8919019d 0x21342c0857f075e 0x1426040817b02ea))) (q (q (w 0x16042bf84e70c1d 0x33c040450d910e 0x142444384cb0a1a 0x21341d783a90afa) (w 0xc2c3a6817502f6 0x14362c1857f0cda 0x178a284c0370a11 0xea42be80cf0bee)) (q (w 0x5e453e884d075e 0x2072287c17b02ea 0xc11587bf1476 0x33c2fb88991ab2) (w 0xebc1d4857d0be6 0x1424443884d0b02 0x5ec0ba817914fa 0x21e21d7c081019f)))) (q (q (q (w 0xeb42be8b551572 0x14321d6c509110e 0x142444381eb0982 0x5ec0bc864b0f6a) (w 0x14361d7883502ea 0x2b04296c3e90911 0x22741d688990ad6 0x5d40bd8a7d0752)) (q (w 0x10c423d843102f2 0xebc41a850f0a1a 0x221a1d4c23b0c96 0xea4452850909ca) (w 0x143c0678c648753 0xea40bc817502f6 0x13ec02b40cf806e 0x24dc29a893c82eb))) (q (q (w 0x5ee1b0888882f3 0x2021b0c0370711 0x1f7c4074389918a 0x17bc43d43a98a02) (w 0x34cc44443ad90fe 0x10a21d7c87b115a 0xe6c23384b90142 0x191c41140a1819e)) (q (w 0x188c478439b903e 0x2d62214c7990f0a 0x146c365447b819e 0xec606783b089cb) (w 0x1ef2271c0cf09c5 0x33c4f144fb819e 0x12e606784b88a03 0x2b12284c0cf1539))))) (q (q (q (q (w 0x33c009450d819e 0x2606780088027 0x1c3a287c0cf1a3d 0x33c29b452f819e) (w 0x13c606784f08a67 0x2e8215fc0cf057d 0x33c1eb4537819e 0x37e06780de87af)) (q (w 0x155229ec0cf1265 0x33c6274543819e 0x107e067841e8a8b 0x33da237c0cf08dd) (w 0x33c3d04555819e 0x157e0678b8e8ab3 0x149a259c0cf0965 0x33c4814527819e))) (q (q (w 0x6a606781a88acb 0x13aa1dac0cf0769 0x33c5a444eb819e 0x3e067800e8ad3) (w 0x124a2b5c0cf0d91 0x33c12a4493819e 0x7de06781f684ab 0x125a221c0cf0885)) (q (w 0x33c3e54497819e 0x15ce06787468adb 0x13ca2b1c0cf0ac5 0x33c27644f3819e) (w 0xbe606782f889db 0x13e22bbc0cf11a9 0x33c69d44f9819e 0xd6e067835a8afb)))) (q (q (q (w 0x19ca2bfc0cf0cf9 0x33c01a4581819e 0xd36067834c806b 0x912067c0cf0ce1) (w 0x224074446b88d6 0x202044c40501ce 0xf7c3c5401f803e 0x1d740d143df8e6e)) (q (w 0x157207fc52501fe 0x2a7a0d1c8410196 0x8422c1c393072a 0xe5451c4211849e) (w 0x68c3c3458f8726 0x160e2c1885e8347 0xfd44728a3f0a65 0x7c40d1415b82b6))) (q (q (w 0xe922c8c58f0a67 0x18541278829071a 0x14cc3f887bf081a 0xab42c8881103a6) (w 0xe962c78810871b 0x1fc43df860b004d 0x17340798604804f 0xe922c8c3f50a6e)) (q (w 0xab4299838d004e 0xe9646487da871b 0x213c1ca838f071a 0xe541c788c8871b) (w 0x7c4420459d909e 0x18543c386f9004e 0xab41c9838f0dce 0x192c0d1402783a6)))))) (q (q (q (q (q (w 0x93c41482db10be 0xe342ce87db004e 0x68e2c7823a804f 0x12222c7c0271022) (w 0x285c6a285a50c96 0x31412786130c2a 0x16bc65388448b3b 0x4f43b28a250c76)) (q (w 0xb6c414824f0c2a 0xb3c1c8858f10be 0xe460138811071a 0x20a409e853f0ec9) (w 0x10c41c6885f05b6 0xe440d1844b1092 0x21020d1c0271022 0x2124325878715a2))) (q (q (w 0x16743a1838f0896 0xb8416c885f1052 0xe3415681a30e86 0x192c2ae4027804e) (w 0xe3c01383a48347 0x9e01b884f072a 0x9c42985f3070d 0xacc0d14027909e)) (q (w 0x2ba42c9862510be 0x17bc1c98395071e 0x213c299802710ae 0x9c0b687f6804f) (w 0xace21882988347 0x1fdc0d1864d0b05 0x4540b04027804e 0x64c3f5833713b6)))) (q (q (q (w 0x68e1aa8d0082c3 0x2d541fa80d318b1 0x5c60b886ec81a7 0xe22130c20504c1) (w 0x28c4134337840a 0xade01b82b68147 0x7ca1c6c2e10405 0x2a4a1bbc83b06ee)) (q (w 0x5b43f883870a72 0xe4630285cc871f 0x9a40798a9307ea 0xe3c40481151046) (w 0xe3e01b80810fe2 0x71e19f81c70f45 0x208c079807d0e5e 0x17dc4628775022a))) (q (q (w 0x27447285171152 0x1f608683871526 0x77411d81f10e41 0x239428b807d111a) (w 0x2741c783871526 0x2045398a9280fb 0x1f6124807d006e 0x2021c7c7050b41)) (q (w 0x22ba1c9c03711fa 0x1f43f883930a72 0xe4e1fc8ab080fb 0x22da1cac2d90b0d) (w 0x2a4c1c343a58c96 0x14ce01b8b9287f3 0x7ca29fc0370c89 0xce40f9455d866a))))) (q (q (q (q (w 0x15741a845839046 0xc00a80070216 0x20ec3a982d906f6 0x20240a1872f028a) (w 0xdc3cc813f02da 0x20ec0b688090b06 0xd4609f81450ea6 0x1d4a2aec4c10f61)) (q (w 0x193445b8b0d027e 0x1e64329886f06a2 0xe222c1c07d10fe 0x269c0404389806e) (w 0xdc45487f10696 0x163e52588228b0f 0x1cbc1bd85870005 0x20ec16c858f0286))) (q (q (w 0x4fc0468753028a 0x1e641a885831012 0x118443f4351806e 0x1f41a88d2f0eea) (w 0x257445744618f32 0x160e1f485cf0b66 0x160c132835d0749 0x149416e85031046)) (q (w 0x34bc040877510fe 0x21bc3cc807d06a2 0x204462803708c2 0xe960b6835d806e) (w 0xa3c1a1823d0d65 0x32c1ec82b70502 0x8ec1d288090fba 0x1dd444d87c9010e)))) (q (q (q (w 0x20ec1ae879906a2 0x524397814b006e 0x5c2147c35d122e 0x162c25042438486) (w 0x22a411d88b70c86 0x202404081f110de 0x2063a980370052 0x20241bb82d907c5)) (q (w 0x20ec4628a9302da 0x2043a98387006e 0xd441ae8015051e 0x8ec39087ac8103) (w 0x204446807d10fe 0xdc107408183e2 0x70601b81c0841f 0xae2147c0370a99))) (q (q (w 0xdc14042b9806e 0xad601b82b48503 0x2af215dc0370575 0x9c2344343806e) (w 0xdde01386b486a3 0x1baa1cfc027073d 0x9c4a743a5804e 0xb5601382d487b3)) (q (w 0x2ca2001c0370005 0x9c5834461806e 0x128601b84a088d3 0x1c22022c0370089) (w 0x9c0e4454d804e 0x40601381008393 0x29a1b9c02706e5 0x9c2db40a7806e))))))) (q (q (q (q (q (q (w 0xf8e01b83e28b07 0x111a21ac0370869 0x9c0f64447806e 0x10ee013843a83db) (w 0x1722c3c0371645 0x9c6a0405d806e 0x26e01b809a8b1f 0x10a2268c03709a1)) (q (w 0xdc1cd4429806e 0x9e01380888737 0x1bf201bc037066d 0x13dc10a408980e2) (w 0x13b632584ec866f 0xe1a23ec47d070d 0x3421b44f78f8e 0x164e0b6865307ee))) (q (q (w 0x6462c986530321 0x1c400280531775 0xfdc00883d70322 0x32c1b4419180e2) (w 0x6960d2849686d3 0xb0c3f8849709ed 0xb0e0c8800307ee 0x64424bc4f70005)) (q (w 0x3421b8515034a 0xe4a006c3f70586 0xf3c6ba41a586ce 0x34026805307ee) (w 0x360c8800309ee 0x14e00185810f8d 0x59c0068c470431 0xf620c8c557001a)))) (q (q (q (w 0x13c0ec421985aa 0x1222027c4410bbe 0x8ac0e041d997c6 0x1ae0358bc48587) (w 0x28121a1c3390685 0xe4e1408b67059e 0x89c14481b1001d 0x50c3ef82868363)) (q (w 0x194c1c380c1094a 0x89c1158029017a 0x11240028c7d0362 0x2f6003819300e6) (w 0x85c53085c50901 0x8a405e864d0896 0x28a05ec0730326 0x85439f864d0dd2))) (q (q (w 0x2f406b80d11a2e 0x1cc22482270456 0x1c00280c10326 0x28e0b680bd01ae) (w 0x2f619e82e704e5 0x41c28c861b1681 0x1b5c16a839f04e2 0x123405586b90d76)) (q (w 0x39c1ea801b0116 0x80c15c829101d2 0x13740618a45061a 0x2ae1fa81908117) (w 0x18d413240d798b2 0x6c61c2885881cf 0xd8400142298bda 0x211c258893c84e3))))) (q (q (q (q (w 0x24bc465843108a6 0xe641cb88e10976 0x29b20b1c38702c6 0x9a4523417982f2) (w 0xb3c0bf82b4850f 0xcd40df838b0446 0xa4613489d1063e 0x203a0dac1b502a5)) (q (w 0x29ca15ac82f0212 0x13fa16ac473021a 0xa9400142e786a6 0xc363298948854b) (w 0xe02128c2510005 0x20c00143818a9a 0xc942808016872f 0x21f41658cf90716))) (q (q (w 0x51c0da846b0dce 0x2642a582110106 0x4f4127802910aa 0x5c5fa8820802f) (w 0x1e5c01488070aa2 0xc09e87730c96 0x7c41c387c71526 0x20e3d6887c802f)) (q (w 0x6d6264823b1165 0x84600b886d0106 0x3e41e7c13d0ee5 0x117c3cb8d8706da) (w 0x5c436887d0422 0xcf4270839e8423 0xf6617886dd0dbe 0xa4c14bc29704f1)))) (q (q (q (w 0x67426184c707b2 0x292c15d83e703ba 0xdd444b87c504d2 0x201c065882101c6) (w 0x5c43687970052 0x201c150882087b3 0x5c43687970052 0x12b41e281ea8543)) (q (w 0x72629481c90b06 0xa44038189114d 0xcf419d86b68313 0x7240c4846913a2) (w 0xf6415082bb033a 0x225c3e2882104d2 0x201c00b886d0196 0x4b20c4c7970052))) (q (q (w 0x67417882950526 0xa4e06582830576 0x2a409580591b5d 0xa4c135826706ee) (w 0xdd43e286bd0dc6 0x166014880701c6 0x10fa095c4331b5d 0xcb419589a3022a)) (q (w 0x255c054812d066a 0x64000826304ce 0x1b8435d80590526 0x4ac1d2839f0b06) (w 0x22cc14c84c30616 0x170c27e852b098e 0x215444b813d0ee6 0x201c43680e306ea)))))) (q (q (q (q (q (w 0x62410887970052 0x16c0984059802e 0x66c0a386b70e5a 0x2a419a834f0e3a) (w 0x98c1338957065a 0xa440388970f8a 0x4f43b986bd01c6 0xbc42cf829680b7)) (q (w 0x32c14182bb033a 0x16c0e2812b074a 0x131c09e877301ea 0x225c3e284c30992) (w 0x38c014880706ea 0x5c0c4886d0f2e 0x166371805901e6 0x132402c830b1165))) (q (q (w 0x16600b886d03ba 0x7742c1812b0389 0x5c436889700b2 0x16e29583ce80b3) (w 0x16c0ee405980b2 0x5c4368059036a 0x15443258d94802f 0x5c3a884dd1166)) (q (w 0x10c42ca8a0880b3 0x2df40f58203115e 0x1cb202dc2e1114e 0x93c12688af0a0e) (w 0x11bc2b5838a8153 0x1a5c4af40e38a96 0x285c0ef81f903f6 0xe1c5498d2101c6)))) (q (q (q (w 0x16401488550152 0x16c3a840a9801a 0x22cc0148807002e 0x18202cc0590152) (w 0x16e37381e70282 0x3f202cc0590105 0x5c6ca875109ba 0x5e24b855100b2)) (q (w 0x153c0ee801b004d 0x137417080e90572 0x9e12380028037 0xa02cc1cb0005) (w 0x162c250406198fe 0xa054c6430107 0xf8c3c140e387c6 0x3f6223800281eb))) (q (q (w 0x29ba095cb19102d 0x4ac40c412d88be 0x4c612381708257 0xa0a0c0290485) (w 0x32a40014147818a 0x626469887482e3 0x68a06cc37901b1 0x58c2e641a38216)) (q (w 0x1e620dac0150732 0xe1a0e5c79505f6 0x91c35541df82f6 0x345c06c8c7a83cf) (w 0x28f407a41f9960a 0x322c1b640f58f12 0x13f43ce41fb9186 0x222417d888c8423))))) (q (q (q (q (w 0x1294098811c8487 0x7044e988068263 0x89400142478b82 0x99e18e88a2844b) (w 0x1d8a135c3a90501 0xa1c6898741027e 0x220c2c387488507 0xce429f87fc8527)) (q (w 0xa5e35287ac852b 0x132412c42a19032 0xdde268873e863b 0x18d419c849b040d) (w 0x17602e8838840f 0xde6134808d056d 0x2221ccc6b70b05 0xee4312408980e6))) (q (q (w 0x145c27380d6873f 0xf9c10a43cf8992 0xf8e1d4853e87b3 0x9cc20385d50731) (w 0x4741c34399838a 0x101e024831e87ef 0x209c19c81951105 0x112628b8272888f)) (q (w 0x345c1158c550322 0x2032229c3f50672 0x31ec68b845301b2 0x111c1fa85c70b9e) (w 0x22b441385f70006 0x111e2d887f11146 0x134c2fc83730389 0x1b6428d8beb09b2)))) (q (q (q (w 0x18d440d82970ca6 0x31643058c54852f 0x122c3d4446980ae 0x852239c00d05aa) (w 0x17ac3b04345868a 0xd1424584730d4e 0x205c1fa85c708d2 0x18d42fb8003052e)) (q (w 0x111c2d887f1103e 0xa745974297870e 0xa24166806b016e 0xc1f6857101ba) (w 0x1dac28b85f701a2 0x346443d8293059e 0x85469983431912 0x140038d4b0ca6))) (q (q (w 0xa52002c33900ae 0xe1c22380050242 0x2fc23c4005852e 0x171c2e78469147a) (w 0xa5c002805307ea 0x161c387f1088e 0x1734217821f0725 0x2b4136890f07d2)) (q (w 0x8ac62a892f019a 0xc3410a80971a2e 0x1fc416782ed0e96 0x1ffc63089b90672) (w 0x21d40c48003014a 0x22441c388890bee 0x206463d80051032 0x114c4a4406b800a))))))))) (q (q (q (q (q (q (q (q (w 0xfd42e385cf18f6 0x22242fb800300d6 0x1fc41c380051032 0x136421d822c800b) (w 0x165c31a8b2709a6 0x209c411881f094a 0xe1a035c81b0f4e 0x2c9c43f40a58ef6)) (q (w 0x1ff205fc55310f6 0x48443b887f03f2 0x2fc26482150ca6 0x2fe05286350672) (w 0x14e4069800d11c1 0x1ac05f80cd870e 0x90c00285b10fe2 0x2441c34005800a))) (q (q (w 0xa05fc00500d7 0xe1c068c7c702ea 0x37651e8b8681a7 0xfdc05f80d3070e) (w 0x1600281df000a 0x12a05fc50d01e1 0x184c0a7803f00de 0x112c68b822b149e)) (q (w 0x14d4055403f8146 0x186c02485048097 0x11c3d1827502fa 0x50c2e787330472) (w 0x42468b822b0c26 0xba401f804b1106 0xce445185b105c6 0xe5440680a30896)))) (q (q (q (w 0x209c63d80030eae 0xe1c45685f7000a 0x14342248a70807f 0x8ac30985cf0bbe) (w 0xfc09f87790626 0x218441383390896 0x13d4527403f800a 0x18d437481c10456)) (q (w 0x1d6c53c8bd2808f 0x86c29884eb1222 0x338c06b8ab10b9a 0x205a055c44b07ea) (w 0x1fc416780ab139e 0xa04409813f0ec2 0xc023813f0752 0xe1c002881f0bee))) (q (q (w 0x57c3104047807e 0x102c0f786c102ba 0x17e468b827504f2 0x11c19c86350b62) (w 0xd0c01f82eb05ca 0x1ac01fc03f008e 0x1ae2258206808f 0x1401f804707ee)) (q (w 0x11e3298214807f 0x175c2ec816906a2 0x1f0c23086d905d6 0x208c5938597045a) (w 0x206c3d3881f094a 0x5241a440ab8c6a 0xd742f7874f1a2e 0x2dc405181ff11c2))))) (q (q (q (q (w 0x231405282db05da 0x2ac1c383431526 0x16002803f014a 0x85201fc7fb070d) (w 0x28fc3fa83b30df2 0x24042af81b317c6 0x15f41fa876308b2 0x3cc15a80f714e6)) (q (w 0x25dc3fd880f1056 0x5f2052c005070e 0x15bc116804905be 0xf2c1b940ab863e) (w 0x2aa069c1c503ba 0xcec19e86210b0a 0x194c3fa826916ce 0x203c4198d33042a))) (q (q (w 0x20dc2fb85f30c6a 0x11a417a87f48157 0xfd42e685c7037e 0x1fc405280ab105e) (w 0x25dc3fd883f101e 0x20dc1c385f70006 0x12c3b140a5800a 0x203c15a80f718d6)) (q (w 0x187c22f80468157 0x11e002883f0c6a 0x1d9c05e84030a99 0x145c1e184d704ca) (w 0x4fc538847b0e82 0xb7410e87630982 0x161422586351056 0x17cc41f880f008e)))) (q (q (q (w 0x20c405588370bde 0xe1c3fd8977014a 0xa0c3fa4047800a 0x20c441f880f008e) (w 0x1192023c005014a 0xfd402585cd0752 0x2ac023882f18d6 0x1fec4bb80a51062)) (q (w 0x1fc4002880f070e 0x11e2678888800b 0x7c2052c1f107b1 0xf3c1f340ab800a) (w 0x4fc22583768243 0x57662a80028287 0x112c61280af042d 0x15ec2bc8274815f))) (q (q (w 0x8540a182a082bf 0x5b436c826b03e2 0x141c38827094a 0x7c409082148287) (w 0x31ac02583e282d3 0x50c40b81691032 0x129408e816d0fe6 0x50e1c38005104e)) (q (w 0x78c1ff86c104e5 0x1d9c16b82d11a2e 0x203463d8b1b0532 0x220c448811f02da) (w 0x50c19c80050fa2 0x82208fc5b10bf2 0x252463d41758bee 0x5ec06880dc82fb)))))) (q (q (q (q (q (w 0x13243d6829481bb 0x1408f816d02fa 0x2ae05582150286 0x34408fc53f170d) (w 0xe1c055809102f6 0x1cca055c1430672 0x5243bc88f50086 0x4240f98757027e)) (q (w 0x5d419c8883101a 0x32ac296863a81a3 0xb6c09f8a710ebe 0x31ec22580ed0aee) (w 0x13c06881f1052a 0x50c00285b102da 0x345a068c0ab070e 0x2bdc3d1815f04de))) (q (q (w 0xbac16d82e5010e 0x1c40398c7b13ca 0x24417f80af0212 0xce400280ab01a2) (w 0xe1c0a181750006 0x5b451e8b7080e3 0x1c43bd80878286 0x1c42038c005070e)) (q (w 0x29cc2be824900e6 0x7b2055c00d10c2 0x228c0ad87791b26 0x34607988610fa2) (w 0x78c13986b70391 0x6fc2e58d170b9e 0xa043d182d705a2 0x203406882150196)))) (q (q (q (w 0xc05580f302da 0x24444885f707ea 0xce445187d1115a 0x31ec090894881a3) (w 0x3440b681f1042a 0x141c3814300e2 0x50c1c380d101ba 0x293a068c00500e2)) (q (w 0x12ec0f88c2d18d2 0x1c40a183f518d6 0x47a038c0d1000a 0x14038809102da) (w 0x1c60a18339070e 0x1c43bd8005010d 0x146c0524071870e 0x1d02052c82f010f))) (q (q (w 0x29c43218541027e 0x122435783b3074e 0x1d02068c44b03b2 0x130428687b10106) (w 0xfa4281851714e2 0x5b410a87f501a2 0x20c402783f303e2 0x20dc41f882b014a)) (q (w 0x1403882b5105e 0x4ea052c071007e 0x1c440780a512ee 0xd40f8830e814b) (w 0x346018882b07ea 0x239410a80c10c4d 0x110c22b83a3188e 0x338c1d980d10a86))))) (q (q (q (q (w 0x20ac00683f5145a 0x29403880050062 0x338c06889348183 0x1c400280c10062) (w 0x25dc1c34005814a 0x9ca002c071000a 0x702018c503181a 0x1dc2038c2d7047e)) (q (w 0xe9436640a58a56 0x116c1e2801d080a 0x99c25681eb03ba 0x18e40ee40c18956) (w 0x67406040d18956 0x9a40658ad506d2 0x33ac09e876c8183 0x47e2a8845481bb))) (q (q (w 0x50e4418bf90e91 0x56e18f820d0575 0x57e3ff812d0ff9 0xa420bec1451185) (w 0x5c445419d849e 0x10bc5e38bba802f 0x188424184628367 0x69410a41e38c4a)) (q (w 0x1164377851705aa 0xfd453980730a26 0x26ac46d800d0afa 0xa44288889100a) (w 0x15f20f5c0f307f2 0x25cc1d6807d0112 0x4240f583870bde 0xe4203ec3f901e6)))) (q (q (q (w 0x2261fa87f104d2 0x22411d81690ef5 0x712044c02916e2 0x1474148824d11ba) (w 0x1d3c25e813d0ee2 0x192c3bd82870bde 0x1dd20b4c02916e2 0x6fc09e85cd039e)) (q (w 0x5a43a98269063e 0x12f4325877b050e 0xa45b887f1075a 0x100420386f682d3) (w 0x189418a81b70aea 0x33fc22f84c3098e 0x16c41348169042a 0x2241d6802916e2))) (q (q (w 0xe1c1fc807d097a 0x8ec043877a82d3 0x12f404483ad02d2 0xe241fc807d070e) (w 0xec401a896c80fb 0xd63e98d47145a 0x1f04449801b12a9 0x4f43a781050186)) (q (w 0x279200dc0f70442 0x3484039895f06b6 0x2b540608119059e 0x30c134824f040a) (w 0x6c32d813d0e9e 0x88417f813d001a 0x3dc08483870be6 0x93c148807d002e))))))) (q (q (q (q (q (q (w 0x2e1c1c3401b80fa 0x6e014801b010f 0x8ec02d8b9d0075 0xa41c385f303e2) (w 0x6c03e824f002e 0x113c037843c8037 0x5c00d847c80b7 0x144c24884f2802f)) (q (w 0x13ec1fa8a73094e 0xa45b98a6d0037 0x1fc4079807d049e 0x132c27380c480df) (w 0x192c4af82151b1e 0x4f43a481430ad6 0x4240a0824f1186 0x1be00b807d00de))) (q (q (w 0x2aa044c0830b31 0x2243a440ab8242 0x230c46d8883027a 0x8ec0f882150156) (w 0x3cc084838700de 0x67403e406f802e 0x3514373408980de 0x1de421983808183)) (q (w 0x130c26381c5017a 0x1c440688517021a 0x48426d87330322 0x16c1fa80970156) (w 0x93c2d885f90052 0x2ae0f882150476 0x184c30a80c103b1 0x12b405ec4310766)))) (q (q (q (w 0x30610a8ced07f6 0x11d439980ff0ef1 0x4f4649811f07ce 0x2ac02d82050182) (w 0x8ec0f882150196 0x93c00b806f0112 0x1b9a037c02900fa 0xfd401c408988ca)) (q (w 0x4f439e8a3501e6 0xa447580f70ebe 0x1d7a055c06f002e 0x302408881bf1b1a) (w 0x30601484fb0916 0x1241b9861b063d 0x10e4219845d0dee 0x146c2a481b70ece))) (q (q (w 0x3043fe805b0e3e 0x1f412785b10bf2 0x2ac0378801002e 0x257a060c0290fe2) (w 0x30242b581bf08a2 0x30410a815f094e 0x50403e824f0fe2 0x2ac014806f002e)) (q (w 0x12dc09e85d28157 0x2f416940c18052 0x28044a380c1095a 0x1bc055823b03e2) (w 0x1be03e8029049e 0xc2fb858111b5 0x2f63f880ab870e 0x17dc3a7813d0d45))))) (q (q (q (q (w 0xc0618269070e 0x56c1c340c180de 0x5c13480bd0182 0x69205ec06f0006) (w 0x29cc28984590a2e 0x2f40f840c187ea 0x48411d88ac818b 0x8ec69988ac81a3)) (q (w 0x31410a80d110f6 0x5c05e83870bee 0x201200bc06f0006 0x5c00180bd86c2) (w 0x6a00bc02900de 0x2dcc014884b049e 0x3cc0c480ab0fe2 0x1f400b81df0fe2))) (q (q (w 0xa40ce87fe8037 0x9c400d807d002e 0x77a00dc0171112 0x233c539406f802e) (w 0x7c43a58891042a 0x1db4037813d0476 0x5c07980f70312 0x71c3b640ab8036)) (q (w 0x92428b8a73021a 0xfd426d892f0322 0x7c404b82050bf2 0x1d2c04187b0818b) (w 0x2244091813d01ba 0x1db2041c0290ffe 0x31443a808301fe 0x7c402d82150e52)))) (q (q (q (w 0x81412783870476 0x2ac00b88890052 0x9c400d806f00fa 0xfdc00bc0171112) (w 0x1be00b839a8037 0x1a9409087ad102d 0x8ec0f88827042a 0x1f600d80171032)) (q (w 0x18d44af856b104d 0x20e1398265066a 0x171c26d85cf0d4e 0x20a055c24f07ea) (w 0x71421886130b9e 0x206405588170a36 0x93c00d807d0fe2 0x17dc001813100de))) (q (q (w 0xa400b881f070e 0xa43f9847f002f 0x1be0a580168037 0xfd42e38b0f16a9) (w 0xafc25984a680fb 0xa41fa817900fa 0xe1a03ec7f1002e 0x291c3bd408396e2)) (q (w 0x5f400b40ab870e 0x1e432580aa818b 0xe6c0378269002e 0x12141e386f680f3) (w 0xc7c19484010092 0x117c18a81b70df2 0x5f41c383ad19fe 0x5c1348079042a)))))) (q (q (q (q (q (w 0x20c03e839b0b62 0x52c25b40498052 0x1d4a03cc0170052 0x1bd203ec5ef0152) (w 0x69c0c581590d9e 0x3a4101801d07aa 0x1c6425082e10c86 0xe1c3bd807d0e9e)) (q (w 0x1e40378083042a 0xa410281f10476 0x1d2024c3890092 0x13ac0a683db0372) (w 0x31ac6718ab101ae 0x5e4037c44b001a 0x209a03cc049002e 0x143c32585cf01ce))) (q (q (w 0x33c0a285171956 0x1f600b83850896 0x209c28b80c714e1 0x117c0628b0d06da) (w 0x52c39f807d042a 0x12400b8029171a 0x1e440b801b0fe2 0xcfc0448a4e8037)) (q (w 0xe1c2fb8003049e 0x3140a288050ebe 0x6c0148079011a 0x1f600b80490296) (w 0x834041c95f0005 0xc7c15d8335059e 0x22613489d106f2 0xa40a282dd0ebd)))) (q (q (q (w 0x1f41c380890ffa 0x31401480170296 0x6e02480790036 0x209c63985950719) (w 0x93c0f8823b149e 0x1cfc1c385f70006 0x5c014881f0fe6 0x351461684ba80fb)) (q (w 0x10f469486e700e6 0x112c014824f149e 0x1c343724089802e 0x14b43b3408d94e2) (w 0x1dc404685171956 0x22400185f710f6 0x1f41c381f1028a 0x5c225801b0296))) (q (q (w 0x6d200dc04900f2 0x1261ce800b0022 0x1b9a03cc01b07f1 0x3bc527843d043e) (w 0x112c00d8029049e 0x1e400d8497002e 0x6e26980d2802f 0x1e6400b827f070d)) (q (w 0x5c3c74079802e 0x2260c1879c80fb 0x1e7450181570c39 0x192c1ef408d8e6e) (w 0x257c1ac825d0862 0x93c09e808d0ad6 0x17dc001814100f2 0x23600b83870f2a))))) (q (q (q (q (w 0x3cc1fa8b731435 0x9a46898b670f1a 0x285a054c759067e 0x1e741858a2509be) (w 0x1d640a8833f0152 0x1e0c13487f1011a 0x1e4001824f00b6 0x5c1c387950bee)) (q (w 0x434485408d8052 0xd61fa80350072 0xc01a87ad0f19 0x132400b87950bee) (w 0x13f43ac4035842a 0x8ec10a879d006a 0x1e404681f1009e 0xe1a01ac017070e))) (q (q (w 0xd401cc01701aa 0x17dc021403580fa 0x1d74292833f003e 0x1e340a2890d0eb2) (w 0x1e401a855100de 0x5c3ca87830b62 0x17e401a81b10072 0x169420e401f80f2)) (q (w 0x112c23b85630ace 0xe60e98002806b 0xa021c1930005 0x63c001404f80e6) (w 0x1ce102807480df 0xa03ac2230005 0x92c0014079844e 0x236127800280fb)))) (q (q (q (w 0x2312054c1d10005 0x87c00140ab840a 0x31e10d8002818b 0xa068ca550005) (w 0x32e400140d39776 0x376662800281af 0xa073c5450005 0x283c00140e989b6)) (q (w 0x3de67c800281df 0xa07fc46f0005 0x26ec0014105891e 0x4361d080028213) (w 0xa088c2050b01 0x29640014119920e 0x48e10289a8823f 0xa04bc0970005))) (q (q (w 0xed4001413193b6 0x5361028b968287 0xa0abc6e70005 0x2b0c001400f801e) (w 0x5a62b5800282b7 0xa0bcc2550005 0x754001417d8f7e 0x62e24380028313)) (q (w 0xa0c7c5f10005 0x15cc00141918ada 0x1a610280688327 0xa0cec2cb0005) (w 0x26400141a589f2 0x69e1a580028133 0xa0d8c57f0005 0x9400141b58582)))))))) (q (q (q (q (q (q (q (w 0x6de2068002804b 0xa02ac0550005 0x4a400141b9887a 0x71e21f80028253) (w 0xa0e7c1e70005 0x90400141d185ee 0x5860b0800283a7 0x14a093c1270005)) (q (w 0x3d40014053840a 0x28e051800281eb 0xa0a0c1410005 0x16c00141d585ce) (w 0xe0d9800280b7 0xa400b801f0f01 0x7e0f8878a802f 0x207a01fc017007d))) (q (q (w 0x28f43c141b386c2 0x76600b80050f0a 0x76400b80050f39 0x2bda0f3c23b03b3) (w 0x1a320f5c3ad04d2 0x7ac66041ed8196 0xfc3f880cd070e 0x184a01fc1e70736)) (q (w 0x177c22083f1021a 0x43632581d8819b 0x182c0e280e90d4d 0x31c34441eb8862) (w 0x2ac4671849917a6 0x30242e381eb028e 0x7ae0ec803f07ea 0x7be21882c50911)))) (q (q (q (w 0x3ec02f82a90271 0x2dc2d281d103c2 0x10c40a38c4b03de 0x7ec1b680f3038a) (w 0x146c22f84c11b7a 0x3740f588170256 0xfc06687f11032 0x207c2fb809703b2)) (q (w 0xab405880cb070e 0x126202fc783021a 0x13ca04bc3a70b22 0x1fc404b83b10252) (w 0x764066805f04d2 0x25e01f8049021a 0x2de418812d105d 0x3ac30980c70859))) (q (q (w 0x9cc0e285cf0862 0x9d40db8bbc81bb 0x32bc0df81e90b92 0x2f0406e81c90d6e) (w 0x1dac3a480b909e2 0x1fc43db887710ea 0x26941d38049019a 0xb3c1ca833904d2)) (q (w 0x32c52582d105ae 0x2dc57b82ad0162 0x2e615680b104d2 0x137c06ec77f0b99) (w 0x33743c6833908be 0x1fc405c87850f1e 0x2e615680b104d2 0x8ac68b80b70f09))))) (q (q (q (q (w 0x12404b80b909e6 0xfc066805f002e 0xab408680b103b2 0x14c1048836812f) (w 0x5c02f80970bee 0x3a2029c7f1070e 0x8ea02fc5c70c16 0x16a029c1d900a6)) (q (w 0xb1c17e405b84a2 0x112c1c281470ac6 0xbf416c82c2812f 0x230c09f85690e7e) (w 0x1e0c40b845f06da 0x2c428b8017101e 0x20ba05bc2ad0c96 0xbf205cc7850c6e))) (q (q (w 0xce4222856918d2 0x192c05880b70172 0x14245388517055a 0x1fc404b8385019a) (w 0x5c0ec803f00a6 0x20da01fc1d90476 0x6cc1c385f702ea 0xfc3f88111002e)) (q (w 0x345a01fc1d90476 0xfd421b405381b2 0x2e601f83f8816f 0x10206cc22910a9) (w 0x242020c83f0c6a 0x47400b8977147a 0x31ec4bb40e9807e 0x3ee01f811d002e)))) (q (q (q (w 0x14e3e3889700a5 0x43613485b90631 0x78c0e483990959 0x564000801d032a) (w 0x1ac435b86c50df6 0x7611c8d168003 0x613482b10001 0xaec06481011569)) (q (w 0x43400e86b10002 0x17cc3e088930e56 0x9a419c87c700a6 0x3ec06a82d705a2) (w 0x25dc3e3811d00b6 0xab400b838702f6 0x352000c03f0172 0x3a401a82ff15ee))) (q (q (w 0x9a400b897701b2 0x401f8387023a 0x2a0429740018172 0x40f3401d8a86) (w 0xfe1a0838e8003 0x1fca029c2310a21 0x2e60008b710276 0x193400b80050395)) (q (w 0x359c2c640b98172 0x1e0432580048193 0xc3a06cc001002e 0x1fc41fa8ce300be) (w 0x1e0406c821502be 0x17e00087f30172 0xb3c24c86070cd9 0x13cc63d83a7176e)))))) (q (q (q (q (q (w 0xfd460485c7018e 0x17c0ca87fd0c96 0x1e0400280cd0672 0x1fd43f987f90172) (w 0x12a43f887ff002e 0x1e04002823b0002 0xf0202fc001002e 0x32ac31d864b07d2)) (q (w 0x159c3f980970ffa 0x1fe4284844b0ebe 0x5c3c08005019a 0x402f81370172) (w 0x5c3c080050efa 0x4043405f8002 0x31a40ae405f80be 0x1e143ce805f00ae))) (q (q (w 0x25e00b80050f06 0x1e0c04b806b0f1d 0x5c002879d0f0a 0x193402f406b8172) (w 0x17e02f816d00d6 0x17c035c3610f29 0x2f2002c017000a 0x14326805f0002)) (q (w 0x69a002c3170003 0x59a00bc0010fe2 0xc1818171009e 0x401c809907ea) (w 0xfd40b887f102da 0xf9c45940038002 0x29441f48517185e 0x17e0008125013e)))) (q (q (q (w 0x204bc00307f1 0x5dc00040b984ee 0x3661a78000819b 0x2074c3550001) (w 0xe400040fb83ae 0x4060cf80008073 0x2086c1170001 0x44c0004111822a)) (q (w 0x45619380008227 0x208bc3530001 0xcac000410b8216 0x4a61978000823b) (w 0x2095c3310001 0xccc000412d865a 0x16602c8000826f 0x2054c0a90001))) (q (q (w 0xc84000413b84fa 0x576192800082b3 0x20afc0051255 0xc0c00041679596) (w 0x5d6528800082e3 0x2042c0850001 0x35c00041779656 0x6561ab800081af)) (q (w 0x2030c0610001 0x31dc000419f93e2 0x72620f80008367 0x207fc0ff0001) (w 0x140224125824a 0x72e0fa8000808b 0x2082c1050001 0x355c00041d19aa6))))) (q (q (q (q (w 0x766333800083af 0x208fc11f0001 0x4c400041238246 0x78620d80008263) (w 0x20a1c1430001 0xf4c00041e398b6 0x7a62aa800083cf 0x20adc15b0001)) (q (w 0x5e400041eb8926 0x7be59e800082f3 0x20bec17d0001 0x38c000418b8316) (w 0x7ce1de800081c7 0x20fac4cd0001 0x644000418f831e 0x64e0c980008323))) (q (q (w 0x20fcc4110001 0x109c00041fb99ea 0x3f607e800083ff 0x20d5c1ab0001) (w 0x2640004205872e 0x69e0d380008133 0x20d8c1b10001 0x94000410f821e)) (q (w 0x81e24a8000804b 0x202ac0550001 0x71c000420996ba 0x73e0e78000838f) (w 0x20b0c1610001 0x68c000420d936e 0x16002808a8347 0x3a000c1d50001)))) (q (q (q (w 0x186030800f81a2 0x71c080824903fd 0x346329810e8117 0x129c0a8850101ed) (w 0x7bc07f81d30e26 0x3de09681cf011a 0x2e1c4bb853f0121 0x25c0e380f7070e)) (q (w 0x3de09683350072 0x119c21684b50a21 0x1f40ce4151877e 0xec40a884a6833b) (w 0x13c53083d707de 0xe40ef809701ee 0x74e046824481ef 0x244110840f12ed))) (q (q (w 0x73c0ce81d3070e 0x58c0ef81d3812e 0xe408980a90222 0x2a041d840f781ee) (w 0x756027854314c2 0x7fc124823102c6 0x3dc0f880a9012e 0x6620ffc0390e2a)) (q (w 0x7540048231031a 0x58c0c6c1f1033a 0x73c07b81ff0222 0xe438a80a9012e) (w 0x109421081b881ef 0x22b20ccc3e1097e 0x145c0ee84c900be 0x77c058809f02ea))))))) (q (q (q (w 0x4940ba81a50332 0x71c5f8809f0172 0x56405481bf012e 0xec202fc03901ee) (w 0x5461eb83ef02a2 0x244c01d8c2f1165 0x188c2ae88f68077 0x29c0e0824701e2)) (q (w 0x10b411583b30046 0xec21880ef0c2e 0x2c40278039037e 0x24416d84ee8077) (w 0x544058803b170e 0x5cc2d7829f032a 0x424131804107d2 0x70c0ac8a6113be))) (w 0xf5c1f78039000e 0x3dc08a805f009e 0x3c097039e 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1058452027116593198),(1,15772377134),(2,20106601917395090494755535584776912921),(3,5030592245039060895852767891693614),(4,98967590600839),(6,1794187),(7,810742502336348206),(9,98967590600851),(11,131957166858286),(13,299616552488378959825187078233),(14,75264524655616917820309698),(15,7651115038),(18,129202750808110),(19,132503030833198),(20,1581239),(24,8670735377163784519706),(26,9187564044875514732738),(27,1966127),(28,15771983918),(31,2271889873848535090622518217998370),(33,100616522227758),(34,90069032322394041551781926),(35,56081535696920),(36,1925315),(37,1058469622188318854),(39,9597673518),(41,990912328840200306),(42,136350851334190),(43,100614307520609),(44,11611234350),(45,132503366148142),(46,128655745876015),(48,810741401750978606),(51,8855495607955443761286),(52,114362497982511),(53,385054),(55,92919940833326),(56,62126769496105),(57,648596970684858415),(58,96768433111086),(60,96768164479022),(62,132503030800430),(63,65288783350142316842197135),(64,131951261270128),(65,1085473625686343726),(66,93468824330354),(67,15704965174),(68,16643899422),(69,4584366846801696243785426157846574),(70,132504104607790),(72,136355146301551),(73,4381532852081048213366829793575056),(74,129207314342035),(75,16107921454),(76,12214951982),(77,74961665777190732219211823),(80,68010158000122907034435726),(81,1058469619772219438),(82,85768752865373),(84,11476754478),(85,16107036719),(87,1117025214444347534),(88,14362787926),(89,66497856869814173953056908),(91,8670956120619963531379),(92,12148170899),(94,12214255663),(95,557134680053386916845965181064),(96,71032472269871423565520927),(98,94019452526638),(99,97318255845422),(100,8634058128872111685766),(102,12148170866),(103,8892344074404871372994),(104,1499271),(105,819748600200347694),(106,15704383518),(107,8892375575410121162798),(108,12953559221),(109,9150670556726954655944),(110,8670987621623938113618),(111,98968060395688),(112,963870386218524806),(113,1058452569422495790),(114,4243161012352741482521),(115,810744701494034478),(116,12685058205),(117,136905037275306),(118,1116998272919207993),(122,71028856307190067521503262),(123,614085967411994738263747551278),(125,15771984011),(126,129196978798638),(127,869298643743866926),(128,873796743262683250),(130,8080547699380926505006),(133,10537361555),(134,14698111115),(135,14362796167),(136,14698111123),(137,14698127515),(138,12013887643),(139,12953559197),(140,1085468126920122414),(142,12617924778),(143,7158183477944901484590),(144,1058466317076275287),(145,57128497300358411217584175),(146,120410080772243),(147,1085495067505139758),(148,12617859226),(149,103366039781530),(150,12617924762),(151,9150449851753615007760),(152,71032730654924184197578798),(155,11946770586),(157,12013690994),(160,129205569691694),(161,846769099258085422),(163,1121528812326428718),(166,7084346955458032042031),(171,1049438780548005934),(172,12685041835),(173,129204562903086),(174,12684976283),(175,86322065752154),(176,8670987648568080523310),(177,94018043199622),(178,873796743799586950),(179,16443154602),(180,9187347845152077348910),(181,873791246241448070),(182,1499250),(183,873797843311214726),(184,120410080436338),(187,120410617757835),(188,851277097871843374),(189,128657893744736),(190,129758144512046),(193,991342),(196,129207784005678),(197,1058452577677869102),(198,4888620329573656326392389317836846),(199,120408469757998),(200,9187347840203737907246),(201,8892154900677513232430),(203,100066833784966),(206,132502493650990),(207,12416622746),(209,12147990675),(210,1085466478256726062),(211,131957167767598),(212,9150670557277851451607),(213,106115020177522),(214,15235178610),(215,128107064934568),(216,129205569437742),(217,12416622762),(218,96768164421678),(219,8892398124745010528302),(224,4362534960),(225,819754100241612915),(226,6510313552),(227,873792345753042990),(228,100617327837352),(229,123158255869982),(230,596758736424455115553405272269),(231,132503366377518),(232,1008892638596743264),(233,5030617003839403764487115324006446),(235,103915124400158),(236,995407130696958108),(237,914293952382427162),(239,15705309280),(240,124805107114118),(241,864790096448290970),(243,100616723710066),(244,981883686357368988),(245,986388935117963421),(246,1121496366464622615),(247,106114818744474),(248,1761394),(249,136901815599274),(250,120960977658003),(251,98967926169768),(252,819748601005752435),(253,132506923581613),(254,66528238829624),(257,66527433523256),(258,8892384608999063642158),(259,8301854571868054609943),(260,12148097178),(262,873798945037435014),(263,216198623455920142),(264,1116946039740547101),(265,132504641216647),(268,247613398103517339262421909510),(272,128653330341916),(274,96768432914478),(278,66528238960696),(283,7382507567),(285,2039922),(286,35737819226129),(289,16107962464),(290,9150670556724806910120),(300,53332421574685),(303,14161436786),(304,16107700271),(306,7785513052),(313,7248511036),(314,7785513020),(317,132505983885488),(322,16710942806),(326,869298094323687600),(327,4362567728),(333,35737886392351),(338,132502560841774),(345,114905475416095),(347,30790016974870),(348,30790016876566),(349,30239925518358),(350,128658498601161),(353,11878801464),(356,74962403881174953736159346),(375,8043483044207406186556),(377,544999333096513592),(380,72846451646454874437771458),(381,925799),(383,128657491091546),(392,35737819283481),(397,121510196109427),(398,544988887333396509),(401,9003029042994028437618),(411,963874235381686358),(416,15089887047995372142626),(422,74962293200720957376315560),(432,843823),(433,66524816007216),(434,508942495175229478),(435,14026547292),(437,62126769537071),(438,50583642456090),(439,292764215503167505),(440,252231818252902422),(445,292764765259030545),(446,35738154827823),(447,53332421509149),(449,62128917282833),(451,110),(463,13060812776424472199218),(470,131956025974874),(471,1117015867520761943),(472,116561924391106),(476,194620672491619),(484,851280397144834163),(486,8892384605702140387536),(491,986399382088925326),(494,70727916376605588380672065),(498,819734300173066256),(501,4464503914743111925791),(508,1966314),(510,1053962173263995018),(516,53332220059677),(523,111611974123661),(524,50583642456138),(526,1085496168627806416),(532,9150666030035836985374),(538,35738154819601),(550,8892267489015641309240),(565,9150670556725410922668),(566,132506990280849),(568,15905554492),(580,117661704470728),(591,129207784620171),(595,136353804632179),(598,48384350666774),(599,47834259308566),(603,117659959230487),(604,123709286916290),(605,132506252296390),(610,70730314890238766813348034),(616,8892267458776789426201),(618,901217),(625,977399330331181209),(626,63778922963035),(629,1013431426891710658),(630,1121525514932789442),(632,1121515617918664857),(633,9187564032779477336240),(635,1916975),(637,129207314866330),(646,1013429226861772953),(657,74961665921322416996098102),(659,1058466322378703002),(665,4464575984431777832985),(667,986403230916870298),(670,1013431426891784386),(671,66524816048183),(673,132505379938498),(675,4169432588351288385583),(681,63778184716348),(684,98967590625448),(685,103908211294239),(688,130307833036989),(690,1013430327245988043),(695,53332421459994),(702,1058466321975689358),(708,129207314210897),(710,1053962172860842122),(711,247617327739620402358680616994),(717,1121502422705283248),(725,596757829398017483857330716848),(756,130307833176236),(757,544998783004975133),(785,1116998272918429726),(813,1008889886260535383),(827,3651259630811307626136686509613087),(842,963870382660976690),(855,119311374614730),(867,11031603344631304355874),(872,3318087),(881,3350841),(882,123709622501578),(887,80273610948710),(892,391858252256043039),(904,1116972981198831736),(905,1085496168627437740),(906,1917155),(908,963853891262005337),(914,252231818252902425),(924,292764215704543257),(951,3800281511003024515097),(958,2040035),(968,1053965465825337440),(969,7084252365018020306975),(975,9150670556727625777350),(978,819735405792378934),(982,6510305368),(985,12885803055),(988,864770300137930799),(995,15704383535),(1016,1859699),(1021,131954281144384),(1057,100062403944471),(1073,12885745711),(1080,1117025212699312237),(1118,78622665596944),(1119,391843957598109727),(1126,1117015863091576921),(1128,517963990765748250),(1135,134697892724786),(1137,8043645190834743615543),(1139,114362699333767),(1148,1499246),(1171,132505178177688),(1175,1008886590141939808),(1176,50033282244637),(1180,128657222656086),(1188,9150593972441799458873),(1194,8053899350),(1201,517964540790104090),(1211,128655746261056),(1214,981847947531182163),(1232,4058499894839288782862),(1244,123159933321309),(1253,542264285094298315371699388458),(1258,118211459793031),(1263,130307833036972),(1266,1053922586415644783),(1271,129207784136843),(1274,1085495067169652879),(1288,66528171671602),(1315,544965794837291033),(1319,132506722246832),(1336,132506252443864),(1339,5608057922228349820951),(1342,98967590600806),(1353,16108044399),(1366,1085496168627699915),(1375,1085497268139204777),(1386,252231819058208790),(1400,53332421525578),(1408,13960298631),(1409,123709756719309),(1423,1116992771199459367),(1424,8670987621624273657938),(1437,132506721845393),(1458,1468229559589068806),(1463,4381495706021261461097490666356870),(1464,131953610055734),(1475,128655075172406),(1478,132506923581645),(1484,7932973744041330139274),(1490,819754099772031030),(1498,981904030141407378),(1504,65289890366482862352572564),(1508,120411087610010),(1525,544999333096521784),(1534,1085490669525139472),(1540,129207784661162),(1553,1008906378531954727),(1558,128107467563142),(1559,517972787932512298),(1561,129207784546474),(1566,68010121106633110146613403),(1580,129207314808967),(1586,864790096045736000),(1590,981870491076845706),(1609,119857237205085),(1618,132506923409578),(1621,121510666248348),(1624,132506721984657),(1629,13557096529),(1649,129207314808974),(1654,1117015867252736089),(1656,136905372278929),(1657,8634085116382599127127),(1677,517963990832963606),(1680,1121528814071316649),(1689,66526963785815),(1692,544998782937825309),(1695,119857237680263),(1717,1080993118353195178),(1723,67707889642668919767105558),(1728,8892389113699277291697),(1737,1116978477548707933)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577808 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x222c3c8817b1395 0xe40df80070077 0x1e07b811504c6 0x1c080819d0285) (w 0x2a407b811502b2 0x3f44184007812e 0x108c09340419292 0x4c007851502ae)) (q (w 0x82409b809f034a 0x2e92009c1cf03f2 0x2341158c6506c6 0x74c0b7405f80fa) (w 0x44c0e7805500be 0x4c0828111021a 0xc0ef8097000e 0xe1c0c689e4813f))) (q (q (w 0x73c09b818f0222 0x97c0bb40a78e2a 0x894037816b00a2 0x4ec0d280df00ea) (w 0xc04f80a7019a 0x1e04b81cf000e 0x2e1a028c0e902a5 0x3c425b84d50576)) (q (w 0x4b4131829f0076 0x65c015802100a2 0x108c03c819102fe 0x18442ac85370cd6) (w 0x192c0e78d210c26 0x8ec00981bf00b6 0x33cc617865a8043 0x5ec4bb82210812)))) (q (q (q (w 0x3a415380f1070e 0xa7c07881548057 0xb4011802b025a 0x19b4306842d185a) (w 0xf5c0cf863f07d2 0x23403e80c703ee 0xeac5e489df0042 0x4c0df801d074e)) (q (w 0xc32580b1039e 0x25c003805b0476 0x16c0c88152803b 0xa3a010c19d009e) (w 0xe1c4bb8221068e 0x84011c22b011a 0x1c04b800302c6 0x740888113001a))) (q (q (w 0x1c0118104800f 0x25c001801d0226 0x64c3f88160800f 0x7601c815b03ce) (w 0x5bc01280430599 0x72408e835f0366 0x4340888105004e 0xe408c81eb003a)) (q (w 0x15c0bd401d8052 0x8606883870122 0x25c003801d0c9a 0x6d4017858c800f) (w 0x69c1fc401d809e 0xe41fc40238fe2 0x5940278060804b 0xae0428209026e))))) (q (q (q (q (w 0xb60118099004a 0x1fec017c2db01f9 0x22f201dc38716e2 0x20464983870706) (w 0x35ac027806703c2 0x1c0d58141001e 0x3c01d8054801f 0xb404c80250046)) (q (w 0x8ea007c24307f2 0x6c2007c00f0046 0x20ba016c08d13ea 0xee3fe802f805e) (w 0xb401d863509c9 0x17242e685cf036e 0xee01c80550fe2 0x430a8c930565))) (q (q (w 0xbc01c808d02ae 0x34cc058402f8ffa 0x15401d802f03e2 0xbe003800f0072) (w 0xee04681cb0315 0xec31180f50f09 0xe402a802f0f02 0xcd40f9402f801e)) (q (w 0x19b4319816704ea 0x3f416788e309e2 0xe407585cf105e 0x10e22f8af08077) (w 0x1df42e683e90076 0x117c590403b8072 0x192c058823b0ffa 0xb401d80390efa)))) (q (q (q (w 0x3ac2e680b1036e 0xbc11d877d0c96 0x1c0078039194a 0xcd44dc8470805b) (w 0x62c0ab80010c22 0x60208039011a 0x147c1e383b70431 0x12bc08181070a42)) (q (w 0x117c46884191aee 0x173405883e90196 0x411d877d0c96 0x222444287bb10ea) (w 0xe401687ff0f1e 0x2332000c007001e 0x3c2016c7510be6 0x11ac0e381bb015a))) (q (q (w 0xbe00e8713048a 0x68c01dc3bf13c9 0x1f406385590b1a 0x1c4a017cb99005e) (w 0xb0c020c1cf02ae 0x130426e802d005e 0xbcc5f582211272 0x146c4bb82db0bd6)) (q (w 0x24417f82050c6a 0x3c1c38099039e 0x404380070002 0x13240f88938805b) (w 0x1eb417f402f8122 0x40038387005e 0x3fc041402d805a 0xbe0468d2102d2)))))) (q (q (q (q (q (w 0x184c4ef8415035d 0x1460a381cf0e26 0x18617f851b06ce 0x24e407480b30075) (w 0x3cc07c845f0442 0x105c2b784190826 0x163421583e907fa 0xbfc28d8559018e)) (q (w 0x25dc16180608077 0x882030c1cf005e 0x2d4155837f02f2 0x2e421885430c7e) (w 0x74073805113ca 0xbfc04c81cf1a42 0x19b40b381f2803b 0xee04c803a80a3))) (q (q (w 0x4ac09c829f0349 0x105c1b6841301e6 0x2c4244845f07fa 0x14411085a50c96) (w 0xec1478335068e 0x8ac03e81c50862 0x130403082cf003a 0x25dc11d805b0132)) (q (w 0xbfc28d81cf005e 0xe1c06a82ff0f5a 0x1c000800f005a 0x152000c00103be) (w 0x3e01c80d100ae 0x194c06e845f10c9 0x62409881d11372 0x1fc401c800101a2)))) (q (q (q (w 0x4007800710ea 0x4010800102da 0x38a000c0010c9a 0x184c1fc400785b6) (w 0x17a41dd842d018e 0x40fa853d09d6 0x71c25380590006 0x3c00983f8801f)) (q (w 0x14f4288400f8006 0x15941df842d0142 0x3c02784a707ae 0x239c1d8400f8002) (w 0x14c402940138972 0x2c0c0278012803b 0xac38a81f10116 0x400e800d0006))) (q (q (w 0x55c527400f801e 0x8240d381a50027 0x763f8803902b6 0x277a010c00107f2) (w 0x35c3098c2d039a 0x1e7c02780c5018e 0x74010844b015e 0xb602c8001001e)) (q (w 0xbe1e4828d0385 0x25da01dc08d0081 0x3b40c180d50536 0x2ab453886af09d2) (w 0x1f4225834d083a 0xee01d80410456 0x7401680550042 0x16aa00ec00f0002))))) (q (q (q (q (w 0x41228a4f0b52 0x8406380ae8043 0x16401281f10043 0x7400780010072) (w 0x3c04c802a801f 0x13c4ea400f803a 0x31c13d80da803b 0xf3405783bb14e2)) (q (w 0x740e381110f3e 0x4012844b094e 0x159a012c00f0072 0x6dc30584a705f2) (w 0x5f4082850b034e 0xae3f880010b9a 0x2bc02f804f02dd 0x15408283f9039e))) (q (q (w 0xac088810d0002 0x12fa015c00f004a 0xc6c09a842518da 0x7417c81a901a6) (w 0x5c22581b7094e 0x1fc400085cd02fa 0xec1fc40178132 0x3c0008055002e)) (q (w 0x1fea00bc02b004a 0x1dc2003cb71000e 0x45c292877505f6 0xe1c1d680070062) (w 0x3c07983350072 0x1e01c80550006 0x5c00381ad0239 0xf2003c1a70072)))) (q (q (q (w 0x143405f8a711956 0xa9c69f8c6d029e 0x3340d9811d01d2 0x4c046805f00fa) (w 0x1c0e78ca500b6 0x401c800300aa 0x1e04c8017001e 0x6340e3401d87f2)) (q (w 0x8408a80590222 0x402c801d03e2 0x1c38a8017001e 0x2745da8a708043) (w 0x59c05382c90646 0x4c0f8805f019a 0x8402a801d039e 0x3c00080070e2a))) (q (q (w 0xc01a4007802e 0x3e0118001000e 0x69200bc64b000d 0xe40ad80130412) (w 0x131415e841c8027 0x1b943348aac803b 0x3c225801d14e2 0x5c0118001000e)) (q (w 0x76415181e8802f 0x29c429d849d0cda 0x13b40098c3d036e 0xe42e68c3302fa) (w 0x1c2258147002e 0x73c00787f10002 0x1e003823b0046 0x23c0d98cab16dd))))))) (q (q (q (q (q (q (w 0x31b408d81e90ace 0x112c09f850d0292 0x75c33b8336801f 0xa940a780e902be) (w 0x69c08c8653001e 0x834098811d0402 0x5f4619818900aa 0xc0b687f10c9a)) (q (w 0x1c00080a30052 0x23e400340038072 0x4e0018a93001f 0x2bc2b080c70c25) (w 0x83432981371606 0x1c068800d023e 0x1a00bc0010896 0x31c30a401d8ca6))) (q (q (w 0x2a400e80c9185a 0x112c3cf800701a2 0x72409b401d8002 0x4641a68615004e) (w 0x112c0038017003a 0x193400340178002 0xc0098017003b 0x42c1ee82fe802f)) (q (w 0x2bc02689e50222 0x3c048897701a2 0x5b401480170006 0x7400380010026) (w 0x44408686ee8003 0x1e01b80008007 0x3e0f286c70089 0x1132009c4f70001)))) (q (q (q (w 0x22243b8837f0862 0x95c43d814b027a 0x1dc419a8d38802f 0x2b5413181ef025a) (w 0x18d443d801714ee 0x52c2a98888803b 0xb841c5874f066a 0x21ec00e8021859e)) (q (w 0x1d3a00ec2570c6a 0x7401080170e4a 0x29f443d863504ae 0xe1c2fb84fb115a) (w 0x2f43f881fb0002 0x5e00384a70002 0x5c3ca85f70111 0xf4401f40178002))) (q (q (w 0xb6c29f822d03fa 0x29f431a819b003b 0x1f0444988ad106e 0x17e400083870bee) (w 0x5c00387f103f6 0x7200bc001017a 0x5c27b4021845e 0xd8400040178002)) (q (w 0x194678872a8047 0x10c4019807a804b 0x9e12b8615037a 0x13c41dc88df0cd9) (w 0x1ce41a0874f0e02 0xb3c01388370f72 0x66c44987c1056e 0x4012872b0b4e))))) (q (q (q (q (w 0x20dc18480268057 0x7b401582af0536 0x1cac2d3817f0416 0x4012838719e2) (w 0x22242958272804f 0x293c2e78771066a 0x95c55f81ef025a 0x83c0df812a8057)) (q (w 0x20dc3dc8233066a 0x7b415d82630056 0x94678872b004e 0x40118a7d0b4e) (w 0x5c5c681fb0b62 0x403587f1000e 0x4e00080bd0026 0x138c50884590125))) (q (q (w 0x129c523874f1732 0x98c09480fb115a 0x2d940724017825a 0x1c0436886e305e2) (w 0x25f468d839f0dfe 0xaec0c080b710f6 0x192c4aa86950196 0xd843ca80170cae)) (q (w 0x59412d8019171a 0x98c05c829f005e 0x4a4096819f01f6 0x1fc4000837501b2) (w 0x16c4009828b02e6 0x1bd45b24017800e 0x25f41a08d1b0df2 0x32c29387b910f6)))) (q (q (q (w 0x2ec32589551782 0x5cc0a684f3074e 0x20dc3ca88930f82 0x2e3427883050cae) (w 0x10b200cc7f10002 0x192c109806d1782 0xc1405c829f02ca 0x13c400c812d089e)) (q (w 0x6140c083110e9e 0x1fc40008b8d106e 0xfa4021401981f6 0x113c0a4842b1112) (w 0x1942be872b10f6 0x1d3c142820f00c6 0x822012c0010622 0x4c012855b0032))) (q (q (w 0x5c00388370f2a 0x960b981ae8033 0x11b401285c50411 0x1cac115844f1676) (w 0x4c00c80010466 0x6600b8837000e 0x4c00c81bf0411 0x4c1b188ac8027)) (q (w 0x18d40108017106e 0x1f0400385f90002 0x22b400b88371126 0x4e00083610026) (w 0x2f200bc0d90b35 0x427b80010026 0xfd46c08c588027 0x51444440198006)))))) (q (q (q (q (q (w 0x24c44b187710a36 0x5c00c887b12fa 0x3cc3f884a3094e 0xe2c1808926802f) (w 0x44c001801918b2 0x6c3d6401981b2 0x21c4132401b8a36 0x51422585171956)) (q (w 0x16c400d8889019e 0x21ec32588930bf2 0x255431a80190037 0x1e545c680170162) (w 0x5e01180130fe2 0x173c44480a504e5 0x2afc52783350266 0x95c18485a70716))) (q (q (w 0xc4938c588033 0xe2c00d83070226 0x6e00c88ad04ae 0x172460485cf05dd) (w 0x6c19a815d022e 0x6425388ad0c6a 0x2e340fd801314fa 0x41b087f1002e)) (q (w 0x258a00bc001006e 0x21ec3d684c70b1e 0x1e4c1a38113008e 0x1dc1b7823d086a) (w 0x224c3e080f30002 0x82c15c4019906e 0x8616c83110037 0x1bbc070808f00fd)))) (q (q (q (w 0x76c43d402580da 0xc140128ce30856 0x113c010874f09e2 0x2c442180190e56) (w 0x1fc45c6883713de 0x400980f30f66 0x60400e4021802e 0x84456863507d6)) (q (w 0x1f042fc80010162 0x8600b88371126 0x8b400e81a10381 0x192c456863505b6) (w 0x224c3e085f90042 0x72010c017106e 0x64395401d8c6a 0x22b43258cf10162))) (q (q (w 0x224c3e085f9003a 0x8453e819b106e 0x4c3f881fb002e 0x1e52009c00106c2) (w 0x5c000801310c6 0x6643188048027 0x98400b80010026 0xdaa009c0170002)) (q (w 0x8d40388365001e 0x484406400f85a2 0x4c27b40178ffe 0x6c14d40138002) (w 0x1612c80048037 0x364c38885890389 0x4a00ec00d0242 0x193400940218ca6))))) (q (q (q (q (w 0x49409181e2804b 0xfd400180950096 0x11a001c0290002 0x21ec4be893109a2) (w 0x1bbc444844b0006 0x127c4358057041a 0xa43f888ad106e 0x41c385f7004a)) (q (w 0x4c010810f000e 0xe00083870f8e 0xc003c06b0001 0x5b2009c23b0007) (w 0xc0f840218006 0x1fd43b78836804b 0x12da013c7410f0a 0x1e540c382b903e2))) (q (q (w 0x8ec076402b8f02 0x5b40018001004e 0x30c00d40278006 0xe1c2fb88050e9e) (w 0x4c01380ed0002 0x3b4015800302da 0xc0b680010026 0x2c7c0908c228037)) (q (w 0x304089801c804f 0x7600183f502e2 0xa405880010136 0x12015c0130036) (w 0x22b4444887b05c2 0x17dc3a788930f82 0x94676802b070e 0x427b80130002)))) (q (q (q (w 0x17140d58008800b 0x183c039825704a6 0x1a42168cb1149e 0x80c1d985950976) (w 0x7c40588001095a 0x2ac22580290006 0x22b438c82e1070e 0x81c00980010e9e)) (q (w 0xa4001800503e2 0x401184f70036 0x1e74299801e800b 0x400287370f2a) (w 0x405e80130006 0xdc2002c01b0052 0x228c3e888b7001e 0x16c40008121107e))) (q (q (w 0x252445f40098196 0x405580270012 0x151a004c0250162 0x20143d285971976) (w 0x1fd43ff880d1012 0x340b884290012 0x4c001800107ea 0xdec5fe8b008013)) (q (w 0x744188949125e 0xfd40b8800d0002 0x1c01280b10006 0x2c400b80130012) (w 0xc0b68013004a 0x260118888800f 0xeba006c023106d 0x1c01280b10046)))))))) (q (q (q (q (w 0x2c7a003c0210026 0x3e14d89a105b6 0x5e1f2812f06e1 0x19411985f7001d) (w 0x4fc0a480170f26 0x401280b10196 0x340038013000a 0x1d62006c0010032)) (q (w 0x141be8347027e 0x524000871b0466 0x343c28007000a 0x2003c00302da) (w 0x43e3823700ba 0x4f40024007800e 0x8443ac400d800e 0xa411d8522801f))) (q (q (w 0x4e001800703e2 0x8ec000801d09ed 0xa400181f10162 0x3c003800d0026) (w 0xc0f880b10476 0x24003800d0052 0x21ec18e87708003 0x2c40048023115a)) (q (w 0x1c014823b03e2 0x52c00680010006 0x2c000c005000e 0x1600880008007) (w 0x2003c0150001 0x27941c340018092 0x1c0008003000a 0x0)))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h61 h62 h79 h80 h95 h103 h115 h123 h125 h126 h128 h143
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u59 := (R u123 Z3018 123)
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
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2577808 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4042,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1120 82),(R u34 Z1910 34),(R Z2881 u184 184)⟩,⟨⟨(R u80 Z387 80),Z4130,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1280,(R u34 Z2119 34),(R (R u62 (R Z3198 u61 61) 62) u190 190)⟩,⟨Z630,Z1432,(R (R Z2299 u61 61) u173 173),Z3774⟩,⟨Z922,(R (R Z1631 u16 16) u160 160),(R u98 (R u82 Z2586 82) 98),(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4060,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1176 u95 95),(R u103 Z1985 103),(R (R (R Z2934 u59 59) u61 61) u185 185)⟩,⟨⟨Z455,Z4148,Z455,Z455⟩,(R u82 Z1323 82),Z2166,(R u63 Z3269 63)⟩,⟨(R Z670 u79 79),Z1478,(R u62 Z2337 62),Z3902⟩,⟨(R u18 Z983 18),(R u98 Z1730 98),Z2670,Z3982⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4081,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1202,(R u103 Z2040 103),(R Z3012 u126 126)⟩,⟨Z512,Z1375,Z2223,Z3489⟩,⟨(R u80 Z817 80),(R u62 Z1513 62),(R Z2380 u126 126),Z3925⟩,⟨Z1027,(R Z1796 u115 115),(R (R Z2726 u61 61) u181 181),(R Z4005 u115 115)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4100,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1234,Z2077,(R (R Z3094 u59 59) u188 188)⟩,⟨(R Z564 u79 79),Z1404,Z2250,Z3586⟩,⟨(R u82 (R u65 Z859 65) 82),(R u63 Z1557 63),(R u80 Z2474 80),Z3945⟩,⟨Z1075,(R u98 Z1837 98),Z2783,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4046,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1133,(R u34 Z1918 34),Z2898⟩,⟨⟨(R u1 Z411 1),(R Z4135 u115 115),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1286,(R u34 Z2132 34),(R (R u62 (R Z3202 u61 61) 62) u190 190)⟩,⟨Z634,Z1438,Z2309,Z3816⟩,⟨Z937,(R u80 Z1649 80),Z2604,(R Z3968 u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4065,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1181 u95 95) u119 119),(R (R u103 Z2006 103) u111 111),(R u123 Z2942 123)⟩,⟨⟨(R Z483 u2 2),(R Z4154 u115 115),(R Z483 u2 2),(R Z483 u2 2)⟩,(R u82 Z1332 82),(R (R Z2191 u59 59) u171 171),(R u63 Z3273 63)⟩,⟨(R (R Z692 u16 16) u142 142),(R Z1494 u95 95),(R u62 Z2343 62),Z3909⟩,⟨(R u82 Z997 82),(R u98 Z1737 98),Z2692,Z3986⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4085,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1213,(R u103 Z2044 103),(R u127 (R u123 Z3045 123) 127)⟩,⟨Z529,(R u123 Z1383 123),Z2229,Z3496⟩,⟨(R u80 Z821 80),(R u62 Z1519 62),(R u63 Z2392 63),Z3930⟩,⟨Z1048,(R u34 Z1802 34),(R (R Z2748 u119 119) u125 125),Z4009⟩⟩,⟨⟨⟨(R u103 Z330 103),Z4117,(R u103 Z330 103),(R u103 Z330 103)⟩,Z1248,Z2093,(R u123 Z3105 123)⟩,⟨(R (R Z590 u16 16) u140 140),Z1411,Z2256,Z3632⟩,⟨(R u18 (R Z900 u2 2) 18),(R u63 Z1566 63),Z2488,Z3950⟩,⟨(R u18 Z1083 18),Z1852,(R Z2804 u126 126),(R Z4028 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4051,(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1151 u151 151),(R u98 Z1932 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4139,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1297 18),(R u98 Z2148 98),(R u63 Z3244 63)⟩,⟨Z653,Z1444,(R (R Z2325 u111 111) u125 125),Z3854⟩,⟨Z951,(R u34 (R u1 Z1666 1) 34),(R (R Z2619 u59 59) u179 179),(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z139,Z4070,Z139,Z139⟩,Z1188,Z2011,(R Z2963 u125 125)⟩,⟨⟨Z489,Z4159,Z489,Z489⟩,Z1349,Z2198,Z3323⟩,⟨(R (R Z697 u16 16) u142 142),(R Z1498 u125 125),Z2356,Z3915⟩,⟨(R u82 Z1007 82),(R u98 (R Z1745 u66 66) 98),Z2700,Z3992⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4092 u115 115),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1218,Z2051,(R u127 (R u123 Z3057 123) 127)⟩,⟨Z546,Z1395,Z2233,Z3517⟩,⟨(R u80 (R Z825 u79 79) 80),Z1528,Z2435,Z3935⟩,⟨Z1063,(R u34 Z1813 34),(R u62 Z2755 62),Z4013⟩⟩,⟨⟨⟨(R u103 Z342 103),Z4121,(R u103 Z342 103),(R u103 Z342 103)⟩,Z1260,Z2102,(R u62 Z3189 62)⟩,⟨Z615,Z1420,Z2265,Z3641⟩,⟨(R u82 Z906 82),(R u63 Z1572 63),(R Z2537 u115 115),(R Z3955 u115 115)⟩,⟨(R u18 Z1093 18),(R u103 Z1881 103),(R u63 Z2815 63),Z4032⟩⟩⟩,⟨⟨⟨⟨Z88,Z4056,Z88,Z88⟩,Z1156,(R u98 Z1942 98),Z2912⟩,⟨⟨(R u65 Z447 65),Z4144,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1306 18),(R u98 Z2157 98),(R u63 (R u62 Z3265 62) 63)⟩,⟨(R Z665 u79 79),(R (R Z1469 u61 61) u157 157),Z2331,Z3896⟩,⟨(R Z969 u115 115),(R u98 (R u65 Z1692 65) 98),Z2653,(R Z3977 u79 79)⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4074,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1196,Z2029,(R u62 Z2978 62)⟩,⟨⟨Z498,Z4165,Z498,Z498⟩,(R (R Z1366 u59 59) u155 155),(R u123 Z2210 123),Z3412⟩,⟨Z722,(R u62 Z1504 62),Z2364,Z3921⟩,⟨(R u82 Z1011 82),(R Z1769 u39 39),Z2713,Z3998⟩⟩,⟨⟨⟨Z249,Z4096,Z249,Z249⟩,Z1227,Z2064,Z3087⟩,⟨(R Z559 u79 79),Z1400,Z2240,Z3559⟩,⟨(R u18 (R u1 Z833 1) 18),Z1538,(R (R Z2458 u16 16) u176 176),(R Z3940 u79 79)⟩,⟨Z1070,(R u98 Z1827 98),(R u62 Z2768 62),Z4019⟩⟩,⟨⟨⟨(R (R Z377 u16 16) u136 136),Z4126,(R (R Z377 u16 16) u136 136),(R (R Z377 u16 16) u136 136)⟩,Z1268,Z2112,(R u62 Z3193 62)⟩,⟨Z622,Z1425,Z2269,Z3670⟩,⟨(R u82 Z912 82),Z1617,(R u34 (R u18 Z2560 18) 34),Z3959⟩,⟨(R u82 Z1107 82),(R u103 Z1894 103),Z2859,Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4043,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1121 82),(R u34 Z1911 34),(R Z2883 u184 184)⟩,⟨⟨(R u80 Z388 80),Z4131,(R u80 Z388 80),(R u80 Z388 80)⟩,Z1282,(R u34 Z2125 34),(R (R u62 (R Z3199 u61 61) 62) u190 190)⟩,⟨Z631,Z1433,(R (R Z2300 u61 61) u173 173),Z3794⟩,⟨Z926,Z1643,(R u98 (R u82 Z2587 82) 98),(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4061,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1177 u95 95) u119 119),(R u103 Z1988 103),(R (R (R Z2935 u59 59) u61 61) u185 185)⟩,⟨⟨Z459,Z4149,Z459,Z459⟩,(R u82 Z1325 82),Z2170,(R u63 Z3270 63)⟩,⟨Z671,Z1479,Z2338,Z3903⟩,⟨(R u18 Z984 18),(R u98 Z1731 98),Z2673,Z3983⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4082,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1210,(R u103 Z2041 103),(R Z3013 u126 126)⟩,⟨Z518,(R u123 Z1376 123),Z2224,Z3491⟩,⟨(R u80 Z818 80),Z1514,(R Z2381 u126 126),Z3926⟩,⟨Z1038,Z1799,Z2732,(R Z4006 u115 115)⟩⟩,⟨⟨⟨Z300,Z4114,Z300,Z300⟩,Z1235,Z2086,(R (R Z3096 u59 59) u188 188)⟩,⟨Z565,Z1406,Z2253,Z3587⟩,⟨(R u82 (R u65 Z862 65) 82),(R u63 Z1560 63),(R u80 Z2476 80),Z3946⟩,⟨(R u18 Z1077 18),(R u98 Z1839 98),Z2789,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4047,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1136,(R u34 Z1922 34),Z2901⟩,⟨⟨(R u1 Z414 1),Z4136,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1288,(R u34 Z2135 34),(R u63 Z3234 63)⟩,⟨Z650,Z1439,Z2311,Z3817⟩,⟨Z940,(R (R Z1654 u95 95) u128 128),Z2613,(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4066,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1182,(R (R (R u103 Z2008 103) u111 111) u119 119),(R u123 Z2952 123)⟩,⟨⟨(R Z484 u2 2),(R Z4155 u115 115),(R Z484 u2 2),(R Z484 u2 2)⟩,Z1337,(R (R Z2193 u59 59) u171 171),(R u63 Z3274 63)⟩,⟨(R (R Z693 u16 16) u142 142),(R (R Z1495 u95 95) u125 125),(R u62 Z2345 62),(R Z3912 u115 115)⟩,⟨(R u82 Z998 82),(R u98 Z1739 98),(R Z2695 u115 115),Z3988⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4086,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1215,(R u103 Z2045 103),(R u127 (R u123 Z3050 123) 127)⟩,⟨Z531,(R u123 Z1387 123),Z2230,Z3498⟩,⟨(R u80 Z822 80),(R u62 Z1520 62),(R u63 Z2394 63),Z3931⟩,⟨Z1051,(R u34 Z1810 34),(R (R Z2750 u119 119) u125 125),Z4010⟩⟩,⟨⟨⟨Z332,(R Z4118 u115 115),Z332,Z332⟩,Z1251,Z2096,(R u123 Z3106 123)⟩,⟨(R (R Z591 u16 16) u140 140),Z1412,Z2258,Z3635⟩,⟨(R u82 Z901 82),(R u63 Z1568 63),Z2499,Z3951⟩,⟨(R u18 Z1087 18),(R Z1874 u39 39),(R Z2805 u126 126),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4052,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1153 u151 151),(R u98 Z1936 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u65 Z441 65),(R Z4141 u115 115),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1299 18),(R u98 Z2151 98),(R u63 Z3245 63)⟩,⟨Z654,Z1445,(R (R Z2326 u111 111) u125 125),Z3866⟩,⟨Z960,(R u34 (R u1 Z1668 1) 34),(R (R Z2620 u59 59) u179 179),(R Z3974 u79 79)⟩⟩,⟨⟨⟨Z141,Z4071,Z141,Z141⟩,Z1190,Z2026,Z2965⟩,⟨⟨Z491,Z4160,Z491,Z491⟩,Z1355,(R u123 Z2199 123),Z3324⟩,⟨(R u80 Z700 80),(R (R Z1499 u95 95) u125 125),Z2357,Z3916⟩,⟨(R u82 Z1008 82),Z1746,Z2703,Z3995⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4093,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1223,Z2052,(R u127 (R u123 Z3063 123) 127)⟩,⟨Z547,Z1397,Z2235,Z3521⟩,⟨(R u80 (R Z827 u79 79) 80),Z1529,Z2436,Z3936⟩,⟨Z1064,(R u34 Z1814 34),(R u62 Z2761 62),Z4014⟩⟩,⟨⟨⟨(R u103 Z345 103),Z4122,(R u103 Z345 103),(R u103 Z345 103)⟩,Z1262,Z2103,(R u62 Z3190 62)⟩,⟨Z618,Z1421,Z2266,Z3649⟩,⟨(R u82 Z907 82),(R u63 Z1573 63),(R Z2538 u115 115),Z3956⟩,⟨(R u18 Z1094 18),Z1886,(R u63 Z2817 63),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4057,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1158,(R u98 Z1943 98),Z2922⟩,⟨⟨(R u65 Z449 65),Z4145,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1316 82),(R u98 Z2158 98),(R u63 (R u62 Z3266 62) 63)⟩,⟨(R Z666 u79 79),(R (R Z1470 u61 61) u157 157),(R u62 Z2332 62),(R Z3897 u79 79)⟩,⟨Z970,(R u98 (R u65 Z1694 65) 98),Z2655,(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4075,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1198,Z2030,Z2989⟩,⟨Z501,(R (R Z1367 u59 59) u155 155),(R u123 Z2212 123),Z3417⟩,⟨(R u80 Z814 80),(R u62 Z1507 62),Z2368,Z3922⟩,⟨(R u82 Z1012 82),(R u103 Z1777 103),(R (R Z2721 u61 61) u181 181),Z3999⟩⟩,⟨⟨⟨Z261,Z4097,Z261,Z261⟩,Z1228,Z2067,Z3091⟩,⟨(R Z560 u79 79),Z1401,Z2241,Z3561⟩,⟨(R u18 (R u1 Z836 1) 18),Z1540,(R (R Z2459 u16 16) u176 176),Z3942⟩,⟨Z1071,(R u98 Z1828 98),(R u62 Z2773 62),Z4020⟩⟩,⟨⟨⟨(R (R Z378 u16 16) u136 136),(R Z4127 u115 115),(R (R Z378 u16 16) u136 136),(R (R Z378 u16 16) u136 136)⟩,Z1271,Z2114,(R u62 Z3195 62)⟩,⟨Z625,Z1426,Z2273,Z3697⟩,⟨(R u82 Z914 82),(R Z1628 u160 160),(R u34 (R u18 Z2561 18) 34),(R Z3961 u79 79)⟩,⟨(R u82 Z1109 82),Z1898,Z2862,Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4044 u115 115),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1129,(R u34 Z1916 34),(R Z2884 u184 184)⟩,⟨⟨Z402,Z4133,Z402,Z402⟩,Z1283,(R u34 Z2128 34),(R (R u62 (R Z3200 u61 61) 62) u190 190)⟩,⟨Z632,Z1436,(R (R Z2302 u61 61) u173 173),Z3800⟩,⟨Z934,(R u80 Z1644 80),Z2595,(R Z3966 u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4062,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1179 u95 95) u119 119),(R u103 Z1997 103),(R (R (R Z2938 u59 59) u61 61) u185 185)⟩,⟨⟨Z460,Z4150,Z460,Z460⟩,(R u82 Z1328 82),Z2172,(R u63 Z3271 63)⟩,⟨Z690,Z1481,(R u62 Z2339 62),Z3907⟩,⟨(R u18 Z985 18),(R u98 Z1735 98),Z2690,Z3984⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4083,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1211,(R u103 Z2042 103),(R Z3016 u126 126)⟩,⟨Z519,(R u123 Z1377 123),Z2226,Z3493⟩,⟨(R u80 Z819 80),(R u62 Z1515 62),(R u63 Z2385 63),Z3927⟩,⟨Z1039,(R u34 Z1800 34),Z2736,Z4007⟩⟩,⟨⟨⟨Z308,Z4115,Z308,Z308⟩,Z1236,Z2088,(R u123 Z3099 123)⟩,⟨Z575,Z1407,Z2254,Z3603⟩,⟨(R u82 (R u65 Z864 65) 82),(R u63 Z1562 63),(R u80 Z2479 80),Z3947⟩,⟨(R u18 Z1081 18),(R u98 Z1841 98),Z2795,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4048,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1142,(R u34 Z1923 34),Z2904⟩,⟨⟨(R u1 Z426 1),Z4137,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1290 18),(R u34 Z2137 34),(R u63 Z3235 63)⟩,⟨Z651,Z1442,Z2320,Z3823⟩,⟨Z948,Z1659,(R (R Z2615 u59 59) u179 179),(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4068,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1185,(R (R (R u103 Z2009 103) u111 111) u119 119),(R u123 Z2953 123)⟩,⟨⟨Z486,(R Z4156 u115 115),Z486,Z486⟩,Z1341,(R (R Z2195 u59 59) u171 171),Z3317⟩,⟨(R (R Z694 u16 16) u142 142),(R (R Z1496 u95 95) u125 125),(R u62 Z2348 62),Z3913⟩,⟨(R u82 Z999 82),(R u98 Z1740 98),(R Z2696 u115 115),Z3990⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4090,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1216,(R u103 Z2046 103),(R u127 (R u123 Z3051 123) 127)⟩,⟨Z541,(R Z1388 u95 95),Z2231,Z3505⟩,⟨(R u80 Z823 80),Z1521,(R u63 Z2398 63),Z3933⟩,⟨Z1053,(R u34 Z1811 34),(R (R Z2752 u119 119) u125 125),Z4011⟩⟩,⟨⟨⟨(R u103 Z333 103),Z4119,(R u103 Z333 103),(R u103 Z333 103)⟩,Z1256,Z2097,(R Z3123 u128 128)⟩,⟨(R u80 Z592 80),Z1413,Z2261,Z3637⟩,⟨(R u82 Z902 82),(R u63 Z1569 63),Z2511,Z3952⟩,⟨(R u18 Z1088 18),(R Z1875 u39 39),(R u63 Z2808 63),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4054,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1154 u151 151),(R u98 Z1937 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u65 Z443 65),(R Z4142 u115 115),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1302 18),(R u98 Z2152 98),(R u63 Z3246 63)⟩,⟨Z663,Z1446,(R (R Z2328 u111 111) u125 125),Z3868⟩,⟨(R Z966 u115 115),(R u34 (R u1 Z1669 1) 34),Z2647,(R (R Z3975 u79 79) u115 115)⟩⟩,⟨⟨⟨Z158,Z4072,Z158,Z158⟩,Z1191,Z2027,(R u62 Z2966 62)⟩,⟨⟨Z495,Z4162,Z495,Z495⟩,(R (R Z1363 u59 59) u155 155),(R u123 Z2204 123),Z3327⟩,⟨(R u80 Z701 80),Z1500,Z2359,Z3918⟩,⟨(R u82 Z1009 82),Z1754,Z2704,Z3996⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4094,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1224,Z2054,(R u123 (R Z3068 u115 115) 123)⟩,⟨Z554,Z1398,Z2236,Z3525⟩,⟨(R u80 (R Z828 u79 79) 80),Z1532,Z2437,Z3937⟩,⟨Z1065,(R u34 Z1815 34),(R u62 Z2762 62),Z4017⟩⟩,⟨⟨⟨(R Z347 u79 79),Z4124,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1264,Z2109,(R u62 Z3191 62)⟩,⟨Z619,Z1423,Z2267,Z3651⟩,⟨(R u82 Z909 82),Z1606,(R u34 (R u18 Z2551 18) 34),Z3957⟩,⟨(R u18 Z1095 18),(R u103 Z1892 103),(R u63 Z2821 63),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4058,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1161,(R u98 Z1948 98),Z2932⟩,⟨⟨(R u65 Z450 65),Z4146,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1319 82),(R u98 Z2160 98),(R u63 (R u62 Z3267 62) 63)⟩,⟨(R Z667 u79 79),(R (R Z1471 u61 61) u157 157),Z2333,Z3900⟩,⟨(R u18 Z972 18),(R u98 (R u65 Z1695 65) 98),Z2656,(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4076,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1199,Z2031,Z3001⟩,⟨(R Z506 u66 66),Z1369,(R u123 Z2216 123),Z3420⟩,⟨(R u80 Z815 80),(R u62 Z1509 62),Z2370,Z3923⟩,⟨Z1021,(R u103 Z1779 103),(R (R Z2722 u61 61) u181 181),Z4000⟩⟩,⟨⟨⟨Z262,Z4098,Z262,Z262⟩,Z1229,Z2070,(R (R Z3092 u59 59) u188 188)⟩,⟨(R Z561 u79 79),Z1402,Z2242,Z3582⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1551 u126 126),(R (R Z2460 u16 16) u176 176),Z3943⟩,⟨Z1072,(R u98 Z1829 98),Z2776,Z4021⟩⟩,⟨⟨⟨(R (R Z379 u16 16) u136 136),Z4128,(R (R Z379 u16 16) u136 136),(R (R Z379 u16 16) u136 136)⟩,Z1273,Z2115,(R u62 Z3196 62)⟩,⟨Z627,Z1427,Z2276,Z3756⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1629 u16 16) u160 160),(R u98 (R u82 Z2577 82) 98),(R Z3962 u79 79)⟩,⟨(R u82 Z1113 82),Z1903,Z2863,Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4045,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1130,(R u34 Z1917 34),Z2897⟩,⟨⟨Z406,Z4134,Z406,Z406⟩,Z1285,(R u34 Z2131 34),(R (R u62 (R Z3201 u61 61) 62) u190 190)⟩,⟨Z633,Z1437,Z2307,Z3813⟩,⟨Z935,(R u80 Z1646 80),Z2600,(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4063,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1180 u95 95) u119 119),(R (R (R u103 Z2005 103) u111 111) u119 119),(R u123 Z2941 123)⟩,⟨⟨Z471,(R Z4153 u115 115),Z471,Z471⟩,(R u82 Z1331 82),Z2175,(R u63 Z3272 63)⟩,⟨Z691,Z1490,(R u62 Z2341 62),Z3908⟩,⟨(R u18 Z986 18),(R u98 Z1736 98),Z2691,Z3985⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4084,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1212,(R u103 Z2043 103),(R Z3017 u126 126)⟩,⟨Z522,(R u123 Z1382 123),Z2228,Z3495⟩,⟨(R u80 Z820 80),(R u62 Z1516 62),(R u63 Z2388 63),Z3929⟩,⟨Z1046,(R u34 Z1801 34),(R (R Z2747 u119 119) u125 125),Z4008⟩⟩,⟨⟨⟨Z329,Z4116,Z329,Z329⟩,Z1239,Z2091,(R u123 Z3100 123)⟩,⟨(R (R Z588 u16 16) u140 140),Z1410,Z2255,Z3613⟩,⟨(R u82 (R u65 Z866 65) 82),(R u63 Z1563 63),(R (R Z2482 u111 111) u128 128),Z3948⟩,⟨(R u18 Z1082 18),Z1850,(R Z2801 u126 126),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4050,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1150 u151 151),(R u34 Z1924 34),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4138,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1293 18),(R u98 Z2145 98),(R u63 Z3236 63)⟩,⟨Z652,Z1443,(R (R Z2323 u111 111) u125 125),Z3848⟩,⟨Z949,(R u34 (R u1 Z1663 1) 34),(R (R Z2616 u59 59) u179 179),(R Z3972 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4069,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1187,(R (R (R u103 Z2010 103) u111 111) u119 119),(R u123 Z2954 123)⟩,⟨⟨Z488,Z4158,Z488,Z488⟩,Z1343,(R (R Z2196 u59 59) u171 171),Z3318⟩,⟨(R (R Z695 u16 16) u142 142),(R (R Z1497 u95 95) u125 125),(R u62 Z2349 62),Z3914⟩,⟨(R u82 Z1000 82),(R u98 Z1742 98),(R Z2697 u115 115),Z3991⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4091 u115 115),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1217,(R u103 Z2047 103),(R u127 (R u123 Z3056 123) 127)⟩,⟨Z542,Z1394,Z2232,Z3506⟩,⟨(R u80 (R Z824 u79 79) 80),Z1527,(R u63 Z2401 63),(R Z3934 u115 115)⟩,⟨Z1058,(R u34 Z1812 34),Z2753,Z4012⟩⟩,⟨⟨⟨(R u103 Z336 103),Z4120,(R u103 Z336 103),(R u103 Z336 103)⟩,Z1259,Z2100,(R u62 Z3188 62)⟩,⟨(R u80 Z596 80),Z1414,Z2262,Z3639⟩,⟨(R u82 Z903 82),(R u63 Z1571 63),Z2513,Z3954⟩,⟨(R u18 Z1089 18),(R u103 Z1880 103),(R u63 Z2811 63),Z4031⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4055,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R Z1155 u151 151),(R u98 Z1938 98),(R Z2911 u128 128)⟩,⟨⟨(R u65 Z446 65),Z4143,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1303 18),(R u98 Z2154 98),(R (R u63 (R (R Z3247 u59 59) u61 61) 63) u191 191)⟩,⟨Z664,Z1447,Z2329,Z3895⟩,⟨(R Z967 u115 115),(R u98 (R u65 Z1689 65) 98),Z2652,(R Z3976 u79 79)⟩⟩,⟨⟨⟨Z159,(R Z4073 u115 115),Z159,Z159⟩,Z1192,Z2028,(R u62 Z2977 62)⟩,⟨⟨Z497,Z4163,Z497,Z497⟩,(R (R Z1364 u59 59) u155 155),(R u123 Z2206 123),Z3328⟩,⟨(R u80 Z713 80),Z1503,Z2362,(R Z3919 u79 79)⟩,⟨(R u82 Z1010 82),Z1766,Z2710,Z3997⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4095,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1226,Z2063,Z3071⟩,⟨Z558,Z1399,Z2239,Z3553⟩,⟨Z830,Z1534,(R Z2456 u176 176),Z3938⟩,⟨Z1069,(R u98 Z1826 98),(R u62 Z2767 62),Z4018⟩⟩,⟨⟨⟨Z353,Z4125,Z353,Z353⟩,Z1267,Z2111,(R u62 Z3192 62)⟩,⟨Z621,Z1424,Z2268,Z3661⟩,⟨(R u82 Z910 82),Z1607,(R u34 (R u18 Z2557 18) 34),Z3958⟩,⟨(R u82 Z1103 82),(R u103 Z1893 103),(R u63 Z2824 63),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z4059 u115 115),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1167,(R u98 Z1950 98),(R (R (R Z2933 u59 59) u61 61) u185 185)⟩,⟨⟨(R u65 Z452 65),Z4147,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1322 82),(R u98 Z2161 98),(R u63 (R u62 Z3268 62) 63)⟩,⟨(R Z668 u79 79),(R (R Z1473 u61 61) u157 157),(R u62 Z2335 62),Z3901⟩,⟨(R u18 Z981 18),(R u34 (R Z1729 u2 2) 34),Z2665,Z3981⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4077,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1200,(R u103 Z2039 103),Z3007⟩,⟨(R Z507 u66 66),(R u123 Z1371 123),(R Z2218 u111 111),Z3488⟩,⟨(R u80 Z816 80),(R u62 Z1510 62),(R Z2376 u126 126),Z3924⟩,⟨Z1023,(R u103 Z1790 103),(R (R Z2724 u61 61) u181 181),Z4004⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4099,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1231,Z2076,(R (R Z3093 u59 59) u188 188)⟩,⟨(R Z563 u79 79),Z1403,Z2243,Z3585⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1552 u126 126),(R (R Z2461 u16 16) u176 176),Z3944⟩,⟨Z1074,(R u98 Z1836 98),Z2782,Z4023⟩⟩,⟨⟨⟨(R u80 Z384 80),Z4129,(R u80 Z384 80),(R u80 Z384 80)⟩,Z1274,Z2117,(R u62 Z3197 62)⟩,⟨Z628,Z1428,(R (R Z2297 u61 61) u173 173),Z3773⟩,⟨Z917,(R (R Z1630 u16 16) u160 160),(R u98 (R u82 Z2583 82) 98),(R Z3963 u79 79)⟩,⟨(R u82 Z1115 82),(R u34 Z1906 34),(R Z2880 u184 184),Z4041⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

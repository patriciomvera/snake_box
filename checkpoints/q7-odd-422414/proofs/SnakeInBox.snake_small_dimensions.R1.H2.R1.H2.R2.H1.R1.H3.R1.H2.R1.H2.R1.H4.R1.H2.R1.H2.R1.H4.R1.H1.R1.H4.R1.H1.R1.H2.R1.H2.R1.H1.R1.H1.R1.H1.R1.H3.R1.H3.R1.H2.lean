import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2568098 : Store4 := (node (node (node (node (node (lf 90119) (lf 8486285992611741450374) (lf 14564368533) (lf 3514795)) (node (lf 113809185431687) (lf 133603213615283) (lf 860261) (lf 10201284632)) (node (lf 118207768879239) (lf 3959775259) (lf 1085497268139327664) (lf 16643981347)) (node (lf 87971601760398) (lf 8560262142083443769480) (lf 3359007) (lf 13825163342))) (node (node (lf 9597689991) (lf 32438747504683) (lf 66526963769431) (lf 3375473)) (node (lf 97316511015049) (lf 12148170901) (lf 15503777959) (lf 10469720092)) (node (lf 119309428072601) (lf 864793395117523100) (lf 16443662549) (lf 136351119769646)) (node (lf 35736342732817) (lf 13758980237) (lf 3309867) (lf 133055269191766))) (node (node (lf 900812294652502150) (lf 1450157) (lf 977398781112287384) (lf 3219847)) (node (lf 14161207443) (lf 101167352037526) (lf 1925227) (lf 117658348077086)) (node (lf 32437673615371) (lf 1679561) (lf 942171) (lf 113262180548666)) (node (lf 319523) (lf 53331750412361) (lf 3408193) (lf 16643981408))) (node (node (lf 95118293082253) (lf 62125695688721) (lf 53332555702301) (lf 9664462864)) (node (lf 47830836387863) (lf 101717107875993) (lf 1974507) (lf 12886237248)) (node (lf 121506840682651) (lf 127008023044231) (lf 3350935) (lf 12885729344)) (node (lf 1876149) (lf 102158438020455122562727954) (lf 3440975) (lf 136355548954736)))) (node (node (node (lf 1204359) (lf 11879653543) (lf 1540279456911474710) (lf 3309923)) (node (lf 113810124955787) (lf 133603213598867) (lf 1908965) (lf 128653061865496)) (node (lf 118209782145171) (lf 102816283967642) (lf 134706483716307) (lf 105564793733166)) (node (lf 18144022470673) (lf 50033081278475) (lf 3490079) (lf 126457662455886))) (node (node (lf 13355835527) (lf 129205167038635) (lf 66526963769429) (lf 3506545)) (node (lf 7674638256168252850316) (lf 2007221) (lf 62129454243913) (lf 128653330300956)) (node (lf 7969822186296669536392) (lf 175926222979104) (lf 2039929) (lf 113261912113206)) (node (lf 53328528744465) (lf 14832738445) (lf 3506479) (lf 1876058))) (node (node (lf 5033287691) (lf 1360113478899417126) (lf 6241869851) (lf 85771570872336)) (node (lf 7748434236364146507923) (lf 35737953558553) (lf 15906726115) (lf 126454441230366)) (node (lf 87421711769747) (lf 1876173) (lf 745531) (lf 12483076154)) (node (lf 1368227) (lf 62128917192781) (lf 3522881) (lf 16107044965))) (node (node (lf 43432789811215) (lf 97318524493969) (lf 53332555800609) (lf 131951059927056)) (node (lf 47832446984211) (lf 136902151184565) (lf 1925351) (lf 14362001443)) (node (lf 14832345229) (lf 7047028807) (lf 3547567) (lf 131954281152576)) (node (lf 30239724199943) (lf 133055135768722) (lf 3342675) (lf 30239724199943)))) (node (node (node (lf 1335443) (lf 12416589993) (lf 119311441748119) (lf 3457383)) (node (lf 113811198828687) (lf 3825639475) (lf 1612345848116297798) (lf 86871887822876)) (node (lf 118209782145159) (lf 1581243) (lf 134156727894194) (lf 11677679662)) (node (lf 35736342749209) (lf 1679437) (lf 3260709) (lf 136353267253326))) (node (node (lf 7305658333200028598407) (lf 8633859947400709554314) (lf 66526426767385) (lf 3342709)) (node (lf 3422740499) (lf 1396146674501730326) (lf 108807751488355205353373736) (lf 10603487262)) (node (lf 32437673631771) (lf 12953460897) (lf 1693419988130267192) (lf 15369420854)) (node (lf 88521357631633) (lf 1504246261309063238) (lf 3326259) (lf 16241279066))) (node (node (lf 11476770955) (lf 11745452175) (lf 12765561280206010400794) (lf 95667175669776)) (node (lf 99516339658901) (lf 66524816023593) (lf 1941613) (lf 136350046027806)) (node (lf 102814874558603) (lf 56630151028807) (lf 16376496348) (lf 131953878499386)) (node (lf 434221) (lf 114912858284177) (lf 3293509) (lf 128658296356966))) (node (node (lf 25840603750407) (lf 7084346957107568115856) (lf 1585320401054597152) (lf 10939990040)) (node (lf 84023517438318590189256710) (lf 136902151184537) (lf 1892527) (lf 786467)) (node (lf 1288047087694594062) (lf 5973286921) (lf 3457297) (lf 14362001475)) (node (lf 100617059377319) (lf 5973385237) (lf 3490135) (lf 100617059377319)))) (node (node (node (lf 1543626759) (lf 15637881001) (lf 118761685827734) (lf 3178861)) (node (lf 1187857) (lf 7852204085) (lf 15638257891) (lf 102265050841116)) (node (lf 84628054252200188107210772) (lf 1581237) (lf 13724904574675183108148) (lf 126455514972206)) (node (lf 53330676293663) (lf 5436448781) (lf 3211559) (lf 15369683030))) (node (node (lf 92918464454791) (lf 3288702989) (lf 119311441666201) (lf 3449251)) (node (lf 10403094675) (lf 828762948696850582) (lf 132506789159081) (lf 102265185058846)) (node (lf 32437539397643) (lf 680003) (lf 136905574121656) (lf 133053121708086)) (node (lf 88521223381137) (lf 13893165199) (lf 3506487) (lf 15435874400))) (node (node (lf 13624369291) (lf 62125695688749) (lf 53332555816989) (lf 9664225296)) (node (lf 17044108140563) (lf 136901614297269) (lf 15906726061) (lf 12215148598)) (node (lf 837755303000948874) (lf 98531217821732469624815622) (lf 3227907) (lf 113262583201856)) (node (lf 1417385) (lf 50033618231379) (lf 3195211) (lf 131957099724906))) (node (node (lf 87420906365067) (lf 32439284424723) (lf 1053968771944571042) (lf 105563317338136)) (node (lf 87421443301511) (lf 9150449853405299277976) (lf 1657386792527921232) (lf 15704809578)) (node (lf 88521357615247) (lf 14564335817) (lf 3522841) (lf 15704342595)) (node (lf 100617059360903) (lf 14832804051) (lf 3375457) (lf 100617059360903))))) (node (node (node (node (lf 155659) (lf 1384489) (lf 16443482325) (lf 3539297)) (node (lf 96217938927759) (lf 102816619585683) (lf 893029) (lf 10201333784)) (node (lf 118209782161559) (lf 12550824107) (lf 1990771) (lf 16644333688)) (node (lf 87421510402190) (lf 1663051) (lf 3408159) (lf 13825212494))) (node (node (lf 13355786375) (lf 32438747488267) (lf 53332287348761) (lf 3441009)) (node (lf 6493974569610265067656) (lf 1515701) (lf 1044962122311188646) (lf 10469769244)) (node (lf 6789122479188201341064) (lf 1581121) (lf 16443662517) (lf 102266795671606)) (node (lf 53328528777233) (lf 14832771277) (lf 3359023) (lf 136353804124246))) (node (node (lf 1138699) (lf 1941677) (lf 1117012018828214424) (lf 3416479)) (node (lf 12013756563) (lf 100617260679318) (lf 7315742819) (lf 10603937822)) (node (lf 50029859659787) (lf 1745097) (lf 942139) (lf 117660227125306)) (node (lf 352291) (lf 62128917192783) (lf 3440961) (lf 15435874405))) (node (node (lf 918828892453707914) (lf 62126769446929) (lf 14832803997) (lf 15369109520)) (node (lf 30238247673863) (lf 136901614297257) (lf 1974503) (lf 1335363)) (node (lf 10805813397) (lf 1035941177416278150) (lf 3449251) (lf 15369502784)) (node (lf 1026919682631073954) (lf 133605092925651) (lf 3457359) (lf 136355683172466)))) (node (node (node (lf 1335431) (lf 12416524455) (lf 1540279456911376406) (lf 3342691)) (node (lf 96217938911367) (lf 6863008549520194945170) (lf 1941733) (lf 131951596797976)) (node (lf 100615985488007) (lf 12953542837) (lf 134706483585203) (lf 11677491246)) (node (lf 35736342749213) (lf 99740291233316286277107722) (lf 3522847) (lf 128656685744206))) (node (node (lf 11208417415) (lf 102816082649227) (lf 66526426865689) (lf 3539313)) (node (lf 7674638256168252850312) (lf 1499191) (lf 66527500755017) (lf 131951865233436)) (node (lf 7969822190145161576584) (lf 175926222913568) (lf 66528306077753) (lf 117659958689846)) (node (lf 53330676293657) (lf 15906480269) (lf 3522863) (lf 15435874394))) (node (node (lf 2885902347) (lf 1360113478899417102) (lf 6107586635) (lf 86871082516496)) (node (lf 15944596496403) (lf 66524816023607) (lf 130307900334251) (lf 128653464518686)) (node (lf 87421711769739) (lf 1876181) (lf 2007277) (lf 15369453626)) (node (lf 1400995) (lf 62128917192777) (lf 3547567) (lf 16108003440))) (node (node (lf 43433863553039) (lf 106114751766673) (lf 1585320401323098192) (lf 136349106503696)) (node (lf 30238650327047) (lf 136901614280857) (lf 1925327) (lf 14362632278)) (node (lf 1302559) (lf 4899528713) (lf 3383707) (lf 133053792796736)) (node (lf 56628540203047) (lf 6241820755) (lf 3359063) (lf 56628540203047)))) (node (node (node (lf 89070240874630) (lf 11879653513) (lf 118211661586583) (lf 3506535)) (node (lf 6420178585566483398790) (lf 3557187605) (lf 1612345848116297766) (lf 10940022812)) (node (lf 7895918115861830975622) (lf 1532085) (lf 134156727763122) (lf 11677728814)) (node (lf 53328528793625) (lf 6241755211) (lf 3309861) (lf 14362034262))) (node (node (lf 1122313) (lf 8633913990596238000266) (lf 136903762043093) (lf 3252619)) (node (lf 5570224147) (lf 1396146124410372118) (lf 136904835915945) (lf 10940039198)) (node (lf 50029859676187) (lf 106115221553312) (lf 1693419988130136120) (lf 126456051843126)) (node (lf 88521357598865) (lf 1504246261309063182) (lf 3359031) (lf 16643981402))) (node (node (lf 10403045515) (lf 792729753094504590) (lf 1810525) (lf 100065222246416)) (node (lf 954862087519248530) (lf 66524816023577) (lf 13429720636300764741676) (lf 11677319203)) (node (lf 102815008776339) (lf 56630687948871) (lf 3162371) (lf 133053390143546)) (node (lf 10773348927599370633250) (lf 132505178579089) (lf 3342661) (lf 131956831289446))) (node (node (lf 43433863536647) (lf 8855301943827497320616) (lf 1859683) (lf 95667712540696)) (node (lf 87421443301523) (lf 136901614182553) (lf 1695919) (lf 1335392)) (node (lf 1288047087694561294) (lf 14027399367) (lf 3522833) (lf 737347)) (node (lf 100616656707719) (lf 7852499029) (lf 3539287) (lf 100616656707719)))) (node (node (node (lf 2617368583) (lf 15637749897) (lf 118211594469526) (lf 3244397)) (node (lf 82209907429036952849072136) (lf 7852171285) (lf 15638257831) (lf 105563585773596)) (node (lf 101715631349911) (lf 1581229) (lf 16712114419) (lf 128654538260526)) (node (lf 18143888220177) (lf 7315628109) (lf 3309863) (lf 126458199326806))) (node (node (lf 92919001325703) (lf 7315267629) (lf 136903762043033) (lf 3473785)) (node (lf 12013707411) (lf 101167352135846) (lf 136904835670185) (lf 105563719991326)) (node (lf 50029725442059) (lf 811075) (lf 136905573990584) (lf 136351656640566)) (node (lf 106113677861009) (lf 936862535504150670) (lf 3522871) (lf 15704342624))) (node (node (lf 13624500363) (lf 35737416622121) (lf 51133398294557) (lf 113259361976336)) (node (lf 30238247673875) (lf 106115288719529) (lf 16175177933) (lf 12482723875)) (node (lf 1286173) (lf 118210990497927) (lf 3285391) (lf 117660629778496)) (node (lf 1482921) (lf 47834460741651) (lf 3244363) (lf 133056611369066))) (node (node (lf 96216999387275) (lf 92487031319405306755432466) (lf 1089997568963535010) (lf 10201096216)) (node (lf 100615985504407) (lf 1531963) (lf 1657386792527921200) (lf 16107044899)) (node (lf 720663361889681550) (lf 15638143177) (lf 3244315) (lf 16107044931)) (node (lf 127005875364007) (lf 16443416787) (lf 3440993) (lf 127005875364007))))) (node (node (node (node (lf 9518817198302440800262) (lf 2751782921) (lf 1761367) (lf 3162467)) (node (lf 113810124972175) (lf 133603213631667) (lf 958565) (lf 15369175064)) (node (lf 100615985488019) (lf 12550824091) (lf 7852679219) (lf 100067235512366)) (node (lf 1318945) (lf 50033081294923) (lf 3440927) (lf 13825253454))) (node (node (lf 10134610055) (lf 90068884532266470469812234) (lf 66526426882121) (lf 3457393)) (node (lf 7674566190327676371080) (lf 16443187381) (lf 1908841) (lf 15369207836)) (node (lf 7969714099905612644488) (lf 35737953509409) (lf 16712114389) (lf 105565330604086)) (node (lf 53330676293661) (lf 15906513101) (lf 3440943) (lf 786522))) (node (node (lf 1812062219) (lf 1433647) (lf 6241869907) (lf 3383707)) (node (lf 14161240211) (lf 1515577) (lf 7315742795) (lf 10603986974)) (node (lf 50031738740763) (lf 1876169) (lf 876635) (lf 12482986042)) (node (lf 417827) (lf 53331750412305) (lf 3473729) (lf 15704342629))) (node (node (lf 1171471) (lf 97318524526737) (lf 14832738461) (lf 126453501706256)) (node (lf 47832447000599) (lf 136901614297241) (lf 1974479) (lf 13825064995)) (node (lf 14832378013) (lf 1646665) (lf 3482023) (lf 126456722931776)) (node (lf 1368103) (lf 133605092909203) (lf 3490127) (lf 1368103)))) (node (node (node (lf 1204363) (lf 11342766217) (lf 1540278906820018198) (lf 3359079)) (node (lf 113810124955783) (lf 8929043885775664726162) (lf 2007269) (lf 133051108442136)) (node (lf 118208171532423) (lf 12953542829) (lf 133605898215603) (lf 113261375242286)) (node (lf 53328528793629) (lf 129206509478091) (lf 3178789) (lf 131955220676686))) (node (node (lf 13355901063) (lf 129205167055019) (lf 66526963769417) (lf 3178869)) (node (lf 7674638256168252833928) (lf 1396146674501828646) (lf 66528037642313) (lf 133051376877596)) (node (lf 1269787) (lf 1441187618644951072) (lf 66527500640313) (lf 12214550582)) (node (lf 53330676293649) (lf 8707854109071898132620) (lf 3277107) (lf 15704342618))) (node (node (lf 5033517067) (lf 1360113478899384334) (lf 6107586587) (lf 9663963152)) (node (lf 29139004497941) (lf 66524279136281) (lf 15772442795) (lf 131951999451166)) (node (lf 102815008792731) (lf 125358554317000) (lf 2007261) (lf 126456320278586)) (node (lf 1466531) (lf 62128917192721) (lf 3178821) (lf 16242221170))) (node (node (lf 25840603750411) (lf 106114751733905) (lf 1585320401323098144) (lf 85772107743256)) (node (lf 47832447049751) (lf 106115288604825) (lf 1925295) (lf 737315)) (node (lf 17044242358287) (lf 5973352521) (lf 3326217) (lf 136352327729216)) (node (lf 56628540137479) (lf 7852433491) (lf 3424599) (lf 56628540137479)))) (node (node (node (lf 1105927) (lf 15637815465) (lf 118761685926086) (lf 3539303)) (node (lf 7600842263877932630150) (lf 7852171315) (lf 1612345848116068390) (lf 95667980976156)) (node (lf 7896026202252887867526) (lf 1532077) (lf 133605831098546) (lf 11677769774)) (node (lf 35736342749201) (lf 7315497035) (lf 3326245) (lf 14362083414))) (node (node (lf 9740205152083657170950) (lf 3288703019) (lf 119311441764505) (lf 3375481)) (node (lf 3422773267) (lf 101717107957911) (lf 136905372803273) (lf 95668115193886)) (node (lf 32437539397651) (lf 581699) (lf 1693419987324829752) (lf 128655075131446)) (node (lf 106113677910169) (lf 1504246261309030414) (lf 3424567) (lf 827488))) (node (node (lf 11476787339) (lf 1450033) (lf 53332555817045) (lf 102264245534736)) (node (lf 954862087519273109) (lf 106115288719541) (lf 16175177963) (lf 11678277678)) (node (lf 102815008776331) (lf 47834057990151) (lf 3187075) (lf 136351925076026)) (node (lf 1384611) (lf 132505178546321) (lf 3162439) (lf 133056342933606))) (node (node (lf 43433863667727) (lf 8855234388183685070992) (lf 106994141370980030466244642) (lf 100065759117336)) (node (lf 100615582834835) (lf 7084382990303170461848) (lf 1080992568866095278) (lf 15436374118)) (node (lf 1288046537603203086) (lf 14564270279) (lf 3162391) (lf 786499)) (node (lf 127005875314855) (lf 7852433429) (lf 3359067) (lf 127005875314855)))) (node (node (node (lf 4764852231) (lf 8560118009301034123400) (lf 1777753) (lf 3309933)) (node (lf 82209907429036952849055752) (lf 12416622771) (lf 15504007367) (lf 113260167282716)) (node (lf 119307817394327) (lf 1581213) (lf 136905641320661) (lf 131953073193006)) (node (lf 35736342732825) (lf 14027432139) (lf 3162411) (lf 128657222615126))) (node (node (lf 110511187435657) (lf 7315234829) (lf 136903762026649) (lf 3539321)) (node (lf 10403111059) (lf 101167352135830) (lf 8855486620552901755048) (lf 10603749406)) (node (lf 32437673615379) (lf 696397) (lf 136904768684216) (lf 105565599039546)) (node (lf 864779649745649816) (lf 1712209) (lf 3350935) (lf 16107044960))) (node (node (lf 15944059559947) (lf 35737416622097) (lf 51133398229021) (lf 117657408552976)) (node (lf 17044108140551) (lf 106115288719513) (lf 16175177901) (lf 12483584058)) (node (lf 10478164982626875818004) (lf 127008023109831) (lf 3293443) (lf 12885639232)) (node (lf 1876137) (lf 63228026216531) (lf 3342667) (lf 136355146301546))) (node (node (lf 87420906365063) (lf 102816619602099) (lf 1089999767986790562) (lf 113259898847256)) (node (lf 118208171548823) (lf 3959840811) (lf 1657386792527724592) (lf 16107462768)) (node (lf 87971601793174) (lf 14564270217) (lf 3391773) (lf 16643981379)) (node (lf 127005875298439) (lf 14832836821) (lf 3473761) (lf 127005875298439))))) (node (node (node (node (lf 1138823) (lf 3825606697) (lf 1540279456911474758) (lf 3228003)) (node (lf 96217938911371) (lf 133602945163411) (lf 1876195) (lf 126454038577176)) (node (lf 118208171532435) (lf 12550758555) (lf 7718330419) (lf 102266258800686)) (node (lf 18144022470681) (lf 58829979639883) (lf 3473695) (lf 15369617486))) (node (node (lf 11208351879) (lf 102816082665643) (lf 66526426882073) (lf 3482023)) (node (lf 7674638247921714299016) (lf 1482901) (lf 66528037642343) (lf 126454307012636)) (node (lf 7969822190145161576596) (lf 175926222979120) (lf 16712114357) (lf 12214362166)) (node (lf 35736342700049) (lf 15906611405) (lf 3457327) (lf 827482))) (node (node (lf 2885804043) (lf 26941189316623) (lf 6241869899) (lf 83572547584016)) (node (lf 14161436819) (lf 35737953558581) (lf 7181262891) (lf 15369224222)) (node (lf 85232590957988797898440714) (lf 1745101) (lf 876603) (lf 12483035194)) (node (lf 811043) (lf 62127843434513) (lf 3506497) (lf 15705350250))) (node (node (lf 25840603766799) (lf 106114751783081) (lf 121510263619740) (lf 128652524994576)) (node (lf 30238650327059) (lf 106115288703129) (lf 1974447) (lf 13825761358)) (node (lf 121506572181645) (lf 5436416071) (lf 3514795) (lf 128655746220096)) (node (lf 30239724216359) (lf 117661972979858) (lf 3539279) (lf 30239724216359)))) (node (node (node (lf 1335435) (lf 15637749927) (lf 119311441748167) (lf 3424615)) (node (lf 113811198697607) (lf 8929061900174174208146) (lf 1892455) (lf 136349643374616)) (node (lf 118209782210711) (lf 12953542813) (lf 134156727894226) (lf 117659421818926)) (node (lf 18144022437905) (lf 113263389532298) (lf 3227941) (lf 133054732320846))) (node (node (lf 13356032135) (lf 129205167022219) (lf 66526963769369) (lf 3309941)) (node (lf 3422724115) (lf 1396146674501828630) (lf 66528037642281) (lf 136349911810076)) (node (lf 17044376608779) (lf 12953526433) (lf 1693419988130267224) (lf 12214599734)) (node (lf 88521357631641) (lf 1695823) (lf 3309875) (lf 16107044954))) (node (node (lf 10403029131) (lf 1360112928808026126) (lf 6107521051) (lf 10939924496)) (node (lf 86321931657363) (lf 66524816023605) (lf 1062978719843958954) (lf 133051511095326)) (node (lf 102814874558611) (lf 1630279) (lf 1941725) (lf 128655343566906)) (node (lf 1859747) (lf 114912858316945) (lf 3227973) (lf 16644874360))) (node (node (lf 43433863536651) (lf 132504104607889) (lf 1585320401323032608) (lf 86871619387416)) (node (lf 47832446984199) (lf 136902151184553) (lf 1892559) (lf 1335386)) (node (lf 1288047087694594070) (lf 7047159881) (lf 3244303) (lf 13825065027)) (node (lf 88859811120682653817520134) (lf 6241853525) (lf 3473751) (lf 88859811120682653817520134)))) (node (node (node (lf 2617319431) (lf 12416524425) (lf 118761685926038) (lf 3228009)) (node (lf 7600842271574514024582) (lf 3825639445) (lf 1612345298024710182) (lf 100066027552796)) (node (lf 1253401) (lf 1532061) (lf 2007157) (lf 15369355310)) (node (lf 53328528793617) (lf 7315529805) (lf 3162407) (lf 14362124374))) (node (node (lf 84122371432583) (lf 7315234859) (lf 136903762043081) (lf 3424633)) (node (lf 5570453523) (lf 101717107859607) (lf 136905372803241) (lf 100066161770526)) (node (lf 50029725442067) (lf 614467) (lf 136905574121688) (lf 131953610063926)) (node (lf 106113677910161) (lf 1504245711217672206) (lf 3473719) (lf 1876064))) (node (node (lf 13624270987) (lf 35737416622125) (lf 53332555817037) (lf 105562780467216)) (node (lf 1237015) (lf 101717107974297) (lf 15906726093) (lf 12214255651)) (node (lf 711654513434574986) (lf 56630151012359) (lf 3195139) (lf 12885450816)) (node (lf 1482915) (lf 1728595) (lf 3162443) (lf 136354877866086))) (node (node (lf 81605370651179753903570950) (lf 1466419) (lf 133606435250403) (lf 102264782405656)) (node (lf 118207768879251) (lf 9150449853405433594024) (lf 1974385) (lf 15704342563)) (node (lf 88521357615255) (lf 15638012103) (lf 3424537) (lf 15435874371)) (node (lf 127004935774343) (lf 14564368595) (lf 3318163) (lf 127004935774343)))) (node (node (node (lf 4765048839) (lf 1400875) (lf 66526426882133) (lf 3342701)) (node (lf 88520417992841) (lf 1482931) (lf 15504007335) (lf 117658213859356)) (node (lf 119307817394325) (lf 1417373) (lf 136905641320629) (lf 133052584837166)) (node (lf 53328528777241) (lf 14832738507) (lf 3244331) (lf 131955757547606))) (node (node (lf 110512261177481) (lf 1417387) (lf 136903761928345) (lf 3187075)) (node (lf 12013723795) (lf 828762948696850582) (lf 9150634525732254580904) (lf 113260301500446)) (node (lf 50029859659795) (lf 11953940565911115726914) (lf 942187) (lf 12482797626)) (node (lf 864779649611399312) (lf 62127843434573) (lf 3375425) (lf 16241279072))) (node (node (lf 24740957921293) (lf 62126769446959) (lf 53332555767837) (lf 9664413712)) (node (lf 30238650343447) (lf 136902151184567) (lf 8855504637150434525356) (lf 12885426211)) (node (lf 10478164982626875817996) (lf 118211393151111) (lf 3326211) (lf 12885688384)) (node (lf 1482925) (lf 50033618214931) (lf 3359055) (lf 133057014022256))) (node (node (lf 96216999387271) (lf 133602945179827) (lf 827491) (lf 117657945423896)) (node (lf 100615582834823) (lf 3959840795) (lf 1657386792259289136) (lf 16241680498)) (node (lf 87971601793166) (lf 15638012041) (lf 3522845) (lf 117661569302606)) (node (lf 8486322024707362447522) (lf 16443449557) (lf 3490145) (lf 8486322024707362447522))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c223f2c48309a5 0x195a3f3c26104c6 0x1f9e3f3865104be 0xd323f4c3c30761) (w 0x1f9c27f47eb86f2 0x1fbe322860c8fdb 0x16fc3f8c6450b01 0x1fd631c85a48fe7)) (q (w 0x129c3e047f78c1e 0x10bc34347f98f72 0x16fa3fec4a70ff7 0x1fcc19547ff8c8a) (w 0x10bc345480182de 0x18ea401c7e10f7a 0x18ee30885310aca 0x16122e4c5690b91))) (q (q (w 0x1ee2402c60f0c72 0x171a3fdc7d70ff6 0x201e2c4832d0ace 0x170c404c6390c6d) (w 0x188a406c5311017 0x1d1a407c6370c72 0x10e41a64811828a 0x204e32285a28873)) (q (w 0x18dc40ac6390bf5 0x14ba40cc471102f 0x1fc42fc481b894e 0x18d240fc173103b) (w 0x19142fc48218c8a 0x20963f786349047 0x209e253881b0922 0x20a63e983cd0cc9)))) (q (q (q (w 0x74c2e885f70b25 0x1842415c33f0b27 0x1ffc2d1482d8aca 0x208641085b28fff) (w 0x188231dc63b0925 0xf441a6482f8c8a 0x15a42c543cf879e 0x20c6319861a87a3)) (q (w 0x20ce0e984d30b1e 0xcfc26988310b9d 0x20d60f582489063 0x188241bc2850579) (w 0x97c19648399026 0x1ebc22c86aa9077 0x169c3138586907b 0x21060808418907f))) (q (q (w 0x210e2a285470e89 0x1fb2422c14502e1 0x65433047ed894e 0x6bc34f48478332) (w 0x10bc3c9867f08b2 0x614238846f0842 0x11c429684fe9093 0x16fc2fc8621065a)) (q (w 0x73414480128a5b 0x213608781829097 0x1062427c2cb0559 0x18321b9c37306f2) (w 0x1062428c4f9105e 0x16fc19444a18942 0x168c2b5c56b10a7 0x215614e828a8b47))))) (q (q (q (q (w 0x144a42bc43b0a79 0x1fcc0b948598a36 0xc5c39e485b8656 0x12d429b485d863a) (w 0x218607e818090bf 0x17fa431c6eb0025 0x219e2e388658c02 0x189c2f1486988de)) (q (w 0x179630085e48bc7 0x158c2da486b8b52 0x21be40e846e90db 0x4a2fac6450be9) (w 0x53c0a886ef8dde 0x21a419548718e8a 0x1b86370801290d3 0x4a379c6f30025))) (q (q (w 0x10d421c46dd8dba 0x21ce433832a8873 0x21d637780890f01 0x9342d3c5650b4d) (w 0x13cc38448778b8a 0x19142d948798eb2 0x21f6405853290f7 0xac443fc87b0b7d)) (q (w 0x220e2b385b89103 0x1542442c5890562 0x17b2443c48b091a 0x222e2c288898c72) (w 0x19142f5488d8816 0x22464368584911f 0x224e27f85690c55 0x220e2c488830565)))) (q (q (q (w 0x16aa44ac6d90025 0x22242f045698ad2 0x1cac210873a912f 0x223c2fc48998e5e) (w 0x159e2b385889137 0x1cbc3af82cb0f81 0x554044817e8b13 0x227e0aa8012913b)) (q (w 0x164413d855b0b59 0x1e6437581e28ab7 0x16b62e6833e8b23 0x15860e985610b29) (w 0xa5e19f82970b25 0x54c2c9c0f302f9 0x228628d853a8b2b 0x1442375c6eb113d))) (q (q (w 0x228e243889f891a 0x17e2452c0550611 0x4a453c24d1026 0x1b6639186d90b2a) (w 0xb0a454c0890dc1 0x1bba455c1c9039a 0x60a456c15502a6 0x1d62457c155010e)) (q (w 0x2440c148a99152 0x22c628d85108123 0x177a459c8770655 0x22de2fc88b58c8a) (w 0x183c24a48b9876a 0x22f628d85369177 0xed445fc5e30b0d 0x158e2b188ba9183)))))) (q (q (q (q (q (w 0x5ca2dac7f50b69 0x15243d647f5911a 0x178245dc8430e9e 0x129c24a48c38c72) (w 0x231e4038172918b 0x4a464c6d50025 0x1b9c00948ab9156 0xa8615080d28dcf)) (q (w 0x232e126883f02e5 0x14e2100c1c90401 0xaf2466c489091a 0x1892467c0f50506) (w 0x108439048d18aca 0x97419648d38e1e 0x14402a80a291ab 0x3f40d7817c80a3))) (q (q (w 0x7640ef82f691af 0x9c6108827085ef 0x236639681eb0f55 0x154a2dac5b5049d) (w 0x142c688db8c7e 0x1f432f48dd83a6 0x100406948df915a 0x92c3ff832a91c3)) (q (w 0x15542a9800491c7 0xac441085348aa7 0xb24165868e8aab 0x7fe0e481fe9043) (w 0x239638282cb0e11 0x125a473c2cd0a65 0x121c23d48e983d6 0x2340c0447b839e)))) (q (q (q (w 0x23b62b285b691d7 0x23be196887f109d 0x23c61e6826109fd 0x1712417c82f0bbd) (w 0x145c2a845658aca 0x15962b2862491e7 0xb2c35d4625865a 0x21fe43f82ae91eb)) (q (w 0x134447948f78652 0x1b14033866091f3 0x1846476861091f7 0x175a476c1eb0559) (w 0x97433445d78c7e 0x91412f88fd8e3a 0x23f63f388fc91ff 0x1db2480c88f0c41))) (q (q (w 0x18e43074903859a 0x1d6404688a8920b 0x241e21385329153 0xac2484c2770611) (w 0xbd2308c4950c22 0x86425e490b853a 0x16aa486c5370a76 0x82c10045ab9126)) (q (w 0xb0c487c2bd1127 0x4140be80c31223 0x19c633880129227 0x29248ac62309fd) (w 0x1e4054826d0082 0x1446d85cc922f 0x13b423c48db867e 0x754009491989e2))))) (q (q (q (q (w 0x246e03c817e83ab 0xb0a48ec4730a21 0xa14184491f850a 0x248e12083329243) (w 0x249638282c90ce5 0xd3223cc48708f1 0x11b201fc1dd007e 0xf34238492790e6)) (q (w 0x24ae30086289253 0x14da420c4391081 0x14ea496c4bb086e 0x74a497c5370432) (w 0xa54282855b8ab6 0x24c62a487ae8a0b 0x24ce1d183a9014d 0x24d60b7888b0811))) (q (q (w 0x24de0b7881d08d9 0x5ca49cc2850a29 0xca249dc2af1122 0x226c238493d90fa) (w 0xf6446d493f8816 0x2074238494187be 0x14d24a1c171103b 0x2066253842f1032)) (q (w 0x2b405480210081 0x1061ae841a8043 0x17fa4a2c1b30301 0xa14288492b9256) (w 0x25262a48706928f 0x252e23888b70761 0x5bc2b5c56b0b01 0x224644882ae8b03)))) (q (q (q (w 0x17b62f6881508d9 0x17ac0b7844d0811 0x17e42e586450b16 0x20740b7444d8c06) (w 0x20561e184f88b17 0x2236076888d02dd 0x11c24a6c22f1241 0xa144a443c18782)) (q (w 0x25461368332929f 0x254e30484750921 0x11644aac3170d29 0x7cc17082c092af) (w 0x174e2e9833e92b3 0xabc23688230b65 0x1c1438488e50332 0xf0c42884908b67))) (q (q (w 0x18042f84823894e 0x206c40784f88be3 0x203e38c871d094e 0x105a2ddc5cb0b75) (w 0x143a428c415005a 0x203a4adc5210992 0x11aa407c71d0786 0xaca4aec4f91256)) (q (w 0xd8c20a495f8b76 0x107420a485190a2 0x258e1e184fc92c3 0xaec15e802b0401) (w 0x256c26b834c92cb 0xfec486495b8e2e 0x1c5c26b834d07ee 0x2404203496792b6))))))) (q (q (q (q (q (q (w 0x24061e1835309f2 0x24044b4c4eb0e19 0xd341f1870f11a6 0x259c39084a709ae) (w 0xf5c26887170e3a 0x1354389871912b6 0x256e076816e9203 0xcfc302863f0b99)) (q (w 0x17442fb862e8b9b 0x12424b3c33f0a32 0x173c19f496b894e 0x240627489008b9f) (w 0xca24b6c51b0a1d 0xa2c1888709124a 0x171c4a7829f0daa 0x1a542ff819f0c02))) (q (q (w 0x144c229846508d6 0xd34480851b0aa2 0x1c7438683c30e2e 0x214421d8673083a) (w 0x514383494f89d6 0x1ad418481930b16 0x35c05f8107017a 0x253c00483630836)) (q (w 0xf0c20e843b0ce6 0x13ac266870d10a2 0x15424a7c96d0e3a 0x253c388496f8a36) (w 0x17dc4a9494f8e26 0x144a0855d0952 0x102c1c483df0032 0x17ac3f483b5080e)))) (q (q (q (w 0x180432286130bbe 0xd4c23585ff0bf2 0x83c25e43df8786 0x1c4c1ef870c8953) (w 0x114c20e84eb0e22 0x1c2c28d896f121a 0x130428187150da6 0x1c5c1a683910e32)) (q (w 0x240438e894f0e1e 0x102c44d846a87bf 0x106c08184428bbf 0x174419f45eb882a) (w 0x11ac22387e8867f 0x191431c85f90bc2 0x17461e1860d0c1e 0x18e42ffc23b1229))) (q (q (w 0x203c30c863709a6 0x181428b863f0a5e 0x1c2c23984750a1e 0x130428187150da6) (w 0x1c741e18719094e 0x11ac229855089a7 0x183428b86450bf2 0x1c642538491104e)) (q (w 0x23ca300c71d0786 0x18d4235881b08a6 0x17ec235460d8bf2 0x14bc31b89570c72) (w 0xc442d946378a2e 0x18dc289895704ee 0x3f435a85490e0e 0xd3c20d85eb01ae))))) (q (q (q (q (w 0x107422184d30c02 0x13ac38688510786 0xd341c889010e26 0xf7c39084a70e2e) (w 0x18022d9c7190e3a 0x13ac386835309a6 0xe4438c890111a6 0x16cc389870f0e42)) (q (w 0xf7c38b834d0e22 0x134e11d883087bf 0x13e427f842d0852 0x1c5438586210c1a) (w 0x205c29745b3894e 0x183622383b28bd7 0x13841ef463788de 0x191645c847087bf))) (q (q (w 0x24bc0f183151291 0x1b544b783fd053e 0x147428989010e2e 0x3b4157451d87be) (w 0x147628e87108dab 0x1542407c52107bd 0x203c1ef890107fa 0x1c4c469860087bf)) (q (w 0x138428784730e42 0x13ac386870f06a6 0x240427588510e32 0xf7e1ef880f0a3a) (w 0x147638c896b0e39 0x180629a880b0651 0x1fa4307c8c30c1d 0x1fa2386c71d0a3a)))) (q (q (q (w 0x13a41ef480f86a6 0x5f4029818087bf 0x22e6169893c904f 0xed2461c06902e1) (w 0xb2419648f3869e 0x250616f853a922b 0x11e2150c0bb0541 0x7341474479839e)) (q (w 0x11f60e7847c851f 0x8ca146c1cd0519 0x72c11842338396 0xa2e0e6828a8463) (w 0x12f226fc48b09bd 0x122425f44bd8912 0x21560e68854897f 0x246247ec32311f9))) (q (q (w 0x121428c4919839e 0xd6619a83588a33 0x8921c5c3370715 0x120425842258386) (w 0x9ee0e2827a8963 0x7ba1f0c33907c1 0x71c23a41ef8382 0x252607f895888eb)) (q (w 0x12242c4850a09 0x157c00245058aba 0x155e2ab80048abb 0x74a002c5590009) (w 0x163c0e945598b1a 0x157e321857c83a7 0x15c22bbc6390aed 0x172c2b945718c4e)))))) (q (q (q (q (q (w 0x15e62e585788ae7 0x18122bec5cb0afd 0x18fc2ea457f8c7e 0x15d631f85748b1b) (w 0x16722c7c63f0b2d 0x19042ec45978c7e 0x155e32085568b3b 0x185a2e5c6330c0d)) (q (w 0x18cc00245d58c66 0x74e31981d2800b 0x14122e7c6330b9d 0x17dc19f45058bee) (w 0x15b62de856c867f 0x15722d8c5bd0b61 0x724009455d8b7a 0x75e0eb80128393))) (q (q (w 0x4a0e7c1cf0025 0x73400941cb8396 0x16f63718012839b 0x4a2ecc6b30025) (w 0x1bfc00945f78dea 0x181e37e80128c0b 0x4a30bc6930025 0x1be400946278e06)) (q (w 0x4e32780128c67 0x78a005c00b03c5 0x440f1400f801e 0x11fc19d84748023) (w 0x11d6243847c83c7 0x121223ec4871231 0x2c0e6447f838a 0x9408a4485801e)))) (q (q (q (w 0x18fe44982c28c73 0x190600480c11221 0x190e184823f0461 0xcaa327c00d018a) (w 0x159427e46938b92 0x14142d746b38656 0x1bd6099895a8dc7 0x1be628883fb0a29)) (q (w 0xedc37ec8bf02e1 0x137e12184de8dff 0x1c0e0858105039d 0x24661e388d109f9) (w 0xf9a4a7c0c107cd 0x1541184953818e 0xcb4405853492b3 0x4400588c89017))) (q (q (w 0xf5c2894971801e 0xeca4bac27712e7 0x1bf603483c70dfa 0xaf248ec2771239) (w 0x106a4bbc287020a 0x1724194497987ca 0x13e441783b092f7 0x25fe0b786b492fb)) (q (w 0x6024c0c97b0be5 0x95427f498380fa 0x14ae162852b0666 0x9d6199824104e9) (w 0x188431a852b0a69 0x1542295c6350a5e 0x159427f44df89be 0x31c3204985865a))))) (q (q (q (q (w 0x261e014841a8c83 0x249a4b8c71712e1 0x741ac4989834a 0x262e07e8416803b) (w 0x118e23184650699 0x1c6a4c6c5410e21 0x81c419498f8a8a 0x14d427f823b0532)) (q (w 0x20ce40d84a712ba 0x25c24c8c1ab0651 0x10624c9c2ed05ce 0x741d8499581fa) (w 0xa6428c401d8766 0xf8c28749978a6a 0x265c29749998a42 0x148e29185108a5f))) (q (q (w 0x642ae499784fe 0x266e1da83b10092 0x102c05983e10bd2 0x9b44b840b3880e) (w 0x194418d83330632 0x6140d281a30e12 0xec4024838a87c3 0xe8405245e9876a)) (q (w 0x1c244c986728ca3 0xf860d2819f07c2 0x25fe06b80fd12fd 0x13e427f839b09a5) (w 0xd3c20c44d3894e 0x2676433846c9327 0x25ec301499f8652 0x17a44cd85dc9343)))) (q (q (q (w 0x268e15081289337 0x14ba4d2c0ed11ed 0x11141ec846b102e 0x255c23543d98a82) (w 0xf6420388890bf6 0x12440f1857f0c5a 0x1c641a984a70ba2 0x138438e83c309d2)) (q (w 0x1c6c2a085490e0e 0x11aa1ecc7110a8a 0x178c2fd83b1088e 0x124620385ef1112) (w 0x234c38783d90e41 0x174618b846687b3 0x10622f7c3410686 0xa7c146436186c2))) (q (q (w 0xf0c270871c8c5b 0x1f9419e852e91a7 0xa642b0861f0c62 0x206c29a823b040e) (w 0x17ec468880909fe 0x129c235895d0bfa 0x1314261870c8533 0x1b4c38a829912ba)) (q (w 0x1c7438c84a70786 0x18bc404852e8987 0x1154269833f0c46 0x14be253829908ae) (w 0x25f40f183850b99 0xe161e184a71046 0x6342b0c80d0651 0xc4434a870911ca)))))))) (q (q (q (q (q (q (q (w 0x17362a88517062e 0x40c35a838509a2 0x105c339834f1316 0x1074214842f082a) (w 0x1c7425383c30a5e 0x13a41b284e10e32 0x1b4c385871507be 0x187e38f871b0e22)) (q (w 0x1b4c38a89570531 0x152438385450a82 0x173435a462f8786 0x17fa386c0fd0206) (w 0x147628e87e5120a 0x1c3420c834f070a 0x19cc304861d03c6 0x10b4214842f067e))) (q (q (w 0xe44253862f083a 0x13a4480834d0e32 0xf8c38587150e2e 0x187c270871d0786) (w 0x151438d872107b2 0x152438385410e3e 0x11a44bf45ff8e22 0xf844aa44698892)) (q (w 0xf44432846908de 0x136427c862b0c52 0x1c6c2a4870709a2 0x40c35a85cd0a8a) (w 0x1524383841901fa 0x10bc339841d0e22 0x133c02c830887c3 0x154411785090a16)))) (q (q (q (w 0xd6c1c288c909a2 0x14bc21483e1069e 0xd942748719094e 0x138438e83c30bfe) (w 0x1c2c38a861f07ca 0x1c1c1ec87210da6 0x1c6c2a0871f0a92 0x25fa1b2c7110a8a)) (q (w 0x16cc099818d0fe2 0x106433980fd0d6a 0x119420e842f0d2a 0x1c641a682990722) (w 0xf7c274890107c6 0x1c8436987150e2e 0x1c74229871f0e36 0x1c6c27087110bde))) (q (q (w 0x18740f1851c8533 0xe441c2833f0c12 0xd34253842d0852 0x13a41f187190986) (w 0x1c2c38a871707be 0x1c7c2a2871b0e42 0x17bc38e83c30a82 0x1c741e18299069e)) (q (w 0x1c6c2a4870709c2 0xf6438885410a8a 0xaf214cc36508a6 0xd4c20343658186) (w 0xf66063864e870b 0x25c21f0c2850575 0xa643894469862a 0xd8608683608533))))) (q (q (q (q (w 0x130e2f485d70b59 0x154226cc35b0831 0xa74147451d89b6 0x7f4297c2c30582) (w 0x19447945b38216 0xd322e6c1830832 0xd32219c4370866 0xcca2f7c43f087a)) (q (w 0xe8c3f542f185e2 0x13a423d45ff87fa 0x18762ae85dc88f7 0x14ea30fc2830585) (w 0x394382462985b2 0x193e4c6871e8c5f 0x5ba314c51f0c51 0x219423846b581be))) (q (q (w 0x147c14085128da7 0xb1441b89248e1b 0x1c1c18887090652 0x11b430185c90a92) (w 0x114c2328695033e 0x19cc4b787110822 0x10dc21d84d707be 0x107438987170866)) (q (w 0x18ba34ac64f0532 0x144c21f8673050a 0x11142ef83d707be 0x10742a484910e0e) (w 0x13a4469871906a6 0x193c14c851b0e26 0x263c38886950e1e 0xabc4ba840887bf)))) (q (q (q (w 0xca42df887b111e 0xf7e1ef87108923 0xcf41ed861d0715 0x2cc20380490032) (w 0x22d444787e9076a 0xf0c23585df0bf2 0x18603080a28bbf 0x11a230ec5d112dd)) (q (w 0x1c442a487070546 0xf7c28d853b125e 0x25ba14cc2990c9e 0x1c421efc34d09b6) (w 0x1442234c71b0a8a 0x2592317c50f12a6 0x15fc2ac464f850a 0x85610a84bc8aff))) (q (q (w 0x13f214cc29912d1 0x205c23646739256 0x1c1e1a184668d2b 0x11a238ac0ed02e5) (w 0x42420b42998532 0xf9420b446987ca 0x1c6614483088e2f 0x13e438dc92b08e1)) (q (w 0x1c7e21084708e3b 0x1fae06280bd0081 0x13fa2f5c5eb08e1 0xf3449488179256) (w 0xf761ee84089047 0x5f241bc4391329 0x37c49d48c9820a 0xf34339892891a7)))))) (q (q (q (q (q (w 0x239607d81808ce7 0x60410980a104e9 0x162429840a18256 0xac06081c891e7) (w 0x249608681829203 0xa5a495c5450e69 0x81c11c839907e2 0x1cba11cc15f02ba)) (q (w 0xb4c39d4297834a 0xfc611683088733 0xc224a9c1a30e5d 0xb4c4cf4955845e) (w 0x1ffc1254957885e 0x4f40a0855c92bb 0x4fc0a1850492d3 0x440078894827f))) (q (q (w 0x143a4b8c00b0e62 0xf9a4bac3ff07ee 0x3843fa497d87ee 0xfde1fb894e8feb) (w 0x25c24a7c8b70765 0xbb419947318e62 0x1c8a4bfc26d12e3 0x202a4c5c72d0a92)) (q (w 0x1252405c25f094e 0x82412c535104a 0x86056821b06fe 0x14424c6c8091035) (w 0xcca28fc2810a3e 0xbb4398498f836e 0x4cc0b8499585ce 0xec41ca84f8934f)))) (q (q (q (w 0x188430985e5077e 0x10ec34143bf8fde 0x1a4227cc2c90b12 0x79412649a98346) (w 0x16ae2d5824c9357 0x732440c8810659 0xdd41b149ad817e 0xb024d7c41b082e)) (q (w 0xb2444049b183f6 0x43408386ee9103 0x26d60d586809367 0x5f227cc4f90e5d) (w 0xa3c15e49b7820e 0x14bc10081db0416 0x26ee18285109373 0x1f3a4dec2610ca9))) (q (q (w 0x97c48a49bf919a 0x1ffe3ff8248922b 0x27061bd83770831 0x270e2df887b0559) (w 0x24bc151832f05e9 0x9c29749c58a76 0x10744c949b99372 0x42c08288629327)) (q (w 0x1c0068114938f 0x2726275879c822b 0x26b24e3c9c70305 0x272e16082bb0216) (w 0x9224e6c1eb0f71 0x3e437749cf83ca 0x21ec15849d181e6 0x17402f88dc93a7))))) (q (q (q (q (w 0x4dc065815c80bb 0x4de28d894680bf 0xa7c26783030515 0xe7e26b8551073e) (w 0x31c1cf84330c5d 0x25d428d85110a1e 0x122c30e828a91bb 0xe7c4ba88dd03c2)) (q (w 0x146c288850f018e 0x122418a8484873f 0x24bc29b8855053a 0x143c063839f0a76) (w 0x192a1cfc51b0a22 0x196a30ec06b00ea 0x187630e86bf00ce 0x13fa46ec3530769))) (q (q (w 0xf0c38e49d5878e 0x27364e6872e8e3b 0x253e1e1894f08e1 0x195a4ebc0ed0811) (w 0x27663af86bb032e 0x1a72476c8ed0531 0x276e3a086bf0262 0xeca4eec0ed1275)) (q (w 0x158c2f049df8786 0x203e1a9880f0ac7 0x27863ac80750d75 0x1f34007800b0c09) (w 0x3c00586dc93c7 0x22c0c049e58e96 0x444f249e781f2 0x2c00785d893cb)))) (q (q (q (w 0x27a636380110d8e 0x2c00780110dc1 0x22c37049eb8ec6 0x3cc0a9818293db) (w 0x27b604389ec93df 0x1b82090c1210301 0x1d6a4f8c15302aa 0x260a4f9c76506a6)) (q (w 0x22dc23849f58366 0x27de1fc83e6916f 0x15424fcc0c30585 0x82c12949fb88ce) (w 0xf343c649fd8422 0x54c37949ff878a 0x1442500c74702aa 0x10bc3404a0388fa))) (q (q (w 0xf3440c4a058f66 0x116434c4a078352 0x22d41d94a098e8e 0x28361c383b29417) (w 0x26ba507c149136d 0x54c4db4a1187ca 0x20c0438012936f 0x22c0c14a138116)) (q (w 0x285e0fc82c2942b 0x286617482ef0015 0x286e4d680950305 0x287627084e308f1) (w 0x48a2f6c5ed07b9 0x3e401d812b11c2 0x287e109812291c3 0x1ee03f807b0bb1))))))) (q (q (q (q (q (q (w 0x14e429d837b0951 0xdc400b80349443 0xdc61e1846e802f 0x97c511c4a709f5) (w 0x101c44b83b0944b 0x289e4398470912f 0x28a636785410d85 0x1b0a515c5450d95)) (q (w 0x12fa516c6b90a92 0x1b0a25fc50109c6 0x14fc3674a2b9456 0x28c61088500945f) (w 0x24bc365851b145d 0x14fc3654a2f89c2 0x11643614a3389c2 0xca42e3886508da))) (q (q (w 0x1aec33786910356 0xb1417782f3062e 0x28d620e84b70a72 0x28d428d8a330d9d) (w 0xc4c4f48a2f0d8a 0x1b3e2a186ce945f 0xd32517ca2f1459 0x10cc4be43d587aa)) (q (w 0x21ae435824c9467 0x1a0a51ac2df0a79 0x1f0251bc421084e 0x28de51b868f0846) (w 0x28e63ca842f0cfd 0xcca51dc42f0cdd 0x27e44644a3d85b6 0x28e43d149f9820a)))) (q (q (q (w 0x20b42494a37946e 0xaec05f828e905b 0x10843b64a398582 0x5540a988aa947f) (w 0x1ad2520c10f109a 0x4431946b5830e 0xba43e38a19001e 0xddc29e4a1985de)) (q (w 0xd4c49f4a43882a 0x192c0d686c4948b 0xf0c3944847908e 0x9b43984a478e6e) (w 0x6944344a4984d6 0xd041a3844090d3 0xfde20883f69497 0x2652208c4890951))) (q (q (w 0x211c4ec44a985ba 0x25fe0dd897e908f 0x121200bc205002d 0x3e44fa42058022) (w 0x26560888a16890b 0x271a27cc32309f1 0x10dc52149c7909a 0x16ce00485b293b3)) (q (w 0x23824fac8cd1441 0x1c48b48e183b6 0x238600488e0922f 0x255a48bc1b7122d) (w 0x1ac1da49578356 0x279250bc353078a 0x944c349e58e96 0x28861a98494930f))))) (q (q (q (q (w 0x27d2521c51b0a71 0x5244644a4d8a36 0xb040fd89f4949f 0x29460cf869a93eb) (w 0xd9608283651191 0x1442529c0fb02f9 0x7e40e44a55893e 0xaa429c49cb9396)) (q (w 0x19841e3878294af 0x3c008862694b3 0x14d23e7c7cf0016 0x40c15e46958d2a) (w 0x193c10483e094b7 0x3c00881ce8c9f 0x81252ec4870016 0x440e4427d84fa))) (q (q (w 0x172530c00f14bf 0x57c0ae80cb019a 0x32e13689e880bb 0xe0c0afc47b099d) (w 0xf8401582bc88f7 0x9f415e4a63850a 0x14ea015c02b03e6 0xb0213ec52507fa)) (q (w 0xaf2292c027004a 0xd4c35f4a658212 0x2ce1a980b294cf 0xb3421380e50aa9) (w 0xb641718a5c8aab 0x29ae154894694d3 0x19c2536c2f50a75 0x2c342800f0022)))) (q (q (q (w 0xf642894a6f8d0a 0x3c005863287b3 0x72a538c7c70022 0x1b9a539c0110016) (w 0x1e1c008800f0016 0x1e240f587288f0f 0x1d042a3878a94eb 0x29e63fb824c94ef)) (q (w 0x1a823fbc7f70925 0x29ee0b888450262 0x29c253ec53f0ea5 0x150c4f24a7f8a7e) (w 0x22c44f183111503 0x26fc0088a5d040a 0x26fe18c831b0a52 0x2a0e2a385430fb5))) (q (q (w 0x29f65418a7d0e9d 0x12dc52184e10622 0xe1c3d249bf937e 0x135453f4a838f06) (w 0x3c008800b0c0a 0x297424582051162 0x26fc17482ef09ba 0x14fc2708a188917)) (q (w 0xc4442a88b113c6 0xba41778a5d05be 0xc744fd44dd937e 0x44246834b0692) (w 0xba4177848b09ba 0x37c33f448b937e 0x7ac30844dd81da 0x122e18d848a8c23)))))) (q (q (q (q (q (w 0x185c37984590ddd 0x4400586f290ab 0x67c32349fb801e 0x3843954a198346) (w 0x198226ec4dd0cea 0x4a0c7c18f0326 0x1edc4fd4a7f801e 0x278e00889e293f7)) (q (w 0x2a1639d81eb0fad 0x2a1e1b88075103d 0xac21dbc075076d 0x18945124a8981da) (w 0x145c48e462584be 0x2414298884f0926 0xcaa48ec80910da 0x9e41594a8b84be))) (q (q (w 0x3dc08081ca951b 0x2a4603a8782951f 0x1e92549c0751195 0x19c4634a958a92) (w 0x16c43184a9784ba 0x123424485368b63 0x23fc3f387688913 0x23fe10882728c63)) (q (w 0x2a4052821304e5 0x2a61428512814b 0x84e164887f1229 0x9ce23e84cd0461) (w 0x264243fc5490f25 0x15043c94a998b92 0x93402382249537 0x10b41e04a9d8492)))) (q (q (q (w 0x92c00d81ee8783 0x5242c94a9f8492 0x2a8618a800e8b27 0x246a418c39b1061) (w 0x4c434f4aa38296 0x275613189d4954b 0x2a9e28a86f907cd 0x1e72554c0eb0aa5)) (q (w 0x21fc3a14aab8a8e 0x2ab63f8817090ff 0x2abe3a185430f41 0x1e52434c45910d1) (w 0x6d44b84ab1834a 0x2ace1e1881892e3 0x124c24b83690961 0x12c60738aa886d3))) (q (q (w 0xe7a554c0650499 0x1b42824ab588ee 0xc7434f4ab780e2 0x2aee26e86c09573) (w 0xf5255ec83f0495 0x26ac16043d387a6 0x216c2df80d71026 0x11643c943d58656)) (q (w 0x2aae55587429357 0x85255fc0f510c5 0x8564508a4306f6 0x2682560c477132d) (w 0x12945214ac3858a 0xa7c15182ba958b 0x211603a8844958f 0x9ea564c2cb0651))))) (q (q (q (q (w 0x207c23846e38dc6 0x2b2e43d8852903f 0x51e002857b028d 0x5cc2bdc83f049d) (w 0x272566c21f107f 0xce42064035806a 0x2d4371409d866a 0x22444ad40b5838a)) (q (w 0x111449a489181da 0x2b3e033885a926b 0xe7a568c35311d1 0x974567450d8a1a) (w 0x196c1e1866895a7 0x4cc49b49ff93fe 0xf3421087e0926f 0x1eca56ac46f08da))) (q (q (w 0x39447b4ad78842 0xdec2204ad98592 0x2b6e29d853907fa 0xe6641083990ce9) (w 0x208641089030cf1 0x101426e80e50cdd 0x2b7603a81729207 0x3c5394adf81c2)) (q (w 0x1eb429f87b094e7 0x2b8e2a0876a95c3 0x2b96008800f02ad 0x1f6e2a085450fb5) (w 0x2b82573c25f124d 0xc4c4fd4ae18fb6 0x12c42d64ae9862a 0x159427d44b180da)))) (q (q (q (w 0x2bae2a2879c89f7 0x2d2571cae30eb9 0xc4c5504aed852a 0x24de22c89369543) (w 0x1eea577c5450d51 0x168c1274af18a8a 0x275c44587148b47 0x278e3e689e29117)) (q (w 0x2bce12f83c3144d 0x2bd63ef85410f5d 0x1e3e3c085410f1d 0x1e2a57bc5410eb9) (w 0x1d9a57cc7810a8a 0x2bf63ae8afb8a8a 0x238a57fc459124d 0x194a580c25d00d6))) (q (q (w 0xca412e866b0596 0x97c4b14b038656 0x2c160e482ba92c7 0x1f1a1eac25f07a9) (w 0x205c1b84b078a7e 0x2c2612f88178786 0x2c2e35581330f5d 0xdc4586c8671075)) (q (w 0x18362f3860c961f 0x2c463d785450fb1 0xdc41cd84c50715 0x174a1cdc96313be) (w 0x1a82262c46108be 0x15143bc45d395de 0x18342374aef8ee6 0xf444d34b138c06))))))))) (q (q (q (q (q (q (q (q (w 0x1e942a48746962b 0x2c662a4865e962f 0x237258dca790929 0x267a435c1eb10d6) (w 0x1d724cfc4210596 0x297258ec73d0a92 0xc045564b1f863e 0x2ab619588e30b7e)) (q (w 0x794590c2c50581 0x1cb2591c24d065a 0xf82592c79301da 0x112449a4b2783ea) (w 0x2ca61898a5c926b 0x1136226893508d9 0x1e8249ac1cf154d 0x4453f4a9b9536))) (q (q (w 0x5143914a7f8016 0x1d2c2a487a89657 0x3460688122965b 0x1132582c1cd1609) (w 0x15243d94b2f8332 0xb5c13f8a5a9663 0x16d62da82b29667 0x1922263c4c70765)) (q (w 0x1f5a59ac1a5035a 0x3d42ec47d7942e 0x11e40fe81ce966f 0x22d444780b29673) (w 0x28860f58a208167 0x2cee16584210a69 0x1e4a495c92b0e59 0x219c1b84aeb95d6)))) (q (q (q (w 0xb2c3c848678656 0x10745734b3d8e52 0x2c008861695cf 0x12cc29c4b3f801e) (w 0x44303453985e6 0x1a725a0c00f0016 0x1dcc4154b43834a 0x101a415c7a70dda)) (q (w 0x188444780b307d6 0xf0c25385df09fe 0x1e921f5c3530842 0x217434d45df95e2) (w 0x2d1618b869a90bb 0x63434d4b47831a 0x2d2e0c689369693 0x1b822bac5750b59))) (q (q (w 0x63434c4b4d82a2 0x1afc46e86c8969f 0x634098817096a3 0xe1c09986fc8263) (w 0x1aa403a81308dfb 0x4c63a7878b0d96 0x1a8403a818d14f5 0x2d4e3a287810d86)) (q (w 0x2d5618d831914b9 0x2d5e22c886f134d 0x2d663aa85470fb9 0x2d6e36585470d71) (w 0x2d760c681970c91 0x1f3e18d83190f9d 0x2d7e3ee85450f65 0x2d863e885450f55))))) (q (q (q (q (w 0x15a445a84c70495 0x22ea263c6030bf2 0x2d443604b638622 0x17e41e888b502e2) (w 0x269c5a94b658c06 0x1c8c2a3873496cf 0x2dae07d82c096d3 0x268e08189a314b5)) (q (w 0x26a65ae89a90c95 0x2db63a080750d71 0x19524dec9bd0ea1 0xf0c5ab4b199632) (w 0x2d9e5b3869896df 0x1a8a5b8c54916a5 0x2a943a14b738312 0x19245ab865e954b))) (q (q (w 0x1aac5ab87ae96eb 0x29ec504846e96ef 0x16a42b3886516a6 0x2dd45bb8261049a) (w 0x29ee30e89ff145a 0x1b0436483eb0da1 0x1afc35886bd0d9a 0x2de608e82c096ef)) (q (w 0x2dee34581ab0ed1 0x1d4e2a085490ea5 0x2df60cc81930cf1 0x2dfe34085490ced) (w 0x1d4c3a285430f61 0x6640d5866e8ea7 0x19dc422866e9703 0x1eba5c1c67d0d02)))) (q (q (q (w 0x1a32597c79f165e 0x11325c2c6810a82 0x1bba226c0e10846 0x2e1e008800f0016) (w 0x2e263a685490f55 0x1a045c5c5450d11 0x64c0c6866c971b 0x19bc0cf8690971f)) (q (w 0x3843cd4b8f971e 0x2d063e58b409723 0x2b7c5c9c3c31039 0x2e5e2a38676972b) (w 0x1f4a5ccc5470ea1 0x2d942384b9b86a6 0x19f42178790973b 0x2dbe03a8b6e973f))) (q (q (w 0x1252367c6cf0d71 0xd4c2538247848e 0x13a43648b5116ee 0x151c2a188b50fde) (w 0xf0c23885f916b6 0x1b4435c86bf0d9a 0x1ea45c344958d82 0x2dde4f2854916a3)) (q (w 0x21145c3c42f0ea9 0x21165028b9f1706 0x25425c1c4a71045 0x198c53f4951836e) (w 0x19b40d486488cc7 0x129c3b24a199432 0x1ae45b68b6694ff 0x2e1e5c3867696cf)))))) (q (q (q (q (q (w 0x9ae135826f1681 0x200a137c301049d 0x11b42378b9f0786 0x65c0d4866e9743) (w 0x192c0c986469747 0x1ac32f464b9746 0x9841264ba38f02 0x2e963d7865f1746)) (q (w 0x1f5e33587d70f45 0x2e9e30e89ff103d 0x11025d4c2051161 0x290c45089750976) (w 0x11045aa89748977 0x25d652188a106f6 0x22ea5cccb990fb1 0x2e543d78bab89c2))) (q (q (w 0x64c22684230f02 0x2eb627588ba972b 0x9448f4b95972a 0x2e561888b94975f) (w 0x2ec63a685470fa1 0xb0420d802f135d 0x5bc03a89da9767 0xd1c2214bb582e6)) (q (w 0x42408881ce976f 0x253e03a894e9773 0x14be29781fd1155 0x207e03a83c3103d) (w 0x2eee2fc83c51415 0x2eaa1aec35d0831 0x2c52f4bbd8622 0xc641474a5f801e)))) (q (q (q (w 0x2f062708b58977f 0xb045e1c3f70a1d 0x290c450849b0932 0x24dc34e449b8a36) (w 0x2f1641e83c30f02 0x1fc42fc846d08e2 0x2f1e06b831d176a 0x110a5e4c387129d)) (q (w 0x106c1ba849d1332 0x2f0c4504bcb882e 0x24dc3d54bc38a36 0x15243c04bcd8d4e) (w 0x2f461e18bcf8e82 0x1f843d98b6f0d5d 0x24c43a84b6f8f22 0xf445b88b6697a7))) (q (q (w 0x2f4c5e884710c06 0x2d9e5de8193063a 0x105c20d83750885 0x2d9e5d68b6686eb) (w 0x28125b8c2df16b1 0xf0c0b983d11626 0x22844018b9f00ea 0x1f3a589c0d7083a)) (q (w 0x2c4c3e7c2df05b6 0x10744508b589627 0x13ac5b88bd189d6 0x23044224b139626) (w 0x106403a83c3069e 0x21164018a37173e 0x2112460c41d1142 0x2f4420e88c105be))))) (q (q (q (q (w 0x2d9c2178b130f9e 0x1f3e5de8193022e 0x21163e784e914f9 0x2d445a08bc914e1) (w 0x19045df48c18f0e 0x9145e382bd1766 0xc6c54089e29627 0x2abc58982d505b6)) (q (w 0x2594004828e85ab 0x149c51c820f0402 0x1f8a293ca350a76 0x149a4b2cb870a86) (w 0x1074217896505be 0x64c08b824505aa 0x21143e78bbd172a 0x1ec449b86ac85ab))) (q (q (w 0x21162758a7c8a4f 0xb5249bca090e89 0xb5618887cf108a 0x28b23e7c4e916b5) (w 0x13845ad42d585aa 0xb5618882d4908b 0x802478c4a711e1 0xbc100435f86be)) (q (w 0xf8c10689a292cb 0x268e08184170582 0xbc216ac2d516fd 0x228410a8a4d16f2) (w 0x10ec31742f185ba 0x146c1788499087a 0xbc616e8a431142 0x2dba21ec48b1781)))) (q (q (q (w 0x2d64357818d09d6 0xb5418e843d05e2 0x18be21088b6887b 0x128420e831b1181) (w 0x40c59982c103ea 0x2e4a250c4ef05ba 0x1f64098878b0842 0x1952098c5471556)) (q (w 0x95413083330376 0xf0c2108471098e 0x1d3c3a08b6d0e86 0x13bc25081310ea2) (w 0xb5416e831d09d2 0x1e1a098cbab087a 0xccc491831904da 0x18745ce44a18376))) (q (q (w 0x12864ed84a113fe 0xc6413683c304d5 0x6ec2fc833308e2 0x9ae5da8ba70fe2) (w 0x180c5b2856904dd 0x9b4102426f88e2 0x6ec3e583331246 0x79413789ff0786)) (q (w 0x35c15e82c104fe 0xc74250807504d6 0x4c45d582d505ba 0x161c46884d284d7) (w 0x1d45b2817106e2 0x1e5c3bf879b0786 0x1084552879f0ee2 0xc741358429085a))))))) (q (q (q (q (q (q (w 0x13040988bab087a 0xdc100426b89d6 0x6ec199812304da 0x7941f182a114f6) (w 0x40c52d82c11766 0x2372137c2dd048a 0x1d343a183c30c5e 0x9ac3a8874116da)) (q (w 0xb5418e84eb04de 0x4c60988bab087a 0x1062135c2611045 0x40c16089a306be) (w 0x4c609888ba84ff 0x1a9418c826d167d 0x6345ae83331246 0xb7418e8131030a))) (q (q (w 0xbc2098c75305aa 0x1f3a178c2dd137e 0x9fc137435f8262 0x91420e84210d82) (w 0x125213fc6d105ba 0x2d6c2a484eb04de 0xc74178884504fe 0x4c41af86b905aa)) (q (w 0xc64065426f8d9e 0x32e0dd83330636 0x4c406589a904dd 0x32e18e82d505ba) (w 0x32a098c6a5167d 0x5644e340cb8622 0xb0410080070a4a 0x6ee4bb8405021e)))) (q (q (q (w 0x9be34584230f3d 0x1a8213fc10b1305 0x1fac45542d58a92 0x27e2178c053012a) (w 0x6021afc0090402 0x10f6087835f1372 0x1256335806b0f21 0x240a250c2450c61)) (q (w 0x6c455144c78556 0xf6614483d88c63 0x2b4a241c4831061 0x65454b46a5832a) (w 0x6260c486fc832b 0x218202ec19b00b9 0x6345ab46cf836a 0x1d3e3eb87908dfb))) (q (q (w 0x1e2e08581050395 0x1e5e32f84590c91 0x19543ebc2611705 0x1fae3a8874d0eaa) (w 0x282411c3110ea5 0xccc20e8a3701f6 0xd4c12383ea8143 0x199432d84a711ba)) (q (w 0x197433486590c9a 0x285c3c6424793fe 0x23c43cd43eb8fa6 0x8745aa464d8f3e) (w 0x79410f8033099e 0x934125809b0706 0x1294268806b0766 0x9ac13086730f12))))) (q (q (q (q (w 0x180c2b9856911e2 0x17f446885f9116a 0xfac197833108e2 0x23443a782470c9a) (w 0x17f42a488b50fde 0x1fac4ff84710bf2 0x130427484eb09c2 0x6142818a3716c6)) (q (w 0x208c18881b5036e 0x132423c40338196 0x25d456d84bb12de 0xcc16f849b0a36) (w 0xce41180cb036a 0x88c1c5859d0b31 0x92c1ca835503de 0x1ac1d983b5049a))) (q (q (w 0x28dc16e80a0843b 0x88e1368a3c8143 0x9d450c820916d5 0x87213ac31d0666) (w 0x9ac3398789095e 0x19341f5826111e2 0x23442a4874f048e 0x17f42b488b50fde)) (q (w 0x1fac23886030bf2 0xc7450c421d93fe 0xaac10e827505ba 0x13ac18884c10a06) (w 0x2d8c27080a109d2 0x91406580331046 0xc6c1118b768143 0xcc18c83110142)))) (q (q (q (w 0xccc24d82148143 0xcc05082df0916 0x152450240339046 0x1ecc47887ae8143) (w 0x152410ec7ab0cbe 0x1fac23885fd11a2 0x2845c3424793fe 0x13a418882470143)) (q (w 0x6dc0c28b6309d6 0x91e5de80cb036a 0x213450d83b90835 0x2400680c3018e) (w 0xb7c15e8311051e 0x9d60db8319021e 0xb0413a849b1499 0x91412382df0916))) (q (q (w 0x91e0658033021e 0x10f44dc82db06c9 0x4213ac10f0302 0x88c16e83750696) (w 0xbc41b280c50636 0xc4413a85b30a5e 0x5f40c080530632 0x14944554223821e)) (q (w 0x5f40c0805306ca 0xc740ac4275821e 0x43c0be818100a6 0xf945e5835e851f) (w 0x43c1118311051e 0xb7c13a82dd05b6 0x32c019824704ea 0x12942804033848a)))))) (q (q (q (q (q (w 0x13fc41788dc8197 0x91e53386c88447 0x237213acb970d11 0x18c4379428f8bc6) (w 0x57c275838e85bb 0x1b340c386aa85e3 0xf741a987aa865f 0x2743b843318816)) (q (w 0x1e742138688813b 0xd7e14181cc86ab 0xd963a184210e8d 0x1b121cac4211319) (w 0xee64d4866116e6 0xf763aa86950e8d 0x1a8a197c32f0d15 0x209c0ac43eb830e))) (q (q (w 0xcc58b415982fa 0x2d8a21ec3110532 0x10f621e849b89da 0x1f843cf84210f79) (w 0x99e1338332895f 0x25aa297c28314c9 0xffc1ba4573869e 0x11a414381090a26)) (q (w 0xb4c40543ff87ca 0x1b8430386710b3b 0x2e0435d45b38bee 0x834100464d96fa) (w 0x19ce0d486568cb3 0x202441d8a7f0a69 0x11c430185fb0b92 0x27b40d68a128d2b)))) (q (q (q (w 0x1cf40d586768e87 0xa14487891e8e9f 0x20be0d888c88fd7 0x20c614181091221) (w 0x3d446788930c3d 0x224e0d98594908b 0x251245bc1031155 0x11e455348c18106)) (q (w 0x17b2481c94d119f 0x20c0df45ed88b2 0x7c44fe83e0921f 0xc4c18a805315ca) (w 0x248e142822b0612 0x1d6c3b585ed0eb9 0x240e142890292eb 0x1b84318869b12ea))) (q (q (w 0x35c4f88105021e 0x1dac4a68afc931b 0x2d2c3ae476b95ee 0x1dac4d1c1510d36) (w 0x35c33c842f0dc2 0x11343ae476b8d76 0x1aec3b581090eb6 0x129c1358657131a)) (q (w 0xa6433c842f0eca 0x26363f58ae28ed7 0x67c5a2476b8ed6 0x22a23b5c6790ed6) (w 0x22d43ad88450b9a 0x9ac310841d0842 0x6cc32b83cd11e2 0x27c407d8a530306))))) (q (q (q (q (w 0x2d122e6c765094e 0x1b844d1890312ea 0x263406b810301ea 0x173614c85cd0d76) (w 0x10843ad81031319 0x2d1c35d45cd8b9a 0x2d324bac18514a6 0x1aec0c6869b029e)) (q (w 0x17344ba898d93e2 0x191a2e6c43d0ed6 0x129c405826b05a6 0x20a416986948ed7) (w 0x1a02414c76b0d0e 0x1a3633f868d0bda 0x19b2481c00d1205 0x1a3640582d30d1a))) (q (q (w 0x1e6c35385ed0f55 0x18c4481868d0faa 0x10f406b810f1052 0x60c03c88288bdb) (w 0x173414c843d0bda 0x14b43f881728bdb 0x1a3612f83c300ea 0x2d2c4bac3170cd9)) (q (w 0x202c169866f0d02 0xc5c5e649a381ae 0x268e06b89a30d92 0x26a640582d31709) (w 0x1e2429f84eb0fa1 0x1f5416986950786 0x268c3f589a90d0e 0x173414c843d0bda)))) (q (q (q (w 0x13ac5e286be8a7f 0x2aa2f6c0d7020a 0x6f447f82f9042e 0xf0c2f681830572) (w 0x92423881e5077a 0x171c032881310ca 0xcac49388e30b7e 0x8a410f83171052)) (q (w 0xa0c32183090626 0x97c21e853f0b66 0x1a02055c2990b9a 0x14fe337866d1696) (w 0xb4c4058bcd0d91 0x15043ea453f8a7e 0xb4c40585ed8f56 0x14fc06b87eb170a))) (q (q (w 0x1a5614c815502a2 0xb4c4058b910d91 0x54c3f5853f170a 0x16cc41880bd029e) (w 0xa6421e80ab0d2a 0x25345c540ab8b9a 0x14fe2178a05170a 0x19bc29f812d1001)) (q (w 0x10bc12f80d7021e 0xc5c0df453f946e 0x16ce0c1817d00f2 0x1a561da88b50a59) (w 0x2e123eac3c300ea 0x19c429f87eb085e 0x2ac2178a371062 0x25d2055c5cd0532)))))))) (q (q (q (q (q (q (q (w 0x173405581a50356 0x2244ff8a268157 0xc2410f88e28a7f 0x17dc3eb80129003) (w 0x19429f88010506 0x3ec52981830366 0x1e0229fc29904be 0x149c2a08ae109d6)) (q (w 0x240c293ca290d1a 0x35c055853f0206 0x14fe18b82990b9a 0x234440d88f91449) (w 0x170c2e284531012 0x97c3ebc32b124e 0x206e3f582990bda 0xc2229fc5cd0a7e))) (q (q (w 0x206c07a81cb135a 0x14fe05585cd0a7e 0x5bc23883c30d7d 0x16fc2e387f110ca) (w 0x2a9c23c832b09d6 0x35c0818527050a 0xaf2293c00d04be 0x17b440582c5060a)) (q (w 0x5540a885270fd6 0x4b405585cd0532 0xa1455345278a7e 0x55e18b81569037) (w 0x17b2414c0fb01ea 0x97c41487eb0fae 0x173429f85270532 0x240c54d45278156)))) (q (q (q (w 0x13ac3c7453f8206 0x13fc414c3c30faf 0x2b842e284a711a2 0x14fc3f5832b0bda) (w 0x2ac14c85cd04be 0x20ea29fc5270842 0x2c1c3e645ed9642 0x23e60818abe8f9b)) (q (w 0x16fc15c8813139d 0x87c539832b05c2 0xc241898799062a 0x23e445582831062) (w 0xa642e6825f0a7e 0xae629384210156 0x14fe2a289c90efd 0x40c36087930d1a))) (q (q (w 0xc14488479981ae 0x1e6614c81550f32 0x1fac45588311535 0x108415c879911f2) (w 0xae605585cd0a4e 0x2ac52983170d21 0xae40cc81a5030a 0x54434840ab8b9a)) (q (w 0x3ec59b452782aa 0x54c0a686168f33 0x1a440a785d88c2f 0x66405585270c2e) (w 0x2ae2e682b9034a 0x1aaa15cc90315e9 0x1b343d78b4b062e 0xae606b82b9021e))))) (q (q (q (q (w 0xae4293c7eb15e9 0x1b3215cc0ab1006 0x40c07d84af165e 0x149c21e876901ae) (w 0x255a15cc0ab0572 0x1ffc19545cd907a 0x1a2c07a85268fff 0xae430383170b9a)) (q (w 0xae6055843d0ed2 0x2d2c4018103095d 0x1ebc57a87eb01ae 0x5540a886cd0d56) (w 0x181c05e85269007 0x2ae05582b91006 0x28440582d316fd 0xa6421e8b1d1712))) (q (q (w 0x2eb45e740a18156 0x3ec58e8a2d0d1a 0xa6421e80d70142 0x10bc5bf40a18156) (w 0xb4c58642b98ed6 0x1fec34384710a4f 0x17242f642b98572 0x17b614c87ed0c56)) (q (w 0x17b43d588690d4d 0x9340f282b9035e 0xa6458e852d1026 0x2244ff87e700ca) (w 0x10f40be818300f2 0xae638d84fe8113 0xae41e184eb179d 0x17b6253825f1176)))) (q (q (q (w 0x28b45d687d5179d 0x108443f8419069e 0x1a3612f85ed083a 0xa6421e8b1d1712) (w 0x22605580a10112 0x28b4529891b0c8d 0x2c740d681990356 0x19cc33c40a1830a)) (q (w 0x614529891b0ce7 0x10f405080888e37 0x10f458e40898156 0x152437740a18156) (w 0x24dc493476b8dba 0x33c0dc81228fab 0x117c110882a819f 0x152435089890ffe))) (q (q (w 0x79432c80cf0faa 0x1dac14380f5057e 0xa643a98b1916fe 0xb4416783c90796) (w 0x9ac15c82c505a6 0x129c12f80cf9016 0x11a43b541b98532 0x1074210887f0ea6)) (q (w 0x2240558b890372 0x23243b541b98142 0x1e640be4221945a 0x88215fc6710bb2) (w 0x2840dc81850332 0x19e2044c0ab0112 0x60434d80fb033e 0x28602981850296)))))) (q (q (q (q (q (w 0x1a520dccb490d75 0x2f3c58c89ff00d6 0x6041a78bad0366 0x2dfc081868d0832) (w 0x1074210842f10fe 0x14c12f8b890bda 0x2ac0448b1d0532 0x105c43f4221887a)) (q (w 0x129c067841d0842 0x1dac5c480bd018a 0x2c74110829904be 0x33e21e80ab0112) (w 0x8860a580fb0cd9 0xb3e51680530302 0x28b4168c9130ed5 0x6940cc81ab059e))) (q (q (w 0x22458e80cf030a 0x2f4a044c0ab087a 0xdc2044c0890156 0x2ae3c9869f08b2) (w 0xa14067c4ed15c1 0x22ea167c22b0612 0x22416783cb89da 0x11a61f18512859f)) (q (w 0x5442f6c923019d 0x251c3ed465982aa 0x121c24687a909da 0xb3c1e586598cb2) (w 0x22dc33842cf8112 0x8b414183088d1b 0x150440d86048d2b 0xc22302c1cf0dde)))) (q (q (q (w 0x18ca3ccc1cd0396 0x1b7636e854709da 0x7540eb811705f1 0x1b72346c68d160a) (w 0x7c453947998f32 0x251c060848d0c3e 0xc5457087d59272 0x1a54184831308f2)) (q (w 0x1f321e5c3cb0506 0xc540f88a730faa 0x187c184831308f2 0x187e08482830d2a) (w 0xb3c04483cb0f31 0x1a3430286dc8797 0x33c23e89388c0b 0x11cc31d46dd818a))) (q (q (w 0x145428b81e5058a 0x1d4c28982c3057a 0x31436e8b89094e 0xf2c30280c3017a) (w 0xb3e044843d059e 0x6e40d281990d21 0xafa302c3170373 0x6642ec42bf8356)) (q (w 0x18ee0dc898d029e 0x1f623ccc1991639 0x1f363a8854709da 0x1f3432c86dd0c0d) (w 0x22616780890796 0x15043aa89030fc5 0x2bfa1e5c7b30a92 0x2114357825f146e))))) (q (q (q (q (w 0x1d5434a83170e42 0x189c3d98b5f0a92 0x2243b687e10796 0x25343f143cb887a) (w 0x2d7c2a485410eaa 0x187c41846958f66 0x1f3659887548c3f 0xf2c34a86270c3e)) (q (w 0x55431343cb8112 0x2dbc390461f82a6 0x2d7c32c815109d6 0x189c36e88448cb3) (w 0x1e8c226868f0cb2 0x1ecc1e5861f0da2 0x1b7441847218112 0x1b4439086590c4e))) (q (q (w 0x1f3404483cb0c3e 0x18c431343cb8112 0x1abc33586d1149e 0x6140d281ad0332) (w 0x10f4044876d0796 0xf2e0d78a528113 0x2b8232cc4e10111 0x13843b346dd89c2)) (q (w 0x40c4ab86888e43 0x190c354890308b2 0x1fac39084e1062e 0x22421e828509ce) (w 0x2eac04447d58a8a 0x22436e87d50fb7 0x1a0450288b88fab 0x251c48185170206)))) (q (q (q (w 0x1fac2708a1d0c86 0x1b743ed828509ce 0x22421e87d50eba 0x1f6e0e686428fab) (w 0xe023f1c9f30eb1 0x218a1c0c4b9007e 0x1b7404447ed8d1a 0x206e27389109007)) (q (w 0xe0428082710c9d 0x9c61d6834d0972 0x28121c0c58b1455 0xef41c0842f1716) (w 0x40c1fb841304e2 0x152c40d8ae501ae 0xaa42a68923062a 0x164027815502a2))) (q (q (w 0x31424683e70d1a 0xa1449c89470df2 0x1f540968089087a 0x9c645d84791006) (w 0xe0606180c50a29 0x191a138c65904e1 0x246c1d6c1ad0356 0xef60c2871b01f6)) (q (w 0x5f41de82bf0dc1 0xafe0c2816b1192 0x26340aa81a50c2d 0x6940d58220877b) (w 0x61402980a10302 0x6e40a8863a8143 0x12e63cc8a2c8443 0x9c421e82bf0c0a))))))) (q (q (q (q (q (q (w 0xef405082d0857f 0x12e2050c185087a 0x28421e82710442 0x195a050c271057e) (w 0x9c659a869b0346 0x28604484e70141 0xafe36381990ec5 0xb4605086950c4d)) (q (w 0x200c143863f12ed 0x22427382d1020a 0x1e8c226868e820b 0x1d52226c831108a) (w 0x6643d9844d0a92 0x2843b681050da2 0x22427382d1087a 0xbe0178418820b))) (q (q (w 0x1452168c52108d1 0xbe2143c28707ca 0x73458282c301f6 0x7260eb81d50392) (w 0x75e41d825f10ed 0x11d40e78bb912f1 0xa140aa88a4889b 0x131c55d44699482)) (q (w 0x131e0f5884e88eb 0x154a302c10d1305 0x230209ac1350272 0x131c3e9413981fa) (w 0x41c38b44c78e6e 0x189e07c88ea8c2f 0x14ec497890b0a21 0x77417a88cc8c77)))) (q (q (q (w 0x554303463f83c2 0x1f2c1a6464782a6 0x196641087248c9f 0x1a3601480250831) (w 0x43c426841906c6 0x1a0c0c786c48d2b 0x6643ae418f8c96 0x1d640d6865a8c97)) (q (w 0x6b43ae465b8f06 0x192c36146c78cbe 0x1b0c0c586a08c97 0x19e40c386ba8e2f) (w 0x64433641878d36 0x1e664da875c8e37 0x11ba3e5c10d1359 0x1f561e2806b1776))) (q (q (w 0xeb434181a70cc1 0x200e0d586f2875b 0x230a40dc64b0f49 0x602415c3c510de) (w 0x20c61b181610d1a 0x2e82422c3e50515 0x1e0c35f867d0326 0x1a54418841890d3)) (q (w 0xb9452d4695821e 0x21de244890c9063 0x143c28882e91089 0x1c6a174c9410a76) (w 0x5840c0453b8316 0x1eba0b0c10f109a 0x99a38dc7810786 0xd6c420426785da))))) (q (q (q (q (w 0x1a840d287a49083 0x62c36248458eba 0x6e60dc875f0d46 0x1c1a452c2fb1175) (w 0xa2c28847078682 0x118c0f08487091a 0x23fc05641e18d2a 0x4ae095816705ee)) (q (w 0x584270868d0111 0x59e276829882c3 0x1b32145c7af161e 0x59a17bc6bf0786) (w 0x129c40b869584be 0x1d743d584e10f5e 0x114c2a487810f66 0x22de4528a9509d2))) (q (q (w 0x1a8226cc11109b1 0x152445cc75d034a 0x782461ca95116e 0x118c15f84e90c2e) (w 0xafe12f832683c3 0x5841b9812b0249 0x192c07e803d09da 0x13a42a487990d8e)) (q (w 0x2a5446184e103c2 0x22dc0c288a505f6 0x43c15182f4807b 0x4ae2708876824b) (w 0x586274851b0e0e 0x1d7c3de8a591309 0xeb4339875e83c3 0x49641b812486e7)))) (q (q (q (w 0x15243c0828b0eb9 0xe7a145c2c5152a 0x193417582e5163e 0x2704092828b152a) (w 0x119423184b506ee 0x228422988a502c2 0x146c29b892f0912 0x26841b8403d807a)) (q (w 0x87441c8ba4824b 0x3f448b89b282c3 0x21ba0acc1b702b2 0x5643618b53031a) (w 0x1eac1e181eb02c2 0x1e9435087af0e5a 0xe8c1d485490f02 0x21441f283f908ce))) (q (q (w 0x114c270870709d2 0xf445284ed0532 0x10f401e831d05f6 0x2d541744159807a) (w 0xf40ac851b125e 0x2d0c3ac403d85f6 0x58617d8baa82b3 0xb3a10ec5450f8d)) (q (w 0x40c4d882c103f2 0xca416282cb0e5a 0x97c30182990b92 0x1ebc0d2898908da) (w 0x1ecc3ae87a50d42 0x114c38384430a92 0x58401e83fd083a 0xb3e27488ba8517)))))) (q (q (q (q (q (w 0x1a0416988190f56 0x1ebc21c83c30f32 0x1e043d9875d0f4a 0xa2c23285490f52) (w 0x58601e82fb02c2 0x119c3d583911065 0x130437687a709d2 0x17ec40485fd11a2)) (q (w 0x114c3c083c308d6 0x13843d7831d0f4a 0x5842a487b3114a 0x58601e83fd083a) (w 0x564145c3c316f5 0x2d4a174c46d08d6 0x12dc27382990376 0x290c1e882fb09c6))) (q (q (w 0x2644164872d058a 0x67c23686030b92 0x1e94229841d0d42 0xf40b0843b0d02) (w 0x6ac49341bb8eba 0x1a543d744b584be 0x10743ae81bb124e 0x10ec34086a1033e)) (q (w 0x114c45285490f4a 0x5720ddc03d02c2 0x17a40668357026a 0x186430d85d703a6) (w 0x205440b823b0fca 0x15f445a88d1094a 0x180c2fc85fd1486 0xf0c1b8820305de)))) (q (q (q (w 0xc6c18c87af16a2 0x1eac0cf81bb0916 0x1e043d286810d42 0x15243b987a70dda) (w 0x114c27484670722 0xf40b0843b07fa 0x1d8a09ac8a50982 0x13b418e8299096a)) (q (w 0x13843db86850c9e 0x229409a846508c6 0xff40b0843b086e 0xf6229803d083a) (w 0x14ec337819d0d21 0xbc3f54135830e 0x4cc35a402f923e 0x1a3c35786d10e76))) (q (q (w 0x1ac50585be82c3 0x43c23488aa830f 0x195c1c387d48377 0x190a1abc7590ece) (w 0x44448f43879096 0x53446b41fd83fa 0x1d7c27c81e0896b 0x6ac4ce891483c3)) (q (w 0x1d643c687290cfa 0x21cc1ab44f98f06 0x37c56e435788de 0x193e0a689248a77) (w 0x2472339c84b0611 0xff442846818596 0x100c054468587f2 0x7ac39b468f87f2))))) (q (q (q (q (w 0xb2458746918fa6 0x24bc53646b58356 0xfe61fc84030e1a 0x19dc30182c91531) (w 0x114c20e843b08da 0x100e3a38699034a 0x97c27f86810c45 0x13843a883c3094e)) (q (w 0x1d04276829903d6 0x13a43a6873d0eaa 0x1d1c45d8723007a 0x85c05646c7807a) (w 0x6dc18c89e50666 0x1c3612a89bd0636 0x19dc2b48aa90d9d 0x205c27f819f0c56))) (q (q (w 0x1b3e3a883c30e1a 0x1b3c35c8b6d0df9 0x7ac3a883c3094e 0xa641d183a909c2) (w 0x114c34284ed08ce 0x1d1c3aa87410e8a 0x13a43a686990e0e 0xf439188bb007a)) (q (w 0x1b1e363831d0d8e 0x146c38384030255 0xa8c450412b8e7a 0xc7c219892d14ba) (w 0x1d2c095846508c6 0x2ad41cf851b0e46 0x4ec066815c8257 0x186430d855303a6)))) (q (q (q (w 0x124c11d87e503da 0x290c25288170e3a 0x1fbc02f820305de 0x17e45aa819f0afa) (w 0x11ac33b83910c06 0x21dc20e843b0866 0x1d2c22987070d32 0x1cfc3a487450db6)) (q (w 0xf0c3a684730a36 0xc743a3848b0ea2 0x1b1c1cf8ab50256 0x1d0439188bb0982) (w 0x8743d440cd807a 0x4ee2a287d08257 0x170a0aec88515b9 0x2c3c3dd41d38aee))) (q (q (w 0x7b616585450fb2 0x7b410ec4f10531 0x6943dd423b88a6 0x8ee11d85450d52) (w 0x69458784f10e21 0x8ec35087af0f4a 0x2bf42298b5f0596 0x1f6211dc4e315f2)) (q (w 0xb2c5788545024a 0x100e0dc8afb16be 0x1e94092c2cb0249 0x18663d9875d0f5e) (w 0x1a0211dc23b1255 0x10a446d40cb8196 0x11b4039806f0162 0x93442782b10956)))))))))) (q (q (q (w 0x204c43d868110ca 0xcb42df85c30b8e 0x18ca363c2cb03d6 0x5e403e80790e32) (w 0x76449980ad12b2 0x140425f86670436 0x114c363825504ba 0xea41d383a30722)) (q (w 0x1f743e286f70532 0x1b3e2a287d10ece 0x1b6e35481a50ecd 0x2bc4367870d8a8a) (w 0x1e438c87da8d9f 0x24cc46f895900fa 0x12fc32f821b03b2 0x1b1c12a825d0a02))) (q (q (w 0x1d743d587a5034a 0x1e9c37686a10f66 0x2bbc1c880cd0d9e 0x1c1c273829915f2) (w 0x266423383a3074e 0x12fe11d845308f2 0x269c12a80cb0b09 0x1f4403a81eb0d8e)) (w 0x1bdc3e286a90d96 0x2bbc5af8af10a8a 0x197 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(11,1188999232510689289),(14,827042477460455760500823244872),(16,70427603630808318149271692),(21,68915671629080378624761991),(23,601708380297284471357550477462),(25,106115153797167),(26,370271081356612996638333846223948859146246),(30,1094496219915993147),(31,954875282531164297),(32,1040449725517127830),(40,6494024117452704669832),(46,386577386038278509654456906192164514570246),(47,85837127803393394184757267),(48,53199119357155448965939336),(61,6457072074813548388382),(68,9150666050926625734753),(72,932341340804694166),(78,188030850195478),(80,9150620989088540336225),(82,4868293345967603203088656224075916),(84,1099011913835569335),(85,871574470944150207277189160992),(89,562165413741641321675455296180960576946210),(90,282270278373146871828672757766),(101,102033486717190685258598128015524264642474972527499077871594758176),(102,8966113033551816900790),(103,1982639),(104,55617266144289887205113992),(130,9150620989089882620001),(138,963870386017198219),(144,8006720181342452236430),(146,299615645240548864700216434720),(149,1917157),(152,810742502202245148),(154,864778000343957537),(155,1121529913046163639),(156,968370137823649937),(157,128658296324187),(159,122407096840658888262115334),(163,1825580289944514897476308764278790),(171,842260002139947146),(172,7600923335265207566369),(174,195611453197918226425913270294),(175,1090000867967975594),(176,708176662587380121594640662619),(179,1925166),(195,11843170026727397515281),(196,34156102417216046910119953),(199,86871620321313),(202,2398328957001978265617),(220,105563720744993),(221,73450176483814163774324870),(228,74960485190077466081837190),(229,94018043199622),(230,98416089710726),(231,124804368777350),(233,2629913),(234,92918531571846),(235,34154552733070276633559054),(240,326707131914714744884341461643483104542752),(241,194621209395299),(246,39881586257004028836569819985337507872),(247,10847144912192706764806),(254,8966158069546815512711),(255,1035927981531660455),(256,1035923583082487942),(258,1026919683100868776),(265,279794095952431733781381193750),(266,9187573055373639614641),(270,1892398),(272,58035339135439730027274273),(273,279805884750227058823260405774),(274,10994736881380184383498),(280,1053937981860438154),(281,1053944578930204810),(284,25942769225122153660684405521057138665577108447258),(285,614088990169387242990731706524),(291,8486430102296889712670),(307,869290946692645017),(309,34155991763778151293124625),(311,8855401009271242760281),(312,864776900026572833),(313,124806113878154),(314,128655343943704),(317,11289920815357093109778),(318,136904030462136),(319,824246703410520199),(323,1094498968694874259),(325,72542633411202530060918817),(326,1089971177462849682),(327,15680196381248863199246),(331,819690869933482013),(332,1425454),(336,116560246309013),(348,34155991763778153507848224),(351,1441214007528063023),(359,1892538),(360,133605092925618),(362,10469466140),(366,5866771760855215292512),(372,7140002453971008934284202261315672),(376,8929287110393790283914),(379,8855364983771751915550),(407,8855148809893817745441),(408,103371643597287042329468950),(415,14942313105852063088706),(426,8634040080387332194393),(427,318538526953469063337726552940850281046048),(428,12027736550504451858438),(430,1040450275608486038),(431,842273747645841542),(432,1040450275608092807),(434,963872582959571002),(436,891425031574052344718489354278),(440,12987016787981905813536),(441,105563317993505),(442,9150553451042148909206),(448,133605830647955),(450,12618036865563303231567),(451,73450877460084016599351430),(453,12175328519691929477130),(458,127243907148985244444270679),(460,1116992773347090489),(461,33618463044437783661710049189722194465779211157514),(463,1121529913650462902),(470,83572547919905),(475,12322780866295170981919),(476,86871888756769),(478,58035339139943329654644769),(479,13245271208861257801798),(480,12987052816778052313120),(485,824246153520562329),(487,1026937277300465809),(488,3547423),(489,1085492868750647441),(490,455617246982524230922429259790),(492,9003105611335123452051),(494,614074478373497843486298669088),(495,75264598474123358255087816),(496,1094477526137757862),(501,702614320642777113),(504,1058448728716075162),(507,14564352151),(508,5050921696969480116896857270435992),(511,9150679553479170785427),(513,41210936227051241115692976479905898551),(520,1080992019110232231),(537,1121521666105204940),(540,1026940026482163865),(542,1581239),(550,70730536237648054674604166),(561,125359158263965),(564,73450176483814163774267526),(570,7896026205551489114135),(572,15705358563),(573,1090000867967713355),(574,1859759),(575,4316799350066922192914),(577,32947139713123221101887532),(578,87421443252359),(580,16711983320),(581,16712081601),(584,4949509608749678336012163389587478),(586,9150512881256066572303),(589,1581231),(592,1080969473349263407),(596,869296444452053046),(599,1117024663345430617),(600,136126905203972540194504757103782497804303),(602,968376734893449369),(604,864793393640513569),(605,75264598406561664846864536),(606,1080992019110232232),(607,2765623199126184425839245355898929239762894903),(609,454634856505781752285016908601761049657410),(610,123314123386407213708361757),(611,6288141257870824601636739226157103),(617,500915750973232424705161973518060919259202),(620,972895730502393991),(622,963870386016215063),(623,1099010266179010764),(636,4868288394207741119363356211920943),(637,1445717610041507888),(642,14942159955973048975366),(646,9187573052623585460403),(652,1675403390463148084),(654,134156593627341),(655,1121529913046163637),(657,133605830860978),(658,101167351849095),(659,106692168201999357554458649),(661,1020120928945452853645913292880),(662,1020099166546597742856454406176),(663,968376736571383955),(668,1121530463137374361),(669,86441110935733452277014553),(671,117653851783246),(681,14351864145614343323654),(682,4464580488031405129753),(683,14499438098204019736582),(684,14315123789751604543522),(685,2312442300355490579888528234397714),(686,15089733908562725388294),(687,3416349),(688,4464634540573453647904),(689,1508763056686546982),(690,3023169),(691,3514655),(692,3547439),(693,157784281120800),(694,3350793),(696,3481873),(697,13208765039629923311714),(698,10293733599277256081474),(699,3449113),(700,3547417),(701,1292558934397468686),(702,3547421),(703,13097638680886774136866),(704,2398328948755641090070),(708,1116998272918749241),(709,29319698112917294823981078),(710,3187015),(711,3186983),(712,963869287847886934),(713,720663362091032723),(714,842261101920067731),(715,3186987),(718,299615645461891771488432029721),(721,19647110815766254339751950),(723,3481903),(725,34155991687194967395319822),(726,14315123807345938333762),(728,3055923),(729,58035339139942781107224715),(730,16624574905800796888285198),(733,3547447),(734,80273610948675),(740,3547457),(741,3252579),(742,72541305106025881935552537),(743,14647165200672710262850),(744,121510263619771),(745,15704752156),(746,3252585),(747,3187019),(748,711649014735487006),(751,1917024),(753,3481935),(754,3514703),(756,827043686533867342118183862342),(757,36574286156395326617550880),(758,68915671624572380011266187),(759,1121521666105114777),(760,3514711),(762,3383643),(763,1035908187906162790),(767,125359158403281),(768,4464580488581832179744),(770,968361891486376071),(771,1080944184179867760),(774,15938405764483546472462),(775,2941263),(776,31435871654542306642878486),(779,1094493471136538771),(780,614090802118689599053959192608),(782,927828394320977935),(783,9150427321111833264248),(786,299615645646426766220542205984),(787,932333094467477639),(788,1121529912375042229),(790,133053122240658),(791,12359863518272464486432),(792,87421711687819),(793,1053922586415644778),(795,871610736541923756916582121486),(796,7896026202252887867535),(797,616567893005251421378190950552),(799,1121522214183026840),(800,1035943925054292115),(801,8633918497494601515146),(802,29319698112943135964528654),(803,8855279415932480438384),(805,864777996384026657),(806,864778000075071521),(807,7932942212247137140871),(808,62871706699349633019265160),(812,9150449851754151936057),(813,927847086018904097),(817,810742502202146832),(824,684627416971264024),(825,8965959886421984624774),(832,1042418959786412277015595376678),(834,8486497687635838484680),(838,118761685377159),(839,1094496219781619895),(840,8855473083357954695207),(841,238048629882912),(842,129200200097841),(850,292759816382890001),(857,4169450593402942259232),(858,279803768724178326555627741209),(867,1489676218080611854044362021940350742623183361877100216352),(873,1932097572362125344),(874,11437373169657520209951),(876,450658537199416747288189943862),(877,8633941003393546592289),(878,1982705),(880,864771402066083904),(881,2312358120432819174024336059219974),(883,927821796849270862),(885,64684431147823790921138262),(887,80273610948698),(889,80273610948704),(890,86441553801710807428620317),(892,133605831123122),(894,3579078221848289452046),(895,23879015370781403396653070),(897,1022417731398590602),(899,14832705692),(902,8633941003392942563361),(906,10551929453568162258958),(907,711654509071835169),(908,1094477525197996179),(909,1080977166776877137),(911,12987052816778589241376),(912,132504036917312),(920,819754099772031030),(929,58034896418080613427060769),(935,7084387477404552478753),(937,1982650),(949,102264380407942),(963,927840490828922958),(965,824252750724522122),(967,16242032718),(971,702640713217318928),(972,864774697849143329),(997,968372336846889098),(998,16644522104),(999,127006076551198),(1003,16242270286),(1005,70729060313450381449445510),(1009,8486466157489234174016),(1010,1639370194860736556),(1011,864786795631353905),(1012,12322934001327489499206),(1013,73450729886136376067539078),(1014,74960485190070318719352918),(1015,3383655),(1016,3383583),(1017,2629919),(1018,26599578080260235488075790),(1019,1364647868610920486),(1020,1117019159009239136),(1021,1117019161626460249),(1022,69518842983037269615321177),(1023,2398292928205697630240),(1024,463043377573595008880301309966),(1025,5387070839943407607833),(1026,2941215),(1027,1292568830941724704),(1028,3449209),(1029,299615645461891771489036132384),(1030,1445722008624889912),(1031,279805884750272098667825020966),(1032,837722313356206107),(1033,3383599),(1034,13577312604388730871887),(1035,34155991763780352463994912),(1036,299615645461932312132019552281),(1037,105563720204321),(1038,1292586425275514912),(1039,279803768576604364068803043350),(1040,1116998270905163831),(1041,1982657),(1042,36573843430029008950460454),(1043,87971601760395),(1044,1090000310024020049),(1045,29319845682366284873023505),(1046,1914087023150120998),(1047,6752224489640446550161),(1048,1121514516997619865),(1050,11142297321521979711530),(1053,11806425149669892284448),(1054,1080949679992873053),(1055,14206428078128464511811598),(1056,8412683683695116361863),(1057,1523819),(1058,105563585986593),(1059,105563720646689),(1060,106393368057717874364260432),(1061,1094477525801844870),(1062,968374535870169230),(1063,11437526296992653131814),(1065,226503757856800),(1066,702641815480746077),(1067,1121523864993988761),(1068,136905506832562),(1069,2398292919958622093326),(1070,105557411708956),(1071,1121530463808848073),(1072,968361891486441614),(1073,963850593868234838),(1074,3514721),(1075,34155733486838174628315168),(1076,871584749913088804313258229838),(1077,255041945181199821217651351566),(1078,3449143),(1080,707150362641645626),(1081,194068164771872),(1082,5866722219609308217422),(1083,9187577558973267247304),(1084,105558351282222),(1085,3383607),(1086,1445722008624758840),(1087,14362820694),(1088,19647073926779507122053142),(1089,1292563332980850710),(1091,1876188),(1092,3449175),(1093,26599578134316075467399182),(1094,26599578080272879938953242),(1095,3383639),(1096,26296202859679909463449626),(1097,842260551761551505),(1098,819735405792378934),(1099,26599578134329822517215302),(1100,1117010367546597430),(1101,2892119),(1102,932347937941610635),(1103,133606032556210),(1104,136905506881720),(1105,16309330098),(1107,1589797059895279630),(1108,7084265876919165763648),(1109,824241204979908742),(1110,842260551895662682),(1111,842269348257251467),(1112,136905506963634),(1113,2398292928205429145614),(1114,3383631),(1116,864776896872398881),(1117,1917114),(1118,136905507012824),(1119,2744607),(1120,788217356233130129),(1122,13208413754460270542886),(1123,19647110820264355939139598),(1124,824246703410593939),(1125,14508844000472858901004302),(1127,8966171588593846730898),(1128,3481969),(1129,16926990841650492131713038),(1130,11806208971939372072977),(1131,968361341596418201),(1132,1035927975893524519),(1134,12322888959833724805134),(1135,6899798441129872670736),(1136,55616823422433217888854151),(1137,2398292928205697581070),(1138,824246703410585742),(1139,13872496542762075086873),(1140,13208332681418425950255),(1142,11437765008663691845682),(1143,299601136617913825975664427040),(1144,111225640025575111036100625),(1145,931005870027791519697861410912),(1146,7084261359569871495198),(1147,2398328961401299927062),(1149,711647912404574223),(1150,1080959577744744497),(1151,8855301948225745174700),(1152,116009685147786),(1153,73450730007735765633810571),(1154,3449191),(1155,13872496542762007986201),(1156,102815746965555),(1159,58034896427094960380248207),(1160,8486326530506415587462),(1162,96718234826095207838384153),(1164,15680241428789941633041),(1165,720663361889640587),(1167,1094477526070509718),(1168,1094477526070542490),(1169,601707774764319385980985639051),(1171,3579082729848245190688),(1172,12987016787981636993041),(1173,15704965174),(1174,1121530462063894697),(1175,136905573990569),(1176,16107044923),(1177,8154384215269987958920),(1178,8966081488009433268358),(1180,1094498968359362743),(1181,16926990841650492131688462),(1182,4464634531777360625696),(1183,29319698144468883111936022),(1185,29319698112917294823981070),(1186,716156463458951310),(1187,1099011914909311159),(1188,100616656593031),(1189,29319698112943136233275424),(1190,8966176068551893532811),(1191,279803768576604378913216659487),(1192,869295894494961809),(1193,819684821210210321),(1194,1058448728715903115),(1196,1053937981860438159),(1197,10551929453568162258970),(1198,1445681871819456526),(1199,1950088878576943126),(1200,118211594469465),(1201,111225344855148633803726895),(1202,1035937327380496551),(1203,289712427268365160154757873716),(1204,123615100291544634567647238),(1205,13208413754460270772294),(1206,136905506963666),(1207,136905507045596),(1208,869291496448450713),(1209,134156727500883),(1213,238048629948448),(1214,119311374639250),(1215,106114214731921),(1216,188570606698528),(1218,34155991687204313848217632),(1219,118211594018951),(1220,3579082729848245190685),(1221,12483739702),(1222,58035339121917383789772833),(1223,869295894964723857),(1224,1441205211435040793),(1225,118207567044679),(1226,968374537145409671),(1227,133605830877365),(1228,133605831139541),(1229,454634856302932895936409607748017654521874),(1231,36573585126071831024295968),(1232,194068164837408),(1234,26296534905579585849786399),(1235,10551947455322220896270),(1237,963823652813062173),(1239,8486470663288824971398),(1243,968376734960574611),(1245,1099011914909311131),(1248,128107534688406),(1249,1445686270402904102),(1250,9187577545775906037912),(1252,117661636575318),(1253,6789226074074862731402),(1254,1035927976296177703),(1256,716156463526002778),(1257,1860017436120891414),(1258,13577312602188029632529),(1259,12617969311018801094687),(1260,1121514518809747640),(1262,26296202859679909463449614),(1263,12322934001327489499150),(1264,7600923336362504347663),(1265,1089970077414260850),(1266,837768498281513018),(1267,788217906391621767),(1268,810742502202261534),(1269,864790096045736000),(1270,7084337941660231131200),(1271,842260551761551502),(1272,7084391984856363483200),(1274,75264635363083714307678358),(1275,121510397894802),(1277,98967590600800),(1278,833262149740863630),(1279,1080977169931051089),(1280,716157561896435770),(1281,134156727500975),(1282,1116976276981891161),(1283,36574175471427282584936465),(1286,12322906976431257542670),(1287,968361891486474387),(1288,73450730012249808406995078),(1290,788217356300238983),(1291,100949106403997718168330257),(1292,702645114417979425),(1294,1974499),(1295,55617118610871343442477204),(1296,108202698242195238399959087),(1297,13577348635934797389872),(1298,111225640025577860217970735),(1300,16241639454),(1301,15704768542),(1302,12483543070),(1303,1121528809910419486),(1304,8892393620597372297385),(1305,9187505488733570433170),(1307,136353804386393),(1309,5829855740962542395422),(1311,9150449805020680085568),(1312,7932942225441410891910),(1313,136905507012792),(1314,255044967790932805512935505942),(1315,8855364996965891448886),(1316,7121262966551994310710),(1317,119311374590104),(1318,9187573055373639614631),(1319,824246703410618515),(1320,7084252339176946802713),(1321,824246703410593945),(1322,1099011915244781735),(1323,136904768422069),(1324,927820695659610193),(1325,968375087236792473),(1326,124806650757288),(1327,1026919682631073959),(1328,8412526040113757872262),(1329,1094477526137757831),(1332,1121521114201645228),(1333,1094498966815826101),(1335,810742502202212376),(1336,1053941280395296874),(1337,1026919682631098536),(1338,8486430115490425069607),(1339,128656686399566),(1340,1616818657659502606),(1345,113256879095883),(1346,9150620988537844391975),(1347,279803768724178316658479456278),(1348,11437373169657520111647),(1349,1441214007527989280),(1350,11437247068317056942099),(1351,968367938397724810),(1352,927794302950825999),(1353,23878056036510077672480790),(1354,786491),(1358,747805852612901954708832616486),(1359,747804643539490373091471999016),(1360,125356876300427),(1363,1094498968627724434),(1366,19647221500737044600840206),(1368,963817603619627037),(1369,299615645461932311582263738393),(1370,1121529913650503862),(1371,122406174417886809864421391),(1372,117660696887324),(1374,1292559484488859662),(1376,1094503917570941109),(1377,194076217974816),(1378,136905506619497),(1379,12282405030),(1380,1441218405574565920),(1381,170978420654112),(1382,51683312953622706023219214),(1383,19646815667855576958943249),(1384,108202661326189092844003375),(1386,871584749912597875665628561425),(1387,1116946039942357079),(1388,3210026233041166532633),(1389,9187577548526832779416),(1390,10551893420373096783894),(1391,86441406191725022686732313),(1392,1982698),(1393,16241918016),(1395,65588395115154036838752288),(1396,12550733920),(1397,15705227350),(1398,289712426013869455805281026054),(1399,1916995),(1400,15704260699),(1401,34155733468823776118824992),(1404,15705161806),(1406,15705047104),(1408,2914878323463230324753),(1409,96723215973965195295186976),(1412,279805884528888647386187292704),(1413,1080949679992332315),(1415,279803768724178326555694850080),(1416,16108044400),(1418,15975290212992829071374),(1419,1523808),(1420,12483428368),(1421,31435871654537908059422734),(1422,12886425664),(1425,6491118844266153468700924303376398),(1426,963870381855465495),(1427,8966158054153451397289),(1428,124807120519336),(1429,6863008500583537827867),(1430,1876154),(1433,1094492919233421465),(1434,702640713217089569),(1436,8634098644228005576842),(1437,113643491624268673533354039),(1438,9150512902143969075257),(1440,1080962878159519856),(1442,105565666148380),(1447,6862891410292029530143),(1448,98967590600794),(1452,136355146842232),(1455,16644915320),(1456,15705358438),(1457,1917121),(1460,128655344189494),(1462,7600896314764337471503),(1463,5030631855189906882460554528817183),(1466,386280817165573428282925383694),(1467,102266662387880),(1470,864774697848676383),(1471,12483493912),(1474,16241590296),(1476,15436562534),(1478,15704719384),(1479,711654513232846881),(1484,131957100331120),(1485,8855473044873370263623),(1487,9150512885652569923662),(1488,871584749913088801011032358944),(1489,927820694115704847),(1490,91282754745880577390796838),(1492,75264598415575460902961320),(1493,1974458),(1494,1695930),(1495,8965959893569615552647),(1496,128658297012326),(1499,1117012018358452376),(1502,1974465),(1505,1121529913046139031),(1511,13825949774),(1513,16107651184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568098,get4 s2568098 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568098 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a04367c5c30651 0x1b1c12a8501094a 0x1eac3d282cb03d6 0x32c3d386ed0f66) (w 0x24ac25f81b915fa 0x139c14c8af915de 0xe9c1d1839108a6 0x8ec23c899908ce)) (q (w 0x1a2409c86668197 0x205c14c881904c6 0x129c16581ed0786 0x1f743b387d10fb2) (w 0x18642018af10a8a 0x151436d8af08273 0x32c57c8139108a 0x32e49584530476))) (q (q (w 0x29d441d86810b85 0x4e63c484a70e52 0x12841e3806b0b55 0x5720f6c7690cae) (w 0x4e43c6423b81be 0x24ca09cc791167a 0x10641b180230d1a 0x107423f85328047)) (q (w 0xac406b80b10046 0x1b3c404886d098e 0x954250825b04ae 0x1ef416581eb0d8e) (w 0x1f2437d877b0fa6 0x4e41c884530fc2 0x170c0f586808047 0x2c3c41d87b90ff2)))) (q (q (q (w 0x3f44a242558596 0xe9c5b786d0874f 0x15a41268065092a 0x2c3c1b888210c06) (w 0x97c12a87c1150a 0x1c1c01e84530046 0x129c58440238272 0x1cbc399873704ab)) (q (w 0x138409c80230e76 0x1a1427684670532 0x1c1c06584e908a6 0x4e60ac87828047) (w 0x56635581a50f79 0x3f42428a0102f9 0x6740d086830cc2 0x1a5a201c1850d46))) (q (q (w 0x129c03285ab03d6 0x1abc353866d074e 0x6940d58b350786 0x4e40ac825f0806) (w 0x6e427684e10532 0x32c274803d0046 0x1f942e5861a8047 0x2344249881503c6)) (q (w 0x17e42fe82590fde 0x1da42538371102e 0xa641c884e103d6 0x114c34284ed08ce) (w 0x1d6438384c10a06 0x4e63af876d0eca 0x3f4242898d02f9 0x67c0d186790cae))))) (q (q (q (q (w 0x1d7c09c81850372 0x334011869b0e4a 0x205a011c0cb09d2 0x7ac11d40cb894e) (w 0x33418b80228273 0x60a011c0cd0622 0x85211dc17d121e 0x62436242598422)) (q (w 0x1a8c3dd87bd0cc2 0x275457e41898f4a 0x1945ba882b1616 0x290c52684a504a6) (w 0xb141948afc8807 0x17f42e488d10806 0x27fc1748a2b0c06 0x2be412c81b90312))) (q (q (w 0x8410b8a428807 0x6f412c8403015a 0x10ec1fb82050476 0xd241d183a9083a) (w 0x119c43b83150606 0x266428f850f1376 0x139c27884791406 0x1c1c28d80cd08a6)) (q (w 0x1f40df423b8046 0x16cc0be820503aa 0x18ec1fb83150306 0x22c428f850f1376) (w 0x33431f851b143a 0xff41fc44038046 0x11fe03e81d487f3 0x23fc10b80a700f2)))) (q (q (q (w 0x12fe24c8a5d1486 0xfdc0c185b308fd 0x22c428789bb040a 0x18fc0df89c5097e) (w 0x11fe28d83150626 0x27fc49383570eb9 0x2352263c4a11432 0x296454183ad030e)) (q (w 0x1eec3af87bd0cc2 0xb1420e84f9098e 0x126425f8a430a6e 0x61e27a82990a36) (w 0x26ec31d83f702f9 0x13d423f81870a1e 0x8ec22983d90806 0xe8c28d83150626))) (q (q (w 0x3341fc84670752 0x28c452141878046 0x11e44588205096e 0x131c0c4440389c6) (w 0x23fc10b84f9015a 0x12cc4978a43083a 0x11fe0de82990a36 0x2d043c386b514dd)) (q (w 0xc4c4f58ae90e62 0x11fc27a44b7862a 0xea40c38403096e 0x153c18983150746) (w 0x114c31f83f908ce 0x8ec14c8023019a 0x8ee52e8ba8830f 0x228449782eb062a)))))) (q (q (q (q (q (w 0x3340c3843b0912 0x7820c3c0230a36 0x1da20f0c75f075a 0x78450c8927102e) (w 0x78620e84f90942 0x1e40bc807d0ce5 0x784175c0ad1266 0xe8c22984a50436)) (q (w 0xeb445943f98752 0x1cbc3af87b903d6 0x15f402e44038942 0x1d5c34d86790cae) (w 0xba449386030dbe 0x19400a84031432 0x4b40aa818103aa 0x80c289830907ee))) (q (q (w 0x6fc4db84a1083a 0x23b202ec1e10902 0x180c39287650b76 0x100c50c82e9124e) (w 0x9dc182817f00ca 0xa6425081bf00ba 0xb1410b82eb083a 0x96426683f91486)) (q (w 0x13b414c845309c2 0x10ec23383a90746 0xc4c18a8a5d125e 0x33427487070d0a) (w 0x8c28d8187073e 0x129401081e080bb 0x1a6c58a86ba8043 0xba449386030eba)))) (q (q (q (w 0x2b4250861d0806 0x9640108a43042e 0x1740dc81bd09c2 0x2974497841d0876) (w 0xc4c18a83a30752 0xa64383868508ce 0x146c066845309da 0x8c0c3839f09d2)) (q (w 0x33418b80cd0622 0x8e2a689468043 0x149c434405d943a 0x1d643c8878d0cfa) (w 0x131c1ab8a04819b 0x2b40c489ff0942 0xb840dc81bd019a 0x3c1f08211042e))) (q (q (w 0x1534189831514aa 0x7f40dd87ed0532 0xa14229840509e2 0x119c1d483a30692) (w 0x8445d805d0d1e 0x17423c802280bb 0x26ba011c0211176 0x3d4143844d093a)) (q (w 0x2400683ff07ca 0x22ec18b80210046 0x138412a87508047 0x1d1c27481a50e9a) (w 0x8c22984ed0532 0x1a6439e87550e82 0x129c1ee405d807a 0x19dc3a7875105a6))))) (q (q (q (q (w 0x1364420841d09c2 0x1d1c27480a10e9a 0x114c02e846508c6 0x1cf43a580230042) (w 0x2a2a02ec03d0eaa 0x61e0b780f58fe6 0x6263ac86bf0f1a 0xaf401381210885)) (q (w 0x43c48f87eb005e 0x1d442d4121850a 0x1d7c3de86c504be 0xbc06b81110112) (w 0x48414c8443019a 0xb8400587ea805f 0xbc0818b3314b6 0xd2427681210372))) (q (q (w 0x114c38384e908ce 0x138418a868f050a 0xc5c010805d0046 0x8e010843d00ba) (w 0x13843a88ae710ed 0x1d1c38384e9034a 0x1cf428d84530d32 0x22ec2768299007a)) (q (w 0x18a44f2402f8046 0xc7c2318433125a 0xbc3a5851b08ca 0xbe0118021007a) (w 0x29a445083f70579 0x4dc14280a9062a 0x13b423c405d8a36 0x27d42788bc3019b)))) (q (q (q (w 0x122c3a380330532 0x146c02e802f05be 0x8601e80210046 0xb0c4ca81090395) (w 0xbe44383de8047 0xce26e84750d6d 0x1fd201ec1eb0b69 0x217c017405d80ea)) (q (w 0x277439941218a36 0x5ca0ddc79b0d92 0x1d41da41e180d2 0x95645f89de83fb) (w 0x5ca143c9c10979 0x462033c067157a 0x26ba0e9c83b03a6 0x2c8a16fc0090c82))) (q (q (w 0xb02174c5c90ad2 0x106429e83770822 0x2d2175c43b05ca 0x5544aa43578286) (w 0xf7e26b815e87bb 0x259a1fcc2c90651 0x12b41f9829b0792 0x14d4299847108da)) (q (w 0x170c2e3880910ca 0x74e169883b03a6 0x9ea14dc3c30c89 0x11ea1e4c5190b62) (w 0x6d40be43f389a2 0x97c27087de87ff 0xe341ef440395c2 0x16144368a88871b))))))) (q (q (q (q (q (q (w 0x1046447840887bf 0xf5c054444d87ae 0xa0c05e830888cb 0x11ee050876c88eb) (w 0x1024232c51708c9 0x122e50b875e88ff 0x2172256c2d70579 0x1c9225bc1450266)) (q (w 0x196225fc67901ca 0x64444043998732 0x97c4c244c781be 0x109c070840889b3) (w 0x19fc0cf879481c3 0x218a26ec69f05da 0x143e24286311126 0x21fa28ccab10eb5))) (q (q (w 0xc3c26e45278616 0x149c2c8826d0666 0x9b60c2887f061a 0x143c36043338a32) (w 0x1e540d581990cfe 0x21fc3ad83330d3e 0x68c55c426d84da 0x1e5432e81ad0eb6)) (q (w 0x201c0b8426d84da 0x13761518a568667 0xc2e185830d0b21 0x97c41d807512b9) (w 0x143e188875a861b 0x131a28cc4e915d5 0x254418544c784be 0x15bc58780768617)))) (q (q (q (w 0x1e4c04c800508b2 0x5340df80470d3e 0x204c0c181810492 0x16fc06b80e301b6) (w 0x19fc48a82c91102 0x19413687710dd2 0x36e12f832302d6 0x6cc24286eb02fd)) (q (w 0x15144e440e393de 0x1974035877f0f26 0x1cac0f580db01c6 0x36e43f80650e1e) (w 0x9b423784591571 0x2b143d140e3879a 0x150447884ff0f42 0xf3407185fd11a2))) (q (q (w 0xc2c32e40e384c2 0x36c3ad879301c6 0x9ea06dc70f10fe 0x21ec54e82ad03a2) (w 0x97c41d85bf1026 0x1b0403a853e81c7 0x36e3c9870f01b6 0x38e2d085af01c5)) (q (w 0x22ca06dc0db0f29 0x7ac136875b04be 0xc440e8c70f0e56 0x1e6a06dc0db10fe) (w 0x36e06d827b8a32 0x1a7a185c3cd08dd 0x1e5418583171356 0x171c432887f0cba))))) (q (q (q (q (w 0x1c3c06d82c51076 0x2ac03b451984da 0x2c4002856f062e 0xac415680470032) (w 0x9ec0f581d10492 0xc8c39587710dd2 0x16fc43d881304be 0xb1441d85c710ca)) (q (w 0x264136870f01b6 0x1e5443f816b0a32 0x15042a280e28033 0xac40738793156e) (w 0x1dc437481eb03a2 0xc8c43f82fb0e56 0xb1441d85bf10f6 0x9ec136870f01b6))) (q (q (w 0x21fc28780190d82 0x11e1e184708033 0x6600c84ed15d5 0x131203bc3fd0881) (w 0x138457540998ada 0x140200cc0190f3e 0x287429140ab87a6 0x108c23840db8502)) (q (w 0x1ce4116871881c7 0x7462a285410e6a 0x101c19e83db1335 0x151c45a888f0166) (w 0xd4c23885f90a92 0x53c0a8860684f7 0xb5c1708b40829f 0xf4e2768b10867b)))) (q (q (q (w 0x7ec48084791271 0xf6e115822d07c2 0x101e08481110c0d 0x1cf2220c7170eb9) (w 0x1c92280c7550596 0x5143a8450f81da 0x2df43af45198f5e 0x14de31683dc8a4f)) (q (w 0x258a124c25f0491 0xde4053453f8aca 0x2ab201fc34d007e 0x19422a6c25f00ea) (w 0x14fc545454f873a 0x278c2a08b508a7f 0x15be12f88668acb 0x23ba2bec31115c5))) (q (q (w 0x15922c8c2770596 0x15961898753062a 0x33c14c840310e5 0x1efc4148ae08807) (w 0x100c23786dd0fbe 0xc5c3568459034a 0x15f43df87b10ea6 0xc5c35044038ea6)) (q (w 0x15043d281a50b5f 0x16ba2d8c7530806 0x16c42be45b38342 0x15943a9457d8ea6) (w 0x16c60c888d28acb 0x7ac59280410f55 0x206c39681d71276 0x33c14c8a29012e)))))) (q (q (q (q (q (w 0x15044118ae300ca 0x1e643d240418806 0x17f60c2817c8b6b 0x7ac3d584e915c1) (w 0x1cb403285fd03ae 0x10414c882315c6 0x33c06184e10f5e 0x2fc201854115c2)) (q (w 0xa34004800d018e 0xa3613b82c5053a 0xf1c3d584a71309 0x197c3c784e9034e) (w 0x1504570807d011a 0x208c571825f0806 0x13f20d3c0cf0532 0xba41e384d10c56))) (q (q (w 0x15c2fe865f02be 0x21d4456822f00f2 0x2b8412f81a70392 0x2b8c03280cf0532) (w 0x15043d987531046 0x13843d741a78806 0xb845c281a7053b 0x1504570856505c6)) (q (w 0x1d4c14182c50806 0x28920d3c28d056a 0x16840f78225046e 0x92c02585050b36) (w 0x3643f8881302e2 0x231c2df862b01ba 0x97c41d81d705d2 0xb8c3d984e10f5e)))) (q (q (q (w 0x1bb43b984c10406 0x15940c882ab058a 0x150417d8ae1170a 0x19406782990806) (w 0xad43a9882315c6 0x69e0d38a29051a 0xa340d382e10ac9 0x13541ea87ae834f)) (q (w 0x1494377805702be 0x150457083170e2e 0x19406782990806 0x1d4c141882315c6) (w 0x1d4c1818a29034e 0x1ebc48c85c4851b 0x97426884d50656 0x15c32f815f0b66))) (q (q (w 0x1d4c377887500f2 0xa64201854115c2 0x14944118ae3019e 0x1d4c1418303051a) (w 0xa0e3168057834e 0x49a146c2c90b61 0x10204fc129013e 0x17bc3d787b30596)) (q (w 0x25c1c6809f09c2 0x31c05f80bb0126 0x2e141418009001a 0x1ea45708a29051a) (w 0x208c5718065019e 0x15c39681a704ee 0x1eaa020c4030a82 0x25e0f5809389d2))))) (q (q (q (q (w 0xca42df887b055a 0xa6457087b30596 0x15c396827715c6 0x208c06180bf0bfa) (w 0x1042018541019e 0x27642758362813f 0x25205dc4e90836 0x2b645c2889309d6)) (q (w 0x17f404f80bb0f26 0x3406180c7017e 0x2b8c0678ae10012 0x1cb40d382771046) (w 0x104201854100ae 0x39410940418ea6 0x15c020862c813f 0x206a020c7530606))) (q (q (w 0x15e41184030a82 0x1fc40b8812d1001 0x15c05dca8b0b7e 0x33c14c875304be) (w 0x1044118ae300ca 0x1b743d740579452 0x100c2a08057024f 0x3d607a817080af)) (q (w 0x200205dc25f0175 0x224c2fe865f04ba 0x15920d3c29902a6 0x69c37782c511c2) (w 0x1944118ae313a2 0xf742018541019e 0x5340bc8ae10082 0x5a141c75300ae)))) (q (q (q (w 0x11bc238836b0132 0x219412683b50136 0x171c40988b50ae2 0x5e1e285bf0b8a) (w 0x1e9400b82830659 0x1e3c08b87730f4e 0x20040a686a1011a 0x1bbc03e865f04ba)) (q (w 0x2b841ee89d1034e 0x10403280cf0532 0x1d4c02b882315c6 0x1a8204cc4030a82) (w 0x2642fe81a1029a 0x69c377807d0cbe 0x33c201854113a2 0xf744118ae300ca))) (q (q (w 0x1d4c57080570082 0xecc1f984fc8133 0x2344046878f078e 0x22b446f8307116a) (w 0x2a2c40085bf0b8a 0x16d436e87af04be 0x2b8c02080570132 0x2b843a980651046)) (q (w 0x33c14c84030a82 0x15e3eb8ae08083 0x134426a84fd0f5d 0x2b841d9838302be) (w 0x1e9204cc4030a82 0x13843d7809b8786 0x22d446880570132 0x2b8419585bf0b8a)))))))) (q (q (q (q (q (q (q (w 0xc4457185b5060e 0x15e3a984030a82 0xc204cc25f0539 0xe42a7834f02ee) (w 0x1e3c5d1838f0762 0x13440af838309de 0x22d402b804109fa 0x1ebc2e288d10b7e)) (q (w 0xa6404c832b0dba 0x2b8c2da8ae1019e 0x15940fb83070622 0x1d4c2018541115a) (w 0x69e04d878e8073 0xe4201854109de 0x100c2a086dd0f5e 0xd4c20d87928073))) (q (q (w 0x2941d88177069e 0xe743c78ba307d2 0xe0c27583470742 0x13f4268815f05e2) (w 0x15c0a983150082 0x171446885bf116a 0x26419586dd0f5e 0x16d457080cf0532)) (q (w 0x1d4c183831115c6 0x100c2a080390f56 0x2b8427581a68073 0x1ebc01c84030a82) (w 0xe620185410dba 0xd202bc3cd0539 0x120c262823d0ada 0x1ebc27e84ff06de)))) (q (q (q (w 0x11c423783ef09c2 0x23442b8886500ae 0x197c19585c50b8e 0x6043d28485030a) (w 0x26401c811713a2 0x2b8426088ad002a 0x33c14c87730f4e 0x150418b86a10082)) (q (w 0x1d4c1888ae30806 0x60a01ac5650406 0x25c396403993a2 0x1ffc2a081830f16) (w 0x16d414e825f043e 0xf7401a83090072 0xa64201854115c2 0xc445718041019e))) (q (q (w 0x108c3d240358ea6 0x2b84275878f0662 0x13a420185410f26 0x35c05f862d109a) (w 0x223c18280410306 0x2e142da832b0b7e 0x33c14c80350132 0x2b8c57084030a82)) (q (w 0x14da02bc7530622 0xe44f7818301f6 0x2b8401a830500ae 0x1d4c02084030a82) (w 0x1d453c8ad0806b 0xacc28387d703d6 0xbcc42b8793164a 0x97c2638b850aca))))) (q (q (q (q (w 0x28a457084e10f5e 0x7ac4118ae3006a 0x150439680cf0532 0xb2415840398806) (w 0x5ca02bc0df0083 0x15a41e8824d064a 0xac428384930c2a 0x106204bc1eb0566)) (q (w 0x35c59280998876 0x13ac3c78075012e 0xe42528057170a 0x2b8c01a8a2915c2) (w 0x33c14c81eb1046 0xe620185410e5a 0x2c9406f80991709 0x1cb401a8a2901ae))) (q (q (w 0x1f5a02bc4030a82 0x2b843d2864b15ba 0x33c14c84030a82 0x159c41180351452) (w 0xe602b80390b72 0xa64570883b0539 0x15044118ae3019e 0x21ec2df881b0806)) (q (w 0xa640f580350562 0x208c57182cb019e 0x15e20185410e5a 0x12c204bc4a70539) (w 0x26142168429072e 0x97c405862503ae 0x1e9c3d284e10f5e 0x7ac16586ed0ee6)))) (q (q (q (w 0x1ecc02b881b012e 0x33c14c8ae10072 0x208c57180351452 0x24c20185410e5a) (w 0xe6201854115c2 0x7f202bc31516a1 0x28a434985e70136 0x97c01c834f006a)) (q (w 0x33c14c86dd0f5e 0x15044118ae30afa 0xe657087d70806 0x1e3c1a980750535) (w 0x13ac32587ab0f5e 0x1e943c984e909c2 0x1504570841d0876 0x28a406782990806))) (q (q (w 0x13fa049c823006a 0xf0c04bc6930c56 0x1ebc3c7809984be 0x1e9432584e109d6) (w 0xa64201854115c2 0x208c5718035019e 0xb94049853d094a 0x2643eb40398072)) (q (w 0x192c27487ab094e 0xe43d980350f4a 0x150436e87af15c2 0xa644118ae30806) (w 0x4bc07a4039819e 0x24e03a83170d42 0x15742ee839b0f49 0x18ac30185e70126)))))) (q (q (q (q (q (w 0x36406e87730d26 0x64412f807510b6 0x33c14c882315c6 0xd451487530dda) (w 0x100c2a08039170a 0x15040938ae10fae 0x64c02e40358806 0x644293403986a6)) (q (w 0x17632686830d8a 0x1ef2049c2850069 0x22fc1db409984de 0x1d4364409b95ba) (w 0x27fc52c87bc814b 0x33e18b81b8817f 0x2c9a06cc29f0959 0xa8c53940dd85c6))) (q (q (w 0x39420541278416 0x2be20afc423025f 0x29720bbc4e509c2 0x2eba0d3c2a3062a) (w 0x2243c141fd804e 0x9be18a8a60847b 0x24f2141c23f08e9 0x4fc3c0429b884e)) (q (w 0x1b943b786bf02de 0x297444f429d81ae 0x248411f8127053f 0xad6151820b050a) (w 0xca43b689070cf1 0x16143f888090b7e 0xa0c139893885e3 0xc9600684750182)))) (q (q (q (w 0xa1415e82b50585 0x11f424f87ea856b 0xc9416182b50702 0x69a192c2850012) (w 0xa1416182bd0416 0x123418a800a834f 0xaf41058511054a 0x82c13782850586)) (q (w 0x1444152848d0586 0x69e14282bd034e 0x2b1c5018a550401 0x1e0a100c1db0552) (w 0x6743c8842703a6 0x1a743bf867d01ba 0x1dbc3c687590f0e 0x13c427782990f0a))) (q (q (w 0xc5406b8503087a 0x80407d810f02ee 0xc5c14281a70216 0x248448181ca83a7) (w 0x9bc0aa893484df 0xa14085810f03a6 0x8f20e9c1a7064a 0x13ac17083e1149a)) (q (w 0x44c553847914ba 0x5dc0d38315064a 0x8f6142820103a6 0x11e414c84eb0311) (w 0x2b3c3af418988fa 0xf3c25086610d8a 0x133c14c84f50776 0x12342a580891246))))) (q (q (q (q (w 0x24e428881370826 0x14c09a82d10312 0x35c21e815100b2 0x4b414281d302ee) (w 0x69c11e8103060e 0x6440c3829880b3 0x1764373867109e6 0x40c02c86e10c0e)) (q (w 0x5dc21e812d047a 0x74c0d380d7064a 0xb8c04488fa80b3 0x238c3ff81e507c2) (w 0x1aec0338656830f 0xf3c250818f030e 0x35c08984130776 0x19c0818aa680cf))) (q (q (w 0x144437c848d14e6 0x11e414c84f51272 0x15402d894d0456 0x164490821f0396) (w 0x69c18a8325087a 0xa1410081d302ee 0xa742cd8a9e80b3 0x1c40968921043e)) (q (w 0x1fc4409885b02de 0xc9c33e85bf0322 0x7d41f082c505c2 0x1e1c35f825f0406) (w 0x13bc14c878d0eb2 0x80402c848f09e2 0x35c142843d0556 0x74c0bb81a7062a)))) (q (q (q (w 0x16e23280e080b3 0x16fc213888f127a 0xb8c0c883270f22 0x1afc33e877f04be) (w 0x10f43c687590f0e 0x13bc4674067858a 0xa1414c806709d6 0x1e42033ca63064a)) (q (w 0x145c17181910536 0x1e1c35f867d0efe 0x9142798a0310f2 0x44416282a300ce) (w 0x74c02c8a6301fe 0x5dc142843d062a 0x203441d4059834e 0x2ee03a80ba80cf))) (q (q (w 0x11b2070c9c31075 0x24c15d41778842 0x1f640558666830f 0x61a055c25f04ba) (w 0x10220c4c1f305c6 0x5ba0c7c79d06aa 0x29043d686cb0266 0x16fc3f8888f031e)) (q (w 0xc5c354819d0652 0xf8416282e10d12 0x29c406e81f50fba 0xc1c15a80d7047e) (w 0xf5c3b3800715c2 0x4dc08287ba834f 0x2b8423c8643000e 0x8fc4ac8313034e))))))) (q (q (q (q (q (q (w 0x17a082c3070c86 0x157c2d6855708ba 0x10ac21885990b1e 0x24f400d81ef0b82) (w 0x6743ff8801065a 0x152c29086a90156 0x8643d68689062e 0xf8416282e10422)) (q (w 0x123c06e81f50fba 0x2a449c851708f2 0xaac5708767020a 0x1de43e386f70f8a) (w 0x190c021821f0532 0x8fc5388203060e 0x18ca02fc3110626 0x5bc36581550216))) (q (q (w 0x11d419485bf0fe2 0x1a2448f819d01ae 0x4b416282e10416 0x16206ecae11242) (w 0x1b2c09a80ab1526 0x2a9c0aa854b0206 0x11e431985110df2 0x7d410780d708ea)) (q (w 0xf8415e81e50412 0x29c435480dd14c6 0xc4418a83170ece 0x2b8414c805f1242) (w 0x29c202fc3130f8e 0x2b841f081f1062a 0x248a055c05f0626 0x376570815502a2)))) (q (q (q (w 0x416570847d0701 0x27f4129824114e1 0x41431981fd03f2 0x2b8418380ab01ba) (w 0x2ae02f83130f8e 0x223c05483d7031d 0xca449e85bf0a2e 0x1f74344819106aa)) (q (w 0xb8436580230ece 0xb1409382db05c6 0x8ac1ed8a710f16 0xad449080d7044e) (w 0x1f1c570805f0156 0xa0c11840238626 0x11e40e781fb08ea 0x17e57089011272))) (q (q (w 0x2ae0c58075107d 0x7d402f84871541 0x29ac2468a7281bb 0xf840fa80dd0a22) (w 0x2b8453182bd047e 0x4164268aa681bb 0x1d7436180ab00b1 0x41418883170d42)) (q (w 0x15414c80dd08f2 0x151410f83070456 0x3406b81e50046 0x298c1f082bd00be) (w 0x40c0de40ab95c2 0x11e432f8aa70146 0x82410681f50d4a 0x248c007875d0532))))) (q (q (q (q (w 0x1ea41898311062a 0x21c4029804f0d86 0x340558921115a 0xf8415e80d700be) (w 0x151417d8ae114c6 0x11042c0400f8046 0xc44027c6c30eba 0x4b417d88ad10e2)) (q (w 0xbc402d876c80bf 0x27ac33c875b05c6 0x1fc444485bf0652 0x16e162816f0b0a) (w 0x223c404847f0a65 0x1b442df85c3084e 0x1b0435d82e30652 0x4d402d866f13d2))) (q (q (w 0x2b841628311062a 0x3fc0858317001e 0xa8c096805f0222 0x8c2a28ae11242) (w 0x16e06b800f058a 0x16a02fc47d154d 0x17c32140a3860e 0x1c00481110146)) (q (w 0xc940e540a395c2 0x16c57080a30456 0x85c028865e8147 0x2d443ae81950422) (w 0x28c14c86430d86 0xb140118545037a 0xc1c00782a301ae 0xc5c188805b047e)))) (q (q (q (w 0x28e14f8a7280a3 0x1d743d9819d0535 0x145c3508793171a 0x16fa055c3170622) (w 0x67419484270822 0x1e4c5c6875d0f66 0x2a41eb80dd8d42 0xc5c028810f0156)) (q (w 0xb1401185450622 0x28c17082e301ae 0x2b8402d82a3047e 0x1d42d14051801e) (w 0x1514151805680b7 0x3c48f820b0046 0x3e45d8ae100a2 0x8e32a85470ccd))) (q (q (w 0xc5c028c70d1171 0xc442ef80579176 0x52441740a39176 0x4160d785928153) (w 0x2102093c00708d1 0x77401f41518682 0x62e0cc856e807f 0x28200bc06b002d)) (q (w 0xd140a840a18a52 0x65608482de82a3 0x5a0d3c10305d5 0xb9c00540178346) (w 0x145c28941bd85da 0x63c34483d7120e 0x63e3ee840515c2 0x1b54299801b15d9)))))) (q (q (q (q (q (w 0x285200dc0451512 0x9cc45841d381f2 0x2b84202805e83bb 0x13c423c851483df) (w 0x2b840c181ef0182 0x3940e8872c83df 0x2b8428983d70812 0x72c5af8427001e)) (q (w 0x24f42df8517111e 0x2d7c2138afd0652 0xc2411580a3171a 0x22c188800f0732) (w 0xc5457081dd03de 0xf220e8c3090456 0xabc14a83f5015e 0x39416688e70232))) (q (q (w 0x17cc2dd8579084e 0x18ca057c88f0c6a 0x54c02f41ef8a8a 0x101457081d100bf) (w 0x144c4be892e83a3 0x20240c781f18a36 0x29c42df85c3111e 0xc5418982c90652)) (q (w 0x28c570831115fa 0x3c49580e5080a 0x63e0a98545171a 0x2b84055897301b9) (w 0x2e3457e82c9062e 0x2c0f8800f1256 0x22b418883150626 0x2b840a9818f0f52)))) (q (q (q (w 0x3c49580e5080a 0xa4c37140ab971a 0xac404e801f016e 0x15dc20584090232) (w 0x714211887b111e 0x2b642ef85bf0b86 0xc4457e82c90652 0x39405586430086)) (q (w 0x140c0078b8d1256 0xbec20280a315c2 0x9440c1401f83a2 0x54c0f788ac8157) (w 0x2ae18380aa816f 0x3cc4e880f903dd 0x2ae00f822b0156 0x17e570805f0611))) (q (q (w 0x11e206ec421008d 0x2ac02f41198966 0x25cc204405f880a 0x16fc49e888f0a2e) (w 0x2d7c58182cb0842 0x47408d85df1142 0x60c0bf80d70366 0xc1c188895915fa)) (q (w 0x24ac0518ae1062a 0x7c02f8299001e 0x2c4406e85de80bf 0x2d7c2e38a1d10ca) (w 0x2be416282f30652 0x28c0bc808d11c2 0x7c1888afd062e 0x2c2028153154e))))) (q (q (q (q (w 0xc541898ae11146 0x17c1848155016e 0x2ac24e80308157 0x2c23c803b03ee) (w 0x101457088a3154e 0x3e418a81530626 0x17c1848155016e 0x155200fc8bb003e)) (q (w 0xc54594405f894e 0x22c428d892f0157 0x10745af88bb15c2 0x3e64c089d681bb) (w 0x3e439b80bb0e51 0x1c944f0888a81f3 0x11c36240f981f2 0x1b3441d85c710ca))) (q (q (w 0xb1407c86bb0d7e 0x126427782991486 0x11e4458847d143a 0xf5c06e8b5f1162) (w 0x7c051800f15c2 0x5ca06ec8bb16c6 0x21645af40f984aa 0x1ada06ecae101ba)) (q (w 0x2684023411b91ea 0x63e165856a823b 0xc5c35441c58dea 0x24ac45d80a3038a) (w 0x3745b18afd001e 0x7162a2801f1456 0x22ea0e8c4210bbd 0x6a0f7c1c50b5e)))) (q (q (q (w 0xca42df887b03a2 0x7143b9897b0c7a 0x3c49580dd0596 0x7c5158b6315fa) (w 0x140c05188bb05f6 0x63c38a401b95c2 0x3c49580dd0036 0x7c5158b6315fa)) (q (w 0x7bc0ad804f0146 0xb2c51580ed038a 0x2d8c06e892b15fa 0x87200dc00f003e) (w 0x5c42778af900ea 0x7e051856b0146 0x2be2027c0a310a5 0x139c14c807509ca))) (q (q (w 0x202429884a71622 0x2d8405183290b86 0x2b8423c85110a2e 0x56e273829881bb) (w 0x13c3f880dd02e1 0x24aa00fc01f0146 0x177a027c00f0596 0x154426880dd8a7e)) (q (w 0x14244b08532838b 0x170c40481c50a2e 0xa6457c80211076 0x2c4427884ef093a) (w 0x746570847909c6 0x6c00c804f0146 0x129c2b041ef801e 0xcec1c8857483e3))))))))) (q (q (q (q (q (q (q (q (w 0xd34217842901e2 0xd6c2ef80b1092e 0x213c240836f069e 0x1fbc34084190562) (w 0x16fc2e1841d10f6 0xa640f58329127a 0x4340f88b1109ce 0x228c16880a3002a)) (q (w 0x64495804f15c2 0x2d84515800f0036 0x72c05b83088163 0x7ac06b89d281e3) (w 0xca414c81830b7e 0x554184822b00aa 0x28c5b080b101e2 0x28ac007892b009e))) (q (q (w 0x104c25140b19176 0x154124818303ca 0x3c40aa8309043e 0x2024299841d06c2) (w 0x12942df85c31026 0x2c4414c80671076 0xf9405884e309e2 0x7bc28885150a2e)) (q (w 0x28c00f88bb1456 0x2b84007801b0032 0x129c588401f809e 0x145c5b084e70a62) (w 0x2b8423e851109e2 0x7be1888afc81e3 0x7e00f81f19176 0x2c4457c80210389)))) (q (q (q (w 0xc4457e8a1d09de 0xa6423c88bb15c2 0x22c428d847909e2 0x64051801f16be) (w 0x7e570800f0036 0x145c25184a500cd 0x60c0e285150826 0x92451581e503a2)) (q (w 0x4b458884f50176 0xc544ac821f003e 0x6414c8af90042 0x204c570800f0036) (w 0x2bf402783290b7e 0x2ee05188bb0622 0x7ac28b805b0161 0x138c50e8b610a22))) (q (q (w 0x24ac051804f0176 0x87c006831115fa 0x2b84007829915f2 0x374588405b9176) (w 0x22c44b78a1d09a2 0x2be4010805b16be 0xa641888afd0146 0x2b84007801b0032)) (q (w 0x1394588405b9176 0x2d840f587ff04be 0x28c10f805b09de 0xc4457e800f1256) (w 0x4b418482991176 0x4b432188bb003e 0x3c202dc8bb003e 0x13c19485c31012))))) (q (q (q (q (w 0xc2411581dd16be 0xc5402d801f025a 0x28c45d831115fa 0x116c19f401f95c2) (w 0xa1445d404f88ba 0x1ac334400f801e 0xd4c2b188dc80b7 0x2c6211894a8147)) (q (w 0x1a0a05dc74f0e8d 0x7ba06ecb8f07d6 0x24ac166842f023a 0x2e345af8b1115f2) (w 0x1e040a2874081e3 0x15243a841458d7e 0xf941448514838b 0x25bc121820483a3))) (q (q (w 0x1fe447941f59162 0x1b420fbc7bd0f82 0x1404391411b8236 0x1da416587e08403) (w 0xb4c40c42038e6e 0x19e45598768841b 0x1d7c3ac87650eda 0x8661668a06841f)) (q (w 0x1b12113c24312dd 0x2e7c2ce422b9522 0x1e243c6867d0f22 0x476165811c8463) (w 0x8f636680750f19 0x2d82120c2cd1565 0x23da121c1eb09de 0x4ec46c425181ae)))) (q (q (q (w 0x21ec156813b83d6 0x2d7c16583290b7e 0x14427381210532 0xc5c26f84e315fa) (w 0x9dc1f1850b0622 0xd400f82851256 0x23da090c5df1176 0xc5c57e80510596)) (q (w 0xa1449582770622 0x95645d8035003e 0x177c1bb88bd16be 0x48420a841701ae) (w 0x127423c426f806a 0x1054137834d1332 0x48609580350242 0x2d7c20b80d704a9))) (q (q (w 0x7c2a8896f0a16 0x2be2137c5df006a 0x13c427782990a7e 0x90c14c42738bbe) (w 0x7c142892b09ea 0x4a2141c8bb006a 0x3c4014803b13fa 0x9cc14184f306c6)) (q (w 0x10642df887b109e 0x95416580d70652 0x152c588892f16be 0x81413784d109b6) (w 0xc5457e80510542 0x9dc1888303062e 0x7c142892b0502 0x177c09588bb006a)))))) (q (q (q (q (q (w 0x14609083470682 0x3c601a84f30041 0xb2c16288a116bd 0x9dc5b18afd01c2) (w 0x22ec00f82851256 0x139458880f10532 0x3c601a80510042 0x3c4090c31100ad)) (q (w 0xa62078c5df1176 0x3c4121812989e6 0xa1449580510042 0x14645d8035003e) (w 0x2d7c21d83f91719 0x7c142892b023a 0x180c2e480351176 0x2be4028841d008e))) (q (q (w 0x4760f780f18bbe 0x4842738b111176 0x22ea095c5df1176 0x4ec49541218242) (w 0x22ec01a801f050a 0x138c08e8b108277 0x4ac14c81210276 0xa0a08ec5df1176)) (q (w 0x47427784f309ca 0x2d7c21d8b8c823b 0x15c07082cb0592 0xa14495827715fa) (w 0x177c45d8035003e 0x3c2095c11d00a2 0x2bf402b812b0252 0x22ec58883110bbe)))) (q (q (q (w 0x213c1658aca80af 0x2d7c21b802e81e3 0x4845b18afd01e2 0x287427289990042) (w 0xa14495827700ae 0x177c45d8035003e 0x2312017c11d00a2 0x1e32028c3b50c1e)) (q (w 0x2b458c40579736 0x219423681850346 0x86c1d484930c26 0x290c08ec34d094a) (w 0xbbc20e83fd0bfe 0x2e2423981eb04b2 0x262c14c8a5d10ee 0x13b418c8ab5073e))) (q (q (w 0x22ec5d58453087a 0x2cb423186a10f4a 0x2ad2095c0350a36 0x76c26e84bd1582) (w 0x118c095832083b7 0x2eac45d81db165a 0x1a544c4412b806a 0x13a458e8877083a)) (q (w 0x1e94350812b0636 0x2eac22985490f5e 0x146c59684631176 0x2b0c236412b806a) (w 0x12f40d2841d1486 0xc6c2748b1d10ee 0x22ec01a851b03b2 0x11cc0f5811c83b3))))) (q (q (q (q (w 0x9f420e85ff1712 0x262c14c8a43042a 0xbbc4978ab5073e 0xc844f2843d09da) (w 0x4ac34c874703b2 0x22ec5d5845303b6 0xd428d8b2d08c6 0x11b4145846a823b)) (q (w 0x1ccc07286868257 0x12420ecc3850812 0x2c7405680e5075a 0x5940b48b7f1316) (w 0xb8c17782110642 0xb1401a851b0476 0xc7c23341658546 0x10dc1be887f02ca))) (q (q (w 0xd0420e843f06f2 0x59608e83450686 0x1a8c3af81a10cc1 0xc7c383416984e2) (w 0xa8c0b2892f0476 0x4741a280350a36 0x6861bd88a082cb 0xd408e81651486)) (q (w 0x1da41e18758823b 0x7be1e1875082cb 0x2dfc0d58a950175 0x113442c40bb963a) (w 0x2b6419482770b7e 0x262c58e80e50176 0xb1417782e316fe 0x10cc43f85ef083a)))) (q (q (q (w 0x25bc45d84d7125e 0x47444380350a36 0x81426484ba840b 0x221c49785ef0866) (w 0x25bc45d84d70a36 0x76a102c11d006a 0x8ec15184dd0342 0x221c45d84d5040a)) (q (w 0xd408e822712de 0x1e3443587d2823b 0x1e2451187908343 0xe120edc4fd0786) (w 0x1f32023c0471136 0xb4c3684205823a 0xdb411c42158cde 0x90e53187ea8473))) (q (q (w 0x956132826913d1 0x4d618883170269 0x182132cb8f0d89 0x88a030c07f006e) (w 0x9844354223894e 0x146c497426980d6 0x9c613b801e84df 0x8ea139cb2b0e59)) (q (w 0x8e4236427d84de 0x1f040d6866a8473 0xa2e0048a108507 0x7a149c0e91519) (w 0x8ea140cae10502 0x228413784890546 0xf8c21a84168537 0x1a0c0d28678853b))))))) (q (q (q (q (q (q (w 0x674351429f8cda 0x1a414785868543 0x1da2034c1e1078a 0xad457141e189c2) (w 0x1384250428f821e 0x7ac2f38569049a 0x25ba152c6570916 0x129c3b68a3309ae)) (q (w 0x12840f583c70b56 0x7f439087250ed2 0x1d8c2608065163a 0x2445484e90eca) (w 0x1f432b808b0532 0x9420c808d0042 0x2c72046c9870052 0x1d6c1528725123e))) (q (q (w 0x1f44548299011a 0x9400480650116 0x9e01384e90eca 0x156c2cb80030449) (w 0xa4410382350ab2 0x169c15982b1049a 0x5d42c2858710da 0x13042818065096e)) (q (w 0x3b42a486df0ec2 0x7ac3ad80270d76 0x13a43b281fd0e4a 0x5d414883568007) (w 0x16a443685670562 0x7ac127803d0b4a 0x7f439280ed0006 0x140c0328b1d0a92)))) (q (q (q (w 0x9c35d80150eae 0x13a43b2875b0eba 0x7f428740038532 0x195c0cb8b1d00d2) (w 0x1fc047875f0eb2 0x13a43b2875b0006 0x2d12001c0270d76 0x9c35d875d0266)) (q (w 0x250c270816480d3 0x107401386bb00ca 0xc3af80250832 0x9c06780690052) (w 0xf340f04069963a 0x93411a822480ff 0x180c2d08569049e 0x250c2388143027e))) (q (q (w 0x7f439281eb00fe 0x195c42385490e7a 0x13b414c80690102 0xc20c841d0ebe) (w 0x1d5c26080650eba 0x1d9401280150dbe 0xa427480270d76 0x5608e8a3e8007)) (q (w 0xa6a013c84b07e1 0x16401a4069844e 0x3e007803480b3 0x1a0a03fc2a305f1) (w 0x298c01a40818b3a 0x23e1628984811b 0xae2068c2d701a1 0x13ac007413384be))))) (q (q (q (q (w 0x31406082b4827f 0x3161428939154e 0x5ea0a1c9650831 0xffa0cbc14b00f2) (w 0x6c40cb41e181fa 0x1a0c2aa87c0832f 0x229c18541b18e5e 0xb3415841fd84c2)) (q (w 0x4be213812e850b 0x28214dc2e50579 0xe2a0fcc1f903f6 0x175c1ac801d0002) (w 0x134c2d684c30b1a 0x11bc1e0842908c2 0x22d4468886508e2 0xf0c2df85c50b8e))) (q (q (w 0x10f44f8828e8003 0x10f42788708803b 0x21b448482b283f7 0x2ea147c24d0b4a) (w 0xc8c14fc29f062e 0xa961cf80348547 0x1e40bf815516fd 0x2dfa154c6050ce2)) (q (w 0x6145c782a9136e 0x179c1da42a98d06 0x1ef413487828573 0x1c4c3dc872f0cc2) (w 0x129c0d842cd817e 0x1f044e687b90f7a 0x24a43cb846c8363 0x2a24103824c85af)))) (q (q (q (w 0x169c2c2886d03ce 0x1ac0d041e78b0e 0x6861d787370cd2 0x11cc103c5150069) (w 0x216401a42db87ae 0xb9e13b895e85bf 0x1e32175c02112dd 0xf1c13441a18342)) (q (w 0xbbe274801e84d3 0xd2178c4ed16bd 0x31400c428b8516 0x16c3c6430390fe) (w 0xc2e51d86d080b7 0xd218fc5110069 0x212c01a432188ee 0xc9e28d80348647))) (q (q (w 0xd2198c3e50069 0x253401a42898512 0xd164b78034867f 0xd21aac91f0069) (w 0x4dc01a43579332 0xd6628f8034826f 0xd21b0c8b10069 0x290c01a43638a46)) (q (w 0xdb61ec803486d7 0xd21bbc9970069 0x2ad401a4379954e 0xe0625d803486f7) (w 0xd21c6ca4d0069 0xb4401a438f8fd6 0x49e093803485a3 0xd2010c0210069)))))) (q (q (q (q (q (w 0x185c01a43918d02 0xe6e2868034872f 0xd21c3c3870069 0x248401a425984b2) (w 0xe7e4b68034873b 0xd21d0c8bd0069 0x140c01a40db81b6 0x7760ee8034875b)) (q (w 0x2b8215ac2b50069 0xc9401a43b18a06 0x89e1138034864b 0xd211dc23b0069) (w 0x7d401a427d84fa 0x9be137803483eb 0xd20e8c1d10069 0xc01a42438486))) (q (q (w 0x1a603480348007 0xd2013c0270069 0x31401a429d853a 0xbae1758034818b) (w 0x81201ac3030069 0x20d2181c98b0596 0x5240b443b3846e 0x6140c0817d010a)) (q (w 0x103c1be80308293 0xba018c3750886 0xa9c06a437589da 0x32408f840102c6) (w 0x26dc1448331082e 0x2b5c3d240c9820e 0x47e441817481ab 0xb720b1c1ab0545)))) (q (q (q (w 0xf0c4a542a38c0a 0xb761a08bb6854f 0xdf656f84231039 0xede34b83171315) (w 0xeee33a872f033e 0x12a44c783191491 0x254c32943c18636 0x1cba1ddc3bb0782)) (q (w 0xeec35b43c1831a 0xedc14b87250782 0x1e403e8894852f 0xeee0d28746876f) (w 0x2c62141c2830ed9 0xf0658e8b17035a 0xeee39e83bb0d31 0xf1e27083151175))) (q (q (w 0x1b8206ec16b01b9 0xf2650786310c0a 0x1d7a150c1ab0541 0xa8614f82a114a2) (w 0x68e33181a30261 0xf3e350818d0f49 0x97c3f384850dc1 0xc57e43d5848a)) (q (w 0xf664f8839c8007 0x2bf21edc4e915f9 0xc244d7876d0736 0x7b414784a701ae) (w 0x1d9413481eb0eb6 0x12841ec872507b6 0x27c403c80550cae 0x1c241d780030dc2))))) (q (q (q (q (w 0x19427b89ed1152 0x2a2c12f84fa8007 0x2cc1f6838480ab 0x1bca147c88f0786) (w 0x21e043808b0e86 0x4c37981ad0dc1 0xee01d81228027 0xd2c44385d11659)) (q (w 0x114c1b8408b8692 0xd2647e832a8247 0xd1e1a384eb09bd 0xf9c1a183fb10ed) (w 0x1a21a5c0c107ee 0xfec1a34385883a 0xba1a3c9f707ce 0x13941a343d989d6))) (q (q (w 0xd32060c0c107b2 0x22c21c43478116 0x460458010869b 0x10ca005c08b0015) (w 0x22c2f743db8116 0xf8e0458a3287c3 0x297a015c08b0055 0x22c0de43e58116)) (q (w 0x8ee045823a837b 0x7d213ec08b04f9 0x22c2f641f58116 0xa1607282848117) (w 0x61a1f3c27706c1 0x77e0ef82d90056 0x1dd21f4c5450ee5 0x13843bc43eb8332)))) (q (q (q (w 0xfac35e43e987d2 0xcec19a88e887d7 0xfae1f5875687db 0x1dd215fc5c9057d) (w 0xfce30985e50fd2 0x13ac3bb876f07da 0x1c2c19b833509d2 0xfb657783e90ef6)) (q (w 0xfb21f9c3f312d5 0xa6a1f6caef09da 0x27433d877d01ae 0x225c44484230842) (w 0xcd43f483c30bc2 0xfb43938339066e 0x152439f409d8ee2 0xfd6270800e8673))) (q (q (w 0xc9c034851d07b5 0x58c1c2894a87ef 0x20c401087750786 0x10f43ab8337066a) (w 0xebc04983e90ef6 0xe161f6872700b2 0x1dd41e181630161 0x10f43ab8337066a)) (q (w 0xfa43bd83ed0e4e 0x127c0c382e50cf6 0xe143b880c508f2 0x2c61f6872700b2) (w 0xfb439382e30155 0x58c1c682ba82c7 0x2c42748093018a 0x58e1f483ed0e4e)))))))) (q (q (q (q (q (w 0x79435e83eb1525 0xaf415d80d7021e 0x1c2c12f80590126 0x10f43ab80b109da) (w 0xfa43bd83ed0e4e 0xc541f242bb82c6 0xaec16c82e305cb 0x26a15dc3ed0e4e)) (q (w 0x35c08786bd07d6 0x1c2c0b182bb0586 0xcd402c80b109da 0x1c9c049843d066e) (w 0x4fc3b740b187da 0x22c04d870a82c7 0x16f435e8317026a 0x40c0888109021e))) (q (q (w 0xfb43938337066a 0x2743ba408b81ae 0x24c1f4877b0116 0x1c9a045c3ed0e4e) (w 0x22e04583ed00b2 0xb9204dc49f06a9 0xaf4105809b06ee 0x1c9c04583550126)) (q (w 0xfcc3bb408b87da 0xcec19b83350116 0xfa43bd80b10efa 0xce41f6872702c6) (w 0x841fb408b8ee6 0x2760c4800a8137 0x2c60c882c902b9 0x8bc114802b0395)))) (q (q (q (w 0x42603e81828057 0xb02052c0a514e9 0x14bc117802b080e 0x132c1ab83468057) (w 0xc1c15a416389ae 0xcc40e54189880e 0xd345478151082e 0x13340e841518682)) (q (w 0x8f409a883e83a3 0x4d627586cd043e 0x35c088810d0d22 0x544274822d0532) (w 0xaee11781d10396 0x1a2c36680df0269 0xa64348873702a2 0x4d611784e9045a))) (q (q (w 0x2fc2d481a90da5 0x19403e824f0cd2 0xfc0df41a98f7a 0x7fc03182090622) (w 0x6a401881810c9e 0x87c348813509d6 0xd0c11682990452 0x10740a8868b09d2)) (q (w 0xaec20d841907c6 0x74411781cb06b6 0xc611781890682 0xca439b82c50055) (w 0x269c3f885bf1592 0xa64366823d0372 0xae3558769045a 0x61403e8b010cd1))))) (q (q (q (q (w 0x72c086817d0306 0xc5c183802b0192 0x8b414c822f043e 0x1ebc3f087690f1a) (w 0xc40b1831105d6 0x4641b5402b89d6 0x112c15340318702 0x11544b3403f808e)) (q (w 0xbba023c08b08ae 0x18e43682af04ee 0x1c12064c4e9005d 0x129c217824104d6) (w 0x2760ef809c8233 0x1f8209ac3130015 0x4b42c0838d05a6 0x10f43b48191067e))) (q (q (w 0x47404487bc82a3 0x44406b82b702a2 0x1a2c08786cd080e 0x4b42c041118206) (w 0x2f4c0c3833f058a 0x1b340c8840701ae 0x1a2c21e8769021e 0x13a408841038206)) (q (w 0x24c5cc41038206 0xc5409a4111803e 0xf4c1aa891103e6 0x44408184e90126) (w 0x8e4194410397a6 0x157c2df85f90656 0x269c37e85830fe2 0x1ef441e84eb047a)))) (q (q (q (w 0xc5c0dc86ab1616 0x1f2437d83f10532 0x1da41ee86cd0f5e 0xda2088c08b0622) (w 0x172c2ea81e31592 0x96c12b82250b3e 0x169c2df824d049e 0x16142c387f1120a)) (q (w 0x13ac11e4151934e 0x1f4c0b1c69102a2 0x6e427684e90532 0x1da4088814f0d56) (w 0x10c1ee83110d9a 0x1cdc19886070f5e 0x62617d84c10206 0x6e427681630531))) (q (q (w 0x4443b4814f0d56 0xf7436687af0622 0x130408187370086 0x2b32088c7d305f6) (w 0x1da41878309065e 0xa64348823d0162 0x3dc36683f10d16 0xa2c06b8107017a)) (w 0x44430384eb0f1a 0xeb40c482070642 0x58c1030e6e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3579434319807250371930050466904268140743753757),(1,58035339139938382456430656),(2,14647012050793696149510),(5,98967590600839),(7,1917111),(8,98967590600851),(9,7084207329024163233825),(10,7084387447167446081600),(11,53337301812014360908795231627752177681),(12,14362787926),(13,15704932439),(14,7932942225441410826304),(15,1917106),(16,14832820430),(17,128655343878160),(19,8670811983991410868358),(21,8855495619503067586672),(23,1917143),(24,9187532508680254988440),(25,963870386419859479),(26,15168356438),(28,255044967790932804961032200217),(29,55616823422429918951276679),(30,31131869222130632009891854),(31,2292167330180540375683442506514464),(32,11437274089914821189654),(35,289712427268423716297037643828),(39,122407429003680743806222365),(40,299615645461855750389538013198),(42,4169450606597081784352),(43,8855473096552094556231),(44,12550856782),(45,8855364976076176875535),(46,105563720712225),(47,36574175471421784959795225),(48,435807790716356108556700885127),(49,1896142440474533910),(51,299616552525263421529146122272),(52,16711909592),(59,995414829023428760),(61,6457072074813548388382),(63,1116998273120665752),(64,3083225875400515832252913238269984),(67,7084337941660231131169),(68,9150666050926625734753),(69,67),(70,102816686727303),(71,55916988589755603762937888),(72,932341340804694166),(73,12550856883),(75,4169432579004432777248),(76,1080981568514555993),(77,136905372655822),(78,1121499123834781831),(79,279800745413397015364444094489),(80,1035928528602734689),(81,31435871731116696058249230),(82,569514684466311547505743290383),(84,824246153520504977),(85,15235244200),(87,849263441162063704976221536281),(88,72544220114969130139959408),(89,562165413741641321675455296180960576946210),(90,282270278373146871828672757766),(91,8633918487047965851782),(93,105565599760417),(95,131955220938833),(96,14161666199),(98,124259176767671),(100,1892567),(101,299615645461932318730632953888),(102,15436898479),(103,105565666918433),(104,55315034689386229911437448),(106,136345482371159),(108,100617461899414),(109,16174768309),(110,85772107784223),(112,279794095989347741577211330592),(113,12986944724889504055321),(120,4464404830053416091680),(122,34154552692529633180205070),(124,279803768244540444497489870862),(129,131955825238128),(130,87421711753363),(132,716157013214765191),(138,963870386017198219),(140,30243466342993516961147689023754674193),(141,9150449851754554531870),(142,2039994),(143,16624574865262352122691598),(144,15704268833),(145,12987503185538090393632),(146,299615645240548864700216434720),(147,968376736504078475),(148,1695790),(149,871582330290318916059782643791),(151,12618117929805699014681),(152,810742502202245148),(153,279805884528870633537433624608),(154,102815881298055),(155,136904365793463),(156,255039526444008785631066185753),(157,128658295873575),(159,1695927),(161,69521204589650608743833750),(162,927843788423544859),(163,1825580289944514897476308764278790),(164,7637816825065451446305),(168,698901784668333382276886589878087141034494695784644198410),(171,842260002139947146),(172,1080949679992610849),(173,1974318),(174,195611453197918226425913270294),(175,12618009843414642122777),(176,708176662587380121594640662619),(178,8855365002463449587776),(179,1925166),(180,105563586428961),(187,12987052816778924843040),(195,102816686727334),(197,34155733486838174628306975),(199,1292599617871339552),(202,8486470661088258408595),(203,716158662482206859),(208,39881505337842623694847602782835703855),(209,54408008319310177917214753),(211,9187559539076192723097),(216,614090803521047506708350033967),(220,105563720744993),(221,4665484102188652763256395961466894),(222,869296444452053127),(226,131953878499419),(228,74960485190077466081837190),(230,98416089710726),(231,124804368777350),(233,788217356300263559),(234,92918531571846),(235,34154552733070276633559054),(236,846820506821127387566534443087),(237,911198830801286066893874798640),(238,1121494175294251146),(240,968380033428308121),(241,194621209395299),(243,86743637538542289527496718),(246,594269252609454745176567570470),(247,8855274878243026100282),(248,1916992),(250,1121520566794617000),(251,931005871798895162593184219232),(252,824254950284402785),(253,127005874454574),(254,279803768724034196522601160718),(256,9150449853955188408377),(257,9150666030035837517881),(258,1523832),(259,15168323762),(262,299615645461932312132623532057),(263,5030631862445306798845111413702688),(265,279794095952431733781381193750),(266,9150296712868308394014),(268,36574175471427282517827601),(270,1892398),(272,58035339135439730027274273),(273,299615645461887276137289482254),(274,10994736881380184383498),(275,16711909549),(277,927828391099752463),(280,41210936217151951820151936521968410656),(281,1053944578930204810),(285,136901278662824),(286,8855364983772758269967),(288,299615645461932311582196629529),(289,8486344548204064129174),(291,8486430102296889712670),(292,11142342363015744405542),(296,5571209475026080645152),(298,6641625099887354978334),(300,1121528264047075497),(306,711654513232322590),(307,869290946692645017),(308,34155954825249060334985233),(310,14362001441),(311,16711876777),(312,1916979),(313,837769589873172507),(314,128655343943704),(317,1271282688770091462077457424766480533688680471),(318,136903694647468),(319,824246703410520199),(320,15705006261),(321,1116998270368808993),(322,11437526309087280939033),(323,8855486620552029077654),(324,12550824083),(325,1035946125620854931),(326,2398324455051618361358),(327,4605263154588083785193258374979610622590205986),(329,11437373171306787553299),(331,12214255649),(332,1425454),(333,1121496924475826326),(334,118211795427478),(335,105563317084184),(336,105563586494497),(337,64985666478548567410745440),(338,136904970092726),(340,7932802596809591758872),(346,102816619380886),(348,1945599024791339022),(351,1950120765420929071),(358,594280739692488682296818008151),(359,1892538),(360,14430150834),(362,10469466140),(363,106391228158818840012849184),(365,11946188883),(366,136354006147224),(367,16711827634),(371,1950157048633409558),(372,1072111387911702669827462397966),(373,136905037111502),(375,1892530),(376,16644431992),(379,8855364983771751915550),(385,102266795728953),(389,9150296712870456139806),(390,279798327561762288056119066655),(399,16376414386),(400,15772475619),(401,102816350814342),(402,12550856851),(403,2040053),(409,19647110820264355939172366),(414,8855270421928506237040),(418,16712040668),(419,14228750536),(420,11806997166751857778720),(421,9187559539076125843607),(426,102816619479190),(428,136904365793461),(430,1040450275608486038),(431,842273747645841542),(432,16711958706),(433,15168086194),(434,963872582959571002),(437,16712007864),(438,1099006964489633939),(440,12987016787981905813536),(441,105563317993505),(442,1761455),(444,124259176693906),(445,136904970133686),(446,240186664709775253519741476889),(451,8633918495294235951238),(453,12175328519691929477130),(455,8486344547653704138886),(456,127243907094936548807204902),(458,127243907148985244444270679),(459,118761685508243),(460,1116998272919207993),(461,1121525513992978611),(462,102816619511962),(463,16711958738),(464,16712007896),(467,968361341327909006),(470,115),(472,1917043),(473,91277921235013572783104045),(475,6715330995445109481526),(476,86871888756769),(477,864793393505976353),(478,58035339139943329654644769),(479,13245271208861257801798),(480,105565599694881),(483,1974445),(484,64986847074673984699244608),(485,824246153520562329),(487,85767947034655),(488,3547423),(489,16107561072),(490,475417035532276995045563179055),(492,1761487),(493,136903762043084),(494,1058448728715944075),(495,10588822942266880737311),(496,136903761952921),(497,1121515618388508818),(499,16711958579),(506,1974455),(511,869282149592932502),(542,1581239),(572,15705358563),(573,74961887183172657987985472),(577,32947139713123221101887532),(578,87421443252359),(586,9150512881256066572303),(589,1581231),(592,1080969473349263407),(599,1117024663345430617),(602,968376734893449369),(604,864793393640513569),(606,1080992019110232232),(607,7084369463005371957271),(617,500915750973232424705161973518060919259202),(620,34155991687204313848209440),(623,1099010266179010764),(636,4868288394207741119363356211920943),(652,1080966172666748955),(661,1020120928945452853645913292880),(662,1020099166546597742856454406176),(668,1121530463137374361),(669,86441110935733452277014553),(671,34156139337725794375295008),(678,34155069282443334821085215),(681,14351864145614343323654),(686,15089733908562725388294),(697,13208765039629923311714),(701,1292558934397468686),(703,13097638680886774136866),(708,1116998272918749241),(709,29319698112917294823981078),(712,54103894832584708849975328),(713,720663362091032723),(714,842261101920067731),(723,3481903),(726,14315123807345938333762),(733,3547447),(740,3547457),(742,72541305106025881935552537),(743,14647165200672710262850),(745,15704752156),(751,1917024),(753,3481935),(754,3514703),(756,827043686533867342118183862342),(757,36574286156395326617550880),(760,3514711),(762,3383643),(763,1035908187906162790),(768,4464580488581832179744),(770,968361891486376071),(771,1080944184179867760),(774,15938405764483546472462),(776,31435871654542306642878486),(783,9150427321111833264248),(787,932333094467477639),(791,12359863518272464486432),(792,87421711687819),(795,871610736541923756916582121486),(796,7896026202252887867535),(801,8633918497494601515146),(803,8855279415932480438384),(813,927847086018904097),(840,8855473083357954695207),(841,238048629882912),(857,4169450593402942259232),(874,11437373169657520209951),(876,450658537199416747288189943862),(883,927821796849270862),(889,80273610948704),(895,23879015370781403396653070),(897,1022417731398590602),(899,14832705692),(906,10551929453568162258958),(909,1080977166776877137),(911,12987052816778589241376),(949,102264380407942),(971,702640713217318928),(997,968372336846889098),(999,127006076551198),(1005,70729060313450381449445510),(1009,8486466157489234174016),(1015,3383655),(1016,3383583),(1018,26599578080260235488075790),(1019,1364647868610920486),(1020,1117019159009239136),(1021,1117019161626460249),(1022,69518842983037269615321177),(1025,5387070839943407607833),(1026,2941215),(1028,3449209),(1031,279805884750272098667825020966),(1032,837722313356206107),(1033,3383599),(1037,105563720204321),(1039,279803768576604364068803043350),(1042,36573843430029008950460454),(1043,87971601760395),(1046,1914087023150120998),(1048,1121514516997619865),(1050,11142297321521979711530),(1053,11806425149669892284448),(1054,1080949679992873053),(1055,14206428078128464511811598),(1057,1523819),(1059,105563720646689),(1060,106393368057717874364260432),(1066,702641815480746077),(1069,2398292919958622093326),(1072,968361891486441614),(1074,3514721),(1077,255041945181199821217651351566),(1078,3449143),(1081,194068164771872),(1085,3383607),(1086,1445722008624758840),(1087,14362820694),(1092,3449175),(1094,26599578080272879938953242),(1096,26296202859679909463449626),(1097,842260551761551505),(1100,1117010367546597430),(1102,932347937941610635),(1109,824241204979908742),(1111,842269348257251467),(1113,2398292928205429145614),(1114,3383631),(1117,1917114),(1120,788217356233130129),(1122,13208413754460270542886),(1123,19647110820264355939139598),(1124,824246703410593939),(1125,14508844000472858901004302),(1128,3481969),(1130,11806208971939372072977),(1131,968361341596418201),(1132,1035927975893524519),(1138,824246703410585742),(1140,13208332681418425950255),(1147,2398328961401299927062),(1150,1080959577744744497),(1154,3449191),(1165,720663361889640587),(1171,3579082729848245190688),(1173,15704965174),(1176,16107044923),(1181,16926990841650492131688462),(1183,29319698144468883111936022),(1185,29319698112917294823981070),(1188,100616656593031),(1191,279803768576604378913216659487),(1197,10551929453568162258970),(1204,123615100291544634567647238),(1208,869291496448450713),(1214,119311374639250),(1215,106114214731921),(1216,188570606698528),(1218,34155991687204313848217632),(1220,3579082729848245190685),(1221,12483739702),(1224,1441205211435040793),(1225,118207567044679),(1231,36573585126071831024295968),(1234,26296534905579585849786399),(1235,10551947455322220896270),(1239,8486470663288824971398),(1243,968376734960574611),(1253,6789226074074862731402),(1254,1035927976296177703),(1259,12617969311018801094687),(1264,7600923336362504347663),(1267,788217906391621767),(1268,810742502202261534),(1271,842260551761551502),(1272,7084391984856363483200),(1275,121510397894802),(1277,98967590600800),(1280,716157561896435770),(1286,12322906976431257542670),(1287,968361891486474387),(1291,100949106403997718168330257),(1292,702645114417979425),(1294,1974499),(1295,55617118610871343442477204),(1296,108202698242195238399959087),(1301,15704768542),(1302,12483543070),(1303,1121528809910419486),(1307,136353804386393),(1314,255044967790932805512935505942),(1315,8855364996965891448886),(1317,119311374590104),(1319,824246703410618515),(1321,824246703410593945),(1332,1121521114201645228),(1338,8486430115490425069607),(1339,128656686399566),(1346,9150620988537844391975),(1347,279803768724178316658479456278),(1349,1441214007527989280),(1353,23878056036510077672480790),(1371,122406174417886809864421391),(1380,1441218405574565920),(1381,170978420654112),(1384,108202661326189092844003375),(1386,871584749912597875665628561425),(1389,9187577548526832779416),(1390,10551893420373096783894),(1401,34155733468823776118824992),(1404,15705161806),(1409,96723215973965195295186976),(1413,1080949679992332315),(1415,279803768724178326555694850080),(1416,16108044400),(1419,1523808),(1420,12483428368),(1421,31435871654537908059422734),(1422,12886425664),(1426,963870381855465495),(1436,8634098644228005576842),(1437,113643491624268673533354039),(1447,6862891410292029530143),(1452,136355146842232),(1455,16644915320),(1456,15705358438),(1457,1917121),(1460,128655344189494),(1462,7600896314764337471503),(1467,102266662387880),(1471,12483493912),(1476,15436562534),(1478,15704719384),(1488,871584749913088801011032358944),(1490,91282754745880577390796838),(1493,1974458),(1494,1695930),(1496,128658297012326),(1502,1974465),(1511,13825949774),(1513,16107651184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568098 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x55a05ec02b0611 0x41e0588009000e 0xf8c3f085cd0f79 0x135c1a282dc8223) (w 0x2c0a088c68b0222 0x56433488fd002e 0x45c242843b0f7a 0xa64355841b0222)) (q (w 0xdd40a6810d0832 0x2408187c9020e 0x8405e878d0162 0x5e04583110ed2) (w 0xf5c1c1804f08a1 0x78c10384cf0c12 0xe4424b84ab08e6 0x16fc2e185f50fde))) (q (q (w 0x60435581851592 0x130439b87c9029a 0xa64348812d0fa6 0x22c274810309da) (w 0x135c1a287e102ae 0xd6c0168029068e 0xc443b48017069e 0x1c3d7802105a2)) (q (w 0xac05e80b10012 0xa62758b10802f 0xc5c35581b902a1 0x151417d83110ed2) (w 0x1cdc11e802b8d9a 0x1f4c14481cd0086 0x23da016c1030d22 0x3f434582c9033a)))) (q (q (q (w 0x10e081873701ae 0xe6c0c280f10fc1 0x1da402189af104e 0xb418b83110d56) (w 0x13a427682990d22 0x40c39b87af039a 0xa400b828904ee 0x22ca016c3ad1622)) (q (w 0x1da447e805b030a 0xc14188810902fa 0x1f2c14c86910532 0xa400b810306ea) (w 0xb400383ad1622 0xab421d8202805b 0x16141a7886d0832 0x269c37f868b01ae))) (q (q (w 0x6e41c4828d023e 0xac3b486ab1616 0x1a4411e8311062e 0x1ebc3e9802d0d9a) (w 0x9dc3c681030e6e 0xa400b84ed0532 0x2c442748b11075a 0xa60d98348802f)) (q (w 0xae3de80990255 0x8fc41e81dd15a9 0x6140d787bd0cd2 0xc8c2ca88930612) (w 0xb65e9800d0012 0x10e3c68a0d0fb1 0x2fc02180270389 0x244460818300ca))))) (q (q (q (q (w 0x3cc3d7800d0012 0x2544f74027916a 0x340048bd31126 0x3cc0a483488087) (w 0x13e2e48769010a 0x13c0bd81850051 0xffc3b480270086 0x180c2e485f901e6)) (q (w 0x5ea013c79f005a 0x9a014c1b3010a 0x10e021802d86ea 0x219423688d71079) (w 0x80c0d688d50b8e 0xe5c20e843b0f7a 0xa6402180290cd2 0xffc3b48027005a))) (q (q (w 0x10744c4402781e6 0xa641e86ab0ed2 0xa41ae81a70111 0x2622014c7bd0012) (w 0x20f43558769095e 0xd7c0e2402d8f7a 0x23f4014802d0536 0x1ebc00680090122)) (q (w 0x6cc07983ff0ed2 0xa601383cb1192 0x60c01483d30129 0x2401388c90366) (w 0x2f4a006c0f3001a 0x2400680278c8e 0xd841b182f8801b 0x24c400b87508053)))) (q (q (q (w 0xb60f58284802f 0x11a021c31117a5 0x17e4299846d052a 0x16143f883671012) (w 0x256c446858b1122 0x1da4101819901da 0x11e3f087370f92 0x1572002c08b0009)) (q (w 0x22c269404f8116 0x24604585ce80b7 0x154a04cc08b0b59 0x22c4b440b18116) (w 0x3c60458ab6817b 0x51a079c08b0905 0x22c05a41038116 0x2ce04580b2816b))) (q (q (w 0x2083c08b04f5 0x22c14740018116 0x37606e82648117 0xdf2084c3bd0441) (w 0x10f40e441118326 0xe62118038822f 0xa1a04cc0b10131 0x1fd2058c3a104de)) (q (w 0xcb2095c3530846 0x35c42d414790fa 0x53e5a786b88293 0x1a842a483110d31) (w 0x28620a8c31d033e 0x5460a8831d0552 0x1bca0abca0f0545 0xbec4db8a011236)))))) (q (q (q (q (q (w 0x58e58b81598c0a 0xc74351819b0cc2 0x5460a88683030a 0x3760a8831d01b9) (w 0x4c44f4818d13f5 0xc7406e831b12fe 0xec00541318632 0x177a01dc101037a)) (q (w 0xc741dc410189da 0xc740d141318262 0x4060c282670202 0x2401d831d01a5) (w 0xec1ec80948077 0xa7418d83190202 0x614430805301fa 0x25606e813103c2))) (q (q (w 0x444b882ed143d 0xc4418d876b0172 0x3f418c80950c0a 0x7840c2886100a6) (w 0x2e92008c0dd0262 0x441e0409591b2 0x1f40088169096a 0x19940d687b88173)) (q (w 0x2e40c040d38eca 0xdca05cc10d030a 0x2e400881850c0a 0x37625c8b168173) (w 0x6e418b80110172 0x1a205cc0110172 0x94c14c41018876 0x3de07b828a821b)))) (q (q (q (w 0xeea05dc0110175 0x3dc3b5819705aa 0x2c5c0d283c109d6 0x44064802f163a) (w 0x37405d80fd0172 0x4406740bb8022 0x4240be40c98176 0xa840b480fd02b2)) (q (w 0x32405c8011030a 0x6ac1e440b98176 0x12d414f837302ae 0x4405d80c90172) (w 0x135c1a24011830a 0x16e02d83708173 0x2b44159827705b5 0x41c49f40bb83d6))) (q (q (w 0x33e03185fa8193 0xe7a083c8110f49 0xf7c38a413187ae 0x78c027860a82a3) (w 0x55e3cb8660809f 0x19e206ec16b01b9 0x219438f4159825e 0x61e185c70002)) (q (w 0x5ee0e082490df5 0x4fc3a0818b02cd 0x13ac3a041819176 0x22ec0c08723024a) (w 0x1d142248bab0a32 0x59a092c747040a 0x4fc0a281818a9a 0x2eac3d788bb02d6))))) (q (q (q (q (w 0x15cc20c41898a92 0x14d4305841d03c6 0x3ac3f78809017a 0x23dc2df85c301ae) (w 0x62413983031592 0xeb45d587af094e 0xb3c5c482051086 0x2f62a486ed05fe)) (q (w 0x9cc592830311ed 0x35438d80c88313 0x2eac0a28353020e 0x2f443f8189027e) (w 0x4942a482ff0dda 0xeb4167816b1712 0x3562fc8176817b 0x13b414c8b6d01e9))) (q (q (w 0x5ac09f8bab0ea2 0x219402d40f59176 0x171c214842d11a2 0x129c56486010b8a) (w 0x1c8c42187490786 0x1d343aa875101ea 0x261202dc7470e82 0x4961e6810784c6)) (q (w 0x20ec0a2c3910b85 0x13845d6805a8313 0x2f407a82011176 0x6045e9405b859e) (w 0x4fc5e788bb09c2 0x4fe03a816681eb 0x606102818f02e1 0x60445d813f179d)))) (q (q (q (w 0x2f402d80f51316 0x16e06e8b1d175a 0x1884311808b0729 0x7bc3a040bd8842) (w 0x3d6010810081bb 0x40605c83db00d1 0x176c1da83510121 0x3e42c3838b0bc6)) (q (w 0x47402d409182e6 0x336066839e827f 0x1eea0c0c4e916c5 0xbf42bd41218242) (w 0x13a08fc11f02ea 0x1fdc127404f838e 0x2f4c10288d9094e 0x3ac0b6804f1712))) (q (q (w 0x16dc027882c81d7 0xf425382b300e2 0x2e245e9820511b2 0x4f417f830101d6) (w 0x15242a184c10282 0x1444c98942807b 0x13ac3c0871b00ea 0x2f4c58b820511b2)) (q (w 0x35c076887f1712 0x126c14c803d0a92 0x3ae21e818116c6 0x1c40368279009d) (w 0x129c08f82b30926 0x2e245e9820511b2 0x5bc2c2886d120a 0x130421e803d01d6))))))) (q (q (q (q (q (q (w 0x60424d829916c6 0x10f44c585490a86 0x152418e83ce807b 0x2d201ecbbd007a) (w 0x1c415982b10522 0x1d12022c04503d6 0x10744a78943089e 0x2db4028834f0832)) (q (w 0x21fc275874101ba 0x1d1c0b580d701da 0x7ac3a8811d0eaa 0x10f4391849b0532) (w 0x13e0c0803d0e9a 0x16ec0b7804502e5 0x111c048407187a2 0x3e41f78393009a))) (q (q (w 0x2db4543881f107e 0x13c275874101ba 0x1d1c3a4816b0982 0x126c14c81eb0ea2) (w 0xf43a6843d0e46 0x53a026cb630302 0x5ac3a3804d063a 0xf65b184e1007a)) (q (w 0x28b2026c43d1315 0x16ec016403d807a 0xec0ea402d8be6 0xc6c413829d16ee) (w 0xee18c80f701fa 0x17ac01f86ed0115 0x21fc21083530a56 0x129c1208b7f0076)))) (q (q (q (w 0x2f3c5e98b890786 0x8145d683ad007a 0x22ec27084e9162e 0x7ac126403b809a) (w 0x1924353806b04c2 0x1d3201fc69d0d56 0x19dc32a87550432 0x13e1a980c8809b)) (q (w 0x2e245bf81191631 0x15242768bcf0f66 0x6dc0da843d009a 0x10c275803b007a) (w 0x2d8c58b84e9023a 0x5fa01dcb6309c2 0x8b414c403d80ca 0x13604182988087))) (q (q (w 0x190a041c24509e9 0x279c14c408b848a 0x2d61ba82988123 0xdb206ec9cb0531) (w 0x9141c740eb848a 0x46612287da81ef 0xe1a08fc8af0531 0x9140ca413d848a)) (q (w 0x53e46082988283 0xa620b5c1d30531 0x18414c407b80f6 0x5b6122824280c3) (w 0x50a0b7c2550531 0x9141664143848a 0x5d6178829882e7 0xa620c0c1f90531))))) (q (q (q (q (w 0x33414c4087810e 0x636008826c819b 0xc6c18c897f16ed 0x2f4c02f8b7e831f) (w 0x2c6202fc1eb040a 0x63c5e78bd304d2 0x2e2401d818d00be 0x22ec2708bad02ce)) (q (w 0x5fa01dc8bb09d2 0x440c2817d0c72 0x10f401d898a80bf 0x8040c4873c8077) (w 0x1d54253803b0556 0xec58e418983d6 0x2fc0838660831f 0x646210804e820f))) (q (q (w 0x62441a82fd01c1 0x16fc409825f03d6 0x2f4c0b38b891076 0x176a070c18f0596) (w 0x17942f48293000a 0x185430983bf0b76 0x23142a4804900e6 0x129c0f5880f0146)) (q (w 0x1da40b287590fc6 0x1cf436f87650ebe 0xafc31e40058076 0x2f4c16584a71676) (w 0x440c680051712 0x1304275816701c2 0x107c21280988093 0x3a4077806f077e)))) (q (q (q (w 0x184458d8a21104a 0x1e0c3fc825f06a6 0x1ed43dc87bd139a 0x1416580490de2) (w 0xaac0708011031a 0x8140b384eb0982 0x164c0b4400589c2 0x1be3f181588093)) (q (w 0x12039c0210201 0x452002c2cf023a 0x1241b940998366 0x1260268185010e) (w 0x134443281230689 0x136545853f0b8e 0x1afa002c0051175 0x1aec36286cd009a))) (q (q (w 0x28e06080b0810f 0x202058c0051315 0x2063de87b9146e 0x1a2060c47b0ebd) (w 0x28b2034c97d13ee 0x53a070c03b027e 0xba415c40e981f6 0x1f8c00a80c881df)) (q (w 0x7ec3b280b510fe 0x1b7c3ac872502ca 0x2eb4002803b0e7a 0x59c5b44015875a) (w 0x3a401140c9800a 0x8342538275024a 0x29dc5d88b590786 0x3741628167175a)))))) (q (q (q (q (q (w 0x38404480070012 0x5610e80c9002a 0x11e418f80c700d1 0x2d40b38327019a) (w 0x5610e80150047 0x107416281430581 0x2dfc09984d91292 0x8141e1820d094e)) (q (w 0x63c5d68bcf1712 0x384058810f0112 0x1cc04140c7802a 0x31e5d68015018e) (w 0x1ccc027804d1131 0x1c8c36b8729148e 0x2eb4002803b0e4a 0x31c43f8015075a))) (q (q (w 0x1d940c8876c8193 0x1cf436f875902ca 0x4ca066cbad0076 0x10842538485017e) (w 0x3763c882310f12 0xd943a684a70265 0x121424a40e98eaa 0x1c02080c421146e)) (q (w 0x4040278133094e 0x97c085835301de 0xf0c0748b890786 0xeb404480cd01ba) (w 0x31c43f8bad002a 0xb3c08e80e10192 0x43200acb1717a6 0x60403081670466)))) (q (q (q (w 0x24003807b02de 0xa5c07f803701a2 0x2f2003c185000a 0x97c27f83ad0a92) (w 0x211c17b8089000e 0x634362805d0372 0x1ae400a8005052e 0x2eb435f86bb0d62)) (q (w 0x16c36886c9094e 0x16c3e740078076 0x2c5a003c0070076 0x1c0c2827f0112) (w 0xde0028015052e 0x19402483d50445 0x293c1e588e50296 0xdcc14180d3017e))) (q (q (w 0x2eb401d865b02d2 0x5414b818d030a 0xde0038037000a 0x13e0548631022d) (w 0x14c08b80c305dd 0xec1508a5311ca 0xdc0c2827f009e 0x1400a8297000e)) (q (w 0x5401d83c0800b 0x1608e8bd3000a 0xa7c13f86311005 0x12003c18506e6) (w 0xe7a002c0b107ea 0xbec002401580d2 0xee1888004806f 0x12027c3130009))))) (q (q (q (q (w 0xc8c00240438086 0x16e0aa800480a7 0x12030c3050009 0x54c002407b829a) (w 0x2c618b80048153 0x89205ec3090009 0x24c00240c3806e 0x31e14480048127)) (q (w 0x12064c3150009 0xdc36c40cd8b2a 0x3761aa800481a3 0x12070c1370009) (w 0x22c00240e986b2 0x3be01b8a008117 0x1207fc9f10009 0x3ac0024101830e))) (q (q (w 0x40e01b810281d7 0x1207bc0f70009 0x224c002410b8232 0x46608f8004821b) (w 0x1208ec61f0009 0x4f4002411f896a 0x4961ce80048247 0x12099c3dd0009)) (q (w 0x16400240db81b6 0x2ae055800480b3 0x2ba09bc2b50009 0x2dc00240af806e) (w 0x4f61408004816f 0x1209fc16d0009 0x49c00240c5818a 0x7600e8004824f)))) (q (q (q (w 0x12084c1090009 0x2274002408d811a 0xe00180048287 0x1204ec09d0009) (w 0xc940024135826a 0x11601b8044800b 0x6e201bc03700e1 0x10c5b140718162)) (q (w 0x10840768a448297 0xbc5b083c3006a 0x24ac5158b5f15f2 0x10c23c81291622) (w 0x4842a2881a829b 0x177c021814b029a 0x269401a40438086 0x7c4515802f0596))) (q (q (w 0x5d40b384791256 0xec0dc80bd04ee 0x7a01ac0430162 0x8c01a816700c2) (w 0x59c007403582b6 0xec201ac0350087 0x2bc097406182ce 0x14c1288118817b)) (q (w 0x7c208cc27702d6 0x17e44244121933e 0x117c1e286ed0166 0x244090879708b2) (w 0x16c05b85d3090a 0x2f45c6811900f6 0x2d7c16583530842 0x7c44958af916c2)))))))) (q (q (q (q (q (q (q (w 0x18405a8019003e 0x177c01a81670252 0x424077406182ce 0xa840bf80910167) (w 0x61401d80b10092 0xd6021803500c2 0xd2003c0070541 0x86c25e40238046)) (q (w 0x10e037876c806b 0x1eca011c21d0045 0x20d4052404982c2 0x18612f82490496) (w 0x40c3e180010f71 0x7ac0f480e70096 0x75c463833314ea 0x97c0e182cb1076))) (q (q (w 0x2ec20640018046 0x70c0bd86de8097 0x2460b2871e80df 0x1f02052c5a10185) (w 0x10f406040818102 0x5fc03c810a816b 0x4540c140bb8046 0x2ec08581b300f2)) (q (w 0x108c49f40c18046 0x1f8c33c84bf02ca 0x5fa061c4050ebe 0x26603c81830132) (w 0x1c001c0030ed1 0x6140bf88c914a6 0x29d4020867c800f 0x3be1a9804a8083)))) (q (q (q (w 0x5a41b981050025 0x5f40bf8025010a 0x1da2009c1850286 0x1d643b2865704d2) (w 0x1c1c03b40258e4a 0x324058834504fa 0xa94039804f0992 0x1cbc01c867480ef)) (q (w 0x3da042c93b0376 0x14039809d0226 0x1601184e90192 0xa9407bc26f0155) (w 0x1600280768207 0x97c02a81db0ff1 0x19c3fe814680ab 0x13442a8851703ee))) (q (q (w 0x84058804900aa 0x20242df87f104be 0x20ec2e288d10b86 0xe6400b84e9041e) (w 0x126011805d000a 0x8f439b869102a1 0x6c41188af30d9a 0x13a402e8399041e)) (q (w 0x8c0248019146e 0x2bc0af4049800a 0x1b1435b82470da2 0x138402440558cde) (w 0x1d6409c87648093 0x19e33c86bb0e4a 0x2d410782c50119 0x1b141858af2815f))))) (q (q (q (q (w 0x87c0968124820b 0x41403a830d0666 0x416011825f00b2 0x85409f80750291) (w 0x8c12f8105058a 0x4ac3e9410580b2 0x8f43de868b0f3e 0x2bc08280170d9a)) (q (w 0x2be02c802300ba 0x5c406b812d026d 0x1d402c802315ba 0x2ba082c0590046) (w 0x1402484e109d2 0x19e40b28110800b 0x1ca2024c75f0eb2 0x1cda057c67d0592))) (q (q (w 0x231c2c2825f00c6 0x18e011807515ba 0x8c16480ef0d0d 0x3be482888910da) (w 0x1cbc33a80390e65 0x8c56e858501de 0x1d9401680428073 0x14017402d8cf2)) (q (w 0x6427180488087 0x12601186bb0086 0x7ac1cc83e70565 0x12423c876500ce) (w 0x14ec06f858510da 0x1aec39287590cf2 0x12602e80050046 0x1cda033c2710425)))) (q (q (q (w 0x7d206fc6d51076 0xc9c0188adb0156 0xb1427180de8063 0x37e00c80230062) (w 0x37c1cc84e300c5 0x1fc413b886d0b7e 0x2b7400d813d0b0a 0x1e32031c0190046)) (q (w 0x19f4394806709c6 0x14017803300c6 0x18e024805d0046 0xe400d82770109) (w 0xcc00c802300ea 0x2bc56580408073 0x10c01980390e52 0x174002802300c6))) (q (q (w 0x138c02a40398092 0x19c36683c7145e 0x1adc02180190066 0x17402480390cde) (w 0xce0118005075a 0x160198005001d 0x93416281e50201 0x16fc011825f1076)) (q (w 0x1d42c387f10b4e 0xce02c8023020a 0x83a01cc073005d 0x10e00884e109d2) (w 0xe601c8399005e 0xe400c84e90185 0x2c4150404989c2 0xc2024c04900ab)))))) (q (q (q (q (q (w 0x16ec13b82af058a 0x38c301801b027a 0x48a02ec6790ebe 0x1ec04c805f0012) (w 0x2601182a106e6 0x57c00d82e70be5 0x138c3b287e303d6 0x124004805d02ca)) (q (w 0x12fc3928023000a 0x19e43af80390032 0x1d7c06780908093 0x13a400484e30eda) (w 0x1241cc876d005a 0x1401c8019097e 0x5fa016c7250046 0x89a01cc00301fe))) (q (q (w 0x1400e809d0042 0x1c0c09f401d805a 0x32407084e914d2 0x12604981330046) (w 0x1a202ec02d000a 0x8c19382df01d6 0x74016805d0126 0xaf41628042803b)) (q (w 0xb40498005021e 0x7cc03f4043803a 0x1c0c05a80dd057a 0x4cc02180c50642) (w 0x740168093000a 0xa7a00ec02d001e 0xecc39d402d8356 0xfbc1b787fd01e6)))) (q (q (q (w 0x2bcc0ed89850ff6 0x204c12f8ba10786 0x21942e288d10b7e 0xe42021c83b0b8e) (w 0x27343dc87c10ff2 0x8c202ec0230e5e 0x1304274805d0086 0x5c008883b0b86)) (q (w 0x1dc1cc801d0046 0x15c05e87e080bf 0x8c402187370d16 0xb401181b1075a) (w 0x7401184e90362 0x6403b83990982 0x1f4091402d80be 0x2b4053817900f2))) (q (q (w 0x2fc1b582170422 0xeac1d286b30966 0x134411384df0476 0xc9c02782eb0042) (w 0x8c00b825f0022 0x20c00e802d000a 0x19a010c02d0046 0x1a0c397804381ca)) (q (w 0x2194015837100bf 0xca422985c709f2 0x9bc20e8a4b09be 0x13c01882c505ea) (w 0x6400e8023064e 0x1401680210012 0xae016802e8043 0x2bcc33e80430e51))))) (q (q (q (q (w 0x2451b8b1100be 0xb4010802b0032 0x8600e80050046 0x9bc20e898103b1) (w 0xe7c16282f507ae 0x36c50e80190062 0x7404d84e10012 0xae002802109c6)) (q (w 0x10443d85bf1321 0x19f439480af01ca 0x26c00c80230056 0xae01084e3003a) (w 0x16e42f881310819 0x39416483530562 0x1e0c39789cd0f72 0x26c00c802b0d06))) (q (q (w 0x7401184e3143a 0x1384017402b8042 0x1384010402d8042 0x2e341a980bc8063) (w 0x138c5b08b5f15f2 0xc4004892b075a 0x84015802d0032 0x9dc04f4009800a)) (q (w 0x6e00d8b11171a 0x8606e81f30269 0x8c08781411156 0x13a406480930266) (w 0x1c0c01080888057 0x13a401580c50102 0x8c09980c90092 0x24049801d000a)))) (q (q (q (w 0x2ce41058028803b 0x22c06e82bd0152 0x140118127021e 0x3a010c0090126) (w 0x1a00ec009003a 0x1400e82a100f6 0x11e406240058012 0x2427084e30042)) (q (w 0x1e2758005800a 0x6c00c400983e2 0xebc02c8023005e 0x260038009000a) (w 0x2600484e50009 0x241d780591255 0xec02a8005000e 0x253c2278942800b))) (q (q (w 0x2603581fc800f 0x8ac3de825f1195 0x6e362875f139a 0x1f4c38a880511d1) (w 0x76366823d00ae 0x15fa010c37f0069 0x5740f18235058e 0x1c540f3883f1526)) (q (w 0x1a443e4801d01da 0x1da411e86fb0f1a 0x7601183ad0d9a 0x17cc30a886d0095) (w 0x1f8c38a80370b0a 0x8c4f087590eca 0x256a014c0ed075a 0x8c3f8887b008a))))))) (q (q (q (q (q (q (w 0x6a015c0ed075a 0xa4076825f124e 0x6e00c8023003a 0x1cbc394818b0e6d) (w 0x21c229801b0e4a 0x10ec1f084eb0172 0x8c15280f7083a 0x6e1bd84c1000a)) (q (w 0x76543844701f1 0x35c20c841d000d 0x594028834f003a 0x7ac27589e10eb2) (w 0x5da003c0230eca 0x17cc30189d7088a 0x640768421006e 0x1db43b2875d000e))) (q (q (w 0x8c1d687250ebe 0x1e42003c01b09d2 0xac200eca851526 0x16fc03a887b14ea) (w 0x74165883b118e 0x7601184eb04be 0xf0c349860d0315 0x1f043d9879100ea)) (q (w 0x1d4000402984be 0x62a000c0230f02 0x75c1998a750892 0x3c4052402d84be) (w 0x8dc000802d00da 0x2344037806103b6 0x170c2e2881300ba 0xa4165883b0b7e)))) (q (q (q (w 0x39c275802304be 0x13a400d84c1003a 0x291c04b4001800e 0x1cec25384eb04be) (w 0x1c000872f0e66 0x600d84e90046 0x20ec0f584a70289 0x1adc08d86c90da2)) (q (w 0x13a400d80010d76 0xac06a40018046 0x6402381510892 0x1ef410187d30d22) (w 0x1cdc3f084af0f5e 0x8c1d686cd002e 0x600d84e90002 0x20c4274834b05bd))) (q (q (w 0x1e04980050536 0x1d7c3ae81650c6d 0x8c03a83af0066 0x17e42c385e300b2) (w 0x28200dc1050fe2 0x1f843de833d011a 0x23c046401d800a 0xbdc12f8089094e)) (q (w 0x1aec36286c90da2 0x1c274801d0036 0x402c83af0192 0x7b2000c4e10046) (w 0x2003c769094e 0x32411d400180e2 0x1402783270a72 0x10ec05180f48037))))) (q (q (q (q (w 0xd841cf80c7002a 0x6c00ec479000a 0x10ec4be40298002 0xd841cf827d018e) (w 0xa40748005078e 0x6e000801b08f2 0x2692014c00103e1 0x7c165801904ee)) (q (w 0x40148b5f005e 0x28ac000892b0036 0x1c4000800f0002 0x2c440268af88003) (w 0x7c401184ef0bbe 0x2be2007c4e909c6 0x642108af309de 0x177c0178b5f1622))) (q (q (w 0x3c27481f10046 0x264303400f89c6 0x360068485004e 0x61400986270165) (w 0x121405980c08027 0x33400880b102d2 0x4002800f030a 0x6cc056400f89d2)) (q (w 0x9449381728037 0xdac010801b0942 0x114c05582f304b2 0x6405c83a30752) (w 0xa94039841d07c2 0x1401184eb0206 0x3c00e800f0002 0x1b9c42a8b0e8037)))) (q (q (q (w 0x1e41db811d0596 0x58c1d3817d0006 0x6cc01180fd002e 0x14000810d090a) (w 0x1941e1886a8007 0x5fc2fb86e701a2 0x12140d980230132 0x7600c8005021a)) (q (w 0x16c02981cf06f1 0x26400e86f28043 0xe412f8021003b 0x2c40868003001a) (w 0x1401181b3090a 0xe00d800f0002 0x1db43ac81eb000d 0xb5a003c7250eca))) (q (q (w 0x8600384a110e6 0x962c487f9020d 0x1ecc33584590011 0x2654287910d5e) (w 0x116443283710f11 0x261401f85c7094e 0x14b440982cb1076 0x1ccc22c80ca804f)) (q (w 0x25401387290d2e 0x94004852d1026 0x4002811f002e 0x3c00380bf0942) (w 0x108401040078046 0x1c00c81730012 0x3c00180230036 0x2fc00380190342)))))) (q (q (q (q (w 0x3c01180030942 0xe27580b10036 0x43405d805b016d 0x400281b3090a) (w 0x4ec2c8892a800f 0x7c4004c01f16be 0x6c00180070942 0x32001c00f0046)) (q (w 0x72006c005002e 0x97c0598005090a 0x8c242800d0072 0x3340098011001e) (w 0x40028003030a 0x21ac03d803c801b 0x12840b4865b017e 0xa5c009800d01a6))) (q (q (w 0x8c0018185031a 0xe0078001000a 0x1e00184e1000d 0x52006c4e10005) (w 0x8c04d832701d6 0x3c00684790006 0x4e006802e8023 0x1db41e2862f142d)) (q (w 0x1d7c3b286570eb2 0x9740ab8120802b 0x2d7c49580090bbe 0x6400a80b1001a) (w 0x3c00380110026 0xe00184e50046 0x1c00180b102d1 0x45c064800a8007)))) (q (w 0x36402d80a905c2 0x3ec09b82bd0536 0x1400080030126 0x76) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h55 h59 h61 h94 h95 h97 h109 h112 h119 h123 h125 h126 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568098 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z966,(R u98 Z2158 98),Z3763⟩,⟨Z333,Z1268,(R u34 (R u18 Z2557 18) 34),(R Z3930 u109 109)⟩,⟨Z547,(R u61 Z1467 61),(R Z2911 u128 128),Z4013⟩,⟨(R (R Z775 u95 95) u111 111),Z1850,Z3460,(R Z4104 u109 109)⟩⟩,⟨⟨(R u65 Z115 65),Z1025,Z2229,Z3826⟩,⟨Z385,(R u82 Z1322 82),(R u119 Z2639 119),(R Z3951 u109 109)⟩,⟨Z610,(R u94 Z1547 94),(R u126 Z2997 126),Z4032⟩,⟨Z791,(R u98 Z1938 98),Z3524,Z4121⟩⟩,⟨⟨(R Z191 u66 66),(R u94 (R u82 Z1113 82) 94),(R Z2271 u112 112),Z3868⟩,⟨(R u65 Z447 65),(R (R Z1392 u95 95) u123 123),Z2700,Z3970⟩,⟨Z632,(R u98 Z1735 98),(R u63 (R u61 Z3136 61) 63),Z4053⟩,⟨(R u18 (R u1 Z833 1) 18),Z2016,Z3615,(R Z4139 u112 112)⟩⟩,⟨⟨Z287,Z1192,Z2344,(R Z3909 u112 112)⟩,⟨Z519,Z1428,(R u127 (R u119 Z2834 119) 127),Z3988⟩,⟨Z701,Z1792,Z3328,Z4071⟩,⟨(R u82 Z914 82),Z2089,Z3683,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u82 Z997 82),(R (R Z2193 u47 47) u59 59),Z3773⟩,⟨Z341,Z1280,(R u98 (R u82 Z2583 82) 98),Z3935⟩,⟨Z554,(R (R Z1499 u95 95) u125 125),Z2946,Z4019⟩,⟨Z779,Z1867,Z3465,Z4108⟩⟩,⟨⟨(R u65 Z127 65),Z1058,Z2235,Z3831⟩,⟨Z403,(R u94 (R u82 Z1332 82) 94),Z2653,Z3956⟩,⟨Z615,(R (R (R Z1629 u30 30) u31 31) u64 64),Z3071,Z4038⟩,⟨Z795,(R u98 Z1949 98),Z3542,(R Z4126 u109 109)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1151 u31 31) u55 55),(R u61 Z2286 61),Z3896⟩,⟨Z455,Z1400,(R u119 Z2727 119),Z3975⟩,⟨Z645,(R u98 Z1740 98),(R u63 (R u61 Z3140 61) 63),Z4057⟩,⟨(R u82 (R u65 Z859 65) 82),Z2025,Z3619,Z4145⟩⟩,⟨⟨Z309,Z1214,Z2448,Z3914⟩,⟨Z528,Z1433,(R u127 (R u119 Z2843 119) 127),Z3995⟩,⟨(R u94 Z717 94),(R u34 Z1802 34),Z3339,Z4075⟩,⟨Z934,(R (R Z2115 u97 97) u109 109),Z3706,Z934⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1007 82),Z2200,Z3789⟩,⟨Z346,(R u18 Z1290 18),(R (R Z2615 u55 55) u59 59),Z3940⟩,⟨Z558,(R u126 (R u94 Z1530 94) 126),(R (R Z2960 u123 123) u125 125),(R Z4024 u109 109)⟩,⟨Z783,Z1905,Z3493,Z4112⟩⟩,⟨⟨Z139,Z1072,Z2243,Z3849⟩,⟨(R u1 Z420 1),(R (R Z1366 u31 31) u59 59),Z2673,Z3961⟩,⟨Z621,(R u94 Z1646 94),(R (R Z3093 u59 59) u64 64),Z4043⟩,⟨Z805,(R (R Z1979 u47 47) u55 55),Z3561,(R Z4130 u109 109)⟩⟩,⟨⟨(R u65 Z226 65),(R u119 Z1171 119),(R Z2298 u47 47),Z3900⟩,⟨Z497,Z1412,Z2753,Z3979⟩,⟨Z652,Z1752,(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4061⟩,⟨(R u18 Z894 18),Z2044,Z3639,Z4153⟩⟩,⟨⟨Z317,Z1229,(R (R Z2460 u47 47) u64 64),Z3921⟩,⟨Z534,Z1439,(R u127 (R u119 Z2850 119) 127),(R Z3999 u112 112)⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1814 34),Z3395,Z4081⟩,⟨Z948,(R u34 Z2132 34),Z3722,Z948⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1011 82),(R (R Z2221 u111 111) u123 123),Z3810⟩,⟨Z353,(R u18 Z1303 18),(R u119 Z2621 119),Z3945⟩,⟨Z588,(R u126 (R u94 Z1539 94) 126),(R Z2990 u62 62),Z4028⟩,⟨Z787,(R u34 Z1918 34),Z3500,Z4117⟩⟩,⟨⟨Z173,(R u18 Z1088 18),Z2258,Z3861⟩,⟨(R u65 Z437 65),(R Z1388 u95 95),Z2692,Z3965⟩,⟨Z626,(R u34 (R u1 Z1668 1) 34),(R (R Z3119 u123 123) u128 128),Z4047⟩,⟨Z814,(R u119 Z2003 119),Z3578,(R Z4135 u112 112)⟩⟩,⟨⟨(R u65 Z238 65),Z1186,Z2333,Z3904⟩,⟨Z513,Z1424,(R u126 Z2788 126),Z3984⟩,⟨(R Z669 u109 109),Z1770,Z3321,Z4067⟩,⟨(R u82 Z906 82),Z2065,Z3663,Z4158⟩⟩,⟨⟨Z328,Z1247,(R Z2537 u97 97),Z3925⟩,⟨Z543,Z1446,(R (R Z2880 u55 55) u64 64),Z4008⟩,⟨Z752,(R u98 Z1836 98),Z3439,Z4093⟩,⟨Z960,(R u98 Z2148 98),Z3758,Z960⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z970,(R u98 Z2160 98),Z3764⟩,⟨Z334,Z1273,(R u34 (R u18 Z2560 18) 34),(R Z3931 u112 112)⟩,⟨Z548,(R u94 Z1478 94),Z2912,Z4014⟩,⟨(R (R Z776 u95 95) u111 111),Z1852,Z3462,(R Z4105 u112 112)⟩⟩,⟨⟨(R u65 Z118 65),Z1037,Z2230,Z3828⟩,⟨Z400,(R u94 (R u82 Z1325 82) 94),(R Z2644 u123 123),(R Z3952 u112 112)⟩,⟨Z612,Z1606,(R u126 Z2998 126),Z4034⟩,⟨Z792,(R u98 Z1942 98),Z3536,Z4122⟩⟩,⟨⟨Z194,(R u94 (R u82 Z1120 82) 94),(R Z2275 u112 112),Z3875⟩,⟨(R u65 Z449 65),(R (R Z1393 u95 95) u123 123),(R u61 Z2705 61),(R Z3971 u109 109)⟩,⟨Z633,(R u98 Z1736 98),(R u63 (R u61 Z3137 61) 63),Z4054⟩,⟨(R u18 (R u1 Z836 1) 18),Z2019,Z3616,Z4141⟩⟩,⟨⟨(R Z298 u66 66),Z1202,(R u126 Z2374 126),Z3911⟩,⟨Z520,Z1429,(R u127 (R u119 Z2837 119) 127),Z3991⟩,⟨(R u94 Z709 94),(R Z1795 u97 97),Z3333,Z4072⟩,⟨(R u82 (R Z916 u66 66) 82),Z2093,Z3684,Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z998 82),(R (R Z2195 u47 47) u59 59),Z3774⟩,⟨Z343,Z1282,(R u98 (R u82 Z2586 82) 98),Z3936⟩,⟨Z555,(R u94 Z1527 94),Z2948,Z4020⟩,⟨Z780,Z1877,Z3467,Z4109⟩⟩,⟨⟨(R u65 Z128 65),Z1063,Z2239,Z3832⟩,⟨Z404,Z1341,Z2655,Z3957⟩,⟨Z616,(R (R (R Z1630 u30 30) u31 31) u64 64),Z3086,Z4039⟩,⟨Z796,(R u98 Z1950 98),Z3543,(R Z4127 u109 109)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1153 u31 31) u55 55),(R u61 Z2293 61),Z3897⟩,⟨Z460,Z1401,Z2733,Z3976⟩,⟨Z646,(R u98 Z1742 98),(R u126 (R u94 Z3221 94) 126),Z4058⟩,⟨(R u82 (R u65 Z862 65) 82),Z2028,Z3620,Z4146⟩⟩,⟨⟨Z310,Z1222,(R (R Z2456 u47 47) u64 64),Z3916⟩,⟨Z529,Z1436,(R u127 (R u119 Z2846 119) 127),Z3996⟩,⟨Z724,(R u34 Z1803 34),Z3341,Z4076⟩,⟨Z935,(R u34 Z2122 34),Z3716,Z935⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1008 82),Z2211,Z3791⟩,⟨Z347,(R u18 Z1296 18),(R (R Z2616 u55 55) u59 59),Z3942⟩,⟨Z560,(R u126 (R u94 Z1533 94) 126),(R (R Z2961 u123 123) u125 125),(R Z4025 u112 112)⟩,⟨Z784,(R u34 Z1910 34),Z3495,(R Z4114 u109 109)⟩⟩,⟨⟨Z141,Z1074,Z2252,Z3854⟩,⟨(R u1 Z421 1),(R (R Z1367 u31 31) u59 59),Z2682,Z3962⟩,⟨Z622,(R (R Z1657 u95 95) u128 128),(R (R Z3094 u59 59) u64 64),Z4044⟩,⟨Z808,(R (R Z1982 u47 47) u55 55),Z3572,(R Z4131 u109 109)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1176 u95 95),Z2329,Z3901⟩,⟨(R Z510 u66 66),Z1413,(R Z2778 u62 62),Z3981⟩,⟨Z656,Z1763,Z3317,Z4062⟩,⟨(R u18 (R Z900 u2 2) 18),Z2053,Z3641,Z4154⟩⟩,⟨⟨Z319,Z1230,Z2488,Z3922⟩,⟨Z539,Z1440,(R u127 (R u119 Z2852 119) 127),(R Z4000 u112 112)⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1826 98),Z3399,(R Z4083 u109 109)⟩,⟨Z951,(R u34 Z2134 34),Z3724,Z951⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1012 82),(R (R Z2222 u111 111) u123 123),Z3813⟩,⟨Z378,(R u18 Z1308 18),(R u119 Z2627 119),Z3946⟩,⟨Z597,(R u126 (R u94 Z1541 94) 126),(R u126 Z2992 126),Z4029⟩,⟨Z788,(R u34 Z1922 34),Z3505,Z4118⟩⟩,⟨⟨Z175,(R u18 Z1089 18),Z2259,Z3862⟩,⟨(R u65 Z440 65),(R (R Z1389 u95 95) u123 123),Z2693,Z3966⟩,⟨Z627,(R u34 (R u1 Z1669 1) 34),(R (R Z3120 u123 123) u128 128),Z4048⟩,⟨Z820,(R Z2006 u111 111),Z3579,(R Z4136 u112 112)⟩⟩,⟨⟨(R u65 Z239 65),Z1187,Z2336,Z3906⟩,⟨Z515,Z1425,(R u126 Z2793 126),Z3985⟩,⟨Z671,Z1781,Z3324,Z4068⟩,⟨(R u82 Z907 82),Z2068,Z3665,Z4159⟩⟩,⟨⟨Z329,Z1260,(R Z2538 u97 97),Z3926⟩,⟨Z544,Z1447,(R (R Z2881 u55 55) u64 64),Z4009⟩,⟨(R Z772 u111 111),(R u98 Z1839 98),Z3445,Z4095⟩,⟨Z961,(R u98 Z2151 98),Z3760,Z961⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z973 18),Z2170,Z3765⟩,⟨Z335,Z1274,(R u34 (R u18 Z2561 18) 34),Z3933⟩,⟨Z550,(R u94 Z1479 94),(R u61 Z2919 61),Z4017⟩,⟨Z777,Z1854,Z3463,Z4106⟩⟩,⟨⟨(R u65 Z125 65),Z1048,Z2231,Z3829⟩,⟨Z401,(R u82 Z1329 82),Z2647,Z3954⟩,⟨Z613,Z1623,(R u126 Z3003 126),Z4035⟩,⟨Z793,(R u98 Z1943 98),Z3539,(R (R Z4124 u109 109) u112 112)⟩⟩,⟨⟨(R u1 Z205 1),Z1129,(R u61 Z2282 61),Z3881⟩,⟨(R u65 Z450 65),Z1394,(R u61 Z2708 61),(R Z3972 u112 112)⟩,⟨Z634,(R u98 Z1737 98),(R u63 (R u61 Z3138 61) 63),(R Z4055 u109 109)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2020,Z3617,Z4143⟩⟩,⟨⟨Z300,Z1211,(R u126 Z2375 126),Z3912⟩,⟨Z522,Z1430,(R u127 (R u119 Z2840 119) 127),Z3993⟩,⟨(R u94 Z713 94),Z1799,Z3335,Z4073⟩,⟨Z917,Z2106,Z3686,Z917⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z999 82),(R (R Z2196 u47 47) u59 59),Z3784⟩,⟨Z344,Z1285,(R u98 (R u82 Z2587 82) 98),Z3937⟩,⟨Z556,(R u94 Z1528 94),Z2958,Z4022⟩,⟨Z781,Z1881,Z3488,Z4110⟩⟩,⟨⟨(R u65 Z129 65),Z1064,Z2240,Z3842⟩,⟨Z405,(R (R Z1363 u31 31) u59 59),Z2664,Z3958⟩,⟨Z618,(R (R Z1631 u31 31) u64 64),Z3091,(R Z4040 u109 109)⟩,⟨Z797,Z1955,Z3559,(R Z4128 u109 109)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1154 u31 31) u55 55),(R u61 Z2295 61),Z3898⟩,⟨Z471,Z1404,(R u119 Z2739 119),Z3977⟩,⟨Z647,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u126 (R u94 Z3222 94) 126),Z4059⟩,⟨(R u82 (R u65 Z864 65) 82),Z2031,Z3632,Z4148⟩⟩,⟨⟨Z314,Z1225,(R (R Z2458 u47 47) u64 64),Z3918⟩,⟨Z531,Z1437,(R u127 (R u119 Z2847 119) 127),(R Z3997 u109 109)⟩,⟨Z735,(R u34 Z1810 34),Z3359,Z4077⟩,⟨Z937,(R u34 Z2125 34),Z3719,Z937⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1009 82),(R (R Z2217 u111 111) u123 123),Z3792⟩,⟨Z349,(R u18 Z1297 18),(R (R Z2619 u55 55) u59 59),Z3943⟩,⟨Z562,(R u126 (R u94 Z1535 94) 126),(R (R Z2964 u123 123) u125 125),Z4026⟩,⟨Z785,(R u34 Z1911 34),Z3496,(R Z4115 u112 112)⟩⟩,⟨⟨(R Z165 u2 2),(R u18 Z1077 18),Z2253,Z3858⟩,⟨(R u1 Z423 1),Z1370,Z2690,Z3963⟩,⟨Z624,(R u34 (R u1 Z1663 1) 34),(R (R Z3096 u59 59) u64 64),Z4045⟩,⟨Z809,(R (R Z1983 u47 47) u55 55),Z3575,(R Z4133 u112 112)⟩⟩,⟨⟨(R u65 Z232 65),Z1182,Z2330,Z3902⟩,⟨(R Z511 u66 66),Z1421,(R u126 Z2781 126),Z3982⟩,⟨Z658,Z1764,Z3318,Z4063⟩,⟨(R u82 Z901 82),Z2056,Z3642,Z4155⟩⟩,⟨⟨Z320,Z1231,Z2513,Z3923⟩,⟨Z541,Z1441,(R u119 Z2855 119),Z4006⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1827 98),Z3422,(R Z4085 u112 112)⟩,⟨Z952,(R u34 Z2137 34),Z3733,Z952⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1021,Z2223,Z3816⟩,⟨Z379,(R u82 Z1316 82),(R u119 Z2632 119),Z3949⟩,⟨Z598,(R u126 (R u94 Z1542 94) 126),Z2994,Z4030⟩,⟨Z789,(R u98 Z1932 98),Z3517,Z4119⟩⟩,⟨⟨Z185,(R u18 Z1095 18),Z2265,Z3864⟩,⟨(R u65 Z443 65),(R (R Z1390 u95 95) u123 123),Z2696,Z3967⟩,⟨Z630,(R u34 Z1723 34),(R (R Z3122 u123 123) u128 128),Z4050⟩,⟨(R Z826 u112 112),Z2011,Z3613,(R Z4137 u112 112)⟩⟩,⟨⟨Z249,Z1190,Z2338,Z3907⟩,⟨Z517,Z1426,(R u126 Z2794 126),Z3986⟩,⟨(R Z694 u30 30),Z1789,Z3325,(R Z4069 u109 109)⟩,⟨(R u82 Z909 82),Z2076,Z3670,Z4160⟩⟩,⟨⟨Z331,Z1262,(R Z2539 u97 97),Z3928⟩,⟨Z545,(R u61 Z1465 61),(R (R Z2883 u55 55) u64 64),Z4010⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1840 98),Z3452,Z4099⟩,⟨Z963,(R u98 Z2154 98),Z3761,Z963⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z981 18),(R (R Z2191 u47 47) u59 59),Z3769⟩,⟨Z340,Z1277,(R u98 (R u82 Z2577 82) 98),Z3934⟩,⟨Z551,(R u94 Z1481 94),(R u61 Z2930 61),Z4018⟩,⟨Z778,Z1866,Z3464,Z4107⟩⟩,⟨⟨(R u65 Z126 65),Z1051,Z2233,Z3830⟩,⟨Z402,(R u94 (R u82 Z1331 82) 94),Z2652,Z3955⟩,⟨Z614,(R (R (R Z1628 u30 30) u31 31) u64 64),(R u126 Z3004 126),Z4036⟩,⟨Z794,(R u98 Z1948 98),Z3540,(R Z4125 u109 109)⟩⟩,⟨⟨(R u1 Z206 1),Z1135,(R u61 Z2284 61),Z3895⟩,⟨(R u65 Z452 65),Z1395,(R u61 Z2720 61),Z3974⟩,⟨Z643,(R u98 Z1739 98),(R u63 (R u61 Z3139 61) 63),(R Z4056 u112 112)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2021,Z3618,Z4144⟩⟩,⟨⟨Z308,Z1213,(R (R Z2377 u109 109) u112 112),Z3913⟩,⟨Z524,Z1432,(R u127 (R u119 Z2841 119) 127),Z3994⟩,⟨Z715,(R u34 Z1800 34),Z3337,Z4074⟩,⟨Z922,(R (R Z2112 u97 97) u109 109),Z3688,Z922⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1000 82),Z2198,Z3787⟩,⟨Z345,Z1286,Z2594,Z3938⟩,⟨Z557,(R u94 Z1529 94),(R (R Z2959 u123 123) u125 125),Z4023⟩,⟨Z782,(R (R Z1900 u97 97) u109 109),Z3491,Z4111⟩⟩,⟨⟨(R u65 Z130 65),Z1069,Z2242,Z3848⟩,⟨(R u1 Z414 1),(R (R Z1364 u31 31) u59 59),Z2665,Z3959⟩,⟨Z620,(R u94 Z1644 94),(R (R Z3092 u59 59) u64 64),(R Z4041 u112 112)⟩,⟨Z804,Z1958,Z3560,(R Z4129 u109 109)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1155 u31 31) u55 55),(R u61 Z2296 61),Z3899⟩,⟨Z486,Z1407,(R Z2751 u125 125),Z3978⟩,⟨Z650,Z1746,(R u126 (R u94 Z3223 94) 126),Z4060⟩,⟨(R u82 (R u65 Z866 65) 82),Z2041,Z3635,Z4150⟩⟩,⟨⟨Z316,Z1228,(R (R Z2459 u47 47) u64 64),Z3919⟩,⟨Z532,Z1438,(R u127 (R u119 Z2849 119) 127),(R Z3998 u109 109)⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1813 34),Z3385,Z4079⟩,⟨Z941,(R u34 Z2128 34),Z3721,Z941⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u82 Z1010 82),(R (R Z2219 u111 111) u123 123),Z3795⟩,⟨Z352,(R u18 Z1302 18),(R (R Z2620 u55 55) u59 59),Z3944⟩,⟨Z565,(R u126 (R u94 Z1536 94) 126),Z2965,Z4027⟩,⟨Z786,(R u34 Z1917 34),Z3498,Z4116⟩⟩,⟨⟨Z172,(R u18 Z1083 18),Z2257,Z3860⟩,⟨(R u1 Z426 1),Z1375,Z2691,Z3964⟩,⟨Z625,(R u34 (R u1 Z1666 1) 34),(R (R Z3118 u123 123) u128 128),Z4046⟩,⟨Z811,(R (R Z1984 u47 47) u55 55),Z3577,(R Z4134 u112 112)⟩⟩,⟨⟨(R u65 Z233 65),Z1184,Z2331,Z3903⟩,⟨Z512,Z1423,(R u126 Z2787 126),Z3983⟩,⟨(R Z666 u109 109),Z1765,Z3319,Z4065⟩,⟨(R u82 Z903 82),Z2064,Z3661,Z4156⟩⟩,⟨⟨Z322,Z1235,Z2525,Z3924⟩,⟨Z542,Z1442,Z2859,Z4007⟩,⟨Z751,(R u98 Z1828 98),Z3434,Z4091⟩,⟨Z953,(R u98 Z2145 98),Z3756,Z953⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1023,Z2226,Z3817⟩,⟨Z384,(R u94 (R u82 Z1319 82) 94),(R u119 Z2633 119),Z3950⟩,⟨Z604,(R u126 (R u94 Z1546 94) 126),Z2995,Z4031⟩,⟨Z790,(R u98 Z1936 98),Z3521,Z4120⟩⟩,⟨⟨Z186,(R u94 (R u82 Z1107 82) 94),Z2269,Z3866⟩,⟨(R u65 Z446 65),(R Z1391 u123 123),Z2697,Z3969⟩,⟨Z631,(R u34 (R Z1729 u2 2) 34),(R u63 (R u61 Z3135 61) 63),Z4051⟩,⟨(R Z829 u112 112),Z2014,Z3614,(R Z4138 u112 112)⟩⟩,⟨⟨Z261,Z1191,Z2342,(R Z3908 u109 109)⟩,⟨Z518,Z1427,Z2802,Z3987⟩,⟨(R Z695 u30 30),Z1790,Z3327,(R Z4070 u112 112)⟩,⟨(R u82 Z910 82),Z2077,Z3680,Z4162⟩⟩,⟨⟨Z332,Z1265,(R u34 (R u18 Z2551 18) 34),Z3929⟩,⟨Z546,(R u61 Z1466 61),(R (R Z2884 u55 55) u64 64),Z4012⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1841 98),Z3458,Z4103⟩,⟨Z965,(R u98 Z2157 98),Z3762,Z965⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

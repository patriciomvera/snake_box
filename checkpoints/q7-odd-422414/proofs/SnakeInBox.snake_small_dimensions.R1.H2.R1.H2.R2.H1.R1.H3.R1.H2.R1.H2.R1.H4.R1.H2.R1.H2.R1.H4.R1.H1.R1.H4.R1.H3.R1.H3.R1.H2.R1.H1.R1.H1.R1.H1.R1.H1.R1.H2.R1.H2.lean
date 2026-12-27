import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 133602810945683) (lf 48934106505241) (lf 3457359)) (node (lf 5570453523) (lf 12550824107) (lf 1892455) (lf 3359103)) (node (lf 846764701413228692) (lf 127008023060679) (lf 132506990739632) (lf 13825851470)) (node (lf 8486285992611741450374) (lf 16175079629) (lf 8658034785) (lf 136354072559706))) (node (node (lf 10134610055) (lf 12416622741) (lf 120410617757850) (lf 3342685)) (node (lf 3691192343) (lf 139101174472877) (lf 66527500754985) (lf 136349106503696)) (node (lf 6509830169) (lf 1908937) (lf 68727597867123) (lf 119858981978166)) (node (lf 15637749897) (lf 102157552558725185994768402) (lf 3522841) (lf 136355146301546))) (node (node (lf 13624254603) (lf 101717107859607) (lf 68725718491165) (lf 3342697)) (node (lf 963870386017198214) (lf 11806492703664571351072) (lf 1630362445917274154) (lf 12483526684)) (node (lf 123708011454609) (lf 129207314768011) (lf 1135043461982863540) (lf 15704997994)) (node (lf 7315234829) (lf 1744981) (lf 3162411) (lf 7315234829))) (node (node (lf 113809185431691) (lf 136901614297257) (lf 12987084341976450695200) (lf 3539315)) (node (lf 6107127819) (lf 1679561) (lf 13429788191944442740780) (lf 14362632278)) (node (lf 1482915) (lf 12322848423038629232654) (lf 2072701) (lf 1966147)) (node (lf 1369121227708629008) (lf 12617996333166656897094) (lf 3522881) (lf 1369121227708629008)))) (node (node (node (lf 1204363) (lf 6863008549520194945170) (lf 66526963769417) (lf 3277139)) (node (lf 10403111059) (lf 846779546229620890) (lf 1612345848116297766) (lf 3473791)) (node (lf 1812127759) (lf 127007486173319) (lf 1666395641519816786) (lf 1425509)) (node (lf 2751782921) (lf 15101141137) (lf 3187075) (lf 16107962464))) (node (node (lf 13356032135) (lf 9002857885867424759956) (lf 120410617757850) (lf 3440993)) (node (lf 5838659603) (lf 7084401006900703232156) (lf 132506789404873) (lf 12483493912)) (node (lf 35736342732817) (lf 58829979639883) (lf 68727597867061) (lf 128655075131446)) (node (lf 129204361732267) (lf 133605092925651) (lf 3408159) (lf 16913399932))) (node (node (lf 13624369291) (lf 1515577) (lf 6510338127) (lf 3506539)) (node (lf 84628054252200188107210760) (lf 12953559201) (lf 130307900137643) (lf 123155772080156)) (node (lf 319523) (lf 1679437) (lf 2039929) (lf 16912957564)) (node (lf 12685025453) (lf 6241853525) (lf 3309875) (lf 12685025453))) (node (node (lf 113811198697611) (lf 136901614280857) (lf 63229100089443) (lf 3252619)) (node (lf 102814874558603) (lf 1630279) (lf 139104127639757) (lf 15704342563)) (node (lf 98967590600866) (lf 13893198023) (lf 14020102025498824769596) (lf 16107814990)) (node (lf 132504104607917) (lf 118211661586583) (lf 3227973) (lf 132504104607917)))) (node (node (node (lf 1105927) (lf 4094107701) (lf 51133398278171) (lf 3424599)) (node (lf 14161240211) (lf 35738221912093) (lf 127008828350631) (lf 85771570872336)) (node (lf 1288081172219478030) (lf 1035945575462789254) (lf 134706483716275) (lf 16241770610)) (node (lf 7046897705) (lf 1080977173958426768) (lf 3293443) (lf 1966181))) (node (node (lf 1138699) (lf 31339772698647) (lf 53332555816989) (lf 3162467)) (node (lf 5838921751) (lf 1581243) (lf 136905372803273) (lf 119856968712216)) (node (lf 53330676293649) (lf 99740291233316286277107722) (lf 136905641320661) (lf 12886425664)) (node (lf 6862972516324592599178) (lf 133605361377491) (lf 3522847) (lf 6862972516324592599178))) (node (node (lf 918828891648401546) (lf 66524816023607) (lf 778331) (lf 3309933)) (node (lf 720660063086346376) (lf 581699) (lf 1062978719843958954) (lf 1425443)) (node (lf 1368227) (lf 1679563) (lf 13872528070710125068344) (lf 123158187999296)) (node (lf 15906218125) (lf 14295916693) (lf 3424567) (lf 15906218125))) (node (node (lf 11879587985) (lf 136901614182553) (lf 133606435250403) (lf 3449251)) (node (lf 120409073868939) (lf 56630687948871) (lf 139104396091565) (lf 16643981347)) (node (lf 10846928731713944436742) (lf 16174932173) (lf 139104597409980) (lf 123159664394326)) (node (lf 132504104607889) (lf 14430027926) (lf 3162439) (lf 132504104607889)))) (node (node (node (lf 4764852231) (lf 12685058227) (lf 12765570287955624935450) (lf 3359067)) (node (lf 954862087250813074) (lf 139100906021045) (lf 127558852591782) (lf 12483428368)) (node (lf 4362346525) (lf 7047159881) (lf 134156727894194) (lf 105565330604086)) (node (lf 12416589993) (lf 63228026216531) (lf 3482023) (lf 16108011622))) (node (node (lf 2885902347) (lf 1396146124410372118) (lf 53332555767837) (lf 3506535)) (node (lf 118209782145171) (lf 1532079) (lf 1117024664621220008) (lf 138548666662936)) (node (lf 123708011454621) (lf 120410282221707) (lf 134706483601589) (lf 14631256154)) (node (lf 7315234859) (lf 981902380739747986) (lf 3260709) (lf 7315234859))) (node (node (lf 1140973575) (lf 66524816023593) (lf 1843297) (lf 3391859)) (node (lf 828750302635262088) (lf 630857) (lf 68726792478797) (lf 1523747)) (node (lf 434217) (lf 1679501) (lf 136905574121656) (lf 133053792796736)) (node (lf 792729753094504590) (lf 48934106587207) (lf 3350935) (lf 792729753094504590))) (node (node (lf 3422740499) (lf 9150449853405433495704) (lf 827491) (lf 3391869)) (node (lf 85837127663781805736280084) (lf 98531217785703672605851654) (lf 1135039063399170220) (lf 12215238710)) (node (lf 127004935774343) (lf 13893181585) (lf 25636634718) (lf 138552827412566)) (node (lf 11289650596080848748562) (lf 53332287348809) (lf 3244363) (lf 11289650596080848748562))))) (node (node (node (node (lf 1138823) (lf 133603213631667) (lf 66526426882073) (lf 3490127)) (node (lf 10403094675) (lf 12550824091) (lf 57731273482311) (lf 3383707)) (node (lf 846763051944411276) (lf 118210990497927) (lf 1990771) (lf 14362722390)) (node (lf 8486322021408760414342) (lf 15101173905) (lf 8658034753) (lf 138553095848026))) (node (node (lf 13355835527) (lf 16443187381) (lf 14698561690) (lf 3318163)) (node (lf 5838675991) (lf 139101174472861) (lf 13282128667113555558440) (lf 138548129792016)) (node (lf 4362346513) (lf 1663051) (lf 66528306159701) (lf 123157516910646)) (node (lf 8560118009301034123400) (lf 102158438002440724053245970) (lf 3244315) (lf 138554169589866))) (node (node (lf 10403045515) (lf 12282388631) (lf 105181121517887267174711324) (lf 3391851)) (node (lf 963870385950048390) (lf 11806492703664571285536) (lf 1630361895557480490) (lf 105563585773596)) (node (lf 864779649611399312) (lf 981897982156300426) (lf 1117027414004367540) (lf 1966266)) (node (lf 11879686315) (lf 5973385299) (lf 3309867) (lf 11879686315))) (node (node (lf 96216999387271) (lf 136901614297241) (lf 12987084341976450662432) (lf 3178869)) (node (lf 10404368996933625331722) (lf 1745097) (lf 139104396091627) (lf 14631067738)) (node (lf 1417385) (lf 1504253957890457614) (lf 68727329366109) (lf 117661569302606)) (node (lf 132503030849709) (lf 12617996333166656897046) (lf 3547567) (lf 132503030849709)))) (node (node (node (lf 1335435) (lf 1482805) (lf 66526963769369) (lf 3342675)) (node (lf 12013723795) (lf 1548349) (lf 1612345848116068390) (lf 3506559)) (node (lf 1288081172622163990) (lf 127008023044231) (lf 1666395641519816754) (lf 15436464230)) (node (lf 7046766631) (lf 16174882961) (lf 3227907) (lf 133055940280416))) (node (node (lf 84122371432583) (lf 1499191) (lf 53332555817045) (lf 3490145)) (node (lf 47832446984211) (lf 9298023808194401697964) (lf 132506789404841) (lf 105563317338136)) (node (lf 53328528777233) (lf 50033081278475) (lf 112434676543674628493180980) (lf 16107618358)) (node (lf 129205167038635) (lf 118211795902611) (lf 3440927) (lf 136355683172466))) (node (node (lf 13624500363) (lf 35737953558581) (lf 794719) (lf 3539307)) (node (lf 88520954929301) (lf 12953526433) (lf 129207851638955) (lf 16107405340)) (node (lf 352291) (lf 6241755211) (lf 66528306077785) (lf 113262583201856)) (node (lf 15906250925) (lf 7852499029) (lf 3326259) (lf 15906250925))) (node (node (lf 113811198697607) (lf 106115288604825) (lf 106993846205060452603936802) (lf 3375481)) (node (lf 120407060603019) (lf 47834058006599) (lf 139104127639725) (lf 15704809578)) (node (lf 1368103) (lf 13893197967) (lf 14020102025498287898684) (lf 136353267253326)) (node (lf 132503030833297) (lf 14430126278) (lf 3260741) (lf 132503030833297)))) (node (node (node (lf 1006706695) (lf 7852204085) (lf 51133398212635) (lf 3473751)) (node (lf 14161436819) (lf 68723839311917) (lf 127558852821190) (lf 10939924496)) (node (lf 1318945) (lf 1646665) (lf 134706483585203) (lf 16644423800)) (node (lf 11879653543) (lf 1080987069563076752) (lf 3326211) (lf 16643981413))) (node (node (lf 1812062219) (lf 1396146674501828646) (lf 68725718605901) (lf 3309923)) (node (lf 118207768879251) (lf 1581239) (lf 136905372803241) (lf 123155503644696)) (node (lf 88521223381137) (lf 120410416455883) (lf 136905641320629) (lf 1523779)) (node (lf 8633913991695816810658) (lf 120410953375891) (lf 3178789) (lf 8633913991695816810658))) (node (node (lf 918828892453707914) (lf 66524279136297) (lf 6376054863) (lf 3285391)) (node (lf 828750302635278484) (lf 614467) (lf 129758144315562) (lf 1425571)) (node (lf 1400995) (lf 15906480331) (lf 13872528070709319761976) (lf 126456722931776)) (node (lf 8707709976289488486540) (lf 16443416725) (lf 3506487) (lf 8707709976289488486540))) (node (node (lf 6493974569610265067656) (lf 7084382990303170461848) (lf 128658297348258) (lf 3187075)) (node (lf 837755303000948874) (lf 47834057990151) (lf 1135039063399416012) (lf 16644333688)) (node (lf 96218610196615) (lf 13893214353) (lf 16980541628) (lf 126458199326806)) (node (lf 8855301943827363070096) (lf 53332287348821) (lf 3211591) (lf 8855301943827363070096)))) (node (node (node (lf 2617434119) (lf 12148170901) (lf 12765570287405265141786) (lf 3391835)) (node (lf 954862087519248530) (lf 139100906021037) (lf 127008761233574) (lf 105562780467216)) (node (lf 6509830173) (lf 12101532535098123534344) (lf 134156727763122) (lf 12214362166)) (node (lf 15637815465) (lf 50033618214931) (lf 3514795) (lf 136354877866086))) (node (node (lf 5033385995) (lf 12416639155) (lf 68725987057741) (lf 3178857)) (node (lf 118209782145159) (lf 1499311) (lf 1925227) (lf 10940022812)) (node (lf 106113677861009) (lf 129207314800843) (lf 139104933028053) (lf 15033909344)) (node (lf 4094042157) (lf 1089988771796639890) (lf 3309861) (lf 4094042157))) (node (node (lf 5301739535) (lf 66524816023577) (lf 53332555800609) (lf 3424627)) (node (lf 1269787) (lf 696393) (lf 68726792478765) (lf 1523875)) (node (lf 10773348927599370633250) (lf 1695823) (lf 16712106168) (lf 136352327729216)) (node (lf 1450033) (lf 48934106587159) (lf 3375425) (lf 1450033))) (node (node (lf 5570224147) (lf 12685107379) (lf 860261) (lf 3416479)) (node (lf 85837127663781805736280076) (lf 98531217821732469624815622) (lf 16175177961) (lf 1523886)) (node (lf 127005338427527) (lf 16175079631) (lf 8658067577) (lf 123159932829786)) (node (lf 11289920812058490978322) (lf 66526963769431) (lf 3359055) (lf 11289920812058490978322))))) (node (node (node (node (lf 1204359) (lf 133602945163411) (lf 66526963769429) (lf 3539279)) (node (lf 12013707411) (lf 12550758555) (lf 57731273252903) (lf 3408255)) (node (lf 2214813711) (lf 127008023109831) (lf 64329148555347) (lf 14631157850)) (node (lf 8486322024707295297670) (lf 16174915729) (lf 8657838145) (lf 126458870415456))) (node (node (lf 11208417415) (lf 16443220149) (lf 14698496154) (lf 3375457)) (node (lf 47832447000599) (lf 139100905971869) (lf 13282196222757233557544) (lf 11678187544)) (node (lf 6509830161) (lf 50033081294923) (lf 66528306159669) (lf 12214640694)) (node (lf 1400875) (lf 102158438020455122562727954) (lf 3375389) (lf 16242311282))) (node (node (lf 11476787339) (lf 100617327796375) (lf 105181121531399715324264476) (lf 3441003)) (node (lf 31338296188951) (lf 11806492703664302850080) (lf 130307900334283) (lf 113260167282716)) (node (lf 1008911880453062800) (lf 1053955576194228362) (lf 1135041812513849524) (lf 16241868914)) (node (lf 12684992683) (lf 6241820755) (lf 3211569) (lf 12684992683))) (node (node (lf 113809185431687) (lf 106115288703129) (lf 1843360) (lf 3277173)) (node (lf 102814874558611) (lf 1745101) (lf 132507057873101) (lf 15033720928)) (node (lf 1482921) (lf 1504253957890424846) (lf 14020102025498824900700) (lf 119860592590926)) (node (lf 97318524493969) (lf 12617996333166656798742) (lf 3178821) (lf 97318524493969)))) (node (node (node (lf 1335443) (lf 4094074931) (lf 1794139) (lf 3359063)) (node (lf 14161207443) (lf 35738221977629) (lf 1612345298024710182) (lf 3539327)) (node (lf 1288081172622163982) (lf 963883583378350214) (lf 1666395090623021106) (lf 15704899690)) (node (lf 3288670217) (lf 16175079569) (lf 3260675) (lf 136354475212896))) (node (node (lf 110511187435657) (lf 31339772796967) (lf 53332555817037) (lf 3514795)) (node (lf 3691175943) (lf 9298023808194401697948) (lf 136904835915977) (lf 113259898847256)) (node (lf 53330676293661) (lf 58829174300683) (lf 112434676557187076642734132) (lf 136351656640566)) (node (lf 129204361715851) (lf 133605361361107) (lf 3473695) (lf 138554706460786))) (node (node (lf 86321394720907) (lf 35737953558569) (lf 6376087639) (lf 3178861)) (node (lf 101715631349911) (lf 106115557171361) (lf 129758144512202) (lf 136349911810076)) (node (lf 417827) (lf 7315628109) (lf 13872528070710125199448) (lf 117660629778496)) (node (lf 12684992653) (lf 7852433429) (lf 3359031) (lf 12684992653))) (node (node (lf 927820697673220230) (lf 136902151184553) (lf 106994141352965631956762658) (lf 3408249)) (node (lf 120409073885339) (lf 56630151028807) (lf 130307900154029) (lf 1966115)) (node (lf 56628540153895) (lf 113813011087502) (lf 139104664527037) (lf 138552290541646)) (node (lf 132504104607913) (lf 118211594469526) (lf 3293509) (lf 132504104607913)))) (node (node (node (lf 1543626759) (lf 4094074901) (lf 12765570287955625001034) (lf 3490135)) (node (lf 86321931657363) (lf 68723839311901) (lf 127558852821158) (lf 11678122000)) (node (lf 2214830105) (lf 5973286983) (lf 133605898215603) (lf 16912859260)) (node (lf 12416524455) (lf 1728595) (lf 3350935) (lf 16912449637))) (node (node (lf 2885804043) (lf 1396146674501828630) (lf 68725718605853) (lf 3424615)) (node (lf 118207768879239) (lf 1581231) (lf 1080992019110232232) (lf 16107372568)) (node (lf 123705863938201) (lf 129206509478091) (lf 139104664576213) (lf 13825949774)) (node (lf 8633913990596238000266) (lf 133605092909203) (lf 3195173) (lf 8633913990596238000266))) (node (node (lf 1171471) (lf 66524279136281) (lf 778327) (lf 3482023)) (node (lf 828746454143238280) (lf 680003) (lf 129207784521898) (lf 12214255651)) (node (lf 1466531) (lf 13758980237) (lf 136905641238713) (lf 128655746220096)) (node (lf 11879702699) (lf 134154714497172) (lf 3522871) (lf 11879702699))) (node (node (lf 1812111379) (lf 9150449853405433594024) (lf 133056343859362) (lf 3219847)) (node (lf 981886983751221386) (lf 56630151012359) (lf 1080994218401956012) (lf 16912449571)) (node (lf 127005338443943) (lf 15101190345) (lf 16980476092) (lf 16107880534)) (node (lf 1466419) (lf 66526426882133) (lf 3342663) (lf 1466419)))) (node (node (node (lf 4764917767) (lf 16443154611) (lf 120410684874907) (lf 3490139)) (node (lf 1237015) (lf 139100906021021) (lf 1908841) (lf 123154966773776)) (node (lf 2214797329) (lf 1646791) (lf 133605831098546) (lf 113261912113206)) (node (lf 12416524425) (lf 63227757748243) (lf 3547567) (lf 138553901154406))) (node (node (lf 9597722763) (lf 12416639143) (lf 53332555702301) (lf 3211625)) (node (lf 819738705199775878) (lf 105565600006318) (lf 59930565173323) (lf 11678220316)) (node (lf 123705863905425) (lf 120410416439435) (lf 139104933028021) (lf 1523813)) (node (lf 7315267629) (lf 1089990970819895442) (lf 3326245) (lf 7315267629))) (node (node (lf 5301723147) (lf 136901614297269) (lf 12987084341976450695256) (lf 3473779)) (node (lf 6107144219) (lf 696397) (lf 59930564993069) (lf 12886237248)) (node (lf 1384611) (lf 43435743043599) (lf 16712007864) (lf 138551351017536)) (node (lf 35737416605713) (lf 48934106488855) (lf 3440961) (lf 35737416605713))) (node (node (lf 3422773267) (lf 12685107371) (lf 893029) (lf 3506557)) (node (lf 88521223397525) (lf 118211393167559) (lf 16175177905) (lf 12886327360)) (node (lf 127005875298439) (lf 15101190289) (lf 8658067553) (lf 126458467762266)) (node (lf 133602945179827) (lf 53332287348761) (lf 3408207) (lf 133602945179827))))) (node (node (node (node (lf 1335431) (lf 133603213598867) (lf 66526426865689) (lf 3162451)) (node (lf 14161191059) (lf 102816351084699) (lf 1612345848116297798) (lf 3441023)) (node (lf 2214780943) (lf 118211393151111) (lf 64329148424243) (lf 15033811040)) (node (lf 3288670247) (lf 16175079625) (lf 3162371) (lf 128657893703776))) (node (node (lf 13355901063) (lf 16443154581) (lf 120410617757850) (lf 3408225)) (node (lf 3691175955) (lf 139100905906333) (lf 136905372803303) (lf 100065759117336)) (node (lf 6510092321) (lf 58829174317131) (lf 68727329415253) (lf 126456051843126)) (node (lf 1342096881098178570) (lf 120410953392339) (lf 3359007) (lf 16644964472))) (node (node (lf 11476885643) (lf 828762948696850582) (lf 6510338139) (lf 3457387)) (node (lf 84628054252200188107210772) (lf 12953559217) (lf 130307900334251) (lf 119857237147676)) (node (lf 1008911880453030032) (lf 1053962173263995018) (lf 1135043461982617780) (lf 16644522104)) (node (lf 15906218155) (lf 7852433491) (lf 3277107) (lf 15906218155))) (node (node (lf 113811198713999) (lf 136902151184565) (lf 1859683) (lf 3309941)) (node (lf 120407060603027) (lf 14228750536) (lf 132507057873069) (lf 15436374118)) (node (lf 1482925) (lf 12322848423038629232654) (lf 14020102025498824900668) (lf 123159127523406)) (node (lf 132503030849705) (lf 12617996332616565440534) (lf 3195205) (lf 132503030849705)))) (node (node (node (lf 89070240874630) (lf 7852171315) (lf 51133398278219) (lf 3408215)) (node (lf 12013756563) (lf 68723839311925) (lf 128108608643271) (lf 83572547584016)) (node (lf 1288081172622131214) (lf 1035941177416278150) (lf 134706483716307) (lf 1966254)) (node (lf 7046832169) (lf 1008919579920498832) (lf 3285391) (lf 138553498501216))) (node (node (lf 900812294115631238) (lf 31339772796951) (lf 68725987057755) (lf 3539297)) (node (lf 5838659591) (lf 9298023808194401632412) (lf 136904835915945) (lf 117657945423896)) (node (lf 53330676293657) (lf 58829979607051) (lf 139104933028083) (lf 138550679928886)) (node (lf 129205167022219) (lf 133604958691475) (lf 3490079) (lf 138555109113976))) (node (node (lf 95118293049483) (lf 35737953558553) (lf 6376087631) (lf 3244397)) (node (lf 101715631349909) (lf 869298094524989600) (lf 129758144512170) (lf 138548935098396)) (node (lf 811043) (lf 7315496973) (lf 13872528070710125199416) (lf 119859653066816)) (node (lf 15906349229) (lf 16443416787) (lf 3408183) (lf 15906349229))) (node (node (lf 10805715085) (lf 136902151184537) (lf 106994141370980030466244642) (lf 3424633)) (node (lf 120409073868947) (lf 56630687899719) (lf 139104396091597) (lf 1966243)) (node (lf 56628540137479) (lf 15101190349) (lf 16980541676) (lf 119861129461846)) (node (lf 132503030800529) (lf 14430126230) (lf 3342661) (lf 132503030800529)))) (node (node (node (lf 2617368583) (lf 12416622771) (lf 12765570287955625000986) (lf 3539287)) (node (lf 117108525703317) (lf 11658900734476825231388) (lf 1044962122311188646) (lf 100065222246416)) (node (lf 2214830097) (lf 7047028807) (lf 134156727894226) (lf 12483739702)) (node (lf 15637749927) (lf 50033618231379) (lf 3449251) (lf 128658296356966))) (node (node (lf 5033287691) (lf 1396146674501730326) (lf 68725987057749) (lf 3457383)) (node (lf 118209782161559) (lf 1532087) (lf 1117020816129196200) (lf 136349643374616)) (node (lf 123705863938193) (lf 129207314784459) (lf 139104664576181) (lf 14362820694)) (node (lf 1417261) (lf 1089990970954121427) (lf 3227941) (lf 1417261))) (node (node (lf 1140973579) (lf 66524816023605) (lf 778319) (lf 3359091)) (node (lf 828750302635278472) (lf 811075) (lf 1941613) (lf 12215148598)) (node (lf 1859747) (lf 1941709) (lf 16712106216) (lf 16107700288)) (node (lf 11745452199) (lf 1761367) (lf 3277117) (lf 11745452199))) (node (node (lf 1812127763) (lf 9150449853405433594008) (lf 133056612294818) (lf 3375485)) (node (lf 1286173) (lf 56630687883271) (lf 1135037413930401964) (lf 16912769148)) (node (lf 127005875314855) (lf 16174932169) (lf 139104597409980) (lf 136353804124246)) (node (lf 63225610002451) (lf 48934106603545) (lf 3424585) (lf 63225610002451)))) (node (node (node (lf 10134560903) (lf 12685090997) (lf 14698561738) (lf 3244381)) (node (lf 1677910035) (lf 139101174472885) (lf 66527500755017) (lf 16107307024)) (node (lf 4362346521) (lf 15638012103) (lf 2007157) (lf 117659958689846)) (node (lf 15637881001) (lf 63228026183699) (lf 3383707) (lf 16108044394))) (node (node (lf 10403029131) (lf 12416639127) (lf 68725987057693) (lf 3309929)) (node (lf 963870386017198226) (lf 35738222010401) (lf 1630362445917470794) (lf 100066027552796)) (node (lf 123708011454617) (lf 129206509461643) (lf 136905641074869) (lf 15436562534)) (node (lf 7315365933) (lf 1089990970954113170) (lf 3260711) (lf 7315365933))) (node (node (lf 5301723143) (lf 136902151184567) (lf 106390194929471084095537184) (lf 3506547)) (node (lf 6107127827) (lf 11953940565911115726914) (lf 13429720636300764741676) (lf 13825761358)) (node (lf 1417379) (lf 1504253957890457670) (lf 136905574121656) (lf 14362001475)) (node (lf 35737416572945) (lf 47834326425623) (lf 3506497) (lf 35737416572945))) (node (node (lf 5570256915) (lf 103916399583387) (lf 958565) (lf 3539325)) (node (lf 720662262378037388) (lf 127007486189767) (lf 16175145137) (lf 1425475)) (node (lf 6715398561535624495238) (lf 16174932113) (lf 8658067521) (lf 16107913306)) (node (lf 133603213615283) (lf 66526426882121) (lf 3440975) (lf 133603213615283))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x121a3d8c3b107d5 0x12223d9c2d105ae 0xdb23dac149029e 0x1a0c2d347b7863a) (w 0x176a3dcc5db0b4f 0x16742f047bb8d06 0x1ef6338866e8bc3 0x11c424945dd8bba)) (q (w 0x19bc33886288f7f 0x1f062a884630cdf 0x49c3e1c44b08c5 0x1f1e2d386248f8b) (w 0x1f262cf86810af1 0x1a023e5c6830cd5 0x1f3e31287cd8d06 0x1f4e23187d18af2))) (q (q (w 0x18da3eac13108c5 0x1f5e24685998b32 0x17323e6c7cd0cd5 0xcec20f47cb8f96) (w 0x1f6e0cb84b88fb3 0xdce1b9837905cd 0x15e21bcc59d0b61 0x167434647dd8d16)) (q (w 0xdb22cec5b10af2 0x2d41f847df85d2 0x49c091869c8fc3 0x554103800e8fc7) (w 0x1f9e18e83f08fcb 0xc3c3f4c37105cd 0x28408747eb863a 0x85c10447ed8242)))) (q (q (q (w 0x1fc627184cc8fdf 0x18aa3f9c59f0ced 0x1fde2ef87f58c5a 0x1a243fcc6550c01) (w 0x1aac2c286b28ff7 0x1ffe31686028ffb 0x11822cbc5970ba1 0x3ac00745d18f8e)) (q (w 0x1a0c30c480181ce 0x1cea402c6251007 0x1e3a403c7310b0a 0x16143a748098afe) (w 0x200439c480b8ef6 0x1b8c00748018db6 0x3b407280e90dc7 0x1bdc00740e59002))) (q (q (w 0x1b7636e800e81d3 0x3a372c6e5001d 0x16542f746db8db6 0x15e237bc5bd05be) (w 0xccc21248018d0e 0x203e1b782e6901b 0x1d8e22b84550ec5 0x15423e5c7cb046d)) (q (w 0x19c430848118bba 0xf9440ac5ab1027 0x2066341860c902f 0x1b5c007481b8cd6) (w 0x207640c86248daf 0x16ba40fc67b0cf1 0x163c2e3459b8b36 0x5a22c7c5b903f6))))) (q (q (q (q (w 0x179416f45af8dc2 0x56c2ca85bc8dc3 0x16f604684228b2b 0xfba410c52f0ab5) (w 0x23c00748238766 0x209e2978518904b 0x17ea414c471099d 0x186a415c6250d06)) (q (w 0x15ec3ad482d8cf6 0xe04173482f8afe 0x156c2ae853b0962 0x1dde2c187769063) (w 0x16b2419c52f0aad 0x20de1b288358ff2 0x20e63a885810eb5 0x20e42c285830f19))) (q (q (w 0x20ee2cc86129073 0x20f63808837021d 0x17fa41fc4550e05 0x115c38048418ce2) (w 0x211619e841e9087 0x15e416187bb0d01 0x1af414a87148f77 0x2126369800e908f)) (q (w 0x1dea36fc6df001d 0x1342425c6c901ba 0x134619a81a909da 0x12da0c0c1510301) (w 0x1a2a25bc5010642 0x167408744ed8c5a 0x1c0c1fd87128d17 0x1e3c21a877a909b)))) (q (q (q (w 0x73c269478f8d92 0xb941c9484f838a 0x59413b485185c6 0x19c432d427784f2) (w 0x214e341865684f3 0x9d60b1816704e9 0x195a42ac3a705cd 0x19cc2c346578fe6)) (q (w 0x56c00085b30fe7 0x196633d865890af 0x161e2c485870001 0xc461b6831d0621) (w 0x162612782510d6d 0x216637c82510df9 0x11d242dc37705cd 0xcec1b6447582ae))) (q (q (w 0x217e27184ce90bb 0x15ca430c51f0add 0x15ba431c51f0516 0x135c430486589c6) (w 0x112c38348618a12 0x3be077842290cf 0x15ba323c6550c8d 0x190a434c575044a)) (q (w 0xf3c1dd46438cf6 0x21b627e84f490d7 0x12fc32d86710c89 0x135c25f46458a12) (w 0x181e33986068cb7 0x14ec2b9486f8bca 0x21ce12a875a90e3 0xdb243ac6710c69)))))) (q (q (q (q (q (w 0x1f2c2a74877860a 0x9401483ec8f97 0x21e60b381f287db 0xd4443dc31d05cd) (w 0x88c2a2487d87e2 0xfaa43fc5570aba 0x218425f488186d2 0x127428f855690c3)) (q (w 0x156c0cf84b49107 0xdd440748858aae 0x167c33b856a901f 0x43f985e48b3f) (w 0x57400745e585be 0x1fce1c382e682bb 0x15d237bc6f702b5 0x114c38148878516))) (q (q (w 0x113438248898e02 0x93c352488b8e06 0x16143ae488d8df2 0xec41f7488f8afa) (w 0x224e1d684229123 0x67e2ab819f0ab5 0x56a44ac5730e29 0x70437b458f8b1e)) (q (w 0x95c12c83cd069e 0x3e407d85690ad6 0x176c2d286770582 0x1154051810a81f3) (w 0x706248847481f7 0xd3e2bc87cd0aa1 0x1f4422f43cd8a42 0x169641686848923)))) (q (q (q (w 0x10bc3e6c579082a 0x179244bc4470afa 0x3e244cc3250656 0x160c08c829501ba) (w 0xc8418e849881f3 0x227623885169137 0xd1244fc1cf0add 0x2286211841f0092)) (q (w 0x20462c188110581 0xb8c23281370721 0x167c30c48a385ca 0x147c2a6459f882a) (w 0x22962498517093a 0x118a453c1ed0a01 0xe5c2f248a9903a 0x1a242bc45e58736))) (q (q (w 0x18de31b86551157 0x118a3f9c3810fe5 0xe9c1a147c78f8e 0x10bc20c48ad85ce) (w 0x6760ce802e915f 0x14c40b484e70971 0x20ac1af48b18a72 0x25c35e482b88c6)) (q (w 0x22d627187149167 0x85c45bc4e702d1 0x22e62ad819f110a 0x22d62bd88b50e1d) (w 0x22ee1f18815021d 0x42a3e3c7c70215 0x12ac24a4817902e 0x1a5245fc177117b))))) (q (q (q (q (w 0x48435248c1871a 0xa2c08186bc9187 0x23162b28567086a 0x13b62bc84ed0c29) (w 0x1a142bc48c787ca 0x232e14e86bc9193 0x233621784310e2a 0x34a44ac42f112a)) (q (w 0x1242467c6a5013a 0x19ec34248d1885e 0x1594469c5790cf2 0x14d438a842f11ab) (w 0x17bc16f48d78a3e 0x236606986a48bdf 0xf9412480c50226 0x189c307855108be))) (q (q (w 0x159433c867b0cda 0x14d41e98715085e 0x5e445e460f8a3e 0x12520bcc16909f2) (w 0x58c45884930052 0x145c29c853502f2 0x1c3a0bcc2e508e2 0x22f6383862786f6)) (q (w 0x42a46dc2b70df5 0x18dc24348dd8b3a 0x237e05b86a48c6f 0x7fc0cf88b71109) (w 0x23863f7855a916f 0xfbc04588b7916e 0x235a471c5310a36 0x239645e84d7088e)))) (q (q (q (w 0x86e104821b07a9 0x1734341862508c1 0x1bf442c8127046a 0xac410d45cd8df2) (w 0x138c38a842f0b9a 0xfbc04e808b0e1e 0x239428d81f5088e 0x236c36988e30e26)) (q (w 0x4fc23245cd8e0a 0x17362e688bc91c7 0x2214472c4fb0aad 0x49424848e78a62) (w 0xdfc38a8695085e 0x239c426870f09c6 0x1c142e6888b117a 0x121c24e85568923))) (q (q (w 0x15e434386710c6a 0x14c445c851a8b9b 0x18b430a48e78da6 0x1be405888c68c2b) (w 0x1bea463c2f1089e 0x146c46382038406 0x23a626b844f11ae 0x23a23f2c1af0fc9)) (q (w 0x1c02475c703109a 0x146a463c70b118e 0x236c46342038406 0x124418783eb0e06) (w 0x1a0c07c48ed8e0a 0x1bf435e8681086a 0x119409f81350af2 0x1b4437f85350e2a))))))) (q (q (q (q (q (q (w 0x3e6380844f0e12 0x10d4459c8b307a9 0x121c2a5856511df 0x1a0c33886770c6a) (w 0x1c542bc86810d0e 0x145c233870f09c6 0xffc20186a501f2 0xbc422784d711da)) (q (w 0x239c47587070e26 0x1c0418783eb0e06 0x124638587050922 0x1a5402d80b11079) (w 0x1c042328113027a 0x124620f849091cf 0xc3c045833f001d 0x8e2475c3eb07de))) (q (q (w 0x1be4307848507be 0x814045854d082a 0x3c33685cf0c32 0x19dc19f867b0d06) (w 0x23a42b287010cf2 0xc8c26b86d3085e 0x1c4c28e81f50a3e 0x145c29a87150a62)) (q (w 0x542f243df898a 0xf841b3849f0866 0x18042a6856507ca 0x195433586770c22) (w 0x1a1c34486830ce2 0xc42bc82f10d02 0x1c1c31387010686 0x1c2436886ff07be)))) (q (q (q (w 0x147c19182e509ae 0x1c1438585310e26 0x131428b85350e2a 0x1a0c33b856487bf) (w 0x15e435e8681086a 0x23c0e781d10206 0xcfc1bd800f09f2 0x74638a84d70da6)) (q (w 0x10402488d31189 0x213438381d10686 0x135c382888b07be 0xf4c28f851d05ca) (w 0x145c29885350e2a 0x108a0e8c703098a 0x23ac0e88341104a 0x124426286d30a3a))) (q (q (w 0xf7e2f185d483a3 0x10ce2bc82350d1a 0xfba242c0a504aa 0x235a248c3eb004e) (w 0x180c1b245d589ae 0x1f7434a862d00b6 0x1c3c336c38d0c07 0x1c1c313870105e2)) (q (w 0x222c101870b0baa 0x74438284910e06 0x235e3e8845c8bab 0x189c46348e9885e) (w 0x222c2ea88e90e0e 0x74438284910e06 0x14c436988b68bab 0x231c131855a918f))))) (q (q (q (q (w 0xff429886a50a36 0x12443818005109a 0x189c07c48c783a2 0x1c4c20183ff0d4a) (w 0x239c35240f98a62 0xbc445b87130806 0x3e428d86270e02 0x1c0c00286d30df2)) (q (w 0x1c1c38581d10922 0x9242a748b7918e 0x22dc07c820291cf 0x222c2ea88c70e0e) (w 0x1c140e884910e06 0x746010836c81f3 0x146c2b9827b0df5 0x3e607c87150a6a))) (q (q (w 0xa0c37d4203883e 0x80c262851d1126 0x22fc10440f981f2 0x71c3f284f902d2) (w 0x8e437c420388e2 0x1254122817e8bab 0x17523f2c4711162 0x12ac24a824302d6)) (q (w 0x173c3f2816309f2 0x12446286790cf6 0x3c10184d50082 0x135c1f7809d0116) (w 0x147c369817905ca 0x14740fa83d30a72 0x11c428b85350e2a 0x814007420381f2)))) (q (q (q (w 0x1254186817f067e 0x71c45884d50926 0x8e22e7c47102c6 0x159404e867f07be) (w 0x1c1c426842f0c1e 0x5ac0bb837b0df2 0x124c24a82e9061a 0x173c27c81690956)) (q (w 0x1c1410187031116 0x1b4c0bc82e509ae 0x14740fa85390a3e 0x14d438a85310e26) (w 0x80e07c84710a2e 0x224c20f80491049 0x11c40bc851d0406 0x22e207cc6d301f2))) (q (q (w 0x14c428b851b08e2 0x1b4c07c88b50e26 0x124418783ea81f3 0x80e130855c82f3) (w 0x8e617384e50e1d 0xd5c17340f981f2 0x173e13186a48a73 0x175617383cf1109)) (q (w 0xf8a062c0c511b1 0x1be4341860d0162 0x111c22e88db0c4a 0x183e426842f0afa) (w 0xea41e7870311ca 0x138c272871505ce 0x1c1c07c83950e1e 0x19fe058810a8cf3)))))) (q (q (q (q (q (w 0x19e438283ad0471 0x13b41f0423981f2 0x3e41ab85d489db 0xb9c1e788e48cf3) (w 0x19e607c867909ca 0x1c041c682f10c05 0xea4445870306f6 0x1c3c27282e7075a)) (q (w 0x8e433c8713116a 0xf8a11cc70b01f2 0x42420d46039026 0x2bc054889906ce) (w 0x186c308860107ce 0x1a2433d86710caa 0x156a33cc6850d0e 0x6542ae47e58476))) (q (q (w 0x1352412c4af092a 0x8ec28c48b18362 0x173e2e786f8916f 0xc322f4c5e905bd) (w 0x124c45cc4950052 0x2316184849a917f 0x1f6e24987db0935 0x22c2463c4a70aad)) (q (w 0x5fc24d48b18686 0x7fc4588003061a 0x22fc255816903fa 0x183c38341ff88e2) (w 0x1c0c271871506f6 0x1c1428c88c703fe 0xb9c1d683a9079e 0x1b4c38784e709ca)))) (q (q (q (w 0x8e423880f9072a 0x7fe297856e81f3 0x1b4c00780b31185 0x183e09286948473) (w 0x22c63828337083d 0x121a476c1310d29 0x207422e48f188ce 0x17b416f48f387ca)) (q (w 0x23de228857891eb 0x145c28e821d0a8d 0x1c0417886368a8f 0x15f4227845c8c6f) (w 0x1a043418625085e 0x12340c584a48d03 0x18fc237818b890e 0xb7c2f686230c66))) (q (q (w 0x18d434083f907e6 0xbc42bc86870ce2 0x1bfc2be81790e06 0x12ec28187090da2) (w 0x113c38585490692 0xb9c38783710e02 0x1a061c087068bdb 0x17b638782e70bda)) (q (w 0x102c1f780b30d49 0x1fa63f4870e91f3 0x5e447dc84d11ad 0x1c1c223842f0fd2) (w 0xe042f687130af6 0x1bea2f6c70f05ce 0xd44269857504fa 0xb9c07c85ed0e2a))))) (q (q (q (q (w 0x37446586fa84fb 0xe6c1cb88988bdb 0xd7c1f0849f0036 0x17ec3068487091a) (w 0x189431686830c72 0x160422e88f30c56 0x21bc16f401b85e2 0xb9c13e88b0872f)) (q (w 0x6bc12188e084fb 0x22c475800f09a6 0x183636983ef0922 0x1be231cc5311109) (w 0x1bf23f4c6fb056e 0x7c434a486f8586 0x7c609381250dfa 0x1be2458c2810df5))) (q (q (w 0x156c124823b046a 0xc8c20a88d107b6 0x174c30c88b109a6 0x18ac312862d0d06) (w 0xdfc34a812508c2 0x1c0c31c81f50a62 0x10bc07c840d1116 0x134c191835e8c33)) (q (w 0x1a2432a86011162 0x186438082f10af2 0x1034445870b0e06 0x18b430e461981f2) (w 0x1c542be86188c3b 0x186638380f903fe 0x1bea31bc37b0c6d 0x18dc2bf86fd0562)))) (q (q (q (w 0x221424e81ff0e2a 0x1c0c44586190aae 0x1c2c07c840d0c1a 0x14c428d851708ce) (w 0x3c4214460d84fa 0x8fc475800f11c2 0xfbc248855b0116 0x23c3f288e0847f)) (q (w 0x186626984290502 0x18de2ad82cb08c9 0x15f42bf87070dfa 0x1c0417888890b9a) (w 0x8fc38186190676 0x1bea11fc70b0da6 0xa1e2698429050e 0x1c140ff823f0e29))) (q (q (w 0x119c28d80f90c1a 0x8fe13e85310a2e 0x13322e6c0b10469 0x144447d849111d6) (w 0x10bc11f80f90da6 0x144613e85350e2a 0x6bc35e80510205 0x1bec06d80dd0356)) (q (w 0x16c42b4810b0516 0x18bc31685e30cfa 0x10bc09284610c56 0xda41bf84d30d2a) (w 0xfbc1f5809d0e1e 0x8fc17280f911f6 0x1c5421783d30a3e 0x6a2d8c27d0a6a)))))))) (q (q (q (q (q (q (q (w 0x1c040bc8703109a 0x144428e84670b62 0x1c2436886ff085e 0x1c5411f87130e16) (w 0x31200dc27d0a6a 0x15441f28249013a 0x1a0c32a866b0c26 0x20ac2fd86010226)) (q (w 0x1c0c42682f106be 0xc8c19d870102f2 0x1c4c00d8705083e 0xf4c28f870b047e) (w 0x189c0bc401b84fa 0x96c4238810818b 0x50435286fd0806 0xb944518391027a))) (q (q (w 0x19b4288c4650226 0x1c0c313870105e2 0x1c4c00d8707018a 0x14d428f870b047e) (w 0x1144382401b84fa 0xfac0bc8369083e 0x222c3ec88888b63 0x6e00d85b18b62)) (q (w 0xf52242c4850fd1 0x374459460d812e 0x134c19188ef0832 0x1a1433d861b1162) (w 0x7d424285790d4a 0x6c389827d0a36 0x121638180f9047e 0x121430cc56f0e29)))) (q (q (q (w 0x86a242c01b01f2 0x23ac00784d3035e 0xfbc248808b0486 0x9f407c86d3090a) (w 0x3ca0d7c01b0a36 0x2141a080fd0506 0xf5420f84650846 0x117421f88b281fb)) (q (w 0x17ec35286830c4a 0xc8c415835f0242 0x1c0c38582f1050e 0x186407e8707109a) (w 0x1c143ec870102f2 0x8fc13e80f9035e 0x6e2d8801b0a36 0x133c266804b0685))) (q (q (w 0x216412d88de81fb 0x210431a41af8dfa 0xa1e29a856e8437 0x1862242c57b0e2a) (w 0x2c437c45b1885e 0x23dc3e784608bf7 0x121400d461b885e 0x3e413e823f0e26)) (q (w 0x15e42d284168037 0x9f6178835e847f 0x22fc426849d0a99 0xc141f544858e26) (w 0x147445888288b4b 0x6e00d80f908e2 0x432315c7fb0af1 0xba41b2462d80b6))))) (q (q (q (q (w 0x27432a83f10c02 0x18062bc868b0d12 0x20dc086463980b6 0x16c34a465580b6) (w 0x19ee1c683650cdb 0x3e428a88b1099d 0xc6433c467d8036 0x184431a83e1090e)) (q (w 0xbc42bc86870ce2 0x1c2c38486d10dfe 0x18d631387008c23 0x222c38183950c22) (w 0x1c1423382e70782 0xb9c1e7867d0a32 0x55c23946118036 0x5fe0a8817e88e7))) (q (q (w 0x11da0c2c1510309 0x54c0d8447782ae 0x6ce0a981b28363 0x60a0dac1530369) (w 0x554104418382a2 0x19e60aa87ee8413 0x14aa251c47b0945 0x16143e2452b88fe)) (q (w 0xbee16882fa8cfb 0x1292198c2d30661 0x11fc29644a588f6 0x7ee0a681fa88ff) (w 0x5c20fcc14d03f1 0x11f427041498292 0x137e23e84de82e3 0xe821d2c2d50749)))) (q (q (q (w 0xb541d143a185aa 0x69e0a581a68747 0x11b217cc2d105f1 0x53c235446d829e) (w 0x11be0a7846e88d7 0x22ba270c44b0fd9 0xb4c44c452d888e 0x111e22388d085a7)) (q (w 0x1f1a2f2c2d50bc9 0x115c32a46838896 0x186e225861a8cab 0x2342c8431079) (w 0x164c00045918b22 0x162e2c580008b27 0x56a000c58d0001 0x16d40ad458d8b66))) (q (q (w 0x16d62db815a8b67 0x56a2dbc5b902b5 0x179c16f415b8b76 0xb7e2f582de8b73) (w 0x15e218dc5f70635 0x19c418d45798d1a 0x16862f185a08637 0x17c22ddc6730c61)) (q (w 0x19cc2e045e38ce6 0x16ce33a85b28b83 0x162a2dcc6750b71 0x19a42da458b8cd2) (w 0x179e33485e88b6b 0x22dfc6530b7d 0x194c2db40018ca6 0xb7e32982de8b6f)))))) (q (q (q (q (q (w 0x23d22c8c6230b21 0x17642e545e98c46 0x164e2ec85928b97 0x3a0a8c151001d) (w 0x55c007416182c2 0x54e0a9800e82af 0x3a0aac155001d 0x1b9c007415f82be)) (q (w 0x17ae377800e8bb3 0x3a2f8c6bb001d 0x1bac00745f78de6 0x3e349800e8c47) (w 0x5a2003c00702d1 0x340b4400b8016 0x5a616b846c801b 0x11ba235c2d708d5))) (q (q (w 0x11e40b442d785ae 0x11ae23c846a82d3 0x21b216bc47905ad 0x115433f446d86ae) (w 0x111e2be844688df 0x121a30dc57d0c35 0x119c05283e71076 0x3f435286f905e2)) (q (w 0x1274137825f0e02 0x1bf42ab855b06f6 0x15ec2bf87130e1e 0xeb444583950c22) (w 0x1c5438583a90e06 0x6c17383cf0ade 0xfd42f4461181f2 0x1c3a1fac3e107fe)))) (q (q (q (w 0x184630886318702 0x156c0be82810cf1 0xdec18487db0936 0xf3c1a181530a32) (w 0x12c17383ad075e 0x133400d882906a2 0x5f630880f908e2 0x1c04308c32904f9)) (q (w 0x11cc28b465386f6 0x194c387466982fa 0x222c338c8ab0ff2 0x15ec38587050e06) (w 0x14c438980c50e2a 0x1c3417386690a6a 0x19c438640c582fa 0xb9c1d4870302fa))) (q (q (w 0xb242b946698e16 0x15ec2c187150dfa 0x10d409c86bc8ce3 0x20b42bf84150dfa) (w 0x1c042fe87150652 0x23941bd86530ade 0x19a433887130baa 0x1c34382870b08ca)) (q (w 0x1c0c1e7839502fa 0xb9c06283a91116 0xeb431388a0818b 0x3160be82e7018a) (w 0x1756005800702a9 0x1462062c6310189 0x1bda329c3b90126 0x176a334c49f0942))))) (q (q (q (q (w 0x28c1f146738f92 0x19fe2c885c88ceb 0x1a1e2a8881b07c5 0x1472344c0dd08dd) (w 0x1c4a346c519079e 0x14d429887150af6 0xd9c41a810c8d27 0x17a42e181a68d77)) (q (w 0x136c26c80350da7 0xd8c25f84c305d6 0x22ac3fc864706be 0xca423386ff0e12) (w 0x32c12180bc8dcf 0x21423283ef0922 0x191c32d856e810b 0x1c0c37388ab0e2a))) (q (q (w 0x119c1e083d5010a 0xd8a042c51b0652 0x1fe4065c38d0cda 0xd6c45585110cb7) (w 0x16c460870e8a23 0xfbc174809d0d0a 0x44c288870307d6 0x14d429884650e26)) (q (w 0x1c1419480850a3e 0xb9c386835b1142 0xd7a042c63502fa 0x1c0c1f582e90c56) (w 0x228438283290a22 0x14c4389851f0e02 0xb9c04285170a6a 0x216313817d0e1a)))) (q (q (q (w 0xbac0dc834d0da5 0x12fc2618415006a 0x191c30e836306be 0x1c2445587dd0ff2) (w 0x13d2288c3290dfe 0x13d62b78573039e 0xbcc01980df0b21 0xd8c1af841b0c66)) (q (w 0x14443fc861d02d2 0x1b4437f88ab0fba 0x1c3428187010652 0x189c38183c10902) (w 0xe541d683a90e0a 0x5f406282e7010a 0xea44508704810b 0x14463808889089e))) (q (q (w 0x222a315c5a5107d 0x144431583ad0752 0xb9c062817d010a 0x5f61498594810b) (w 0x212288c531118d 0x19cc16240858c62 0x1b4e2c9860a8c57 0x2c00680071091)) (q (w 0x1bae06e80fa8dcf 0x4fc09c86a50d7a 0x100c30146ef8226 0xacc2fd46038b56) (w 0x1bce1ca84228bf7 0x1bde1d88351083d 0x1c4c349867108c9 0x214173870f0a22))))))) (q (q (q (q (q (q (w 0x3163188085818a 0x105c20c839f05a5 0xba41af4631889e 0x1a4e2f082c08ce3) (w 0x1b9a343c0a50d0d 0xb023e2c26704da 0xba41fa47c78ce6 0x119c23587db0c66)) (q (w 0x1f7432c86150a12 0x4021fac4811192 0x3742b986bd07a6 0xf823e7c0db0bda) (w 0x2bc1ae82d307fe 0x166c46e810d0152 0x20b420d87dd0c2a 0xf3c2b940af9192))) (q (q (w 0x13540e384f887ff 0x23623f6c4cd0fcb 0x1bf412481af04b6 0x1fee04e83f08fdf) (w 0xe6437780a30c05 0x1a1a301c13f0d4a 0xbac169468784aa 0x204628f85088ddf)) (q (w 0x100c051811d1175 0x20ae2c986409037 0x20de29086870fd1 0x2ba41dc4e301f9) (w 0x2be09a86bd01ba 0x1b4438484030d4a 0x1c24057483d8226 0x1542057c1130da2)))) (q (q (q (w 0x178433582c110c6 0x1c5433a86171032 0x2bc352825b106e 0xe6430186fd107a) (w 0x2be1bd87010226 0x180e2d9863d0945 0xe3434a81130c71 0xb9c1e080af0e06)) (q (w 0x314388837b0e02 0xadc05086f8815f 0x1c3c05784648c73 0x22442440af8e26) (w 0x12433ac3ef0922 0xe9c41bc41f0846 0x43432d85ac907b 0x16c40d465b80b6))) (q (q (w 0x18b240dc13f0d4a 0x167606d81130b3a 0x32e3ee87ff0195 0x167421283230e02) (w 0x1a54232837b0e02 0x196c34a459d871a 0x20f4381465b871a 0x1c142ce870e907f)) (q (w 0x113c31a40af815e 0x20f4444459d8e0a 0xb9c057859d0c4e 0xb4c06f8110815f) (w 0x19ec17982eb07ba 0x1f7406583790ffe 0x16c36887090af2 0x1bba2cec38d0d2a))))) (q (q (q (q (w 0x204c1f0801d0152 0x2004065859d0d16 0x1a5402d86d10e12 0x18e437d459d871a) (w 0x1af435280dd11ba 0x44c1c888a3027a 0x167231ac2e708ca 0x44c1e087030732)) (q (w 0x1c04062871108ca 0x180417387050c6a 0x1c04232811300b6 0x1c1431a838d0d2a) (w 0x180610f86e68b3b 0x156c2b7857309d6 0xbe231ac53b033e 0x16722fac5930bea))) (q (q (w 0x14ec27a459d8c4e 0x19ee06d84228c73 0x176c16088db1119 0x1af43e486fd052a) (w 0xe444518141027a 0x1bbe17384650226 0x18b419180db0849 0xde41c686950196)) (q (w 0x1c5437781130af2 0x2bc23286350197 0x1bbe38082e70b3a 0xb0414585730195) (w 0x176c12482cb0dfa 0x22841e787c90ab6 0x119408987010dde 0x32e173859d015e)))) (q (q (q (w 0x15ba2cec46f0b9d 0x189c06545cf8a76 0x1bbe191841e8197 0x6c23f6c33b0fd9) (w 0xe541f7427f84fe 0x210e28f855a9083 0x1c12423c24107dd 0x1c04444844f107a)) (q (w 0x32e065862705ce 0x113e28f85210c31 0x150a30cc2250ae9 0x150e2b78575044a) (w 0xb0a436c39507d5 0x14040ed838511da 0xa2c15186fd0587 0x10c42ba86bd1113))) (q (q (w 0x178422e84ef0e0a 0x222e3ee87f50af2 0x1174446c8950df5 0x127444582e70a6a) (w 0x1f743de87f50a9a 0x222e38887051002 0x225607e83510999 0x2232445c88b0e25)) (q (w 0x6e40b8488d8a3e 0x22662618171897e 0x1f743fa888d08b9 0x1c54382888b111b) (w 0x13bc44485749117 0x1f52444c4310d7a 0xe142ef86950fea 0x1bf437384ab0586)))))) (q (q (q (q (q (w 0x14dc14582a3054e 0x1af427785b10aea 0x96c34942c38862 0x1bf4352864b025e) (w 0xa8c2338097097e 0x145c1ea84d70516 0x14d41d485b10ae6 0x10c435e82c305ce)) (q (w 0x177e1cb83a2812f 0x15d2325c88b0e1d 0x1dc2c94693919a 0xca4260841b0072) (w 0xbcc21685ef00ef 0xf841f1841505d6 0x2324409882d0c86 0x1c341e083291002))) (q (q (w 0x135c27784e305ce 0x1f5636886ff0e12 0x92412d88cf07c5 0x1bf4400834f1026) (w 0x15d435e83d30546 0x10c42d88543089e 0x1c4c1cc87d50a06 0x1f323eac7070e02)) (q (w 0x1f5446b47cd8652 0x1f5638387030e1e 0x1fba17dc01905f5 0x15d41e9834f0546) (w 0x222e2d88543089e 0x1274338c6710925 0x1f3c20d85050a9a 0x12fc17384690e16)))) (q (q (q (w 0x11dc19484d709de 0x222a457c5030976 0x10c435e87130a06 0x138c457870c9117) (w 0x20b432187ff1116 0x200446487dd0f7a 0x1c04383870f0e26 0x64425147d58faa)) (q (w 0x1414445c34f0a9a 0x141640087bd08d2 0x1c5438387d511ad 0x22be23484be8fab) (w 0x135c271870d0652 0x1c1c3ea864a9163 0xb0437e464b8e0a 0xf4c14582a30fde))) (q (q (w 0x1c4c2d885430aea 0xbea3eac4310d7a 0x12fc1b1835f08d2 0x1c3c271870d0652) (w 0x190c3ff87d509ae 0x15e446487dd0bc2 0x116c2dc85f30a06 0x213437f8709085a)) (q (w 0x1c4c20283fb0812 0x1bf415185748fab 0x1fbe08d81270d7a 0xca43e7c7cf0831) (w 0x13bc27182e70e1a 0x1fbe3f784609167 0x20b4380870f1166 0x1f543ee87f51192))))) (q (q (q (q (w 0x11823eac7050e02 0x1fd420c8363020a 0x23243ee882d0ffe 0x1fd43f741058652) (w 0xc8c20a47ef8fba 0x11c41ca88b3899a 0x18743e748bb8036 0x145c23384bf0c92)) (q (w 0xb9c19485350752 0x135c07c84ef0e1a 0x1c1438787010fde 0x1c543ea8711109a) (w 0x14d41d4860c8c93 0x6bc0d080d68c1b 0xa2c16082491112 0xa9c2d885370dce))) (q (q (w 0x13bc2ba82a30dfa 0xb9c33984310d7a 0x10c435e870f0c1a 0x1f54388864908b6) (w 0x192c426840b0d4a 0x1c5438287130e0e 0x192e0f586e68c93 0x17cc17d467383de)) (q (w 0x10242dc836306be 0x1f5609786a48f9f 0xef23f7c5fb0df9 0x22261f883eb011a) (w 0x3f423a88c18602 0x192427182e105c6 0x233642684590e2a 0x1404167849d11cd)))) (q (q (q (w 0xa2c09381f10dfa 0x14842b2856909ae 0x20043de8503119a 0x233638988c9103e) (w 0x15942b481bf09bd 0xd6c4668460837f 0x1182466c70d0e1e 0x193c26f48cf8226)) (q (w 0xc04254849289bf 0x233c08288cc8c9f 0x11743ee87f5081a 0x2302466c7dd0fea) (w 0x2dc0bf48c185c6 0x1c3419487ce919f 0x1bfc38484e31162 0x10bc38a842b085a))) (q (q (w 0x1a4c37d48d187f6 0x2344217871511b3 0x1f7446487ff0c86 0x234638788cd0e26) (w 0x236e324811308c5 0x22c423b870b0c9e 0x103422c835b09c6 0x1f743fa87150a06)) (q (w 0x237e17185429163 0x1c5422c81130c92 0x1034458835b08c6 0x22c63ee87f50a06) (w 0x135c27180770e19 0x236a03bc6d10dfe 0xbac2f7807711be 0xe641f183e105e6))))))))) (q (q (q (q (q (q (q (q (w 0x1fd432188b10e06 0x1f7446486150c3a 0x11641ad86ff0e12 0x10ac2168503081a) (w 0x1c3c466842f0e2a 0xc04249407791a2 0x233618083f09163 0x193a468c2e101f9)) (q (w 0x99437348db88e2 0x49c37e82cf04d6 0xa2c230811303e2 0x1f7440f87f50ad6) (w 0x1c5427384d71192 0x1a94082870d09c6 0xe14307456b8816 0x237e00d83a905ce))) (q (q (w 0x7c4470c3210a01 0x1fd423088df11cf 0x41438687110fba 0x1dc426870f0ad6) (w 0x236c07c41058e26 0xd8c17d835e8ad7 0x237e18587e085f7 0x103423888d11175)) (q (w 0x41608288d69177 0xd9a2a3c4710a8d 0xd9e17983e5002a 0x1046208807b11b9) (w 0x164c20880df0835 0xd7c1b182f5006a 0x190c3ff84c10f9e 0xca446487dd105a)))) (q (q (q (w 0x135c38784e30e1a 0xfec21787150da2 0x1c2420485ef08b6 0x1046215842d0dfe) (w 0x2362468c4710999 0x1c4c21787150822 0x84c2954411820a 0xea428b42138aa6)) (q (w 0x119c327809691d7 0x15ac3868329097e 0x25e217871509ae 0xc042b5c1770931) (w 0xd3c17384ab10b2 0xa9428f85350dce 0x15d42d882a70546 0x1af44648643012e))) (q (q (w 0x10bc38a82c30862 0x104403b87110e26 0x23aa04bc1050e1e 0x84c2a648eb8a6a) (w 0x4cc01680d68427 0x1bf40d7825b0d4a 0x120c1af402d8492 0xc4c16f86650426)) (q (w 0xca425f88eb05ce 0x138c277870d08e6 0x1c4437f870909ae 0x10bc38a842b085a) (w 0x232432188010f7a 0x6be38587dd0ffe 0x4c4324802d0d29 0x1bf422c87130226))))) (q (q (q (q (w 0xa8c28f834f08c6 0x1fd40d785750b62 0xd6c38780970fba 0x10c435e840d0e26) (w 0x1dc082842f0e2a 0x2234242402d8822 0x5a431985e90626 0x1c3419484bf08ce)) (q (w 0x1bfc38484d709c6 0x1c54215842d06b6 0xb4387870b085e 0x1ef403b81050822) (w 0x25e46486431002 0x12ac42c831d0ad5 0x14d4373834f05ce 0xa9c15182a50a3e))) (q (q (w 0x1af404b85750b62 0x1c5438882c30862 0x1044387870b085e 0x1de3898077020a) (w 0x135c27184c10e19 0xf84207835e812f 0x20043ee88130ffe 0xb4381807705e2)) (q (w 0x1462016c411020a 0x13bc45040778a6e 0x6be1ad810589c6 0x62400982310291) (w 0xc6c1b2848b0aa6 0x1c242df82df093e 0x5263de88750dfe 0x17a40ad82930fdd)))) (q (q (q (w 0x159c0c8849f0422 0xe9429083cd0a9a 0x1c5421d81490c12 0x1bfc38484d7035e) (w 0x207c3de87050da2 0xe543ee87ff1192 0xf841f2807b078a 0x62617888011026)) (q (w 0xe3a108c34b06bd 0xb8c17285010ce6 0x8942a6849d0a86 0x1c4c2ba856f0a3e) (w 0xdc00a8592844b 0x1ec118c36506be 0xbc442683e507c2 0x17bc37f86d10e06))) (q (q (w 0x1c54290854d093e 0x18241d28503044a 0x1ec0c482110292 0x1ffc1f083e5078a) (w 0x20043ee88130f7a 0xd6c37f870905e2 0x1c0c01684590e26 0x14ac1a74149909a)) (q (w 0x84c25181590322 0x16e42f4863d0cce 0x124a0acc8010f7a 0xb9c1f084a905d2) (w 0xe920c4c3c1078a 0xb0e1f083e500f6 0xc4c17383ad035d 0x158437f870902b2)))))) (q (q (q (q (q (w 0x16420d7c71109de 0x18fc25f832d0152 0x64424984a308ce 0x1534254801d05d2) (w 0xb9c1f183e1069e 0xf0416d83c50796 0x1c2c36886ff035e 0x190c40087bd1026)) (q (w 0x1c3427784d71192 0xe74118419189c6 0x179c17583e107ca 0x624221861f0c42) (w 0x1c240c8850308ee 0x1c2c38286d10dfe 0x15843ff88011026 0x118c08d84ef09c6))) (q (q (w 0x84a0c4c7dd0fea 0x16ec2498663093a 0x646233870b02d2 0x6be1ce882b0a09) (w 0x6440d7810707c5 0x25c25f82e9006a 0xd2c108836306ce 0x1c340c482d905ba)) (q (w 0x1b4437f856109c6 0x190c40087bd1026 0x118c26b87ff1192 0x182a01ac7dd0fea) (w 0xf9403d83a50462 0x1bbc25f409787c2 0xe5445284710e1a 0x232432188010f7a)))) (q (q (q (w 0x62617487110e0a 0x6be07c84a90f7d 0x6bc386832d097d 0x6241f180a90b26) (w 0x17a42f7863302d2 0x25c17482eb05e6 0x1b4437f87090e22 0x190c40088130e16)) (q (w 0x135c3ee87ff1192 0x1bf40f882ce835f 0x159c124828b057e 0x10dc0d78521079a) (w 0x44c01a87150876 0x1c0c016871308c6 0x232440f8149109a 0xd626b87dd0fea))) (q (q (w 0x222a0d7c2eb012d 0x164a109c8010f7a 0x2344386832d0152 0xf8c08383630646) (w 0x118c10985630312 0x181c0b482c305e6 0x1b840ac863d0c66 0x1c242dc85e90bde)) (q (w 0x6bc38887f50e16 0x200440987dd0ffe 0xf8a0acc6ff0da2 0xba408381910312) (w 0xd2c108846306c6 0x1c2c0ac843b069a 0x1ffc40087bd1026 0x84a0acc7dd0fea))))) (q (q (q (q (w 0xd920b4c5b90c7a 0xbac23183e5020e 0x1c5421d852102d2 0x1c240ac8503044a) (w 0x1164389835b0dfe 0x5244268703005a 0x1ffc40087bd1026 0x41e01a87dd0fea)) (q (w 0xa9424c81930dcd 0xba424e8501054e 0x1c541f0854d0aea 0x10dc1e283cb0d7a) (w 0x1ef401a81070872 0x1c0c38988011026 0xd60a4870b109a 0x182400d831305bd))) (q (q (w 0x1c241f082c3072a 0x6a083c7110dfe 0x118a0a4c2e7075a 0x110a0acc50103e2) (w 0x145a0c4c5e70c3e 0xd43874191872a 0x142404083a0806b 0x236c00d41af8a16)) (q (w 0xd0433a42118762 0x1332109c41f0846 0x126215fc4e5066e 0x39c424830b07da) (w 0xb0e20f84230682 0xb66271883d0a85 0x56416184e510a9 0xecc075884882b3)))) (q (q (q (w 0xc2c161c41f084a 0xc8c0ac84770926 0xc4c24e831706be 0x140c29081690a9a) (w 0x20043de86ff0e12 0x12043ee87f50ffe 0x108c19c867482b3 0xec410888a1083e)) (q (w 0x1c4c1ad81590e22 0x10ec0168705006a 0x56621f86bd086e 0xd941af80370661) (w 0x6bc2418469006f 0x179c37085f90c0e 0x1c24290854d093e 0x20043de82790dfe))) (q (q (w 0x10dc21d87dd0ffe 0x8461d8883682d3 0x1c4c0ac81690e15 0xd4108871107ae) (w 0x566387802d0e0a 0xc9c0c4811b08c5 0x11a428484bf0a46 0xb9c189864f0e16)) (q (w 0x11dc4508395074e 0x135c27184ef0e1a 0xd6c37f8709044a 0x9e401a84590e26) (w 0x232432188010f7a 0x56438a87dd0fea 0x1c3c281802d0e0a 0x1c14108871082b3))))))) (q (q (q (q (q (q (w 0x8e405a88c282d3 0xd40ac81688313 0x237c1614159805a 0x1c2438587cf0646) (w 0x1a9420283d70dfe 0xecc42441698816 0x84e1a082130fc2 0xfc410980b50585)) (q (w 0x11a4386803705d2 0x1c242f385f902d2 0x1a9420484050dfe 0x1af421d87050816) (w 0x9e43ff81af087e 0x1b8430388010fba 0x1bfc384843b0a42 0x5a6202840907ae))) (q (q (w 0x11dc277864f05cd 0x42a112c2d90a86 0x8943874239813a 0x5a438a870b107a) (w 0xd4281871302b2 0x108a16dc02d0e0a 0xf3c0e2834104fe 0x150c2ba84cd099e)) (q (w 0x1c5438784e310ca 0xfc213fc48108ea 0x152c11c848705d2 0xe54212850901b6) (w 0x13bc25f88a10646 0x1c4c41e854309ae 0xb7638684690a06 0xc6e1a6834b097d)))) (q (q (q (w 0x15e41bc82dd0e09 0x190c400827910ea 0xb6c13f870f1192 0xd6c28181690e2a) (w 0x116c0168705006a 0x844388871302b2 0xd60168705006a 0x20f4112415991ae)) (q (w 0x151c171801a82d3 0x10a407886fa844b 0x23e424888490682 0x6fc32b81ae84ff) (w 0x18cc328860708d6 0x183a0dfc5e90dc2 0x197c3fa84610716 0xb9c32784670a12))) (q (q (w 0xe541d381bf0692 0x1bfc38484bb04fe 0x1c1420283fb0812 0xbea0dfc4810a42) (w 0x17cc30381af097a 0x159426c85b90dc2 0x1f7413c881f0ffe 0x6fc38688011192)) (q (w 0x102437f87090902 0x1c44290840507f6 0x21241818212837f 0x1a9413f83b3115a) (w 0x13341a083370816 0x14842b284d706b6 0x13641cb81ae8427 0x1594109870d08d2))))) (q (q (q (q (w 0x20044648279103e 0x14840df870b08ea 0x1c1437f87090e22 0x84420283fb0812) (w 0xb4382884d006a 0x1b4a01ac71302b2 0x142428581af0102 0x1234018854b02de)) (q (w 0xba442486f9090e 0xfbc1f58491016e 0xfec36886ff11f2 0x6be20586a5080a) (w 0x163419384dd097d 0xc42c985870bde 0x1be442481f702da 0xbd41f880b7016a))) (q (q (w 0x1494243848905d2 0xecc284850d0a96 0x1bfc38481af072a 0x1c1420284090da2) (w 0x1c2c234840b0d4a 0x21d413c864302d2 0xb6438688011192 0x1c4c0ac884d0e22)) (q (w 0xd438a802d0e0a 0xb4382884d0422 0xd8a016c70f02b2 0x11c26a40318646) (w 0xc7c24a4035884a 0xc2c1f840b78936 0x5a62e8810a82b3 0x21220d7c5db0589)))) (q (q (q (w 0xeea0dfc0b50166 0x1c1a109c4250122 0x9fe171802d0fe6 0x2ba16cc02d0d01) (w 0xb438382d904fe 0x2be09c8464805b 0x32a13fc7bf0e15 0x210216cc3870702)) (q (w 0xc8c21242db813a 0xbee277854285bb 0x2404883450849 0x1b9a193c8a10776) (w 0x218c160432d8536 0xb43874331869e 0x12c4171887e805b 0xd3e3e88460869b))) (q (q (w 0x1b9c1b3c1990ab9 0x15d4280853d0392 0xe5e2718865094e 0x238445381db10dd) (w 0x71417386e70962 0x14ec29e828b066e 0x21942ba84cd099e 0xe5c38743a189c6)) (q (w 0x232c0d84397805a 0x133c1a081c50236 0xf162718575099a 0x21821e5c02902fd) (w 0x108c21283950646 0x12541e5849287db 0x1046253870e8797 0x10a625982710ab1)))))) (q (q (q (q (q (w 0x21fa221c8250795 0x120e25388c7079e 0x20942ae823d0795 0x192c1c74485892a) (w 0x107c26285010332 0x120c17182e50a7e 0x1214463887f0aba 0x1c3c016835b094e)) (q (w 0xe7405483e68947 0x19d413e8702873b 0x107c21183230682 0x140c0824684fb) (w 0x151443584b3043a 0x98c2ad855d079e 0x27405886a50df2 0xbc41f083e707fa))) (q (q (w 0x6061ca870b0e06 0xb9a123c4e50999 0x60441e887f0962 0x11d415f870b04fa) (w 0x204c3fc84a30e1e 0x1c1c01688011156 0x11c0d841818e0a 0x128e256849284fb)) (q (w 0x1172254c4ad1161 0x11ba260c43707e6 0x9f226ec3950cf6 0x84c20f427d850a) (w 0x13ac42785748427 0xe861e283a0850b 0x13521e2c8110aad 0x9f6212828504fa)))) (q (q (q (w 0x15e42f083a10e1d 0xe5c23a802d0e0a 0x1bf20c0c1810e0e 0x66416286e703d2) (w 0x66612488e103b6 0x12541e583a7108d 0x209443f88bf0aba 0x108a1d0c4a7069a)) (q (w 0xce442483b301ce 0xe8438740e78586 0x1af2161c02d06b6 0x11dc16140e781ce) (w 0xb941e788a08587 0x161a1d0c87f0aae 0x1a2c46e807d00ba 0x46c00180e68a0b))) (q (q (w 0x149c37085050312 0x274284850d0692 0x20f41f8839505ce 0xbd4176870307d6) (w 0x127424382e905e2 0x1bfc384834d0742 0x1c54016835b0da2 0x200413c887508d2)) (q (w 0x1c4438382c30e16 0x604382870f0e1a 0x626253848481cf 0xb0e17887ff06bd) (w 0x109c06d80fb0b39 0x14241ca82c30646 0x12742ae85570a3e 0x3ee2cd82f1090e))))) (q (q (q (q (w 0xba42848883090d 0x2741f783f1072a 0x1c0c1f680db11ba 0x21d43ee802d01f6) (w 0x2324321880104f2 0x9bc16740fb88d2 0x1af435286fd0546 0x46c090812703e2)) (q (w 0x62438580fb0226 0x1c1c388870f005a 0x39c0c0870d08ee 0x9742ac40e78e0a) (w 0xa6c2ba40fb8a7a 0xa642b9418189d6 0xb6438741f18a7a 0x69a073c0e70587))) (q (q (w 0x9e428442cf8b82 0x49c30d43a19002 0x1c5437d82b10dfa 0x156a213c70701ce) (w 0xa9c2ba450584ba 0xe5c213452389d6 0x12cc1b38500872f 0x14f4373436789c6)) (q (w 0x14ae27188948a4f 0x1b9c37e82710fa9 0x1f5437e45478f8a 0x15ae29186bc8ac7) (w 0xe5c23a852b0e1d 0x39c206835b084e 0xb9406542d985b2 0xb6438740cb85c6)))) (q (q (q (w 0xa9415386e685b3 0x1676208802c872f 0x16c625f84d711b1 0x1c0c2d8886d0f99) (w 0x11a424382e905e2 0x21d4321859d0e16 0xca438888011192 0x1c1c07382d90e1a)) (q (w 0x16c22dcc49d084e 0x190c338870b08d2 0x1c443ee88c90ffe 0xb64386832908ee) (w 0x16e4213870701ce 0x1f743ff86708b77 0xb64386832908ee 0xa222dfc5b901ce))) (q (q (w 0x142c0fa86fb0bda 0x36c0d285570a3e 0x9e432184190986 0x1f7440088c90c3a) (w 0x16ec2df870b08d2 0x1c4401684270b72 0x39c16c870d0652 0xe5c2b940e78586)) (q (w 0x15aa0d2c4310d7a 0xe5c2bb42d98862 0x14162998504884f 0x23c11d82830411) (w 0x118a11dc51b042e 0x1a9437e83fd025e 0x25a097c26304be 0x189422e40978982)))))))) (q (q (q (q (q (q (w 0x23a43834283885e 0x177c18a835e8983 0x136429683c300fe 0x22ec38683290f9a) (w 0x155c28f856509ae 0x1f7433b87ff0c3a 0xd6c37f87090f92 0x10bc01680e70a06)) (q (w 0x13062ce84c10e0e 0x1c3423981910f99 0x1f1413485628323 0x6ac37d45638dce) (w 0xc8c230856309a6 0x6c07c8395082a 0x67c38784b10322 0x10bc01680e70ab6))) (q (q (w 0x18743e486250e0e 0x64638a84c10fba 0x6c1ca850f1165 0x1f341ca81788037) (w 0x1c3c258801b0e1a 0x64428f856509ae 0x10bc01680e706b6 0x1f2433b87030e0e)) (q (w 0x1c5426087dd0c3a 0x6c47381988323 0x39c0168533085e 0xf0c18a85de8333) (w 0x14b403f845d06be 0x1c3419487cd09b2 0x159426b870f0332 0x6442ab855d0a3e)))) (q (q (q (w 0x189433b87ff0c3a 0x1c243e487dd0bb6 0xb407385030dfe 0x6463838715085e) (w 0xfe41f983250bd1 0x18cc1ca83e1082a 0x140c25d82d70a2e 0x1ffc30842d788ce)) (q (w 0x12c400d44c18fba 0x147c2b284d70e1e 0x121c260870d05ae 0x185430e887505e2) (w 0x1f74400870b0cee 0x1c2424e859d0f92 0x10bc01680e70dfe 0x155c016401b8e0e))) (q (q (w 0x15740cc870e85af 0x159426b85db005a 0x19dc00d82d70a3e 0x1874383842f0f92) (w 0xf641af401b8fba 0x1c3419487cd0506 0x1f243ee87ff0036 0x1c540c88707085e)) (q (w 0x6c10887048037 0x23c415f419181ce 0x12c4385814905e2 0x1c3c0a4c49d094e) (w 0x39c00d8705005a 0x644381880110ea 0x1be405582308333 0xd242f786a504c6))))) (q (q (q (q (w 0xb9c1fc83f307fa 0xe541d683e107ce 0x1bfc384855b0a2e 0x1c14383802d0da2) (w 0xa0e17880e70036 0x147c2b284bd06bd 0x11cc17884870506 0x1c3c25384b10e16)) (q (w 0xb424e81990e1a 0x1ffc3e486770e2a 0x200443a87dd0c2a 0x9fa0ccc1910e06) (w 0x1bf213fc2e905e2 0xff4352826f024e 0x6642ae845d08c2 0x1f2431281910e06))) (q (q (w 0x19b20c8c707005a 0x14c41738365070a 0x52423982f10506 0x129c385880110ea) (w 0x1ffc30a82110e06 0x39c00d87050fba 0x526016870f0962 0x41c2fc83f90bcd)) (q (w 0x1c2425d827f006e 0x228201bc5030dfe 0xf2c287841f06a2 0xbc42a3870b02c6) (w 0x1b4437f809708c6 0x14cc382850306b6 0x2ac0fd4097825e 0x16540c38233046e)))) (q (q (q (w 0x6dc16282c1051e 0x9c413786e70dfa 0x116c2f786a50b96 0x1be404b83f907fa) (w 0x1b4437f8709025e 0x1f2431285db0a06 0x155c29988010b2e 0x52401b855d0492)) (q (w 0x10dc21d82110e06 0x1f743ff86150e2a 0x6c01687050322 0x15c200dc0e70e0e) (w 0x87c196403789e2 0x15cc0e78600812f 0x14bc0cf855b03fe 0x6e01680e70036))) (q (q (w 0x6a016c6530a2d 0x1140d8401b8586 0x2ae1828492808b 0x84a073c0550219) (w 0x14fc2ad41078666 0x7a43e286e7025f 0x7842d985c48293 0x66629d88848323)) (q (w 0x6620f0c63505cd 0x1841b6419985c6 0xa0e1e782e684ff 0x19603280611091) (w 0x1424286820f08fd 0xb5e29d82e68587 0xb0a196c4eb0ae1 0x17a4332863308d6)))))) (q (q (q (q (q (w 0xf3c3ec42df85be 0x157413184428693 0x18e417344118822 0x41e172810688b7) (w 0x121425684a708b6 0x173c173446b88ee 0xf8400e82f8890b 0x13a42a142f987c6)) (q (w 0xbf444444bd85ce 0x19442842fd85c6 0xc142d288890756 0xfc40df86a48757) (w 0xcd412341bf8816 0xf8407387de848f 0x1f64212839501b6 0xc46743358676))) (q (q (w 0x102c0df83f10d4a 0x14b629085688983 0x1b9a2a3c66f08bd 0x12222b1c2a1053e) (w 0x4322b4c4a102da 0x2c4087456b81b6 0x16ce15185728b3b 0x145a276c2e909d9)) (q (w 0xdc442d45b98a62 0x16fe03e85868b77 0xd3c092837f0d29 0x1c3c383801b0e02) (w 0x17162e381f88b83 0x13022e5c4a70155 0xc14055849b0956 0x1746184836c8983)))) (q (q (q (w 0x18941bc88190669 0x1c0438384630c5e 0x139c0d843358036 0x231c23a84cd09aa) (w 0xd243818335109a 0xb9c07680eb074e 0xcec1b88377084a 0x1c1421f86bd0fb2)) (q (w 0x1c0438385c1085e 0x1f4c38345df8036 0x172c26087128be7 0x1c0c41e85ba8983) (w 0x1c1c2e0842f0e0a 0x17e638a801b0e02 0x1a2c46e80330b7d 0xf641ee82f70a1a))) (q (q (w 0x200432c88750316 0x62438584691192 0xfe437085e90c7e 0xf5c2f983fb109a) (w 0x177c38684770bf2 0x1b4437f87090e1e 0x1c1c2e0843b086e 0x1c3a17bc7150e22)) (q (w 0x108c19983ad10b6 0x16fe00d8701084a 0xbdc2df80ed0df5 0x10bc21f87050d7a) (w 0xbde2e087070e2a 0x1692270c4e10fd1 0x16fe18283f1011a 0x14042efc1930931))))) (q (q (q (q (w 0x138c2ba83970956 0x25409981008bf3 0x138408686a50bda 0xcfc0d8409580aa) (w 0xb6434984cd099e 0xcfc0df44e189c6 0xeac31a836d0e26 0x1c1c18288890bf2)) (q (w 0xeae270870e837f 0x1af40df85ed88ea 0x170438387050862 0x156a0dfc01b0e02) (w 0x65c012817f0482 0x22241f883cf0fb6 0x230424d84930982 0x16c2120c3050b4a))) (q (q (w 0x1c141f882390826 0x226211cc70d08d2 0x62c2a58509081e 0xc642f4863f0ca2) (w 0x21d411c82e9090e 0x20042cd86430cb2 0x1c2c23487dd1192 0x6fc38684770482)) (q (w 0x1bfc38487030be6 0xbdc2b0801b0e02 0x1c14388842b085a 0x15320c5c7070b82) (w 0x69440c851f0cd6 0x178c24e819705f2 0x1314370849b0926 0x1c2425e85430626)))) (q (q (w 0xe64215842d0dfe 0x6fe38984810e22 0x1f6c262844f07e9 0x1bfc38481bf05c6) (w 0xe6438385c1085a 0x12ec38287110316 0x6fe38982f70036 0xb64349804509a5)) (q (w 0x11427481e0808b 0x782022c70706da 0xb7c189804506a2 0x158437f87090a92) (w 0x1704215842d05ee 0x6c38084bb0e0e 0x458902 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(13,95666102321231),(22,9003105606939157643476),(24,1504313882280845326),(26,1058470171944501387),(27,1139544862318100653),(34,33800002125958157953851806121418441203202036219936),(50,932340790176391311),(59,1139544311555596466),(66,1094498418201002158),(74,3189350958059096726924291669973611670542180384),(75,9334903784443359903912),(85,1044962122311327951),(87,15101075613),(91,127008761258150),(98,133605763907758),(101,123709353738368),(114,86322065752154),(115,1288108114817843226),(116,1134987379708313724),(119,120410617634963),(124,1094505017351143598),(125,1139547610493149365),(126,8707921672962785788108),(130,9335137999114055860430),(131,1089991520709894349),(151,136903493353653),(164,75264524561027029511028904),(168,91819019944070),(169,94018043199622),(170,98416089710726),(171,124804368777350),(172,127008022642823),(173,14905419600110310195234),(174,92918531571846),(175,95117554827398),(176,99515601338502),(180,38689205319407377899012118),(184,901329760961706433388141428779),(188,1035946125889749192),(190,1012672734756945604285477224482),(191,819750800968704134),(192,139103993028781),(193,1035927981128999046),(194,1035927981531652230),(196,1121528813870399662),(197,599230686903586585132539756576),(200,30225064172449968842620944),(204,1139547611030405333),(206,900821639964467334),(207,16712106153),(210,76473560885451966210875483),(211,163830185680906),(215,15200693613226860347424),(216,837765199746654346),(217,1053944579064430763),(218,1053944578930204810),(223,185597739790402686483051553035900575071278465108607008),(224,133056142303399),(232,932356186828890247),(248,139104932552885),(252,1378131176279400466),(253,1378164161628233746),(255,139104933011692),(257,136904768413865),(260,837769598330101906),(264,133605361377454),(265,1089991520709935306),(269,2941263),(274,76171477315286115515252910),(280,8296332500252447499213750187253778),(285,1099011913835552923),(287,4722789871818260496410),(291,1085496717980852429),(314,1116998273120780461),(315,1116998273120780440),(316,3449203),(318,9335110971468977619118),(319,932356186828841099),(321,134704336044232),(322,139103993151661),(323,139104530301141),(351,1085496717980950733),(353,921139219441970303187357958226),(359,213857964744714),(361,2028466290842674116885172300431366),(363,1139547611365736648),(364,76473228844061388218015835),(365,14429085719),(366,14698102859),(379,9298167915132247326752),(380,6937391252185562137352696987500616),(381,9335169527061702934733),(382,1089990971021189321),(392,8486466158039661658246),(397,1630361895557636173),(403,73148646149317541506957516),(406,1139544861915447469),(408,6490997509518503701202938517454880),(410,4766920920190851067341792355213344),(420,1103511116020621519),(422,1135044011537342665),(423,576514084926357536),(435,1139547611097555113),(441,14228775057),(444,3547423),(459,1139514621251879069),(462,12618090912057366462483),(464,4722888963654916227154),(465,12470512451469814947858),(466,12470512453668838203410),(469,626468692609165440666575806555),(482,13651712138403350593618),(485,8560329705972183711912),(486,38690238458685344117882936),(495,3547447),(502,916185046192895401651203825762),(511,139102516830396),(520,1121523315976290457),(531,9335151509360161915037),(532,1121530463808463001),(537,4722789852024635015190),(545,9187523510829667762350),(547,563003285842886688),(557,9335174029561348849864),(565,5132066197012082939999040287924398),(566,130307832815788),(567,1288077325875019802),(569,15705358563),(570,16242229475),(571,16242262243),(575,13724936103172250435636),(577,9298280542513911357651),(578,1139547610761756872),(584,14430126215),(593,1121523315976511686),(594,1621361843598065704),(596,1121523315976626377),(603,9150670557827942449320),(606,9335169527061300281544),(616,8670987641972487217325),(622,10552523946314583957536),(623,1783485382936592428),(624,5132046387855538933572723572187227),(630,7342380653771657764946),(634,1139544862251368652),(642,136905506611381),(648,1121529914053157077),(657,139103992914077),(659,9335174032306101125288),(661,9335137998015014060238),(662,114852675792889122835365948),(668,15906537672),(675,113945981302062516437450784),(689,1139516821281816744),(692,13208413748962376736809),(693,1288114711887609870),(700,28992077918),(707,14351864145614343323654),(708,1116976274834137143),(709,14647012050793696149510),(710,14315123789751604543522),(711,282280554021248159845097685010),(712,14942159955973048975366),(713,15089733908562725388294),(714,15089887040847405711394),(715,3449143),(716,3481959),(717,3514655),(718,10551960996359283408910),(719,2596457946921700691196017059119164),(720,3547417),(722,127008023134415),(723,3383583),(727,963869287847886934),(728,7342858726774004293762242904285258),(729,139104597057693),(730,14647165183078376472610),(731,14794739135668052885538),(732,1121529913046376658),(733,16174973135),(734,120406859243667),(735,127008023109779),(736,1008901982633312348),(738,1801469541252227090),(741,9187564043226314367183),(742,1396163716999209010),(743,139104932954325),(744,1040445326933213319),(746,810746350761476242),(748,1035908187906162790),(750,3088705),(751,1044962120431968425),(752,3547457),(753,3187015),(754,2028466291749516060052333485178886),(755,14647165200672710262850),(756,14942313105852063088706),(757,131951194357894),(758,5132048863735765078285863046848603),(759,15052993570294320398402),(760,702641815480746012),(761,8264925041732094722080),(762,2068998919981883390543564107759622),(763,1116972981198831736),(765,106114549735447),(769,259998239548003133278107533346),(774,9335146994218279608473),(778,3514711),(780,139104664518837),(781,68725987041312),(782,3514715),(785,1053922586415644778),(787,15101190318),(789,4722789856972504432672),(790,10551960991959693344785),(792,470969905499487010437540806338517494087686),(794,1139547610694721710),(795,136905574064321),(801,3416427),(802,35063092006408789468790858),(803,3481963),(807,1085494518957662409),(810,355822855616938001),(812,3416435),(813,596755107432796934844027502618),(820,20106703344301110340738612848971055138),(826,968389380283785354),(828,837771247731761298),(830,193520556769345),(831,11326598117525976858630),(833,4722803380414159470614),(834,7600842223188552368142),(835,2596448045819238029366478682644505),(836,10551947485560401297437),(837,576512431497592846),(838,133605831123122),(861,28412671679812289194835982),(873,12507189738243388162054),(875,819735405792378934),(877,102264380407942),(878,864771402066083904),(879,927821796849270862),(880,14315123807345938333762),(881,981864992377716826),(882,1008886590141939808),(883,98967724851368),(885,10551947485558857768985),(889,14698102867),(891,133605361377485),(945,14362984543),(955,1117010363989803073),(967,9298167939323382202461),(984,133605361377478),(985,196819561537603),(986,196819561537571),(987,113813011112078),(988,2629919),(989,4722789856972772868128),(990,3449209),(991,1094503917638443206),(992,316949224343182218854134120480),(993,1585337444088872992),(994,1121502422503899308),(995,4722789856972772933664),(996,27717009502),(997,316949224343213723158590046230),(1001,576514084926324768),(1003,1914086473058533414),(1004,129207314825423),(1005,9150666051479267770566),(1006,28723642462),(1008,118210788794503),(1009,123154966519841),(1010,76171182140359338062610634),(1011,14430052502),(1013,1085493968262193286),(1014,76171182131347190535807180),(1016,1139543212648317130),(1017,16175079636),(1018,3514721),(1019,2892097),(1020,3481935),(1021,14430027799),(1022,1008911879848861720),(1023,3514703),(1024,28186771550),(1025,3383643),(1026,2892123),(1027,123158188736641),(1028,1135030260057505857),(1029,1008926176184377434),(1030,120410416455834),(1031,15101231311),(1033,3449175),(1034,2810143),(1035,28413003779752411122581526),(1036,3383639),(1037,37388452317356061097898671916003745809),(1038,2892119),(1040,139104933011640),(1041,120410952876179),(1042,136904701657257),(1043,1139547611231699122),(1044,1094504467595583658),(1046,3416411),(1047,136352327803005),(1048,1139547611097473208),(1049,139104933011688),(1050,2744607),(1052,136354475802753),(1053,76473450479738995181469900),(1054,120410953392302),(1055,120410818854998),(1057,16711614581),(1058,120410617798795),(1060,95667310641286),(1061,1008926173768187931),(1062,1117010367009792089),(1064,131956429463696),(1065,3383667),(1066,986406530055766216),(1067,2028404384168011861222355525255174),(1068,864791195691196473),(1070,1058466322848465038),(1071,1139543212648317098),(1074,139104597450987),(1075,15033811039),(1076,16980476085),(1077,1103514963975757970),(1079,96721149902591346377883680),(1080,139104932765884),(1081,9150449786876590481433),(1082,3449191),(1083,1040449725315760270),(1084,8855301946026721869968),(1085,14228750535),(1086,118211728728214),(1087,1135044011537268948),(1088,118211594543307),(1090,1121530463741853896),(1091,16980475965),(1092,1089990971021230278),(1095,138551351058529),(1096,133605361377430),(1097,133605361361050),(1098,1062978719844090062),(1099,563003285842837578),(1101,15503794342),(1102,1099011915513651410),(1103,139104597024941),(1104,1053962723422486732),(1105,1080987619922919581),(1107,1085497268139204777),(1108,12655042948649678733344),(1109,28455207006),(1111,13355960682703672369226),(1114,1067482315981070457),(1115,1099011914909294775),(1116,70126220951341723301773511),(1118,13892960352),(1119,8560329705974331457736),(1122,1040455772629418119),(1123,136905574195431),(1124,27918336094),(1126,127008023060630),(1128,1094504467595583690),(1129,25569525854),(1130,4722929496601989464156),(1134,576512431497625622),(1136,132506990485680),(1137,15101075609),(1138,136905574195437)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x154032856b0129 0x1b842f182f880cb 0x1940df836c812b 0x10c435e84bd10a2) (w 0x25418982f70e02 0x10b421584811032 0x1c2437f801b0b82 0xde43128853008a)) (q (w 0x1c140c583990c5e 0x11638384630e22 0x19614582a310dd 0x62c1cc84ed0089) (w 0x192022c7050e22 0x198428085e103b6 0x147c1cb85090956 0x138c43284670aea))) (q (q (w 0x10c435e804509c2 0x62c1cc87070b82 0x6c38087050e22 0x6c38085ed05ee) (w 0x1c1438385c105ee 0xba445483e0808b 0xbea032c4a70926 0x13ec21341bf85ca)) (q (w 0x216424d849302ee 0x154c2a6851f0bf6 0xf8404a82e9062e 0x18a440c87bd07c6) (w 0x1bfc38484630c4a 0x1c3c03287130902 0x10ac21682f70036 0x1c1c2e084310d7a)))) (q (q (q (w 0x1c14388818b0732 0x164a032c04508ee 0x1e42f785b1065e 0xf84286801d05de) (w 0x1854321865907c6 0x1c2c23487dd1192 0x1c24022870d00ca 0x10b417b86d10dfe)) (q (w 0xe6438385c10856 0x7638287110316 0x11625782710ab9 0x19616c85270349) (w 0x11403284770821 0x1c02032c7070b82 0x1c1c17b801b0756 0x196416140798b82))) (q (q (w 0x1e438684691192 0x199c032870b08ea 0xfe41fe85e90d4a 0xe6400e83fb109a) (w 0x10b4215818b07ae 0x1c1c37f87090e0a 0x1c4417b85610b82 0x21240108158803b)) (q (w 0xecc212836d0086 0x1c0418287d90676 0x10c1b640658036 0x94199880d1092) (w 0x20f42df83f105ce 0x11dc055849b0642 0x1c0400e830500ca 0x18d442640658036))))) (q (q (q (q (w 0x1c1c19d83350426 0xbdc00e801b0e02 0x128a03cc0650e06 0x36c073409585fe) (w 0x17cc235884c8157 0xbdc383806500f2 0x19600d8701003a 0x6c380833b04f9)) (q (w 0x19423a82f7003a 0x39e422867480f3 0x147c18e85390add 0xe5420e850906da) (w 0x2372073c83d01ce 0x17a433382c307b6 0x39c38183fb07f2 0x158438386ff0e12))) (q (q (w 0x36c18d85f30792 0x11a432183ed0156 0x1704464865905ee 0x1e438687dd0b36) (w 0x7438880650e16 0x69200ec01b0e02 0x1c3a032c52f033e 0x102c352860d0b76)) (q (w 0x1c040328713109a 0x1af400e82f70036 0x1c1c2e087050862 0x84400e40658be6) (w 0x73c154406580ca 0xe5c134826f012e 0x67c2ad86a50ae6 0x21341fe852f03fe)))) (q (q (q (w 0x7403285f30e06 0x1c3a00ec70705ee 0x1c04092869506fe 0x76383801d0036) (w 0xd32032c39907c5 0x28c08740798a06 0x32c40740978226 0x6e00e801b0e02)) (q (w 0x15d42b984ef05ad 0x7625884b30ac6 0x2ae2ba88a70ac5 0x158c373853d0ae1) (w 0x39e28088a703d2 0x39c27887c50ab9 0x39e2c286fd003a 0x1c5438785810e26))) (q (q (w 0x18c20bbc7070afa 0x16a417a82ed105a 0x10d406e862d0caa 0x1c2408981390d7a) (w 0x6c2bf86fd0da2 0x129c38584650317 0x1fcc1e087010e0a 0xe3434a857b0e26)) (q (w 0xe1c1c080850e22 0x6c38a870f02ee 0x1c2c23b8442834b 0x1194280818b09ce) (w 0x9b43e2825f0292 0x15fc37e870f0aba 0x6c2bd87130782 0x21434a81a50e22)))))) (q (q (q (q (q (w 0x1fcc1c0838d070e 0x1c0438287150e1e 0x1572042c01b02ee 0x14dc2b841498596) (w 0x14ec27d856e8317 0x1fcc29d85570fe6 0x158c2558474834b 0x22d42ba80fd0156)) (q (w 0x37432d83290e1a 0x160c37e81390d7a 0x119408981a50e26 0x1c3c1c08387018a) (w 0x5dc3808705010a 0x9b42b140858036 0x14ec00e85730abe 0x1c541b8837705ce))) (q (q (w 0x1bf4389801d8e1e 0x6c2c285810afa 0x189c04240ab810a 0x1a12042c0ab0e0e) (w 0x2ae38080a305e2 0x2ac38584a70291 0x1a9402d883d0e06 0x1a542328113027e)) (q (w 0x1c3c37e87f3071a 0x1c542be857f0e0e 0x2ae38080850036 0x1c1c00d870f01ce) (w 0x3140d2870e818b 0x1fe401840ab8156 0x25c1ca85ad083e 0x16c09f86a51036)))) (q (q (q (w 0x160c37e808508ca 0x1c3c1c686950e02 0x2ac38985810e0e 0x1c3c3f9883f0036) (w 0x2ac38985810e0e 0x1bf2018c0850036 0x22f42c2857d003a 0x1c4c2c088bc803b)) (q (w 0x6e00d8031003a 0x1f6a00ec35500a1 0x2340a8403188e2 0x96c3964085804a) (w 0x2ae23884d4812f 0x31612b828f0581 0x39e06f80e10b21 0x1c006800b0dad))) (q (q (w 0x4fe034836c8273 0x7020a4c81d0cf9 0x24420f41778a06 0xa942b941c1884a) (w 0x8460ba849483c3 0x1f7211cc351068d 0x11c43f242418b0a 0x734028425791a2)) (q (w 0x43213ec0ff0202 0x219a161c0dd08a2 0xe9c20f42cb8572 0x60c0ec42d785ce) (w 0xb6615481630392 0xb7e1f5808507e1 0xbb60b181e3096d 0xb2e22582cb0e75))))) (q (q (q (q (w 0x552177c351071d 0x87410441558116 0xbe628e851705ef 0x147217dc3b10a39) (w 0xc4e1d88517043a 0xec418982090a39 0x126c0cb817e8627 0xc1424d43198926)) (q (w 0xc0618082e68667 0x142219ac3050631 0xc141f8435588d2 0x87c1668272872f) (w 0x108a166c55b033e 0x129c24a43ab87fe 0x13ac14d85708767 0x67c33c82170baa))) (q (q (w 0x146428b80930ab6 0xd4c26a43c98a5e 0x49434d4353899e 0x139c26743db8ea2) (w 0x133c15c80f887c3 0x85c2ea86790356 0x145c049819f0ab6 0x3e62ab83210a32)) (q (w 0x69e0d385910b85 0x3400580070db5 0x2c00686dc8357 0xd5c27b4217800e) (w 0x151c2a843f58a02 0x103e238849a87ff 0x133a208c4710929 0x1502209c1a909d6)))) (q (q (q (w 0x10c436744278aea 0x102c3584435885e 0x10c436044438f02 0x138c280444f8e76) (w 0x1b1c21f878288d7 0x11a43934435886a 0x1cc1ac80528947 0xcac19285e480a7)) (q (w 0xcae21a878e80e7 0x10d61f784910179 0x12f61c1838905cd 0x2192260c2e5071d) (w 0x1402270c4e30c32 0x12407944ed894e 0x15c227bc41f0846 0x155a14cc53d0532))) (q (q (w 0xa740a145278a7a 0x157c2b982710a6f 0x14f410f85728a83 0x151e29e856e8a87) (w 0x121a1c5c38b05cd 0x14187421b8436 0x3e2187c3bd1112 0x12522a5c471116e)) (q (w 0x100c343455f895e 0x14640fe80f88ac7 0xab40b382ae83fb 0x223c4048750855b) (w 0x11a43eb88aa855f 0x1d1c20186a88ad7 0x170619084b88b63 0x1aca12fc25f0ab9))))))) (q (q (q (q (q (q (w 0x1e32201c3fb0806 0xff620186b707fa 0x100e17182e50721 0xc7e1f5831f02f1) (w 0x145c045824305ed 0x90e34683a907de 0x11b217bc2b50df1 0x10400e446d8396)) (q (w 0x170e15982f6803b 0x17521edc7e307b5 0x15ec29645d5801a 0x19622680648a5b) (w 0xe722f1c4570c59 0x454375439d88aa 0x3162bd80c4822b 0x9022cec4550b39))) (q (q (w 0x52c0d342418896 0xf362bd83cc834f 0x3022f2c47b0cd1 0x4ec05fc0bf000a) (w 0x1efc23888b88183 0x17b623484888277 0x6d22f9c33b0849 0x17e6264804b038e)) (q (w 0x12e22fdc04b0621 0x6c205bc495016e 0x125626784cd0096 0x1806267835309f1) (w 0x1c005800d0bed 0x181e19484c28bef 0x1422305c0890179 0x109c01b460d8732)))) (q (q (q (w 0x340ab460f89e2 0x542308c0070016 0xf3c2a24619801a 0x175e2db85d68a8b) (w 0x12422e8c06b0ba1 0x3b421246218762 0x109e213857081db 0x133a2b8c3210ab9)) (q (w 0x14b2313c6010396 0x15ca296c57b11a6 0x1c311462d913e 0x54a311c00d0016) (w 0x1402318c00d000e 0x15722acc5590ada 0x13bc2ba456d8966 0x156c29d82e70c67))) (q (q (w 0xf2a31ac55d0962 0xad43734639894e 0x18d414f82a10c7b 0x7b42598558853f) (w 0x18f20f6c635053e 0x7b4136826709e2 0x9b4133863c853f 0x155401b426783da)) (q (w 0xa840f481ed0a02 0x1aba01bc29f04ce 0x1b920f4c0b10142 0x7b6005800d000e) (w 0x1c7a133c0dd0d81 0x7a60f486a70146 0x9b608e81210d39 0x2c00680070bb1))))) (q (q (q (q (w 0x15661d88422853f 0x8da2ecc4570d75 0x2d40a946358162 0x14f441c40b38166) (w 0xca43cb463d855e 0x18fe1b2836305e2 0x822324c5830f4d 0x944315464b8012)) (q (w 0x194617883648c57 0x5f22f4c4370bd1 0x10dc2f7417d851e 0x102423144378876) (w 0x17a621d85e888c7 0x702329c17b1189 0xf0c1d146578676 0x157e0ba855e8747))) (q (q (w 0x16d426f465b88e2 0x16d6134855a89bf 0xfd627681c707e9 0x197e22581270f8d) (w 0x1572331c11308c9 0x1a341dc4667894e 0x14443f946698a3a 0x19be05685868cdb)) (q (w 0x15d2338c4ab08d5 0x4d4232467389e2 0x19ee297819e8ceb 0x11fa340c14308c9) (w 0x9c42b643c7878e 0x86410e857288ff 0x1a1628f88648adb 0x1292343c52f0ae5)))) (q (q (q (w 0xc5e244848d062e 0x16ea244c0a70cdd 0xf1c286448d8a76 0x11c41e443c78a16) (w 0x82604982088793 0x134a252c5350ae5 0xe2a0e1c1c30396 0xafc24241cb870a)) (q (w 0x121609e84648717 0x7ea337c2510d7d 0x10bc3c041fb8cfe 0x168c071467f8f5e) (w 0xb541f340e38b16 0x1f40fd42d185a2 0x77c16241fb829a 0x175c14b42d5849a))) (q (q (w 0x17402f80e2852f 0x144c28a80f88b17 0x73c0e484ec8a27 0x12be25784988a2b) (w 0x1a9a2d1c05b0d15 0x1aaa04bc589012e 0x18c22c4c58910e6 0x14f42da45d78016)) (q (w 0x20c1e9809a8b6b 0x1b2c06e877e8107 0x10f421c85ee8137 0x1dc42c2874c8873) (w 0x1dbc0588720887b 0x1a4e2cd82c28c63 0x10da34ac42d069d 0x8742ea443782fa)))))) (q (q (q (q (q (w 0x4b40988690843b 0x9441fd85528263 0x19bc36645538b0a 0x4e412885f68cdf) (w 0x1c00685f08273 0xa940d545f78016 0x342f542a5854e 0x3fa357c00b000e)) (q (w 0x19e20e6c2ab039a 0x24e28b85190126 0x1b0a28cc11b0d85 0xa8430746b18862) (w 0x175400686688d77 0x49c09086aa8cd3 0x2c00386e28d7b 0x102c3a3400d801a))) (q (q (w 0x484347440b8d52 0x175441346c7824a 0x1aee0b386ba8bab 0x40a24ac4e30929) (w 0xcfc13f404f809e 0x2c003861884ff 0xcb6150832c8c33 0x1ce2227c44f0e71)) (q (w 0x1352367c6c101ba 0x89c04146d182a6 0x89e14e82a48107 0x1aea152c4530ca1) (w 0x11242314037806e 0x114e0b3860e8893 0x1f02231c47d09bd 0x112c0b4447d8b02)))) (q (q (q (w 0x112e226863e82d3 0x1122226c5850cbd 0x14d427a44498b02 0x183e2c1862a89bf) (w 0x1302315c2a70ce5 0x71c2eb44c185c6 0x18fe3fc82a4838f 0x1d7a328c5b10e6d)) (q (w 0xfec39d42d185a2 0x42e2465f8e6e 0x1aee17487fa8b8b 0xb9a373c3b1083d) (w 0xfec3c446eb919a 0x1d1a377c7a70eea 0x10c43c0465f8cbe 0x18060a986008863))) (q (q (w 0x6a05cc0b91045 0xea428d46f98576 0x1ac6358874e8a37 0x1d2a28cc1270a31) (w 0x49c36e46fb824e 0x5340a7850c8dff 0x217c0e28452829b 0x176c1984495892a)) (q (w 0x10fc36143318f92 0x87c15447038eba 0x23c048851c8e0b 0x1b0c095869a811f) (w 0xaa42b9412b8262 0x115c3b241318c5a 0x47c356470788a2 0x1c2622b87688d5b))))) (q (q (q (q (w 0x107a22bc4570dbd 0x11443bf46df8682 0x146e29a851a88a3 0x1472385c3a907dd) (w 0x1dd2102c205076a 0x3c4212445588aa 0x1c3e440841e8e1b 0x13a389c3a7101d)) (q (w 0x26400580eb054e 0x97c07d82030286 0xce420f404f8012 0x3ee1d381788133) (w 0x1c32068c3d101a1 0x55c199425f8672 0xc1618285bf05be 0x228204cc0991141))) (q (q (w 0x9424d43398dbe 0x115a0acc1590616 0xfbc21183390112 0xe043f983a70922) (w 0xc2e38487630596 0xc2c16587130e1e 0x115c1bd845488af 0x1142185c30b0596)) (q (w 0xc2c38382cb06f6 0xb941d688a08597 0x55c0af86008617 0xc0618087b088a3) (w 0x144422ac3a902f1 0x14fc139855c88af 0x14fe4638825094e 0x16fe29782cd0d0d)))) (q (q (q (w 0x1c62300c3570999 0x16c34845898b12 0x48c08c86908dbf 0x1b1c13686b28d23) (w 0x1b1e37d876684db 0x72a37cc2cb0df1 0xad400d46fb8a22 0x12cc10147078596)) (q (w 0x94c0b682368e13 0x1c362bf875684a7 0x1c3e2ab848f0a2d 0x1daa00dc2cb0035) (w 0x1d3a38fc74b0b06 0x1d5a390c7810b06 0xc0c3f046498c92 0x1d4408c86c88607))) (q (q (w 0x22c28e45198a32 0x1d5a3afc3ef05f2 0x160c3ae47638b0a 0x1d3a3aec82f0f5e) (w 0x1c523b2c7830afe 0x6aa38ac7490572 0x6a0f5c1eb03de 0x5d425741ef8572)) (q (w 0x12be38687a882eb 0x1c02386c05b0d31 0x49c39147018572 0x8fe165823e8ed7) (w 0x17523b7c4e30ae9 0x5ac0ec45d58c22 0x43c11b81db00aa 0x17841bc83df058a)))))))) (q (q (q (q (q (q (q (w 0xb2c1ff47718596 0x42e165810a87ff 0x117a087c2cb021d 0xb2c086445f8596) (w 0x4461658110821b 0x105a20cc2cb0831 0xb2c20a44178596 0x11861658460882b)) (q (w 0xf9222ec2cb08b9 0xb2c1f343e58596 0xf8e16583e287cf 0xd8a20dc2cb0835) (w 0xb2c1b243638596 0xd86165836086cb 0x1a2a1afc2cb06bd 0xb2c2cf468b8596))) (q (q (w 0xf3616583cc8b3f 0x1f22219c2cb0865 0xb2c2bc47838596 0x1e3e16588008af3) (w 0x1f723cbc2cb1191 0xb2c45547af8596 0x158e16585628f63 0x2372118c2cb0461)) (q (w 0xb2c3e947c18596 0x15ae165856a8f8b 0x11f21d0c2cb0741 0xb2c1a7447d8596) (w 0x1f1e16588d4869f 0x183a296c2cb0a59 0xb2c3dd460f8596 0x1a5616586948f77)))) (q (q (q (w 0xb422d1c2cb0b45 0xb2c40b42d18596 0xb2e16583308f93 0x15ba198c6930f5d) (w 0x1f3629d869391ca 0x15fc3ac82b50e21 0xf923d6c1a50f5a 0x15fc3a647cf8c2a)) (q (w 0x15fc38c47798ef2 0x15fc35c47d18e5e 0x15fc3a946b98d56 0x14cc334479d8f3a) (w 0x86c1b0402d805a 0x15fc3a5421b85e2 0x98c35c46698eda 0x1db605880a30fa2))) (q (q (w 0x18de3f985310c6d 0xde408786890dbd 0xf541ca83e70c2e 0x33e0898143019e) (w 0x1ecc02e805f03f5 0x1664087810b0b9a 0x185c309837907be 0x8841ea839507ce)) (q (w 0x33c09a82730416 0x44c17882490fa2 0x82e386810e819f 0x100423c801705a5) (w 0x122c152835f0736 0xf9c1f287b5090e 0x16b440988750ff2 0xadc35c820b0b56))))) (q (q (q (q (w 0xf043b680cf04c6 0x155c24e855b033e 0x119408982f10a62 0x19a4288879d071a) (w 0x23940ff86370ef2 0xb8c1bd84570a62 0x108a067c7ad0fe6 0x33c3b283ad0476)) (q (w 0x14c447281ff0ab6 0x33e3d686370fe6 0x1e8a110c1e30035 0x20541f3423b8afe) (w 0xf062bf86a284c7 0x3f21eac0db0ca9 0x105a200c38109f6 0x42a22bc5a9105a))) (q (q (w 0x16c087426784ce 0x122e0ec801a88f3 0xd922bfc37908f1 0x13407f45998d76) (w 0x184e1118272809b 0x15742ad84b10505 0x185e21684608507 0x231a31bc83506c9)) (q (w 0x139c27646898a76 0x31c03a810a89cf 0x1fd422e4075813e 0x27e2c083fb0f5e) (w 0x11762d585970c69 0xdb208ec11d0d55 0x7c42d742398472 0xa143cf45af8e6e)))) (q (q (q (w 0x1a8e20d83230652 0x1ae6157837b095d 0x43211dc23b0ea9 0x42a35dc60506f2) (w 0xe643b2842301b6 0x12bc06783e7072a 0xabc23281130eba 0x17fc409860506f2)) (q (w 0x2c437c87d08dbf 0x1a6a36fc7790dbe 0x1b7c1b243c18782 0x1f421b2c6b90cd2) (w 0x5ac11e847908ba 0x199c24c82490eda 0x44c3bc875d094e 0x16c1b282e908ca))) (q (q (w 0xabc257838d0782 0xbc43ce86b90cd2 0x19a43bc805b06ca 0x12bc1c683c10d72) (w 0xbd40d3423d855e 0x1ecc01c81b900fa 0x181c25f850d090e 0x190c32c88750836)) (q (w 0x11a42fe85ff105a 0x16c1b142f58652 0xe341e0832905ea 0x1d941ca879d0cd2) (w 0xf3c2ab849d074e 0x33c281834d02f2 0xabc25787f306f6 0x8ea17ac75d047a)))))) (q (q (q (q (q (w 0xf3c47282f501fa 0xd3423a8179074e 0x1d7411e80cf0a06 0x12bc3f9837b0702) (w 0x18dc23c423b855e 0x27417482f580b6 0x8ec24183ef07d6 0x8f406785030226)) (q (w 0x19a41c683c10eba 0x119415784af06f6 0x16140f6423b855e 0xdec41c41ed842e) (w 0x8f63b18788842f 0x1cc2157c4f10add 0x1e6a1a6c7470b06 0xd963d087ab115e))) (q (q (w 0xf063ac85830f55 0x175a10bc2170c91 0x156c10f819f038a 0xc03485fa88bb) (w 0x1d4a0d9c1b3036a 0x1d520dac7850b0a 0x8ea257c7870b0a 0xddc1b882e70b9e)) (q (w 0xb9c29d88e5042e 0x8ec10b837706e2 0x1c8c2c2871886e3 0x17ee27586ae8b9f) (w 0x13d42b7819f0b6a 0x85c0a1823b0a76 0xdd41b782e708ca 0x21c22ffc371047a)))) (q (q (q (w 0x8f409a853b059a 0x148c22d42cd8476 0x156c166825d0d5e 0x85c29d85ff033e) (w 0xdbc173823b08ca 0x85e1b8823d06ea 0xe643d2889d09bd 0x1aba166c23b072a)) (q (w 0x8ec1428573043e 0x1e2c2c2875886e3 0x1e842c1875489bf 0x1adc2c186aa8a47) (w 0x1b342c186c28bff 0xdfc1be823c8c6f 0x1ddc3a64217842e 0x1d2c2c287668cd3))) (q (q (w 0x161436146ab842e 0xf063d683c08d6f 0x1c622c4c0970b11 0x1d4a35cc72d0b06) (w 0x1da236fc79b0b06 0x4dc232470d842e 0xf8c03983628e5b 0xbcc17588130ff2)) (q (w 0x43c17a85ab0b5a 0x111420b474d80b6 0xb4c2f380df0c3e 0x20b43fc8363064a) (w 0xfc4066882085a7 0x3b43a143259112 0x11435186ae81db 0xbcc175879900e6))))) (q (q (q (q (w 0xd8c192877505e2 0x16b4174882d0ff2 0x16c16186550b52 0x1a7c20186cb0136) (w 0x8ec24281350b6a 0x1e443768649042e 0x1dfc11e84650226 0xf641fb82d280e7)) (q (w 0x11e43a685a90b5a 0x50c051805b01ee 0x1bb43b1823b0ac2 0x119408987910ec2) (w 0x1cc35a877f047a 0xb4e34f82eb05e6 0xc8c19483710f3d 0x67c2d4882d0836))) (q (q (w 0x14ec16681150ab6 0xe0c25e86cb0136 0xbc43cc82d30e5a 0x1dfc11e86490476) (w 0x45204dc0730d6a 0x66416680a304c6 0xe0c25e86cb0a76 0x8f4324823b0e5a)) (q (w 0x1a7c05182f4822b 0x1194089809b022a 0x1cc35a877f047a 0x40c14e87428137) (w 0xef404380910286 0xe441ab835903fe 0x192411d87e707de 0x26c3ba807308ca)))) (q (q (q (w 0x21e11e82170806 0x1a7c043809d05e9 0x21e11e84650226 0x7c42b9829b0d5d) (w 0x17ea048c6490476 0x15cc2b7845b043e 0x156c0cf86490476 0xe241c184bd0a76)) (q (w 0x45611e86490476 0x141413081cf0d5d 0x20840ff86870b7e 0x100c04382e91112) (w 0x1cc04d8775022a 0x119432482170476 0x15540274073847a 0x2ec35785eb0c5a))) (q (q (w 0x12f4324823b04ba 0x13e11e8465019a 0x21f417483d50849 0x2e4027808787e2) (w 0x12f434f84650226 0x21a027c073047a 0x44c0278273019a 0x150c25e869f08ca)) (q (w 0x8ec324823d00e6 0xc9c0c08742809f 0x14bc027821306a2 0x85c2a186af0c5a) (w 0x13e11d80730c92 0xd5c2ba829b0e85 0x15c429e83910d5e 0x192410b804f0ab6))))))) (q (q (q (q (q (q (w 0x13e11e84bd0476 0x97c06a80b502b9 0x70410982a90106 0xd5c1a88575084a) (w 0x15742b881a10722 0x119410b813504e2 0x14bc0b18165047a 0x20e324823b033e)) (q (w 0x21e11e84bd0d02 0xd8c04e857f0c09 0x3b402d832310fa 0x1cc2328113010e) (w 0x13c11e84bd0d3e 0x1e6417882f4810f 0x6543958499014a 0xc7419085710406))) (q (q (w 0x1dd4109835105ce 0x14bc04186b5010e 0x12f434f804f033e 0x8f423281130c92) (w 0x1c12027c23b00e6 0x18b42ad819f0122 0x13c451853b0ae6 0x8f432482170476)) (q (w 0x147c2348644809f 0xeec3278557036a 0x137c25784d705c6 0xc8c41c883308ee) (w 0x138c27783450012 0xeda039c2170476 0x15bc041c53b061e 0x13341a8883a810f)))) (q (q (q (w 0x1c82048c2170476 0x22841b2809b8652 0x135c27d84970c86 0x15d417485a9079e) (w 0xa7417a84790ae6 0x1fcc1c681430d42 0x6fc2328113042e 0x148c11d804f1072)) (q (w 0xd3411b816b08ee 0x1ae42ff80a10b12 0x15d41c68536814b 0x11941a680a509c6) (w 0x296027823b1072 0xd8a05cc51b0fe5 0x1fe445085230136 0x15d42d683cf09c6))) (q (q (w 0xa7402d84790ae6 0x1fcc1c681430d36 0x6fc0528583069a 0x85c11a81f50172) (w 0x13c41c84650226 0x17fc05085890476 0xe3434d409b8d72 0x1a82052c839009e)) (q (w 0x11940898479071a 0x17fc050804f1072 0x160c05240b98d72 0x174c2cd84790172) (w 0x44c2ff80a10136 0x26e35c883908ca 0x148c43283cf07d5 0xba43fc83630652))))) (q (q (q (q (w 0x37416186550b5a 0x8ec23281130e42 0x20e402787f300b6 0xd8c41a85e2814b) (w 0x107c211832301b6 0x2963f980a5074e 0x44c34d86c300b6 0x13c232813d026a)) (q (w 0x44c05240b99072 0x1a8402d81350d9a 0x119409e80b90b06 0xd32052c839009e) (w 0x26e052809b056e 0x29635085830d35 0x36c05cc6bb06c5 0x2ee20f84230646))) (q (q (w 0xbc406ac8bf0dbd 0x19a410b80db0caa 0x11dc1c680a50136 0x15bc27d8865075a) (w 0x44c1c380bb079e 0x8ec41c84650fe6 0x11a406a40ed809e 0x17f4321865907da)) (q (w 0x3b4212832306c6 0xf0423b852309f6 0xf3c1d688650ade 0x26c08982170176) (w 0x1fcc11d8465070e 0x18da05dc839009e 0xb0c05185ff026a 0x28e0898839021e)))) (q (q (q (w 0x147c233860d0781 0x138c432883b050e 0x1fe41b183290a46 0x28c2d485ad0cb2) (w 0xe043f980bb0e42 0x13c41c8465042e 0x26e04d86690476 0x26c02d838d0149)) (q (w 0x22fa04dc04f1072 0x161434d40a3894e 0x1f340e540a58d3a 0x26c0d2805b014a) (w 0x21aa052c23b009e 0x70420f88c70a5e 0xd8c1528323036a 0x173c2ce85ad0ff2))) (q (q (w 0x29404d804f0df2 0xe2a05dc3d70476 0xc8c1b040d589c6 0x36c1f8842505d2) (w 0x1fe4087810d013a 0x3b6330865d06f2 0x8ec316819f03d9 0x11a43f884ae822b)) (q (w 0x201c15c8189036a 0x13c11d850908ce 0x87c08a413d8136 0x45611d85730ab6) (w 0x6d41b38469095d 0xae414d818903da 0x119c04d804f0476 0xe5407784348303)))))) (q (q (q (q (q (w 0x6040f6850904e2 0x3b437c88070536 0x137c29e851f014a 0x2ec21e81150a5e) (w 0x12ba077c09b0476 0x11d406a839506aa 0x199c258831f036a 0x3b402782170aba)) (q (w 0x14bc26f851f014a 0x8ec05d843d022a 0x1cc09e40d58136 0x13bc08282e7072a) (w 0x3542aa80ef0aea 0x147c29d852f09be 0x2ec21e80ed022a 0x29404d804f042e))) (q (q (w 0x47c3a840738476 0x3563fe80bb8d7a 0x11fc0f6863d03c1 0x1cc28c862b01aa) (w 0x69411d809b009e 0x1ce04d804f0476 0x16b443287f90895 0x1c9c3f9859d0a76)) (q (w 0x2940da877d0ee6 0x13c11d870900e6 0x4d435f40ed8136 0x7a42e780dd08ca) (w 0x43c2ce810d0c62 0x13c3848073014a 0x18fc2d640ef8136 0x1502077c0a501de)))) (q (q (q (w 0x1fcc232853b071a 0x12cc11d843d0e6e 0x11da082c09b009e 0x12cc419882506ce) (w 0x41407780ec822b 0x8ec027809b022a 0x43c41a836081db 0x173c25780a10652)) (q (w 0x1fcc3fe82e91016 0x157429d82711112 0x2940768367033e 0x12cc419870900e6) (w 0x3b611d809b009e 0x26c027847f01a9 0x3b4089846501da 0x18ac2da81ec81db))) (q (q (w 0x8ec331851901aa 0x356076809b009e 0x7b4077c1f1100d 0x13c11d862b020b) (w 0x8ea09ec0ed0136 0x5e2077c09b01de 0x11a410d843d010e 0x11d404884af0652)) (q (w 0x7b427881ff09be 0x12c425381b501de 0x13c10b823b093a 0x202c07680a50136) (w 0x1adc425408780e6 0x10f2048c80b01ba 0xba420d83991112 0x20cc26f880b0bb2))))) (q (q (q (q (w 0x20b411d809b010e 0x4f4048810d0b52 0x24606a80a500e6 0xc8c1948285095d) (w 0x8ec2ab853b0122 0x21c039880b0136 0x3b404d823b020a 0x15bc29d87f2810f)) (q (w 0x8ec077c4f10123 0x416027809b010e 0x138c27d85270c45 0x14ec472413d8122) (w 0x1fcc11d804f0136 0xf120c0c04f010e 0xd8424e85fd0cb2 0xca423482f10436))) (q (q (w 0xa6439f41898732 0x1a243f9419f853e 0x3b4082819f0343 0x13c04d80870302) (w 0xca405c419f8476 0x16bc1c381788173 0x4f40cf81890342 0x33c10b80ed020a)) (q (w 0x26c052804f010e 0xa6436041798476 0xe1c04141898bee 0x62411381790aee) (w 0x6040d080b901ba 0x85c11d8105027a 0x3540768073014a 0x26c04380cf0a06)))) (q (q (q (w 0x87c4184083809e 0x21c04d853d0ae6 0x32052c23b009e 0x21c04180a501de) (w 0x13c04d807301da 0x24411d400d8476 0x1c3410b871f0d56 0x1fcc29d88e5001a)) (q (w 0x1c3435582170e3e 0x6ba006c23b001a 0xe641f3404f8f06 0xb043c185da80e7) (w 0x21e13387388107 0x1cd2048c48d0d25 0x7142ba409b8e02 0x26a052c4f110be))) (q (q (w 0xc74249409b8122 0x18541f340b9917e 0x35608c86c4819f 0x106c088835d07cd) (w 0x3be217845e81db 0x1572082c1ef0e6d 0x1ec2088c5570c26 0x8342c741198c8e)) (q (w 0x5e629e8572827b 0xc5a0c0c18f0c05 0xfe42f74189845a 0x10fc1a7419f87e6) (w 0x1f3c3d741a18afa 0x85442b41a585e2 0x31c0c680130376 0x43c06482c500ea))))))))) (q (q (q (q (q (q (q (q (w 0x1d629087c68027 0x1e5a009c0130581 0x46426140c7801a 0x1d1c12887308193) (w 0x58c27884b68233 0xcfc0d684d4831b 0xfbc1d386ea835f 0xd619d8034836b)) (q (w 0x7620f0c0890b79 0x1aca031c06302e6 0xf8a05dc6bd0176 0x5ce3c788130de6) (w 0x1ca0f6c593033d 0xf3c1de407385e2 0x7d637c871683e3 0x117a101c35106d9))) (q (q (w 0x45c34d421387f6 0x145a10ac6910d86 0x1c1c00642178a5e 0x18e0f280628437) (w 0x262077c57d01dd 0x211419c4099908a 0x89e2c083fe83cb 0xb2a0c0c47b0301)) (q (w 0x15ec03a423b8b06 0x8f61bd840080eb 0x1e1358265000d 0x38e07180330b39) (w 0x14e2113c3fb044d 0x143c1f5425d8f6e 0x109407286c084bf 0x1c3a130c40d087e)))) (q (q (q (w 0x139444a42658a62 0x4060e6810084d7 0x736354825b0e8d 0x4320d8c64b0361) (w 0x81c28e425b8d9e 0x10c07a4207876a 0x14004806c84e3 0x1b6092834e800b)) (q (w 0x1c5a092c7bb0e61 0x9443d341198232 0x7fa142c72b0eae 0x35a0e7c687039e) (w 0xa543a440d7828a 0x9c408142998d82 0x71c26a4271807a 0x4a434e41c7899a))) (q (q (w 0x4a609586c90ea2 0x7f2095c2b507b5 0x55c28e41fd8a66 0xfbc21181550112) (w 0x1b9c1d884910682 0x71e0fe81c6853b 0x36006804f0ead 0x1a5a0fec4570215)) (q (w 0x19c214fc7190246 0x1ab43a542a583ce 0x19f41fc8438856f 0xd5c27642c388c2) (w 0x19ec10f85d48597 0x23a166c6871042 0xafc135408f88e2 0x24e049855a84d7))))) (q (q (q (q (w 0xafe3a084690e7d 0x1f12169c4a30e51 0xae439842eb87f6 0x1ffc1b042f38036) (w 0x44c232851885eb 0xb360e782cc861f 0x47634d86750239 0x47c09186750d1d)) (q (w 0xcfc09f411d823a 0x27e217809e823f 0x6a192c13f0035 0x59443c41af835e) (w 0x8541be851882cb 0xc7412f864e8673 0xb2c28888c705ce 0x186430883b284bf))) (q (q (w 0xd1617184548683 0x13da1a6c8050829 0x9941f543518762 0x123c3af435585ce) (w 0x123c103435987d6 0x1ba21acc3eb06b2 0x52e0a5814f0c0e 0x19ca0a7c2b90e89)) (q (w 0x1ec20d435d8536 0x1ebc30e80df0f82 0x53e0a7871080f7 0x3b2114c2690451) (w 0x2e2076c39b0152 0x12c11c4361894e 0x129c1fa436586da 0x5f4128808286cf)))) (q (q (q (w 0xc1c035836c86e3 0x66c2ef43078676 0x129c1bd80b88337 0xacc15d86fc8703) (w 0xaae28a82aa8567 0x1a92071c0e30215 0x1fca1c1c6a90572 0xe1e0a7837b068a)) (q (w 0x11e21c4c3cf09e9 0x53a1c5c05b0b32 0x10b4370439b881e 0xbec0a743b78856) (w 0x1a5c02d871c85f7 0xf062c087c2877b 0x53a1c1c0a10705 0xc2c0a743c58a3a))) (q (q (w 0x35606a874a8617 0x118a097c269025d 0x8f409d41bd837a 0x37c07643d588e2) (w 0xf66414814e81db 0x53a1d8c3b1029d 0x145c0a742018402 0xfae238814e87cf)) (q (w 0x53a1f6c50308ed 0x86c16243f38a1e 0xfd610d87c2858b 0x15421fbc535029d) (w 0x86c2a643ff8436 0x100e10d854e8803 0x53a1d4c3a9029d 0xebc0a743ad875a)))))) (q (q (q (q (q (w 0xeee28183ba875f 0x53a1dfc503077d 0x86c2b243b5876a 0x105e10d8566881f) (w 0x53a215c21b08c1 0x86c16044358a62 0x10f610d868a8583 0x11d2222c50310d5)) (q (w 0x140c43f444b8a06 0x115e10d859e88ab 0x10ca22fc893029d 0x7fc0a744338436) (w 0x118610d868283ff 0x53a143c287029d 0x140c44444638dee 0x11c63df814e88d3))) (q (q (w 0x15e223ac21b0f05 0x86c3c744778436 0x11fe10d879688f7 0x158a246c21b0f5d) (w 0x8940a744978436 0x128e346814e844b 0x32a257c21b0f81 0x23440a740cb8436)) (q (w 0xc9e28183268963 0x6fa17ec50305f9 0xc40a741bf8a06 0xc4e189814e8063) (w 0x1f1207cc0f9029d 0x95c0a744b38436 0x12de10d856a84af 0xe8225ec54b029d)))) (q (q (q (w 0x209c0a743a18436 0x4ee09d814e89bf 0xd3a272c621029d 0x86c0b4434f8436) (w 0x114e281845282d3 0x53a121c243029d 0x140c213407780ee 0xbe617c814e884f)) (q (w 0x53a27bc559029d 0x86c3dd45059122 0xf261e4814e8a1f 0x53a055c0ab029d) (w 0x86c34a45118cb6 0xb5610d82d48a2f 0x53a28dc21b0b45 0x140c01b451d913a))) (q (q (w 0x816102814e806f 0x53a24ac5030929 0x1b9c0a745238ebe 0x14c610d87708a5f) (w 0x8fa180c301029d 0x144c0a7423f8436 0x120e28184828a27 0x13a299c21b0c2d)) (q (w 0xb40a7404f8436 0x85e10b814e805b 0x151229ac833029d 0x86c00945378a06) (w 0x1046208814e8027 0xcc20d2c21b0349 0x86c3e543318436 0x32610d80c88a7b))))) (q (q (q (q (w 0x5ca109c21b0425 0x1bec0a741738436 0x150e336814e8a83 0x7c2083c503020d) (w 0x9940a741f18a06 0x140e2dc814e84cb 0x53a0e7c1cf029d 0x86c041429d853a)) (q (w 0x49610d81248107 0x53a161c21b0585 0x71c0a74207840e 0xd461a8814e838f) (w 0x53a252c4a5029d 0x86c036408f811e 0xd561aa814e80db 0x53a166c2cd029d))) (q (q (w 0x97c0a745458e16 0x24e049814e84bf 0x53a1a2c345029d 0x86c03d435986b2) (w 0xdc610d837080f7 0x53a10dc21b05d5 0xf540a7418b8316 0xbae218878c829f)) (q (w 0x1cfa1eac24f0105 0x1c62218c741096e 0x204c23d42f785ee 0x1dac17b406580ca) (w 0x119439142f7890a 0x44c17b86a70242 0xbdc2e1829e85ef 0xbde3ff838a853f)))) (q (q (q (w 0x10f424681e90b36 0xa7c1bd871d077a 0x1cac39681350d2e 0xa2c3b7454b88ca) (w 0xf2e15c83ca8a9b 0x4a421280db08dd 0x14bc08282a10c56 0x1fcc2dd81cb05de)) (q (w 0xa1c2ba81c911c2 0xbbe23b837909e2 0x17b4041822d0a15 0x1cfc3988741057e) (w 0x4a423d827910ea 0xdc28f862b0396 0x112c42f87f3093a 0x15d41458515038a))) (q (q (w 0x14ec177835d09e2 0x15d40e485010c5a 0x119439d412989e2 0x4640418113025a) (w 0xdc11587310d82 0x114c153829b0516 0x109a01bc2ef0252 0xc3a094c1670536)) (q (w 0x4b633982a70542 0x58c27681e30c71 0x716150867282cf 0x19943208189078d) (w 0x92c12685b70b2a 0x62444380828313 0x6dc2b0873d0db2 0x9e443a812d09e2))))))) (q (q (q (q (q (q (w 0xafa0dbc1ef08f6 0x2942a481b703de 0x2960e282f30896 0x6de14580830e61) (w 0x4a622981290232 0x7bc39f41c989e2 0x4b411581c9014a 0x76c27640a5838a)) (q (w 0x726041850f0cde 0x59c28a876f07d9 0x1774160416789e2 0x714094424b8806) (w 0x2940b384f1025a 0x94412540a58456 0x4a417581c88253 0xdc115834f0d62))) (q (q (w 0x12740e2862b025a 0x59e278818d0a02 0x59c3c681290ea1 0x4b42788501093a) (w 0x88405281cf038a 0x4b428f82ae825b 0x13c414387f2825b 0x13c444380a5025a)) (q (w 0x1c01580d8814b 0x1b9408d85f0800f 0x7642fc836c8237 0x22c282406b80d6) (w 0x125a045c31305f6 0x9e423d412d8a42 0x63640e83c082cf 0x199c46382230681)))) (q (q (q (w 0x4420e2c1e703c6 0x19fc3c64111822a 0x72612882c0822b 0x84a051c0790145) (w 0x100a0e7c1c90fee 0xd3421541e38942 0x44c07f821483cf 0x226c1d682e68427)) (q (w 0x126c42e820307da 0xd1c1b6424b8042 0x10c01e8212849b 0x10402480fe807b) (w 0x1232021c1350083 0x4cc02640cf819e 0x6c15c8742809b 0x20a109c37b01ff))) (q (q (w 0x1cec21587030532 0x8a412480cd0202 0xae422e855b0cf2 0x6c2ab84ff03b2) (w 0x8401280bf07b6 0x12343fa809b0186 0x9bc141422986b6 0x2fc1b6841d0452)) (q (w 0xb8c1c983d1088a 0x8410182130776 0x1be404680c3004e 0x18c15c81b28453) (w 0x6c2ab84b502c6 0x1114171822906fe 0x9c010885d0776 0x18e37c808d0186))))) (q (q (q (q (w 0x18c1d685bb01fd 0x185437783e280c7 0x27408280ff891a 0x86c3ad4229872a) (w 0x16ec114426f8ea2 0x8a61098063075a 0x11b400d82b900d5 0x143c137429b8ade)) (q (w 0xbb40d981d903b6 0x1ae236806a8367 0x40c137c2990e61 0x6cc176828b003a) (w 0xdb401282b900d6 0xa6c00d8021004e 0xeec22283d110a2 0x217401281050452))) (q (q (w 0x84013836d083a 0x18c37c808d0186 0xf8a00ec21307b6 0x72035c3fb031a) (w 0xdfc07f401d8e0e 0xe5404e8063003a 0x941258213020a 0x1be404680c3004e)) (q (w 0x4d40f78266803b 0xde404e84650226 0x2fc00e84770efe 0xb9417183930df2) (w 0x18e046801d0772 0x762035c06b0e8d 0x155c04984ff0996 0xdb41ed873b00d6)))) (q (q (q (w 0x9404e82b9056a 0xe5400d8021004e 0xf3c031837b020a 0x30c00e83bf0772) (w 0x932031c6f9011a 0x1ae01080270006 0x9c1b6832303cd 0x18c03540938042)) (q (w 0xee417286f90186 0xf8a031c08d003a 0x7b2035c3fb0292 0x38406f86f10f26) (w 0x105420d83fb085a 0x185430e83e305a2 0xc8c008809d091a 0x414010802706da))) (q (q (w 0xb341ca86f90186 0x3fe046801d077e 0x1e060832d000d 0x1e043bd806b0e9d) (w 0x1ac07f878880d7 0xf4404e82cd000e 0xee41728347079e 0x84013836d0006)) (q (w 0x2fc031837d06fe 0x30c082801d077e 0x1e1ca86f9011a 0x1dfc3d3809f0f51) (w 0x1c44281050f12 0xc1b683470736 0xefc0108027004a 0xee41e782e505c6)))))) (q (q (q (q (q (w 0x74031837d06fe 0x1e37c808d0186 0x7600383a906e5 0x23403482b90db5) (w 0x9e00380b50036 0xdb419f81ef0db5 0xfa404680b5004e 0x10bc0494027800e)) (q (w 0x1ae262856e80c7 0x76c006409387e6 0x62a006c58903b2 0x68c2eb80770432) (w 0x104c00685f903aa 0x14d415a82770126 0x1ce2006c3a90b76 0x1de1a78749085e))) (q (q (w 0x74136873b001a 0xc841b68025003e 0xfa4010820305ce 0x6c15c80070752) (w 0x23437c8027017a 0x1cec3678168801b 0xad40a3827d0656 0x9b404e82b901ea)) (q (w 0x7c443280bd0006 0x1be4428801b011a 0x3423483d105ca 0x1b6a00ec00707d2) (w 0x9e0f7801b023e 0x9a049c11f0035 0xfa4046801d016a 0x21942f5401d800e)))) (q (q (q (w 0xc8c1458456804f 0x133c26a828909ae 0x10bc0fe80db0db6 0x1b94371802701d2) (w 0x2d4059815702aa 0x2340f88395013a 0x1c52013c007001a 0x7bc39d406380c6)) (q (w 0x1ce2031c063013f 0xe54031801b0572 0x23437c8027017a 0x664035833280c7) (w 0x1dec22184b280d7 0x95400987568167 0x1d0c3d380e10562 0x1e443b086ed0d6a))) (q (q (w 0x1684401841b0e56 0x18bc31285e106f2 0x102a009c09d07ea 0xc8c009801b0572) (w 0x27c01080b306da 0xdfc1b6806300d6 0xe5401380bd0042 0x11a404681f10df2)) (q (w 0x7400383e9001a 0xa8c0294013810a 0x841968573058e 0x44c05e80bb003e) (w 0x46c2d986fe803f 0x7e00f80b50dca 0x7c05a837f08a1 0x340f8801d0026))))) (q (q (q (q (w 0x3604686f9000e 0x2ec15881210d51 0x9fc04f8013001a 0x3600383e9003a) (w 0x24c0a9815709a9 0x3442e833b0042 0x3600383e9011a 0x43c37f82b10db5)) (q (w 0x27402a80210dca 0x166c1b68013811a 0xc9400383e9091a 0x171200ec00707d2) (w 0x1434019820f00fa 0x4421e84af0742 0x1c6c36b829f05a6 0x7e23d82790daa))) (q (q (w 0x6e40d382b90e65 0x7dc3cf84c3097e 0x190c23d82790a1a 0xae415f402788fe) (w 0x10f42578033004e 0x27400880b504da 0x762008c3ed0666 0x5740af82b503e6)) (q (w 0x6c00f801102a6 0x274246859b0026 0xccc191808d072a 0xfb400e833d010a) (w 0x1c1d886f9001a 0xdcc00383a70b76 0x14f2008c007074e 0x1c5c3a381190a42)))) (q (q (q (w 0xae415a856f0e92 0xcd42e5849d09f6 0x11da009c3ed0926 0x1c5c08c87310a62) (w 0x10a415a812b003b 0x60c15c806906ca 0x5ac1bf8013030a 0x1b3c257401385be)) (q (w 0x9e19a8184803f 0x1462029c0250572 0x9c029801f056a 0x1841b68049009a) (w 0x9405e801310a2 0x7c437c809d05be 0xf4400683ed011a 0x4400383e908d2))) (q (q (w 0x44c02085188027 0x155c27f8884803f 0x76415a801f003a 0x6c034813f06ca) (w 0x2340f882fd013a 0x441f4846907a2 0xfb400380130666 0x1b6a009c6f9001a)) (q (w 0x234009834703a2 0x441f4846905ca 0x4e0f7800d000e 0x1cec00e82cd00ed) (w 0x15400d8365056a 0x4404e81ef087a 0x1c1f48013001a 0x1c1c1ed400d8df2)))))))) (q (q (q (q (q (q (q (w 0x1c00983a906e6 0x2bc2f8400d801a 0x10f409181170dba 0x1540108067001e) (w 0x3e006808d013a 0xfa400787130471 0x3e00d800d000e 0x54c0ab836b09a9)) (q (w 0x46007808d0042 0x1b7409c81130a61 0x221423284770036 0x58418286d711c6) (w 0x2f40a9815d02be 0xdec37c808d013a 0x3440783cf06ea 0xa2c0924013800e))) (q (q (w 0x76c31386630ae6 0x112c15c82b503b2 0x16240db8102803f 0x119415a81130286) (w 0x221400f81a900a2 0xf441ba837b06fa 0xae440783a9079e 0x9cc2ad85c0803f)) (q (w 0xad40ec81650336 0x7c24c83330996 0xdb442e82b901ea 0xf3c1bd837d0406) (w 0x4c05a801b101e 0x234042800f0022 0x3400383e90df2 0x854021836c801f)))) (q (q (q (w 0xae400e4011807a 0x4423280cd0ab6 0x203c1e883cf11c6 0x6c09f804b06fa) (w 0x340078003017a 0x27437c800707d2 0x91c1354007811a 0x1fc36983a4801b)) (q (w 0xbc40d280cf0786 0x10f4257803300be 0x16940038396801f 0x4e0f787328023) (w 0x4a200ec54d0391 0x1dbc24e828b0d0a 0x156a00fc4e30a02 0x8f40184021886a))) (q (q (w 0xfac17184a30a26 0x5ec00d402588e2 0xb9a018c39b004f 0x75c12183530642) (w 0xc64238839b0572 0x140a01ec03107d6 0x8f42e08041875e 0x65c0a88343101e)) (q (w 0xbe401283b88087 0x2ac1a980430012 0x11c41cd82b903ae 0xf401883eb0632) (w 0xd4c43d40258df2 0x156a018c02507d6 0xf60188435097a 0xa40a8833f0275))))) (q (q (q (q (w 0x13e40b180b70972 0xc186402987d6 0xea4014837b0686 0xd4c05583d9075e) (w 0xfac01882e3004a 0x8441124043807a 0x128c1f0821d0956 0x10c1f583e70062)) (q (w 0xf2c17c4049807a 0xfbc05b84b9048a 0x12427c802902c6 0x941a980ab07b2) (w 0xfac01884a305c6 0xd0a014c043007a 0x2ac014800906d2 0xa61f5802506a6))) (q (q (w 0x9ec1b488a30551 0x15cc2b684650592 0xa442f84eb07ee 0xf6405580310946) (w 0x4c2014c02507d6 0xb9c396814107ee 0x11942b6831d0722 0x54c0d680ca8063)) (q (w 0xb9c1fb851d075e 0xa04018830905fe 0x9427484e30052 0xc4251887a8063) (w 0xc601283eb09d2 0xa1c01ec80f1129 0xf2018c3eb0062 0xda407e403d87d6)))) (q (q (q (w 0xfac258803d05ca 0xa041214025804a 0x128c12b837b029e 0xc41f582e305ca) (w 0xf601480250992 0x10e01e85390049 0xc417087f304ad 0xf401480250992)) (q (w 0x38408640258086 0x1ee4160402980ba 0xcec30040318216 0xfac0ac403d8fda) (w 0x1262a286ea8087 0x1241a981ad0035 0x58c0d8404b87d6 0x104410081d702fe))) (q (q (w 0x81c1028359078a 0x10c0258153076a 0x10e1f5804906a6 0xcc06f80190be9) (w 0x10f425780cf07f2 0xce009839900ca 0x127c24383150801 0x12e26084548093)) (q (w 0xc2026c0b1095d 0x5c430340318162 0xa1401840518652 0x1182018c7570e56) (w 0x4c00040538162 0x15600985908003 0x1b82030c0130b25 0x4c2f740638026)))))) (q (q (q (q (q (w 0x19e009858680cb 0x39a035c0130461 0x4c2f2407f8026 0x24e00985e8810b) (w 0x10e204fc0130911 0x4c0fd40af8026 0x2d6009858a8167 0xb0a05bc013033d)) (q (w 0x4c07140bb8026 0x2fe0098436817b 0x3a060c013076d 0x24138400f8026) (w 0xf6c08e82148027 0x21a416c85748197 0xae420f83a704ba 0x1be402382b501d6))) (q (q (w 0x1a4001833d10ee 0xba40b58430819f 0x39e0ed812481c7 0x112c01a80e303b2) (w 0xae4067826f027e 0x21dc02382b50672 0x14bc0758069067a 0x33e19e8425067a)) (q (w 0x38e0f483fd0f91 0x39c0e940d781ae 0xc42af812f0016 0x9bc15684f30286) (w 0x11141f684f508ca 0x203c1b7841f075a 0x414004837b06fa 0x1a406783110df2)))) (q (q (q (w 0x11c06d833d0006 0xad419c803f01e2 0xeb4132400b81d6 0x2c4131846e807f) (w 0xba420f83950e56 0x33c37c8105027e 0x3ac19c80db067a 0x120c20f40e7856a)) (q (w 0x4fc07385bb007e 0xc03480cf0622 0x41c0ff403f867a 0xfc048845b06ae) (w 0x33c19e80690f6e 0x9d401780d6807f 0x21a42ba82a902c6 0x30c3db825d06e6))) (q (q (w 0xb941c4402f820a 0x34c071402f805e 0x15cc098821f01af 0x16ec0a283cf07a2) (w 0xba420f802f06fe 0x36c19e8069027e 0xc00480c301e2 0x2c07582b50672)) (q (w 0x1be40678105007e 0x3440ce80d2805f 0x51408280e307a2 0x1edc1bf85bb0132) (w 0xcf4034813f05d2 0xc00480c301b6 0x33c01f800b0672 0x2e15a80eb0df2))))) (q (q (q (q (w 0xbc005826f0061 0x1be40678105007e 0xad419c80f101b6 0x1c406b400b81d6) (w 0xf4410f816506fa 0x13e420f85730262 0xd2427e81c30aae 0x5dc1ab825d03b2)) (q (w 0xd426980ab091e 0xba415a83390016 0x1a41888105027e 0x3ac02380db067a) (w 0xc00480c301e2 0xcf421280cf0df2 0x195c36840038036 0x70400181570006))) (q (q (w 0x26093821a8007 0x8d2005c06700c5 0xbe12883ff0a0e 0x1cc178839d0169) (w 0xd61f582f88063 0xf6a01fc1270e61 0x1232023c4590396 0x231a034c2f105ea)) (q (w 0x302038c6670446 0x1fd40148449013e 0x10bc37a87950b36 0x2ae0c084028133) (w 0xe7c032832f00c1 0x8fc28b8419002a 0x187406e8331095e 0xd2c1a74015891a)))) (q (q (q (w 0x30624687ff06c6 0x27c259840500c5 0x18e246859b0052 0x1c1c01fc03f0e75) (w 0x3460f78663019f 0x35e25782db047d 0x141206ec061016d 0xb8c18040e3813a)) (q (w 0xa2c0e440e786aa 0x18bc28f85e10ae6 0x12da074c3f508fa 0x32200bc0170032) (w 0x1aa00cc0390076 0x6a01cc0a907ba 0xbc1f1403b82ea 0xbe3de85971026))) (q (q (w 0x1d9a00cc0190219 0x1e12035c1a50966 0x1ce2035c06b0966 0x19c31d40a98732) (w 0x2c4019873a80cf 0x11fc32c814d0e2e 0x1c5a019c1050732 0xe405b40eb8162)) (q (w 0x90406084b30ffe 0x2c436a8725077a 0x1cec227834e8073 0x17c00540c18a32) (w 0x18c259843d080a 0x1cf436c87470892 0x1cec06f87170a66 0x12342cd80290fea))))))) (q (q (q (q (q (w 0x18ac43486108017 0x3c6271852b054a 0x1d1c38b844900c5 0x12343fa85330e7a) (w 0x1cec0a584af00c7 0x190c1ad800b01e2 0x30606082bb018e 0x1cba055c2930155)) (q (w 0xd3c08a842f0132 0x26639d848d095e 0x2a060c0c10035 0x30415d80990576) (w 0x26639c803f0036 0x30600e82bb0e2d 0xe0c28d872d0d31 0x121434c40f18cea))) (q (q (w 0x1b3c13385e30706 0x166c15d871701e2 0x3c604c801b091a 0x264078838d0195) (w 0x169c23c40998e72 0x30a078c5db0d32 0x364069802b011a 0x120400880328057)) (q (w 0x26437c873506f6 0x4641e687488067 0x26439a408d8e8e 0x2ca069c0110187) (w 0x10cc02b8059041a 0x166041843d095e 0xdec39d865f01d1 0x1be408c87170e8e)))) (q (q (q (w 0x366061873101a6 0x3a639d865f01dd 0x17342a9818f0b1d 0xf7c3de8293058a) (w 0x73c06f85290bc2 0x14c113862f0c52 0x1cec32f80e9085e 0x1d1c36c873d0e6e)) (q (w 0x1d2438b811906f6 0x30c06c80330e62 0xce39c80d30df2 0xadc363867501a9) (w 0xcc065809906fe 0x4432f40338e86 0x1a6424286a880a7 0x30e21d842a8133))) (q (q (w 0x1b04137843f0a59 0x13840d540cb8e92 0x2fa069c2a5006e 0x1134036840903be) (w 0x1b6439e808d0c1e 0x1d2408c87170e8e 0x34c00d406d8e76 0xcc38b869900da)) (q (w 0xde417b406d8df2 0x6aa069c477091a 0xdc27081eb0ce2 0x3563078746806f) (w 0x19ac204828f0155 0x1b6423a808d0106 0x1d1c3a485210232 0x1cec01b80d50157))))) (q (q (q (q (w 0x1be401984810e2e 0x1cda036c74300da 0xcc14e80098012 0x1b639d874700da) (w 0xcec00d85d10005 0xbe058802e8007 0xbca06ac21b0e6d 0x19d4079406d80da)) (q (w 0xfbc0f281e10c16 0xb941d384230922 0x9bc04140d98fe6 0x4b42d584dc81bf) (w 0x19d42d886a9005e 0x3c2017c74901be 0x2c4017801d006e 0x1cdc39a87170232))) (q (q (w 0x1b437c80d90e8e 0x2d2017c7430066 0x23c01a403783ee 0x1fcc01ac45f075a) (w 0xcc01786f90e86 0x1cc4019800300da 0x197c046400381a2 0x6fc42a88a0805f)) (q (w 0x23e065874680db 0x1b61f6864f00d9 0x1cec3a3808f01aa 0x183a047c0030066) (w 0x1d1c39d87170156 0x1be4019848100da 0x4cc01540ab8006 0x20c1248097071e)))) (q (q (w 0xf441e785730516 0x6fc450832705c6 0x1be404780ab005e 0xfc3a180030066) (w 0x19420283f48057 0x1cc2017c0c30892 0x14c259402b8056 0x4406a40538e76)) (q (w 0xfc029802a80cb 0x14e1bf83da8057 0x1a64047c3851141 0x241d8873501a6) (w 0xac01987470006 0x25e056810e8013 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(1,1117021915707867322),(2,113259563843727),(3,14161666199),(4,41210956502042877709257648151311425568),(5,614085966194455536168964718619),(6,132506923581645),(7,282281462117727569246540791830),(8,15503909071),(9,65893393982524857099870347),(10,156547669236556464984392350905939741900829),(11,517972787932028935),(12,10552019549200209526795),(13,174),(14,792358098593123057195991621664),(15,626470506329796615209455378464),(16,136903493353586),(18,1058472921126355058),(19,15503515783),(20,1288079526508888075),(21,9150625515232048922739),(22,616562451916671906465533198450),(23,1010265462141227400649450840096),(24,56826829551951518652840162003066732559),(25,1117019715812196538),(26,71032915284526946693070962),(27,2332699957505327776142724564213775),(28,4178627032051452552086749641441303),(29,136904701427881),(30,9298240006267967594703),(31,123158188736545),(32,1121520566324584562),(33,1058472920454709362),(34,136904701190297),(35,1085484071314530337),(36,113652235457531251960594505),(37,76171514159228618041065587),(38,47832447057946),(39,35737886392352),(40,901329760961706433389148102732),(41,1085490669391708193),(42,1823976541990764550),(44,34456784187978331571011601),(48,1841990940500246534),(49,5030498150409932297288106977263639),(50,8523328109439380889632),(51,1625818158386462726),(52,463918595677175822),(53,69521499696976107013406742),(54,5132063720829772914334833263100019),(56,136905372786869),(57,103367400792108542871592982),(58,563016481593196636),(59,1135026965347835936),(60,1135044011469906035),(61,50032745381907),(63,1824007879146037254),(65,35738154893344),(66,299613227610234533879222730786),(67,10552519497145680920598),(69,8338914727845095194738),(70,76171477085575593195364440),(71,8892384606251426365585),(72,139104932995279),(73,14942425704640249831496),(74,1121523315976560841),(75,1288059732145324039),(76,123707540570128),(77,139104932995150),(79,1751930493898776586),(81,623997044324473768516387455091),(82,139104395567159),(84,981886981066383443),(87,15052993577442286829597),(89,4206091864025759563782),(90,27203745680030584845516815),(91,15052993577442018517068),(92,1044962122311319758),(93,1010265461218782103423942918173),(94,47521726481593261926847854236202582022),(95,2535548817784198423395765091368994),(96,6490997543674864377344016712736800),(98,11806479223652350337056),(99,3408064),(100,58830449360938),(103,15033909281),(104,33),(105,118202801848337),(106,963872582959636512),(107,968324503526703130),(110,2028481147634597968354644743766022),(113,120410952581143),(114,86322065752154),(115,75264155653179249926963314),(117,102266795909143),(118,104584702257691367991533587),(124,9187577556224219463794),(125,8486488680436583743688),(128,623979815102172692073891971220),(130,1753174),(135,157232310435854),(136,626472924403049035413115551896),(140,1116998273187889209),(158,282280554353289553171869614098),(170,98416425255046),(173,14905419600110310195234),(179,371),(185,986372986695770134),(188,139104932561077),(190,123617277192009961460531234),(196,33801217365467661710456948560858443338369357676578),(200,30225064172449968842620944),(208,68725986557981),(215,129207784562827),(218,1040451924875903126),(222,32947139636544433706827810),(223,1139547061341495411),(226,1121528813869998255),(227,9187537018878160076914),(228,11806461178467179749408),(229,16174973073),(230,1116994972370346041),(241,13872496542763081728041),(247,187),(250,1523766),(252,1378131176279400466),(260,950361788171845811),(261,10552375358862693498902),(267,1139547610090717298),(272,16174686381),(285,9334597485234819104800),(297,11437526317883373985814),(301,10552519497145680920590),(303,9187564043225575850098),(304,66196141946249932333391965),(311,1135012671697158205),(316,3449203),(321,1121528812528042168),(331,307039355139001662269479469084),(338,9335137998015349252265),(341,623997044324473749823011897524),(345,1499200),(351,1053968769125081187),(352,1441187618913452064),(357,1121528813870227632),(358,16980582514),(359,213857964744714),(362,11806208971389213605905),(363,986406529585987784),(366,14698102859),(385,118210990121095),(387,8670956121173276352647),(389,1053962723623813234),(395,108816532174561988472799270),(397,1630361895557636173),(399,1049465171444646094),(403,70730241085246973819846771),(416,9187564043223227007144),(418,1035946126091075698),(423,6510313504),(424,8080642280469719826546),(431,183623744045126),(432,9187564043226314358990),(433,183623744045070),(435,76171514199766513923522731),(440,8295815049477050233384640035700768),(444,3547423),(448,9187564043226314449110),(449,10200997911),(451,1085493969134739570),(453,12323713188934210289681),(462,1540294300318351379),(464,63779392733266),(465,12470512453119216607250),(469,1139531116543705242),(470,120410819158130),(472,120410953375858),(473,1121528813870399654),(478,927841588460568591),(482,124258908258418),(484,9335174026812368273522),(486,563016481593032760),(490,292766964819165209),(493,123158188392481),(495,3547447),(498,1540279456911376406),(501,129208120270962),(502,15705333875),(513,1693419988130267192),(519,1711436585663037532),(523,1711436585663037500),(533,193520556802080),(537,30790016974870),(538,136905641074802),(542,2147663886),(547,563003285842886688),(548,12987052816778052313120),(549,15436898419),(551,1008926175781945437),(552,9298240006262598221958),(554,1135044010866016371),(561,120410953326706),(565,1139543212648366256),(567,1288077325875019802),(568,1058473471284658290),(569,15705358563),(570,413),(571,432),(572,1288072926284922897),(573,420),(577,9298280541963484291187),(578,15100747921),(581,96768433111182),(582,428),(586,626472622171607639805522198643),(594,139102516641906),(596,1121523315976626377),(599,2147696662),(601,6510280736),(616,8670987641972487217325),(623,1139547610090455154),(626,120410952753266),(627,9187564045425672847533),(630,1121528814205984944),(635,120410952908914),(642,120410952876146),(647,35738154827808),(648,9187537021625127215218),(653,43432856961041),(657,8338896710697806643314),(659,139104932921525),(661,9335137998015014060238),(662,563016481593065532),(664,1072108970797933207916078432278),(665,1585320401255899168),(666,139104932921458),(667,1135041810433212531),(671,616566985868164850988013240472),(672,1121528813869736050),(673,1121528813870391410),(674,118211795402866),(675,139104932954293),(677,123707273224246),(678,139104396075069),(692,13208413748962376736809),(708,1116998272919207993),(710,14315123789751604543522),(711,282280554021248159845097685010),(714,15089887040847405711394),(715,3449143),(717,3514655),(718,1288077325875019790),(731,14794739135668052885538),(733,16174973135),(742,1396163716999209010),(752,3547457),(753,1288072926284955665),(761,129207314800794),(775,544971292731113504),(778,3514711),(780,98967590600871),(781,68725987041312),(782,3514715),(793,139104395829436),(794,1396163716999208998),(801,3416427),(808,1117010367815549017),(809,1040455772629491847),(815,1117015867253014617),(817,1843233),(819,136905372786872),(826,15100780697),(836,1139547611097522389),(871,119859250954267),(877,102264380407942),(892,183),(899,193),(918,15100780689),(1011,14430052502),(1013,1085493968262193286),(1016,1139543212648317130),(1017,16175079636),(1023,3514703),(1042,136904701657257),(1057,16711614581),(1071,1139543212648317098),(1080,139104932765884),(1082,3449191),(1085,14228750535),(1099,563003285842837578),(1104,1053962723422486732),(1123,136905574195431)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xfc3a180090e75 0x12bc06d81728013 0x240328746807f 0x2c41fd803e80cb) (w 0x196032873a807f 0x19409380530f11 0x19615980098012 0x34c34d808f0ead)) (q (w 0x23e06a874b0762 0xac047830b008d 0x1d6c3a880330006 0xae00487570012) (w 0x1d6c008803f0e6d 0x2403287190ea2 0x1d5a008c0330056 0x441ed802b06fe))) (q (q (w 0x46404140098012 0xf3c2b9828b0023 0x6fc03688a1064e 0xae37c80030066) (w 0x9bc008c6f90021 0xdc39a402b8056 0x10cc21e84af0db2 0x19d42c4838301ee)) (q (w 0xcc206802b0a96 0xae3a186f90012 0x24001830b0fe5 0x1cc43a180330056) (w 0xae3a1800906f6 0xaa019c37b0e85 0x1252004c0090cc6 0x176a015c44b0576)))) (q (q (q (w 0x7d43a3801d08ea 0x1654057842a806f 0x834285403f851a 0xfc023c2970a4a) (w 0x72422485690376 0x1cec39f82bf0c1e 0x1cf436c87350e8e 0x11d431285db0ac2)) (q (w 0xdc23d827910ea 0x7a01bc00903ea 0x1d1c015871703aa 0x24225849510be) (w 0x113c00a86c0803f 0x1ce439d86d90e7a 0x5407b8046802b 0x6ec25984050812))) (q (q (w 0x1c5c30785690392 0x1b6439e85610df2 0xafc39f87410e76 0x21d43a384770bc2) (w 0x2400f847b04f2 0xc8c1bb82d6802b 0x197c2ba84d7097e 0x4640e4823b0516)) (q (w 0x540df86f90e2e 0x11dc06385e10c86 0x243a38741057e 0x563a1801f006e) (w 0xdc200fc0db0be5 0x1be438b811903c6 0x1cfc39a8521005e 0x1cf436c87470e92))))) (q (q (q (q (w 0x5423a866b0c4a 0x2fa015c73b0012 0x72420180750942 0x1c5c08c84d70812) (w 0xcec37c84cd011a 0x1cfc290861b0e72 0x112c39e86d90e92 0x1d1c23a866b0bb6)) (q (w 0xac00a873b0012 0x1724049834e8057 0x15a405f834e805f 0x20401781f90392) (w 0x9e406280490a16 0x11ec2f0866b10ea 0x11dc29083a108ea 0x1d1c3a4873f057e))) (q (q (w 0x54015873d0db2 0x30200ac73b0012 0x112c24a84750bb6 0xae3a387490012) (w 0x96c06d83ab0fe5 0xbe33a805b0bc6 0xbc01bc37b0e69 0x12342cd84850d32)) (q (w 0x64428d8036805f 0xaec38b85690706 0x11ec43a86c1051a 0x13c0dd86d90e7a) (w 0x8342194037839a 0x1c5c2b48383052e 0x21d401b80f70576 0x1cfc36c873d08f6)))) (q (q (q (w 0x73402781bb057e 0x4400d828b005e 0x2401580150e8e 0xd8a008c7430e92) (w 0x135c02d80750696 0xdec28086990e6a 0x101c24e80850e5a 0x100c137829303b6)) (q (w 0x1aa4041804f079a 0x19ac00a8561039a 0x314290848d0ffe 0x1b6400884750bb6) (w 0x6f2015c0090e7e 0x14b420b82590882 0x9bc36080830a1e 0x158436c802b0cea))) (q (q (w 0x1d1c06285210cee 0x11d42ed80150976 0x136c2db402b8022 0x7e413785c7082e) (w 0x73412882590cea 0xbe36c873d0ac2 0x21426c831b00e9 0xf3420182930786)) (q (w 0x142c040802f0106 0x19dc13c8643018a 0x31c1d085db0cd6 0x1d0415f847508f6) (w 0x1d1c29086d90e7e 0x4400480150056 0x7d2008c7310e86 0x1d0c23a85db003a)))))) (q (q (q (q (q (w 0x2a00ac7470e92 0x116439c87350df2 0xb9c00387e68017 0x197c31984a50a46) (w 0x4640e4823b0516 0x4400586f90e2e 0x11cc23a85db0e8e 0x1d243a184590012)) (q (w 0xe1c328400b802a 0x1d1c33a81cd0476 0x24005873b0e86 0x2e00887490d9e) (w 0x8ec239808b0cbd 0x1be438b8119003a 0x176c3a3801108b2 0x1fca00ac00908ea))) (q (q (w 0x5439d8423075a 0x36c3a487430022 0x424007400b8016 0x1fac1f8401580d2) (w 0x151431982e70606 0x28439b828b0d52 0xaec38b846f0392 0x11d42ed87490036)) (q (w 0x12bc04e848d0b36 0x1d1c00580110e86 0x186c39d400b8012 0xe1c3a1401d8e72) (w 0x2c0048011003a 0x3840b780b2803b 0x46423786350b9a 0x2439f87390e2e)))) (q (q (q (w 0x165c06286f90022 0x123423d85db0b36 0x1d1c00e873708ea 0x10bc06b401d8016) (w 0x103416e80148057 0x1f405a401581b6 0x72017c433087a 0xde06d801109ee)) (q (w 0xa4c03e82530279 0x11ec04184330b2e 0x2c01b87370162 0x1d1c36c873d0022) (w 0x46438b80090e7e 0x38c25780098df2 0x1cda005c01d0022 0x1c5c004800b009a))) (q (q (w 0x7c23740098df2 0x2600487308017 0x103400786f901d5 0x260688008801f) (w 0x11ac0ed854d0a1d 0x76253804a8023 0x7e00484a70022 0xde2ab853b0395)) (q (w 0x36c080806f0205 0xf4c25780870556 0x199c463809d0446 0x12342cd848307de) (w 0x142201fc0090396 0x9e4463851f0152 0x1cdc05c846708f6 0x129c00f8037007e))))) (q (q (q (q (w 0x1a24173401f8012 0x151c1108618806f 0xdc16584ef0326 0x7400483b30952) (w 0x2400f83ed06c2 0xde34481ca803b 0x7401b803f0145 0x76004801f07da)) (q (w 0x6a00fc4a70a69 0x7c03b403f838a 0x1d0c004801d0e76 0x1dfc30d87a8803b) (w 0x12602f8096808f 0x1932023c2cd008d 0x12fc02881b9059e 0x32432185330052))) (q (q (w 0xca406386250b36 0xafc3a08475091a 0x14ac03b404b8e6a 0x13600e87430896) (w 0x14606981cb0d31 0x1aa02dc735068a 0x1cdc05880ed01ba 0x14cc014804900b6)) (q (w 0x18942cd86150c3a 0x1cd438b8475091a 0x7439e86d90e72 0x134023804d0df2) (w 0x158403b40478012 0x7439c804b009b 0xe8c44b404b808e 0xf5c1668749088e)))) (q (q (q (w 0x2c405b83e480bf 0x182402f873705e2 0xa4024800100c2 0x166c30a807b0a66) (w 0x11d424683290c4a 0x1cfc39a87170e82 0x1ce4000c73d0db2 0x24023804b0053)) (q (w 0x7639d86f9003a 0xfba023c4830845 0xd82025c8c70a6e 0x46253801107da) (w 0x12ba02fc2490ccd 0x92404e81a1005e 0x1d2433380710096 0x1b640698699006e))) (q (q (w 0x11a017c7170e6a 0x1cdc008846f01b6 0x1c5c246859b005e 0xc7a008c009081a) (w 0x72a017c55d0506 0x924041828b10e2 0x34c34c8385005e 0x18405d402f8e6a)) (q (w 0x1241ce805d0062 0xbc4058859d08de 0x1b6439f87350e2e 0x166c23a86250e7a) (w 0xc639b848d0c2a 0x7437c8011005e 0x14439a402f8012 0xbc018807901f6))))))) (q (q (q (q (q (q (w 0x1be400e80090022 0xd42017c7430023 0x139421180e50112 0x741d8840d0a0a) (w 0xef421e4031805e 0x14c201bc71d0072 0x199c0e2824906ce 0xdc1f580b108ee)) (q (w 0xaf400f854106c2 0x1cdc004802f0df2 0x39a00fc7430062 0xf12018c3b108c6) (w 0x18a003c00702aa 0x1ce436c87350002 0x1c5c05887370116 0x1cc39a400188e6))) (q (q (w 0x1cd201bc73f0e72 0xe6246859b0416 0x11e26f8209042d 0x6a028c4d10035) (w 0xc1c00d405d8a22 0x18e329801a80c3 0x2200dc2a50035 0xbc39d40658e0e)) (q (w 0x1c1c398402f8e0e 0x184130834e80d3 0x412030c33b0e92 0x11dc1bc80610016) (w 0x1943a1835b0136 0x19404d8749009a 0x2e39d835b0e86 0x13612480210b75)))) (q (q (q (w 0x1d0c38380530015 0x1cc2005c74306f6 0x46383873b0022 0xd7a029c7430016) (w 0x34402940618646 0x18603087f080a7 0x1cd402d800f0209 0x14c00586d90e7e)) (q (w 0x74034400f8e86 0x3440058707001e 0xe341c58698801f 0xf54354401d8e6a) (w 0x2f434c8295090a 0x2c4024839d08f2 0x123430a847706f2 0x1263a4840d0db2))) (q (q (w 0x18402480b1006d 0x1cd400e810505e2 0x3c00587430e7e 0x11dc1bc80690896) (w 0x7624686150ffe 0x2c423c838d0d31 0xde439a8387020a 0x3c00e800b08ee)) (q (w 0x198c007400b8e86 0x1c1c001800b8016 0x59c421850a8007 0x6c2938340801f) (w 0xc3a184a7014a 0x9a41a0401b8016 0x14a00ec667008a 0x1436d40338066))))) (q (q (q (q (w 0x107c24580230026 0xec0a184c7098a 0xd0400e8825032a 0x1c1c01f84e709da) (w 0xe3438382ab0cce 0x199c111845507a6 0x6c2418465118e 0xcc3a184a700a6)) (q (w 0xb9a002c00b0006 0x10c020802d00a2 0x18c0d78451000e 0xfac04a803d00ba) (w 0x1411580030792 0x7c3c440078016 0x1d5c00580070e0e 0x12b405c40078e0e))) (q (q (w 0x20940e3833705ce 0x9401a8031007a 0xc1f583c9000e 0x1e002822b0016) (w 0x1c0898465019e 0x3421a887a800f 0x1c25380f908e2 0x2c001800507d6)) (q (w 0x8640bc40038456 0x7a002c4df008e 0x1cc403287430122 0xba003c73b0e0e) (w 0x1d0c38387310122 0x8ac239800500ca 0x1e00380650006 0x20c14588710fe5)))) (q (q (q (w 0x19400387070e62 0xa44360400b8e86 0x1aa40ee86750a1e 0x2c12781890132) (w 0x1cf439882bf0e7e 0x158400187070db2 0x9e443a80070a92 0x11cc002806508f6)) (q (w 0x1603280030456 0x14253801d0221 0x1d0c052822b0e0e 0x62002c0d100ca) (w 0x1e23b837900ae 0x15404f81f70865 0x1634320831702de 0xa3c149817d02b6))) (q (q (w 0x21d423a85db0582 0x5c033400b88f6 0x8bc116810f062e 0x2c124800f03ee) (w 0xdfc34c82d5000e 0xde423a85db0022 0x152423d887508ee 0x1cf436c874300ca)) (q (w 0xafc38387310e82 0x143a4873f0006 0x1c005400d819e 0x119409b869905aa) (w 0x11d42ed82c104de 0xc3a0873d0db2 0x242a480050e92 0xdec00640078e0e)))))) (q (q (q (q (w 0x8bc007400b8e86 0x1aa400584850072 0x240038249049e 0xafc034800d0e0e) (w 0x34331873f0006 0x1ce403f802a800f 0x4140c3808b02b6 0x10cc2e68233015a)) (q (w 0x11dc1ef84730456 0x13c003873d0db2 0x176c1608293051e 0x143a4800308ea) (w 0x163a005c7070e62 0x176c16a8059014e 0x411b400d88ea 0x1a640c8837f02da))) (q (q (w 0xa3c149800b001a 0x1c11582c1009e 0x11dc1ef84750bb6 0x1cc439e86d90006) (w 0x1c1c00287490e7e 0x1c39d804d0e86 0x2e38380090e86 0x12bc04580150209)) (q (w 0x2c00080290e6a 0xc239822b0012 0x1cfc38386d9000e 0x16434c40018e76) (w 0x119433a81370706 0x176c00382c104de 0x1c1c398800508ea 0x92401087f28017)))) (q (q (q (w 0x1c1c00380090016 0x606880010e86 0x2e2003c54107b5 0xb2c0da842106d2) (w 0x76c04e848301ca 0x20c027823704de 0x129c24980690e0e 0x5ac002847707be)) (q (w 0x1d0c00183ed0766 0x17c20680650002 0x9c002873b00ee 0x1d0c00183ed0766) (w 0x26068800100ca 0x103c1fc82d5017d 0x147c082869909ae 0x231c12f854109da))) (q (q (w 0x12cc041804f03b6 0x1a403280010e86 0x1b6423a86770bb6 0x17c00287490e7a) (w 0x1d0c00080650e76 0x1c1c00480070012 0x1e03287430002 0x1c429f80cd0095)) (q (w 0x11941c086670fe6 0x194115870707da 0xc0028001000e 0x403285430e86) (w 0x1be438b80070e86 0x3de 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h23 h29 h55 h56 h59 h61 h95 h97 h104 h108 h110 h114
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u40 := (R u104 Z2011 104)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1271,Z2232,Z3684⟩,⟨(R u1 Z426 1),(R u95 Z1484 95),Z2594,Z3880⟩,⟨(R Z720 u110 110),Z1780,(R (R Z2907 u119 119) u128 128),(R Z4022 u23 23)⟩,⟨Z966,(R u104 Z2051 104),(R u63 Z3270 63),Z4131⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1328 82),(R (R Z2324 u110 110) u111 111),Z3749⟩,⟨(R u15 Z518 15),Z1541,Z2656,Z3916⟩,⟨(R u15 Z784 15),(R u104 (R u98 Z1837 98) 104),Z2966,Z4040⟩,⟨(R u82 Z1012 82),Z2086,Z3439,Z4160⟩⟩,⟨⟨(R u65 Z227 65),Z1375,Z2349,Z3800⟩,⟨(R Z563 u79 79),(R Z1629 u31 31),(R (R Z2724 u55 55) u61 61),(R Z3945 u29 29)⟩,⟨Z823,Z1898,(R Z3013 u114 114),(R Z4060 u29 29)⟩,⟨(R u18 Z1095 18),Z2117,Z3517,(R u18 Z1095 18)⟩⟩,⟨⟨Z330,Z1429,(R Z2459 u40 40),Z3841⟩,⟨(R u15 Z633 15),(R u98 Z1735 98),(R Z2779 u56 56),Z3996⟩,⟨(R u82 Z903 82),(R Z1980 u40 40),Z3177,(R Z4095 u56 56)⟩,⟨(R (R Z1205 u23 23) u56 56),(R Z2191 u59 59),Z3619,(R (R Z1205 u23 23) u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1282,Z2240,Z3703⟩,⟨(R u65 Z443 65),(R Z1498 u125 125),(R (R Z2616 u55 55) u59 59),Z3884⟩,⟨(R u15 Z735 15),Z1791,(R (R Z2933 u59 59) u61 61),(R Z4026 u23 23)⟩,⟨(R u18 Z973 18),(R u104 Z2055 104),Z3318,(R Z4137 u56 56)⟩⟩,⟨⟨(R u65 Z130 65),Z1337,(R (R Z2328 u111 111) u125 125),Z3760⟩,⟨(R u15 Z525 15),Z1547,Z2679,(R Z3924 u29 29)⟩,⟨Z791,Z1866,Z2978,Z4045⟩,⟨Z1053,Z2093,Z3462,(R Z4164 u56 56)⟩⟩,⟨⟨(R u65 Z238 65),Z1394,(R u63 Z2390 63),Z3808⟩,⟨Z590,(R u95 Z1635 95),Z2736,Z3952⟩,⟨(R u18 (R u1 Z833 1) 18),Z1905,Z3071,(R Z4064 u29 29)⟩,⟨(R u82 Z1113 82),(R u34 Z2128 34),Z3560,(R u82 Z1113 82)⟩⟩,⟨⟨Z342,Z1436,Z2499,Z3854⟩,⟨Z652,Z1746,Z2787,Z4007⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u104 Z1985 104),(R Z3200 u61 61),(R Z4110 u56 56)⟩,⟨Z1223,Z2211,Z3635,Z1223⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1299 18),Z2283,Z3719⟩,⟨(R u65 Z450 65),Z1514,Z2636,Z3896⟩,⟨(R (R u15 Z750 15) u31 31),(R Z1796 u97 97),Z2947,(R Z4031 u23 23)⟩,⟨(R u18 Z985 18),(R u104 Z2060 104),Z3325,(R Z4145 u56 56)⟩⟩,⟨⟨Z194,Z1349,Z2333,Z3765⟩,⟨(R u15 Z531 15),(R u127 (R u95 Z1583 95) 127),Z2690,Z3930⟩,⟨Z797,Z1877,Z2994,(R Z4050 u29 29)⟩,⟨Z1070,Z2102,Z3467,Z1070⟩⟩,⟨⟨(R Z296 u66 66),Z1401,(R u63 (R u15 Z2398 15) 63),Z3816⟩,⟨(R Z613 u108 108),(R u34 (R u1 Z1663 1) 34),(R Z2749 u119 119),(R Z3981 u23 23)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u104 (R u98 Z1932 98) 104),(R Z3094 u59 59),Z4070⟩,⟨(R u82 Z1121 82),(R u98 Z2152 98),Z3575,(R u82 Z1121 82)⟩⟩,⟨⟨(R u104 Z399 104),Z1440,Z2525,Z3861⟩,⟨Z664,Z1763,Z2794,Z4013⟩,⟨(R Z938 u23 23),(R u104 Z2040 104),(R (R Z3225 u125 125) u128 128),Z4115⟩,⟨Z1228,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3642,Z1228⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1319 82),(R Z2300 u61 61),Z3733⟩,⟨(R Z509 u66 66),Z1533,(R (R Z2645 u119 119) u123 123),(R Z3902 u29 29)⟩,⟨(R u15 Z780 15),(R u34 Z1813 34),(R (R Z2960 u123 123) u125 125),Z4035⟩,⟨(R u82 Z1007 82),Z2076,Z3335,(R Z4154 u56 56)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1367 u31 31) u59 59),Z2342,Z3791⟩,⟨Z554,(R u127 (R u95 Z1594 95) 127),(R Z2699 u114 114),Z3939⟩,⟨Z819,Z1887,Z3001,(R Z4055 u29 29)⟩,⟨(R u18 Z1083 18),(R Z2112 u97 97),Z3493,(R u18 Z1083 18)⟩⟩,⟨⟨(R u15 Z305 15),Z1412,Z2435,Z3835⟩,⟨(R Z617 u108 108),(R u34 Z1719 34),Z2761,(R Z3985 u29 29)⟩,⟨(R u18 Z891 18),(R u104 (R u98 Z1944 98) 104),(R (R Z3119 u123 123) u128 128),Z4076⟩,⟨(R Z1178 u119 119),Z2172,Z3613,(R Z1178 u119 119)⟩⟩,⟨⟨(R u1 Z420 1),Z1445,(R u34 (R u18 Z2551 18) 34),Z3874⟩,⟨Z694,Z1769,(R Z2805 u114 114),(R Z4017 u23 23)⟩,⟨Z953,(R u104 Z2044 104),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4123⟩,⟨(R Z1256 u29 29),Z2228,Z3665,(R Z1256 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1274,Z2233,Z3686⟩,⟨(R u65 Z437 65),(R u95 Z1485 95),Z2597,Z3881⟩,⟨(R Z722 u110 110),Z1781,Z2912,(R Z4023 u23 23)⟩,⟨Z967,(R u104 Z2052 104),(R u63 Z3271 63),Z4132⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1329 82),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3756⟩,⟨(R u15 Z519 15),Z1542,(R Z2670 u56 56),Z3917⟩,⟨(R u15 Z785 15),Z1852,Z2968,Z4041⟩,⟨Z1021,Z2088,Z3445,Z4161⟩⟩,⟨⟨(R u65 Z231 65),(R u95 Z1379 95),Z2354,Z3803⟩,⟨(R Z564 u79 79),(R Z1630 u31 31),(R (R Z2726 u55 55) u61 61),Z3946⟩,⟨(R Z824 u79 79),(R Z1900 u97 97),(R Z3015 u114 114),(R (R Z4061 u29 29) u56 56)⟩,⟨(R u82 Z1103 82),(R u34 Z2119 34),Z3524,(R u82 Z1103 82)⟩⟩,⟨⟨Z332,Z1430,(R Z2460 u40 40),Z3842⟩,⟨(R Z643 u29 29),(R u98 Z1736 98),Z2781,Z3998⟩,⟨(R u82 Z906 82),(R (R Z1982 u40 40) u55 55),Z3194,Z4103⟩,⟨Z1212,(R Z2193 u59 59),Z3620,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1288,Z2242,Z3706⟩,⟨(R u65 Z446 65),Z1500,(R (R Z2619 u55 55) u59 59),Z3885⟩,⟨(R (R u15 Z747 15) u31 31),Z1792,(R (R Z2934 u59 59) u61 61),(R Z4028 u23 23)⟩,⟨(R u18 Z974 18),(R u104 Z2056 104),Z3321,Z4138⟩⟩,⟨⟨Z172,Z1341,Z2330,Z3762⟩,⟨Z528,Z1548,Z2680,Z3925⟩,⟨Z792,Z1867,Z2990,(R Z4046 u56 56)⟩,⟨Z1058,Z2094,Z3463,Z4165⟩⟩,⟨⟨(R u65 Z239 65),Z1395,(R u63 (R u15 Z2392 15) 63),Z3809⟩,⟨Z592,(R u95 Z1638 95),Z2745,(R Z3957 u56 56)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1910 34),Z3085,Z4067⟩,⟨(R u82 Z1115 82),(R u34 Z2134 34),Z3561,(R u82 Z1115 82)⟩⟩,⟨⟨Z345,Z1437,Z2511,Z3858⟩,⟨Z653,Z1751,Z2788,Z4008⟩,⟨Z917,(R u104 Z1988 104),(R Z3201 u61 61),Z4112⟩,⟨Z1224,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3637,Z1224⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u18 Z1303 18),Z2285,Z3721⟩,⟨(R u65 Z452 65),Z1515,(R (R Z2641 u119 119) u123 123),Z3899⟩,⟨Z777,Z1799,Z2948,(R Z4032 u23 23)⟩,⟨(R u82 Z997 82),(R u104 Z2063 104),Z3327,Z4149⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1363 u31 31) u59 59),Z2337,Z3773⟩,⟨Z542,(R u127 (R u95 Z1586 95) 127),Z2691,Z3931⟩,⟨Z814,Z1880,Z2995,(R Z4051 u29 29)⟩,⟨Z1071,Z2103,Z3488,Z1071⟩⟩,⟨⟨(R Z298 u66 66),Z1403,(R u63 Z2399 63),Z3823⟩,⟨(R Z614 u108 108),(R u34 (R u1 Z1666 1) 34),(R (R Z2750 u119 119) u125 125),(R Z3982 u23 23)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1937 98),(R Z3096 u59 59),Z4073⟩,⟨Z1126,(R u98 Z2163 98),Z3578,Z1126⟩⟩,⟨⟨Z400,Z1441,(R (R Z2537 u97 97) u114 114),Z3866⟩,⟨(R Z665 u79 79),Z1764,(R Z2800 u114 114),Z4014⟩,⟨Z949,(R u104 Z2041 104),(R (R (R Z3226 u110 110) u125 125) u128 128),Z4118⟩,⟨Z1234,Z2224,Z3644,Z1234⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1322 82),(R Z2302 u61 61),Z3735⟩,⟨(R Z510 u66 66),Z1535,(R (R Z2646 u119 119) u123 123),Z3903⟩,⟨(R u15 Z781 15),(R Z1824 u40 40),(R (R Z2961 u123 123) u125 125),Z4036⟩,⟨(R u82 Z1009 82),Z2077,Z3337,Z4156⟩⟩,⟨⟨(R u1 Z212 1),(R u95 Z1368 95),Z2343,Z3793⟩,⟨Z558,(R u127 (R u95 Z1597 95) 127),Z2700,Z3942⟩,⟨Z820,Z1892,Z3003,(R Z4056 u29 29)⟩,⟨(R u18 Z1087 18),(R Z2114 u97 97),Z3495,(R u18 Z1087 18)⟩⟩,⟨⟨(R u15 Z309 15),Z1413,Z2448,Z3837⟩,⟨Z618,(R u34 Z1720 34),Z2762,(R Z3986 u29 29)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1958,(R (R (R Z3120 u108 108) u123 123) u128 128),Z4077⟩,⟨Z1182,Z2174,Z3614,Z1182⟩⟩,⟨⟨(R u1 Z421 1),(R u95 Z1474 95),(R u34 (R u18 Z2557 18) 34),Z3875⟩,⟨Z695,Z1770,(R u104 Z2897 104),(R (R Z4018 u23 23) u29 29)⟩,⟨Z962,(R u104 Z2045 104),(R u63 Z3265 63),Z4124⟩,⟨(R Z1260 u29 29),Z2229,Z3680,(R Z1260 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1277,Z2235,Z3688⟩,⟨(R u65 Z440 65),(R u95 Z1487 95),Z2604,Z3882⟩,⟨(R u15 Z726 15),Z1789,Z2920,(R Z4024 u23 23)⟩,⟨Z969,(R u104 Z2053 104),(R u63 Z3274 63),Z4135⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1332 82),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3758⟩,⟨Z522,Z1545,(R Z2673 u56 56),(R Z3922 u23 23)⟩,⟨(R u15 Z786 15),Z1854,Z2969,Z4042⟩,⟨Z1023,Z2089,Z3451,(R Z4162 u56 56)⟩⟩,⟨⟨(R u65 Z232 65),Z1381,Z2355,Z3805⟩,⟨Z571,(R Z1631 u31 31),Z2732,Z3949⟩,⟨(R Z827 u79 79),(R Z1901 u97 97),(R Z3016 u114 114),(R Z4062 u29 29)⟩,⟨(R u82 Z1107 82),(R u34 Z2122 34),Z3546,(R u82 Z1107 82)⟩⟩,⟨⟨Z333,Z1432,(R (R (R (R Z2484 u108 108) u110 110) u111 111) u128 128),Z3847⟩,⟨Z650,(R u98 Z1739 98),Z2782,Z4000⟩,⟨(R u82 Z907 82),(R (R Z1983 u40 40) u55 55),(R Z3198 u61 61),Z4104⟩,⟨Z1214,(R Z2195 u59 59),Z3632,Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z1293 18),Z2276,Z3716⟩,⟨(R u65 Z447 65),Z1512,(R (R Z2620 u55 55) u59 59),Z3886⟩,⟨(R (R u15 Z748 15) u31 31),(R Z1794 u97 97),(R (R Z2938 u59 59) u61 61),(R Z4029 u23 23)⟩,⟨(R u18 Z982 18),(R u104 Z2057 104),Z3323,Z4139⟩⟩,⟨⟨Z185,Z1343,Z2331,Z3763⟩,⟨(R u15 Z529 15),Z1549,Z2681,Z3928⟩,⟨Z793,Z1868,Z2991,Z4048⟩,⟨Z1065,Z2096,Z3464,Z4166⟩⟩,⟨⟨Z275,Z1399,(R u63 Z2394 63),Z3810⟩,⟨Z597,Z1644,(R (R Z2747 u119 119) u125 125),Z3959⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1922 34),(R Z3092 u59 59),Z4068⟩,⟨(R u82 Z1119 82),(R u34 Z2137 34),Z3572,(R u82 Z1119 82)⟩⟩,⟨⟨(R Z348 u79 79),Z1438,Z2512,Z3859⟩,⟨Z654,Z1752,Z2789,(R Z4009 u56 56)⟩,⟨Z926,(R (R Z2010 u111 111) u119 119),Z3221,Z4113⟩,⟨Z1226,(R (R Z2218 u108 108) u111 111),Z3639,Z1226⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1305 18),(R Z2297 u61 61),Z3722⟩,⟨Z486,Z1516,(R (R Z2642 u119 119) u123 123),(R Z3900 u23 23)⟩,⟨(R u15 Z778 15),(R u34 Z1801 34),Z2958,(R Z4033 u23 23)⟩,⟨(R u82 Z998 82),Z2064,Z3328,Z4151⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1364 u31 31) u59 59),Z2339,Z3787⟩,⟨Z547,(R u127 (R u95 Z1588 95) 127),(R Z2696 u114 114),(R Z3936 u56 56)⟩,⟨Z816,Z1881,Z2997,(R Z4053 u29 29)⟩,⟨Z1074,Z2106,Z3489,Z1074⟩⟩,⟨⟨Z300,Z1404,(R u63 (R u15 Z2401 15) 63),Z3830⟩,⟨(R Z615 u108 108),(R u34 (R u1 Z1668 1) 34),(R (R Z2752 u119 119) u125 125),Z3983⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1938 98),Z3112,Z4074⟩,⟨(R u95 Z1157 95),(R (R Z2166 u108 108) u110 110),Z3579,(R u95 Z1157 95)⟩⟩,⟨⟨(R u1 Z411 1),Z1442,(R (R Z2538 u97 97) u114 114),Z3868⟩,⟨(R Z670 u79 79),Z1765,(R Z2802 u114 114),Z4015⟩,⟨Z950,(R u104 Z2042 104),(R (R (R Z3227 u110 110) u125 125) u128 128),(R Z4120 u56 56)⟩,⟨Z1235,Z2226,Z3651,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1323 82),Z2320,Z3739⟩,⟨Z512,Z1536,Z2647,Z3909⟩,⟨(R u15 Z782 15),(R u104 (R u98 Z1826 98) 104),(R (R Z2964 u123 123) u125 125),Z4038⟩,⟨(R u82 Z1010 82),Z2080,Z3339,Z4157⟩⟩,⟨⟨(R u65 Z221 65),(R u95 Z1372 95),Z2344,Z3794⟩,⟨(R Z559 u79 79),(R u95 (R Z1600 u79 79) 95),Z2706,(R Z3943 u23 23)⟩,⟨Z821,Z1893,Z3004,(R Z4057 u29 29)⟩,⟨(R u18 Z1089 18),(R Z2115 u97 97),Z3496,(R u18 Z1089 18)⟩⟩,⟨⟨(R u15 Z315 15),Z1424,(R Z2456 u40 40),Z3839⟩,⟨(R u15 Z622 15),(R u34 Z1723 34),Z2763,Z3988⟩,⟨(R u82 Z901 82),Z1971,(R (R (R Z3122 u108 108) u123 123) u128 128),Z4078⟩,⟨Z1196,Z2179,Z3616,Z1196⟩⟩,⟨⟨(R u1 Z423 1),(R u95 Z1475 95),(R u34 (R u18 Z2560 18) 34),Z3878⟩,⟨Z698,Z1777,(R u104 Z2901 104),(R Z4019 u23 23)⟩,⟨Z963,(R u104 Z2046 104),(R u63 Z3267 63),Z4127⟩,⟨Z1265,Z2230,Z3682,Z1265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1280,Z2239,Z3697⟩,⟨(R u65 Z441 65),Z1490,(R (R Z2615 u55 55) u59 59),Z3883⟩,⟨(R u15 Z729 15),Z1790,Z2922,(R Z4025 u23 23)⟩,⟨(R u18 Z971 18),(R u104 Z2054 104),Z3317,Z4136⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1334 82),(R (R Z2327 u110 110) u125 125),Z3759⟩,⟨(R u15 Z524 15),Z1546,Z2678,Z3923⟩,⟨(R u15 Z787 15),Z1855,Z2971,Z4044⟩,⟨(R (R Z1044 u23 23) u29 29),Z2091,Z3460,(R Z4163 u56 56)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1391 u123 123),(R u63 Z2385 63),Z3806⟩,⟨Z588,(R u95 Z1634 95),Z2733,Z3951⟩,⟨(R Z828 u79 79),(R Z1903 u97 97),(R Z3017 u114 114),(R Z4063 u29 29)⟩,⟨(R u82 Z1109 82),(R u34 Z2125 34),Z3559,(R u82 Z1109 82)⟩⟩,⟨⟨Z336,Z1433,Z2488,Z3848⟩,⟨Z651,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2783,Z4006⟩,⟨(R u82 Z910 82),(R Z1984 u55 55),(R Z3199 u61 61),Z4105⟩,⟨Z1215,(R Z2196 u59 59),Z3633,Z1215⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u18 Z1297 18),Z2281,Z3718⟩,⟨(R u65 Z449 65),Z1513,Z2623,Z3895⟩,⟨(R (R u15 Z749 15) u31 31),(R Z1795 u97 97),Z2946,(R (R Z4030 u23 23) u56 56)⟩,⟨(R u18 Z983 18),(R u104 Z2059 104),Z3324,Z4140⟩⟩,⟨⟨(R Z190 u66 66),Z1344,Z2332,Z3764⟩,⟨(R u15 Z530 15),Z1550,Z2682,Z3929⟩,⟨Z796,Z1872,Z2992,Z4049⟩,⟨Z1069,Z2100,Z3465,Z4167⟩⟩,⟨⟨Z281,Z1400,(R u63 Z2396 63),Z3813⟩,⟨Z603,(R Z1658 u128 128),(R (R Z2748 u119 119) u125 125),Z3960⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1924 34),(R Z3093 u59 59),Z4069⟩,⟨(R u82 Z1120 82),(R u98 Z2151 98),Z3574,(R u82 Z1120 82)⟩⟩,⟨⟨(R u104 Z394 104),Z1439,Z2513,Z3860⟩,⟨Z663,Z1754,Z2793,(R Z4010 u56 56)⟩,⟨Z937,(R u104 Z2039 104),(R (R (R Z3224 u110 110) u125 125) u128 128),Z4114⟩,⟨Z1227,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3641,Z1227⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1316 82),(R Z2299 u61 61),Z3724⟩,⟨Z498,(R Z1525 u29 29),(R Z2643 u119 119),Z3901⟩,⟨(R u15 Z779 15),(R u34 Z1802 34),(R (R Z2959 u123 123) u125 125),(R Z4034 u29 29)⟩,⟨(R u82 Z1000 82),Z2065,Z3333,Z4153⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1366 u31 31) u59 59),Z2341,Z3789⟩,⟨Z548,(R u127 (R u95 Z1592 95) 127),(R Z2697 u114 114),Z3938⟩,⟨Z818,Z1886,Z2998,(R Z4054 u29 29)⟩,⟨Z1076,(R Z2111 u97 97),Z3491,Z1076⟩⟩,⟨⟨(R u15 Z302 15),Z1407,(R u63 (R u15 Z2402 15) 63),Z3833⟩,⟨(R Z616 u108 108),(R u34 (R u1 Z1669 1) 34),Z2753,Z3984⟩,⟨(R u82 (R u65 Z866 65) 82),(R u104 (R u98 Z1943 98) 104),(R (R (R Z3118 u108 108) u123 123) u128 128),(R Z4075 u56 56)⟩,⟨(R u95 Z1166 95),Z2170,Z3602,(R u95 Z1166 95)⟩⟩,⟨⟨(R u1 Z417 1),Z1443,(R (R Z2539 u97 97) u114 114),Z3873⟩,⟨Z671,Z1766,(R Z2804 u114 114),Z4016⟩,⟨Z952,(R u104 Z2043 104),(R (R Z3229 u110 110) u128 128),Z4122⟩,⟨Z1251,Z2227,Z3654,Z1251⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1325 82),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3745⟩,⟨(R u15 Z513 15),Z1539,Z2655,(R Z3914 u56 56)⟩,⟨(R u15 Z783 15),(R u98 Z1828 98),Z2965,Z4039⟩,⟨(R u82 Z1011 82),Z2083,Z3341,(R Z4158 u56 56)⟩⟩,⟨⟨(R u65 Z225 65),(R u95 Z1373 95),Z2345,Z3799⟩,⟨(R Z561 u79 79),Z1618,(R (R Z2721 u55 55) u61 61),Z3944⟩,⟨Z822,Z1894,Z3007,(R Z4059 u29 29)⟩,⟨(R u18 Z1094 18),(R Z2116 u97 97),Z3503,(R u18 Z1094 18)⟩⟩,⟨⟨(R u15 Z318 15),Z1427,Z2458,Z3840⟩,⟨(R u15 Z631 15),(R u34 (R Z1729 u2 2) 34),(R Z2776 u56 56),Z3994⟩,⟨(R u82 Z902 82),(R (R Z1979 u40 40) u55 55),(R (R Z3123 u108 108) u128 128),Z4081⟩,⟨Z1199,Z2185,Z3618,Z1199⟩⟩,⟨⟨(R u1 Z424 1),Z1481,(R u34 (R u18 Z2561 18) 34),Z3879⟩,⟨(R Z719 u110 110),Z1778,(R u104 Z2904 104),(R Z4020 u23 23)⟩,⟨Z964,(R u104 Z2047 104),(R u63 Z3268 63),(R Z4129 u56 56)⟩,⟨Z1268,Z2231,Z3683,Z1268⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2526287 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 1425454) (lf 141838208024582) (lf 141838208024582)) (lf 96768768688270) (lf 1728595) (lf 66528306159701)) (node (node (lf 11745222791) (lf 2064508) (lf 11745222791) (lf 11745222791)) (lf 93091568025198314593337364) (lf 136903762043093) (lf 2048222)) (node (lf 50031738707987) (lf 68723570745373) (lf 139103053652125) (lf 3522881)) (node (lf 127005875364007) (lf 5973286921) (lf 66528037642281) (lf 3408249))) (node (node (node (lf 13356032135) (lf 105565599039546) (lf 13356032135) (lf 13356032135)) (lf 132503030849709) (lf 1089988771796639890) (lf 139104664330421)) (node (lf 5570256915) (lf 12282380454) (lf 9150562459341049888920) (lf 3326211)) (node (lf 120409073868947) (lf 139100905971869) (lf 1843423) (lf 3359063)) (node (lf 11879653513) (lf 14631403723) (lf 1941613) (lf 83572547584016))) (node (node (node (lf 9597722763) (lf 133053792796736) (lf 9597722763) (lf 9597722763)) (lf 8855301943827497320592) (lf 16443449557) (lf 16712106216)) (node (lf 99516339658901) (lf 1531963) (lf 9224371956933029675210) (lf 3178789)) (node (lf 1826971) (lf 35738222010401) (lf 123709890961617) (lf 3490145)) (node (lf 1417261) (lf 14027432077) (lf 62129722695729) (lf 95667712540696))) (node (node (node (lf 95118293082253) (lf 136354072559706) (lf 95118293082253) (lf 95118293082253)) (lf 133603213615283) (lf 1777753) (lf 14020102025498824769596)) (node (lf 1761415) (lf 1126003273486385306) (lf 68725987057741) (lf 3359031)) (node (lf 1482921) (lf 14228750536) (lf 1612345848116068390) (lf 3375473)) (node (lf 15906349229) (lf 7583965201) (lf 1666395641519816754) (lf 117658213859356)))) (node (node (node (node (lf 9799024774) (lf 138550143057966) (lf 9799024774) (lf 9799024774)) (lf 35737416622125) (lf 50033618214931) (lf 13724918087124272185396)) (node (node (lf 82209907429036952849072140) (lf 136355683172466) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12685058197) (lf 136903762043081) (lf 8658067521)) (node (lf 12550643867) (lf 106115557187741) (lf 9298167940976811278492) (lf 3293509)) (node (lf 1035923583082487942) (lf 15638012103) (lf 13282196226605859799080) (lf 3375485))) (node (node (node (lf 9740205152083657170950) (lf 126456320278586) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 106114751783057) (lf 6241820755) (lf 1135043461982617780)) (node (lf 12013707411) (lf 35737953558569) (lf 51133398278171) (lf 3514795)) (node (lf 51129237069845) (lf 9298023808194401697948) (lf 1843297) (lf 3490135)) (node (lf 1400875) (lf 5436448843) (lf 1639371844329504812) (lf 102264245534736))) (node (node (node (lf 11476787339) (lf 123159664394326) (lf 11476787339) (lf 11476787339)) (lf 32439284441139) (lf 16443416725) (lf 16980599027)) (node (lf 1253523) (lf 11584834534455804051498) (lf 9224362949183415074970) (lf 3309861)) (node (lf 18143888220177) (lf 96718788228421268288241696) (lf 123709958062288) (lf 3260771)) (node (lf 4094042157) (lf 5436432399) (lf 13577380161132188991536) (lf 117657945423896))) (node (node (node (lf 918828892453707914) (lf 131956428636256) (lf 918828892453707914) (lf 918828892453707914)) (lf 133603213598867) (lf 53332287348809) (lf 139105067180253)) (node (lf 1253401) (lf 35738222026797) (lf 123709890978005) (lf 3522871)) (node (lf 30239724216359) (lf 6912925767) (lf 128108608413863) (lf 3482023)) (node (lf 26941189349415) (lf 62127843385361) (lf 138005152948435) (lf 1277980)))) (node (node (node (node (lf 4765048839) (lf 119858981978166) (lf 4765048839) (lf 4765048839)) (lf 62126769446959) (lf 120410953392339) (lf 136905641320661)) (node (lf 114910844559501) (lf 1499191) (lf 136903762026649) (lf 8657969249)) (node (lf 102814874558603) (lf 103916399599773) (lf 6510338139) (lf 3342667)) (node (lf 3288670247) (lf 15638143177) (lf 136904835915977) (lf 3506557))) (node (node (node (lf 110511187435657) (lf 136351925076026) (lf 110511187435657) (lf 110511187435657)) (lf 132504104607917) (lf 5973385237) (lf 66528305946681)) (node (lf 12013756563) (lf 66524279136297) (lf 12765570287955625000986) (lf 3244301)) (node (lf 121506572230805) (lf 4362592315) (lf 53332287299617) (lf 3490139)) (node (lf 102816082665643) (lf 5436448781) (lf 132507057627309) (lf 123154966773776))) (node (node (node (lf 13624500363) (lf 133055269191766) (lf 13624500363) (lf 13624500363)) (lf 63225610002451) (lf 1540282755513507922) (lf 16846315707)) (node (lf 1499289) (lf 103916399648939) (lf 53332555817037) (lf 3440943)) (node (lf 53328528777233) (lf 12953551024) (lf 23757471843) (lf 3424615)) (node (lf 11879686315) (lf 1504253957554880526) (lf 132506990739664) (lf 1245208))) (node (node (node (lf 3154239499) (lf 1884262) (lf 3154239499) (lf 3154239499)) (lf 1482805) (lf 48934106505241) (lf 1139548161054703804)) (node (lf 10330573028833030774792) (lf 68723570860077) (lf 139103053766869) (lf 3522875)) (node (lf 56628003266567) (lf 126457260597382) (lf 1044962122311188646) (lf 3424627)) (node (lf 11142112670088899674126) (lf 132505178579089) (lf 138005018599603) (lf 138548935098396)))) (node (node (node (node (lf 11208351879) (lf 131953610063926) (lf 11208351879) (lf 11208351879)) (lf 62126769446953) (lf 133605092909203) (lf 134706483601589)) (node (lf 936845489248256140) (lf 1396149973103861810) (lf 136903761928345) (lf 3187075)) (node (lf 14698111123) (lf 139101174472885) (lf 778331) (lf 3457359)) (node (lf 7046897705) (lf 6107537483) (lf 136904835670185) (lf 3441023))) (node (node (node (lf 1138699) (lf 123158187999296) (lf 1138699) (lf 1138699)) (lf 132503030800529) (lf 14832804051) (lf 13872528070710125068344)) (node (lf 29139004497941) (lf 35737953443865) (lf 138003542139091) (lf 3490073)) (node (lf 990895282651873428) (lf 4228341807) (lf 106390194929471083827036192) (lf 3375457)) (node (lf 837765199746654346) (lf 14832738507) (lf 131957301805228) (lf 133050571571216))) (node (node (node (lf 95117487743115) (lf 126458467762266) (lf 95117487743115) (lf 95117487743115)) (lf 11289920815357093109778) (lf 14564384967) (lf 68727329235005)) (node (lf 1499283) (lf 138001260044443) (lf 68725718605901) (lf 3162419)) (node (lf 53330676293657) (lf 178126521466952) (lf 57731273482311) (lf 3342697)) (node (lf 12685025453) (lf 6510223433) (lf 1085497268139327664) (lf 138548666662936))) (node (node (node (lf 9731956871) (lf 138553901154406) (lf 9731956871) (lf 9731956871)) (lf 4094107701) (lf 66526963769417) (lf 1056831)) (node (lf 119307280490633) (lf 35738221912093) (lf 139103322218701) (lf 3408193)) (node (lf 96218610196615) (lf 7047028807) (lf 66528037642343) (lf 3309941)) (node (lf 97318524477583) (lf 132506252353681) (lf 1099011914909499570) (lf 117659421818926))))) (node (node (node (node (node (lf 1138823) (lf 131953073193006) (lf 1138823) (lf 1138823)) (lf 96768768655502) (lf 50033618231379) (lf 66528306159669)) (node (node (lf 783705509597364358) (lf 133057014022256) (lf 783705509597364358) (lf 783705509597364358)) (lf 12685058227) (lf 123709622509769) (lf 8658067577)) (node (lf 50031738707979) (lf 95509714816837451367415836) (lf 9298167940976811344076) (lf 3547567)) (node (lf 127005338427527) (lf 99135754527527676485877768) (lf 66527500509225) (lf 3424633))) (node (node (node (lf 13745036271623) (lf 117660227125306) (lf 13745036271623) (lf 13745036271623)) (lf 106114751783081) (lf 1089990970819895442) (lf 1135043461982863540)) (node (lf 5570453523) (lf 35737953558581) (lf 9150593986187843141784) (lf 3350935)) (node (lf 120409073868939) (lf 139100905906333) (lf 14967070935) (lf 3408215)) (node (lf 15637815465) (lf 13691871370) (lf 68727060930637) (lf 85771570872336))) (node (node (node (lf 10403029131) (lf 136352327729216) (lf 10403029131) (lf 10403029131)) (lf 8855301943827497287824) (lf 14564368533) (lf 16712106200)) (node (lf 117108525703317) (lf 33539064487979) (lf 8191345281055680184474) (lf 3195173)) (node (lf 14966546575) (lf 35738221944865) (lf 1013431976714764496) (lf 3514795)) (node (lf 3288703019) (lf 15906611405) (lf 62129722499121) (lf 100065759117336))) (node (node (node (lf 112710479126669) (lf 138553095848026) (lf 112710479126669) (lf 112710479126669)) (lf 102816619585683) (lf 53332287348821) (lf 14020102025498287898684)) (node (lf 1761463) (lf 1126002723126591642) (lf 53332555702301) (lf 3408183)) (node (lf 1482925) (lf 1630279) (lf 1612345298024710182) (lf 3408241)) (node (lf 15906218125) (lf 62128917192781) (lf 1666395641519685682) (lf 119857237147676)))) (node (node (node (node (lf 1105927) (lf 102266795671606) (lf 1105927) (lf 1105927)) (lf 62125695688749) (lf 63227757748243) (lf 13724936101522781667380)) (node (node (lf 82209907429036952849072136) (lf 138554706460786) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 16443220149) (lf 136903762043033) (lf 8658034801)) (node (lf 14698127515) (lf 139101174472891) (lf 9298154428528259072156) (lf 3342661)) (node (lf 1035927981128999046) (lf 14564335817) (lf 136905372803303) (lf 3391869))) (node (node (node (lf 84122371432583) (lf 1523770) (lf 84122371432583) (lf 84122371432583)) (lf 132504104607919) (lf 7852433491) (lf 2039929)) (node (lf 1269907) (lf 35737953558553) (lf 51133398212635) (lf 3547567)) (node (lf 51131384569877) (lf 9298023808194401632412) (lf 53332555800657) (lf 3539287)) (node (lf 32438747504683) (lf 6241755211) (lf 1639378441399271468) (lf 105562780467216))) (node (node (node (lf 13624270987) (lf 126458199326806) (lf 13624270987) (lf 13624270987)) (lf 63225610018867) (lf 1761367) (lf 16980599003)) (node (lf 12282175635) (lf 11584834534455804051482) (lf 9224371956382669815962) (lf 3326245)) (node (lf 35736342732825) (lf 96718788228421268288176160) (lf 123709823844560) (lf 3309923)) (node (lf 3288702989) (lf 1504253957957566534) (lf 13577380161132188794928) (lf 119856968712216))) (node (node (node (lf 1171471) (lf 133055940280416) (lf 1171471) (lf 1171471)) (lf 837769598330101906) (lf 66526963769431) (lf 139104664527037)) (node (lf 48932092911641) (lf 35738222026781) (lf 123709890977997) (lf 3359035)) (node (lf 56628540153895) (lf 5839052807) (lf 127558852821190) (lf 3506545)) (node (lf 26941189349391) (lf 62128917192721) (lf 138005152948403) (lf 131951865233436)))) (node (node (node (node (lf 1122439) (lf 123157516910646) (lf 1122439) (lf 1122439)) (lf 62125695688721) (lf 133605092925651) (lf 136905641320629)) (node (lf 792713258540826760) (lf 34638441930803) (lf 136904298930377) (lf 8657969217)) (node (lf 120407060603019) (lf 139100906021037) (lf 6510338135) (lf 3391821)) (node (lf 3825541159) (lf 14564270217) (lf 136904835915945) (lf 3359103))) (node (node (node (lf 900803498022609030) (lf 138550948364346) (lf 900803498022609030) (lf 900803498022609030)) (lf 132503030833297) (lf 7852499029) (lf 66527500640313)) (node (lf 14161240211) (lf 66524279136281) (lf 12765570287955624935450) (lf 3375377)) (node (lf 121508719730837) (lf 4362592311) (lf 106390194929471084095537232) (lf 3539291)) (node (lf 96218878664843) (lf 7315628109) (lf 139104127393965) (lf 126453501706256))) (node (node (node (lf 7453250302387237781643) (lf 136353804124246) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 63225878437907) (lf 1540282755513507910) (lf 16846119099)) (node (lf 1761433) (lf 138001394393267) (lf 68725987057755) (lf 3457327)) (node (lf 53330676293661) (lf 1581244) (lf 1884387) (lf 3457383)) (node (lf 12684992683) (lf 1712209) (lf 132506990739632) (lf 131951596797976))) (node (node (node (lf 3154239495) (lf 131956831289446) (lf 3154239495) (lf 3154239495)) (lf 3825639475) (lf 66526426882073) (lf 1139548161054572732)) (node (lf 10268876937) (lf 68723570860061) (lf 139103053766861) (lf 3277117)) (node (lf 10847144907794660253702) (lf 1646665) (lf 127558852591782) (lf 3506547)) (node (lf 11142112670088899641358) (lf 132506252353737) (lf 1126034063570518226) (lf 100067235512366)))) (node (node (node (node (lf 13355835527) (lf 133053121708086) (lf 13355835527) (lf 13355835527)) (lf 62126769446929) (lf 133605361344659) (lf 139104933028053)) (node (lf 936845489248256136) (lf 1396149973103861798) (lf 9150593986187843240136) (lf 3219847)) (node (lf 12550627467) (lf 106115557073053) (lf 778327) (lf 3490127)) (node (lf 11879653543) (lf 6107521035) (lf 1080992019110232232) (lf 3473791))) (node (node (node (lf 1812045835) (lf 126456722931776) (lf 1812045835) (lf 1812045835)) (lf 132504104607889) (lf 16443416787) (lf 13872528070709319761976)) (node (lf 46731190542357) (lf 66524816023593) (lf 121510733439131) (lf 3375389)) (node (lf 990895282651873420) (lf 4228309039) (lf 123710025212121) (lf 3408225)) (node (lf 102266259734699) (lf 15906480331) (lf 138554371571884) (lf 136349106503696))) (node (node (node (lf 112709673787531) (lf 1785946) (lf 112709673787531) (lf 112709673787531)) (lf 102816619602099) (lf 14430134471) (lf 68726792364093)) (node (lf 1761427) (lf 846779546229620890) (lf 68725718605853) (lf 3309875)) (node (lf 53330676293649) (lf 1679561) (lf 57731273482279) (lf 3244397)) (node (lf 11879686285) (lf 5436416017) (lf 1990771) (lf 100066027552796))) (node (node (node (lf 96216999387271) (lf 1966192) (lf 96216999387271) (lf 96216999387271)) (lf 3825639445) (lf 53332287234073) (lf 778303)) (node (lf 118757524668552) (lf 68723839311917) (lf 123709890863261) (lf 3440961)) (node (lf 127005338443943) (lf 5973352521) (lf 66527500755017) (lf 3342709)) (node (lf 96218744414351) (lf 1080987069898653896) (lf 1126033512673722546) (lf 119858445107246))))) (node (node (node (node (node (lf 1204359) (lf 133052584837166) (lf 1204359) (lf 1204359)) (lf 96218677297294) (lf 63227623530515) (lf 68727597867093)) (node (node (lf 44532435656719) (lf 136355548954736) (lf 44532435656719) (lf 44532435656719)) (lf 12148170901) (lf 136904298930391) (lf 8658067569)) (node (lf 10537361555) (lf 106115557187765) (lf 8265136760400524181660) (lf 3178821)) (node (lf 127005875298439) (lf 14027399367) (lf 13282160193960348811304) (lf 3449251))) (node (node (node (lf 22541666230281) (lf 119859250413626) (lf 22541666230281) (lf 22541666230281)) (lf 97318524493969) (lf 1744981) (lf 1117027414004367540)) (node (lf 1220755) (lf 31339772813337) (lf 1794139) (lf 3449251)) (node (lf 8043618171440365453450) (lf 7084401006900703232156) (lf 1827035) (lf 3424599)) (node (lf 15637749897) (lf 14631395466) (lf 68727060930605) (lf 95667175669776))) (node (node (node (lf 11476770955) (lf 138551351017536) (lf 11476770955) (lf 11476770955)) (lf 8855301943827363070096) (lf 16443482325) (lf 16712007896)) (node (lf 954862087250813074) (lf 33539064487963) (lf 9224371956933029675162) (lf 3227941)) (node (lf 1826959) (lf 35737953509409) (lf 123709958095064) (lf 3539297)) (node (lf 3020251149) (lf 14832738445) (lf 62129454063665) (lf 102264782405656))) (node (node (node (lf 774704907479523466) (lf 126458870415456) (lf 774704907479523466) (lf 774704907479523466)) (lf 133603213631667) (lf 66526426882133) (lf 139105067245789)) (node (lf 14429905031) (lf 1548349) (lf 68725987057693) (lf 3424567)) (node (lf 12081004712) (lf 5839069255) (lf 128108608643271) (lf 3441009)) (node (lf 8707709976289488486540) (lf 62128917192777) (lf 1666395090623021106) (lf 123155772080156)))) (node (node (node (node (lf 2617319431) (lf 105565330604086) (lf 2617319431) (lf 2617319431)) (lf 35737416622121) (lf 12470404365078758055954) (lf 13724936103172250435636)) (node (node (lf 114908697059469) (lf 138555109113976) (lf 114908697059469) (lf 114908697059469)) (lf 16443154581) (lf 136904298930389) (lf 8658034785)) (node (lf 102814874558611) (lf 103916399665309) (lf 9298167940976408625308) (lf 3424585)) (node (lf 1035927981531652230) (lf 15638077641) (lf 132506789404873) (lf 3416479))) (node (node (node (lf 92918464454791) (lf 131953878499386) (lf 92918464454791) (lf 92918464454791)) (lf 132503030849681) (lf 6241853525) (lf 66528306077785)) (node (lf 1466515) (lf 66524816023607) (lf 12765570287955625001034) (lf 3383707)) (node (lf 85837127663781805736280084) (lf 9298010295745849426076) (lf 53332555800609) (lf 3359067)) (node (lf 32438747488267) (lf 6241787981) (lf 139104396091597) (lf 117657408552976))) (node (node (node (lf 11476885643) (lf 1753174) (lf 11476885643) (lf 11476885643)) (lf 32439284424723) (lf 48934106587207) (lf 16980598971)) (node (lf 14429659283) (lf 11584834534455803985946) (lf 1810525) (lf 3162407)) (node (lf 53328528777241) (lf 96718788228421268019740704) (lf 1859683) (lf 3342691)) (node (lf 7315267629) (lf 1504253957957566478) (lf 13577380161131920359472) (lf 123155503644696))) (node (node (node (lf 1140973575) (lf 136354475212896) (lf 1140973575) (lf 1140973575)) (lf 1089971177462849682) (lf 53332287348761) (lf 139104664395965)) (node (lf 48932092846089) (lf 68723839311931) (lf 139103322218715) (lf 3391803)) (node (lf 30239724199943) (lf 127008023044231) (lf 127558852821158) (lf 3359091)) (node (lf 25841409253391) (lf 132506252353741) (lf 134706483716275) (lf 133051376877596)))) (node (node (node (node (lf 11208302727) (lf 126456051843126) (lf 11208302727) (lf 11208302727)) (lf 62126769446957) (lf 133604958691475) (lf 139104664576213)) (node (lf 936828446616682632) (lf 31339772796967) (lf 123709622395033) (lf 8657838145)) (node (lf 120409073885339) (lf 139100906021021) (lf 794719) (lf 3359055)) (node (lf 3825606697) (lf 15638012041) (lf 136905372803273) (lf 3383707))) (node (node (node (lf 900812294115631238) (lf 117660629778496) (lf 900812294115631238) (lf 900812294115631238)) (lf 106114751733905) (lf 7852433429) (lf 13872528070710125199448)) (node (lf 14161436819) (lf 35737953542169) (lf 12765570287405265141786) (lf 3490065)) (node (lf 846763051944411276) (lf 4362592303) (lf 106390194929471084095537184) (lf 3244381)) (node (lf 102815948431499) (lf 100344827939109294114947084) (lf 138554573168844) (lf 1179664))) (node (node (node (lf 9887652997286160605194) (lf 138552827412566) (lf 9887652997286160605194) (lf 9887652997286160605194)) (lf 11289668611578937106450) (lf 1540282755446358086) (lf 1135045111048782010)) (node (lf 12282175623) (lf 103916399583387) (lf 53332555816989) (lf 3506479)) (node (lf 35736342700049) (lf 12953551024) (lf 1982691) (lf 3211625)) (node (lf 11611234445) (lf 6510223437) (lf 132506990543024) (lf 133051108442136))) (node (node (node (lf 9731956875) (lf 133056342933606) (lf 9731956875) (lf 9731956875)) (lf 4094074931) (lf 66526963769429) (lf 1139548160517701820)) (node (lf 14563877013) (lf 35738221977629) (lf 139103322218709) (lf 3350935)) (node (lf 10847144912192706764806) (lf 5436416071) (lf 127008761233574) (lf 3539315)) (node (lf 97318524510375) (lf 123709085524113) (lf 1126034063570518194) (lf 102266258800686)))) (node (node (node (node (lf 1368199) (lf 136351656640566) (lf 1368199) (lf 1368199)) (lf 106114751783085) (lf 1089990970954121427) (lf 139104933028021)) (node (lf 936845489248239752) (lf 1396149973036711974) (lf 8265118743802991411352) (lf 3285391)) (node (lf 14698111115) (lf 139101174472877) (lf 15101321435) (lf 3293523)) (node (lf 11342766217) (lf 1486237360156401674) (lf 1117020816129196200) (lf 3506559))) (node (node (node (lf 5033287691) (lf 1572928) (lf 5033287691) (lf 5033287691)) (lf 8855301943827497320616) (lf 14295916693) (lf 136905641238745)) (node (lf 86321931657363) (lf 66524816023577) (lf 138003542139035) (lf 3391773)) (node (lf 8117414155484147122316) (lf 1581121) (lf 123710025212113) (lf 3440993)) (node (lf 95669055742090) (lf 14832771277) (lf 1974385) (lf 138548129792016))) (node (node (node (lf 95118293049483) (lf 131956025983066) (lf 95118293049483) (lf 95118293049483)) (lf 133602945179827) (lf 14967038151) (lf 14020102025498824900700)) (node (lf 14429905043) (lf 1126003273486450858) (lf 68725987057749) (lf 3326259)) (node (lf 160532187676712) (lf 1745097) (lf 57731273252903) (lf 3309933)) (node (lf 15906250925) (lf 7584096337) (lf 64329148424243) (lf 102265050841116))) (node (node (node (lf 11745239183) (lf 1982578) (lf 11745239183) (lf 11745239183)) (lf 7852204085) (lf 66526963769369) (lf 210015311609918)) (node (lf 1269787) (lf 68723839311901) (lf 139103322218653) (lf 3473729)) (node (lf 127005875314855) (lf 7047094345) (lf 66527500754985) (lf 3252619)) (node (lf 792729753094504590) (lf 1008921229187940496) (lf 2007157) (lf 123156980039726))))) (node (node (node (node (node (lf 1204363) (lf 136351119769646) (lf 1204363) (lf 1204363)) (lf 1450033) (lf 63228026216531) (lf 68727597867061)) (node (node (lf 44533509529617) (lf 138554572243056) (lf 44533509529617) (lf 44533509529617)) (lf 16443154611) (lf 123709622509721) (lf 8658067553)) (node (lf 10537361547) (lf 106115557187757) (lf 9298167940976811344028) (lf 3227973)) (node (lf 819750800968704134) (lf 14564270279) (lf 13282196222757367775272) (lf 3187075))) (node (node (node (lf 40134926016521) (lf 123157785346106) (lf 40134926016521) (lf 40134926016521)) (lf 132503030849705) (lf 5973385299) (lf 1135041812513849524)) (node (lf 10403094675) (lf 66524279136309) (lf 51133398278219) (lf 3482023)) (node (lf 1286173) (lf 9298023808194401697964) (lf 1827031) (lf 3473751)) (node (lf 1044931881915957384) (lf 1679437) (lf 1639378441600868396) (lf 100065222246416))) (node (node (node (lf 10403045515) (lf 119861129461846) (lf 10403045515) (lf 10403045515)) (lf 1466419) (lf 14832803989) (lf 136905574121688)) (node (lf 954862087519248530) (lf 33539064422427) (lf 9224371956933029609626) (lf 3260709)) (node (lf 14899429518) (lf 96718788228421268288241712) (lf 123709958095056) (lf 3162467)) (node (lf 7315234859) (lf 15906480269) (lf 13577380161132188991568) (lf 105563317338136))) (node (node (node (lf 918828891648401546) (lf 1835104) (lf 918828891648401546) (lf 918828891648401546)) (lf 133602945163411) (lf 48934106603545) (lf 139105067245757)) (node (lf 963870386017157254) (lf 35738222026805) (lf 105181121517887267174711324) (lf 3506487)) (node (lf 1368103) (lf 6912811079) (lf 128108608643239) (lf 3457393)) (node (lf 1433647) (lf 53331750363153) (lf 138005152948451) (lf 126454307012636)))) (node (node (node (node (lf 2617368583) (lf 117659958689846) (lf 2617368583) (lf 2617368583)) (lf 35737416622097) (lf 12470512451469814947858) (lf 139104933028083)) (node (lf 97316510998665) (lf 1098981675319574676) (lf 123709622493337) (lf 8658034753)) (node (lf 120407060603027) (lf 139100906021045) (lf 1826911) (lf 3162443)) (node (lf 1384489) (lf 14027399305) (lf 132506789404841) (lf 3441021))) (node (node (node (lf 92919001391241) (lf 133053390143546) (lf 92919001391241) (lf 92919001391241)) (lf 106114751766673) (lf 7852466261) (lf 66528306077753)) (node (lf 1728659) (lf 31339772715033) (lf 104575551798932480008470554) (lf 3293449)) (node (lf 85837127663781805736280076) (lf 9298023808193998979228) (lf 53332555735073) (lf 3391835)) (node (lf 1342097980676988938) (lf 7315529805) (lf 139104396091565) (lf 119856431841296))) (node (node (node (lf 13624369291) (lf 131955757547606) (lf 13624369291) (lf 13624369291)) (lf 63225878470707) (lf 12617996333166656897094) (lf 16846315739)) (node (lf 1253511) (lf 11584834533905444192282) (lf 53332555817045) (lf 3162411)) (node (lf 35736342732817) (lf 12953551024) (lf 23757373539) (lf 3359079)) (node (lf 7315365933) (lf 1504253957957533710) (lf 132507057856689) (lf 126454038577176))) (node (node (node (lf 3154255887) (lf 138553498501216) (lf 3154255887) (lf 3154255887)) (lf 1089973376486105234) (lf 66526426882121) (lf 1139548161054703836)) (node (lf 10330573028833030774804) (lf 33539064504349) (lf 123709890977949) (lf 3506491)) (node (lf 56628540203047) (lf 117661167575174) (lf 1044962122311188646) (lf 3391859)) (node (lf 11142112670088899674150) (lf 123709085556881) (lf 138005018599635) (lf 136349911810076)))) (node (node (node (node (lf 1171591) (lf 1490998) (lf 1171591) (lf 1171591)) (lf 35737416572945) (lf 133605361377491) (lf 139104664576181)) (node (lf 7674638247921714299016) (lf 11437260579666835947558) (lf 136904298930329) (lf 3162371)) (node (lf 12550627475) (lf 106115557138589) (lf 6376087639) (lf 3440975)) (node (lf 7046832169) (lf 1663051) (lf 136905372803241) (lf 3408255))) (node (node (node (lf 900812294652502150) (lf 119859653066816) (lf 900812294652502150) (lf 900812294652502150)) (lf 132504104607913) (lf 14564368595) (lf 13872528070710125199416)) (node (lf 1220629) (lf 66524816023605) (lf 122610379350227) (lf 3375385)) (node (lf 990878240020267148) (lf 4228341815) (lf 106390194929471084095471648) (lf 3318163)) (node (lf 102816082649227) (lf 14027432139) (lf 138554573168812) (lf 131951059927056))) (node (node (node (lf 86321394720907) (lf 123159932829786) (lf 86321394720907) (lf 86321394720907)) (lf 11289920813158069854226) (lf 14564384979) (lf 2072701)) (node (lf 14429905049) (lf 138001394393259) (lf 68725718605909) (lf 3522863)) (node (lf 53328528744465) (lf 1581232) (lf 1892455) (lf 3309929)) (node (lf 15906218155) (lf 7583965261) (lf 132506722107568) (lf 136349643374616))) (node (node (node (lf 96216999387275) (lf 136354877866086) (lf 96216999387275) (lf 96216999387275)) (lf 7852171315) (lf 53332287332377) (lf 1139544861982818492)) (node (lf 14563877001) (lf 68723839311925) (lf 123709890928797) (lf 3375425)) (node (lf 100617059377319) (lf 5973286983) (lf 1908841) (lf 3277173)) (node (lf 97318524510351) (lf 132505178546321) (lf 1126034063570387122) (lf 105564793733166)))) (node (node (node (node (lf 1630343) (lf 138550679928886) (lf 1630343) (lf 1630343)) (lf 97318524526737) (lf 981902380739747986) (lf 136905641074869)) (node (lf 3422773267) (lf 12282388647) (lf 9150593986187843240088) (lf 3293443)) (node (lf 14698373275) (lf 139101174472861) (lf 15101321431) (lf 3342675)) (node (lf 15637749927) (lf 120410282221707) (lf 1117024664621220008) (lf 3539327))) (node (node (node (lf 2885902347) (lf 131954281152576) (lf 2885902347) (lf 2885902347)) (lf 8855234388183685070992) (lf 14832836821) (lf 136905574121688)) (node (lf 99516339626131) (lf 66524279021593) (lf 122610245066907) (lf 3490077)) (node (lf 990895282651824268) (lf 35738222010417) (lf 123710025179345) (lf 3473761)) (node (lf 102266125508746) (lf 15906513101) (lf 62129722695761) (lf 85772107743256))) (node (node (node (lf 112710479093899) (lf 133055537627226) (lf 112710479093899) (lf 112710479093899)) (lf 102816485367955) (lf 999917878962176198) (lf 14020102025498824900668)) (node (lf 1499271) (lf 1126003273486450842) (lf 53332555767837) (lf 3391797)) (node (lf 1417385) (lf 1745101) (lf 1612345848116297798) (lf 3285391)) (node (lf 12684992653) (lf 6510223377) (lf 1666395641519816786) (lf 105563585773596))) (node (node (node (lf 11745222795) (lf 2031736) (lf 11745222795) (lf 11745222795)) (lf 7852236853) (lf 123709622509781) (lf 2056415)) (node (lf 50031738724379) (lf 68723570810909) (lf 139103053717661) (lf 3506497)) (node (lf 100617059360903) (lf 7047159881) (lf 66528037642313) (lf 3375481)) (node (lf 96768768688294) (lf 1080978823225868432) (lf 68727597867123) (lf 126455514972206))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x223e3d882130ff9 0x2246109821b0fed 0x22443d282110f55 0x224e1c583609123) (w 0x1d3a44ac8910b99 0x15e4436474f8f2a 0x11f43e7489790ca 0x226e3ca86f69133)) (q (w 0x2214434847d0fa5 0x1c063558700913b 0x226643b889910c9 0x1bec44fc7850f05) (w 0x228e1a686371143 0x22963c187850ec9 0xccc3f948a78b9a 0x1e1439e48a9866a))) (q (q (w 0x14e43c1c7831157 0x18d2457c639115b 0x1e4c33e48b18af2 0x1e5439c48b38d5a) (w 0x22de3ca8792916b 0x14e445cc67d0e72 0x1bae3ca86ea9177 0x22f643983eb0f65)) (q (w 0x1dfa3a9c6a70ea5 0x22fe33e88b7916e 0x167a460c38d0b3d 0xedc44948c3833e) (w 0x1e4c3ca8760876f 0x231e3be875a918b 0x1c1a464c5ab0d8a 0x16ae1ac85ab118e)))) (q (q (q (w 0x7ba35ac7430d69 0x229c45848c782de 0x232e108834c914f 0x233642e84d50fd5) (w 0x1faa467c79d0cf9 0x55c29c48d185d6 0xce43fb48d387d6 0xcc4199880a91ab)) (q (w 0x22562bc889491af 0x1fd619a83310fe9 0x14e4319c6330b99 0x1bdc39c8761069a) (w 0x236e134800891b3 0x1b0436cc7870db1 0xa5a46ec15d04ae 0xbb41a348df855a))) (q (q (w 0x5600a803691c3 0x238e0e981d70ce1 0x1a7634e86c702b9 0x15142a38437076d) (w 0x1b1e28e84c7098a 0x6ba472c1810ad9 0x1912473c6990d9e 0x183c2fb48e98916)) (q (w 0x23b60db800891d7 0x23be16f82e104c6 0x23c63c5878d0e75 0x2026404807f0011) (w 0xd2a356c6ad0f11 0x1d0c3a048f38662 0x1c6247bc6ff11eb 0x23e63cd87198ed2))))) (q (q (q (q (w 0x152247dc23706ad 0x1d0c38d48fd87e6 0x59236ac6d50e37 0x76411b88ff8632) (w 0x1b92480c35706a6 0x1e3437c46a58d4a 0x1be61a586e58f16 0x1ce4396c7950e59)) (q (w 0x1bbe35486ee9207 0x1cc2376c78d0dd9 0x1cb43c446ef8dde 0x241608380088e5b) (w 0x239c3604907820a 0x76419648e782ba 0x242e1a9890986ae 0x1b2c1ac86a30e15))) (q (q (w 0x1e663cc867c921b 0x243e27c84f506c1 0x1b4a488c18103fd 0x47400449138d4e) (w 0x1b8248bc119122b 0x228431c46e18f2a 0x246e37086f69233 0x1c9248ec6a90dcd)) (q (w 0x1e54390491f8f0a 0x1e6a490c77f0e43 0x7cc33e86d30ed2 0x1b5e35586d68da7) (w 0xd5238bc91f0e2d 0x248e18e8769843a 0x20d440782ad10a5 0x249e2798360924b)))) (q (q (q (w 0x204c407846b1039 0x24ae39087389253 0x592496c78d0f15 0x67c0b2492f8346) (w 0x20e4156886c9263 0x1d0429b49339026 0x88c0b246a98d52 0xd4c1838305126b)) (q (w 0x24e610e8164926f 0x24ee0a3811b0011 0x1a0249ec70506b1 0x1a8c365493f8a42) (w 0x9ec38586a382ba 0x45c004427b86b2 0x51a4a0c11b0d97 0x183c321494380fe))) (q (q (w 0x24e61118938928b 0xc1c1a881d105b9 0x19143098930928f 0xc140b249318c86) (w 0x1a6c361815c9293 0xb7c02682dc8d37 0xb6c328826c8d87 0x23dc1a5494b85c2)) (q (w 0x253e1dc83a2929b 0x204a4a8c33b0fed 0xd424a9c8390666 0x23240ae49558456) (w 0x255e37686e29193 0x17d24acc29d0596 0x134004495b8c1e 0x257e131800892bb)))))) (q (q (q (q (q (w 0x1c524b0c64b0d01 0xf3c39c87158f2a 0x25961f9890e92c7 0x1c8c4b3c78d0e5d) (w 0x1a24341884292d3 0x21e42c5888692d7 0x25be307863e92db 0x25c6343868310d9)) (q (w 0x21b24b9c17702c9 0x17524bac68b0d22 0x163c2b949778b5a 0xa2c497497982f6) (w 0x24be0ec86430c8a 0xc744bdc23106a9 0xd5c24b892e92fb 0x4cc063497f86a6))) (q (q (w 0xa82099c289088e 0x29409949818506 0x6044c089388267 0x26160c085729307) (w 0x21624c3c1810409 0x1fc24c4c875080e 0x1e4a4c5c2ed05d6 0x226e33e834b1136)) (q (w 0xbac3f3498d85fa 0xbf4440498f9052 0x15e42b049918fd2 0x26560db82009327) (w 0x16724cbc5b10ba1 0x26662ea85d3071a 0x22123cec7430f39 0x25d64ba88690d1a)))) (q (q (q (w 0x266e182825b05b9 0x26761c583910bad 0x201a4cfc6a70ecd 0x215a4d0c7f908d6) (w 0x268e3f2886f09b6 0xd32452c8a50c75 0x2c413649a5841e 0x26a616e89a785c2)) (q (w 0x1db23b8c7850ee1 0xefc2dd47958f2a 0x175a4d5c5d70ba6 0xd6c1df89ad8b3a) (w 0x132a4d7c9990b76 0x1b8a4a7c4c5129e 0x26ce3b789b18f1a 0x18ea356c6ad0ed9))) (q (q (w 0x36c004476d8efe 0x25024dbc0e1136b 0x6f24dcc14701c2 0x26ee16f82e303a6) (w 0x1b044dec7870d2d 0x18e24dfc15d0002 0x1e343b749c188fa 0x21fc156883c8edf)) (q (w 0x1a6434b80009387 0x1a6606c80088d2f 0x17fc2f149c581be 0x27260e881be938f) (w 0x14324e5c2050406 0xab43eb450d8872 0xcb41a849cd8556 0x5844e8c237139f))))) (q (q (q (q (w 0x47c26249d382be 0x275e28a886693ab 0x2702355c6ab0de1 0x5bc2b146f18566) (w 0x93c17188269383 0xe341fe49d9848e 0xd324edc5d30baa 0x1a9c37e49dd855a)) (q (w 0x277e10d88688d4f 0x19ca353c6a70ecd 0x17323b3c5fd05ca 0x255c14b48a5914a) (w 0x134024814692af 0x249e278892693c3 0xa624f1c4410c49 0x17f4339491b9236))) (q (q (w 0xa2c33749e5899a 0x76410049e78cea 0x66c10049e983a6 0x19bc145862493d7) (w 0x93c16549ed8cea 0x27c6100880093df 0x9b24f9c43b0841 0x168433a49f5850e)) (q (w 0x27e635582c893ef 0xa5a4fdc58d0ba1 0x111433a49fd82de 0x1c3e3c3870e93ff) (w 0x18ea500c0810011 0x83c3db4a038aee 0x79c1088a059006 0x28164488a04940f)))) (q (q (q (w 0x210a504c7210ec1 0x105c2654a0b8566 0x1e143a84a0d8c9e 0x283e27583608ea3) (w 0xd82508c04d028d 0x58c1224a13887e 0x17540d1859c848b 0x11041b0459d8ba2)) (q (w 0x11041c98360942b 0x11fc2418360942f 0x286e0ec83249433 0x1cba50ec49306c1) (w 0x124004472f9362 0x287e2748a0e9363 0x16e2510c4730c71 0x28963398a2383c2))) (q (q (w 0x57c1204a278cde 0x91c17142418486 0x28a62bb86448487 0x216a515c1a30c89) (w 0xdc04a4a2d8a32 0x28be03a8099046a 0xd6400089bd0e09 0x26f614183528e0b)) (q (w 0x9344df4a3184d6 0xa2c3144a338492 0xfcc1b04a358cda 0x28e603a8146946f) (w 0x28ee2a483bd0a89 0x28f61ad835f0942 0x51a51fc5770c81 0x9941714a418156))))))) (q (q (q (q (q (q (w 0x291618382e09487 0xd4a486c90d02b9 0x7641a9492f925e 0x146c4264a4786ae) (w 0x151c1c585449493 0x2936220866e9497 0x293e42380ff0fc1 0xcba528c4db0cc5)) (q (w 0x2112529c66d0516 0xdba52ac6870d2a 0x253429a4a57870e 0x141c1af8508929b) (w 0x14261f585388a0f 0x17ca52cc7430ed5 0x13b43394a5b888a 0x194413285fa94bb))) (q (q (w 0x29861f7854694bf 0x22de33e88b70c71 0x22e429a4a638bfe 0x299e4b3879694cb) (w 0x9601282bf01e1 0x93c258872f0531 0x1c12078c337080e 0x15ca397c3990736)) (q (w 0xe8a534c38d070a 0x13e26284c1009e 0x29ae34482fd0691 0x246634789190691) (w 0x203a536c3c30b75 0x14942938811080e 0x29c62c585d694df 0x29ce229892b0a71)))) (q (q (q (w 0x29d620484030e09 0x29de24a848f06c1 0x18ec10385770bad 0x287253cc2bd069a) (w 0xfb451b4a1d891a 0x17440ee8a6c946f 0x6cc0b24a7b8bae 0x60c0bd800914fb)) (q (w 0xa1c14582dc94ff 0x11f4456863a9503 0x194434048ad8af2 0x2a16324866e9507) (w 0x812543c4d30965 0x240c29a49eb93d6 0x29643a049038962 0x296613285f48e83))) (q (q (w 0x51a544c3430cc5 0x24743944a8b8216 0x22ac29a491d8532 0xf742e347258e4a) (w 0x5f42c7856c9157 0x2a3e1ec8538951b 0x622548c23506ad 0xc7c1a94a938336)) (q (w 0x19f43ce8728952b 0x2a5e3cb867c8f3b 0x299254cc4e514c9 0xc241a94a9b89a6) (w 0x1e2c3c68796953b 0x1e5e32e878b8cfa 0xf54385c70b06b1 0x1b963728662953f))))) (q (q (q (q (w 0x1e4e3c988b50a65 0x1e7a394c7430e51 0x19f416788b58d56 0x1ba638186e89543) (w 0x1c0e33e82990f3e 0x7c22f4aa38566 0x2a9e0ac8a64954b 0xa72554c2f30595)) (q (w 0xdc422f4aab8dd2 0xf742e54aa5954a 0x2abe2428642955b 0x622558c4850a85) (w 0x14ca559c2a1003a 0xefc2a14ab588c2 0x231433e4ab78786 0x157e2bc855e918b))) (q (q (w 0x2ae639e891f08a1 0x15b255dc5930c89 0x1c1c1ac4abd82fa 0x15b4010836e8e0f) (w 0x230c2ba4abf8ad6 0x162c31f48c38ad6 0x2b0e3078a849583 0x1982562c19f0b35)) (q (w 0x9742fb4ac78bfa 0x24ac2994ac98c26 0x1c241ac4acb88a6 0x16ae0e685aa86b3) (w 0x1752384c7830c69 0x12145524acd87e2 0x1e4e3c9867c959f 0x14e2568c0790011)))) (q (q (q (w 0x1244321496392c6 0x1cc63a1873095a7 0x19f256ac1230995 0x2a1245ac2cb116a) (w 0x2b6630a8ad789ea 0x299e33e8a670961 0x2b6e2a3843f0a91 0x2b76084830905bd)) (q (w 0x174256fc5770ba5 0x23e433e4ae18b16 0x246615e891891f3 0xd32571c363079d) (w 0x741504ae58556 0x560ce801495cf 0x2812506c5231419 0x111451a4a05867a))) (q (q (w 0x2ba62908a3a946b 0x22c2558c51f1561 0x1a3437848b18d16 0x2bae2908a388de3) (w 0x2a1a52ec64b14b9 0x1a444694a878a22 0x238619888e091a7 0x142246fc33311bd)) (q (w 0xcdc4ac45098d22 0x29ce2898a7292b3 0x2a6a4a6c6951299 0x144c5654a9b8a22) (w 0x240e28889029597 0x22b2576c6891319 0x1a3c46c48ad8d1a 0x1a7e34f800091b3)))))) (q (q (q (q (q (w 0x572000c6a10001 0x1b140ae46a18d82 0x576364815c8d83 0xe0a140c6df0501) (w 0x1c4c1da43838e1a 0x1b163cf867c876b 0x1af233ec79b0cf9 0x1e3414046bd8f1a)) (q (w 0xed63c683b48503 0x1ae21c1c7850705 0x1d0c35f46b98e86 0x1b263c387468d7f) (w 0x1b3a366c7870d99 0x1df436046cf8f0e 0x1b7e3be87068d83 0x1aba383c75f0e91))) (q (q (w 0x1cdc38e46af8e6e 0x1a7e39b869e8e1b 0x1b721acc73706b1 0x1bd400046dd8dea) (w 0x1bd634488e08003 0x2a6a389c68b1129 0x145c078471d8d0e 0x11bc232835881e3)) (q (w 0xf4c1f787128e6f 0x1d0e3a585508e27 0x16ec0ee815f1359 0x1d2607f8aa88e8f) (w 0x172432f833f0c6d 0x22cc4cf892d0efe 0xd223afc67d152e 0xf0c2ea477d85d6)))) (q (q (q (w 0x15ec2be890c8f0b 0x1e1e00b80e68afb 0x26ea3c6c04d0379 0x1bda3cdc0070166) (w 0x1a7c36d479f9166 0x18e449084508db7 0x238621c8a5a912b 0x24862fa843b0bf5)) (q (w 0x17442eb81dd0b75 0x28965128ad6935b 0x1a8a52dc10905bd 0x7c52b4a9b85f6) (w 0x2b5e3088ac09553 0x2bbe1b583650e09 0x41c0a38041026d 0x2bce18d835495e3))) (q (q (w 0x107a57ac967152d 0x2d420f4af7815e 0x29414480c495f3 0x298257dc1370276) (w 0x1240de4afd89f6 0x2c063cf834c95ff 0x2c0e1a688a10c75 0x17da582c23102c9)) (q (w 0x59c2b94b078802 0x492584c3630aee 0x162c53d4b0b800a 0x3f420084c4961b) (w 0x2c462468ad6961f 0xd22589c92d0cc1 0x1cb42584b158e02 0x2c5e3c486608e5b))))) (q (q (q (q (w 0xbcc07f872d0cc1 0x1d242ee84b08e5b 0x1be43304b198cc2 0x1be62ff84db05fa) (w 0x225258dc0190011 0x8dc0b248958566 0xc1458fc357163b 0xdac1b2872e9643)) (q (w 0x2c961ac87569647 0x1dfc1a487670c71 0x2c9e39587210e02 0x1d762d483590eb9) (w 0x1d542c24b29839e 0x13a596c69b1657 0x136c3964b2f8a3a 0x2cc618b81648e5b))) (q (q (w 0x2432599c23503b2 0x173259ac5a50b46 0x18be3178357040e 0xd5c1a981d9047d) (w 0x1dfc317863a966f 0x18be3bf86350ec2 0x8c459cc30706a9 0x2cf630d8a269677)) (q (w 0x2afa59fc61b0cdd 0x17f43214b418b16 0x136c07f8b189687 0xd3435385cc9633) (w 0x4ec05380c4968b 0xdac3824b47827e 0x2d2e0ec81649693 0xd825a6c3dd0f25)))) (q (q (q (w 0x19d45a7c4ff0a02 0x2d4e2a685e496a3 0x592526c43f1499 0x27b25aac2390466) (w 0x5641a44a4d949a 0x117c057842296af 0x16a63ad85a896b3 0x17825adc58d0ad5)) (q (w 0x8ec1aa4b5d8a9a 0xe241c285d096bf 0x17541c685d296c3 0x2d9611d85d696c7) (w 0x182a5b3c36b08a5 0x2da631a863b04fa 0x26b25b5c6170be9 0xe8a5b6c35b0b1a))) (q (q (w 0x9740b24b6f8776 0x2dce0cd816496e3 0x5925bac0af0011 0x1cd42734b77846a) (w 0x28c20644e78dbe 0x153a206c5e10bbe 0xf41ce46df8e96 0x16aa01ec3cf0796)) (q (w 0x15e42e385cd0766 0x16ae3518758873b 0x1cd633088f10a69 0x1d2e1a488f70a69) (w 0x1d662ba83890ad9 0x2de617183130379 0x174255ccab90a69 0xa0c1364b7b87a6)))))))) (q (q (q (q (q (q (q (w 0xd325bec2e305c2 0x4441704b7f8dee 0x131c05984209703 0x2e1651b85469707) (w 0x2e1e10c82bb0de9 0x2e26176879f11e5 0x19825c5c369089d 0x2d43cd46318c62)) (q (w 0x2e3617286608f37 0x4ce1a9813301f5 0xf5e1eb85a30b8d 0x147c5c2847f0a89) (w 0xd741c28b588b8f 0x2e4620085e2971f 0x2cc5c9c3a3098d 0x13e0278421000e))) (q (q (w 0xa825cac5fd116d 0x2940634b9784ca 0xc4c0b240c781f6 0x22dc3b383489733) (w 0x2e7611d83569737 0x24f25cfc5fd0c81 0x233a387c03d0e1e 0x2c942c34ba18d52)) (q (w 0x2e8e0108186964b 0x15aa5d2c5ad0cdd 0x190a5d1c56d1746 0x2ea65328ba788c2) (w 0xd825d5c59506c1 0x2afa240c4890902 0xd825d6c56b070e 0xd5a5d7c4990922)))) (q (q (q (w 0x2ec61a98b339666 0x224a5d9c58b0c89 0x1912449c43f077a 0x2e0c2604bb58b2a) (w 0x2ede17683489707 0x23ca5dcc10f0989 0x18743204bbb85da 0x2efe1878672977b)) (q (w 0xa2c3134bc18c3a 0x2f1619186749787 0x2f1e2cd81610c4d 0x592354c3d30d51) (w 0x25325e4c3210646 0xf4c2eb4bcb85da 0x2f3e2038b8a979b 0xf4c2ea4bd18f3a))) (q (q (w 0x2f56309864297a7 0x16c45ebc2330bb1 0x2f6e1c58b6c97b3 0x19ca5eec8f70a71) (w 0x23d429c4bdf83c2 0x2f8e13282de97c3 0x2f9630982610bed 0x19c25f3c0610125)) (q (w 0x16b45614be98b5e 0x2be42fa4beb86c2 0x9945594af98be6 0x2c661798b1897db) (w 0x15d25f7c1a30b35 0x6444864bf18aaa 0x2fd630d864297e7 0x6225fbc43b06c1))))) (q (q (q (q (w 0xd825fcc5970b16 0x11b42284bfb8c36 0x2cf659e836097fb 0x14da59fcb3f06c1) (w 0xb7a5ffc3eb02a2 0x33c0044c01815a 0x301614582de9807 0x1982603c5fd0c8d)) (q (w 0x1e0c29a4c098bfe 0x23fe18e88fe8f07 0x1a8a605c35d0a09 0xa62606c2150432) (w 0x9cc46e4c0f8bba 0x304600c818691bb 0x304e1ac87790c11 0x15ca60ac3d30a65))) (q (q (w 0x1cc42594c178aee 0x18442f94c19919e 0x30761dd85d09837 0x2e3260fc1dd02c9) (w 0x154c4704b8d8bfa 0xd6c1af849a9843 0x126e1c8849a9847 0x26b21ddc3bb0e8d)) (q (w 0xeec2ce4747983a 0x167613482e28777 0x2e3616f8b8d0bed 0x14e260ec3590ef1) (w 0x106c5dc4c2588d6 0x10dc2114bb98c9e 0x15ac1c888c2984f 0x1c2638485389187)))) (q (q (q (w 0x27b2614c7290ee5 0x5924f6c35f0b5a 0x66c0c34c2b8b5e 0x19bc1df8a22985b) (w 0xadc3514a238ce6 0x30c61af85b8985f 0x14e431d85c50699 0x22cc47a889f0dee)) (q (w 0x1732619c8cf0f32 0x1d061f585090e82 0x114261ac31b02c9 0x101c2274c37880e) (w 0x236e46d82de9873 0xd4a61dc64d0d01 0x18743214c3d91fe 0x310630e8672987f))) (q (q (w 0x243a621c44506c1 0x31162a485470926 0xb32623c2311639 0xf0c2e84c498d56) (w 0x162c2b54c4b86c2 0x313e31e85d0989b 0x189a628c5ad0cde 0x31563208c538882)) (q (w 0x315e27281510e69 0x952453c579114d 0x177c2f084050526 0x1a843a686d90a9e) (w 0x2cd212acb350d46 0x952149c6070c0a 0xbfc17985810afe 0x18e431a88b10602)))))) (q (q (q (q (q (w 0x19e42ff86610cba 0x1cec49687390f2a 0x18ea12ac73d113e 0xbfe33c8581057e) (w 0x1fe2180c0ff0961 0x15dc2e6440588da 0x198414986628db3 0x2dd600e8b7498b3)) (q (w 0x2dca62dc0750011 0x134c5e54c5d8506 0xec4218827a9797 0x4bc09681950396) (w 0x72e15e881c825f 0x24a423e80d30f85 0x1bd21d8c529103a 0xbcc33144318f3e))) (q (q (w 0x15fc2c08b3498bf 0x1b963728bba98c3 0x1d2e23e82bd0e95 0xc44631c30d02c9) (w 0xadc17b834898cb 0xd2413e866098cf 0x8343504c6985ee 0x13dc1b04c6b8412)) (q (w 0xad41a44c6d89f6 0xfc44bb42b585ce 0x824106815c92ef 0xb8414182e298df) (w 0x640fc8c2c98e3 0x31ce26a8902985b 0x31d622084370be5 0x132263bc07b0405)))) (q (q (q (w 0x139440887db021e 0x884100410f89a6 0x31e621b841e8993 0x31ee4f5818b0409) (w 0x283a63ec2830ce5 0x5ec2b64a0f887e 0x320644f863498ff 0x1484641c109028d)) (q (w 0x321e057894e990b 0xb7257bc43715ed 0xd742514c8984c2 0x30745b4449f893e) (w 0x2b400b89b08947 0x26c60a382df05c2 0xd4a598c31b1661 0x8bc5794b69862e))) (q (q (w 0x307613482de95e7 0x2c0e10885791605 0x29e09d80a7027d 0x17d2645c19f0315) (w 0x7fa646c2610c26 0xc1c4a44c8f82f6 0xb8405882dc9293 0x324e0ec85d49923)) (q (w 0x4dc09c81df00cd 0x24cc24587cc992b 0x2f1c3214c978556 0x2dd422f4bc78c8a) (w 0x57c110899896eb 0x2b563298ad49933 0xcba64dc6d703e1 0x2264ec1d90506))))) (q (q (q (q (w 0x2b40044c9f81c2 0x17cc143826a9943 0x75c0b24ca38bf6 0x329e02689ca994b) (w 0x17ea654c4170bf5 0x32ae20b85f3050e 0x105c655826b0bf5 0x32b60db8b7c9957)) (q (w 0x61a657c98b1055 0x32c62b58575033e 0x23ca659c1590f95 0x204a65ac2eb029e) (w 0x255c1654c97992e 0xb8c182826c92af 0x15ca65bc65305c2 0x4740a34cb98722))) (q (q (w 0x32ae3278caa9977 0x141265ec6490d01 0x93c2f14cbf8786 0x90e0d482429983) (w 0x7ba661c76f0bc5 0x93c14b4cc58dae 0x2b961088ae4998f 0x332614b81e90591)) (q (w 0x2f0a665c06f03e5 0x6c2ba4ccd8cda 0x17fc31b4ccf8032 0x334e32982e099a3) (w 0x335610782ed0695 0xb7a66bc1f31001 0x10e42634b7996f2 0x39a66ccad50842)))) (q (q (q (w 0x328266dc003000e 0x108266ec2a101be 0x5bc4324cdf8872 0x338e2fb886a99c3) (w 0x273a672c58b0ad9 0x6240b0815f0336 0x2cda4e7c2a101be 0x143c3404ce78346)) (q (w 0x33ae2d9867499d3 0x1552676cc610cc5 0x7940b24cef8bb6 0x19343078a5899e3) (w 0x33d62ca85d099e7 0x173267bc369079d 0x25444064cf987c2 0xd5c19748a99152))) (q (q (w 0x33844094951826e 0x33ee17e87e499c3 0x14d24fec9fd1001 0x1a444554cfd89ca) (w 0xbb44fc86c49157 0x33fe0e981be93f3 0x194c1714d0183fe 0x11c58d4d03823e)) (q (w 0x280258dc20103fe 0xcec40b4d0580fe 0x6c40b24d079002 0x342e47682e09a13) (w 0x34361708c911635 0x88458d4d0f8362 0x80c0d98a009a23 0x18e2500c22103fe))))))) (q (q (q (q (q (q (w 0x74c16f4d138f06 0x23544104d1585c6 0x345e3ac836e91ab 0x20ec68cc3691069) (w 0x34662938d189a37 0x15d2396c4070e59 0x329c1024d1d86c6 0x347e18989a8994f)) (q (w 0x17dc690c439083d 0x1892691c5270ce6 0x16bc64c49ff93fe 0x349e04089ca9a4b) (w 0x34a60d889e905c1 0x131a2b8c5550ae1 0x27fc3114d2b8ca6 0x134c26a87f08c47))) (q (q (w 0x34b619a880093ff 0x2002697c1b11001 0x11f43df4d318672 0x11f43e54d338fde) (w 0x1fd446a4d3590c2 0x235651b85d68feb 0x258a69bc5550ad9 0x258e33d867907be)) (q (w 0x22b269cc7530ac1 0x1ff4401815707d6 0x201c3e087a50ffe 0x208419b880c8f4b) (w 0xcdc40b480791ae 0x209c26a87dc9a77 0x151c1e0813e9a7b 0xccc41e4d3f89f6)))) (q (q (q (w 0x14e26a1c8171a83 0x351e2308d4587be 0x36c2938d051371 0x2b4603a8ad09373) (w 0x20f26a4cd2d1079 0x47c6694d4b866a 0x30763288c1c99a7 0x27fc3f184e510c5)) (q (w 0x1ef42ff87b89a9b 0x19ec33c8d129a9f 0x51c02482e09aa3 0x28ec2854d538236) (w 0x6f416d4d558a8a 0x35660e881649aaf 0x252a6adc60f0ce1 0x30da6aec2db015a))) (q (q (w 0xf0403447258e4a 0x2ae26afc0930136 0xd4a55cc67b0cf2 0x358e0b28d61860a) (w 0x359668389371a85 0x359e1cd839914e9 0x3594040801d0405 0x24dc1ab4d659a0e)) (q (w 0x19c41e185b89ad3 0xc2c1a94d6b8ce6 0x35be18782dc9adb 0x34a41008c5d0409) (w 0x51c33f82e105c6 0x3176683811b036e 0x226b8c941028d 0x341a62ec0c918ba))))) (q (q (q (q (w 0x31740648d739a0a 0xc1412f82da98bb 0x7dc10e822302ca 0x359462e87d09aeb) (w 0x141c111895098bb 0xc2c182806502ca 0x29405682df1a52 0x51c33f85210a4a)) (q (w 0x258a032c007022e 0xf14033495186d2 0x2ae2033c1350272 0x24e41014a6f94de) (w 0x149c18280e7003a 0x341c6b9814706a6 0x20526b2cc5d01d2 0x29ba6b9c83b0666))) (q (q (w 0x203e407881b08da 0x11b440dc4071571 0xccc41a88371082 0x14844a98525101e) (w 0x29be6b28d42901f 0xd5249bc9371635 0x24dc16a8d6583ea 0x81416a8352926f)) (q (w 0x81216ac143126e 0x17f458349378102 0x24dc16c8680960f 0x341c16a8009003a) (w 0xb566a18a6f0236 0x204449bc333106d 0xd5c114806494df 0x1966a18d0705aa)))) (q (q (q (w 0x35de4228333103d 0x203c29b88f11719 0x19ec33c83df02ae 0x23c629089530cfe) (w 0x2e363d383330f55 0x133408784d3126d 0x34642368aca821f 0x17ec4078159106a)) (q (w 0x26c6b9855307a6 0x894101819d02f6 0x35dc08788f1171a 0xc54186895302ca) (w 0xb7c1d2806515ba 0x149405780ad1a52 0x19e40a3867f0a42 0x45c0038c5d1a0e))) (q (q (w 0x321a032c2d501b6 0x142a087c0070a4a 0xd520cec35b06ba 0x35344d141f783ee) (w 0x203e0ce8a4a874b 0x341c0328d7506ad 0x19616a81171a86 0x307432880b30bed)) (q (w 0x23c63268d6a85ab 0x80a25dc4bb1a41 0x31da49bcccf0306 0x194469b495382f2) (w 0xfbc1fa83609347 0x2e3611081649597 0x249c2824c5d844e 0x11145a783bd121e)))))) (q (q (q (q (q (w 0x34661c88ac4924f 0x191269bc6410c86 0x189c220835d158a 0x340144ac59a6e) (w 0x1abc0ae400d8702 0x22404581c5001a 0xa61af83fc801b 0xa2c540804d05bd)) (q (w 0x7fa044c67f050e 0x14da0e2c1d703ba 0x1240df438187ba 0x15e42e446af8406) (w 0xd426b9c2111503 0x28dc5b64d798616 0x249c33a4b6d86ba 0x162c2e949278ce2))) (q (q (w 0x187418786709af7 0xf4c5d04d7d8c9a 0x360651b85429aff 0x35526c1c3f706c1) (w 0x361633f8545088a 0xdc2567c51f159d 0xdc62118b59000a 0x2f2e29489d71795)) (q (w 0x31e26c3c3210ce5 0xe442cf4d898902 0x36362c9856c9b17 0x225236ac6d503e5) (w 0x58c195489588e6 0x1a3444643298652 0x19da195c97110de 0x256a4b8cb4f0646)))) (q (q (q (w 0xaac580495b8c92 0x30626c7c1590d2a 0x1ff260cc33901fe 0x11cc3e249a19342) (w 0x1da40b24d919062 0x2dd26cacb311b27 0xd5a010c0030042 0x8a41ff4b7583f2)) (q (w 0x28ec2a483570456 0x8ac1ab4d9788c2 0x366e06f80089b33 0x67425e81f9028d) (w 0xc5c18c86810542 0x59425ec3530506 0x36761a9835703b2 0x5946cfc21d06ad))) (q (q (w 0x15146ce8d969b43 0x2d2a6cbcd3b08c2 0x190c1a983570516 0x365e2908d969b3b) (w 0x368e23584730f99 0x368c3eb846d10d9 0x369e07188529b4b 0x36a6424847d0f91)) (q (w 0x369e6d28da701c6 0x34ec2308d971b3a 0x36ae11183569b2f 0xe346214d979b2e) (w 0x14842a48a3b0a8a 0x36b632186451887 0x365e1988d971079 0xffa6d7c3311079))))) (q (q (q (q (w 0x214a6d8c35d06be 0xa826d9cda51b52 0x3740044db5850e 0x13ac1cf84c281bb) (w 0x117c1c48aa49b6f 0x219c23687d09b73 0x7fa6dec84d1b77 0x2b41374dbf8092)) (q (w 0x16e433b4dc18542 0x20026e1c35f09ea 0x1fca6cbc3391b2e 0x34440347f381a2) (w 0xa2c32183b09b8b 0x1184068881302ca 0xd5c10e822306a6 0xce416087f31b8a))) (q (q (w 0xd219bcd97066e 0x4cc1118229071e 0x37142a4854506ae 0xcdc4008521019e) (w 0x365c19c82c108c2 0xce663085ca866f 0x23f23f9cdbf0405 0xa826cbc35b14ee)) (q (w 0x1792169cdc105a6 0x30a62038c371852 0x36fe0d1819f0405 0x19126e2c5971355) (w 0x356a1c4c45f0712 0x1fc4ca4d5b8c92 0x371e1b48a72932b 0x372623086451b65)))) (q (q (q (w 0x372e2a9817b02c9 0x2c4a592c3651649 0x1c7454b88b70682 0x22fc4584b1389a6) (w 0x13344fb85ca917f 0xf744598b4d0ec2 0x37361ee881893ef 0x2dda6e7c61f06c1)) (q (w 0x13bc3634dd1845e 0x374e50c85488d8f 0x375651b8acb047d 0x3ea19cc3390b99) (w 0x17f41474dd78182 0xb2c33080b7048e 0x1af4376892d025a 0x18841b040b785e6))) (q (q (w 0x37665d78dd68c43 0x12726edc483141d 0x377e1ad8ddd86be 0x33326f0c45715ed) (w 0x19345e04ccd888a 0x368e6d18da89783 0x2eea654c64f1951 0xfc45ec4bbb8d12)) (q (w 0x2a2e2928a8a97b3 0x32322cec6510b39 0x1a0c6044c8d8ca2 0x36a628b8c369813) (w 0x2e3a6dbc51d1b6d 0x14645e74b8f8716 0x319e3418c66979f 0x325a15ac3310569))))))))) (q (q (q (q (q (q (q (q (w 0x1a441c04c97867a 0x35ce3458d728703 0xe225abc69516ad 0x14645e843898912) (w 0x335619a8cd497a3 0x43a572c33315c9 0x57c6e2410f8232 0x2c961b48b249bc7)) (q (w 0x28ba45fc68b117d 0x1a0c5314a2f8006 0x2d9e28d8b6694c7 0x2d3237cc6830df1) (w 0x1a343a54b4d8d22 0x31a63448c688e97 0x2e2262bc68718ad 0xcc44fc4b898662))) (q (q (w 0x1e964eb87a493f3 0x1c22691c6491a45 0xccc6c747098d1a 0x28963248a249b1f) (w 0x2a9a581c3351605 0x1a2c3174aa78d2a 0x1d7e341875e8c5f 0x29e2593c68f164d)) (q (w 0x14544fb4a798d1e 0xf5e34283d693ef 0x30e2289c51317f9 0x14541c04bfd8a2e) (w 0xb5613482d48703 0x32b261cc68919a9 0x1a4c5724cad800e 0x2d3628a8b4c95cb)))) (q (q (q (w 0x2e223a5c1590e95 0x1a244fc4b898d12 0x33562928d2293f3 0xe72581c6931605) (w 0x1a444fb439d8d16 0x348e175889a93ef 0x17d26f2c1d70b71 0x18ba6f3c9210c52)) (q (w 0x136c6044de98af2 0xd4c1118b309bd7 0x33fc0fe4ded86ae 0x29062908a4099ff) (w 0xc5c05f810500cd 0x100c3974067800e 0x37c626684c49bdf 0x2c2a6f9c1cf1219))) (q (q (w 0xc641a84b0b8006 0x37de1ef87bc9beb 0x15826fcc3df0f45 0x37741fe4dfb86d2) (w 0x9bc002818887fb 0x37761ab8dae84df 0x7fa6fec36910f1 0x5c6504dff8d5e)) (q (w 0x380610187f30542 0x380e22784a70a65 0x1f7a702c1811a6d 0x1d642cf4e07829a) (w 0x19e46e3459f8ada 0x22326e3c3dd0eb3 0x250a704c8790af2 0x51a705c009122e))))) (q (q (q (q (w 0x284c2a44e0d820e 0x1eba509ca3d0a8e 0x17fc62b4e0f89aa 0x193c3404e1185e6) (w 0x150a70ac5251c27 0xd741af843907fe 0x1b6036808a9c2f 0x2522d5c5ab0b0d)) (q (w 0x386603a8aeb0086 0x28ba70dc19b05a5 0x2da40b24e1d8086 0x5fe0bf80089c3f) (w 0x271469d4e2199ba 0xdc1c985489c47 0xf843d58225012a 0xf4c0a3804301a2))) (q (q (w 0x20e4290807f0006 0xf746ee8d3b0662 0xa2c32043319a62 0xd4c2cd84a11c4b) (w 0x368421f8223097a 0x51c068804d130e 0x14842a4854701c6 0x1fc1e985bd1a76)) (q (w 0x34c471183310446 0xf843d844bd9bba 0xcc411484bd1b43 0xf746988ddd1c46) (w 0x12f664087648663 0x320643a85791111 0x388e438857910fd 0x81c19b8679114d)))) (q (q (q (w 0x1732453c3311bba 0x81c19b8679097a 0x229225ec3311bba 0x377410383370cf2) (w 0x345c2ba48a58662 0x389e03f8cba9a2f 0x1904714c28b06a5 0x215c6d488489c57)) (q (w 0xd4a717c86b1c5b 0x38ac2cd8e319306 0x3774111821d02ca 0x34ec69885bd1b5e) (w 0xd4c1c88e249c57 0x8740b28e2b1b3a 0x37746988daf0446 0xa1c0b24d9d90fe))) (q (q (w 0x1c841b484529c57 0x38ce19b867b0ec2 0xd9426d8b350cc5 0xc6408e8dfd10b2) (w 0xd4c0a387e705ca 0x24e4432852116d2 0x1f3c00488d305fe 0x10ac13e8e330f66)) (q (w 0x367433c84bd114a 0x8a406f80d901a2 0x37740c081f91b5e 0x1dac47a8d3b1a62) (w 0x1d9444f8763125a 0x1d84390845308a2 0x316217fc3370cf6 0x4746fe885909b6)))))) (q (q (q (q (q (w 0x51c3f382e50632 0x225c2908b6906a6 0x1f3c00488d31272 0x15e42bf85810f66) (w 0x23d4496845305fe 0x1d843b587630e42 0x18ac19b867b0cf2 0x37c06c80d11b3a)) (q (w 0x6040fc8daf0452 0xbfe69d8d311bba 0xbfc2e6857910e1 0x367419882070cf2) (w 0x34ec6988ddd0302 0xd9c1498a5085ff 0xc6408e8855108e 0xd4c0a387e105ca))) (q (q (w 0x234c424852116d2 0x1d3c47a892d1326 0x1d843b58763057e 0x229c2bc85cd114a) (w 0x59400487c91096 0x7e40c082ff0f5a 0xcdc33d867902ce 0x3446ce8331040e)) (q (w 0x34ec07180df01b2 0x36bc111821d0452 0x215217fcddd1a62 0x36ba198c8510bfe) (w 0xbfc69d82a1137a 0x36bc111821d02ca 0x2daa17fcddd1a62 0xf1c4d643378c92)))) (q (q (q (w 0xf7c3ac43678ba2 0x186630c85f8897b 0x34c46d7822b10f5 0x354217fc2ff1bba) (w 0x1e0c31d474f88fa 0x1d9617289548ec7 0x131a1cac395006d 0xf1c034476b8a3a)) (q (w 0x43608680088f07 0x355a452c2ff1055 0xb7a453c0070156 0xc140b1899b0f1a) (w 0x264e11b835091a7 0x19d24dec65105b9 0x188c5f44a518b5e 0x13ec50c4b6b8b5e))) (q (q (w 0xfa61f48b3498b3 0x2fb65f6819b172d 0x34c643e85ff10fd 0x59269dc1810b3d) (w 0x87459c4d5184b6 0x355e21d86269673 0x2182356c6ad0bc5 0x266a6cec7ef09b6)) (q (w 0x1bca4cdc3051aca 0x10ec147469d8d3a 0x88c1a846f3887a 0x19ec33c8bfe9acb) (w 0xc1c1828b768cf7 0x190a5bbc35306ae 0x8b41004bff958e 0xc3412d82da9b5f))))) (q (q (q (q (w 0x38ce12a85349bbb 0x2e5a4dec2651379 0x30343854e35803a 0x38e632686709c6f) (w 0x11cc6d446238c46 0x39607280dc9c77 0x19343118c310c49 0xe2c3224c3191e2)) (q (w 0x96c3134e3d871a 0x4446ee4e3f84ca 0x2e661878b988223 0x37c2720c1810541) (w 0x1c8471d4df18802 0x1a0c3c58c089c87 0x12c458386609c8b 0x233c45987310f12))) (q (q (w 0x315662a8644960f 0x88c6474e478b2e 0x392e29186809c93 0x191258bc8b3162d) (w 0x164c62a4e4d98a6 0x15140d081329c9f 0x60468b4e5186ae 0xa62729c55501be)) (q (w 0xc3c16f4e55849e 0x301452c4e578c9a 0x19ac2e94c058ca2 0x162c5d14e598c82) (w 0x2e7e2bb8b9e9cb7 0x202a72ec60f0c81 0x152a72fc2ff0676 0x62c3f94e61946e)))) (q (q (q (w 0x93c4154e638012 0x399e3468ba09ccb 0x1fa40a8814d0f41 0x39ae34688ba9cd3) (w 0x82663c2ff198d 0xc641a940218cfe 0x331666286c49cdb 0x39be40e816f10ed)) (q (w 0x39c617f86850cf9 0xd2a45ac2ff1169 0x93414e4e738422 0x22445380089ceb) (w 0xa8400e828b02c6 0x18c2814089850e 0x26aa73bc139026a 0x1ca47174e798b16))) (q (q (w 0x33062038cc09cf7 0x95c30486dd0ef5 0x125c6d6425784ee 0x36b62fe8ba68dbb) (w 0x33c6024804119e1 0x39f61e7836910e1 0x281e5038891107d 0x205c73fc16f10e1)) (q (w 0x1bd441e4e8183e6 0x19946c24e839102 0x10c2332c67f0a8a 0x1a3c44244318d12) (w 0xab45804d858d26 0x35444cd82a09603 0xd4459c822302ca 0x6d44de499b8cfe))))))) (q (q (q (q (q (q (w 0x1f46d74e85860e 0x3a2611783549d0f 0xd62745c521028d 0xaf45ab4e8d89ba) (w 0x2a6e17b8a9a9d1f 0x3a4610f822502c9 0x3a4e27084dd0e15 0x2a3a74aca9b0cbd)) (q (w 0x13847464a8f88f2 0x3a5e2ed8dc09d1b 0x5d20ccc1990b55 0x3e0f781f1001e) (w 0x5d615882a70d45 0x3e35086cd001d 0x345a74cc07d028d 0x13943f04ccf999e))) (q (q (w 0x1e243188a649d37 0x2a3c3518e931166 0x22cc39c8c670692 0x3a760838a388c63) (w 0x1bdc3184e9f8012 0x162c32046319166 0x3a8e24b86429d43 0x16a26c6c17b1b19)) (q (w 0x75c4d545a98d82 0x31243624ea59af6 0x151427b8aca9893 0x33e2754c5491d4f) (w 0x248420f4eab8436 0x1abc6474ead8bf6 0xdec21a8c128d5f 0x14dc0968661075e)))) (q (q (q (w 0x10d627285350cc6 0x1522609c38506dd 0x2b5c1b04c8f9596 0x29c41f883f7175e) (w 0x10d663484349d5f 0x16bc33a8b63169d 0x3ac61f18e3698d3 0x322a4e4c0031391)) (q (w 0xbfc4594eb38032 0x3ade1df8a769d6b 0xc0275cc5930aa5 0x10ac3064ebb89aa) (w 0x165c5d786448c1b 0x30ae6158ebd8b5a 0x239a5c8c5fd1721 0x12342a241c38386))) (q (q (w 0x4fa760cb851d7f 0xbfc4f74ec38886 0x151c2478aca93df 0x183c3394ec58a8a) (w 0x1bac4f74ec78c92 0x1aac4f746eb8dee 0xbfc26a8ba09d93 0x10c414a81ee9d97)) (q (w 0xbfc34486c50dae 0xf0c1b0429593f2 0xa5a766c5d5133a 0x151a158c2b102d2) (w 0x3b3e11d8adb1d9a 0x28ca768c4eb1439 0x6ac0d6816d02d2 0x3b5623c85329da7))))) (q (q (q (q (w 0x23f24abc2ff12ad 0x28742a44ed7943a 0x152427d8a1c9db3 0x1b242a74edb8a8e) (w 0x16b41b04edd8d42 0x178430685e49dbf 0x1a8c364877b0a9e 0x29a44fd460d8d42)) (q (w 0x3b860d581ee94d3 0x151a771c0b504d5 0x10fc7664ee587f2 0x151475b8a4c9dcf) (w 0x3ade32584ed0a8e 0x31ba774c90f0a89 0x16c45d54eeb9d1a 0x360a2d8c5d50bae))) (q (q (w 0x360e2d88bab87e2 0xb34164809f11b9 0x29f410048dd85fe 0x3bb60c08e0094fb) (w 0x249e2ea8b63124d 0x251472e839117dd 0x3b1c1c88b4e9ddf 0x190a778c9451cba)) (q (w 0x2ef430e859b0722 0xcde12e83369de7 0x182a77ac3f713f5 0x10be31b863b085e) (w 0x3bde2c683f70bad 0x2d4277cce910405 0x8445c44b519dea 0x2b6c76685489deb)))) (q (q (q (w 0x103e38f840e9d9b 0x151238fc1771b81 0xfd44874efb943a 0x3bfe06083269dfb) (w 0x3c062c5822b1565 0x3c0e42288df103d 0x3c16422871d106d 0x21fa783c2ad0fb5)) (q (w 0x1b6c12c4f0988d6 0x2234269886084b3 0x3c2e6f3887c8db7 0x2e02786c20f13b9) (w 0xf7c29b4b81836e 0x3c46132887c9e1f 0x784789c1d705c1 0x101c3568c089e2b))) (q (q (w 0x165c40c46ad8bfe 0x80c4004f1782ca 0x27e04f82589e33 0xd3212ccb1b1001) (w 0x1d7210bc2a9042e 0x81c6f14f1b8806 0x3c7e230894c9e3b 0x221a181c69d0605)) (q (w 0xda44e0469d87d6 0x371611c8dc49383 0x24b447a87010869 0x2a5c46786c50d7a) (w 0x23b4400443585fa 0x2ea43c48ac68d7b 0x14943f14ac79166 0x3c8e292885a9e43)))))) (q (q (q (q (q (w 0x3c82792cbaf0c85 0x35ea793c9ff09ca 0x360a794c1e103b2 0x36b42f14f2b8466) (w 0x1e64394877108a2 0x25544004f2d919e 0x14d423587ba9e5f 0x37e46124f0f9e1e)) (q (w 0x37dc6124f318fde 0x3c3c79884e5111a 0x3c3e3098164984b 0x19ea798c3df0f69) (w 0x1b0a799c4e504aa 0xab443f46c38cfe 0x3cde2228e3e9e6b 0x1f1a79cc68510d1))) (q (q (w 0xe4424e4f3b88da 0x3cf63218641087e 0x3cfe3d382ab0f41 0x80258bc4d3162d) (w 0x1f0a7a0c1b1043e 0x1f1a0e5c9cd0396 0x1f423e1c9cd1416 0xf7c3d74a0b8556)) (q (w 0x1f1c19a87c09e87 0x3d16108889a8f83 0x2be27a3c60f10f9 0x32fc6ad4f498c1e) (w 0x3ae457c4cbf9d8e 0x3d3646285cc9e97 0x2e8a369c16f0da5 0x279429a4f4f8336)))) (q (q (q (w 0x1bfc44f88f50c72 0x75c4d34f518df6 0x32424d3c67f02c6 0x18741368007037a) (w 0x324633f89a71ad6 0x165c7a9c2390ba5 0x19fc1898f129eab 0x39742488f4a9e27)) (q (w 0x183c13081650c86 0x30fc1364f4b8cfe 0x6f42d68007175e 0x3c4c33f82e11922) (w 0x3c4e79888ba9923 0x19fc528c31314a1 0x3af675e8f549eaf 0x11ac1ef8bdd1e19))) (q (q (w 0x2f7643088110f5e 0x3c363dd82ad0f4d 0x3d661a58349041e 0x19fc45b89e514c9) (w 0x2f362bb8bcc9eb7 0x2dba7aec2390a72 0x8445564b6f80a2 0x3d7e03787aa955b)) (q (w 0x3d8641c83350ff9 0x1fec4028bcf0ffd 0x1ef426987ae9ec7 0x3c5633f8f149ecb) (w 0x3d9e3f582fd110d 0x3da61c088f71195 0x3dae1ea835918dd 0x3db62ea83f10a09))))) (q (q (q (q (w 0x267c7b7ca290b99 0xf74108834b0dfa 0x138c26f870a8dfb 0x3d5c2228f6c89bf) (w 0x8cc33f8be90b5e 0x3d5e266853689c7 0x12cc25680a10d2d 0x28603980710792)) (q (w 0x1fa27b6c69510cd 0x340f94f7185d6 0x1b5c173821703e2 0x226c45d86b50e02) (w 0x3610788cf0d8a 0x1b560b786d519ed 0x59254fc463153d 0x3dd65d78f73987e))) (q (q (w 0x22d27bbc20f0f69 0x11845f04f79848e 0x3dee267890c97c3 0xd227bec17d1b81) (w 0xf6437b84df185e 0x30be45d88b314ca 0x3dfe26884cf06b1 0x197433083af1651)) (q (w 0x11842958f6e9653 0x3e0e555872a9f03 0x744004802b0125 0x1841708c1d036a) (w 0x2527c2c67f0622 0x124465f4f8780c6 0x395c0b24cbf928a 0x259c1d484b29f13)))) (q (q (q (w 0xea62688a971742 0x1fb27c4cd511f11 0x35445594f8b89aa 0xd244658f669f1b) (w 0x164c2cb88729f1f 0x3e460b3816f034e 0x37627c9ca9b1d25 0x3e1e004802b1f0e)) (q (w 0x2ebc0188dcf0c85 0x30c1b04dcf9bb2 0x4d40318dce9bb3 0x14043394f958182) (w 0x19fc30e83211b9e 0x3e662cb86449f2f 0x3bfe09d8eff026d 0xbc0318baf01f5))) (q (q (w 0x3e6e05e8165026e 0x33aa7cec03501f5 0x33ae191867f0a02 0x19144a2819f1b81) (w 0x30419081389f3f 0x19fc7a8834c9f43 0x15dc5bd4f518d2a 0x19fc63484e296f7)) (q (w 0x3bdc76f8b5089c7 0x8445804b518cfe 0x1a4c7a24c698d1e 0x3d160d581f09dbf) (w 0x22d27d1ce3f0c85 0x54c21a4fa5849e 0x3f40848d4d0fc6 0x1c0a21ac8630d2a)))))))) (q (q (q (q (q (q (q (w 0x54c4c64fa7855a 0x4243f4498d8d2a 0x3eae0d482e11f53 0xcd433f816f198a) (w 0x4d407a8aba9f5b 0x32847c2805702ca 0xb7c7ca80cf04da 0x19fc3da87e90212)) (q (w 0x1a547d688710192 0x14ca7c2c335131a 0x10241e48def08d2 0x102626984b1150e) (w 0x2204035806f1f09 0xef404a4a87902e 0x4ec06180f30a06 0x33c0048057026a))) (q (q (w 0x1f7420480c901fa 0x26343d4873111ea 0x20cc039806f119e 0xcd434a8a87109a) (w 0x1ac79184a51002 0xb7c1238702950f 0x3cd43814def8212 0x1a5433f82df048e)) (q (w 0xcd44c68fa9066a 0x37bc3f84f85902e 0x207c1568b0102a6 0x1a5433f8f85111a) (w 0x27c7d34def866a 0x1cc447a86070812 0xab44678b1314c6 0x20c4038807308d6)))) (q (q (q (w 0x37bc426880b1066 0x200419a8695150e 0x29d4257409f9e46 0x14dc23483d50792) (w 0x3eac0f844af8a6a 0x19fc362898d0dae 0x27c40083350d2a 0x3d4204fc82b1102)) (q (w 0x14944084a7582a6 0x26a633f89a8950f 0x2c4e0a9815b0f45 0x3d2c78a8109197d) (w 0x356c30780c919aa 0x54c26a84ae99ab 0x3e2a257c6950fd2 0x4242574def880e))) (q (q (w 0x35f413644af81fa 0x1cc25782df1922 0x1cc433f80c900e2 0xcd434a88cf11ea) (w 0xf0c2488504895f 0x4246be8c3f1782 0x26a633f82e11352 0x1b5c0f884af1099)) (q (w 0x6a419a86950d8a 0x3c8c2528cd51352 0xab453a44af9002 0x213443f87e908d6) (w 0x29d619a81091353 0x1b9c04a88f51829 0x1ed414c80f3099a 0xab402281350276))))) (q (q (q (q (w 0x244d4806f08d6 0x1ac067884d10fe 0x7c406483350d2a 0xb8436b82470352) (w 0x19fc53a86c505be 0x200425783350d2a 0x34404f882b102e 0x14b45ca8672813f)) (q (w 0x3b52257c67f099a 0x149c04f49a987b2 0x18ec5e68532813f 0x3d6c47a877f095e) (w 0x21ea53ac8cf1166 0x2b7c2b04b958422 0x5bc1b4816503ae 0x19fc21a885905c2))) (q (q (w 0xcd433e87530a4a 0x2a245d044358d2a 0x175c2e983d30b42 0x1a544598789040e) (w 0x2b7e0b78dfa9513 0x30562bb8bc190e2 0x323421a84d31512 0x1d4c6f1862b0aa6)) (q (w 0xcd410385db0cfa 0x83c3da8eaf0d2a 0xb7221ac881040e 0x174c4d581d7134e) (w 0x155472d8c150cfe 0x19f43a98de3086a 0x205c19a82070d2a 0x3dd221acb95109a)))) (q (q (q (w 0x1ed475e84e312ee 0x844103843510f6 0x20ac4008525041e 0x280c5444435813e) (w 0x21fc26982ad08d6 0x22cc3bf885b1102 0xd9422944e38d2a 0x15dc6378a891d1a)) (q (w 0x11ac45b863b0c0e 0x1ca44318861055a 0xcd4459877f119e 0x11ac31d49a78d2a) (w 0x2e5260ac695055a 0x323619a852509c6 0x1c7454483451405 0x207c494881d09a6))) (q (q (w 0x1a54459877f150e 0x280c646884c9407 0x3c52646cb95066a 0x1fac71c88f10212) (w 0x3d6c31c81530bfa 0x221442782ad08d6 0x1a54459877f1032 0xab42358a749923)) (q (w 0xcd443f8cd58d2a 0x2a3c7bf8c6e9afb 0x29d41a282b714ca 0x81c5438929103a) (w 0xcd434a88cf11ea 0x29d46be884c94eb 0x84410383351922 0x2a22646c801191a)))))) (q (q (q (q (q (w 0x20cc60a84d30aee 0x20c44598cd50efe 0x2134405882d104a 0xcd434a8435191a) (w 0x200404f8211040e 0x134c544409f8a4a 0x26a47b58532886b 0x22dc47a86070c0a)) (q (w 0x134c156846b119e 0x221c442884f10ba 0x84419a86951032 0x2a1c4d38846991b) (w 0x2b7c60a8876934f 0xf2c2358e029923 0x10d41e9888d1bfa 0x81c64885770bae))) (q (q (w 0x233c47a87290e36 0x19f43a988b30efe 0x27a6bec695066a 0x59204fc52701a2) (w 0xf7443d4dfb9f32 0x190c23085331c07 0x216c2698b170bfa 0xcd446788f50a4a)) (q (w 0xa72757c2e50d2a 0x1ba433f8cc50486 0x2c9422942438d8a 0x118429984d1099e) (w 0xf742e685770c8a 0x207c43188870552 0x1c043b083471d5e 0x1b14459872911ea)))) (q (q (q (w 0xb9419a8695119e 0x226a757c62b0a4a 0xcd434a8ed582b6 0x224c7cd80089e2b) (w 0x24c04e807500f2 0x3d2e5d78063005e 0x20027a8c893026d 0x1d8436c4eaf9d5e)) (q (w 0x17f445984610c7e 0x134c58b83dd169a 0x3abc423884f10aa 0x149417283350d2a) (w 0x1b664008b951002 0x59401782391f21 0x424188830d0486 0x2a1c79087af1d5f))) (q (q (w 0x1f9a7adc5bd0a4a 0xc343ed8f7595be 0x318c3f04f7f82ca 0xf4c2ea81d91efe) (w 0x15dc2cb84610a66 0x168475086410c86 0x134c58b86630bfa 0x1e243a9815b1eb6)) (q (w 0x19f444d898d11ea 0xcd434a88cf1166 0x3abc3de4f5b85ca 0x226c0a9815b0fe2) (w 0xcd434a8f5b103e 0x3abe40085bd05ca 0x3d6e3ed8f750fc1 0x35ec563857702a6))))) (q (q (q (q (w 0xc440f08d4d0ba6 0xcd433e875305ca 0x378c0b24f7f8d2a 0x14941038f7f061a) (w 0x15dc2c58f5a9eff 0x35345638a8902a6 0x1a5433e87531efe 0x3d6e29282e5066a)) (q (w 0x1fc42ea81531afd 0x1a5418881e11a9a 0x5947a58f989eff 0x2ea27a5c109061a) (w 0x1fc419781530516 0x1ef47bf8f4b1a9a 0x149419a86951eb6 0x2004757820f040e))) (q (q (w 0x3c1c3f7432f8db2 0x2a1c15688608db3 0x11a42d585cc9753 0x2d342d283dd1d5f) (w 0xab4121888502de 0x1a5419a88b30ec2 0x20644948b4c9e0f 0x2c5c331827d1e0e)) (q (w 0x424459878909a6 0xd1c44d81530db2 0x1a5419a86c50e02 0x207c156888c9e0f) (w 0x5940c78f071e97 0x1b64188830d1752 0x1c040a98347124a 0xcd434a86c51136)))) (q (q (q (w 0x3c1e2928c8d05ca 0x263438086d9068d 0x263619a86950d8a 0x39bc3dd858f1ea5) (w 0x90e19a8243055a 0x24a411c8bd30a65 0x198c2d082430f4e 0xd1c5d4816509a6)) (q (w 0x23d4380878902b6 0x233c36288b31136 0x26340848311061a 0x149417283350d2a) (w 0x1b1438083468487 0x207c44682ad17a7 0xb9419a86950486 0x1fbc23587e08487))) (q (q (w 0x2e840a985331ea7 0xc440f085d507a6 0x3d6e34a88cf11ea 0x35f66be858f02c9) (w 0xd847bfc0c301f5 0x1eb40b283f1005e 0x3d4c107830d1afa 0x2e84299815308c2)) (q (w 0x16842ea8b6307a6 0x1e243318f5b086a 0x233c4598a0311ea 0xcd434a89a709a6) (w 0x90c440820705ca 0x27c400832f1e0e 0x1bfa121c82b0a4a 0x54c1a586fd17c2))))))) (q (q (q (q (q (q (w 0x1a5442e8f2107ba 0x11846d4432f866a 0x15dc72e86450fda 0x54c3f583dd0b9a) (w 0x22cc44d87290ec2 0x269e19a8695119e 0x54c26a8f1f0df9 0xcbc4d3884f0fc2)) (q (w 0xb9429283350d2a 0x54c634432f862a 0x2a1c42e8f2110c2 0x23dc29946fd866a) (w 0x1b641ee846b068e 0x269e34a87eb0fde 0x23d45f0c3811109 0xd2c4a686ff08d6))) (q (q (w 0x269e34a89a702a6 0x269c26a86d917a5 0x3da24d3c3350d2a 0x1f84492815309aa) (w 0xcbc37e89a7109e 0xb9419a86950a4a 0x351c3d7432f862a 0x23d45cc8ebd1f32)) (q (w 0x3c840a9834b0dfe 0x149418a82e50d2a 0x3d5476a87a28dfb 0x5942cb86410cd6) (w 0xc3c17283350d2a 0x37ea4d3c313062a 0x54c26a894d08c2 0xc3c1728335134e)))) (q (q (q (w 0x1bf619a86fd0626 0x2f742358f5d1829 0x1a5454388611732 0x25324d3c525066a) (w 0x23d44d384d51e12 0xd2c37d86ff113e 0xcd434a87e902a6 0x1bf4426831505ca)) (q (w 0x3962197c801065e 0x1bf610381650b2e 0x1bfc44f88f5134d 0x2ea40a983490df6) (w 0xb9419a86951e42 0x1e0a4d3c525062a 0x175404e809b0082 0xd2479a88168f07))) (q (q (w 0x3c2429a87450e02 0x269c3f4815309aa 0xb9418a83350d2a 0x1bfc3548782934f) (w 0x54c26a8349005e 0x1f8449281650f5a 0x1bf429289a7108e 0xcbc103820f172a)) (q (w 0x1a5418783150626 0xcbe1728801066a 0x2d343b084611edd 0x20aa354c3dd1166) (w 0x149c121809f065e 0x1d847c0409f81a2 0xf744598ba11176 0x26fa121c3350d2a))))) (q (q (q (q (w 0x6b4126800b8016 0x41c62488b50012 0x18409d80a701fa 0xa8c35484cd1eca) (w 0x56c29283410552 0x1a5419a81c10486 0x1b143808e82865f 0xcd434a832f0dfb)) (q (w 0x9340058008865f 0x312445a81ad0356 0x3bfc05380fd020e 0x15dc3228baf00c6) (w 0x1aa42e684cd1eca 0xd0415482a307ba 0xcd445987610582 0x90c0ad86950a4a))) (q (q (w 0x1a5419a832f0dfa 0x1aa2005c801013e 0x2c543881f09a6 0x2e40083350d2a) (w 0x190c2d483a7175d 0x134c2fe8663014f 0xbb442d81ad962e 0x1a5419a88b30f12)) (q (w 0x90e0e082a30552 0x1ef46fb806f0019 0x4d2006c3350d2a 0x30e6c180c30282) (w 0x32197c0610466 0xcbc006c7bd02b6 0x14940748243110e 0x6ac2fe80a68487)))) (q (q (q (w 0x41c0828f86814f 0x373c7ca83f10286 0x6ac0d68f228dfb 0x22cc3c482ed052a) (w 0x1a5404f8801066a 0x371437e8164835b 0x6b4443800d0f07 0x3a415482a30486)) (q (w 0x6b60058801013e 0x592121c32f0f05 0x90c0064783865e 0x6b42188243910e) (w 0x200404f833501d2 0x1bf478b41ad8016 0x17f43d3832f0c82 0x134c17686611e2a))) (q (q (w 0x6b4543881f1032 0xcd445987890016 0x2e34a809f1002 0x6b623483d91175) (w 0x26407c81431ced 0x14cc03183d3013a 0x190c2308491175e 0x21742698b170bfa)) (q (w 0x1eca04ec5250f6e 0x10d42bb858b15be 0xcd433e87530f5e 0x26207cc20f0d2a) (w 0x3e541f880630286 0xcbc6e281651b9e 0x23d4292809d01f2 0x81c34a8335119e)))))) (q (q (q (q (q (w 0x30a04ec20f0422 0xbb404e40c380c2 0x200404f884d0016 0x84404f80e90486) (w 0x373a04ec8010016 0x198c78b85a1159a 0x134c21a82ed0186 0x2a1c40f88190f4e)) (q (w 0x81c108820f013a 0x1a5445987890016 0x2e04f8801066a 0xaa415186a9014d) (w 0x1f6c14a86610cc6 0x23cc1a381530fe2 0x22cc3c486c50e02 0x27634a83351316))) (q (q (w 0x2a246bd85771ee9 0x16840a987db0fd6 0x22cc3c48663158e 0x1a5419a867d0ea6) (w 0x9ea053c211040e 0x4b42018349035a 0x3fc18081530752 0x83405388630fe2)) (q (w 0x1cc4380809d0412 0x353446786c50d7e 0xcd434a800b1316 0x27c292884d1002) (w 0x2847a286a28017 0x18141ea893d0e16 0x207429989a90576 0x2c5c13e8f351252)))) (q (q (q (w 0xbb42188ba909a6 0x1b5c46788f50e62 0x27634a83350d8a 0x16042bf84d11ef5) (w 0x5bc59540a7969a 0x207c1588f030d36 0x12cc1e481f08187 0x14cc06182c50586)) (q (w 0x233c47a87311352 0x29c36286e90dae 0x4fc77b8dd88187 0x3e6030823317b2) (w 0x50e12784070bc9 0x30409f809106cd 0x3e44d5823902ca 0x1344267857d10f2))) (q (q (w 0x29c44380c3099a 0xd1c2bb82e905ce 0x2234156846b182a 0x27440f8863001a) (w 0x1dfc362870101d2 0x2134292800b1166 0x200419a8695013e 0x280c29284e2801b)) (q (w 0x2c0068091991a 0x200419a884d0a4a 0x226c0a987f0801b 0x24419a8695131a) (w 0xcd4005800d1316 0x149404f884d1002 0x1a540a98d228017 0xcd434a86a8801b))))) (q (q (q (q (w 0x2e840d68a9e814f 0xd04061c6a314ca 0x1e0a07cc6950552 0x1ebc121cebd1f2e) (w 0x217407c834d02b6 0x1a543628701014e 0x149417382e9066a 0x2ab4615885c814f)) (q (w 0x19cc33a861d0b42 0x149433f80a7099a 0xcd434a88b30ec2 0x33141618296814f) (w 0x27da13dc6c50dd2 0x1a5433f83dd1d5e 0xec02a427d866a 0x169c1cc83b50966))) (q (q (w 0x14c423484630e16 0x100c16384b08077 0xf64050870b03e2 0xec02ac53307aa) (w 0x1b0435186b10eb6 0x5bc0b4827d0d42 0x3e41a6815b04f6 0x1cc454b862b0cae)) (q (w 0x1b5c38088cf11ea 0x1a5445987610d8a 0xb9c1748335001a 0x1cc401d8a9684fb) (w 0x1ac43ad8055119e 0x1cc435086c10d46 0x1b1436b88cf11ea 0xd3413d815b02d2)))) (q (q (q (w 0x15613e80a68077 0x19cc2fe8cc110f9 0x15413ec4cd1d8e 0x1e643b8867f014e) (w 0x217202ac3350d2a 0x29e29287af0486 0xb1612784071e59 0xb1444182430f71)) (q (w 0x27da053cef1014e 0x56c05386a90a5a 0x1a5433f80551136 0xb143f64055866a) (w 0x149402a8f21197e 0x205c19a800d0d2a 0x30a02ac801013e 0xcd434a82e70686))) (q (q (w 0x360a121c20d0412 0x30fc0b28be90c36 0x217475e8977175e 0xb16292867f0f5e) (w 0xa8c34a83450185 0x29c3f481530692 0x82436287010486 0xcd4108820f041a)) (q (w 0x1dc433f827d0d2a 0x84410782c50f32 0x205c34a8335040e 0x213404f880100aa) (w 0x3c244fb40558016 0x2cb2053c3350cfe 0xb9c0b781691352 0xd1c13d84af05d2)))))))))) (q (q (q (q (q (w 0x21845d48c151602 0x1b1438088cf11ea 0x1a5419a88b30efe 0x1c0407c803a8187) (w 0xcd400686950d8a 0x18e201dc2e705d2 0x17f443f82ad08d6 0x3e634a867f0ce6)) (q (w 0xec13dcf35068d 0x22cc3bf80f9099a 0xcd436287010cae 0x205c05380c30d2a) (w 0x218466a885c8077 0x6b42318f6a814f 0xd141518a651742 0x3242061c3350d2a))) (q (q (w 0x1d545a883730b12 0x1fbc34d84ff169e 0x2e2a0d6c8850f76 0x1d541ac85850806) (w 0x14cc637869b07aa 0x6b42358c151352 0x1dfc46788f50e52 0xcd433e87531166)) (q (w 0x82410882070d2a 0x6b6266820d041e 0x54c0d682491991 0x133412180c30692) (w 0x1ba438080a701f2 0x22cc3bf86c50d56 0x8441038695066a 0x29c53a8818814f)))) (q (q (q (w 0x2c02a803b0422 0x27c42688010a4a 0xf542d4400b81a2 0x216a01dc5330cc6) (w 0x29e440805589a6 0x21ec34a83350d52 0x17f45d3803a8187 0xaa41518b170356)) (q (w 0x220442d80a7052a 0x1e2446788f5102e 0x1b1438083471166 0xb942de8695066a) (w 0xc9c0ef81368077 0x149401d80c281f3 0x15dc2c58bc08077 0x205c440885b086a))) (q (q (w 0x1a5419a867d0ea6 0x213401d8b950a4a 0xd1a01dc0d11002 0x1b14380809d1e96) (w 0xb9404883350d2a 0xec0688525066a 0x2c04f884d1002 0x1a540a98c2e8077)) (q (w 0x2b0c5fe887c8123 0x133c26885a1164a 0x2ab42e684cd1f02 0x3af443d83dd0d52) (w 0xaa4191832102ca 0x205c42d87b50fd2 0x1d8446787290c56 0xd1c44d815b1166))))) (q (q (q (q (w 0xcd417286c50e02 0x129c227409d8d2a 0x133c2688b250796 0xf7435485cd1f02) (w 0x233c394871b0c56 0x272061c8b30ec2 0x14944008335001a 0x16b4792409d81a2)) (q (w 0x205a0d6c66b10f6 0x174c6bd85771782 0x1d4c10381ad10f6 0x1a5410883350cfa) (w 0x2004426809d01a2 0x21fc60a8816813b 0x81c2e98577035b 0x1a5419a88b30efe))) (q (q (w 0x69c0b3829a8487 0x1fa41908165005e 0x11ac15685770122 0x205c3da887f035a) (w 0x824172824303c2 0x1b14374820d041e 0x1a5419a88b30efe 0xbe108887b040e)) (q (w 0x19fc2f98ee30be9 0x2134068802e8123 0x2c01d809d1002 0x1c0413d402f813e) (w 0x1a5440b83350d8a 0x27401782e501a2 0x27c400800b0076 0x16c049400b8a4e)))) (q (q (q (w 0x3a82017c0f7175e 0x40c34f403b8c26 0x2e005886680b7 0x20f202dc10100b5) (w 0x101c22a400b8016 0x114a04ec8cf0e52 0x255a04fc8cf0e52 0x184c3204103848e)) (q (w 0x90e0b38d1c835b 0x2b8213dc4d50fbd 0x7842e9427d8b5a 0x129406188cc852b) (w 0x68c7988645156a 0x81c0b2818f046a 0xd4c1ab831d0632 0x22cc39c8901152a))) (q (q (w 0x63e293884c8187 0x1fba061c8670186 0x3aec46687e71bd2 0x1ce4252882b0a66) (w 0x11ac2998def1e62 0x8dc11a8f3110fe 0xc2c18e831902ca 0x213454a835306ae)) (q (w 0x2a5c4b388b30e72 0x2c43385270186 0x240443d40c39e46 0x30c0058691058b) (w 0xda404e40c390ce 0x21f44388f23031e 0xcbe3438880813b 0x276061809d10ce)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224851335921670),(5,8265145753303577206878),(6,29319919406308679481688093),(7,50180425800181033961131493015947657256),(10,109962371203209),(16,1130522268155568263),(18,84629271881429189285584913),(20,1008923428546740368),(23,75263638950656312859541643),(29,1121529914053157045),(30,100957481212298032757440582),(39,619043167846122103570580537548),(42,119855156830301),(45,1824007880823758854),(50,12550848575),(51,7121258458552978268304),(54,82209907429036952849022983),(68,9039909001651203514542),(72,73753441132048326315131060),(78,599232500513897637635284516926),(79,4722789869618968707134),(80,963221926115824786351459786767),(83,138553095626845),(91,567622228553459391273257831869271528153114),(99,7969948301930045579400),(110,118209782038662),(114,14429905034),(120,284754017687187866719888007194),(124,5111711971772919562686222809907348),(129,54101644302786668746031130),(134,842259452384067718),(135,16779010195),(136,6899906541816393212043),(151,386576056749472643801173466243810168381466),(153,995414277857943688),(161,111829881506892948957519927),(174,222104838832168),(186,1842038771873669164),(191,824254950284607626),(199,1826902),(204,36271648864101102483046444),(206,1135028616763613340),(214,136905507012789),(225,1918682085339187970058),(226,130303873360038),(229,1116992773347090489),(251,869298093920968847),(267,792320313167227027067490271249),(288,1080969475564880016),(289,127008760193063),(290,8855301946026721869968),(298,7160000111673110308158931550593053),(299,36272091640008663909163026),(300,792727003308638254),(311,599232499111751435999570624679),(317,7084252339178893434944),(318,9335174030110903369933),(320,126034796609696959604080660),(329,37783396502006285545832488),(330,1085495066230128813),(344,93696215411453015573782569),(346,96718788228419618550841369),(354,16980123760),(361,9261355500028149792934),(362,1099011912359174291),(383,516155),(384,104575551798932480008347677),(385,37478951172067865624117276),(404,1135012671898730652),(405,138555109933185),(407,16912490593),(408,9298249001915302977622),(411,1139544311555612853),(412,7464243684577268257338904820482096),(428,222656742391880),(440,4908912643605202259445476209877192),(448,1585329197751697440),(449,127243279833567804797796360),(452,1121518367436062921),(458,1049431082355728518),(462,7464233779847732961745848897241160),(466,1135030266030686301),(468,316941969976580760890507526170),(472,1116992769656299574),(475,119311240405195),(477,76171477306276165937881288),(491,1657393389933232205),(500,309519165997517736970058792977),(510,67707852749232456374354064),(514,7895990143215137570841),(516,479175064331956997765089219669271186104326),(518,916177787583101432530488442964),(519,15053056621789152174098),(535,7627107077052457967525339045756980),(576,136903762043084),(589,9150634522432981614804),(591,1117015867454570648),(593,62476312257366017395436919340032163912),(605,995413179554291858),(606,31133418919791601094230033),(612,1085463729074946190),(623,1837521980522823709),(627,37480131907821365445066780),(643,1135030266232520860),(644,106389641527148872540094481),(646,9298167940976341516444),(649,1540284404713799705),(687,13208413754460270772294),(696,1089998668676251814),(702,36573880323514957748928556),(718,1094477525197996179),(719,9150666051479267508390),(724,4132561606655254822952),(725,36271648864101102147436584),(728,9187564032779745624237),(739,132506252443863),(774,7504798598752878630140239046606888),(780,8966135550450710519986),(784,1139545409590984885),(785,626473226892803394847127330996),(791,124526480408516941180502096),(792,174245343505366383425390522990863086583840),(793,911162559004888571988586995760),(818,9261369030620590309532),(829,106389641527147771350720529),(830,233105055793214),(843,213856219643910),(844,12282052742),(846,9298239945236414078993),(848,213308745809960),(849,224853617901608),(850,3449143),(851,3023169),(852,616532829359748106538789093424),(853,3547451),(854,309521584070553929409848901682),(855,69822329064270008021229734),(858,3514641),(860,3514649),(862,842267148361449518),(863,3514653),(865,1004406083547447435),(866,237503102304318),(867,1126023616598876314),(868,3187043),(869,102814740201606),(870,3186983),(871,3186987),(873,316943783365179566349508534286),(874,2089320948200596040081642684276750),(875,3547439),(876,9150404801458388541468),(877,9298276025712023183453),(878,16711950489),(879,27112816739),(880,3383607),(882,2596457946921626782605488307961888),(884,3547447),(885,11843327642267988451354),(886,3416379),(887,2842939),(888,13872496542762679066649),(889,959382731724595378),(890,11806479192865622130736),(892,2535600816705940779129999771041821),(896,3547457),(897,4722789855323237048370),(898,3099395317538511470598),(899,3285347),(900,299616552193190518950048956448),(901,224306009833544),(902,3318099),(903,826972359320187247040204963910),(905,7464483870335431241857682461565031),(906,3383631),(907,2810191),(908,3481935),(909,3514703),(910,4612122917624927993888),(911,8929061901823508865193),(912,3383639),(914,2596433184796368979650289248952352),(916,3514711),(918,2596457949340327102683570799861789),(919,3357685765020355543046),(920,3514715),(922,2596457949339663019897467078934560),(923,1824024375511933004),(928,2596428235151942711924780267995153),(929,27112915043),(931,1135039612819472587),(932,94905288935628472513347613),(933,299610809426589934044477620249),(935,299616551934913566875400273945),(936,3449191),(937,3481959),(940,31133418919791602235334688),(942,4132561611054912176172),(943,2535600817008984084450777093382206),(945,2596448042192571278011380361789472),(946,132504104591421),(947,1139548159443116093),(948,106115489980589),(949,9224385467731911721114),(950,15200693644016407478328),(951,3416435),(952,3449203),(958,792320313167227029267520159773),(962,1085489020191482032),(963,963870386017157263),(965,209465555796030),(966,95669055742107),(969,38689205319407381657550910),(970,3383667),(971,38690238436163497690366014),(972,230906032537662),(973,1126015917870137491),(974,188574834868286),(975,176480206962750),(978,5030631862445970800566977033601070),(992,864786796167815192),(993,1116998270905163831),(1017,96768768655499),(1018,105565599940671),(1027,105565600006207),(1028,9297816617319285096494),(1031,9298172445126194438300),(1037,284755528881373903497284018208),(1095,8264925050529462878257),(1096,864786795631353905),(1097,14832836817),(1098,316949224343168704206558650393),(1099,9150621011627119288416),(1100,9150621011629736509529),(1101,38689094508322055652769824),(1102,9150666047626010296409),(1103,3449209),(1104,3088705),(1105,2596448045819606860651415803920416),(1106,1523775),(1107,6936818042713322913939),(1108,105565331505215),(1109,1657386792527921249),(1110,2454451367624149564049094705676313),(1111,2596448045819348736853068325781536),(1112,13872496542763753201752),(1113,227057741840446),(1114,4722789854223926706202),(1115,38690090862203211029659704),(1116,194072393007166),(1117,38689205319405182097276960),(1118,8855473062466563088465),(1119,36574286196931022201487422),(1120,1117024664621293736),(1121,9150666051479267909830),(1122,202868486029374),(1123,91277699689437103546294314),(1124,4575283464424284061736),(1125,792320314938127972791786790944),(1126,8855419025868775497821),(1127,235304079048766),(1128,8855139778499468304443),(1129,75564985011400523086446766),(1130,1085495068646342832),(1131,102266795728959),(1132,68457696234288978104637167672406442016),(1133,75566829690313690879967366),(1134,6368958884011645846577117779017768),(1135,11437526296992653131814),(1136,1126033512673812693),(1137,1139548161054187691),(1138,1044962122311065775),(1139,1918668573440794230794),(1140,136904768675993),(1141,9335178538109382574258),(1142,842269349062525062),(1143,75564800543959785588080774),(1144,9335151511560124850348),(1145,96718788228420168709439520),(1146,3514721),(1147,2892097),(1148,184176788357182),(1149,16174817449),(1150,1085491220154351817),(1151,139101174472872),(1152,16980517057),(1153,316941969902793790644325449754),(1154,86322065850502),(1155,10537361542),(1156,9298028311794029068444),(1157,1135013221453168796),(1158,3099395317540793450536),(1159,139103322218696),(1160,1040432131049119914),(1161,3481903),(1162,120406926311558),(1163,14698111110),(1164,299616551602750575809201963033),(1165,1445689569004937266),(1166,1544768760807088178),(1167,3449175),(1168,1126033512673747122),(1169,139101174358189),(1171,9335178533710866120880),(1173,2892119),(1174,3416445),(1175,136903694753969),(1176,1121529912374952103),(1177,9150593972441799458873),(1178,869293696008708268),(1179,1040455770549117063),(1180,106114953126063),(1181,999901931412504710),(1182,213310893555784),(1183,2048225),(1184,12550627462),(1185,122057535996043),(1186,139104933011672),(1187,1126006022265520301),(1188,106115557187752),(1189,56826413423925238221193362),(1190,1967626492090138453476072975892512),(1191,9224371956382669422730),(1192,255044967790932796163932430350),(1193,792729753027223687),(1194,132504104698031),(1196,2213875031463086571546),(1197,1139547611231699122),(1198,94018647244934),(1199,842273747645841542),(1200,16980361435),(1201,29319698067898341047541774),(1202,1139543211977187537),(1203,3416411),(1204,2842967),(1205,136352327803005),(1206,9298280537558256320614),(1207,1139547611231748312),(1208,9335151509361906786461),(1209,824257699600760999),(1210,136355549806721),(1211,1139543210634641553),(1212,1085494517078286505),(1213,132504104698029),(1214,139104395731117),(1215,136904298733721),(1216,103916131229862),(1217,8523265060698026549423),(1218,1044962120432017583),(1219,1040432130981970062),(1220,8929260079443331440723),(1221,1134992872366907451),(1223,8486340029205837258813),(1224,138548934615101),(1225,132504104698025),(1226,102816149790859),(1227,1085495067505434797),(1228,9150670557827942449320),(1229,8228117154969186394287),(1230,132505715417264),(1231,3481969),(1232,9150593984535890436142),(1233,1130531065322496166),(1234,792320313167227027617648738321),(1237,1135039612819210412),(1238,1135039612819472588),(1239,76171477306276163790143656),(1240,1126021965251305626),(1241,3039543),(1242,14429536390),(1243,1761418),(1244,14429937839),(1245,9224214307853307166858),(1246,1094478076094898346),(1248,13208332681419566800943),(1249,136352327213111),(1250,1499274),(1251,13651153631026661179442),(1252,102266461053063),(1253,837765749099577482),(1254,1116976274834137143),(1255,623991300155740482326542794908),(1256,623994624701744420907103101084),(1257,9298244486775166017692),(1258,9224371956933029675195),(1259,1835103),(1260,619037725761175159315569762355),(1261,8892393616199057277072),(1262,792320315233275877971072516128),(1263,8855446014478036377617),(1264,14899568779),(1265,1117027414004408500),(1266,1139548157295632477),(1267,1139548160517701813),(1268,103915594293390),(1269,96218677321870),(1270,76473782579687914745856205),(1271,11585073225236054728730),(1272,96768432914478),(1273,1103514963975757970),(1274,1103514961828012178),(1276,4612109392530448465962),(1277,1085497268072218825),(1278,93698170950976262201860146),(1279,1134992874514653275),(1280,1085463729074913426),(1282,1080959577744744497),(1283,8855301942176215605295),(1284,3023191),(1285,83567246254135),(1286,1094495120404332698),(1287,1013431426891849928),(1288,122057267462283),(1289,74961702850856957110714520),(1290,134704738697416),(1291,134704738697353),(1292,123709622509772),(1293,7084401006900703273116),(1294,136904298930380),(1295,123709890977992),(1296,113643749955257344492765209),(1297,9335178535360402260177),(1298,626471413319597518921848758476),(1299,9335178535360402260172),(1300,16711876713),(1301,136903694622889),(1302,1785951),(1303,62871522186868501603516555),(1304,869296994879168658),(1305,17833685210871661313736710),(1306,136355885326525),(1307,132506252378321),(1308,122056126636171),(1309,123709958062285),(1310,9150598492536249622680),(1311,16712106089),(1312,15100698766),(1313,9224466514380846350490),(1314,9224241334398806737050),(1315,1581229),(1316,1753183),(1317,123709958095049),(1318,76473782579687914410311897),(1319,8043744272225300602907),(1320,9335178533709792370861),(1321,9039899997201130422428),(1322,138551351058529),(1323,119311374540934),(1324,9224471048769685119159),(1325,1126003273486450845),(1326,1139544861244612796),(1327,1094498968359362743),(1328,1013431976714674321),(1329,37783396492988639521259576),(1330,38689205319407381657403424),(1331,38689094629935189986885658),(1332,1085497268072161446),(1333,96718677547956825762299933),(1334,138554371711148),(1335,981890284097585215),(1336,1121528813870252208),(1337,38689205292383034577305632),(1339,123709622419609),(1340,62480206769714182103696266515259326489),(1341,1135039612819579088),(1342,6641620596288398672011),(1343,8523206506205483950226),(1344,111225898316026438285582384),(1345,16309272763),(1346,1139544862452711644),(1349,14698127502),(1350,1085494518957400233),(1351,106390195037559124553965600),(1352,12953395345),(1353,1035925232752582790),(1354,16980123805),(1355,228707009282110),(1356,316950432568012044583183843357),(1357,1842040971433844776),(1358,12953542813),(1360,38689094494809606832078874),(1361,38690090763106424826773529),(1362,8486502191785355919560),(1363,29319919527920163474620441),(1364,14564376775),(1365,1950092727203282982),(1367,136905574064343),(1368,1121520017039089872),(1369,1035928531555958952),(1371,1067476821644869837),(1372,29319845722928921511976992),(1373,136904701575337),(1374,1044962122311065769),(1375,1044962122311319752),(1376,1121530463808970968),(1377,1139547611231781084),(1378,76171514204273412018700455),(1380,9224493566766748197045),(1381,123709286916241),(1383,9187514500331140169928),(1384,9799082127),(1385,136905573965977),(1386,8191340772507713495179),(1387,9187573055923462799573),(1388,1139544312227045589),(1389,123709958037712),(1390,1126006022265520285),(1391,13208337187767973240879),(1392,1121528814205984976),(1393,1504311683257597966),(1394,96718234826095207838384153),(1395,12282380423),(1396,15101264077),(1397,123705394077835),(1398,37782400143611082966302749),(1399,3210111812980367835146),(1400,999920074092609675),(1401,106114483200145),(1402,190773858123838),(1403,119861331804371),(1404,75566866831521262576779476),(1405,8117522241875204046988),(1406,1013431975707648145),(1407,95669055742095),(1408,316949223531381346828437291040),(1409,299615645461891771489036132384),(1410,1085473625149415592),(1411,340322745831896290165468718608425895297050),(1412,127000640020519),(1413,981886983818403975),(1414,9298280541963484373200),(1415,9224371956933028634651),(1416,9187573055923462873301),(1417,702640713217089569),(1418,130870942632534542473691168),(1419,316950433269001833483510202428),(1420,517286693199637728055689100903967705489437),(1421,792729753094414482),(1422,1085473625149415596),(1423,132504104632492),(1424,1085473625753477292),(1425,3357699280767241740306),(1427,56995782387944506950645346761475293216),(1428,7707632599820903830486333428211784),(1430,33853797224871843798024232),(1431,9224385467731911786700),(1432,106115557032093),(1433,106115556941969),(1434,37783101318056363772248104),(1435,1080970025119318160),(1436,106115422871725),(1437,132504104689837),(1438,76473782584190413452181704),(1439,76473782584188214428926152),(1440,9187564043226314358984),(1441,16711876725),(1442,2596428235151315392007591835336736),(1443,66498742345067553988214924),(1444,26297235971935726618165258),(1445,103915929870504),(1446,508960090381549630),(1447,139103053611165),(1449,1666456664415027250),(1450,132503232192657),(1451,96717644530288698296041497),(1452,73148203422957272563351750),(1453,1085494518957547718),(1454,1666456664482406450),(1455,132504104698001),(1456,132506990485703),(1457,132506990485680),(1458,1085495067505336465),(1459,188022394642439),(1460,12953493661),(1461,626473226892803397595906343085),(1462,1135039612752502985),(1463,15906463915),(1464,1094475326778867880),(1465,98967926177959),(1466,106114617499791),(1467,12953542801),(1468,76473782304933148607332490),(1469,132506989699153),(1470,75566792792319196128297106),(1471,124524082079557739037982752),(1472,9224218816400803995787),(1473,619043167846122103570580537546),(1474,1085491220154384596),(1475,96718677800186443045756969),(1476,4612109392530448449568),(1478,1085466478122492072),(1479,8929224050653896777929),(1480,1666466566462398514),(1481,75566055071195378696274058),(1482,131945757810735),(1483,133603213631654),(1484,139100906021032),(1485,3568463639063061007711387785948629089034633248),(1486,16174817425),(1487,16711065705),(1488,38689205319407381120532512),(1489,8560329705972183711912),(1490,9335178535360469369037),(1493,132505379938449),(1494,1044962122311344342),(1495,136903761952921),(1496,12953297041),(1497,136905372786904),(1498,136905372664009),(1499,792320315380849830561017430048),(1500,8966117539901095518355),(1501,11806479192865622065184),(1502,139104932921525),(1503,9335178535359059812533),(1505,1135041812513849533),(1506,9335178530961013186717),(1507,623997044361407791259610415304),(1508,139100905865373),(1509,2535541388330389482724588045860896),(1510,132502963167313),(1511,12618090917005437370455),(1512,38689869442725882091987006),(1513,38689094508322055652835376),(1514,136905506881717),(1515,8892393620597372199057),(1517,1135039612752437449),(1519,9335178535360200933549),(1520,106394622792077815088644128),(1521,9224466514930870706330),(1522,9224493566766748229813),(1523,6494033123002691993736),(1524,9335178535360469106861),(1525,76473745663681218024734920),(1526,8966153550553756868782),(1527,1080992019110232241),(1528,133056410730662),(1529,25390246441294180282368039),(1530,139104932790485),(1531,134704336044232),(1532,9187564044322335940742),(1533,1139547611365736648),(1534,12618090910408166268998),(1535,114857140314786375599358012),(1536,1126003273486254227),(1537,10268852362),(1538,73450582312183786861117594),(1539,136904768684149),(1540,14020088512500852293692),(1541,8265136760399987286172),(1542,1842034374364004401),(1543,93696068076206600116174903),(1544,819750800968704143),(1545,117661771554950),(1546,113643491624268673533354039),(1547,127006881923177),(1548,316941063208429071974319644701),(1549,9224493566767822184658),(1550,1094478076094660755),(1551,130304208937128),(1552,1126033512942248149),(1553,1117015867454570701),(1554,58491143595821831534466739560715575328),(1555,1089990971155439762),(1556,34760233299147434503102514),(1558,100067437764751),(1560,626472622208523625060424384684),(1561,21270102383924464616588045829473239072),(1562,869298644012302493),(1563,12618090912057635045463),(1564,96718677547955175890878481),(1565,16980361403),(1566,16980123816),(1567,139104932790453),(1568,9335178538107838890165),(1569,134705812611288),(1570,1139547610023706832),(1571,132504104632497),(1572,38689094494810157191872538),(1573,8892375600151817486536),(1574,1121528813870399686),(1575,9187582063123053093072),(1576,626473226929692370600772370637),(1577,1135041812513890484),(1578,1135044011537268916),(1579,309520072249205630018011766801),(1580,1013431426757615773),(1581,80274080784518),(1582,132503232192687),(1583,114852675792881974466011165),(1584,37783396483989687744757812),(1585,851283145454321821),(1586,103916399558813),(1587,96718677800160054565314592),(1588,299615645129746793721500131360),(1589,1747432393037717551),(1590,123709890822301),(1591,1819489987075645487),(1592,1126002723327918234),(1593,316941969865886788396133883930),(1594,1126033512673779925),(1595,792729752825897095),(1596,981904030141407378),(1597,8486322025257252274310),(1598,9335178535359059763379),(1599,1044962122311000233),(1600,9150675058121249792105),(1601,122058341326990),(1602,123707608768654),(1603,9224371956378911269002),(1604,9224466514930870689962),(1605,1049465169229701254),(1607,1013431976446296209),(1609,1085497266528559277),(1610,66498447057536491931697290),(1611,67707852753721205614714937),(1612,9150670557827942441133),(1613,15975159617400802197518),(1614,9298023808193931911324),(1615,14429601930),(1616,12013617286),(1617,75566829861463123251609746),(1618,130304208887976),(1619,837765749099683982),(1620,1094498968963571890),(1621,73450582456316567458594962),(1622,75566792792319196463841419),(1623,1135009371148263485),(1624,8523413684433464967302),(1625,8043465016613079097377),(1626,96718788228419618215272465),(1627,599229174824033439647664390290),(1628,1040450824424702118),(1629,122060488687755),(1630,16980533470),(1632,111829918476942290041921591),(1633,1878064824006098994),(1634,38689094494803559316799526),(1635,11437499272096421175334),(1637,11142112670088899641361),(1638,134706416558269),(1639,1040455773099180175),(1640,113643749973274493660758072),(1641,120409141239978),(1643,11142617080943813640206),(1644,41543283761114278759935602358188392587),(1645,117659959230603),(1646,12282282122),(1647,1089992620221554834),(1648,8486511180284925698087),(1649,75566866745944070878543968),(1650,1121528813870399654),(1651,8855486600208513876112),(1652,2048095),(1653,1139533315029967005),(1654,63140926257734355373570601071201976372),(1655,1859699),(1656,71333560143779537324466315),(1657,9335174031210079281335),(1658,1121528814205796553),(1659,12322888963682485272590),(1660,13577380161131920097297),(1661,8264843975289668640829),(1662,871548477895258300936769241117),(1663,57128607958316401283940490),(1664,6973707026161670078602),(1665,120409074057386),(1666,11745247375),(1667,12215238719),(1668,842272098110234792),(1669,75564800543955386132217990),(1670,9224218816400871252138),(1671,9224218816400871252141),(1672,8892118868581959295122),(1673,2596448045819348736855267885908000),(1674,1126002723126616218),(1675,1040455773099180166),(1676,1080992019110371495),(1677,1035945574924869696),(1679,626473226671194738295756398762),(1680,995415378779332754),(1682,9335169526511208620205),(1683,837765749099544711),(1684,9224214306203972616334),(1685,8191345281055143190682),(1686,11677474879),(1687,102815948431406),(1688,136355683213429),(1689,9150287705671201398812),(1690,9150566928848098377817),(1691,1121530463741853863),(1692,1914087023149891622),(1693,74962256293718160435437736),(1694,8264979100320718872634),(1695,8302034744999134077076),(1696,12885418039),(1697,12886392895),(1698,106390194929471083826642961),(1700,12886327359),(1701,12885418031),(1702,1135026963334570077),(1703,9298248963432396005392),(1704,842273747646120104),(1705,1126021965251305611),(1706,76170628670473785845645468),(1707,1135041812513841332),(1708,98967926169768),(1709,1139547611231781052),(1710,6936818044912748806298),(1711,53199082445646305766228104),(1712,12953542837),(1713,106115422847144),(1714,106115489980585),(1715,3357699280217485934598),(1716,12953542831),(1717,9335178535360401997996),(1718,16980123835),(1719,9335178504020361101482),(1720,122058341204102),(1721,111225640025577860217970735),(1722,58337570675922776699854991),(1723,1135012671428460607),(1724,139101174456496),(1725,1121528814205984944),(1727,63171096878248091099578400),(1728,8892344075504718643412),(1730,136355549028417),(1731,9335178535359059763357),(1732,9187460452737296728210),(1733,1117024664621359272),(1734,1121523315976298665),(1735,3579091724402445123609),(1736,9150422813659485626426),(1737,869298094256545960),(1738,869293695874433181),(1739,1085491220154228889),(1740,16174817455),(1741,12282118282),(1742,9150566931049000927325),(1743,12953444525),(1744,1008885488952279121),(1745,1008923974476701785),(1746,1117015863091470423),(1747,1117015865172361305),(1748,1540294300586934359),(1749,12953444521),(1750,16711065689),(1751,1085463728873414798),(1752,131955691233424),(1753,1117015867252736089),(1754,134702456807590),(1755,8302021236950171861131),(1756,8597218688323234226386),(1757,123155503587415),(1758,123159664853081),(1759,128104850071694),(1760,1089973376687440038),(1761,76473561182720885484126380),(1762,9298280541959524524177),(1763,34155954870290006558629920),(1764,1044958273214808153),(1765,1022416083205062823),(1766,1080963972637270070),(1768,106114953126033),(1769,1013431976379154636),(1770,68009899714159784504950952),(1771,972877035851686024),(1773,1013431426891849943),(1774,6899906541816393212058),(1775,1008925627905581208),(1776,14631510227),(1777,1135044011469701289),(1778,131957301805227),(1779,76171551124784806201032882),(1781,114852565094406981922816029),(1782,12953444509),(1784,9224371956378910826579),(1785,32946327979816186408239144),(1786,139101174407344),(1787,1134986279256858705),(1788,702640713217220636),(1790,1135033558256771143),(1791,837766299459616934),(1792,100617126535334),(1793,16106922065),(1794,9187577558970112794791),(1795,7084252339176946802713),(1796,9298276032309361516649),(1797,999919525544738950),(1798,122056327938187),(1799,8043428987816261165072),(1800,2535600816706162270677567868739601),(1801,16309272795),(1802,1990875),(1803,72543851211628798608564368),(1804,1013424275099574408),(1805,75869024256230603103805609),(1806,62871522186870151340761227),(1807,106114416181405),(1808,100617059188874),(1809,136354877808745),(1810,136904768463029),(1811,122060488958091),(1812,16443252917),(1813,134702188298408),(1814,103371422700298190545748056),(1815,103372086810108647520862296),(1816,1040437629077037231),(1817,1427417853996326543445058974545909031668809757),(1818,133603213631623),(1819,34155253799430815851380785),(1820,1139544861982556347),(1821,12618117945200271351833),(1822,16711819465),(1823,9298262511619103187123),(1824,127005875388591),(1825,15237555603667027681305),(1826,37783396492988639789695036),(1827,9298280542513910939817),(1828,1040437628540108969),(1829,16779010263),(1830,9298280544163245916340),(1831,9298280542513239851177),(1832,8302034751046783672473),(1833,1089998117779464367),(1834,11437499273745889951799),(1835,1139513522210095258),(1837,75264524642109965081100456),(1838,139104933011688),(1839,102266795712559),(1840,1085491220020134100),(1841,69519950035413760782516358),(1842,102262299353139),(1843,36573585135081780064796704),(1844,702645114417979425),(1845,36573585135079581041541152),(1846,16980123829),(1847,9150620988537844391975),(1848,1909594969065898043),(1849,792320314938127972792055226400),(1850,11437260581316103290899),(1851,5111721883152100232445456947511441),(1852,9298280541963484004524),(1853,129666223386726832070721624),(1854,12323460920835161325582),(1855,126447528566823),(1856,91282385702867629347561486),(1857,11807051219837286547504),(1858,8965986917367544127627),(1859,132502896590993),(1860,106115489964177),(1861,15100756110),(1862,1824026575072108616),(1863,96718530118121073832067097),(1864,98967926202513),(1865,1837537373954220104),(1866,1012749804811233951241069928488),(1867,837770148085809267),(1868,122057535996049),(1869,7895909093815544946774),(1870,122056327962763),(1871,999885438738112646),(1872,136905574195431),(1873,136905574064281),(1874,76171514199765414411894955),(1875,8302034751047857315985),(1876,1013431976445845649),(1877,13577380161131920236561),(1878,75566829861467523177136274),(1880,279803768429039432424491483185),(1881,1049465169229701263),(1882,227057741840443),(1883,76473708765680675019514009),(1884,136904835883177),(1885,104575662488404121520398365),(1887,1121520017173348565),(1888,1121528813467713756),(1889,8117544790661948219532),(1890,1013431976714248337),(1891,1139547611231649980),(1892,15975398314778928013338),(1893,316941969976580762539573641245),(1894,8892344075504785686704),(1895,72846082666533005322363025),(1896,1121520017106231513),(1897,2176963526717933445159),(1899,9187564039927510958281),(1900,1121520017173250252),(1901,1121520017173250205),(1902,459421591307386920),(1903,34155622684767196247613472),(1904,91276187042908412123127846),(1905,950361788171845811),(1906,1085491220154384529),(1907,1085489020795486384),(1908,1139534415682797768),(1909,309514329703889416103032922159),(1910,127005875372207),(1911,9335174031211019157681),(1913,9335174029561080225960),(1914,37783101250491923128770592),(1915,1085494517279621265),(1916,810744151335379086),(1917,1121520017173348556),(1918,1139534415615631505),(1920,616566985941803192001534238888),(1922,623987673340987277690309951520),(1924,136345952133207),(1925,76171551124775457265172594),(1926,9150404794861318774800),(1927,1121531013698519208),(1928,102816619585650),(1929,43526052309510366742167584),(1932,96768164479022),(1933,277331515386208960439967612972),(1934,1135044011469643825),(1936,122606016217116),(1937,1826906),(1939,9298163401636814004317),(1940,1121528813870096557),(1941,1121528812594897041),(1942,616532829433521568185783402546),(1943,132504104697902),(1944,9664471121),(1945,2535600816706752579998725724938257),(1946,136343804387383),(1947,9298262516566905512115),(1948,1080987064529297504),(1949,7084234324780115484736),(1950,9187577550176570228888),(1951,6715299469142836846608),(1952,842269349196734606),(1953,981863890114265169),(1955,139104933027954),(1956,626473226929701381098629152980),(1958,38689795660254835611516976),(1959,70126220951324129169359015),(1960,8006828266634064593036),(1963,106393626163482031922216992),(1964,53174150319632040882461218977415028768),(1967,864770297587687439),(1968,1008911881324986431),(1969,846824135369770947384649113646),(1970,9298140877039728304144),(1971,9298239962829606625341),(1974,15033442369),(1976,85766269542459),(1977,1139547609419317416),(1979,79169199677487),(1980,6604510890821396422682),(1982,8929264565456209346729),(1983,972894628037730440),(1985,1544768760739938342),(1988,9334894775044209442970),(1990,8486344547653704319144),(1991,53174231592875126823705870541974265888),(1993,37782510950181813489213480),(1996,136905372663977),(1998,65289373713508319225839750),(1999,76473745542053789032677545),(2000,9335043392731394293913),(2001,76171514087164425658622131),(2002,38689869402176441069002778)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526287,get4 s2526287 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526287 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3aec061ca950fd1 0x20ac293884d080e 0x2c7918a9712ce 0x17fc796887e86cf) (w 0x1e643b884071982 0x205c440818f049e 0xd9e79183671056 0xed61b38d6d0015)) (q (w 0x39140b28e4f10fd 0x22041728305060e 0x3c8c44084d306a6 0x2740058367076a) (w 0x220204ec86710fa 0xd9e34382c5858a 0x219c005809d0d22 0x2440b0859a813b))) (q (q (w 0x25143078e5d0932 0x11ac04f43b59202 0x27e438887f06d2 0x2132218cb0506a9) (w 0x154c1da8527013e 0x21fa04fc00b013a 0x154c1da809f0d1a 0x14ca04fc09d0016)) (q (w 0xd7406343b59e12 0x66c2b9836f14ae 0x23fc06781a10346 0x149c1a983570632) (w 0x27e04f800b152a 0x1ed221aca911879 0x27a257c87b0426 0x17d204fc00b1ada)))) (q (q (q (w 0x311c33f86130506 0x154c01d816489c7 0xd4c11b823109c6 0xa2c2fa44e386ae) (w 0x1ed22c2c67f0506 0x14cc6fc858982a2 0xe94612887f08d6 0x22cc39c816516d2)) (q (w 0x8ec2938525109a 0xd4c1ab81d9046e 0x2c04e84e3013e 0x22cc39c83b489c7) (w 0x149c292884d074a 0x27c19784e2876b 0x19fc1358eac865f 0x2da406485250a4e))) (q (q (w 0x15cc00f836e89c7 0x2aec2c9819b0932 0x149c271855302ca 0x2da41a9835703b2) (w 0x378224cc00b013a 0xa0c32185f70a4a 0x19fc24c832d0c26 0xd4c1ab81d9013a)) (q (w 0x221a24cc09f0016 0xd4a271c6910d0e 0x3dfa2d3cb69186a 0x3ea2f2c41f18f2) (w 0x17dc31484490882 0x684064826b0bca 0x19fc5b483570b4e 0x15cc2a945e58a4a))))) (q (q (q (q (w 0x17dc20084508beb 0xd4c19682830516 0x11ac1ab822f0cfe 0x17941da887f1e62) (w 0x2740058799123e 0xcbc2718499109a 0x1e4a1dac527013e 0x68c798864508c2)) (q (w 0xe941838165046a 0x35842718a9d06a6 0x17ca24cc3570a4a 0xd7421e836f0bea) (w 0x118407d80c70892 0x68c0cd8f310a66 0x59406782350342 0x358433f8a9d074a))) (q (q (w 0x22cc39c83570a4e 0x213221ec52509c6 0xe9429985e59e12 0x74479882e10212) (w 0x1ce421e8307045e 0x14941ab84991166 0x2c271867f0a4e 0x27c19783b5013a)) (q (w 0x39b40b2400b90ce 0x5840b1823e813b 0x8fe7ab8674813f 0x2002005c0d10015) (w 0x344683432f9cbe 0x3fc204400b8016 0x11ac321888d10c2 0x1cc447a853308c2)))) (q (q (q (w 0xf7460c885c876b 0x138c03983b50792 0x10262728380876b 0x35aa21ec69110f5) (w 0x19fc0b184998c2e 0x1a6e1838e888beb 0x2c7234fc3eb1175 0x20c2358c3570636)) (q (w 0x3cc411f46c188fa 0x11f43d0423f83ba 0x14d429b83df0f76 0x1d5603787b48dfb) (w 0xc74744823f06a1 0x39b445c81650cfe 0xf7c7078df8847f 0x8fc5488f128eb7))) (q (q (w 0x11847cf8db28f07 0x5841a9830b0f06 0x79c0058527047e 0xc2c415423f8a52) (w 0x8fe11f82ff06a6 0x30f454a8a911cd1 0x14a40f3800b047e 0x11f4446423f907a)) (q (w 0x1b043e247838fb2 0x249674487ae8d83 0xe942918e9b10a9 0x13943f745238a52) (w 0x14d42698df69253 0x38ac78049578a72 0x263632186450462 0x269e44384e50fd5)))))) (q (q (q (q (q (w 0x26a637e84d30f05 0x26fe3ec846d10a9 0x255a494c9291119 0x10243e949a99352) (w 0x148c1c044098f7e 0x26fc204846d109e 0x68c5cb8c548813 0x10c2291c1610336)) (q (w 0x372445d44319662 0x2a441ab8f310346 0x14a40f3800b0b4e 0xa0c48449f78a4e) (w 0x19842fe8ea1139e 0xd4c440890985ca 0x79c29a873b125a 0x149429489f7074a))) (q (q (w 0xd443c589089407 0x280c23089bf131a 0xe9429381e70016 0x1e2e292852913ee) (w 0x1e2e3c58b3b1ac5 0x2c484cdb314c9 0x14a44fb83a503ce 0x1e2e3c585250a4e)) (q (w 0x29924c6c06f0f5d 0x149429489f7074a 0x29d617283529407 0x17f439d892d0cc2) (w 0x11844df86430812 0x149c0f3800b1406 0x149429489f7074a 0x149c48444098f16)))) (q (q (q (w 0x14944fb83a50812 0x102629481e70016 0x24243c5c52306ad 0x5840af8353065a) (w 0x2c4fb83a50812 0x149c292852903ce 0x8ec354887a8813 0xd5c73483a5040e)) (q (w 0x14a40f3800b0b4e 0x211a354c5250812 0x149c41287e3076a 0xed62928529074a) (w 0xf244168c190fd5 0x7cc29983b5169a 0x22cc46789130e72 0x260414581670cfa))) (q (q (w 0x39a41d2832d0476 0xd5c10381d91c3e 0x36cc292840906a6 0x14a40f3800b0d52) (w 0x134c3ec43b58a4e 0x1aa67b281570f96 0x14a46d98f310f26 0x1f4c0a687ea93ef)) (q (w 0xd4a543cb4d1407 0x4241704a899292 0xed654483b4953f 0x68c7988dc90f25) (w 0xed454883570d52 0x2c29285270812 0x37021dac52903ce 0x22941da44099302))))) (q (q (q (q (w 0x95442f47939512 0x21843f1886310ba 0xda42b9882884ab 0x258c0cd81a306c6) (w 0x11b40ab806f06ae 0xbfc3e288230f52 0x214c198866092c7 0x1d644c4433190aa)) (q (w 0x2ae453983630ae6 0x68c7988b970662 0x1cec49683570336 0x36cc1d28e690a6a) (w 0xb944b1878b0612 0x149c3c983531522 0x79c00583b50a4a 0x8fe11f883d0a52))) (q (q (w 0x4d409d84470189 0x1d661178f30876b 0x227c3cb85bf0c69 0x166424e45bf8f32) (w 0x1e4e72e894518ea 0xeb444f84330945 0x1e642bc88bf07ca 0x1e4a251ce6b14ca)) (q (w 0xf7445d47938c92 0x3d9469a8d4492c7 0x190a4d4c6fd1352 0x17e2539c5e908ae) (w 0x15aa544c6410ace 0x1912556c45f0c7a 0x179c55684590ad2 0x29ce53982a11512)))) (q (q (q (w 0x190c14f84590ae9 0x29ce53985f10bd6 0xa56118829506a1 0x14d47b280550d39) (w 0x44c26140558a72 0x221c53188828227 0x2ad61ee85388d3b 0x3e32563c1611ef9)) (q (w 0x96c4694acd9676 0x1a7634e888491a7 0x22f43db8d4f1161 0xb4c34048bd8f76) (w 0x8dc1a8816102fa 0x2cae0b08e46964b 0x15e43b6c8b30ed9 0x2e2e69e882496a3))) (q (q (w 0x26aa539ca730d01 0x57c11b8ba78b1e 0x23d42df85329753 0x116452b45bf919e) (w 0x17ac3404bc1803e 0x134c2df45eb8c82 0x1f4c3ea87cb0bfe 0x1fa22dfc7d90fae)) (q (w 0x21f443f87b51c22 0xd425ecc8811056 0x33e25eec09f0516 0x3702462c213118a) (w 0x84c2e64c25958a 0x3d32615c57907d6 0x9bc6e04c2f8af2 0x30ac43d426f9566))))))) (q (q (q (q (q (q (w 0x30f61098740986b 0x244698e8502c9 0x19445cb8e3502fa 0x2ad44d38a6491a7) (w 0x59255ac8b30e72 0x148e18283070a46 0x311e0be81a30ad9 0x22ec45e83eb134d)) (q (w 0x22f6459877f14ca 0x12724d3cba90b4d 0x3a845398bdb0c22 0xe944844a739766) (w 0x269c73489098a52 0x29cc07186810c9e 0x2294294833d047e 0x2da43588352934f))) (q (q (w 0xcf411f86808d63 0x17541d28d7e94e7 0xd440f08a730c9e 0x39a429481650462) (w 0x79c35889cf04ba 0x57c4e84a73934e 0x27444528a7293a3 0x269c35889cf04ba)) (q (w 0x116424e46b183ce 0x3a846268bdb0882 0x2f624d3c5551766 0x269c59285a71b66) (w 0x14a4358833d047e 0x8dc13749a781c6 0x37e24e8cb6906ae 0x22ec539cdf709ca)))) (q (q (q (w 0x1bc4a84b2594ca 0xbfc3d488291046 0x190c23080e3164a 0x273c4e9826f050e) (w 0x34ca4a8c1e713a2 0x2c9437e878309ca 0x229445987391cd2 0x79c4e88e6912a2)) (q (w 0x311a358c9a70d62 0xa842f8c6810be2 0xd5c0f38b3702fa 0x1f4237ec33d047e) (w 0x1ac437e495182ae 0x17345cf8c568dfb 0x1ed43f482f30426 0x269e415888110f6))) (q (q (w 0x27463e9846d109d 0x21ec3da83eb134d 0x1e8c1f587ea934f 0x1cfc4cf89a6964b) (w 0x3cc44fb88ba934f 0x22cc3b08c3493ef 0x21c43da887f114a 0x68c0cd82a10bd6)) (q (w 0xcf411f8357166e 0x17ae0f386b10dfa 0x1bf63e2846d1045 0x2c9645d8a991649) (w 0x2c943de869f110d 0x1efc23687e08d3f 0x6e64f081b8973f 0x2cdc4f0c19b1b81))))) (q (q (q (q (w 0x1ac40f38b6906ae 0xa0c1a84bd98bd6 0x30d661289cf013e 0x267c23e8c2b0f41) (w 0x1902623c899113a 0x3cca626cc5517ba 0x313417f88310d82 0x1cfc4cf85cd0aee)) (q (w 0x13941f582130cf6 0x1ea43ee882f105a 0x19ee0f382ff1066 0x315e3d18c3d0fd5) (w 0x269e27289a70a69 0x269c3de8c3d110d 0x11b43d649a798ae 0x23d429b83eb0f42))) (q (q (w 0x139417986610f22 0x1bf44df89d1173e 0x189c2b4843b155a 0x190c2fe8bdd1b82) (w 0x31342bb89a708c2 0x39a419e823f03ce 0x17ac3588bd90aaa 0x189e69886608ad3)) (q (w 0x39aa3c8ce691649 0x1ef4446888707d6 0x15a46d38e690f22 0x17ac5ec867b0a52) (w 0x311c33e45698d62 0x15a461a88bd10fe 0x17ac5ec8e690cf6 0x15a629481e70d62)))) (q (q (q (w 0x12722f5ce9d1389 0x190454484370b22 0x2d3233dc25d17aa 0x24245018529074a) (w 0x385445285291b66 0xa2c4e780e30cf6 0x8ec196825d1302 0x79c1a98357045e)) (q (w 0x8fc2b485eb0a52 0x1d465d467b867a 0x240c28cdc8d63 0x22f62ff88be8f23) (w 0x1a0400486b10ca9 0x15a433d80d901be 0x29922b4c33d047e 0x3442b4467b950e))) (q (q (w 0x242635886988ad3 0x24c04c838f006d 0x25ee18d897a934f 0x1ee24e7c06f0f75) (w 0x6941ca4a8780de 0x2e287800a872b 0xb2a503c1e7140d 0xbfc16642cb85fe)) (q (w 0xb3e17f82ce859b 0x1d22164c2ff0591 0x194452c474985fe 0x2a263288be494b3) (w 0x33da556c64f1c95 0x1484772451b8a36 0x2f663498eaa964b 0x3c9a5eec5111d75)))))) (q (q (q (q (q (w 0x14943584be58cae 0x229e05688a68d63 0x393a033c16300cd 0x96c6024c3582c2) (w 0x232e34988ca980b 0x3c0228ac515151d 0x1a2c5404a8f8b2e 0x269619a89a49503)) (q (w 0x2caa10bc333042d 0x1a2c6154b2b9202 0x289627a8a249857 0x2f2a5bcc64d16f1) (w 0x58c5b54bcb85fe 0x311e21b8e1696d7 0x1b4a311c64d0c45 0xcec63446d38676))) (q (q (w 0x31a60af8dc498af 0x22ba550c2ff1541 0xbfc74048af8d1a 0x1d063488740991b) (w 0x2c02648c5171cf9 0x1a1c58b43338666 0x2c5e17f8c489603 0x2c62392c5110e49)) (q (w 0x57c7314b1985fe 0x32ee28e8eb69893 0x28205bc2ff016d 0x1a0c19c40a18a32) (w 0x146617f8e548673 0x1452465c3351195 0xcec15845158d1a 0x289630a8a248563)))) (q (q (q (w 0xcca28bc5171851 0x144458043338d1e 0x1b5619d86d48a23 0x3362580c3df0a35) (w 0xd740144c298096 0x2cec59083528053 0x2e4a65fc5691643 0x253c210843906be)) (q (w 0x15dc571856a9727 0x30dc4454ae38b9a 0x24b417286270662 0x1cec12a8d530e42) (w 0x1a7c02a86990e72 0x51c00b80d11b66 0x2222198c529074a 0x101c3dc88831856))) (q (q (w 0x1a7c12a884d1312 0x15439f899f074a 0x240c3c885291b66 0x36cc34f805504aa) (w 0x34429483a5197e 0xcc407e811b022e 0x32fc2b4833d047e 0xb840e88afe80ab)) (q (w 0x4241848147069e 0x5c614800884ab 0xcc608f814701b2 0xcc402a80d11cd1) (w 0xcf411f81e704aa 0xc1470d40558ad2 0x9561a98357166e 0x1546268ce706ad))))) (q (q (q (q (w 0x32fc2b481e704aa 0x51c03a869880ab 0x15406f894101be 0x1562b4833d047e) (w 0x3644698bed06ad 0x1562b481e700aa 0x152198c6530661 0x15a66b6805581c6)) (q (w 0x2992313c0ff18e5 0x135442d469f914a 0x1a7e34f88d38fd2 0x17523a0c5790e81) (w 0x2dcc6e04aff8b5e 0xd4c1ab8319063a 0x30f22b4c0550ad2 0x32f42b44b738af2))) (q (q (w 0x15a602a833d047e 0x22d45f6c0ff0fd1 0x30de35582ca9857 0xfa261ec56910cd) (w 0x17343038605057e 0xafe31a863b0b92 0x177a1f4c0071851 0x227c5fe86350ab2)) (q (w 0x1e243c787210f2a 0x1cb43e54559880e 0x177e23987d08b93 0x216a396c0d90f21) (w 0x1e0449687e91bd6 0x30223c0c5ff1162 0x1fac42e84db0ab2 0x156643885ff0f02)))) (q (q (q (w 0x1a023c0c24705b5 0xffc509425584aa 0x9560f38254989b 0x2092626ca3d1899) (w 0xbfc3c487c51c86 0x22639ce451812 0x292c250844315e2 0xbfc3ce4cbf8a8a)) (q (w 0x1f6441988631c76 0x13bc664cc730f3b 0x32fc266887d109a 0xcb406c887f01be) (w 0xd5c17281d9013e 0x95461e80d106a6 0x3644411425583ce 0x36442e487be997f))) (q (q (w 0x39122e4c5ff08e6 0xbfc57a4cd589b6 0x1f8417f8cd495eb 0x208c4238b3119ab) (w 0x339e172885510a6 0x225bbcb7704a9 0x17242ac4cf795d6 0xb94068816516d2)) (q (w 0xd4c673835703b2 0x3fc3f845599522 0x21fc2ac88809a3b 0x156643e825516ee) (w 0x348e1968e9d0e59 0x34c641284db0fb9 0xce6738899f0671 0x21fc6648d3110f6)))))))) (q (q (q (q (q (q (q (w 0x2bd41804cc99102 0x21846ce8831080e 0xb946648ce695eb 0x222c19c88829993) (w 0x10946648889105e 0x203c50983d306c2 0x1564691827116d2 0x3445bb8a3d1522)) (q (w 0xd5c0ec820704aa 0x37c4848c3d06a6 0x76458f425584aa 0x102c5a4455986ae) (w 0x114c01c83790766 0x2431a865f08a2 0x10943bf8789123e 0xbfc25088b30f32))) (q (q (w 0x31cc2668d310a8a 0x1e742e485ff01b2 0x2bd44464379901e 0xb941bc45c98fde) (w 0x335442343798b92 0xde442a88531046 0xb94068855916d2 0x954590835301be)) (q (w 0x16a462f4379987a 0x1adc3c48399004a 0x2c5c4598c190356 0x1fb407f84db0292) (w 0x11cc17f827116d2 0x20bc445816510be 0x1f5442888890f72 0x16f41ab81d906f2)))) (q (q (q (w 0x95459080d111f6 0xd5c11d835305ca 0xe4453d402584aa 0xde62a485471426) (w 0x12c2acc4370985 0x47427481470a8a 0x37c1bc8009146e 0x95401280d901a2)) (q (w 0x298c7044025987a 0x3b0c2a242558eda 0xe94722437989ee 0x1ade436886b10de) (w 0x1e762a383b71705 0x1514247c48f1709 0x5840d18c548fdb 0x169e2d3832c9107))) (q (q (w 0x245658e1d15d5 0x6142c8848d01b2 0x260455986410c86 0x2cdc2d382830516) (w 0x7640f38c3d12fe 0xd5c44183530a46 0x2a3c3204185804a 0x9ba2d3c2830516)) (q (w 0x6142d38c550b16 0xd4c1ab85231106 0x2162012c1e7004a 0x6162298da906d2) (w 0xd5a445c3d30a35 0xd4c1858e6d13c2 0x941a988ff004a 0x23fe1f0851a804b))))) (q (q (q (q (w 0x24263dd8877139e 0x1d843bf8473057d 0xbfc45988810fa2 0x213443885791056) (w 0x2a443da887f040e 0xa842f880251506 0x21ec06880250336 0x94541882a8be3)) (q (w 0x18141e48338939f 0x136c07f84b30cc2 0x59c70981f310b6 0x9c418b89810fd2) (w 0x244c43f888102ca 0x2a5c33e878912ce 0xb944e782ff1166 0xd4c0ec85f1040e))) (q (q (w 0xce61ab887b004a 0x1ed44c081671995 0xbfc33e891302ca 0x8ec1ab81d9040e) (w 0xce447d835306ae 0x177c4264339939e 0x177e615885a8793 0x9619c8cbd0049)) (q (w 0x200219cc4ed0a8d 0x1d0441345f18446 0xbfc41688290f52 0x208c23588268e83) (w 0x1db412a8c80939f 0x212c23987ce84ab 0x2a3e776880093c3 0x2bd64cc81e1135d)))) (q (q (q (w 0x2d260b281771bfd 0x20024e9c9d315e9 0x219a57ac0251ad2 0x15e467c4b779cd2) (w 0x1ed4438887b0ec2 0x81c41582ff1166 0x2bd44008e310452 0x37c7054c2b804a)) (q (w 0x222442985c901b2 0x9457a88011856 0x200411183531662 0x95434e45c9804a) (w 0x17262e4835684ab 0x172434ecd991001 0x225c15f45c9804a 0x1ec43e687610efe))) (q (q (w 0x2994459886f10d2 0x8a43a08e13074a 0x17245418db31002 0x229215fc207004a) (w 0x219a444c5c91506 0xafc1ab4af588d6 0x21b44948a64857f 0x37b46d98889057e)) (q (w 0xd5a15fc0251002 0x30ae73488898452 0x9440088671bda 0x311c20f42bf857e) (w 0x242fc8147023a 0x37c145825d1a0a 0x8a410e832d01b2 0x20042a9835706a6)))))) (q (q (q (q (q (w 0xafc2e480251506 0xafe01288011bda 0x34023b4c31b0ed1 0x38c40c083550fe6) (w 0x31e41ae8f9c987b 0x3542fc8e13083e 0xa2c12e82890196 0xd5c114822306a6)) (q (w 0xd5c111821d02ca 0x200461e8553057e 0x32e2e480251506 0xa2611589d312a9) (w 0x26bc0cfc19f1bfd 0x25ec14442bf9356 0x2a0c400822b057e 0xa262e480cb004a))) (q (q (w 0x17264188763104d 0xa24400822b1dd9 0x32e07180cb004a 0x1f92144c3eb1ec9) (w 0xfac38447639a66 0x1ea42ff857908fa 0x20bc41487c5104e 0x1c7e0b0871e93a7)) (q (w 0x152261ec2231dd9 0x38c0124c479d9e 0x6a416440259002 0x273c4184c7385ca) (w 0x33266d581649903 0x1d0266ac9231cda 0x21823a0c2070452 0x24e453e4ce789aa)))) (q (q (q (w 0x32c66a802494fb 0x32e2728e32804b 0x20c441989d31059 0x34060bb87f293a7) (w 0x1dfc3ea857919a1 0x11f444c8783113a 0x269a44ec2551166 0x1eaa0eac20103aa)) (q (w 0xcd441d883f16e6 0x1fdc15e87a496e7 0x1e963e0852916e6 0x211442080cb0fbd) (w 0x1e9474e8d2d107e 0x51c03a87aa8f4b 0x46c3d2815702b2 0x39aa3d2c0090f82))) (q (q (w 0x1fde2948db31e62 0x210255ace9d1569 0x225b9c845117a 0x36cc3d287f7156a) (w 0x1eaa3fbc0250a52 0x95415e8ab582ae 0xcc46b885bf18b6 0x36cc01287a50fee)) (q (w 0x20fa198c0d90a52 0x1f522dfc83b16e6 0x1f4c3ec87cf117a 0x1fd412a85bf057a) (w 0x14a46d980250662 0x1fc08d81468663 0x1f423d2c0d90012 0x17fc45847f7857a))))) (q (q (q (q (w 0x1f4c3ec87cf0faa 0x1e9419848b18efe 0x1f7474e86988663 0x20b441789d30196) (w 0x14a46d982ff1066 0xaf445840cb8662 0x14a46d9889d1166 0x36cc06585bf8b7e)) (q (w 0x1f12065c0250a52 0x16fa44ec82102b2 0xcc4065889d05fe 0x32e2948db3004a) (w 0x19442a98c051bcd 0x2a0c065433184ca 0x134c70988248b7f 0x1f1415e85790b92))) (q (q (w 0x2084419882d1052 0x1726012852905fe 0xe92458c2ed1d1d 0x1a642948a651d3a) (w 0x39ac5328e130512 0x36cc06585bf0b92 0x22c43e948bd8a52 0x22f441f8887105a)) (q (w 0x16fc2e488b30dee 0x32c2948db3004a 0x36cc03a89f68b7f 0x353433d45c98a52) (w 0x14a46d985c91c1a 0x227417f86991c26 0x942df80cb1506 0x226a065c0d101c6)))) (q (q (q (w 0x3a4c7468a9b18de 0x35c42645bf94ca 0x22c61ee85cc8b93 0x22f62bc88b30ec2) (w 0x20d24e9c0570131 0x9441d80e31b8e 0x51c62d87aa93ef 0x25044fb815701b2)) (q (w 0x27de06880250f82 0x27dc23580e31069 0xf7445649f7804a 0x1f040ac88ad857a) (w 0x27dc19a87ff004a 0x19b426347ff81a2 0x154c0288a591d5a 0x3e22336c2df05c6))) (q (q (w 0x27de32682e10626 0x1ffa52cc4d50e49 0x22b43e247ff8f4a 0x208406882ff1052) (w 0x22b601282ff0ffe 0x1ffc45680d11139 0x200a3ffc2ff004a 0x20fc41683350f4a)) (q (w 0x1e9601282ff0ffe 0x3e22336c2650cd9 0x19b23ffc9f7036a 0x2c0a336c0070c9a) (w 0x26c23fbc8710fee 0x257c16f48038212 0x36cc3fb883c915b 0x2004294802501c6))))))) (q (q (q (q (q (q (w 0xadc6f947f781a2 0x232c6b983e30576 0x3b7c37b876111b2 0x1e821f1c2111166) (w 0x1f1a465c0d11472 0x56446548d9956a 0x1fdc465c83d02b6 0x180445f47f7804a)) (q (w 0xf941f184750946 0x1a621f1c211185e 0x5343e344a38fee 0x180608387df01a2) (w 0x200432b83e310e1 0x9406587a5107a 0x41c06887be8197 0x20f4065815902a6))) (q (q (w 0x22f21f1c4a3004a 0x4143f347f78422 0xf8c0a987f70012 0x128c41e80cb1002) (w 0x32e43d80250f4a 0x38c0688db312c5 0x21321f1c7a50a52 0x1e9623584a381c6)) (q (w 0x2213dc27b106d 0x32e06580d91286 0x41c0a981590f7d 0x22300c0d10c02) (w 0xf8c06586010156 0x15f2065c87b004a 0x3a3c15a876d05d2 0xf8e45986f7057a)))) (q (q (q (w 0x592065c0cb10fd 0x194452147f79e82 0x109c1398e36917b 0x29941d488b507ca) (w 0x3fc7658bdd0692 0x1bdc17584d5001a 0xbfc46787311166 0x19b6336833084e7)) (q (w 0x1fe429a892b1ec5 0x36ca4d0c5291342 0xcd453289f781a2 0x19b446985291342) (w 0x112409e49a19286 0xa1c31280451487 0xc5433982e105be 0x29944ab84cd0c9a))) (q (q (w 0x255e69688b30e72 0x265408889eb1719 0x255c54dc1b700fe 0x26840688db31d3a) (w 0x32c012866d107a 0x1e7c4d2466d8a52 0x2a6c3fd8957866a 0x19b43e587af057a)) (q (w 0x20f44d08e9d01a2 0x19b607180cb004a 0x1a6203bc0771b5d 0x15ec2df466d8cda) (w 0x298c63386350576 0x1bdc3cc889f0bfe 0xda443a49a19166 0x1f3a54dcda908a6))))) (q (q (q (q (w 0x1f5255acbcf01a2 0x1bdc53c8ab501a2 0x39ac1e987291166 0x1e6444f88cf107a) (w 0x2294012884d08d6 0x2ad607180cb0cda 0x1f625b9c0d10fa1 0x30161f18bcf81a2)) (q (w 0x1fd438e8cbd1065 0xf8c5b94c2f804a 0x133c2688c2f107a 0x9433687f514ca) (w 0xf8e55a87a510e2 0x80c500822702c9 0x17f42fc825d053e 0x2ae415e874f0802))) (q (q (w 0x3444268c810f8a 0x1c29480e300fe 0x239c46e474f9042 0x198c63382bb039a) (w 0x1c04355892d0692 0x1d1439d8bcb05da 0xbfc2698535107a 0x128c148846b1102)) (q (w 0x176c01c80251056 0x19b41f18cbd03ce 0x89c68041cd956a 0x237615e8a2087c7) (w 0x211426784d11809 0xbfc38e8a6510f2 0x2ad465e866d1056 0x374426846b004a)))) (q (q (q (w 0x5dc0ff40dd839a 0x216a336c227039b 0x11e477540dd81ba 0x26845c48c671c8a) (w 0xbfc45986f705da 0x22cc37b8b9a91cf 0x1440038cd8956b 0x22b63298cd3115a)) (q (w 0x212c42889a110a9 0x17fc39a484b88a2 0x2686329868090ab 0x239c3ea4ab981ba) (w 0x2eec6338eea8fab 0x212a473c82910f2 0x2004261840101c6 0x299426688cf0e52))) (q (q (w 0xaec1b985be9097 0x1d1c2bb876d0776 0xf4c425888118ce 0x1bdc065883d1176) (w 0x1fd440080dd1166 0x1e0a1ddc0251572 0x35c36088990faa 0xeec235847d109a)) (q (w 0x14a40128801107a 0x168474a43bb9572 0x15dc1be85d11d26 0x17fc53186350576) (w 0x22cc3bf83d30f12 0xafc0e086308b7f 0x2e241a482070576 0x1bdc2df882f05da)))))) (q (q (q (q (q (w 0x20f445988bb14ca 0x32c55c83bb114a 0x7063d28881004a 0x70215fc28718f9) (w 0x346a0e0c0dd12c2 0xdd4426836911ce 0x22ec37b8729089e 0x11ac45988cf14ca)) (q (w 0xeee3fa8801109a 0x14403b84bd0f51 0x1de17f88290012 0x1dc467872908a1) (w 0xeec0658331109a 0x105c198884d08d6 0x131426384010836 0x3740e0864f004a))) (q (q (w 0x13343d28a6480ef 0x943fa83bb80ee 0x1d3a20dc1c10662 0x133406c80090aa6) (w 0x94065833105fe 0x70403b841b0776 0x1b2c03bc0dd12c2 0x1f7a06ec0770236)) (q (w 0x1a7a0e0c84509ca 0x1e9403b890501ba 0x1da06ec0770156 0x1dc08c80dd122a) (w 0x5643d0407781ba 0x232c00440dd82b6 0x18044e2411981b2 0x46403b4331804a)))) (q (q (q (w 0x1de03b8331004a 0x2c4c3ef81510f55 0xcc607188ac8233 0x18621cfc39f0ed5) (w 0x184455743bb84ba 0x99c20c85fa8837 0x1c0918cd88833 0x16fe71e83fe897b)) (q (w 0x275a1cfc11d073d 0x26b2300c50f0a8e 0x293230cc3c30cd2 0x18c62428a19077e) (w 0x1e82334c2b30fa1 0x376c4eb469f829e 0x275a300c601145a 0x287c28786010a86))) (q (q (w 0x18065248a2d13ae 0x1d1e0a581550f45 0x1a234fc69f0f7d 0x1d3e04a809b03b6) (w 0x143c2a484831491 0x1ed2300c60113ae 0x2f6440c476b97b2 0x162c5d647838f4e)) (q (w 0x1f560cd8de28f4b 0x1fd672d858b0ada 0x121456b8413159d 0x10e422285f88827) (w 0x275c28785449097 0x232e52080e6915b 0x287c25c838508bd 0x18044eb850f0a82))))) (q (q (q (q (w 0x130c08e8c9e8973 0xedc22b80db0a1e 0x33a425c88ad08fe 0x2924516860113ae) (w 0x2e41248280876f 0xa06199887e8173 0x49225cc67f0a91 0x41464f450f81b6)) (q (w 0xa0440b450f8a1e 0x3ddc4004281876e 0x1a7a300c2070402 0x1804140869f8e8e) (w 0x11c026810707f2 0x8045ca88008c03 0x52c3ee48ad840e 0x262c5e948e78f8a))) (q (q (w 0x3614456828111ce 0x38c46b81cb0c02 0x41c026804701a6 0x12e432886490a1e) (w 0xbcc0814601876e 0x21144068329051e 0x5940b388210fbe 0x2c6c4f582050456)) (q (w 0x41c00380fd1a22 0xa6a081c047009a 0x2c5c2ef86a51da6 0x2202147c3b70f32) (w 0x21fc40b828f0d06 0x420784b08bbf 0xa6c0f8816d131a 0x259c48982c3049a)))) (q (q (q (w 0x2a5c33e87030d4a 0x133440b83b70f32 0xbcc3f7400187f2 0x22042ef80010d06) (w 0xb0e10383568003 0x40c4008001107a 0xbfc083803901fa 0x103e3e1880c8207)) (q (w 0x177e43f8669102d 0x8a441e41038206 0x1a0c44348ad9636 0xbc451949158d16) (w 0xa3c381829b02d2 0xedc17f87990d4a 0x22041e780730cd2 0x205c48a867d0e32))) (q (q (w 0xffc456880110fe 0xd8c41582ff0206 0x10e422380e308be 0x355433280d3084a) (w 0xe4083804d033a 0x112c300850f000e 0x1944324867f0bb6 0x12e41de83d301fa)) (q (w 0x17a422f4103876e 0x19fc1c683850c7e 0x111c20d8360888f 0x40e25c83bd0206) (w 0xe8220dcd1d10c5 0x2fb442d43a18772 0x25ac07f828e8773 0x1e9c3d787bd0f46))))))))) (q (q (q (q (q (q (q (q (w 0x53c3df428f9cbe 0xa0610782810e8e 0x1ef43d482ed051d 0xa0619e81cb0502) (w 0x2147c66910fd 0x672f83b90bbe 0x20c41e7868311f1 0x26ac10388810002)) (q (w 0x28c44258565052a 0x397c1b18281107a 0x20042098aa508be 0x34c03584250872) (w 0x250c1e983ff01c6 0x152451d81471aaa 0x19fc2ed844b033a 0xe400386510c92))) (q (q (w 0xedc08189b715d6 0xa06646882a8003 0x245433e8913095e 0xedc4008e5f10fe) (w 0x117c2f7856b088e 0x28dc1ff838d070a 0x15244a1806b01c6 0x427b8e0d09f6)) (q (w 0x19fc08189b715d6 0x2212000c6510c92 0x94081c6830d0a 0x20f214ac3b70cfe) (w 0xbb43a5438d9776 0x219c41e887f0fa2 0x133406983b705fe 0x17a432144138002)))) (q (q (q (w 0x19fc2098b0d1b72 0x141a209c64914f6 0x8dc32480011c3e 0x104c4bd8a6d0baa) (w 0x104e32480010a0e 0xa4212ce9d1369 0x38420983bd0a06 0x192400085070cfe)) (q (w 0x399a209c6491102 0xedc433887f1e62 0x1ebc0ad8836888f 0x12e60ad87b488bf) (w 0x3cc2287c2ff176d 0x18fa2b2c67f1d3e 0x2b8c22385770bce 0x38c10985cd191a))) (q (q (w 0x38343da880100d6 0x240838e9d1286 0x1b5c38a899f10f6 0x14dc3a287390e7e) (w 0x38443386870aca 0xedc17f867f01b6 0x111e3248507099a 0x3a743da80d312a1)) (q (w 0x36c07088670012 0x192428384470cfe 0x192400084131102 0x143a000c6511056) (w 0x1f444b582bd0f3e 0x121c440883d10fe 0xbfc0008649090a 0x1fa2209c867076e))))) (q (q (q (q (w 0x20f4223c7d10296 0x121c2418c6d0acb 0x104e20988670002 0x177e3e5814b0fc5) (w 0x205c34182b30ed9 0x38c440887f0fa2 0x12142438a7b0aee 0x423086490a82)) (q (w 0x387a2f4c3b705fe 0x25ec1de8ee7046e 0x17a428385ef8a06 0x104c000843f0c92) (w 0x9243028cec8bd3 0x22d43b688b70f12 0x3fc40b82b31166 0x1fa4081829505e6))) (q (q (w 0x216c43d887f0fa2 0x31b41db82ff1102 0x133424284870906 0x19242f4886708c2) (w 0xe32081c4130002 0x133429a87450e02 0xa561db8a5508c2 0x1f421c6ccb3106d)) (q (w 0x34c209c83d02b2 0x81c44082950bd3 0x14a428183bd1dce 0x19240818001087e) (w 0x18063bb8608852b 0x20043da807d0131 0x2f2c108821b040e 0x118442d883d10f6)))) (q (q (q (w 0xef414a88810bd2 0x10fc2948503078a 0xa5632481030002 0x14a4283843f0bdd) (w 0x2a440b245e98c92 0x18166e883568bdf 0x22e2334cbb11e61 0x1184334853305fe)) (q (w 0x13342f484e3076e 0x192408185290a0e 0x194441582950002 0xbfc7bc8b068003) (w 0xedc5c44103876e 0xd6c1ae8502852b 0x429386808a0f 0x17a625c88668003))) (q (q (w 0x1ec2334c6131581 0x37606e87cd02aa 0x40a38ac3bd0f09 0x6e2081c2f301fe) (w 0xedc75a41b983a6 0x1dde51583568e97 0x21fa3c2c68510f5 0xf7442e479f8d06)) (q (w 0x22b62bc8bd89097 0x21fa45cc3f50a91 0x254641e88f98d1e 0x80a4b0c41310cd) (w 0xd6c605496b845a 0x26b661b8744931b 0x275e41b81530fc5 0x20e2515c211068d)))))) (q (q (q (q (q (w 0x21ea46cc0dd11b2 0x219a516c87f0d16 0x120c4874a318d1a 0x20fc0a987ea8907) (w 0x28ce1db8a65169a 0x32f2468c8d1107d 0xedc44d4a418a4e 0x292619a8e729137)) (q (w 0x295641e86891101 0x2abe3d9816f0f4d 0x342255cc1b71055 0x57c5d34acf84c2) (w 0x236e5c088da95af 0x2b3e1708acf05bd 0x23f2571c18318ed 0x2c1e28f8c6d18b2))) (q (q (w 0x236a401c3091005 0x15d2086cb81021a 0xf3a46dc36d0306 0x2a92589c3b71c06) (w 0x206258dc439087e 0x21ba5b9c87302de 0x190a271c4e31e72 0x91c2fd4b81888a)) (q (w 0x1fa40a9883c9713 0x299e1db8a66972b 0x26f65f1804d1379 0x45528b1b06e1) (w 0x2e6e1db8d129637 0x14e2227c3b7089d 0xedc29a4539876e 0x12ce1db84b28a6b)))) (q (q (q (w 0x12b2258c3b70961 0xedc29b44ad876e 0x14ce1db85328a6f 0x1152229c3b708a5) (w 0xedc2284455876e 0x12d61db84b488a3 0xf3a1e6c3b70799 0xedc1e543cf876e)) (q (w 0xf461db83d08797 0x2992576c3b715d9 0xedc4a64a65876e 0x14261db8508929b) (w 0x1c0a531c3b714c5 0xedc5514703876e 0x22ce1db88b29547 0x1d7a45bc3b7116d))) (q (q (w 0xedc362475f876e 0x1e661db87988d8b 0x233a54bc3b7152d 0xedc33e48cf876e) (w 0xf61db803c8cfb 0x2a8244ac3b71129 0xedc58c4aa1876e 0x1c3e1db870e9633)) (q (w 0x27e245dc3b71175 0xedc60c49f9876e 0xc061db8300974f 0x22ba384c3b70e11) (w 0xedc55348af876e 0x2ede1db8d8e954f 0x22fa5d0c3b71741 0xedc3cb48bf876e))))) (q (q (q (q (w 0x2eee1db8e448f2f 0xcca45ac3b71169 0xedc7354333876e 0x2f4e1db8e669797) (w 0x3b2a5f1c3b71de9 0xedc6624bed876e 0x1b4e1db86d2980b 0xea236ac3b70da9)) (q (w 0xedc58b43a9876e 0x361db800c962f 0x8fa605c3b718ad 0xedc76f423f876e) (w 0x30be1db8fa49833 0x1522b4c3b70ad1 0xedc12a4055876e 0x2d461db8b5084ab))) (q (q (w 0x1ada462c3b71189 0xedc0c246b7876e 0x30de1db8cfc830b 0x1db24d4c3b71351) (w 0xedc54c476d876e 0x19ee1db867a9533 0x2152012c3b70049 0xedc03b4855876e)) (q (w 0x255e1db895680ef 0x2a6a39ac3b70e69 0xedc0654a9b876e 0x258e1db89628197) (w 0x9ca619c3b71865 0xedc55a4273876e 0xede1db8740956b 0x3a842c585af1c99)))) (q (q (q (w 0x314450e47419af6 0x2c6e50f8b1a98a3 0x315e035806f13e1 0x154a62dc72908a5) (w 0x24742284c779d42 0x14745c2491d8cf2 0x31de2428c7715f2 0x20022fccde10bf1)) (q (w 0x19fc5c24c7d8456 0x2c7441e4c7798ee 0x265c50e4b1d9356 0x22043448b1d146e) (w 0x18f4309849317d6 0x8c42d8499798ee 0x2fae7878af8963b 0x150a334c66902c9))) (q (q (w 0x265c7304c778a42 0x265e290887d1d7e 0x2ed25f5c55317d5 0x32ce27c890f143a) (w 0x672662c51d11f9 0x184c7cc8cc50862 0x32cc52a85950c7e 0x190a218c87d132e)) (q (w 0x32cc52a897b0cca 0x2f547cc8165132e 0x2c44610463f90fa 0xd844cb887d0c7e) (w 0x3e640b282310e2a 0x32cc52a8bd50862 0x265c50f887d132e 0x2b845f542318862))))))) (q (q (q (q (q (q (w 0xd8477383c3046e 0x21f46598a55163a 0x15042498485091a 0x17e211bc9970462) (w 0x31b41a9890b0506 0x2c3453d85530c7a 0x32cc52a82370ca2 0x8c42a0849310fa)) (q (w 0x8c42498a0f132e 0x640c54231932e 0x8de035851a8033 0x10c60ff8eb30401) (w 0x211a249cc911099 0x150624988590a36 0x21644238adf1021 0x19963c288808c7f))) (q (q (w 0x17342e581cf0b55 0x1c563268d1e8b57 0x1c2a3c2c057026d 0x24a4cbc47708f6) (w 0x1f544d14a0f80ea 0x23dc29c47d58b16 0x9f61f6827c9347 0x59451b85af15c1)) (q (w 0x28745608f990c36 0x2a3a13ecbbd04fa 0x29ee1a58a49040e 0xd5a547cdb50c85) (w 0x16545fb4ac19696 0x14da586c6450c86 0x7ba588c3d509a2 0x16bc64941938326)))) (q (q (q (w 0x2b840ee8a7083df 0x268e4d189a483bb 0x14ca007c193001d 0x11ac0c9c8cf11ea) (w 0x1fc2644ae18d1a 0x2d2e4968a96963b 0x2fae02b8107026d 0x29225fbc3351831)) (q (w 0x35446b74c1985fa 0x3cec41c4c2182ca 0x331608f8d2a9923 0x1eaa668cda9106d) (w 0x4846434cd987c2 0x32740fe4c878ca6 0x33b64f5816499d3 0x12f267ec1b71a52))) (q (q (w 0x6042ba44bd8ca6 0x8fe11f88389a03 0x299a510c5ff1441 0x90c22a4d09880e) (w 0x90e352891f053a 0x19fc200840719c5 0x34467b6883c99c7 0xd8c1b4857310c9)) (q (w 0x34762cb86409a27 0x3e6429d853f18a1 0x101c25a4c518cfe 0x347e349887a896b) (w 0x14fc3224d23907a 0x30fa29fc5970ba2 0x3474694c165143a 0x23e40f085ad0cd6))))) (q (q (q (q (w 0x592335cd11107a 0x3dca4f3c67f13ce 0x2cfa29dc9e70a76 0x7bc29e83ed07e6) (w 0x23e433f853f0a76 0xfce3358d11107a 0x19d429e8cf5121d 0x3144694453b8cfe)) (q (w 0xfcc29d85ad0b5e 0x21ec41e8d1111f2 0xfce52a883d0d26 0x14ee2d781d30ced) (w 0x12f229ec6490be5 0x254225ec1bd00a2 0x34441f68d11143a 0x73c0e382cc8a7f))) (q (q (w 0x103e0e5840e8cd7 0x3112027c4ed009d 0x254429f8a5507e6 0x93c48e453f9a22) (w 0x2476565854691f3 0x347a4a8c6491e91 0x151229fc83d0a7e 0x93c14e49e789fa)) (q (w 0x314645c8ee8967f 0x2cf61ae835f1679 0x200247ec8fd1dd1 0xdc420e4d1d98ba) (w 0x348c47e8d1086e3 0xfce52a83f30a7e 0x2f1220ec4bd0375 0x186c79544bd8b5e)))) (q (q (q (w 0x2dfa29fc5af12e2 0x46c3ff4a559166 0x12c620384b08fff 0x1f925bfc40708a9) (w 0xfcc41c88270efa 0x343e1108d0e978b 0x3802628c52118a1 0xe142b54d1182ee)) (q (w 0x267c33e456b957e 0x29544cf86329a3f 0x136c08146338cfa 0x333c6df856c8207) (w 0x1ca422a4d238b3e 0x345633f8d149a53 0x17da661ccc3152d 0x34ae33f828b0506))) (q (q (w 0x19124cdc3051335 0x2c543624d2d9552 0x34c608d89c4962b 0x34ce03d802b0135) (w 0x1fb26a2cdb115f5 0x14d26a3cd9718da 0x2347a84d4f89a6 0x354e2c785d6811b)) (q (w 0x6c4183821d1a19 0x6e00d836e9a1b 0x343a6b4c00b0939 0x12fc20f4d0f9e52) (w 0xb7c2fd89210166 0x2ce32882610b0a 0x66100801903fd 0x32425fc0cf1275)))))) (q (q (q (q (q (w 0x24ee5d789449243 0x200a6b7c5210015 0x13c459e48038ca6 0x2d605a826c89e3) (w 0x22e259ec3eb0a6d 0x3b144878495892a 0x35f61ee85389ae7 0x35aa6bfc57717b1)) (q (w 0x23526b5c1630c3a 0x235648784f50b1a 0x6a596c1971659 0x354c101856f070a) (w 0x233a00dc58f02f6 0x15dc451456f8e36 0x163e2ea85d1040e 0x228e7508c531765))) (q (q (w 0x98456784bb0bed 0xb5616a865102c2 0xb7616f878d05b9 0x198a25dc7831019) (w 0x10dc59747839696 0x12be25781f28f1b 0x2cbe23184690e15 0x29e637b877f14f1)) (q (w 0x11b429c892b1b51 0x1a1c2728ba09257 0xbac1f9889a9697 0x233a6c1c33d029e) (w 0xa526c2c36918b6 0xbb43c14d8f8436 0x36762ff87968f07 0x5c62a881710ac5)))) (q (q (q (w 0x2c6a2b1ca4707e5 0x2ac628f8ab1090a 0x369e44084db0fd1 0x36be41882ad1041) (w 0x2662555caab0d89 0x2a824ccc15f0b5e 0xacc3dd4aa1849e 0x148c1ab4db58f42)) (q (w 0x24ac417452386a6 0x20be41288270f8a 0x18226e2c3910b35 0xbb43c1865f0866) (w 0x253a304c8b30f12 0x48600381210f36 0x20023cdc0ab1801 0x13f42a34c01840a))) (q (q (w 0x2a7e18a8a9e9b8f 0x144a52dc31514b5 0x14342654dcf8e42 0xe447d1450d898e) (w 0x99462a859b06ba 0x2e340ff435d84b6 0x2b32336c25b0cda 0x145c42b4acd9656)) (q (w 0x10dc32145179092 0x1e82595cd570842 0x37c42284b8d88da 0x355e3cc891f14ca) (w 0x37666368afd1df5 0x20f26edc40710b5 0xda45bf4de78422 0x334666888349bd3))))) (q (q (q (q (w 0x17624afc0df12bd 0x285c01985ad07e2 0xce0d3839301ee 0x38fa07bc1b70cd9) (w 0xed20d3cf371486 0x344131831100ba 0x165c0b2895f0236 0x19b612d826518aa)) (q (w 0x247c7178e6914c9 0x206c3fd4a178f32 0x1d1c19a88050ff2 0x285c3e0883d1ec2) (w 0xb841d2867f1472 0x34414f80f719a6 0x9941f980e30236 0x283c01485d48e8f))) (q (q (w 0x1d1c0f081d90ff7 0x2b340688395091a 0x6d4001829f01ee 0x31542cb816512be) (w 0x1184132825b1146 0x36143d6466d8cda 0x262422848058f66 0x1e6448f884d1b0a)) (q (w 0x36dc40dc8011a96 0x11841f98361093a 0x285e33f8146941f 0x19b402081df05c2) (w 0x2cac08d80d1141e 0x3dc566859504c6 0x257c0da80e3053e 0x228c62a859702ca)))) (q (q (q (w 0x17520efc26504b6 0x178a0f1c1db03c6 0x352c202466d9312 0x1d1a202c7c11ec2) (w 0x34464e87479b7a 0x38c14f80f7159a 0x165c0b2895f036a 0x99412d88a318aa)) (q (w 0x34416987468f83 0x6d414f80f7159a 0x3154451859702ca 0x257c071825b04ca) (w 0xb840f087fa85a7 0xa40f187c105a6 0xc06883950236 0x165c0b2895f036a))) (q (q (w 0x38fc132825b18aa 0x69a0f1c1df0c86 0x269a0d3c31100ba 0x2d5403a82d380b2) (w 0x96c0b2800301a2 0x11542038a868e8f 0x1f061b4885b0a36 0x21343e0866d10e9)) (q (w 0x233c48f87710e36 0xf4c6a589a10f32 0x78c29085431002 0x17f479b81a70e8e) (w 0x5941f981df0c86 0x31544518597159a 0x3dc12d8265048e 0x257c08d80e3053e)))))))) (q (q (q (q (q (q (q (w 0x77e1f9881a834f 0x15c40ef852513a9 0xb8454f8a531782 0x1184480864d01c6) (w 0x7c4037880483c7 0x20046a586c50dae 0x78c0d48555151a 0xcc4f982070472)) (q (w 0x3e641f9864108c2 0x1ffc480815f0b2e 0x3dc071811b034e 0xc14f826304ca) (w 0x10f42b4403392be 0x138c2b440f790ce 0x352c46741a790ce 0x15a443341e387e6))) (q (q (w 0x19b64e88868887b 0xd723a3cc5b03c5 0xc14f87ff1a2e 0xd764af80e30066) (w 0x15541ae8d6d0f15 0x36f40ef435d84ca 0x51467e81df9a2e 0x34407180030cfe)) (q (w 0x77a3c5c5550236 0x34407180030aaa 0x99414f895f06ba 0x9941ae878b1286) (w 0x257c08d829f04b6 0x1e2e5048bd883bf 0x1c9c41e899f0ed5 0x1e2c54d476b830a)))) (q (q (q (w 0x1dac42f88410f72 0x178e6ed85e28ed7 0x1dcc3c5c7290309 0x15c4426887d0bc6) (w 0x190469684610bfa 0x18f462147b98c8a 0xa7c07181df0f72 0x1daa31ec265048e)) (q (w 0x15dc31e864308c2 0xd7414f80e30f72 0x77c4af811b15d6 0xcc43d824704ca) (w 0x38c2aa80031a2e 0x2134132829f12be 0x30a40a3403381c6 0x46c01986530a4a))) (q (q (w 0x257c131826501c6 0x77e26a8ba08067 0x15d2131c43b0845 0xd2a1aecd1708ba) (w 0x190a21dc83f1ece 0x20e2131cc2704c6 0x3684434445d99f6 0xc169463d9e62)) (q (w 0x1dae17e87a285a7 0x21ac42b8d091091 0xcac02a88668f73 0x35b459c80331002) (w 0x264c0198c308f83 0x96c132830b02ca 0xe9435647fb8f82 0x149c292884910ae))))) (q (q (q (q (w 0x154436886b10de 0x59411181cc80ab 0x15440041cd84b6 0xb941688309039a) (w 0x1f04132824706a6 0x15601987fb0656 0x220e6c99b12e5 0x19fc4a386c3114e)) (q (w 0xd5a12dc05515ce 0x96c18281650336 0xa8433f8947039a 0x35c640405580aa) (w 0x15472083b70d82 0x2ab400041cd85fe 0xb463468b9a84b7 0x23842f984b715f1))) (q (q (w 0x149443043b78cfe 0x10ac2ee8256896f 0x134c31387350146 0x149c4fb40a385e6) (w 0x30dc05189ac84af 0xbcc195829104ae 0x20c43f780ff111a 0x22243dd40a380aa)) (q (w 0x37b43f780a302a2 0x30aa051ccd5096e 0x2da46ca425781a2 0x10ae4008dab04ae) (w 0x215405b8d2b10a1 0x240c179873b0802 0x368c52787e10a6a 0x28c195852716d2)))) (q (q (q (w 0x2de0688cd5094a 0x220405b846b14c9 0xcac051842b1992 0x2de17f880119aa) (w 0x129405b8b690749 0x20ac4008cd51992 0x15441540b780aa 0x1f47988bd28657)) (q (w 0x1da41aa8d4d13d2 0x129466a80a3043a 0x10ac05b832b05fe 0xf7444340b79002) (w 0x10ae1ee866c8657 0x3c846d98a9910c5 0x734293852501a2 0x260c69b80a3016e))) (q (q (w 0x138c14189810516 0x1a741ab835304ae 0x219c0f38e6d16d2 0x2de6cf8cc88147) (w 0x23ec0d340a38146 0x69e0b280a31002 0x7360cd8eef1b81 0x28c07bc0f71001)) (q (w 0x15a20d3c1a71202 0x20040d388670ac6 0x59c68941a78146 0xd9c2b442578aee) (w 0x16f4051880110ce 0x10f621e8800896f 0x25d427183191ad5 0x12de25b81a70cfe)))))) (q (q (q (q (q (w 0x138e1f98de70b99 0x2f52356c3e1079d 0x17e612e86130bf2 0x11044ce8a370939) (w 0x1b0e7508bb314e2 0x229239dc46d08a5 0xa2c32147c180ca 0xd4c18585228ff7)) (q (w 0x1ffe0c088008a47 0x102240dcd1f0b99 0x8d4117835316e2 0xa82204c2a106ae) (w 0x9745ea81ad1a32 0x1e7e3cf88809083 0x92428c98106a5 0x169c58248558f3e))) (q (q (w 0x169e47d835306ae 0x30ea42fc24719c5 0xcc150405580aa 0x21fc03b886690d7) (w 0x1c560b1871490eb 0x14d22dccde50b72 0x8b42eb48a388d6 0x23862cb85d6914f)) (q (w 0x1e72481c51d0d01 0x151419c84410c62 0x1e7629284c68c63 0x33c4a3c6b10011) (w 0x8d41a7495f8192 0x12de25b83f292e7 0x14f24bac6511379 0x1494662453d8c1e)))) (q (q (q (w 0x260e3268a5a9303 0x289212dc25b076d 0x13ac1cf43b786be 0x143e344850e873f) (w 0x2c724c4c6931491 0x147419c49938366 0x266e2908a4a8673 0x2cf2463c33b118d)) (q (w 0x1a1c6a7499d8d22 0x8fe25b823e935b 0x1da4dec6911af9 0x194408640778d1a) (w 0x27563288ace821b 0x28824f9c6931831 0x19343ea49f78d06 0x28260038c868fab))) (q (q (w 0xb4a3bec2ff0ef9 0x148c20442d382be 0x3617f800c8813 0x2e239ac6870e69) (w 0x148448e40b985de 0x247617f8d8285df 0x1e0a507c51f1ba5 0x194c090478385fe)) (q (w 0x16d62dc85b48243 0x2d122dcc6871531 0x46c1984a218d26 0x1a4e3498a7a8663) (w 0x3d62512c11b19f9 0x89c00d4a43866a 0x10ee1f9843a8037 0x30ca19ac3351f1d))))) (q (q (q (q (w 0x57c0ea4a498d2a 0x13e325804e83ab 0x952519c3f31465 0x1a3c2c74255922a) (w 0x9ce0a982728b1f 0xd2a347c68f1569 0x2af21a5c33d07e6 0x14844f349158b26)) (q (w 0x294e2908dc6949f 0x2d4203bc62b00ed 0xa9405c468b8d16 0x1d060b187408173) (w 0x1e0a52dc6831b39 0x48c1f446898d12 0xfa634889628247 0x3aa2198c5250661))) (q (q (w 0x1fc51247838a42 0x75610f81d492c7 0x2c6a027c51d009d 0x18ac12a4a258a3e) (w 0x9ce34a827284ab 0x114253dc50910f5 0x11ac1684a87964e 0x2a6643f886705a3)) (q (w 0xd8433983c31ab5 0x183c2c985911732 0x2a7e5cc86729537 0x1f92518ca310049) (w 0x12dc5184aad81fe 0x94051843c896f 0x1ef2051c87f096e 0xfb43c644b787f2)))) (q (q (q (w 0xce428e864b170a 0x8744f483548f1b 0x2ad629080249463 0x28c290897d10a9) (w 0x1e7c55a80a290ab 0x27642a88fb013a 0x28a1dac0410769 0x40c3f440a38a42)) (q (w 0x1e7e33f885b1056 0x2740518a2d0049 0x2760b081cd004b 0x2002051c6851101) (w 0x397456341cd82ee 0x27442ac0250b26 0xd5c7368165013b 0x158c01280a30a46))) (q (q (w 0x2ad65e08bf08147 0x21ea55ec06f0f6d 0xfa43f540a38146 0x97455a4acd8fca) (w 0xa840b08c3f1de6 0x1c5c2294acf804a 0xf14517471791fe 0xbbc3968dd5143a)) (q (w 0x1234712839112fe 0x7640b2828b0c86 0x2cdc012835306ae 0x21441458d371c0a) (w 0xd4c1ab81d902ca 0xbfc6c242ef804a 0x20b44278873078b 0x11846c2887092ff))))))) (q (q (q (q (q (q (w 0x19042f68915109a 0x66c44182a10346 0xbbc3bb848506ae 0x1c5a573c0a3004a) (w 0x20a4411806f06d2 0xbfc57347178f52 0x17b448a897f0e2e 0x118424282a10c82)) (q (w 0x66c44181a31002 0xbbc5488dab0eee 0x28c012852306ae 0x1c5e327890285df) (w 0x3bcc0b2892304dd 0x208e0128eef013a 0x9417783570a46 0x240e29180249107))) (q (q (w 0x240c04e8435166d 0x2b3c0b2491585de 0x2454491c9230302 0x220c1778903013a) (w 0xc7442a81649207 0x240c1a88df51af2 0x332a177c2ef1106 0x248a42ac7b1111e)) (q (w 0x10f41ab8823013a 0xbbc02a82ef0146 0x27617780f680ab 0x39044358d271941) (w 0x190207bc0250302 0xa1c54788239b8a 0x3dc02a8c250e3e 0x9443582a1013a)))) (q (q (q (w 0x24e467f83509107 0x220c420886b002e 0x24012809d01ee 0x2dd41a8c2a1015a) (w 0x28c40b24883813a 0xd440bb80251082 0x2106441809d01ee 0x1544208e291589)) (q (w 0xd4401280f71a6e 0x37241e240f7813a 0x68c41388651092 0x3444008b370ad2) (w 0x28c08383571286 0xd4607180f705de 0x22ec4df8b4b173d 0x15a62b788fe878b))) (q (q (w 0x7e40cd828b14f9 0x15be0018d371526 0x21440d383510659 0xd5c0ec856f0812) (w 0xbbc012852306a6 0x2a3a02ac0f700aa 0x87449c8b71156a 0xa8404e8eed187a)) (q (w 0x10f204ec055004a 0x28c02a809d0302 0x3ca473c405585de 0x1542d38024813b) (w 0x15645d8826804b 0x28e45d8a7314c9 0x1f2a07bc76f0bc5 0x14dc23689bf09a6))))) (q (q (q (q (w 0x209a0d3c44b0a72 0x3e409c42ef913a 0x1f1415e883081f3 0xdb400e8574865b) (w 0x61c0cd8ad686a3 0x102615988b686db 0x2002086c3150219 0x2f7c337443d9e82)) (q (w 0x20ac4c5883c8a47 0x169e6d7880a8adf 0x206441f82ad1109 0x21061f488848bc7) (w 0x78676381e11585 0x254a428c2ad0a1d 0x86c44d4883844a 0x154c6e586ae913b))) (q (q (w 0x11f43e346af82be 0x240e30b8d8691ff 0x24563ec8a79110d 0x132a227c369089d) (w 0x1b92263c4c719be 0x224c62546e585da 0x10042284923887e 0x20e40a787b09273)) (q (w 0x20fa08cc1190fca 0x10fc5c0495387ba 0x238611388e092ff 0x1c3e1e583ab0e1d) (w 0x70a4c5ca051135 0x70e16582c9007e 0x3442097c37b025d 0x4543634a05844e)))) (q (q (q (w 0x3b6c1fa8dd8822b 0x1ec0158be687eb 0x279c5258a1480f7 0x286475349e789fa) (w 0x174250acafd141e 0x248c5d946198c32 0x1bbc4f74a318b16 0x101c44a46ef8602)) (q (w 0x29ce2428a24912b 0x1b5603782130da9 0x20f440b89dd10fd 0x29f6710880093bb) (w 0x21f2549c5210a91 0x14842a24ab59ab6 0x2b5e18785f4959f 0x2eca4fdc5af13f5))) (q (q (w 0x11cc53c4ae7892e 0x2c6e0bd8d22960b 0x1bb44f787671981 0xaac41b4b1d8ede) (w 0x23743e54b278f96 0xfcc423883710c2 0x2cae1f087b491bb 0x24fa59cc2110b95)) (q (w 0x23042a44b3d8c9a 0x2e2445a48c19b16 0x3fc18082eb0802 0x2d1617f88cf0e62) (w 0xaf43ed80250fbd 0x21044364b518566 0x36a44b483009083 0x35cc4364969880e)))))) (q (q (q (q (w 0x53c0a987d70f76 0x28340004b718296 0x3fc1758b1696eb 0x21b40ad87ba9703) (w 0x29943ad88ba9713 0x2d465a887be8eb7 0xaa46358ee10d41 0x303c2284b9b8546)) (q (w 0x29c25efc7210dc2 0x1e5a5f3cd7b077e 0x2a9c70347978d0e 0x1f340a987c697e3) (w 0x56413d4c0f8f7e 0x52c3f24bf197e2 0x303c5f888391833 0x3b1c679832497e3))) (q (q (w 0x22ea192c33703c2 0x640054c0f88d6 0x309e6368546984b 0x3a1c06780c912b9) (w 0x1c6c1e8495d9d32 0x30c624a8a1e9853 0x33946bd819b1cb5 0x30de1828c889867)) (q (w 0x22d645a8ed3162d 0x24ec4a28a1d1e79 0x17fc660460f8c1e 0xf7c0ab88ba9277) (w 0x310e00b8a8a987b 0x1f9a625c0251079 0x295262dc87905fa 0x3dc54b4c6b840e)))) (q (q (w 0x233c45d8e7a81ef 0x21a45f1886e990f 0x1ca42284c89904e 0x331610d891c993b) (w 0x20fa664c9570f61 0x142641c87ab0a12 0x99452f80af1d59 0x24666d1891894bf)) (w 0x1b3c36707e5 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,133605495619799),(5,123160269013145),(6,436884901942657053),(7,50180425800181940729301195231133532202),(10,109962371203209),(12,8486322025807343861928),(13,8892371099301103132841),(16,1130522268155568263),(18,1581239),(20,123159598211216),(23,75263638950656312859541643),(25,136901748514995),(29,1121529914053157045),(30,12323911278598405324870),(39,76473487328187297767784652),(42,554653357373225287032911642656),(45,1824007880823758854),(50,12550848575),(51,869294244422115472),(54,82209907429036952849022983),(59,8486502173637977514081),(61,53199193202678539496857735),(68,9039909001651203514542),(70,65591937160266257146192015),(72,73753441132048326315131060),(78,9298280541963484111024),(79,1080963428250927248),(80,117580801518802893183246351),(81,623968933220035436399846473760),(83,138553095626845),(89,8966135555948537143477),(90,1089987120515678387),(91,12953485487),(92,126034796605192810220724249),(97,16980123676),(99,7969948301930045579400),(101,614090803521227667738425557089),(110,1008889889078911009),(114,14429905034),(120,284754017687187866719888007194),(123,65891180057960944199254066),(124,623988277804297955955510034580),(129,75566829420063624148770845),(134,9335146978822566682758),(135,16779010195),(136,6899906541816393212043),(137,67103500542408132071235723),(138,1126023616599122077),(140,1008911880117420065),(144,999919526350274707),(145,619043167846117597220361592971),(151,47189460052425859396275059923991371802),(153,995414277857943688),(161,111829881506892948957519927),(174,222104838832168),(184,108211921663780484565819399),(186,1842038771873669164),(191,824254950284607626),(194,12618608894186114187351),(199,1826902),(201,4722803382616941264958),(204,36271648864101102483046444),(206,1135028616763613340),(207,8597020504648110669993),(211,7140032168157253376597763792961568),(214,136905507012789),(220,999903033608749227),(224,9298023790046486437952),(225,777444480735463047443700367400),(226,130303873360038),(229,1116992773347090489),(230,100616656707630),(234,6457139632106493821062),(238,1121528813870252205),(239,38689205305889983960449053),(240,1139547611231649965),(241,28724166703),(247,1139543210836074669),(251,869298093920968847),(267,96718788228417418722279441),(280,1121528813466951794),(283,1504280897536057424),(287,8265145753304180457519),(288,1080969475564880016),(289,1042415336882693115868338380850),(290,8855301946026721869968),(298,623994928667391393435467890744),(299,8264614275765150212135),(300,792727003308638254),(301,1099011914909606109),(305,1121529362753675410),(311,73148498426729119549341864),(313,4169401059854355226653),(317,8043645193034236928064),(318,9335174030110970667233),(320,91282385720947998554710030),(324,76170370064718250629636177),(327,136349642858551),(329,37783396502006285545832488),(330,562985691509030944),(344,11437526291494759424041),(346,96718788228419618550841369),(351,1139548159443640499),(353,1581105),(354,12953026672),(356,1414163272303001642),(357,1414163272303001626),(358,1414163272302936090),(359,1414162721943142426),(360,36574286124867380379582496),(361,6494033120253912924299),(362,604188189569231917139658973359),(366,9224218816401005461676),(375,8265006138415116664865),(383,516155),(384,12765561280206010277917),(385,37478951172067865624117276),(402,626472924476808984062875590812),(404,1135012671898730652),(405,1135039055814991953),(406,9150422813657874776121),(407,102266796621887),(408,73148092607368896418242694),(409,544971292731113504),(410,6490995067489639504846907622416416),(411,1139544311555612853),(412,139103322202320),(421,11806208975238779502624),(424,127008761372807),(428,222656742391880),(430,1040455773703159942),(435,8657961057),(438,76171219006796747169390726),(440,599232500440088166436014022856),(444,8302034749397180588172),(448,1585329197751697440),(449,127243279833567804797796360),(452,1121518367436062921),(454,8043645190835213647905),(458,128103306305670),(462,7464233779847732961745848897241160),(463,1126023616599269515),(464,14832845003),(466,1135030266030686301),(468,38689205305888334693007386),(472,1116992769656299574),(474,465519862226156918735029526667),(475,1139544312495481045),(476,119857236893723),(477,8966135550450710536373),(482,5111697105610750441275393653063712),(484,117657945710681),(485,183623811153990),(486,183623811153934),(487,183623811121166),(488,183623408467982),(491,1657393389933232205),(497,1085468127255666827),(500,508960090112901152),(505,1572993),(506,1121520017172832401),(510,67707852749232456374354064),(514,67707741969669577639665727),(516,38690090862199910749888537),(518,916177787583101432530488442964),(519,1116998272919207993),(521,105563317608481),(524,9224466535823470682259),(525,9298140883638609731611),(526,73148203427459769927303339),(530,999917325313515654),(533,72543814282076662012780625),(535,7627107077052457967525339045756980),(536,8597218666330316988586),(538,16980123793),(541,6490995067490967796546843202420768),(542,842268247806033966),(547,85772108046369),(551,1540287703315832914),(552,188022394642514),(553,188022394642502),(554,188022327492678),(558,8265006121920630620221),(559,8043645186437167136801),(576,136903762043084),(577,1139534415615697111),(583,8892344075504718651545),(585,12323460986806127427598),(586,1013431975439179921),(588,76473782557168813540286636),(589,9150634522432981614804),(591,1117015867454570648),(593,1499222),(598,1558296054712647754),(599,91282754466612317631332366),(600,12765664863547799822362),(601,1558296054712582170),(602,12765664862997775466522),(603,9298244504368895197200),(604,79171347292193),(605,111230030706492458335535158),(606,9335178533709792256157),(607,999901931882299534),(611,619043167846117597221368316050),(612,1085463729074946190),(623,1837521980522823709),(625,13577668391508072071215),(627,37480131907821365445066780),(632,9335178538109181321429),(643,1135030266232520905),(644,871582331471090706600543387680),(646,5111786257847900876160599848091802),(647,11806479192865622130720),(648,4612208489316584243260),(649,1540284404713799705),(650,1585333595798052896),(651,554663031952743791832177770546),(652,1396179110363332663),(653,1504258906229702670),(657,1139548161054572717),(665,12987084341976316444752),(666,12987084341976316444704),(667,12987084341976316379168),(668,12987084341976047943712),(669,9335151512112028033195),(670,1139547611231699154),(671,76473745654651475627057297),(672,12323460989013405073422),(684,67103500542411981100499098),(687,13208413754460270772294),(689,1417345),(690,105563586494497),(692,38689795655747386485121038),(693,1044962122311319761),(695,1135012671697158205),(696,1089998668676251814),(702,36573880323514957748928556),(706,1094498969231794357),(708,79171347030045),(711,4888645085047202526140889806864416),(718,1094477525197996179),(719,9150666051479267508390),(723,9150449853955188408377),(724,4132561606655254822952),(725,500916914189722934589693033385873897816104),(728,9187564032779745624237),(730,8929305125891811532982),(732,4612122915973915475997),(735,1121528262638010512),(739,132506252443863),(740,12282175574),(751,8043483061248158343201),(753,9150666030035837517881),(754,136353803935833),(756,123154966519841),(757,122058072891537),(759,106114953085073),(760,106114751733806),(762,9335147007962846298293),(764,9187573047676252905653),(768,14757935755252007075892),(770,12953485457),(772,61811698261949137306118874455045791796),(774,7504798598752878630140239046606888),(775,9335174031209743958220),(780,1130536013192208592),(784,1139545409590984885),(785,76473708765686720051503284),(787,316941969865886788397945847837),(791,124526480408516941180502096),(792,626473226782122924359838040283),(793,2596448044912359161173876716994592),(798,131956428898385),(799,886434589406704404525478527023),(818,16913399937),(820,75264598474125007253766312),(821,1414190210337841178),(822,8855446079355061403737),(829,594258372572334214981888966718),(830,28455206974),(836,563009333223759931),(837,4464621029226359275576),(839,5132068666238899894619051955519520),(841,792351447360743394244156686368),(843,213856219643910),(844,12282052742),(845,106115422855313),(846,16174817326),(847,702645114417717281),(848,213308745809960),(849,224853617901608),(850,3449143),(851,3023169),(852,76170370100764090078830625),(853,3547451),(854,1504264402646474766),(855,8375659577962686439593),(856,14698029195),(858,3514641),(859,5111781311527983705351631355232316),(860,3514649),(862,842267148361449518),(863,3514653),(864,9150422813660022513722),(865,9187564043225508741272),(866,28992077886),(867,1126023616598876314),(868,3187043),(869,102814740201606),(870,3186983),(871,3186987),(873,4722830383871055749134),(874,34155954825249610090799121),(875,3547439),(876,9150404801458388541468),(877,9298276025712023183453),(878,16711950489),(879,27112816739),(880,3383607),(882,316950432973831394360954322976),(884,3547447),(885,11843327642267988451354),(886,3416379),(887,2332704912893258541233834354253850),(888,13872496542762679066649),(889,959382731724595378),(890,11806479192865622130736),(892,2535600816705940779129999771041821),(894,7896044216647773003834),(896,3547457),(897,576494840922431538),(898,3099395317538511470598),(899,3285347),(900,36574286156395326617550880),(901,224306009833544),(902,3318099),(903,100948737437589397385576518),(905,7464483870335431241857682461565031),(906,9335142475223409205418),(907,16309297371),(908,3481935),(909,3514703),(910,4612122917624927993888),(911,1089973376687399081),(912,3383639),(914,316947410253454002462005059616),(916,3514711),(918,15503646858),(919,3357685765020355543046),(920,3514715),(922,37783211944482009621430304),(923,1824024375511933004),(925,1540284404713701401),(928,9187568552323835101357),(929,27112915043),(931,864739512805802031),(932,11585118278274758623261),(933,27717009467),(935,62871669594184056575180936),(936,3449191),(937,3481959),(938,9664061455),(940,869292046472192081),(941,539789010548629577706706026528),(942,4132561611054912176172),(943,309521584107542002496432513086),(945,9150593952648576835612),(946,132504104591421),(947,1139548159443116093),(948,106114617548957),(949,5756032738067560767504),(950,4722911475605067776056),(951,3416435),(952,3449203),(955,136903694753961),(958,96718788228419618752167965),(960,846779545692618803),(961,123709554925713),(962,8117274542246028517515),(963,963870386017157263),(965,15828342363011576168535),(966,9335137992517053276377),(968,127005875126410),(969,626472924476808986263375126680),(970,3383667),(971,4612208495364301094974),(972,28186771518),(973,137451571470483),(974,1126020867820175514),(975,73450471771332580641603709),(978,9187564043226314383574),(988,4908897787115657044932762364526618),(992,1491007),(993,1116998270905163831),(1002,9261387053816064991401),(1014,1085491220154384537),(1017,96768768655499),(1018,76171514199764864320585902),(1019,6899893027718841901198),(1021,136903694721205),(1023,127005875298350),(1025,999919526753034397),(1026,69521130482893446225313808),(1027,105565600006207),(1028,9297816617319285096494),(1031,9298172445126194438300),(1037,4722875446807511941168),(1041,9187577558973267255464),(1047,40213690672043000916939714864542597152),(1056,74962256262134682551304224),(1061,1080983763846643793),(1064,96718677800160054364004384),(1066,6125842350033990642884360758747174),(1071,604182447244844245856861970483),(1077,136901748514982),(1082,74961887327309289829220480),(1089,96218610016391),(1092,12953444497),(1093,1504317181419773966),(1095,8264925050529462878257),(1096,864786795631353905),(1097,14832836817),(1098,316949224343263281998092230681),(1099,9150621011627119288416),(1100,9150621011629736509529),(1101,4722659250934311682080),(1102,38689795484596856615600145),(1103,3449209),(1104,3088705),(1105,106390195037559124419862560),(1106,1523775),(1107,1085495067505189009),(1108,105565331505215),(1109,1657386792527921249),(1110,13577348635934461534225),(1111,36574286124865180886564896),(1112,13577380161131920498736),(1113,27717009470),(1114,38687840102699596475850778),(1115,4722911482202137542712),(1116,1013431976446206097),(1117,4722803380417380991008),(1118,1094477526070542490),(1119,4464634545523806371902),(1120,9150666052578712469672),(1121,9150666051479267909830),(1122,4722875446806303858705),(1123,11142297321521979711530),(1124,4575283464424284061736),(1125,8301998703555315351686),(1126,8855419025868775497821),(1127,28723642430),(1128,8855301932278463569979),(1129,119857237205085),(1130,9335137995815923720368),(1131,102266795728959),(1132,1008911879848984609),(1133,1040455773166362759),(1134,931005870987166365753912754266),(1135,11437526296992653131814),(1136,1121528812326477993),(1137,1139548161054187691),(1138,1044962122311065775),(1139,6862891440529069260833),(1140,136904768675993),(1141,9335178538109382574258),(1142,842269349062525062),(1143,75564800543959785588080774),(1144,9335151511560124850348),(1145,96718788228420168709439520),(1146,3514721),(1147,2892097),(1148,319423289999960846737145790519),(1149,16174817449),(1150,1139543211977195736),(1151,7084234337974791905344),(1152,16980517057),(1153,9335178534809303949469),(1154,86322065850502),(1155,10537361542),(1156,827018908129600988872463540271),(1157,1135013221453168796),(1158,3099395317540793450536),(1159,139103322218696),(1160,1040432131049119914),(1161,3481903),(1162,560827215586691381450293051325433711673376),(1163,14698111110),(1164,37222724694003172127513661666775793689),(1165,1445689569004937266),(1166,292766414593564689),(1167,3449175),(1168,122058341294222),(1169,1085495068377948360),(1170,8043649714231150592016),(1171,9335178533710866120880),(1172,9298275991627162722397),(1173,316947410253449496662817112089),(1174,3416445),(1175,136903694753969),(1176,1121529912374952103),(1177,9150593972441799458873),(1178,869293696008708268),(1179,1040455770549117063),(1180,188030649040983),(1181,916113412467674390415538610231),(1182,213310893555784),(1183,2048225),(1184,12550627462),(1185,122057535996043),(1186,139104933011672),(1187,120406322323590),(1188,106115557187752),(1189,56826413423925238221193362),(1190,240188176162134634838995894304),(1191,9224371956382669422730),(1192,76473745663672971553325268),(1193,1080969470195408960),(1194,132504104698031),(1195,4722659247634904252433),(1196,2213875031463086571546),(1197,1139547611231699122),(1198,1085489567732277393),(1199,14698094737),(1200,123158188458017),(1201,1126002723260850315),(1202,1139543211977187537),(1203,3416411),(1204,34760011924706101771591709),(1205,1085463728604979342),(1206,9298280537558256320614),(1207,1139547611231748312),(1208,9335151509361906786461),(1209,106115489931409),(1210,1094478076094898315),(1211,1139543210634641553),(1212,1085494517078286505),(1213,132504104575133),(1214,139104395731117),(1215,16711917781),(1216,120960977551547),(1217,139100771729565),(1218,1044962120432017583),(1219,1040432130981970062),(1220,11806425149670160719904),(1221,594263812443374558039622778912),(1222,1008927827197239452),(1223,8486340029205837258813),(1224,138548934615101),(1225,132502896615563),(1226,102816149790859),(1227,1837521980254421017),(1228,9335169526511208628397),(1229,15101296841),(1230,12987016787981905428497),(1231,3481969),(1232,14899962043),(1233,2596388616234354981376979225542673),(1234,96718788228417968880746513),(1235,53198934853679317580349574),(1236,7140032177226632102037444595818528),(1237,1135039612819210412),(1238,12987070831177367224352),(1239,76171477306276163790143656),(1240,1126021965251305626),(1241,3039543),(1242,14429536390),(1243,1761418),(1244,14429937839),(1245,9224214307853307166858),(1246,1585329197751664672),(1247,9298122867041077305433),(1248,13208332681419566800943),(1249,136352327213111),(1250,1499274),(1251,13651153631026661179442),(1252,102266461053063),(1253,837765749099577482),(1254,1116976274834137143),(1255,8265105217604838694970),(1256,8855401009271242760281),(1257,7674638254518985408651),(1258,8965964399368870363290),(1259,8043645193034236903457),(1260,619037725761175159315569762355),(1261,8892393616199057277072),(1262,792356585627828932753825857568),(1263,8855446014478036377617),(1264,8486466127797655748697),(1265,1117027414004408500),(1266,1139548157295632477),(1267,9335156006915696853149),(1268,103915594293390),(1269,96218677321870),(1270,76473782579687914745856205),(1271,11585073225236054728730),(1272,96768432914478),(1273,96718677764131256539545629),(1274,1103514961828012178),(1275,113643639274792352479641625),(1276,562985691509047338),(1277,9335137995814782705837),(1278,93698170950976262201860146),(1279,1134992874514653275),(1280,1085463729074913426),(1281,8855139800492855271457),(1282,132503433502889),(1283,1080969473349263407),(1284,122060489056403),(1285,83567246254135),(1286,1094495120404332698),(1287,123709488234700),(1288,122057267462283),(1289,74961702850856957110714520),(1290,1013431976378736785),(1291,16845586574),(1292,123709622509772),(1293,7084401006900703273116),(1294,136904298930380),(1295,123709890977992),(1296,279805883901577742343670726688),(1297,9335178535360402260177),(1298,8486515705333084250312),(1299,9335178535360402260172),(1300,16711876713),(1301,792320314938127972792055300143),(1302,16644964481),(1303,62871522186868501603516555),(1304,1121528813870358728),(1305,72542633429216929308672062),(1306,136355885326525),(1307,132506252378321),(1308,122056126636171),(1309,123709958062285),(1310,9150598492536249622680),(1311,16712106089),(1312,16980533463),(1313,6490985146439458115534816635379744),(1314,9224241334398806737050),(1315,1581229),(1316,299615645240530842604924239904),(1317,123709958095049),(1318,76473782579687914410311897),(1319,139103322177693),(1320,9335178533709792370861),(1321,139103322112157),(1322,4722659250934043246624),(1323,119311374540934),(1324,316947410253449497213042688029),(1325,4612231017211466842174),(1326,1139544861244612796),(1327,75566829861467523177210039),(1328,1013431976714674321),(1329,4612231017210124419128),(1330,4722803382616941117472),(1331,4722780864068645797914),(1332,1085497268072161446),(1333,96718677547956825762299933),(1334,138554371711148),(1335,981890284097585215),(1336,1121528813870252208),(1337,9187514500331542864072),(1338,1581117),(1339,123709622419609),(1340,8356949506672030896337829201444889),(1341,12987588745134313046033),(1342,100615112966190),(1343,8523206506205483950226),(1344,13577348635934797389872),(1345,16309272763),(1346,1139544862452711644),(1347,344407298161287724538416036308079100756000),(1348,1121529911972421813),(1349,14698127502),(1350,1085494518957400233),(1351,1121515066753458342),(1352,12953395345),(1353,15101264080),(1354,16980123805),(1355,27918336062),(1356,74961665479920170859692064),(1357,626473226929701384947792249019),(1358,12953542813),(1359,9335178535359059812520),(1360,4722884429266077171738),(1361,4722911452513108901913),(1362,8486502191785355919560),(1363,3579082729848245305369),(1364,14564376775),(1365,576494840855281702),(1366,8264843959346414444571),(1367,8486322008206566809616),(1368,9187514500331140153544),(1369,1035928531555958952),(1370,1139547610761625714),(1371,1067476821644869837),(1372,96218744184890),(1373,136904701575337),(1374,1080943082922696719),(1375,1044962122311319752),(1376,106115557130408),(1377,1139547611231781084),(1378,76171514204273412018700455),(1379,1089998115900416169),(1380,9224493566766748197045),(1381,123709286916241),(1382,72543814020832696903925788),(1383,15101296856),(1384,9799082127),(1385,136905573965977),(1386,8191340772507713495179),(1387,9335147007962846290101),(1388,1139544312227045589),(1389,123709958037712),(1390,1126006022265520285),(1391,13208337187767973240879),(1392,4464548965584940433470),(1393,1040428282691068039),(1394,96718234826095207838384153),(1395,1121528813870391449),(1396,15101264077),(1397,123705394077835),(1398,4611978786491248934941),(1399,3210111812980367835146),(1400,999920074092609675),(1401,106114483200145),(1402,123153423212631),(1403,119861331804371),(1404,75566866831521262576779476),(1405,8117522241875204046988),(1406,1013431975707648145),(1407,1139543210835968173),(1408,12322888965331752198158),(1409,299615645461891771489036132384),(1410,8356949506672030891834229574074393),(1411,1085491220087234717),(1412,127000640020519),(1413,981886983818403975),(1414,1121528812863643852),(1415,9224371956933028634651),(1416,12987084341976249245728),(1417,1504334223447212046),(1418,4722659250934311747616),(1419,576493741612023834),(1420,7708172398800220013494626989596701),(1421,74962256293718162515812521),(1422,69291141348954978553658156077862543386),(1423,132504104632492),(1424,16174817467),(1425,3357699280767241740306),(1426,132506252443793),(1427,8043645190834743615543),(1428,7707632599820903830486333428211784),(1429,9664602193),(1430,33853797224871843798065196),(1431,1837521980254511180),(1432,106115557032093),(1433,106115556941969),(1434,37783101318056363772248104),(1435,1080970025119318160),(1436,111225898279994890608189487),(1437,132504104689837),(1438,16980385979),(1439,11437499273745889943590),(1440,9187564043226314358984),(1441,16711876725),(1442,5071204108081041889891029671698461),(1443,66498742345067553988214924),(1444,6863013053119621095596),(1445,4612122911575868964893),(1446,508960090381549630),(1447,139103053611165),(1448,702645112874147868),(1449,1666456664415027250),(1450,132503232192657),(1451,96717644530288698296041497),(1452,73148203422957272563351750),(1453,1085494518957547718),(1454,1666456664482406450),(1455,132504104698001),(1456,132506990485703),(1457,132506990485680),(1458,1085495067505336465),(1459,188022394642439),(1460,12953493661),(1461,76473782579687914745594029),(1462,1135039612752502985),(1463,15906463915),(1464,76473708675550947574030365),(1465,8855473083357954695207),(1466,1094496219915960474),(1467,1008892088639684641),(1468,9334894772295564476554),(1469,132506989699153),(1470,75566792792319196128297106),(1471,1540294300586926150),(1472,4722776346173823598621),(1473,619043167846122103570580537546),(1474,1085491220154384596),(1475,96718677800186443045756969),(1476,9150593946049359388705),(1477,8265123232005697019962),(1478,5608458770086332391440),(1479,8929224050653896777929),(1480,1666466566462398514),(1481,619043167846117597218147025034),(1482,105563586043937),(1483,133603213631654),(1484,139100906021032),(1485,7870322661647908724924154431004710),(1486,16174817425),(1487,7895909108658951888924),(1488,4722803382616404246560),(1489,8560329705972183711912),(1490,9335178535360469369037),(1491,38689020838445948128845853),(1492,1135039612752240809),(1493,132505379938449),(1494,1044962122311344342),(1495,136903761952921),(1496,12953297041),(1497,136905372786904),(1498,136905372664009),(1499,436884901674221593),(1500,8966117539901095518355),(1501,4612231017210392854588),(1502,139104932921525),(1503,9335178535359059812533),(1504,1777863),(1505,1135041812513849533),(1506,6490925728341436618938218147414048),(1507,623997044361407791259610415304),(1508,139100905865373),(1509,4464548963385447268384),(1510,132502963167313),(1511,138550747037720),(1512,38689869442725882091987006),(1513,4464548965584470523936),(1514,136905506881717),(1515,8892393620597372199057),(1516,1657386792259166225),(1517,1135039612752437449),(1518,12765583798204147130397),(1519,1022573837773095336523359256631),(1520,106394622792077815088644128),(1521,4612194960923368480800),(1522,1004388487199989853),(1523,1121528813870227632),(1524,9335178535360469106861),(1525,990878239617589387),(1526,38689205305889983759122461),(1527,1080992019110232241),(1528,554663031141271729859956555809),(1529,25390246441294180282368039),(1530,139104932790485),(1531,508942496047685664),(1532,9187564044322335940742),(1533,1139547611365736648),(1534,12618090910408166268998),(1535,114857140314786375599358012),(1536,93469629595694),(1537,10268852362),(1538,4722645732437975711782),(1539,136904768684149),(1540,14020088512500852293692),(1541,4464621008333423632416),(1542,1842034374364004401),(1543,38690090776630969282052128),(1544,819750800968704143),(1545,117661771554950),(1546,113643491624268673533354039),(1547,127006881923177),(1548,8264843959344669401113),(1549,9224493566767822184658),(1550,1094478076094660755),(1551,130304208937128),(1552,76473782304935897252315304),(1553,1117015867454570701),(1554,569520126145240954462455267481),(1555,1013431975909327005),(1556,235850210787342),(1557,7121231428158785069089),(1558,100067437764751),(1559,4722884429816101527578),(1560,8302034753797307441297),(1561,75264524664630714949877934),(1562,1135044011537260713),(1563,9224466517679649759402),(1564,96718677547955175890878481),(1565,16980361403),(1566,4722803380416172728337),(1567,139104932790453),(1568,9335178538107838890165),(1569,14698127495),(1570,1139547610023706832),(1571,8892344075503913148561),(1572,69519950035413761118060678),(1573,1499200),(1574,614090803336760244048189653136),(1575,9187582063123053093072),(1576,139103322177681),(1577,1135041812513890484),(1578,1135044011537268916),(1579,96768431890447),(1580,1013431426757615773),(1581,9298194926832661831741),(1582,132503232192687),(1583,114852675792881974466011165),(1584,37783396483989687744757812),(1585,851283145454321821),(1586,103916399558813),(1587,96718677800160054565314592),(1588,1135044011469643921),(1589,6530723898583773806624),(1590,123709890822301),(1591,1819489987075645487),(1592,1126002723327918234),(1593,1414234198319259698),(1594,1126033512673779925),(1595,123709823844560),(1596,981904030141407378),(1597,8486322025257252274310),(1598,132504104607790),(1599,1044962122311000233),(1600,9150593984536695742522),(1601,122058341326990),(1602,123707608768654),(1603,4908897787115657044928363512709152),(1604,623994323613987603633131610144),(1605,1049465169229701254),(1606,91282385702865980080119822),(1607,1013431976446296209),(1608,8265006119719191371840),(1609,1085497266528559277),(1610,66498447057536491931697290),(1611,67707852753721205614714937),(1612,9150670557827942441133),(1613,15975159617400802197518),(1614,235851150450770),(1615,14429601930),(1616,12013617286),(1617,75566829861463123251609746),(1618,130304208887976),(1619,837765749099683982),(1620,1094498968963571890),(1621,73450582456316567458594962),(1622,75566792792319196463841419),(1623,1135009371148263485),(1624,8523413684433464967302),(1625,1139547611097473245),(1626,96718788228419618215272465),(1627,599229174824033439647664390290),(1628,1040450824424702118),(1629,9335169527060629250201),(1630,16980533470),(1631,9150548933144977547322),(1632,111829918476942290041921591),(1633,4722888963653842223154),(1634,508942495980429329),(1635,11437499272096421175334),(1636,554640663652155353976856240160),(1638,134706416558269),(1639,1040455773099180175),(1640,103371201321342812893675584),(1642,16980123823),(1643,11142617080943813640206),(1644,864770300876300352),(1645,117659959230603),(1646,12282282122),(1648,8486511180284925698087),(1650,1121528813870399654),(1651,9150566911255912357917),(1652,5111642646223656232253289531670670),(1653,1139533315029967005),(1654,810744151738237070),(1655,1859699),(1656,71333560143779537324466315),(1658,1121528814205796553),(1659,1013394588352782470),(1660,13577380161131920097297),(1664,1040455772025577647),(1665,120409074057386),(1666,11745247375),(1667,12215238719),(1668,38689869393186286123597850),(1669,75564800543955386132217990),(1670,1126006022265495725),(1671,75567051289957547115929773),(1672,100617126535337),(1674,1004405533187612826),(1675,1040455773099180166),(1677,1035945574924869696),(1678,132503232192558),(1680,995415378779332754),(1681,74962256293718162515812518),(1682,9335169526511208620205),(1683,837765749099544711),(1684,235851083300934),(1685,1094497319091937461),(1686,136904768667847),(1687,102815948431406),(1688,12550856859),(1689,7674638264415126954119),(1690,9150566928848098377817),(1692,1914087023149891622),(1693,74962256293718160435437736),(1694,8264979100320718872634),(1695,8302034744999134077076),(1696,12885418039),(1697,12886392895),(1698,594277717488507509180875276428),(1699,1085491220153868441),(1700,12886327359),(1701,12885418031),(1702,1135026963334570077),(1704,842273747646120104),(1705,1085494517749383337),(1706,76170628670473785845645468),(1707,41542878105474917272933190970439614496),(1708,98967926169768),(1710,6936818044912748806298),(1711,53199082445646305766228104),(1712,12953542837),(1713,106115422847144),(1714,106115489980585),(1715,3357699280217485934598),(1716,67708074123674889355853998),(1717,9335178538109181067445),(1718,16980123835),(1719,14966702233),(1720,122058341204102),(1721,1139534415682281617),(1722,58337570675922776699854991),(1723,1135012671428460607),(1724,139101174456496),(1725,1121528814205984944),(1727,1657452763560812561),(1728,8892344075504718643412),(1730,576517383058546750),(1732,9187460452737296728210),(1734,1121523315976298665),(1735,4612194960923368357905),(1736,9150422813659485626426),(1737,869298094256545960),(1739,1085491220154228889),(1740,16174817455),(1741,12282118282),(1744,1008885488952279121),(1746,1117015863091470423),(1747,138548934844507),(1748,1540294300586934359),(1749,12953444521),(1750,16711065689),(1752,131955691233424),(1753,1117015867252736089),(1754,9150269686871960772624),(1755,8302021236950171861131),(1756,8597218688323234226386),(1757,123155503587415),(1758,123159664853081),(1759,128104850071694),(1761,76473561182720885484126380),(1764,1044958273214808153),(1765,1022416083205062823),(1766,1080963972637270070),(1767,1860039978257104921),(1768,106114953126033),(1771,972877035851686024),(1774,6899906541816393212058),(1775,1008925627905581208),(1776,14631510227),(1777,1135044011469701289),(1780,1540294301392265303),(1782,12953444509),(1787,1134986279256858705),(1788,702640713217220636),(1790,1135033558256771143),(1791,837766299459616934),(1792,100617126535334),(1795,7084252339176946802713),(1796,9298276032309361516649),(1797,999919525544738950),(1798,122056327938187),(1802,1990875),(1804,1013424275099574408),(1807,106114416181405),(1809,136354877808745),(1810,136904768463029),(1811,122060488958091),(1813,134702188298408),(1814,103371422700298190545748056),(1820,1139544861982556347),(1821,12618117945200271351833),(1822,16711819465),(1824,127005875388591),(1828,1040437628540108969),(1832,8302034751046783672473),(1833,1089998117779464367),(1835,1139513522210095258),(1837,75264524642109965081100456),(1838,139104933011688),(1842,102262299353139),(1844,702645114417979425),(1846,16980123829),(1847,9150620988537844391975),(1850,11437260581316103290899),(1851,5111721883152100232445456947511441),(1855,126447528566823),(1857,11807051219837286547504),(1859,132502896590993),(1860,106115489964177),(1861,15100756110),(1864,98967926202513),(1865,1837537373954220104),(1867,837770148085809267),(1868,122057535996049),(1870,122056327962763),(1871,999885438738112646),(1872,136905574195431),(1873,136905574064281),(1874,76171514199765414411894955),(1878,75566829861467523177136274),(1880,279803768429039432424491483185),(1884,136904835883177),(1888,1121528813467713756),(1890,1013431976714248337),(1892,15975398314778928013338),(1894,8892344075504785686704),(1896,1121520017106231513),(1899,9187564039927510958281),(1900,1121520017173250252),(1901,1121520017173250205),(1902,459421591307386920),(1905,950361788171845811),(1910,127005875372207),(1913,9335174029561080225960),(1915,1085494517279621265),(1916,810744151335379086),(1918,1139534415615631505),(1922,623987673340987277690309951520),(1925,76171551124775457265172594),(1926,9150404794861318774800),(1928,102816619585650),(1932,96768164479022),(1933,277331515386208960439967612972),(1934,1135044011469643825),(1937,1826906),(1940,1121528813870096557),(1941,1121528812594897041),(1943,132504104697902),(1946,136343804387383),(1950,9187577550176570228888),(1951,6715299469142836846608),(1953,981863890114265169),(1955,139104933027954),(1959,70126220951324129169359015),(1967,864770297587687439),(1970,9298140877039728304144),(1976,85766269542459),(1979,79169199677487),(1985,1544768760739938342),(1993,37782510950181813489213480),(1996,136905372663977),(2000,9335043392731394293913)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2526287 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a22665c5211ae5 0x1a2614a8ba10b86 0x2952669c07f1001 0x5841224cdf8422) (w 0x352c3198bca848b 0x197a319c211067a 0x1efa2e0c3470b82 0x23e2671cb5113ee)) (q (w 0x23dc28748f9880e 0x1ed410d883c99e7 0x33f6242854899f7 0x345a67fc07505a5) (w 0x2ae44c34d13803e 0xbfc06f800900fe 0x352c4008d4301b2 0x34040718d12930f))) (q (q (w 0x15546a48ab98302 0x26d468b4d138bb6 0x81400f81b71a33 0x155455c4d1f8aea) (w 0xb8c14f82049573 0x34de0db807f0cfe 0x33b243ac03310e9 0x34dc43a82db0622)) (q (w 0x1fc0db8c851bba 0x271408486790006 0x21d66a18987114a 0x15824c3c98710e1) (w 0x59c2fe887f147e 0x24b410286611812 0x1c8c03f81b70ea6 0x37c22a80090e4e)))) (q (q (q (w 0x101c1b4867901b2 0x136c4c3865110fa 0x21d43f4883d05fa 0xa7c67444a38946) (w 0x6dc08d88ef05c6 0x195c4e280df00fe 0x22946a184a310ea 0x8c03644a39a92)) (q (w 0x1b601287c08047 0x1a1c1e244a38946 0x2e822b0c4a30cae 0x1822343c68709a6) (w 0x182617f8c0d0ef6 0x279c1bc80611b85 0x14842a38afd1596 0x384212437989fa))) (q (q (w 0x460088172884b 0x5ce0648ad1097d 0x12fe2a28a611439 0x22d2391c4971ca1) (w 0x1b1436b81f314ea 0x287c3f647278586 0x287a43ac51d1b2e 0x147476084eb1dae)) (q (w 0x133c1ec870a91df 0x2c444cb8a651176 0x29524c3c8cf11ea 0x268a15cc20d0572) (w 0x268e0ac82bd08fa 0x233c07686b50115 0x83c0ac8c3d12ae 0x151a045c06f07be))))) (q (q (q (q (w 0x274c00440ed9d9a 0xda423584528d6b 0x2c5435f812e93a7 0x139446785b91696) (w 0xebe1d788c893cf 0xa6a464c1071285 0xaf42874a3f8566 0x2bf6239845295a3)) (q (w 0xf2a0cfc15f033d 0x19fc62044a7894e 0x77e0a981de9623 0x24325a5c58b1d49) (w 0x7241bd847504fe 0x227c1a4876d0c6e 0x302645986f70f32 0x1a3a620c3d314e1))) (q (q (w 0x3172674c2bd08e6 0x33b67208eed04ba 0x51a3a3c4730e8d 0x3fc3ef43b5876a) (w 0x356e23689bc9a9f 0x175a6b9c2f31775 0x86c3d04d7d833e 0x2ffe1768bfe9b07)) (q (w 0x16fa6c3c18110d5 0x12a466145bf877a 0x17fc1278bbb185e 0x141e19085068953) (w 0x19fc3cdc30d0f35 0x11843228da49b17 0x5946c581be9b2b 0x14c46b383ca9b17)))) (q (q (q (w 0xda46c2845508d2 0xf2e46787290e36 0x1cbc039836b079d 0x14c4231852d095a) (w 0x1cc1e5436b88d2 0x233c38d85310a36 0xf2e253853280e7 0x2841e881711acd)) (q (w 0xf54297893d0d92 0x23d43a983cb07b2 0x352c0f1867d0e62 0x2861b48403080e) (w 0x42418a864d1361 0x1cc41b5845082e3 0x1a54467871b0e52 0xdac0808a6686d7))) (q (q (w 0x7a416441018d2a 0x21f21b5c24f198e 0x2c3c66143d19952 0x592253c24f1542) (w 0x8ac111821d0932 0x1266185864d1af2 0xc2c1aa82231ac5 0x14bc0d887148a5f)) (q (w 0x205a24cc0250932 0x1b54434452f8566 0x1ff443288130f62 0x1a3429c46958c7a) (w 0x1f2c23988608d1b 0x1b262298455080e 0x219a1b3c69106cd 0x1d4e1b386918a42)))))) (q (q (q (q (q (w 0x13de27b8a371db5 0x1fa407f82f312b1 0x5bc3a98ec109ee 0x155442d87f510e2) (w 0xb142ed824f11de 0x205c0f389010462 0xd9c43383f3004a 0x120c2e3423190f6)) (q (w 0x21323a9c52111fa 0x23f4230875311f2 0xacc1b388670a42 0x1ff61f98025102e) (w 0x216c47e84ed0f19 0xd9c43385210ffa 0x14843c688fc8ffb 0x32f443e478d89da))) (q (q (w 0x219c29087fd11f3 0x243c24747fd86ce 0x1f44247cd9711fa 0x1a0c44085210ffa) (w 0x219c415823110fe 0x21ec590887b06ce 0x1214554423187e6 0xa72341cabb0ae2)) (q (w 0x1b44352824f0cf2 0x1a0c4388c8d02de 0x1ed472e806f10fa 0x59411a819b0346) (w 0xd5c2b183530632 0x28b401288170586 0x219c34288810b7a 0x35b441583f306ce)))) (q (q (q (w 0x8c4342888107e6 0x336c00b80828463 0x2892161c0251d16 0x194443e43679462) (w 0x1946541887c8ac7 0x162c3fa81ad0aa9 0x17ec43e4679804a 0x1a0e7a7856c8bf7)) (q (w 0x12fa342c5211979 0x1b462908c451dfa 0x1bba333c6670c81 0x21f2377c0ff05e6) (w 0x456147fd91d6 0x12146d4884c91d7 0xd4c1f9493d88c2 0x8c449a880092b3))) (q (q (w 0xfcc4ac8319063a 0x25661ab83f2926b 0x20041158665126a 0x8c64ac83f30462) (w 0x253a1f9c3e10da9 0x167443e46658a4a 0x19a60ee86688b3b 0x183a36ac00b0fa1)) (q (w 0x2e6454f86710b66 0x16ce293867f02ca 0x3432470c8e11001 0x14a436a49358cfe) (w 0x1a6c58f867a929f 0x98473487f117ca 0x2a74118826500ca 0x213423685290016))))) (q (q (q (q (w 0x25844a7814d0a4e 0x1fda132c5290016 0x55c00487ab1106 0x1f444b18d0502b2) (w 0x2233dc0b70cfe 0x19ec33f80cf12c6 0x986130826504d2 0x258c132c0c91805)) (q (w 0x32463c467b8cfe 0x2a245ea85271c2a 0x2b74615467b8cf6 0x98433d84130cfe) (w 0x1fde00589608cf7 0xc142f748838a52 0x2b74734869b05ba 0x220c294800b0cfe))) (q (q (w 0x64a130c2610cf6 0x2a4423086a90c7a 0x8c429488fb0eee 0x1ce46de85328327) (w 0x25ec354863d1166 0x2da40c9816515e6 0x38540128d070a4e 0xb7611885290016)) (q (w 0x98444082310f3d 0x258416e85ef9c2a 0x59216ec5290016 0x38545b487690326) (w 0x229420982dd0bde 0x104e068819384c2 0x2da423083a50a65 0x59431e873917aa)))) (q (q (q (w 0x36ac10e822b1166 0x229425c883d06ae 0xb7413085291c2a 0xbc32244b98462) (w 0x3ab400485530ace 0xa7412380c9003a 0x149c33f87990d4a 0x80c11881671c2a)) (q (w 0x9840c98889100e 0xb7425c807d0826 0x2d342308bd4805f 0x87c053816510f6) (w 0x2224403822d044a 0x104c13082dd0972 0xbc40b41939c2a 0x2d02017c4130326))) (q (q (w 0x8c451541938aaa 0x104e0e9835285bb 0x206a25cc231119d 0x388c43d45558462) (w 0x19ee59183cc8bdf 0x65412782a30385 0x70e1188702832b 0x2a8412781ed1555)) (q (w 0x2aba381c2310676 0x3f4381479f80de 0x2992381c06b1d16 0x8c423e840913ca) (w 0x105e20b887c9037 0x21f2327c64f10f9 0x184c43e425d84ba 0x185e30b887c8c27))))))) (q (q (q (q (q (q (w 0x21f22f9c5f310f9 0x176c31245f78bee 0x17b62f6887c8c4b 0xd322f3c5e710f9) (w 0x8c41a3434d8462 0x9b62ed826c868f 0x14e2211c5db0845 0x8c429a45398462)) (q (w 0x1926324887c8a6b 0x18e230ac61510f9 0x8c431d46398462 0x18d611886348c77) (w 0x21f231bc2310c6d 0x176c2104415882a 0x172e11885ca8843 0x198a32ec2310cb9))) (q (q (w 0x8c432f46638462 0x14de11885368cbf 0x1982299c2310a65 0x176c32a46618462) (w 0x1846308887c8cab 0x21f2134c26910f9 0x8c41a4426784ce 0x173611885cc8693)) (q (w 0x21f2441c23111e5 0x283443e48cf9262 0x24c62ed89e291e7 0x21f24a7c23114c9) (w 0x8c45514959950a 0x278e564887c92f7 0x21f24f2cad910f9 0x176c5ac43b7876e)))) (q (q (q (w 0x22ce11888b2941b 0x1b1245bc231116d 0x8c43cc46c58462 0x28961188a968f33) (w 0x2c6233ec2310cf9 0x176c5c14a2b8462 0x29962ed8b8e945b 0x21f2541caf910f9)) (q (w 0x8c45e84a8597aa 0x29362ed8a4c952f 0x27b23a5c2310e95 0x31d443e49ed8bb6) (w 0xad611882b49547 0x21f2554cbb910f9 0x8c445d4aab9956 0x2b0e2ed8bc69177))) (q (q (w 0x32b2564c5db196d 0x176c5e14ad98bb6 0x2be61188cb495bb 0x2e9a587c5db1999) (w 0x176c5624b198462 0x2c7e60e887c958b 0x21f2590c23119f1 0x385443e495b92b6)) (q (w 0x2d661188ba09647 0x21f25b5c5db16d5 0x176c7294b83972e 0x188e2ed8622971f) (w 0x21f25cbc5db1869 0x2a2443e4b999cba 0x2e86651887c9513 0x32ea5d3c5db18a5))))) (q (q (q (q (w 0x8c444d4bb98bb6 0x25164a2887c9137 0x21f219bc33710f9 0x8c42174bc39d5a) (w 0x2f1e1188bec885f 0x26925e8c2311809 0x8c436949a58462 0x2ca61188b288da7)) (q (w 0x2c5a1d4c2310751 0x8c410b4b178462 0x1c961188724842f 0x21f2048c09110f9) (w 0x8c461745858b0a 0x17d62fa887c97ab 0x9ba12ac5db04a9 0x8c4462426f8bb6))) (q (q (w 0x1ade2ed86b6918b 0x26a2313c2310c4d 0x1e4c43e49a98462 0x1db6118876c8f27) (w 0x2b1a5f2c23118bd 0x176c38f4ac78bb6 0x48e2ed81228e3f 0x32a4abc23112ad)) (q (w 0x106443e40cb8462 0x29661188a588833 0x21f2198c5db0661 0x443e43bb8776) (w 0x25d64ba887c8003 0x299a4eac9d510f9 0x8c40814a678462 0x176c3a0410390fa)))) (q (q (q (w 0x2fb61188d088e83 0x15c22d5c2310b55 0x22f443e45718bb6 0x10762ed841c917b) (w 0x13a5c9c5db1725 0x8c452a404f8bb6 0xdc62ed837094ab 0x21f24a8c95110f9)) (q (w 0x25bc43e453d8a7a 0x27d62ed89f492df 0x2a82059c0b310f9 0x176c4174aa18462) (w 0x8c43be482f8462 0x290e1188a428efb 0x3612495c2311255 0x6b443e4c058462))) (q (q (w 0xb5616a887c835b 0x228a60ecd2b10f9 0x8c46ab48a38462 0x16d62ed85b49857) (w 0x69a402c2311009 0xec43e41a78462 0x1c5e38b887c8077 0x315212dc25b10f9)) (q (w 0x176c1314c2f8bb6 0xf1611883c484c7 0x2df254dca9b10f9 0x176c3184b7d8bb6) (w 0x176c11887b88c63 0x28e11880a28f73 0x330a02ac23100a9 0x8c42b44c358462)))))) (q (q (q (q (q (w 0xcd611883348ad3 0x1c522fcc5f910f9 0x306c43e47158bb6 0x131e2ed84c69837) (w 0x21f20f0c1e110f9 0x8c43ad4ad795ae 0x436086887c8eb7 0x21f25bacb7510f9)) (q (w 0x8c44c549039206 0x2e061188b809317 0x2c5244ec2311139 0x8c43724b158462) (w 0x102611884088dcb 0x22c244ac2311129 0x2d1443e48b18462 0x8c44ee4b458462))) (q (q (w 0x2906520887c93bb 0xae2629c23118d5 0x183c43e42b98462 0x30de61b887c8c1f) (w 0x2ae245ac2311169 0x8c44d14ab98bb6 0x31561188cc89347 0x1a2262fc23119bd)) (q (w 0x8c404546898462 0x18ce11886328117 0x261a07bc23101ed 0x8c42e049878462) (w 0x2ce61188b388b83 0x2d2393c2310e4d 0xc9443e40b58bb6 0x30f61188c3c864b)))) (q (q (q (w 0x279a304c2310c11 0x297c43e49e78462 0x8c42ed8c8694bf 0x77e11881de98d7) (w 0x21f2604c2311811 0x8c46074c7599da 0x2ffe1188bfe981f 0x1ca254c2310951)) (q (w 0x8c41e540738462 0x28611880a08797 0x21f2118c231094d 0x23ac43e44a78d0a) (w 0x19a6334887c8d0b 0x21f22d9c5b310f9 0xbc43e426184c2 0x64e2ed8192805f))) (q (q (w 0x1eaa2edc89119ad 0x30c4762487d9e1a 0x161c0e388c69123 0xdfc1ac875702ba) (w 0x244c59c85cd0766 0x20b20e3c211133e 0x225c5ec43b391a2 0xda469c867c8b0f)) (q (w 0x35da3abc5271092 0x219a44bca6f0946 0x128c43748c796b2 0x128c44048d190ae) (w 0x29be673886c91d7 0x2ce645986f713b9 0x342a35bc8d10d6d 0x207a468c563163e))))) (q (q (q (q (w 0x216a58fc8110946 0xaac58a48eb91d6 0x226c39c85089863 0x1a943cc45099166) (w 0x201c0b3829b190f 0x34c3e882ab1372 0x1344a14c8d8522 0x1fc2938c8d040a)) (q (w 0x328e0e58a54991b 0x36c46d8c8d0011 0x372c5e148db867a 0x16b43104c8d84d6) (w 0x26aa310c6750ce6 0x9411587f31916 0xdc455247f38006 0x258438e846106e3))) (q (q (w 0x19fc06b8ab110ce 0x18da06bc02510b6 0x351c2be87d1057a 0x135c17d82f710ce) (w 0x296c32f84d31b4e 0x20f406b887f0bfe 0x21c42d0867f004a 0x1e6444f885b1102)) (q (w 0x193447588b30f12 0x118420440d78ca6 0x219c6a387d10a86 0x17fc52d84d31b4e) (w 0x193444088eb0cfe 0xdc217bc65310b6 0x122c4b043718cfe 0xdc4230871d06a6)))) (q (q (q (w 0xbdc43f8ab110ce 0xb5c2d080d7102e 0x220447585b714da 0xd7c1ad865310b6) (w 0x19342dd83bf074e 0x2d0c43f40d783ae 0x219c053846b0f2e 0x213454b8461156e)) (q (w 0x23ac440885b01ae 0x19fc32686530b76 0x35e43885a103ae 0x10822a1cde910b5) (w 0x29b42dd84c306be 0x1c0eb867f0c96 0x21342a18421809a 0x12e439481d7037e))) (q (q (w 0x205a2a1c82b05fe 0x20f44fc824f01c6 0x192c2db88810fe6 0x20ac0eb81bf0376) (w 0x6a443880d70a86 0x2a5441e457d96de 0x146407f82ab0fd2 0x34c40b87d11542)) (q (w 0x15f442d865501c6 0xbfc36286e90a86 0x6a443880d71056 0x236c40b40d796de) (w 0x34ea2a1ccef01c6 0x116465285cf151e 0x23946808ac70406 0x6ec0248cef0302)))))))) (q (q (q (q (q (q (q (w 0x19fc4a1445983ae 0x75c32681bb009a 0x1fd417b887e8afb 0x345a17bccef102e) (w 0x18d232fccef01c6 0x17fc44f8c6f0e6e 0x21fc2bb879917a2 0x38c4268b41157e)) (q (w 0x3294138865f02ce 0xbdc0128a8d107a 0xd6c1d383bf1002 0x16dc4758881036e) (w 0x15f432a8a6d0b76 0x75c0d485a10006 0x2e3a17bc0d719de 0x2fc09e40e581ca))) (q (q (w 0x173c49b8d18817f 0x19342db8cef0ada 0xbdc0eb81bd037e 0x255441e413d81ae) (w 0x1e3c44f8637055a 0x17fc05f8da70cba 0x26ac652887f0aee 0x5ec0c180091696)) (q (w 0x39440b813d03ea 0x16ec2db8881078e 0x193416c82d714da 0x216c17b81bf037a) (w 0x2fe06b81d70b42 0x1dd435587650591 0x8ac5a5887f138e 0x39612788810352)))) (q (q (q (w 0x205c07285431079 0x108426184590802 0x20ac53685b7009a 0x194c32581bf0376) (w 0x2dbc0eb867f017e 0x7d45a540bf81ae 0x26a471640d799ca 0x3966d9872911ea)) (q (w 0x6fc0268049142d 0x2fe05f856303ae 0x4f601d85530bf1 0x21fa115c64b10b5) (w 0x68c0cf42d795ea 0xe9e0b08ef285ef 0x2ff439488a50971 0x1184677857506c6))) (q (q (w 0x1924115864d109a 0xe4417b859a878f 0x93c40b42f78c9a 0x20ac74b82ff01ee) (w 0x192c32685fd0c3a 0x1ca46d444218c92 0x150e23084598972 0xcbc42686490456)) (q (w 0xbdc2cd81611d2e 0xf1c21086410722 0xbde324864d109a 0xad426783e51d61) (w 0x5645538bb71176 0x199a197c6c50e02 0xf1e1a9835717de 0x1214245848912c2))))) (q (q (q (q (w 0x21cc197881487cb 0x2e2c4a744218f9e 0xcbc3ed456d904e 0xcbe26a88cd0f7e) (w 0x27f42becd050405 0x1a945db82ab040e 0x10943d045b78f32 0x29ec06d867f0b6e)) (q (w 0x12e447a8649049e 0xfa440c45b788c2 0x253c210832f0b6e 0x235c230822b0c96) (w 0x209a210c8670c9a 0x10842dbc82d07d2 0x20f432680e311ae 0xbdc245848507ca))) (q (q (w 0xbdc24483c708c2 0xbdc5e0857485ef 0x308a17bc64919de 0x3fc5f643c789f2) (w 0x10862728d7287cb 0x122626084371459 0x2bea260c0811001 0x32522ddc3610782)) (q (w 0x11fc2218cdb011a 0x151c74585bb06be 0x148408584ef1336 0x173e6278676811b) (w 0x5ec112807d0405 0x20644f987da8bf3 0x197e22486248cbb 0xd2333c8890015)))) (q (q (q (w 0x1524099838f019e 0x4ce2908723092e 0x309a1c7ca7f1891 0x91c2fb47238a42) (w 0x147e28f8a148ecb 0x1b1e085864f0d8d 0x12ee2bb858b0975 0xb4438483df10f9)) (q (w 0x24cc2c7470988d6 0x17442bb87091072 0x1dd61e98ae08e13 0x884400806f0da5) (w 0xfdc5eb478f840e 0xab41b5834687ef 0x1c046a0880110fe 0x4623cbc6ab0dd2))) (q (q (w 0x149434047f39d0e 0x26cc28c48158c96 0x213442d882b1982 0x236e3268a5091af) (w 0x3f43dc8bed08bd 0x46433b8135099a 0x2d8c11981d903b6 0x23ae4be884d0b5e)) (q (w 0x175249bc81511ad 0x25c408c83f10466 0x16bc0b1862506c2 0x2dc43f743f192fa) (w 0x1e5c41c46259086 0x1b143b689cf08d6 0xb9474385d30aee 0x350442686770a76)))))) (q (q (q (q (q (w 0x219a29dc5af0466 0xf4c29d84cd15c2 0x46431282330baa 0x350442685af12e2) (w 0x24dc2fe88fd12fa 0x1b4c53488708f2f 0x4c40a3806b1822 0x76408c88010cee)) (q (w 0x23ac10382330442 0x24dc2fe879716c6 0xa442d7815f11fa 0x4c64be8d41102a) (w 0xe2c5b586190ced 0x16bc4b883230722 0x2daa369c1631262 0xe4430c85d903b2))) (q (q (w 0x224c21f83c706c2 0x28dc24d43918b5e 0x25f429d8118878f 0x126e34f883c887f) (w 0xd7c21f83f914ee 0x7642e981ef078e 0x1b4c31283910cee 0x16bc0b181311262)) (q (w 0xc4c311413192fa 0x16bc098839182c6 0x35bc6d98bf08263 0xc8c0e981191d0e) (w 0x4c433f852116d6 0x4c640a897d1a82 0x74c08c8e870fed 0xf1e4be85210646)))) (q (q (q (w 0x16bc3248233124d 0x3742048842887f 0x88400587d11b66 0x10fc08c8ceb13b6) (w 0x35041e386710bfa 0x19242d7852112fa 0xf1e5c4884281bb 0x4c609880dd11f1)) (q (w 0x20e221fca370ba9 0x2fc43b1847d0296 0x149c31280d30fa2 0x35043a9831d0646) (w 0x4c229dc815063a 0x2d8450646198ea6 0x4fa27fc4ff169e 0x1b4c27f86770cbe))) (q (q (w 0x8cc0ed81190a4e 0x76e2d78a4102c6 0x36c0048cf105a5 0xa40af816301a6) (w 0x266467783f106a2 0x29040ed8aff16c6 0x18644be80298b5e 0x4c640a81310a76)) (q (w 0x792014c7530051 0x8cc03a80591422 0x21c14040598b5e 0x1b1457086d7010a) (w 0x4ec2668b4f14d2 0xf1c0b8810700ba 0x61c02c887d0232 0x32400489931002))))) (q (q (q (q (w 0x35042d7815f019e 0x2054014884d0f86 0xa444be81311266 0x19fc5b580dc810b) (w 0xa640a897d0052 0x1f0c014848f0109 0x1dd2014c13112fa 0x24cc1568c9304f6)) (q (w 0x20542d7848f0c4a 0xc743e18d410646 0xa429d884d0262 0x1fcc00540858522) (w 0x74c3e180850a42 0x4c40148323063a 0x21623688668053 0x149c3e8884d17e2))) (q (q (w 0x24040af8521184a 0x74c0ec83231e52 0x1f740a98826810f 0x1cc05040dd9042) (w 0x54c3f3810100e7 0x1cc5ee40a19a82 0x275c05087df1076 0x15344e040739a82)) (q (w 0x215c3f28865168a 0x133442680731072 0x1d4432481e10d0a 0x259c33e87190f32) (w 0x2f52039cd41144a 0x200406e80730772 0x20542d781191d0e 0xc8c79482e51202)))) (q (q (q (w 0x1ce014831303a6 0x28676089651889 0x2054148808700e6 0x1ce01489011a82) (w 0x4644b0805904c9 0xfda02cc90100e6 0x17a42d7853f0b2a 0x240441e802900b2)) (q (w 0xd8471e8cf480b3 0x19fc338861b19d6 0x8cc4bb40878b5e 0x186c04381190a0a) (w 0x16433f86750ce2 0xa448088150b5e 0x1484050405980e6 0x3602014c02900b2))) (q (q (w 0x19dc30d8a370b9e 0xc8c2d7852109fa 0xf4c45d886680b3 0x350401484610b9e) (w 0xdc2039c5af1202 0x3da043c67f14ca 0x21e043884d1cca 0x57c6bd82211cb5)) (q (w 0x18fc660882a8143 0x8842bb884d1002 0x17443a8877106e2 0x21c3cc8cf50baa) (w 0x186c67780730142 0x236c33b84bd0bfa 0x2ad44808d410522 0x16440a83230b5e))))))) (q (q (q (q (q (q (w 0x1cc5da8b4e80e7 0x3de67780a0810f 0x253c080c91f1c59 0x21c23084810f32) (w 0x16403984cd0a02 0x16bc4808ab51a82 0x1661918029102a 0x2d845ad40738da6)) (q (w 0x21e2d78cef169e 0x35040e180d30f85 0x22ba098c82b049e 0x351c1e988271902) (w 0x20842d387c50b1e 0x1a345bd863482e3 0x1dfc3b988f508d6 0x24cc46b41d38f2a))) (q (q (w 0x33040e98a4f0522 0xa4148889502e2 0x350433f8391102a 0x17f45b5807312fa) (w 0xc8c043867700b2 0x205442d844b0b5e 0x1cc098884c80e7 0x16bc02c897d0722)) (q (w 0x2ce2039c05910fe 0x35040398999040e 0x164014829112fa 0x228c000884c80e7) (w 0x13f445987391072 0x1cc3248675099a 0x205401483230b5e 0x14dc43340879a82)))) (q (q (q (w 0x314c2bb85d907a6 0x1ce404382ad0c6e 0xa43cc88b3113e 0x17f433a84fd099a) (w 0xc8c03986490ce2 0x16443f8d410b5e 0x1ce110880080b3 0x15b202cc97d00b1)) (q (w 0x1fba043c831139e 0x4c65ac8c0f14de 0x3fc3be82eb0dd5 0x216c3f4883d1056) (w 0x74e1758bd482e3 0x1fa441e882b01fe 0x25f402c881510b6 0x620edc6490c9a))) (q (q (w 0x1ed20f2c15f0362 0x16bc4938f2b0f1e 0xc4c71c861b03b6 0x2082169c5af1056) (w 0xe442d382e5162a 0x21c2191c5af16d6 0xa4148832305a6 0xb4e0ed897d1a82)) (q (w 0xbac4f780ff10b5 0xb4c6a086c50d56 0x25f441e881512fa 0x282169c0590fd2) (w 0x19c45b585fd16ba 0x24cc5e240a18b5e 0x1c044878bc48647 0x243c49943518d8a))))) (q (q (q (q (w 0xa442668b5906a2 0x353c41b43519a82 0x17f431b82ad06e3 0x15dc43f83510a46) (w 0x27bc2e98b6307a6 0xb9479481d903de 0xa44160824f0142 0x76c02c80290b5e)) (q (w 0x227c36286ab05a6 0x350440a87990ee2 0x16bc07b40a192fa 0x235429b882681ef) (w 0x18dc2fe866f099a 0x1bec37f889f11ea 0x20c42d388210692 0x215a160c5d30aee))) (q (q (w 0x3fc4304351955a 0x18dc45083488773 0xfde0ed893e87e3 0xb02247ce871001) (w 0x7640f783d30142 0x35041c88b6b05ca 0x3dc2d7802912fa 0x2860ed829105a6)) (q (w 0x1fba07bc2ad07e1 0xf4c5ac42c18772 0x16bc0f084cd0baa 0x21fc07b883c85a7) (w 0x15dc4be8d410052 0x2ad207bc5af0ba6 0x190a0f7c5af03de 0x7be7a381ef1126)))) (q (q (q (w 0x3de05080f703c2 0x3504014870910fd 0x2134266897d0466 0x28455a83bd0002) (w 0x205433884450a0a 0x16bc07b81d90cea 0x3de148805903b6 0x14da169c1d905a5)) (q (w 0xd241e986ff11ea 0x209c16985a70baa 0x76418985af1042 0xb2c60a837085a7) (w 0x1cf443f86ab113e 0x133416985370e8a 0xf4c014897d1a82 0x15dc21c85f7048e))) (q (q (w 0x1414000884d0ba6 0x76402c85d5077a 0x20542d7895917d2 0x76c05080f70bfa) (w 0x256202cc8670522 0x17f402c85af03de 0x78202cc0a101ee 0x23544cc40f79966)) (q (w 0x3de050805901ee 0x226c41d878f0f55 0x8cc1038d410052 0x243a07bc97d01ee) (w 0x28dc02c80f713f6 0x28402c85af13ca 0x19d40ec843e81ef 0x16bc4f281db01ee)))))) (q (q (q (q (q (w 0x270a02cc0a100b2 0x1641728ab512fa 0x213207bc0a10b5e 0x3dc26680011532) (w 0x19c455a85fd07ee 0x28402c82e50cea 0x16bc40a802903b6 0xae01580fa8053)) (q (w 0x1a2a02cc59112dd 0xe1c65c40a188d6 0x1164127882481ef 0x56471641db8386) (w 0x2a544b041ef99a2 0x149c21242d389fa 0xd0e1a1836a870f 0x20e21c8c1591831))) (q (q (w 0xe463e883911c0e 0xee603e8cdb0e9d 0x15242308d4108b1 0xfc642683910a42) (w 0x51a1fbc0751389 0xfdc3a780950086 0x2b2c29083f1102e 0x1a7c1c88c510726)) (q (w 0x243c2ef8c511432 0x13b427c883d0d3e 0xfc6169839109ea 0xee44268d0708b1) (w 0x2b2c1c984611432 0x94169890f18a2 0xfde27c84f507e2 0x3fc07880eb12d1)))) (q (q (q (w 0xacc68381da81e3 0x21841dc884d1ada 0x1b441c984611432 0x1f2c4878c511596) (w 0x9440b82d307ee 0x13e427684f507e2 0x1f8c0a487ca8773 0x3c43d443f78f5e)) (q (w 0x9440b884d1ada 0x299450740f18292 0x133448780f1084b 0xfdc27c852107e2) (w 0x1092078c2d309da 0x243c27684f90a42 0x70c0758458884b 0x35b43ee82ff049e))) (q (q (w 0x205c0788425109a 0xee41fb83f1004a 0x3ae3e882d309da 0x2ddc078c43507e1) (w 0x1fa2075c2d301d6 0x54c3f342d38b12 0x1b5217fc8651076 0x53c3f743b98a42)) (q (w 0x2b41e844398f76 0x17f43b243d19556 0x8b469986b4887f 0xa14054826c89eb) (w 0x2112142c2df0272 0x117c7b284d302b6 0xa2c0a08e7689ff 0x14940608c3f0c3e))))) (q (q (q (q (w 0xe3a280c6430a42 0x3a44100820300f6 0x36fc064850102ca 0x1484005864500fa) (w 0x2c0648a7e8a03 0xa3406345058a42 0x322a063c44901e6 0x3a4410082030a0a)) (q (w 0x1f406780d10c8a 0x372079c5210016 0x205c3b889d71982 0xf4c433879916b2) (w 0x14841d28527109a 0x6fa224c525112e 0x1124282c099008a 0x1faa224c07d03ea))) (q (q (w 0x20ac458883d001a 0x81c43388b30ec2 0x322c5d984490402 0x19142bb807d0a42) (w 0x149444b86430bfa 0x148e6778d168893 0xb7c224896b1586 0xa1c61f861f0516)) (q (w 0xc407981630c26 0x50406780c701f6 0x149c33f864301a2 0x1484333800b00fa) (w 0xd4c23087fa8063 0x22cc39c8533016e 0x2c29083a50f82 0x2d6408c8e69004a)))) (q (q (q (w 0x2de290863d074a 0x2da063c41302c9 0x14840dd88670452 0xa2c7508525114a) (w 0x35841ab8b690632 0x2de06383530826 0x31e3cc875b0201 0x2c7a079cbb50325)) (q (w 0x36cc06341018676 0x64e29285210a4e 0x1e843e583df0ac1 0x2134063846d137e) (w 0x1dc45a98242818f 0x101c07e879913b2 0x31c42b88130f72 0x19fc0c98b97016e))) (q (q (w 0xe942938025109a 0x14845bb85250a42 0x2d345ce8a02816f 0x14841d285271b66) (w 0xf742aa40c78a4a 0x8ec7128a030aee 0x64e1ab8353040e 0x2e7c37e83e50f95)) (q (w 0x3ca45018b4d08da 0x64c0b28e890d36 0x213434880c7172e 0x149429083a50a4e) (w 0x10ac4a740c7816e 0x36cc4a7419396b2 0x64c5af823b013a 0x149429083a50a4e))))))))) (q (q (q (q (q (q (q (q (w 0x148443380c7016e 0x358449a8164813b 0x1bbc41540b79b56 0x101c44087e9102e) (w 0x27400580b710b6 0x21343e08521074a 0x2762928527004a 0x2c6a063cded0015)) (q (w 0x33bc70f8b971752 0x6ee04e87690a4e 0x218c43082b314c5 0x11643e5431988b2) (w 0xcec18c88168677 0xcee4268db30633 0x2cc40b28c3d1249 0x1494290845910ae))) (q (q (w 0x2152209c527109a 0x223c2aa845504ae 0x21a42038af31b42 0x11b4079885702ca) (w 0x1e6448f841308c2 0x2e5c5b486c50dae 0x200429080c70676 0x149c426809d0376)) (q (w 0x1f4429280250f82 0x276290809d018e 0x1f2c3e284d507c9 0x2a063c7bf0f9a) (w 0x148454a80c719aa 0x2746b6884d0a4a 0x39a43ad40f38a4e 0x2a440d18dc91c5a)))) (q (q (q (w 0xd5c54a831d02ca 0x1e6448f852106a6 0x3a404e85270a4a 0x3ce04e8e6d01e6) (w 0x2740798cd51a0d 0xe3c100409d804a 0x33bc2b540f38192 0x333a0ddc58b14e2)) (q (w 0x95e0c0820319de 0x221a18ec63d118d 0xf4c6fb896d114e 0x2ecc67787a48677) (w 0xc62808030871f 0x22209c11b15b1 0x104c13244498192 0x148400580d10cfe))) (q (q (w 0x5940c18a0088ab 0x5142644501800a 0x1f42264c1650362 0xba4306445588aa) (w 0x204c1a88aa08a77 0xbac406453f904e 0x1aac16782cd049e 0xb3607f8bdd0e66)) (q (w 0xaa42d58bb31199 0x1d8423084690546 0x295444d8b590262 0x155c459875b0666) (w 0x59c643829c859f 0x201c0648d05040a 0x1154290800b01a2 0x1586127809d01d2))))) (q (q (q (q (w 0x15842b5c0d1102d 0x81c40382ce8ac3 0x1ea40ad83df1016 0xf7c5ac42cf9042) (w 0x162641087a902b6 0x2f247d08c1f0ce9 0x162426684d31066 0x3240c18009020e)) (q (w 0xb3c0a2820513d6 0x149433f86910ac2 0x3444038527109a 0x115404e85210016) (w 0x148a167cf2301d2 0x149c07484551392 0x148400582cf03ea 0x4dc2838034859f))) (q (q (w 0x5940608dd7026a 0x149400480450366 0x5ec06781410192 0x2c16781450406) (w 0x93c7c140358a42 0x141e23088171b52 0x101c29f82cd0fd1 0xb5c6d442cd8352)) (q (w 0x93c14e86e70e52 0xb3401a8031102e 0x27440385250a0e 0x34422a8f23109a) (w 0x33c291816701d2 0x115441585210a4e 0x60c102403581d2 0x2c743ed42cd8102)))) (q (q (q (w 0x133469e84d51a9a 0x14fe4038a2517da 0x209c40981d30fc9 0x93c0e141d39072) (w 0x3fc1b887db0db2 0xc629285070062 0x3745c583dd16b1 0x19fc29f8031105a)) (q (w 0x213440385250a42 0xd440e940318a4e 0x148401888270a0f 0x259c51240318a4a) (w 0x4dc1cb84cd095a 0x375c047800900a6 0x149c42684070a86 0x304290800b0402))) (q (q (w 0x8b406481410062 0x8040b382cf1d22 0x2740688807040a 0xb3407484551e46) (w 0xc6290800b006a 0x2b3407f862703a5 0x5140184035900e 0x2e7c26a81928063)) (q (w 0x101c40380350a0e 0x1bf42db4035909a 0x11b40ed408f904e 0xd440887cb164e) (w 0x201c426808f0a0e 0xbac48d8b56806b 0x1f2c59387e3049e 0x24aa074c811106e)))))) (q (q (q (q (q (w 0x101c31387bf1bf2 0x3b2439540e981d2 0x38b43f2835105d6 0x236407488391026) (w 0x162c6ca40e9909a 0x20ba0c9c84d1b66 0x3a441387a907be 0x236440380350326)) (q (w 0x29647a140e9909a 0x24ac42d41d39bf2 0x236443381d303b7 0x86c52a41d3909a) (w 0x20e440987b10556 0x74c0c9846d0cda 0x213407487d100ca 0x27446c85250a4e))) (q (q (w 0x662032c5210062 0x295444d827905f2 0x15dc6e440e98aaa 0x74e459876117b2) (w 0x1012167cb8d0f61 0x19b416781d304ae 0xbe66258db30376 0xd4629382571001)) (q (w 0x1016032809d1a96 0x145a12bc52704ad 0xd74123854d0eb6 0x23640be82a101be) (w 0x149404e803105f2 0x101403285270a42 0xc677835c8a0f 0x39425c435d99ba)))) (q (q (q (w 0x5946a881411cae 0xc446c85270a4a 0x3452072c521013a 0xd74072829f0282) (w 0xd76107891c81cb 0x1d6c3d887e5104e 0x95c400850701ca 0x19417c8c4b11b2)) (q (w 0x1484292809d0062 0x2dfa072c4050a4e 0x3a43cc8365123e 0x1ec43f288690436) (w 0x6ec3ad863d10ae 0xbe420280e50c56 0x236429285270aae 0x2740328c4b0062))) (q (q (w 0x28a45ec40e58a42 0x3a63d681bb109e 0x95c42989a30ff1 0x14dc39f899f01d2) (w 0x1f243d684d507be 0x3943f088471092 0x149c29280651896 0x148404e803111b2)) (q (w 0x39615e895680cb 0x592074c7b110da 0x13344d48d53097a 0x253c39c83d30c7a) (w 0x236433f88b31176 0x3a43e642579a96 0x312c46c825701d3 0xd9631e8c6a84af))))) (q (q (q (q (w 0x175c190858d0c41 0x1ce41e984cd1352 0x3a445988bb129e 0x352c1b281bb04ae) (w 0xbe462588d90cfe 0x1494293818f06a2 0x194290809d0062 0x162c31e88ba80cb)) (q (w 0x148401888d90c8a 0x3a604e80651a86 0x11b44e881d30f8d 0x6ee4268193059e) (w 0x1c8412bc4070a25 0xbe61ef85390e72 0x21344088bdf11b9 0x1cf444f8739081e))) (q (q (w 0x21341ef853905f2 0x1c942668a8685f3 0x1eac203871d0f7a 0x1f4417c87af0f76) (w 0x3a4207884d0cfe 0xc446c85250376 0x1946a185270a42 0x1962908867013a)) (q (w 0x204c3d882ab12ad 0x3a646c88390f9a 0x6ee1e98a710c79 0x213443381db0fa1) (w 0x6ec04e88d90a4a 0xc42938065093e 0xf7c45d40658a42 0x1f2c04587ae8377)))) (q (q (q (w 0x76e4338c4b08b2 0x204441b8bb70f95 0x1ca428987a085f3 0xbe420381e30376) (w 0x64c46c886703b6 0x149c0f38241031e 0x148404e80310a4a 0x32420c9c065040e)) (q (w 0x19b442682cf03a6 0x14842308db31766 0x6ee0188527013a 0x74e46c83e910cd) (w 0x21a442e892b0fa5 0x149431e818f03a6 0x148404e803111b2 0x1c743ec41d38376))) (q (q (w 0x2c9c0b2861d0556 0x29542078ea1102e 0x1eac1ef892a83b7 0x219c0ed88370f8e) (w 0x149c5c741db91b2 0xc429281db0483 0x6ec1038521013a 0x20040e98221044e)) (q (w 0x149c42680650326 0x64e55c880080cb 0x205c04e8d1300c9 0x19604e80651a82) (w 0x23a01ac3910069 0xd6c00a408f85de 0x7544d38d5f00d2 0x347a0ddcae30406))))))) (q (q (q (q (q (q (w 0x31c40fa81d399de 0x6ec748822d006a 0x27429085250cfe 0x50403285f900fa) (w 0xd6018852719b6 0x6fc032807d03a5 0x149c0188cdb040a 0x6ee032821f00fa)) (q (w 0x1e643528b3f102d 0x31c4403808f02ce 0x3a4411681bb03ea 0x19404e85210cfe) (w 0x6ee01885270282 0x80407381d51b15 0x336c01a81bb15c6 0xc4293807d0bf2))) (q (q (w 0x1534121403580ca 0x1dc459384070286 0x213440b824f0f32 0xc401a88a9011e) (w 0x149c2908525013a 0x205c047824f0386 0x149c04e80351152 0x20e2047c5210062)) (q (w 0xaac0ddc4070a26 0x6ec41b41d3964e 0x3f426682848377 0x12d4256839105ca) (w 0x19b43978ae505ba 0x101c22c847108ce 0x1b1438081e30e62 0xa6c0b681c304a2)))) (q (q (q (w 0x213440b87990d4a 0xe346ad885c83ab 0x74c0dd81d510ae 0x23d440b808f0fa2) (w 0x148433f81e30e52 0x149c42680310a4a 0x27401a88a91002 0x81c6208c6a811f)) (q (w 0x215c1c682f908da 0x365422c41bb909a 0x162c45481bb109a 0x93c2fe8c348377) (w 0x1f2c3e28ea1080e 0x149429081bb08aa 0x22a4293884d0062 0x205c047809d006a))) (q (q (w 0x23742ee8512811f 0x70c394889f10ae 0x36cc0f1879908b2 0x22a4400884d102e) (w 0xc43e841bb881e 0x149c01a808f0376 0xc404e85250a42 0x33bc5468164806b)) (q (w 0x81c5b58ef70c42 0x133458a8a5505ca 0x116442b838d154e 0x6ee6748840811f) (w 0x21b416e8767116d 0x1c040dd815910d2 0x317c43441bb8d8a 0x6ec26680eb129e))))) (q (q (q (q (w 0x1164430408f811e 0x23e6d9808f057a 0x22ea075c6db10d9 0x22cc62f891507a6) (w 0xaf44fb886f02b2 0x2a9a0ddc799113e 0x23c0dd886d01d6 0x212a047c84d1b66)) (q (w 0x56445d83d303ba 0x1b0a0ddc85708da 0x95c43341d38466 0x23c0dd81e30e52) (w 0x19fc293803100ca 0x148404e80351896 0x2b1a0ddc18f0a4a 0x75611e819b10d6))) (q (q (w 0x39dc6578d4d1299 0x5042208089051a 0x2ef47128bb31d42 0x219c0b2846d02b2) (w 0x81c0ea858b0472 0xd4625808f03ce 0x148404e803100ca 0x63c33f85250a4e)) (q (w 0x116442540898376 0x21471681ef1176 0x22436181e30e52 0x194625808f031e) (w 0x1494290809d0062 0x19629380350cfe 0x1f4201ac2410069 0xd4018880100ca)))) (q (q (q (w 0xc401a8d488063 0xd661d8031813a 0x347a032c2ad0691 0x51c67789410306) (w 0x60c6b840858062 0x148a047c2030113 0xc140b2808102f6 0x7e41aa409d810a)) (q (w 0x2740408cef1a2e 0x101c61a4085810a 0x60e0408522813b 0x250416d825f1a09) (w 0x2c9a0ddc1fb0102 0x24064829b08b2 0x389432184bb08c2 0x1e6433e86a5133e))) (q (q (w 0x340c44b884d02ce 0x338a0eac28b0506 0x227c5dd84db0192 0x53c03241db8f32) (w 0x7be40f87f10f7a 0x17fc0ed80c911b9 0x1b1444f870103de 0x341444b884d0f32)) (q (w 0x340c0ea887f107a 0x6ec1728c650506 0x5ec0c081fb02ca 0x20403f807d0306) (w 0xd1a0c1c085006a 0x103a0ddc6c50e02 0x23a0eac1bb1242 0x20f401881d5040e)))))) (q (q (q (q (q (w 0x320c4c8408f9a86 0x60c0478031107a 0x15d201ac035010a 0x33bc68b801f803e) (w 0x2d043d28bb4810b 0xc40448084811f 0x30d2042c8010306 0x101c5ea8bed0cb2)) (q (w 0x23dc4514089849e 0x11ac524418380ca 0x86c2e541d5855a 0x34a425c41db87d6) (w 0x7d65638d3a83df 0x14da0fcc777166d 0x20020fdc7b11eca 0x108c00041fd83fa))) (q (q (w 0x9060128d5c8467 0x2f44362879f1935 0x94608083188487 0xd7c1ad8c6d1709) (w 0x21fc16b863a84bf 0x183a141c73d113e 0x2a6c2a9428589e6 0x10043fe42d78c92)) (q (w 0x70c394824708a2 0xf3a16ec6490972 0x7443542f98cf6 0xc661768064860b) (w 0x2a0a1a3c2270405 0x11845ff43519546 0xe36330888086cb 0xf3e02680450269)))) (q (q (q (w 0x101661a8dad08b1 0xd1a211ccef0ac5 0x318c4ea434782f6 0x212c269832a8883) (w 0xcae43388bb129e 0x253a22ac3d50a6d 0x10541b0446788fa 0x3074321859518f2)) (q (w 0x297a20ac6131c4a 0x2d3444344718aa6 0x3dc34a86a90a22 0x213417284611ad2) (w 0x184429080251a0e 0x68c5cc86410bfa 0x8d41a98dab0336 0x216c47d877706ae))) (q (q (w 0x14844b040f78a4e 0x2a07bc0f70337 0x3ec05285210afa 0x233c32281a50346) (w 0x323207dc0f702be 0x27ac064817911da 0x584293867f0406 0xbc433417982be)) (q (w 0x5e224fcb99046b 0x2c68884ad828a 0x12d607b80fb092e 0x125c25a81a3093d) (w 0x21ba07bc0f701f6 0x22ec284883905da 0x277c3d8405580aa 0x18f402a88bb1072))))) (q (q (q (q (w 0x3ee03e817880ab 0x57c46781450405 0x68c16b819e893f 0x3d1c5cc84911506) (w 0x67e293867f128a 0x378c44b80f70655 0x3441ab849f08c2 0xcaa16bc00b033e)) (q (w 0x68c3228461112e 0x67c16b82270446 0x67e00580f701a2 0x1c744a78289110d) (w 0x88e45987390a72 0x5dc1508f111691 0x67a0bbc15f02c2 0x34b42b9419f8a42))) (q (q (w 0x2002144c59302fa 0xe9418e42d79bfe 0x148447d8a9101ee 0x2a7401288010202) (w 0xfac16741019b56 0x1ce411181a70cda 0x23ec42688671166 0x149c0808a91114a)) (q (w 0x14840cf80f710b6 0x377c79e8a268203 0x23ec08089451e8e 0x14840cf85270cfe) (w 0x1e4c75c8b988203 0x88e293819f0a42 0x149c33f8aa312a1 0x149c33f8350863b)))) (q (q (q (w 0x88c44b88b28657 0x29c29a43518202 0x11841a8873910ce 0xd4607b85210446) (w 0x28143de808b1001 0x3dc1f4888718d2 0x1484437835108c2 0x404422819f0fb2)) (q (w 0x11c4452408b8446 0xd44293867f0116 0x22e1a885270512 0x3222144c5270511) (w 0x19fc238449f8e3a 0x127c11f44718a4e 0x89402a449f8946 0x118424f880102ee))) (q (q (w 0x22c14484710946 0x1484080822306a2 0x209a0bbc85b01ee 0xe9465787350dca) (w 0x16840a0823f0272 0x281467a82071002 0x3141c581771356 0x17f4308849d0a06)) (q (w 0x22c23080f70c82 0xa24238832701b2 0x149c0cf85211bbe 0x584080822306a2) (w 0x26c02a40c582be 0x6940d183fb028a 0x11c406285990b2e 0xd4404584a30512)))))))) (q (q (q (q (q (q (q (w 0x216c29384611bbe 0x404290819f01ee 0x127c40040558446 0x322414a86fc8117) (w 0x8fc045866d0422 0x26fc602408b9002 0x3444045886f10f2 0x68c5c1884d114a)) (q (w 0x2aec7cc8645119e 0x3dc42d815f0a4e 0x88c0808521033e 0x88c440405580aa) (w 0x2134236894e8117 0x225c3e884d30a4e 0x67c080822300aa 0x219c42d808b01ee))) (q (q (w 0x9d435140558a42 0x70c58a82b90412 0x5641558bb7130e 0x3165308a188117) (w 0x269207bc14b0ef9 0x1354425410182aa 0x20b209cc94f1176 0x20fc40c88850632)) (q (w 0x178c58a4145910e 0x352c45986f71312 0x39bc199881682ef 0x84433e891303e6) (w 0x20c464286d8833f 0x332c4468be313e6 0x71a0d2c33d081e 0x21041ee8381085a)))) (q (q (q (w 0x302c15481a51266 0x1ac0378f0d102e 0x19f462f8279033e 0x22cc37b84b911ea) (w 0xa6a0bbc33d02ee 0x5dc40c8b730bc6 0x5de19e87990d4a 0x21740188a9710e5)) (q (w 0x154c12d419f8a4a 0x35220d2cf4703c2 0x26e4400406d80da 0x88e69888a4838f) (w 0x271403f8d37028d 0x1f0403688a50446 0x88e018887080db 0x88c0f7c36903dd))) (q (q (w 0x1b4293884d080e 0x213403681ee8447 0xf4c2d841ef8a4e 0x1ac28d8b13044b) (w 0x2e84002818b1396 0xda40d881b31ab2 0x17ec71582871836 0x19fc2ab85530be6)) (q (w 0x18f43438880847f 0x8fc00c8c5d043e 0x17cc01782871c56 0x1542a9853d0bf6) (w 0x155c29085250cfe 0x149c426867d0e32 0x7bc200887f00da 0x88c293884d08d6))))) (q (q (q (q (w 0x87e29385e483df 0xf4c1ee866910f5 0x9d64a280a6847f 0x9d429b8945005d) (w 0x11844598739047e 0x87c036852500aa 0x1a440f788710446 0x1a4423683b883df)) (q (w 0x3c8c293884d03de 0x87e5fa895083df 0x27a402983a10275 0x6cc02e807f020e) (w 0xf7c16740538016 0x17603683c50146 0x1b12051c06d0971 0x11b429c422380da))) (q (q (w 0x20fc1d98b14847f 0x1474448427580da 0xae60368c308513 0x7fe0ff8c73069d) (w 0x14d218cc3450685 0x402193c8cd1406 0xaac07b41018556 0x1b40b78a3e867b)) (q (w 0x283c27c85468687 0x2b2c1ff43518a42 0x152451d8e3d0c22 0x7ca1c5c4971d46) (w 0x1b40f841f380da 0xd36036834c83e3 0xa621a5c06d0695 0x1b414d429980da)))) (q (q (q (w 0xd2603683488537 0xa7214bc06d052d 0x1b4576429d80da 0xee6036894e8743) (w 0x29aa1fdc06d1299 0x1b4531449d80da 0x128e036871c893f 0x25ea0e1c06d0385)) (q (w 0x1b445944b580da 0x12f603688b68973 0x1be226dc06d0ebd 0x1b45a644f380da) (w 0x140e036879889f3 0x19f2283c06d1449 0x1b454b450980da 0x145e0368c668a23))) (q (q (w 0x2d6228ec06d1175 0x1b445f452380da 0x150e0368bba8a7f 0x2f4a2a6c06d1795) (w 0x1b444d456180da 0x15f60368bd08aeb 0x9521d4c06d0751 0x1b4345425580da)) (q (w 0x163603688c48b13 0x16e22c7c06d0ed9 0x1b4510459580da 0xfa603683e88b2f) (w 0x1a3a2ccc06d1491 0x1b478245ab80da 0x16c60368a328b5f 0x2fb22dbc06d14cd)))))) (q (q (q (q (q (w 0x1b400745b980da 0x173e0368692801f 0x2f122e8c06d14a9 0x1b425745d380da) (w 0x17660368a78895f 0x30122f1c06d14b5 0x1b461545e580da 0x183e03688048be7)) (q (w 0x15a21e2c06d0789 0x1b421d456980da 0x1866036875a8877 0x262a30dc06d1081) (w 0x1b444e461f80da 0x18960368b148c47 0x39d2204c06d0811 0x1b44ee462780da))) (q (q (w 0x18fe0368b9a8c6b 0x1a2232fc06d18bd 0x1b44c3466980da 0x155603685548cdb) (w 0x24622e0c06d0b81 0x1b4393466f80da 0x19de0368c3c8ceb 0x77a33dc06d13cd)) (q (w 0x1b425441df80da 0x19f60368c088953 0x176a118c06d0461 0x1b460745db80da) (w 0x1a26036881a8d0b 0x4c2345c06d1609 0x1b4651413180da 0x90e03682428d1b)))) (q (q (q (w 0x10820c1c06d0305 0x1b40ea442180da 0x196036806483ab 0x35ca050c06d0141) (w 0x1b43ab468f80da 0x116603684588d27 0x1a1a2b6c06d0ad9 0x1b41f2468780da)) (q (w 0x31e03680c687cb 0x6ea197c06d065d 0x1b404341bb80da 0x2260368088810f) (w 0xb7234ac06d147d 0x1b420242dd80da 0x119e0368466880b 0x22a191c06d0645))) (q (q (w 0x1b409c408b80da 0x51603681448273 0x67a0bbc06d02ed 0x1b404e419f80da) (w 0xbc18e821e80db 0xa6204ec5530a4e 0x10fc0e1421f848e 0x149c059431d897a)) (q (w 0x10fe2b18c368167 0x311234dc5211d31 0x148447e46a98a42 0x1b1632489028d6b) (w 0x2b22119c2331a41 0x194c09146d3804a 0x17ee2b185fa8247 0x2a7a08ac6530229))))) (q (q (q (q (w 0x58435746d58c9a 0x19e648086788d5f 0xc9236dc0251195 0xcc44ba4325804a) (w 0x13de27b8ec08663 0x632372c64d1841 0x26e401a418d86da 0xdb63258630806b)) (q (w 0xa521dac0070769 0x2d443f74631841e 0x1bbe2ba883c8dd7 0x86c78646f9840e) (w 0x88c38085750692 0x156644985588df7 0x20f4415885110fd 0x1c0437ec881102e))) (q (q (w 0x193c20b84c48dff 0x13162908e9c882f 0x1c265428af713c5 0x327238ec2e50c49) (w 0x10240e180a30bba 0x177414c47218566 0x20222eec2ad0c72 0x1ef231cc8010102)) (q (w 0xaf444647258a1e 0xfc16547278fb2 0x19ac331403f8592 0x19ec2ba466b85e2) (w 0x30a4051467b85fa 0xb940fb472b86d2 0x93c07e82c91d16 0x6620fbc1a91542)))) (q (q (q (w 0xd344de827906fe 0x66637b87390696 0xdfe2c587411355 0x19fc0e881d905c1) (w 0xc845a7862083a3 0x24441898a1a83b3 0x19fc47189710ce2 0xc4e0c081c5004a)) (q (w 0x148a310c4cd0b55 0x1c6c1ea83cd0756 0x73c0cc43ab8146 0x2002338c5cd0b96) (w 0x5bc14d4733930a 0x1cf6127829c8e6b 0x2f5239fc8891001 0x2ec43f4474194ea))) (q (q (w 0x1f440ab87b5029a 0x120c062474f90ce 0x20aa062c52718a2 0x286456780010e82) (w 0x10c4078a2f07de 0x2bac06280fd0236 0x149c4db8e9d0d62 0xfbe3a78025102e)) (q (w 0x120e3d481490fb9 0xc7404f86491215 0x12143dd8db506ae 0x2b3c2e3846108ae) (w 0x404fc74103ce 0x120c3a087e90292 0x205c07e8107023a 0x1d3c1f787d1004a))))))) (q (q (q (q (q (w 0xfdc07f809e863b 0x9440b88f316ea 0xc740a3804b0e9e 0x49c24181490a4e) (w 0x7e204fc7d107de 0x36d43d7848511de 0x93c3a081c301fe 0x49c0a48483013e)) (q (w 0x79c3e88025102e 0x1fa204fc74f07de 0x292c2a3847f0b76 0x12c04f8b75159e) (w 0x1d3c18e8527028e 0x1f9c5d98b36824f 0x1fbc0b784850eee 0x70c37482b30e7a))) (q (q (w 0x79c241824f0446 0x2bea0fcc025102e 0x31b21fbc47f18b2 0x1524277847f94ca) (w 0x49c0fc83f70a8a 0x1d3c1f787d1013e 0x149c18e81470082 0x49e1598588813f)) (q (w 0x7e63f481490f69 0x26da18ec7d107de 0x2a7418e409f813e 0x23244db409f813e) (w 0xd9c2df431d8a4e 0x14644ac43679c7a 0x88c20486e90bfa 0x7e21f7c2b308c2)))) (q (q (q (w 0x27c40087d1063a 0x27e04f88011112 0x1782241cce10535 0x27a158c2b11dba) (w 0x8bc1ab409f81a6 0x1d3e68288008e83 0x21920dcc1b906a5 0x1d4e41d87b302b6)) (q (w 0x1f4441e81550f69 0x13bc04685448eaf 0x13a4565849a8eb7 0x27c29385450a92) (w 0x28646db800889d3 0x1d6c06d80e109d2 0x245c069852701c6 0x38448b44e981c2))) (q (q (w 0x111e06984468eb7 0x1f440a486b10f55 0x111c3ef800901a6 0x52606d80e1013e) (w 0x13bc4cd85bb0e45 0x10443ad814901a6 0x1ac446c414989d2 0x52404f89b701a6)) (q (w 0x104604f8b948293 0x219a223c56f17a9 0x13a61c384118822 0x25404c81a1006d) (w 0x68627f8532806f 0x13a404f80d311b1 0x81c2ea8a0689d3 0x151423f800089ff))))) (q (q (w 0x208223fc5271432 0x23adc7a902aa 0x1eec3de82ed0a86 0x27c3ad84cd02aa) (w 0x41c02f83f68a87 0x36c2a58009090e 0x126a02fc0e109f6 0x126a243c09f090e)) (q (w 0x121c2a444fb813e 0x17c50744878a4e 0x171c6a2405f890e 0x150c41e448781a6) (w 0xfdc527848706ce 0x383406980410fa2 0x27c29389b7020e 0x5f80be)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,121510666362994),(5,123160269013145),(6,436884901942657053),(7,6125540257300004097690147737665578),(8,10847144921538958262311),(10,109962371203209),(12,8486322025807343861928),(13,8892371099301103132841),(15,127008760971399),(16,1130522268155568263),(17,82209907429036953385967623),(18,1581239),(20,139104395567159),(21,972861642084851847),(23,9298280532060026970145),(24,15503974515),(25,136901748514995),(26,74961924054142260266500211),(27,62871522002217068389302406),(29,1121528813870030962),(30,12323911278598405324870),(31,1414163272303001611),(39,76472860111864444965453939),(41,67708074128155945303482507),(42,1121518917392867442),(44,9335174024612338540658),(45,1824007880823758854),(46,5111721881941108215357835066400800),(47,68010121102115213445038113),(50,11806461178467179749408),(51,869294244422115472),(54,522480784801194034),(57,132503030833198),(59,8486502173637977514081),(61,53199193202678539496857735),(66,8523359635189950996526),(67,614085967375191324306421792800),(68,37783175023969513712836634),(69,3579078213603563003929),(70,8302021240796919079064),(71,1121528813870399702),(72,73752813929218680074698866),(78,75264118777707143841456161),(79,14429986849),(80,4464621029226963460152),(81,428),(83,138553095626845),(89,1017936123883069554),(90,950359589014364275),(91,122608500039855),(92,126034796605192810220724249),(95,16846266539),(97,16980123676),(98,139103322169489),(99,554663030919910800977254080536),(101,74962256289212361784475745),(107,76171514199764864320528555),(110,8265006138415385100321),(114,4464404825654161514513),(116,67706930267882242980970543),(117,9298276029017134923869),(118,1085491220154286256),(120,9335047880387297435681),(121,3691844259477939956741400473747590),(123,11806208973589243469849),(124,623988277804297955955510034580),(125,4523517138484069764942520057471090),(128,11806208971389616201745),(129,9223935049486467293213),(134,9334894770645156020338),(135,16779010195),(136,6899906541816393212043),(137,67103500542408132071235723),(138,123709756498077),(140,1008911880117420065),(144,999919526350274707),(145,67103463626389338171990131),(147,4464621029226359218201),(151,47189460052425859396275059923991371802),(152,614085967374930066595136536608),(153,9187491980132503199888),(156,8855418993431571333149),(158,9187564036076602826866),(161,111829881506892948957519927),(162,6490995069910590485377454237941792),(164,14698602529),(174,222104838832168),(184,539799892430658722243904200736),(185,122058341294225),(186,1842038771873669164),(187,74962256289190363632361504),(188,4523517138484069764942520057446514),(191,824254950284607626),(193,299610809352780439751368302624),(194,12618608894186114187351),(198,9298244480727046742150),(199,1826902),(201,127005874872366),(202,6368961361402918594352950725189678),(204,68457675951881792599830439355583135776),(205,122608432644129),(206,1135028616763613340),(207,8855441521326923907159),(208,7140032168158729188181254662127649),(210,9335174024063052259442),(211,871585958027008451779867836448),(214,136904768397426),(220,999905232632004779),(221,35738154893360),(224,9298023790046486437952),(225,3758546994),(226,130303873360038),(227,14429937710),(229,1116992773347090489),(230,100616656707630),(232,1004405533120503962),(233,75264524642103367407173777),(234,36574175444400187866800160),(236,9335178533708450144413),(237,13577312604388260847633),(238,1121528813870252205),(239,436899197003243549),(240,1139547609687761010),(241,28724166703),(242,8486344547104082747565),(247,14966767705),(248,1360113478899417102),(249,1360113478899384334),(250,614090803558139171936910303347),(251,777494353869803571930366173239),(252,85771570913305),(253,871585958248666644077842006032),(254,792727004046802990),(255,94907798075690594926551090),(267,11806208971389213605905),(271,170436315250743),(273,432),(274,9187564032777598115921),(277,16980598874),(280,5071152112789360590018540078555178),(281,995415378645115026),(282,9298280532617097789473),(283,1504280897536057424),(287,12986944724889504055321),(288,7121289991998250762394),(289,8486322008206633984042),(290,1080969475833340048),(296,5111781304272878963901548773171247),(298,76171182108771461058199608),(299,12618090913706902478873),(300,792727003308638254),(301,1099002568859426930),(302,100617462112370),(303,1085491220154261661),(304,76171514118675874255216673),(305,1121516168143847539),(306,1253514),(307,100617327632498),(308,102816350888050),(310,819754100241612915),(311,69520097640894297032425587),(313,4169401059854355226653),(314,72542633564357355064721440),(317,8043645193034236928064),(318,9335174030110970667233),(320,91282385720947998554710030),(321,13024518331898813669432),(322,9335174019114981834866),(324,123709756219537),(327,136349642858551),(329,37783396502006285545832488),(330,562985691509030944),(331,1396146674501828646),(332,170428060852274),(333,170428060852262),(334,170427993702438),(344,503669413082284390307216468482192503595052),(346,11806208973589042167833),(348,292766964819165209),(351,1139548159443640499),(352,9150566931048664883227),(353,68009973429076834695446672),(354,12953026672),(356,1414163272303001642),(357,1414163272303001626),(358,127005338452103),(359,8264825971336050040848),(360,36574286124867380379582496),(361,85771571437601),(362,604181540218852525506794217586),(363,837766299258241070),(366,76473745082632744527659063),(375,8265006138415116664865),(379,9335183041708808675494),(380,100948663637102303664816142),(383,8486511185786510819361),(384,12765561280206010277917),(385,37478951172067865624117276),(386,136901748514951),(393,5132053814286738114255057516355757),(396,6369444173129997105282663248683041),(398,14429839517),(401,6490985159134950370192605347315744),(402,76473745587108477003858034),(403,871582331249567652529100824664),(404,1135012671898730652),(405,9003029044096224927858),(406,9150422813657874776121),(407,326707297398770894981997540272065705680955),(408,8080520683831348519046),(409,544971292731113504),(410,792357796324418850233786949664),(411,1139534962821079154),(412,139103322202320),(413,623997041889021602946918129745),(414,11806208973589176360985),(417,11437526317883374034969),(419,1085494515534733454),(420,1441187618913452064),(421,1441187618913386528),(422,1441187618644951072),(424,139103322169552),(428,222656742391880),(430,292766414526455825),(434,114857139904939015883202619),(437,6369444173129812637842476311650351),(438,76473598008653389695246451),(440,8043645193032022056987),(444,9335133488915277914257),(447,9298280541963484004467),(448,1585329197751697440),(449,127243279833567804797796360),(451,14429692049),(452,1121518367436062921),(453,9187559536327883169906),(454,1711506404651270204),(455,1121528813870301299),(456,1008911880117485601),(458,128103306305670),(462,7464233779847732961745848897241160),(463,1126023616599269515),(464,562985690770702365),(466,1135030266030686301),(467,1139547611030405301),(468,436899196801646618),(469,53331481591822),(471,4575283467173063131176),(472,1116992769656299574),(473,8855301948774091194429),(474,67102319775117888913080459),(475,1139542662221308018),(476,53332488683552),(477,8338887703498350567538),(482,76170222544830296958304288),(483,9150593972439249518625),(484,117657945710681),(485,871610736541923761314897461318),(486,183623811153934),(487,846770748727132299),(488,8338914727845095194738),(491,1657393389933232205),(497,1085468127255666827),(498,4243165518152532975645),(500,62128917250080),(503,626468994619304422296019984409),(504,9335047902377999753249),(505,4169428079252425007121),(506,1121520017172832401),(509,29319845722916825407553568),(510,67707852749232456374354064),(514,9186996512698122518578),(516,544999332492271641),(518,916177787583101432530488442964),(519,1116998272919207993),(520,123159731994657),(521,9224214310052397408371),(522,5050916745813859676669563930845298),(523,8191345281056015335538),(524,9224389968580343652466),(525,9298140883638609731611),(526,67103463626382193292828787),(528,4612231017210728374301),(529,16846184635),(530,1139534415615680627),(533,72543814282076662012780625),(535,931043344219167655751412285492),(536,8597218666330316988586),(538,16980123793),(540,9150287701274698194977),(541,792357796324581029851909455904),(542,842268247806033966),(543,869297544567799922),(544,56523739202121217682391154),(547,623979815102064580937245974554),(548,10268786822),(551,1540287703315832914),(552,188022394642514),(553,188022394642502),(554,1585320401323008032),(556,63228026224727),(558,8265006121920630620221),(559,8043645186437167136801),(563,544988887400054809),(568,8486506696482615648370),(575,8302016736099592405149),(576,136903762043084),(577,767592345856524664549379858479),(579,557139516531541218648441094284),(580,619037123143232549430729719923),(583,132502560841774),(585,12323460986806127427598),(586,1013431975439179921),(588,139101174456495),(589,864776900563828769),(590,11806479192865420607517),(591,563016481593032760),(593,563003285842886688),(595,16980385906),(596,37783396492986988374745143),(598,552187150693856172478334967922),(599,11142914363599129722894),(600,12765664863547799822362),(601,1558296054712582170),(602,66524144877593),(603,9298244504368895197200),(604,413),(605,911199133143534068419785785398),(606,66528238829624),(607,1121520017173348497),(608,9597673518),(610,123705595404427),(611,619037123106316535034809565299),(612,8892335049061325725864),(621,37783396497502685851615297),(623,1837521980522823709),(625,13577668391508072071215),(627,37480131907821365445066780),(628,15034146849),(632,9335178538109181321429),(633,309521584070549411513952895005),(634,596749969535240828280741437582),(635,1121528813467713693),(636,62128917282904),(637,968359691993350177),(639,8707800057076181770287),(640,8892371074009718390919),(641,420),(642,62871005601484240931922062),(643,416),(644,424),(646,5111786257847900876160599848091802),(647,11806479192865622130720),(648,517970588104065111),(649,1540284404713799705),(650,1585333595798052896),(651,11806479223652350337056),(652,1396179110363332663),(653,1504258906229702670),(654,53332220182560),(655,123709487816849),(657,53332488618016),(663,100063678767129),(665,1585320401323098192),(666,1585320401323098144),(667,1585320401323032608),(668,1585320401054597152),(669,503638508511097501599067267999990800597032),(670,1139547610090717298),(671,544999334170386520),(672,12323460989013405073422),(678,544988887132012576),(682,62129386946608),(684,67103463639914435134963866),(687,13208413754460270772294),(688,544988887400448032),(689,16845856882),(690,105563586494497),(692,508963388580306958),(693,1253430),(694,67707889516590669651984416),(695,1135012671697158205),(696,1044962120431878259),(698,35738154827808),(702,26391433527334),(706,1017936124017287282),(707,911198830801367131686361899025),(708,544997684231733304),(710,62129386676241),(711,66527433523256),(714,563003285641101341),(715,34155991687204313848217632),(716,36574175444400737622622240),(718,842266599142613106),(719,9150666051479267508390),(723,9150449853955188408377),(724,4132561606655254822952),(725,626473225859240709792364691488),(727,76170370280882236046180384),(728,8855301932277457191000),(729,626472924513688943268665294962),(730,8855504620655008465011),(731,50583642456090),(732,517964540790104090),(733,66498742439654141279289496),(735,1121528263443357840),(736,7708107968795989421022639869624376),(739,132506252443863),(740,12282175574),(741,1657386792527724592),(742,1657386792259289136),(743,96722588789153246367678496),(744,35737886392352),(745,792349332072929274772731658272),(748,1020135437826175646525613670425),(749,91280983714334314741415950),(750,931024605758256128664122433591),(751,8043483061248158343201),(753,563016481593196636),(754,6912933975),(755,138005152817266),(756,123154966519841),(757,122058072891537),(758,134705409581170),(759,136355549855849),(760,106114751733806),(761,619037123106046261328377208864),(762,9335133487815766483058),(763,1126034061355532402),(764,127005338443921),(765,1017928977057464434),(768,14757935755252007075892),(770,12953485457),(772,2535598340524442603861469882122289),(774,7504798598752878630140239046606888),(775,1035945571703783440),(776,136905641074802),(777,136905640812658),(778,139104664330354),(779,139104664068210),(780,8043483056850581782560),(781,9150666047623862616096),(783,8855220860884947009568),(784,626473222206659282408307097632),(785,508942496047562769),(786,35738154893344),(787,1396148323769171987),(791,124526480408516941180502096),(792,4611978784841914384401),(793,36574175444396339576037408),(794,11807033205447031390240),(795,1693419988130267192),(796,1134987380043776046),(797,1693419987324829752),(798,131956428898385),(799,960732746783178471124440047654),(804,16980598898),(807,16846119026),(808,14899699826),(810,1135045109437907059),(814,6490965339399272257797387993866272),(815,508942495779250208),(816,1711436585662906428),(817,1711436585126035516),(818,1126020317459988618),(819,1008928925030752401),(820,37783101264017565820608544),(821,114859537981668596111482906),(822,1837521980388278297),(823,4543789635498434097596882393235481),(824,560846487607681651636061303835176284323872),(826,7120708955069625876494),(827,53332219731985),(828,9187564043224099496110),(829,4612122903327518466074),(830,20106683047030483524803005841337024544),(833,8560329705972183736494),(834,544988887064903712),(835,563003285842821152),(836,626473224678649094022084427801),(837,1020135437826175645975857856537),(838,9150404799259365212192),(839,4612231017210392829981),(840,1826912),(841,8265145704920300388390),(842,1396182408629633049),(843,213856219643910),(844,12282052742),(845,123706803437713),(846,16174817326),(847,702645114417717281),(848,213308745809960),(849,224853617901608),(850,3449143),(851,3023169),(852,139104932864208),(853,3547451),(854,1504264402646474766),(855,1022419381807079593),(856,14698029195),(858,139104395993304),(859,623996741465770981068261556284),(860,3514649),(862,842267148361449518),(863,3514653),(864,9150422813660022513722),(865,9187564043225508741272),(866,1139531664151781490),(867,123709756252274),(868,103372308143979643743690822),(869,102814740201606),(870,3186983),(871,3186987),(872,139104932864145),(873,66195809909379998344691827),(874,1139544860908806312),(875,3547439),(876,9150404801458388541468),(877,8301998709602629304454),(878,16711950489),(879,27112816739),(880,3383607),(882,9334894775044209459368),(884,3547447),(885,1116978479695863836),(886,3416379),(887,105557143191584),(888,13872496542762679066649),(889,959382731724595378),(890,11806479192865622130736),(892,105564995026976),(893,74960116079530312219459616),(894,96723363845181756778397728),(895,130875518249295030963847200),(896,3547457),(897,8301552779565730226191),(898,3099395317538511470598),(899,3285347),(900,75567051186365409569185906),(901,224306009833544),(902,3318099),(903,100948737437589397385576518),(905,7464483870335431241857682461565031),(906,9334894774494520754291),(907,15101288562),(908,3481935),(909,3514703),(910,103908211359776),(911,837770147750289523),(912,4464630028179209642009),(913,123709018407069),(914,792357792782234157216927318032),(915,9298275989428407640121),(916,3514711),(917,56630687907854),(918,15503646858),(919,3357685765020355543046),(920,3514715),(921,1044962120432017454),(922,1396172513092231215),(923,1824024375511933004),(925,1540284404713701401),(926,1396179110363324454),(927,12953198638),(928,12953428113),(929,27112915043),(931,7084094707692833464345),(932,11585118278274758623261),(933,3383355),(935,9799065646),(936,3449191),(937,8486511185785705512993),(938,9664061455),(939,105563317993505),(940,869292046472192081),(941,7084387473003888517145),(942,4132561611054912176172),(945,9150593952648576835612),(948,106114617548957),(949,5756032738067560767504),(951,3416435),(952,3449203),(955,136903694753961),(958,11806208973589243494429),(960,846779545692618803),(961,123709554925713),(962,8117274542246028517515),(963,963870386017157263),(965,15828342363011576168535),(966,139104395993307),(968,127005875126410),(973,1126002723327811731),(974,1126020867820175514),(1002,9261387053816064991401),(1014,1085491220154384537),(1018,76171514199764864320585902),(1023,127005875298350),(1025,999919526753034397),(1031,9298172445126194438300),(1034,2072795),(1041,9187577558973267255464),(1061,1080983763846643793),(1071,604182447244844245856861970483),(1077,136901748514982),(1082,132506252435609),(1089,11806208974139200765984),(1092,12953444497),(1093,1504317181419773966),(1098,36574286205931623916429337),(1100,9150621011629736509529),(1103,3449209),(1105,12987052816778924843040),(1109,1657386792527921249),(1110,13577348635934461534225),(1112,1657386792259428400),(1114,2213875031462885253146),(1116,1013431976446206097),(1118,842273747041992818),(1120,9150666052578712469672),(1121,9150666051479267909830),(1124,122057536020619),(1126,8855419025868775497821),(1128,6936818041062712983666),(1129,119857237205085),(1130,9335137995815923720368),(1132,1008911879848984609),(1133,1139543211641364653),(1134,931005870987166365753912754266),(1135,11437526296992653131814),(1136,1121528812326428718),(1138,1044962122311065775),(1139,6862891440529069260833),(1140,136904768675993),(1142,842269349062525062),(1143,136905372737755),(1144,9335151511560124850348),(1146,3514721),(1148,16980361330),(1149,16174817449),(1151,7084234337974791905344),(1152,16980517057),(1153,9335178522162302787698),(1154,86322065850502),(1155,10537361542),(1156,827018908129600988872463540271),(1157,1135013221453168796),(1158,3099395317540793450536),(1159,139103322218696),(1161,3481903),(1163,14698111110),(1167,3449175),(1168,122058341294222),(1169,1085495068377948360),(1172,9298275991627162722397),(1174,3416445),(1175,136903694753969),(1177,9150593972441799458873),(1180,188030649040983),(1181,916113412467674390415538610231),(1182,12618694466434170249307),(1184,12550627462),(1185,122057535996043),(1187,120406322323590),(1188,106115557187752),(1189,56826413423925238221193362),(1192,76473745587107379573063794),(1193,1080969470195408960),(1195,292764765259038737),(1197,1139547610090455154),(1198,1085489567732277393),(1199,14698094737),(1200,123158188458017),(1201,1126002723260850315),(1205,1085463728604979342),(1207,1139547610493419634),(1209,106115489931409),(1212,1085494517078286505),(1215,16711917781),(1216,120960977551547),(1217,139100771729565),(1222,1008927827197239452),(1223,8486340029205837258813),(1224,138548934615101),(1225,132502896615563),(1226,102816149790859),(1227,1837521980254421017),(1229,15101296841),(1230,12987016787981905428497),(1231,3481969),(1232,14899962043),(1234,11806208971939372072977),(1235,53198934853679317580349574),(1236,871585959134110364018242494496),(1237,1135039612819210412),(1238,12987070831177367224352),(1239,76171477306276163790143656),(1240,1126021965251305626),(1242,14429536390),(1243,1761418),(1244,14429937839),(1245,9224214307853307166858),(1246,1585329197751664672),(1247,9298122867041077305433),(1248,13208332681419566800943),(1249,136352327213111),(1250,1499274),(1251,13651153631026661179442),(1253,837765749099577482),(1254,1116976274834137143),(1257,1540297599927197783),(1258,6936818041063652671602),(1264,8486466127797655748697),(1265,9224493548622994382962),(1268,103915594293390),(1270,76473782579687363580633203),(1271,11585073225236054728730),(1272,96768432914478),(1273,96718677764131256539545629),(1274,1103481976277581939),(1279,1134992874514653275),(1280,1085463729074913426),(1282,132503433502889),(1283,1080969473349263407),(1284,122060489056403),(1285,83567246254135),(1287,123709488234700),(1289,74961702850856957110714520),(1292,123709622509772),(1294,136904298930380),(1295,123709890977992),(1297,9335178535360402260177),(1300,16711876713),(1301,940939013525403965817992208413),(1304,1121528813870358728),(1306,136355885326525),(1308,122056126636171),(1310,9150598492536249622680),(1313,792356585258722879859044245536),(1314,9224241334398806737050),(1315,1581229),(1317,123709958095049),(1318,76473782579684614801662067),(1319,139103322177693),(1321,139103322112157),(1323,119311374540934),(1326,1139544861244612796),(1335,9150593986731289845789),(1336,1121528813870252208),(1337,9187514500331542864072),(1342,100615112966190),(1344,13577348635934797389872),(1346,136903694655602),(1348,1121511768487010418),(1349,14698127502),(1350,1085494518957400233),(1352,12953395345),(1353,15101264080),(1354,16980123805),(1360,517946396431958042),(1362,8486502191785355919560),(1364,8191345281052122964082),(1367,8486322008206566809616),(1368,9187514500331140153544),(1369,1035928531555958952),(1373,136904701575337),(1374,1080943082922696719),(1376,106115557130408),(1378,76171514195260711850270835),(1381,123709286916241),(1383,15101296856),(1384,96718677800160054363815961),(1385,136905573965977),(1386,8191340772507713495179),(1387,9335133487815699374194),(1388,75564763627949240576204915),(1389,123709958037712),(1390,1135041810500395123),(1391,13208337187767973240879),(1393,1040428282691068039),(1395,1121528813870391449),(1396,15101264077),(1397,123705394077835),(1399,3210111812980367835146),(1400,999920074092609675),(1404,11806208973588706598929),(1406,1540297598853234713),(1408,12322888965331752198158),(1409,299615645461891771489036132384),(1411,1085491220087234717),(1412,127000640020519),(1413,981886983818403975),(1414,1121528812863643852),(1415,134705007009907),(1416,9335174020214560358581),(1419,32989308600346),(1420,3394610777814538248221),(1424,1657386792259026961),(1425,1794162),(1426,132506252443793),(1427,8043645190834743615543),(1428,940872213068901044927098134600),(1429,9664602193),(1430,33853797224871843798065196),(1431,1837521980254511180),(1432,106115557032093),(1433,106115556941969),(1434,37783101318056363772248104),(1435,1080970025119318160),(1437,132504104689837),(1438,16980385979),(1441,16711876725),(1443,66498742345067553988214924),(1447,139103053611165),(1448,702645112874147868),(1450,132503232192657),(1458,1085495067505336465),(1459,188022394642439),(1460,12953493661),(1462,1135039612752502985),(1468,9334894772295564476554),(1470,75564763627946491797192819),(1472,409863304178384925),(1474,1085491220154384596),(1475,96718677800186443045756969),(1480,1666466566462398514),(1481,619037123106316508645993562227),(1483,1135044010798555251),(1484,139104932921458),(1486,16174817425),(1489,8560329705972183711912),(1490,9335178535360469369037),(1491,1135041810835865715),(1493,132505379938449),(1494,1044962122311344342),(1495,136903761952921),(1497,136905372786904),(1498,136905372664009),(1499,436884901674221593),(1500,9335169517714377220211),(1503,9335178535359059812533),(1504,1777863),(1505,75566202636138018593980530),(1507,3579078221850168524829),(1510,132502963167313),(1511,138550747037720),(1514,517946946456313882),(1516,1657386792259166225),(1517,1135039612752437449),(1518,12765583798204147130397),(1520,106394622792077815088644128),(1521,4612194960923368480800),(1522,14020088505352482938909),(1523,1121528813870227632),(1525,990878239617589387),(1529,25390246441294180282368039),(1531,508942496047685664),(1532,9187564044322335940742),(1533,1139547611365736648),(1536,93469629595694),(1537,10268852362),(1539,136904768684149),(1542,1842034374364004401),(1545,117661771554950),(1547,127006881923177),(1550,1004418178309595250),(1554,569520126145240954462455267481),(1558,100067437764751),(1559,1135044010865754227),(1561,75264524664630714949877934),(1564,96718677547955175890878481),(1565,16980361403),(1567,139104932790453),(1569,14698127495),(1571,8892344075503913148561),(1572,69519950035413761118060678),(1573,1499200),(1574,614090803336760244048189653136),(1576,139103322177681),(1578,67705158993093764248363040),(1579,96768431890447),(1581,9298194926832661831741),(1584,37783396483989687744757812),(1586,103916399558813),(1590,123709890822301),(1592,1126002723327918234),(1594,1085494516071653490),(1595,123709823844560),(1596,981904030141407378),(1597,8486322025257252274310),(1598,132504104607790),(1599,1044962122311000233),(1600,9150593984536695742522),(1602,123707608768654),(1607,1013431976446296209),(1611,67707852753721205614714937),(1612,9150670557827942441133),(1615,14429601930),(1616,12013617286),(1619,837765749099683982),(1624,8523413684433464967302),(1625,1139547611097473245),(1631,9150548933144977547322),(1634,508942495980429329),(1635,11437499272096421175334),(1637,139103321661585),(1639,1040455773099180175),(1640,103371201321342812893675584),(1641,9597706286),(1642,16980123823),(1644,864770300876300352),(1645,117659959230603),(1648,8486511180284925698087),(1649,930978063257944152151251673116),(1650,1121528813870399654),(1653,1139533315029967005),(1655,1859699),(1657,13023964301730452537376),(1659,1013394588352782470),(1661,105562780868657),(1662,1121520017173307600),(1663,792728652374745227),(1665,120409074057386),(1670,1126006022265495725),(1671,75567051289957547115929773),(1675,1040455773099180166),(1677,1035945574924869696),(1678,132503232192558),(1680,995415378779332754),(1681,74962256293718162515812518),(1682,9335169526511208620205),(1683,837765749099544711),(1687,102815948431406),(1689,7674638264415126954119),(1690,9150566928848098377817),(1695,8302034744999134077076),(1699,1085491220153868441),(1702,1135026963334570077),(1704,842273747646120104),(1705,1085494517749383337),(1706,76170628670473785845645468),(1710,6936818044912748806298),(1711,53199082445646305766228104),(1712,12953542837),(1714,106115489980585),(1715,3357699280217485934598),(1717,9335178538109181067445),(1718,16980123835),(1719,14966702233),(1722,58337570675922776699854991),(1726,8892267494516890919081),(1727,1657452763560812561),(1729,5608458778880814489624),(1731,1121523313359118511),(1732,9187460452737296728210),(1734,1121523315976298665),(1735,4612194960923368357905),(1736,9150422813659485626426),(1737,869298094256545960),(1740,16174817455),(1741,12282118282),(1747,138548934844507),(1748,1540294300586934359),(1749,12953444521),(1752,131955691233424),(1753,1117015867252736089),(1756,8597218688323234226386),(1757,123155503587415),(1758,123159664853081),(1766,1080963972637270070),(1767,1860039978257104921),(1768,106114953126033),(1775,1008925627905581208),(1776,14631510227),(1777,1135044011469701289),(1780,1540294301392265303),(1782,12953444509),(1787,1134986279256858705),(1788,702640713217220636),(1790,1135033558256771143),(1791,837766299459616934),(1792,100617126535334),(1796,9298276032309361516649),(1797,999919525544738950),(1798,122056327938187),(1804,1013424275099574408),(1807,106114416181405),(1809,136354877808745),(1811,122060488958091),(1814,103371422700298190545748056),(1821,12618117945200271351833),(1822,16711819465),(1828,1040437628540108969),(1832,8302034751046783672473),(1837,75264524642109965081100456),(1847,9150620988537844391975),(1851,5111721883152100232445456947511441),(1855,126447528566823),(1857,11807051219837286547504),(1859,132502896590993),(1861,15100756110),(1864,98967926202513),(1865,1837537373954220104),(1867,837770148085809267),(1868,122057535996049),(1870,122056327962763),(1871,999885438738112646),(1872,136905574195431),(1873,136905574064281),(1888,1121528813467713756),(1896,1121520017106231513),(1900,1121520017173250252),(1901,1121520017173250205),(1905,950361788171845811),(1916,810744151335379086),(1925,76171551124775457265172594),(1932,96768164479022),(1933,277331515386208960439967612972),(1934,1135044011469643825),(1940,1121528813870096557),(1943,132504104697902),(1946,136343804387383),(1950,9187577550176570228888),(1951,6715299469142836846608),(1953,981863890114265169),(1955,139104933027954),(1967,864770297587687439),(1970,9298140877039728304144),(1976,85766269542459),(1979,79169199677487),(1993,37782510950181813489213480),(1996,136905372663977)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2526287 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x52402f80d309f5 0x52c41e405f89d2 0x1a3c42241498fd2 0xd9e41087df1086) (w 0x13143e8809f0291 0x34c274805f136e 0x52635687b480bf 0x20021fbc52719f9)) (q (w 0x8b440044c59d22 0x304186813489d3 0x150e2e08636861b 0x6ec0e182e50f01) (w 0xaac02f80e3102e 0x1f4441e80e3102e 0x51c503804901a6 0x27c293811b15d6))) (q (q (w 0x2402f89b91002 0x283a2a4c0db01c2 0x97c08a847f88fe 0x46c57580d309f6) (w 0x17c2938549136e 0x236208ac41100bf 0x17c08a80d3070e 0xaac14d405f813e)) (q (w 0x8a459882d2813f 0x4561a983571b56 0x307212fcc43128d 0x1e1409a82d39a42) (w 0xc402981650182 0x7bc2f288710bf2 0x2474e80571ade 0x241c06480d104be)))) (q (q (q (w 0x17a40a987e9019e 0x2134294883d12c2 0x13ee599841180be 0x13ec4b980611c3d) (w 0xac48240618822 0xac23084f88057 0x21ec09a813f099a 0xd3c0b2823b0182)) (q (w 0x104427d8973148e 0x41409a402b80c2 0x13ec030802b017a 0x133405281368057) (w 0x36f45ce887b09f2 0x1044082852900be 0x13e443d40618056 0x2a545ce80a7014b))) (q (q (w 0x36f4030825f017b 0x17c208802b0a52 0x14a46de80bc80c3 0xac208825f00be) (w 0x59c60b858e817b 0x29c29284c2826b 0x2e7443d84f9099a 0x2f408283a3152a)) (q (w 0x1004030805700c6 0x36f405187290a26 0x2134294802b0fa2 0x35ba015c05f0822) (w 0x55c3e88411022a 0x1861a9841080af 0x2402589390225 0x13340538a8b1886))))) (q (q (q (q (w 0x23ec43d83eb0a66 0x18418b831b02ca 0x28c47a8729109a 0x1f440648a9500be) (w 0x1ed402b841102ae 0x301c330402b8056 0xd4c59882e50346 0x11ac296887f06ae)) (q (w 0x2a54440802b08c2 0x17c283892d109a 0x1354052402b8822 0x5343e8895f10b6) (w 0xac3f481510f6a 0x5443da8411173a 0x191a02bc02b0fd2 0x15540b285770516))) (q (q (w 0x81c117835310f6 0x21fc1ab8a91173a 0x15c230853108d6 0xac3f481510f6a) (w 0xae02f884d0822 0x15e42d84d50a46 0xf74335875d17c9 0x3fc26a84351102)) (q (w 0x14a433381731056 0xea4213895f10b6 0x1e2439886ed17ba 0xdec25c80a30a0e) (w 0x20ac07f802b00ae 0x216c294866702e6 0x3a7a030c7e912be 0x184031c0cf0192)))) (q (q (q (w 0x13541dc85290cce 0x199c42d80630fd2 0x186015852912be 0x18e43d802b07d1) (w 0x1ed401583df0a39 0x24bc1ab406180c2 0x11ac069884c814b 0x18423080a510fe)) (q (w 0x114c1ba853880c3 0x2962708e93165e 0x8600180211a4d 0x194c01080db1c15) (w 0x14a42308dbd0d02 0x866cc806300c2 0x163a031c5ef0b1d 0x17da05ec51d179a))) (q (q (w 0x1d142fe86e9043e 0x82082c53505a2 0x128c16240218a4a 0xac1f4885b0056) (w 0x35946c941138042 0x1fa4440831f187e 0xac1ee80570d0e 0x366443d887f10b6)) (q (w 0x118403087d108fa 0x29c2010c0210226 0x21ec1e986791ba2 0xfa428e88710f6a) (w 0x21346de85e50cee 0x1843e8802b0a52 0x149c4d041138042 0x5bc39e41158226)))))) (q (q (q (q (q (w 0x205c2a9887107a2 0x4544158113004a 0x8440082230dd2 0x1fd46778b22826f) (w 0x183209fc0251202 0x22ac2aa8b350416 0xabc15286450aee 0x47420b824f0a32)) (q (w 0x133406d80e10012 0xe04230847708f6 0x4fc43d89bd07ba 0x1dbc37481370aae) (w 0x141c11187390ec2 0x9440b802b0972 0x200431580610fa2 0x20ac08985270042))) (q (q (w 0x33fc3da4021822a 0x2cc408383b4822b 0xf7c3ac8114820f 0x57c08387e900ae) (w 0x18401081130a4e 0x11847cc887a820f 0x1ce401583b90702 0x135406141158972)) (q (w 0x41c0b28115014e 0x2ca2053c02110b6 0x118423b82c51686 0x15c1dc838106f6) (w 0x1ce45b487e909aa 0x8442d84b90f12 0x8601580610fa2 0x44c01080a7136d)))) (q (q (q (w 0x15e25188808043 0x21fc23e802b152a 0x1fa403087d10042 0x30e2928802814f) (w 0x1b8434085190c9d 0x105c55480e6820f 0x14d437884cd0bfe 0x20ac08387390efe)) (q (w 0x310c54a88810186 0x29c42d85250216 0x9440b82b30056 0x1f44010887f08fa) (w 0x216a053c7e900c2 0xee405384d51646 0x1f44010887f08fa 0x21fa061c02b00c2))) (q (q (w 0x1843e8802108ce 0x4ac4f741078056 0x1ae437680ef0252 0x3be28c86e70dc6) (w 0x3bc415830b0d11 0x139442d88810c96 0x29c061810709aa 0x8443f82b308fa)) (q (w 0x9440b80610fa2 0x19345df40a78056 0x13445f98cc68187 0x192c326885b1056) (w 0x180c2ff88810ce6 0x11e411186e90bfa 0x153a077c4cd08ea 0xc0c2068cc70ab6))))) (q (q (q (q (w 0xd643a684df09a2 0x41e0ae86a30e1a 0x3e4c083824b0531 0x1dfc0778637032e) (w 0x1ba4283876f0972 0x20f423a84790446 0x724172846b014e 0x17142eb887a81df)) (q (w 0xf4c10386370aee 0x88c374829a820f 0x6441ea867c8227 0x148c083862d0226) (w 0x20f431a862501de 0x1dfc37b8291014e 0x63a077c62b0972 0x343440041079b76))) (q (q (w 0x45617682b88227 0x612083c521020d 0x28c39481070062 0x218208ec527109a) (w 0x18841dc41299b52 0x47209bc67f0257 0xf4c345411d8a4a 0x5361748882827f)) (q (w 0x312a0a8ccf31359 0x312a0abc87f057a 0x41c43f8157026e 0xf640cb890c82af) (w 0x72413f83ad0866 0xee428e858f097a 0x16bc15e85d10c4a 0x94083887f02ae)))) (q (q (q (w 0x1a1425c813e82af 0x12f432c8624827f 0x55a0b9c2bd0772 0x219a0abc8670a4a) (w 0x55e0ab8c4b02b2 0x4dc09f8599110d 0x2a543f7413f82e6 0x128c1dc888d14de)) (q (w 0x56608388611086 0x64613b84b5102d 0x16bc4d48b651095 0x64430586570946) (w 0xdf421983590ef2 0x14bc2c784bd0aee 0x28c1d683d311ea 0x47408383b90a3a))) (q (q (w 0x2fca0acc15902ae 0x1cec14d82b506ea 0x218440e8831099e 0x1744312813f0392) (w 0x1ca437b86e90396 0x12e41118159075a 0x41c1dc851d0146 0x5662938157109a)) (q (w 0x41439c84011b9d 0x21fa082c67f0a6a 0x149c4268107027e 0x220209fc1570396) (w 0x414269883d1ada 0x41c40b887f0566 0x149c0ab884d023a 0x219c42d813f02b2))))))) (q (q (q (q (q (q (w 0x4fe18889d4820b 0x149408241578882 0x41629088670056 0x1a9448f85dd08a1) (w 0x103c0e14159913e 0x41608287d08323 0x278c6ef80af1b11 0x414293867f150a)) (q (w 0x2ecc71e83fc832f 0x41429381dd03a6 0x149c33f87088393 0x74e0b3829a8397) (w 0x1fa20eec78b0145 0xee426684d50d8a 0xaac16e420b820e 0x41c10588391026))) (q (q (w 0x2002105c105023a 0x16bc19d881f0116 0x41c1f4851d0946 0x217c0e1421f820a) (w 0x20e440982ab08a2 0x87a117c0a30e52 0x65c11785570416 0x4740c781050c26)) (q (w 0x29c2105c1070a42 0x2edc42e83d3040e 0x215c40883e90a3a 0x41c0cb820b106e) (w 0x65e290811d020a 0x149c7a38f3d03c1 0x41c2518881020a 0x1540b2852110ce)))) (q (q (q (w 0x82e08e8197020a 0x215c0e483e910b9 0x14840cb81650416 0x474082810700aa) (w 0x69408241978a4a 0x15e08380568393 0x211c105c5e510b1 0x724083852700ae)) (q (w 0x1540e58165032e 0x1494348811d020a 0x149c5d2841480af 0x72e588867f0c26) (w 0x254c2b6832f1095 0x133436280c30396 0x184c08383b90a3a 0x179443c40c3820a))) (q (q (w 0x82a0e5c527109a 0x30c0e5c1cb0946 0x1484293884d020e 0x30e08e819700ae) (w 0x184c061822f10ad 0x474293884d020e 0x15e02b8521020a 0x213408381c90395)) (q (w 0x149c02b8165032e 0x15e08e810500aa 0x148402b85e510c9 0x149c4268197020e) (w 0x140a02bc19b0a4a 0x8408240c3923e 0x1f44290886700ae 0x15e19f81948043))))) (q (q (q (q (w 0x4a2082c05b0dbd 0x247c668891f02b2 0x47667781f4820f 0x3d0a094c0d10041) (w 0x14120acc51d0a22 0x65603e8e87045a 0x7bc28e83d302b2 0xc4010800b10e2)) (q (w 0x65e2938129109a 0x65a0cdc2271af9 0x7bc28e41978a4a 0x30940eb85d507a6) (w 0x2c0cb815f0442 0x219c09480310042 0x72611081e4832f 0xf4c1168d330891))) (q (q (w 0x104c438851d02b2 0x213433f852503de 0x4a4010800b0a4e 0xc64338031032e) (w 0xc40f783e9033d 0x219c2938129109a 0x143a018c8670822 0x12e437b829500ae)) (q (w 0x2f8c0acc5070dda 0xc62908030832f 0x84030c06110cd 0xe9429140318062) (w 0xc20cfc63d10ce 0x97415040318a42 0xea0e5c0310302 0x154c195403b8062)))) (q (q (q (w 0x17d20ebca850c26 0x1620f2c0310642 0x7846758b4f175e 0x59202cc0310042) (w 0x72c50280d91402 0xf4c0ca41f58302 0x8400581310c32 0x6560b18527109a)) (q (w 0x21fc4698f710305 0x213441e88171056 0x8400581f50a4e 0x1044433420b90ce) (w 0x32427a420b8416 0x240c1ef8f6500fa 0xee428e84cd07a6 0x87e01080310cfe))) (q (q (w 0xa0c3808b2d0699 0x60c156874505d2 0x21fc40b882b0a6a 0x7642668373107a) (w 0x9c42de85571206 0x149c42681ef0416 0x2c33f803103ea 0xab40a841d98042)) (q (w 0x220440b882b10b6 0x7bc0ec883d10fe 0x219c010800b03ea 0x6a0a8c8670822) (w 0x6e29382270d5e 0x76628089930891 0x2c0a8801b02ca 0x7543f5401b8042)))))) (q (q (q (q (q (w 0x205c09c861b0fbe 0x185c12d86728273 0x54601885850cfe 0x16bc30d81d50289) (w 0x7561118701102e 0x7544a982ad026d 0x213440b861b0a3a 0x6c09481ef0a4e)) (q (w 0x2b8c02980088037 0x17e474881650192 0x6a09bc0210016 0x25aa00dc8670822) (w 0x464067807d0316 0x4a40b080210016 0x4a40f7821e8417 0x1ca44e98752843f))) (q (q (w 0x87c117c3c70146 0x6c42680210016 0x654191421f8a4e 0x1c0409481ef0416) (w 0x21ba0cac01b0446 0x20e449988270dea 0x81c1168195043e 0x54411189af0e02)) (q (w 0x5840b181290aa6 0x65600d80210016 0x3c2c0e2826702fd 0x5944c98d251932) (w 0x5fe018867f140a 0xf4c5d581190261 0x349430a81650336 0x5fc0488527109a)))) (q (q (q (w 0x6c2a980210016 0xe320cdc1950062 0x17f40cd83a50ade 0x12e43c4817f0122) (w 0x8400580310aa6 0xc8a0cdc1950036 0x349408c8165140a 0x1c040d4886f1d0e)) (q (w 0x1f941118b810206 0x66c41c8857104e 0x8400580310cfe 0x12b2081c1950036) (w 0x34940b28a05044e 0x66e010800b0062 0x2c4054844501f1 0x244785862904d6))) (q (q (w 0x40c0cd855302fe 0x2c018867f032a 0x1fba054c01b0042 0xbfc0a986d90142) (w 0x16c409c827b119a 0x149c00d884d10ce 0x28609481ef0152 0xf3a058c0cf0041)) (q (w 0x31ec0048beb05a6 0x8bc03e80c90162 0x794060884d03aa 0x8400580310142) (w 0x7bc05485270036 0x24cc2c440c18252 0x304432886d10d2 0x2a400d812903de))))) (q (q (q (q (w 0x3e674880fa8183 0xf2a07dc0d50d31 0x82081c44f06d2 0x117a07cc03101f2) (w 0x18f428e87530206 0x1ca438d84b90e72 0x1ec62441038146 0x3a44064817902ca)) (q (w 0x4a40f7810300fa 0x6c426800b0062 0x28406080a90a4e 0x1f477c40a18042) (w 0x1d840b385870f62 0x21a42bc84b90d26 0x28441c886510da 0x2c00d80a90182))) (q (q (w 0x6e01080610042 0x15bc43383fb1079 0x35ac73b8235074a 0x1c20f80f5183a) (w 0x91403e89cb194e 0xcac2b38dff040e 0xec0f784910c82 0x58c0e58a850c26)) (q (w 0x8400580310cfe 0x2a030c01b0a4e 0x1840b2802103b2 0x286018801b00aa) (w 0xc4c054c1ef0b61 0x7842668059131a 0x594010800b1e8e 0xc400d805500c2)))) (q (q (q (w 0xe942d840598142 0x34407ac1ef0183 0x4e602c80a10042 0x4e409b863d0a39) (w 0xc40308059005e 0x6c01080d103de 0x54202cc8670142 0x592030c0590aa6)) (q (w 0x6c02a8061034a 0x6a030c0590062 0x28602c803103ae 0x89207dc0fb0041) (w 0x7bc048851d0c22 0x8842a9802f01f6 0x164010800b1326 0x154050816500c2))) (q (q (w 0x1be2017c0310036 0x1fc0d98201013a 0x594010800b01f6 0xc400d80550142) (w 0x2a4030856f00b2 0x1860178061074a 0x594010805301f5 0xc400d80550142)) (q (w 0x3cc101405380c2 0x40c03e8e9100f6 0xbc030805303de 0x8400580a102ca) (w 0x6c02a8527109a 0xbe43380590062 0x5945428de11839 0xbc1ab8353043a)))))))) (q (q (q (q (q (q (q (w 0x2c018801b00aa 0xb5436a401b8042 0xc4293830f0c2e 0x205c4c88182805f) (w 0x23b2029c83d10fe 0x3a1c1168ae30192 0x6c010800b0232 0xbc1d2805280b3)) (q (w 0x149c426801b02c2 0x164010800b03ea 0x2c264801a80a7 0x20460940598042) (w 0xd1c11389791aa6 0x149c029805980b2 0x3d2029c0210016 0x2c0b081cb005e))) (q (q (w 0xbe029801b0042 0xb3400481170b39 0x258c01881650362 0x18f409840618cfe) (w 0x1842fc818f0232 0x840058053005e 0x5840ab402f8036 0x149c02c40538062)) (q (w 0x23c202cc0210016 0xc44c183150bda 0x147439c81a080f7 0x348c0f7807b0972) (w 0x17e40bd81290c7a 0x14c02c806102be 0x2c293802f0212 0x16ca017c01b0042)))) (q (q (q (w 0x14e01880551e8e 0x2b5c1d282610771 0xee00d80310076 0x5940298d0f0181) (w 0x15433f81ef0076 0x2c0178d870062 0x2a1201dc0210036 0x19fc544879b18f2)) (q (w 0x2752029c0310a4e 0x14c0b283110212 0xc401780550076 0xbe00d80210016) (w 0xee01885530165 0x22f2029c03108e1 0xc401080d50d96 0x640a081d080b3))) (q (q (w 0x258c0b281b100b2 0x186202cc67f0076 0x14c0f780f90232 0x6c017803b00b2) (w 0x3c2a029c0210016 0x59202cc269021a 0x22030c031027e 0x1542a980b100b2)) (q (w 0xec084896300c2 0xc433f802f00a6 0x219c00d80210016 0x84005801b016e) (w 0x6e37f82228017 0x2e29085250015 0x23e2010c2bd01ed 0x351c3ec402f8016))))) (q (q (q (q (w 0xee08e88008063 0x93c5ea83410385 0xf740cc85cc80a7 0x16657e87c680ab) (w 0x1861ea84e10a6d 0x1bdc0a6876100a9 0x1ee4518be080ab 0x1e341b68a230671)) (q (w 0x1fe005864b09da 0x1152040cbe31101 0x574351835909be 0x3bc05e409185ea) (w 0x145423a839c813b 0x2861ee83e90702 0x128c23a84791651 0x12e43c484d30d0e))) (q (q (w 0x17340e783ae8153 0xadc15d833f1502 0x2ce1d980b18af2 0x2de2f785cd10f5) (w 0x1722060c00b1a8d 0x168c2d2815d0e6e 0x145c2d3832d0576 0x1bdc3bf863709b6)) (q (w 0x20b429f84b90af2 0x10ba06ac5ff1052 0x9d2077c6a30ef6 0x16aa079c7d3057a) (w 0x1cdc3a140f588c2 0x21dc6f4886081ef 0xadc303854281f3 0xc6005803081f7)))) (q (q (q (w 0x1ea43e28ccb1065 0x43667788e48207 0x47661f81811d2d 0x1a02094c2190699) (w 0xddc01e41378016 0x173c25c86f6807b 0x4a615481288273 0xdfa05fc0bf0ba9)) (q (w 0x2cbc1dc413f840e 0x5362a9853c8283 0x220209fc13f0529 0x19c42ba415182b2) (w 0x287a0a9c4b90ec2 0x55e00585451172 0x56629c89ad1095 0x2b4a053c0a710cd))) (q (q (w 0x2b9c1c541798c22 0x11bc3ae417b8016 0xae015886682ff 0x6062bb83630ae1) (w 0x2c0ab8ed1097d 0x151c52583fe82af 0x59c0ff41838016 0x1aac28186a5053a)) (q (w 0xacc31d418f8446 0x6661fc8c46832b 0x66e4148de91049 0x2c0cc40c38186) (w 0x20a41f987a88333 0x1f1409388308343 0x2a2093c829105a 0x4140a140a98bfe)))))) (q (q (q (q (q (w 0x50e232817e820b 0xf741c083690e1d 0x6e20bfc46908c6 0x2c71341a58016) (w 0x5641f488868363 0x1ee03d80eb08d6 0x153c3a681750a31 0x17fc25485e105e2)) (q (w 0x88c374824f0aae 0x14f2075c5030ee2 0x20c20bac95b1dc6 0x218a0cac7c5032a) (w 0x1fba0d9c7d904ae 0x1b042ca41b999c6 0x151a0e2c8330fba 0x2c26541cb8016))) (q (q (w 0x51e0058146839f 0x19420e8c00b1479 0x2c55241d58016 0x7660058c3a83af) (w 0x2e120f0c00b15e1 0x2c56a41e58016 0x7d600589b083df 0x35520ffc00b1b71)) (q (w 0x2c40742018016 0x82e0058d3e8407 0x2b6a10fc00b0711 0x2c72842218016) (w 0x89e0058eda844b 0x3132116c00b1425 0x2c091422f8016 0x8d60058e9c8247)))) (q (q (q (w 0x32a03bc00b00ed 0x2c4a140cb8016 0x9160058a388477 0x1252125c00b1c19) (w 0x2c74c42578016 0x976005841c84b7 0x268212fc00b1725 0x2c50442618016)) (q (w 0x9ae005892084cf 0x17ca090c00b0241 0x2c28642718016 0x9de0058c8e84eb) (w 0x230213dc00b098d 0x2c1fa427f8016 0xa2e005895c8507 0x3b0214cc00b1191))) (q (q (w 0x2c3f642a18016 0xabe00583b4854b 0x3b62076c00b01d9 0x2c27b42b78016) (w 0x8c600582308577 0x17aa162c00b0911 0x2c2ac42d18016 0x20b466581a08017)) (q (w 0xb56239872085a7 0x88c3748e7f0e79 0xb4a0d0c1a105bb 0x213466a880105ba) (w 0xfbc43f42d381a6 0x1184093c3bf024e 0xb4c3e88acf0306 0xbd62128351018a))))) (q (q (q (q (w 0x1fa217fc2dd1055 0x2b3c52784cd07ca 0x101c2288461197e 0xb4c17a884d10b6) (w 0xb4e051872900fe 0x1f4423081271431 0x40698acf0396 0x12ba093c2d3102a)) (q (w 0xb4e11186d70eaa 0x332c66a88011cfe 0x21fc57e87d085eb 0x21c4185c3690607) (w 0x1ca4093884d05ea 0x2b3a093c0a70146 0x121406282f58b7e 0x4cc567430f87ee))) (q (q (w 0x3f42dc4133892e 0x81603582048627 0x1cf40fb81670a82 0x21ec0d088010336) (w 0x1aa418783d3109a 0x28c394871b0da2 0x1fc11186ab0dd2 0x49e0538127005e)) (q (w 0x20c44468a2b10c1 0x6860d88c028337 0x2004187c16f05a5 0xa2443880c90342) (w 0x20040d88c9e8343 0x154c1e880db05fe 0x8a44004315804a 0xc54185884c8453)))) (q (q (q (w 0x21c40d080a30e52 0x220449d885a8343 0xc56426882b10fe 0xda431780f70abd) (w 0x17bc3da83d707c2 0x1d8443f887b1102 0x140c3a884b91112 0x2b7a07bc0d3109a)) (q (w 0xc5407b88010bde 0x68428187710ea2 0x3de43880d3109a 0xc5e57483ff1525) (w 0x66c159825508c2 0x222418e82030fd2 0x1aac05187310fa2 0xc5425c87890446))) (q (q (w 0x140c3b882ff1002 0x2da159c0f70342 0x12e43b08357040e 0xacc00081cb07a6) (w 0x1ca418541a18342 0x3dc0d0884d0146 0x3de09380a710e2 0x68607e806f0ce9)) (q (w 0xace24282f507ed 0xbd62428001159d 0x94277808d159d 0xf4c102851a811b) (w 0x38f415b42058396 0x7dc1028a1f09d6 0xacc4008167109a 0x28c38d82dd0e7a))))))) (q (q (q (q (q (q (w 0x20ac11186ab0dd2 0x816591887102ae 0xb740d6874102c9 0x166c41588891002) (w 0x8141418a910406 0x1fa43a4885a856f 0x20046f6830b9102 0x88c35582dd049e)) (q (w 0x1b6a18ac2051056 0x242a18dce8b1616 0x37b4101859b035a 0xc5418788011b56) (w 0x6b64388205056e 0x3de053812701ee 0x49e43f83430fa1 0xa6a102c90101ed))) (q (q (w 0x90c14081ed051e 0x20041ab8b9d040e 0x1ba436b88751b32 0x3c6a15bc0250446) (w 0xc045f2866b0732 0x1fa442d80ff1632 0x2b7c2bd882b1102 0x200443f80d3109a)) (q (w 0xa9406084cd1b32 0x1aac05187310b7a 0x1d4425c87890446 0x171a15bc2b70a06) (w 0x1ba4093430f960e 0x21c415b869d0446 0x49e10280f7014e 0x1c1c33084030c01)))) (q (q (q (w 0x154417983010492 0x22043f4885b0616 0x20ac43882dd1382 0x213435587890ea2) (w 0x12e428187311002 0x28c6cc8a730446 0xa8447784cd033a 0x816480862b0576)) (q (w 0x3de05380f7024e 0x692093c57f0e5d 0x79c0c341a583ee 0x20e0f38082830f) (w 0x20020dec1e70379 0x1f440041b7836e 0x7de10e880080fb 0x62210ec1e70479))) (q (q (w 0x27a4400418983ce 0xade0f38712847b 0x2e8a18ac1e7166d 0x2b64400431d83ce) (w 0xc860f38b78863f 0x2002191c1e71961 0x35d4400432b9402 0xce60f38bf8865f)) (q (w 0x200219dc9951001 0x79c559433f9c02 0xd360f38e5a868f 0x2002137c1e704dd) (w 0x8ec400434f8ed2 0xd461f188008477 0x20021acc1e70fe9 0x79c4dd436d9b1a))))) (q (q (q (q (w 0xdd6218880086e7 0x97212dc25b1001 0x258c400425d83ce 0xdee4c9880086ef) (w 0x48200cc0191001 0x31fc400412183ce 0xe260f3861e86fb 0x30ca0c6c1e70319)) (q (w 0xa2c400438b83ce 0xe3663d88008517 0x200214cc2991001 0x79c341439d8d36) (w 0xea663a88008747 0x176a161c1e70585 0x72440041e783ce 0xebe46888008393))) (q (q (w 0x200206bc0d71001 0xb3440043b58a02 0xd601a8800859b 0x20021dfcca71001) (w 0x392440043cb8932 0x4360868800879f 0x20021eac71f1001 0x63c400411d823a)) (q (w 0xf5e6f68800831f 0x20020d8c1b11001 0x17c42643e39b56 0xfae203840487cb) (w 0xb34004806702c9 0xd3c1ab81bf0be2 0xbc416440678e7e 0x1dc415382b10356)))) (q (q (q (w 0x140c24f86e90d56 0x190a0d5c24f0446 0x51a153c59117f6 0x1a52158c05f0f0e) (w 0x36440ca8afd1612 0x4d20cac8310f8a 0x1f4209ac69506c6 0x1ac33a41f983f2)) (q (w 0x3dc1e7859e85e3 0x604590434f99de 0x5263da81490426 0x11843e887211099) (w 0x5246288ccb018a 0xd3c381887f10f6 0x1d8439e81a502ce 0x1ba4051871b0972))) (q (q (w 0x29c07b82230d56 0x240405384a71056 0x13342308ace8293 0xd3e2f1849f0303) (w 0x6c41b1c2cd0011 0x17fc22681aa87df 0x22043da86ad138e 0xfbc381887f10f6)) (q (w 0x3240698289109a 0x140c3b880a30e36 0x31820d5c24f0aae 0xd3c21486370172) (w 0x1fa43e8828f0d1e 0x1dfc28381ab011a 0x93c4e3887b0972 0x22042ff85030ee2)))))) (q (q (q (q (q (w 0x3ac42d40b990fe 0x69443f88810172 0x3dc0a482230d56 0x29a05cc82b014e) (w 0x315a0d2c0b90e2e 0xbe40d485cd040e 0xbcc2018b1718c2 0x9241808be501fe)) (q (w 0xc2c6d387e9049a 0x1d84069884d07ae 0x1cc438d84b90f12 0x20ac11186ab0146) (w 0x22040d2885b10fe 0x1cfc3da83e10292 0xa6403341ab90f6 0x12cc05d812680cf))) (q (q (w 0xbcc09680231642 0x7e4126820701fe 0xc2c6d383570fd2 0x1ed41f081ab0fa2) (w 0x21fc43d885b1102 0x12e43b086bb0d66 0x88c35580a30e62 0x1cfc0d2882b0292)) (q (w 0x1982011c0f700ce 0x12e43c485b7058e 0x196c25588b480cf 0x15fc6b3829300ce) (w 0x15540f883cd0b96 0x5a4109806f07c2 0x1d8416987b502da 0x1b5c051871b0972)))) (q (q (q (w 0x15ca033c87b0446 0x95c1b7827f030e 0x213403380cf1522 0x20ac053802501a6) (w 0x216c43f802301ee 0x19e0a48881034a 0x21341e4813515f9 0x88c37480a30e52)) (q (w 0x3f445a40bb8fa2 0xb4c1a9848705ca 0x20ac23f851f0782 0x2ec00081cb0046) (w 0x2e443f8067051e 0x8e05380f7034a 0x1fa46d3829317c9 0x1024011857f0b02))) (q (q (w 0x456784610b1e 0x19c3e8828f0176 0x21fc43d885b1102 0x52405384b90f12) (w 0x69405c882b01ee 0x19e00085c68047 0x160c1ed80270705 0x16a4577875d0286)) (q (w 0x12cc201839b0732 0x3fc1808be50cd6 0x1fa43da824d0492 0x21fc42d88810616) (w 0x66426680d3109a 0x140c43a80c1054a 0x28c39884b90f12 0x8c2de82230d56))))) (q (q (q (q (w 0x9e4158149014e 0x21fc440828f093d 0x287c5918acf08c2 0x524053802316da) (w 0x2ea05cc02701ee 0x220414780eb00ce 0x9c05c887f10b6 0x52401180f71056)) (q (w 0xfac42d4023814e 0xacc426882b049e 0x29c368802f00fe 0x30b466740278046) (w 0x3f41618147031e 0x33bc12782b317aa 0xbcc38b8133004a 0x9c0d688810fd2))) (q (q (w 0x55c099808d1056 0x4da033c0a70046 0x23603380270caa 0x1fa418d80ff05e1) (w 0x216c415873f0506 0xbd401381ad02f6 0x29c0338023011a 0x1ac20182f88173)) (q (w 0xc2c18d8301049a 0x213442d87e91b4e 0x1aac05187310e36 0xb0a075c0a70446) (w 0xf8407583d70342 0x5ec17a80b90f6a 0x9c0d6887b011a 0x19c41580a70046)))) (q (q (q (w 0x2db451882a0804f 0x9c102890100cf 0x9440b8023014e 0x85417380ee8047) (w 0xccc312877f0432 0x3202013c2ad0972 0x1ba439a408d870e 0x165a05cc2ad0446)) (q (w 0x13f407a40eb87c2 0x346c02c40ef949e 0x15e410d80ea80b3 0x3ae414882d0f52) (w 0x83c07683f90f65 0xfe407640f5840e 0x190c5c881fe81ef 0x4b624581278c8a))) (q (q (w 0x33c3d4890704b5 0x208417780dd02b6 0x1d3a06ec023104e 0x133418941338192) (w 0x254c3438836826b 0xd942514143908a 0x52625c878909a6 0x331c174816b0d45)) (q (w 0x19b415582b9056a 0x88c37484b90dee 0x5a62b782b882b7 0x9920b5c9570e49) (w 0x63e3e3817b8532 0x17420ccc2991369 0x3840cc41a18436 0x69612781c28333))))))))) (q (q (q (q (q (q (q (q (w 0xe7466d80ab0249 0xe420d5c05f0d3e 0x1ef208cc1190516 0x1bd20d6c7f1029e) (w 0x1c0437486ab06d6 0x5b414e41f985da 0x2ebc153864483ff 0x164c5d68aba840b)) (q (w 0x50e0a188388427 0x101c1b88513031d 0x20e442288370112 0x4a4151853a8113) (w 0x1c2a0c7c65f17ee 0x20f201ec711007a 0x54441e42198046 0x5460a882188493))) (q (q (w 0x21ec43f80a110e1 0x12e43b0873910ce 0x49c42640a18cae 0x21c44de846102fe) (w 0x12e439c886710f6 0x140c3b880a30e36 0x20ac12780a1094a 0x1f440bd87e88143)) (q (w 0x21c442d815b04e6 0x28441e886710f6 0x111a050c82b0046 0x56e01180fd0216) (w 0x28641580a102a1 0x1d3c5458c030721 0x5fe32581b1021e 0x6c60a380fd00a5)))) (q (q (q (w 0x1ac03e863d0a81 0x28c38d883d0362 0x4cc46c424d80be 0x56c12d81470267) (w 0x28406e824d02fe 0xcf43f440a18046 0x1fc050417f8fa2 0x1eca126c82b02a2)) (q (w 0xde212bc8791b1e 0x18940b88cfb05ca 0xa4401189c30c6a 0x49a0b8c4b90dee) (w 0x37a44264127890a 0x21c442d8171024e 0x1dc412780a30e52 0x49e011883d0a06))) (q (q (w 0x12e437b806510fd 0x934093882a82e3 0x20ac0a8887b0142 0x1f45958492824f) (w 0x93642d81b100d6 0x17c10c80a30e36 0x28403f887b1056 0x15a43da4265824e)) (q (w 0x1ac43d827390e2 0x20f40ad81b1073a 0xf94132882b0142 0x21ea050c023024e) (w 0x20ac41e80a1049a 0x1c6c011812700be 0x1fba050c2ff0146 0x5c44e682eb02f6))))) (q (q (q (q (w 0x152093c1a5055a 0x1f3202ac2ad00ae 0x1aac25c805501a6 0x21ec0d282ab0446) (w 0xfac42640558aae 0x93c09b822b00aa 0x28410c882b024e 0x5c636e87d080ab)) (q (w 0x694155812700aa 0x4ca02ac2191056 0x11240c8412780fa 0x8aa099c24f0522) (w 0x334c099813707d6 0x20ac12781b10982 0x1541f282190046 0x1540a8882a80ab))) (q (q (w 0x546669800880ab 0x6c40a3815b0111 0xf9401180dd024e 0xa72044c0a30e52) (w 0x93c0d88ccf02ce 0x88c37482191056 0x15402f80a119de 0x29742fe823080ab)) (q (w 0x18d206ec64b09da 0x1bdc148887b0422 0x63c43d415b8972 0x1dc412784b90dee) (w 0x155c0ad862b0a06 0x28401182190cae 0x22020adc82b00aa 0x56c10c887b032e)))) (q (q (q (w 0x414029415b9056 0xf94281877110b6 0x93c0ff802b00fe 0x86441582230dd2) (w 0x56c02a80a10aae 0x286015815a80a7 0x3cd4082c2ab02e1 0x12e437b80231d06)) (q (w 0x284415821900a6 0x56c10c882b0632 0x15411186e90d56 0x1560e983be80a7) (w 0x9a050c053005d 0x3cd443f850f1c12 0x12e437b814500a6 0x9e011882b0522))) (q (q (w 0x8c05082910035 0x49c02a81468037 0xac00d40558046 0x49e05088808037) (w 0x13842e1803d0a39 0x182460684dd09a6 0x1c6c14a862b0cd2 0x1894151887b0146)) (q (w 0x49c176801b00a6 0x6e43382191056 0x284415808110f5 0xac00d403d8432) (w 0x2bf436680108037 0x1f6442686a10d2a 0x5ec44681990252 0xb9c174856f028a)))))) (q (q (q (q (q (w 0x1bdc374872905da 0x12e411180a30c4a 0xa4479a80270aae 0x20ac10c80a10046) (w 0x9e08a87d08023 0xa0c15581a10f79 0x1f640b488870fb2 0x20ac01186dd004e)) (q (w 0x4405082190036 0x9e0bc82768023 0x1fa2008c03d0021 0x266a01ec7b5029e) (w 0x17c34f822f09fa 0x2c5c01c81ae8103 0x1b3c06480fd0012 0x33ec07d86a1073a))) (q (q (w 0x3a0c1768b87042a 0x1e243bf86f71102 0x3cd400d80cf0972 0x86443f882b0046) (w 0xf2403140fb8142 0x5543ec40638176 0x3ec03141278f7a 0x86443f8f3500be)) (q (w 0x9a031c87b0022 0x3ee0bf8027892e 0x18c00d80530506 0x20ac25c86f70432) (w 0x4a667d8e8280a7 0x3a8a0a2c17b0359 0x51417686610bfa 0x1e2424b8acf099a)))) (q (q (q (w 0x12e437b8128828b 0x8c02981451416 0x864031801b1056 0x21ec05080110972) (w 0x8c1088e828023 0x28425c86f71056 0x21ec008c2190022 0x42029c2191e6a)) (q (w 0x14c10c801b020a 0x81c16b401190f6 0x237c199801b82ce 0x1ba410c802910fe) (w 0x44415824f0446 0x1304669813280a7 0x8c41580530362 0xf2029c02f0432))) (q (q (w 0x1e3414881ab1996 0x13f459240638022 0x1ea404680bc8143 0x1ba44ab8519104e) (w 0x14c19982070446 0x23610c82ad0022 0x174a048c0910fb9 0x8c156808d013a)) (q (w 0x81c00884b90dee 0x1ed2046c2190666 0x11ac095409d870e 0x2744268867017b) (w 0x14c4ab808d0c92 0x24204ec219055a 0x4ac23a84791ee2 0x234324809d0ba6))))) (q (q (q (q (w 0x23d437b8209041a 0x78c25c83330c4a 0x86415680530046 0x2132046c02b10fe) (w 0xd0c0814091818a 0x23402986571052 0x13f45928aae813b 0x1ba414887e9198e)) (q (w 0x3bc3f441058446 0x2743be81050c92 0x12e437b82ad12ae 0x4404682230dd2) (w 0x2c9204ec21900a6 0x4a63d4810591aa 0x16c3f180a10f5d 0x7a40ae80dd1542))) (q (q (w 0x88c3748cc702da 0x3bc08287a280b7 0x1df4173805b0c92 0x834172809d0252) (w 0x189437b82070412 0x14c25c833312ae 0x8641568011011a 0x2e407a405b90fe)) (q (w 0x17f433982e50376 0x13f45278461097a 0x5fa04ec649055a 0x27406ec03d1996) (w 0x16c029882b034a 0x12e437b8219055a 0x1f12029c011011a 0x304592809d8eb6)))) (q (q (q (w 0x40a077c02309fa 0x3bc3ee814b029e 0x30405d40ef8cae 0x1bdc02980dd0177) (w 0x16c077805f0972 0x8641568011011a 0x1204361405390fe 0xe8c2d68abb040a)) (q (w 0x16e2c5838b069a 0xa4663801b0ba1 0x6e00882230dd2 0xf7c42682370719) (w 0xa6409680cf037e 0x3414587e90f6a 0x219c43880570fa2 0x88c35580290522))) (q (q (w 0x1dc412780a30e36 0xaac00880530a06 0xbc41582190036 0x59430e8ea0811b) (w 0xa4677836d01bb 0x14c008808d005e 0x3d60d2882a811b 0x40e01782ff0119)) (q (w 0x162c02d8cef1731 0x44148808d0206 0xdf406e408d80a6 0xa41488cef00b6) (w 0xa600880530b16 0x6e415801b0431 0x18943d980a1131d 0x6c41e89a502de))))))) (q (q (q (q (q (q (w 0x2340088023198e 0x88c37484b90dee 0x3047b8401b9056 0x1aac02b87d10aea) (w 0x23400882ab0446 0x8c415801b107a 0x5d200dc82b05ba 0x1924659895b057e)) (q (w 0x4414885530036 0x9f200dc08d00a6 0x44046801b0b16 0x15e015801b80a6) (w 0x15c10c81a501dd 0x1502046c01b0022 0x1ac52980a187a6 0x28c38d8c0100c6))) (q (q (w 0xb2414e81670352 0x93c04683410d56 0x17c3c6821901de 0x88c374801100ae) (w 0x7b414040638036 0xd04164829d00c6 0x3bc127808d068a 0x1b5c37486ab0432)) (q (w 0x4402b82910446 0xa144a840578036 0x5d43218437057e 0x19247a3853d12b6) (w 0x14c148855300ae 0xa402bc01b00be 0xd6c4918ba48053 0x18c50e802a80c7)))) (q (q (q (w 0xa43248f4712de 0x14c00d80570b16 0x8c37e401b8022 0x12e437b80298522) (w 0x92441540538036 0xbfc02bc0230036 0x3cd428c40638056 0x20ac10c82230dd2)) (q (w 0x37615d803c811b 0x20ac0d8807d011a 0x18c008821900ae 0xfc313869680af) (w 0x7e4176816f0c7e 0x20f40ff888110e2 0x1aac02b882b049e 0x8c11186d70dd2))) (q (q (w 0x2fc00c403f8036 0x85c3de405791c2 0x26fc4cb83870d46 0xf4c291851d09a2) (w 0x81c0bd80570fb2 0x1744174856f05ce 0x1bdc14880230692 0x4dc10c882b0972)) (q (w 0x14c591886310de 0x18e00d8011007e 0x15d45e3812f0771 0x15bc3f889ff0836) (w 0x18c15587d902f6 0x1aec011886f10c6 0x864415801b0972 0x1502031c03f1646))))) (q (q (q (q (w 0x3c64195806b019a 0x1c6c067818b05ae 0x15c1e98b230146 0x14c6f1803f026e) (w 0xa4414a82070022 0x86441580630036 0x1f340a487ca80af 0x2c8c031811500ae)) (q (w 0x20ac01f821900a6 0x18e00d888080af 0x4540b8801b0051 0x1bdc02b821900c6) (w 0x216a014c82b0972 0x2940a040578292 0x1ce443386a300c2 0x83410480a30e52))) (q (q (w 0x1bdc28782a3052a 0xa441e8884d0972 0x18c014803f0aa6 0x219a030c2191056) (w 0x18c030805780ae 0x18610c882b00a6 0x30e43da80270fa1 0x1840298063022a)) (q (w 0xfc41580290432 0xf1a013c4b90dee 0x15415689cd0516 0x15601580268053) (w 0xc0c060828b0079 0x1861f2887106d2 0x18e1fc84e901d9 0x186051872900c1)))) (q (q (q (w 0x4401380550432 0xaec031803c811b 0x15404680270432 0x2e443f408d8022) (w 0x236046821910e2 0x20ac15d80fb01b9 0x12e437b803f0022 0x9c02a808d0432)) (q (w 0x440118028804f 0x17c05d803c8053 0xa4031803f855a 0x88c02982190dd2) (w 0x1f5a02ac0270022 0x1eec21c81550182 0x864014805500c6 0x14c00882230dd2))) (q (q (w 0x15601580528053 0x53c10380f70f51 0x3042b787dd0376 0x1dfc0138023032a) (w 0x1ca411186e90972 0xf9400d80110146 0x864156805500a6 0x83c25b80ec811b)) (q (w 0xfe409340a5840e 0x6ec2b780c10e46 0x6c02a8b6d014a 0x8c10c82ad00a6) (w 0xa600880270052 0x81c07683f9007d 0xab404680290dea 0x86402984b90dee)))))) (q (q (q (q (q (w 0x21fc008802700aa 0x1ea41f38f928053 0x13a428e83b90aea 0x2ecc1bf8461040e) (w 0x20cc41380f50552 0xa400882190036 0x23a4047403f804e 0x4fc0d282ab0fb2)) (q (w 0x8642c5801b007e 0xa4013801119de 0x2f9a01fc01b0112 0x184430983611a3a) (w 0x6c5d98ea117b6 0xfc01380110052 0x3a842f38136807f 0x4401f835919de))) (q (q (w 0xa414880270036 0x9c00d802900ce 0x5543e840118022 0x4440b401b8f6a) (w 0x220467d8294804f 0xfe48388e68053 0x3fc0ef812f0a69 0xbac006877d09aa)) (q (w 0x1bdc05188f50d7e 0x14e3f7800d8972 0x15641580571101 0x139a02bc2350d31) (w 0x38c0134067885a 0xfa40688dbc8113 0x219c43d80270112 0x8443198152811b)))) (q (q (q (w 0x2e62ab80a587ba 0x3ac4198bb90659 0x234011883101aa 0x2ec03f80288177) (w 0x2ee04680230432 0x3361ce80df122d 0x2ee013808d0176 0x20c441488ad0f51)) (q (w 0x3e44f0818481ab 0x34406ec6c906d2 0x28c3948089109a 0x2ee43d80270176) (w 0x72c068835f0b75 0x13bc08581831336 0x13c1cf89c481d7 0x334014864b09e2))) (q (q (w 0x8c41580270432 0x13e05d8089011a 0x3360118de9106d 0x131414a83a71101) (w 0x2402189a7040e 0x38c42680c3019a 0x1f406880df01b2 0x28c394808d073a)) (q (w 0x28a2061c0bb07aa 0x1ea42888bd908c2 0x1d840118821104a 0xa6400440cd8972) (w 0x33143d740ef81b2 0x37c0778de90fc6 0x38c42680cd0432 0x28c39480270186))))) (q (q (q (q (w 0x21ec438804f0176 0x8601087d0809f 0x2be205dc3b712a1 0x388c67d8bd90d4e) (w 0x30e01187b50fd2 0x366a066c04f1645 0x18ea077c0d90532 0x3440718cbf065a)) (q (w 0x3d641888290af2 0x131404dc3930135 0xcdc6288acb06c2 0x27c207bc07d076e) (w 0x3dc2b78883040e 0x38c092804d03a2 0xe7403e80d101b2 0x3bc11187010046))) (q (q (w 0x30c07a40f9811a 0x9c25c877f0432 0xa601180288187 0x3bc2a980f90185) (w 0x12e43bf821901ea 0x21ec01380cd009e 0x2ec20c82328187 0x19240a683b7064a)) (q (w 0x540fe40bb8aa6 0x10c02682030126 0x56669839d01a2 0x21ec10d80290f51) (w 0x81c06c8a7d002a 0x2ec41e856f0aea 0x13c046802301de 0xa60618027019a)))) (q (q (q (w 0x1ab200ac4c50029 0x366a026c1e70aba 0x20a027c0d90d62 0x2a2c621879d0096) (w 0x1632049c4ef0216 0x1363d58f5f009a 0x8c41f883b009e 0x3ac40a856e8177)) (q (w 0x1c6405d804f0712 0x23401185091226 0x263a05dc0270052 0x32fc58140b38166) (w 0x30e4188829065a 0x2fdc32f82eb0dd5 0x2212061c0c3019b 0x8d406880c301e6))) (q (q (w 0x37c06c800901c6 0xa401382190046 0x267c05882568187 0xadc43840b18a12) (w 0x2c427e8a530306 0x1424011899f0cbe 0x2340148bf717c6 0x38c42689090166)) (q (w 0x267c38c80d517c6 0x8c2848bf70cbe 0x30c43d80270052 0x1b442b740b18432) (w 0x2ce141802317ee 0x7ac021888b0131 0x2e041228075040e 0xecc3f580090aea)))))))) (q (q (q (q (q (q (w 0x2cc416887310ba 0x364071884d0432 0x234011828301be 0x1c6401380bb0052) (w 0x163204cc0b10a12 0x13441d40bb8aba 0x7ca026c023107e 0x2f6403786ad0aba)) (q (w 0x1902061c8290f52 0x82c1e08b47051a 0x15541b08c6d0aee 0x1b741e98db11c7a) (w 0x2ec4c740d5844e 0x1e8c03786ad03e6 0x23406182eb01aa 0xb940118a07133e))) (q (q (w 0x244c38c804d0712 0xa405880990a12 0x1f41df402990f6 0x9c01d8028809b) (w 0x129c2b781388077 0x3bc62580230076 0x21ec04680270052 0xbc17b811c8077)) (q (w 0x1ffc01182830ade 0x266014808d026e 0x15dc3998bc10c89 0x312c3d4821b1642) (w 0x432058c509133e 0x267c07787a31afe 0x1bdc2e782eb0a12 0x3a2a05dcc4b0972)))) (q (q (q (w 0x129c06c8639077e 0x26405882ed0176 0xec25c86f70b9e 0x9c62587ff011a) (w 0x220201dc87b0052 0x11c020813b09fa 0x33406c87910496 0xb94068832d17c6)) (q (w 0xa40468bf70cbe 0x21ec01d8219004e 0x20ac7b88bf68053 0x2fdc17280b301aa) (w 0xa404682190422 0xac014c87b0076 0x1fc23081848077 0x2202023c3e518a2))) (q (q (w 0x3d43f485df1456 0x1bb449680470432 0x141c3948731113e 0x3bc06880a30a06) (w 0x440148817009e 0x74407b40478076 0x1bcc1dd407f81a2 0x74400a820306c2)) (q (w 0x15bc19482cb048e 0x141c01f86ed00fe 0x2402780470432 0x36407e855301de) (w 0x17c011839d01a2 0xa440b80df0076 0xf4c05b40158022 0x8c66583f10396))))) (q (q (q (q (w 0x11e0148509133e 0x3a0a03fc0110ad5 0x23643f87d1057a 0x1bdc023882b00fe) (w 0x86410880230972 0xfa023c0150076 0x2bac37b80d1011a 0xbc06c80090972)) (q (w 0x5410c8211008e 0x4440b802301be 0x9ca00ac03b0052 0x34400d403f80d6) (w 0xa440b80150432 0x8d400440158022 0xe743ff804c808f 0x314452b88c2809b))) (q (q (w 0x239c0468cef00be 0x1bdc10c821101a2 0x37c02b80230972 0x205c00a803b009a) (w 0x1cb204cc0110052 0x2b2c25083931c32 0x232058cc51076e 0x2c4046c4b90dee)) (q (w 0x1fc10c821111ce 0x15c01d804d0132 0x5402f802301be 0x560088029102e) (w 0x3bc026c0d10d3d 0x23441540999896 0x1fc10c80810046 0x5401d8099140e)))) (q (q (q (w 0x4401488170046 0xb441c8401590f6 0x34446c403b81a2 0x8c01dc03b0103) (w 0x2b3a046c011102e 0x6042dc4099899a 0x2b2c04a40b188b2 0x19043218395091a)) (q (w 0x2b2c1018036812b 0x10c04a86111e8e 0x3640048075048a 0x37c068828302ae) (w 0x91407e80b0806f 0xa0c06885648087 0x23400888170046 0x86204ac029002a))) (q (q (w 0x23436e801b8036 0x5604a8029002a 0x205a014c0230139 0x542c58011021a) (w 0x2761bd89ae812b 0xbb4059c5ff0cdd 0x20e4436886f0f9a 0x1f3205dc023104e)) (q (w 0x20e4436886f15a2 0x1bdc39c89a9104e 0x843f440c38046 0x37c03b40219056) (w 0xd743f4407790fe 0x1dc43340cd8f6a 0x9a06ac02700ef 0xd9a075c0d50326)))))) (q (q (q (q (w 0x3ce01188390382 0x189421082bd179d 0x3d45a8862481eb 0x2ec0e283b91252) (w 0x3cc06880e31b66 0x37c40a80570ade 0x19a05dc023004e 0x2be42a685610a2a)) (q (w 0x1bdc39c83ab052a 0x1d2c037820f07be 0x202c409881d0f4e 0x19e0088023101a) (w 0xf7c06888ff0a99 0x19c01188430f56 0x5cc3d040f3894a 0x36cc34283df1bee))) (q (q (w 0x19c06880e3109a 0x205443f80f3094a 0x21ba033c0eb0176 0x209c41c87b10c62) (w 0x8c05d881500ce 0x38c043406781d6 0x34d40068762810f 0x1f2c00687be8177)) (q (w 0x2ec28e83d30bb2 0x21c25c801501a2 0x9c06f80570432 0x14c430400d80ce) (w 0x15c10c8087001a 0x219c033802701be 0xf7c2ec87a0801b 0x21346d9868507a6)))) (w 0x54068887f01c6 0x12e410c800d004e 0x1b 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,121510666362994),(5,8080651302515938771098),(6,9150593969138768289824),(7,6125540257300004097690147737665578),(8,1523767),(10,1966266),(12,8486322025807008301102),(13,102264783110177),(15,127008760971399),(16,11806753962476912451649),(17,1581242),(18,1581239),(19,1523894),(20,837753103238774817),(21,1835041),(23,2072690),(24,9298244504365405536280),(25,136901748514995),(26,74961924054142260064706606),(27,1121520014555488370),(29,123158188711969),(30,85771571175457),(31,1035907088729907287),(33,8301687931539043344471),(35,86321461862534),(38,824244503379976225),(39,14698340497),(42,76171514123196521144393760),(43,100615851221126),(44,846820508001899187455694397504),(45,76473745654668521614262319),(46,5111721881941108215357835066400800),(47,1761313),(48,74962293182702150551453729),(49,132506251829294),(50,11806461178467179749408),(54,522480784801194034),(57,132503030833198),(59,136354878718135),(61,7140032177227444083076540836536352),(62,9731956782),(63,1523865),(64,1008911881929359393),(65,648596970684858415),(66,8523359635189950996526),(67,614085967375065221867587977248),(68,1761466),(69,3579078213603563003929),(70,15033909281),(71,1121528813870399702),(72,139103321595990),(73,9224385467177994682415),(74,1121523313291452462),(76,15101263965),(77,8006823787225169404046),(78,623996742093014333768588156974),(79,1396151622304055321),(80,12323460989013406130190),(81,428),(82,4169423581151026864160),(83,1835201),(84,37783396492998535730126880),(88,1013373144184578074),(89,37222724694004381238025898663681982489),(90,950359589014364275),(91,13577920662914648899632),(92,8522904722142382120992),(93,41210611668872620877830849950999076896),(94,626473222206677296257060765728),(95,1130536011581227179),(96,132506251927705),(97,8356976753445953985663830949232672),(98,139103322169489),(99,554663030919910800977254080536),(101,9150666050926625734753),(102,702640711069556783),(106,136354878718138),(107,76171514199764864320495662),(110,846825948758500391322938925143),(114,4464404825654161514513),(116,67706930267882242980970543),(118,132506252345520),(119,12282208302),(120,9335047880387297435681),(128,11806208971389616201745),(131,8539508527291192037313336746631223),(135,16779010195),(136,6899906541816393212043),(137,1126006022265479214),(140,8892339555408120496161),(144,120409073803311),(145,8080637777418975797363),(147,9297843639466133561377),(152,614085967374930066595136536608),(154,995380737518297175),(155,250),(158,9187564036076602826866),(161,76171182081803194775109664),(163,1261710),(168,80273946492974),(169,297139765346468063435406311456),(172,106394327545096192712704032),(181,792357792782234157216927440928),(187,74962256289190363632361504),(194,12618608894186114187351),(195,819747502366441519),(196,1035920284480225327),(198,9298244480726576709679),(201,127005874872366),(205,63145348291008883589319002928257589277),(206,1135028616763613340),(207,76171182081803192359845920),(211,871585958027008451779867836448),(217,846827157241300861127171514455),(219,102815813951534),(220,931005868699490840600908587036),(222,94569476735023),(225,3758546994),(227,14429937710),(228,8892366574258851520558),(229,15101296848),(230,100616656707630),(231,1126020317460381850),(232,1117016417008984216),(234,1532018),(235,1035946675981140168),(236,2072763),(237,13577312604388260847633),(238,1035947768780882007),(240,120956816359563),(241,28724166703),(242,132506252443860),(247,986403780672577675),(248,1360113478899417102),(249,1360113478899384334),(250,137451571470490),(251,106114751766574),(253,871585958248666644077842006032),(256,9298172442927037055132),(257,1135030815786868892),(265,1121523315976618153),(268,1523776),(270,8855301943827363069999),(271,136903627784393),(272,15101239504),(273,432),(274,1013428676367556761),(276,106114751537198),(278,9150598488137800417432),(279,74962256266689966742110352),(282,10537279627),(285,10335903790),(286,103915459821614),(287,12986944724889504055321),(288,7121289991998250762394),(289,8486322008206633984042),(290,10335953035),(296,5111781304272878963901548773171247),(298,76171182108771461058199608),(300,792727003308638254),(301,10335952942),(302,8080637769174517440559),(303,75565944363673600654393459),(304,1794235),(305,1121516168143847539),(307,14698373267),(308,102816350888050),(309,12550611086),(310,819754100241612915),(311,69520097640894296629338159),(312,75565944093426283038040096),(314,623997345928685318376594309274),(317,75565944363699989470396531),(321,136904298438801),(327,136349642858551),(331,1396146674501828646),(333,170428060852262),(334,170427993702438),(343,6936786505969716887691),(344,819739804778512417),(345,1121528263711842448),(348,292766964819165209),(349,136905372737693),(352,9150566931048664883227),(353,68009973429065839444885551),(354,75565981279714385390551155),(358,127005002620974),(359,8264825971336050040848),(360,12282208401),(362,544998782669348889),(386,136901748514951),(390,6899897521421925163148),(391,132506252402845),(394,1080970024716468271),(395,1080987620124197008),(398,8560329705972183662639),(399,75564763627937694697283630),(400,9334894772294222168111),(401,8523413684433464639535),(403,871582331249567652529100824664),(406,9150422813657874776121),(407,58337570675911231357968430),(408,8080520683831348519046),(410,792357796324418850233786949664),(411,1139534962821079154),(412,9187564044321865908271),(413,102816149495854),(415,100617126461486),(419,1035928531555909679),(421,1441187618913386528),(424,1085468126852767790),(428,76171514199764864320585775),(433,1040424982209970222),(441,9224214307851964858415),(442,8597218666330316947502),(443,1126002723260555310),(445,132502762119214),(448,1585329197751697440),(451,14429692049),(452,8855085709465080946720),(454,8486322022506594091054),(455,1121528813870301299),(456,1008911880117485601),(458,128103306305670),(462,123705394077742),(464,562985690770702365),(466,1135030266030686301),(468,1085494516071153710),(471,6936818029516498550830),(472,1116992769656299574),(474,8892371074009248358446),(476,53332488683552),(482,76170222544830296958304288),(485,139101174456366),(487,1040437628204556334),(491,12953296942),(497,12953395246),(498,704545),(500,62128917250080),(504,9335047902377999753249),(519,1116998272919207993),(529,16846184635),(533,72543814282076662012780625),(541,792357796324581029851909455904),(542,842268247806033966),(543,869297544567799922),(548,10268786822),(551,1540287703315832914),(552,188022394642514),(553,188022394642502),(558,8265006121920630620221),(577,767592345856524664549379858479),(583,132502560841774),(589,864776900563828769),(590,11806479192865420607517),(600,12765664863547799822362),(604,413),(605,911199133143534068419785785398),(608,9597673518),(625,13577668391508072071215),(628,132503030603822),(633,309521584070549411513952895005),(639,8707800057076181770287),(641,420),(644,424),(654,53332220182560),(655,123709487816849),(657,53332488618016),(666,1585320401323098144),(689,16845856882),(695,1135012671697158205),(698,35738154827808),(702,26391433527334),(714,563003285641101341),(718,842266599142613106),(719,9150666051479267508390),(727,76170370280882236046180384),(730,8855504620655008465011),(732,517964540790104090),(744,35737886392352),(751,8043483061248158343201),(763,1126034061355532402),(765,1017928977057464434),(770,12953485457),(775,1035945571703783440),(780,8043483056850581782560),(785,508942496047562769),(786,35738154893344),(798,131956428898385),(810,1135045109437907059),(814,6490965339399272257797387993866272),(815,508942495779250208),(816,1711436585662906428),(817,1711436585126035516),(818,1126020317459988618),(829,4612122903327518466074),(835,563003285842821152),(838,9150404799259365212192),(846,16174817326),(847,702645114417717281),(850,3449143),(853,3547451),(858,139104395993304),(859,623996741465770981068261556284),(862,842267148361449518),(867,123709756252274),(868,103372308143979643743690822),(872,139104932864145),(873,66195809909379998344691827),(875,3547439),(877,8301998709602629304454),(878,16711950489),(882,9334894775044209459368),(884,3547447),(887,105557143191584),(893,74960116079530312219459616),(896,3547457),(898,3099395317538511470598),(906,9334894774494520754291),(908,3481935),(909,3514703),(910,103908211359776),(915,9298275989428407640121),(916,3514711),(917,56630687907854),(920,3514715),(922,1396172513092231215),(928,12953428113),(931,7084094707692833464345),(935,9799065646),(939,105563317993505),(949,5756032738067560767504),(955,136903694753961),(961,123709554925713),(974,1126020867820175514),(1002,9261387053816064991401),(1034,2072795),(1041,9187577558973267255464),(1077,136901748514982),(1082,132506252435609),(1098,36574286205931623916429337),(1100,9150621011629736509529),(1112,1657386792259428400),(1132,1008911879848984609),(1133,1139543211641364653),(1134,931005870987166365753912754266),(1143,136905372737755),(1146,3514721),(1149,16174817449),(1152,16980517057),(1159,139103322218696),(1161,3481903),(1177,9150593972441799458873),(1182,12618694466434170249307),(1184,12550627462),(1187,120406322323590),(1188,106115557187752),(1189,56826413423925238221193362),(1195,292764765259038737),(1215,16711917781),(1216,120960977551547),(1224,138548934615101),(1229,15101296841),(1230,12987016787981905428497),(1234,11806208971939372072977),(1236,871585959134110364018242494496),(1237,1135039612819210412),(1242,14429536390),(1243,1761418),(1249,136352327213111),(1250,1499274),(1264,8486466127797655748697),(1270,76473782579687363580633203),(1273,96718677764131256539545629),(1274,1103481976277581939),(1283,1080969473349263407),(1285,83567246254135),(1306,136355885326525),(1313,792356585258722879859044245536),(1314,9224241334398806737050),(1318,76473782579684614801662067),(1319,139103322177693),(1337,9187514500331542864072),(1342,100615112966190),(1349,14698127502),(1350,1085494518957400233),(1353,15101264080),(1368,9187514500331140153544),(1374,1080943082922696719),(1376,106115557130408),(1378,76171514195260711850270835),(1383,15101296856),(1390,1135041810500395123),(1396,15101264077),(1397,123705394077835),(1399,3210111812980367835146),(1408,12322888965331752198158),(1414,1121528812863643852),(1415,134705007009907),(1425,1794162),(1426,132506252443793),(1427,8043645190834743615543),(1437,132504104689837),(1438,16980385979),(1450,132503232192657),(1459,188022394642439),(1470,75564763627946491797192819),(1483,1135044010798555251),(1491,1135041810835865715),(1498,136905372664009),(1504,1777863),(1505,75566202636138018593980530),(1531,508942496047685664),(1537,10268852362),(1558,100067437764751),(1559,1135044010865754227),(1564,96718677547955175890878481),(1569,14698127495),(1573,1499200),(1576,139103322177681),(1578,67705158993093764248363040),(1581,9298194926832661831741),(1586,103916399558813),(1592,1126002723327918234),(1595,123709823844560),(1598,132504104607790),(1602,123707608768654),(1611,67707852753721205614714937),(1616,12013617286),(1637,139103321661585),(1639,1040455773099180175),(1641,9597706286),(1644,864770300876300352),(1648,8486511180284925698087),(1650,1121528813870399654),(1655,1859699),(1659,1013394588352782470),(1661,105562780868657),(1665,120409074057386),(1675,1040455773099180166),(1677,1035945574924869696),(1687,102815948431406),(1702,1135026963334570077),(1704,842273747646120104),(1710,6936818044912748806298),(1711,53199082445646305766228104),(1712,12953542837),(1729,5608458778880814489624),(1741,12282118282),(1747,138548934844507),(1752,131955691233424),(1753,1117015867252736089),(1766,1080963972637270070),(1777,1135044011469701289),(1780,1540294301392265303),(1788,702640713217220636),(1790,1135033558256771143),(1814,103371422700298190545748056),(1821,12618117945200271351833),(1847,9150620988537844391975),(1861,15100756110),(1934,1135044011469643825),(1940,1121528813870096557),(1943,132504104697902),(1951,6715299469142836846608),(1967,864770297587687439),(1979,79169199677487),(1996,136905372663977)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2526287 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x219a029c0d10175 0x3644a3400d801a 0x864665802080cf 0x175205dc4b90dee) (w 0x15bc1e18575040e 0x88401180bb0a16 0x2c94027821905a2 0x4400a83f9102e)) (q (w 0x2440cd40bb801a 0x218416087ef0962 0x1cc416880bb1062 0x88c05187890d56) (w 0x205c02784cd0972 0x3400a8b250022 0x24025800a8123 0x72c0f28acf1886))) (q (q (w 0x13bc08580d91516 0x9c010800b802a 0x3400a88750432 0x12e43f84b90dee) (w 0x86406886f70041 0x21fc01380ef0972 0x1ea419689a48043 0x12e437b816a8177)) (q (w 0xc461c87a081d7 0x12e437b80eb057a 0x20dc71d87c68063 0x79422181e081d7) (w 0xc427e80f3949e 0x213400480eb0176 0x8c060830f01b2 0x1bdc0108091002a)))) (q (q (q (w 0x37c05187290972 0x36006804b004e 0x334025c0d10175 0x1bdc006821901eb) (w 0x9c01080910972 0x3bc40b400d90fe 0x8c08c40218022 0x132048c021002a)) (q (w 0x8410c809100c6 0x440068817002a 0x8c00580808123 0x3de008881705a2) (w 0x4440b82d10101 0x30407540818046 0x78c39480f70102 0xf9400a80231086))) (q (q (w 0x11a040c00d0122 0x34446c804781be 0x3440b80d90046 0xda44f040eb8022) (w 0x2bba07cc6c9030a 0x198412984d909ae 0x17fc17688dd00da 0x3ca036c6c90046)) (q (w 0x54060802307e2 0x1dfc3c4806c81e7 0x8c0f184b90e52 0xa401c80f3024e) (w 0x17c06f80570012 0x30404080d907ca 0x205c075800b002a 0x2e0488011001a))))) (q (q (q (q (w 0x1f5c0aa80470f75 0x20407580c10016 0x3440b801501b2 0xac006400b8022) (w 0x8b403382028053 0x17c59283f901e2 0x126c00a8011102e 0x2c006802300fe)) (q (w 0x21d424d400b8052 0x4406f8816801b 0x1f3a005c00b0053 0x1f3a01cc7a11602) (w 0x183a023c7cb1bd2 0x8fc01c4057859e 0x8d402b806f07be 0x1c6425c87390012))) (q (q (w 0x364433884d0a12 0x344071838f01c6 0x2c00a82bb011a 0x9c06f8021004e) (w 0x123c27480be8043 0x8fc30c803987a6 0x14a400a80c708da 0x17202bc4b90e72)) (q (w 0x15c40a83c50072 0x21342948015026e 0x9c294808d01c6 0xe6433807f0042) (w 0x15e00588ef0029 0x1ad432a405d8072 0x1ca402e818508c2 0x213400a81370146)))) (q (q (q (w 0x2c04a80390112 0xd1c143826e8073 0x17600a8f990c86 0x102c21480710e09) (w 0x2d9c438844f0e56 0xeb41ec82c5072e 0x1ca41dc851d099a 0x219c230884d0146)) (q (w 0x219a033c64b00ba 0x118444087e90b2a 0x9c044806700ba 0x19e00580210072) (w 0x174036c46103b9 0x19c02ec0e3109a 0x15c013800b0072 0x9c005803900ba))) (q (q (w 0x177c02180088073 0x36401482190d3e 0xf9404686dd11de 0x5400580270072) (w 0xe3c00a40218042 0x2e00580210112 0x2c01740219646 0x2ec01780308053)) (q (w 0x3bc168821910fe 0x35425c86f70182 0xe6013800b002a 0x36453e81cd0139) (w 0x15bc2ba8207067e 0x86400a8023005e 0x10e00580270072 0x243c03a8b550135)))))) (q (q (q (q (q (w 0x2c941fc8c510012 0x2c19b801501be 0x12e437b80f480af 0x67406884a080bb) (w 0x364549822100ae 0x17459283f90002 0x8401c82190086 0x2c01380d50aa6)) (q (w 0xea400a4001802a 0x6013800b0002 0xb4406884b90185 0x9c0058021005e) (w 0xee402980868073 0xbc01c83a510ce 0x86401080270016 0x12c018887e8073))) (q (q (w 0x3bc16884b90dee 0xe4013802f0182 0xc610c800b002a 0x15d41fc820701d9) (w 0xc42b7800100ba 0x9c01780230432 0x600580150072 0x3441c8403181ee)) (q (w 0x440b80230062 0x13c00640318022 0x5401180310d8e 0x2c0088001102e) (w 0x8e0158000801b 0x8c06082d10035 0x540088001102e 0xfe4068822c8037)))) (q (q (q (w 0x80c008881700be 0x34000801b0052 0x86402680150046 0x4400088170036) (w 0x2c01780548003 0x8410c8001011a 0xdec1a88164801b 0x6e06c8a7c8023)) (q (w 0x54591813d0022 0x4600080270016 0x86441580370199 0xaec0058011004e) (w 0x600a8001001a 0x2d4332400b83b2 0x194c63882e3063e 0x196c0ed400d8002))) (q (q (w 0x33ec3da8575133a 0x20f425c87610e72 0x5608f80008023 0x2010c11b0001) (w 0xb6400040238212 0xa608b8000804f 0x2017c3090001 0xb7c000403185c2)) (q (w 0xe63268000806f 0x2021c2e30001 0x194c000404b85b6 0x13e2b18000809b) (w 0x2029cd2f0001 0xc1c0004055836e 0x176134800080af 0x2033c1b50001))))) (q (q (q (q (w 0x250400040718622 0x2060ea800080ff 0x2043cb3b0001 0x16740004089990a) (w 0x2460f78000811b 0x204ac9490001 0xc84000409b8da6 0x2d60fa8000813b)) (q (w 0x205dcd5d0001 0x291400040bf9296 0x31e19780008187 0x2066cd510001) (w 0x44400040d58676 0x3b621e800081d7 0x2077cc650001 0xdcc00040f18246))) (q (q (w 0x3d6130800081e7 0x207bc7d50001 0x99c00040fb86ee 0x40e4c0800081ff) (w 0x2082c26b0001 0x44c00041098242 0x4362da80008217 0x2088c86b0001)) (q (w 0x2df400040338066 0x4562fd80008227 0x208bc7150001 0x10fc0004119967a) (w 0x47646d80008237 0x208fcd610001 0xcc400041219a06 0x49635e80008247)))) (q (q (q (w 0x2093c2410001 0xebc00041298392 0x4b60e380008257 0x201ac0350001) (w 0xf2c0004085810a 0x4ce1828000825f 0x209cc4230001 0xc34000413b8dca)) (q (w 0x206431187a68003 0x19ec3f5413d901a 0x4fe41f8869110e 0x207a0a0c45d10dd) (w 0x5166e688110d0e 0x4a609483751355 0x31f46f180951e5d 0x5261238036812b))) (q (q (w 0x216c43f80a91101 0x2c03d85bd0153 0x4b425c8739109a 0x52e01580f510ce) (w 0x21fc41e89c30179 0x51c087874e817b 0x52c027810f802a 0x346c38e8036829b)) (q (w 0x103c0e18453048e 0x1ca442680cf1b66 0x21320a7c12d0146 0x4b440b804f017a) (w 0x2f6433812f0296 0x21fc23580650b5d 0x13c0a7812b05ca 0x1ec34e86f70296))))))) (q (q (q (q (q (q (w 0x2f425c8739109a 0xee2095c14d025a 0x1fc1d280cf1b66 0x2f440b812b0046) (w 0xac433812d029a 0x840148a7c817b 0x1de03b80bc8257 0xe3205ec46d03b9)) (q (w 0x11c064812502a2 0x28c394884d017a 0x49604080f5025a 0x2040a5c0bd008d) (w 0x28c0928729019e 0x49607a812d109a 0x53639480cf0295 0x219a0a7c0cf0f95))) (q (q (w 0xf8c0b24125824a 0x15602a89c482a3 0x81c02582e50ddd 0x6c01280d50066) (w 0x4ac03b812500aa 0x494012803b024a 0x14c08f81508037 0x15602b80be8077)) (q (w 0x52203bc9010129 0x30c0b2409585ca 0xffc1eb82028187 0x2a4c574812f073a) (w 0x114206acacf026a 0x216c20380d508c2 0x4b40518729109a 0x130422480f881ab)))) (q (q (q (w 0x4b411d814710fe 0x4b40518729109a 0x16e209ac0f5024b 0x6c09a80fd0132) (w 0x4b407a885b109a 0x118408388168133 0x6c28180d50132 0x26609680f5109a)) (q (w 0x31f441e8c030d19 0xa40138129040e 0x49400581370042 0x39a013c0f50132) (w 0x26609681470982 0x356064874f028d 0x2bc4cd8a350bed 0x2d404c822f00ba))) (q (q (w 0x1761ce804f025a 0x1fa013c0270101 0x4c36d40b5819e 0x1f43a082291abe) (w 0x4b40978203045e 0x70c1238bc28027 0x16602c8842824b 0x3e402e869d00c2)) (q (w 0x1ca406a82b101fe 0x213400d887f0146 0x2d402ec027025a 0x4c207812480c3) (w 0x13c2a980230036 0x28c394881701ba 0x17400a80210052 0x4e096884d00c2))))) (q (q (q (q (w 0x1a74031869f00b1 0x6c05187290026 0x174011812d109a 0x43a009c061004e) (w 0xae46c14027809a 0xf8c01d80c280b3 0x2540e1405d823e 0x20f402382ab0572)) (q (w 0x28c394884d102e 0x35402e812d004e 0x264063801880bb 0x661f18e8b0076) (w 0x216c15c8de918b5 0x1ca40448047102e 0x4b442680d50146 0x6441e887b007e))) (q (q (w 0x3541ce805d0072 0x6c096884d004e 0x20f450581c28033 0x6600c80808077) (w 0x205c41e89910571 0x28c394884d008e 0x35409b8039025a 0x6404082bb00ee)) (q (w 0x66009801b004e 0xfe02b81f706a9 0x11e08f83e302ca 0x6a02bcda70b71) (w 0x2c9c24e405d8232 0x1c0402b88630fc6 0x2d402e80618446 0x3f44268817107a)))) (q (q (q (w 0x6400a80470046 0x2a4a00cc081025a 0x774230805d8142 0x454051871b109a) (w 0xac405680af00d6 0x6c09680d5028e 0x18e2a980270032 0x16e4266893d159d)) (q (w 0x213405a883d0bbe 0x1de01180fd025a 0x2d45e182470075 0xa40238077009e) (w 0x6440b801b00c6 0x154c01380a30e52 0x2132009c12d0026 0x4a00cc85b00ae))) (q (q (w 0x4c095823b138a 0x20fc03288848027 0x42c0b2401b9032 0x1e9c10d84f2804f) (w 0xee406881f1022 0x13c1e7811b004d 0x2ac12c40278026 0x59479480730176)) (q (w 0x20467780d701ee 0x11e00981370016 0x14c01ac0350101 0xfc04240638026) (w 0x4c0318027007f 0x3bc05d4027825a 0x1ada039c15f00cb 0x23d403d886f08ba)))))) (q (q (q (q (q (w 0x45c426800d0146 0x1de096808500e6 0x1bdc41e86fb0035 0xa5c01d401b8972) (w 0x21ec064840f10fe 0xb9402580bf048e 0x1a942cf81670036 0xe74677800d0a06)) (q (w 0x1cc3f4815f00ee 0x4b40428117004e 0x126a00dc01300c6 0x8ec004803b8192) (w 0x214039801b04b6 0x18c1668027025a 0x3ec004401b8026 0xb3400d804f011a))) (q (q (w 0xd200dc01300c6 0x6e009801b02c6 0x84009805306c5 0x6c01a80278052) (w 0x4b401f401b8026 0x1f407640358026 0x34032819e807f 0x190c5878c76809f)) (q (w 0x2c9a031cdb1091a 0x2b74321829b127a 0x334c00480c900c6 0x34172823d027a) (w 0x1ca46778d1702ce 0x13c28186a50146 0xfc00d800b059a 0x57c0298027006a)))) (q (q (q (w 0x4c096808502c6 0x13e14e880c8037 0x264409e80590ae9 0x91c43d80c9009e) (w 0x19400d804b017e 0x345c28181670d4a 0xb340af800b19de 0xd40b18053004e)) (q (w 0x4c0968085007e 0x24038803a8037 0xfc00d823b0176 0x14c01382cd006a) (w 0x4b4009808502c6 0x3243e8401b8102 0x220442d85ff112a 0x45c426800d102e))) (q (q (w 0x4b4042805310fe 0x9c02383b50012 0x2140b1815f06f6 0x20400d812d0026) (w 0x3604080130326 0x7c2009cba70c81 0x1f6200dc5091226 0x9e431888d1c76)) (q (w 0x2b1201ac17d0221 0x34088818902c2 0x6240b08c2e8077 0x97201fc1110672) (w 0x5c041404780ce 0xe247af404f828e 0xdc0d482e50036 0x14e503826d0226))))) (q (q (q (q (w 0x164c1ca821d012d 0x9d422b83bd0c8a 0x1f4a02cc0910f3a 0x51429182ab07ba) (w 0x50c1d28867066a 0x19c022805900c7 0x88c380811300a2 0x1340314045800e)) (q (w 0x26d403a8105008a 0x2c00682230e02 0x11642680e1070e 0x16668b8213030d) (w 0x1142258cef001a 0x18e0b181bc808b 0x196079811304da 0x33bc022801d003d))) (q (q (w 0x2af40a98f5e803b 0x18f4503801b01d2 0x44c0d480d30037 0x7e00385570c56) (w 0x190c0d489f50095 0x18ac0698bc10036 0xc8c0a1838905ca 0x26dc003801f009a)) (q (w 0x7400685570016 0x3ca00dc0e119de 0x51a00fc00d1942 0x33bc02c40458092) (w 0x14a039c00d0036 0x1f4a029c11300c6 0xaac06788671162 0xc742e885770976)))) (q (q (q (w 0x14c02681430426 0x1d840398003000a 0x281c677801b0972 0x6e005800d003a) (w 0x118464b83e9064d 0x98c069821f03ae 0x23d41c3833501b6 0x7611187010146)) (q (w 0x6cc0d3842b02b1 0x219c42688f50e52 0x7412280090192 0x2c09b804d0286) (w 0x76006801b0146 0x74029c079028d 0x18e0d48242803b 0x44c02180071941))) (q (q (w 0x281c00d82430352 0x190a021c00d003a 0x2fc4fa81611046 0x12c650800700e7) (w 0x90c1c481a905ca 0x2c021804d0286 0x3400e8a070036 0x281c03181128087)) (q (w 0xb94039804a80c7 0x50c12183890352 0x10c0028063009a 0x3400d801d140e) (w 0xe040a0401b8016 0x28c09f88f517ee 0x5401183a50286 0x3400d801d81fa)))))))) (q (q (q (q (q (q (q (w 0x4441c401b8016 0x332008c83f108a 0xb94018803700ce 0x91450380110696) (w 0x7ca008c2230e02 0x281c31e81fb00de 0x4e468b8167048a 0xd40048011009a)) (q (w 0x88c36b80a311ea 0x3400d800b01c6 0xec00d80d901be 0x6c06f800b0036) (w 0x46006800b003a 0x1f643e989f30f7d 0x207a00dc3350556 0x4200ec01b0cba))) (q (q (w 0x29449940118056 0x20f40bb85570cbe 0xc6008800d10f6 0x2e406540359896) (w 0xc4008800d10ce 0xc406f887b006a 0x11400440118056 0xd602680318226)) (q (w 0xde006805b06b1 0xee42c808b0f9d 0xec0b78a0b0535 0x20f411186e9102e) (w 0x1f34670809e8077 0x88c374803b1026 0x33bc01b80d3107a 0xee01a8011001a)))) (q (q (q (w 0xe8433185a109fd 0x148c1e98df905fa 0x10e25c8789074a 0x1c42ba8f1d02c9) (w 0x10c00080bf05ca 0x22040a380490082 0x91441e81370072 0x1167bb82428087)) (q (w 0x10c3d083df034d 0xe405188f5017a 0x20f402281a90226 0x914677808f109a) (w 0xd401d800910ce 0x42401ac011001a 0x1ca40a5403b801a 0xdc43380438146))) (q (q (w 0x36c426803b19de 0xd600880350192 0xee41d887351131 0x204a01dc2230dd2) (w 0x1ba4191803b0906 0x13340698223081e 0x73c0818cef08b6 0x44c004805104f6)) (q (w 0x345a01dc00d009a 0x3152022c039031a 0x20e44998009048a 0xec01880390152) (w 0xd400885bd001a 0x33bc022801e8063 0xc400880db000e 0x424021401f801a))))) (q (q (q (q (w 0x32406d884d003e 0x1f3200fc00d0062 0x7c436881305aa 0xc406480db109a) (w 0x36cc128401f806a 0x28a018c0cf109a 0x4401b8035829a 0x384426804d19de)) (q (w 0x34001800500ca 0x1340708031003e 0xc00680650072 0x16433801f000a) (w 0x7e02682711099 0x21b443780b30f99 0xcc6d9801f1072 0x144172812101a2))) (q (q (w 0x38c12f827b0246 0x2c06f8109009a 0x1200fc005001a 0x23c01f403181c6) (w 0x2c677800d0077 0xfe0188011000a 0x2471682451351 0x1ca406880d91b66)) (q (w 0xc401f80a311ea 0x37c002801f0016 0x328404e4005800a 0x36cc083401f801a) (w 0x205c067884d0a06 0x1fc00a803701c2 0xc66778011000a 0x219a01bc0e100fd)))) (q (q (q (w 0xc401b884d006a 0xc6002801500fe 0xc201ac9910c49 0x11b40a7403781c6) (w 0x219c29a884d0b72 0x25a01fc0a311ea 0x186403c802d0472 0x213409883d30a56)) (q (w 0x6f409d89ed00d2 0x353408e80390266 0x1fc01f84cd10ce 0x440068031006e) (w 0x54011802101fa 0x3c412f4005800a 0x44a008c04d0212 0xac002402d8092))) (q (q (w 0x47c5608126800b 0x940b180548057 0x1ddc0d180128063 0x47c024802b06ae) (w 0x29c0024013828e 0x26c0238008800b 0xb4032402b801a 0x946168356805b)) (q (w 0x11840834037828e 0x10e67b8004807f 0x138a022c4850c89 0x1d8421d801b19b2) (w 0x88c25c88170e02 0x340228577140e 0x1dac3de401b800a 0x2c32022c9570c4a)))))) (q (q (q (q (q (w 0x2ed455881d707da 0x121400d818d19ca 0x10c0068cef000a 0x11441e401b8016) (w 0x10c00d8047881e 0x1eda00dc00b001a 0xaac4ab865f0a3e 0x6c40b830f107a)) (q (w 0x6e00680050fa2 0x39a00ec01d1079 0x25fc567401b8036 0x3740ee84610402) (w 0x1ca4101836f0646 0x1e0a028c84d0146 0x14440b8283007e 0x4240038cef003e))) (q (q (w 0x1406d884d0a06 0x1c027803f801a 0x1f22003c00d0036 0x6e42987ad01ca) (w 0x12a02ac1190009 0x59c2be81a90066 0x20f41c482e50222 0x34677803b140e)) (q (w 0xabc0d480ea8067 0xe8417d87e9001e 0x3e13c82e50522 0x2204007855701b9) (w 0x174400d82e50246 0x2bac503883d0712 0x88c36b80a30e52 0xaf43dd400f81c6)))) (q (q (q (w 0x1141d0820f0f42 0xee25c877f0372 0x22407780490095 0x2bac14f80270076) (w 0x3d468b80a30e52 0x9e575801b151a 0x1f644468dfd0e8d 0x6c02680930076)) (q (w 0xee01d872680b7 0x6c013805b01b9 0x28c394800f107a 0x2457580550066) (w 0x1400380e319de 0x1e00380d9001a 0x2611187010039 0x32007c01b1069))) (q (q (w 0x1c0298003009e 0x32406780428007 0xc36e8004800f 0x2fc00089908037) (w 0x1c0441e8a4305ca 0x20c02480410446 0x324067802d0072 0x1c00680d1028e)) (q (w 0x2182000c01b0006 0xe40887cb05aa 0x48401789b500a1 0x328400f81bd0096) (w 0x940068aeb0e82 0x33bc0028e8b002e 0xa6c12a8e6e8037 0xc8c14782230dd2))))) (q (q (q (q (w 0x205c18b84611782 0x80c47d802519de 0x47c1a98165005e 0x20c00980490062) (w 0xb40268039002e 0x340128e8b01b6 0x6c161801b000a 0x1c009c005001a)) (q (w 0x118411281648037 0x333c02481dd0062 0x2134677811f0106 0x34c01b802b0036) (w 0x3a2c00b80130192 0xac2009c005001a 0x40a38017007e 0x2bac4e28013000e))) (q (q (w 0x43ab8007800a 0x16402e401b8026 0x44677806b092e 0x3440f1871b00be) (w 0x51c00b80050036 0x7600680130002 0xffc1c28323016d 0x12e43b08cef140e)) (q (w 0x30401e401f87a6 0x11845498ae9003e 0x205c41e801d020e 0x44281801b01a2) (w 0xf9402f8005001a 0x4c0008147002e 0x8c0044001800e 0xf9402b85de800f)))) (q (q (q (w 0x213403088168013 0x1c592835914e6 0x33bc07e883d0012 0x366c01180150406) (w 0x84002800d0da2 0x1f42003c0010052 0x11479f88170202 0x88c380883d0016)) (q (w 0x8c003849b001a 0x38c00c40078002 0x154011801501fa 0x2932003c001000e) (w 0x16e42668b25021a 0x74401c884d0006 0x2c06f807e8017 0x5407e80c518a2))) (q (q (w 0x2e00280070002 0x103c41e80090069 0x366c00a802301fa 0x401480210016) (w 0x126c0234009800e 0x38c01d800e8017 0x2c24d883d008a 0x1c00480550046)) (q (w 0x2003c001001a 0x2132003c007016a 0x80c159831700da 0x23ec04381648013) (w 0x3e08f86048017 0x340048b970629 0x5402a800f0046 0x2c00380050002))))))) (q (w 0xa004c007023e 0x3f4012884d0162 0x540038009000a 0x403f80e10002) (w 0x408001016a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  intro h53 h55 h59 h61 h75 h79 h80 h92 h95 h103 h117 h119 h123 h128
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u39 := (R (R (R Z4109 u53 53) u103 103) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2526287 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z4029 u53 53) u117 117),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R (R Z1179 u95 95) u119 119),Z2064,Z2968⟩,⟨⟨(R u79 Z343 79),(R (R Z4161 u53 53) u117 117),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1311,Z2252,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨Z637,Z1520,Z2375,Z3619⟩,⟨Z961,(R u34 Z1814 34),Z2665,Z3859⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4050,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1212,(R Z2114 u97 97),Z3010⟩,⟨(R u1 Z424 1),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2273,Z3327⟩,⟨Z663,Z1545,(R u127 (R u79 Z2418 79) 127),Z3716⟩,⟨(R u82 Z1008 82),(R (R (R Z1899 u97 97) u103 103) u117 117),Z2753,Z3895⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4076,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1232,(R u98 Z2157 98),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨Z497,Z1447,Z2323,Z3488⟩,⟨(R u79 (R u75 Z763 75) 79),Z1618,Z2472,Z3762⟩,⟨Z1076,(R u98 Z1944 98),Z2872,Z3922⟩⟩,⟨⟨⟨Z287,Z4131,Z287,Z287⟩,Z1268,Z2223,(R Z3200 u61 61)⟩,⟨(R u79 (R u75 Z556 75) 79),(R Z1497 u95 95),Z2343,Z3572⟩,⟨(R u82 Z907 82),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2619 u55 55) u59 59),Z3826⟩,⟨(R u82 Z1120 82),(R u39 Z2021 39),(R (R Z2934 u59 59) u61 61),Z3950⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4033,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1184,Z2077,(R Z2989 u50 50)⟩,⟨⟨Z377,Z4165,Z377,Z377⟩,(R u82 Z1331 82),Z2257,(R u63 Z3268 63)⟩,⟨(R u79 Z647 79),Z1529,Z2379,Z3639⟩,⟨(R Z966 u81 81),(R u98 Z1828 98),(R Z2673 u50 50),Z3873⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4059,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1216,(R u34 Z2122 34),(R Z3017 u114 114)⟩,⟨(R u65 Z440 65),Z1399,Z2283,Z3337⟩,⟨Z678,Z1549,Z2435,Z3722⟩,⟨Z1023,(R u34 Z1906 34),(R (R Z2776 u50 50) u53 53),Z3902⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4115,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1236,(R u98 Z2163 98),(R u127 Z3151 127)⟩,⟨(R u79 (R u75 Z539 75) 79),(R Z1469 u61 61),Z2327,Z3495⟩,⟨Z788,Z1629,(R (R Z2486 u80 80) u128 128),Z3771⟩,⟨(R u18 Z1087 18),(R u39 Z1962 39),(R Z2881 u55 55),Z3929⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4137,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1280,Z2228,Z3211⟩,⟨Z565,Z1502,Z2356,Z3579⟩,⟨Z922,(R u39 Z1763 39),Z2630,Z3830⟩,⟨Z1130,Z2030,Z2944,(R (R Z3956 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4040,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1191,Z2091,Z2994⟩,⟨Z395,Z1341,Z2265,(R u63 Z3272 63)⟩,⟨Z652,Z1534,(R u63 Z2385 63),Z3670⟩,⟨(R u18 Z971 18),(R u98 Z1839 98),Z2681,Z3878⟩⟩,⟨⟨⟨Z185,Z4063,Z185,Z185⟩,Z1223,(R u34 Z2132 34),Z3087⟩,⟨(R u65 Z449 65),Z1403,(R Z2299 u61 61),Z3375⟩,⟨Z704,(R u63 Z1557 63),Z2453,Z3739⟩,⟨Z1051,(R u34 Z1918 34),Z2795,Z3909⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4121,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1251,(R (R Z2193 u11 11) u59 59),(R u127 Z3163 127)⟩,⟨(R u79 (R u75 Z544 75) 79),Z1478,Z2331,Z3539⟩,⟨Z792,(R (R (R Z1654 u92 92) u95 95) u128 128),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3787⟩,⟨(R u82 Z1103 82),(R (R u39 Z1984 39) u55 55),(R (R Z2906 u119 119) u128 128),(R (R Z3935 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u39 Z316 39),(R (R Z4153 u53 53) u117 117),(R u39 Z316 39),(R u39 Z316 39)⟩,Z1288,Z2232,(R Z3225 u128 128)⟩,⟨(R Z590 u11 11),Z1509,Z2361,Z3596⟩,⟨Z936,(R (R Z1795 u97 97) u103 103),(R Z2644 u123 123),Z3837⟩,⟨(R Z1153 u55 55),Z2053,Z2956,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4046,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1200,Z2106,Z3001⟩,⟨(R Z403 u80 80),(R (R Z1364 u11 11) u59 59),Z2269,Z3318⟩,⟨(R u79 Z657 79),Z1539,(R u63 (R u39 Z2396 39) 63),Z3684⟩,⟨(R u18 Z985 18),(R u39 Z1854 39),Z2693,Z3883⟩⟩,⟨⟨⟨Z194,Z4070,Z194,Z194⟩,Z1227,(R u98 Z2148 98),(R Z3094 u59 59)⟩,⟨Z471,Z1411,Z2308,Z3437⟩,⟨(R Z720 u80 80),(R u63 Z1568 63),Z2460,Z3758⟩,⟨(R Z1070 u81 81),(R u98 Z1936 98),(R (R Z2802 u114 114) u117 117),Z3915⟩⟩,⟨⟨⟨Z276,Z4127,Z276,Z276⟩,(R Z1260 u17 17),(R u75 Z2205 75),Z3196⟩,⟨(R u79 (R u75 Z550 75) 79),Z1493,Z2337,Z3553⟩,⟨Z796,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2597,Z3800⟩,⟨(R u82 Z1113 82),(R u39 Z2016 39),(R Z2911 u128 128),Z3939⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4157,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u18 Z1299 18),Z2240,(R u63 Z3236 63)⟩,⟨Z606,Z1514,Z2369,Z3615⟩,⟨Z949,(R u34 Z1802 34),Z2652,Z3848⟩,⟨Z1161,Z2057,(R Z2962 u123 123),Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4030,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1180 u95 95) u119 119),Z2065,Z2969⟩,⟨⟨(R Z349 u103 103),Z4162,(R Z349 u103 103),(R Z349 u103 103)⟩,(R u82 Z1319 82),Z2254,(R u63 Z3265 63)⟩,⟨Z638,Z1525,Z2376,Z3620⟩,⟨Z962,Z1824,Z2667,Z3860⟩⟩,⟨⟨⟨Z146,Z4054,Z146,Z146⟩,Z1213,(R Z2115 u97 97),(R Z3013 u114 114)⟩,⟨(R u1 Z426 1),Z1395,Z2274,Z3328⟩,⟨Z664,Z1546,(R u127 Z2420 127),Z3718⟩,⟨(R u82 Z1009 82),(R (R (R Z1901 u97 97) u103 103) u117 117),Z2767,Z3896⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4077,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1233,(R u98 Z2158 98),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨Z498,Z1452,Z2324,Z3489⟩,⟨(R u79 Z765 79),Z1620,(R Z2482 u128 128),Z3763⟩,⟨(R u18 Z1077 18),(R u98 Z1948 98),Z2875,Z3923⟩⟩,⟨⟨⟨Z288,Z4132,Z288,Z288⟩,Z1273,Z2224,(R Z3201 u61 61)⟩,⟨(R u79 (R u75 Z557 75) 79),(R Z1499 u95 95),Z2344,Z3574⟩,⟨(R u82 Z910 82),Z1746,(R (R Z2620 u55 55) u59 59),Z3827⟩,⟨(R u82 Z1121 82),Z2025,(R (R Z2935 u59 59) u61 61),Z3951⟩⟩⟩,⟨⟨⟨⟨Z88,Z4034,Z88,Z88⟩,Z1186,Z2080,(R Z2990 u50 50)⟩,⟨⟨Z378,Z4166,Z378,Z378⟩,(R u82 Z1332 82),Z2259,(R u63 Z3269 63)⟩,⟨(R u79 Z648 79),Z1530,Z2380,Z3641⟩,⟨(R Z967 u81 81),(R u98 Z1836 98),Z2678,Z3874⟩⟩,⟨⟨⟨Z172,(R (R Z4060 u53 53) u117 117),Z172,Z172⟩,Z1217,(R u34 Z2125 34),Z3071⟩,⟨(R u75 (R u65 Z443 65) 75),Z1400,Z2285,Z3339⟩,⟨Z690,Z1550,Z2446,Z3724⟩,⟨Z1025,(R u34 Z1910 34),(R (R Z2778 u50 50) u53 53),Z3903⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4118,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1239,Z2170,(R u127 Z3153 127)⟩,⟨(R u75 Z541 75),(R Z1470 u61 61),Z2328,Z3496⟩,⟨Z789,Z1630,(R (R Z2487 u80 80) u128 128),Z3773⟩,⟨(R u18 Z1088 18),(R (R u39 Z1979 39) u55 55),(R Z2883 u55 55),Z3930⟩⟩,⟨⟨⟨Z300,Z4138,Z300,Z300⟩,(R Z1282 u81 81),Z2229,Z3221⟩,⟨Z584,Z1503,Z2357,Z3589⟩,⟨Z926,(R u39 Z1764 39),(R (R Z2641 u119 119) u123 123),Z3831⟩,⟨Z1132,Z2031,Z2945,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4041,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,Z1192,Z2093,Z2995⟩,⟨(R Z400 u80 80),Z1342,Z2266,(R u63 Z3273 63)⟩,⟨Z653,Z1535,(R u63 Z2388 63),Z3672⟩,⟨(R u18 Z972 18),(R u98 Z1840 98),Z2682,Z3880⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4064,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1224,(R u34 Z2134 34),Z3091⟩,⟨(R u65 Z450 65),Z1404,(R Z2300 u61 61),Z3392⟩,⟨Z716,(R u63 Z1560 63),Z2456,Z3741⟩,⟨Z1052,(R u34 Z1922 34),Z2799,Z3912⟩⟩,⟨⟨⟨Z244,Z4122,Z244,Z244⟩,Z1254,(R (R Z2195 u11 11) u59 59),(R u127 Z3166 127)⟩,⟨(R u79 (R u75 Z545 75) 79),Z1480,Z2332,Z3540⟩,⟨Z793,(R (R (R (R Z1655 u80 80) u92 92) u95 95) u128 128),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3789⟩,⟨(R u82 Z1107 82),Z2011,(R (R Z2907 u119 119) u128 128),Z3936⟩⟩,⟨⟨⟨(R u39 Z319 39),Z4154,(R u39 Z319 39),(R u39 Z319 39)⟩,(R u18 Z1290 18),Z2233,(R Z3226 u128 128)⟩,⟨(R u75 Z593 75),Z1510,Z2363,Z3602⟩,⟨(R Z940 u17 17),Z1799,(R (R Z2645 u119 119) u123 123),Z3840⟩,⟨(R Z1154 u55 55),Z2054,(R Z2959 u123 123),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4047,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1202,Z2109,Z3003⟩,⟨(R Z404 u80 80),(R (R Z1366 u11 11) u59 59),Z2270,Z3320⟩,⟨(R u79 Z658 79),Z1540,(R u63 (R u39 Z2399 39) 63),Z3686⟩,⟨(R u82 Z997 82),(R u39 Z1867 39),(R Z2696 u114 114),Z3884⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4073,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1228,(R u98 Z2151 98),(R Z3096 u59 59)⟩,⟨Z472,Z1412,Z2309,Z3451⟩,⟨(R Z721 u80 80),(R u63 Z1571 63),Z2462,Z3759⟩,⟨(R (R Z1071 u81 81) u117 117),(R u98 Z1937 98),(R (R Z2804 u114 114) u117 117),Z3916⟩⟩,⟨⟨⟨Z277,(R (R Z4128 u53 53) u117 117),Z277,Z277⟩,Z1262,(R u75 Z2211 75),Z3197⟩,⟨(R u79 (R u75 Z551 75) 79),(R Z1494 u95 95),Z2339,Z3560⟩,⟨Z797,(R u98 Z1735 98),Z2598,Z3813⟩,⟨(R u82 Z1114 82),(R u39 Z2018 39),Z2912,Z3944⟩⟩,⟨⟨⟨Z332,(R (R Z4158 u53 53) u117 117),Z332,Z332⟩,(R u18 Z1302 18),Z2241,(R u63 Z3246 63)⟩,⟨(R (R Z617 u80 80) u92 92),Z1515,Z2370,Z3616⟩,⟨Z950,(R u34 Z1810 34),Z2655,Z3849⟩,⟨Z1167,(R Z2058 u103 103),(R Z2964 u123 123),Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4031,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1181 u95 95) u119 119),Z2074,Z2977⟩,⟨⟨Z362,Z4163,Z362,Z362⟩,(R u82 Z1322 82),Z2255,(R u63 Z3266 63)⟩,⟨(R u79 Z645 79),Z1527,Z2377,Z3632⟩,⟨Z963,(R u98 Z1826 98),(R Z2670 u50 50),Z3861⟩⟩,⟨⟨⟨Z158,Z4055,Z158,Z158⟩,Z1214,Z2117,(R Z3015 u114 114)⟩,⟨(R u75 (R u65 Z434 65) 75),Z1397,Z2276,Z3333⟩,⟨Z669,Z1547,(R u127 (R u79 Z2424 79) 127),Z3719⟩,⟨(R u82 Z1012 82),(R (R (R Z1904 u97 97) u103 103) u117 117),Z2768,Z3900⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4078,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1234,(R u98 Z2160 98),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨(R Z509 u66 66),Z1453,Z2325,Z3491⟩,⟨(R u79 (R u75 Z768 75) 79),Z1623,(R (R Z2484 u80 80) u128 128),Z3764⟩,⟨(R u18 Z1082 18),(R u98 Z1949 98),Z2878,Z3924⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4135,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1274,Z2226,Z3209⟩,⟨(R u75 Z558 75),Z1500,Z2345,Z3575⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u39 Z1751 39),Z2623,Z3828⟩,⟨Z1126,Z2028,(R (R Z2938 u59 59) u61 61),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4035,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1187,(R Z2086 u33 33),(R Z2991 u50 50)⟩,⟨⟨Z383,Z4167,Z383,Z383⟩,(R u82 Z1334 82),Z2261,(R u63 Z3270 63)⟩,⟨Z650,Z1532,Z2381,Z3654⟩,⟨(R Z969 u81 81),(R u98 Z1837 98),Z2679,Z3875⟩⟩,⟨⟨⟨Z173,Z4061,Z173,Z173⟩,Z1218,(R u34 Z2128 34),Z3085⟩,⟨(R u75 (R u65 Z446 65) 75),Z1401,(R Z2297 u61 61),Z3341⟩,⟨Z694,Z1551,Z2448,Z3733⟩,⟨Z1037,(R u34 Z1916 34),Z2793,Z3907⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4119 u53 53) u117 117),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1247,Z2172,(R u127 Z3154 127)⟩,⟨(R u75 Z542 75),(R Z1471 u61 61),Z2329,Z3498⟩,⟨Z790,Z1631,Z2488,Z3774⟩,⟨(R u18 Z1089 18),(R (R u39 Z1982 39) u55 55),(R Z2884 u55 55),Z3931⟩⟩,⟨⟨⟨(R u39 Z307 39),Z4139,(R u39 Z307 39),(R u39 Z307 39)⟩,(R Z1285 u81 81),Z2230,Z3222⟩,⟨Z585,Z1504,Z2358,Z3591⟩,⟨Z934,Z1792,(R (R Z2642 u119 119) u123 123),Z3833⟩,⟨Z1141,Z2051,Z2947,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4044,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1197,Z2100,Z2997⟩,⟨(R Z401 u80 80),Z1343,Z2267,(R u63 Z3274 63)⟩,⟨Z654,Z1536,(R u63 (R u39 Z2390 39) 63),Z3680⟩,⟨(R u18 Z981 18),(R u98 Z1841 98),Z2690,Z3881⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4068,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1225,(R u34 Z2137 34),(R Z3092 u59 59)⟩,⟨(R u65 Z452 65),Z1406,(R Z2302 u61 61),Z3397⟩,⟨(R Z718 u80 80),(R u63 Z1562 63),Z2458,Z3745⟩,⟨Z1057,Z1929,(R (R Z2800 u114 114) u117 117),(R (R Z3913 u53 53) u117 117)⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4123,(R Z268 u2 2),(R Z268 u2 2)⟩,(R Z1256 u17 17),(R (R Z2196 u11 11) u59 59),(R Z3175 u117 117)⟩,⟨(R u75 Z546 75),Z1481,Z2333,Z3542⟩,⟨Z794,(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3794⟩,⟨(R u82 Z1108 82),(R u39 Z2013 39),(R (R Z2909 u119 119) u128 128),Z3937⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4155,(R u79 Z328 79),(R u79 Z328 79)⟩,(R u18 Z1293 18),Z2235,(R Z3227 u128 128)⟩,⟨(R u75 Z595 75),Z1512,Z2367,Z3613⟩,⟨(R Z941 u17 17),(R u34 Z1800 34),(R (R Z2646 u119 119) u123 123),Z3841⟩,⟨Z1156,Z2055,(R Z2960 u123 123),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4048,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,Z1210,(R Z2111 u97 97),Z3004⟩,⟨(R Z405 u80 80),(R (R Z1367 u11 11) u59 59),Z2271,Z3324⟩,⟨(R u79 Z659 79),Z1541,(R u127 Z2411 127),Z3704⟩,⟨(R u82 Z999 82),(R (R Z1877 u33 33) u53 53),(R Z2697 u114 114),Z3885⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4074 u53 53) u117 117),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1230,(R u98 Z2152 98),Z3111⟩,⟨Z486,Z1413,Z2312,Z3452⟩,⟨Z722,Z1606,Z2463,Z3760⟩,⟨(R (R Z1072 u81 81) u117 117),(R u98 Z1942 98),Z2859,Z3917⟩⟩,⟨⟨⟨Z281,Z4129,Z281,Z281⟩,Z1265,(R u75 Z2214 75),(R Z3198 u61 61)⟩,⟨(R u75 Z554 75),(R Z1495 u95 95),Z2341,Z3561⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1736 98),Z2604,Z3816⟩,⟨(R u82 Z1115 82),(R u39 Z2019 39),Z2922,Z3945⟩⟩,⟨⟨⟨(R u79 Z334 79),(R (R Z4159 u53 53) u117 117),(R u79 Z334 79),(R u79 Z334 79)⟩,(R u18 Z1303 18),Z2242,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z618,Z1516,Z2371,Z3617⟩,⟨Z952,(R u34 Z1811 34),Z2656,Z3854⟩,⟨(R Z1176 u95 95),(R Z2059 u103 103),Z2965,Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4032,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1182,Z2076,Z2978⟩,⟨⟨Z373,Z4164,Z373,Z373⟩,(R u82 Z1323 82),Z2256,(R u63 Z3267 63)⟩,⟨(R u79 Z646 79),Z1528,Z2378,Z3635⟩,⟨(R Z964 u81 81),(R u98 Z1827 98),(R Z2671 u50 50),Z3866⟩⟩,⟨⟨⟨Z160,Z4056,Z160,Z160⟩,Z1215,(R u34 Z2119 34),(R Z3016 u114 114)⟩,⟨(R u65 Z437 65),Z1398,Z2281,Z3335⟩,⟨Z671,Z1548,(R u127 (R u79 Z2427 79) 127),Z3721⟩,⟨(R Z1021 u92 92),Z1905,(R (R Z2775 u50 50) u53 53),Z3901⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4114,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1235,(R u98 Z2161 98),(R (R Z3123 u92 92) u128 128)⟩,⟨(R Z510 u66 66),Z1455,Z2326,Z3493⟩,⟨(R (R (R u79 Z774 79) u80 80) u95 95),Z1628,(R (R Z2485 u80 80) u128 128),Z3765⟩,⟨(R u18 Z1083 18),(R u98 Z1950 98),(R Z2880 u55 55),Z3925⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z4136 u53 53) u117 117),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1277,Z2227,Z3210⟩,⟨(R u75 Z562 75),Z1501,Z2354,Z3578⟩,⟨Z917,(R u39 Z1752 39),Z2624,Z3829⟩,⟨Z1129,Z2029,Z2943,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4039,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1190,(R Z2088 u33 33),Z2992⟩,⟨Z391,(R Z1337 u92 92),Z2262,(R u63 Z3271 63)⟩,⟨Z651,Z1533,Z2382,Z3661⟩,⟨Z970,(R u98 Z1838 98),Z2680,Z3876⟩⟩,⟨⟨⟨Z184,Z4062,Z184,Z184⟩,Z1222,(R u34 Z2131 34),Z3086⟩,⟨(R u75 (R u65 Z447 65) 75),Z1402,Z2298,Z3357⟩,⟨Z695,Z1552,Z2450,Z3735⟩,⟨(R (R Z1046 u17 17) u53 53),(R u34 Z1917 34),Z2794,Z3908⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4120,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1248,(R Z2191 u59 59),(R u127 Z3162 127)⟩,⟨(R u79 (R u75 Z543 75) 79),(R Z1473 u61 61),Z2330,Z3517⟩,⟨Z791,(R (R (R Z1653 u80 80) u92 92) u95 95),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3784⟩,⟨(R u18 Z1094 18),(R (R u39 Z1983 39) u55 55),Z2898,Z3934⟩⟩,⟨⟨⟨(R u39 Z310 39),Z4140,(R u39 Z310 39),(R u39 Z310 39)⟩,(R Z1286 u81 81),Z2231,(R Z3224 u128 128)⟩,⟨(R Z588 u11 11),Z1506,Z2359,Z3595⟩,⟨Z935,(R (R Z1794 u97 97) u103 103),(R Z2643 u119 119),Z3835⟩,⟨(R Z1151 u55 55),Z2052,Z2955,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),(R (R Z4045 u53 53) u117 117),(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,Z1199,Z2102,Z2998⟩,⟨Z402,(R Z1363 u59 59),Z2268,Z3317⟩,⟨(R u79 Z656 79),Z1538,(R u63 Z2394 63),Z3683⟩,⟨(R u18 Z983 18),Z1852,Z2691,Z3882⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4069,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1226,(R u98 Z2145 98),(R Z3093 u59 59)⟩,⟨Z459,Z1407,Z2303,Z3432⟩,⟨(R Z719 u80 80),(R u63 Z1566 63),Z2459,Z3756⟩,⟨Z1063,(R u98 Z1932 98),(R (R Z2801 u114 114) u117 117),Z3914⟩⟩,⟨⟨⟨Z275,Z4124,Z275,Z275⟩,(R Z1259 u17 17),(R u75 Z2200 75),Z3177⟩,⟨(R u75 Z548 75),Z1482,Z2335,Z3543⟩,⟨Z795,(R (R (R (R Z1657 u80 80) u92 92) u95 95) u128 128),Z2594,Z3799⟩,⟨(R u82 Z1109 82),(R u39 Z2014 39),(R (R Z2910 u119 119) u128 128),Z3938⟩⟩,⟨⟨⟨Z329,Z4156,Z329,Z329⟩,(R u18 Z1297 18),Z2236,(R Z3229 u128 128)⟩,⟨(R u75 Z600 75),Z1513,Z2368,Z3614⟩,⟨Z948,(R u34 Z1801 34),Z2647,Z3847⟩,⟨Z1158,Z2056,(R Z2961 u123 123),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4049,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,Z1211,(R Z2112 u97 97),Z3007⟩,⟨(R u1 Z423 1),(R u75 Z1381 75),Z2272,Z3325⟩,⟨(R u79 Z660 79),Z1542,(R u127 Z2414 127),Z3706⟩,⟨(R u82 Z1000 82),Z1887,(R Z2699 u114 114),Z3886⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4075,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1231,(R u98 Z2154 98),(R (R Z3118 u123 123) u128 128)⟩,⟨Z491,Z1414,Z2315,Z3456⟩,⟨(R Z723 u80 80),Z1617,Z2466,Z3761⟩,⟨(R (R Z1074 u81 81) u117 117),(R u98 Z1943 98),Z2871,Z3918⟩⟩,⟨⟨⟨Z282,Z4130,Z282,Z282⟩,Z1267,(R Z2217 u123 123),(R Z3199 u61 61)⟩,⟨(R u79 (R u75 Z555 75) 79),(R Z1496 u95 95),Z2342,Z3564⟩,⟨(R u82 Z906 82),(R u98 Z1739 98),(R (R Z2615 u55 55) u59 59),Z3823⟩,⟨(R u82 Z1119 82),(R u39 Z2020 39),(R (R Z2933 u59 59) u61 61),Z3946⟩⟩,⟨⟨⟨(R u79 Z340 79),(R (R Z4160 u53 53) u117 117),(R u79 Z340 79),(R u79 Z340 79)⟩,(R u18 Z1306 18),Z2250,(R u127 Z3255 127)⟩,⟨Z628,Z1519,Z2374,Z3618⟩,⟨Z960,(R u34 Z1813 34),Z2664,Z3858⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2060 u103 103),Z2966,Z4028⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

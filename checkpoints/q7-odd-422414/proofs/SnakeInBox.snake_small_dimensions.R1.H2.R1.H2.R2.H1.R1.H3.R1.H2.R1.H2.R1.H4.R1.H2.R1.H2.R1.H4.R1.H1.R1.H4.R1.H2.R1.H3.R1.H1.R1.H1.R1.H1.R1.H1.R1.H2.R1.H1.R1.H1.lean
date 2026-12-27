import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2456446 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 3473755) (lf 141838208024582) (lf 141838208024582)) (lf 1008894837687255184) (lf 106115490054320) (lf 106390194929471084095537184)) (node (node (lf 918828892453732493) (lf 123154966773776) (lf 918828892453732493) (lf 918828892453732493)) (lf 7315365933) (lf 129207314800843) (lf 1941613)) (node (node (lf 117108525670547) (lf 136352327729216) (lf 117108525670547) (lf 117108525670547)) (lf 837769598330101906) (lf 132506252353743) (lf 13872528070710125199448)) (node (lf 120407060603027) (lf 106115288604825) (lf 14430027926) (lf 3227941))) (node (node (node (lf 10134610055) (lf 3424615) (lf 10134610055) (lf 10134610055)) (lf 12282306727) (lf 56630151012359) (lf 16242229475)) (node (node (lf 1187857) (lf 128653061865496) (lf 1187857) (lf 1187857)) (lf 96768433111182) (lf 13758980237) (lf 13577380161132188991568)) (node (node (lf 5838659603) (lf 136353804124246) (lf 5838659603) (lf 5838659603)) (lf 16443187381) (lf 63228026200147) (lf 1794235)) (node (lf 121506572230805) (lf 11584834534455804051498) (lf 103972048106303450790821912) (lf 3408183))) (node (node (node (lf 900812294652502150) (lf 3391859) (lf 900812294652502150) (lf 900812294652502150)) (lf 7046897705) (lf 1035945575462789254) (lf 66528037642343)) (node (node (lf 7674566190327676371080) (lf 136349911810076) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12953460905) (lf 12322848423038629232654) (lf 1666395641519816786)) (node (node (lf 963870386017198214) (lf 133056342933606) (lf 963870386017198214) (lf 963870386017198214)) (lf 828762948696850582) (lf 981902380739747986) (lf 3260675)) (node (lf 10551960982613441822734) (lf 33539064504349) (lf 53332555817045) (lf 3522881))) (node (node (node (lf 13624369291) (lf 3416479) (lf 13624369291) (lf 13624369291)) (lf 1342130966025822218) (lf 15638012041) (lf 1080992019110232232)) (node (node (lf 10403111059) (lf 119859250413626) (lf 10403111059) (lf 10403111059)) (lf 32439150206995) (lf 44535523123217) (lf 1675403390463148084)) (node (lf 828746454143238280) (lf 35737953443865) (lf 16443482325) (lf 3211543)) (node (lf 53328528777233) (lf 4362592311) (lf 1008927827197329612) (lf 3457359)))) (node (node (node (node (lf 9799024774) (lf 3244381) (lf 9799024774) (lf 9799024774)) (lf 368681) (lf 869298094524989600) (lf 15101296848)) (node (node (lf 5301739535) (lf 133050571571216) (lf 5301739535) (lf 5301739535)) (lf 15906218155) (lf 1053955576194228362) (lf 1639371844329504812)) (node (node (lf 117110136348821) (lf 123159127523406) (lf 117110136348821) (lf 117110136348821)) (lf 3825639475) (lf 123709085556881) (lf 136905641238713)) (node (lf 120409073868947) (lf 7084382990303170461848) (lf 48934106603545) (lf 3162407))) (node (node (node (lf 13355901063) (lf 3211625) (lf 13355901063) (lf 13355901063)) (lf 127005875314855) (lf 12027736550504451858438) (lf 1612345848116297798)) (node (node (lf 82209907429036952849072136) (lf 1245208) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11812520078) (lf 15906611405) (lf 132507057856721)) (node (node (lf 47832446984199) (lf 128657491050586) (lf 47832446984199) (lf 47832446984199)) (lf 9002857885867424759956) (lf 63228026183699) (lf 778303)) (node (lf 8117288054694580748428) (lf 103916399648939) (lf 12765570287955625000986) (lf 3522871))) (node (node (node (lf 5033287691) (lf 3178869) (lf 5033287691) (lf 5033287691)) (lf 15637749927) (lf 7047028807) (lf 13282160193960348811304)) (node (node (lf 1204243) (lf 113261912113206) (lf 1204243) (lf 1204243)) (lf 16174817457) (lf 113813078204559) (lf 16443662563)) (node (node (lf 84628054144109948558278664) (lf 136355146301546) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 101167352037526) (lf 1744981) (lf 3350935)) (node (lf 4362346525) (lf 11658630518499183001628) (lf 51133398229021) (lf 3227973))) (node (node (node (lf 15944059559947) (lf 3441023) (lf 15944059559947) (lf 15944059559947)) (lf 129204227498123) (lf 58829174317131) (lf 58830516477995)) (node (node (lf 14161240211) (lf 131953878499386) (lf 14161240211) (lf 14161240211)) (lf 63225610002451) (lf 62128917192781) (lf 134706483601589)) (node (lf 1946378259) (lf 106115288719541) (lf 1761367) (lf 3522841)) (node (lf 53330676293649) (lf 1581121) (lf 6510338139) (lf 3277139)))) (node (node (node (node (lf 1543626759) (lf 3440993) (lf 1543626759) (lf 1543626759)) (lf 1482921) (lf 1745101) (lf 123709823778976)) (node (node (lf 9731956875) (lf 100065759117336) (lf 9731956875) (lf 9731956875)) (lf 12684992653) (lf 6241755211) (lf 131957302051020)) (node (node (lf 1237015) (lf 133054732320846) (lf 1237015) (lf 1237015)) (lf 7852204085) (lf 132505178546321) (lf 136905574121656)) (node (lf 981886983818403986) (lf 9150449853405433495704) (lf 66526426882121) (lf 3244331))) (node (node (node (lf 22541666230281) (lf 3244397) (lf 22541666230281) (lf 22541666230281)) (lf 127005875298439) (lf 127008023060679) (lf 128108608643239)) (node (node (lf 114909770817679) (lf 113260167282716) (lf 114909770817679) (lf 114909770817679)) (lf 62126769446957) (lf 1695823) (lf 132506990739664)) (node (node (lf 100615582834823) (lf 126458870415456) (lf 100615582834823) (lf 100615582834823)) (lf 11437260579666835947558) (lf 133605092925651) (lf 8658034753)) (node (lf 8117414157133615890572) (lf 12550824107) (lf 14832853203) (lf 3522875))) (node (node (node (lf 9597722763) (lf 3252619) (lf 9597722763) (lf 9597722763)) (lf 12416524425) (lf 7047159881) (lf 132506789404873)) (node (node (lf 3422740499) (lf 126456051843126) (lf 3422740499) (lf 3422740499)) (lf 132503030833297) (lf 114363102445710) (lf 134706483585203)) (node (node (lf 88520954929289) (lf 1966192) (lf 88520954929289) (lf 88520954929289)) (lf 66524279136309) (lf 6241853525) (lf 3547567)) (node (lf 6509830169) (lf 103916399665309) (lf 12839366271999003951132) (lf 3162439))) (node (node (node (lf 95117487743115) (lf 83572547584016) (lf 95117487743115) (lf 95117487743115)) (lf 1053944578930204810) (lf 58829174300683) (lf 1630361895557480490)) (node (node (lf 15944596496403) (lf 113262583201856) (lf 15944596496403) (lf 15944596496403)) (lf 11289920815357093109778) (lf 62127843385361) (lf 134706416484532)) (node (lf 50031738724379) (lf 106115288719513) (lf 12617996333166656897046) (lf 3359007)) (node (lf 106113677893777) (lf 96718788228421268288241696) (lf 6376087631) (lf 3424599)))) (node (node (node (node (lf 4764917767) (lf 3162467) (lf 4764917767) (lf 4764917767)) (lf 56628540153895) (lf 56630151028807) (lf 194621209362531)) (node (node (lf 13892722831) (lf 117657945423896) (lf 13892722831) (lf 13892722831)) (lf 11879669927) (lf 7315628109) (lf 1974385)) (node (node (lf 5838675991) (lf 123159664394326) (lf 5838675991) (lf 5838675991)) (lf 12148170901) (lf 8855446076609772716176) (lf 1990875)) (node (lf 33537050976269) (lf 33539064487963) (lf 53332287332377) (lf 3277107))) (node (node (node (lf 92919001391241) (lf 3457393) (lf 92919001391241) (lf 92919001391241)) (lf 3825541159) (lf 127007486173319) (lf 1044962122311188646)) (node (node (lf 114909770817673) (lf 126454307012636) (lf 114909770817673) (lf 114909770817673)) (lf 11216124826914660876304) (lf 43435743043599) (lf 132506722107568)) (node (node (lf 118209782145159) (lf 136354475212896) (lf 118209782145159) (lf 118209782145159)) (lf 101717107957927) (lf 133605361377491) (lf 3162371)) (node (lf 10551960966120767406094) (lf 1548349) (lf 14698569931) (lf 3375425))) (node (node (node (lf 10403045515) (lf 3506553) (lf 10403045515) (lf 10403045515)) (lf 1400875) (lf 15638012103) (lf 136905372803273)) (node (node (lf 10134659219) (lf 1490998) (lf 10134659219) (lf 10134659219)) (lf 132504104607889) (lf 62127843434573) (lf 1099011914909499570)) (node (lf 101715631349897) (lf 66524279136297) (lf 7852433429) (lf 3244303)) (node (lf 18143888220177) (lf 864795044787683500) (lf 121510733455517) (lf 3342667))) (node (node (node (lf 112710479126669) (lf 105562780467216) (lf 112710479126669) (lf 112710479126669)) (lf 3020251149) (lf 12175328519691929477130) (lf 15772442795)) (node (node (lf 86321931657363) (lf 126456722931776) (lf 86321931657363) (lf 86321931657363)) (lf 102816485367955) (lf 114912858316945) (lf 66528305946681)) (node (lf 6107127819) (lf 136901614297241) (lf 14430126278) (lf 3490079)) (node (lf 123705863905425) (lf 106115557171361) (lf 778319) (lf 3211609))))) (node (node (node (node (node (lf 1138823) (lf 3490139) (lf 1138823) (lf 1138823)) (lf 1008911880453062808) (lf 106115490054304) (lf 106390194929471084095471648)) (node (node (lf 1171471) (lf 126453501706256) (lf 1171471) (lf 1171471)) (lf 11879686315) (lf 120410416439435) (lf 62129722712141)) (node (node (lf 99516339658901) (lf 1572928) (lf 99516339658901) (lf 99516339658901)) (lf 1089971177462849682) (lf 123709085573265) (lf 13872528070710125199416)) (node (lf 102814874558603) (lf 136902151184553) (lf 118211594469526) (lf 3260709))) (node (node (node (lf 11208351879) (lf 3457383) (lf 11208351879) (lf 11208351879)) (lf 11342766215) (lf 56630687883271) (lf 16242262243)) (node (node (lf 44533509398543) (lf 131951596797976) (lf 44533509398543) (lf 44533509398543)) (lf 11812552870) (lf 14832771277) (lf 13577380161132188991536)) (node (node (lf 3691175943) (lf 1753174) (lf 3691175943) (lf 3691175943)) (lf 12685058197) (lf 63228026216531) (lf 133056612221114)) (node (lf 121506572181645) (lf 11584834534455804051482) (lf 1794139) (lf 3424567))) (node (node (node (lf 1138699) (lf 3424627) (lf 1138699) (lf 1138699)) (lf 11879653543) (lf 1646665) (lf 62129454243881)) (node (node (lf 7674638247921714299016) (lf 1277980) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879653521) (lf 114912858300615) (lf 1666395641519816754)) (node (node (lf 963870385950048390) (lf 136354877866086) (lf 963870385950048390) (lf 963870385950048390)) (lf 101167352135846) (lf 1089988771796639890) (lf 3285391)) (node (lf 1318945) (lf 33539064438813) (lf 53332555817037) (lf 3547567))) (node (node (node (lf 13624500363) (lf 3359103) (lf 13624500363) (lf 13624500363)) (lf 12550774955) (lf 1044949476249747592) (lf 1117020816129196200)) (node (node (lf 12013723795) (lf 123157785346106) (lf 12013723795) (lf 12013723795)) (lf 63225878454323) (lf 62128917192783) (lf 1675405039931916340)) (node (lf 828750302635278472) (lf 66524816023593) (lf 14832803989) (lf 3375385)) (node (lf 53330676293661) (lf 532543) (lf 1008927827197329564) (lf 3490127)))) (node (node (node (node (lf 1105927) (lf 3342685) (lf 1105927) (lf 1105927)) (lf 434217) (lf 178126521466952) (lf 15101296800)) (node (node (lf 5301723147) (lf 136349106503696) (lf 5301723147) (lf 5301723147)) (lf 12685025453) (lf 1053962173263995018) (lf 132507057873101)) (node (node (lf 954862087250813074) (lf 126457662455886) (lf 954862087250813074) (lf 954862087250813074)) (lf 4094074931) (lf 132505178579089) (lf 16712106216)) (node (lf 120409073868939) (lf 9150449853405433594024) (lf 53332287348809) (lf 3211559))) (node (node (node (lf 13356032135) (lf 3342697) (lf 13356032135) (lf 13356032135)) (lf 12282290311) (lf 118211393167559) (lf 1612345848116297766)) (node (node (lf 88520417992841) (lf 100066027552796) (lf 88520417992841) (lf 88520417992841)) (lf 11409866894) (lf 14832738445) (lf 132507057856689)) (node (node (lf 84023517546404981246148614) (lf 131956025983066) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1499191) (lf 12470404365078758055954) (lf 210015311609918)) (node (lf 8117414157133615939732) (lf 12685107379) (lf 12765570287955624935450) (lf 3211577))) (node (node (node (lf 2885902347) (lf 3277173) (lf 2885902347) (lf 2885902347)) (lf 12416589993) (lf 5973352521) (lf 13282196222757367775272)) (node (node (lf 1812111379) (lf 117659958689846) (lf 1812111379) (lf 1812111379)) (lf 16174686353) (lf 114363102478534) (lf 16443662547)) (node (node (lf 84628054252200188107210772) (lf 1917034) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 100617260679318) (lf 5973385299) (lf 3449251)) (node (lf 6509830173) (lf 106115557187765) (lf 53332555767837) (lf 3260741))) (node (node (node (lf 24740957921293) (lf 3473791) (lf 24740957921293) (lf 24740957921293)) (lf 12550758539) (lf 58829979623499) (lf 1630362445917470794)) (node (node (lf 14161436819) (lf 133053390143546) (lf 14161436819) (lf 14161436819)) (lf 63225878437907) (lf 62127843418129) (lf 136905641074869)) (node (lf 1946378251) (lf 101717107974297) (lf 48934106587159) (lf 3244315)) (node (lf 88521223381137) (lf 35738222010417) (lf 6510338127) (lf 3342675)))) (node (node (node (node (lf 2617368583) (lf 3490145) (lf 2617368583) (lf 2617368583)) (lf 1482925) (lf 14228750536) (lf 1859683)) (node (node (lf 113809185431691) (lf 102264782405656) (lf 113809185431691) (lf 113809185431691)) (lf 15906349229) (lf 7315497035) (lf 131957302050988)) (node (node (lf 1677910035) (lf 136353267253326) (lf 1677910035) (lf 1677910035)) (lf 7852236853) (lf 132506252353681) (lf 16712007864)) (node (lf 981886983818403978) (lf 9150449853405299277976) (lf 48934106505241) (lf 3309867))) (node (node (node (lf 40133852274697) (lf 3342701) (lf 40133852274697) (lf 40133852274697)) (lf 1035927981128999046) (lf 118210990497927) (lf 128108608413863)) (node (node (lf 114908697043081) (lf 117658213859356) (lf 114908697043081) (lf 114908697043081)) (lf 35737416572945) (lf 44535523139655) (lf 132506990739632)) (node (node (lf 118207768879239) (lf 128657893703776) (lf 118207768879239) (lf 118207768879239)) (lf 11437260579666835947542) (lf 118211795902611) (lf 8657969249)) (node (lf 2214813719) (lf 12550824091) (lf 121510733439131) (lf 3178813))) (node (node (node (lf 10403029131) (lf 3375481) (lf 10403029131) (lf 10403029131)) (lf 15637881001) (lf 5973286921) (lf 132506789404841)) (node (node (lf 5570224147) (lf 128655075131446) (lf 5570224147) (lf 5570224147)) (lf 106114751733905) (lf 113813011087502) (lf 16309313747)) (node (node (lf 101715631349911) (lf 136355683172466) (lf 101715631349911) (lf 101715631349911)) (lf 35737953558569) (lf 7852466261) (lf 3383707)) (node (lf 4362346513) (lf 103916399599773) (lf 123709890978005) (lf 3211591))) (node (node (node (lf 112709673787531) (lf 85771570872336) (lf 112709673787531) (lf 112709673787531)) (lf 1417261) (lf 58829979607051) (lf 15906726059)) (node (node (lf 29139004497941) (lf 117660629778496) (lf 29139004497941) (lf 29139004497941)) (lf 102816619602099) (lf 62128917192721) (lf 136355885252788)) (node (lf 3959644179) (lf 136902151184567) (lf 12617996333166656798742) (lf 3408159)) (node (lf 123705863938193) (lf 96718788228421268288176160) (lf 778331) (lf 3473751)))) (node (node (node (node (lf 4765048839) (lf 3309923) (lf 4765048839) (lf 4765048839)) (lf 56628540137479) (lf 56630687899719) (lf 194621209395299)) (node (node (lf 13892706443) (lf 119856968712216) (lf 13892706443) (lf 13892706443)) (lf 11879669903) (lf 14027432139) (lf 62129722695729)) (node (node (lf 47830433718279) (lf 126458199326806) (lf 47830433718279) (lf 47830433718279)) (lf 16443154611) (lf 1728595) (lf 1990843)) (node (lf 85837127663781805736280084) (lf 33539064422427) (lf 66526963769417) (lf 3309875))) (node (node (node (lf 110511187435657) (lf 3482023) (lf 110511187435657) (lf 110511187435657)) (lf 7046766631) (lf 127008023044231) (lf 127558852591782)) (node (node (lf 114910844559497) (lf 128653330300956) (lf 114910844559497) (lf 114910844559497)) (lf 12953460909) (lf 12322848423588720623686) (lf 1990771)) (node (node (lf 819738705199775878) (lf 1835104) (lf 819738705199775878) (lf 819738705199775878)) (lf 101717107957911) (lf 120410953375891) (lf 3187075)) (node (lf 10551960982613844508694) (lf 35738222026805) (lf 14698504347) (lf 3440961))) (node (node (node (lf 11476787339) (lf 3539321) (lf 11476787339) (lf 11476787339)) (lf 58827831877675) (lf 13490512009) (lf 136905372803241)) (node (node (lf 10403094675) (lf 105565599039546) (lf 10403094675) (lf 10403094675)) (lf 8855301943827363070096) (lf 44535523155985) (lf 2007157)) (node (lf 6789122479188201341064) (lf 66524279136281) (lf 14832804051) (lf 3457297)) (node (lf 35736342732825) (lf 851282596235411612) (lf 121510733389981) (lf 3359055))) (node (node (node (lf 112711552868493) (lf 113259361976336) (lf 112711552868493) (lf 112711552868493)) (lf 7315234859) (lf 120410416455883) (lf 129207851638955)) (node (node (lf 99516071190675) (lf 128655746220096) (lf 99516071190675) (lf 99516071190675)) (lf 102816619585683) (lf 123709085573321) (lf 70926621024345)) (node (lf 6107389979) (lf 106115288703129) (lf 118211594469526) (lf 3522847)) (node (lf 123708011454617) (lf 106115557105825) (lf 1843297) (lf 3359067))))) (node (node (node (node (node (lf 1204359) (lf 3539291) (lf 1204359) (lf 1204359)) (lf 1008911880453062800) (lf 106115489988768) (lf 106390194929471083827036192)) (node (node (lf 1140973579) (lf 128652524994576) (lf 1140973579) (lf 1140973579)) (lf 12684992683) (lf 129206509461643) (lf 62129722712109)) (node (node (lf 117108525703317) (lf 117661569302606) (lf 117108525703317) (lf 117108525703317)) (lf 1089973376486105234) (lf 132505178595473) (lf 13872528070710125068344)) (node (lf 120407060603019) (lf 136902151184537) (lf 53332287348821) (lf 3309861))) (node (node (node (lf 13355835527) (lf 3506535) (lf 13355835527) (lf 13355835527)) (lf 15503532199) (lf 12027664488512367419398) (lf 1892455)) (node (node (lf 82208726765350394861289480) (lf 133051108442136) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 96768433111182) (lf 15906513101) (lf 13577380161132188794928)) (node (node (lf 5838659591) (lf 123159932829786) (lf 5838659591) (lf 5838659591)) (lf 16443220149) (lf 50033618214931) (lf 1056863)) (node (lf 121508719730837) (lf 11584834534455803985946) (lf 51133398212635) (lf 3473719))) (node (node (node (lf 1812062219) (lf 3473779) (lf 1812062219) (lf 1812062219)) (lf 12416524455) (lf 5436416071) (lf 66527500755017)) (node (node (lf 7674638256168252850316) (lf 102266795671606) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16174686377) (lf 114912858300559) (lf 1666395641519685682)) (node (node (lf 48929945346069) (lf 1884262) (lf 48929945346069) (lf 48929945346069)) (lf 101167352135830) (lf 1089990970819895442) (lf 3293443)) (node (lf 2214830105) (lf 35738221977629) (lf 53332555816989) (lf 3178821))) (node (node (node (lf 7453250302387237781643) (lf 3383707) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11611234443) (lf 1663051) (lf 1117024664621220008)) (node (node (lf 14161207443) (lf 126456320278586) (lf 14161207443) (lf 14161207443)) (lf 32439284424723) (lf 53331750412305) (lf 136905641320661)) (node (lf 828750302635262088) (lf 66524816023577) (lf 16443416725) (lf 3424537)) (node (lf 53328528744465) (lf 516155) (lf 1008927827197264028) (lf 3539279)))) (node (node (node (node (lf 1006706695) (lf 3318163) (lf 1006706695) (lf 1006706695)) (lf 160532187676712) (lf 1679561) (lf 123709823778976)) (node (node (lf 5301723143) (lf 1179664) (lf 5301723143) (lf 5301723143)) (lf 11879686285) (lf 1053962173398212746) (lf 132507057873069)) (node (node (lf 954862087519248530) (lf 128656685744206) (lf 954862087519248530) (lf 954862087519248530)) (lf 7852171315) (lf 132506252353737) (lf 136905574121656)) (node (lf 837755303000948874) (lf 9150449853405433594008) (lf 66526963769431) (lf 3309863))) (node (node (node (lf 7305658333200028598407) (lf 3391851) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15503646887) (lf 127007486189767) (lf 1612345848116068390)) (node (node (lf 114908697059465) (lf 102265050841116) (lf 114908697059465) (lf 114908697059465)) (lf 1450033) (lf 15906480269) (lf 132507057660081)) (node (node (lf 100615582834835) (lf 136354072559706) (lf 100615582834835) (lf 100615582834835)) (lf 31339772796967) (lf 12470512451469814947858) (lf 8658034801)) (node (lf 8117414157133615939724) (lf 12685107371) (lf 12765570287405265141786) (lf 3391803))) (node (node (node (lf 5033385995) (lf 3309941) (lf 5033385995) (lf 5033385995)) (lf 11879653513) (lf 7047094345) (lf 13282196226605859799080)) (node (node (lf 3422724115) (lf 119858981978166) (lf 3422724115) (lf 3422724115)) (lf 106114751766673) (lf 936862535504150670) (lf 16443662515)) (node (node (lf 84628054252200188107210760) (lf 133057014022256) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1515577) (lf 6241820755) (lf 3482023)) (node (lf 2214797329) (lf 106115557187757) (lf 53332555702301) (lf 3293509))) (node (node (node (lf 42333143965709) (lf 3506559) (lf 42333143965709) (lf 42333143965709)) (lf 15772115115) (lf 58829979639883) (lf 1630362445917470762)) (node (node (lf 7748434236364146507923) (lf 136351925076026) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11289668611578937106450) (lf 62128917192777) (lf 136355885498580)) (node (lf 3959660571) (lf 136901614297269) (lf 48934106488855) (lf 3391773)) (node (lf 106113677893785) (lf 35738222010401) (lf 794719) (lf 3359063)))) (node (node (node (node (lf 4764852231) (lf 3514795) (lf 4764852231) (lf 4764852231)) (lf 12081004712) (lf 1630279) (lf 63229100089443)) (node (node (lf 9731956871) (lf 105563317338136) (lf 9731956871) (lf 9731956871)) (lf 15906218125) (lf 6241787981) (lf 130307833036972)) (node (node (lf 1677910023) (lf 1687630) (lf 1677910023) (lf 1677910023)) (lf 12416622771) (lf 8265082710607389065360) (lf 136905574121656)) (node (lf 981886983751221386) (lf 1531963) (lf 66526426882073) (lf 3211569))) (node (node (node (lf 84122371432583) (lf 3285391) (lf 84122371432583) (lf 84122371432583)) (lf 1384489) (lf 127008023109831) (lf 127558852821190)) (node (node (lf 114909770817677) (lf 119857237147676) (lf 114909770817677) (lf 114909770817677)) (lf 62126769446953) (lf 44535523139599) (lf 1085497268139327664)) (node (node (lf 118209782161559) (lf 131956428636256) (lf 118209782161559) (lf 118209782161559)) (lf 11437260579666835849238) (lf 120410819158163) (lf 8657969217)) (node (lf 2214813711) (lf 12550758555) (lf 14832853195) (lf 3277117))) (node (node (node (lf 11476770955) (lf 3424633) (lf 11476770955) (lf 11476770955)) (lf 15637749897) (lf 7047028745) (lf 136904835915977)) (node (node (lf 3422773267) (lf 131953610063926) (lf 3422773267) (lf 3422773267)) (lf 132504104607913) (lf 1712209) (lf 16309313715)) (node (node (lf 101715094462601) (lf 1982578) (lf 101715094462601) (lf 101715094462601)) (lf 35737953558553) (lf 7852499029) (lf 3391755)) (node (lf 6509830161) (lf 106115557138589) (lf 123709890977997) (lf 3342663))) (node (node (node (lf 95118293049483) (lf 100065222246416) (lf 95118293049483) (lf 95118293049483)) (lf 3288703019) (lf 12175256455500821782538) (lf 130307900137643)) (node (node (lf 46731190542357) (lf 119859653066816) (lf 46731190542357) (lf 46731190542357)) (lf 100617462112403) (lf 123709085573325) (lf 2039929)) (node (lf 6107127827) (lf 101717107875993) (lf 12617996332616565440534) (lf 3440927)) (node (lf 123708011454621) (lf 96718788228421268019740704) (lf 6376054863) (lf 3490135)))) (node (node (node (node (lf 9597689991) (lf 3342691) (lf 9597689991) (lf 9597689991)) (lf 1324087979945549830) (lf 56630687948871) (lf 133606435250403)) (node (node (lf 13892706439) (lf 123155503644696) (lf 13892706439) (lf 13892706439)) (lf 11879637135) (lf 14832738507) (lf 70926084186161)) (node (node (lf 47832447000599) (lf 128657222615126) (lf 47832447000599) (lf 47832447000599)) (lf 12685090997) (lf 50033618231379) (lf 1925339)) (node (lf 85837127663781805736280076) (lf 32439015923739) (lf 53332287234073) (lf 3326259))) (node (node (node (lf 756688309946753158) (lf 3506545) (lf 756688309946753158) (lf 756688309946753158)) (lf 3825606697) (lf 963883583378350214) (lf 127008761233574)) (node (node (lf 114910844690577) (lf 131951865233436) (lf 114910844690577) (lf 114910844690577)) (lf 11879686289) (lf 12322848423588720623630) (lf 64329148424243)) (node (node (lf 963853893275631750) (lf 128658296356966) (lf 963853893275631750) (lf 963853893275631750)) (lf 101717107859607) (lf 133605092909203) (lf 3195139)) (node (lf 10551960982613844508686) (lf 35738222026797) (lf 990912328639266970) (lf 3473729))) (node (node (node (lf 13624270987) (lf 3187075) (lf 13624270987) (lf 13624270987)) (lf 58827831861259) (lf 15638077641) (lf 132506789159081)) (node (node (lf 12013707411) (lf 113262180548666) (lf 12013707411) (lf 12013707411)) (lf 1466419) (lf 53331750412361) (lf 66528306159701)) (node (lf 720660063086346376) (lf 35737953542169) (lf 16443416787) (lf 3178773)) (node (lf 53328528777241) (lf 864795044384964764) (lf 123709890928797) (lf 3408207))) (node (node (node (lf 918828891648401546) (lf 117657408552976) (lf 918828891648401546) (lf 918828891648401546)) (lf 4094042157) (lf 129206509478091) (lf 15772246187)) (node (node (lf 117108257235091) (lf 131954281152576) (lf 117108257235091) (lf 117108257235091)) (lf 133603213631667) (lf 132505178595529) (lf 70926621024313)) (node (lf 85232590957988797898440714) (lf 136902151184565) (lf 14430126230) (lf 3178789)) (node (lf 123708011454609) (lf 106115288670369) (lf 53332555800657) (lf 3391835))))) (node (node (node (node (node (lf 1204363) (lf 3178845) (lf 1204363) (lf 1204363)) (lf 1008911880453030032) (lf 106115221553312) (lf 123709890896033)) (node (node (lf 1140973575) (lf 131951059927056) (lf 1140973575) (lf 1140973575)) (lf 11611234445) (lf 981897982156300426) (lf 1639370194860736556)) (node (node (lf 117110136316053) (lf 119860592590926) (lf 117110136316053) (lf 117110136316053)) (lf 1482805) (lf 132506252353741) (lf 13872528070709319761976)) (node (lf 120409073885339) (lf 136901614182553) (lf 66526426882133) (lf 3326245))) (node (node (node (lf 11208417415) (lf 3539303) (lf 11208417415) (lf 11208417415)) (lf 100616656707719) (lf 12027736546106405347334) (lf 56631493189671)) (node (node (lf 82209907429036952849072140) (lf 136349643374616) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11812552846) (lf 14027432077) (lf 13577380161131920359472)) (node (node (lf 5838921751) (lf 126458467762266) (lf 5838921751) (lf 5838921751)) (lf 16443154581) (lf 63227757748243) (lf 1056831)) (node (lf 6936696433977169445004) (lf 11584834533905444192282) (lf 12765570287955625001034) (lf 3506487))) (node (node (node (lf 2885804043) (lf 3506547) (lf 2885804043) (lf 2885804043)) (lf 11342766217) (lf 5973286983) (lf 66527500754985)) (node (node (lf 7674638256168252850312) (lf 105565330604086) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12953460881) (lf 114912858267791) (lf 1666395090623021106)) (node (node (lf 48930482233367) (lf 131957099724906) (lf 48930482233367) (lf 48930482233367)) (lf 828762948696850582) (lf 1089990970954113170) (lf 3326211)) (node (lf 2214830097) (lf 11658617006051033448476) (lf 51133398294557) (lf 3195205))) (node (node (node (lf 1155085) (lf 3408255) (lf 1155085) (lf 1155085)) (lf 15772000427) (lf 50033081294923) (lf 1925227)) (node (node (lf 12013756563) (lf 128655343566906) (lf 12013756563) (lf 12013756563)) (lf 63225878470707) (lf 62127843434513) (lf 136905641320629)) (node (lf 1269787) (lf 94300641436780481776877608) (lf 1098999269653364884) (lf 3490073)) (node (lf 53330676293657) (lf 516151) (lf 995415378645057692) (lf 3162451)))) (node (node (node (node (lf 2617319431) (lf 3375457) (lf 2617319431) (lf 2617319431)) (lf 1417385) (lf 1745097) (lf 15101198496)) (node (node (lf 9961593089371192508422) (lf 85772107743256) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 15906250925) (lf 5436448843) (lf 132507057627309)) (node (node (lf 954862087519273109) (lf 131955220676686) (lf 954862087519273109) (lf 954862087519273109)) (lf 4094107701) (lf 123709085524113) (lf 16712106168)) (node (lf 981870491076804746) (lf 9150418326558640242840) (lf 53332287348761) (lf 3162411))) (node (node (node (lf 13745036271623) (lf 3457387) (lf 13745036271623) (lf 13745036271623)) (lf 15503515783) (lf 113812943986823) (lf 1612345298024710182)) (node (node (lf 97317584773263) (lf 105563585773596) (lf 97317584773263) (lf 97317584773263)) (lf 35737416605713) (lf 8707854109071898132620) (lf 132506789224625)) (node (node (lf 118207768879251) (lf 1785946) (lf 118207768879251) (lf 118207768879251)) (lf 31339772796951) (lf 120410953392339) (lf 8658034785)) (node (lf 8117414155484147122316) (lf 12685107355) (lf 121510733439179) (lf 3506491))) (node (node (node (lf 80396297311661228071944203) (lf 3342709) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 15637815465) (lf 5436416009) (lf 136905372803303)) (node (node (lf 1812127763) (lf 123157516910646) (lf 1812127763) (lf 1812127763)) (lf 132504104607917) (lf 114363102478478) (lf 134706483716307)) (node (node (lf 101715094462613) (lf 136355548954736) (lf 101715094462613) (lf 101715094462613)) (lf 35737953558581) (lf 7852433491) (lf 3514795)) (node (lf 4362346521) (lf 106115557187741) (lf 12839352759550854397980) (lf 3342661))) (node (node (node (lf 86321394720907) (lf 3539327) (lf 86321394720907) (lf 86321394720907)) (lf 15771984011) (lf 50033081278475) (lf 1630362445917274154)) (node (node (lf 1220629) (lf 1523770) (lf 1220629) (lf 1220629)) (lf 11289920813158069854226) (lf 53331750363153) (lf 136355885498548)) (node (lf 6107144219) (lf 106115288719529) (lf 12617996333166656897094) (lf 3522845)) (node (lf 123705863938201) (lf 35738221944865) (lf 6376087639) (lf 3408215)))) (node (node (node (node (lf 2617434119) (lf 3539297) (lf 2617434119) (lf 2617434119)) (lf 1368103) (lf 47834058006599) (lf 194620672491619)) (node (node (lf 113809185431687) (lf 113259898847256) (lf 113809185431687) (lf 113809185431687)) (lf 8707709976289488486540) (lf 7315529805) (lf 131957301805228)) (node (node (lf 3691192343) (lf 119861129461846) (lf 3691192343) (lf 3691192343)) (lf 12685058227) (lf 8855378520966094717072) (lf 1990891)) (node (lf 1286173) (lf 33539064487979) (lf 66526963769429) (lf 3162419))) (node (node (node (lf 110511187370119) (lf 3375473) (lf 110511187370119) (lf 110511187370119)) (lf 3288670247) (lf 118211393151111) (lf 127558852821158)) (node (node (lf 114910844559501) (lf 123155772080156) (lf 114910844559501) (lf 114910844559501)) (lf 62126769446929) (lf 44535523106831) (lf 132506990543024)) (node (node (lf 118209782145171) (lf 133055940280416) (lf 118209782145171) (lf 118209782145171)) (lf 11437260579116744491030) (lf 133604958691475) (lf 8657838145)) (node (lf 1812127759) (lf 846779546229620890) (lf 14832853147) (lf 3350935))) (node (node (node (lf 13624254603) (lf 3449251) (lf 13624254603) (lf 13624254603)) (lf 8560118009301034123400) (lf 14027399367) (lf 136904835915945)) (node (node (lf 5570256915) (lf 136351656640566) (lf 5570256915) (lf 5570256915)) (lf 132503030800529) (lf 53331750412365) (lf 16309182643)) (node (node (lf 101715631349909) (lf 2031736) (lf 101715631349909) (lf 101715631349909)) (lf 66524816023607) (lf 6241820693) (lf 3162383)) (node (lf 6510092321) (lf 106115557073053) (lf 123709890977949) (lf 3244363))) (node (node (node (lf 95118293082253) (lf 102264245534736) (lf 95118293082253) (lf 95118293082253)) (lf 4094009387) (lf 12175328513094859710474) (lf 15772442827)) (node (node (lf 10182981059645553156114) (lf 123158187999296) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 133602945179827) (lf 132505178595533) (lf 66528306077785)) (node (lf 3959644171) (lf 136901614297257) (lf 118211661586583) (lf 3473695)) (node (lf 106113677861009) (lf 106115557171377) (lf 778327) (lf 3539287)))) (node (node (node (node (lf 13355786375) (lf 3359079) (lf 13355786375) (lf 13355786375)) (lf 1324114368224616454) (lf 47834057990151) (lf 15705358563)) (node (node (lf 927820697673220230) (lf 126454038577176) (lf 927820697673220230) (lf 927820697673220230)) (lf 11476983951) (lf 15906480331) (lf 62129454063665)) (node (node (lf 3691175955) (lf 131955757547606) (lf 3691175955) (lf 3691175955)) (lf 12416622741) (lf 63227757764691) (lf 1925307)) (node (lf 103914386186389) (lf 94902964506261946789871642) (lf 66526963769369) (lf 3359031))) (node (node (node (lf 900812294115631238) (lf 3359091) (lf 900812294115631238) (lf 900812294115631238)) (lf 7046832169) (lf 1035941177416278150) (lf 1908841)) (node (node (lf 6493974569610265067656) (lf 133051376877596) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16174686381) (lf 12322848423588720590862) (lf 63228563054643)) (node (node (lf 963870386017198226) (lf 131956831289446) (lf 963870386017198226) (lf 963870386017198226)) (lf 100617327796375) (lf 1089990970954121427) (lf 3227907)) (node (lf 10551960982613844475918) (lf 35738222026781) (lf 1810525) (lf 3506497))) (node (node (node (lf 11476885643) (lf 3219847) (lf 11476885643) (lf 11476885643)) (lf 1342104577746755594) (lf 14027399305) (lf 1117024664621465768)) (node (node (lf 14161191059) (lf 117660227125306) (lf 14161191059) (lf 14161191059)) (lf 32439284441139) (lf 62127843434569) (lf 66528306159669)) (node (lf 828750302635278484) (lf 66524816023605) (lf 14295916693) (lf 3277077)) (node (lf 35736342732817) (lf 4362592315) (lf 123709890863261) (lf 3440975))) (node (node (node (lf 918828892453707914) (lf 119856431841296) (lf 918828892453707914) (lf 918828892453707914)) (lf 7315267629) (lf 113813212455051) (lf 1062978719843958954)) (node (node (lf 99516339626131) (lf 133053792796736) (lf 99516339626131) (lf 99516339626131)) (lf 133602945163411) (lf 114912858284177) (lf 66527500640313)) (node (lf 102814874558611) (lf 136901614280857) (lf 118211594469526) (lf 3195173)) (node (lf 864779649611399312) (lf 869298094524989600) (lf 53332287299617) (lf 3440987))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12ea29cc5390af1 0x133a4acc4e30bd6 0x115c267495b89aa 0x219440f495d89a6) (w 0x1dc6432877092bf 0x167c44f49618f72 0x259643287b892c7 0x253c49a859f1145)) (q (w 0x26427c84ce92cf 0x1f063a887c092d3 0x25ae41088570ee9 0x258e4a189631261) (w 0x1de41fa874f0f7d 0x25be42b885492db 0x18d24b8c17b11c5 0x215c40849738c3a))) (q (q (w 0x2156302885512eb 0x17b430249778e0a 0x1c024bdc1d712f3 0x5ec472497d8c82) (w 0x1dc4407497f924e 0x1d4c431872a9303 0x260e43288528ea7 0x203c4c2c86510c5)) (q (w 0x262630289878e56 0x8343e6880d0f09 0x1d34411498b8816 0x214a4c6c62f1047) (w 0x263e3958985930a 0x260c3cf497d92fa 0x26461a683449307 0x13424c9c2490cc9)))) (q (q (q (w 0x219441b49958042 0x2666206848a932f 0x266e27c84ff0825 0x20c24cec7510ef5) (w 0x1a1c3c0883190a2 0x20c43e4499f841a 0xaaa343c40b0d0e 0x8ac1a4483184da)) (q (w 0x268e436872a9343 0x2696395875110dd 0xefc45e477b8ef6 0x26a620a84d0934f) (w 0x16024d5c1110689 0xf8446249ad8266 0x5ec0de49af87be 0x75c0e988809363))) (q (q (w 0x181437f86a69367 0x1ee4407883707ea 0x245c21a8926936b 0x26e628184d0936f) (w 0x1df43cbc85d0f2d 0xcc24ddc20d05de 0x18cc33149bd86ae 0xc8437949bf88b2)) (q (w 0x1ae425286b28de7 0x270e22b85809383 0x104a40fc997103d 0x265e22b843f09ee) (w 0xf9c0e88117037d 0x271e18a8300938b 0x1f224e4c64f0d65 0x272e205880910a2))))) (q (q (q (q (w 0x8524e6c22d0c6d 0x140430749cf86f6 0x274e1ef83f293a3 0x1efc4eac8151025) (w 0x1f824ebc6030f7f 0xb5420349d99076 0x2776286860e93b7 0x1e8a3f1c8150fc5)) (q (w 0x260430147a38e96 0x27862f681b913bf 0x6044f1c1850011 0x1fee43287fa93cb) (w 0x1d3c3d749e7901e 0x1eb643087ac93d3 0x27a440149eb8ee6 0x27964f288e093d3))) (q (q (w 0x5fc4f6c1830011 0xfca4f2c9e513df 0xa2c1ed49d793ae 0x104a4f8c403080e) (w 0x10d426549f389f6 0x27ce2ea89f293eb 0x1ea2434c8690e55 0xa3c20249a5934a)) (q (w 0x273e1c089ce93ef 0x6424fcc22d0545 0x104a0c8c193000e 0x17dc491419389ea) (w 0x17e42fb890493f7 0x1e7e432879e93fb 0xcd44ffc74f0f4d 0x215c3f84a018ef2)))) (q (q (q (w 0x15cc502c7751407 0x1fb643287ec940f 0xcda504c7a30ee9 0x27fe173877913fe) (w 0xa9a505ca030fbd 0xaec2024a0d84ca 0x2846116834a941f 0x233c465858d11ad)) (q (w 0x28563f6880e9427 0x24e23a7c74f0ef1 0x1de646788f706ae 0xf2c50bc2c10429) (w 0x286e15d82149433 0x1e0c17887430f31 0x286e1608a1a8e87 0x85250ec7c50815))) (q (q (w 0x1d243c34a1f8702 0x1efc1f94749841a 0x288629d857c8f0f 0x1002511c26d0545) (w 0x1eb43d04a258592 0x1f6e43287da8f43 0x1fbc513c8610ff9 0x2542515c5a91453)) (q (w 0x20843164a2d8c9e 0x24542808950945f 0x28ce16489509463 0x12fc51ac9d90eed) (w 0x1d2e3a58a2e946f 0x15cc31688230fe5 0x28e60978160945f 0x1c4c192824f0429)))))) (q (q (q (q (q (w 0x101251dc28b0e1e 0x28ec2034a3d859e 0x28ee1b881fb0806 0xc8c2b181a50219) (w 0x28fe18b8342834b 0x692520ca07037d 0x64403241a581b2 0x286a521c49d0baa)) (q (w 0x245a51fc22d147e 0x18ea522c5f70be6 0x8b41554a47845a 0x133c22080631493) (w 0x230a525c09b09a2 0x25944314a4d877e 0xa8a431c72b07e6 0x140415f86b70512))) (q (q (w 0x293e2f9892c92cb 0x6fa528c6410c59 0x24ca4b6c3e312da 0xc640864a538c2a) (w 0x295e13582a694ab 0x265c35c4a598136 0x2976299857c94b7 0x1adc359845d0cc5)) (q (w 0xc6c366830494bf 0x88416082a894c3 0x23940b688b894c7 0x21b640a886c94cb) (w 0xd12533c77b037d 0x1462534c12d05f6 0x1d3441c4a6b8936 0x13f4328846294db)))) (q (q (q (w 0x1a5e252869694df 0x29c620784110a31 0xe32539c43909a1 0xe3a1c6c3910422) (w 0x210a1c8c20f0426 0x126c245484390ae 0x20fa53ac4d109a6 0x1a04359483f90ca)) (q (w 0x29de252869490cb 0x94c53cc6b90d66 0x29f6129846294f7 0x134253fc31d07b5) (w 0x217439c4a8189aa 0x834000877d1507 0x2a1e36e8704950b 0x2102544c59f0e09))) (q (q (w 0x1194335484190c2 0x2a3616e83409517 0x1ce639d87390001 0x1c1a39dc4570881) (w 0x133a4c1c3351306 0x9c239dc4d30e76 0x2a3e15582a90506 0x2a461aa8357114d)) (q (w 0x2a4e16a83db0801 0x104a54ac20f0422 0x3840044a9789fa 0x1d463a887b09533) (w 0x134a3d8c35b1511 0x1d343de4a898902 0x1e84198474d9072 0x1ef641d882e8f43))))) (q (q (q (q (w 0x20be144828f054d 0x20e6142828b054d 0xe8a54dc243054d 0x21844164a9d85ce) (w 0x2a7e1b78400905b 0x1f9a550c6150ce1 0x27ca3f3c7c510ba 0x182c30789f38ba6)) (q (w 0x2a9628086089547 0x2a9e22d845904ad 0x2402554c2dd0689 0x10ac2c04aab86b6) (w 0x18242618580955b 0x2ab42be84130ab6 0x208642b8820955f 0x104a558c43509a5))) (q (q (w 0x17542094ab38856 0x2ade21584ca956b 0x198a55cc21305b5 0x2aee35886b7049e) (w 0xd2a55ec5010d6d 0x156c2094abf85ba 0x1c4c19086f09583 0x174c55a4ac38e16)) (q (w 0x23e430a88fa956b 0x1c3c1298660958b 0x207c3164ac78e16 0x1c4a40fc7250d4e) (w 0x1ef43374ac9849e 0x64e27d81929597 0x27de34b829313ed 0x1012566c5010995)))) (q (q (q (w 0x1f12567c407063a 0x1f1620580011506 0x3d40788033005e 0xce0ec814b029a) (w 0x3d616f82e51509 0x1d603a83d7034d 0x15f416fc55b0c15 0x2b4628684129507)) (q (w 0x2b4e30784a30c15 0x2b56203828b0805 0x240a553caa70881 0x1e1c3004ad78e6e) (w 0x178c20885e48f0f 0x179627986048bc7 0x132a41ec8151079 0x94c3874ad98902))) (q (q (w 0x1d0c1064adb8e16 0x6ec4c086008e87 0x17dc08c81ba95bb 0x2b8617a834495bf) (w 0x1c12571c8610ee5 0x18024c2c72b130a 0x289c4334ae5930e 0x2ba639585a715cf)) (q (w 0x2bae233846f0f89 0x2bb61998a09037d 0x182430581f30a2d 0x1a52577c411081e) (w 0xe743634af18952 0x116c0204af38ce2 0x2bde1288af5803e 0x6ea57cc64f0d71))))))) (q (q (q (q (q (q (w 0x100a57dc17b07ca 0x2b8c3fe4afd83da 0x5ec2d58afb0ffb 0x149428e87c495c7) (w 0xab431f86b895ff 0x2c061b283f50e0e 0x16aa568c50715a1 0x2bc2581c46d02de)) (q (w 0x2c1635c86b1051e 0x24583c2650429 0x1812584c22f044a 0x5b40dd49819302) (w 0x1c1a586c3e51617 0x2156320859f10aa 0x2b7c08c858f140d 0x21c40e3888e940f))) (q (q (w 0x2c4621a8582961f 0x133a54dca9b0555 0x1802589c06100b2 0xfa58ac5a913ce) (w 0x1edc3ec4b1784a2 0x11de00084770e8e 0xcca409c83d1025 0x21ac395483d934a)) (q (w 0x13043f0883b10d7 0x26963bd81ba8fc3 0x299a58cca090665 0x25d43004b1b8112) (w 0x28140df47f18fe2 0x26040dd49758ae2 0x2c7627186a09303 0x2c7e11486530c6d)))) (q (q (q (w 0x1802590c4dd0c09 0x21b43fa4b238b3e 0x2c962b9886d8e56 0x102a433c8670e55) (w 0xf9c59247cf8f9e 0x1aa43854b25824e 0x1fd640a87f4964f 0x21ba594c1f90c1d)) (q (w 0x1cac1d38b2b8ea2 0x1ea63e187a8965b 0x2cbe08e835b1079 0x2cc62bc80290af9) (w 0x2cce26780250995 0x134a59ac3790e1d 0xa42694b378042 0x2cee2808b329673))) (q (q (w 0x15e259ec1fb0805 0x110259fcb31087e 0xd225a0c4cb1666 0x1c4a5a1c02b0052) (w 0x279c3014b4586ee 0x2d2609381ba968f 0x2d2e25484a50c11 0x18da5a6c6410c51)) (q (w 0x2d4632b8b4f8452 0x10f23e4c7c90815 0x18d45a9c6370056 0x2d5e21c863c96ab) (w 0x264e31a89930c79 0x2d025acc64f0e15 0x2d6e209819308fa 0x1c4c5aec2490cc1))))) (q (q (q (q (w 0xde4098834496bf 0x2d8e0bd85aa96c3 0x1a1a3e6c7cd0815 0x142c35b427f84fe) (w 0x18bc11d864c8d0f 0x1f9c205423b8c52 0x200e40a88028fcf 0xcca595cb2b0e55)) (q (w 0x1f40d74b65824e 0x2cae59583a296cf 0x10024c3c9870c05 0x13543534b698772) (w 0x2b9c2d44b6b855a 0x107425d4ae78e56 0x256620e895896db 0x1ac25b7c4350af1))) (q (q (w 0x85c3154b718c9e 0x2dd604481bc96e7 0x28de0448a370379 0x29525bbc3730e1d) (w 0x1cdc4bd4a5581ba 0x27162f689c492f7 0x29ba5bcc12f14b9 0x1cbc3d84a6f885a)) (q (w 0x2bee2f98afa8f63 0x17924dec3e11379 0xf9c5a445e58e66 0xfde1fb8a3e9693) (w 0x290a51fc5dd15dd 0xf9c5764a438bbe 0x1e1e39b878695db 0x2602503c5ed140d)))) (q (q (q (w 0x17a458a49818bda 0x28de2fc8a3695df 0x26d242ac72f10a9 0x73457d49b58e62) (w 0x1d163a28000962b 0x23a3c7470001 0x1cfc000473d8e7a 0x63a080008e7f)) (q (w 0x832027c755009d 0x1dfc10647418efa 0x1df63c0820c8eab 0x8323bfc7830419) (w 0x1f1c205420d8f0a 0x102e3e5840a8f03 0x1db2395c86f0e55 0x2184027476d90c2))) (q (q (w 0x1d9642b8764809f 0x1d9a3adc83b0eb5 0x1f0c3b44767902a 0x1dbe3e1876e8ed3) (w 0x1f423c1c85d1031 0x21743ab478590ba 0x1e2642e87888eaf 0x1cf23c7c85d0f1d)) (q (w 0x217c3aa473d90be 0x1e0642f87808eab 0x1df239fc8510e7d 0x21443e4477d90a2) (w 0x641a80008f87 0x102a3bfc8350efd 0x20343a2440b906a 0x1f1e40687cc8e8b)))))) (q (q (q (q (q (w 0x1d1a3cec7b70f39 0x9244df47478f6e 0x1f262fb8b488f6f 0x290a3e5c5f315c5) (w 0xc52547cd8956 0x20360e88a068fa3 0x130240ac5f71649 0x27642d68575036e)) (q (w 0x21a44358a271406 0x11b45b6481990ce 0x20ee51387dc906b 0xa3c10786630d71) (w 0x215e55d88518d2a 0x219a42ec3bf07e1 0x11b4574485f944e 0x21be25486b690c3))) (q (q (w 0x191632286471315 0x1e6a4c5c7530f71 0x11ec5a0479b8e8a 0x281e50584c0937f) (w 0x6f2521c16f0f91 0x2b8e2608a4b946a 0x132c574c05d0915 0xa3c34a4b2589a2)) (q (w 0x1d1a5a4c6b10d72 0x6fc5b6c1250242 0x2df63728b5896f7 0x2dfe20f84170f89) (w 0x2dba5c0c3d70809 0x7cc3064b838a62 0x2e1e4c583f4970b 0x2bfa5c4c7b913a5)))) (q (q (q (w 0x137e045808d09be 0x2242738a4b0979 0x2e2e0b78ade9497 0x292a5c6c85f0b55) (w 0x193c5824b8f839a 0x264616e89909723 0x133a5b4c34d16d1 0x71c51b4b9388f6)) (q (w 0x1b0442187de972b 0x16a45148570972f 0x2e6629185950232 0x20925cdc34d0805) (w 0x107431485a71006 0x262c1f84b9d88da 0xc22084d0973f 0x28140dc4ba180ba))) (q (q (w 0x2e961a684009747 0x225d3c1110b01 0xb744d54ba98046 0x2eae36d86c09357) (w 0x7344ba4bad8c26 0x19225d7c5950232 0x2cfa324c7551052 0x20c4d448298a5e)) (q (w 0xf3420249a98ae6 0x1f542134bb1859e 0x193c5aa4bb38e8e 0x2ede28d857c976b) (w 0x2ee61a686db0e1d 0x1d361fa874d0d4d 0x1c4a5ddc41d0c51 0x36c0854bbd86e6))))) (q (q (q (q (w 0x160a06dc1b1035a 0x1f9c2964bbf882a 0x10a600a84288fcf 0xfc25e0c7491065) (w 0x3942a241e783ce 0x18d25e1c5810af2 0x2f1e2188bc58ca2 0x10125e4c08d0e8d)) (q (w 0x10c431a4bcb85b2 0x116422b86b0979b 0x1adc22e86b2979f 0x12f421484ba97a3) (w 0x2f4e16c86b88853 0x1c0438383110dc1 0x2f5e09a858097ab 0x2f6624a84910975))) (q (q (w 0x12ec02480110e8d 0x7c42024bdb897e 0x1f0c40485ce97bb 0x2f861ea821497bf) (w 0x7c45f1c2d9080d 0x12ec024847897cb 0x126413f4be7897e 0x9fe32086a10d4e)) (q (w 0x18a45f4c4150b01 0x1264248866a97d7 0x2fbe3a4882a97db 0x58212bc03904ad) (w 0x116431b4bf194aa 0x10ec2c04bf38c7a 0x2fde18b830297eb 0xfd24efc9df0375)))) (q (q (q (w 0x2b443064bf98f72 0x2ff620e856e97f7 0x5925ffc11914cd 0x6962018163034a) (w 0x300620784571785 0x300e20784311785 0x301620686511691 0x1b12603c111176d)) (q (w 0x28d425e4c098a36 0x176c2ec84129817 0x1df43c882608bb7 0x1e461b984008efb) (w 0xd2c1a483150609 0x303e2188580981b 0x15d2608c34d07e9 0x104a609c5270242))) (q (q (w 0x195431a4c158cb2 0x2f3632a8bcc982f 0x101a60cc13917e9 0x15845614c1b870a) (w 0x307e3278b59183b 0x308620786591585 0x2a32611c3850e25 0x11745614a8d869a)) (q (w 0x1d1c3ec4c25881e 0x12fc5f3808b011a 0x97a5f3c41d1826 0x1b023c7c7410f1e) (w 0x18d2613c8691086 0xbec1a54c298c7e 0x30b61b6870e9857 0x2d12617c3250de1)))))))) (q (q (q (q (q (q (q (w 0xe40b14c318cae 0x126c24e86088073 0x198410886f09867 0x18044f385aa986b) (w 0x2ff62918bfc93cf 0x1b9c616486d90da 0x30de08b81ba985b 0x2f3261cc3cd0801)) (q (w 0x10d431a4bcd8c3a 0x30f630a86289877 0x1e5261fc6eb0e1d 0x160215cc2b90eaa) (w 0x134a3cac437132a 0x157420949958126 0xa400f81609883 0x642134c438882))) (q (q (w 0x2f0a00cc5710ade 0x133a213c40f0856 0x4dc5884c4580b6 0x312607e80ec988f) (w 0x1d223e9c7810fa5 0x18aa625c2b1056a 0x6fa323c6470432 0xc244dd4c4d824e)) (q (w 0x313e20a86289377 0x18ea628c3730805 0x5ec5c64c538c7e 0x315622c84ca971b) (w 0x315e29e81370af9 0x2a5a62cc49f0d61 0xcec36c4a9789ee 0x13f432c8b4898b7)))) (q (q (q (w 0x13f455b4c5d8826 0x317e29e857c956f 0x10d44fa8ae909a1 0x31860938afa95d3) (w 0x2142631c42b1649 0xc5c1804851893e 0x1a3c16786b68603 0x319e149840498cb)) (q (w 0x2d22634c2cf0d6e 0xee42044c5998b2 0x21464288aba8813 0x2d22635c46509a5) (w 0x1c6438b8b2508b2 0x702636c4fd081a 0x31be0bd85ab0ffa 0x1c1a638c49d1581))) (q (q (w 0x1f1c426498f931e 0x31ce2c68604909b 0x18ea63ac23116ad 0x2dba63bc2310872) (w 0x31e621a858101ca 0x31ee07480e11621 0x305a423c7f5108d 0x1a7c1fa4c17885a)) (q (w 0x25bc3dc86050e0e 0x268c434875313aa 0x204e40986a68d3f 0x134263ec4f30bca) (w 0x148c2b8442f885e 0x3206291856e98ff 0x25d2641c6410d4d 0x15d24bac1190a46))))) (q (q (q (q (w 0xe92514c5a71452 0x1e743e749e993d2 0x45c576479d85da 0x321e3a883a4990b) (w 0x1c4a644c64f0c69 0x15846174c8b8706 0x323e3878403191b 0x1f2648c3250e19)) (q (w 0xc8c0af4c938942 0x325e0b885a8992b 0x2264cc3ab0685 0x160264dc02701ca) (w 0xd9446b4c9d886e 0x328604d84ce993f 0x328e0b981770e8d 0x32962ef85dd0825))) (q (q (w 0xd741f84ca78c12 0xefc5c4435d8776 0x127c2664b898ea6 0x32ae2e28aee9953) (w 0xa9a656c0950551 0x1ab41534caf8596 0x32c615f82a68d5b 0x134a417c82f0d65)) (q (w 0x8cc1554cb38136 0x28aa65bca9b196b 0x11da515cc810a46 0xac15544778092) (w 0x32ee13882a29973 0xaa2520c1191481 0x19cc35b4cbd8596 0x10745038bfc997f)))) (q (q (q (w 0x21364268bd4940f 0x101a5eac5030c19 0x330e1698cc18702 0x33161ea837b0805) (w 0x6aa663c2cd1701 0xf542014cc982fe 0xf8c39b89a29997 0x3141268af4999b)) (q (w 0xf5c5f04af58182 0x332607f8cc8999f 0x22668c2490465 0x8941514cd38126) (w 0x335e1e5821499ab 0xa4403e4cd9879a 0x6f266dc1a90356 0x104a66ec16f0be6))) (q (q (w 0x26c0044cdf885a 0x338e10b82aa99c3 0x339621b809709a1 0x4dc673c1390011) (w 0x307660e870a99d3 0x30d65618c35158d 0x26c675c09d0011 0x33be18d830299db)) (q (w 0x33c62bc8c9b0b01 0x33ce31e871d0c45 0x18f431f82171305 0x17b449d49838c6a) (w 0x33de010800899eb 0x33e610782bf14bd 0x2267dc6af054d 0x83c1384cfd81c6)))))) (q (q (q (q (q (w 0x17c5478cb70466 0x12242de4cff996e 0x340e11683489a03 0x18f23d0c7a10745) (w 0xb9c3624d05886a 0x34262158c349a0f 0x14623e9c7d30849 0x21043624d0b8946)) (q (w 0x343e17383309a1b 0x133a688c4350b01 0x11642c04d1388fe 0xc741fc83889a2b) (w 0x1b1268bc70f15b6 0x9431e4bb99772 0x11642684d198046 0x18da68dc4fd1692))) (q (q (w 0x17740c94d1d8c9e 0x85c55f4d1f8c1e 0x348624e848a957f 0x852691c4590881) (w 0x15843044297852e 0x1ac5424d258e1e 0x19643584d2780d2 0x34ae27386a69a53)) (q (w 0x21e2696c1270ae1 0x22c2697c8f703aa 0x22f2698c8dd02da 0x22da699c8e902da) (w 0x1cd44a84d3582da 0x34e627184bc9a6f 0x1f7a58ec7331639 0x1d143c9474b8e96)))) (q (q (q (w 0xa14138425f84be 0x16345774d3b8546 0xa8c02c8ba89a7b 0xf9c46c4ba9854e) (w 0x23126a0c3711a7f 0xc0a6a1c3e707ca 0x226a2c3b70e36 0x156c2a24d4784d6)) (q (w 0x2ea22d9c5b31a93 0x4c41a54d4b857e 0xce41db4d4d8456 0xf8c4814d4f8546) (w 0xa8a6a0cd411aa3 0x14ec2bd4d53875a 0xc5419c838a9aab 0x2fcc21e438b848a))) (q (q (w 0x356630e863c9aaf 0x356e12582450545 0x34f26aec4150c79 0x150269ec7270a46) (w 0xdc0ae4d5f8ab6 0xaac1338a8e806f 0x1394279890e9ac3 0x35962e288c29ac7)) (q (w 0x297a6b3c22b0555 0x1c9c6554d698d1a 0x23042cf888e9957 0x24b42cf889a9ad7) (w 0x35be68a86629adb 0x160a6b8cad10d71 0x17144564583898e 0x9141194d7391c6))))) (q (q (q (q (w 0x35de23684ba9aeb 0x6c26bcc46d0979 0x177e2ef860d094e 0x8526bdc22b0695) (w 0x1c2a6bec37d0706 0x15142be4d7f8c66 0x35944974d818822 0x1b7c32289449acb)) (q (w 0x182c56985e69b07 0x361e20e88c89b0b 0x36261db80e31a89 0x23423f8c7f118fd) (w 0xf2c2014d8b8c2a 0x11bc2338afe9b1b 0x36461da82aa9b1f 0x8541e582f9076d))) (q (q (w 0x364e14d82bb0582 0x1f26cac3ad1ab5 0x103c2f344ab8956 0x359449d4d97881a) (w 0x366e6cb860a9b33 0x4ea6cec383080d 0xaa26cfc57d1662 0x32b26d0cd19045e)) (q (w 0x2541504da38446 0x18da111c2c30446 0x369638f871b0c46 0x1426284850f0825) (w 0x369e01080270551 0x1c5c3104da999fa 0x103c5af4dab8cfe 0x14525afc70f0de2)))) (q (q (q (w 0xa641a14dad8822 0x36c627186029b5f 0x356c154805b04e1 0x36ce1258245041e) (w 0x30126dac6410d45 0x104a6dbc40f15a2 0x18c41514db98936 0x36f604182a69b77)) (q (w 0x28926dfcad10c11 0x11b42d54dc1862a 0x371628884129b87 0xd2404d809d19f9) (w 0x36126e3c2a90686 0x10fa6e4c60b0ac2 0x372e2a28bc3000a 0x6526e6c6570c6d))) (q (q (w 0x2642674dcf80c2 0xdcc61c4dd18a06 0x110424e8b249ba7 0x1cbc4ab4dd59682) (w 0x2b5c49d4dd79276 0x37661b9834295af 0x263630a898d10d5 0x224a6edc5231451)) (q (w 0x22426eec8ed0b2a 0x33c26efc8d70b2a 0x378e0018de18056 0x297a6f2c45d0cc9) (w 0x16c42bc4de78526 0x16342ca889c9bd3 0x229c2c789389bd7 0x167c44c4deb9bd6))))))) (q (q (q (q (q (q (w 0xdbc2034ded9232 0x3ac1824def8582 0x1b4618d86d11be3 0x19826f9c33f0555) (w 0x145a67dc45d19f6 0x18246fac40f0822 0x37ac6f689209bef 0x37e6236894a9bdb)) (q (w 0xd126fdc31b0685 0x2ddc2be8dfd8da2 0x8ac09e4dff86e6 0x15e422c8b3e9c03) (w 0x1adc14982149c07 0x381e02d82a29c0b 0xd241a180e30609 0xa8c1168a5e9c13))) (q (q (w 0x382e10782850526 0xaa2706c45f007d 0x32647044e079c0e 0x31fc42386c69933) (w 0x92415448478a46 0x1342708c24f1c1f 0x346a709cd2319f6 0x122c4ae4d1b881a)) (q (w 0x196c53c4e15881a 0x30de0e28c369c2f 0x1c4a70cc3851679 0x353a70dc57908b2) (w 0xdbc1b4821504c6 0xf3c2014d4f8802 0x116c01f4e1d870a 0x116e2c081630056)))) (q (q (q (w 0x275a70fc10302c9 0x387a4ebc3bf03c6 0x3a42d94e1f86fe 0x324e02b8c928b67) (w 0x33124d9c9b31a5d 0x7dc6614cc583da 0x34be0f68e1c9987 0x33225b1c5f316c5)) (q (w 0x13f46944cc987a2 0x34b62fb8d2c89fb 0x32c263fc5ef18fd 0x4e46bd4e1d84ce) (w 0x2c0e2f88b029af7 0x2dd241ac5f11069 0x17cc4d84b758bf2 0x2ff62f88bfc9363))) (q (q (w 0x2e2a609c5f71825 0xf7c1ae4b8b838a 0xf7e2fb8c4c86bb 0x36c2626c5ed1999) (w 0x1cdc0f34ccd8e66 0x2e662f78b9883cf 0x35a2436c5f110d9 0x83c70b4d69841e)) (q (w 0x25f6396897c9b63 0x26fa637c3e518dd 0x17e452549bf881a 0x2ebe2fb8bae9497) (w 0x25d2514c5ef1451 0x17dc52049758be6 0x360e36e8d829483 0x2e722fbc5f716f5))))) (q (q (q (q (w 0x17e440c4b7b8bea 0x2c063988b009033 0x5025cec5f917cd 0x26c209fc13f000a) (w 0x17bc640414187ca 0xf7e1f383de9363 0x33325f3c5eb1a71 0xc5c6e04c818bd6)) (q (w 0x31be2f98c6e999b 0x2e3a430c5f110c1 0x17bc5154b8f8bf2 0x281e2fa8a069457) (w 0x384a69cc5ef1bb5 0x1cb413f4dc19536 0xbb4026879a84ff 0x169c067811b061a))) (q (q (w 0x31fc36386c10b52 0x46e39486150a46 0xbb639f8759011d 0x376e49d81cb1185) (w 0x632709c22b1819 0x32aa0c6c003000a 0x18745a94cab8a46 0x1854315497392e6)) (q (w 0x385e1c8840096a7 0x3886015863319a1 0x388e48a84e51119 0xa8c703828904e1) (w 0x389e1b484009c4b 0x852714cd230995 0x38b61b78e2b86d2 0x2b64717cd971b7d)))) (q (q (q (w 0x38ce09e83449c63 0x18b271ac40d0d29 0x85c1544e37883a 0x19f41534e398106) (w 0x100418b83449c77 0x251271ece2d042a 0x18f271fc915083a 0x10fc2c04e41898e)) (q (w 0x391636a8d189c87 0x391e116822114bd 0x3892724c0210691 0x198a725c2a30ce6) (w 0x38542204e359c6a 0x393e031873a9c9b 0x28ba728c05f1751 0x19e43114a2f8e52))) (q (q (w 0x18dc5f986649ca7 0x18fc20a8a468ccb 0x395e0b885aa9cab 0x39664a2864112ad) (w 0x10442ad85170c11 0x1e2c10e4e5b881e 0x2fbe5f7864a9cbb 0x24224f3c5c513cd)) (q (w 0xd0a72fc88109ce 0xc6c1a24e6185ea 0xda450d4e638e1a 0x355e6ab863c9ccb) (w 0x399e00184850e75 0x24dc4928c7f1231 0x39ae23685ac9cd3 0x215a736c46d0ce1)))))) (q (q (q (q (q (w 0x1ba436c4e6f89aa 0x1ca439389e69ce3 0x354e6a98a2493cf 0x39ce124871f14f1) (w 0x27a73ac0e1031d 0x39de1548e070042 0xeb4739ce730545 0x353c1e683cb042a)) (q (w 0x88410a4e798592 0x39f613382a29cf7 0x85473fc2210685 0x3a0e1f288ee9d03) (w 0x3a0a742c3b91449 0x302a73cc0e11cf2 0x34fa605c1b908da 0xdcc7054e799cf2))) (q (q (w 0x101c2028d3f1c5a 0x381c0044e878592 0xb246d3833d1d13 0xf941e688ee9d17) (w 0x3a3673c8e8b144a 0xf2c10a82211d11 0x3a2c5128e8d1d06 0x3a2673c82c91b4e)) (q (w 0x289461c8e7319b1 0x2409d826b1a82 0x369c73c8e891a86 0x14041004e738592) (w 0x12b403f4e798a0a 0x3a2e04c80c29d13 0x381616483cb1c09 0x103434687211649)))) (q (q (q (w 0x289433187b71c5a 0xb2435b8e050f22 0x38f2746c22d0442 0x16404f4e3d9ba6) (w 0x1aa47028e8d1a9e 0x381611582210592 0x27c73c817f0011 0x28946a78d4100b2)) (q (w 0x381435c822b1d0e 0x39cc1108e3d1c8e 0xb2469f82a3054e 0x24b45fe89209c0b) (w 0x1c1c4a189531226 0x203c40887ed12de 0x2e644924e8d8e4e 0x227448c89371272))) (q (q (w 0x36646f68e8d0c02 0x1c6c390863f1a2a 0x1a3434786b910ae 0x7c40fe80990162) (w 0xd346a08e2d02ce 0x33645128d4f1c0a 0x8841168e3d1c8e 0x1ca439382a3054e)) (q (w 0x39cc74381c30592 0x8841a04b999a7e 0x38b451283a919b2 0x34fc7398b9904c6) (w 0x16d45524b999d06 0x374a716c4cb1c0b 0x196c5de4e3d859e 0x3a1e38f86229ce7))))) (q (q (q (q (w 0x2a7a746c16f1a79 0x4d41a24a9f85aa 0x165420e8a2e9d1f 0xf3415d8d4e9d23) (w 0x3a4e0038ba89a9f 0x46474ac57d1245 0x18ac413899d0372 0x251438f894b0c2a)) (q (w 0x8b419e80e91cb2 0x2741518009042e 0x255404181670e52 0x2ea20dccd411152) (w 0x25440dc809f000a 0x7f46a78e93054e 0xf3413184050386 0xda45cc82150576))) (q (q (w 0x6e638d836f06e6 0x1992413ca511289 0xbcc10a4d4f845a 0x3a5e15d8c389d27) (w 0x336274cc55d0de1 0xa642004e9b8442 0x3a7e13b878e9d3b 0x10023dac77f0f69)) (q (w 0x232a750c3830582 0x18545a64ddf9bbe 0x3a962b08c349d47 0x31525ddc6151775) (w 0x1c0a62ac66108ba 0x5a43a34ea78c82 0x4543a3416982d6 0x3aae2c487ce9d53)))) (q (q (q (w 0xeda756c4f30c05 0xeda757c3d105e6 0xd12758c3cf02fe 0x3ace01382271d26) (w 0x2c8a75acc4b0f9d 0x31fa75bc7290e4e 0x8c7244eb98b2a 0x3aee22e87129c93)) (q (w 0x1bc275ec24f0545 0x3aba75fc2fd05e6 0x3841a24eaf8306 0x3972760c2fb076e) (w 0x38d453c4e5d8eaa 0x3b0e09b83449c6b 0x3a4a762c22d0685 0x3b1e1a283490452))) (q (q (w 0x2af2764c5010d71 0xb0466a4abd85aa 0x3b360c48ba89d97 0x3b3e1c186570e25) (w 0xe04768c1fb080d 0x3b5617383329da7 0x3b5e1b683770429 0x3b66378855d1661)) (q (w 0x16be2bc85af0995 0x50276dc5f31135 0x22d276ec0890ef6 0x6f40a08edf82da) (w 0x3b8e30a89269dc3 0x3b96484846d1249 0x2cc276fc17b1dbd 0x45c44c4ac19582))))))))) (q (q (q (q (q (q (q (q (w 0x4442be4899824e 0x3ba639789869dcf 0x7760f081dd10e1 0x6c40d5805300f9) (w 0x6c6397898880a7 0xa9a687c3e51a1d 0x3bae001802304e2 0x237a776c16f1159)) (q (w 0x232a777c8930232 0x226644c88910232 0x232e4698d791191 0x35e60e681d11101) (w 0x14e2778c5050d71 0x17e4571453988ae 0x3bce093833495c7 0x2caa77ac16d186d))) (q (q (w 0x73c1f84b2b87ca 0xc441064ef786aa 0x4cc00443118472 0x4ea77dc12f1df3) (w 0x1c001837f06da 0x69c03c85e09dfb 0x1fd47344eff8356 0x341e2918d069cd3)) (q (w 0xfa780c16d1655 0xa5a781c45f015a 0x24f214bc05b00a2 0x12fc25e841d08da) (w 0x2e1e1ab8b869e0b 0x15f2783c2c70809 0xb342024f0981c6 0x3c3620e84be9e17)))) (q (q (q (w 0x3124f4c9e90b55 0x6b2787c295051e 0x1ea44de4f118b7e 0x3c561b281e69e27) (w 0x2c82143c28704e1 0x4c41a44b218b36 0x3c6635d8e089e2f 0x87a5abc22f16ad)) (q (w 0x38443324017802e 0x20c2684f1b8c6e 0x29ce04b8a729e3b 0x295a78fc26f054d) (w 0x1ef43364a578122 0x3c8e04d82a69e43 0x2a3a72ace55097d 0x8ac1544f25813a))) (q (q (w 0x3ca62418c9a9e4f 0x3cae0498483099d 0x2cea796c1770e71 0x193c38644818902) (w 0x37361128dcc8e1b 0x29e2797c16d1165 0x1ada798c9c90512 0x321c3954f338a26)) (q (w 0x3cd615f8214990f 0x75c5cf4f37858a 0x19143154b9f8bda 0x219631f88649e73) (w 0x142279dc5030c1d 0x3cf6307860b0bba 0x2b4279fc2b71a55 0xf5c10a4f4196fa))))) (q (q (q (q (w 0x101c1eb8a1e9e87 0x287e0f68cc5080a 0x26fa7a2c0830551 0x140457c4f4789ea) (w 0x3d2e6628a1a9e93 0x85c1504a1f943e 0x100a7a7c0831e9b 0x27ac0e04f5183ea)) (q (w 0x1c3a7a9c3e5074a 0x183a7aac6e706fa 0x48c39c4f578a12 0x3d6e12c82a49eb3) (w 0x29125eec2c717b9 0xf943a94f5d8e32 0x118422f86b89ebf 0x3ad62748eb49ec3))) (q (q (w 0x33427b1c31d1929 0x64c3044f658046 0x1b8e2a786e29ecf 0x3d6a7b4c7890e81) (w 0x1b6c6044f6b842e 0x3db632c8d709813 0x2a3a54ec3e51539 0x342c2674f6f80c6)) (q (w 0xdec59e4d0b92ba 0x3a9e3968ea6967b 0x19323bdc77b16e9 0x1936315862f0892) (w 0x3cb2254c4a90825 0x3dc63a08f2d82e6 0x100a7acc11f1eb1 0xf943d04f7386fa)))) (q (q (q (w 0x1b0c37186c68f43 0x1e0c42786170dc7 0x1b8230bc7410e92 0x1242d647838aaa) (w 0x1a8c226864a9eeb 0x192e13e82810d4a 0x2e7a351c3850e1d 0x1fe42d04b9f8e6e)) (q (w 0x1a3c60a45a18f02 0x37123c0c6b70d72 0x30563c087f98a16 0x3126e2c11115f5) (w 0x381c6d44f7780ee 0x36a61168d030686 0x1c3c7bcc31b16bd 0x3df630a86c69ef7))) (q (q (w 0x88465dce071975 0x3e0609680089eff 0x18b25a7c253169d 0x154c3704f83842e) (w 0x1a22370c7030e0e 0x124c3444bc19782 0x194428886b89f0b 0x1a2641986888a23)) (q (w 0x1854433882d0ce1 0xc5c18e83429f0f 0x2e162eb8b849f13 0x38227c5c65d0825) (w 0x7e43054f8d8442 0x3e461ab88aa9f1f 0xf7a3cdc79b05e1 0xf4c10a4f938112)))))) (q (q (q (q (q (w 0x1dac0be4f9587a2 0x274154417d8e7e 0x3e5e1568e388ed7 0x1ae23cdc0d50f35) (w 0xacc1fa4f998cb6 0x1f227cec3531f37 0xf1a58cc1271632 0x26c54d43c78f6a)) (q (w 0x3e7e1a787408f6b 0x3e86045808d02f9 0x3e8e149828b1391 0xaaa7d2c2c31b45) (w 0x33645124fa7813a 0x255c7118c729f53 0x1186230803e98e7 0x358c43d84e3110d))) (q (q (w 0x2b760b78adc9ac7 0xa9a7d5c5611d7d 0x3ebe1318fad857a 0x327e5488c9f1121) (w 0x2a465488aab1129 0x2aae16182210551 0x16a27d8c37f0e1d 0x26c27d9c8030ad6)) (q (w 0x3ecc4d24fb5882a 0x2b727d9cae51346 0xd5c43a4add8b8a 0x204c6404fb79116) (w 0x128c28a481389c6 0x22f40b7892a9f73 0x17342e587ce9f77 0x17360bd8fb28b97)))) (q (q (q (w 0x38227d9c17b1349 0xef41064fbd8452 0x3efe3e3835f06c6 0x23327e0c64f0e25) (w 0x33727e1c917024e 0xb447bb4fc58e9e 0x289c24785aa9eef 0x3f1e2e18867130e)) (q (w 0x3f260018005031d 0x3f2e00180050329 0x6a27e6c17b1189 0xfc0b24fcf80f2) (w 0x176408281a89fa3 0x3f4e081815a8bb3 0xe27eac2491c11 0x1d84095403986ea))) (q (q (w 0xdac17b8e8e8257 0x3f5e75f870e8ec3 0x21ca7ecc2e71655 0x1c3a0f4c1e303d2) (w 0x5727edc37f0dce 0xdfc10a4fdd8ac6 0x3f863758fb09fbf 0x23027f1c0470e89)) (q (w 0xd5c4894f919f22 0xe1c10a4fe59192 0x13744c4438786fe 0x78c5c44fe78b16) (w 0xa4c53c4b898e6e 0xa440d44fe98d66 0x30a458e429187b2 0x20ec5b14b1d882a))))) (q (q (q (q (w 0x357610b8d5c9853 0x22ba7f5c51f0f89 0xa4c3594fed8396 0x5e423985ac9fdf) (w 0x3fce14182149fe3 0x6f27fac1cb1159 0x5bc5254ff782da 0x7544394ff988da)) (q (w 0x7dc2024ffb8396 0x3ffe39989509ffb 0x3a3a800c14111dd 0x2f8a5f8c13517e2) (w 0x5b45ba500383ee 0x401e0e388b6a00b 0x402643b816d10e5 0x3c2a797cf2f11bd))) (q (q (w 0x74444a4f0b879a 0x13cc4c4500b83ae 0x7440e5888ea01b 0x225c2cf8912a01f) (w 0x24b40bd88eca023 0x40562cf88eca027 0x77444781e510e5 0x22a42cf895683bb)) (q (w 0x405680a8892a02f 0x406644b8d3115bd 0x248a302ce230c09 0x181280dc8a90b1e) (w 0x39e435b4605a02e 0xb4c0f88d9ca03b 0x40861278bbca03f 0x22a44918b8b1185)))) (q (q (q (w 0x404427189669717 0x40462fd86010c06 0x408e0ea81d110e1 0x38224edc36f13b5) (w 0x32ac48850259f12 0x409e48288b1120e 0x69c0d685630215 0x7c416683fe8217)) (q (w 0x299c50189a8a053 0x26a64c484d510d2 0x21325e5c1f11795 0x138c4c4484d8aaa) (w 0x4006800892ea057 0x1002814c3d72051 0x18f2816c2cf1fde 0x24ba817c33d0aee))) (q (q (w 0x40ce477903182f6 0x30a663c1f1198d 0xf54713407180e2 0x40de0c285bca06b) (w 0x40e64b78e590e0d 0x40f64a8903b90d2 0x12144ca503f92ae 0x300c79489f4932b)) (q (w 0x30ec4c98de516de 0x3ef26f2c665086a 0x15745e14f298422 0x263a7dec43516de) (w 0x35cc47050418c82 0x410e3298a789ae7 0x2132822c20f05aa 0x25f442984e909da))))))) (q (q (q (q (q (q (w 0x19043a981b115ca 0x3d0e6628f42909b 0x2382823ccc50429 0x2b82824c8ad02de) (w 0x1b5c2be4ae1825a 0x2952825c1351d1e 0x3a3c2be815f0abe 0x2d7c7044a55826a)) (q (w 0x15402f81a6a09b 0x2c3457d88b4a09f 0x414e1278636a0a3 0x31cc49150558452) (w 0x2542639c753101e 0x262482bc88d09e6 0x416e2c68922a0b3 0x83c549505da0b2))) (q (q (w 0x417e24180089527 0x247a830ce231311 0x237a831c8a30b1e 0x1012832c8930b1e) (w 0x1027f7c2cf1fde 0x419e05f80c508be 0x28f2834c80f0c09 0xa547444a3d87ae)) (q (w 0x3a2600e8f02852b 0xe921d1c3e50745 0xf941d343a587ca 0xe7e1f2839e874f) (w 0x3c321d0c3e50741 0x17c46bb45f58bea 0x3c0e39a8f3e9aef 0x398a786c5f31fe1)))) (q (q (q (w 0xf9c61b4e6386da 0x3bd61f38ef4986f 0x2c8277bc3e11ded 0x1cb46da45eb8bd6) (w 0x36d61f08f9c9643 0x27a2770c3e51dc1 0x103c7b649e987ca 0x3db60f58f3c9e7f)) (q (w 0x3fe258cc3e71631 0xf945964f9d838e 0x25de3978976965b 0x277a4ebc73713ad) (w 0x1ccc63e45ed8bda 0x31f62f78f0493bf 0x192a5c3c3e1170d 0x17a456e42098412))) (q (q (w 0x2b761f28c868c97 0x1f822f4c5e90fe1 0x17e43bd47e18be2 0x46e1f2811a8ef7) (w 0x3b523f8c3e71de5 0x1cbc2f54c8787ca 0x2d961f38b648bd7 0x204a6e1c5f11b85)) (q (w 0xf944eb48138e66 0x17be2f7884693af 0x2e7a423c731170d 0xb4460a4b8787c6) (w 0x192e0e5864a973f 0x12f22f8c5f11db9 0x103c6d64c1589ca 0x3b56279888c9b5b))))) (q (q (q (q (w 0x222a76ec2890429 0x222443e887f1a7a 0x247c65588bc90fb 0x277a444c94d1256) (w 0x20fc08d49df8c82 0x3adc40787ed0ff6 0x23b444988e11ae6 0x239c46f88e511d6)) (q (w 0x46e2fd8ded07ca 0x20fe2688a6b09a5 0x35bc108836f1fa9 0xd146f8857c94d7) (w 0x24947728a069957 0x16544544a079212 0x35ce08c8b0c9a7b 0x183a6f8c9d90be9))) (q (q (w 0x16f275bcad30a2e 0xbec7584ef380ba 0x2e2e5c5892e9d63 0x3c1643f81cd1135) (w 0x8527eac1cd10e5 0x7144614ff186de 0x41ae0e288bc9ff3 0x3d5a836c1c51619)) (q (w 0x3f52837cf8f0ba6 0x8527eacb0f038a 0x408614583cb2042 0x31fc838c41d124d) (w 0x1d3c77050738ae6 0x139c2fa50759346 0x41e61108c98a0ef 0xdbc16084010422)))) (q (q (q (w 0x24cc5038930a0f7 0x2e8a503c919126e 0x8845114ba382de 0x46e08d88e29447) (w 0x46a83ec2fb0011 0xaec749411b87ca 0x24142c69026a0ff 0x21f46b189e10112)) (q (w 0x16439d81111276 0x63c7e48061068a 0x36bc76083b702ce 0x21f66cc82c720fe) (w 0x238446f8e8d11d5 0xf9443e88e3115a 0x24ea43ecd9912ae 0x255c43e89e1a0ba))) (q (q (w 0x21f616383fd0386 0x3b041a18e010689 0x41626d7ce931b5e 0x24ec6d788ef07ca) (w 0xb1c43e81ed1bda 0x21f60e182bb07fa 0x24bc49187db18f9 0x2224700c4e3101e)) (q (w 0x281c57290270c02 0x2417d83b702ce 0x20c04c8091012a 0x36640e18263054e) (w 0x222408d903c9113 0x37b41a681c30656 0x24b408c85e88237 0x254c49c8921114e)))))) (q (q (q (q (q (w 0x366410082150236 0x46e1b88ded0386 0x25442f290391021 0x7c44ab893b111a) (w 0xd341b88ded0236 0x70c43e8e270802 0x1c84477411ba0f6 0x2782408c3e50bd3)) (q (w 0x46c0e185e907ca 0x17a64ab8401058e 0x37b41a68811207d 0x353c08d85e906e2) (w 0x238a08dd07b0c46 0x23a4472887713be 0x70c82c45e987ca 0x163447148119bda))) (q (q (w 0xf942f4887d91be 0x100415689e11113 0x70c63949538386 0x1c7c4a9895693bf) (w 0x3a0a4a9c401058e 0x36645724a078e3e 0x20440f8871d1bda 0xdc40e18a071276)) (q (w 0x17ba408c11b12a6 0x23ac47188e10b1a 0xf9453345ef91be 0xb744ab81c30bde) (w 0xff468183430222 0x19e452482a30106 0x8b4332871d0c26 0x41ec08d88110e3e)))) (q (q (q (w 0x100474b8dae8237 0x36ba408c1b90bdf 0x227a4a9c2bb07fa 0x248a503c91b0b2a) (w 0x254481d8c739a7a 0x254c200834d1a7b 0x46c0fd907b1022 0x299c1318dbc9023)) (q (w 0x17bc1fe81b91c56 0x204449088a70232 0x46c0fd907b0386 0x22a40b68ade8bdf) (w 0x1d3c46183e51246 0x204647783e51346 0x26924a9ce831a79 0x230408c83e502da))) (q (q (w 0x34f649088a711da 0x7d40e185ef1021 0x353a2f7c11b03f6 0x38c09e4daf8c46) (w 0xff468183431c92 0x353c33c8a490546 0x7ec2f78daf045a 0x85208dd07b0236)) (q (w 0x3a0c4f045ef879a 0x7dc4f04daf99b2 0x333c0e18e831022 0x2782715c95719b2) (w 0x3e2464c49e18386 0x41ec7154e8d845a 0x33644084e2b8236 0x38ac0fa81fb1023))))) (q (q (q (q (w 0x46e0e1907b0236 0x2632715c3711449 0x409e4a589451c7e 0x1ae426a89891275) (w 0x229a81cc98f0c7e 0x2e6481c892117fe 0x85414482a70106 0xb241a6836914be)) (q (w 0x37b454f81c3144a 0x355a5ffc11b1c56 0x346435b863d098e 0xaa410a82891ca6) (w 0x8b416483690546 0x46c54f8bff144a 0x40e683c8cd897ff 0x41665ff83cb07f2))) (q (q (w 0x24ea71ace3514bd 0x2b6471f507ba0c2 0x203449784d5082a 0x4640b6864b1302) (w 0x248c46188a911de 0xa4c71a8e831276 0x37b41fd81c314be 0x2ffc1fc9059152a)) (q (w 0x41e410a464b8236 0x3a3432583d507ae 0x3e02325cbff07f2 0xaa470383411c92) (w 0xa9c33a873a901b 0x26c57080089f03 0x2034115907b1f02 0x297c14983db1c6a)))) (q (q (q (w 0x3d8401f480d9d1a 0x24ec2c689569ec3 0x33344068f819246 0x2a5452f829307b6) (w 0x192c0fb81ed1732 0xfe41fd90591d1a 0x192e08d81c317fe 0x39e456687b70d71)) (q (w 0xedc02c809f0916 0x8ac19c87210d1e 0xa8c153871f1c8e 0x2894713821504c6) (w 0x7f40fd81f5153e 0x39e4428480d8592 0x369c553809f159a 0x381c32e83a90682))) (q (q (w 0x8845318a790546 0xf3466c8e8d1446 0x7ec0fa880d07f2 0x34621a0c2c903fa) (w 0x99c04f8cf90c46 0xaa470389650512 0x16d46df465d8546 0x215c3db840f159a)) (q (w 0x248a42bce790d72 0x1c8c42b8955204e 0x391c116868f0d1a 0x389c10a865d042e) (w 0x7f40fd81f5153e 0x192c5cc83410592 0x348c35c465d8236 0x392404f8acd1cf2)))))))) (q (q (q (q (q (q (q (w 0xa8c1548e070cea 0x2b642078e2e8ceb 0x39e435c87b70cc6 0x38fc0448a4090af) (w 0x248c44688a9122a 0x1c7194a238b2a 0x215c33982a7013e 0x38d466686750456)) (q (w 0x2a5452f829307b6 0xd0432e83f91d1a 0x7d40fd81fd0592 0x100a08dc11b0c96) (w 0xd061608cd91cca 0x101420383cd1fe1 0x28621a0c341159e 0x192e20384031d2e))) (q (q (w 0x24ea1a0c11b0681 0x100c4ab8daf03ba 0x77616382c11cca 0x8541fb83690805) (w 0x2c2a1fbc2bb0582 0x268c45b88e30e9e 0x220232ec88920ba 0x255a33acffb200e)) (q (w 0x3d8c08886750cba 0x7741b8840307b6 0xab416382bb07ee 0x37b4741903e83bb) (w 0xd341b8828513f2 0x2b3c202840707b6 0x2f8420141dd83ba 0xaec16081dd1cca)))) (q (q (q (w 0x101c1eb8ff08cbb 0x77432e8acf080a 0x2c3a0eec11b0682 0xb1c4468811039a) (w 0x46c73284030582 0xb047328403199e 0x26c733465d8236 0x183c70681649023)) (q (w 0xc8c7b1813110af 0xaec16382c107b6 0x7747a183710806 0xdc420183410582) (w 0x35ca0eec11b0cba 0xf944d1874f038a 0x248445388ed1182 0xd047f883d712a6))) (q (q (w 0xdc41a68405159e 0xd0608d81dd080e 0x353c1168e530545 0x774203836f0682) (w 0x2b3c10a41dd8236 0x10121a0c9db0592 0x19761a082cf1c16 0x24ea08dc11b03ba)) (q (w 0x17a438c8d9915ca 0x46c38d8ded058e 0x26a44ef41dd855a 0x228c58a892a92a7) (w 0x26a6320888d11d2 0x26a448d89531261 0x1b6c429874f0e02 0x3fc19487531346))))) (q (q (q (q (w 0x8ac088813d0e32 0x286c17b8343068a 0xab40e185e903ba 0x46c38d82c707fa) (w 0xf9480641dd9bda 0x24e44a788ed1116 0xb1c0e18ded03ba 0x36e20eec11b0e36)) (q (w 0x385439d84d10dd2 0x237420a861f0db2 0x1c6438b800701ca 0x8ac09e8e91145e) (w 0xd0c1a28217053a 0x3bbc6ee82f70c82 0x23a410a88e51126 0x2e2a2f4c3e511be))) (q (q (w 0x17a438c89a30e9e 0x7740fa8d3d0bd3 0xaec16083fd0386 0x397a0eec11b0e36) (w 0x13cc20a8463107e 0x1904353862d09aa 0x20844a88945111a 0x5443a98869106e)) (q (w 0xd0c1a28217053a 0x70c4448a1b05ee 0x197c16383fd055a 0x7ec08d871b0582) (w 0xd0a0a8c95703ba 0x5446a7822d0daa 0xfec08d83fd0582 0x776639904082a3)))) (q (q (q (w 0x239444f8d731171 0x1c6c741465f9236 0x213449d46e98236 0x222627887c6907f) (w 0x255c6f681c3107d 0x254e35d8951128a 0x230c4548d7311dd 0x1d3c4a981f51246)) (q (w 0x70c38d86e91346 0x416c49d49538236 0x7ec0fb89e09353 0x1c6c4a98e8312ae) (w 0x3a0c53349538236 0x1b541a589db8222 0x20c6d4836f1a9e 0x5444a9822d0552))) (q (q (w 0x54608d871b0386 0xdbc4a9c2850429 0x36a456784050546 0x8524efc3f7045a) (w 0x74445449e19702 0xb0415d85e893f3 0x46c38d8151080e 0x17a41a681dc8bd3)) (q (w 0x7763748957128a 0x100c16082bb17c1 0x39944f045e9880e 0x7742f4836906de) (w 0x283a0eec95102a2 0x41ac45146e987ae 0x10147038d3a93c3 0x3f42507c3f7045a)))))) (q (q (q (q (q (w 0x1b6438c8541081e 0xbdc1918ae11a9a 0xb1c1608403064a 0x101c50d8371080e) (w 0x283c30f81dd06e2 0x46c38d871702a2 0x7766f38e3482a3 0x28661648a25152a)) (q (w 0x2e644d1874f2001 0x319c0418a2f8386 0x85452f8289054e 0xb2450c836906de) (w 0x38d41248cba954f 0x28bc51e4ad994f2 0xa241538083154e 0x1c641648ad919f2))) (q (q (w 0x46c0a887170e36 0x369c722834a945f 0x2a9e164822d0552 0x216e42d899d037d) (w 0x44442d870712ad 0xbfc4b2834b1bda 0x2e645538009013e 0xa1420281c30162)) (q (w 0x9c4041863f069a 0xaa435986b71b52 0x8b471282a31c0e 0x1c5c517871b0592) (w 0x2b6242dc11b02a2 0xb245128a1907ae 0x36a2517c7170e36 0x216c1b88a2f0592)))) (q (q (q (w 0xd0a08dc11b02a2 0x3fe4454415196e6 0x175c600841290b7 0x2b4c307860b0bba) (w 0x2c3e0e288b69617 0xd0c14c89ed076d 0x8047498d7b1d86 0x3a5c16082c707f6)) (q (w 0x2dce048800893db 0xea411082a10446 0xf2c74082fb1d26 0x27b420083cf0402) (w 0x2452111ce970236 0x20dc69586a712b6 0x223430a862b12be 0x25544a589451cb2))) (q (q (w 0xedc0c7806112a2 0xd0c10b829d0532 0x1c841568e931d86 0x3a5c08d82c107f6) (w 0x63e11181f503fa 0x40e2111c16f1815 0x192c0c784010796 0x192e52c8cea831f)) (q (w 0x360404f8691052d 0xa8c390822b067a 0xda41008eb10c96 0x98c153840506de) (w 0x256e3908bc28d23 0x138c15380991229 0x85442a82630d22 0x24ec4a889451152))))) (q (q (q (q (w 0xd342f784050386 0x6e4732836f06d2 0x6e608d818f12ae 0x6fc2f7c415174d) (w 0x70c04186150c52 0x25444a589451cb2 0xaec20282a712aa 0x46c10a83cd04c6)) (q (w 0x21a4410872b133a 0x63c1b783690372 0x39ea0c7c71f0e36 0xd240dcc2f31d2e) (w 0x63c1b88e8f026a 0x1b743e9418f8236 0x18ac34184f10026 0x1a9c53386c3169a))) (q (q (w 0x223430a8b211a56 0x25544a589451cb2 0x1d4c41b85690222 0x25440e188691042) (w 0x2d4a278c8671082 0x25544a589451cb2 0x13c460682170d23 0x46c16e82f512a2)) (q (w 0x208450d82c7055a 0x1092278c18f10d2 0x328c31584490faa 0x18544c68b1b010e) (w 0x251c49f888711d2 0x299c4348821129a 0x85c3488425934a 0x13c41a283430222)))) (q (q (q (w 0x208416385690386 0x63c08d8e8310d2 0x10964f0842489e3 0x18ac4aa86151295) (w 0x44421286918c82 0x3e244a28345042e 0x13c4201831707aa 0x286c74188691042)) (q (w 0x46c0c782c70ad2 0x2efc316442592ae 0xc1410b833f01d6 0x544278c3171c12) (w 0x18541f288691042 0x252c4a28e5911de 0x63c200895512a2 0x1a444a841518236))) (q (q (w 0x3a0c4348821128a 0x109409a8349042e 0x255c0c7811b02a2 0x10960fa8b0a82a3) (w 0x1604348c11120d9 0x2d3421284151186 0x23bc80b86151276 0x46c4aa894b1152)) (q (w 0x2084395899d06e2 0x63c741903d10d2 0x25144a88151069a 0xf547a8415192ae) (w 0x1f560c78e82884b 0x24bc45481111629 0x1c643b0888d068a 0x23bc50d82c705ee))))))) (q (q (q (q (q (q (w 0x3a3c16e8f0090ab 0x24ec80b883e929b 0x44455483a2907f 0x2534454906d02da) (w 0x25363958751133a 0x230c0f681f5107d 0x10040e183b9129a 0x1aec4778855080e)) (q (w 0x46c3ea872b133a 0x25444a28151031e 0x15f241fce650fab 0x13ac444485598b6) (w 0x22266b588b689d7 0x44464e8a0d0011 0x20c0449051122a 0x7f40fa9001111a))) (q (q (w 0x21524a6c8ef0386 0x182c1eb85e70a62 0x1c644a6840515a6 0x1c0c62b893b0db6) (w 0x41044ce8853202e 0x8541f2872b0ea6 0x187c08d864111de 0xda41a68151031e)) (q (w 0x20fc3ea836f06e2 0x5464ab8951128a 0x1f566d5829b099d 0x20fe49d8d991d59) (w 0x2cac1d383c304c1 0x1d141a2879305ba 0x21404381110226 0x7ec80088a920da)))) (q (q (q (w 0x1cac3a8899d107e 0x24bc0b881c307ca 0x2c8a41fc8ef1186 0x7f4454893b1b32) (w 0x1c7441f888d03ee 0x1d4c40786670386 0x20fe47783e512a2 0x3a3c1a286911151)) (q (w 0x208441f840309e2 0x230c3958869133a 0x1c5c47783e5128a 0x63c08d89511cb2) (w 0x99c15344f182a2 0x5b40de86918106 0x20fe1f281c307fa 0x19fc49784651cad))) (q (q (w 0xab420282850e3a 0x13544fb85bf0d4e 0x24ec41f860f0c16 0x20dc80b899d144e) (w 0x3d7c81d872b10ce 0x23bc461821507ca 0x63c31089511cb2 0xdc41b4834d02a2)) (q (w 0x54438b84f106de 0x20fe1088f8c89e3 0xf5c42ac2bb0801 0x257e76a86a6929b) (w 0x8541ea8401055a 0x24ec320883f129a 0x3d7c41b81f503e2 0x17a44a288ef12a2))))) (q (q (q (q (w 0x183c5b584048bd3 0x405c1eb893b03ea 0xdc41b78707042a 0x214c2f4834d06d2) (w 0x39644778f5f106e 0x63e278818f12a2 0x63a278c46500c9 0x5464ab81510e2e)) (q (w 0x341468882491bc9 0x41546d4418f9876 0x188c6a7836f0bd3 0x3ca24f0c1510e3e) (w 0x276c68149ed86de 0x2924151808307fa 0x8b46a786230cf2 0x5444f089ed0386))) (q (q (w 0x27860b683a293b7 0x36a436a82c10cc9 0xd2a4f6c22d0686 0x381c36a89f799d2) (w 0x27b41b783fd1a9e 0x54408d89db045a 0x2a0e541850893b7 0x24544468f9d125d)) (q (w 0x2aa64a8894b1186 0x237447081c50445 0x2c2e45688e71126 0xa8c1d6828514fd) (w 0x8b41fb8407080a 0x36a24edc15113b6 0x395258ac36f0582 0x245440788130fb6)))) (q (q (q (w 0x17c23edc6051ac6 0x24944848b2387ca 0x1f6e3ed88e31102 0xf946b1817b1301) (w 0x23a449a89671256 0x1440d785bf0fb6 0x33a418c809b00b2 0x340c1a18e090222)) (q (w 0xb1c0e181f503da 0xab41fb83fd07f6 0x1c7452482a30106 0x276c31186790e3e) (w 0x46c1168b151a9e 0x381c67443f782a2 0x27b41a58a0f07fa 0xfdc30e86d50e36))) (q (q (w 0x46c1168b151a9e 0x318c331415182a2 0x1ae471a87210d1e 0xd021fbce79203a) (w 0xda4665461d9762 0x259e2978d708fb7 0x26064778ff71185 0x174c2ea8db70825)) (q (w 0x8441b78a9293b7 0x283e0b788c293db 0xeac1a24a93925e 0x2dae09a83711c56) (w 0xb241fb809914c5 0x370c48a43f78e3e 0xfdc4a589a31006 0x24bc5498b6b0402)))))) (q (q (q (q (q (w 0x2e64390871f1b32 0x39fa1fbc1510236 0xfe61fc8cd90756 0x192c04f8183076d) (w 0xa9c758822b0672 0xfdc76e81f10546 0x28944068e2714be 0x54416483f9153e)) (q (w 0x1ae21fbc1510c3a 0xa9c1008a6b0162 0x38941448371067a 0x27b452f8ad91432) (w 0x2dcc10043718592 0xda41158ec31d1e 0x85415182a7199a 0x297c1b8868d0ce6))) (q (q (w 0x46c1fb82c913da 0x259c2be437182a2 0x2864712833d14d6 0xb244f68a5f0e46) (w 0xd140888a6687f3 0xa9c66683690106 0xfe46b48673042a 0x27b452f8b9906e2)) (q (w 0xfdc08d81510592 0x14bc2c143718386 0x1ae44e184130a2a 0x3894153833d14d6) (w 0x33e44a682890d1e 0xfe6164872315b2 0x8522c1c36f107d 0x7c41fc868d206a)))) (q (q (q (w 0x160c52f837103ea 0x544164811b07ee 0xdc4633834086e3 0xb241fb858314be) (w 0x14c42be434182a2 0x1ae44e1841306e3 0x1a3c712833d1ade 0x28bc56c836f19f2)) (q (w 0x46c1a087170e36 0x27a1a0c1510592 0xfde7298d051a32 0x27c1fcc53d188d) (w 0x2c41fb8aa70012 0x3b7414286b7080a 0x2c546d48369042a 0x8b415182a91c0e))) (q (q (w 0x46c0a882c90682 0xee412c83a08237 0x247c2c6893482a3 0x2e8c75c4341929e) (w 0x160e43e88ec87ef 0x2faa30ec2c1080d 0x228458686150222 0x18ba325c889114a)) (q (w 0x146c20a86c7157e 0x2d4a406c57d0b02 0x85c547487d842e 0x259e58688b89113) (w 0x179250cc2fb1d85 0x10545a645e583aa 0x36a41798a1a945f 0x257a535c22d0686))))) (q (q (q (q (w 0x2a7e4a2895f8c82 0x2032553ced51311 0x8847034abf8c2a 0x2dae0488f1e962b) (w 0x28825b9d0172079 0x138c2fa4a21826e 0x30c03782029703 0xd944544b8b818e)) (q (w 0x35425dfc9031747 0x2efc5b94beb8236 0x236a5b9c11b17d6 0x46c5dfc3e507c6) (w 0x133c147869697ff 0x121404d82a71b56 0xee41db469784de 0x3ebc1568e9310c6))) (q (q (w 0x245452c8b130f6a 0x2a9c81584d50122 0x9ac08d89030362 0x29a41a6903c954f) (w 0x2fac5b98aa70012 0x254408d890303ae 0x2a9e09a8abe94d3 0x25144aa89a91296)) (q (w 0x219c42085fb0e3e 0x240a55fc8691042 0x2afc5344c0b83ae 0x29a638d8b7317d6) (w 0x83462583bd10c5 0x25f42aa87c70f9e 0xd7c27484ed128a 0x40f40d88ae506c6)))) (q (q (q (w 0x2efc48188ef03ae 0x25f64a8811b14d2 0x2afe1a580eb1819 0x10544348821104d) (w 0x15f455f82170b02 0x2efc2c68923026a 0x29a408d897d16e6 0x35048254a6992a2)) (q (w 0x85c36b834a988f 0x2514434882114a2 0x4d42be8581082a 0x25f42c68923188e) (w 0x25f64a88b7314d2 0x23cc44a8d411d1d 0x249a534c58d0b3e 0x241a5b9c8e51f66))) (q (q (w 0x3a52623c8dd1f66 0x2bec6b64c5b8b1a 0x318e0888135202a 0x69a633c1111349) (w 0x75c7f64c7383d6 0x33a60eb88f09997 0x23c2675c1d711f1 0x34ee47d88f51cd6)) (q (w 0x1d647f384ef011d 0x4843a3873f0f9e 0xef432247598022 0xd9478a835d131e) (w 0xfd269ec7530f72 0x28c27788631f7e 0x302051c7530f72 0x447f144ef8076)))))))))) (q (q (q (q (q (q (w 0x25f44ab4d41841a 0x3536183821492fb 0x16a2101c20320cd 0x4444d18803176e) (w 0x20ec6bb4bb7934a 0x2cac08889909077 0x26461f289a5170e 0x390a6b5c41d1221)) (q (w 0x1f126b6c545081e 0x26c409281210836 0x25144918d8198fe 0x2b942e085c312aa) (w 0xf8c4d187f50086 0x46c48185fb1352 0x2026d7c92f0e36 0x32bc15f808189ee))) (q (q (w 0x26c52c84cf00ca 0x9ac232846d11e2 0x203409a88949b73 0x1ffc2cf88231086) (w 0x36e42d589e71002 0x23ec30a85c502de 0xf8c47c88ff115e 0x2a9c45d480d8e3e)) (q (w 0x5bc44788b9117e 0x35945728bb70b3e 0x203443488211086 0x36bc4be811b0e3e) (w 0x279e0318c44901b 0x3cd2622c091195d 0x22526dcca590f6a 0x23e447f88fb154e)))) (q (q (q (w 0xa9c1108f349bcb 0x44453380830556 0x103c6dc843e9bcf 0x379c2be85810a8a) (w 0x1c4be811b1aa2 0x20341358eaf1b5e 0x1e72406c92f0e36 0x309c36384450dbe)) (q (w 0x1854291856f0192 0x248c4aa89450012 0x6c42e085c31296 0x210c4d187f515ca) (w 0x148c7be479d90d2 0x36e614c8e349b5f 0xe542fd89a90f39 0x203438f8beb0656))) (q (q (w 0xfd413e83f08f3b 0x1ee42e189551b06 0x1d4c572898f130a 0x23fc4c688fa9353) (w 0xab452d4de791f2 0x10546f3898b07ea 0x85c2be85810a66 0x28641a681371856)) (q (w 0x4dc61582211ade 0x1c7c5f5879d0012 0x1c6c406897d0236 0x35ac4a0479d925e) (w 0x236a406cc7f0ae6 0x111457f498b9f66 0x25042b985710846 0x35b42be442398fe))))) (q (q (q (q (w 0x1d663ac81409283 0x1fd43a78d8111d6 0x2b942e185c11346 0x1d644724a5b8086) (w 0x17042e1842314b6 0x2b940d8874f0fea 0x248c2c680431346 0x3ecc58088928847)) (q (w 0x25bc08881351316 0x13543a987b910d2 0x263445c47598362 0xc640d788bb117e) (w 0xee41a68345060a 0xab46f3886307ea 0x13441538057082a 0x26c4f38217099e))) (q (q (w 0x13543ac8941181a 0x2b940d885bf0b8a 0x1d4c3dc8423000e 0x3ba42e186448eb3) (w 0x279c10a84d5060e 0xab413e82a704ca 0x18b437f8b8707ea 0x1d4c3dc88691042)) (q (w 0x3e6a37fc09b0b2e 0x1d2404788bf86c6 0x1f3c1de83bb0eae 0x3f1c4c88011143a) (w 0x23945b9817b0282 0x12c410b82210dfe 0x37944a08c0d082a 0x165c2cd8c630b02)))) (q (q (q (w 0x210c3dc87590b3e 0x21a43a9874f1042 0x108c02180071346 0x46c4be879d17fe) (w 0x16344089060811f 0x170c05144239246 0x23bc44690010b82 0x2b940d8874f1206)) (q (w 0x1ab433f40a39346 0x9bc242809b099e 0x4d480b80a28d5b 0x311421186ad1282) (w 0x18845ff808f04de 0x1c3ce897d0236 0x3140f588a8811f 0x244165806f1a7a))) (q (q (w 0x17042e18d9909aa 0x240c57281b10146 0x108e1f285fb128a 0x19143a483630dc1) (w 0x1f3c1de83bb1096 0x25bc7e389910816 0x2514481886902f6 0xf9421185970b36)) (q (w 0x25f435d811b11de 0x2c52047c08f0f3a 0x127c55d4423858a 0x1b8659284cb081a) (w 0x38fc26880990145 0x13544aa89b1082a 0x16344d189890fea 0x46c3ce8923177e)))))) (q (q (q (w 0xd345708caa8dff 0x240c69e89a91152 0x2b942e085c3128a 0x4dc08d8e8311de) (w 0x1d241b187068eaf 0x223acc6df1b06 0x1e7404786ff0eae 0xafc34686b48eaf)) (q (w 0x26341b588e7042a 0x23ac80a83e3132e 0x1ad620a88db11ca 0x9f41cc8fc70c89) (w 0xb8c48183f507e2 0x165c31686f70d8a 0x210c41087530f72 0x46c4a283e510d2))) (q (q (w 0xd3409b8581082a 0x8843db86b512aa 0x3ac55f8ec3042e 0x316c2c0851b0a66) (w 0x1bfc00481370eae 0x25f4047879d0236 0x20c7bb82148c8b 0x40041b5837503d6)) (q (w 0x22a409683450146 0x170c6cc84d51a7a 0x2514481874f0b82 0x17ec4d18ae51312) (w 0x46c00482ff07ca 0x23c32288ef12fa 0x6b58f3a 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(11,1324114368224616471),(12,6937391252185562137352696987500616),(25,5679292589441038684265956960772106),(27,7416311777694326096007),(28,6752269527285920612497),(39,126033247002113479417102347),(41,544755279439118145865691332752),(56,62870636653077122505597064),(58,58337054090517623562469515),(64,72845492303143909704466573),(71,22655840261083459423115578402375523199379122642976),(81,2431042594405105089098776691164173162863116320),(109,544757697290793403921059741836),(122,17833685210871661313736710),(133,465519862336850895076083253388),(141,1116998822741934174),(149,118477903405421912725274630),(159,117659959230615),(160,1288079525166710798),(168,1414234198319259698),(180,224852074258438),(190,27202970889757340920266758),(198,102265051635847),(199,74962330121229603585056975),(200,119859250954395),(201,123709286916303),(210,8154330176473512747144),(216,36573585135079581041541152),(220,7121285486749557350567),(238,74962293200719306162569384),(243,96717644530288698296041497),(244,702640713217089569),(257,37222278540427220030974444614789988486),(260,911232676960712175905661231149),(262,222104838832168),(273,2170450587824128617940608870432782),(285,891425031574052344718489616454),(299,70124486732194071539032209),(303,2140020494574620327942),(319,7464226349789387355817909219360840),(323,1053944578862850186),(328,4462605538907061055616509398958228),(330,130302598029450),(331,71333560143779537324466315),(348,4132304886632550826000),(367,123709354041504),(374,2877773149089082458118),(384,851282596369686674),(392,1819518574713471015),(416,9150666047630171045977),(430,96718788228419618550841369),(440,133605092925590),(451,136901614207129),(453,1116998273120755879),(454,1116998273120780440),(456,1116994424628682904),(463,11584825526706189451290),(464,1414163272303001642),(465,1414163272303001626),(466,1414163272302936090),(467,1414162721943142426),(483,2250764014361208225820),(495,1288077325875019790),(507,20106906146111506177694160173532364814),(508,8966158069548157690003),(516,869295894964731965),(517,220457719136328),(529,132503433453707),(530,1013416031379955869),(531,1089990971021189321),(532,6775131975356348764950071230414920),(535,936862535436583047),(557,532369833679273989024039223440),(560,1049431081818857606),(571,32039412254177976394047494),(576,8892389113150192607367),(596,130306960687304),(597,995390085313699978),(623,279801955150999487070983520271),(629,1824019977129828369),(631,62871558931738411075223692),(632,6272586617478584557643),(638,1121528814205788361),(644,123709286916241),(648,1085494517279621265),(668,1094495120404390089),(705,9150593984536695742522),(720,36271058496239748084465688),(727,8154447287109476278470),(729,133055739748507),(741,1837521980522823709),(742,2596388618048186549767325765558304),(748,66196547657538609962229900),(749,121510733349021),(751,8301958174457740894356),(753,123160135155868),(754,12987016787982040104977),(756,1040455771086053545),(757,12987052816778052313120),(758,316941969902744236751417720854),(759,14428987415),(760,38688983890908008111407121),(762,12322888959833724805134),(763,123623216985053249566523402),(770,7140022261010161706786314215211040),(779,7504788693721075031186426613301288),(782,106115221495968),(802,22655974081894020179768049576948098104879020204064),(803,13208413748962376736809),(804,33853797224871843798024232),(805,17979372730643944007965138660545620027434573257322845438214168),(806,891425031574052344718489354278),(814,1117025211692540064),(815,5801338663746843256998559864307744),(818,9150666051479267508390),(826,123155772473377),(835,1085497266327126161),(836,1837530227933806636),(840,129204428840975),(843,1080993118621917323),(847,21270102383924464616588045829473239072),(849,136905573802137),(854,1085496717980852363),(858,22655840261083459423103197188335577469613909934112),(872,134704335896755),(880,614091105900292572028834799814),(881,112443752355270242096021554),(884,106114483224733),(889,136355885252793),(902,1121530463808970936),(917,237503102304318),(924,213856219643910),(925,8486466158039661658246),(926,216055242899462),(927,218254266155014),(928,213308745809960),(929,34456525915544702910005266),(930,222652312666118),(931,224851335921670),(932,224853617901608),(933,1508763056686546982),(934,2596428235151315392007591835336736),(935,3514655),(936,3547451),(937,227057741840446),(938,216057524879400),(940,556764430663728375336371690966569271697452),(941,3481873),(944,1094492919233421465),(946,3449113),(947,3514649),(948,3547417),(949,113811265994887),(950,3416349),(951,3547421),(952,3383583),(956,9150593972441799458873),(957,4722722301327215640593),(958,3910943954999190028298),(959,220455571390504),(960,9187564032779745624237),(961,1675403390463221812),(962,3187015),(963,1967626492090138453476072975892512),(964,3186983),(967,2140056523923073073162),(968,1121502422705299632),(970,118211460325511),(971,3186995),(973,34456525915544701768908806),(975,3383607),(976,18136064262251954405949466),(977,3449143),(980,3547447),(982,3416379),(984,13872496542762679066649),(986,113810863366283),(987,136355079839911),(990,3481963),(991,2892097),(992,3547457),(993,218258695880776),(994,3099395317538511470598),(995,222656742391880),(996,1288077325875019802),(997,3394610777814538125334),(998,68010231737543660301041803),(999,224306009833544),(1000,7896143326083057901707),(1001,25995004526041467670028294),(1002,71335294362920042194616497),(1005,869295345544462493),(1008,38688983890914605919617038),(1009,3514703),(1011,34457559077345613054541842),(1014,3383639),(1016,1396163716999208998),(1018,3514711),(1020,132505379938449),(1021,3383643),(1022,2842911),(1025,3514715),(1030,6937183316948720518830955654995990),(1032,1058472370632253579),(1033,34155991763780352463994912),(1034,576509136654090295),(1036,316940156329556390618482655294),(1039,279805884750263087619675389990),(1040,3449191),(1041,3481959),(1043,13208904651218371526694),(1044,8486488680436583743688),(1046,3416427),(1047,1085495065357688974),(1048,129205166981262),(1050,100949254004974105169363023),(1052,12684992654),(1053,12802522322347705884742),(1054,38689094494807957900247062),(1055,1089973376754573481),(1056,3416435),(1057,3449203),(1059,4464535439940503601184),(1062,21270102386405180730519206564052058144),(1064,74962293200719307437859016),(1066,106115490054317),(1067,557128634464950065476003823750),(1069,10470228001),(1070,792320313167227029267520159773),(1071,190773858123838),(1072,38689574245281106435366974),(1073,38689094508322055652769824),(1074,132502963200105),(1075,228707009282110),(1076,230906032537662),(1077,233105055793214),(1078,316947410474810426097557692478),(1079,1085489020191482032),(1086,13208620921142909927527),(1092,1053944576916668455),(1100,117659959230487),(1119,792320315233275877970132860945),(1125,6774904225824438227951665614864398),(1184,599232500292500697545736077446),(1190,106115221528733),(1193,103915929821352),(1196,100949475365906288218857546),(1197,1089989321552347323),(1198,113813011112078),(1199,911167394966457489529921871920),(1200,2629919),(1201,9150621011629736509529),(1202,1085491219147366566),(1203,708171221461708928260222746646),(1204,113813212446865),(1205,2941215),(1206,316941062212147251711582584846),(1207,3449209),(1208,1008908577555570715),(1209,73450914556265487358607560),(1210,284753715345052500267993604110),(1211,299616551934922587820161171488),(1212,12987084341976047943712),(1213,1585320401054597185),(1214,614090803521052000414520320094),(1215,1035947773545725979),(1216,86445058993854629022007310),(1217,38386042693122816755359914631568482326),(1218,38690090862203211029659704),(1219,38689205319407381120532512),(1220,38689205319405182097276960),(1222,316947410622438425180156444710),(1223,38690090808160015501213752),(1225,9150666051479267770566),(1226,1058459725174284427),(1228,1053962173196869770),(1229,116562259992721),(1230,3547423),(1231,4021867631414115401768),(1232,101167351906439),(1233,235304079048766),(1234,4722789855321626198038),(1235,8855139778499468304443),(1236,2698703250069875007821684770039990587541094432),(1237,101167351095319),(1238,118210788794503),(1239,102266795728959),(1240,12618090910408166268998),(1241,123158188392481),(1242,68457696234288978104637167672406442016),(1243,8043712770668483002454),(1244,1013423728900579470),(1245,34456489031063754745643026),(1246,11437526296992653131814),(1247,8486488679886492393677),(1248,132506722082992),(1249,118211527385238),(1250,1288082823433101326),(1251,837771247731761298),(1252,1121528814205984944),(1253,191870416814152),(1254,127558852821175),(1255,106115288629401),(1256,132506252337312),(1257,96718788228420168709439520),(1258,3514721),(1259,240188780772685950386870550557),(1260,3481935),(1261,8892384612849502888155),(1262,132506252288160),(1263,127006546518176),(1264,1414163272303001629),(1265,986374640459989126),(1266,707150362641645626),(1267,114363102224523),(1268,232760536037143348928926007322),(1269,2580767),(1270,8892199940522950074524),(1271,102814874558598),(1272,7121280983149728497820),(1273,1013431426891784399),(1274,1040449725382910154),(1275,968374537145335946),(1276,10201341985),(1277,1753183),(1278,14362984543),(1279,86744670587742212663328790),(1280,10588710352276196474902),(1281,3449175),(1282,2810143),(1283,8486466127797655748697),(1284,2547999),(1285,2810191),(1286,96768634241163),(1287,10469728283),(1288,127005875388566),(1289,9150593984536427307062),(1290,2892119),(1291,106114953126060),(1292,968376736571383955),(1293,12953485489),(1294,213310893555784),(1295,12953297049),(1296,120410953146515),(1297,38219645824548753483384483478092644377),(1298,132504104698040),(1299,3416411),(1300,27808651550416138681237526),(1301,34760011924706101771681818),(1302,136904835915888),(1303,13208765039629923311714),(1304,123709084794958),(1305,12953460848),(1306,2744607),(1307,24181431293142290527371281),(1308,7932928698149116207240),(1309,1121520015226888345),(1310,1085473624679514269),(1311,1080987619922919581),(1312,26599578080276728229601294),(1313,10551947485560401297437),(1314,14631485535),(1315,127558852591799),(1316,127005875323022),(1317,34155069322977379728179217),(1318,85766269542459),(1319,136354072559711),(1320,13208413754460270542886),(1321,8634085096041432768608),(1322,7932928714642596003993),(1323,102816149545099),(1324,113812004274315),(1326,118211795402899),(1327,9150670557827942449320),(1328,134702658117778),(1329,106115154387086),(1330,1035930179346415643),(1331,4722789855321626165262),(1332,475424290009419273973805875263),(1333,1040437629345530039),(1334,3481969),(1335,1085494517682479240),(1336,1080987070167130256),(1337,1040445877024596103),(1338,8634058125027579117706),(1339,130307833077932),(1340,1085496168627437740),(1341,8892384587557446713513),(1342,7674750867052342616200),(1343,851282596570955932),(1344,113812742193233),(1345,8302003221998886633617),(1346,1918659564040838266886),(1347,113643749955256794804297784),(1348,1058466322848465038),(1349,1630414672786972770),(1350,824250001340702771),(1351,1053944578527314058),(1352,1116998270905163831),(1353,14631010331),(1354,8892199940523017183388),(1355,132505379938511),(1356,85222285721734),(1357,11409891470),(1358,11585073225236054728730),(1359,911193387461906544011992899632),(1360,13355960682153647882282),(1361,123709756661920),(1362,132506252443855),(1363,916183835864961107283762045031),(1364,72544183235002225487118398),(1365,100616656527502),(1366,118211393167510),(1367,8302003220902328230038),(1368,1040449725315760270),(1369,968390482010407111),(1370,123709890977992),(1371,1085485721589465289),(1372,8855301946026721869968),(1373,9150670557827942711496),(1374,8892393616749014556841),(1375,8929174493463661822102),(1376,995413728840712327),(1377,136905439903956),(1378,8634112159971199967296),(1379,1121530463741853896),(1380,136901547139241),(1381,1914089222441615402),(1382,1085491219147604166),(1383,106115020226720),(1384,132506252378321),(1385,15101173920),(1386,106115221528736),(1387,15033958529),(1388,74962293200719305961242796),(1389,16712106153),(1390,4722789854223926640666),(1391,10551929457416452915225),(1392,828762948898070675),(1393,23879015370797896138178574),(1394,38689205319407381657403424),(1395,38689094629935189986885658),(1396,70730683825120790760251596),(1397,27506161805062804009533446),(1398,28411823044005510519111694),(1399,316941969902793790644325449754),(1400,130307833176236),(1401,7505387856700126030729720984199195),(1402,62871485144761566481203340),(1403,109413823348873),(1404,1121528813870252208),(1405,1288079525166710806),(1406,869298094524833945),(1407,27506272503542194532073478),(1409,12765628834750780792861),(1410,1085496168627806416),(1411,98967523491979),(1412,1040430481446068370),(1413,318540521079520479959828728645218772107278),(1414,10551960980964577091606),(1415,1008892084880678937),(1416,1040449725517127830),(1417,114363102093451),(1419,900821639964467334),(1420,3209985700644520198170),(1421,38689094571372448556695569),(1422,911193692718559914615343013959),(1423,1085494518957400233),(1424,13577348635934797389872),(1425,4722776353870404911121),(1426,8634058125577939419334),(1427,1121530463809020113),(1428,123709018022033),(1429,4722789854223926706202),(1430,4722789853673566847002),(1431,316949223531480426020239458329),(1432,14430126215),(1433,114363102478471),(1434,136905573720217),(1435,932356186828890247),(1436,932356183674699911),(1437,1085491219147604103),(1438,1013416031648391321),(1439,1035946125889749192),(1440,8486466158589753508040),(1441,109413756493959),(1442,136904768413865),(1443,104879037654952797627088928),(1444,1085496168627699916),(1445,15906644173),(1446,13208413754460270772294),(1447,1040455771153162409),(1448,1121523315976364201),(1449,13208386729564038815782),(1450,8560329705974331457736),(1451,127008761307271),(1452,136905574195431),(1453,71032878418060948539039944),(1454,1080992019110232231),(1455,75264561576132708304060583),(1456,1121496924475826311),(1457,1558296054712582203),(1458,1396163716999209010),(1459,4462635249165255837419295248351370),(1460,106114683740217),(1461,129204428611723),(1462,224855966539786),(1463,127008023134415),(1464,1121528814205984976),(1466,10551893428619433951249),(1467,136905573802167),(1468,118211795427475),(1469,2170475350252355925755882562535503),(1470,1121529914053157077),(1471,26297235985448724523532298),(1472,100949475365906288218857486),(1473,1094501717474189519),(1474,1013430326641533073),(1475,53330676514872),(1476,29319919406308679481688093),(1477,4543774792309250173201555955736712),(1478,38689094629935189450014779),(1479,34155069322977379325517841),(1480,9187564044875917402320),(1481,986402681496641678),(1482,24181431293142290326044689),(1483,1508769654561849426),(1484,16174817343),(1485,106115489857593),(1486,56831271429371022594851252093598687308),(1487,1121528812594897041),(1488,69521130771167260804972683),(1489,83571004416057),(1490,106115489988665),(1491,14430027799),(1492,96768433021074),(1493,1666466560019808338),(1494,1666466567536140370),(1495,36573216146140613979545614),(1496,1085473625619144864),(1497,30830486416546749686562822),(1498,75264524642109967228846280),(1499,532352905987343453395267878938),(1500,13651712074079705440306),(1501,108203104088588605979287631),(1502,136904768495799),(1503,12886425663),(1504,4132561606655254822952),(1505,1089990971021230278),(1506,1085494518957547718),(1507,1085494518957662409),(1508,1842015679511912458),(1509,1085473625686122641),(1510,9187573052624927908041),(1511,132506990485703),(1512,132506990485680),(1513,1085495067505336465),(1514,1013430876330262673),(1515,118210789040281),(1516,12322848430735546228806),(1517,1012735900909727103666564030482),(1518,106115489833105),(1519,3431499767861029175324),(1520,869298643475431581),(1521,1085473625417711761),(1522,1085473625417687185),(1523,12322934001327489499150),(1524,14429634631),(1526,1630361895557636173),(1527,36271648864101102147436584),(1528,64987585052536518210691208),(1529,127008761258150),(1530,127008022642823),(1531,1089975025887764626),(1532,124524082079557739037982752),(1533,1085491220020101280),(1534,103367400792108542938767439),(1536,1089990971021205705),(1537,1089998118048161993),(1538,1085496168560591049),(1539,14429085719),(1540,1666466566462398514),(1541,12885696545),(1542,8929061901822569136274),(1543,127008023060630),(1544,96720891440974097103061024),(1545,1540294300318351379),(1546,100948885029553636389298190),(1547,1121523315976560841),(1548,127008022913159),(1549,1121502421899804825),(1550,136905439903965),(1551,1121529364297343197),(1552,136905439977673),(1553,136904768495769),(1554,136905439715529),(1555,38689906390261073732845630),(1556,1508756458811506747),(1557,842273746773524627),(1558,136905506611381),(1559,134706416484541),(1560,136904701305001),(1561,15101173963),(1562,9187568551774012473544),(1563,10551960978765352484889),(1564,869297544769175725),(1565,1044962122311327951),(1566,13208386729564038815814),(1567,136903493353653),(1568,134704336044232),(1569,69521130735134064464044180),(1570,132502560841867),(1571,4422075381112023131038135575904278),(1572,64383048328715367900954771),(1573,1842034374364004401),(1574,28723388481),(1575,1612398074985767010),(1576,1121502422705299616),(1577,127006881923177),(1578,8855486620551492485288),(1579,133605092679827),(1580,1085496168627699915),(1581,945838393240854617),(1582,9187564044874642219212),(1583,133605092409491),(1584,10551947485560669921312),(1585,47524931426699291824819364668900057120),(1586,1085481873164476589),(1587,5571493222693795528730),(1588,1085481872359006368),(1589,113812742193227),(1590,133606837706953),(1591,3394610777814538043406),(1592,121510196502728),(1593,56825306493165181198278796),(1594,1040455772629557383),(1595,1044962121035997319),(1596,127008023109779),(1597,1040449725315375251),(1598,827014676888993628745944915982),(1599,12618090910408166268950),(1600,12987016787981905813536),(1601,111225898316026437949849648),(1602,28411823044005510519136270),(1603,11437499272096421175318),(1604,1121528813870399686),(1605,136904768495785),(1606,134706416558269),(1607,9187568541326168752288),(1608,1121523863249158325),(1609,111611974123661),(1610,6973698021710187667606),(1611,104575551798932480008347677),(1612,8929075413172348158118),(1613,116009685147786),(1614,118211392749703),(1615,1116992773347090489),(1616,114363102478475),(1617,224854087524358),(1618,123709890822301),(1619,123709018407069),(1620,8744693553474032943246),(1622,96768164503687),(1623,132502560841870),(1624,132502762373262),(1625,113813011087499),(1626,8486322022508338987142),(1627,1035927981263011974),(1628,109412816633991),(1629,1053944579198648486),(1630,132502292406414),(1631,1085496716772638891),(1632,869291496448458905),(1633,106114214731921),(1634,106115020071065),(1635,106114483200145),(1636,8117409665079062012051),(1637,105563586043937),(1638,132504104640691),(1639,106115557032093),(1640,1049465169229701254),(1641,932325396946477190),(1642,127005405561001),(1643,869298644482097320),(1644,106115557187752),(1645,544755278406032920444406988938),(1646,10551947471814962421774),(1647,1040448076048335047),(1648,113809252540550),(1649,11409670183),(1650,968388282986668167),(1651,968374535333232778),(1652,927847082864787489),(1653,1035933474257379361),(1654,13892731023),(1655,1103514961828012178),(1656,118210788909194),(1657,1089998118115131558),(1658,1835103),(1659,83022926962826),(1660,1117025214578606253),(1661,8597218681173321253006),(1662,98416425255046),(1663,70730646787499309766131846),(1664,579422437386256546727319519370),(1665,127005942538390),(1666,1040455773166624934),(1667,111829918476942290041921591),(1668,616567288431679163471442337991),(1669,72543814313632103021019278),(1670,1878064824006098994),(1671,11437499272096421175334),(1672,127008023109782),(1673,936862535705018507),(1674,128107534688406),(1675,9187577530932499062936),(1676,127008760782983),(1677,1085496166949920910),(1678,1121528813870399654),(1679,1013431426086076573),(1680,1053963823470960778),(1681,1049465171377447046),(1682,1121520016569270456),(1683,15717511525130361974661126),(1684,1121528814205796553),(1685,111225898279992691517685777),(1686,1540279456911474743),(1687,1121502422637977753),(1688,927843788289327131),(1689,1080966175620202523),(1690,1008892084880891931),(1691,16107184193),(1692,34760011924705551143452694),(1693,7018293144695921616952871096942618),(1695,1491007),(1696,15717659162145441464860687),(1697,12483739711),(1698,56826413423925238221193362),(1699,102815814008966),(1700,1089992620489990290),(1701,1085462629361868946),(1702,11544100917),(1703,9150666051479267631272),(1704,1572927),(1705,8892199941072773054630),(1706,986406529182908563),(1707,8523413693231168536710),(1708,1094503917571063974),(1709,12416532649),(1710,127008760193063),(1711,995415378779332754),(1712,837764649587949706),(1713,1080977169931051089),(1714,119857237205085),(1715,100616723611783),(1716,9150670557278186635437),(1719,9150634525731381903510),(1720,1085495068646342832),(1721,86441664482177448709169177),(1722,1035929631335964806),(1723,12322906976431257542726),(1724,123154966257689),(1725,118209782366343),(1726,136902151184556),(1727,1121530463137620135),(1728,6936868841791104481315904727646218),(1730,1013429777154179228),(1731,7600878270131204579382),(1732,56826413423925238221193367),(1733,8486321992267675230262),(1734,869297544769216672),(1735,27506272503543844001349638),(1736,102815478538382),(1737,7121285482899320234127),(1738,103916399698089),(1739,121510666248348),(1740,123159933321309),(1741,1013429776415981724),(1742,1121502421899878560),(1743,968389380820631698),(1744,127008761053319),(1745,96768365830279),(1746,127558852501670),(1747,11812397191),(1748,127005942538416),(1749,1062978720112394410),(1750,1008923428546789520),(1751,111829881547431942942285874),(1752,1121528814071316649),(1753,128655344214185),(1754,96718788228417418722279441),(1755,1085496168560730313),(1756,614091105900292546737584013479),(1757,1049465722005487786),(1758,11812552719),(1759,132506252443860),(1760,70428415458710186940809350),(1761,12765628834750780792858),(1762,1288112512663248928),(1763,932346290217812134),(1764,1103505618394939548),(1765,599232500292500700848365093064),(1766,136904701657257),(1767,981896331680506002),(1768,123708951314577),(1769,9187347846252058771629),(1770,4746653366473757432139193024839814),(1771,16644833409),(1772,1121502422369714342),(1773,15033663521),(1774,9150422813659485626426),(1775,9150548930945954291766),(1776,118208708296839),(1777,14429773959),(1778,61484056506924176080855011903498879000),(1780,121510733471942),(1781,1117015863091470423),(1782,1117015867252736089),(1783,106115154387104),(1784,15680196381248863199246),(1785,824257149509230734),(1786,1080981022584717456),(1787,8855450586257318068368),(1788,128648968003659),(1789,1103483076057931942),(1790,9039854957905986379926),(1791,9187446928742597189782),(1792,7160270015548703589711796578672654),(1793,1049465171444646094),(1794,1085491219952951499),(1795,11812520075),(1796,8929061902373466046630),(1798,941344690761965702),(1799,128104917180558),(1800,15637749902),(1801,8929061901821495361671),(1802,8634058125027780444298),(1803,74960522106096258035064984),(1804,1121520015226929305),(1805,1121514518809747640),(1806,132506923147406),(1807,9187293788211378331784),(1808,128106460790951),(1809,113259362132049),(1810,1067481767030948006),(1811,869298094457921712),(1812,70428415458710739180142726),(1814,8892344073854645821638),(1816,4888642614308416410573169512464540),(1817,64684320575458384507191430),(1818,74962293200719305290121384),(1819,13208337187767973437478),(1820,11811479567),(1821,129206240805006),(1822,9187564022332975931565),(1823,126457662332999),(1824,8523413690482456576143),(1825,8486470661089399062662),(1827,9150670557824788332711),(1828,101167351849095),(1829,130304611582118),(1830,4746653365566915461945481910894726),(1831,69521130766643865874161798),(1832,96767426314379),(1836,136354877808745),(1837,8855450582408893153424),(1838,1992482571333195325446),(1839,8265069165717538734161),(1840,828762948898177171),(1841,1121523862846480534),(1844,1062225701984066208323351543830),(1846,13355924648408021327914),(1847,74962293200719307169398865),(1848,8966135550450710519986),(1849,1121528811319910569),(1850,981870491076845706),(1851,927838291402875024),(1854,129204428841126),(1857,1523775),(1858,132504104665149),(1859,16242204859),(1860,114910240563337),(1861,7674777876552794341512),(1863,968375087236792473),(1865,842273747646120104),(1867,106115422945453),(1868,134706416476340),(1869,869298644482187431),(1870,869298094524948647),(1871,2250764014361141116938),(1872,136902151209129),(1873,108203325485551235583762502),(1874,75264672265609850461593800),(1875,13872496542763753201720),(1876,1841985993033531402),(1877,15052944032347686764569),(1879,6899906541816393212043),(1881,6899911046515666509959),(1882,279803768429039432424491483185),(1883,8855450578559863881872),(1885,136903225057464),(1886,128104514527398),(1887,1103498469489172659),(1888,6936818046012461760659),(1889,968375087236792467),(1890,127005942538418),(1891,8523238036351483216022),(1892,1085495068646301872),(1893,127006546411689),(1894,986391134543888539),(1895,136904701386921),(1896,1013416031379914905),(1897,1013416030842986649),(1899,136901614297260),(1900,1103514964042612871),(1901,119856968753176),(1902,130304208887976),(1903,119857236893723),(1904,86446239585475346231984142),(1905,8486484121854260568154),(1906,8265123242997524987979),(1907,14430126103),(1909,8633913992795328405639),(1910,837755298705260571),(1911,963872585039691799),(1912,1085495067438088337),(1913,8117553796209653702795),(1914,10551960980966120595481),(1915,11806492703664571342873),(1916,968358042658816138),(1917,118207768879242),(1918,1121498024188764299),(1919,4543799557155107736773363735101585),(1921,13577312602188029632529),(1922,981868291314892833),(1923,106115489857681),(1924,118211594313875),(1925,869297544030847121),(1926,1558304301049856011),(1927,8744693534779314937998),(1928,6936696433977169379421),(1929,15975425339125202829350),(1931,828762947891437703),(1932,6863017558368784269427),(1933,9150666051479267491982),(1934,114363102445583),(1936,1914089222441812010),(1937,113811266027659),(1938,8634008573884658434183),(1939,100617126264967),(1940,8929264565456276480169),(1941,986402681496150155),(1942,213858971246598),(1943,963872585308356635),(1944,75264524655624065786445995),(1945,1085497267669303441),(1946,132503232192680),(1947,16174710961),(1948,7261402250730260869058943500255270),(1949,123708950970513),(1950,123705796829329),(1951,1121528813467541680),(1952,9187573055923462873297),(1954,11812519951),(1955,8486515704233438339277),(1956,9187564043226247192752),(1957,106114751635609),(1958,96768432914471),(1959,96768432070671),(1961,28411970635968100255842318),(1962,136905506693301),(1963,123709286514833),(1964,213858702778378),(1965,96768164479019),(1966,16309207135),(1968,8892123369431062618246),(1970,1049465169229701263),(1971,123709823811791),(1972,162181455118376),(1973,96766553055271),(1974,123705595469969),(1975,8633990559486484725902),(1976,2176950012070290743302),(1977,1121502422705283232),(1978,104575551794423928820195339),(1979,72845455256526777952116878),(1980,616568195199875894978893209767),(1981,75264561576132708304052391),(1983,8633913996643887579305),(1984,136354475982937),(1985,1612380482799722566),(1986,1639371844329496620),(1987,316947410622438425180424880170),(1988,103916131229862),(1989,1085495617529675945),(1991,123709823328401),(1992,9150404801458388541468),(1993,10551929466763845304337),(1994,103916399558813),(1995,3288653839),(1996,1121528812326486185),(1998,34156102417216048990494737),(1999,14314966166514163875880),(2000,27203745788116975902408719),(2001,1121528813870096557),(2002,11342585991),(2003,113810863341703),(2004,1085473625619234984),(2005,1103503417291497651),(2006,95119165497486),(2007,102815948218510),(2008,136905573703833),(2009,38689094625415645897162774),(2010,12618469225971206258775),(2011,9150404794861318774800),(2012,8265136755452319170704),(2013,1080983767806246939),(2014,9039994594235728453839),(2016,136905372786872),(2017,981902378725490711),(2018,15827716276895894183950),(2019,316941969976580760890507526170),(2020,119857237680263),(2021,119859250946183),(2022,837769592356388891),(2023,66498483964537087903039633),(2025,55617266144289887205113992),(2026,85772108693537),(2027,9187433414645045977267),(2028,38689869402176441069002778),(2029,136905506594969),(2030,8154420235271450837128),(2031,1121498023584923801),(2032,136903493329049),(2034,9150512902143969075257),(2036,1085496168627544240),(2037,284752506234715910802440798214),(2039,1085495066498539680),(2041,98967926169768),(2042,837755299107913761),(2044,10469253145),(2046,869298093987930257),(2047,16107184225),(2048,1288149352677900302),(2049,1085473625417654417),(2050,86441110967265246738358289),(2052,837755302261776400),(2053,105563317608481),(2055,85772108308513),(2056,58491062446391488167112047417361137696),(2057,1117012566838542363),(2058,9150422813660022513722),(2059,136349643186265),(2060,5801279234161369998748403662045216),(2061,117657945514073),(2062,72846488427326089379152024),(2063,1121502421430018193),(2064,9187347847351838892209),(2065,83572548182049),(2066,8929075414271926919334),(2068,869295894763380881),(2069,316946805790553200696800821280),(2070,1085495066498629805),(2071,69823804979456082334638231),(2072,14630215707),(2073,14631256091),(2075,8117553796212875042955),(2078,5030631862442428786982154953801784),(2080,316949224232528776009641082936),(2081,8892384612846214152361),(2082,1085496168560468137),(2083,869289297358069913),(2084,981886983817609243),(2086,616567288431679147526644490420),(2087,6936745975222539288715),(2088,86446239585475346231984150),(2089,1040455770616176806),(2091,131951059804241),(2093,117655865139289),(2095,986402131471908998),(2096,510074822237886183625181347872),(2097,8855401009271242760281),(2098,7896044216647773003834),(2099,435805674616520401644369838214),(2100,8356966837229261932223149292372000),(2102,10551960980964375732246),(2103,1013430323420274833),(2104,8486484108109022879815),(2105,6937153602757642903437406078885910),(2106,539789009958180625717269889038),(2107,100949475365900790123339790),(2110,842273747645841542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456446,get4 s2456446 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456446 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ad237fcc570011 0x191437f89230b1a 0x884151408f811e 0x23c4974645858a) (w 0x252c5539016811f 0x23a35ac94512aa 0x14bc54b46ff8e42 0x248a3abc73b099e)) (q (w 0x1054004856f0a76 0x146c3ab84cb0136 0x2b6413987588eaf 0x388c26e82cb0f9e) (w 0x309c2aa8757122a 0x252c30a85bd0a36 0x1fd43a98853128a 0x125426a85bf1346))) (q (q (w 0x1c043ac86888eaf 0x19ac338863f04f6 0x12543ab846518b2 0x1854429882d09aa) (w 0x1d4c4338ae51312 0x35444a289551296 0x1bfc48186990e3a 0x1a2608d897d011e)) (q (w 0x21a441088430d69 0x248c38e890307c6 0x23c08d86890b1a 0x185437b8c268d13) (w 0x258c45288a10c96 0x268c3a785fb202a 0x192e2cf88691042 0x23e04787190d11)))) (q (q (q (w 0x240a344ca970995 0x359430089d5189a 0x23c08d81830d6b 0x240bf86b48def) (w 0x1ad6047811b0dee 0x416c2be8135202d 0xf8c53446f78d6a 0x35945db892e8dff)) (q (w 0x108c6a58e930dfe 0x151c004805f0306 0x46c35a86f701d2 0x1ad64be808f02ce) (w 0x318c09a877120d1 0x1ad439146f79282 0x1bfe1a68ec28d6b 0x1c060c4818b0011))) (q (q (w 0x262483084d51625 0x1d5e02f8bbf188a 0x96415380831301 0x29344318add055a) (w 0x268c477874f1206 0x1d5c5df80090302 0x29523abc70102ce 0x2ea410282ad1822)) (q (w 0x146c3258c451bca 0x1ee4410884318b6 0x59c3a9886918ce 0x17ec2c689230b3e) (w 0x61408d8bbf00be 0x242c689231442 0x1d5c2c689231442 0x25f408d86b50e02))))) (q (q (q (q (w 0x1ad638f864b811e 0x3114051c0a3125d 0x17c35a811b1d06 0x1bda380c08f12fa) (w 0x16344918c450d5a 0x23c003805f0e02 0x1ad44be864b0c42 0x36042918f748d5b)) (q (w 0x24bc2e0894512aa 0x1fd44018495037a 0x268c57289890e9e 0x1ad44918e8302ce) (w 0x1bfc4d446f7811e 0x1bdc0738e831206 0x46c35a86ad0012 0x2235ac92f011e))) (q (q (w 0x1ad454c8c5b01d2 0x192c38e808f0d5a 0x18402c873a8c97 0x1ad638d864a8d5b) (w 0x17c62286ad20c1 0x39ba37bcbbf0012 0x1bcc4bb840f0822 0x1b641a286db069a)) (q (w 0x1bdc07380e101d2 0x25f408d89230b1a 0x1ad430f864b011e 0x8543b0901681cf) (w 0x31146a58bbf0146 0x23c004805f0846 0x1ad44be864b01ce 0x192c0738c570236)))) (q (q (q (w 0x23c38c864a811f 0x39b2047c64b0e2e 0x39e47880a38c2a 0x23e047811b1815) (w 0x7a445781e110f1 0x7a62938fea83c3 0x255a293c5051e55 0x84547464b811e)) (q (w 0x1c64390871d181a 0x8ac35ac0050006 0x1bde5518cf48de7 0x1bfe2f985f9120d) (w 0xc380c22b1e49 0x1d660e788968eaf 0x29123b0c0051c25 0x17cc493479d8de6))) (q (q (w 0x25de2f9892e914b 0x1e744c0c1391939 0x2452379c6f30dfe 0x17cc49545f98bf2) (w 0x1e760c984ca8be7 0x1e724c5c05d09a1 0x1e7667a85310aee 0x264632083650e99)) (q (w 0x1e762bb898b0f39 0x1e724c5cca703fd 0x1e7667a85310326 0x1b624cbc09b0dfd) (w 0x1f342f385611be6 0x18242158ca7132e 0x1c6c67a89e70af2 0x1bcc09b80090f3a)))))) (q (q (q (q (q (w 0x283410a49978dfe 0xbdc73849a99436 0x295653189a8941b 0x1c9639487251321) (w 0x2c1a394c6e5158d 0xab470382a70442 0x70c52a89030e4a 0x1c941568e069323)) (q (w 0xcfc19d89f11206 0x17742b08fd50db2 0x1ca452789910c16 0x64c2bc84c7141a) (w 0x265c26a850309f6 0x1c6c38b861f0f3a 0x1bfc00485f31db6 0x33d409b8135114a))) (q (q (w 0x17ce38c8a450de6 0x64a392c47f1941 0x1c94209479d86e2 0x315c004857d0a62) (w 0x17cc55686f30f3a 0x1bfc38c8a4519ea 0x1bcc00445f38e32 0x1e764148c348e4b)) (q (w 0xa9a452c2171c0d 0x338c40f4991855a 0x17c4a886411322 0x130c26385bd0e4a) (w 0x28842978579082a 0x33d430484d513f6 0x1c9667a86090326 0x174c2d88ab30af1)))) (q (q (q (w 0x255a40fccf50baa 0x25144fd881f0e4a 0x278c0ff47258bf2 0x4d426183730b7a) (w 0x1bac2be8579209a 0x13ec0c98ac70a5e 0x182451086f70a06 0x17cc3798cf513f6)) (q (w 0x2b0a37bc7250e42 0x207e67a81931c52 0x16d440f8d090af1 0x33d437b85d30b62) (w 0x1bde39285f30de6 0x2b0c30485b11c05 0x27f43ce840f184a 0x17cc67a87250dee))) (q (q (w 0x309428b45f392ee 0x2d246918e2c8def 0x1bcc52289bf0e3a 0x1c962f98cf50a02) (w 0x174c2da8ab70825 0x17cc67a8aa50baa 0x1c22f9c9770e4a 0x1c6049821505a2)) (q (w 0x17e2168c37917e1 0x31e400445f38be6 0x10d4268805d0e4b 0x27ec2f986f313ea) (w 0x8b42f9479d8bf2 0x18dc3578e06903f 0x1bcc5108009103e 0x17cc38e862313fa))))) (q (q (q (q (w 0x1e7467a85010dfe 0x33d428086ff0e32 0x14bc0c946ff8f3a 0x1e7467a8b6f103f) (w 0x1c3a4cbc5f90be6 0x278e5b7818f205e 0x278c31186771965 0x265c7de87250b02)) (q (w 0x17cc37f86f3086a 0x17c2de46778bf2 0x130c5248997951e 0x1e74116863d098e) (w 0x188c52285f30bf2 0x54c3878d4e93c7 0x26c55f8e11027a 0x1574004822d139a))) (q (q (w 0x188c30589e30a6a 0x2914390871d0326 0x1e743798cf50cee 0x14d62f985f90dfe) (w 0x31e45b789f31a91 0x19de3ce8cf50be6 0x33d433b89f31489 0x14d629a85f90f3a)) (q (w 0x17e42f98b830325 0x3d7429a8cf50f3a 0x2d3c79445358a6a 0x1c0708d008be7) (w 0x130c67f85bc8cef 0x2cc45b78579098e 0x1c8429a81930a5e 0x33d42fc86090e3a)))) (q (q (q (w 0xab415144c393f6 0x130e26189768a6b 0x16ba379c1530275 0x174c2ea84130856) (w 0x16be67a84c30bf2 0x175420984571bd1 0x16bc67a84c30ba6 0x127457444c393f6)) (q (w 0x130c4bb45af93ea 0x17e67528ac68987 0x225a37fc7d50d6d 0x2934477479d8b2a) (w 0x25de219857a8fab 0x1ae4231824d0079 0x27d66178d1693c7 0x2cfa4fdc2431b61))) (q (q (w 0x28365be89fd8a62 0x29162ad85610db1 0x15e2527c26b196d 0xe4453f4a5588ae) (w 0x43252dc407080a 0x29a60ae8163063e 0x2374473883b1b85 0x2a444634a9991c2)) (q (w 0x2a9e39689509523 0x252c48a8dc3125d 0xa34141806495b3 0x2c0614682da95d3) (w 0x2aea583ce2119e1 0x1b4c2f3863d1696 0x2c566cb85790ab6 0x2d2c55d8bf50011))))))) (q (q (q (q (q (q (w 0x15f429e855b0bce 0x389435b4abb9b2e 0x2a3c04f80af1663 0x1c6c58a8abb0052) (w 0x181c38b8b05160e 0xb2c7ef81fe9577 0x1adc38783fd057e 0x179c59f8b4b0d96)) (q (w 0x2aec5068b910cb6 0x181c6cb8717160a 0x9401085809577 0x2b6439a885e960f) (w 0x130c6a189511dbe 0x240c0fe8aa8962b 0x1c6c6a18717162a 0x267461b88929553))) (q (q (w 0x2c0c43b880503f2 0x22b4474816f1f3a 0x231447088dd11ce 0x1c5c2df8abb1552) (w 0x2aa6261871b1a86 0x179c5a582c90d6d 0x181c0fd8d9f0ab6 0x1cc442f4abb800e)) (q (w 0x240c4ab8edf15b2 0x350c38b85bf1576 0x1c3a55dc4c30e36 0x10fc36585810de6) (w 0x1bce38b8b91167e 0x365c3798abb11dd 0x1c001871b0c0e 0x22443946f39552)))) (q (q (q (w 0x2aee0fc88a89553 0x3e743e5888d022e 0x24bc461895108da 0x16fc46c894b122a) (w 0x1c6c6a181c30e2e 0x1bce38d86f311de 0x2436b8de30695 0x2c5662b8ce70afa)) (q (w 0x160436b8a11087d 0x11b43e581110afa 0xc4a58915125e 0x365c38b85bf162a) (w 0x1c6c47786f30386 0x74c0e488728daf 0x3b7c41d8ad88de7 0x16fc4a58915125e))) (q (q (w 0x105430784d50e2e 0x1b5c6c2855b0af2 0x22b40b78a989077 0x15e420a883b11c2) (w 0x183c6c284d50ab6 0x1c6c38b85bf0dae 0x299c044887e8daf 0x130c62384c31f66)) (q (w 0x130c0bd85a89077 0x7cc525888c9533 0x2244464a4b8386 0x135428484bd162b) (w 0x20044ec8a4b0c1e 0x2544236817b0b56 0x292e4a58915125e 0x2d3e57d87fd1531))))) (q (q (q (q (w 0x24bc2bc81110a36 0x70c65284591a2a 0x16fc568860f160a 0x16fc1f28a4b0bba) (w 0x130c36b85dd0e2e 0x227236bc71b11de 0x3052525d0231af2 0x223423680891852)) (q (w 0x24ec4a58915125e 0x130c36b87170b7e 0x2e0e674890896e7 0x24cc5dbc1d711f5) (w 0x2fae0eb88f4977f 0x29e45f8c2530429 0x331c5f281f1159e 0x21ba16cc71705b2))) (q (q (w 0x156c26a85e10596 0x444407857d0c06 0x75c5b187cb0ff6 0x2454497890308da) (w 0xb6456b893b1296 0x178c38b85bf16e6 0x2e3216cc4c30dae 0x24544978fff08da)) (q (w 0xf9416c893b1296 0x130c36b87170b7e 0x217a16cc71b11de 0x22d236bcdc30986) (w 0x71444a47cb8392 0x73c44747fb915e 0x22d63738b5890bf 0x370a16ac2d51b39)))) (q (q (q (w 0x2fac4924b738ffa 0x21be251886e971b 0x183a5a2c65b1689 0xde47474beb8a1e) (w 0xe0c5648d9c97ff 0x75c5a38b629593 0x2a9c4ab4b478986 0x305666190469823)) (q (w 0x30524c3c4c3130d 0x72442f4c15998e 0x241c271892a90bf 0x18761c0861c9853) (w 0x311666286e9042a 0x21ea287c50f1651 0x26b2594c8f103a6 0x72445b49ad8866))) (q (q (w 0x6ea623cccb11ee 0x1442500c4c31402 0x4bc0ae45118596 0xd7c3a04c5b81f2) (w 0x319e4f583a698c7 0xca5f5c1fd17d5 0xe8a019c6fd0df6 0x269c47e46fb82f6)) (q (w 0x269e64f83f48dfb 0x31e64ab87311205 0x240a3fdc85f0ff5 0x252a42fc8c30392) (w 0x2c0e48a88c31606 0x410a650cf091b3d 0x8bc6564cab841e 0x130c5b981bc995b)))))) (q (q (q (q (q (w 0x332e271894696e7 0x339e21d822f0c79 0x130425f846d1995 0x34dc4814ccb8986) (w 0x33d62ad8b3e99d3 0x13c267fc1d316e9 0x3ffc49d426984d2 0x34062b08ac689e3)) (q (w 0x24e2684c08910ed 0x130c3a94d3783ae 0x2b9e2618ae68ea7 0x372a69ec65b0d61) (w 0x350e16c8b3f19ea 0x3d3a6a4cc031949 0xfd40df8335055a 0x130c3e0899d0f52))) (q (q (w 0x6ee26181ba9a97 0x15ba0dfc4c3037d 0x130c300456f8986 0x6f626181bc8c03) (w 0x16aa0e0c4c30381 0x130c2d445ab8986 0x169e26185a68b53 0x15ca301c4c30c05)) (q (w 0x130c2ba45738986 0x15c626185708aeb 0x26d22d6c4c30b59 0x130c25e49b58986) (w 0x12fe26184be897b 0x130225dc4c30975 0x130c53344c18986 0x25b6261896c94cf)))) (q (q (q (w 0x2b92576c4c315d9 0x130c3c34ae58986 0x2c362618b0c8f0f 0x2cba41ec4c31079) (w 0x130c4c24b2f8986 0x1cae261872a930b 0x219a434c4c310d1 0x130c4d148678986)) (q (w 0x21ae261886a9347 0x2f6a214c4c30851 0x130c5964bdb8986 0x269626189a4965b) (w 0x625ecc4c317b1 0x130c4c440198986 0x325e2618c969313 0x309a4c6c4c31319))) (q (q (w 0x130c4eb4c278986 0x30de2618c3693af 0x3b82465c4c31195 0x130c5954d6b8986) (w 0x27a626189e89657 0x211a6b6c4c31de9 0x130c0d848478986 0x218e26188628363)) (q (w 0x3e1a6bcc4c31ea5 0x130c2e64d818986 0x360e2618fc68b9b 0x2c6a56ec4c315b9) (w 0x130c8084b1b8986 0x2e262618b889b3b 0x3f62642c4c31909 0x130c4264de58986))))) (q (q (q (q (w 0x379e261903c909b 0x2c2a6f4c4c32081 0x130c1114b0b8986 0x37ce26190748447) (w 0x4142705c4c320e5 0x130c32f4e138986 0x388e261906c8cbf 0x18126b9c4c31ae5)) (q (w 0x130c4c746058986 0x46e261811a931f 0x34ea047c4c3011d 0x130c4064d3b8986) (w 0x25f6261897c901b 0x40aa1fbc4c307ed 0x130c34f4e298986 0x38ae2618fb28d3f))) (q (q (w 0x259a2f2c4c30bc9 0x130c32549678986 0x192e1278e068987 0x268a6b3c0211acd) (w 0x5bc5004e2d9f8a 0x20144ce81ba9c5f 0x30cc55785ab0222 0x350a722c72708ca)) (q (w 0x196c6454d43956a 0x39561be8c3e9ca7 0x182a72bc74f16e9 0x39960fd8385191e) (w 0x1342733c7f50ae5 0xde44544e6b9686 0x39be093811911b2 0x15d2738cb1911b1)))) (q (q (q (w 0xb7436c851b1c7e 0x3b7c3ba8e711406 0x2c2a73cc61f1c26 0x2454585ce791a12) (w 0x1c5c38c871b1246 0x182c0e181f51132 0xd345be86a316ee 0x103c5528a0d0e1e)) (q (w 0x1b94304851309aa 0x290c5544e799b7e 0x15d43fb899d037e 0x7fc0ab85670a36) (w 0x1e6a0abc1c30e4e 0x6ec5b2808b011a 0x26743d481bf15f6 0x159c28d85750fee))) (q (q (w 0x7bc1c48307063e 0xd3439388d902ae 0x34220abc1c3083a 0x2baa554c1bf15f6) (w 0x12ec29285930026 0x15d42b9862d0bea 0x1ddc501882113b2 0x1c6c4548aa90eea)) (q (w 0x1c9c737815706f2 0x18fc3878adb0a92 0x70c20e86e50e16 0x251428984d50c16) (w 0x39e4491891516fa 0x103c5528a0d0c12 0x24ba0abc9551b7e 0x55e4aa81570e32)))))))) (q (q (q (q (q (q (q (w 0x18b2554c1cd10f1 0x276441185f51c72 0x12a273cc41d09aa 0x12a638586b10dca) (w 0x37545a080031a41 0x18b40418ce28d63 0x9644ec88230982 0xefc56c89e91002)) (q (w 0x230c4778edf08da 0x2454481841d1296 0x2e4431f89450d62 0x329438b871b0952) (w 0x24bc0ab85bf12aa 0x1c5c58244a99246 0x255425489e98cb2 0x10ac4f144a982ae))) (q (q (w 0x32940f981ef0cb2 0x2b34638857893c7 0x16fc0b78e4499c7 0x1e544f188c30386) (w 0x24bc4aa82d90c1e 0x317a722c1570952 0x26c0ff8009025e 0x278c72284cf1ba2)) (q (w 0x255416c860f0f2a 0x2002254c1570952 0x1abc38b8b031cf2 0x248c38589450c7e) (w 0x283448a86e516fa 0x14342808ad1194a 0x16fc4aa892f0952 0x28142ba44a982ae)))) (q (q (q (w 0x92c14782149003 0x278e2868f3f1a52 0x118a502c41d0ae9 0x278a506c025003a) (w 0x196438587130dce 0x55c4aa84a9156a 0x55c28689e88953 0x27c15249e392aa)) (q (w 0x271c00280070466 0x1e442008a450d62 0x21bc76e82930bce 0x1c6c10982cf0d6e) (w 0x271e38b8b910c3e 0x22647388b0b1a61 0xd3436c82dd1faa 0x1c3c2ad89230c3e))) (q (q (w 0x36143518b7716b2 0x1c5c0ab84a91b92 0x852351c9550e36 0x25542548f551ca6) (w 0x101c0fa85e693d3 0x1b944f482cf10de 0x25540ab84a90e1e 0x187c65086d893d3)) (q (w 0x179c5c886e50ab6 0x7d430381fd138e 0xe1438b89e31ca6 0xb3c43789e906e6) (w 0x271e0ab89550952 0xb6426a85130d45 0x271c4e8860f147a 0x8544aa81570952))))) (q (q (q (q (w 0x25542548f551ca6 0x55e4f18157156a 0x39e420e87f30ae9 0xa9c01182328d47) (w 0x271e55a86088fe7 0x3cfc4f1cab51549 0x27c02c8ef293d3 0x382441c855d0456)) (q (w 0x28f61b9879116ee 0x8cc703809f0551 0x245435189449617 0x18fc29788991246) (w 0x16f428d855d0e16 0x2c2c001818d0912 0x104472a8215147a 0x36fc30481f503fa))) (q (q (w 0x1c743908ab50c16 0x55c35d8e651ca6 0x63616489e91e7e 0x14bc2be86771b3d) (w 0x27045aa8ab51ae2 0x6343278637045a 0x188c1648f3f13d2 0x55c35d871d1cca)) (q (w 0x2d540038d9e831b 0xa9c311822f013e 0x3b742ae868d0546 0x39545ac8c23042a) (w 0x3d2435c8d710a26 0x3cfc3278ecf1392 0x270613187228d47 0x27047758d7d1f51)))) (q (q (q (w 0x1a8c1198023054e 0xdf47d449e99b62 0xa8c4e0821504e2 0x27066d889e91c0e) (w 0x27a63b98a270b51 0xf6c51ec3250e1d 0x9b4512840703ea 0x55c35d818d1382)) (q (w 0x8c729823298bf 0x35f462f82a3054e 0x317e0ab86bb0d46 0x32861518f65054d) (w 0x317c34682670d66 0x55c35d86a31382 0x31f448e46a3831a 0xc1471949c188da))) (q (q (w 0x20e4724809f000e 0x8545128e970d46 0x394c0fe81fb0592 0xc945bb4c5f8d76) (w 0xb2451286a318fb 0x15845528c5e9a53 0x1aec3878d290de2 0x24ba719c37302ae)) (q (w 0x2bec7764e45831a 0x2eb431a4e658376 0x280c2ba841516b2 0x39943b987751082) (w 0x1c9c3278e331132 0x70c0fa81fb0ad2 0x169a5d6c1570a46 0x2a9456685bf08ca)))))) (q (q (q (q (q (w 0x280c2ba84151c7e 0x39943b98775144e 0x55c3938523175a 0x22a25d6c1c303ea) (w 0x39145d68e338232 0x2dda5d6c92303f6 0x28926fec3731bfa 0x7ec387855d13ea)) (q (w 0x36fc43785e693eb 0x27d41fe86a29c8b 0x1aec5d6857d1bfa 0x1abc35149f582ae) (w 0x15743048b770e16 0x63407285450ab6 0x2eb64fa81570d76 0xdcc0ab8d2918bd))) (q (q (w 0x10fc2bc82c90d46 0xdcc3c89025045a 0xb246d38f3f0d46 0x2eb44fa81570d76) (w 0x39142b08b7682af 0x63455282c90d46 0x18b20abc15703ea 0xf2c512418d92d6)) (q (w 0xdcc71e8e73042a 0x25ac16486a292d7 0x3364200415782ae 0x1a8c7678b5e8d47) (w 0xa8c6be84010796 0x38bc46c415782ae 0xd34390892f1186 0xa8c10b81571872)))) (q (q (q (w 0x22640fa81c30e4e 0xeb4200415783f6 0x55e0ab82631afa 0x55a351c089037d) (w 0x39540c941578e36 0x289c2d485bf0c12 0x148c7ce8773122a 0x248c497894b15be)) (q (w 0x28cc46188a9111a 0x7d40e1872712aa 0x24bc0b781fd03f6 0x7d4390871f1186) (w 0x55e0ab8a1b0e36 0x1a9c352828117dd 0x17be2f784be92d7 0x2d647e083211d31))) (q (q (w 0x2eb603781a893eb 0x1f3a61cc5d71a91 0xe222ccc5990b3a 0x27ec6d24c5f8642) (w 0x36a24fdc64f0e3e 0x35261a68d29855a 0x1c3a6fec3f307e2 0x188a717c36d1bf6)) (q (w 0x32b41518d5704ce 0xbd47614cad857a 0x297609b8a5c85eb 0x20dc30184990d49) (w 0x3102274c4e9101e 0x3106389870f0cb2 0x38f626b85c30c05 0x12fa738c0b705b5))))) (q (q (q (q (w 0x34543304e73946a 0x39ee0b681bc9cf3 0x20fa73fc1130e8d 0x37ec3864e818496) (w 0x1c09e4dfb86da 0x203c4bc4e8d8006 0x35c3e24e918ee2 0x32c3e240d78a9a)) (q (w 0x14ec58840cb8aae 0x194c1ba82568aaf 0xa3c57c42298452 0x9045f7425796e2) (w 0xbbe3cc82ee851f 0x1caa1bac1670381 0x2dc60e08799933a 0x394274acbbd0235))) (q (q (w 0x1ea43f84e51800e 0x3ab63e0872a9d4b 0x3ac63ba87a30fe1 0x23d275cc22b1061) (w 0x28d483b4ed598fe 0x3b860488fae9db7 0x2252774cfa719c1 0x105453a4eed839a)) (q (w 0x3bd614f8a749de7 0x206267808100c9 0xd241a2822b20f9 0x3c261368cb69e03) (w 0x282e2fa8a0b17f9 0x29d25fec22d0c79 0x43c0764f158056 0x148c5734f1f8a7e)))) (q (q (q (w 0x3cae40081c09e53 0x26c27a1c2bf0d65 0x148c2d64f498fea 0x1c9c2738b949e9f) (w 0x16b412e8afe972b 0x17243d68a27074a 0x2dcc3b9841f082e 0x1c9c0448b7515c6)) (q (w 0x2522571c46d02de 0x1ff42d64f518c2a 0x2dee30a8b7a8ffb 0x2a9261ec8231879) (w 0x33a425486bb183a 0x34e27a9cad718f2 0x134445484150232 0x274425480af03f2))) (q (q (w 0x2ad449785bf0a02 0x2a9463c8f530cb2 0x310a7aecce915ae 0x329c4e881ff1cde) (w 0x34e424e84130ac6 0x16fc55a892f082a 0x3d4c32c8b4108ca 0x2a9460f85011246)) (q (w 0x31e456b84a90d76 0x1c7c4564c4399d2 0x20c7afcd6b19ba 0x1c9c7ae8c4309a2) (w 0x122c65389d10386 0x20144ce849d1742 0x14045a084650b4e 0x148c2df86bb183e))))))) (q (q (q (q (q (q (w 0x196455a892f0952 0x2a9463c89231ea6 0x3d7a7aecce915ae 0x70c041892f0e4e) (w 0x2ad42808ca713a2 0x2a9463c8f530cb2 0x30a7afcce915ae 0x13446918c43003e)) (q (w 0x3d7435b82951ebe 0x169c2458805133a 0x11945d0849d0a46 0x329c55a8b41125e) (w 0x16fc60f8f530cb2 0x12a435d8501154a 0x248c56b8c7919d2 0xa5624e84868187))) (q (q (w 0x16a4243cedf11dd 0x49c2ba87ef144e 0x85414c8e2f11b2 0x34f438f8dab0506) (w 0x307c2df8b4b10de 0x24bc29186bb0c12 0x2b5c63c8ce90952 0x236459a88a88507)) (q (w 0x66c54e8575028a 0x1ffc3b787511406 0x3b7c64b8a2b100a 0x148c4818a4d1186) (w 0x31e467484a9125e 0x1c7c477414595ae 0xa0c2098561028a 0x16fc30781c3052a)))) (q (q (q (w 0x1aec60f8945083a 0x18246cb80c3122a 0x31e467484a91246 0x9bc6d5419b95ae) (w 0x15842098b4b093a 0x66c38f88ef028a 0x16fc30781c31b2e 0x182460f8945083a)) (q (w 0x33a456b84a90d76 0x248c061891518f2 0x66c6108ab48337 0x2b5c25486bb0c12) (w 0x32920cdcc7919d2 0x1aec304819b1842 0x31e46748ad70952 0x148c5bd894a8337))) (q (q (w 0x18fc32c8ab5125e 0x30c48a8923160a 0x182460f89450b7e 0x33a456b84a90d76) (w 0x1c4a0cdc19b18f2 0x1f7c50185751cde 0x31e44a2841d0bea 0x135406189151246)) (q (w 0x1a347a142838106 0x105431d8245042a 0x1b0442289d9097e 0x1bac3898b550c26) (w 0x12a41418b590db6 0x1354061891518f2 0x33a40cd8ad10a1a 0x6f2141c08315ae))))) (q (q (q (q (w 0x24ba14ac7e5133a 0x12a414185230e3a 0x248c56b8c7919d2 0x1c2406e85668507) (w 0xd2455f8c0d0696 0x1aec303812711b2 0x33a45688c790952 0x22a23b7c11115ae)) (q (w 0x158c0a2815d028e 0x182c2df8ca50ac2 0x15d447781110ede 0x24bc2918a0b0e3e) (w 0x208431682170e3a 0x10742fa87df1406 0x193c32d89451d12 0x12a404182830c7e))) (q (q (w 0x30c48a892318f2 0x66c568850d09aa 0x321a0a2cad719d2 0x1fbc3d488411772) (w 0x49c17385750fee 0x2b5c63c8ce90952 0xa0e70e8214828f 0x1dbe5a2870f0dd6)) (q (w 0x2d143b7836d0505 0x66c568814711b2 0x148c38f88ef028a 0x12a4491871d125e) (w 0x51e56b8c7919d2 0x18ec37582450505 0x25143278b591f82 0x5140a38415083a)))) (q (q (q (w 0x30c48a892318f2 0x2b5c674819b15a2 0x10746448944828b 0x248c63c8ce9082a) (w 0x4f20a3c0c3122a 0x1ad41bc834b0cee 0xb74173821711b2 0x210441086c30c5e)) (q (w 0x51c28387dd0fbe 0x1b6c60e894b0c2a 0x23bc568870b0aba 0x188c5da89450e42) (w 0x143425486bb028a 0x31e40618ad70336 0xafc417462f99d2 0x18bc25f8083042a))) (q (q (w 0x135448a87211b66 0x1aec0a28623028e 0x1c2c37580c30952 0x33a40cd8ad118f2) (w 0x2e5c6bb462f95ae 0x1b6c317892f0a46 0x135448a89230e16 0x2ed44a28615028e)) (q (w 0x66c28686bb0c46 0x12a40a2894b0186 0x18be56b8c7919d2 0x20943f18089097d) (w 0x18bc33bc63f0c52 0x144c44684d5122a 0x2ed44a28615028e 0x66c28686bb0c46)))))) (q (q (q (q (q (w 0x12a40a2894b0186 0x18be56b8c7919d2 0x185431786770e25 0x24540a38bb5128a) (w 0x223428684d50186 0x1aec311819b0a26 0x2b5c63c8ce90952 0x1c8a061c1451296)) (q (w 0xaa46de8de31a8e 0x14bc25486bb0106 0x157438586af0a66 0x31e40618ad715a2) (w 0x108412f414599d2 0x2bcc025827b01aa 0x39b433586c70c52 0x20b442088210b5a))) (q (q (w 0x18543ee87df144e 0x51425e414788da 0x1354333846d028e 0x24bc28d8945122a) (w 0x1574385863f0a5e 0x12a435d8c21167e 0x2b5c6748ad10a02 0x2c520a2cc790186)) (q (w 0x33a428089150a26 0xbac575414795ae 0x11946d58259074e 0x289c20c84210b5a) (w 0x5ec3b98a370f5a 0x1c7c47781470282 0x24bc59381451296 0x2cfc28d852f0aba)))) (q (q (q (w 0x1aec6108727128a 0x135463c80c30952 0x140448a8513111a 0x2b5c6748ad10a92) (w 0x39cc35141458386 0x10540a3c7270112 0x27d42be85790222 0x12a435d81c3028a)) (q (w 0x223426a8c790186 0x33a428089150a26 0x307c67a414595ae 0x140456881450c16) (w 0x12a435d80c31842 0x5166748c7915ae 0x307c6a187950011 0x12a435d8c210c12))) (q (q (w 0x30c63c8ad719d2 0xdb4038819b828a 0x2bdc60e865b14ba 0x7fc60f8d4319c6) (w 0x183c2ad857d02a6 0x329c30485610e1e 0x1aec0618c21028a 0x2b5c6748c790952)) (q (w 0x1fc1658e8a80e3 0x1c41c482131dfa 0x1c3c0a98af703fe 0x10442ad85610afa) (w 0x307432d8ca70c1e 0x308460f8d4319c6 0x31e425486bb0186 0x2b5c0a2860919d2))))) (q (q (q (q (w 0x2bc1bf81fe80e3 0x28e40ff407f9e6a 0x2bc38786f1064e 0x2bc01f819b00fe) (w 0x39142098c33099e 0x183c6538ab500e2 0x196c60f8d430f2a 0x30840a28609183a)) (q (w 0x2b5c25486bb0186 0x133c04d8ce918f2 0x350c03884131866 0x30840a28609183e) (w 0x31e425486bb0186 0x254a038cad719d2 0x1fe387831d15b6 0x9c4001809b1c9d))) (q (q (w 0x30e3f982a2815f 0x17420a2c2e711d1 0x1c520cdc5931396 0xac547438986fe) (w 0x18be20a8bfc8953 0x12f233bcc9f1521 0x280c4ec85711b1e 0x1dd43bb841f082e)) (q (w 0x22439381bf028e 0x1c5608c81468d6b 0x14fa3b7ce030e15 0x28d45ba47dd9b96) (w 0xa5425e47df897a 0x1fbe20e8714852b 0x1fce80581cf11ed 0x20960bd87fd0281)))) (q (q (q (w 0x276430484d50979 0x6f45b987770b7e 0x1d4c5fc482f88da 0x272e29185a8908b) (w 0x15d2505c9eb0749 0x217445b4a2b8a46 0x28d603888f711c6 0x28e67098e6511c1)) (q (w 0x20e2526cead07e1 0x115c31a4a918106 0xd5c3f84ad796aa 0x1a9c3a9883695ef) (w 0x2dce7f288f0964f 0x2b7a5bdc2671f59 0x1fd42ba4b97839e 0x2ee60e488b09743))) (q (q (w 0x219a4e0c9c10979 0x381c04f4bf99a1a 0x1f6a531ca630442 0x46435147db83ea) (w 0x7f40fd8873111e 0x12e42ba4c438386 0x30da63cc5ad0382 0xf3c5ee4c3782de)) (q (w 0x327e28286b69913 0x3362671c6af1b75 0x2b2c4354cc19982 0x33a6652860a9597) (w 0x33146a24cf593ba 0x34f61658c9e9a1b 0x32426ddc5630219 0x317c3894c91863a))))))))) (q (q (q (q (q (q (q (q (w 0x1ef44354c5f8e16 0x8948298cd49b7b 0x18ac411886a9b97 0x134423d8cde9c27) (w 0xc0a23dc99b099e 0x13cc3014e1d81d6 0x273c0fb8f0a9c8b 0xc2e18587429c9f)) (q (w 0x3e9a3a1c4e312f1 0x131c31c4e65845e 0x192231cc2a90d72 0x7bc67a4649847e) (w 0x1936196864c9cdf 0x1342739c7e31345 0x11b45654e8b853a 0x6fc09181689597))) (q (q (w 0xdec5124169837a 0x3d0e23685ac9d5b 0x233446488d30a46 0x321c37c8d069ea7) (w 0x20143d481271a5a 0x148c3ff88431406 0x21d480288aa8df3 0x1ffe0e181fd03ea)) (q (w 0x34c2a580490f89 0x200c6c18c9716c6 0x268c3a781bd0022 0x2b94225816d134a) (w 0x2d3447c444b930e 0x4412d8a848a97 0x26940de83a5008e 0x219c3d689a30e9e)))) (q (q (q (w 0x162c3e7480587ca 0x2243ef4c978b0a 0x20d673988348fbf 0x100c683c24b1fe5) (w 0x285463f4f5d880a 0x218a50ac58f12f2 0x399c4d14f5f856e 0x318a7b1c41d1ccf)) (q (w 0xfcc1f882af0566 0x2b5656a807098c7 0x44410b80330c59 0x522019c3450686) (w 0x18220a4c1190b12 0x56401e4f659a86 0x134412280ab003a 0x183c38984630c76))) (q (q (w 0x1f7a00ec655085a 0x251c4878d6308da 0x72442e403d910e 0x72445e446387c6) (w 0x3dd674e8ec08c77 0x29227becc110235 0xc9410a4f879a32 0x1c46a888669f1b)) (q (w 0x1f2e3e588f49f37 0x23ea6decdbd0ce1 0x15ca7d4c8bb0392 0x236a7d6c9b11f86) (w 0x23a27d9c8ed06ae 0x23da7dfc92b02f6 0xa4c5784fc5a016 0x3f4602487389f8f))))) (q (q (q (q (w 0x101a7ecc2e71659 0x3f7e1b98c512042 0x8327f1c2c519a9 0x3dc40de4fe58776) (w 0x48c1a78353077a 0x299c4228863133a 0x3f9e1f480710e56 0x3d641d183bb0e81)) (q (w 0x3cb47cf4feb836e 0x3d47f589a5107a 0xfa4038872b0ea2 0xd4c045808d1f3f) (w 0xfcc1fa8fe7077a 0xfa403887530f72 0xcc41cb83f09fcf 0xfa40388237047a))) (q (q (w 0x9863c982609fd7 0x2ae0b080ab02bd 0x1e4e093880107bd 0x3fb649d8be71229) (w 0x8547f8c31d1479 0x3fde15482850442 0x8541108ebd0e25 0xbcc74b82149d7b)) (q (w 0xea475e4ffb8676 0xbcc7fd820f1d42 0x192c38943a98676 0x397a325c33f0676) (w 0x1ddc53686a71ac6 0x25446d2863f037e 0x4446d48fc1055a 0x3544038809b0106)))) (q (q (q (w 0x3f5a75ec0911366 0xcec3898661081e 0x3fee79a82a29faf 0xbcc3258ebd1fae) (w 0xea4135833f0676 0xbcc3228ffa8753 0x3eac6fb8ebe8c97 0x9ac19d864b0e1e)) (q (w 0x24404d83a9067e 0x37de1d882aa8753 0x24344858daf1209 0x227a488c9071222) (w 0x227275ec93103a2 0x24c23f9d00b0fe6 0xcfc6fb4a5394a6 0xcee19d8e491d7f))) (q (q (w 0x22a44468b8f1229 0x10745154b8f92a2 0xcee19d907c9457 0x24d276aced511e5) (w 0x17144c34faba0c6 0xcec1d48ebe9faf 0xea62ae85448677 0x397c49a4ebf8e1e)) (q (w 0x129c2664ffb9ac6 0xd247638f7a9fff 0xbf410a8377168a 0x299a17ec33b05e6) (w 0x39ec4614b458222 0x1e640a04ec791de 0x38ae1f28e2a8f33 0x21ac5368a9f12a1)))))) (q (q (q (q (q (w 0x35cc4f586fa953f 0x227448c88b7124a 0x2df45cf49eb91c6 0x401e7a08256a00b) (w 0x1c32805c4e7097d 0x1c4a386c36d0dce 0xb1c203500d86f2 0x2dc280ac1fd2023)) (q (w 0x10bc5ad4b7187ce 0x2924356442f8326 0x109c6e046ad80be 0x8b414e8e95186a) (w 0x1bac5adc11b004e 0x1c84200811b0e1e 0x2e6439383cb0e36 0x2d7a810cd51067a))) (q (q (w 0x408438d811b045a 0x24546a88b990e4e 0x3a741d69021867a 0x3a766a8833d2042) (w 0x35443938dd90235 0x1c9c19d811aa043 0x3a7481050239aa2 0x3a7669f8e832046)) (q (w 0x340c1a48f790689 0x1c6c08d83730e1e 0xd240dc83449ef3 0x3a745cc8f788373) (w 0x3de63938d511a7e 0xd1418d86cd2099 0x46c1b9870f1a06 0x2e6474e8d3f1ef2)))) (q (q (q (w 0x3dea5ccc7271aa2 0xd143878d030d9a 0x3a7608d83730692 0x299a7bccf7f0429) (w 0x30b47bc88390106 0x101c0e181110e2e 0x3dfe08d83730802 0x3dfc38783252099)) (q (w 0x46c1b98da90802 0x40866e08e949eff 0x3a545ad905f18a9 0x413437590211d86) (w 0x8b43878299053a 0x46c1b98027067e 0x38bc7044b5b8582 0x2d6e08d837316b6))) (q (q (w 0x2d6c38786e71435 0x2e6474e89151efe 0x13425adc11b06e6 0x46a24dc4d30936) (w 0xdcc80a4e099bfe 0x2d6c6088b5b09e2 0x7d41ed8ea09d2b 0x2d6c2788211041e)) (q (w 0x3a765ad8c111592 0x31527bfcc1116b5 0x26c5de8b5d1332 0x1c642008dc71072) (w 0x8548268a1b0e2e 0x18fc5de4c5586e6 0x2c343ba88210c5a 0x44414e84d1082a))))) (q (q (q (q (w 0x1bac1a287910326 0x85c3878f7b064a 0x1f6c461894506e6 0x230c0ec8e2f1eaa) (w 0x22a44778c550fb6 0x286a62ac4f11476 0x40866d48dc79c5e 0xdcc62a9023845a)) (q (w 0x3a747bf8915111a 0x100a5adcb5b1d2a 0x46a62ac3691f12 0x26ac5954e959bae) (w 0x381437049ab934a 0x1edc116868d159a 0x140476489650d6e 0xda41b7821506e6))) (q (q (w 0xdcc08d8dd70592 0xdbc63e8a2486df 0x1b9454b47b79d2a 0x3840b049658e46) (w 0x32342de85651752 0x259438c8e990de2 0x3d842628dab16ee 0x26404e86b7203a)) (q (w 0x253414288390526 0x289474a87b7042a 0xb241b784071b52 0x3de438b8c98898b) (w 0x1314108820f0442 0x1316164836f144a 0x198c20784591c61 0x1ede2808ec916ee)))) (q (q (q (w 0xc943db8b771c69 0x1adc14989ed042a 0x36a4262850103ea 0x24541b78a25080e) (w 0x2692262cb5b0592 0x389c14c83b702ce 0xd0c11082150796 0x3a5c0dc82fd0222)) (q (w 0x13c41b98fdf0386 0xbf62628b991d2a 0x3afc09e8e1b1869 0x1bac14c87211d82) (w 0x8541e58e271eaa 0x884387822b045a 0x3a5c0dc833b0686 0x6e67be83731476))) (q (q (w 0x2d7217ec2fd098a 0xcec1a447b78c66 0x2b361b98dd912cb 0x289466c83ad0c89) (w 0x2452262c2fd098a 0xbf626282fd06de 0x23d21b7c51b0add 0x23e447988ff1b5e)) (q (w 0x3e2c6b844c591f6 0x23fe2c6860091e7 0xddc4b2c9650685 0xe041ff4227844e) (w 0x71c43c4b5b85a6 0x72646c6f3115e 0x7dc5ad401d89f6 0x32660e28d7296b7))))))) (q (q (q (q (q (q (w 0x8a2570c36b15c1 0x35f4038422985ae 0x38163998e449ae7 0x39ea1f1c3e3172d) (w 0x1ccc3a14b9787ca 0x23e397808e8e87 0x3cea274c73309d1 0xf9442e4e3183f2)) (q (w 0x1cc639888be90bb 0x1ca245fc3e51711 0x1cdc5a34729881e 0x28061f38a00968f) (w 0x1c23f7c1cd0fdd 0x3ac2be415782ae 0x1ab602c86ac9713 0x1d322e6c3e50b99))) (q (q (w 0x4641fb474d8e6a 0x1cd639a8dfc87ef 0x3eb20b4c3e702d1 0x1cdc34f43e78ad2) (w 0x1cde397895e8d3f 0x352a4afcaa71bcd 0x71c57143e187c2 0x2a7e3978a9e954f)) (q (w 0x19fa225c3e50895 0x1746d586b30c62 0x99c151868d1962 0x1c41f94631857e) (w 0x35cc608467f87d2 0x23e37a808e95c7 0x2e22396c72d1bd1 0xc3564b8981c6)))) (q (q (q (w 0x7160e283f68d5b 0x40621fbc7331c51 0xb045314d4b9732 0x36ae1f28df294c7) (w 0x15d24afc6f512bd 0x401453b4de7882a 0x281253bc9c915f2 0xab47a24a05824e)) (q (w 0x33964cd8ce49bd3 0x3d726f9c08314e9 0x15e26feccc503da 0x7d430546cf8d9e) (w 0x1c9c51189229c53 0x63464c4a239152 0x1c8449088ed083a 0x229c10b833d1a2a))) (q (q (w 0x3f1c0fd82a3144a 0x18fc4a18e350512 0x23cc6db8bd113ba 0xbf44608ab51ae2) (w 0xb242ea85d70ba6 0x63674a811b1822 0xa8c512833d1add 0x3f1c0e181fb1446)) (q (w 0x27745f58e350512 0x35c44798db717a2 0x12c4164818d156a 0x30442ea85d305fa) (w 0x288a0c6ce950236 0x23ce0e181fb03fa 0x28da0c6c71d0319 0x230c446816d0c5e))))) (q (q (q (q (w 0x38a426a85130386 0x23bc31186090c16 0xbf4390871d0e32 0x46c608818d0e4e) (w 0x20a4479462f9d2a 0x12c46df860b081e 0x7d476348f385fa 0x18bc4794a238386)) (q (w 0x46c4ab818d1822 0x224417418d9d2a 0x230c446894b02de 0x70c0c682fd125e) (w 0x1c9c74a81fd03ea 0x714491462f8236 0x7164ab88a91186 0x2b4452e86310011))) (q (q (w 0x1adc34881c51832 0x1c5c3468d6912aa 0x7d40fd82cf0c5e 0x46c4978c111d2a) (w 0x9e479c42cf831a 0x67429086bf00da 0x2bac25e419d8b52 0xcc26a84190842)) (q (w 0x16fc2e485c70c12 0x35e437d82eb033a 0x223481988ef128a 0x10c4ab88a91186) (w 0x36a433982a7013e 0x1d9441089d91c8e 0x1ddc3b687ad144e 0x4e40df87730eea)))) (q (q (q (w 0x3e241a282170222 0x12c471383b9062e 0x7f40fd81c305fa 0xc1c0c6892f0e4e) (w 0x7d44f6821506d2 0x46c60882cf1d2a 0x46c1648c108067 0x6740198722833b)) (q (w 0x20ba019c6bb031a 0x676461894b02de 0x70c17e80330e3e 0x24bc3938e9503ea) (w 0x672019c18d0236 0xbf401989550e2e 0x1c9c74a81f50386 0xce0c6811b125e))) (q (q (w 0x2bfc034825d009d 0x12cc20f894b11de 0x1c5c38d84db09c2 0x25543b986b51482) (w 0x33742ca8119175e 0x230c49181c502de 0x22401989571152 0x46c393892f111a)) (q (w 0x7ec0e1818d05fa 0xce74a81fd03ea 0x270425f9071122d 0x46e08c889a809f) (w 0x63615d88390809 0xce7be80330cb9 0x16b42d381671e21 0x24ac83b8926833b)))))) (q (q (q (q (q (w 0x1fba0e2c91710fe 0x7f4454888d09ce 0xcc17e893b1476 0x28f44f842798e66) (w 0x9e47ef82cf98a2 0x9e60cb803306e6 0x1f1c1b385890295 0x1d5410680f10f56)) (q (w 0x1ae035806d1a4e 0x1ac1838c310429 0x105c05480a70062 0x1c543b2875b083e) (w 0x139c69487750eee 0x7f44468119037e 0x28ec45489df0386 0xfa4195893b128a))) (q (q (w 0xcc1b986f505fa 0x3c613c87330e4e 0xc243a38eab0295 0x5b41e083a305c2) (w 0x23ba079c0f30232 0x1a403580f314d6 0x2a4053803100da 0x105c3d687650eb6)) (q (w 0x1dcc3ba8777083e 0x139c69481bf0e2a 0x7f4454888d0232 0x70c49d89451476) (w 0xcac13c80f115aa 0xdcc37a82fd07d2 0xc639987270066 0x802034c4590f6d)))) (q (q (q (w 0x2232035c0a10372 0x1ae03584f103fa 0x1ac0198a3b09e1 0x3c63658c2e80d7) (w 0x19430485b71785 0xa6414e8cfb185a 0x29c50d8067045a 0x9240788401055a)) (q (w 0x396c36880090686 0x16042bc81370272 0x28dc3ad8465082a 0x1ddc5bb8713171e) (w 0x23bc511816d09ce 0x28ec0fe8923111a 0x12c40e1806b09e2 0x1c9c019837305fa))) (q (q (w 0x27c2018c031032e 0x31447ef837318fa 0xc60cb80310066 0x19e49d81fd1629) (w 0xcc1b982cf05fa 0x19c7ef406b8e66 0xbf4399803100d6 0xc64a881970066)) (q (w 0xc446181f51bdd 0x2b5410a406789e2 0x230c0fa87db00ce 0xcc1b9803109e2) (w 0xa2c51e82148063 0xcc6288373080e 0xf6c3c840679bde 0x1ae019820f049e))))) (q (q (q (q (w 0x26ac3a7816d1885 0xcc1b982fd1346 0x21541dc81f50386 0xc47aa806b042a) (w 0x7d401983730e26 0x38dc4b3406b80ce 0x85c3a788230222 0x38bc4d1886b068a)) (q (w 0xbf4018904d0636 0xdcc389863f16ee 0x7d40e1806b0066 0x2d14704406b80ce) (w 0x7d40e18f2f01e3 0x70c17e80890ef6 0x19c0fe806b111a 0xc4078406b8062))) (q (q (w 0x1a8a078c0670386 0x3c477788df1db6 0x1ac43b88e50112 0x70c0198a3b05fa) (w 0x2544741806703fa 0x18f433c8a8e80cf 0xdcc811406b9ace 0x1e42033c0670066)) (q (w 0x3c60198dd319ae 0x1aa033c1b900cd 0x2b3467e8e490052 0xdcc1168ec51a06) (w 0x371c6d3406b8066 0x2401983730692 0xdcc6ec834901c6 0x380464040f38066)))) (q (q (q (w 0x244a881371276 0x1b3438c8d99068a 0x70c7bc8b5f129a 0x1e4420380f1064a) (w 0x88417e8083053a 0xdcc079870f0456 0x6e6019806700d6 0x85415d88390f21)) (q (w 0x3cc11080331eaa 0xf9458d41b98372 0x247ba88ef111a 0x100408881c3058e) (w 0x3dec192834518a2 0xbf401881b916be 0xcc03583730e1e 0x24920dcc0f30456))) (q (q (w 0x70c44088e31646 0x9e61f2883a849f 0x23ac46f8a1511c1 0x3b0c57082791126) (w 0x93c6b181c30222 0x1c747bd834518a2 0xc9420082c70062 0x6e438b871f209a)) (q (w 0x19c03580f30e1e 0xbf4258803306e6 0x1ae079822b0012 0x41da079d01b1311) (w 0x39e473141b99ce6 0x41341088a670222 0x93e018803306e6 0x2494772817b0fbd)))))))) (q (q (q (q (q (q (q (w 0x24cc38c83e50962 0x6e448c824f0e2e 0x24c472f808907ca 0xc449a888111c6) (w 0x9e617e84b100ce 0xf94167c719049d 0x227a170c2fd0112 0x41346628a670232)) (q (w 0x246c018803306e6 0x25140dc8922862f 0x2241f2803105c2 0xf9412741b985fa) (w 0xc5c2fa8922849f 0x93c4358dab13b2 0x12c413c8d630062 0x13a127c3e505fa))) (q (q (w 0xc5e1f282e19ce6 0x267435181111bfd 0xd9e01982fd0fca 0xda64a5846d125d) (w 0x1c5c18b836717ce 0x12c46b181b9049e 0x2241f2803104f2 0x1c5c01e41b985fa)) (q (w 0x12c4127892b1f7e 0xbf404483e504f2 0x37c4435424f8372 0x93c167893f123e) (w 0x12c46b180890372 0xf94018827905fa 0x24ea018c8ef111a 0x3664389863f1026)))) (q (q (q (w 0x3c475782ad0e42 0x254474b8221042a 0x19c17e806b04d6 0xcc1b9803112ca) (w 0x88416380f08063 0xc4019837312ca 0x3c619289a880cf 0x1ac048870f0442)) (q (w 0xcc1b982c70f22 0x9941ed41b98062 0x7c40dc8f890542 0xb1c0488791080e) (w 0xc4035803306e6 0x90c078403180ce 0x286a033c70f053a 0x3144203806718aa))) (q (q (w 0xcc1b980310386 0xdcc810403180d6 0xc411680310066 0xc474d8a248063) (w 0x19e019837312ca 0x248c20e874b0be9 0x36b410082d1128a 0x85c26a80b11d12)) (q (w 0x20c15186b70c7e 0x20e41428293205a 0xbf4258820f129a 0xb246d48407144a) (w 0x1ae018803306e6 0x19c5128c7d07b5 0x1ac018803306e6 0xf54531821481e3))))) (q (q (q (q (w 0x12c472480f117ca 0xdcc0188a2505fa 0xa9a035c06b0066 0xb24512806b1fee) (w 0x1ae01983730062 0x1adc56886e516ed 0x333418282150526 0xb240338a2500d6)) (q (w 0x19e01983730062 0x3d9459f85071881 0x1c0338345027a 0x3cfc6d48a63013e) (w 0xbf425882c9202a 0x39240358a3b0062 0x2f8a033c03306e6 0xb24018406b83fa))) (q (q (w 0xc40338cb081e3 0xcc0788791050a 0x6e65de803280cf 0x6e432d8c7d0429) (w 0xcc07887910062 0x294c709403180ce 0x25e2019c931126e 0x2272033c5692036)) (q (w 0x34fa078d00f161e 0x3af20dccd510062 0x24c40e18ceb0c3a 0x226c08b88cc8487) (w 0x9e6581892e849f 0x6aa167d03315b1 0x7dc01f42918522 0x1ba2168c16102be)))) (q (q (q (w 0xd6c4c242fd83da 0x241c0bd88dc860b 0xd9e0bd8f42862f 0x24b21b9c6330e25) (w 0x99c06143c186b6 0x35ac82481bc8833 0x14003809e883f 0x136e46588cc8967)) (q (w 0x24544a883691fd9 0x11b40da84bc8a0f 0x2bec47a45a99b86 0x268c431874f11b6) (w 0x34dc48045c79aa2 0x18be7d988c48b93 0x235447e8357129d 0x112e2e2844a8c63))) (q (q (w 0x236a32dce910379 0x23d447888790be2 0x3b232ecd5100e2 0x10742b74679825e) (w 0x1ad677482aa8d23 0x1afe35384e31229 0x1b365258cc50ce9 0x4b467e826f0d69)) (q (w 0x1bee6818ec5045a 0x188436382dd1421 0x2552310c6bb0c26 0x234238ac3a705ce) (w 0x77c4404733824e 0x77e0f088b711ee 0x78647e84e311e1 0x23a23a5c0830981)))))) (q (q (q (q (q (w 0x18744d9475589c6 0xb147cc476d8386 0x1e4631f8f828ef7 0x15bc6968d870e65) (w 0x9d43be47338ae2 0xe8c1d0804b0f57 0x1db63b68a4a8f6f 0x1f1e2878ab50c19)) (q (w 0x1c8a3edcbff03fd 0x1abc33047ef85b2 0x3e74469481388ba 0x20be46a88ab10ea) (w 0x10f425983a91b3d 0x9631e82ab004a 0x23f447c8c831201 0x11b425e485580e2))) (q (q (w 0x232e20e8ea29103 0x237e0b1831f02b9 0x22b2475c1c907e9 0x6ea479c16f02f6) (w 0x148c1b3491993d2 0x23245ba8874923f 0x26944d181270e9e 0x321c5b48a9c926f)) (q (w 0x1dd43d187730f5a 0x259e4ff8e22929b 0x270647a81d310fd 0x88a4efcfcd1199) (w 0xf7c45542238112 0x232c49349e999ba 0x27b64968929122e 0xd944558031115d)))) (q (q (q (w 0x1d6447849f186b6 0x27fe09f80ec8eb3 0x180c4bd858b0b95 0x5c41df8adc942b) (w 0x27c64f8888e82e3 0x3632511c6bb1841 0x125c3354a3786fa 0x8e43154a3b891e)) (q (w 0x129457c462b8482 0x2fec4d944a59392 0x18544724a3d8386 0x362c4694a4191ce) (w 0x29ae2c6898894c7 0x32fa566c44f0195 0x1f8c2604aff8536 0x2c3e1b582149607))) (q (q (w 0x1182591c50f1569 0xde478b425584aa 0x21e47378eec88c3 0x74c7378870968b) (w 0x5725a2cb45039e 0x1be454c4b6981f2 0x12146594a998a46 0x1c96392843516ef)) (q (w 0x26225d7ce470551 0x240a0f2c4e503ca 0xc43f94bbd8062 0x2f8e31f8c4e97a3) (w 0x2fee291817b0b59 0x3ae2380c7010011 0xc44d94c19813a 0x30c60e9888c9843))))) (q (q (q (q (w 0x31064d189891cd1 0x29d40148df70695 0xc04e822b1832 0x94c7494c198e42) (w 0x229a621c3490696 0x1c6c7434c4f839e 0x30646b0821498a3 0x315604e822b0006)) (q (w 0x36643ea878713d5 0x1e1c7af8faa8f0f 0x1e1e038888d0faa 0x42c6498fff00f9) (w 0x2a241ec8fcb0f0e 0xd0c5a1820705ba 0x315412582c51556 0x2ef401884b11732))) (q (q (w 0x30645478d61000a 0x8ac15482ad0006 0x69a3c3cbd1013a 0x38ba05bc0bd016e) (w 0x8ac23087870456 0x128c24e8b3288c3 0x3efc1f188a28f0f 0x1c6c6ac8f2487c7)) (q (w 0x10e621c82310006 0x99c4f5ce2f0429 0x31dc32b82311f4e 0x10e663a84390c46) (w 0x31562b08b3503fd 0xde43878a6116c1 0x145304b61800a 0x31de0c98e6a94c3)))) (q (q (q (w 0x31dc0108023068d 0x262a011c6e514c2 0xd1e3078097141a 0x10bc0018e150d61) (w 0x8c3848609068e 0x10e401886e50326 0x12a4268402396c2 0x64c0018439085e)) (q (w 0x1c5c2454347813a 0x103c2088ac71676 0x8c21c8003068e 0x2a3c33e8b388047) (w 0x2741158fa70ec2 0x40cc56f43478006 0x8c1a3442f9152 0xab479340239302))) (q (q (w 0x70c3e387fa868f 0x2e643ea807107e6 0x140c5c285030962 0x21141a6904c8953) (w 0x2b1c0e186e50dd6 0x12c45cc84130c16 0x13d427d803100e2 0x1bcc1f946b193e6)) (q (w 0x1ac430485d70faa 0x2ef439587c10952 0xc403884390046 0xfce60c84b11732) (w 0xd1e1f9809d068d 0x2a947a385d318b9 0x306401183470902 0x260423084391302))))))) (q (w 0xd1e1b58fd28047 0x3044cd810502b9 0xe410a43f380ee 0xd4623834707e6) (w 0xc40e18c21012e 0x398262 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(11,1324114368224616471),(12,846849518089030855946956030024),(14,1121523315909451977),(17,136903090692231),(18,2732170718537223545934753330285990524644163728),(24,1581239),(25,4908922549543589146268020377108518),(27,7416311777694326096007),(28,8265073690760327520289),(30,39881586467469552325583787080674443290),(39,827014676889565655717609332750),(41,544755279439118145865691332752),(51,106391080512799859534331936),(52,131957033328807),(53,1085491218207932561),(56,1572993),(58,58337054090517623562469515),(63,136905573769387),(64,40047192331988312521137636160897663115),(71,1035928528602734689),(81,109412029908202684592807978),(85,6789090952341408063631),(87,70730646913613845308473515),(91,63173310847859545213141137),(97,1035927981665894568),(101,28110329535413350150782982),(107,28110587807869520008265734),(109,544757697290793403921059741836),(115,7342742365850772844723108072390698),(120,123155772538913),(121,64683139736095152537059360),(122,17833685210871661313736710),(133,465519862336850895076083253388),(141,981868287690989591),(149,118477903405421912725274630),(159,117659959230615),(160,1288079525166710798),(162,8855274888140710928435),(163,38990809517446440029437969),(164,84628017489316429881835528),(168,1414234198319259698),(171,75263934269716972233302145),(180,15090724712026558668814),(184,4722776346173823598621),(190,27202970889757340920266758),(198,106114483224718),(199,74962330121229603585056975),(200,119859250954395),(201,123709286916303),(205,237712598352011357381414060057),(206,856711332602670283501880361034),(210,8154330176473512747144),(216,4464548963385447268384),(220,63),(221,1288063580436119574),(222,1288063580436119566),(223,1288063580436086798),(224,1288063580033433614),(226,6774919088359793276237139554197518),(238,74962293200719306162569384),(239,1008911880117420065),(240,8855365002463449587776),(242,38689205292378635322466321),(243,96717644530288698296041497),(244,34759827421229969580310534),(257,37222278540427220030974444614789988486),(260,911232676960712175905661231149),(262,222104838832168),(273,264946674421302465400360058897),(275,1121499123834757255),(276,8892371075658583056529),(285,891425031574052344718489616454),(289,1035951070939758625),(295,981884784526180375),(298,128102769434758),(299,1121528813870252205),(303,2140020494574620327942),(304,1819512526527094794),(308,71030775169441384855855179),(316,12766200861180407545948),(319,7464226349789387355817909219360840),(321,1085496714893525134),(323,1053944578862850186),(327,36271648864101102483046444),(328,544751652587908354480348020884),(330,24181431311156689036853262),(331,71333560143779537324466315),(348,4132304886632550826000),(359,12766200861180407791708),(360,495234353174107023802549567622),(362,1121528811319795872),(364,1094496220117393614),(367,123709354041504),(368,4746653365566915106095686178291726),(374,2877773149089082458118),(375,14757908699015465558034),(378,968375087236817043),(382,106114483200153),(384,851282596369686674),(386,38690090862199910749888537),(389,34456636623030742931537938),(392,1819518574713471015),(395,981897980947316763),(413,1121499123834839191),(416,9150666047630171045977),(419,55315034689386229911437448),(430,96718788228419618550841369),(435,12765628834200420999227),(436,128657490829387),(439,1540347076943732806),(440,133605092925590),(441,1121523314164433063),(442,1288114709740044302),(451,136901614207129),(452,1121530463204581529),(453,1116998273120755879),(454,1116998273120780440),(456,1116994424628682904),(463,11584825526706189451290),(464,1414163272303001642),(465,1414163272303001626),(466,1414163272302936090),(467,1414162721943142426),(468,1103514964244193426),(480,9150566894760553275417),(483,2250764014361208225820),(495,1288077325875019790),(496,1072107458091132187438007713814),(497,708174246064032564231237460033),(499,103371201177185291808202822),(507,4169401058206027333664),(508,8966158069548157690003),(516,869295894964731965),(517,220457719136328),(524,8671005642625155178664),(527,86446239720617420114886670),(529,132503433453707),(530,1013416031379955869),(531,1089990971021189321),(532,827042477460455760500823244872),(535,86446239720615222769598496),(549,4722803382065238900765),(557,532369833679273989024039223440),(561,11806492703664504242205),(571,32039412254177976394047494),(573,8523382166934332252302),(579,119859250954267),(589,113813212414094),(594,1121528813870227632),(597,995390085313699978),(601,113259563843727),(605,1504246261309063238),(606,1504246261309063182),(607,1504246261309030414),(608,1504245711217672206),(609,9150620989088540393569),(610,7505090787060779112545626662371378),(621,827014676446789737160865398798),(623,279801955150999487070983520271),(628,15200626076826045120544),(629,1824019977129828369),(631,62871558931738411075223692),(632,16107962497),(638,1121528814205788361),(643,100954161428942389411168270),(644,123709286916241),(647,123708548259985),(648,132506654941329),(659,1085487920612253835),(666,11409866801),(668,1094495120404390089),(677,886434588447054839993682411584),(683,8523382168583599734931),(695,1540279456911474758),(696,1540279456911474710),(697,1540279456911376406),(698,1540278906820018198),(705,9150593984536695742522),(716,1837521980254421017),(720,36271058496239748084465688),(723,1558296054712647754),(724,856755456439438584738992480289),(725,1558296054712582170),(726,1558295504352788506),(727,70730683838633239379574991),(729,133055739748507),(739,539799892430532591217231003670),(740,1117015865776078881),(741,1837521980522823709),(742,38689205310399632579715104),(748,66196547657538609962229900),(749,121510733349021),(751,8301958174457740894356),(753,123160135155868),(754,1585329197751664657),(756,1040455771086053545),(757,12987052816778052313120),(758,316941969902744236751417720854),(759,12323393359143632035854),(760,38688983890908008111407121),(761,8929264587446643253417),(762,12322888959833724805134),(763,123623216985053249566523402),(764,9187568551774012547272),(768,12987084341976316444704),(769,12987084341976316379168),(770,871584748658467005222938746912),(779,7504788693721075031186426613301288),(782,106114214789273),(784,13651613032275862511698),(789,1612345298024603689),(791,9150449853955188408377),(792,9150666030035837517881),(796,72846340961487381637496998),(797,1080949679992610849),(802,132503433461929),(803,13208413748962376736809),(804,33853797224871843798065196),(805,8892172917275649982630),(806,59822521210098784730594229708680224808),(813,316941969755170284161741307918),(814,65894058092349051057471520),(815,708171223601909577270332014624),(818,9150666051479267508390),(826,123155772473377),(827,1116998272919207993),(828,64987511238522682488291475),(831,11806208975238779502624),(835,1085497266327126161),(836,1085484072322023622),(840,12618036865563303231567),(843,1080993118621917323),(847,299615645240530842604924239904),(849,10551893428619433918481),(854,963884131992952971),(858,113810863341714),(863,111228776039627134098743344),(870,1008912431550955553),(871,1103515514604019910),(872,134704335896755),(875,38689574245281106233901082),(880,614091105900292572028834799814),(881,112443752355270242096021554),(884,106114483224733),(889,85771571175457),(891,75264561576121164908560528),(892,104878779481598909382877239),(893,71032915230467808044458118),(894,8855301932278463569979),(895,72846488553456568914010314),(896,8634008573885799350410),(902,9187573055923462529205),(906,11585645181838706425882),(914,1058472920455176326),(916,1121529913986040021),(917,28992077886),(918,4464621029226359275576),(920,96718529974004235079254033),(921,103371644007166285533864018),(922,792351447360743394244156686368),(923,111226488611836796655640624),(924,213856219643910),(925,8486466158039661658246),(926,216055242899462),(927,218254266155014),(928,213308745809960),(929,12987016787981637378080),(930,222652312666118),(931,224851335921670),(932,224853617901608),(933,1504280895925338182),(934,279805883901577742343670726688),(935,3514655),(936,3547451),(937,27717009470),(938,8855274878243026100282),(939,1053956124741918855),(940,927847086555775009),(941,3481873),(944,1089973376687194247),(946,3449113),(947,3514649),(948,3547417),(949,113811265994887),(950,123156644888609),(951,9187577553474702426318),(952,3383583),(956,9150593972441799458873),(957,136905372598441),(958,3910943954999190028298),(959,220455571390504),(960,9187564032779745624237),(961,1675403390463221812),(962,3187015),(963,121509928083591),(964,3186983),(967,2140056523923073073162),(968,1612416770911297606),(969,3210102802481504583694),(970,118211460325511),(971,3186995),(972,4722776344524556075022),(973,34456525915544701768908806),(974,7600743172038122463310),(975,3383607),(976,18136064262251954405949466),(977,3449143),(980,3547447),(981,3910943957747969097738),(982,3416379),(984,13872496542762679066649),(986,113810863366283),(987,777458383419313630123598946344),(990,3481963),(991,2892097),(992,3547457),(993,218258695880776),(994,3099395317538511470598),(996,1288077325875019802),(997,981890282352754721),(998,68010231737543660301041803),(999,224306009833544),(1000,7896143326083057901707),(1001,25995004526041467670028294),(1002,102265050898493),(1005,616559126411297644121521619088),(1006,73148498570860252624437448),(1007,24181431311156689036853265),(1008,38688983890914605919617038),(1009,3514703),(1011,34457559077345613054541842),(1014,3383639),(1015,8634071641874916556986),(1016,1396163716999208998),(1017,123158188458017),(1018,3514711),(1020,132505379938449),(1021,105563586494497),(1022,1292583126337929242),(1023,5801326277999442298744281307242550),(1024,1292580927314640918),(1025,3514715),(1026,2596413366571885129873384928395282),(1030,846824135369716858559388114966),(1032,1058472370632253579),(1033,1049465171041722536),(1034,576509136654090295),(1036,316940156329556390618482655294),(1039,8302021239699354034383),(1040,3449191),(1041,3481959),(1042,3357676757270472687630),(1043,13208904651218371526694),(1044,8486488680436583743688),(1046,3416427),(1047,4868357715826667284900997350539318),(1048,129205166981262),(1050,316944992623171196288982704190),(1052,12684992654),(1053,4422075381112613579962085317804054),(1054,4722645736836559159318),(1055,1089973376754573481),(1056,3416435),(1057,3449203),(1058,4722659250934043246624),(1059,544971292731113504),(1062,2596448045215476163393457429659680),(1064,74962293200719307437859016),(1066,911198831170329078187952701488),(1067,557128634464950065476003823750),(1069,10470228001),(1070,96718788228419618752167965),(1071,12886179873),(1072,38689574245281106435366974),(1073,4722659250934311682080),(1074,132502963200105),(1075,27918336062),(1076,28186771518),(1077,28455206974),(1078,316947410474810426097557692478),(1079,132505983885488),(1086,13208620921142909927527),(1088,12322906976431257542670),(1092,1053944576916668455),(1100,117659959230487),(1106,11812298791),(1114,1121529914053157045),(1119,436884901942657053),(1125,886401642377635721902182555727),(1135,815239503753166984),(1141,96718788228421268019740701),(1145,102265051111451),(1151,106390195037559124419862560),(1160,7505090787060779112545627602010162),(1164,27808651527887142609174550),(1167,104576326629737570555781179),(1179,510086307623607940699459420186),(1184,599232500292500697545736077446),(1190,710635919714376543991970873366),(1193,103915929821352),(1196,100949475365906288218857546),(1197,1089989321552347323),(1198,113813011112078),(1199,8855473049821239558200),(1200,2629919),(1201,9150621011629736509529),(1202,1121499123901980838),(1203,284744949562805009548906274838),(1204,113813212446865),(1205,500916914189722934589693033385873897816104),(1206,38688024556625685391785998),(1207,3449209),(1208,1008908577555570715),(1209,73450914556265487358607560),(1210,284753715345052500267993604110),(1211,968389382095683719),(1212,12987084341976047943712),(1213,1585320401054597185),(1214,74962256289190918019350625),(1215,1035947773545725979),(1216,118211393020039),(1217,38386042693122816755359914631568482326),(1218,4722911482202137542712),(1219,4722803382616404246560),(1220,4722803380417380991008),(1222,38689869460746876463071270),(1223,4722911475605067776056),(1224,11409670193),(1225,9150666051479267770566),(1226,1058459725174284427),(1227,4746628607068213612765908529627278),(1228,1053962173196869770),(1229,116562259992721),(1230,3547423),(1231,4021867631414115401768),(1232,101167351906439),(1233,28723642430),(1234,576494839311581206),(1235,6490985146439753263439996122431520),(1236,869293695404458123),(1237,455617247535913049483471224858),(1238,118210990121095),(1239,102266795728959),(1240,12618090910408166268998),(1241,123158188392481),(1242,8356652372349728709480075435048992),(1243,8043712770668483002454),(1244,1013423728900579470),(1245,34456489031063754745643026),(1246,11437526296992653131814),(1247,8486488679886492393677),(1248,981890281547448353),(1249,118211527385238),(1250,1288082823433101326),(1251,123709756670152),(1252,1121528814205984944),(1253,12765664863547799822362),(1254,127558852821175),(1255,106115288629401),(1256,132506252337312),(1257,96718788228420168709439520),(1258,3514721),(1259,29319845686888028321480733),(1260,3481935),(1261,8892384612849502888155),(1262,132506252288160),(1263,981886985562406939),(1264,1414163272303001629),(1265,1085491219952951496),(1266,707150362641645626),(1267,114363102224523),(1268,708156714351824009266135826446),(1269,1121496924073296038),(1270,59487983428382150590640564383324520527),(1271,102814874558598),(1272,702645112874147868),(1274,1121529364297343187),(1275,968374537145335946),(1276,10201341985),(1277,1121528813870080169),(1278,8966153565948933161160),(1279,529901812135089093925043077267),(1280,2066283055127843782678),(1281,3449175),(1282,12618036865013211848759),(1283,8486466127797655748697),(1284,2547999),(1285,1292566082363932698),(1287,10469728283),(1288,127005875388566),(1289,9150593984536427307062),(1290,8276094666766743728559593160441885),(1291,106114953126060),(1292,968376736571383955),(1293,12953485489),(1294,213310893555784),(1295,12953297049),(1296,120410953146515),(1297,136905372541043),(1298,132504104698040),(1299,3416411),(1300,27808651550416138681237526),(1301,103367400792108542871592982),(1302,136904835915888),(1303,13208765039629923311714),(1304,123709084794958),(1305,12953460848),(1306,6490925728341436618938218147414048),(1307,1121502422638174368),(1308,86446239720617420114886678),(1309,1630361895557537869),(1310,8892321552007144013857),(1311,1080987619922919581),(1312,8634112156672665083962),(1313,10551947485560401297437),(1314,1094498969097773234),(1315,127558852591799),(1316,127005875323022),(1317,123155504037921),(1318,4722659250934311747616),(1319,8486344547101800751238),(1320,13208413754460270542886),(1321,8634112177563386011744),(1322,118211594559689),(1323,102816149545099),(1324,113812004274315),(1325,614076597019353569527541760152),(1326,118211795673235),(1327,9150670557827942449320),(1329,8634112154473641828406),(1330,1035930179346415643),(1331,576494839311548430),(1332,64078972100324597892792456),(1333,38690090776630969282052128),(1334,3481969),(1335,1085494517682479240),(1336,1080987070167130256),(1337,1040445877024596103),(1338,8634058125027579117706),(1339,75264598474126657527873681),(1340,1085496168627437740),(1341,8892384587557446713513),(1342,7674750867052342616200),(1343,851282596570955932),(1344,113812742193233),(1345,8302003221998886633617),(1346,1918659564040838266886),(1347,113643749955256794804297784),(1348,1058466322848465038),(1349,1630414672786972770),(1350,824250001340702771),(1351,1053944578527314058),(1352,12684992527),(1353,14631010331),(1354,8892199940523017183388),(1355,132505379938511),(1356,36574249208860685067837495),(1357,11409891470),(1358,11585073225236054728730),(1359,72544035327736530181013552),(1360,13355960682153647882282),(1361,123709756661920),(1362,132506252443855),(1363,2616695785545745041587022885789713),(1364,864770297587572761),(1365,100616656527502),(1366,118211393167510),(1367,8302003220902328230038),(1368,1040449725315760270),(1369,968390482010407111),(1370,123709890977992),(1371,1085485721589465289),(1372,8855301946026721869968),(1373,123705863839768),(1374,8892393616749014556841),(1375,8929174493463661822102),(1376,995413728840712327),(1377,136905439903956),(1378,8634112159971199967296),(1379,1121530463741853896),(1380,136902151053472),(1381,38689611206323248063561770),(1382,230281330858954635311359008774),(1383,106115020226720),(1384,132506252378321),(1385,15101173920),(1386,101166680899713),(1387,8560329705974331482318),(1388,12766200861180407021594),(1389,16712106153),(1390,576493741612023834),(1391,10551929457416452915225),(1392,100617461899411),(1393,131953811882113),(1394,4722803382616941117472),(1395,4722780864068645797914),(1396,7453281838030795161739),(1397,27506161805062804009533446),(1398,2066283061724913516558),(1399,316941969902793790644325449754),(1400,130307833176236),(1401,7505387856700126030729720984199195),(1402,62871485144761566481203340),(1403,11437526309087952166950),(1404,1121528813870252208),(1405,1288079525166710806),(1406,869298094524833945),(1407,1085496716772597903),(1408,8855301943827094438029),(1409,1932087675817869326),(1410,1085496168627806416),(1411,14429577351),(1412,1040430481446068370),(1413,69520835506151446361014406),(1414,1288061931168702486),(1415,833266547921584281),(1416,1040449725517127830),(1417,114363102093451),(1418,9664323599),(1419,900821639964467334),(1420,3209985700644520198170),(1421,4722722301327215607825),(1422,911193692718559914615343013959),(1423,1085494518957400233),(1424,13577348635934797389872),(1425,1013431426891325585),(1426,8634058125577939419334),(1427,4722875446807511941168),(1428,927847086018904097),(1429,576493741612089370),(1430,576493191252230170),(1431,38690090731581227435180057),(1432,8892384600202501554342),(1433,114363102478471),(1434,136905573720217),(1435,932356186828890247),(1438,1013416031648391321),(1439,1035946125889749192),(1440,8486466158589753508040),(1441,109413756493959),(1442,8892344059007815778337),(1443,29319845736435871566536763),(1444,1085496168627699916),(1445,15906644173),(1446,13208413754460270772294),(1447,3394610782212584636438),(1448,1121523315976364201),(1449,13208386729564038815782),(1450,8560329705974331457736),(1451,127008761307271),(1452,136905574195431),(1453,869298093518168209),(1454,1080992019110232231),(1455,75264561576132708304060583),(1457,1558296054712582203),(1458,1396163716999209010),(1459,4462635249165255837419295248351370),(1460,5903665252851260743816),(1461,129204428611723),(1462,224855966539786),(1463,127008023134415),(1464,576490990618198030),(1465,9150512907648506642489),(1466,10551893428619433951249),(1467,129206509420683),(1468,118211795427475),(1469,129204227285134),(1470,1121529914053157077),(1471,26297235985448724523532298),(1472,100949475365906288218857486),(1473,1008919579114192929),(1475,53330676514872),(1476,14429872275),(1477,4543774792309250173201555955736712),(1478,1008926176184057889),(1479,72543149920062431981715482),(1480,9187564044875917402320),(1481,986402681496641678),(1482,38992027002555304658550801),(1483,1288061931168702478),(1484,639039),(1485,106115489857593),(1486,56831271429371022594851252093598687308),(1487,1121528812594897041),(1488,1932092074401251350),(1489,83571004416057),(1490,106115489988665),(1491,14430027799),(1492,96768433021074),(1493,1666466560019808338),(1494,66496823744058005491163275),(1495,9150670557824788332686),(1496,1085473625619144864),(1497,30830486416546749686562822),(1498,75264524642109967228846280),(1499,1053947873035296801),(1500,927827290380312609),(1501,108203104088588605979287631),(1502,1499200),(1503,1053965470992777249),(1504,4132561606655254822952),(1505,1089990971021230278),(1506,1085494518957547718),(1507,1085494518957662409),(1508,1842015679511912458),(1509,1085473625686122641),(1510,9187573052624927908041),(1511,132506990485703),(1512,123157584478241),(1513,1085495067505336465),(1514,1013430876330262673),(1515,118210789040281),(1516,1504253408134668358),(1517,123624987840968476690931730),(1518,106115489833105),(1519,3431499767861029175324),(1520,869298643475431581),(1521,1612416773058781282),(1522,1085473625417687185),(1523,12322934001327489499150),(1524,14429634631),(1525,123708548587665),(1526,1630361895557636173),(1527,36271648864101102147436584),(1528,128105521250476),(1529,127008761258150),(1530,127008022642823),(1531,1089975025887764626),(1532,4722888963653842223154),(1533,12765664862997775466555),(1534,127008761233591),(1535,1121514516997619865),(1536,1089990971021205705),(1537,1089998118048161993),(1538,1085496168560591049),(1539,14429085719),(1540,1666466566462398514),(1541,12885696545),(1542,8929061901822569136274),(1543,127008023060630),(1544,16644964481),(1545,1540294300318351379),(1546,106113409425553),(1547,1121523315976560841),(1548,113812004331655),(1549,1121502421899804825),(1550,136905439903965),(1551,1121529364297343197),(1553,136904768495769),(1554,136905439715529),(1555,4722888963654916128830),(1556,8855419053355559501905),(1557,842273746773524627),(1558,136905506611381),(1559,134706416484541),(1560,9664208929),(1561,15101173963),(1562,9187568551774012473544),(1563,1288079524898250777),(1564,8929264586899236511901),(1565,1044962122311327951),(1566,15680250435441118732358),(1567,136903493353653),(1568,40213690672051462512053153896113373206),(1569,8597025012095827361942),(1570,106113610784921),(1571,123158188490785),(1572,64383048328715367900954771),(1573,1842034374364004401),(1574,28723388481),(1575,1116976278525190177),(1576,1859771),(1577,127006881923177),(1578,616560940574830852306510250128),(1579,133605092679827),(1580,1085496168627699915),(1581,7932820613957418115208),(1582,9187564044874642219212),(1583,9187523489386238115992),(1584,10551947485560669921312),(1585,7870367246532081400369504906903569),(1586,1085481873164476589),(1587,1292565532004139034),(1588,1085481872359006368),(1589,113812742193227),(1590,133606837706953),(1591,3394610777814538043406),(1592,121510196502728),(1593,56825306493165181198278796),(1594,1040455772629557383),(1596,57496048109911269118111202802864963606),(1597,1040449725315375251),(1599,12618090910408166268950),(1600,12987016787981905813536),(1602,2066283061724913541134),(1603,11437499272096421175318),(1604,106115422724241),(1605,136904768495785),(1606,105563586428961),(1607,9187568541326168752288),(1608,136904768463029),(1610,6973698021710187667606),(1611,1837521980254511180),(1612,1288077326143430681),(1613,116009685147786),(1614,118211392749703),(1615,1085497266461343889),(1616,1049465169229775018),(1617,224854087524358),(1618,123709890822301),(1619,123709018407069),(1620,8744693553474032943246),(1621,1085496168560328873),(1622,73148535446330700448710801),(1623,132502560841870),(1624,132502762373262),(1625,113813011087499),(1626,8486322022508338987142),(1627,1035927981263011974),(1628,109412816633991),(1629,1053944579198648486),(1630,132502292406414),(1632,7121294495597609615513),(1633,106114214731921),(1634,106115020071065),(1635,106114483200145),(1636,8117409665079062012051),(1637,827016490425324027076103684110),(1638,132504104640691),(1639,106115557032093),(1640,1049465169229701254),(1641,932325396946477190),(1642,127005405561001),(1644,106115557187752),(1645,544755278406032920444406988938),(1646,10551947471814962421774),(1647,1040448076048335047),(1648,113809252540550),(1649,8892380109250009637034),(1650,968390482009923719),(1651,127008761372807),(1652,123708481208477),(1653,1035933474257379361),(1654,13892731023),(1655,1103514961828012178),(1656,118210788909194),(1657,1089998118115131558),(1658,132506251952285),(1659,83022926962826),(1660,1117025214578606253),(1661,8597218681173321253006),(1663,10551893430270714658833),(1664,9187559539076595622088),(1665,127005942538390),(1666,1040455773166624934),(1667,101716906614955),(1668,837748700830187535),(1669,72543814313632103021019278),(1670,3914970575483541142330184414994578),(1671,11437499272096421175334),(1672,127008023109782),(1673,936862535705018507),(1675,9187577530932499062936),(1676,127008760782983),(1677,1085496166949920910),(1678,1121528813870399654),(1679,1013431426086076573),(1680,1053963823470960778),(1681,1049465171377447046),(1682,1121520016569270456),(1685,111225898279992691517685777),(1687,1121502422637977753),(1688,927843788289327131),(1689,1080966175620202523),(1690,1008892084880891931),(1692,34760011924705551143452694),(1693,856725237389638869256136818714),(1694,132506990534801),(1696,15717659162145441464860687),(1697,8486515705333017067720),(1698,56826413423925238221193362),(1699,102815814008966),(1700,127005874397233),(1701,708163969013839111175342243872),(1702,11544100917),(1703,9150666051479267631272),(1705,8892199941072773054630),(1706,986406529182908563),(1707,8523413693231168536710),(1708,1094503917571063974),(1709,12416532649),(1710,127008760193063),(1711,995415378779332754),(1712,837764649587949706),(1714,119857237205085),(1718,1288061932712206361),(1721,136901614207105),(1722,1035929631335964806),(1723,12322906976431257542726),(1724,2213875024314650247182),(1725,118209782366343),(1726,136902151184556),(1727,1121530463137620135),(1728,38689869460746876731506730),(1729,38689205305888334693007386),(1730,1013429777154179228),(1732,56826413423925238221193367),(1735,27506272503543844001349638),(1736,102815478538382),(1737,7121285482899320234127),(1738,103916399698089),(1739,121510666248348),(1740,123159933321309),(1741,1013429776415981724),(1742,7140022271288023457899419850735648),(1744,127008761053319),(1745,96768365830279),(1746,127558852501670),(1748,127005942538416),(1750,1008923428546789520),(1751,111829881547431942942285874),(1752,1121528814071316649),(1753,128655344214185),(1754,96718788228417418722279441),(1755,1085496168560730313),(1756,614091105900292546737584013479),(1757,995394484165582994),(1758,4722848421910810181674),(1759,132506252443860),(1760,70428415458710186940809350),(1761,12765628834750780792858),(1762,1288112512663248928),(1764,1103505618394939548),(1765,127008761004201),(1766,136904701657257),(1767,981896331680506002),(1768,123708951314577),(1770,4746653366473757432139193024839814),(1771,16644833409),(1773,15033663521),(1774,9150422813659485626426),(1775,9150548930945954291766),(1776,118208708296839),(1777,14429773959),(1778,4722884429816101527578),(1779,1540340479806816278),(1780,11140472847),(1781,1117015863091470423),(1782,1117015867252736089),(1785,8634058125027579084815),(1786,1080981022584717456),(1788,128648968003659),(1789,9187564043223428407462),(1790,869298093652418713),(1793,1049465171444646094),(1794,12987016787981905428497),(1795,11812520075),(1797,846820508149126327687409426454),(1798,941344690761965702),(1799,128104917180558),(1800,15637749902),(1802,8634058125027780444298),(1803,74960522106096258035064984),(1804,1121520015226929305),(1805,1121514518809747640),(1806,1089987120515678387),(1807,9187293788211378331784),(1808,128106460790951),(1809,1288061930967343126),(1810,1067481767030948006),(1812,123709823656093),(1813,576510784042172438),(1814,4722776344522744111118),(1815,136901480063142),(1816,123708950913169),(1817,10201260055),(1818,74962293200719305290121384),(1819,13208337187767973437478),(1820,11811479567),(1821,129206240805006),(1822,106390194929469433955590176),(1823,126457662332999),(1824,8523413690482456576143),(1825,8486470661089399062662),(1829,130304611582118),(1830,4746653365566915461945481910894726),(1831,869297544836096145),(1832,11812429963),(1833,136905372475561),(1834,136903493427381),(1835,15827662233700365713425),(1836,136354877808745),(1837,8855450582408893153424),(1838,1992482571333195325446),(1840,828762948898177171),(1841,1121523862846480534),(1842,127007485935751),(1843,4722762847470307754006),(1846,13355924648408021327914),(1847,132506251927705),(1848,72543260780689007853240461),(1849,22482518078),(1850,981870491076845706),(1851,927838291402875024),(1852,8855486620552029077654),(1854,129204428841126),(1855,1841985993033465862),(1856,1089973376687415465),(1857,1523775),(1858,132504104665149),(1861,936862535235543207),(1862,117657945956491),(1863,968375087236792473),(1865,842273747646120104),(1867,106115422945453),(1868,134706416476340),(1871,2250764014361141116938),(1872,136902151209129),(1874,1950106471165780006),(1875,13872496542763753201720),(1876,1841985993033531402),(1878,1085473625686319257),(1880,1292580925569687590),(1881,6899911046515666509959),(1882,279803768429039432424491483185),(1883,8855450578559863881872),(1885,136903225057464),(1886,1035951069798907937),(1887,9187568539678109270162),(1890,127005942538418),(1891,10552375365458622414862),(1892,1085495068646301872),(1893,127006546411689),(1894,986391134543888539),(1895,136904701386921),(1896,1013416031379914905),(1897,1013416030842986649),(1898,846816881224440323224990384150),(1899,136901614297260),(1900,1103514964042612871),(1902,130304208887976),(1903,119857236893723),(1904,102815948218507),(1905,8486484121854260568154),(1906,8265123242997524987979),(1907,14430126103),(1909,8633913992795328405639),(1911,963872585039691799),(1912,1085495067438088337),(1913,8634058125023820988487),(1914,70730204160225930078642314),(1915,11806492703664571342873),(1916,968358042658816138),(1917,118207768879242),(1918,1121498024188764299),(1919,4543799557155107736773363735101585),(1920,842274297670189194),(1921,13577312602188029632529),(1922,981868291314892833),(1923,106115489857681),(1924,8671005645374336647302),(1925,869297544030847121),(1926,1558304301049856011),(1927,8744693534779314937998),(1929,15975425339125202829350),(1930,70730204160208885702017159),(1932,6863017558368784269427),(1933,9150666051479267491982),(1934,114363102445583),(1935,329429556983314167756427346892381201023123),(1936,1914089222441812010),(1937,113811266027659),(1938,8634008573884658434183),(1940,38689869393186286123597850),(1941,26297162157932333437730830),(1942,213858971246598),(1944,75264524655624065786445995),(1945,1085497267669303441),(1946,132503232192680),(1947,16174710961),(1949,123708950970513),(1950,123705796829329),(1951,1121528813467541680),(1952,9187573055923462873297),(1956,15827824379233628250182),(1957,106114751635609),(1958,96768432914471),(1959,12765664862997775466522),(1960,9150638968851158327395),(1961,7018293144695921571928420030791706),(1962,136905506693301),(1963,123709286514833),(1964,213858702778378),(1965,96768164479019),(1966,869298094256513184),(1969,38689426653311919024750614),(1970,8486515702034012422344),(1971,123709823811791),(1972,162181455118376),(1973,96766553055271),(1974,123705595469969),(1975,8633990559486484725902),(1976,2176950012070290743302),(1977,1121502422705283232),(1979,72845455256526777952116878),(1980,8633913996644156047532),(1981,75264561576132708304052391),(1984,136354475982937),(1986,1639371844329496620),(1987,1040455771018838151),(1988,103916131229862),(1990,134702859387048),(1991,123709823328401),(1992,9150404801458388541468),(1993,10551929466763845304337),(1994,103916399558813),(1995,3288653839),(1997,3408064),(1998,34156102417216048990494737),(1999,10801235121241416860097930748334522374),(2000,27203745788116975902408719),(2001,1121528813870096557),(2002,11342585991),(2003,113810863341703),(2004,1053947876390813729),(2007,102815948218510),(2008,136905573703833),(2010,12618469225971206258775),(2011,9150404794861318774800),(2012,8265136755452319170704),(2013,1080983767806246939),(2014,9039994594235728453839),(2015,1080983769819512859),(2016,136905372786872),(2017,981902378725490711),(2018,1008911879848329249),(2020,119857237680263),(2023,66498483964537087903039633),(2024,1751941487941246982),(2025,55617266144289887205113992),(2026,85772108693537),(2027,38689205305889983960449053),(2028,4722884429266077171738),(2029,136905506594969),(2030,8154420235271450837128),(2032,136903493329049),(2033,132506654687401),(2034,14905261979072161218600),(2035,23878683293374124623527968),(2036,1085496168627544240),(2037,53175407539324712568250694166359908384),(2039,1085495066498539680),(2040,16711655605),(2041,98967926169768),(2042,837755299107913761),(2044,10469253145),(2045,1080987069696835665),(2046,869298093987930257),(2048,1288149352677900302),(2049,1085473625417654417),(2051,9187573055923462873261),(2052,837755302261776400),(2053,12322933991431280402446),(2054,136904768413849),(2056,106115221422225),(2057,1117012566838542363),(2058,123708011643025),(2059,136349643186265),(2061,117657945514073),(2062,72846488427326089379152024),(2063,1121502421430018193),(2068,869295894763380881),(2072,14630215707),(2073,14631256091),(2075,8117553796212875042955),(2082,1085496168560468137),(2087,6936745975222539288715),(2091,131951059804241),(2095,986402131471908998),(2098,7896044216647773003834),(2099,435805674616520401644369838214),(2103,1013430323420274833),(2107,100949475365900790123339790),(2110,842273747645841542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456446 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f421f9ca970dc1 0x153429640398072 0xc04d8a4e8873 0x98c15f82a288c3) (w 0x38c464644818456 0xc4254c7fb188e 0x1cc4f380648ba7 0x1ce0498b1308fe)) (q (w 0x22c4358c1c31e75 0x1bce1f48c470de6 0x3c6a3e3c2111571 0x19924c5cd19045e) (w 0x3fea4f9c63704a6 0x2f1a506c4d50c12 0x2d2420984570d9e 0x2df45ac8413179a))) (q (q (w 0x3a2a252c64f094a 0x10d461d8d050d5e 0x293e24d84128d9f 0x1436568850d13f9) (w 0x293a4feca55167d 0x33042024a4f886a 0x341421a8ef494ab 0x2b3c5d88bf094c3)) (q (w 0x85c5004ab9880e 0x1b5c4844b138546 0x21c79646d79266 0x2ce61f281bf0376) (w 0x3dc259dc1f31e79 0x3dcc7ae4b4986ba 0x2e161e78bca96c3 0x182a5cdc3b91735)))) (q (q (q (w 0x2f2e4ee8bb1956a 0x26242e084dd0f9d 0x275471e859915ca 0x34c2d64bcd9346) (w 0x268c4018175134a 0x2fc6037848a97a3 0xcca24bc497133d 0x1ea408b89a50732)) (q (w 0xb1431c499f8e56 0x29e231cc653044a 0x8441846538532 0x18cc62c4c21804e) (w 0xd6c19a4c77899e 0x320e1bf832898fb 0xd12649c1fb0c15 0x48463c4cbf86f2))) (q (q (w 0xc5450845258a4a 0x78e0f18fd698f3 0x3306269806314e9 0x110439d80631c29) (w 0x33f673f859899af 0x187268ac64f1e61 0x11343244d2783da 0x34a61168c2a8c93)) (q (w 0x34b6115822d011d 0x34de1548e2109a1 0x131c31a4d3f8d72 0x20f26a8caf90c9e) (w 0x1c44d28a4d0732 0x7ec3074d6387d2 0x35a62eb860a9acf 0x3cda6b5c1cd0d45))))) (q (q (q (q (w 0x35be7628da905ee 0x25526b8cfa307b1 0x1c644aa4d878e2e 0x363638d89549b17) (w 0xb247f48e1714f1 0x14c44fe4d9f8062 0x369e55286091b7e 0x2ad26bbce731aed)) (q (w 0x8b470345398a72 0x1c433b8a4c9b57 0x14e416c4dc7912a 0x2242f786a28a73) (w 0x1bde25186f68bdf 0x17c61f28aa70be1 0x37aa553c2cb1de1 0x363c25d4dd398be))) (q (q (w 0x3d8c2ba858b0bfe 0x268c3fa87e3083a 0x363e06a86c68bff 0x37662e085c31439) (w 0x13e424d807915e9 0x2b3c6d982148937 0x2bd616384f9880e 0x37ae43a80891191)) (q (w 0x37be44580891225 0x24b2397c72f12f1 0x15d4291889b0b2a 0xc6ab4df18ae6) (w 0x37fe64780709bef 0x114c017806d0f89 0xbe0ec80a9014e 0x1c4036c03111b1)))) (q (q (q (w 0x7660fd88a8814f 0x15f2229c1171151 0x14042674e018da2 0x384e4a681ba9c13) (w 0x198c207845907e5 0x10040fd838e87e7 0x198e0388031080a 0x1ebc454874f1ad9)) (q (w 0x319a70bc16d074e 0x139c4a84c6782da 0x8541c78ad49c4f 0x100256ac0710062) (w 0x183a722c0710796 0x49c4914e478d52 0x35b40b6894c9c93 0x397e04490769adb))) (q (q (w 0xd346d98c871b0d 0x114c47781f5152a 0xb246eb8ed3014e 0x1aca54ac0711822) (w 0x94c6d98d5b0ce6 0x1c460882c9080e 0x2a563ba87a3152a 0x2ae62028ab91fd1)) (q (w 0xb24769871f1b3d 0x375c0388a951822 0x94c1248d529b3f 0x1c41648a951b3e) (w 0x114c0df42499822 0x34dc72380830386 0xc42808ec9157a 0xb246eb8ed3014e)))))) (q (q (q (q (q (w 0x92403887271822 0x223422986a2952b 0x29c20390150386 0x30441648dd71da6) (w 0x245412480710e4e 0x114c6b54abd952a 0x94c35c8513111a 0x92454a8915157a)) (q (w 0x29c6eb8ed31152 0x1c9c60880710592 0xb245678ad48493 0x2a5612480711822) (w 0x22448a85011a7d 0xb246eb80310106 0x2bc255ec0711822 0x85c151860915fe))) (q (q (w 0x6fc3ba87a3066a 0x114c0fe888d157a 0x7d480e81c3014e 0xc42808d37152a) (w 0x30441648dd71d92 0x2b5648a80710e4e 0x2b5457fc35b12ad 0x2b5605388a90426)) (q (w 0xa4e10a82930cc5 0xb2448a901d15aa 0x2a540fa82491822 0x375a56acdd700e2) (w 0x1c460882c90526 0x2bfc19a42938492 0xb2457fc2a3042e 0x1dd43d188a91822)))) (q (q (q (w 0x7f44468abd037e 0x29c6eb845300e2 0x34de54a81c30e4e 0x7d46bc816d1185) (w 0x1c40fe888d157a 0x2a540538dd708a6 0x354c12c8afe9aa7 0xb241dc83cb11de)) (q (w 0x1dd43d188a91822 0x7f44468abd037e 0x29c6eb845300e2 0x2bfe54a81c30e4e) (w 0xd3419a82171c95 0x1e8c1498aff144a 0x223455e81bf0eea 0x29c6eb845303fa))) (q (q (w 0x30441648a950386 0x34626b5c0710e4e 0x38d44a5866d0c26 0x96404f8d6b04da) (w 0x85c15182a91c0e 0x2bfc512834d066a 0xb2434082930426 0x1dcc41682491822)) (q (w 0x2af40df87750f46 0x114c03881fd111a 0x70c39380a71bae 0x2bfe56a84b1152a) (w 0x1ce449184171439 0x24bc174801b0a5e 0x11a464283350ace 0xc8418f888108e2))))) (q (q (q (q (w 0x28944a58955069a 0x3364136871b042a 0x1dd43d188a904c6 0x276425e86070492) (w 0x152455e81bf0eee 0x1adc26a814715a2 0x1c9c60882c915fe 0x114c03881fd111a)) (q (w 0x70c56a80a71bae 0x35641384417952a 0x321c10b89551c0e 0x2894109834d066a) (w 0x23bc6a983b90cc6 0x1dd43d18259082e 0x92452f8abd037e 0x1adc26a8147082a))) (q (q (w 0x1c9c60882c915fe 0x114c03881fd111a 0x70c56a80a71bae 0x182a0a3cd37152a) (w 0xc041738955148a 0x2b4410b84b30f42 0x5ec1518ce30a02 0x33e40c68c691e66)) (q (w 0xa4c49782851fde 0xd3447783b9042a 0x29542028acf1796 0xc40a381fb1da2) (w 0x1c416480a71bae 0x1c3c0a3c2491822 0x9260388403064a 0xb241638e271119)))) (q (q (q (w 0x3e8c061429380e2 0x328464580c28603 0xb2420bc1470062 0xd347e0466380e2) (w 0x1dd43d183350e37 0x308c4548117037e 0x51c0e186630c9e 0xa9c04182a3042e)) (q (w 0x29c03887270592 0xb541808d728cc7 0xc43318407080a 0xb5603882c9028e) (w 0x216c477816d1625 0x114c37483cd1186 0x101460d834d15c6 0x29c0a38071080e))) (q (q (w 0x105c038430185aa 0x1b2c7108578882f 0x51c0188d170e26 0x3d9a331c07103f6) (w 0x245427a84cb093a 0x104c38b894b0be2 0x7d44618d170dca 0x24bc1dc81fd111a)) (q (w 0x255433189230e32 0x335466c88ef05ce 0xcd41a68401066e 0x20c0df87750f46) (w 0x114c10b81c3054e 0x13c418080a703f6 0x38840a3865505aa 0x1c9c20b82a30062))))))) (q (q (q (q (q (q (w 0xcd41a6871300e2 0x20c0df87750f46 0x114c15182a7042e 0x1c9c18081c303f6) (w 0x29c278814700e2 0x1c4c0a3430185aa 0xc0416a82bb15c6 0x1c9c4b3441780e2)) (q (w 0x256c0ab44f5814e 0x7d446184f511de 0x386420188a908a6 0x1c3c72a8955185e) (w 0x85c20b8e211eaa 0x2b8c05384f10062 0xb0416a82bb042a 0x17c60a380710602))) (q (q (w 0x188c32a8fbd0049 0x1c7c38787130e42 0xf2c70c840302ae 0x2b8c16384f10062) (w 0xb0416a82bb042a 0x17c40a380710602 0x34140a48922804b 0x2945c784eb0332)) (q (w 0x188c00786690152 0x213c333821f0dc6 0x8343a486170f12 0xe9c51983c30e82) (w 0x51c37a816d153a 0xaec10a8307055a 0xaac04186250582 0x9447782e70be2)))) (q (q (q (w 0x22a40e680a712aa 0x1c418082c7111a 0x13c2052c2d50e4e 0xaec10a8ae3084a) (w 0x1c418082c105aa 0xcdc11c80a48153 0x1d9442082e715da 0x1ddc3ad87750f46)) (q (w 0x1eb454e83b91c32 0xaac0418b970ee6 0xb1c44681c70be2 0x230c0b680a70602) (w 0x255401288ef0152 0x1c9c0a382d509e2 0xee470c845300e2 0x5b43b987ad153a))) (q (q (w 0x255401288ef172e 0x71c05384f1028e 0xb1c44680a91186 0xaac04182d50602) (w 0x51c7aa80710be2 0xc0416082bb042a 0x3d540a3402580e2 0xc0416082bb042a)) (q (w 0x365c7b340a580e2 0x252c5ca871d122a 0x213c37186150c4e 0x210454e83c30e92) (w 0x1dcc10c8a330f5a 0xb9c711816d09ea 0xb1c44681470dea 0x2a44618215060e))))) (q (q (q (q (w 0x103c0528955128a 0x9416084170cc2 0x22a403883010576 0xb5405384f108a6) (w 0x386c2d88bc28153 0x2a447781570c12 0x51c0188e190806 0x29415d8ae309e2)) (q (w 0x198422c840f1026 0x9403883010582 0x1842054c41705aa 0x204c05483fb1bfe) (w 0x2b8c01280a5082e 0x13c418082c10576 0x960a3807105aa 0x3d544778d6d12a9))) (q (q (w 0x45c0a380711c8a 0xeb41ed40a5814e 0x7d446188a9014a 0x13c403883fb03f6) (w 0x296012828515c6 0x101c16082491fe5 0x1c41428ae3014a 0x319c71140a5804a)) (q (w 0x2a6012825905ce 0x10d448a82930445 0x24bc6cb8bc30cc2 0x70c72a87130e42) (w 0xc40ab81fd111a 0x2a4477826d1296 0x10047f98f5512aa 0x7d446184531d42)))) (q (q (q (w 0x13c40538e191152 0x940a380a516c2 0x88c48a414980e2 0x1c840c984d5125e) (w 0x252c72a81490c12 0x255405488ef04da 0x3a842008ff31eaa 0x7d446181c31152)) (q (w 0x2d8422981fd111a 0x13c40528e19004a 0x5260538071028e 0x52c239869d005d) (w 0x184c07786710cda 0x2b1c29b863d0ace 0x1dac2a486e50012 0x24540c984fb098e))) (q (q (w 0xaa449780831f3a 0xff40fe888d0e32 0x20b470b82e504ca 0x1ddc3ad87750eca) (w 0x70c1a68a01042e 0x1dcc4a880a912aa 0x386422988a91c46 0x99c4a5816d014e)) (q (w 0x2d840fa88c304b2 0x13c40388147014a 0x524571826311de 0x182426a8727004a) (w 0x1c6456c402f89e2 0x16fc0548955144e 0x22a47118773005e 0x23bc0b680a708a6)))))) (q (q (q (q (q (w 0x99c0fa88c304c6 0x945b0814915c6 0x51c27880a51c32 0x86c07a40ef80e2) (w 0x158c08740f58432 0x25142d7813f01da 0x2464239851b01ea 0x20c497819118de)) (q (w 0x1dac15480090e32 0xbc2df860701de 0x28044aa82dd042e 0x252c0b680a91c2e) (w 0x98c132826711de 0x2b8c1be83fd04e6 0x230c2298149069a 0x2d8445481c303ea))) (q (q (w 0x13c405380a51c32 0x51c03887270062 0x35f2017c02504b2 0x51c2038405050a) (w 0x29603882c9004a 0x1b64497851b1e19 0xe9c16e80f50e32 0x25343d68a2712aa)) (q (w 0x9640dd8a010ee6 0x98c47782730386 0x1acc384834d1296 0xa244e4861f128a) (w 0x22a408b82670592 0x941428a25070a 0x29405380710e4e 0x3582054c147005e)))) (q (q (q (w 0x208c0418b53042e 0x321c17387a5190a 0x98c47782650386 0x18fc1a682671296) (w 0xa244e489450d66 0xe1445481170592 0x1c40128285144a 0x2960a380a5014e)) (q (w 0x5ec0528d8b125d 0x9413188ef0152 0x394c7c64025805e 0x51c6b984010e1e) (w 0x94038802f0592 0xbe78a8fa6804b 0xb1c4454071813a 0x29e7378452814b))) (q (q (w 0x3fc0d384ab1991 0x2a6109817f07a2 0x2a46468a551fa9 0x18ec43140ef8386) (w 0x9447488fd0dfa 0x32340e1906e81eb 0x22d410a410f8ff6 0x2ee4478414784ae)) (q (w 0x3f1437480f08293 0xb1c60d40f18386 0xaf4161821482af 0x86e1f188fc8333) (w 0x2c9a111c0251345 0x73c4384249804a 0x74c72b429383a6 0x223481989031346))))) (q (q (q (q (w 0x16b216ac025122a 0x1492180c17908de 0x152c47e43c382ea 0xb9c1a787b687c7) (w 0xafc73e4417847a 0x120c2ed9036884b 0xbde17b895488df 0x2552255c6e712a9)) (q (w 0x1aec37644eb8db2 0x13d635d86f089e3 0x2552292c6bb0c45 0x1b544aa454b8da6) (w 0x16c636489548b5f 0xc0a1fac02507e9 0x1aec2a243038d76 0x17c601289788a8b))) (q (q (w 0x1c12300c0250c01 0x943834623804a 0x198e01287028c4f 0x2552298c53112a9) (w 0x1aec29f45378a6e 0x150e35d85428a7f 0x25522a3c6bb0a8d 0x94352453d8a7a)) (q (w 0x19c601286a08cd3 0x1c8a301c0250c05 0x1aec377469d8d76 0x1a9637289548d43) (w 0xfc217fc2ff12a9 0x9435343f1804a 0x1b2601289d28d4f 0x25b2365c02514cd)))) (q (q (q (w 0x9454346d3804a 0x1b6635d8ac28dab 0x20f2372c02515c9 0x9459746e7804a) (w 0x1bbe0128aee8ddb 0x2f0a378c0251029 0x2df44aa47038d76 0x1c1e01288188e0b)) (q (w 0x2612384c0250ea5 0x943954717804a 0x1c8e01288688e33 0x21aa393c02510cd) (w 0x94430472b804a 0x1d6e0128b2c8ea7 0x300a3b2c0251349 0x1aec61247778d76))) (q (q (w 0x1e8635d8c008f13 0x109a3d2c02510d9 0x941ae44278d76 0x1eb6636895486bb) (w 0x30323dbc6bb191d 0x944c448138d76 0x206635d8c34902b 0x307241ec0251305)) (q (w 0x1aec2d9485b8d76 0x2186012898c8b67 0x309a433c6bb16bd 0x946954869804a) (w 0x21b64b9895490d7 0x17b2440c025130d 0x1aec76c45ed804a 0x24660128b2a916b)))))))) (q (q (q (q (q (q (q (w 0x1f824a6c0251ded 0x9443147e1804a 0x256e35d8f7a90c7 0x3602104c0250411) (w 0x942e64967804a 0x25b60128d828b9b 0x36d24b9c02515b9 0x9458d4979804a)) (q (w 0x26160128d9c9307 0x21324c3c0251bc9 0x1aec0c7484d804a 0x18160128604831f) (w 0x20fa4c4c025131d 0x1aec406483f8d76 0x1ca63948954901b 0x38aa4bec02512f9))) (q (q (w 0x1aec55f498d804a 0x250635d8940931f 0x17ca261c0250985 0xb644aa45f38d76) (w 0x268e01289a685b3 0x2fda1f0c02507c1 0x9457349a58d76 0x20ee012883a934f)) (q (w 0x27d22fcc6bb0bf1 0x9471e49d38d76 0x28060128f2893eb 0x3a024b5c02512d5) (w 0x944224a338d76 0x1f7635d87dc908b 0x32b2522cf5512a9 0x1aec78f4a5f8d76)))) (q (q (q (w 0x2a1e35d8cee94cf 0x118a54ac6bb1d31 0x947ec4463804a 0x20160128804957b) (w 0x318a42ec02510b9 0x947b14abf804a 0x2b560128e2c9587 0x2b2a56cc0251b79)) (q (w 0x942254acb804a 0x20d601288348897 0x2dc247fc02511fd 0x947334add804a) (w 0x19e012806695c7 0x2552386c70d12a9 0x1aec2624a7794ee 0x2b9635d8ebe898b))) (q (q (w 0x24424d5c0251355 0x401c4aa49118d76 0x3ce01280f295cf 0xce01286bb0065) (w 0xea2577c02517f1 0x30b44aa43a98d76 0xfe61fc895495ff 0xb8232dc0250cb5)) (q (w 0x9449b42e1804a 0x23ae01288ea926f 0x29320b8c02502e1 0x941824a4d804a) (w 0x1c5635d8714860b 0x171a3ccc0250f31 0x9450a45c7804a 0x2c4e62b8954942b))))) (q (q (q (q (w 0x307a35fc0250d7d 0x9436b4b1b8d76 0x2c9e0128bcc8daf 0x1d82286c50d12a9) (w 0x3d044aa47618d76 0xdc61b889549657 0x3872596c0251691 0x12944aa4b2f8d76)) (q (w 0x79601281e4894b 0x2d2601286bb1881 0x2f424cfc025133d 0x940f14b5f804a) (w 0x2d8635d8c3883c7 0x29aa5b8cd6f12a9 0x369c4aa4a6b804a 0x2e3e0128d7696fb))) (q (q (w 0x1bda29cc53912a9 0x942ff46f78d76 0x17fe35d8cf2804b 0x25520a3c14712a9) (w 0x3edc43c46bb9fb6 0x2c8e5918f8e92ab 0xef41cf82750cfd 0xd4c1a7832f0e82)) (q (w 0x23a21cfc7510f82 0x4d470046fd8dfa 0x2e561bc870f17fe 0x23d25dcce5b0a89) (w 0x2ae2073c8f901ce 0x83c53d4ab98592 0x2f0e80b893a94f7 0x1b625e6c8811275)))) (q (q (q (w 0x18547904bd18a66 0x242c4868bf78e56 0x3b8c3364bf99732 0x300639587bd1596) (w 0x300e492858d1259 0x1a04600c1b91801 0x334453c4c0d84b2 0xc01882c91c0e)) (q (w 0x306e30a89449823 0x3a0c39587bd0cda 0x9643408c0d0e42 0x1a0412c867317f2) (w 0x1f763ee8b3e981b 0x30363398c0d1295 0x3b743558e2f1a9d 0x8b44e685f30552))) (q (q (w 0x16e339805b0a4a 0x252a60ec0ff035d 0xd347424c1f8ce6 0x1ea43a88d0f0742) (w 0x347414c8d14984b 0x194e3298636984f 0x255c1738f130e31 0x26be4d788ef11b2)) (q (w 0xf941738c250e31 0x26bc47788d91206 0x194c3558e07042e 0x964349805b184e) (w 0x19cc1448c0d0a4a 0x3894355863680b7 0x26be1ab8d0e8d57 0x16a606c109035d)))))) (q (q (q (q (q (w 0xda448a405b84d6 0x1cac3de866f0e42 0x9c460f82590d02 0x6e4144867300b6) (w 0x252c565891480b7 0x19cc0dc82590d02 0x16e02d8d8b125e 0x24a44db8c3d0e55)) (q (w 0x26de20a84b11732 0x22ea565ccdd1171 0x2b2c314861515aa 0x1c64395899d1046) (w 0x3b7460e80ef1597 0x2bc42588b990ef6 0x2640418415095a 0x26dc1d683b50012))) (q (q (w 0x103459984410ad2 0x133c14d8a790c7e 0x279c13887211b1a 0x104424f868909ee) (w 0x19cc02d82890d2a 0x37c06c857c983f 0x100451e8acb035e 0x26dc60f83f304a6)) (q (w 0x12c45cc84410ad2 0x1054256840d15e2 0x26404184110d12 0x1c841da8b330012) (w 0x18fc13883ad1b1a 0x127c267829b14f2 0x16c34a84f713ce 0x27a2129c2890ce6)))) (q (q (q (w 0x6fc45981111422 0x182446748b399ba 0x1e4c088858d1422 0x248c29185751362) (w 0x363445987751406 0x4445088fc28f27 0x3bc3c9892e9167 0x32ac4ab8edd183a)) (q (w 0x14941298a61184e 0x1c846c683ad0762 0x26414d8009076a 0x2ccc13884150106) (w 0x12b44f38689099e 0x1a5420884f7093e 0x2e64144867315e2 0x22e2077c05b0962))) (q (q (w 0x2392129c8bb10c2 0x1a4a24fc8e710c2 0x3be339828901de 0x4042144c1fb08a5) (w 0x19045a944ad83ee 0x1a260418a808ce7 0x1b9a349c4ed1d69 0x72c45d479385ce)) (q (w 0x27a604681c0936f 0x1c8a51ec1fb1131 0x3d3a530cc7f1406 0x5e40de8a818092) (w 0x1b942228dd90e72 0x298409081250362 0x6c611188030e9e 0x333a565c56302bd))))) (q (q (q (q (w 0xc7410a4af19986 0xf6614583d89667 0x3ff260fc2c707fd 0x38a2612c9cf059a) (w 0x1caa616c1f51a3e 0x347c3054c2f93b2 0x30e62eb82d8986b 0x182a61ec1ef1869)) (q (w 0x32a434a4c4183de 0x14147788c9f1c42 0x1f7262bc0990552 0xafc4e44c638f42) (w 0x2f165e78bc49393 0x1b8a5e7c2651e45 0x1d24425882b0c9a 0x19361a783530efe))) (q (q (w 0x1dfe10782630185 0x3f72425c7791469 0x28d62b1815f162e 0x5e19980170661) (w 0x26ca58bcceb1261 0xd40b246cd8d9a 0x16343964c67939e 0x31a618f82148e5b)) (q (w 0x155628f855510d1 0x85200cc5230031 0x156c29f4c6d9c22 0x2d64190821498df) (w 0x322e16282bf1f82 0x88a647c35707e1 0x10442784ba19742 0x32a618a8400993f)))) (q (q (q (w 0x240a656ca231769 0x1d5c04747d58faa 0x33261a68f189987 0x33761ab858d0d3d) (w 0x2202671c1390ec1 0xadc3344ceb8d26 0x7cc6b44cef89e6 0x20c088837499e7)) (q (w 0x334e66989b286eb 0x33e66c687210a8d 0x1336049899b0999 0x345e0e181a91919) (w 0x26040728cb30011 0x1ff60bd87fc9a57 0x2aa61498aa91151 0xc443c8b9910c5))) (q (q (w 0x1ff63fe8afa9a6f 0x34dc1dc83b710ee 0x289c7cd4d3790fe 0x157c0c94d538062) (w 0x16fc0ce81af040e 0x146c2d685a7090e 0x2cb20cec0311aa6 0x6fc0dd8361010e)) (q (w 0x1c643e0899d07ea 0x226c47a88e1077a 0x2e641dc83b7033a 0x6760188aa90962) (w 0x171e0188aa90b8d 0xb6c2618aa51275 0xea441c855b0e22 0x171c6c683b70e06))))))) (q (q (q (q (q (q (w 0x1ed467d8057033a 0xcfc19e8d3709a2 0x292415382ad0556 0x24241806300c2) (w 0x4d455480e51302 0x146c69584650062 0x220cec4b10222 0x2604072819d00ba)) (q (w 0x2604004419d9a56 0x183c3f945c781ca 0x24c19e82aa9a6f 0x171c03185c7033a) (w 0x190401945c79a56 0x130c49c89351262 0x292410b8b5d0e22 0x26042588b990556))) (q (q (w 0x141427f85310aba 0x171c26885031336 0x18c242819d0126 0x3944c080091a56) (w 0x8454487568067 0xcc072813d1832 0x12160988008833b 0x1d5a0cec0e5033a)) (q (w 0x151c09e8c191b0e 0x1214019819d01ca 0x334c269413d81ca 0xc424185d31ad2) (w 0x6a20cec1c30006 0x70c4d9806f0d5a 0x345a242c03110be 0x6a2028c05900a2)))) (q (q (q (w 0x12120d4c05700c2 0x15042af81c30c16 0x238a0cec19d1abe 0x1d92242c9250ffa) (w 0x182c0f784ff890e 0xcf438884c3090a 0x292415587b519f6 0x4442588b990fa2)) (q (w 0x3a340ce80030a36 0x15042ae840f1abe 0x1194072803319f2 0xce09e805d00c6) (w 0x32ca0cec1ef0351 0x32ca019c13d0066 0xce09e80330906 0x248a09ec5f31a9d))) (q (q (w 0x4442588b991742 0xcc2bb84150a36 0x171e0f58bac8067 0x8401485b909a5) (w 0x17ce01980e50286 0x1ed647b8a6b1201 0xc2698d870915 0xcc0a180210052)) (q (w 0x17cc2a084110a8e 0x75443f45f381ca 0x2eb61648e3a9513 0x366424284870bd9) (w 0x6545d6820719b6 0x292c28d81111842 0x119409d80210006 0x134c26a8a7101ca))))) (q (q (q (q (w 0x2e6409d80210f2a 0x104407280330962 0x361c381855b0abe 0x220cac5f30aee) (w 0x3940ca813316ee 0x3be20cac5f30aee 0x3e9a242c5f301ca 0x74444945ed8cfa)) (q (w 0x842f684d28cfb 0xcc07284850276 0x17cc2bb8c9b090b 0x17cc2bb8195132a) (w 0x39467b41958e3a 0x17cc2bb84d30bdb 0x16e42f985771966 0x2eb666082aa932b))) (q (q (w 0x308646687fd1189 0x1b3c04d8cc11e45 0xd5c6b14cd38a4a 0x33de3fe892d11ea) (w 0x18bc46d83e10e31 0x32da1f0cc2119ee 0x334c04d8c219982 0x3bf43874cd399e2)) (q (w 0x894770818f042a 0xb1c7914cf788c2 0x171c67b84ff188e 0x24c269806300c2) (w 0x4ec5928cd314e2 0x12c45cc8cf1004e 0x3941d480330222 0x157c20881950a4a)))) (q (q (q (w 0x17cc2bb87030ab6 0x26c5d644ff932a 0x17cc27f89950aee 0x2cdc00444ff832a) (w 0x104407284ff0916 0x17cc4ca85770e06 0x3c7436544ff832a 0x2c9608884b11732)) (q (w 0x2e6436580831841 0x30ea59bc0030962 0x26c527845d0a96 0x4445928531166e) (w 0x15dc27f8195132a 0x286a22ec0330be6 0x33040d48f230206 0x26cc33a809b1966))) (q (q (w 0x6544ca899b0353 0x17cc2bb84ff0a62 0x70c07280030276 0x6a22a5c03308ba) (w 0x13bc20941a98386 0x24c266847f00ae 0x6544ca854b0352 0x17cc2bb84ff0a62)) (q (w 0x70c07280030276 0x1782049c03308ba 0x26540498cb308fe 0x17cc2bb84ff0a62) (w 0x240998a4a8127 0x2e646f986ca8353 0x39408881a90962 0x24c0ca89950aee)))))) (q (q (q (q (q (w 0x26453a41a98be6 0x6544ca80930352 0x1342049c5f30aee 0x17b453a8195903e) (w 0x121404985f30aee 0x6a62f985771936 0x324c307855b0325 0x674269445d83f6)) (q (w 0xf82028c051191a 0x54c387818f08c2 0x324c29280510c16 0x31c4298855f0aba) (w 0x13ec28181930a02 0x654268846500c6 0x4ec5bb809b1966 0x15dc04981a90006))) (q (q (w 0x12c45cc80330be6 0xce072851b0222 0x1462a085431b15 0x24e1e78dfd1a19) (w 0x3966c3861f09d5 0x5540f6824d080d 0x54e01880030276 0x2bf20cac54505b1)) (q (w 0x4ec0aa8153199e 0x273a0a9c0310006 0x7b40a9816500ea 0x1d601880030276) (w 0x285c0f682bb07fd 0x40c0a781ed07fe 0xc4001813b00ea 0xc693813a80eb)))) (q (q (q (w 0x1d603a8ccf0062 0x594123824d0549 0xf5c667819f139e 0x53e02f805903da) (w 0xa9c15d89cf15f9 0x1d402c805f029e 0x16601880030276 0x189a03ac2fd0429)) (q (w 0x40c0d3413b9f02 0x47608e8c7c829f 0xc46d88d150465 0x55653d8e3482a7) (w 0x12540a58acd0299 0xdb47598964833b 0x1ba427c419f8426 0x2dbc0198d108353))) (q (q (w 0x176c0c081aa854b 0xbf616282a88357 0x6fa1f0c3bf13c1 0x1f044ce83f51bd2) (w 0x67c1138214890b 0x22c0bc81bc833f 0x13360898ea8844f 0xbf2275c1751791)) (q (w 0x142430442fd844a 0x13e63fc86b689df 0x13fe4858cff1105 0x14c615b81d31089) (w 0x10542a1c51b0afd 0xfd22a5c6290d8e 0x18422afc1bd12c2 0xa2c16d45e18bae))))) (q (q (q (q (w 0xa4e59d82928bdb 0x31222f9c7f30ff6 0xf94709461f8a66 0x1066107841887cb) (w 0x15c240fca0b0375 0x415c2f8496181ae 0x207a4cac709101e 0xfbc675481f82f6)) (q (w 0xac415a83c70b8a 0x10d4378892287df 0x4dc2ab49e1882a 0x282e59d888c8aaf) (w 0x3fe40e881cd1276 0x76e0ed885c942f 0x2eca525c1111a21 0x162c0228175002a))) (q (q (w 0x298436587651742 0x263c2de4a4f8a46 0x2b36320862694f7 0x1f1257ec1b9185d) (w 0x169c2d6804517b2 0x16442c38aeb0fc2 0x1cba2c3c1b90a46 0x6e411145918b1a)) (q (w 0x1c660dc87188b4f 0x2052397c58f0be1 0x7dc0ab4b258372 0x2cde7ac8dd882af) (w 0x1b943a784dd044e 0x2dbe0dc8223102a 0x17f46ec8447171d 0x398478c45fd8372)))) (q (q (q (w 0xccc50481ba96ef 0x9440af4a098372 0x94607c81ef18b6 0x6e447e86fd1499) (w 0x8f46a08b969733 0x3d43a782e304ea 0x1d9448c89731732 0x1bf445e88e90446)) (q (w 0x3d60dc88fd0c76 0x2052171c07918e5 0x18ee0dc8ae3096e 0x2a3a07acd3301e9) (w 0x13265fe822d0992 0x251a37ec1b90e4d 0x2f6444047278c2a 0x325c10f84d7083a))) (q (q (w 0x18ec3a287470f1a 0x1d943658177011a 0x88e0dc82230fc6 0x546151815107fd) (w 0x12442b885890335 0x1dd45a787fd1406 0x24ac291821b0232 0x336a0cdc8a311d2)) (q (w 0xb9c50441018202 0x106210dc8e91f7e 0x6e43b248158576 0x251e097857c8ecb) (w 0x19fa1fac1b907e9 0x6e40dd467f8372 0x6fe0dc81be8377 0x7020dec1b90379))))))))) (q (q (q (q (q (q (q (q (w 0x6e419941c18372 0xcd60dc83348667 0x26d21f8c1b907e1 0x6e419849b58372) (w 0xcde0dc83368663 0x2b7a365c1b90d95 0x6e43724adf8372 0x1b9e0dc86e68dcb)) (q (w 0x1c1a376c1b90dd9 0x6e438447078372 0x1c5e0dc87168e13 0x1caa391c1b90e45) (w 0x6e43a9472b8372 0x17de0dc85f68ea7 0x1e925bac1b916e9 0x6e44ba47a58372))) (q (q (w 0x20f60dc883c92eb 0x21a2430c1b910c1 0x6e444048698372 0x79e0dc81e69103) (w 0x218a3f0c1b90fc1 0x6e44b348638372 0x25b60dc896c92cf 0x21324c1c1b91305)) (q (w 0x6e44af484d8372 0x26260dc898892bf 0xfda3a6c1b90e99 0x6e434f43f78372) (w 0x268e0dc89a28d3f 0x20ea4d3c1b9134d 0x6e451c483b8372 0x28060dc8a009473)))) (q (q (q (w 0x1cd2351c1b90d45 0x6e479547358372 0x21160dc88449733 0x3e7a01ec1b90079) (w 0x6e43984bad8372 0x2afe0dc8abe8e63 0x3f9a561c1b91585 0x6e47f54bb38372)) (q (w 0x2b560dc8ad49793 0x1ffa56cc1b915b1 0x6e441a47ff8372 0x1f7e0dc87de906b) (w 0x2b8a14ac1b90529 0x6e47634ae38372 0x26ae0dc89aa9843 0x2bba079c1b901e5))) (q (q (w 0x6e454f4aef8372 0x196e0dc865a953f 0x20ba170c1b905c1 0x6e449b482f8372) (w 0x23ae0dc88ea926f 0xc12526c1b91499 0x6e43cc43058372 0x107e0dc841e8f33)) (q (w 0x1b5a217c1b9085d 0x6e459346d78372 0x7960dc81e4964f 0x267a5a4c1b91691) (w 0x6e45af499f8372 0x78e0dc81e296bf 0xb52012c1b90049 0x6e412442d58372))))) (q (q (q (q (w 0xe7e0dc839e8493 0x358a617c1b91b8d 0x6e45c74c3b8372 0x29ae0dc8a6a971f) (w 0xf0a2f7c1b90bdd 0x6e467f43c38372 0x94e0dc82529893 0x33723dac1b90f69)) (q (w 0x6e46474c7d8372 0x1cb60dc872c991f 0x2e821bac1b906e9 0x6e43c94ba18372) (w 0x29860dc8a608f27 0x2fda4f4c1b913d1 0x6e424f4bf78372 0x5e0dc8016893f))) (q (q (w 0x2f320d8c1b90361 0x6e42aa4bcd8372 0x4760dc811c8aab 0x89a242c1b90909) (w 0x6e427f42278372 0x14c60dc853089ff 0x212a2afc1b90abd 0x6e44ca484b8372)) (q (w 0x207e0dc881e932b 0x293a1f7c1b907dd 0x1c02c41b98372 0x2a600380a880b3) (w 0x28f20cac1951abd 0xc43ff4a3d8062 0x293e69380748fff 0x112a64dceeb1975)))) (q (q (q (w 0x1404286444b8396 0x296e0188a5a8a1b 0xfd241dc3951075 0x1abc2674cd3869a) (w 0x8b404d89cd1c0e 0x336e2418d8b0a4a 0xc2b4809b0e75 0x2d146464cdd8906)) (q (w 0x34d44714b459366 0xab47284ceb8eca 0x16fc48185bd10c6 0x44467580311102) (w 0xc43ea852f0afa 0x2a5c297846f03be 0xc470484cf09aa 0x33744918ab70a4e))) (q (q (w 0x1c8404d848319b6 0x218c48141df8e3a 0x1f5472882ad156f 0x336e01884a90062) (w 0x2d4413282db1c0d 0xc4524822d1e36 0xc451982da96a3 0x33760b689729467)) (q (w 0x381c10b8253093e 0x105412c82651466 0x2a6c5808f2284a7 0x32cc5a8825300ca) (w 0x1c7429280310906 0xc43ea81df1b16 0x1cea129ccdb0136 0x33aa580c4830006)))))) (q (q (q (q (q (w 0x15f40888d0112fa 0xc580852f0b7a 0x27aa5a8c4130906 0x29241168d4f04ca) (w 0x2aac6e8895d16a2 0x1c74292825312d2 0x120c66d85d30136 0x24ea129c1df1b16)) (q (w 0x14bc7b3881912fa 0xcc4c7822d1602 0x26c4ae846f0bb6 0x77c6c584830006) (w 0x8ca0efc72104a6 0x261c463420f841e 0x32da129c86311b6 0x120c558800300be))) (q (q (w 0x2f324b4c1df0136 0x26cc29785bd0b7e 0x13542938a971822 0x32dc132871d099e) (w 0x120c55881df12d2 0x218a580c09b0006 0xb1c42a84a90faa 0x25742ed8d0b0bf2)) (q (w 0xab424184cf09aa 0x118404d8709106e 0x3964353485583be 0x2064384883712a2) (w 0x2c0442a85bd0a5e 0x362c26784d512ba 0x26c24189691562 0x14bc2de4855855a)))) (q (q (q (w 0x133c4ae8ab50326 0x212a580c4830136 0x16fc0e184011102 0x11bc2de80bf07b6) (w 0x13544ae852f14e2 0x219c1238055099e 0x1f041198211048a 0x381c7108a790e32)) (q (w 0xc65b82651966 0x362c38e8b0110aa 0x120c558846112d2 0x79a425c1df0136) (w 0x24ec4818c2f0cee 0x43420081610faa 0x43638c87c107b6 0x240c46c89af12ad))) (q (q (w 0x79e38c87a9093e 0x258c173886111a5 0x7b41dc85f10742 0x79c20084071276) (w 0x16f4019876d021a 0x212c209899b0946 0x169c38c89d50ea2 0x127c1088a7910ce)) (q (w 0x8cc7108247048a 0x2c0442a8e07042e 0x1c7465b825904ca 0x1c00189691b16) (w 0x1354659841512ba 0x120c5588461099e 0x1f22086c1df0136 0x94a0f3c1271002))))) (q (q (q (q (w 0x6140b384a90faa 0xab40ef8d8b0316 0x1f2446c41859ca2 0x8ce49185a70e9e) (w 0x8cc0e1860b0d99 0x39440c282c71436 0x4340ef81670b6e 0x120c4ae8bb0830b)) (q (w 0x1b344d442538136 0x6341298af50eda 0x26c390871d0386 0x342c02885bc84a7) (w 0x26c267800714e2 0x1460c2810d0906 0x2f3c57a81f701e5 0x135449d8051058e))) (q (q (w 0x120c390871d099e 0x94e129810d0136 0x16f444c851b1741 0x25741298ab51926) (w 0x120c0c28cb3082a 0x77c08689230136 0x128e7108a7884a7 0x94c1648e07179e)) (q (w 0x120c38e8cb303be 0x128e2518e0684a7 0x1ea41fa87f1118d 0x3e042b745b78f82) (w 0x19da3fbc9230fee 0x1fdc2db834d02c2 0x42428d803313a6 0x18dc040821708de)))) (q (q (q (w 0x128c15686af0ca6 0x248c6598415042a 0x1c746c5852503be 0xbf401f84cf152e) (w 0xc4ae810d0e76 0x149c1298e091366 0x20604d8483030a 0x20604082bf179d)) (q (w 0x2ba40328a9b1ce1 0x1f5455b40658136 0x237c18f81a70ff6 0x1bac0a1807f0e1e) (w 0xb6c4cd80bd0176 0x18dc78d865718da 0x2ba403280550532 0x1cec2678007055a))) (q (q (w 0x77c08687210006 0x1c742418d8b0a4a 0x204129809b030a 0x419c2ec8c4680cb) (w 0x374c571407f8386 0x176c08485c71132 0x2e40af41099246 0x50c101810702c2)) (q (w 0x1f544818a4d069a 0x37444cd807f0212 0x1c84267841512ba 0x32cc0ef8e2104a6) (w 0x1c7038b09044a 0x154001810d0e76 0x120c0c28065054e 0x49c5d040558136))))))) (q (q (q (q (q (q (w 0x16f428d88d900cb 0x20402a8051156a 0x10540868923030a 0x120c04d8cb312ba) (w 0x18fc43e405183be 0x252a02ac71316ee 0x16145ef407f900a 0x22044bd8bd90b16)) (q (w 0x1c24407872b13b2 0x2e608881be8103 0xba43e241098106 0x3f4a086c3330daa) (w 0xb4c1668215139e 0x240c01a8079017e 0x376c0ea81d7111a 0x104c56981c31276))) (q (q (w 0xdc40e18009135a 0x15f205fca171152 0x2fe05f81858a7a 0x220efcafd0a0d) (w 0x2fe05f8185160e 0x2a520c2cbe9097d 0x30546ed4203864e 0x94c5418d6684a7)) (q (w 0x2cec49d42538386 0x94c481885f03ae 0x15ea129ca171152 0x117c22b8c5b0a8a) (w 0x359c2eb8ca50bba 0x230c481893b1c52 0x22340e381d303aa 0x2fc50b88a904a6)))) (q (q (q (w 0x2da40ca40bf8386 0x359c2eb8c3d08be 0x74c46189031c52 0x94e20981c3038e) (w 0x17840ae80df0a81 0x2fac284803b10be 0x70c2098253111a 0xb4e05f81c305be)) (q (w 0x3b216fcb3b10bd 0x64400486e705ba 0x49c1a68e4f006a 0x3db42b18acb1fba) (w 0xc430588d91646 0x2fc49181c305be 0x177471442d385a6 0x71c0e988c31206))) (q (q (w 0x2b72169c2d3111a 0x248c04981272066 0x15ec58a80f90342 0x117c22b891502ba) (w 0x359c2eb88d9186a 0x230c4818e290062 0x22340e381d304a6 0x104c28781c30826)) (q (w 0xb3c13485aa8127 0x23cc0c886fd144e 0x393c4e780b3015a 0x16fc5658fdd125e) (w 0x359c5918f6d1e76 0xb4c0e182df0c16 0x28d430540ad8126 0x103c1698003015a))))) (q (q (q (q (w 0x3fe2049c1c30126 0x24c45481cd1416 0x19ac13d825e8127 0x37ea056c46d1cda) (w 0x208c39540b3845a 0x2bf42fa419196a6 0x248c27280a1162a 0x94e5ec8c968343)) (q (w 0x20dc12083bb12d5 0x1c24124884510c6 0x111424a80d68483 0x188c35e833284d3) (w 0x18ec365427b86ae 0xbf63fa85a685a7 0x11be2588a310c1d 0x3634497879911dd))) (q (q (w 0x240c71888a9039e 0x9d44dd44838062 0x2d7c0b88919047a 0x230c3ea8863149a) (w 0x3824237846503e6 0x23bc19584830106 0x3634819892f0d32 0x240c71888a9039e)) (q (w 0x26465e41718062 0x30cc557446f845a 0x1eb470484d10882 0x245451880830eae) (w 0x2bec62481bd0222 0xc4481903303a6 0x24bc34c8d8d11de 0x2df2241c5a70e9e)))) (q (q (q (w 0x361c24144a385b2 0x128c71f89228907 0x85c31f862d02e2 0xb2c4118b310d72) (w 0x120c446872b0a26 0x5c66c389451b1a 0x23e447e8e5f10f1 0x141e04a8cbc8907)) (q (w 0x28aa293c11910e1 0x238446e88e51dde 0x8438f87608a7b 0x2a341d145419b0e) (w 0x92c10a456387e2 0xd2a125c2a90692 0x358412589a1062a 0x8ac2a088310006))) (q (q (w 0x6ec1b08b2c8497 0x3e822dbc3bd1152 0x171e515841d1826 0x218c42285b711dd) (w 0x1c643dc899d177a 0xaa4156800b0e12 0x20c412581310222 0x22a22a0c22b0a82)) (q (w 0x4c42a08bbd039e 0xcbc3b2424b8496 0x3444491432f9232 0x86c58c81110a83) (w 0x86e7df88e905ce 0xef42dbc0470ef9 0xb9c48c8abd0f32 0x32a2eec34f06a6)))))) (q (q (q (q (q (w 0x17c4227800d0b86 0x27540a6814b0c02 0x282402287a70ece 0x45c0e88c850666) (w 0x340bc819c8197 0x6ec4e286010be2 0x1d9c3a789d5029a 0x1bba006c11703a2)) (q (w 0xbc40bc85c30d7a 0x1d7c3cb87390816 0x3342ac80f70eba 0x5340a58455001e) (w 0x1e6a007c30d03a2 0x4c2e1844d021a 0x271430085f102f2 0x1da43b888170376))) (q (q (w 0xcd4186800f0ec6 0x21643d387b10c4e 0x74408b80cb001a 0xd6c44b400d8b3e) (w 0x754443400f9226 0x3360e18c448197 0x2baa07bc1d711b5 0xf0c383858b0b0a)) (q (w 0x1d3c20e87a50a46 0x4362d388030fea 0x52e138820f151d 0xb1c80a8d750551) (w 0x2c0c2d3414d8062 0x1ea438c419d883a 0x5160a288d4841f 0x1d0c1878451051d)))) (q (q (q (w 0x1ee4407867f07ea 0x3f041908b58851f 0x102e63c8d0285e3 0x275411385eb166d) (w 0x85c198444d8e9e 0x96420082a3069a 0x1ebc54e83a70772 0x1d1a1d3c2e70f4e)) (q (w 0x4429487cf08e6 0x1d944d3896d0b56 0x169c401816f15aa 0x1b2c2758764889f) (w 0x1d3c1138b27099a 0x124444044518b4e 0x169c3f184d7097a 0x23421084c088ab))) (q (q (w 0x332c61484be88e7 0x23d40bd88da897b 0x23439e812a89d7 0x4ae113814115f6) (w 0x14a650e85970dc9 0x3d645b785971439 0x15662d3874f044e 0xeec1de82370571)) (q (w 0x167e6478847137a 0x8c6118843b0c79 0x10ee15e82bb1365 0x1786099803511bd) (w 0x1b9a2f8c1d1114d 0x180617389871736 0x852311c11115b9 0x18cc151462d862a))))) (q (q (q (q (w 0x15842ad870b0af2 0x182c79d8beb1a86 0xf6c52d82851eae 0x4054783831d058e) (w 0x365410a43db9676 0x3c1c18e83db1e16 0x21fa31dd0150386 0x20c6bc817b0e3a)) (q (w 0xa8c65d82a904b2 0xf3c43b83b90dd2 0x333c1608407048a 0x220c3208248848b) (w 0x14c26a8c3916c2 0xc7c44585df0c1e 0xb2410a888706fa 0x101420182ad0582))) (q (q (w 0x23640e68117048a 0x30b40e186e90062 0x24ec31d8fd51152 0x164004405393f2) (w 0x316c5dc857f0266 0x329461c845708be 0x175c3078c2d1cde 0x71c44640598c16)) (q (w 0x14c02c88c3048b 0xb1c52b42498386 0x2dac77c45df8012 0x1fbc3078a83058e) (w 0x2b0479d8b230bbe 0x182c2848b7915a6 0x924284cbeb0c1e 0x14a124c1c300a6)))) (q (q (q (w 0xf5452745df9ffa 0xf5616380530bbe 0x376a2efc217066d 0x22f21eac3d50492) (w 0x14a31dc9350396 0x9241ea8675198a 0xde09980368ca7 0x95232bc43b0429)) (q (w 0x1af60b18581003e 0x8541eb843b07fd 0xf5433a86530386 0x70c30e43d78492) (w 0x1d21ebc3d700a6 0x19d402983d70702 0x14e12483d50ca6 0x104c10a843314f9))) (q (q (w 0x30203ac07900ee 0x9260e18035160e 0x70c124860f1365 0x14c0e18d3700a6) (w 0x14c0e18d368493 0x32940d1803687ab 0x41403a40378c22 0xd42f0816302ba)) (q (w 0xf5409980371366 0xde02981c30492 0x70c01b860f188d 0x3dc471403780a6) (w 0x1fec59d8aa880eb 0x26cc6748c8c81ef 0xdc22f80530386 0x1fcc59d87fa82c7)))))))) (q (q (q (q (q (q (q (w 0x58e0298163006a 0xaaa07bc05301ed 0x25da0d1c2a91a0e 0x182c2eb8ca5032a) (w 0xdc00281050326 0x70c07b813302ba 0x36ec305403782c6 0x4cc46f815d006e)) (q (w 0x58c00281c301ee 0x4cc00180be806f 0xde01b80530fe6 0x14c05fcc0b1275) (w 0x175c0e1860a81ef 0x14c087413381ee 0x102099c0f70266 0x30606080c5049a))) (q (q (w 0x182c16c87a11949 0x3b7c4c3415d986a 0x9260e488ac82c7 0x383216fc05305bd) (w 0x70c0978c5b04a2 0x2b4c28b4037806e 0xf564e181c304a3 0xf5e4c383ed0f25)) (q (w 0x4441eb82d90c15 0x74c43b817b07aa 0x39bc09989c10386 0x14c16f8aa9191a) (w 0x115c311857a87ab 0x2b4c3058517032a 0x13ac43c80891bea 0x39bc09981c307aa)))) (q (q (q (w 0x2ca45548c8d006e 0x94201bc05305be 0xdc46c81351386 0xb7c5548c8d1cde) (w 0x14c05f80530386 0x4ce0888792806f 0x3232072c6a501c9 0x140c0cacaa9187a)) (q (w 0xde029803701ee 0x10ac019c0330af1 0x313c4804251955a 0xdc0e1860e85bf) (w 0x3f3a01bc053017e 0x2de42be841301d2 0x2362097c12f01f2 0x1a440943d5930e))) (q (q (w 0x4d45eb83790e26 0x40c1e881a680d3 0xfb638f8fa8834f 0x572219c0531205) (w 0x3cec64645e18e42 0x14c0e185f3187a 0xfb2311c43301ee 0x169c3f188030b52)) (q (w 0x323459187cb0292 0x182c26a85bf006e 0x14c21985f30c1e 0x178431180f70386) (w 0x3dc01b81c30c1e 0x14e0e98954806f 0x2eda07bc15d0c1d 0xdec60f415d95e2))))) (q (q (q (q (w 0x2d6c0e18077042a 0x57a03bcbb702ba 0x40a40188c670286 0x70c81482150206) (w 0x2edc0ae8b5b006e 0xdec66382148207 0x2edc0ae8b5b0206 0x384612815e8207)) (q (w 0x1dc08180f918e6 0x1de5db81c302ba 0x1de03b81d11141 0x26dc03b81d51109) (w 0x1d9460389a680ef 0x40e3a2826081f3 0x50e39f87d708f1 0x203c4c689f50ab1))) (q (q (w 0x8bc792415d8e12 0xfb63a38c9684c3 0xcda219c08d1945 0x1b2c3d480831112) (w 0x7c40d444798e32 0x131c2bc45a9858e 0x17ce0ba87648bc3 0x188e009801510c1)) (q (w 0x12e025804d15b1 0xcda329c127066d 0x15b45ed467585ce 0xafc3c046d58242) (w 0xd840ed85d08ddf 0x1f0c1ae87491012 0x1dc424887b90f9e 0x4643fe8afb169e)))) (q (q (q (w 0x207c13a867e83b7 0x76c3b883bd0f72 0x46447b87f315f6 0x13ac50088f483b7) (w 0x1cfe63f892c86c3 0x1b222f8c5f11271 0xab41fa46c9877a 0x1d763df87348e87)) (q (w 0x1e8c501827b0ae1 0x6c47a4427b92de 0x12c0de41b1989a 0x11424a89608ebf) (w 0x1b943fa8445002a 0x169c57187650d96 0x1d8e5308b49124a 0x5437282691649))) (q (q (w 0x15c43b286cb008a 0x1d92134c5a70fea 0x9a42b94767a066 0x169c56187f51212) (w 0x242c169893084d3 0x1e146ec426984d2 0x1fd44d884450032 0x662d386e5164a)) (q (w 0x241a222c3f712a1 0x20522b9ca611c16 0x1340ce47698062 0x1a440f4808b037a) (w 0x280c4ec8bd909ba 0x1b945928125133a 0x2b0c38c87230e56 0x1d143c64691883a)))))) (q (q (q (q (q (w 0x37da3c0c21f0efb 0x24923c6c479042e 0xfac20b479792e2 0x5dc56e4417990e) (w 0x87c3c5873d0116 0xb9c643833706b2 0x21da10fc7190f52 0x9ec39f43598d46)) (q (w 0x1cfe5018ed51406 0x19d23d6c64f154d 0x3e4c4414675824e 0x12445ce47af91a2) (w 0x1ec64ac8c8109c6 0x105e09384171765 0x1d1a3dfc58d0361 0x2db464b47c3824a))) (q (q (w 0x6600c81b912da 0x1f5e09386911191 0x7a23bfc2bf0efd 0x10740468ba117b2) (w 0x203c1a089131902 0x16342d387e30e12 0x1b2c3b280450b16 0x242c1fb893e8fdf)) (q (w 0x1b541298c808fef 0x1fbc48984e30ada 0x1f8c384880f0682 0x21a2129c58d0b4e) (w 0x1f5c13443418db6 0x17d404687c484d3 0x1ec45ec8c1308e2 0x320420e895909c6)))) (q (q (q (w 0x1f1627481e88f63 0x6423ebc4ed1649 0x96410b8bf710ca 0x236463088ee8fdf) (w 0x329430847fd925e 0x6454087988c23 0x200c46788c513be 0x6e43cb40198b4e)) (q (w 0x1d3c00c81270f92 0x3d4a00cc9230b4e 0x68c68148018f92 0x20262c6884c900b) (w 0x20d220cc2bd0831 0x253c4a1894909c6 0x255240ac913125a 0x205e33f83f1056e))) (q (q (w 0x325a40fcf69002d 0xf7a36ac7e30daa 0x196465248319d62 0x8b420588049097) (w 0x22ac22588cc8817 0x12d42d54805918a 0x201446744b59102 0x444041840a900b)) (q (w 0x169c3a78765037a 0x21540bd88ee90ab 0x1562432c92f10b3 0x27d447688c50bd6) (w 0x17f22acc5a713aa 0x167a434cb6f1eb2 0x113446c459f85ce 0x6f43b284b512ae))))) (q (q (q (q (w 0x24ec226c5a70e9e 0x21947cd8a272066 0x15662ac88e2896b 0x12d649780bf0969) (w 0x2362053c0a711b1 0x263405387d502c6 0x1e6408880830816 0x29e25a88ef131a)) (q (w 0x2d140b1c5130c1d 0x29c443c1c310fb 0x1ff429640a7896a 0x2d7c2a680010fd2) (w 0x252c23683671b86 0x444041808d0816 0x23bc0bd898d0f32 0x169c513874f044e))) (q (q (w 0x221c0538d871f36 0x39bc44d40a7896a 0x12d647a87cb039e 0x204a053c0a7125d) (w 0x207a409c40b0966 0x297c5874889846e 0xb2c11682291b52 0x12d625a8b8c8453)) (q (w 0x2632445c2a51245 0x248a453c8ef1496 0x245445388bd8ffa 0x29c43285a70e9e) (w 0x280c7da84ca914f 0x196c3ba846509aa 0x148c0bd8141104a 0x1cc41de8fe48cb7)))) (q (q (q (w 0x1cc639c8745157e 0x2404d8cc11491 0xfe621a83f90eae 0x522412c8a7125d) (w 0x5263ac8b831cde 0x20940a4846f1689 0x16fc54c4759814e 0x38c430682df1126)) (q (w 0x248c0e181cf017e 0x2d1428284b5006e 0x1d6446c80a70292 0x10545cc42df904a) (w 0x119426784cb0106 0x236c48086f91e9e 0x12d429182df09d6 0x2d1405381490a0a))) (q (q (w 0x248c3ac88d9024e 0x315a16fc825006e 0x12d604c82cb1eee 0x217c28281c31b0e) (w 0x29c0a482df0eb2 0x12d2053c825168a 0x5ec42a41498a0a 0x12d67ac874085bf)) (q (w 0xef41dd8047056a 0x1d6c5d98799131a 0x235c4a782e71232 0x166c5b744cb82f6) (w 0x200c226415d82ba 0x2eb2226c17b0b4e 0x29c4a84759856a 0x23643ac8846904b))))))) (q (q (q (q (w 0x22c04683d5077a 0x5ec26588250f32 0x2454053885911de 0x13cc4da43d5925e) (w 0x6e444544cb856e 0x102a0dcc4b10c4a 0x21dc0dc81110132 0x6e647687090996)) (q (w 0x238a2c1c2a50b05 0x3c620dcc8e90372 0xd341168da90f8e 0x1d6647488770a62) (w 0x264292867b1491 0x6e43ac8dd1027a 0x6e61ea80a711c2 0x20c3b88dc50815))) (q (q (w 0x5ec1fa855f0f72 0x24bc16f81b88cf7 0x2354318821a8373 0x86e0dc83d5014e) (w 0x23b4317869f11c5 0x1894152801885bf 0x1d660dc83d50962 0x222a16fc58305bd)) (q (w 0x24ac49288cd18fa 0xf540538759125a 0x7cc5ea47598372 0x79c51484870b7e) (w 0x10544918523024e 0x374426882a508ca 0x14c443b85030132 0x1d6410d88c50c5e)))) (q (q (q (w 0x23620f3c3d50372 0x2674152892318c2 0xf540f381f38e32 0x2e820dcc92f0372) (w 0x18842aa811116fe 0xdc491813d0c26 0x86e09383d683cf 0xc0423381e711b2)) (q (w 0x200c42083c30b5a 0x3e6c500899d0fea 0x1e5c29187190b4e 0x29c5c18075171a) (w 0x6e401b81d71246 0x201c00a8fd083cf 0x17441758ba10382 0x18842aa86c70222))) (q (q (w 0x1c644ce813d0c26 0x169c40185ad0922 0x21040bd8a010a46 0x75c05380159f36) (w 0xdc49188ef0392 0x3db444d43018372 0xc043e583d59382 0x79e0f381b9039e)) (q (w 0x49c477817b07ad 0x1e4a180c0371246 0xc04470892d06ae 0x248c0f388d9024e) (w 0xf3c1b9006e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(6,299610809315756342266617364505),(7,9150512885651294593079),(10,2765619114075394431977708069842722160325910556),(11,93702598165047054264844328),(12,37222805977165799085346668970703962144),(14,1121523315909451977),(17,136903090692231),(18,255044967901613269402349912070),(23,70730204160210534969458823),(24,1581239),(25,118211393142935),(27,1761313),(28,1008920128266493985),(30,4868357723079779336619114633625626),(37,58830448975883),(39,827014676889565655717609332750),(40,14698537099),(41,74960485185565614680776737),(42,7261719188468701969288951094927463),(44,68010010322557285734490256),(45,15906488491),(50,47834259308599),(51,12987192428367037726752),(52,616566683046233976491627135091),(53,1085491218207932561),(54,1581110),(56,8634058125025700036743),(57,936862535705043083),(58,1008911882129981473),(59,128649974784033),(63,579374074449802197961141338130),(64,1967616587058371811065201126801436),(71,1035928528602734689),(73,123708749561889),(81,109412029908202684592807978),(82,1116998822339215376),(83,9150670555078358204602),(84,6899897523071393882256),(85,6789090952341408063631),(86,7342497225312352008643820904333318),(87,70730646913613845308473515),(89,1121528813870047413),(91,63173310847859545213141137),(92,157240296472590),(95,15033958433),(96,515043508537341656271311437958),(97,1035927981665894568),(101,1080943082923106337),(102,106113409425441),(107,28110587807869520008265734),(109,544757697290793403921059741836),(114,9187514493733734596722),(115,7342801794834034060705374474338346),(119,1941675),(120,1008901434487865377),(121,963853889651212320),(122,72542633564357355266506770),(123,1013429777355505821),(124,968324503526703130),(128,4462657536921223530864991035064458),(129,3910907925650737283078),(132,157240297381920),(133,465519862336850895076083253388),(134,34760417780098970413555718),(135,1013430325567782945),(141,981868287690989591),(142,11437526309087280939033),(149,5800994477726347653479185850236946),(151,544758604427789899019886682257),(153,680106769611423799),(157,113648177637759674756169784),(158,74962256293718160636829811),(159,117659959230615),(160,1288079525166710798),(161,32039854976035745423245318),(162,8855274924974552252467),(163,9187564043225106022514),(164,72846414640353093008728209),(165,579425458483194354400245137542),(166,8486515689935156134022),(167,56826191963904516446953612),(168,777484682131209762424064794674),(169,616566985978696676300192800902),(170,74962293200719305894133932),(171,136902150922385),(174,299610809315850919508059619351),(177,132506251952273),(180,15090724712026558668814),(184,8892366595151988449394),(190,27202970889757340920266758),(194,12323393397626606575630),(198,106114483224718),(199,74962256293718162583183475),(200,517972787999858726),(201,123709286916303),(202,1013423728497917985),(204,12081045649),(205,326707297601669267421535535685827341582364),(206,463918595677175822),(207,1121499123834781831),(208,963826951616323601),(209,101716906524814),(210,8154330176473512747144),(211,56523960509000859153277068),(212,8633945523490546516125),(213,66196068168295132548989075),(216,299616249703454173364455219232),(220,614088082995276570712923971616),(221,157232310468630),(222,157232310468622),(223,157232310435854),(224,157231907782670),(226,6774919088359793276237139554197518),(236,123708011454488),(237,304924905316223672993002545130166567788569),(238,74962293200719306162569384),(239,8855491120853323202574),(240,8855365002463449587776),(241,436899197003243549),(242,436897547668365329),(243,614088082995339624411007180865),(244,34759827421229969580310534),(249,8523328107238344056864),(257,134704335593587),(260,111234457600773039487164461),(262,222104838832168),(263,311),(269,34759827340155829298143258),(271,2454456319081411010240150329507846),(273,1967609156999509520645767469121554),(275,1288079526508888075),(276,596756922297770343022726357107),(280,1040455773166428295),(281,117659958247450),(285,891425031574052344718489616454),(288,2434168957717639150335546098057248),(289,1035951070939758625),(290,9663946781),(292,837755296960430113),(293,15772082311),(295,981884784526180375),(296,14430101705),(297,337599989369234155050565967720413190086688),(298,128102769434758),(299,1121528813870252205),(303,2140020494574620327942),(304,8634116671821929595015),(308,38219848648653855873743617100272558112),(316,12766200861180407545948),(317,1042382087327481035551121268758),(319,7464226349789387355817909219360840),(321,1085496714893525134),(323,1053944578862850186),(324,1013416029835419671),(327,560805281397815644977811022260677948833824),(328,544751652587908354480348020884),(329,1013396238022221857),(330,2951834876848168452110),(331,71333560143779537324466315),(338,15503909071),(348,4132304886632550826000),(359,12766200861180407791708),(360,495234353174107023802549567622),(361,3579064714900919287830),(362,981897981350854800),(364,995415378846400626),(367,337598493987721561631038380414051476258848),(368,70730646931632084994351118),(369,61964384938171274156474513),(374,2877773149089082458118),(375,14757908699015465558034),(376,136905372786869),(378,968375087236817043),(379,100617462112370),(382,343),(383,100617327632498),(385,819754100241612915),(386,544999332492271641),(389,34456636623030742931537938),(392,1819518574713471015),(395,981897980947316763),(407,2213875032562933694490),(408,1396146674501828646),(409,1396146674501828630),(410,1396146674501730326),(411,1396146124410372118),(413,1121499123834839191),(416,134697892724818),(419,55315034689386229911437448),(428,86445058939803186887917590),(430,11806208973589042167833),(432,65893541556454353273544768),(435,12765628834200420999227),(436,128657490829387),(439,1540347076943732806),(440,118211795402866),(441,1121523314164433063),(442,157240565883023),(451,136901614207129),(452,1121530463204581529),(453,1116998273120755879),(454,1116998273120780440),(456,1116994424628682904),(463,8783244019498880289936320820887575),(464,1414163272303001642),(465,1414163272303001626),(466,1414163272302936090),(467,129362183934674533876162586),(468,1103501769634365555),(480,9150566894760553275417),(481,104584702257691367991533587),(483,2250764014361208225820),(490,68010120998516474599710744),(492,864795044787683505),(493,68010010322571579586969745),(495,1288077325875019790),(496,1414166021082071069),(497,886437612163876186140134916160),(498,477898052143236709364678213654),(499,103371201177185291808202822),(502,29319735037954828017942534),(503,2292152473086421863684081531125809),(504,1441187618913452064),(505,614091105900306089425457766568),(506,1441187618644951072),(507,508960090113040416),(508,579425761895389517356815802482),(516,869295894964731965),(517,127005875159182),(523,52178486666293328809252390597942501408),(524,1058472368484491409),(527,10552519497145680920590),(529,132503433453707),(530,132506923147430),(531,981902930159935603),(532,827042477460455760500823244872),(535,10552519497145412935712),(537,1842015682263474191),(540,12470512455318239862802),(541,123157181997089),(546,1080917242789093408),(549,53332421337117),(550,74960115867849036044656672),(551,2332742052908194906570832765779997),(552,436899196935864345),(553,10200997911),(554,436892599731879950),(557,532369833679273989024039223440),(558,1013425928528208025),(560,1035941726299537547),(561,1441187618846343197),(567,1085494517682331793),(569,1504258905692782599),(571,32039412254177976394047494),(572,70729023257778215176110102),(573,8523382166934332252302),(576,1085470326815826055),(577,827016490278177945588622549056),(578,15975628001108501463062),(579,119859250954267),(587,4021867634162894471208),(589,62569475050789542951002254),(591,70730646787462470421659686),(593,72846267147485091525673074),(594,9187564043225575850098),(596,113812339654689),(597,136905640812658),(598,106115221364881),(601,113259563843727),(602,2029376059480614297610),(605,1504246261309063238),(606,6774919089568719059797132448415758),(607,1504246261309030414),(608,1504245711217672206),(609,1117019163707097185),(610,7505070978810781986962331767668786),(612,579425762190501391540126408842),(613,124523824041332731275378705),(614,224851805790218),(621,827014676446789737160865398798),(623,279801955150999487070983520271),(628,15200626076826045120544),(629,981890284365807643),(631,123709823811729),(632,136355885252723),(634,134704402956403),(636,1085497266796888209),(638,1121528814205788361),(639,86446682532540587306393626),(643,132502292406407),(644,8302003213202793635985),(646,8892366595151787335794),(647,123708548259985),(648,132506654941329),(658,15705333875),(659,684626314036174864),(660,117270269051584614148669472),(664,62126769504273),(666,11409866801),(667,117112149532786),(668,8302030246898474532978),(670,56829162313820535711506753681273577530),(671,981902380739747955),(672,127007485771862),(673,118210788769875),(674,981901281160478835),(675,981902380672106611),(677,7505377983404543734616880419979314),(683,8523382168583600005267),(684,5030592235064979752296160719798295),(687,2398328957551801221134),(689,53175488961148411874944578649900449818),(695,1540279456911474758),(696,1540279456911474710),(697,846820508149536170096974290966),(698,1540278906820018198),(705,74961924220789191112073274),(707,471006293541859169428238257925715126272006),(712,12987052816778589241376),(716,1837521980254421017),(719,53175407677990017190723092099476226064),(720,36271058496239748084465688),(723,428),(724,1053948428160311441),(725,1558296054712582170),(726,1558295504352788506),(727,15235178610),(728,16443531378),(729,121510196109427),(731,3910943954999190028303),(739,56826829551951518652948248394123624463),(740,1117015865776078881),(741,1837521980522823709),(742,3579082731498989117472),(745,113811735674913),(748,66196547657538609962229900),(749,121510733349021),(750,2332739575213731338078326266003482),(751,1396207697397170198),(752,968389382633021583),(753,123160135155868),(754,1585329197751664657),(756,1040455771086053545),(757,12987052816778052313120),(758,8855301950424768381072),(759,100955858443749603603120145),(760,1117015863091724321),(761,50029926727699),(762,12322888959833724805134),(763,15090724729618744590346),(764,9187559539076595515507),(766,117269752542751101043810383),(767,1040451923734741107),(768,58336574272455841167917078),(769,1585320401323032608),(770,106394622638973023098249248),(776,1013424278790733981),(779,7504788693721075031186426613301288),(782,106114214789273),(783,64987621918987124745617555),(785,517972787932028935),(787,1693419987324829752),(789,1612345298024603689),(790,101716839465128),(791,9150449853955188408377),(792,9150666030035837517881),(796,1085494518957596841),(797,1080987066341130273),(802,132503433461929),(803,13208413748962376736809),(804,33853797224876791600390188),(805,8892172917275649982630),(806,503677388429974213412066372579163946541100),(809,1396163716932059174),(811,1008905284457136161),(813,4198743543484740244661080363892750),(814,65894058092349051057471520),(815,708171223601909577270332014624),(817,1693419988130267192),(818,9150666051479267508390),(820,1657386792527724592),(824,1657386792527921232),(825,108203325485551235583762470),(826,11437499287489785290790),(827,1116998272919207993),(828,64987511238522682488291475),(829,571983609863693244118407184416),(830,837753100084658209),(831,1441187618913386528),(835,1085497266327126161),(836,113812741693455),(840,34760417780097321146114080),(841,34155733450810477121011761),(843,1080993118621917323),(846,128657491705971),(847,36574175444400737622622240),(848,136355884990579),(849,1288072926284922897),(850,136905641074802),(851,1657386792259289136),(853,72846525442441667669344422),(854,963884131992952971),(856,123708950847521),(858,113810863341714),(861,136901345615986),(862,70427861921254147169108112),(863,13577731441902855397424),(868,11806208973588706730016),(869,2147663886),(870,123157450194977),(871,8892371099301170503857),(872,134704335896755),(873,2398328957551801188366),(874,1062181873441894232894583963671),(875,70730425516595134570651674),(876,136904768651379),(880,614091105900292572028834799814),(881,112443752355270242096021554),(882,53332488683552),(883,30790016974870),(884,106114483224733),(886,544983387359035417),(887,1121528812595183789),(888,48384350666807),(889,702604427185627164),(891,75264487703576477149823091),(892,104878779481598909382877239),(893,71032915230467808044458118),(894,416),(895,72846488553456568914010314),(896,8634008573885799350410),(897,981902930495455347),(898,1121528813870293106),(899,3357699279667998572614),(900,413),(902,9187564043223428407410),(906,11585073224686030372890),(907,66528238829624),(908,432),(909,136905372786745),(913,420),(914,1058472920455176326),(915,8855491060922825105507),(916,1121528264047370354),(917,424),(918,4464621029226963460152),(919,12986944724889504055321),(920,6490670674305263026353152637091846),(921,103371644007166285533864018),(922,96722588789153246367678496),(923,111226488611836796655640624),(924,213856219643910),(925,8486466158039661658246),(926,216055242899462),(927,69955653855569445169670854628402978838),(928,213308745809960),(929,1441249191900151840),(930,222652312666118),(931,224851335921670),(932,224853617901608),(933,1504280895925338182),(934,34155991687204313848217632),(935,3514655),(936,3547451),(937,481935743771099215),(938,8855274878243026100282),(939,1053956124741918855),(941,32438948806682),(942,106696226800973937059004448),(943,10552019549200209526795),(944,837770146072289395),(945,554663031952743786334015193110),(946,2147696662),(947,119859249938454),(948,129208052883629),(949,113811265994887),(950,123156644888609),(951,9187577553474702426318),(952,3383583),(955,1040451375120064627),(956,9150593972441799458873),(957,136905372598441),(958,162179173138438),(959,1085493966584332461),(960,3763315956463528132614),(961,1675403390463221812),(962,3187015),(963,121509928083591),(964,136903225057395),(966,318542681480731162276182535229028620828694),(967,2140056523923073073162),(968,1612416770911297606),(969,517946396499173398),(970,118211460325511),(971,1008926175781453851),(972,50031738748942),(973,34456525915544701768908806),(974,7600743172038122463310),(975,3383607),(976,981902930294153331),(977,3449143),(978,4243215057748501389391),(980,3547447),(981,3910943957747969097738),(982,1121528813870243985),(983,708171222421128775677394935840),(984,32156849903345165088018794460827794747628091670560),(986,74961665822190993291083808),(987,9187473950340227006579),(990,3481963),(991,36574249231378683204739104),(992,3547457),(993,1842020077893992458),(994,560804450630298467830773527373399300587526),(995,1080969475833340048),(996,1288077325875019802),(997,981890282352754721),(998,68010231737543660301041803),(999,224306009833544),(1000,7896143326083057901707),(1001,25995004526041467670028294),(1002,105565599793213),(1003,508960090112991264),(1005,616559126411297644121521619088),(1006,69521278376647796853375091),(1007,2951834876848168452113),(1008,409871001766641678),(1009,3514703),(1011,34457559077345613054541842),(1014,3383639),(1015,72844274655902706757886055),(1016,1396163716999208998),(1017,123158188458017),(1018,3514711),(1019,72544035606949261717733408),(1020,132505379938449),(1021,105563586494497),(1022,10552519497147426201632),(1023,86446498006562399360344118),(1024,57494912166266088324436146942078353434),(1025,3514715),(1026,8265123232007442366518),(1028,36574212409954727564599328),(1030,846820507706404471567714803734),(1032,1058472370632253579),(1033,571990564692568885827187376243),(1034,5030631863655118179298559530901591),(1035,6490985149463174689204974150713376),(1036,9187559539075991535731),(1039,767553654031619006307045310504),(1040,3449191),(1041,3481959),(1042,9150625511933514039408),(1043,13208904651218371526694),(1044,8486488680436583743688),(1046,3416427),(1047,594281947732747471301391278134),(1048,3209985700643714891790),(1050,3948067152569081397327),(1052,12684992654),(1053,8043708236829399711766),(1054,571996609764109550677930729494),(1055,837770698042974323),(1057,3449203),(1058,35737886392352),(1059,544971292731113504),(1061,9187564044325758935197),(1062,36574212409954727564607520),(1064,74962293200719307437859016),(1066,127005874192410),(1067,557128634464950065476003823750),(1069,136904768725107),(1070,11806208973589243494429),(1071,12886179873),(1072,517972787932479526),(1073,35738154827808),(1074,1040451373173760032),(1075,75264487744095128156168307),(1076,2170458016069233068411839047720970),(1077,13577312602188029493265),(1078,71032952232058840738758770),(1079,132505983885488),(1086,1085491218140626977),(1088,53332488618016),(1091,132506252214305),(1092,6287799533827022899667315519225895),(1100,117659959230487),(1106,11812298791),(1113,8523377664432269901847),(1114,1103500118286458995),(1118,10552519512540858204192),(1119,436884901942657053),(1125,886401642377635721902182555727),(1135,815239503753166984),(1141,1441187618644951069),(1145,102265051111451),(1151,12987052816778924843040),(1160,7505070978810781986970028349177906),(1164,32989308665882),(1167,104576326629737570555781179),(1179,7600878292671192629274),(1184,569518312461471699435135221875),(1187,118211594100883),(1190,1441187618913443865),(1193,103915929821352),(1197,75264487744095128089059443),(1198,113813011112078),(1199,1080990362527006776),(1202,1121499123901980838),(1203,517972787932512298),(1206,436899196801646618),(1207,3449209),(1209,32989308600346),(1210,34759975017706602023297038),(1212,11806208971389213605905),(1214,9150666050926625734753),(1215,1035947773545725979),(1216,118211393020039),(1217,43432856961041),(1218,871584749913088801011032358944),(1219,517946946456313882),(1220,66527433523256),(1221,1117024664487215239),(1222,50031738748950),(1223,7785363769252576936051),(1224,11409670193),(1225,9150666051479267770566),(1226,1080943081916399648),(1227,4746628607068213612765908529627278),(1228,1053962173196869770),(1229,116562259992721),(1230,3547423),(1231,2250768520160596983833),(1232,101167351906439),(1233,96723215973969593341706272),(1234,851280397144834163),(1235,50583642456090),(1237,6789226010846232313882),(1240,12618090910408166268998),(1241,123158188392481),(1242,1020099166546597742856454406176),(1244,1013423728900579470),(1246,11437526296992653131814),(1247,8486488679886492393677),(1250,1288082823433101326),(1251,123709756670152),(1252,1121528814205984941),(1253,12765664863547799822362),(1254,127558852821175),(1255,106115288629401),(1256,132506252337312),(1257,1121528813870276723),(1258,3514721),(1259,29319845686888028321480733),(1260,3481935),(1261,8892384612849502888155),(1262,132506252288160),(1263,981886985562406939),(1264,1040445326731444279),(1265,1085491219952951496),(1266,707150362641645626),(1267,114363102224523),(1268,1288072925882269703),(1269,1121496924073296038),(1270,59487983428382150590640564383324520527),(1271,102814874558598),(1272,702645112874147868),(1273,9150666051479267647654),(1274,12986944727088460570656),(1275,968374537145335946),(1277,1121528813870080169),(1278,1035946125889773774),(1279,529901812135089093925043077267),(1280,517964540790104090),(1282,12618036865013211848759),(1283,8486466127797655748697),(1285,15100780560),(1286,1080984870673580113),(1287,10469728283),(1288,127005875388566),(1289,9150593984536427307062),(1290,1010265461108056599137121206301),(1292,968376736571383955),(1293,12953485489),(1294,213310893555784),(1295,12953297049),(1296,120410953146515),(1297,136905372541043),(1298,132504104698040),(1299,3416411),(1301,103367400792108542871592982),(1302,136904835915888),(1303,13208765039629923311714),(1305,72542412189929220567335027),(1306,547233880043450850055872970886),(1307,1121502422638174368),(1308,10552519497145680920598),(1309,1630361895557537869),(1310,1013427576855863319),(1311,1080987619922919581),(1312,8634112156672665083962),(1313,10551947485560401297437),(1314,136902151151730),(1315,127558852591799),(1316,127005875323022),(1318,35738154893344),(1319,106114952962201),(1320,13208413754460270542886),(1321,8634112177563386011744),(1322,869297544232173721),(1323,102816149545099),(1324,113812004274315),(1326,118211795673235),(1328,517963990832963606),(1329,8634112154473641828406),(1330,1035930179346415643),(1331,296761785104262134830914751935056557793395),(1332,64078972100324597892792456),(1333,544988887064903712),(1334,3481969),(1335,1085494517682479240),(1336,1080987070167130256),(1337,1040445877024596103),(1338,8634058125027579117706),(1339,75264524655623512339390578),(1340,1085496168627437740),(1341,4462672391598191393412995985096819),(1343,851282596570955932),(1346,1918659564040838266886),(1347,1103481976277581939),(1348,981863890114265121),(1349,1630414672786972770),(1351,1053944578527314058),(1352,12684992527),(1353,14631010331),(1354,134704335847539),(1355,132505379938511),(1357,11409891470),(1358,11585073225236054728730),(1359,8855473062467838156848),(1360,13355960682153647882282),(1361,123709756661920),(1362,132506252443855),(1364,105563317993505),(1365,100616656527502),(1366,118211393167510),(1367,8302003220902328230038),(1369,968390482010407111),(1370,123709890977992),(1371,105557143191584),(1372,1085496166010282144),(1373,123705863839768),(1374,517946396431958042),(1377,463919145969901590),(1378,8634112159971199967296),(1379,1121530463741853896),(1380,136902151053472),(1382,13872496541113814548536),(1383,106115020226720),(1384,132506252378321),(1385,15101173920),(1386,50029926785038),(1387,8560329705974331482318),(1388,58830449360938),(1389,16712106153),(1390,30238314774542),(1391,1288077324331466777),(1392,100617461899411),(1394,9187460449436949430387),(1395,9187564043226246914162),(1396,7453281838030795161739),(1397,27506161805062804009533446),(1398,2066283061724913516558),(1399,63779392602162),(1401,7505387856700126030729720984199195),(1402,8633945523490278080657),(1403,11437526309087952166950),(1404,1121528813870252208),(1405,1288079525166710806),(1407,136901480063090),(1410,1085496168627806416),(1411,14429577351),(1413,69520835506151446361014406),(1414,1288061931168702486),(1416,1040449725517127830),(1417,118209782112370),(1418,9664323599),(1419,1035951072483262497),(1421,1121528813870358643),(1422,911193692718559914615343013959),(1423,1085494518957400233),(1424,13577348635934797389872),(1425,123709756219537),(1426,53332220182560),(1427,15052980063343929983001),(1429,9187564043226247209074),(1430,6490532023206920968054703158140934),(1431,950359589014364275),(1432,8892384600202501554342),(1433,103916265373864),(1434,136905573720217),(1436,14352854951277199802385),(1437,15100780689),(1438,1013416031648391321),(1439,1035946125889749192),(1440,8486466158589753508040),(1441,109413756493959),(1442,132504037228577),(1443,29319845736435871566536763),(1445,15906644173),(1446,13208413754460270772294),(1449,13208386729564038815782),(1450,8560329705974331457736),(1451,127008761307271),(1452,136905574195431),(1454,1080992019110232231),(1455,50032745381907),(1457,1558296054712582203),(1458,1396163716999209010),(1459,4462635249165255837419295248351370),(1464,1085494516138827890),(1465,9150512907648506642489),(1466,1288072926284955665),(1467,6863017558367844589683),(1468,118211795427475),(1469,129204227285134),(1471,26297235985448724523532298),(1472,100949475365906288218857486),(1473,1008919579114192929),(1474,1085473625619013777),(1475,53330676514872),(1476,14429872275),(1477,4543774792309250173201555955736712),(1478,1008926176184057889),(1479,481935193277063238),(1480,9187564044875917402320),(1481,986402681496641678),(1482,1121514517198987417),(1483,1288061931168702478),(1487,1121528812594897041),(1488,47834259308566),(1489,83571004416057),(1490,106115489988665),(1491,14430027799),(1492,96768433021074),(1493,1666466560019808338),(1494,1318502717786347765770225310580742),(1495,9150670557824788332686),(1497,2914878330061172637728),(1498,75264524642109967228846280),(1500,594279228978066643760893263987),(1501,108203104088588605979287631),(1502,1499200),(1503,1053965470992777249),(1504,4132561606655254822952),(1505,136354475475033),(1506,1085497268072366281),(1507,1085494518957662409),(1508,6491138615640113003696900110884896),(1509,132506252435616),(1511,113811266052235),(1512,9187523502032567820403),(1513,1085495067505336465),(1514,1013430876330262673),(1515,118210789040281),(1516,1504253408134668358),(1518,106115489833105),(1519,3431499767861029175324),(1520,869298643475431581),(1521,1612416773058781282),(1522,1085473625417687185),(1523,12322934001327489499150),(1525,123708548587665),(1526,1630361895557636173),(1527,36271648864101102147436584),(1528,70730204146717879035895949),(1529,127008761258150),(1530,127008022642823),(1531,517973337956999210),(1532,70730646877534465519370282),(1533,12765664862997775466555),(1534,127008761233591),(1535,1121514516997619865),(1536,69521277926230652866912298),(1537,9150593986729276547159),(1538,1085496168560591049),(1540,1666466566462398514),(1542,66498779238556251163148428),(1543,127008023060630),(1544,8892384612297599189131),(1545,1540294300318351379),(1547,1121523315976560841),(1548,113812004331655),(1549,126451555590243),(1550,66497856869814173953056908),(1552,1288131758478589966),(1553,136904768495769),(1555,9187564044875917443243),(1557,842273746773524627),(1558,123708951240861),(1560,9664208929),(1562,123708950970525),(1563,1288079524898250777),(1564,8302030246898272804978),(1565,2398342472750273396758),(1566,123708950945945),(1567,136903493353653),(1568,123709823361177),(1569,8597025012095827361942),(1570,106113610784921),(1571,123158188490785),(1572,1288072928499548177),(1573,1842034374364004401),(1576,1859771),(1577,127006881923177),(1578,616560940574830852306510250128),(1580,1085496168627699915),(1582,9187564044874642219212),(1583,9187523489386238115992),(1585,69521278376647797054750835),(1586,1085481873164476589),(1588,101716369670293),(1589,113812742193227),(1591,995415378779332723),(1592,121510196502728),(1594,1040455772629557383),(1595,596757829619333372897213603982),(1597,1040449725315375251),(1600,12987016787981905813536),(1601,75264635128894884081246356),(1603,11437499272096421175318),(1604,106115422724241),(1605,136905372786865),(1607,11806461178467179749408),(1608,136904768463029),(1609,123709823656089),(1610,6973698021710187667606),(1611,1837521980254511180),(1612,1288077326143430681),(1613,1053944579198648455),(1614,118211392749703),(1615,136355885195379),(1616,1049465169229775018),(1617,224854087524358),(1618,123709890822301),(1619,123709018407069),(1620,869298094323687600),(1621,1085496168560328873),(1622,75264524642109967228846195),(1623,132502560841870),(1624,132502762373262),(1625,113813011087499),(1626,8486322022508338987142),(1627,1035927981263011974),(1628,109412816633991),(1630,132502292406414),(1631,1121496924475826326),(1632,8634058125027579355278),(1633,70730646882077102843043937),(1636,6863013053118949515321),(1637,827016490425324027076103684110),(1638,132504104640691),(1639,106115557032093),(1640,1049465169229701254),(1641,1441253589946597408),(1642,127005405561001),(1643,4746653365566915461945483857084550),(1644,106115557187752),(1646,32989308600349),(1647,1040448076048335047),(1648,113809252540550),(1649,968376186748067955),(1650,968390482009923719),(1651,127008761372807),(1654,13892731023),(1655,13577312604388260847633),(1656,118210788909194),(1657,123709756252305),(1658,132506251952285),(1662,29319734988387194905903110),(1664,9187559539076595622088),(1666,1040455773166624934),(1668,837748700830187535),(1669,72543814313632103021019278),(1671,11437499272096421175334),(1672,127008023109782),(1673,936862535705018507),(1676,127008760782983),(1677,1085496166949920910),(1678,1121528813870399654),(1679,1013431426086076573),(1680,1053963823470960778),(1681,1049465171377447046),(1682,1121520016569270456),(1684,1040434330541932691),(1686,100616522113121),(1687,1121502422637977753),(1688,927843788289327131),(1689,1080966175620202523),(1692,34760011924705551143452694),(1693,856725237389638869256136818714),(1694,132506990534801),(1695,8892267506062165672078),(1698,56826413423925238221193362),(1699,102815814008966),(1700,127005874397233),(1701,708163969013839111175342243872),(1702,11544100917),(1703,9150666051479267631272),(1704,75264524642109966758838415),(1706,986406529182908563),(1707,8523413693231168536710),(1709,12416532649),(1710,127008760193063),(1714,119857237205085),(1720,75264524642091273853288628),(1725,118209782366343),(1726,136902151184556),(1727,1121530463137620135),(1730,1013429777154179228),(1731,1925234),(1732,56826413423925238221193367),(1733,1794162),(1734,1532018),(1735,13651108582383788711955),(1736,102815478538382),(1737,7121285482899320234127),(1738,103916399698089),(1740,123159933321309),(1741,1013429776415981724),(1744,127008761053319),(1745,96768365830279),(1746,127558852501670),(1749,127005875372171),(1750,1008923428546789520),(1751,111829881547431942942285874),(1752,1121528814071316649),(1753,128655344214185),(1755,1085496168560730313),(1756,614091105900292546737584013479),(1759,132506252443860),(1760,70428415458710186940809350),(1761,12765628834750780792858),(1764,1103505618394939548),(1765,127008761004201),(1766,136904701657257),(1767,981896331680506002),(1768,123708951314577),(1770,4746653366473757432139193024839814),(1772,1747449987975569480),(1773,15033663521),(1774,9150422813659485626426),(1775,9150548930945954291766),(1776,118208708296839),(1777,14429773959),(1779,1540340479806816278),(1781,927841588460568591),(1782,1117015867252736089),(1783,1117005966950203407),(1784,846825948315481241548315213846),(1786,1080981022584717456),(1788,128648968003659),(1793,1049465171444646094),(1794,12987016787981905428497),(1796,1085491219147604110),(1797,846820508149126327687409426454),(1799,128104917180558),(1800,15637749902),(1802,8634058125027780444298),(1804,1121520015226929305),(1807,9187293788211378331784),(1812,123709823656093),(1816,123708950913169),(1817,10201260055),(1818,74962293200719305290121384),(1819,13208337187767973437478),(1820,11811479567),(1823,126457662332999),(1824,8523413690482456576143),(1825,8486470661089399062662),(1828,14361747479),(1830,4746653365566915461945481910894726),(1836,136354877808745),(1838,1992482571333195325446),(1839,12322934004626561294353),(1841,1121523862846480534),(1842,127007485935751),(1847,132506251927705),(1850,981870491076845706),(1851,927838291402875024),(1852,8855486620552029077654),(1862,117657945956491),(1863,968375087236792473),(1865,842273747646120104),(1867,106115422945453),(1871,2250764014361141116938),(1874,1950106471165780006),(1875,13872496542763753201720),(1878,1085473625686319257),(1883,8855450578559863881872),(1885,136903225057464),(1886,1035951069798907937),(1890,127005942538418),(1892,1085495068646301872),(1893,127006546411689),(1894,986391134543888539),(1895,136904701386921),(1899,136901614297260),(1903,119857236893723),(1906,8265123242997524987979),(1907,14430126103),(1911,963872585039691799),(1913,8634058125023820988487),(1917,118207768879242),(1919,4543799557155107736773363735101585),(1920,842274297670189194),(1921,13577312602188029632529),(1922,981868291314892833),(1923,106115489857681),(1924,8671005645374336647302),(1925,869297544030847121),(1926,1558304301049856011),(1927,8744693534779314937998),(1930,70730204160208885702017159),(1933,9150666051479267491982),(1934,114363102445583),(1937,113811266027659),(1942,213858971246598),(1945,1085497267669303441),(1946,132503232192680),(1947,16174710961),(1949,123708950970513),(1950,123705796829329),(1951,1121528813467541680),(1957,106114751635609),(1958,96768432914471),(1959,12765664862997775466522),(1960,9150638968851158327395),(1963,123709286514833),(1964,213858702778378),(1965,96768164479019),(1966,869298094256513184),(1970,8486515702034012422344),(1971,123709823811791),(1973,96766553055271),(1974,123705595469969),(1975,8633990559486484725902),(1979,72845455256526777952116878),(1980,8633913996644156047532),(1984,136354475982937),(1986,1639371844329496620),(1987,1040455771018838151),(1988,103916131229862),(1991,123709823328401),(1992,9150404801458388541468),(1994,103916399558813),(1995,3288653839),(1997,3408064),(2000,27203745788116975902408719),(2001,1121528813870096557),(2002,11342585991),(2007,102815948218510),(2008,136905573703833),(2012,8265136755452319170704),(2013,1080983767806246939),(2015,1080983769819512859),(2016,136905372786872),(2017,981902378725490711),(2020,119857237680263),(2026,85772108693537),(2030,8154420235271450837128),(2032,136903493329049),(2033,132506654687401),(2036,1085496168627544240),(2040,16711655605),(2041,98967926169768),(2042,837755299107913761),(2045,1080987069696835665),(2046,869298093987930257),(2048,1288149352677900302),(2049,1085473625417654417),(2052,837755302261776400),(2053,12322933991431280402446),(2054,136904768413849),(2057,1117012566838542363),(2058,123708011643025),(2061,117657945514073),(2062,72846488427326089379152024),(2063,1121502421430018193),(2072,14630215707),(2073,14631256091),(2082,1085496168560468137),(2087,6936745975222539288715),(2095,986402131471908998),(2098,7896044216647773003834),(2110,842273747645841542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456446 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x248c0e481d70029 0x134a00ac075006e 0x11943fa80991bce 0x1be464385ad0f4e) (w 0x5446c8779024e 0x2e344d987970a46 0x248c05380750b92 0x79c0dc803703ae)) (q (w 0x13442168610802b 0x1bcc44685030132 0x6e40e481d30386 0x240c00a81e70962) (w 0x5760ae898c802b 0x6e6271828f0d4d 0x1b9c00b81230ef9 0xac415a8b5f0616))) (q (q (w 0x239c4238c8f08da 0x1f0447688c50c5e 0x1c644ce82270f52 0x14b409388d883cf) (w 0x2d7c2a687470fd6 0x252c23683671b86 0x5ec3cc898d011a 0x1c644ce822703ce)) (q (w 0x24bc48a85a71006 0x18944128d8710ca 0x546c341e7802a 0xc0616f88e8851f) (w 0xf5e4678a130d3d 0x2d7c491830b16c9 0x21dc6e88465054a 0x14c43d482b1056a)))) (q (q (q (w 0xb7c38c8847149a 0x23b4462862f11d2 0x21940f38015014e 0x4440938540814f) (w 0x2362185c98d05bf 0x7cc053446786ae 0x3f0a053c86503ce 0xd5c61d81111a22)) (q (w 0x29c470892d119a 0x10e2053c1e710ca 0x1d1c69d8dc30fd6 0x361c08f81271296) (w 0x2634401808d0116 0x2ef446385a70f32 0x13ac47a801511e2 0x2ef20f3c0a711b6))) (q (q (w 0xc2c46341f3814e 0x23d446d81e703e6 0x3db444940a7814e 0x74c42f807510ee) (w 0x53a0f3c0a7039e 0x17c0378e8d1f12 0x2a3c524840b0332 0xd2a02fc22d0552)) (q (w 0x704004811105fe 0x17c0418091012a 0xdc0e1822d05aa 0x5ec6c38719133a) (w 0x29c00a885f03ce 0x53e1ea8b8c812b 0x29c0e7885f012a 0x174430c8bec812b))))) (q (q (q (q (w 0x1d1c2a6881b1016 0x27a41b3808b0e8a 0x2efc36b83c315ba 0x65c5c180750f2e) (w 0x248c46c812710be 0x200c3fa8719133a 0xdc7cd882d0b4e 0x79e7b688a88383)) (q (w 0xb520f9c2ad1eb5 0x217c31281c103ce 0x25414781cf002a 0x217c0a780a703ae) (w 0x17a00ac0a7039e 0x70c4d9805f8132 0x29c04ac85f006e 0x6520a7c28f002a))) (q (q (w 0x70c147814f00be 0x54053885f006e 0xbb40218a8e80bf 0x1fc410b80130106) (w 0x1c6437387a905ca 0x1d43cb877915ba 0x236409381d303ae 0x3020a7c0371246)) (q (w 0x38c424d842d17e2 0x374404c8a7309a2 0x217c0e18c310a06 0x12c402f828f029e) (w 0x5648180a7002a 0x236202fc22d1025 0x1f8c2f740a7908e 0x30638c85a7133a)))) (q (q (q (w 0x207a0a7c8370371 0x6561de83bb056a 0xad4045808d1759 0x6e65d986cb0562) (w 0x7063dc86c9029d 0x21120f3c12704f5 0xba47d0427b869a 0xb5638e8014851f)) (q (w 0x70c5a285130c19 0x14c3c9887685cb 0x3524526405391b2 0x2362185c7d510c6) (w 0x1d447c8816d153a 0x23bc3ea8719149a 0x24ea216c30b07ab 0x1c24407895711fe))) (q (q (w 0xb542928bc71246 0x2544640893a8873 0x10e4384880f122a 0x16fc00a842d0bb6) (w 0x10b40eb893a885b 0x10e62bb898e885b 0x1a1a24dcf6f1491 0x17404f84890596)) (q (w 0x10e42de86ab0936 0x21545fe8d2d02ce 0x126a02ec5250462 0x24242de84650e96) (w 0x1740b384150872 0x255c42a8bfd045a 0x1f8c00a842d0a4a 0x10f202ec2d50b4e)))))) (q (q (q (q (q (w 0x4ec1a68bfd1686 0x1745aa863f12ae 0xb54292870910a6 0x194456b8c0480bb) (w 0xb54292805d178e 0x230417383e080bb 0x2362216c8ed11ae 0x13940604489991e)) (q (w 0x15062cf88d88183 0x1e8c38487b90182 0x255c477893b0e46 0x155602e8699122a) (w 0x1ee453584e50a81 0x24ec39187a30e12 0x248c48a895711de 0x17634c805d0aaa))) (q (q (w 0x17416a85250279 0xef41dd88888a83 0x211c64785559a1e 0x1ee446a8631028a) (w 0x51639187a30e12 0x15de24c8b1d17b1 0x15dc1ea819717bd 0x17ac64083f70aa2)) (q (w 0x203c29280150b46 0x169c3f18709106e 0xf5631282d5028a 0x2e1c1fa82e70329) (w 0x1ee41ea8b731192 0x51439187a30e12 0x65464743d58c4a 0x1de442382e7032b)))) (q (q (q (w 0x23bc0a283d5119e 0x1c8c3dc87a312ae 0x189402e85410e12 0x51601b822880bb) (w 0x23643bc81270f25 0xdc03a89230453 0xf540a2813c87ab 0x1743f989b303ae)) (q (w 0x17648182d50a4a 0x220a2c25b0741 0x150663a80510aae 0x10540b3836f0b79) (w 0x1445fe88550992 0x23fc2df85a70fea 0x255c384880f0b1a 0x149402e85411246))) (q (q (w 0xdbe49d801505aa 0x262413e86df0c91 0x2c944238c8f0e2e 0x238c2c188c50c5e) (w 0x79c46c44c98c4a 0xa9449187230b1a 0x132415289230452 0x255c38c87c106de)) (q (w 0x15ba114c05d0d32 0x13445ef84150a3e 0x163427484d509da 0x1c244078a6b11fe) (w 0x4f21b7c5a70fea 0x132616a85250452 0x152434988bf06dd 0x26453585a308f6))))) (q (q (q (q (w 0xf5c265835f10ea 0x1c8c2c681e711aa 0xb9c5b241e78e12 0x255c0f388cf0ef2) (w 0x1c8c3d184c90602 0x54114818f1246 0x79e02e82d50a4a 0x8a61168b770011)) (q (w 0xb5402e809507a9 0x3c720f3c1e703ae 0x16341ef84d513c2 0x267415289230f6a) (w 0x23dc480805d0e32 0x79c5de81e7118e 0x26cc5de81488603 0x17418081c3188e))) (q (q (w 0x17fa180c1e705aa 0x231c4f08675042e 0x1c642c687a9177a 0x23dc180818f1246) (w 0x1740f388db1202 0x17616a80150a4a 0x17602e8d8b0029 0x5b41df832f08c5)) (q (w 0x6fa0f3c7090f72 0x10cc3b243018246 0x175c185432f8d96 0x2b42185c01500ba) (w 0x4d4304857d0a5e 0x28846d5800886df 0x22a41b28845055a 0x8c6292823106de)))) (q (q (q (w 0x17a1b7c083175d 0x1abc1b786cb0222 0x2d5430485130d52 0x255c6db830b0462) (w 0x5416a805d0a4a 0x2ef416a8525027a 0x1b2a118c0151b16 0x276c172430b8222)) (q (w 0xb5400a8525027a 0x546c5823100ba 0xb546db89e28463 0x8c4172c05d002a) (w 0x362c16a8525027a 0xa3c46e413d802a 0x1e4c37386cb0eca 0x12242164231832e))) (q (q (w 0x3104229428f8faa 0x23644ab83570462 0x1ee43a8828f0bae 0x542d187090e32) (w 0x546c5813d00ba 0x26423d42319206 0xb961728230851f 0x255a1b7c13d11b1)) (q (w 0x23bc61d83d586ae 0x63c491836f024e 0xb54118852505ca 0x11e2172c0151b16) (w 0xb9c1528923024e 0x236c00a823100a2 0x4f417288c705aa 0x224a118c0151b16))))))) (q (q (q (q (q (q (w 0xf5402987931646 0x49c0e981cf11b2 0x4f446c80371246 0x240c00a805d0462) (w 0x30f45ea8aa880a7 0x14c6c5405d8386 0x338c0474015802a 0x4f66008bf880a7)) (q (w 0x3d6a118c3bf19b9 0x5ec3cc8abd0106 0xb964c0808e85ab 0x85c7cb827b0691) (w 0x20842c0841514a2 0x124423b427b8e46 0x445008bfb0242 0x17ac2cb827e86df))) (q (q (w 0x9fe27183f71902 0x10c2328b5f05d9 0x20c2588a7509a6 0x211c1ab819487af) (w 0x1ee449f88d105ce 0x65639187a30e12 0x2c541658d2d0551 0x245449787990106)) (q (w 0x24ba216c8ef12ae 0x10b448a8433889a 0x2232216c93b11de 0x34b402985070342) (w 0x1c742164053811e 0x11c5e484b48343 0x323c38a83bb077a 0x248c17280a711b2)))) (q (q (q (w 0x40cc800898d0f7e 0x1d3c38487b9125e 0x1d4439187a30b4e 0x23bc172c71d0e32) (w 0x68449d801512ae 0x9fc17289148343 0x2544384880f106e 0x23bc333894512ae)) (q (w 0x68649d81a1002a 0x251466180531229 0xb543f5852a80a7 0x85c08f854f0e92) (w 0x1b1c36183bb077a 0x191c15686e716ca 0xb9c1ab8c8f1a1e 0x210c02988d9014e))) (q (q (w 0x1c8c3e087a91042 0x255c4a587190c2a 0x540d088ef128a 0x3e045eb8bc280a7) (w 0xd4098802c84ff 0xd9448a88a9012e 0x23c13f862707ee 0x150a016ce5912ae)) (q (w 0x1b9c363813b0222 0xb446c82e706ae 0x2d344468217082a 0x185472c84cb0ce6) (w 0x25144ab894b12a2 0x210c410870910a6 0x5447780530e46 0x2b62016c93b0342))))) (q (q (q (q (w 0x1b8c1cb866d1f0a 0xef43a48833109e 0x14e39188430776 0x14c11f82370321) (w 0x25e30a8a4d108a 0x2b6400880490e89 0xe641cb8765037a 0x83442786e305d6)) (q (w 0x1d3c1dd83bd0e92 0x68639188430b4e 0x2cb43a280850379 0xae459c81150226) (w 0x282a089c20d0e82 0xd9442281130566 0xeec1de8e6f1152 0x1ee447786990faa))) (q (q (w 0x44e2d3874f0e12 0x308411880470f55 0xd8c4548e6f1186 0x2934431835f06ca) (w 0x23bc2d3874f0226 0x45601689570cce 0x5b41f082eb00fd 0xd8c4548e6f1186)) (q (w 0x44c526835f06ca 0x45447787190ea2 0x125a03fc957005a 0xfac59086a70502) (w 0x44e320835f06c6 0x1d3c11885b7172d 0xbac08141158b4e 0xf8413a80470022)))) (q (q (q (w 0x1d3c1188b0d172e 0x8de38c87510b4e 0x1f5408985311415 0x25444a28709106e) (w 0x3db446141138cce 0xadc11b88a9111a 0x44c526886306ca 0x544ab802d0cce)) (q (w 0xb603f895111de 0x6c1ab83631cb9 0x44e47783bd0776 0x8de51d86830ce1) (w 0x312c2a984470f9d 0x44c422895f1d4e 0x23bc38488530776 0x252c30a8b4d0ce6))) (q (q (w 0x25443918821128a 0xd8c1588e5c8227 0x29344318c8f06be 0x2d3400d82370226) (w 0xb44a586150ce6 0x20b44a289511cb2 0x3e6c3dc88371042 0x255c00a87090e46)) (q (w 0x30ea016c90300fe 0x34b41a4407f824e 0xb46c590328227 0x4e609c808e846f) (w 0x22c15a82b11759 0x3d641cf423f9766 0x1d9438c8531010a 0xace042873084ff)))))) (q (q (q (q (q (w 0xb7442281f30eb5 0x44c6968d7b069a 0xd344d54113811e 0xd8c10e8a5083e7) (w 0x266210ecea7083a 0xbb439d84410086 0x20c258875707ae 0x1d94088811285ab)) (q (w 0xd1c16b82148227 0x7ac01a8f77018e 0x1644159888d09aa 0x44c491842f0242) (w 0x24ec047844b1186 0x1e64008808302e2 0x1c2440787b9125e 0x1d9408885a70e9e))) (q (q (w 0x24bc13d87988227 0x25444a287650222 0x8dc47789570226 0x370a0b8c015005a) (w 0x186c10e83bb0f06 0x2074427878b0ac6 0x2d343a3873d042e 0x245471f808b14a2)) (q (w 0x38c41958945125e 0x2024159893b111a 0x5c4491842f0242 0x44016811312a2) (w 0x1ee4477892f0f32 0x200c3a7870910a6 0x1d4439188210b4e 0x25143b281110e32)))) (q (q (q (w 0x44e11b8957002a 0xb640ae860b1275 0x104a0aec92f122a 0x31406380790076) (w 0xdc40f5815d1336 0x230c15988a9111a 0x47c08b82ad1246 0x236405387fd03ce)) (q (w 0x1ee43a781110226 0x169c3b280830022 0x255c49787990e12 0xee4778237005a) (w 0xb601d802d1b15 0x382201dc1f31499 0x31e2808d1b10a2 0x1304247804d0285))) (q (q (w 0xdc455941138bea 0x40cc0dd81110b02 0x57655684128287 0x240a0b8cf0d1eb1) (w 0x3e3c44a402d805a 0x1fac296811903e7 0x34c2a685bf0e8e 0x197469d8dc30116)) (q (w 0x4447d84eb11e2 0x236c47a898d0f32 0x161a10ec5a71006 0x10741e18a2b024a) (w 0x1fd43f1874f0f4a 0x24b211bc5a71006 0x19c213dc9431456 0xb2159c683092a))))) (q (q (q (q (w 0x137c25d42d7817e 0xb9620e85ad033a 0x217a159c2b30f9d 0x74c44688a91eda) (w 0xb5c01681cf839e 0x2b141f1402d9206 0x193c6d686d885af 0x21141a6871285d7)) (q (w 0xbac57c82ad068f 0x2be2175c02d0c9e 0x2d40d7435f8596 0x28e46b881670522) (w 0x44419085650eca 0x274c2be8fc116b2 0x2c6c3fc85a70e9e 0x148c49740b5805a))) (q (q (w 0x2d6436d86c10523 0x2b5c30987231086 0xbac1af80b51246 0x51a05ac02d0c9e) (w 0x12920a3c02d0ef6 0x16c456b42eb9916 0x51c3278b5905d6 0x24aa05ac02d016a)) (q (w 0x14944e6403d807a 0x1e64008823e828f 0x202c22a85ce85d7 0xe5e15a83f486bf) (w 0x13341cfc08d037d 0x1d921f0c1771946 0x24bc46c903305d6 0x21944a8891511de)))) (q (q (q (w 0x1d5446e40b5816a 0xe5e1a9839685d7 0x6e2180c08d0601 0xdb417a43e3824e) (w 0x1a74141894105eb 0x4343b089231556 0x4440418b15011a 0x24544a2898d0f32)) (q (w 0x1d6a086c02d11de 0xeec12c800105de 0xda401d82a716be 0x22c58a8d870596) (w 0x26343cc80110106 0x23bc0bd832b122a 0x43649780b5021a 0x16042d08443087d))) (q (q (w 0x1704088801119fa 0x26343cc896d044e 0x138c3a78b251102 0x1bd467189510b4e) (w 0x2454477817b0ad2 0x2d7c113873885df 0x11b43a785fd0842 0x169c5928b8f1102)) (q (w 0x239446e82eb11ce 0xb405a82ee87d7 0x325c4d842ef821a 0x4841b78b7f0e8e) (w 0x25b42e080490022 0x17345fd898d0f32 0x1fd433388ef02f6 0x26c2216c5a71006)))))))) (q (q (q (q (q (q (q (w 0x1f3c64b87f70836 0x12400881210e8e 0x26343cc896d0b82 0xfac0bd85cd17f6) (w 0x169c3fa8803085a 0x43405a82ef1246 0x248c2c587b0816b 0x2d605a892e85df)) (q (w 0x169c4c686d507ed 0x17342e1895109c6 0x2d605a8d8687d7 0x2d7c3a78cfd0255) (w 0x2342d3898d07ee 0x2d1c14a85c30116 0x5ec1b4895109c6 0x2454477832b0ad2))) (q (q (w 0x248c1f589148257 0x43405a88ef0256 0x2dec5558214816b 0x24ec05a892e821b) (w 0x4ae07786b6816b 0x1c5419882ad1ed5 0x245417385dd1766 0x1e640bd808311b2)) (q (w 0x1c643a887230f46 0x2d433388ef125e 0x89c43442959b0e 0x252c46c8915059e) (w 0x169c4c6874f1006 0xa54167c92f11de 0x15f205ac93b016a 0x2d214acb59152a)))) (q (q (q (w 0x1c740a343eb8e3a 0x106e01680b50c9e 0x176c64087d50eb9 0x267405c442d8b7e) (w 0x138c25f87e50afa 0x292424d89968173 0x28b421680b90106 0x8b45fe84150872)) (q (w 0x2d401686550a4a 0x2e61f5814707d6 0xe640a782b50c2d 0x254439a83bb077a) (w 0x23bc31286f50cce 0x210c38487b90836 0x51e01688550e46 0x252c23484990cdd))) (q (q (w 0x16142c5839b17be 0x25441fb87351902 0x1c2440787b90b46 0x51c491885502da) (w 0x2d405c8f9b105a 0x362c48a841b11de 0x18fc0c840b9816a 0x53e5d386ca828f)) (q (w 0x22343fc82cb1715 0x20c00484230082 0x2e5421f80c1029e 0x288c4148a2119c6) (w 0x10601680b50172 0x29ea0a7cc970dc9 0x44c4308465042e 0x16fc4a2841d033a))))) (q (q (q (q (w 0x4940b38ca3029e 0x1b2c0de81110242 0x1f8c3a785a308aa 0x304c3a341138b4e) (w 0x220426b84b7029e 0x22c04685a70fea 0xe6664b8690829f 0x10745ec8c130e8e)) (q (w 0x234045814f128a 0x169c3fa87e30226 0x2d447780411246 0x363c3a340418172) (w 0x6fc3b2808d01ae 0x29045f68599099a 0x10c38e859d11ce 0x338c03480091126))) (q (q (w 0xbac59288811442 0x1c8c42185a70e9e 0x1f8c3fa882d05de 0x169c7cd8551101e) (w 0xbac4408b250e12 0x168c01688e511d2 0x44e1bb883e81af 0x24f46258bef0565)) (q (w 0x227c38e835d0b3a 0x154415a82b100d2 0x24fc3fb81c11902 0x203c3dc8a210dea) (w 0x6120a7c709106e 0x1b2c088895109c6 0x25420c2c5a70fc6 0x706384880f1902)))) (q (q (q (w 0x22a467e832f0b31 0x1a44a5861517da 0x1c740e0895107ee 0x28840c2808d0116) (w 0x35c0a78f9b105a 0xb405a80b90082 0x494651839880d3 0x1d3c22a86cb037a)) (q (w 0x135c040414f8b4e 0x304c07a8399032e 0x3d62d387f5083a 0x3d42718a150101) (w 0x1d1c20e8709101e 0x304c0a7808d0116 0x25142d387f5083a 0x10406b80691246))) (q (q (w 0x245405c80b50b46 0x1a66c580b48083 0x4ca020c93b0082 0x3f041788295069a) (w 0x206477802d11b2 0x236448a8667082d 0x1e8c3a88cad0a4a 0x20449187230e32)) (q (w 0x2852040c02d11de 0x171c3a381e909ae 0x162c6098ba10116 0x49c1ef87c90602) (w 0x23744628269083a 0x1d3c384880f11ca 0x88a05cc5a70fea 0x19d45b281730472)))))) (q (q (q (q (q (w 0x1d3c17381270f92 0x35e39187a30b4e 0x3a7c3c7827510c5 0x19ac0c884710432) (w 0x1a0431f830717ee 0x13e45cf86b9042a 0x29043fc82cb0ef6 0x30438e887711ce)) (q (w 0x20a447288dd118a 0x25c12d864c81eb 0x20844a28bf70c2a 0x1a044a587231086) (w 0x236444682cb09f2 0x30434c86f50e3a 0x2454511882901ea 0x245406b88d881eb))) (q (q (w 0x20b407a89230172 0x2d401680811f36 0x328c0de40818082 0x169c3a78301047e) (w 0x2b1c28d8baa8173 0x15441af40d7967e 0xfdc640823f0172 0xc040f38709101e)) (q (w 0x236205cc5a70e9e 0x2e44a840f58082 0x3d405cc5a311de 0x20648a80b50102) (w 0x2e648a80b911b1 0xb2c288886d14ed 0x20403440f58c9e 0x38a41448a388103)))) (q (q (q (w 0x156c2f341338c16 0x15f43058ad301ee 0x3da0a7c1110512 0x1d3c0a78a3903ea) (w 0xd3480a40f78b4e 0x1c8c3d1883b190e 0x61459d8876830b 0x1f2451c83170d46)) (q (w 0x1d3c07b8923024e 0x3de01888d90b4e 0xb642d3874f0265 0x20ec43b418581ee) (w 0x7d435186e915ea 0x1d943a78487062e 0x61449181270b4e 0xc446c80f71b0e))) (q (q (w 0x182c2188ab481ef 0x61608882890b02 0x5cc0c8c2390f01 0x1d9464383370116) (w 0xb9c31281850d96 0x1d3c18087230f46 0x38a20e0c0f70b4e 0x1d9469881e98bae)) (q (w 0x70607b81c1030a 0x21dc0fe8b2307b5 0x61446e86cb0112 0x2ad20c2c1c101ee) (w 0x7060fe860b17d6 0x3da111cf3d10ed 0x6160c282399b16 0x1e8c173878d0ce9))))) (q (q (q (q (w 0x149449181270e46 0x7f40c68af4847f 0x8fc46e86a310ee 0x49c1ef80830e3a) (w 0x169c3a781851246 0xc446c823901ee 0x2f7480f8cce81ef 0x28457d8a3910fe)) (q (w 0x6162d3874f1076 0xe140fb82cd080d 0x93c10a80c1111a 0x15f428d8367124a) (w 0x200c0188a451d9e 0x252c48a81110b4e 0x3dc47781851b0e 0x17cc4fa83ec8473))) (q (q (w 0x1d3c47082d30602 0x1e5c18b8045101e 0x1d9438485a7030a 0x8e449181270d96) (w 0x2634497423981ee 0xc4219893a847f 0x8e407b891504d3 0x23842ac88dc8567)) (q (w 0x3dc01887670566 0x55c22642398472 0x11443cc88911bd6 0x233c46688c9118a) (w 0x8e607b80310472 0x1b6c38783851151 0x210c2be851b0d8a 0x45c49181110e46)))) (q (q (q (w 0x8e41738185024e 0x2c9c0ab8892830b 0x17cc351874710ee 0xace2d3874f044e) (w 0x2fd416880df15c9 0x303c1c28ecf0afa 0x49c08b89231126 0x237418082b30222)) (q (w 0x3dc0c288e311c2 0x61611c85a70e9e 0xc5c0b98013043d 0x1b2c3b283372026) (w 0xace17387230f46 0xf241058351002d 0x9a448989090896 0x3d6439e87b30f16))) (q (q (w 0x2af44c38277008e 0x18941f4817b0f32 0x47c17387230f46 0x10cc48340178246) (w 0xc41598017124a 0x61411c80f70c4a 0x1ce46ec8528802f 0xc0411385590be6)) (q (w 0x238446e85eb13ea 0x61400b88ed11c6 0x1c242d3880f0e9e 0xc446c80f70062) (w 0x3de07b893a802f 0x20c15382c71629 0x1d3c55e81bd04b2 0x1b744ab41858b4e))))))) (q (q (q (q (q (q (w 0x12fc79684dd143a 0x160428d84150d8a 0x210c2d387e30afa 0x6140db84550e46) (w 0x23bc17381230222 0x3de07b81271246 0x85c154821f0149 0x2240468173066e)) (q (w 0x1b2c3b287a30106 0x23bc31282e70e46 0x5a052c91501ee 0x15f2052c0a51b16) (w 0x3de1c2870f1812 0x6162d48a1f10e1 0x1c3c2be820305a1 0x149467388a9070a))) (q (q (w 0x248c607871d1d9e 0x5c0888127022e 0x64419b4203814a 0x6461738c8702e6) (w 0x1b2c3b2808b11de 0x1d3c31283010406 0x80e39187a30b4e 0x45c49180f7112d)) (q (w 0x23741738111024e 0x82e009819081ef 0x1d9419b821f808a 0xb9c07b82398d96) (w 0x1e8c421820311ba 0x362c05286250e46 0x2f7200bc06d002e 0x12840d740a5999e)))) (q (q (q (w 0x80e16f801681ef 0x278436586891649 0xace2748c9684d3 0x64470820b0ce9) (w 0x1141528923185a 0xb7c36587651472 0x5c25886250062 0x1c8c3d185a70e9e)) (q (w 0x11e417388ee8033 0x80c00c871d00a2 0x1c3a00cc06d002e 0x646c542038d4a) (w 0x5c2c682688417 0xb4603682cd824e 0x278410b8c531311 0x226c2ca811d06b6))) (q (q (w 0x1d943d18487187a 0x24b416889250e46 0x49c1058017131a 0x248a168c06d1246) (w 0xb44476806d059a 0xc34009879a859b 0x37743768305023a 0x1144798c3d1126)) (q (w 0x1c8c36587650f46 0x23b447082cd11c6 0x5c491812705a2 0xa94105806d0032) (w 0x7b40c6411d802e 0xb4644d82cd842a 0xb440bd82cd20c9 0x9a42c78a451d9e))))) (q (q (q (q (w 0x20c2438c2d0f2e 0x248c09386cb0eca 0x4740368019002e 0x5e00b82a50416) (w 0x121a00cc79d1225 0x7d40d4411d943e 0x23842c18a608417 0xaec366821484d3)) (q (w 0x70c20382c1058e 0x1b9c168c34d059b 0xc446c812705ce 0x5c169c0371246) (w 0x176414382a685bf 0x279414782c70132 0x3fd40ea826110ee 0xb7c471871d0cfa))) (q (q (w 0x1442d180170386 0xa1e0e18aa284c3 0x321a130c01704c2 0x1c8c3d1826905a2) (w 0x248c01888d9024e 0x9a61308017006e 0xe0c1be80f10429 0x9a416680f1870a)) (q (w 0x3c12134c01707d2 0x121c0bd9015187a 0x70c6438601069a 0x1c8c3d18269024e) (w 0x236401b892304c2 0x9864778031002e 0x21fc61e81c71185 0x70c61a42699e0a)))) (q (q (q (w 0x224c61e88ac851f 0xb4643b81cd038e 0xb4e00b82d311dd 0x135425f8ccf1161) (w 0x100c00d82c10c1e 0xd3433a8191080e 0x1e8c0da816d02ee 0x1c8c30086e70fc6)) (q (w 0x248c09381c30b4e 0xc446c82e7006e 0xb4c13080170c4a 0x224c62288ac84c3) (w 0x7360e181cd038e 0x2cec2df84871401 0x21dc0e088e10c16 0x70c1698261039a))) (q (q (w 0x98600b80371246 0x19d410b82c902a1 0x1b9c3d18751069a 0x49c0e187230e32) (w 0x236417380371246 0x70c4e842d38062 0x1de03b893285bf 0xbae0bd8a890f2d)) (q (w 0x7440ea81851bb5 0x9846c380171276 0xd3410b8150830b 0x1c8c3d186e7066e) (w 0x10220a8c7190ea2 0x1ba45f041d5869a 0x8bc42b42ef8386 0xc8c1d282590556)))))) (q (q (q (q (q (w 0x2bd41bd8b3d0772 0x2b74041818d042a 0x70c30e8c45090e 0x1d441308d8b024e) (w 0x236401b89230e32 0xbc60c28031002e 0x2a3c155831f209d 0x1fc40418217042a)) (q (w 0x100c0bd834d15ba 0xb0416382ef1e0a 0x49c0e1820b0dd2 0x1c8c3d182611b16) (w 0x236401b8923030a 0x2bd20c2c031002e 0x3f5456e8f071522 0x362c1788185090e))) (q (q (w 0xc446c81270386 0x98400b80371246 0x5e47782611b0e 0x6162698cb9196d) (w 0x34c18986431509 0xe8c36386c30a96 0x1d4439188431042 0x6a2105c1110e32)) (q (w 0x299444f81ed1e96 0x153c29541a9802e 0x1854130c6c70d86 0x45c65187eb0352) (w 0x1c8c42181270246 0x6a6173817302f6 0xc44342825b17ed 0x1d140c886150d86)))) (q (q (q (w 0x1b2c64383370026 0x1c8c42187a30352 0x2544173817302ee 0x40cc036894b1b16) (w 0x1fa460d82608353 0xb9c55e825d0002 0x1c8c42185a31b16 0x9dc12e820a8003)) (q (w 0x261c1738abd0c2a 0x308a105c7650246 0x55e1c281570d7a 0x5c450e425d8222) (w 0x21342cd85970fce 0x230c0f6825d12ae 0x24bc454896d0896 0x200c49d894b0416))) (q (q (w 0x47c2d3874f0f92 0x25144a88765022e 0x248c08f81230002 0x252c0d487c90eca) (w 0x5c03685a70e9e 0x5c650f88b88003 0x3af20d4c49308e9 0x49c300417182e2)) (q (w 0xb341f480f084bb 0x17c406688c081e3 0xb341a6872d01e2 0x3360e580371246) (w 0x18ec45186e9139d 0x74406682cd0386 0x449d81cb02e2 0x33638e8001802e))))) (q (q (q (q (w 0x9dc0814171a066 0x261c55e811f008e 0x6f446c81038022 0x199c3b285a70e9e) (w 0x361c0b880010062 0x166c3eb41718002 0x54416382ea85df 0x49c0e182e704ba)) (q (w 0xdc06688d91246 0xcd2066c03102e2 0x96410b897303aa 0x1c8c3d182a70552) (w 0x40668d8682a3 0x299450f889e8003 0x328c3f582610c2a 0x5c0938123022e))) (q (q (w 0x3360b9817b05ce 0x33423c88a5066d 0xb2439187a31086 0x44a580cd85ce) (w 0x75612c875a82e3 0x1d3c0de8083054e 0xb241738171074e 0xf842cc41718002)) (q (w 0x23246f5845503ca 0x7962d3874f10ea 0xe745fb81a915b1 0x13343ec87eb04c2) (w 0x5ec39188430232 0x2b620b9c17302ee 0x52c12c802b18d6 0x1b2c04182a70552)))) (q (q (q (w 0x794258805102e6 0x277c4558a1f1122 0x298c46882c902da 0x1f4a0a5c0170062) (w 0x152424984490ada 0x2b644308b53164a 0x85c26a8a9717ee 0xa9c1548d3f04b2)) (q (w 0x2dd404180111bd6 0x20840a58765037a 0x21d42d387230e9e 0xc40b888d114c6) (w 0x4164894b002e 0x362c08e824e8297 0x3044138411d8062 0xcd41a68a251072))) (q (q (w 0x20c15382a9042e 0xb2439187a30d96 0x52c0bd811d002e 0x378c668414b8002) (w 0xa9c15480ef0d66 0x49c0de89230106 0xc42d387650e9e 0x52c0b8c0170592)) (q (w 0x32ba0a5c06d0002 0x1d3c0de808303aa 0xb2417380cd074e 0x2f946d980a4819b) (w 0x32f43f78cae814b 0x2944558b970106 0x33446885a70e9e 0x33616480170062))))))))) (q (q (q (q (q (q (q (q (w 0x27c464d81531181 0x28945f290031072 0x32bc10b8335069a 0x1b2c3d18083197a) (w 0x34fa0a9c2c90e46 0x54a0b9c5050132 0x5c40b6817b023a 0xc46c58804823b)) (q (w 0x52c066811d014a 0xcda052c94b0002 0x1c8c3d186cb1c72 0x29438e9030819b) (w 0x52e08181bc823b 0x199c1f283a70e9e 0x47400082c9014a 0x24ec03680a51b0e))) (q (q (w 0x36cc4a980c2814b 0xb241668405159e 0x40e180170062 0x2b0c44b411d814a) (w 0x1db41c081731bda 0x1da456782150486 0x70c16482cd01e2 0x236401b8923024e)) (q (w 0x5c0e8811d0062 0x23bc49d80a50002 0x381422485ca8003 0x1d1c0be849f16a6) (w 0x2a3c174821705da 0x203c2d1805108f2 0x12c39188210e12 0x1b2c31180831482)))) (q (q (q (w 0x29625888e511ce 0x22c0de804d17cd 0x10ac019815c809b 0x10dc51a408b8826) (w 0x361422e857f1b36 0x30f464985091546 0x49c22982891246 0x231408ec0010222)) (q (w 0x30b451c41538062 0x1d3c00081530e3a 0xdec64a41538b4e 0x18743b48215167a) (w 0x114c1448111002e 0x5760008031118a 0x3c1c3b48da31665 0x5340fe9015058e))) (q (q (w 0x1b2c351808310ee 0x1d3c0a988dd02ba 0x54e00b80010b4e 0x5c6018811d11b1) (w 0x5c438e823f02a5 0x115c6aa8a6882e3 0x2b4c6fa851708be 0x248c59180590c1e)) (q (w 0x409384530512 0xc446c817d8222 0x49c0a789228353 0x5c40d4800103a3) (w 0x21ca0d4c03111b2 0x100c0fa88b10d46 0xaac12c83a10772 0xcdc163834d042e))))) (q (q (q (q (w 0x1d3c17380cd190e 0x1d4439187a30b4e 0x20c3b2816d0e32 0xc446c80cd8d96) (w 0x121a0eacd8b0002 0x43b2883b1676 0x54c0b881a903aa 0x3c00c8acc82a7)) (q (w 0x3e487890b1226 0x39bc43b83db1245 0x28e43518a2b03ea 0x169c0ae874f0fea) (w 0x447288dd11c2 0x54c0b8871d002e 0x53c066800082bb 0xd3403541a98002))) (q (q (w 0x248c093883b0dce 0x236400082e70352 0x5c438e803102ba 0xb42035cd8702a6) (w 0x9a20a9c1c31e76 0x54c0e1817b1e76 0x54c300800100d6 0x49c0e180010e3a)) (q (w 0x1ac46c80371246 0x28ac46e41538062 0xc5a0aec8e511c2 0x40540da817b038a) (w 0x574643834d04ba 0x1f8c3fa87a90e3a 0x40a985a70e32 0x248c09380170386)))) (q (q (q (w 0xc403588d9006e 0x1ac16f800082a7 0xb4c17e815c82e3 0x5c0a981710e3a) (w 0x236401b8923024e 0x1ae6c3803100d6 0x117c7ea89cf0349 0x182c56985170bae)) (q (w 0x21da0a9c1c30c1e 0x14745754171839a 0x16fc4f489a716c6 0x182c0bd83c30886) (w 0x70c782800f1d6e 0x1d3c01b8923024e 0x214c2d388030fea 0x7a4000400f8e12))) (q (q (w 0x134c3428a8a834b 0x127c3158415041a 0x21c3a2879b1482 0xd34184901510ee) (w 0x20c5478217066a 0x1d9436580d502d6 0x1ea4028811d08f2 0x20b439188210e32)) (q (w 0x5c47280010dfa 0x1ac4738031118a 0x3560c68c9a810f 0x20c0fe82c7029a) (w 0x5f435186cb10ee 0x694456808711ba 0x169c3a788c511d2 0x4018806b002e)))))) (q (q (q (q (q (w 0x5f40668d8a810f 0x11e41738d8a819b 0x2364028806b023a 0x20b5c0870062) (w 0x3360b58087019a 0xb1c0a687ff01a9 0x22ac5cb80831bd6 0x6940b580cd1192)) (q (w 0x5c2d3874f010e 0x21e000803100d6 0x63404980211615 0x3f5430e81530576) (w 0x182c2ea85d70382 0x404381c3050e 0x3282010c0170062 0x2cc47648d3f053e))) (q (q (w 0x1ac00b80310592 0x21e01080010a02 0x82049c1f519e9 0x4022066c0011796) (w 0x1d3c3b28d310d46 0x1ffc46440d58b4e 0x7f406a8289118a 0x21c2d3874f019a)) (q (w 0x21e0d280010062 0x8404381c31795 0x30b400040218002 0x236408e8764810f) (w 0x21c01084870062 0x4763588000819b 0x63423280af0309 0x3f5464985bf0b56)))) (q (q (q (w 0x20c401811d04d2 0x23640938add0b4e 0x3340e180371246 0x40188087090e) (w 0x21e03580170042 0x248a057cb3b0001 0x2364229812700b2 0x16600081f50062)) (q (w 0x6ec41d8359062d 0x21c01080af00b2 0x85202cc5a70e9e 0x5ec12e8ac9148a) (w 0x1ba450f8f05001e 0xdc49180af02e2 0xc446c81f500b2 0x21c00b80210002))) (q (q (w 0x49c2848922801f 0x121c000876508a6 0x5e0368021001e 0x183c5698df50bcd) (w 0x42d3874f0266 0x5c010800f010e 0x233441788c880b3 0xc400b805900db)) (q (w 0x3c043802100d6 0x41448764802f 0x5c0fe806d00b3 0x21c03580010062) (w 0x5e010800f090e 0x29fc19a82851e99 0x405478382c7069a 0x20c38c87a90386))))) (q (q (q (q (w 0x121c491812715ba 0x401888d9006e 0x1ae00b8021001e 0x1ac036cb151229) (w 0x248c46c812715ba 0x3c2438017006e 0x3e0108031010e 0x5e164815102e1)) (q (w 0x1ae00780930001 0x24e00781630001 0x3f7451a801f0af5 0x4cc4ee8d850ab6) (w 0x44422989230e9e 0xc43b289370b4e 0x3c4e8806b090e 0x7e04980010042))) (q (q (w 0x23144668deb0f31 0xc4049801f015f 0x4010800f13a2 0x20c0b18016803f) (w 0x248c46c812715ba 0x4018801f006e 0x840358487001e 0x21c02c80ae801f)) (q (w 0x121c00781c303fa 0x4018802100d6 0x255c2c684448003 0x14ec4a3400f922a) (w 0x17f43c28428802f 0x24bc2738b8e803f 0x254444689151c7e 0x182432c8b048043)))) (q (q (q (w 0x230a02cc501138e 0xdc491406b987a 0x24e15682a8810f 0x380a016c0010059) (w 0x2be389870f1812 0x52a066c0011205 0xeec09187411e5a 0x2e1c4228c3b04fa)) (q (w 0x2fa08ec719133a 0x1e242fc41338002 0x1d920a5c60f0c16 0x267480090330206) (w 0x157440c41038e32 0x40a0a6c57d158e 0x40e47786670e3a 0x70c12481d30445))) (q (q (w 0x21c819821a82a3 0x70c68f805c82a7 0x40a888da80bb 0x49c046802482a3) (w 0x21c47b88fd1702 0x1212012c5a70fc6 0x1bfa0b5c355022e 0x5c634584f708fa)) (q (w 0x387a0b9c2cb02e5 0x212c62f417d806a 0x20a4209418583fe 0x267c4a6418d9446) (w 0x1c243dc88a906aa 0x144c2f78876834b 0x23745118f6509aa 0x29342aa88448353))))))) (q (q (q (q (q (q (w 0x70617387190f52 0x71644d8fe10429 0x27220e6c1330205 0x403a41d58d1a) (w 0x17602e84a880eb 0x1c740a9c1530199 0x361c08181cd02a2 0x49c05287c88207)) (q (w 0x1c644ce88e911c6 0xca052c9230206 0x11e2019cc9d086e 0x5c0d28895022e) (w 0xcc47782e70012 0x5e02881030002 0x96c5504033814a 0x1cec5d6819108ca))) (q (q (w 0x19d404181770026 0x267409383df0f92 0x1bf441687190f52 0x185437140a59246) (w 0x5dc0c8834f1092 0x49c3e48b651e5a 0xb9c38c87a9133a 0x252c0c8c7231086)) (q (w 0x11e20f2c903039b 0xcc17381e50252 0x402880171246 0x5e01686f50206) (w 0x240c19580b91275 0x131200bc0170002 0x23f427588fb0416 0x1c8c421800111f2)))) (q (q (q (w 0x82a019c2e70206 0x73205cc9452066 0x2e449180a50016 0xcc4a58951072e) (w 0x1bd408187090f72 0xce4778017005a 0x5c01980b50199 0x5e00080bf0002)) (q (w 0x24fa019c1951285 0x30f445c40a58e4e 0x7041aa81e7113e 0x205c1a6870e816b) (w 0x30f459187d5149a 0x1c243dc832b0002 0x185436186db034a 0x254417387231086))) (q (q (w 0x3344a58017016a 0x392205cc8ef0206 0xcc1a681b9015e 0x29430a81c11216) (w 0x1c8c42182e70656 0x19d400981908067 0x26743b7892307be 0x1b1c28d87190f52)) (q (w 0x252c01986c30db6 0xb9c39188431206 0x40c000802d0dea 0x2b1a009c0b911de) (w 0x36bc36d8923084e 0x1854016892f0d86 0x252c3918843016a 0x5c00982e71206))))) (q (q (q (q (w 0x29647781030002 0xb9c49183e31221 0xb2057c7231086 0x1b0c28d86db0ede) (w 0x210c01980af0d8e 0x240c4a582e70e46 0x40c0008013014a 0x172009c95111de)) (q (w 0x282c08740338002 0x4c00b890303a6 0x54c47740178002 0x1f22009c013002e) (w 0x19d409383df043e 0x560008014802f 0x8e200bc0171245 0x44438c87a905ce))) (q (q (w 0x1b6c577851b0afa 0x7041a682e70e1e 0x23bc0668015002e 0x1ea44ce80130c4a) (w 0x54403a40138e32 0x5e0998012802b 0x400b81cf0199 0x340430540138026)) (q (w 0x1cc0978008802f 0x16fc4cd8ce503d6 0x3e42068411111a 0x24bc800814304fe) (w 0x26740098d8b2066 0x79c46189510e32 0x29647780cd034a 0x2944918d8b0ff9)))) (q (q (q (w 0x1c644ce80130656 0x334009800100d2 0x22f2034c001017e 0x183c30585390bae) (w 0x79c4618c3d03de 0x1a447780130656 0x69438c899d019a 0x1f7a009c8ef019a)) (q (w 0x29648a888d06d2 0x73c48140afa066 0x4e00980690002 0x24ca034c7b90e85) (w 0x70410c8097023a 0x20b438c87a91a1e 0x51432640b58dfa 0x1c643a8861500a6))) (q (q (w 0xb9c37e882d1042 0x14e1a987231086 0x1c644ce80850ebd 0x14e0298944810b) (w 0x1a64481894b016a 0x4c01688ef0dea 0x70205ac0010206 0x14c37e882d012e)) (q (w 0x25e09980b480a7 0x1a6401686f500a5 0x23bc066894b0026 0x40e740538206) (w 0x14e02980cd012e 0x1bbc10a84ab0e1d 0x25e1018a970ef6 0x30a05acd8b059d)))))) (q (q (q (q (q (w 0x85205cc77b0256 0xb3c54b86bb0dde 0x4446d88d8b06e2 0x1fc61d82ad1246) (w 0x14c081832b108a 0x4a07cc01311de 0xd3405a8053012e 0xcac49d81a501f2)) (q (w 0x33401680530206 0x39bc461409791de 0x33400981e7034a 0x25e04b80b591de) (w 0x3e654b89bf18b9 0x3c3c06280790d29 0x13540ce86b70106 0x362c5c6883508da))) (q (q (w 0x2c5c0a482cb1706 0x21c0e1885f1366 0x4c195800100ee 0x14e04b810300a6) (w 0x70c009800110f9 0x3d2029c053012e 0x70203cc9b30f5a 0x33431288ef0e36)) (q (w 0x25e01680530026 0xdc65687ad1365 0x40c0008525012e 0x25e009802d00a6) (w 0xab4252807f1245 0xb40298013108a 0x1c6c4778097019a 0x1fe0298013005a)))) (q (q (q (w 0x25c03f803700f1 0xb400980530002 0x2caa03fc0b500f3 0x70c3058b911636) (w 0x40c016807900fe 0x2364009c01300a6 0x99c4c8884480a7 0x398c3898215069a)) (q (w 0x1e60118009026e 0x1fe0418799125d 0x1c74213866100f1 0x2fec49740798d2e) (w 0x1e4491873b08ca 0x289c06688ef00fe 0x44c01180011f36 0x1e6029802d0e3a))) (q (q (w 0x190c34d81a110c5 0x2bcc7a740978cd6 0x1c8c42185a71006 0x2d629186fd105a) (w 0x8c0288a210011 0x682062c053005a 0x31434e40f58c56 0x185404b40c580f2)) (q (w 0x240c4a5894516a6 0x1444a88a8f042e 0x1c8c41086f50002 0x119434e86fd105a) (w 0x14c47780230e76 0x25e062802d00f2 0x223415b82b30bc9 0x1c242fb8903101e))))) (q (q (q (q (w 0x1c644ce81bd02ee 0x20c04c893b12a2 0x40628923012e 0x3166c3809791de) (w 0x230a081cbcf1ef1 0x22a08ecd9913ae 0x6b40d78207020a 0x15c23f8b470b7e)) (q (w 0x15e00084651b9e 0x15f45ae86d10e21 0x2ffc1bc81350692 0x22c10380da8117) (w 0x342c5388519094e 0x47402b895d099e 0x240c497888d09e6 0x23bc49d89510002))) (q (q (w 0x40c15683d90332 0x2bfc0008b130012 0x25c06280231b16 0xb5202bc053005a) (w 0x2d7c008856b0bca 0x24bc80087650b5a 0x1c2440789232066 0x169c4018719133a)) (q (w 0x1cec232893b12a2 0x8c0628d8b00ae 0x15e016809700a6 0x15c6c5807f11dd) (w 0xdb41144057812e 0x2924154826f1fe6 0x2c42045c22d0226 0x1b4c0888eef131e)))) (q (q (q (w 0x25e4748877056e 0x46a062c0230e49 0xa8c15686d30cf6 0x2ef4116821504ce) (w 0x314491871d0106 0xd341bc836d012e 0x20c04c809b0452 0x44c5de80230116)) (q (w 0xb402b8053045a 0x2ec05e8164818b 0x28cc4cd8379020e 0x9944f38e8d1fe6) (w 0x102c5248a8f0552 0x8b42928d050226 0x2544298888c8177 0x26404d8229069a))) (q (q (w 0x8c5de80c50176 0x2f6016805700a6 0xbdc10a85af1b99 0x99474683791d8a) (w 0x3162058a49151e 0x8b46c38d8b07f2 0xb405e805700a6 0x444242871881b7)) (q (w 0xbfc7628a11069a 0x2f45de80db19da 0x15e02b8053045a 0x2404c8ae10219) (w 0x204401c89b30fe6 0x236401b8001017b 0x195a06dc01300ae 0x96482f82a715c2)))))))) (q (q (q (q (w 0x119405a8967171a 0x2c5c04c86150e76 0xe401b89b30fe6 0x335c53a40b5810e) (w 0x85421d8bcf054e 0x2aac05a8d8b15fe 0x1dc01689b30132 0x1d401b800101b6)) (q (w 0x4c02b88d90072 0x4341b586fa80eb 0xe44d987f30132 0x400988d9012a) (w 0x15e02b80750073 0x9d415a83090229 0x8c44318919149a 0x206203ac16d077e))) (q (q (w 0x361a04ac42714ba 0x1e602b803300f2 0x159419c833d01d9 0x1e243308ac70e26) (w 0x16e42da86091ece 0x24510873b0b76 0x1d5c34e8051151e 0x36e02b811300f2)) (q (w 0x15436583791c65 0x1c8c41089451296 0x1a746708a211246 0x1d5c01680db0106) (w 0x1f3202ac07900a6 0x3d9c0c9841313ce 0x2c4c39482510012 0x14c02a80790eae)))) (q (q (w 0x29d206dc057005a 0x211406641059c9a 0xab46e08713069a 0x1cec082810300c6) (w 0x362c57f875701b6 0x14c02a802d00f2 0x1d5c589800880c7 0x30f477740db8136)) (q (w 0x1c644ce86cb083e 0x18c04180db00fe 0x14c02a80791b16 0x15c000805d00ae) (w 0x6fc0a0811a80ab 0x223415b819a80c7 0x1e6000885d07ea 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1581242),(6,299610809315756342266617364505),(7,9150666037726714454048),(9,1523767),(10,12482723873),(11,75264487744117670359400608),(12,9150512885652033036366),(14,1121523315909451977),(15,3724370105957280796572412520803682689225408584),(16,72544035661049635005096023),(17,136903090692231),(18,4868332960046240532762880765255713),(22,2031802),(23,70730204160210534969458823),(24,1581239),(25,123708951183393),(27,1761313),(28,1040454673117954081),(29,6751801097942783492122),(30,4868357726708844335851576957861914),(32,67707446821770997436784672),(37,58830448975883),(38,100955857984391787460165643),(39,827014676889565655717609332750),(40,14698537099),(41,1523894),(42,131956832067770),(43,131956429414586),(44,9187564044875514732751),(45,15906488491),(46,123708951232545),(47,69823066979073349246910579),(49,86446239567457099431804942),(50,47834259308599),(51,12987192428367037726752),(52,1855580357618237472),(53,123708950913052),(54,13825605647),(56,8634058125025700036743),(57,936862535705043083),(58,4169441577956947525661),(59,128657893703713),(60,29232709132799013628093841621153623981952585891872),(64,67707446821770991665422368),(66,481939038346027019),(67,704545),(69,616565172479255268563126108275),(71,1035928528602734689),(73,11141234737),(74,5050914272049401294739863680213107),(75,179610423933490644038116691261167075989046710646341646),(81,109412029908202684592807978),(82,70730204155692637529309210),(83,819721656997380128),(84,6899897523071393882256),(85,6789090952341408063631),(86,7342497225312352008643820904333318),(87,70730204155715731568853024),(89,1121528813870047413),(90,38219848651132760775913352120165163041),(91,63173310847859545213141137),(92,9187564042675350323376),(93,5050914273258806693660067412164723),(94,581901339963861799534610276385),(95,15033958433),(96,968327251500466193),(97,1035927981665894568),(98,5050899417071013620510048033816690),(99,74962293200719308578742414),(101,1080943082923106337),(102,1523776),(106,7600896313670597083158),(107,7505108120034717823776222620835938),(114,9187514493733734596722),(115,7342801794834034060705374474338346),(119,1941675),(120,136904231624737),(121,963853889651212320),(122,487304290183462708139450874763621758869536),(123,66498484158208914511577236),(124,616566985978863333128791556303),(128,4462657536921223530864991035064458),(129,70729798237272470560571531),(130,579425459663930110096941596806),(132,157240297381920),(133,465519862336850895076083253388),(135,1013430325567782945),(137,1121498574078943347),(149,132505111232683),(153,15033909281),(156,8486470648441726771297),(157,113648177637759674756169784),(158,579425459663894030720105799722),(159,117659959230615),(160,1288079525166710798),(163,1049401942277414950),(165,9187559539076863623283),(166,75264487744112171928436851),(167,8302016736098517442583),(170,74962293200719305894133932),(171,9187446928740852113558),(174,6937153602761000625204830342168598),(177,132506251952273),(180,15090724712026558668814),(181,15975628001108434354201),(184,1085496718249287885),(185,132505044172945),(190,75262310713027611294048391),(194,41377109986659804511027469811725828240),(198,616566985831239838743653875827),(199,74962256293718162583183475),(201,123709286916303),(204,12081045649),(207,1121499123834781831),(208,2434173910989617617634189291880480),(209,101716906524814),(211,56523960509000859153277068),(212,3724613772559481617279081730442389178437550112),(213,66196068168295132548989075),(216,299616249703454173364455219232),(221,157232310468630),(222,157232310468622),(223,157232310435854),(226,75263676010788093394894872),(231,123707943559201),(232,1013429775878250519),(234,1121528814138876077),(236,123708011454488),(237,304924905316223672993002545130166567788569),(238,74962293200719306162569384),(239,8855491120853323202574),(240,8855365002463449587776),(241,436899197003243549),(249,8302025730650167312408),(260,111234457600773039487164461),(262,222104838832168),(263,311),(270,4746640986166227392676410451034144),(275,1288079526508888075),(276,69822329100303200804716659),(280,35738087669789),(281,117659958247450),(283,4464630036425815547983),(285,891425031574052344718489616454),(288,2434168957717639150335546098057248),(290,9663946781),(293,15772082311),(295,981884784526180375),(297,337599989369234155050565967720413190086688),(298,128102769434758),(299,1121528813870252205),(303,2140020494574620327942),(316,12766200861180407545948),(317,6937198172229634782358807857717270),(321,1085496714893525134),(324,1013416029835419671),(327,123708950945825),(328,119854485659731),(329,1013396238022221857),(330,75264524642103917632733299),(331,71333560143779537324466315),(338,15503909071),(348,4132304886632550826000),(363,7261696920056801808792437280784448),(364,995415378846400626),(367,132506252337185),(368,70730646931632084994351118),(369,61964384938171274156474513),(370,57495885422310813237061550586034995226),(374,2877773149089082458118),(375,544997683828957216),(378,1121514516997644435),(382,343),(383,100617327632498),(384,1288072927828508679),(385,819754100241612915),(389,10133700622),(408,1396146674501828646),(409,1396146674501828630),(410,1396146674501730326),(411,1396146124410372118),(413,1121499123834839191),(416,134697892724818),(419,1121523854926544928),(432,65893541556454353273544768),(436,128657490829387),(439,57491443557272826046170042417096613903),(441,1121523314164433063),(442,157240565883023),(451,136901614207129),(452,1121530463204581529),(453,1116998273120755879),(454,1116998273120780440),(456,1116994424628682904),(459,11806425149669825126432),(460,1010193832474650401088538771488),(463,1288072926284922887),(468,1103501769634365555),(480,9150566894760553275417),(481,104584702257691367991533587),(483,2250764014361208225820),(490,136343804387383),(491,4746623651680835790558920943198214),(495,1288077325875019790),(499,103371201177185291808202822),(503,2292152473086421863684081531125809),(504,1441187618913452064),(505,614091105900306089425457766568),(506,1441187618644951072),(507,508960090113040416),(524,1058472368484491409),(529,132503433453707),(530,132506923147430),(531,981902930159935603),(535,10552519497145412935712),(551,2332742052908194906570832765779997),(553,10200997911),(557,532369833679273989024039223440),(560,1035941726299537547),(563,100063678832697),(567,1085494517682331793),(569,1504258905692782599),(576,1085470326815826055),(577,827016490278177945588622549056),(578,15975628001108501463062),(579,119859250954267),(580,11806735928831110512672),(593,72846267147485091525673074),(596,113812339654689),(598,106115221364881),(601,113259563843727),(606,6774919089568719059797132448415758),(609,1117019163707097185),(613,124523824041332731275378705),(621,827014676446789737160865398798),(629,981890284365807643),(631,123709823811729),(632,136355885252723),(634,134704402956403),(638,1121528814205788361),(639,86446682532540587306393626),(643,132502292406407),(646,8892366595151787335794),(647,123708548259985),(658,15705333875),(659,684626314036174864),(664,62126769504273),(666,11409866801),(667,117112149532786),(670,56829162313820535711506753681273577530),(671,981902380739747955),(674,981901281160478835),(675,981902380672106611),(677,7505377983404543734616880419979314),(687,2398328957551801221134),(696,1540279456911474710),(697,846820508149536170096974290966),(698,1540278906820018198),(723,428),(726,1558295504352788506),(729,121510196109427),(740,1117015865776078881),(741,1837521980522823709),(745,113811735674913),(749,121510733349021),(751,1396207697397170198),(752,968389382633021583),(753,123160135155868),(754,1585329197751664657),(756,1040455771086053545),(757,12987052816778052313120),(758,8855301950424768381072),(759,100955858443749603603120145),(762,12322888959833724805134),(763,15090724729618744590346),(764,9187559539076595515507),(769,1585320401323032608),(770,106394622638973023098249248),(783,64987621918987124745617555),(785,517972787932028935),(789,1612345298024603689),(790,101716839465128),(792,9150666030035837517881),(796,1085494518957596841),(802,132503433461929),(805,8892172917275649982630),(806,503677388429974213412066372579163946541100),(809,1396163716932059174),(813,4198743543484740244661080363892750),(814,65894058092349051057471520),(815,708171223601909577270332014624),(817,1693419988130267192),(818,9150666051479267508390),(820,1657386792527724592),(825,108203325485551235583762470),(827,1116998272919207993),(828,64987511238522682488291475),(829,571983609863693244118407184416),(831,1441187618913386528),(846,128657491705971),(847,36574175444400737622622240),(848,136355884990579),(849,1288072926284922897),(851,1657386792259289136),(854,963884131992952971),(858,113810863341714),(863,13577731441902855397424),(869,2147663886),(871,8892371099301170503857),(873,2398328957551801188366),(876,136904768651379),(880,614091105900292572028834799814),(882,53332488683552),(887,1121528812595183789),(888,48384350666807),(891,75264487703576477149823091),(896,8634008573885799350410),(897,981902930495455347),(898,1121528813870293106),(899,3357699279667998572614),(900,413),(902,9187564043223428407410),(908,432),(913,420),(916,1121528264047370354),(917,424),(919,12986944724889504055321),(921,103371644007166285533864018),(922,96722588789153246367678496),(923,111226488611836796655640624),(924,213856219643910),(925,8486466158039661658246),(927,69955653855569445169670854628402978838),(929,1441249191900151840),(930,222652312666118),(931,224851335921670),(934,34155991687204313848217632),(935,3514655),(937,481935743771099215),(939,1053956124741918855),(945,554663031952743786334015193110),(946,2147696662),(949,113811265994887),(952,3383583),(955,1040451375120064627),(956,9150593972441799458873),(957,136905372598441),(959,1085493966584332461),(963,121509928083591),(964,136903225057395),(967,2140056523923073073162),(968,1612416770911297606),(970,118211460325511),(975,3383607),(976,981902930294153331),(980,3547447),(983,708171222421128775677394935840),(987,9187473950340227006579),(990,3481963),(991,36574249231378683204739104),(992,3547457),(993,1842020077893992458),(994,560804450630298467830773527373399300587526),(995,1080969475833340048),(996,1288077325875019802),(997,981890282352754721),(999,224306009833544),(1000,7896143326083057901707),(1002,105565599793213),(1005,616559126411297644121521619088),(1006,69521278376647796853375091),(1008,409871001766641678),(1009,3514703),(1014,3383639),(1016,1396163716999208998),(1017,123158188458017),(1018,3514711),(1019,72544035606949261717733408),(1020,132505379938449),(1021,105563586494497),(1024,57494912166266088324436146942078353434),(1025,3514715),(1030,846820507706404471567714803734),(1034,5030631863655118179298559530901591),(1036,9187559539075991535731),(1041,3481959),(1043,13208904651218371526694),(1046,3416427),(1048,3209985700643714891790),(1050,3948067152569081397327),(1052,12684992654),(1053,8043708236829399711766),(1054,571996609764109550677930729494),(1057,3449203),(1058,35737886392352),(1059,544971292731113504),(1066,127005874192410),(1069,136904768725107),(1071,12886179873),(1072,517972787932479526),(1073,35738154827808),(1075,75264487744095128156168307),(1077,13577312602188029493265),(1079,132505983885488),(1088,53332488618016),(1091,132506252214305),(1100,117659959230487),(1113,8523377664432269901847),(1114,1103500118286458995),(1125,886401642377635721902182555727),(1135,815239503753166984),(1141,1441187618644951069),(1160,7505070978810781986970028349177906),(1164,32989308665882),(1167,104576326629737570555781179),(1184,569518312461471699435135221875),(1197,75264487744095128089059443),(1199,1080990362527006776),(1202,1121499123901980838),(1203,517972787932512298),(1206,436899196801646618),(1207,3449209),(1210,34759975017706602023297038),(1212,11806208971389213605905),(1214,9150666050926625734753),(1215,1035947773545725979),(1217,43432856961041),(1218,871584749913088801011032358944),(1221,1117024664487215239),(1224,11409670193),(1225,9150666051479267770566),(1226,1080943081916399648),(1229,116562259992721),(1230,3547423),(1232,101167351906439),(1233,96723215973969593341706272),(1234,851280397144834163),(1237,6789226010846232313882),(1241,123158188392481),(1242,1020099166546597742856454406176),(1244,1013423728900579470),(1246,11437526296992653131814),(1250,1288082823433101326),(1251,123709756670152),(1253,12765664863547799822362),(1254,127558852821175),(1255,106115288629401),(1258,3514721),(1260,3481935),(1269,1121496924073296038),(1270,59487983428382150590640564383324520527),(1271,102814874558598),(1273,9150666051479267647654),(1274,12986944727088460570656),(1275,968374537145335946),(1277,1121528813870080169),(1278,1035946125889773774),(1279,529901812135089093925043077267),(1280,517964540790104090),(1282,12618036865013211848759),(1283,8486466127797655748697),(1286,1080984870673580113),(1287,10469728283),(1288,127005875388566),(1289,9150593984536427307062),(1292,968376736571383955),(1293,12953485489),(1297,136905372541043),(1298,132504104698040),(1299,3416411),(1301,103367400792108542871592982),(1303,13208765039629923311714),(1307,1121502422638174368),(1308,10552519497145680920598),(1310,1013427576855863319),(1311,1080987619922919581),(1313,10551947485560401297437),(1315,127558852591799),(1316,127005875323022),(1318,35738154893344),(1319,106114952962201),(1321,8634112177563386011744),(1322,869297544232173721),(1323,102816149545099),(1324,113812004274315),(1326,118211795673235),(1328,517963990832963606),(1329,8634112154473641828406),(1330,1035930179346415643),(1331,296761785104262134830914751935056557793395),(1333,544988887064903712),(1334,3481969),(1335,1085494517682479240),(1338,8634058125027579117706),(1340,1085496168627437740),(1347,1103481976277581939),(1353,14631010331),(1355,132505379938511),(1357,11409891470),(1359,8855473062467838156848),(1362,132506252443855),(1364,105563317993505),(1367,8302003220902328230038),(1371,105557143191584),(1372,1085496166010282144),(1373,123705863839768),(1379,1121530463741853896),(1380,136902151053472),(1384,132506252378321),(1385,15101173920),(1386,50029926785038),(1388,58830449360938),(1389,16712106153),(1390,30238314774542),(1391,1288077324331466777),(1392,100617461899411),(1395,9187564043226246914162),(1396,7453281838030795161739),(1398,2066283061724913516558),(1403,11437526309087952166950),(1407,136901480063090),(1410,1085496168627806416),(1411,14429577351),(1413,69520835506151446361014406),(1414,1288061931168702486),(1418,9664323599),(1419,1035951072483262497),(1423,1085494518957400233),(1425,123709756219537),(1426,53332220182560),(1431,950359589014364275),(1432,8892384600202501554342),(1434,136905573720217),(1437,15100780689),(1438,1013416031648391321),(1439,1035946125889749192),(1440,8486466158589753508040),(1442,132504037228577),(1445,15906644173),(1446,13208413754460270772294),(1451,127008761307271),(1455,50032745381907),(1459,4462635249165255837419295248351370),(1464,1085494516138827890),(1466,1288072926284955665),(1468,118211795427475),(1473,1008919579114192929),(1474,1085473625619013777),(1475,53330676514872),(1476,14429872275),(1478,1008926176184057889),(1479,481935193277063238),(1481,986402681496641678),(1482,1121514517198987417),(1483,1288061931168702478),(1488,47834259308566),(1489,83571004416057),(1490,106115489988665),(1492,96768433021074),(1498,75264524642109967228846280),(1500,594279228978066643760893263987),(1501,108203104088588605979287631),(1502,1499200),(1503,1053965470992777249),(1504,4132561606655254822952),(1505,136354475475033),(1506,1085497268072366281),(1509,132506252435616),(1512,9187523502032567820403),(1513,1085495067505336465),(1519,3431499767861029175324),(1521,1612416773058781282),(1529,127008761258150),(1531,517973337956999210),(1534,127008761233591),(1536,69521277926230652866912298),(1537,9150593986729276547159),(1542,66498779238556251163148428),(1547,1121523315976560841),(1548,113812004331655),(1550,66497856869814173953056908),(1555,9187564044875917443243),(1557,842273746773524627),(1558,123708951240861),(1562,123708950970525),(1563,1288079524898250777),(1564,8302030246898272804978),(1566,123708950945945),(1567,136903493353653),(1569,8597025012095827361942),(1571,123158188490785),(1572,1288072928499548177),(1576,1859771),(1578,616560940574830852306510250128),(1580,1085496168627699915),(1582,9187564044874642219212),(1583,9187523489386238115992),(1585,69521278376647797054750835),(1586,1085481873164476589),(1588,101716369670293),(1591,995415378779332723),(1592,121510196502728),(1595,596757829619333372897213603982),(1597,1040449725315375251),(1600,12987016787981905813536),(1601,75264635128894884081246356),(1604,106115422724241),(1605,136905372786865),(1607,11806461178467179749408),(1608,136904768463029),(1609,123709823656089),(1611,1837521980254511180),(1612,1288077326143430681),(1614,118211392749703),(1615,136355885195379),(1616,1049465169229775018),(1618,123709890822301),(1619,123709018407069),(1620,869298094323687600),(1621,1085496168560328873),(1623,132502560841870),(1624,132502762373262),(1625,113813011087499),(1626,8486322022508338987142),(1627,1035927981263011974),(1631,1121496924475826326),(1632,8634058125027579355278),(1636,6863013053118949515321),(1637,827016490425324027076103684110),(1638,132504104640691),(1641,1441253589946597408),(1642,127005405561001),(1644,106115557187752),(1647,1040448076048335047),(1648,113809252540550),(1649,968376186748067955),(1651,127008761372807),(1655,13577312604388260847633),(1656,118210788909194),(1657,123709756252305),(1666,1040455773166624934),(1668,837748700830187535),(1673,936862535705018507),(1676,127008760782983),(1677,1085496166949920910),(1678,1121528813870399654),(1680,1053963823470960778),(1681,1049465171377447046),(1682,1121520016569270456),(1684,1040434330541932691),(1686,100616522113121),(1687,1121502422637977753),(1688,927843788289327131),(1689,1080966175620202523),(1692,34760011924705551143452694),(1694,132506990534801),(1698,56826413423925238221193362),(1699,102815814008966),(1701,708163969013839111175342243872),(1702,11544100917),(1703,9150666051479267631272),(1704,75264524642109966758838415),(1707,8523413693231168536710),(1709,12416532649),(1710,127008760193063),(1714,119857237205085),(1725,118209782366343),(1726,136902151184556),(1727,1121530463137620135),(1731,1925234),(1732,56826413423925238221193367),(1733,1794162),(1734,1532018),(1736,102815478538382),(1737,7121285482899320234127),(1738,103916399698089),(1740,123159933321309),(1741,1013429776415981724),(1744,127008761053319),(1746,127558852501670),(1752,1121528814071316649),(1756,614091105900292546737584013479),(1759,132506252443860),(1760,70428415458710186940809350),(1764,1103505618394939548),(1765,127008761004201),(1766,136904701657257),(1770,4746653366473757432139193024839814),(1772,1747449987975569480),(1775,9150548930945954291766),(1776,118208708296839),(1781,927841588460568591),(1782,1117015867252736089),(1783,1117005966950203407),(1784,846825948315481241548315213846),(1786,1080981022584717456),(1788,128648968003659),(1793,1049465171444646094),(1794,12987016787981905428497),(1797,846820508149126327687409426454),(1799,128104917180558),(1800,15637749902),(1802,8634058125027780444298),(1804,1121520015226929305),(1812,123709823656093),(1818,74962293200719305290121384),(1819,13208337187767973437478),(1823,126457662332999),(1824,8523413690482456576143),(1825,8486470661089399062662),(1839,12322934004626561294353),(1842,127007485935751),(1847,132506251927705),(1850,981870491076845706),(1851,927838291402875024),(1852,8855486620552029077654),(1863,968375087236792473),(1865,842273747646120104),(1867,106115422945453),(1871,2250764014361141116938),(1874,1950106471165780006),(1878,1085473625686319257),(1885,136903225057464),(1890,127005942538418),(1893,127006546411689),(1894,986391134543888539),(1899,136901614297260),(1903,119857236893723),(1906,8265123242997524987979),(1907,14430126103),(1911,963872585039691799),(1913,8634058125023820988487),(1917,118207768879242),(1919,4543799557155107736773363735101585),(1920,842274297670189194),(1921,13577312602188029632529),(1923,106115489857681),(1924,8671005645374336647302),(1925,869297544030847121),(1930,70730204160208885702017159),(1933,9150666051479267491982),(1937,113811266027659),(1945,1085497267669303441),(1946,132503232192680),(1947,16174710961),(1949,123708950970513),(1950,123705796829329),(1951,1121528813467541680),(1959,12765664862997775466522),(1960,9150638968851158327395),(1963,123709286514833),(1966,869298094256513184),(1970,8486515702034012422344),(1971,123709823811791),(1987,1040455771018838151),(1991,123709823328401),(1994,103916399558813),(1995,3288653839),(1997,3408064),(2001,1121528813870096557),(2002,11342585991),(2007,102815948218510),(2008,136905573703833),(2012,8265136755452319170704),(2013,1080983767806246939),(2015,1080983769819512859),(2017,981902378725490711),(2020,119857237680263),(2026,85772108693537),(2032,136903493329049),(2033,132506654687401),(2036,1085496168627544240),(2040,16711655605),(2045,1080987069696835665),(2046,869298093987930257),(2048,1288149352677900302),(2053,12322933991431280402446),(2054,136904768413849),(2061,117657945514073),(2062,72846488427326089379152024),(2082,1085496168560468137),(2098,7896044216647773003834),(2110,842273747645841542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2456446 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e43dc87712001 0x8a41a68379012e 0x22c04180990136 0x17ec016871d1b0e) (w 0xa94491824b177a 0x154029822d00ae 0x329c0ff860e80f3 0x26c263822906f2)) (q (w 0x149405d8bfd0132 0x14c03c87570002 0x15402b802d003a 0x1fe11680c4803b) (w 0xbfc33d834d1d89 0x24bc4468009056e 0x26404d8bbd12a2 0x746c588ef00fe))) (q (q (w 0x1d5c02a802d054a 0x15a00ec05300f2 0x104a00ec01d0066 0x104a019ca23187e) (w 0xca02aca2314ba 0x15e0b8828306da 0x26c01180550011 0x58203cc053003a)) (q (w 0x1c4c27a825501fa 0xde459a8ae1025a 0x163c00488a900ff 0x248c011892f0cb6) (w 0x20c38e817100f2 0x44c02b809b0132 0x23bc00e8053005a 0x164c2c481da8117)))) (q (q (q (w 0x248c44e852312ea 0x24492807900fe 0x8c00088ef0116 0x264041871d02e2) (w 0xb408980570136 0x104a03cc01d00a6 0x288c5528ca718aa 0x26403c85010c1e)) (q (w 0xb40b8811300ae 0x15e029801d0002 0x1e647190651649 0x22dc47b816d0075) (w 0x1e408087d501e6 0x1354282807f040e 0x11042da85bb09a2 0x462e80550e76))) (q (q (w 0x1a7402880091a36 0x15c3ab801d005a 0x13dc5c9407980a6 0x7402b869d00f2) (w 0x1a74028870080f3 0x402045c05300ae 0x25e20781810bb6 0x223a05dceef0d95)) (q (w 0x1b2c3a78119172e 0x248c04b80bb0b4e 0x317403f8055040e 0x852028c0510002) (w 0x13dc07c86ef05ea 0x26404580510822 0x44c3ab80790106 0x7401680570d3a))))) (q (q (q (q (w 0xb434e805900a6 0x40a028c01d00ae 0x742118215057e 0x16629b80e480af) (w 0x2a5c377877b0429 0x2457f82ff00b2 0x361c57f805700b3 0x74028802d0046)) (q (w 0x754292405180a6 0x44c03ccd1d042a 0x8b400e802d0166 0x95a045c05300a2) (w 0x3b5c52381a3098e 0x2dc4016864f0166 0x14c028822d0116 0xb7c05e4051803a))) (q (q (w 0x2d45df408b806e 0x4045801500ba 0x23640168113003a 0x1e200ac01300a2) (w 0x44c00a822d0166 0x4c46c801d005a 0x17401c8058802b 0x8c6c38aff00ae)) (q (w 0x14446c8015005a 0x560098001003a 0x764c984fb09a1 0x266c268807319bd) (w 0x14662c84ce8073 0x15e2808a23138d 0x1a0423284fd1681 0x233a02ccbf712ce)))) (q (q (q (w 0x4c00088c70102 0x1040664073802a 0x1060398001002a 0x6648380191019) (w 0x107413d8a071c15 0x1b62039cdf10032 0x1e62be8e790a5e 0x22ea040c0151229)) (q (w 0x2c34461407580ea 0x22e38c899d1676 0x182204bc6a31109 0x1c8c42180d70f12) (w 0x2d42eb80d4816b 0x20404580970c2a 0x44438c899d11de 0x14c38e811300f2))) (q (q (w 0x22e0168041002a 0x260c5328b3b1105 0x10400a890b0eca 0x44c03c81110116) (w 0x250203cc02d00a6 0x44c2be8e7917a2 0x54016805319c6 0x380c36c408b80f2)) (q (w 0x28e459d8a3f1772 0x44409b80150082 0x14c38c899d0116 0x22ba03cc079005a) (w 0x2c8c44a8c9919e6 0x446d88f10906 0x2c8c6a5408b802a 0x68452640b5802a)))))) (q (q (q (q (q (w 0x18fc3218713069a 0x185405a841d0c52 0x208c37a8b3b00ea 0x1c7438c899d0e56) (w 0x185407a886280eb 0x21ec48682b70a62 0x223205ac72b1046 0x276400a80b51cbe)) (q (w 0x23bc03a86f50e56 0x1cac4ec89230116 0x1c7403c8719133a 0x197a03ac041005a) (w 0x902045cb3b1646 0x139c781900b0892 0x22c44182b70112 0x1d447c88e51216))) (q (q (w 0x29b437a80410002 0x1c644ce872b13b2 0x1d600a802d00f2 0xde465f895b0691) (w 0x248c0ae81111dde 0x2f600a85a70fea 0xd8456f85bf03e5 0xea062c00109d6)) (q (w 0x2cec01dcedf0faa 0x314066c0410002 0x2674491804100a6 0x31603a80790e32) (w 0x5040bd8b1506dd 0x1c644ce8667125e 0x5441d85a71006 0x21fc48f888481ab)))) (q (q (q (w 0x5406a80b51cbe 0x200c39589d90dea 0x2f4062865d0b4e 0x1e449180530002) (w 0x1e603a8015005a 0x23944bf80cd09fd 0x267403a807911f2 0x5400080530e32)) (q (w 0x1e66c5807592a2 0x2d639482d909dd 0xb6405a8a0d015d 0x1d40208d87002a) (w 0x410e40af80f2 0x136417240b5802a 0x2cec2368835090e 0x5446e88e111ce))) (q (q (w 0x169c401872b13b2 0x14c03c80cc817b 0x2bc49180b5017a 0x1d403c802d1b0e) (w 0x844a540b58082 0x540578923016a 0x1d40168d8700f2 0x1f52010c94512a2)) (q (w 0x1d602080011676 0xab43e38cc91089 0x54000805f1cee 0x840298bbd045a) (w 0x245458a900080bf 0x1cd403a805f1b16 0x169c384874f0f72 0x840298bbd002a))))) (q (q (q (q (w 0x362c59d805e80eb 0x8442a8fbf1a66 0x8603a80530082 0x17e30786f70c15) (w 0x8203ac1311341 0x3d5a03cc001017e 0x1fec59a8f8f0ac2 0x70c00080791e7a)) (q (w 0x4c01088d9005a 0x3aec569841280f3 0x2aa430783791bea 0x70c00a80011366) (w 0x4c01088d9005a 0x34b4283402180f2 0x1f544d54079811e 0x231c457837902da))) (q (q (w 0x39bc009800111b6 0x2dd415c40af8042 0x267413a823d0612 0x8c452688631232) (w 0x22ac0b683bf0e32 0x5400988c51192 0xd2205ac0210d32 0x2f610b8f970616)) (q (w 0x5446e8e3711c9 0x34c471b8a64818b 0x208c05e80c51356 0x248c00a872b10c6) (w 0x40345ca863f0faa 0x39bc00080b506f2 0xb402080af0042 0x17bc26a8608815f)))) (q (q (q (w 0x2cec32e88790bae 0x276438c899d11e2 0x2d600080150e56 0xb2c2898f3f1ec9) (w 0x22bc0b68b7510f2 0x236c0208021016a 0x5438c899d11e2 0x21e205ac02d0002)) (q (w 0x326435188af1676 0x267405a89230232 0x23c446d80410e32 0x400a80af112a) (w 0x30e432c885a816b 0x8400a86091eca 0x20ec0888940817b 0x14bc52e8ce310ee))) (q (q (w 0x2b4428689fd0bde 0x5459d80bd09aa 0x276438c899d0042 0x540d440bd8e56) (w 0x316020802d0042 0x6341658b4b1e65 0x540008bcb03fe 0x31401d802d0042)) (q (w 0x1cac4ec8719133a 0x2bc0008081017a 0xb40208053016a 0xec6c584a28077) (w 0xee0208021002a 0x8ea05dcd090175 0x1074415861509c2 0x227c2fb88a10bea))))))) (q (q (q (q (q (q (w 0x312435181770232 0x1a6405d888d0112 0x276438c899d0042 0x2ee491872b1046) (w 0x1ae420e87911661 0x2ec165808b0a26 0x20439588230e3a 0x844918719133a)) (q (w 0x5429e408b8dea 0x149c41d40bb9246 0xb2c02d8f32817b 0x20c04480bd195e) (w 0x20404580bb00c6 0x26742d387f5002a 0x5601089230e32 0x267400a8d8b085d))) (q (q (w 0x104057802d0e32 0x5601d8923016a 0x44c29284250429 0x14c4e680b3045a) (w 0x5401680210c9e 0x85438688d88077 0x2b4457380130ef6 0xec01680210e0a)) (q (w 0x4ca009c0150082 0x4c5a281c302c6 0x29aa000c0210002 0x2434442801389ca) (w 0x107450340159292 0x6600c8df11c16 0x225c44d8a2b113d 0x169c3fa85728043)))) (q (q (q (w 0x252c71f8860805b 0xe54000403b928a 0x14e38f80008083 0x320425c81690b95) (w 0x245456c8b4d11b2 0x2674384880f0c2a 0xbbc39588230e32 0x1cda02dc951128a)) (q (w 0xaac1518099055a 0x97a031c673042e 0x6f436580cf0096 0xab413a82a10106) (w 0x2d3435f82170036 0x20dc30a86410ce6 0x208c38c899d0e12 0x16c4a280410e56))) (q (q (w 0x1224481401b92a2 0x20639080008097 0x2045c2f30001 0xf2c00040af85f2) (w 0x2d61e880008167 0x205dc26d0001 0x62c00040bd8766 0x3360c48000818b)) (q (w 0x2067c1870001 0x60c00040d5875e 0x36e1da800081af 0x2072c3cf0001) (w 0xedc00040f382fe 0x3e66c6800081eb 0x207ec3ad0001 0x9ac000410184c6))))) (q (q (q (q (w 0x41e1e680008207 0x2086c3b10001 0xeac000411385f6 0x46e1e98000822b) (w 0x97a08eca590001 0x364400041298082 0x4c66c48000825f 0x2099cc2b0001)) (q (w 0x364c00041419b4a 0x5166ca80008287 0x20a4ce970001 0x34bc00041519d26) (w 0x576020878e82a7 0x20b1c0411d3d 0x3144000416599b2 0x5b6766800082d3))) (q (q (w 0x20b8c041078d 0x27bc00041779f5e 0x5fe785800082f7 0x20c0ca190001) (w 0x27ec00041839e02 0x6267ca8000830f 0x20c5cc890001 0xcec000418d92ca)) (q (w 0x65632580008323 0x20cdca570001 0x2954000419d970a 0x69662180008343) (w 0x20d4c4610001 0x120400041ad9832 0x70669480008373 0x2054c0a90001)))) (q (q (q (w 0x351c00041cd946e 0x7563bf800083a7 0x20edcab90001 0x67c00041e5a0fa) (w 0x79e7848000833f 0x2b20f4c04107dd 0x69c00040ad8082 0x66a28000834f)) (q (w 0x852006c0410019 0x218c0f040419536 0x1a1413a82770cd2 0x1b1a0f0c709106e) (w 0x47c06880d314c6 0x34e0f0812881a3 0x47e1bb82210319 0x244a0f0c95b0319))) (q (q (w 0x284c2c68943140a 0x250a0f5c9230e66 0x3c44d941ef9ea2 0x27478a876a83e7) (w 0x2c1c6f082a88407 0x19cc4de88d08417 0x257c4e78bc28433 0x251210dc957069a)) (q (w 0xb1c4a8821d8e6e 0x255c10d8401055a 0x24ec0808709106e 0x87e33989448437) (w 0x223404c82a9042e 0xab405342238996 0x255c4a882230453 0x3f410d894b1206)))))) (q (q (q (q (q (w 0x24ec39588230e12 0x3941ff421b80a6 0x29d414d80991366 0x257c1f3834d082a) (w 0x72c4ab88c30b1a 0x1fd410d81c3010e 0x24ec08180810b4e 0x28c4a2421b80a6)) (q (w 0x30042cb849917be 0x24541fb8c8105de 0x1ef4384880f12a2 0x1812111c9570e56) (w 0x88a0f6c1ed03e2 0xb202dc95700b6 0x7ac2c685231f86 0x16c016c037010e))) (q (q (w 0x169c3fa894b12ae 0x24ba0f5c0531276 0x16c4a541e983d2 0x96410d81ea80b7) (w 0x18c4a241eb8102 0x252c49d895100c7 0x1cac411895700a6 0x2a7a0f8c709106e)) (q (w 0x7b42028f07055a 0x203c00d88c301ca 0x24ec01689570e12 0x14c2d387f51296) (w 0x26d2016c1f112ae 0x86427182170a6a 0xee407a82dd122a 0x1f04384804b12a2)))) (q (q (q (w 0x255c41187190f52 0x14c4a5872b1206 0x7c4016890303ae 0x3e404081eb1276) (w 0x18545178a74805b 0x26740de89450106 0x6a439588230e32 0x7c606d802c83d7)) (q (w 0x14c4a581eb12a1 0x255c01681670102 0x49c53041eb81f2 0x86e46c8087171a) (w 0x208c16380630195 0x1c243958405106e 0x14c461894b01ca 0x16340e581c30436))) (q (q (w 0x7ac07c8957010e 0xf2031c08103e2 0x101415682c7043a 0x6c46180e503da) (w 0x255c3848837101e 0x14c0f881671296 0x6e040802d00c6 0x4a413a82770cfd)) (q (w 0x6f4091804701a2 0x236402d89030eca 0x267442180530036 0x20438c87230f82) (w 0x3e4031802d02ce 0x241c4f6892a8037 0x163471f86f0805b 0x21c0298815010e))))) (q (q (q (q (w 0x204031801b11b2 0x3d3c7e1401b9276 0x248c2d387651006 0x148c3e2892a807b) (w 0x80c20a82ad1742 0x162c0828a750016 0xf7c3b18083008a 0x1c644ce8709024e)) (q (w 0x25b464b85e4808f 0x49446a82ed0e8e 0x6f40248fc30242 0x248c01e81bb0f92) (w 0x1c244078719133a 0x245bc8818807b 0x44464e80499152 0x1c644ce86cb138a))) (q (q (w 0xbb42d28e0480b7 0x252c30a862315b2 0x32dc12c8709101e 0x16c0418a75086e) (w 0x109c02981a90962 0x2364497817902ea 0x12202dc951128a 0x44446c8c9d022e)) (q (w 0x6a4213805b0376 0x2362024c719133a 0x124491803d008e 0x20402981a90962) (w 0x2b201ec0f90036 0x134180804796be 0x252c48a83690c2a 0x14c4a8892f128a)))) (q (q (q (w 0x169c3f18719133a 0x3e446c872b0f7a 0x10201ec081007a 0x2ec04c81e702fa) (w 0x945c140498832 0x1fcc62389b30092 0x3c40eb8b17171a 0x23640e1801b0102)) (q (w 0x237c0cc4049807a 0x29d410180350052 0x2e0c0d48099020a 0x2e343f989b3004a) (w 0x3c40eb8049162e 0xf40e1803711b2 0x6e49d801b0102 0x230a012c2af10c5))) (q (q (w 0x166c2cb892f089e 0x3944ab8d650dca 0xb244a58155144a 0xf656a8170806b) (w 0x8d433180830626 0x29e471a863f1c22 0x211c64782ad04fa 0x1c643e0890306ae)) (q (w 0x754497870910a6 0xd60ea803512ae 0x1260ea8ca114f1 0x20402980350035) (w 0x289201ac0f911b2 0xb246d88d7d02ca 0x2f046d88d4c80b7 0x2e1c4228281055a)))))))) (q (q (q (q (q (q (q (w 0xa0401240638d32 0x2b6423580630c9a 0x208c37a869917ee 0x185439188430e56) (w 0x1c643e089791296 0x21141a78162804b 0x96402482ad10c6 0x18544bc8085004a)) (q (w 0x7544a2894b111a 0x24bc0b987190f82 0xd402d80811206 0x236400d81d500a6) (w 0x26ca012c93b01f2 0x5cc01281c303b6 0x11a012c0530036 0x25144a583690c2a))) (q (q (w 0x2674113872b0f7a 0x18e18080358e32 0x3e438c899d122a 0x9404088d9125e) (w 0x28ac07c408580a6 0x2e0c2d381270fea 0x23640ed8b17171a 0x9404281c3010e)) (q (w 0x6e040801b00a6 0x6c49d81ad0985 0x35ec16e854a804b 0x27b430a86410272) (w 0x208c483892d124e 0x254439188430e56 0x4e42c0408592fa 0x241412981b08197)))) (q (q (q (w 0x2d7c06940d191e2 0x34423680a3009a 0x18545a684150196 0x1f8c38c899d0062) (w 0x1cac3de88230b4e 0x28e4be800b12a2 0x3204271858d003d 0x28c48587f708da)) (q (w 0x169c3f1880f05de 0x11a00fc70912a2 0x244c0f7846d009a 0x1f8c38c899d003e) (w 0x254439587bd0b4e 0x252c042897d0016 0x2e0c46585c8803f 0x7c0438077162e))) (q (q (w 0x1cac411803112a2 0x5600a891c803f 0x241c43f8013122d 0x23c43df89048027) (w 0x37642908752808f 0x2d7c3a387390f9e 0x11b44fa82270bd6 0x267400a8013008e)) (q (w 0x4e384880f0e32 0x35ec10582c502a1 0x4c001c1b90006 0xc404780790016) (w 0x7c4ab80791366 0x14c00d80310102 0x10843f04013804a 0x2d7c11380ad011a))))) (q (q (q (q (w 0x3b944848237010e 0x2494499893914a6 0x26743de80131262 0x14c01287190e56) (w 0x252a009c0f90102 0x188c1eb401580a6 0x44443086cb082a 0xdb40c68345042e)) (q (w 0x2640bb821502a2 0x5c200fc11f0142 0x78c342862b061e 0x13cc677853110c6) (w 0x20dc481888d056e 0x185439588230e12 0x324200fc031003e 0x40c35680f51b82))) (q (q (w 0x5dc10a810502a2 0x96011811f0132 0x14c4a8801f125d 0x5da00fc945002a) (w 0x944d940478132 0xa9a026c031006e 0xb2c04c8d3d01de 0x104427b86ee80f3)) (q (w 0xcc27b8d12810b 0x47c658821506da 0x23e0e980338136 0x47c080829f13d5) (w 0x1445f184d08143 0x8c047800880a3 0x1540428214811f 0x21608f808f05ea)))) (q (q (q (w 0x7a028c61500a1 0x3c8c0044085810a 0x71403f8101057e 0x135454b872f00ce) (w 0x19e03c8023023e 0x44408c8cbf1135 0x20c04d86cb03ca 0x8c48b806700a2)) (q (w 0x1cac4118709101e 0x2cd4291834080cf 0x1fe592901b1246 0x85c14e81471fd1) (w 0x4440b3834b01ea 0x1c644ce86cb037a 0x96404d81e50106 0x1fc26a805900a2))) (q (q (w 0x8c029861500ce 0x2143958823003e 0x14c0268015128a 0x24ec040801b0026) (w 0x4040cf81d2802b 0x2e3c2108034803f 0x252c497891509c6 0x540408951128a)) (q (w 0x21bc257402380a6 0x854285868f00f6 0x123400482f500aa 0x30443f82cb0336) (w 0x136001811f120e 0x11b430a84730159 0x2d7c02ac94500a3 0x89c4a5805988da)))))) (q (q (q (q (q (w 0x1c644ce804d122a 0x1cac3de85a70fc6 0x1f0c1cc404d80a6 0x24f448e8a2b0786) (w 0x89c4fa8059044e 0x1ef4026892f122a 0x203c3f187f51006 0x1c242d3872b133a)) (q (w 0x20401180530e32 0x4e00a801b0026 0x1074291846d0e0d 0x1dc58b8b8d1706) (w 0x89c0284023810e 0x1d3c3f187bd009b 0x24242d38b5f0e56 0x24c449289331dca))) (q (q (w 0x14c00a80230026 0x3e400d80310102 0x562e28a008027 0x23ea00dc1fb0341) (w 0xf0419a402381ce 0x93a02cc289186e 0x169c3a781bf15aa 0x3d9c63884ce80cf)) (q (w 0x236203bc5330326 0x230c0b78765029e 0xf7c46c407b985a 0x248c082808300ff) (w 0x87a042c5a70e9e 0x211a047c72b1046 0x23c16b82170126 0x1cac4118cc1082a)))) (q (q (q (w 0x23e4a588d912ae 0x6fc56a806b08a5 0x1ec46c808f0106 0x254449785a70e9e) (w 0x20c56a406b8026 0x40c035808480f7 0x37c2035c08100a6 0x2cf2042c9231132)) (q (w 0x24e50d808f8166 0x24c4ab80a705ad 0xab420a8437010a 0x1ac04e82031982) (w 0x169c39587f51046 0x40c009808100a6 0x31c14d812a80d7 0x4c029806b0a02))) (q (q (w 0x169c3a7806280d7 0x24bc035891511b2 0x22aa031c08100a6 0x383c71a406b88a6) (w 0x187c278409d94f2 0xd341dc80af0652 0x218c10a8efb01f6 0xab416289a307ea)) (q (w 0x1c243dc81030202 0x269465483028147 0x2b6081820a814f 0x1aa005c00b0069) (w 0x169c3a781bf00ce 0x356c20381f500cf 0x4c00dc0c30036 0x22035ccb70106))))) (q (q (q (q (w 0x6a465b806b0286 0x32d2035c1a900e2 0x2262038c2a70582 0x2ee42be8215011e) (w 0x50c15d82c1058e 0x20c0df81110036 0x1c62d3874f00e2 0x160449188990031)) (q (w 0xa9c013802b0126 0x24c44c40198556 0x20c58381bf0036 0x255c03580710032) (w 0x169c3fa874f00c6 0x66040801300a6 0x86410b82290545 0x3d416e89511206))) (q (q (w 0x255c4a5804b0772 0x1c643d487090f72 0x14c031872b1046 0xb2402440198032) (w 0x9e42389028037 0x6c02482ad11b2 0x14c03189570032 0x1d3c03f89228033)) (q (w 0x6407c402b8b4e 0x12e07483a88033 0x2cec2878fc91c85 0x1ae06d801880c7) (w 0xbe0d4802f196d 0x20c2d3874f0379 0x640b38053005e 0x15f2038c08100d6)))) (q (q (q (w 0x2644013407f9772 0x20c0318def029e 0x6f4491811108a6 0x4c40088d90eca) (w 0x1d3c035801902ce 0x1c402985a71006 0x91c15140198102 0x6407c4027849a)) (q (w 0x18e77985748033 0x3cec1228c351185 0x1ae00980190386 0x24bc02781b51401) (w 0x13540438037122a 0x204305860f0b7e 0x1f8c00c81c30026 0x66029806b0b4e))) (q (q (w 0x3e2027c0cf021d 0x24c7ea40198032 0x1c616382a680d7 0x4040e68ac90429) (w 0xa245078764811f 0x23c0fa892f11b2 0xaa049c0190026 0x6c0a540c38106)) (q (w 0xff44ad80f48197 0x20c15382ab07f6 0x32c0fa81fb00ce 0x14c04080930036) (w 0xa8200dc0130032 0x1b2c0418deb0bbe 0x3e2049c7190f52 0xa240ab401b8036))))))) (q (q (q (q (q (q (w 0x1d94119811108a6 0x6c0b3801311b2 0x20c031401b8032 0x2364291802b024e) (w 0x6a42d387f5125e 0x2d9c0ff40639246 0x18240e986790a06 0x159445a84110aba)) (q (w 0x2b1c40c85f90dd6 0x3f403184270296 0x14c0d48101021a 0x4c00c80810036) (w 0x109c088814c8197 0xbc041802b0d96 0x20402980190196 0x318c2ae8ac68197))) (q (q (w 0x1c0a067c7a113fa 0x1824207885b08b2 0x2512067c0cf1eca 0x34649789151456) (w 0x169c3fa88d9024e 0x6406580cf1246 0xba065c0810026 0x36c02586090bc2)) (q (w 0x18c2138ac70bf2 0x18c067823280c7 0x4c02980cb02ce 0x19e2031c0810032) (w 0x74c08680fb00ee 0x582065c29b042a 0x85406f80f5063a 0x15f42ad85451712)))) (q (q (q (w 0x32c01780830616 0x15f2017c0530026 0x2e401785b31cea 0x1e540c28ca7007e) (w 0x6c21386090c1e 0x5cc0d481d50102 0x6400985010ef6 0x1e1c245402f80c6)) (q (w 0x288c5528dd51682 0x6a4065c0810a02 0xbc03180130032 0x2b4585402f80a6) (w 0x1c2c56d86af1942 0x2cfc3ee85130aba 0x82056ca231eca 0x8540b586eb0712))) (q (q (w 0x33e16286af0532 0x1abc10a8fe118bd 0x1260ea8049058a 0x85c01083550fe1) (w 0x36c410a82a91fc2 0x12412c8023019e 0x1fd40ea801315a2 0x14c38c87a90b4e)) (q (w 0x1ebc5dd80968043 0x216c16589150c7e 0x20b401086090172 0x1cac41185a70e9e) (w 0x20c00d8f9b11b2 0x14c0158233036e 0x20403180ad1246 0x3e401780130032))))) (q (q (q (q (w 0x860e1814a8037 0x840ea805b110d 0x4c00c801b00a6 0x37e47a7401981f2) (w 0x8840f283428037 0xd341568215023a 0x46c4818a4d10c6 0x6b401883b9016a)) (q (w 0x1dc07f80ec805f 0x109c110829f0726 0xc44fb8181026e 0x40c0098c3d01f2) (w 0x12600c81ad03a6 0xa7c0df81110265 0x74c02481050106 0x1d3c0408103021a))) (q (q (w 0x640d680530b4e 0xab45d183f48093 0x3d40f28903023a 0xbc61e804912ae) (w 0x1f040d680310026 0x3b2017c0190e32 0x60403b822118d2 0x41470a811113ee)) (q (w 0x2b540b780830eca 0x40c08681d3125e 0x14c0d680130202 0x6401788c30102) (w 0xd9474788a8805f 0xee44818a4d069a 0x2aba024c03101ea 0xcfc0208ae908fe)))) (q (q (q (w 0x79435a811d0136 0x4c024808b0226 0x16e4ab8019035a 0xab41a28109054d) (w 0x29344318063869a 0xc407a83b91206 0x259a03bc5a70e9e 0x252c4a2836302ba)) (q (w 0xfd41398465061e 0xab4020873b10c6 0x240c021811d0136 0x16c03b808b03ca) (w 0x1c643e0802f12ae 0x6407c81ad0062 0x254082402f80a6 0x6b408181d30142))) (q (q (w 0x68a021c01901f2 0x15f42bc833d098e 0xea430487130dd6 0x2b1c2fc86611032) (w 0x47c07c8095084e 0x366c00b8a6680b7 0x60c0ff800906da 0x20c0df8111197e)) (q (w 0x169c3a781ad020a 0x10c07a818901f2 0x204009805b004a 0xc4017811f00a6) (w 0x17b408e40178032 0x47c01880f5002e 0x4c02d80250086 0x6401780530102)))))) (q (q (q (q (q (w 0x1ad419c895a802f 0xbc02180170226 0x20400c80f900a6 0x5c14785d2802f) (w 0x31a00bc0190026 0x79400989f7053e 0x9600c81ad0206 0x414691829b0d71)) (q (w 0x640d68103004a 0x9600985010dc2 0x19141f98b051549 0x140400c8081004a) (w 0xbd408240258026 0x40c0e980a1042a 0x6408f81ad0202 0x329c0f287da805f))) (q (q (w 0xc421380330c1e 0xbc03c8501035a 0x6407c801300ae 0x32c009402f80a6) (w 0x346c3e8403381f2 0x9401780330136 0x6400980170a02 0xdc005401780a6)) (q (w 0x252a005c053125e 0x2c0e980c900aa 0x1d3c3f187bd044e 0x24bc48a85a70e56) (w 0xdc0408053002e 0xda42d6400b81f2 0x21c06885230366 0x24542d388030fea)))) (q (q (q (w 0x139c1704025925e 0xd407c402f8112 0x4441cf803380a6 0x1d3c526834d0306) (w 0x1cac3de80230b4e 0x14c00c80f90062 0xd3408884848087 0xf202ac3430696)) (q (w 0x9f415a8033011a 0x1cac3de80310046 0xce029801901f2 0x1cc48e80511235) (w 0xfd41a681830222 0x3240218ae10066 0x1c643e087f50fc6 0xc439587bd0046))) (q (q (w 0x3e42d3874f044e 0xce18380530032 0xcc01ec22b0011 0x40402a8221042a) (w 0x1c6448a892f0206 0xc439587bd0046 0x96400580f9004a 0x6400b89510102)) (q (w 0x3e94446402580a6 0xbc012815103ca 0x404081800b122a 0x644a88053002e) (w 0x4d44a0400b8102 0xd341b288a900ea 0x8ac19f8940804b 0x9442282ad0546))))) (q (q (q (q (w 0x255c01b80490226 0x9601880f91206 0x624153807b1185 0x1544318221055a) (w 0x5141a140338772 0x2d408d82150442 0x3d401981c91186 0xce01889030e32)) (q (w 0x54201dc03b1245 0x792021c2c3057a 0x10c0cd82a30456 0x2444017888d0087) (w 0x94016803305ba 0x1cac39188231086 0x5c040800b01f2 0x2e00c895100a6))) (q (q (w 0x21c48e804d1235 0x1fd43de80d1125e 0x444040874f0fc6 0xd1448a85a70e56) (w 0x32407c836d05ea 0x40400f821502a2 0x9600c811f00a6 0xd34387832510cd)) (q (w 0xee438c8a4d00aa 0x860108012805f 0xbe07c802f01e9 0xd3419c85351089) (w 0x240c010802f03c2 0xc4005802501f2 0x36e2005c0170032 0x1c62012c1010442)))) (q (q (q (w 0x8dc48e402f80aa 0x1a0409e893d1252 0x244417084d50d6e 0x274001808312ae) (w 0xb740458f3703ca 0x2040118025005e 0x221c12c81010206 0x210c39587bd0062)) (q (w 0x4c00580f90e46 0xe02980170032 0x11b41138b5f00a1 0x23e447d88f111ea) (w 0x1ef42d387e30e9e 0xab40ee40238e56 0xea012c3b910c6 0x85c115833f1282))) (q (q (w 0x9407a8113032a 0xc32280810046 0xc44438053002e 0x64009800b01f2) (w 0xca43758ad08007 0xd1414c80d90d6e 0x43407e836d031a 0x40400f821501de)) (q (w 0x7e00c811f0026 0x1f04431806307e1 0x169c38c80230e9e 0x14c00b80f50772) (w 0x20407c8031110e 0xc00f80190026 0x349420940178016 0x2414b868f0d52))))))))) (q (q (q (q (q (q (q (q (w 0xce479f82a70e26 0x3cdc0a881150456 0x5c0458113032a 0x2c001811f003e) (w 0x1d92001c0190026 0x169c3a781bd0022 0x461568cd28017 0x4ba00bc0db0005)) (q (w 0x209a012c34b06ea 0x240308cb3082a 0x255c00c81ad12a2 0x44153402f842e) (w 0x6f40888083068a 0x5c00181670eca 0x1c643e085a70e9e 0x4600c80311206))) (q (q (w 0x3cc06b803d0049 0x240c00881c91186 0x169c3a780030062 0xbc35a40258032) (w 0x1cac41180170006 0xbe00c80250226 0x1d3c0de80830555 0x2452019c22b0b4e)) (q (w 0x3144a0802d006a 0x2c088803303ca 0x208c00b81670eca 0xbc00181130e56) (w 0x2e00c8053004a 0xb448883691e9d 0x2c01b8087009e 0x210c01282dd005e)))) (q (q (q (w 0x1cac39188031046 0x6401880130b4e 0x3e4029800302ce 0xd343a180228017) (w 0x20c1a280c7054e 0xc43b281bd0222 0x1c643e085a70e9e 0xc0b3808101f2)) (q (w 0x5c018800b110e 0x8e009801900a6 0x22c0898f371751 0x6400b800b0046) (w 0x84008400b8006 0xa008c0f90016 0x852008c011017a 0x20c1a28cb106da))) (q (q (w 0x1d3c3b281bd0222 0x2f408f81670b4e 0x2c0088887003e 0x6401880130006) (w 0x2141bd84008007 0x10541128299042a 0x63c0808cc11e36 0x27cc200400b8a4a)) (q (w 0x2e005829f0536 0x300c509852300c9 0x169c3fa892307ce 0x330414f863c8023) (w 0x14940c78011082a 0x46001808100a6 0x89416080c30551 0x2c08080b3042a))))) (q (q (q (q (w 0x14940c785a70fea 0x2e001808100a6 0x230c46c8a43125d 0x2146ae83348027) (w 0x236461e88990cee 0x1d3c3fa87a90026 0x63c49185a70e32 0x20402985250006)) (q (w 0x27ca005c0110016 0x3f420184050532 0x2c02e80138386 0x14c29280030022) (w 0x262c0e9400b81f2 0x4602985250006 0x7b40c580a91eb9 0x273c2568ffa802f))) (q (q (w 0x5c6b289850c06 0x40449d80fd0102 0x4400585a713aa 0xa645d28334802f) (w 0x1b2c0418f1b042e 0x23640e887190f52 0x149400b80fd0102 0xc009800300a6)) (q (w 0x255a009c0530a4a 0x1c643e08017991e 0x245200fc8d90033 0xc78d8083097a) (w 0xc1c0f440218102 0x10540108225042a 0x1a7c2cb87771326 0x169c3f185250006)))) (q (q (q (w 0x8642383570102 0x248c00f895712a2 0x240c49d800f11b2 0x4c029800b0202) (w 0x1f0400b8902801f 0x89c3a240178e32 0xf14180892f041a 0x223459d88c3122a)) (q (w 0xd5c423853104fa 0x240c1cb85a70e9e 0x5c4ab87190f82 0x3c4a8808111b2) (w 0x4c00880c90016 0x255c10b8af6801f 0x21c46c8d571206 0x14009800f006e))) (q (q (w 0x149438c87a90022 0x3e4029800b0006 0x2e1ab8a4c800b 0x640c481c91185) (w 0x372c46c81651206 0x1407a81690772 0x56c554400f8006 0x4e2c689948023)) (q (w 0x7420a82fd0109 0xb1c009893b167a 0x2418180a70136 0x262c00781150102) (w 0x14940c7892312ae 0x24ea00bc00300a6 0xe44009840503f6 0x85402381490576)))))) (q (q (q (q (q (w 0x63c4918017015e 0x3b2c029852512ae 0x3c00281150006 0x180c0f68d988027) (w 0x236200bc93b1ff6 0x7d446181d900b2 0xc541638403002e 0x27543a78303014e)) (q (w 0x6638c87a90b4e 0x10140fd8ffd002d 0x8540a482bb0722 0x169c4ea8019015e) (w 0x3c08a80810026 0x14c2928665042e 0x4e00280031d96 0x101420182bb0c59))) (q (q (w 0x3b2c08a80130386 0x4e002800f0006 0x248c093820f066d 0x85c46c8525031e) (w 0xb740018dcb0cca 0x14c2928005001e 0x236401089568033 0x218c1fa87790c62)) (q (w 0x7648187190f82 0x255c7fd89bd09b5 0xab4153819b0106 0x169c3f18903003a) (w 0x199410b87190f52 0x57a00ec5250006 0xcdc33b811103f2 0x3b9a00fc8d90662)))) (q (q (q (w 0x7c3e380931772 0xc0c1098319003a 0x1c643d482dd0012 0x19941c582171316) (w 0x765c485250006 0x248c00fc65311b1 0xc3328217003a 0x1494009800f05ba)) (q (w 0x1c643d480050102 0x12ca00ec0530032 0x335418182ab0586 0x6400e8211044a) (w 0x66002800f0006 0x1ea433282170ca5 0xc02985250e32 0x2364043800f05ba))) (q (q (w 0x38c008401d8032 0x9c18182c301ba 0x741088cd51ab6 0xc00980190386) (w 0x1607c8005001e 0x30341528c6f13fd 0x407427b8a9700fa 0x40c080800302e6)) (q (w 0x2202007c0ef0102 0x144c0ce893b1b32 0x129c0d7401189aa 0x4e10085151f72) (w 0x1ea42b883351bbd 0x248c2d387190fea 0x159c678851b147a 0x18cc0098ad10c0e))))) (q (q (q (q (w 0x4425982a9042e 0x1adc6d081d3001e 0xc8418f808101de 0x3ab46668651069a) (w 0x8540b28a790802 0xc82281db0592 0x14940818101000a 0xa7c660400f8176)) (q (w 0x4605d84351a0a 0x2ec15486331981 0x4c14f8e408027 0x40405d8a790d6e) (w 0x44446f88988033 0x8146cc892f1a72 0x127460e8dbf1246 0x119424584a10822))) (q (q (w 0x50420a86af099e 0x6414d82991982 0x3f45e28011007e 0x3c081808101de) (w 0x40431c821502e6 0x2ec2928b5703a6 0x32aa00ec003000a 0x2c4814021858a)) (q (w 0xca464f807c8017 0x39bc652838d183a 0x2362011c0ff1676 0x2de43fc400b8016) (w 0x28c454888d0d6e 0x24bc49d800d0182 0xc67381d3122a 0x65c1ab80bb0a4a)))) (q (q (q (w 0x3bc5e280231206 0x8410a810301fa 0x20467381d30202 0x7400180050a4a) (w 0x23644ab80bb001e 0x169c4018278801b 0x74040800d1b32 0x5bc49740218176)) (q (w 0x3ccc46184d5014a 0x74c07780a30d6e 0x204006890319ce 0x7400180050a4a) (w 0x3601080bb001e 0x1ea43f88f970055 0x23641ab8719108e 0x3449189571206))) (q (q (w 0x2fa006c10d001e 0x3e0e181db110e 0x3600280bb001a 0x5944ab83b90015) (w 0x1407a80031fc6 0x3194209400b801a 0x12cc2b38a6f152e 0x7ec5278ffd0bc6)) (q (w 0x854350838f02b2 0x100404080eb01ba 0x29c0b28ccd054e 0x147f181db0592) (w 0x76029800d0006 0xab419882170545 0xd5c38c88470f52 0xb7448188d912ae))))))) (q (q (q (q (q (q (w 0x2e006800b003a 0x233a006c3571061 0xa9a00ec9230f7e 0xccc041879f00d2) (w 0x2364093835715da 0x3c00540219206 0x1607c800500a6 0x54467400b81b6)) (q (w 0x1d9409388b31156 0x272c601400f9246 0x1dcc3ba873f144e 0x231a00ac7c9024e) (w 0x5446b88cd003a 0x236200ac9231b32 0x7638c890302d6 0x59c001818f0465))) (q (q (w 0x8e0298525000a 0x5c302837b08b5 0x286c6f5814f1276 0x4442d389d5058e) (w 0x240c1ea88ea802f 0x5c0bd88d91186 0xaac1538dcb055a 0x6f4491808319ce)) (q (w 0x59c00187651002 0x204292800b000a 0x1f042d388030e9e 0x5e02980230e32) (w 0x399406680c50011 0x20c446c40238006 0x9e512834d004b 0x255c01284671205)))) (q (q (q (w 0x35401380259246 0x85c0418c7b1246 0xc15182a71752 0x9e002800b002e) (w 0xae1558c7709a1 0x942af832d11b1 0x248c4ab80211206 0x54280802b0106)) (q (w 0xab416486cf02f6 0x59c7328023004e 0xc0058017000a 0x2f4a00ac0530a4a) (w 0x15f2010c1db0162 0x8e5d480e901c2 0x18cc44c8ded1079 0x840fb81fd069a))) (q (q (w 0x3f8c0ed8165144a 0x8615389570546 0x248c010800d1205 0x255c25988d90046) (w 0xa9c5d482170106 0x2c00280030546 0x540298525002e 0x240c4238956801b)) (q (w 0x3415682c911b2 0x3cec446400d802e 0x230c0e5893b038e 0xc73281c302f6) (w 0x56002800d0016 0x5e001898b02f5 0x2b7443f808300e1 0x245409381c70036))))) (q (q (q (q (w 0x200c46c808702ce 0xb1c03540218b4e 0x72c49d802102da 0x149400580171186) (w 0x14029800d002a 0x262c0bd885e802b 0xc0298525002a 0x76a00ac00d000a)) (q (w 0x3cc5d4401780a6 0x221c5a28c470596 0x340e18015002e 0x1607c800b000a) (w 0x8b46a789f30bd1 0x2e001800502d2 0x37c46df813b1241 0x1fb44b78411093a))) (q (q (w 0x133c3dc87bb0916 0xab414d86af07ea 0x2040778b450032 0x355c096834d08de) (w 0x2476289f70222 0x18fc0d284150052 0x2c7c31b8bfd02a2 0x2ec08081030a4a)) (q (w 0x2c1168bbd0062 0x1b4a006c003000a 0x3b145a28111069a 0x20c15682cb1422) (w 0x3452482a3032a 0x2c1168bbd0062 0x1607c8003000a 0x317a005c37d0801)))) (q (q (q (w 0x2c0098713070e 0x4046e6821501fa 0x149400180050102 0x1bac29f400d8176) (w 0x4e057832901da 0x44444c838701f6 0x4400680830d96 0x373410a80fd0102)) (q (w 0x40400180bb0a4a 0xc9c387400d800a 0x373410a85810026 0x20408080bb0a4a) (w 0xdcc001800501fa 0x1b2008c003000a 0xac455b401585c6 0x1d14415820d0412))) (q (q (w 0x3eec48a808d0e8e 0x11419a8353002a 0x1d9436587a9106e 0x240c38c870911b2) (w 0x19542098703027e 0xc1c37a86250c6a 0x3f400580810192 0x1bac06c8111001a)) (q (w 0x2ec2928dcd042a 0xdcc00281010006 0x2bc00880d90652 0x14946e6821501fa) (w 0x2ec00281010006 0x3a9446c4011842e 0x18cc62f40158e32 0xe1c00a892319e2)))))) (q (q (q (q (q (w 0x40c10b8011069a 0x373410a80fd0016 0x40400180bb0a4a 0x332c44b400b800a) (w 0x1f8c46c89c5049e 0x169c49d86cb0e9e 0x460338b3b0176 0x85438783270156)) (q (w 0x40405d85251b9a 0x20c00180050102 0x5477d8010802b 0x5604180810206) (w 0x27c00a83870021 0xaa46ab84150106 0x204006800b0c7a 0x2ec29281d30206))) (q (q (w 0x2e0808003000a 0x54c20982e30f8d 0x4c194813f0dd6 0x122a006c0ff015e) (w 0x3b42678c6f01ee 0xe1c3e3813f016e 0x2bc07f800d06fa 0x3a006c0fd0102)) (q (w 0x1822007c0811526 0x1a9c26a84cf1a42 0x3c4a88709106e 0x2bc0818081001a) (w 0x4046e6821503a6 0x18dc31f8bf3055a 0xa9405d85250532 0xc005829b000a)))) (q (q (q (w 0x20dc35f8950801b 0x3e15687091276 0x2cec6528e2905b5 0x21cc61b887e8023) (w 0x2aea009c2c703b2 0x21ac00987c7003a 0x1a9c26a89150c1e 0x1c2446c874f106e)) (q (w 0x254400882ad0b4e 0x18fc0068081001e 0x2c14c863717e6 0x2ec2928dcd042a) (w 0x2e0808003000a 0x236409382911741 0x18f40408923082a 0x1494001822f19ce))) (q (q (w 0x1bac641400d8176 0x3fc05a81ab1dfe 0x305c62387f31366 0x2bc001800500ba) (w 0x73c49d400f8386 0x70c047890303ae 0x36c002800d0016 0x85467088388017)) (q (w 0x2c0b48dcb0002 0xc5438740018006 0x62407a8a87001b 0x1c3a008c1691b96) (w 0x2cc1be80f5150e 0x5619185668027 0x5407a83190acd 0x26e200ac6eb0bc6))))) (q (q (q (q (w 0xe437580151afe 0xaac008801305b6 0x84c004811d0136 0x372c15285470002) (w 0x2c001800502d2 0xa9400140018102 0x29d431983468023 0x30c15340138556)) (q (w 0x240c0618012802b 0x4400a82ad0576 0x14c2928dcb042a 0x2040058003000a) (w 0x3d2008c001000e 0x400880af1fe2 0x7a000c00b000a 0x355c10b87190f52))) (q (q (w 0xb74597857d1246 0x85408d80f50262 0xc02985251b96 0x77a008c0010016) (w 0x4e10a88390106 0x3d40988b2f0af9 0x14946e58013002f 0x4029800b0006)) (q (w 0x3b9c36540138102 0x20e404880831772 0x660b283dd0012 0xfc4678834d06e5) (w 0x41c14589030546 0xee400c8007042a 0x1f0400185251b96 0x4c00b80050e32)))) (q (q (q (w 0x4400080810016 0xa2c00a400780a6 0x372c003821501ea 0x2c00180530a4a) (w 0x4e16e801e8023 0x248c6ab82170022 0x149438c80070f52 0x6000800300a6)) (q (w 0x3fc407a831b0019 0x600580050002 0x59c00182a50465 0x5dc03640078002) (w 0x169c3a781bd0106 0x14c2928dcb042a 0x400381670006 0x12c7d840078016))) (q (q (w 0x44408b857d1152 0x1f2449181670eca 0x59c46c85a70e9e 0x140008081000e) (w 0xaac0b48d188003 0x2640204007845e 0x1edc649400d808e 0x1746168fd5070a)) (q (w 0x70c002800d03e6 0x4600980f4801b 0x1c643d482170312 0x3c46234013810e) (w 0x59470c8fd4802b 0x217c00bc1c302fe 0x355c10a8013002a 0x14c2928dcb001a)))))))) (q (q (q (q (w 0x2c0038001006e 0x1f2a009c003000a 0x245400a801b002e 0x169c10a880302f6) (w 0x14c292800d1b96 0x21c00981670102 0x1400580070002 0x1bc0d3400d8006)) (q (w 0x12a400487f31366 0x70c0e6800f00ba 0x2d40084009800a 0x246ab8217010e) (w 0x217c0018525006e 0x340e687190f52 0x2c00380010386 0x2602980050006))) (q (q (w 0x1fec1bf8dc90e1d 0x24040817b002a 0x40e1800d039a 0xc002800b000e) (w 0x3845d4400181f2 0x35445da82950262 0x3e8c15f8cb10f12 0x309c0c3821504ae)) (q (w 0xc02980f90a4a 0x84c6458a78800f 0x43278053000e 0x81a000c003000a) (w 0xa34085843d00fe 0x69402181150d6a 0xde401881c10696 0x2045f98bfd1f0e)))) (q (q (w 0xa8c0298525139a 0xdb40d180a101f2 0xc002822d031a 0x62407a40078002) (w 0x28408f80070322 0x8b40c6836d0346 0x1e0008003000a 0x7fc3a6805f1ff5)) (q (w 0x7041a580430d6a 0x1c3fd86d30222 0x14c29289cd0c7e 0xd345de803101f2) (w 0xa8c156808306f2 0x6341b681a30142 0x2544001822d000a 0x78002))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,182),(1,230),(2,248),(3,1966234),(24,1581239),(80,136901479981199),(143,16711606441),(198,136901547188390),(209,101716906524814),(329,1013396238022221857),(687,2398328957551801221134),(1017,123158188458017),(1021,105563586494497),(1502,1499200),(1946,132503232192680)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2456446 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (w 0x1fca004c0830abd 0x2ef401880090526 0xa8c1568379069a 0x68c00381670142) (w 0x8b4002818d06da 0x157a004c0030002 0x1c0b380090ff6 0xde41a68bbd0062)) (q (w 0x28415182ad0106 0x140c6836d0346 0x3cd40018001045a 0xdb40d180a10546) (w 0x4116811f031a 0x3000a 0x0 0x0))) (w 0x0 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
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
  intro h23 h55 h59 h61 h62 h79 h95 h97 h108 h119 h125 h126 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3980 u62 62) u79 79) u126 126)
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u87 := (R (R (R Z4033 u23 23) u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have good : Claims4 f s2456446 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3738,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R Z825 u79 79),(R (R Z1654 u95 95) u128 128),Z2458⟩,⟨⟨(R Z299 u66 66),Z3909,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u18 Z1094 18),Z1892,Z2753⟩,⟨⟨Z492,Z4077,Z492,Z492⟩,(R Z1282 u81 81),Z2045,(R Z3092 u59 59)⟩,⟨Z651,Z1437,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3491⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3787,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u87 Z948 87),Z1765,(R (R (R Z2538 u81 81) u97 97) u114 114)⟩,⟨⟨Z353,Z3935,Z353,Z353⟩,(R (R u87 Z1176 87) u95 95),(R u98 Z1938 98),(R Z2880 u55 55)⟩,⟨⟨(R u15 Z525 15),Z4122,(R u15 Z525 15),(R u15 Z525 15)⟩,(R u82 Z1329 82),Z2070,(R u127 (R u125 Z3166 125) 127)⟩,⟨Z704,(R Z1469 u61 61),Z2247,Z3574⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3835,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z985 18),(R Z1796 u97 97),Z2652⟩,⟨⟨Z401,Z3959,Z401,Z401⟩,(R u87 Z1213 87),(R Z1984 u55 55),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R Z563 u79 79),Z4155,(R Z563 u79 79),(R Z563 u79 79)⟩,(R Z1388 u95 95),(R Z2112 u97 97),Z3323⟩,⟨(R u15 Z750 15),Z1506,Z2330,Z3619⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3875,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1046 u17 17) u23 23),(R u98 Z1841 98),(R Z2696 u114 114)⟩,⟨⟨(R u65 Z443 65),Z4055,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1241,Z2018,(R (R Z2990 u50 50) u62 62)⟩,⟨(R Z615 u108 108),Z1411,(R u98 Z2160 98),Z3424⟩,⟨Z792,(R u63 Z1560 63),(R Z2376 u126 126),Z3684⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3745,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u18 Z890 18),(R Z1658 u128 128),(R (R (R Z2482 u108 108) u111 111) u128 128)⟩,⟨⟨(R u15 Z309 15),Z3915,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u82 Z1109 82),(R Z1901 u97 97),(R (R Z2779 u50 50) u62 62)⟩,⟨⟨Z504,Z4105,Z504,Z504⟩,(R u18 Z1290 18),Z2052,Z3112⟩,⟨Z663,Z1441,Z2227,Z3498⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3794,(R u65 Z129 65),(R u65 Z129 65)⟩,Z952,(R Z1770 u33 33),(R (R Z2615 u55 55) u59 59)⟩,⟨⟨Z378,(R (R Z3939 u62 62) u126 126),Z378,Z378⟩,(R (R (R u87 Z1180 87) u95 95) u119 119),(R u98 Z1948 98),Z2897⟩,⟨⟨Z532,Z4128,Z532,Z532⟩,Z1337,Z2083,(R u63 Z3246 63)⟩,⟨Z719,Z1478,(R Z2299 u61 61),Z3579⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3842,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1000 82),(R u34 Z1802 34),(R Z2670 u50 50)⟩,⟨⟨Z406,Z4038,Z406,Z406⟩,(R u87 Z1217 87),Z1997,(R u125 Z2943 125)⟩,⟨⟨Z587,Z4160,Z587,Z587⟩,(R (R Z1392 u95 95) u123 123),Z2117,Z3328⟩,⟨(R u15 Z780 15),(R Z1526 u62 62),Z2338,Z3635⟩⟩,⟨⟨⟨Z249,Z3883,Z249,Z249⟩,Z1059,Z1855,Z2719⟩,⟨⟨(R u65 Z450 65),Z4061,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1251,Z2025,Z3001⟩,⟨(R u15 Z619 15),Z1421,Z2170,Z3439⟩,⟨Z797,Z1606,(R u63 Z2385 63),Z3703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3760,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z907 82),(R u98 Z1739 98),(R (R Z2487 u108 108) u128 128)⟩,⟨⟨(R u87 Z329 87),Z3923,(R u87 Z329 87),(R u87 Z329 87)⟩,(R u82 Z1119 82),(R u34 Z1910 34),(R (R Z2800 u114 114) u126 126)⟩,⟨⟨Z512,Z4111,Z512,Z512⟩,(R u18 Z1303 18),Z2056,(R (R Z3121 u108 108) u123 123)⟩,⟨(R Z667 u79 79),Z1445,Z2231,Z3521⟩⟩,⟨⟨⟨Z158,Z3813,Z158,Z158⟩,Z963,Z1780,Z2624⟩,⟨⟨Z388,Z3949,Z388,Z388⟩,Z1197,Z1958,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z546,Z4135,Z546,Z546⟩,(R Z1363 u59 59),Z2093,(R u63 Z3271 63)⟩,⟨Z723,(R u125 Z1491 125),(R u125 Z2308 125),Z3596⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3854,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1010 82),(R u34 Z1813 34),Z2679⟩,⟨⟨(R u1 Z420 1),Z4044,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1224,(R (R Z2009 u111 111) u119 119),Z2948⟩,⟨⟨Z596,(R (R Z4164 u62 62) u126 126),Z596,Z596⟩,Z1398,(R u34 Z2128 34),Z3339⟩,⟨(R u15 Z784 15),Z1532,(R Z2355 u62 62),Z3642⟩⟩,⟨⟨⟨Z276,Z3895,Z276,Z276⟩,(R Z1074 u81 81),Z1868,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z460,Z4067,Z460,Z460⟩,(R Z1260 u17 17),Z2030,(R (R Z3016 u114 114) u126 126)⟩,⟨Z628,Z1426,(R Z2193 u59 59),Z3460⟩,⟨Z817,Z1629,(R u63 Z2396 63),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3765,(R u1 Z103 1),(R u1 Z103 1)⟩,Z926,Z1752,(R (R (R Z2512 u17 17) u33 33) u50 50)⟩,⟨⟨(R u87 Z336 87),Z3929,(R u87 Z336 87),(R u87 Z336 87)⟩,(R u87 Z1156 87),(R u34 Z1922 34),Z2859⟩,⟨⟨(R u15 Z519 15),Z4115,(R u15 Z519 15),(R u15 Z519 15)⟩,(R u82 Z1322 82),Z2063,(R u127 (R u125 Z3162 125) 127)⟩,⟨Z688,Z1453,Z2236,Z3559⟩⟩,⟨⟨⟨Z184,Z3829,Z184,Z184⟩,(R u18 Z972 18),Z1791,(R Z2643 u119 119)⟩,⟨⟨Z397,Z3955,Z397,Z397⟩,(R Z1205 u23 23),Z1971,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z558,Z4139,Z558,Z558⟩,Z1369,Z2102,Z3317⟩,⟨(R u15 Z746 15),Z1500,(R u125 Z2319 125),Z3614⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3863,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1023,(R u98 Z1828 98),Z2690⟩,⟨⟨(R u65 Z434 65),(R (R Z4049 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1228,Z2014,(R Z2962 u123 123)⟩,⟨Z608,Z1403,(R u34 Z2137 34),Z3385⟩,⟨Z788,(R Z1548 u126 126),Z2362,Z3670⟩⟩,⟨⟨⟨Z288,Z3903,Z288,Z288⟩,(R u18 Z1082 18),(R Z1877 u33 33),(R u125 Z2744 125)⟩,⟨⟨Z486,Z4073,Z486,Z486⟩,Z1267,Z2041,Z3087⟩,⟨(R u15 Z633 15),Z1430,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3465⟩,⟨Z821,Z1644,(R u63 (R u15 Z2402 15) 63),Z3726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3739,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z826 u79 79),(R (R Z1655 u95 95) u128 128),Z2459⟩,⟨⟨Z300,Z3912,Z300,Z300⟩,(R u82 Z1103 82),Z1893,Z2756⟩,⟨⟨Z497,(R (R Z4078 u62 62) u126 126),Z497,Z497⟩,(R Z1285 u81 81),Z2046,(R Z3093 u59 59)⟩,⟨Z652,Z1438,(R (R Z2222 u111 111) u123 123),Z3493⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3789,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u87 Z949 87),Z1766,(R (R (R Z2539 u81 81) u97 97) u114 114)⟩,⟨⟨Z363,Z3936,Z363,Z363⟩,(R (R (R u87 Z1177 87) u95 95) u119 119),(R u98 Z1942 98),(R Z2881 u55 55)⟩,⟨⟨(R u15 Z529 15),(R (R Z4123 u62 62) u126 126),(R u15 Z529 15),(R u15 Z529 15)⟩,(R u82 Z1331 82),Z2076,(R (R u125 Z3175 125) u126 126)⟩,⟨Z715,(R Z1470 u61 61),Z2276,Z3575⟩⟩,⟨⟨⟨Z194,Z3837,Z194,Z194⟩,(R u82 Z997 82),Z1799,Z2654⟩,⟨⟨Z402,(R (R Z3960 u62 62) u126 126),Z402,Z402⟩,(R u87 Z1214 87),Z1985,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R Z564 u79 79),Z4156,(R Z564 u79 79),(R Z564 u79 79)⟩,(R (R Z1389 u95 95) u123 123),(R Z2114 u97 97),Z3324⟩,⟨Z777,Z1508,Z2331,Z3620⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3880,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u87 Z1051 87),(R Z1850 u108 108),(R Z2697 u114 114)⟩,⟨⟨(R u65 Z446 65),Z4056,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1242,Z2019,(R (R Z2991 u50 50) u62 62)⟩,⟨(R Z616 u108 108),Z1412,(R u98 Z2161 98),Z3432⟩,⟨Z793,(R u63 (R u15 Z1563 15) 63),(R Z2378 u126 126),Z3686⟩⟩⟩,⟨⟨⟨⟨Z88,Z3749,Z88,Z88⟩,(R u18 Z891 18),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R Z2484 u108 108) u111 111) u128 128)⟩,⟨⟨(R u15 Z315 15),Z3916,(R u15 Z315 15),(R u15 Z315 15)⟩,(R u82 Z1113 82),(R Z1903 u97 97),Z2782⟩,⟨⟨(R Z509 u66 66),Z4108,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u18 Z1293 18),Z2053,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨Z664,Z1442,Z2228,Z3500⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3800,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u87 Z960 87),Z1777,(R (R Z2616 u55 55) u59 59)⟩,⟨⟨Z384,Z3944,Z384,Z384⟩,(R (R (R u87 Z1181 87) u95 95) u119 119),(R u98 Z1949 98),Z2898⟩,⟨⟨Z536,Z4129,Z536,Z536⟩,Z1341,(R Z2086 u33 33),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z720,(R u125 Z1480 125),(R Z2300 u61 61),Z3582⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3847,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1007 82),(R u34 Z1810 34),(R Z2671 u50 50)⟩,⟨⟨(R u1 Z411 1),Z4039,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u87 Z1218 87),(R (R Z2005 u111 111) u119 119),(R u125 Z2944 125)⟩,⟨⟨Z588,(R (R Z4161 u62 62) u126 126),Z588,Z588⟩,(R (R Z1393 u95 95) u123 123),(R u34 Z2119 34),Z3333⟩,⟨(R u15 Z781 15),Z1527,Z2342,Z3637⟩⟩,⟨⟨⟨Z261,Z3884,Z261,Z261⟩,(R u87 Z1063 87),Z1860,(R (R Z2721 u55 55) u61 61)⟩,⟨⟨(R u65 Z452 65),Z4062,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1254,Z2027,Z3007⟩,⟨(R u15 Z620 15),Z1423,Z2174,Z3445⟩,⟨Z814,Z1617,(R u63 Z2390 63),Z3706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3762,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z910 82),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2488⟩,⟨⟨Z330,Z3924,Z330,Z330⟩,(R u82 Z1120 82),(R u34 Z1911 34),(R (R Z2801 u114 114) u126 126)⟩,⟨⟨(R u15 Z513 15),Z4112,(R u15 Z513 15),(R u15 Z513 15)⟩,(R u18 Z1306 18),Z2057,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨(R Z668 u79 79),Z1446,Z2232,Z3524⟩⟩,⟨⟨⟨Z159,Z3817,Z159,Z159⟩,(R Z967 u81 81),Z1781,Z2630⟩,⟨⟨Z392,Z3950,Z392,Z392⟩,Z1199,Z1959,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z547,Z4136,Z547,Z547⟩,(R Z1364 u59 59),Z2094,(R u63 Z3272 63)⟩,⟨(R u15 Z725 15),(R u125 Z1492 125),Z2309,Z3598⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3858,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1011 82),(R u34 Z1814 34),Z2680⟩,⟨⟨(R u1 Z421 1),Z4045,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1225,(R (R Z2010 u111 111) u119 119),(R u125 Z2955 125)⟩,⟨⟨Z597,Z4165,Z597,Z597⟩,Z1399,(R u34 Z2131 34),Z3341⟩,⟨(R u15 Z785 15),Z1534,Z2356,Z3644⟩⟩,⟨⟨⟨Z277,Z3896,Z277,Z277⟩,Z1076,Z1872,(R u125 Z2735 125)⟩,⟨⟨Z471,Z4068,Z471,Z471⟩,Z1262,Z2031,(R (R Z3017 u114 114) u126 126)⟩,⟨(R u15 Z630 15),Z1427,(R Z2195 u59 59),Z3462⟩,⟨Z818,Z1630,(R u63 (R u15 Z2398 15) 63),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3773,(R u1 Z104 1),(R u1 Z104 1)⟩,Z937,Z1754,(R (R (R Z2513 u17 17) u33 33) u50 50)⟩,⟨⟨(R u87 Z342 87),Z3930,(R u87 Z342 87),(R u87 Z342 87)⟩,(R u87 Z1158 87),(R u98 Z1932 98),Z2872⟩,⟨⟨Z521,Z4118,Z521,Z521⟩,(R u82 Z1323 82),Z2064,(R u127 (R u125 Z3163 125) 127)⟩,⟨Z694,Z1455,Z2240,Z3560⟩⟩,⟨⟨⟨Z185,Z3830,Z185,Z185⟩,(R u18 Z974 18),Z1792,(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z398,Z3956,Z398,Z398⟩,(R u87 Z1210 87),(R Z1979 u55 55),Z2912⟩,⟨⟨(R Z559 u79 79),(R (R Z4140 u62 62) u126 126),(R Z559 u79 79),(R Z559 u79 79)⟩,Z1370,Z2103,Z3318⟩,⟨(R u15 Z747 15),Z1501,(R u125 Z2322 125),Z3616⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3864,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1032,(R u98 Z1829 98),Z2691⟩,⟨⟨(R u65 Z437 65),Z4050,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1234,Z2015,Z2965⟩,⟨Z612,Z1404,(R u98 Z2148 98),Z3395⟩,⟨Z789,(R Z1551 u126 126),Z2364,Z3680⟩⟩,⟨⟨⟨Z289,Z3906,Z289,Z289⟩,(R u18 Z1083 18),Z1880,Z2745⟩,⟨⟨Z488,Z4074,Z488,Z488⟩,Z1273,Z2042,Z3088⟩,⟨(R u15 Z634 15),Z1432,(R (R Z2218 u108 108) u111 111),Z3467⟩,⟨Z822,Z1646,Z2435,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3741,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z827 u79 79),(R (R Z1656 u95 95) u128 128),Z2460⟩,⟨⟨(R u15 Z302 15),Z3913,(R u15 Z302 15),(R u15 Z302 15)⟩,(R u82 Z1107 82),Z1894,Z2757⟩,⟨⟨Z498,Z4103,Z498,Z498⟩,(R Z1286 u81 81),Z2047,(R Z3094 u59 59)⟩,⟨Z653,Z1439,Z2224,Z3495⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3791,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u87 Z950 87),(R Z1768 u33 33),Z2594⟩,⟨⟨Z374,Z3937,Z374,Z374⟩,(R (R u87 Z1178 87) u119 119),(R u98 Z1943 98),(R Z2883 u55 55)⟩,⟨⟨(R u15 Z530 15),Z4124,(R u15 Z530 15),(R u15 Z530 15)⟩,(R u82 Z1332 82),Z2077,(R u63 Z3235 63)⟩,⟨Z716,(R Z1471 u61 61),Z2285,Z3577⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3839,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z998 82),(R u34 Z1800 34),Z2655⟩,⟨⟨Z403,Z4034,Z403,Z403⟩,(R u87 Z1215 87),Z1988,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z569,(R (R Z4157 u62 62) u126 126),Z569,Z569⟩,(R (R Z1390 u95 95) u123 123),(R Z2115 u97 97),Z3325⟩,⟨(R u15 Z778 15),Z1512,Z2333,Z3632⟩⟩,⟨⟨⟨Z244,Z3881,Z244,Z244⟩,(R u87 Z1052 87),Z1852,(R Z2699 u114 114)⟩,⟨⟨(R u65 Z447 65),Z4059,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1247,Z2020,Z2994⟩,⟨(R Z617 u108 108),Z1413,(R u98 Z2163 98),Z3434⟩,⟨Z795,(R u63 (R u15 Z1569 15) 63),(R Z2379 u126 126),Z3688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3756,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1735 98),(R (R Z2485 u111 111) u128 128)⟩,⟨⟨(R u15 Z318 15),(R (R Z3917 u62 62) u126 126),(R u15 Z318 15),(R u15 Z318 15)⟩,(R u82 Z1114 82),(R Z1904 u97 97),Z2783⟩,⟨⟨(R Z510 u66 66),Z4109,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u18 Z1297 18),Z2054,(R (R Z3119 u123 123) u128 128)⟩,⟨(R Z665 u79 79),Z1443,Z2229,Z3505⟩⟩,⟨⟨⟨Z139,Z3803,Z139,Z139⟩,(R u87 Z961 87),Z1778,(R (R Z2619 u55 55) u59 59)⟩,⟨⟨Z386,Z3945,Z386,Z386⟩,Z1182,(R u98 Z1950 98),Z2901⟩,⟨⟨Z541,Z4131,Z541,Z541⟩,Z1343,(R Z2088 u33 33),(R u63 Z3269 63)⟩,⟨Z721,(R u125 Z1482 125),(R Z2302 u61 61),Z3591⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3848,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1008 82),(R u34 Z1811 34),(R Z2673 u50 50)⟩,⟨⟨(R u1 Z414 1),Z4040,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1222,(R Z2007 u119 119),(R u125 Z2945 125)⟩,⟨⟨Z590,Z4162,Z590,Z590⟩,Z1394,(R u34 Z2122 34),Z3335⟩,⟨(R u15 Z782 15),Z1528,Z2344,Z3639⟩⟩,⟨⟨⟨Z262,Z3885,Z262,Z262⟩,(R u87 Z1064 87),Z1866,(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z455,Z4063,Z455,Z455⟩,(R Z1256 u17 17),Z2028,(R (R Z3012 u114 114) u126 126)⟩,⟨(R u15 Z621 15),Z1424,Z2179,Z3452⟩,⟨Z815,Z1618,(R u63 (R u15 Z2392 15) 63),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3763,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1746,Z2499⟩,⟨⟨(R u87 Z332 87),Z3925,(R u87 Z332 87),(R u87 Z332 87)⟩,(R u82 Z1121 82),(R u34 Z1916 34),(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R u15 Z517 15),(R (R Z4113 u62 62) u126 126),(R u15 Z517 15),(R u15 Z517 15)⟩,(R u82 Z1316 82),Z2059,(R (R Z3123 u108 108) u128 128)⟩,⟨(R Z670 u79 79),Z1447,Z2233,Z3546⟩⟩,⟨⟨⟨Z172,Z3823,Z172,Z172⟩,Z970,Z1789,(R (R Z2641 u119 119) u123 123)⟩,⟨⟨Z394,Z3951,Z394,Z394⟩,Z1200,Z1962,(R Z2908 u119 119)⟩,⟨⟨Z548,Z4137,Z548,Z548⟩,(R Z1366 u59 59),Z2097,(R u63 Z3273 63)⟩,⟨(R u15 Z726 15),(R u125 Z1493 125),(R u125 Z2310 125),Z3602⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3860,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1012 82),(R u34 Z1815 34),Z2681⟩,⟨⟨(R u1 Z423 1),Z4046,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1226,Z2011,(R u125 Z2956 125)⟩,⟨⟨Z599,(R (R Z4166 u62 62) u126 126),Z599,Z599⟩,Z1400,(R u34 Z2134 34),Z3363⟩,⟨(R u15 Z786 15),Z1538,Z2357,Z3651⟩⟩,⟨⟨⟨Z281,Z3901,Z281,Z281⟩,(R u18 Z1077 18),(R Z1874 u33 33),Z2736⟩,⟨⟨Z472,Z4069,Z472,Z472⟩,Z1264,Z2039,Z3071⟩,⟨(R u15 Z631 15),Z1428,(R Z2196 u59 59),Z3463⟩,⟨Z819,Z1631,(R u63 Z2399 63),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3774,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z938 u17 17) u23 23),Z1763,Z2525⟩,⟨⟨(R u87 Z345 87),Z3931,(R u87 Z345 87),(R u87 Z345 87)⟩,(R u87 Z1161 87),(R u98 Z1936 98),Z2874⟩,⟨⟨Z522,Z4119,Z522,Z522⟩,(R u82 Z1325 82),Z2065,(R u127 (R u125 Z3164 125) 127)⟩,⟨Z695,Z1464,Z2241,Z3561⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3831,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u18 Z981 18),(R Z1794 u97 97),(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z399,Z3957,Z399,Z399⟩,(R u87 Z1211 87),(R Z1982 u55 55),Z2922⟩,⟨⟨(R Z560 u79 79),Z4153,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1375,Z2106,Z3319⟩,⟨(R u15 Z748 15),Z1502,(R Z2324 u111 111),Z3617⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3866,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1043,(R u98 Z1837 98),Z2692⟩,⟨⟨(R u65 Z440 65),Z4053,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1235,Z2016,Z2968⟩,⟨(R Z613 u108 108),Z1406,(R u98 Z2151 98),Z3412⟩,⟨Z790,(R Z1552 u126 126),Z2368,Z3682⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3907,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1087 18),Z1881,(R u125 Z2746 125)⟩,⟨⟨Z489,Z4075,Z489,Z489⟩,Z1274,Z2043,Z3089⟩,⟨Z643,Z1433,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3488⟩,⟨Z823,Z1649,Z2446,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3742,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z828 u79 79),(R (R Z1657 u95 95) u128 128),Z2476⟩,⟨⟨(R u15 Z305 15),Z3914,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u82 Z1108 82),(R Z1900 u97 97),(R (R Z2778 u50 50) u62 62)⟩,⟨⟨Z501,Z4104,Z501,Z501⟩,Z1288,Z2051,(R Z3096 u59 59)⟩,⟨Z654,Z1440,Z2226,Z3496⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3792,(R u65 Z128 65),(R u65 Z128 65)⟩,Z951,(R Z1769 u33 33),Z2610⟩,⟨⟨Z377,Z3938,Z377,Z377⟩,(R (R (R u87 Z1179 87) u95 95) u119 119),(R u98 Z1944 98),(R Z2884 u55 55)⟩,⟨⟨(R u15 Z531 15),Z4127,(R u15 Z531 15),(R u15 Z531 15)⟩,(R u82 Z1334 82),Z2080,(R u63 Z3236 63)⟩,⟨Z718,(R Z1473 u61 61),(R Z2297 u61 61),Z3578⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3840,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z999 82),(R u34 Z1801 34),Z2656⟩,⟨⟨Z404,Z4035,Z404,Z404⟩,(R u87 Z1216 87),Z1991,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z572,Z4158,Z572,Z572⟩,(R Z1391 u123 123),(R Z2116 u97 97),Z3327⟩,⟨(R u15 Z779 15),(R Z1525 u62 62),Z2336,Z3633⟩⟩,⟨⟨⟨Z247,Z3882,Z247,Z247⟩,(R u87 Z1053 87),Z1854,Z2700⟩,⟨⟨(R u65 Z449 65),Z4060,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1248,Z2021,Z2995⟩,⟨Z618,Z1416,(R Z2166 u108 108),Z3437⟩,⟨Z796,(R u63 (R u15 Z1572 15) 63),(R Z2380 u126 126),Z3697⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3758,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z906 82),(R u98 Z1736 98),(R (R (R Z2486 u108 108) u111 111) u128 128)⟩,⟨⟨(R Z323 u23 23),Z3918,(R Z323 u23 23),(R Z323 u23 23)⟩,(R u82 Z1115 82),(R u34 Z1906 34),Z2795⟩,⟨⟨(R Z511 u66 66),Z4110,(R Z511 u66 66),(R Z511 u66 66)⟩,(R u18 Z1299 18),Z2055,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨(R Z666 u79 79),Z1444,Z2230,Z3517⟩⟩,⟨⟨⟨Z146,Z3806,Z146,Z146⟩,(R u87 Z962 87),Z1779,(R (R Z2620 u55 55) u59 59)⟩,⟨⟨Z387,Z3946,Z387,Z387⟩,Z1196,Z1955,Z2904⟩,⟨⟨Z542,(R (R Z4132 u62 62) u126 126),Z542,Z542⟩,Z1344,Z2091,(R u63 Z3270 63)⟩,⟨Z722,(R u125 Z1483 125),Z2307,Z3595⟩⟩,⟨⟨⟨Z218,Z3849,Z218,Z218⟩,(R u82 Z1009 82),(R u34 Z1812 34),Z2678⟩,⟨⟨(R u1 Z417 1),Z4041,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1223,(R (R Z2008 u111 111) u119 119),Z2946⟩,⟨⟨Z594,Z4163,Z594,Z594⟩,Z1395,(R u34 Z2125 34),Z3337⟩,⟨(R u15 Z783 15),Z1529,(R Z2354 u62 62),Z3641⟩⟩,⟨⟨⟨Z275,Z3886,Z275,Z275⟩,(R u87 Z1065 87),Z1867,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z459,(R (R Z4064 u62 62) u126 126),Z459,Z459⟩,(R Z1259 u17 17),Z2029,(R (R Z3013 u114 114) u126 126)⟩,⟨(R u15 Z622 15),Z1425,(R Z2191 u59 59),Z3458⟩,⟨Z816,Z1620,(R u63 Z2394 63),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3764,(R u1 Z102 1),(R u1 Z102 1)⟩,Z917,Z1751,(R (R (R Z2511 u17 17) u33 33) u50 50)⟩,⟨⟨Z333,Z3928,Z333,Z333⟩,Z1126,(R u34 Z1917 34),(R (R Z2805 u114 114) u126 126)⟩,⟨⟨(R u15 Z518 15),Z4114,(R u15 Z518 15),(R u15 Z518 15)⟩,(R u82 Z1319 82),Z2060,(R u127 (R u125 Z3161 125) 127)⟩,⟨Z671,Z1452,Z2235,Z3553⟩⟩,⟨⟨⟨Z176,Z3826,Z176,Z176⟩,(R u18 Z971 18),Z1790,(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z395,Z3952,Z395,Z395⟩,Z1202,Z1965,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z554,Z4138,Z554,Z554⟩,(R Z1367 u59 59),Z2100,(R u63 Z3274 63)⟩,⟨(R u15 Z735 15),(R Z1494 u95 95),(R u125 Z2312 125),Z3613⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3861,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1021,(R u98 Z1826 98),Z2682⟩,⟨⟨(R u1 Z424 1),Z4048,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1227,Z2013,(R u125 Z2957 125)⟩,⟨⟨Z603,(R (R Z4167 u62 62) u126 126),Z603,Z603⟩,Z1401,(R u34 Z2135 34),Z3382⟩,⟨(R u15 Z787 15),Z1540,Z2359,Z3665⟩⟩,⟨⟨⟨Z287,Z3902,Z287,Z287⟩,(R u18 Z1081 18),(R Z1875 u33 33),(R u125 Z2743 125)⟩,⟨⟨(R Z484 u2 2),Z4070,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1265,Z2040,Z3085⟩,⟨(R u15 Z632 15),Z1429,Z2211,Z3464⟩,⟨Z820,Z1643,(R u63 (R u15 Z2401 15) 63),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3784,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z940 u17 17) u23 23),Z1764,(R (R (R Z2537 u81 81) u97 97) u114 114)⟩,⟨⟨(R Z348 u79 79),Z3934,(R Z348 u79 79),(R Z348 u79 79)⟩,(R u87 Z1167 87),(R u98 Z1937 98),Z2878⟩,⟨⟨(R u15 Z524 15),Z4120,(R u15 Z524 15),(R u15 Z524 15)⟩,(R u82 Z1328 82),Z2067,(R u127 (R u125 Z3165 125) 127)⟩,⟨Z703,Z1468,Z2242,Z3572⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3833,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z983 18),(R Z1795 u97 97),Z2647⟩,⟨⟨Z400,Z3958,Z400,Z400⟩,(R u87 Z1212 87),(R Z1983 u55 55),Z2932⟩,⟨⟨(R Z561 u79 79),Z4154,(R Z561 u79 79),(R Z561 u79 79)⟩,Z1381,(R Z2111 u97 97),Z3321⟩,⟨(R u15 Z749 15),Z1503,Z2329,Z3618⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3868,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1044 u17 17) u23 23),(R u98 Z1838 98),(R Z2695 u114 114)⟩,⟨⟨(R u65 Z441 65),Z4054,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1236,Z2017,Z2969⟩,⟨(R Z614 u108 108),Z1407,(R u98 Z2152 98),Z3417⟩,⟨Z791,(R u63 Z1557 63),Z2370,Z3683⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3908,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1089 18),Z1882,(R Z2749 u119 119)⟩,⟨⟨Z491,Z4076,Z491,Z491⟩,Z1277,Z2044,Z3091⟩,⟨Z650,Z1436,(R (R Z2220 u108 108) u123 123),Z3489⟩,⟨(R Z824 u79 79),(R Z1653 u95 95),Z2453,Z3737⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)

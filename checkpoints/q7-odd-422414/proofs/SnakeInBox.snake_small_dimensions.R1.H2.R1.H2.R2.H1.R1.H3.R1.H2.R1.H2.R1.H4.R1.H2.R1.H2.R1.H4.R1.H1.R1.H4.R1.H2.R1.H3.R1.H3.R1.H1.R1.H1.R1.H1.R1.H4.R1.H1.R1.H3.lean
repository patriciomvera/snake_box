import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2386916 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 12148170901) (lf 132506789404873) (lf 141838208024582)) (node (lf 88520417992841) (lf 127007486173319) (lf 1941725) (lf 88520417992841)) (node (lf 1812127759) (lf 132505178595473) (lf 3457359) (lf 1812127759)) (node (lf 1400875) (lf 136903762043093) (lf 123155503644696) (lf 1400875))) (node (node (lf 10134610055) (lf 1515577) (lf 1639371844329504812) (lf 10134610055)) (node (lf 14161207443) (lf 15638143177) (lf 3350935) (lf 14161207443)) (node (lf 2214830105) (lf 118211795902611) (lf 3514795) (lf 2214830105)) (node (lf 15906250925) (lf 8265118743802991411352) (lf 123157516910646) (lf 15906250925))) (node (node (lf 5033517067) (lf 833265998702641304) (lf 132506990739632) (lf 5033517067)) (node (lf 5838659591) (lf 14027432077) (lf 3326245) (lf 5838659591)) (node (lf 1417385) (lf 14832836821) (lf 3424627) (lf 1417385)) (node (lf 3288719401) (lf 14832803997) (lf 136353804124246) (lf 3288719401))) (node (node (lf 3154255887) (lf 1745097) (lf 13872528070710125199448) (lf 3154255887)) (node (lf 7969822190145161576584) (lf 53331750412361) (lf 3440961) (lf 7969822190145161576584)) (node (lf 819750800968704134) (lf 118761685926086) (lf 3539327) (lf 819750800968704134)) (node (lf 797232803100295312) (lf 1612345848116068390) (lf 797232803100295312) (lf 797232803100295312)))) (node (node (node (lf 9799024774) (lf 16443187381) (lf 136905372803273) (lf 9799024774)) (node (lf 7674638247921714299016) (lf 1035945575462789254) (lf 3129472) (lf 7674638247921714299016)) (node (lf 157232310435854) (lf 132506252353737) (lf 3408215) (lf 157232310435854)) (node (lf 96218878664843) (lf 123709622509721) (lf 100066027552796) (lf 96218878664843))) (node (node (lf 13355901063) (lf 8120639543) (lf 131957301805228) (lf 13355901063)) (node (lf 86321931657363) (lf 5302231115) (lf 3383707) (lf 86321931657363)) (node (lf 6509830169) (lf 14363025554) (lf 3342697) (lf 6509830169)) (node (lf 26941189316623) (lf 190221686292506) (lf 1753174) (lf 26941189316623))) (node (node (lf 10403045515) (lf 4094074909) (lf 7852417075) (lf 10403045515)) (node (lf 118209782161559) (lf 1504246261309063238) (lf 3309867) (lf 118209782161559)) (node (lf 1368103) (lf 16443416725) (lf 3375481) (lf 1368103)) (node (lf 7583703085) (lf 12987084341976316379168) (lf 136354877866086) (lf 7583703085))) (node (node (lf 5301723147) (lf 56630687899719) (lf 136905641238745) (lf 5301723147)) (node (lf 221203) (lf 62127843434513) (lf 3547567) (lf 221203)) (node (lf 1384489) (lf 1777753) (lf 1179664) (lf 1384489)) (node (lf 1466419) (lf 15571148966) (lf 1466419) (lf 1466419)))) (node (node (node (lf 2617368583) (lf 1396146674501828646) (lf 1117024664621220008) (lf 2617368583)) (node (lf 1812127763) (lf 5973352521) (lf 8657969249) (lf 1812127763)) (node (lf 270365) (lf 8855446076609906966728) (lf 3539287) (lf 270365)) (node (lf 4094009387) (lf 136904298930389) (lf 123155772080156) (lf 4094009387))) (node (node (lf 900812294115631238) (lf 3825541145) (lf 13577380161132188991536) (lf 900812294115631238)) (node (lf 1677910035) (lf 13691871370) (lf 3440927) (lf 1677910035)) (node (lf 123705863938193) (lf 7852433491) (lf 3506539) (lf 123705863938193)) (node (lf 97318524477583) (lf 6510321749) (lf 2031736) (lf 97318524477583))) (node (node (lf 13624369291) (lf 12684992669) (lf 2007157) (lf 13624369291)) (node (lf 963853893275631750) (lf 114912858267791) (lf 3211569) (lf 963853893275631750)) (node (lf 100617059377319) (lf 1540279456911474758) (lf 3219847) (lf 100617059377319)) (node (lf 91882494582086001678942224) (lf 123709823844560) (lf 91882494582086001678942224) (lf 91882494582086001678942224))) (node (node (lf 96216999387275) (lf 12027736546106405347334) (lf 136905574121688) (lf 96216999387275)) (node (lf 10403070090) (lf 123709085573325) (lf 3293509) (lf 10403070090)) (node (lf 11879653543) (lf 53332287348761) (lf 126453501706256) (lf 11879653543)) (node (lf 100617462112403) (lf 66528037642343) (lf 100617462112403) (lf 100617462112403)))) (node (node (node (lf 4765048839) (lf 101167352135846) (lf 199018181902378) (lf 4765048839)) (node (lf 10403094675) (lf 14564270279) (lf 3187075) (lf 10403094675)) (node (lf 6509830169) (lf 1728595) (lf 3375457) (lf 6509830169)) (node (lf 11879686315) (lf 123709622395033) (lf 1425454) (lf 11879686315))) (node (node (lf 2885804043) (lf 136901614297257) (lf 132507057856689) (lf 2885804043)) (node (lf 47832447000599) (lf 14832738507) (lf 3178789) (lf 47832447000599)) (node (lf 123156108116112) (lf 14564368595) (lf 3457393) (lf 123156108116112)) (node (lf 96768768655502) (lf 123709890928797) (lf 136353267253326) (lf 96768768655502))) (node (node (lf 112710479126669) (lf 1441222253529661472) (lf 16712114357) (lf 112710479126669)) (node (lf 101715631349911) (lf 113813011087502) (lf 3522871) (lf 101715631349911)) (node (lf 100617059360903) (lf 119311441748167) (lf 3408255) (lf 100617059360903)) (node (lf 132503030849705) (lf 843875) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 113811198697611) (lf 113812943986823) (lf 136904768684216) (lf 113811198697611)) (node (lf 8117414157133615939724) (lf 132505178595529) (lf 3342663) (lf 8117414157133615939724)) (node (lf 15637815465) (lf 66526963769417) (lf 100065759117336) (lf 15637815465)) (node (lf 7852171315) (lf 66527500754985) (lf 7852171315) (lf 7852171315))))) (node (node (node (node (lf 1138823) (lf 16443154611) (lf 132506789404841) (lf 1138823)) (node (lf 97317584773263) (lf 127008023044231) (lf 1941693) (lf 97317584773263)) (node (lf 1288047087359016974) (lf 132506252353741) (lf 3490127) (lf 1288047087359016974)) (node (lf 3154485291) (lf 119311441764505) (lf 126454038577176) (lf 3154485291))) (node (node (lf 11208351879) (lf 3825655861) (lf 16175177933) (lf 11208351879)) (node (lf 12013756563) (lf 15638012041) (lf 3482023) (lf 12013756563)) (node (lf 2214830097) (lf 14363033811) (lf 3539297) (lf 2214830097)) (node (lf 15906349229) (lf 6241804315) (lf 126456051843126) (lf 15906349229))) (node (node (lf 9597722763) (lf 1116994424628740264) (lf 132506990543024) (lf 9597722763)) (node (lf 5838921751) (lf 15906611405) (lf 3211559) (lf 5838921751)) (node (lf 1482921) (lf 16443449557) (lf 3277173) (lf 1482921)) (node (lf 3288719377) (lf 14832738461) (lf 126458870415456) (lf 3288719377))) (node (node (lf 5301739535) (lf 1745101) (lf 13872528070710125199416) (lf 5301739535)) (node (lf 7969822190145161560200) (lf 62127843434569) (lf 3473729) (lf 7969822190145161560200)) (node (lf 1035923583082487942) (lf 118761685926038) (lf 83572547584016) (lf 1035923583082487942)) (node (lf 1080961229026328720) (lf 1612345298024710182) (lf 1080961229026328720) (lf 1080961229026328720)))) (node (node (node (lf 1105927) (lf 1499191) (lf 136905372803241) (lf 1105927)) (node (lf 7674638256168252850312) (lf 5436416071) (lf 8658034801) (lf 7674638256168252850312)) (node (lf 1318945) (lf 123709085524113) (lf 3424599) (lf 1318945)) (node (lf 11544125578) (lf 136903762043081) (lf 1277980) (lf 11544125578))) (node (node (lf 13356032135) (lf 66524279136281) (lf 1974385) (lf 13356032135)) (node (lf 117110136316053) (lf 647243) (lf 3490073) (lf 117110136316053)) (node (lf 6509830161) (lf 1744981) (lf 3391851) (lf 6509830161)) (node (lf 1360113478899417126) (lf 190221686226970) (lf 1835104) (lf 1360113478899417126))) (node (node (lf 11476787339) (lf 4094009373) (lf 203417436569682) (lf 11476787339)) (node (lf 118209782145171) (lf 1504246261309063182) (lf 3457327) (lf 118209782145171)) (node (lf 56628540153895) (lf 9003002018649834406036) (lf 3424633) (lf 56628540153895)) (node (lf 3288670225) (lf 12987084341976047943712) (lf 136355548954736) (lf 3288670225))) (node (node (lf 3154239495) (lf 56630687948871) (lf 136905641238713) (lf 3154239495)) (node (lf 221195) (lf 62128917192781) (lf 3178821) (lf 221195)) (node (lf 3825541159) (lf 53332287348821) (lf 113259361976336) (lf 3825541159)) (node (lf 3691421747) (lf 127558852591782) (lf 3691421747) (lf 3691421747)))) (node (node (node (lf 4764852231) (lf 1396146674501828630) (lf 199018853187658) (lf 4764852231)) (node (lf 3422740499) (lf 7047094345) (lf 1056881) (lf 3422740499)) (node (lf 6509830173) (lf 8265082710607389065360) (lf 3391835) (lf 6509830173)) (node (lf 7315234859) (lf 123709622493337) (lf 126454307012636) (lf 7315234859))) (node (node (lf 900812294652502150) (lf 8120639529) (lf 13577380161132188794928) (lf 900812294652502150)) (node (lf 1677910023) (lf 5436448843) (lf 3473695) (lf 1677910023)) (node (lf 123705863905425) (lf 7852466261) (lf 3178861) (lf 123705863905425)) (node (lf 792729753094504590) (lf 6510321741) (lf 123159127523406) (lf 792729753094504590))) (node (node (lf 13624500363) (lf 4094107697) (lf 8121131061) (lf 13624500363)) (node (lf 963870385950048390) (lf 114363102478534) (lf 3277107) (lf 963870385950048390)) (node (lf 127005338443943) (lf 1540279456911474710) (lf 3416479) (lf 127005338443943)) (node (lf 97318524526737) (lf 123709823844512) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 113809185431691) (lf 12027736550504451858438) (lf 136905574121656) (lf 113809185431691)) (node (lf 1286173) (lf 132505178595533) (lf 3342661) (lf 1286173)) (node (lf 12416524455) (lf 66526426882073) (lf 131951059927056) (lf 12416524455)) (node (lf 12081062034) (lf 62129454243913) (lf 12081062034) (lf 12081062034)))) (node (node (node (lf 9597689991) (lf 101167352135830) (lf 1941613) (lf 9597689991)) (node (lf 14161191059) (lf 15638012103) (lf 3260675) (lf 14161191059)) (node (lf 270353) (lf 696403) (lf 3440993) (lf 270353)) (node (lf 15906218155) (lf 136904298930329) (lf 131953073193006) (lf 15906218155))) (node (node (lf 5033287691) (lf 136901614297241) (lf 132507057660081) (lf 5033287691)) (node (lf 3691175955) (lf 15906480331) (lf 3195173) (lf 3691175955)) (node (lf 123156108083344) (lf 14832804051) (lf 3482023) (lf 123156108083344)) (node (lf 96218677297294) (lf 15101305037) (lf 123159664394326) (lf 96218677297294))) (node (node (lf 112711552966797) (lf 1441222253261226016) (lf 136355885252788) (lf 112711552966797)) (node (lf 101715631349897) (lf 1712209) (lf 3277117) (lf 101715631349897)) (node (lf 127005875364007) (lf 119311441748119) (lf 3441023) (lf 127005875364007)) (node (lf 132503030849681) (lf 1892455) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 113811198697607) (lf 127008023060679) (lf 1121530463204868280) (lf 113811198697607)) (node (lf 8117414155484147122316) (lf 114912858284177) (lf 3359055) (lf 8117414155484147122316)) (node (lf 15637881001) (lf 53332287234073) (lf 1245208) (lf 15637881001)) (node (lf 4094107701) (lf 66528037642313) (lf 4094107701) (lf 4094107701))))) (node (node (node (node (lf 1204359) (lf 12685090997) (lf 136904835915977) (lf 1204359)) (node (lf 114910844559497) (lf 963883583378350214) (lf 16443613405) (lf 114910844559497)) (node (lf 157232310468630) (lf 123709085556881) (lf 3539279) (lf 157232310468630)) (node (lf 3154468875) (lf 123709622509769) (lf 131951596797976) (lf 3154468875))) (node (node (lf 13355835527) (lf 3825655849) (lf 16175177901) (lf 13355835527)) (node (lf 14161240211) (lf 8560262142083443769480) (lf 3514795) (lf 14161240211)) (node (lf 6509830173) (lf 117661972979858) (lf 3424615) (lf 6509830173)) (node (lf 1433647) (lf 6241738779) (lf 136351656640566) (lf 1433647))) (node (node (lf 10403029131) (lf 1116994424494424216) (lf 132506722107568) (lf 10403029131)) (node (lf 118207768879251) (lf 8707854109071898132620) (lf 3162411) (lf 118207768879251)) (node (lf 1482925) (lf 14564368533) (lf 3309941) (lf 1482925)) (node (lf 7583703087) (lf 53332555800657) (lf 131956428636256) (lf 7583703087))) (node (node (lf 43433863553039) (lf 14228750536) (lf 13872528070710125068344) (lf 43433863553039)) (node (lf 1269787) (lf 62128917192783) (lf 3506497) (lf 1269787)) (node (lf 1035927981128999046) (lf 118761685827734) (lf 85771570872336) (lf 1035927981128999046)) (node (lf 1080961229026295952) (lf 128108608413863) (lf 1080961229026295952) (lf 1080961229026295952)))) (node (node (node (lf 1006706695) (lf 31339772796967) (lf 1080992019110232232) (lf 1006706695)) (node (lf 1204243) (lf 5973286983) (lf 8658034785) (lf 1204243)) (node (lf 2214830105) (lf 132505178546321) (lf 3473751) (lf 2214830105)) (node (lf 1417261) (lf 119311441666201) (lf 113260167282716) (lf 1417261))) (node (node (lf 92919001391241) (lf 3825639449) (lf 62129722499121) (lf 92919001391241)) (node (lf 954862087250813074) (lf 614411) (lf 3359007) (lf 954862087250813074)) (node (lf 88521223381137) (lf 5973385299) (lf 3441003) (lf 88521223381137)) (node (lf 1360113478899417102) (lf 190221015138330) (lf 1884262) (lf 1360113478899417102))) (node (node (lf 13624270987) (lf 1423171020843745308) (lf 203417436569650) (lf 13624270987)) (node (lf 118209782145159) (lf 1504246261309030414) (lf 3506479) (lf 118209782145159)) (node (lf 56628540203047) (lf 1761367) (lf 3449251) (lf 56628540203047)) (node (lf 7583703081) (lf 123709890961617) (lf 7583703081) (lf 7583703081))) (node (node (lf 5301723143) (lf 56630151012359) (lf 136905641107641) (lf 5301723143)) (node (lf 10470252690) (lf 62128917192777) (lf 3195205) (lf 10470252690)) (node (lf 3288670217) (lf 53332287348809) (lf 117657408552976) (lf 3288670217)) (node (lf 3691405331) (lf 15503769766) (lf 3691405331) (lf 3691405331)))) (node (node (node (lf 2617434119) (lf 1396146674501730326) (lf 199018853187626) (lf 2617434119)) (node (lf 5570224147) (lf 5436416009) (lf 1056865) (lf 5570224147)) (node (lf 2214797329) (lf 8855378520966094717072) (lf 3490139) (lf 2214797329)) (node (lf 4094042157) (lf 136903762026649) (lf 131951865233436) (lf 4094042157))) (node (node (lf 1138699) (lf 8120639513) (lf 13577380161131920359472) (lf 1138699)) (node (lf 3691192343) (lf 6241787981) (lf 3490079) (lf 3691192343)) (node (lf 88521156264080) (lf 7852499029) (lf 3285391) (lf 88521156264080)) (node (lf 96768768688294) (lf 6510321693) (lf 126457662455886) (lf 96768768688294))) (node (node (lf 86321394720907) (lf 4094042145) (lf 1675405039931916340) (lf 86321394720907)) (node (lf 84628054252200188107210772) (lf 114363102478478) (lf 3326259) (lf 84628054252200188107210772)) (node (lf 100616656707719) (lf 1540279456911376406) (lf 3359103) (lf 100616656707719)) (node (lf 132503030849709) (lf 123709823778976) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 113809185431687) (lf 118211393167559) (lf 136905573990584) (lf 113809185431687)) (node (lf 8117288054694580748428) (lf 114912858316945) (lf 3162439) (lf 8117288054694580748428)) (node (lf 15637749927) (lf 66526963769429) (lf 136349106503696) (lf 15637749927)) (node (lf 1482805) (lf 62129454243881) (lf 1482805) (lf 1482805)))) (node (node (node (lf 11208302727) (lf 101167352037526) (lf 7584194637) (lf 11208302727)) (node (lf 10403111059) (lf 14564335817) (lf 3293443) (lf 10403111059)) (node (lf 6509830161) (lf 712787) (lf 3473761) (lf 6509830161)) (node (lf 12685025453) (lf 136903761928345) (lf 1490998) (lf 12685025453))) (node (node (lf 2885902347) (lf 136901614280857) (lf 132506789224625) (lf 2885902347)) (node (lf 5838659603) (lf 14832771277) (lf 3260709) (lf 5838659603)) (node (lf 1008894837687255184) (lf 16443416787) (lf 3506545) (lf 1008894837687255184)) (node (lf 1450033) (lf 123709890863261) (lf 126458199326806) (lf 1450033))) (node (node (lf 918828891648401546) (lf 178126521466952) (lf 2039929) (lf 918828891648401546)) (node (lf 7969714099905612644488) (lf 53331750412365) (lf 3350935) (lf 7969714099905612644488)) (node (lf 127005338427527) (lf 119311441649815) (lf 3473791) (lf 127005338427527)) (node (lf 132503030833297) (lf 1612345848116297798) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 783705509597364358) (lf 127008023109831) (lf 2007277) (lf 783705509597364358)) (node (lf 8117414157133615890572) (lf 132506252353743) (lf 3408207) (lf 8117414157133615890572)) (node (lf 15637749897) (lf 66526963769369) (lf 113259898847256) (lf 15637749897)) (node (lf 4094074901) (lf 13282196226605859799080) (lf 4094074901) (lf 4094074901))))) (node (node (node (node (lf 1204363) (lf 12416622741) (lf 136904835915945) (lf 1204363)) (node (lf 114910844690577) (lf 1035941177416278150) (lf 134156258083004) (lf 114910844690577)) (node (lf 157232310468622) (lf 132505178579089) (lf 3359063) (lf 157232310468622)) (node (lf 1342097980676988938) (lf 136904298930391) (lf 136349643374616) (lf 1342097980676988938))) (node (node (lf 11208417415) (lf 3825655833) (lf 132507057627309) (lf 11208417415)) (node (lf 14161436819) (lf 1663051) (lf 3547567) (lf 14161436819)) (node (lf 53328528744465) (lf 14228807826) (lf 3457383) (lf 53328528744465)) (node (lf 26941189349415) (lf 190221686292554) (lf 1687630) (lf 26941189349415))) (node (node (lf 13624254603) (lf 1548349) (lf 1085497268139327664) (lf 13624254603)) (node (lf 100615582834823) (lf 1695823) (lf 3244331) (lf 100615582834823)) (node (lf 12081004712) (lf 16443482325) (lf 3252619) (lf 12081004712)) (node (lf 3288702993) (lf 12987084341976316444704) (lf 136354475212896) (lf 3288702993))) (node (node (lf 3154239499) (lf 1630279) (lf 13872528070709319761976) (lf 3154239499)) (node (lf 237595) (lf 53331750412305) (lf 3522881) (lf 237595)) (node (lf 1035927981531652230) (lf 118211594469526) (lf 100065222246416) (lf 1035927981531652230)) (node (lf 1080961228892078224) (lf 15571148998) (lf 1080961228892078224) (lf 1080961228892078224)))) (node (node (node (lf 1543626759) (lf 30239992635415) (lf 1117020816129196200) (lf 1543626759)) (node (lf 1812111379) (lf 7047028807) (lf 1056889) (lf 1812111379)) (node (lf 2214830097) (lf 132506252353681) (lf 3490135) (lf 2214830097)) (node (lf 3288703019) (lf 136903762043033) (lf 117658213859356) (lf 3288703019))) (node (node (lf 756688309946753158) (lf 8120639541) (lf 62129454063665) (lf 756688309946753158)) (node (lf 1237015) (lf 113813212455051) (lf 3408159) (lf 1237015)) (node (lf 123705863938201) (lf 6241820755) (lf 3457387) (lf 123705863938201)) (node (lf 1360113478899384334) (lf 1810525) (lf 1966192) (lf 1360113478899384334))) (node (node (lf 11476885643) (lf 12685058205) (lf 203416228479026) (lf 11476885643)) (node (lf 819738705199775878) (lf 1504245711217672206) (lf 3522863) (lf 819738705199775878)) (node (lf 10846928735012546469894) (lf 48934106488855) (lf 3187075) (lf 10846928735012546469894)) (node (lf 7583703057) (lf 123709622460577) (lf 7583703057) (lf 7583703057))) (node (node (lf 5301985295) (lf 12027664488512367419398) (lf 136904835801273) (lf 5301985295)) (node (lf 10470252682) (lf 62128917192721) (lf 3227973) (lf 10470252682)) (node (lf 7046897705) (lf 66526963769431) (lf 123154966773776) (lf 7046897705)) (node (lf 1378131176279400466) (lf 1908841) (lf 1378131176279400466) (lf 1378131176279400466)))) (node (node (node (lf 4764917767) (lf 101717107859607) (lf 199018852991018) (lf 4764917767)) (node (lf 10134659219) (lf 14027399367) (lf 3162371) (lf 10134659219)) (node (lf 270361) (lf 8855446076609772716176) (lf 3318163) (lf 270361)) (node (lf 7315365933) (lf 136904298930377) (lf 136349911810076) (lf 7315365933))) (node (node (lf 1812062219) (lf 136901614297269) (lf 132507057856721) (lf 1812062219)) (node (lf 5838675991) (lf 14027432139) (lf 3522847) (lf 5838675991)) (node (lf 123156108116120) (lf 6241820693) (lf 3375473) (lf 123156108116120)) (node (lf 96768768688270) (lf 15101305045) (lf 131955220676686) (lf 96768768688270))) (node (node (lf 95118293082253) (lf 1441222253529727008) (lf 16712114389) (lf 95118293082253)) (node (lf 84628054252200188107210760) (lf 114363102445710) (lf 3359031) (lf 84628054252200188107210760)) (node (lf 127005875314855) (lf 1540278906820018198) (lf 3383707) (lf 127005875314855)) (node (lf 97318524493969) (lf 123709555343520) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 113811198713999) (lf 127007486189767) (lf 1121530463204868280) (lf 113811198713999)) (node (lf 8117414157133615939732) (lf 123709085573321) (lf 3211591) (lf 8117414157133615939732)) (node (lf 12416589993) (lf 53332287332377) (lf 85772107743256) (lf 12416589993)) (node (lf 4094074931) (lf 66527500755017) (lf 4094074931) (lf 4094074931)))) (node (node (node (lf 13355786375) (lf 100617260679318) (lf 7584194605) (lf 13355786375)) (node (lf 12013723795) (lf 15638077641) (lf 3326211) (lf 12013723795)) (node (lf 794657) (lf 679955) (lf 3490145) (lf 794657)) (node (lf 11879686285) (lf 9150593986187843240136) (lf 117659958689846) (lf 11879686285))) (node (node (lf 5033385995) (lf 136901614182553) (lf 132506990739664) (lf 5033385995)) (node (lf 3691175943) (lf 15906513101) (lf 3309861) (lf 3691175943)) (node (lf 160532187676712) (lf 14295916693) (lf 3391859) (lf 160532187676712)) (node (lf 3288719405) (lf 15101304989) (lf 131955757547606) (lf 3288719405))) (node (node (lf 1171471) (lf 1679561) (lf 66527500640313) (lf 1171471)) (node (lf 7969822186296669536392) (lf 62127843434573) (lf 3375425) (lf 7969822186296669536392)) (node (lf 127005875298439) (lf 118211661586583) (lf 3506559) (lf 127005875298439)) (node (lf 132503030800529) (lf 1612345848116297766) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 927820697673220230) (lf 118211393151111) (lf 2007261) (lf 927820697673220230)) (node (lf 2214813719) (lf 123709085573265) (lf 3440975) (lf 2214813719)) (node (lf 8560118009301034123400) (lf 123709622509781) (lf 117657945423896) (lf 8560118009301034123400)) (node (lf 12416622771) (lf 136905372803303) (lf 12416622771) (lf 12416622771))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb522e6c29d04c9 0x12b22e7c2d9052e 0x155c26f44ad8aae 0x139e25384e68ba3) (w 0x12d412d84a509c9 0x174e2a6854a89cb 0x138612d846309c2 0xf2c2a5854d0a35)) (q (w 0x47c1e5451b88ca 0x11861f884608a97 0x1222256c4ad0a31 0x12d425285d58abe) (w 0x12222ecc1090baf 0x1524254c4a90aaa 0x17762ab85488bb7 0x122428c85570aa9))) (q (q (w 0x12fa2f0c3cb0bbf 0x97409f84f10a2e 0x13c62ed8464897f 0xf8c2f1c4a30a4d) (w 0x179e0b9821a8bcb 0x11822f4c0610ae1 0x177426b44618bb6 0x17760ba841089af)) (q (w 0x17322f5c02105ad 0x17be16b85ed856e 0xbd617a82fb04c9 0x6aa25bc4a7096d) (w 0x71412d45f1829a 0x122425385608be7 0x132c29d84b28beb 0xbbc09383ca8bef)))) (q (q (q (w 0x17be2f782d8824f 0x17e608f811b0add 0xf2c2fdc45f0869 0x137c28c853704b6) (w 0xa6c1f2840e8bfb 0xa1c17982648bff 0x2d40844601852e 0xce42f646038232)) (q (w 0x18160ad83e88bdb 0x147a303c38f08f1 0x14ec28046098a42 0x183618483d68c17) (w 0x140a307c4950b01 0x133626685038a42 0x16aa256c4ad0791 0xbdc1324611892a))) (q (q (w 0xf4c1eb83bb076e 0x185613e82d28c27 0xf522adc55b0911 0xe4c13283bb05e2) (w 0x136230bc6130732 0xedc13245f58bea 0x1c07646198776 0xbc413240ed81de)) (q (w 0x142e2a6850a81df 0x18761aa861b8962 0x141e2a485570a0d 0x132c30fc53b0ab9) (w 0x133a310c1af0912 0x142c27f44a7894e 0x188e0ad821e899f 0x11d2252c4a50969))))) (q (q (q (q (w 0x8a42e344b5871e 0x13ac12e46258b42 0x4fc25084c08c4f 0x13062ab84fa8943) (w 0x144a27dc3090c31 0x142628485578aa6 0x1864132830307a1 0x11d423c84570812)) (q (w 0x170624785c08c53 0x171a315c60b0965 0x422316c495091e 0x132e26584a30966) (w 0xb5c169804d00f9 0x18be30e810880fb 0x6ea27fc54d09fd 0x17442aa463182b6))) (q (q (w 0xf822aac48904b2 0x139408445d187e2 0x132e26581ae89cb 0x3ea300c6010889) (w 0xd8a319c3c304a2 0x103a31ac3830642 0x18de2218441053e 0x157a31cc20303e5)) (q (w 0xa84222455f8a42 0x128c29c463b853a 0x98413183168c7b 0x15062a68540862f) (w 0xb5c16c82b70561 0x5040a282428c7f 0x190e0bb81e08c83 0xb5a322c54908cd)))) (q (q (q (w 0x153c24b464785b6 0x4fc00084b90c93 0x6160c181850c97 0x229fc5530a7d) (w 0xa2224bc499092e 0xa416b4499852e 0x85426b84668c9b 0xb6424c82d489af)) (q (w 0x193e0cc818a8933 0x194611382290b0d 0x1912329c2f904c9 0x128c271464587e2) (w 0xd0c22d44a38a72 0x14be29d852e89c7 0x14aa29cc171036d 0xc0409e452b8aa6))) (q (q (w 0x195617c82d6827b 0x10fa21dc43b0851 0x6f422246578802 0x196e17e83d08cb3) (w 0x7142cd81c30ae5 0xa64143459b834a 0xb5a32ec36706c6 0x1534292465f8046)) (q (w 0x179e2f381628a9b 0xb52330c27d05b1 0xd0413246638092 0x199e0a281e68ccb) (w 0x103a2f6c5ed06c9 0x103e21f844302f2 0x992334c34304c9 0xd9a335c37f070a)))))) (q (q (q (q (q (w 0xe5c132466d84fe 0x19c60f4821e8cdf 0x992122c1410489 0x5040f146738676) (w 0x5ec20641e383ca 0x105a0f2c47108ea 0xbdc07744178a5e 0x179e2f3821e8ceb)) (q (w 0x974000864909d5 0x1926184826489d7 0x19de1eb82bd07a5 0x19e61ea829d07a5) (w 0x14f233dc05105b1 0x5ec23a453d8a42 0x2dc082467d88e2 0x12be2a984ae8cff))) (q (q (w 0x15622a9c5df078d 0x12241d386818aae 0x1a161c383628d07 0xf441e981310629) (w 0x1112343c26304c2 0x12bc289468987fe 0xe641c98264895f 0x6f41f784448a27)) (q (w 0x1a2e11a825b08ce 0x1922337c3910cdd 0x39c1d546498606 0x43c2bb468d8556) (w 0x9f41b3468f8ac6 0x14e629c81ba8d23 0x1222331c0510cc5 0x14f428f45598ab2)))) (q (q (q (w 0x14f62fa82128a3f 0x14ec2aec55d0911 0x14ee16785018a02 0x17622fac5d70209) (w 0x186c084469380c6 0x1874082469586a6 0x55c20183e88c3b 0x1a6617083ca8d2f)) (q (w 0x143a34dc17102c5 0x157e1aa84890abe 0x149a279c4f304b9 0x11c2293c4890c3e) (w 0x1484287461f886e 0x157e061855e8a1f 0xd8a26cc4e909b1 0xb4a274c3610052))) (q (q (w 0xb6234ec2d5004a 0xa1c1b0469f8042 0x1a7414446a189d2 0xb94219469d85a6) (w 0x1a961c381e48d47 0x58a353c38707a1 0x1aa610c821b004e 0xf42355c0c30209)) (q (w 0xfc41ee46ad8c3e 0xfa40b984788d5f 0x55c1f446b1880e 0x97235ac4070d67) (w 0xac14244ef89de 0xfb235bc3e707d2 0x17741f646b98502 0xffc23845dd87ce))))) (q (q (q (q (w 0x1af60ba840c8d77 0x145235fc3870d41 0x30c10945158a42 0x13fe27f85248427) (w 0xea2292c5df0791 0xb222efc4890d02 0x9f41b0468184d6 0x1b0e1ff843e8d83)) (q (w 0x152a362c063020d 0x31431a454b892a 0x18ce02d86328c6b 0x1a1a093c491024d) (w 0x123c2fe46878772 0x127624e80008bfb 0x224fc49f0001 0x12e409f40018936))) (q (q (w 0x12e625d813e8937 0x97209fc4bd027d 0x1584244425d89da 0x12ae29084aa8913) (w 0x131225dc54f09e9 0x154425c44bd8a9e 0x9762a8825c8973 0x2262c54709dd)) (q (w 0x14d409f40018a6a 0x127628b849c827f 0x127a26ac4dd09a9 0x5d42ff449f89ba) (w 0x10ee15f843a89bb 0x110a276c2ab0d01 0xfe425f44ef8586 0x2842f343f787ee)))) (q (q (q (w 0x12a426f44f5800a 0x119428383528a2f 0x141e211840e88cb 0xac2290c1cf0865) (w 0xb5c1698535809a 0x30405e849e8a8f 0x154628b825a8a9f 0xef4182813107a9)) (q (w 0x179e0b882188ac3 0x95a232c0b908c9 0xa2416b45ff8a2e 0xac4340c04d0006) (w 0xd92364c69d0d8f 0x8c00446cb815e 0x119611584648d9b 0x1432367c4510895))) (q (q (w 0xf641a884130a5e 0x1b4618e82ab04d6 0x9c2026c04d0011 0x10d227cc49f09f2) (w 0x13d2251c25b0946 0x26405644f5814e 0x10fa056c0fd01f2 0xaac34146d387de)) (q (w 0x104c0c984208d07 0xf041e182648843 0xd8405083268dab 0x10041f346d786ca) (w 0x1b6e13d83e68db3 0x1b7614d8297087d 0x1b7e221829f0881 0x14a2370c26706c9))))))) (q (q (q (q (q (q (w 0xa6c1f446e38942 0x1b4c1ee46e587da 0xa0e14183648da7 0xd42373c64907a9) (w 0xdfc1e946e984d6 0xa5c36b46eb8dce 0x9ec36b46ed84c2 0x18ac165427b84c2)) (q (w 0xf9c01581608ddf 0x7fc0f946f187d2 0x992379c21f043a 0xe0413246f58812) (w 0x10141f346f78716 0x1b6e20286da8df3 0x1bee1f382990d6d 0xe761ce839504c9))) (q (q (w 0x17361a082bd0b99 0x872367c6cf08e1 0x11ca1f2c36507ca 0x61a37ec459046e) (w 0x112a24dc49b097a 0x139237fc55b0a82 0x8e423c44e580c6 0x1a9a381c4070e03)) (q (w 0x51a382c2b70572 0x1112383c24f04a2 0xc74374470985b6 0x1c2e0ee84468dd3) (w 0xea2386c0b50209 0xf9a07fc35301fe 0xa6434e470f84fa 0xf641ee471185a6)))) (q (q (q (w 0x74425c84d08e27 0x9fc2f5836483a3 0x98422b81e489a3 0x1c5622b82648bd7) (w 0xb5a38bc1cd0941 0x9f430a84d1009a 0xa400f80de8e33 0x5c138401f8512)) (q (w 0xd92138c35306a2 0x1b0413e87190142 0x98413a86d68e33 0x1c7602582d48e37) (w 0x1c5a12ec25d09ed 0x52c1ef44f78392 0x30c084414b87f2 0x199615c86648e2f))) (q (q (w 0x194a38fc0cb06c5 0x5dc222465385e6 0x185429a82d68e43 0x98c1cf453584fa) (w 0xae4339439f84be 0x176e2ed84668ce7 0xf2a269c4d303dd 0xffc38747238a3e)) (q (w 0xa4e14983dc8e4b 0xc9a35cc15f0d71 0xa842ee47278672 0xab424f472987ce) (w 0x101c11f8478855b 0x1be613b86f8880f 0x96a395c17102c1 0x137c1e58467085e))))) (q (q (q (q (w 0x156c25486090ba6 0x147c21a44678baa 0x1cb618e83528a3f 0x1a52397c31d06a1) (w 0x191234ac0b7063a 0x14241ab46458952 0xa642a34509874e 0x1354279473184be)) (q (w 0x11c20f7c1f903de 0x116423a41f9890a 0xf541cb861889ab 0xb0c21f473387ae) (w 0xbc433742c384ca 0x1cde234843e8e6b 0x9c39cc0a10011 0x1cf613f83648e77))) (q (q (w 0x154a2d2c2350b49 0x3ac24e473f86fa 0xee4132474181d2 0x1d161e88743877a) (w 0x1cae01181b10e55 0xb623a3c1d5036d 0x5940dd474980f2 0x193c0dd474b8a72)) (q (w 0x2dc317464f8372 0x1d3617f83d48c5f 0x3f23a7c4950ba9 0x110a04cc0f90132) (w 0x39c0834751833a 0x1b4e2f186d28ea7 0x1d5613f807505ad 0x1cee1b0873b06c9)))) (q (q (q (w 0x1d5e0a081d50c6d 0x223acc43d036d 0x17b416b475b813e 0x1d760c8864a8bdb) (w 0x5823afc15b0439 0x5861f383ed02ea 0x9fc336833906c9 0x1d8613e83ec84ff)) (q (w 0x86a0b0c27d02c1 0x58c0a1817303e6 0x97413747638de6 0x19842f6869084df) (w 0xd642f745ed84fa 0x81412043598672 0xfb2330c4750cfa 0x1952012c023004a))) (q (q (w 0xffc1f4427984f2 0xf5c1dc86748cab 0x19941ea469187a6 0x184c39a87328ecb) (w 0x1da613b86188ecf 0xac2338c1490ce1 0xa6c144476b8572 0xa6614c82888edb)) (q (w 0x15aa3b7c409087d 0xb323b8c06f00c2 0x1bc2ec477384d6 0x1dde06183528eeb) (w 0x13260c3849d0991 0x6dc0da80490d99 0x1de619d83268d9b 0xfb2142c6e50509)))))) (q (q (q (q (q (w 0x10943ab477b84ce 0xb9c17785b68efb 0x1e0632484448eff 0x1e0e2d583b50b15) (w 0x6e23c2c2ab0591 0x9920aec02502ba 0x6e2182c3050616 0x1af23c3c021004e)) (q (w 0x1e2623984750542 0xf22189c2630625 0xfc4218478b85ca 0xd4426782c88863) (w 0x133e1ff844086a3 0xf42390c40b0e41 0x814239478d8c92 0xeaa3c7c459090e))) (q (q (w 0xc3413247918556 0x1e5627f83dc8f27 0xc9c36b8005050d 0x5ec15084108f2f) (w 0x13340d7479988de 0x11961b98464899b 0x3c23cdc40504c9 0x1dc16a479d80a2)) (q (w 0xae42a3479f85fe 0x121a3d0c69d0512 0x15423d1c6d504a2 0x4a60948495044e) (w 0x17961ec85e50ab9 0x1e962d883730af5 0x7ca3d3c29f0821 0x10323d4c203014e)))) (q (q (q (w 0xc523acc29f0eb2 0x8623d5c26104c6 0x12c0da42038406 0x86404f81f28097) (w 0x10a4243409f843a 0x6e2214c263076e 0x144c306404b8096 0xc3c3b847ad84be)) (q (w 0x1d6416b47af85fa 0xac42e747598eda 0x43438645cf84be 0x1ec633583d68e1b) (w 0x1ece2798067093d 0x1de221dc1a10875 0xbe43b74779814a 0x1bb614e86ec85f3))) (q (q (w 0x1e2a398c29d0e61 0x122c230476f8922 0x1a2e247868a88c3 0x1d621c5c38b0e35) (w 0x56437945398a72 0x1e2e1ec83de8eb3 0x62a25fc41d097d 0x66e0da804b0336)) (q (w 0x1ed602f81490371 0x1ede0f9800502c5 0x18da143c28706c9 0x1e223dcc15b02a2) (w 0x173c144478982b6 0xfa437284108b9f 0x1eee261814e8823 0x1ef62b782e90b65))))) (q (q (q (q (w 0x16ea142c28507d9 0xaac20c47bf8e5a 0x12c010807e8f83 0xaac37747c38372) (w 0xca081c1030ddf 0x32410d40338546 0x136e09f84da8f8b 0x872231c3f108c5)) (q (w 0x13dc27947c78052 0x1f2e1b9872c8f93 0x1f3614f829d08f1 0x86a3ddc4b90f75) (w 0x2e426b47cf8196 0x8621b9c22b06e6 0xffc37844d783e2 0x30c05a857e8fa3))) (q (q (w 0x1f5624685248fa7 0x16ac2bd848d0e7d 0x3dc022805c8e7f 0x12342f0405d81fa) (w 0x8c0c581b68faf 0x39c2c547d98006 0x15ec05b85a88fb7 0x15e405b859e8fbb)) (q (w 0x4642b7459f8fa6 0x53426547d3822a 0x15a42d680b500c2 0x30c10a44cb8af6) (w 0x1f860e282588fbf 0x16ca3f1c4590c59 0xaac16547e580de 0x124c24785ca8fcf)))) (q (q (q (w 0x1fa611485508b97 0x3e2122c1450489 0xde434c47eb875e 0x1fb6063821c8d33) (w 0x10521fdc3fb09e5 0x1e40db44158a5e 0x9601282848fdf 0x11d23f8c3ff08e5)) (q (w 0xc3c22147f38736 0x1fde08f85fe8feb 0xc123fcc2ff07ad 0x144c1eb83d30772) (w 0x16ec2b6858f0ac2 0x42c08f811b0222 0x6e22b6c1170afe 0x5240d9457f80be))) (q (q (w 0x163e18283d68367 0x144a2ddc0bf092d 0x2a406947fb85e2 0x1f2617587c88ffb) (w 0x11ea3ffc33108a9 0xf4a400c23f0816 0x3f2401c6e70722 0xe4c1824345868a)) (q (w 0x10fa402c3d307aa 0x4cc1eb48078902 0xf8c14783fc9013 0x2ec2dd480b87be) (w 0x19d433783d68177 0x19ba2ddc3b9077a 0xef61ea83d7077a 0x113a406c4570ca5)))))))) (q (q (q (q (q (q (q (w 0x12723ffc44d0ffe 0x111224ec06b00ce 0x18641e9480f85fa 0x1fde24a87f69023) (w 0x110c22284270de9 0x1bd61838792884f 0x1e1c3ad4793884e 0x56c3af82190096)) (q (w 0x1e1e1ec844e8eb7 0x12e025818b0369 0x11d2208c15b0821 0x1bf422c840d0542) (w 0x5ee0bd86b29027 0x1ace07e834908b5 0x202a40ac1c50aa9 0xef240bc4a10a52))) (q (q (w 0x27a40cc2ff0262 0x19bc1e9481b82a2 0x20160998804903b 0x6a440fc1b90b31) (w 0x6a60de805f0292 0x9320e5c1cb04b5 0x136e0fb824d89b6 0x68e0d1819d099d)) (q (w 0x15ca151c2a30061 0x15ce3bf856b05ca 0xc0420581df0889 0x19442d285788eff) (w 0x2dc03781088af3 0x116411e84748b4b 0x18860a686209043 0x1eca378c1710de1)))) (q (q (q (w 0xc7c19682b300d6 0x12dc1d483ab0ea6 0x12242a985570522 0x39c1da85590a4a) (w 0x143c1d183528523 0xcb62ea85530bea 0x1c221d1c2e50bc1 0x714351470987de)) (q (w 0x1ece11084788d47 0x27a411c7750b4d 0xffc23c415782ae 0x209e2528752904b) (w 0x14942ab82b30755 0x3d2159c3b30ab2 0x7143f4482980b2 0x65c126482b891e))) (q (q (w 0x20562498814905b 0x4ae092812b0ac9 0x1dea417c24f028d 0x108c361477b8292) (w 0x1a361da868c9063 0x51a07fc31d01fd 0x1a342c548338332 0x20d60a6878a8d1b)) (q (w 0x16b42d784630b61 0xed4256875288c7 0x20de03785a6895b 0xcb2087c10f0b21) (w 0x16c2196c371016e 0x8dc26a437d86fa 0xdf61be857a89ab 0x47608e81190ac5))))) (q (q (q (q (w 0x12be08384af0f21 0x20e610b835f07d9 0x20ee08480610ad1 0x9f4394827b0bb9) (w 0x55e0a181568e53 0x9f4360833d0dad 0x20fe13e8364907b 0x17ba420c8370211)) (q (w 0xaec2a3484384fa 0x211613e86150886 0x27a423c02b02c5 0x181a3dbc6a90f6e) (w 0x37a1f2c0c907ca 0xdc42d44849867e 0x1942dc43718af6 0x5f401940658aea))) (q (q (w 0x17ce24985f28067 0x146a218c48b0861 0x123434c448b891a 0x1a6624986a28a37) (w 0x1e4a351c48f0fd1 0x44c256479383ba 0x44e0898290895b 0x110a148c2610625)) (q (w 0x1e942d44313884a 0xee41a283d28f4b 0x43408a8564868b 0xe4c373410d8d1e) (w 0x1dca1c9c3d3022b 0xdbc2d543b985d2 0x4269468f8b52 0x4ac087856e8003)))) (q (q (q (w 0x4ae0ba804a821f 0x5d61ef801904dd 0x1b2a081c0e70205 0x10424d426f84ce) (w 0x134e0a1881a8083 0x162c2b480610ea5 0x179e2f386a88adf 0x1742354c68f0b61)) (q (w 0xf8a365c2670292 0xc64133844f0ce2 0x4da1f1c36306ca 0x226045808900aa) (w 0x1bca045c1c50355 0x10d209bc21f014e 0xd8c2d441ab8e46 0x1d8a338c36906de))) (q (q (w 0x65c21846e7815e 0x13cc27b84a10aaa 0x1184119822f066a 0xcd625485370c8a) (w 0x154c17582ed0b5a 0x3241be44618fae 0x17440a486f289ef 0x13dc1b282670b5a)) (q (w 0x11841b4836f0b52 0x11862ad854d000e 0x154c17582ed0669 0x2bc2fa42eb8fae) (w 0xd943658136866b 0x16a400480cb0ce2 0x1534175836906de 0x47c23085ad0ab6)))))) (q (q (q (q (q (w 0xa1a175c5b10b5e 0xa1e19382610672 0x30405e826909d5 0x1c72134c72d0e5e) (w 0xc743c3433980a6 0x96c0de860088c3 0x1b9c39645178a2e 0xdbc2ea850f000e)) (q (w 0x1a2c2bd45d18b52 0x137c2ad85d30192 0x174e3eb82db0952 0x180600382eb0ec6) (w 0x174430084f70ec5 0xa1c32e45d1800e 0x17542878268850f 0xd42a983b30762))) (q (q (w 0x18062d4836f0b5a 0x80407d85e50b25 0x91c110821b03e6 0x99c0de855504b6) (w 0xb5416b81b7008e 0x1bcc03c83390292 0xed416d85d3050e 0x1c2a987d7075e)) (q (w 0x80625484df0c02 0x7d43ea83b307ed 0x62419c814705b6 0x96c0de8195036e) (w 0x15341f0845f0fee 0xdd425484df0ab6 0x8cc0e543e180f2 0x5441f085ac8397)))) (q (q (q (w 0xa1c37982670292 0x8041b484f706ca 0x17441758601000e 0xf8628382648403) (w 0x113c37f828b03dd 0x1754287831d0e5e 0x2341ec855b0a82 0x103a046c5ad0012)) (q (w 0x151c169825f0576 0xec41d9808c83df 0x23610585530bc2 0xfde10085a906de) (w 0x15ec31a838d07c1 0x150416d83e30d16 0x178426f85490a9a 0x16b41ec84a90ab6))) (q (q (w 0xe3617580090196 0xfda1f1c65904b5 0xf821c6c201071a 0x145a207c26305e6) (w 0x4dc3e784dd0442 0x19c41b28321014e 0x24065838d06d2 0x29e175820107ee)) (q (w 0x9a41d682ab0b69 0x16a41d88499063a 0x12401a879d01ca 0x145428780a701e2) (w 0x154c2f082b50baa 0xb542e98286806b 0x3c4024879d05d6 0xd42f082db014e))))) (q (q (q (q (w 0x10ec1278486806b 0x5443be86cd028e 0xcf402786f30ec6 0xa1c3bc83270cc6) (w 0x16a407283350ce2 0xd407880ed06de 0x23201ac2eb014e 0x2740528671000e)) (q (w 0x13e2d480a7006a 0x87c11084dd07c5 0x178426f82db0f9e 0x19c405182eb0952) (w 0x294027809d06ce 0x17201ac0a7006a 0x47c01a404f8276 0x1761ec87c0806b))) (q (q (w 0x193a046c0350b61 0x15f203dc15900f6 0xc9c33640a3822e 0x1c6a053c27f000a) (w 0x11fc2384159870a 0xdfc1c283e08403 0x11d2127c2fd070e 0x9a636087291072)) (q (w 0x14d20abc17b02ad 0x18620bdc6150572 0x9d430c415982b2 0xa1e00182b084ff) (w 0x121a19ac3ff0df5 0xa5c1b0438d8c3e 0xfde0cd844287c7 0x10ee08d81110ac9)))) (q (q (q (w 0x73c05a822709c9 0x4bc098857b0ad2 0x1f4c2c0445f8216 0x47c2d9411d823a) (w 0x139608b857689bb 0x1c02277c2bd09dd 0x8ec3e244f78816 0x139608884e48a2f)) (q (w 0x16e22b2c30b1011 0x4442c84577891e 0xe1430c4591823e 0x16ce2bc825a8b27) (w 0x16d619d83410d41 0x10ea2dcc0630ad1 0x174608583d7061e 0x16d635085b50f2d))) (q (q (w 0x8540de805f0365 0x12dc26c825b0212 0x209c2ea41b389ce 0x1a7415d86c68ba7) (w 0x1872300c2fd0886 0x132c2ce4615816e 0xb5c01587c68997 0x9ac3ca82ce8c3b)) (q (w 0x1a74001876a8c3f 0x186c1ab46458f42 0x19663ed81048c37 0xb3232ec0630211) (w 0x15407a426f84de 0xddc1bd84f280ab 0x19b610482408cc7 0x1662338c3031061))))))) (q (q (q (q (q (q (w 0x95c11081bd0eb6 0x11d2365c2590fc2 0xb5a101c2370406 0x7c43e746cd80e6) (w 0x1b9e066873c83e3 0xf22380c06f0599 0x127a16ec2dd0766 0x5dc269449f8162)) (q (w 0xc00380d08e3b 0xcdc04784ea81a3 0x540b5875c866f 0x6bc0d68091007a) (w 0x12dc2538109020e 0x10943a8401583f6 0x5ae22b86ba8123 0x6b636181a10d11))) (q (q (w 0x139c12d801504b1 0x3540478104802b 0x56c1f6408f8162 0x1c8e287872e84b3) (w 0xb1239ec31d0759 0x196a162c2af08fe 0x1f8c0a3415982b2 0x10243a8c42508e2)) (q (w 0x564308475385f2 0xb5c02682d282b3 0xd841b280a109a2 0x125424985c48ebb) (w 0x1d8c33a875c8ec7 0x1d8c33a83d104fe 0x514214427f82b2 0x19f413482410cc2)))) (q (q (q (w 0x184c22b847501b2 0x172c2f5883f0ec6 0x9a613f815982b2 0x184213fc09103c1) (w 0xfb2330c269070e 0x138c243475d8362 0x1d740f081450122 0x108c221843f0806)) (q (w 0x1864132827d1086 0xbf41bf838507c2 0x9a4330862d0b96 0x9a624785b083c3) (w 0x186436e865703dd 0x18b42e5865b05fa 0x172c316865b0902 0xe1622b847083df))) (q (q (w 0x170a1f0c2fd0c21 0x1da42a34657892a 0x108c20486c88cc3 0x1b262218689088a) (w 0x1d760488205028d 0x10e42358645090d 0x1916364840907fe 0x1d743228751087d)) (q (w 0x7bc1f0872103c2 0xbe420481f88ea3 0x7bc3a8865b0c32 0x168624a85a08ea3) (w 0x18423b4c43908f1 0x1a0415882b907a2 0x1da417c86c30d3a 0x7841f086c90ea2))))) (q (q (q (q (w 0xa6c2a341ef83de 0x124c2d742f988e2 0x11ea0f7c1ef07c3 0x1d7223dc7e3047a) (w 0x7ba390c62d0e42 0x19c413247518e62 0x184417e83910d3a 0x9a40f081ef0ea2)) (q (w 0x1da607787628ebb 0xb54133805f0c5d 0x16fc2c2810b05a6 0xe6c3b487330926) (w 0x1d742e587630722 0x1d440f7836903c2 0x102c13f84868c5f 0x108c364843f08d2))) (q (q (w 0x9fe0f781e105e6 0x172c17e840f0d8d 0x18bc3a881e10c5a 0x1a5602f8694881f) (w 0x7540ec882f0269 0x121c0f0840f0d92 0xe6c13f843f08d2 0xaec39987510cca)) (q (w 0x18bc20781ef0cde 0xe4407784930b5e 0x1844207875103de 0x786249859481df) (w 0x7bc337867107c1 0x3be308826901de 0x16fa0f7c4930b09 0x1a542f7427f8926)))) (q (q (q (w 0x39c13f861504ce 0x19bc33881e103de 0xf441b483870722 0xf5409981310216) (w 0x142c39642bb81de 0x39c085867f0962 0x7bc05b813103c2 0xe1c13f80ef0266)) (q (w 0xbfc3b141e186d2 0xb5a0f7c0ef0602 0x9fe22186dd0106 0x172c0f781e10e65) (w 0xbe430c41e18ec6 0x7841e8847f0776 0x7860f785cb0ec6 0x18443fc827f0c31))) (q (q (w 0x7840f780ef0902 0x11d4390848684ff 0x110c0ee81470fc6 0x9fc1e8862d0efe) (w 0xbe60f080ef03de 0x11c423a81590c89 0x108c241847d04ca 0x18b43bf875305f2)) (q (w 0x7bc077827f07a2 0xa1c388415983c2 0x9fe2a386f70532 0xd5428884b70cb1) (w 0x1401486f30b3e 0xb5c1338299108e 0x18040ef81db0106 0x1cc41b4824f0b52)))))) (q (q (q (q (q (w 0x42c0f0880502b2 0x18440f783d50262 0xaec13440ef81de 0x3be0f7861101de) (w 0x1cc407786190c21 0x1b4c28640ef82b2 0x9ac36886e90836 0x1e3c0a3415987b2)) (q (w 0xb2c27f83de83c3 0x6dc0da805f0292 0xf7c3da82ca836b 0x14b4298854d0a06) (w 0x7be15583d90f82 0x1844077866f0aed 0x7bc0c081b4849f 0x17220c0c2ab07b2))) (q (q (w 0x6d6308848f0cde 0xc0c12782db0301 0xffc13441ef8c22 0x11041f781ef036a) (w 0x6d20f7c6110606 0xaac37d835104d6 0x15dc33585a9063a 0xc0c16d836901de)) (q (w 0x7540ec81e10c22 0x18441e681ef087a 0x1844181866e83c3 0x10dc07786fa83df) (w 0x184418181e10cd6 0x6d436885c0850f 0x93c0f7866b050e 0xc0c1b481e10836)))) (q (q (q (w 0x133416541e18c22 0x123c2ba80650386 0x9ac0da83ed0292 0x170418e835104ce) (w 0xdfc1c8824f0556 0xc0c16d836901de 0x18440f08599061e 0x194324861080cb)) (q (w 0x159c351857480cb 0x3bc0ac85a6836b 0xe1c2d483350b5a 0x18441b480ef04d2) (w 0x1692032c3e100ca 0x4c41e94159822e 0x11f423841e1877e 0x93e13386d683df))) (q (q (w 0x2042143c46b013d 0x1e5c19142bb8c1a 0x10fa191c45705f3 0x192436143518c92) (w 0x11c4242835086ab 0xd461db86190812 0x15c41f7843d0301 0x192422b816b08e2)) (q (w 0xc3c3d7859900c6 0x18441a883d105b6 0x60613483e100ca 0x183a0fcc1f9088d) (w 0x9c3fe4351822e 0x181c0bf80e301c2 0x13dc0ef823f005a 0xb6c377402d8816))))) (q (q (q (q (w 0x16f42d183d10e2e 0x19427b81810cae 0x1622070c26907c2 0x168407383d3025e) (w 0x42438b81070b3e 0xf8403284f70302 0xaac167417f84d2 0x9ac0bf84b30c16)) (q (w 0x1ac42d480e10302 0xb3a070c06504d2 0x2d415581090c56 0x1e3430782670b42) (w 0x11e422b823f0dae 0x13dc0c080e10cfa 0x9a403283e10816 0x1bb40bb81f881c3))) (q (q (w 0x1ac420585b508f2 0xb6c377810882ff 0x5dc11f84470b3e 0x60433e8479090a) (w 0x3840bf84f70816 0x3bc03283e104d2 0x1644016835081c3 0x9a41f080650bf2)) (q (w 0x42c15d80e10216 0xb61f0806501c2 0x1941e983bf0ba1 0x1102070c10b07c2) (w 0x11ec0a3842503ba 0xb413483e100ca 0x5fe07083510bf2 0x10943d184570f25)))) (q (q (q (w 0x7e4410814683f3 0x16441a8817f0812 0xf8403280e10bf2 0x12ba070c02d04d2) (w 0x1e341d783bf0fb6 0x115c1db86ac82ff 0x1941f082690c22 0x604070861102fe)) (q (w 0x1b3a0bfc06507c2 0xb3c1f784fd0a7e 0xaac1ec826b0c3e 0x5ac1aa423f863a) (w 0x18440bf85ad06a3 0xd5603283e104d2 0x182c1e882db0595 0x41c25784b3075e))) (q (q (w 0xc2435f43cd8556 0x8fc1a883d10b52 0x1844077817f06aa 0x194134818107c2) (w 0x121c1848322847f 0xefc38383d1047e 0xd441e680e70b16 0x60403280ef02fe)) (q (w 0x9a430880e1005a 0x3bc2d3402d87c2 0x1be4132402d805a 0x169c32986c30846) (w 0x7bc21f406582d6 0x3be212814681c3 0x51a0bfc0e10816 0x15420c0c0e10816))))))))) (q (q (q (q (q (q (q (q (w 0x11ac24386190bf2 0x7be204802d0442 0x8fe22b82c504c9 0x6f411f81ef08e9) (w 0x24221819f03ba 0x10240bf81810122 0x1c7c32241ef81c2 0x110c34d809f09ea)) (q (w 0x3740858550847f 0x191406283630136 0x6f420582210482 0x132a06ec02d0886) (w 0x26c31980df021a 0x167204dc363014a 0x15ba086c5ad0c42 0x27404b85f90c66))) (q (q (w 0x99416b876d0136 0x37423a862908ae 0x1294204840b0062 0x1664086805f0baa) (w 0x7740ea81ef047e 0x6f40c0809101c2 0x25e016817f0886 0xb5c13387130bd1)) (q (w 0x156c2a6810d00be 0x3841f7802d0b32 0x110c0ea81dd037a 0x179a04dc17f0302) (w 0x13440ea80910c8a 0x1404d81f30886 0x3840bf8181012e 0x25e18e83a88123)))) (q (q (q (w 0x13e08e804f0add 0x224027409b80e6 0x242ea84a50136 0x196c1a585990642) (w 0xb424083f70d92 0x10e41028207028a 0x594204842304ca 0x116423a82370816)) (q (w 0x38404888210066 0x13e01685508067 0x121c0de86d509ca 0x191426880330886) (w 0x11d410282211042 0x384204809108b2 0x22601685d88067 0x1542048c31d06ad))) (q (q (w 0x17c044409b8442 0xce0328032813b 0x17e4032c02d0bfd 0xb425440dd848e) (w 0xb429285aa81c3 0xc0417e85f905b6 0x88406e410d8066 0xe3423a830105fa)) (q (w 0x95a06ec3af101a 0x374086411d805a 0xb429240338066 0x436001863e81bb) (w 0x128a0bfc0330b4d 0xa5c1f34181838a 0x18f42fd41ef8d6e 0x15620f9c55d0aa2))))) (q (q (q (q (w 0x81e2ab8205805a 0x14f211fc02d0ba9 0x143c1ab4269805a 0xc2601686fe858b) (w 0x1632190c50f047d 0x7142a841118222 0xd2e073870c8647 0x110a1aac02d0aa9)) (q (w 0x105c2ae43578602 0x1eb43a18392879b 0x414252823e8727 0x100e201844487c3) (w 0x11e2207c02d0aa5 0x157220bc4710cda 0x149c1ef44378a5e 0x18641cc856487bf))) (q (q (w 0xc8a234c8050873 0xb941e543238926 0xedc200878088d7 0x4bc1c944018c32) (w 0x11ee106880a8727 0x10fc0de83ef09c1 0x1cac16b447d8886 0xf3615583cc8903)) (q (w 0x1222241c5d7020d 0xae41694485805a 0xdac1b684f28573 0x12a628084ec86d7) (w 0x12be26f85490d15 0xb7e17182df09e5 0x156a171c02d0bc1 0x7f432544b1805a)))) (q (q (q (w 0x3540b6800d032a 0x42406b825b011e 0x6c06d802e811f 0xfac16b81730102) (w 0x9dc1eb8479054a 0x154200dc397080a 0x23c12b402f837a 0x32c06680088103)) (q (w 0x36e21b8418811f 0x1d920b6c2290b61 0x7f63fc82ff0732 0x18da12bc02d01b5) (w 0xc4213bc141084a 0x1bc16742a58d0e 0x47c08b8580859f 0xe5e01687748623))) (q (q (w 0x20721f5c3d90b85 0x10663a185610262 0x17aa21bc26b0121 0x1492259c6750e6a) (w 0xcf419344cb876a 0x13463938475099b 0x13862b987bd0b89 0x13d601681c50869)) (q (w 0xd0c31d86490741 0xd0e3f888250d12 0x12a1d0c66f08f1 0xb5a0a8c14702a2) (w 0x197a15bc2d9056e 0x18620b1c163108e 0xbf430983d50e62 0x102e205844489fb)))))) (q (q (q (q (q (w 0x111616386f70065 0x1f213cc07504f1 0x7142d744ff8d9a 0x14460aa81628a1b) (w 0x1f8200dc2f70035 0x124423545258926 0xd6246803488d7 0x185a1c2c3910709)) (q (w 0x123c0e543918266 0x149e340869c8397 0x13fa0d5c4910355 0x46419644ff8006) (w 0x128e24984a2865b 0xa92296c4930d95 0x125423342a584c2 0x606249818088cf))) (q (q (w 0xd223ec48f08f9 0x8dc409403588ba 0xe8e24883a2891f 0x44a152c2630549) (w 0x6f42bf4113891a 0xe9c07287ea891b 0xfac1ef40e5875a 0x1f9c2d343df8b86)) (q (w 0x3f2248c5030ee2 0x11607880ed008a 0x3b62bd82350b61 0x41a07ec22b09e1) (w 0x1c03f42358fb6 0x5b42ce4007800a 0x5b602f860280ff 0xce2022c04501ed)))) (q (q (q (w 0x173416140f785fa 0x76420542c38682 0xef418584188817 0x7f60fe879e8617) (w 0xa96182830f0549 0xefc0f086790cd1 0x19ac17f82a483c3 0x1cb2152c5610f62)) (q (w 0x1cdc24344198642 0x1fe224ac4230927 0x42c21d84e50736 0x119618e84648a5f) (w 0x1032298c23b0fe5 0x8d229ec29f087a 0xb424484b70b72 0x156608585538b4e))) (q (q (w 0x8840274565810e 0x159e0de853d08f2 0x159c0ad82870c09 0x514131845b0282) (w 0x10d42d7428783c6 0x105c1f7855d0c7a 0x6f42b2812f050e 0x116c08582db0282)) (q (w 0xb4178814504c6 0xf4424383d3010e 0x1e9a143c19d0342 0xa7e0a0829f0e2a) (w 0x1962178c02d0b65 0xbc409780df015e 0x122427384b70216 0xa04018802d0486))))) (q (q (q (q (w 0x5040a281bd0bba 0xa7c1c2834904c2 0x21c3d58487050e 0x6740d083d107a6) (w 0x17c086874a8063 0x42c097801f046a 0x7e016810b0b66 0xd8427482d10e95)) (q (w 0x122427384b7003e 0x5140de802d0486 0xcf413081990282 0xa1c14f83850692) (w 0xf4c04387ab090e 0xc40ce81a107a2 0xf441e9808703c6 0x9040978552803f))) (q (q (w 0x7c22d86750742 0x21c0858141028a 0xf44143829f07a6 0x7e0ce81a1090e) (w 0x51422d809b0741 0xfcc25f4031805a 0x26e21a843307ea 0x1724250841d07f5)) (q (w 0x10d4219809b02de 0x13c2aa81fb0b5e 0xcac1c2855d0c7a 0xb40f186050062) (w 0x6f4143829f003e 0x42c16d8487031a 0x6841e883d3010e 0x1edc2d9401f833a)))) (q (q (q (w 0x1664248823e8063 0xb6c00f81d505fa 0x7e1e883d3010e 0x1e6a04dc02d0d05) (w 0x43600f83bb076e 0x7c1dd85470b4d 0x186414d853d0136 0x7c0a083af021a)) (q (w 0xb42ae409b863a 0x26c36b85a8821b 0x7c1db86190536 0x13a04dc01f0402) (w 0x186414b83d70216 0x91432080c906ca 0x26c00f81bd0442 0x74c23480308333))) (q (q (w 0xefc0a081bd0ab2 0xf5c085871b0332 0x9ec24484e70dda 0x7c04d802d0c32) (w 0x18c081401f828a 0x40e17485208063 0x171a0bac17507b9 0x4942c3857508d2)) (q (w 0x1a22090c1210246 0x16b2091c4cf057e 0xa5419b419987b2 0x74e01685008343) (w 0x195426781710fa1 0xbfc17e859a83c7 0x5f60be82a28403 0x158a120c23b0fd9))))))) (q (q (q (q (q (q (w 0x91608b811b0726 0x70e0e180610029 0xef42dd873507a5 0x1ee001807a84c3) (w 0x9920e1c1c30911 0x37c3e684750692 0x31c0b182b7073a 0x57c011807b0476)) (q (w 0x90400e802b02aa 0xb42868550803b 0x1872015c5990047 0x49c16d856900ea) (w 0x15ec2d583710bc2 0x182400e802d0b5e 0x8840154075847e 0xd4a03ac07b00ea))) (q (q (w 0x31c10d40df8a1e 0x8ec3f986390476 0x143ac40c7800a 0x556098830a824f) (w 0x17d425287db1076 0x31c3ee802d047e 0x13920afc07b0b32 0x31c0af810b04c2)) (q (w 0x31c1c386e6818f 0x57e010864c818f 0x1ae411c81630de5 0x160af807b000a) (w 0x57c00285110439 0x5fa002c07b0d72 0x16aa0afc2c706d2 0x74188815f0bc2)))) (q (q (q (w 0x31c016800505b6 0x29e06680a6800b 0x1600280c700ea 0x31c002801d0621) (w 0x760e281aa800b 0x10ec27283910b21 0x31e0e7855080eb 0x1f5a0afc1430ccd)) (q (w 0xf4a0b1c1c503e6 0x12020d5c3d50ff6 0x9f43878761087a 0x86e15b826483e7) (w 0x86a10ec3e30d41 0x147c1e4421b84fa 0x98609882a48483 0x31e016811b018d))) (q (q (w 0x7841a280570851 0xefc1ea8561060a 0x17d404a83ac83c3 0x2562ea851501d2) (w 0xb32095c1410255 0xffc0f74281869e 0x7fc3114287835a 0x49609284ca83ff)) (q (w 0xa5616c80530c7d 0x1e1214bc49f0cc5 0x14c3a4429b83a6 0x97c283429f8fde) (w 0xa9601685da8547 0x1c6215fc3a50595 0x14043c242e985fa 0xc161df83d285e3))))) (q (q (q (q (w 0x9be031826f0cb9 0xcae1d883b30c4d 0xcde2c080b90f7d 0xd1615d85930dd5) (w 0x1eb415d86190229 0xdc605a857a822b 0xfa21c2c7a906c5 0x18c1dc43918de2)) (q (w 0xee626c84848743 0xf9c16b843d0f4d 0x131414982f087bb 0x61c26484c704da) (w 0x156c2a682ab01b6 0xeec33040db805a 0xb403784828527 0xf8e016869285e3))) (q (q (w 0xf9e08d81170ac5 0xfce2d786af0b59 0xf2a12dc02d04b5 0xb41e343cb805a) (w 0xf2601683c8878f 0x157a1fdc02d0869 0xb42784429805a 0x10d601685e48867)) (q (w 0x14ea1b9c02d06e5 0xb4159443d805a 0xcb6016832c8567 0x12b2231c02d08c5) (w 0xb44114481805a 0xbae01682ea8907 0x6ca046c02d0119 0xb42ef41b3805a)))) (q (q (q (w 0x117e016845e8913 0x5216ec02d05b9 0xb40404015805a 0x124601685d28103) (w 0x12a21e6c02d0799 0xb41ef449f805a 0x40e016810287bf 0x119207ec02d01f9)) (q (w 0xb40174465805a 0x70e01681c2805f 0x58a120c02d0481 0xb404a4163805a) (w 0xb60168124812b 0x145c064838f0709 0x13a092c23b096a 0xf6420a43858af2))) (q (q (w 0xbe43504415821a 0xf361e685a685f3 0x3e2254c4350b59 0x1e2a078c09901e2) (w 0x5e409540f987e2 0x5e60a1848e8257 0xfb413383210e5d 0x1032247c5a906d2)) (q (w 0xc22095c2a10256 0x12b6228831d0332 0x167225fc05f0c8d 0x1534262c5ad106a) (w 0x16640a1809f0962 0xfbc150812b081a 0x16a424784ad08e6 0xc743bb859c8257)))))) (q (q (q (q (q (w 0x16a41b4823f0a1e 0xf6405b85828287 0x2bc10f81e9089e 0x50c11d831d06a6) (w 0x8fc258850f0a82 0x1e641f485a906d2 0xbb43e4412b8256 0x121c0cd802a8287)) (q (w 0x103c0de8247075e 0xda42d5804f00ca 0xe1c188846d0442 0xc42015c12b071e) (w 0x103a0cdc387071e 0x1ffa10fc5ab0f06 0x5e404f43538a86 0x4a4217817487b3))) (q (q (w 0x15ec2ce83a305da 0x15342d785ad0332 0x103c17182b50962 0xda42d5840f0762) (w 0x66c1c3838f069a 0xae01583d90256 0x169a094c4c50b31 0x5d62d785ab0746)) (q (w 0xe1c01587610622 0xae1b4812b071e 0x1cf2095c3bb073d 0x125c07581070076) (w 0x1f5c207828b0656 0x129420c80bd0182 0x16a201dc23f0a2a 0x16c05640bd849e)))) (q (q (q (w 0x16ac3c180dc80b7 0x111c3d9802e8183 0x1c2a0cdc409084a 0x1a3c219424f861a) (w 0xbb608582bb0b62 0xc3636f81dd0bf1 0x43c18381dd0885 0x51422d82650f46)) (q (w 0x4842cb4307884a 0x10943d185908243 0xbb4228810b0576 0x42c21282bb061a) (w 0xa7440384868577 0x10943d182510542 0x201a14ec14509c6 0xd0409582650542))) (q (q (w 0xfbc152412b8b9a 0x4ac243819d0882 0xda4271829d0242 0x48621281450576) (w 0x42c1a282510b21 0x48408583448257 0x1b5436e86d6833b 0x1acc24342a18782)) (q (w 0x67c087829d0542 0x1094085814503ba 0x15c04c8044821f 0xd2441e82910b22) (w 0x42c0a2848709c6 0x15c1e0859080af 0xc4c36f8277060e 0x4ac0ce8425021e))))) (q (q (q (q (w 0x47c31240578242 0x194408a820b00ae 0x1cca02bc0570216 0x266085880309f6) (w 0x10940fc8409049d 0x26402b85910bf2 0x124c3c6405780ae 0xefc24384570c92)) (q (w 0x16aa04cc251084a 0x48616d810f85c6 0x109402b83690926 0x67637682f88257) (w 0x6742d4849f0b59 0x1f420cec2db058e 0x67e0a084cf03aa 0x15340ea83ef0251))) (q (q (w 0x6742588443087e 0x115c095817f033e 0x944212820b090e 0x66c36a41298132) (w 0x2f20cdc12900ae 0x182c2e1829b09da 0xf041d7810d01ba 0x11fc35d40bd82fe)) (q (w 0x15c0cd82db017a 0xcda05ec1290132 0x16a4258840f0a16 0x2f41b486f7073a) (w 0x26409483af0786 0x2f614e809980ae 0x109436a86dd0db1 0x11f416d829a8253)))) (q (q (q (w 0x1b04105807f0b4e 0x16ac354848a8337 0x15ec23e839305b6 0x15c105846500fe) (w 0x4a4243809908a2 0x93e1a6842504a2 0x16a41b082670335 0x114405e8057049e)) (q (w 0x2640a2845b067a 0x10941288129090e 0x16c205ec0990b62 0x2f413b81bd0d46) (w 0xd8a04cc09900ae 0xb6c06040bd9092 0x4e40ee81298886 0x4e604c8057084a))) (q (q (w 0x2f6141817d0179 0x162c2b480310b4d 0xb6c32480bd015e 0x9dc221844105d2) (w 0x4e41c4801f0fea 0x90c04c8057084a 0x7e0a0820b028a 0xc62d8868f043d)) (q (w 0x15c24284b70add 0xc409985990132 0x2f600f809900ae 0xa140a483b90fbd) (w 0x110c01885a905fa 0x10940ea875702ba 0x2f400f809900ae 0xe1200fc20b00fe)))))))) (q (q (q (q (q (q (q (w 0x852018c20b037a 0x15ec05c80910ef6 0x1364285803104ee 0x15c2d484850962) (w 0x246105801f0af2 0x85402781a90fcd 0x434305848509b2 0xb340d48384817b)) (q (w 0x182c0a483ed04ce 0xf3c3704133821a 0x2f405780c10536 0x2f616d820b0af2) (w 0x2f42d382fd0279 0x15c21280310886 0x7e048801f0132 0x4cc1b983450b51))) (q (q (w 0x110416d83ef0182 0x169c01882770886 0x264105801f084a 0xc62bd85b100ae) (w 0xc427e87830e7d 0x7c04c80570b62 0x45401781288063 0x15c212820b00fe)) (q (w 0x7e018801f0132 0x5fa018c1890fdd 0xc0c277812b033a 0x82c00f819f04c6) (w 0x1ffa048c4250886 0x12842a1852908f6 0x2f61118225027e 0x115c1db866f0719)))) (q (q (q (w 0x24401682650b56 0x1b7c221824705b6 0x150405e802f00ca 0x16b40cc84b10a9a) (w 0x7c22e819f0b16 0x10940c6820b0856 0x205a00fc09900ae 0x84004402d8382)) (q (w 0x13941df8310805f 0x15e2c8843b0872 0x932048c31d04e1 0x740cb816f03f6) (w 0xb9434c85f30a4a 0x147431e852309ce 0x8240a3409988d6 0x7640ea88250d76))) (q (q (w 0x45635884168183 0x472094c3230b89 0xb1411f411d8452 0x4ce110809e8257) (w 0x372066c0cd024d 0x8ec30341278286 0x4f603980088273 0x79423a82170ec1)) (q (w 0x28409e82d88287 0x27209ec35b0dce 0x32405786750622 0x2bc044409d85a6) (w 0x3d421d414580be 0x10c0a2815d8216 0xcec19f813d0092 0x1b9c0508009013a))))) (q (q (q (q (w 0x184044409d86b6 0x27604e82d8827b 0x3241f3813d0ad1 0xcfc33a413d815e) (w 0xebc07280fb0276 0xc641d683a70fb6 0xd52072c247040e 0xb5c02380e507ce)) (q (w 0x14c02881b7037a 0x2841ad86e70012 0xa9c064813d0b32 0x1b9c050804d013a) (w 0x1ce2026c09d06b6 0x4a2072c35b0dce 0xc4419e81e5011a 0xc0417d87610b32))) (q (q (w 0xb5c0dd82ff05ea 0x884064835b0dce 0x3940268073042e 0x32604e80e500a6) (w 0x11dc2d783ef09e9 0x150422783eb05d6 0x7a407084b10a6e 0x6ec3b082190b32)) (q (w 0xb6c1ad86e70632 0xfc41ef40e5867a 0x2342e385c50b86 0x2360a486bd08ee) (w 0x39404681430e51 0xbec19e835b0dce 0xb5c17f82f50602 0x14c02680730192)))) (q (q (q (w 0x1f6c1f0404d813a 0x1b9c0268008811b 0x572026c0a106b6 0x3d204ec0490086) (w 0xca2023c04700a2 0x11a026c0a1009a 0xc6409540c9825e 0xd7c05785a904ce)) (q (w 0x4b402a404d809a 0x80403081b480ab 0xac416c406185fe 0x34c01080290006) (w 0x2841928263009a 0x5840f9829e8043 0x1fc0d984848053 0x20042fc80d38b3a))) (q (q (w 0x59c0b28079052a 0x151c39d83010052 0x232014c6d704c6 0xb6402880550b22) (w 0x151c014831700e6 0x2bc39d8027019e 0x98c05084cd009a 0xd7c36b833b067e)) (q (w 0x6ea013c02106b6 0x1962014c079052a 0xb62028c83b00aa 0x10e07a80470086) (w 0x10c3ed87830751 0x19ea021c0510216 0x129428a80430092 0x33c0148599047e)))))) (q (q (q (q (q (w 0x28418c80af0006 0xd7c36b833b067e 0x134010802706b6 0xac434f8008804f) (w 0x1b5c13180a1004e 0x9e010835b06be 0xd7c31f80a1005d 0x18404440298042)) (q (w 0xcec1e9810b0b32 0xd7c05784ff0cea 0xd6c013804d0052 0xd7c27f402f8042) (w 0xf4a021c0210052 0x19d419d84d101b2 0x841ad802f0086 0xa400180cf004e))) (q (q (w 0xb62017c0a1009a 0x10e04e843b0192 0xf4c06c84b501a5 0x19cc19f833d0086) (w 0x14c17b82ff0cea 0xbc03c874905ae 0x9c0148003019e 0x134010835b06be)) (q (w 0x17ba010c0a1015e 0x35a013c35d0706 0xa615a80d50342 0x863608021107d) (w 0xe1c010402f8dee 0x11e14983d08087 0x12dc12d848d0211 0xdfc2f7404989ce)))) (q (q (q (w 0x41a026c27d0042 0x1d52028c06901d6 0x95409340558602 0x7240e6824d076a) (w 0x9f421485a880c3 0x4c27c406984ce 0x4ac1b6803701d2 0xc7420c808907c2)) (q (w 0x14405d832a80e7 0xb8c20784a505c2 0xa3414d408d847e 0x27a04ec3c50656) (w 0xe3c39440a189ae 0x74c38040c98042 0x6ac1cc8742819f 0x1f02069c12f0d22))) (q (q (w 0x12a06ac2ab0842 0xbf425940d98fb2 0x17e4122843a81cb 0x3ee38e81e681eb) (w 0x164421d81fd09c9 0x186c35541278216 0x64c26441298186 0x4f615587c10826)) (q (w 0x50e3c585e30219 0x37a0a2c0150909 0x3f4134823f0892 0xfda05cc22b0172) (w 0x15ea06fc15b03b6 0x10da07ec5a702b2 0x5662d385ad0fba 0xf2c00680eb0051))))) (q (q (q (q (w 0x35c0828603078e 0x46425584a50c12 0x7fc3af400d816a 0xc7c15684f28053) (w 0x122415983ab001e 0x1454073849107c2 0x77c201400f847e 0x2cc1d9829681af)) (q (w 0x9cc154825c8233 0x146426082cd0596 0x42405981190792 0xdec1bb84b700a2) (w 0x14143f340b385ca 0x1f52059c2e50166 0x125c1954119857e 0xb241658013051a))) (q (q (w 0x57602880e9074a 0x2ec04683750c4d 0x23611f84a500a2 0x9e2f680270041) (w 0x16aa05dc64f0b31 0x5dc419411f823e 0x13920b0c1b90376 0xc520b3c46904c2)) (q (w 0x42c182416f8cee 0x59c1f3843b0712 0x1dc2cc4167823e 0x994052882882ef) (w 0x314054863506c6 0x2a611d83e4814b 0xd9a062c1c50289 0xa920a2c36506b2)))) (q (q (q (w 0xf820bec2e30e12 0x4c21a419781d2 0xfc12b40118022 0x7542cc403d807a) (w 0x66e1338258807f 0xee3a7803b0e45 0xa2c04884bb0655 0x103c171850f0e5e)) (q (w 0x1d1c2cc4091847e 0x6862058598833b 0x10420d4c31d0895 0x153c1b5415782ae) (w 0x24604880730566 0x4ac009828d09f1 0x1cc2d540138832 0x4ae2d4859d0186))) (q (q (w 0x6ba0d5c1610ebd 0xa40d541b58a1a 0x37c2b4402982b6 0x16ac14d82db05ce) (w 0x2bc02f802881bf 0x8fc25283e1020e 0x37e0cd80de8357 0x2241ba806d09d5)) (q (w 0x146c0de808d02fa 0xb7403f85b1009e 0x18242d580e90b3a 0x66e11f84a500a2) (w 0x16c42ce851b0119 0x23611f860905ba 0x37c0cd85ab07c2 0x5c21e40df823e))))))) (q (q (q (q (q (q (w 0xf3415581f5030a 0x100c20d8425028e 0xb6c00bc2c70886 0x5408c81bd0382) (w 0x21042d580e90b62 0x140c25282c705e2 0x37c2cc806f047e 0x16aa06fc11f090a)) (q (w 0x404024408d811a 0x99c1c9843d01da 0x56c0d582590fb6 0x9842d44049890a) (w 0xf8c3e585690233 0x66e1c983710af6 0x1b141b888050ad1 0x10040cd87db0cb2))) (q (q (w 0x1242ce86a3037a 0x8fc28784a50556 0xc3c00b40498b62 0x7040748569037a) (w 0xbc41cb81c3002a 0x1214024859900de 0xda407f401781be 0xf5c2ab850f075e)) (q (w 0xc3c102823f07aa 0x42c0b3856d01ea 0x1bca00bc0df002e 0x5c2d34007800e) (w 0xda432d86a88093 0x143c3ed872f0daa 0x99c2d4823f0356 0x56c12c86e50ec2)))) (q (q (q (w 0x16404180f081bf 0x21140bd83dd0d9a 0x166180827d0a6a 0x3a62d486a90075) (w 0x162c2b4870700b2 0x16c42d581130386 0x12406f85990d2e 0x3c6234856880b3)) (q (w 0x12bc0e180f58af6 0xf441b485b101c2 0x166402c82fd0526 0x2112024c04901be) (w 0x840f983690242 0xfb202cc3db0256 0xb5c21184430e56 0xda42ce80690a8e))) (q (q (w 0x169c02c82fd008e 0x151a023c0170092 0xe4c08840498572 0x47a02cc0a309ba) (w 0x5c02c810b09fa 0x5740d54017808e 0x37425285030b32 0xb941d1823f02c6)) (q (w 0x169c2d885ab0b5e 0xbc40d58598808f 0x11e00b804680b3 0x19413481eb00c1) (w 0x16bc1ba86a3011a 0x16c42ce807f0b56 0x112051c1750b4e 0x9ec0528327067e))))) (q (q (q (q (w 0x28a022c12d06c6 0x20b2023c047002e 0x31c0e58103045e 0x782051c0e10a6e) (w 0x39c05185690262 0x16412385af0fb6 0x16bc24284e70a5a 0x11c00b85a70b62)) (q (w 0x1f2c08c865880b3 0x28e234857b06e2 0x31c252850f0ad2 0x167403f85af047e) (w 0x11c00b80590b62 0x73c17785fc808f 0x3b41be808080b3 0x17c2d480270af6))) (q (q (w 0xb1c1ed808900e6 0x139c11f84a50956 0x1dc0144027890a 0x2bc08080c50b32) (w 0x1642b480eb004e 0x16a2013c5b101c2 0x17c03385ed0122 0xf840838599015e)) (q (w 0x8fc25280270356 0x16bc2d582c707b6 0x1d6c0af809e804f 0x31c2cc822102b6) (w 0x1662d785690386 0x1664191846901d9 0x9c2d7805902ae 0x1d32013c047002e)))) (q (q (q (w 0x5c2d740818262 0x1fc23385aa802f 0x841b480a58b62 0x11c16383db0256) (w 0x20206fc017004e 0x4a428487db075e 0x99c2d4831d0186 0x1e7c16b804d054e)) (q (w 0x31c2b482ff00ee 0x167403f882b0b32 0x9c06f80170b62 0x3d408f8017808e) (w 0x5e00b811b022e 0x9e08b811b01e9 0xa2023c0290b31 0x58a003c15b000e))) (q (q (w 0x55c2cc402985ca 0x1de12c8598809b 0x16ba040c35f026d 0xa62d385ab0052) (w 0x37e2e287e50189 0x56c050c0a10011 0x2fe05f810881cf 0x15a4031828107c5)) (q (w 0x3ae11f85030b4e 0x16bc07fc8370189 0x34c3a683e68207 0x1a342d541098216) (w 0x125c29941118b4e 0xd406a80950016 0x66416e82ab00a2 0x169c2d885ab0b3a)))))) (q (q (q (q (q (w 0x8fc25280e10a32 0x33606680348017 0x5c102852b0015 0x1454088400b8856) (w 0x63c26d4111847e 0x47402e814b04d2 0x16b40cc808d0d46 0x82c2d385b100fe)) (q (w 0x12c42a680e109be 0x3cc00b82050a56 0x7dc226408d8222 0x2a088c24d08a6) (w 0xa8c158400b811a 0xc0402a82790d3a 0x1ec2cc81c30ad2 0xe2d880350006))) (q (q (w 0x16ac3c1800f0b15 0x3c0798110801f 0x6540be837506f2 0x1a8c0a5811d037a) (w 0x2c001859d00fe 0x139c0cc85ad0b56 0x15042a685b1090a 0x16c2001c0170962)) (q (w 0x182005c5ab01d2 0x474231837508a6 0x167403f80a50d46 0x16a41b7803a801f) (w 0xee1d984f2806b 0xd406680290b31 0xa600180170b62 0xa6014808d0b39)))) (q (q (q (w 0xc17580a70015 0x16ba005c029002e 0x152426f85b1001e 0x5c001800b01c2) (w 0x18c11a40038b56 0x9d42d4400b8726 0x186402487db012e 0xa8c289865b075e)) (q (w 0x15a400585a705fa 0x1454252839308d2 0x104209400b847e 0x1e2c20d83f9082a) (w 0x69402581490f72 0x169c07b818a801f 0xdc40e883e30366 0x924007859d0296))) (q (q (w 0x1534242842b0b16 0x13c0ca81bd0962 0x3a014c1a501da 0x9a2007c15103ea) (w 0x52c1b8824d03ee 0xa4079800f0b3a 0x16b4258854d0efa 0x13c0ca81bd0332)) (q (w 0x8d2014c00b01da 0x69c20a4035906e 0xd5c1f7841b0286 0xd2020c1bd101e) (w 0x15a402080fd0232 0x13c01485990386 0x8fc252800b01da 0x1df4007400b8b5a))))) (q (q (q (q (w 0x15a40e181c70b32 0x1fc07681bd08d2 0x664005806506aa 0x153400185b10b5a) (w 0x5c102852b0962 0x3b40e780f08017 0x1eea007c06506aa 0x10c42b4841f0386)) (q (w 0x8bc119825308d2 0x38429b80ed0452 0x28c0a7400f801e 0x114c2b484b90986) (w 0x118c06381c9039a 0x640078023009e 0x16bc0cc80f907e6 0x2c2d880030b5a))) (q (q (w 0x143c25280e10a92 0x5c258854d047e 0xb940ae876e8007 0xbbc0e784a28017) (w 0x6603d8598801f 0xc013811f0005 0x1bdc0b582648007 0x6bc2fb82348053)) (q (w 0x166409d8771015a 0x67c0d181d50272 0x6f40b8878f028e 0x20c421182bd0582) (w 0x1b6c01482630246 0xc32a814907fe 0x209406086428053 0x7bc14383350d12)))) (q (q (q (w 0xa6001802907fe 0x51c0ed86fd0fa1 0xffc0d6868901ae 0x7bc1c0816a806b) (w 0xa41ff80350dea 0xa6c2b540298006 0x38429b83fb039e 0xd61f786d704ce)) (q (w 0xd2020c0eb05c5 0xd6001847508ae 0x12626a815b02c1 0xd4110800f0ad1) (w 0x16bc1f780410b52 0x140c3c2856a801f 0x1b5c133823f018e 0x1042d440358442))) (q (q (w 0x11e42388457006a 0x13842d585af001e 0x43a007c0030052 0x1384007803586d2) (w 0x23c1b1400f8052 0x169a020c08100e2 0xa402ac5af05ca 0x58404f40638b56)) (q (w 0x9626a815b004a 0xfb2038c15b0055 0x56c04f81610082 0x15ec05980988083) (w 0xf6c240806f0b5e 0x1ee03780a9069a 0x8b412084a10075 0x6341bd83770462)))))))))) (w 0x51c00e8181038a 0x1c0c03d85b70afa 0xec0a909aa 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1992482575180009390086),(1,248),(2,136903090692231),(3,8523323604194110390416),(5,7140235210873996126757806842052635),(6,15827743312788920393753),(7,1040454673050501152),(8,6912335879),(9,252566065176411515219108552714),(10,1950085030084870158),(11,2031847),(12,113811735502894),(13,1121523315909451977),(14,2776769486675146593186439679877287256596537376),(15,16174653495),(16,127008090284239),(17,131945153814560),(18,75264155639667901020430511),(19,1843233),(20,1085494518823370784),(21,136905305563302),(22,59485386977857125768472550465236992038),(23,1121523315238363340),(24,932341891634405515),(25,1121528812863610958),(26,123159865589792),(30,6576889867),(31,132503030833198),(32,69823436044559214645207185),(33,1121523315909517519),(34,4685781377350748641157493080375441),(35,1040432129304018990),(36,75264155639651956558258318),(37,96768768704678),(38,1117024664486862894),(39,3758489632),(40,157235464634379),(42,131955220553809),(43,14832336929),(44,1080990916444028960),(45,4462655061344409536269463927890072),(46,199018517487658),(48,4169401056005796036657),(49,1040454673049985056),(50,4026990624),(52,1040445326731444279),(56,9187559539626082754735),(57,3763572688034594029590),(58,13892812833),(59,127006882062382),(62,7674777888649368436870),(68,2147663886),(69,1360149213027319846),(72,30831187460379394290434058),(74,4966318099),(77,1121520016770343085),(78,1747449987975553103),(79,101167352152230),(80,828762947891314822),(92,544983939262373913),(93,91268995694638),(94,7505377954691153512173338444095532),(95,1288059732145324039),(98,62125561348110),(99,7583760401),(100,1080990918592028825),(103,43985767284783),(104,117657945956491),(105,123708950945945),(106,13430860050304890167372),(108,96768768704647),(109,2089330850814179127970169289326602),(110,53332488618016),(111,8855446074953256263712),(112,413),(114,1121522766153654479),(115,8523224525002308141190),(119,132507057422504),(120,15100747792),(122,15099691024),(125,8855261411430918094992),(126,1288142753326882863),(127,113257281347616),(129,131955220144160),(132,1013430876330237985),(134,424),(138,9187523510828996673688),(143,1835041),(146,136903627563161),(147,113811198804001),(149,8265105215404540280864),(153,100617394896953),(155,116010759012502),(158,109411402592772047920775174),(159,220455571390504),(162,968387732626915470),(168,824257699667894444),(170,136904298438801),(172,12618608891993198362711),(174,6775032938642011780032444294758427),(175,131953543487632),(176,833264898855452814),(179,1761313),(182,1288108115019358233),(183,594279228904270660270424326288),(186,1080987069696376864),(187,113809185431598),(188,1121528264047124661),(191,136905372663886),(194,1918673076490464280582),(203,2147663891),(204,1884259),(206,1085462629361762350),(208,1121528812326428718),(209,1121528813870096557),(212,203417436569687),(214,1121528813870252205),(218,1360219032015650830),(225,3154378769),(241,9187564045975428710574),(242,9187577558973267247304),(248,968375087236817043),(252,9187564026180326891665),(257,1121515066753458342),(258,416),(265,1396163716999209010),(269,8523364152535823220878),(270,8486475169637500330190),(271,123155772014624),(282,157240632016910),(287,428),(294,274748167525040156),(299,6577274922),(301,175925618933792),(311,827030392408698227366784401425),(319,9187514495932623872204),(332,1035947225669755014),(333,5369356358),(347,113813212414094),(353,1085495068377948360),(359,1504245711217672239),(366,1585320400450592800),(367,1837530776011939919),(369,53332220182560),(378,116562259992721),(386,123709554950301),(388,7785431122),(389,1121520013012082833),(400,343),(406,6510272537),(412,114363102224523),(417,75264524642103368145567896),(421,157233853997081),(424,9187564045975429062872),(425,14759061656807043137586),(426,4026925088),(453,136903627759817),(456,1044962119358226606),(457,132506251927705),(462,136903761952921),(464,12322934004626561294353),(478,1121520016233332893),(496,2147696662),(499,10201727009),(515,1121523315305160857),(519,53332488683552),(531,9187564032779745624237),(538,6912786470),(539,1540287703248658454),(541,10470162465),(546,1121528812796502220),(559,8301759999028551606327),(560,203416564064306),(577,113252852039702),(578,432),(584,2147721230),(586,75264524592565423122784444),(587,213856219643910),(588,8486466158039661658246),(589,1918668573440794230794),(590,222654258888719),(592,224853617901608),(594,3514655),(595,3547439),(596,15435612198),(600,420),(603,3547423),(606,3186987),(607,113812741693455),(610,1612415122650497071),(617,101167352111273),(618,136903694672053),(620,3547447),(626,10470228001),(627,3547457),(635,1121528812863414441),(638,132506252337312),(641,3514703),(647,3514711),(650,3514715),(658,1441214007192444960),(659,8486466158589753491595),(661,3416427),(663,1121520016166191137),(664,1121530462734835865),(668,576949579437753854169768378502),(671,3416435),(672,3449203),(677,193520556769360),(678,3449191),(688,123708816728209),(694,14362001441),(711,1013428677642551441),(733,9187491980133442781341),(743,69521130766659259036942470),(757,1121528264047395029),(760,11142297321521979711530),(761,1441214006924009504),(764,15033565217),(770,127558852468911),(773,3481935),(779,123708950970521),(780,15101305032),(788,1121528813467664568),(792,1040432130981970062),(799,113812742193290),(805,1918659564040838266886),(810,136905372786854),(812,157240632016918),(814,1288072926284922897),(823,136904298930380),(824,1121528813870391501),(834,1121520016703504534),(850,75264635363109005894017224),(851,1121520017039089872),(853,1288077325875019802),(856,136904701575337),(858,136904701305001),(868,9187564033879257505968),(874,14832697501),(875,118761685942470),(877,136904701567177),(881,198465338834984),(891,136903762043084),(894,136904768413877),(896,1504246261309030447),(898,1121520016703463627),(899,12684951709),(906,136905641001160),(907,1288077325875019790),(914,1121528813870309583),(920,14564319433),(928,27179311110),(930,1013428677374443677),(944,127008023109798),(947,136904298848416),(955,1540279456911474743),(959,1121528812259319953),(961,15033663581),(964,75264635363083714307678375),(965,196819561537574),(968,190221686267930),(978,136353804386393),(993,7600851288121161212048),(998,136903225057464),(1000,9187564043223361241256),(1005,1277979),(1006,14362542103),(1023,13726043988679308247090),(1026,123709823328401),(1030,1121531013564604623),(1034,62126433886240),(1036,1121520016166199441),(1039,96768164479022),(1042,1121528813870317752),(1049,98967926169768),(1051,13824811023),(1056,1288142746280001558)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2386916,get4 s2386916 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2386916 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x141427385f30b5d 0x1b5c13385a70e02 0x11e4238822108ae 0x16642d5801d07de) (w 0x5200ec4d50082 0x148c2d781c5106e 0x16642d583690a96 0x169a00ac01d00e2)) (q (w 0x140c171834f0e02 0x16a411f84a51082 0x1c4012401d81be 0x5600a801d0b32) (w 0x2bc05a80450af5 0x1e0c0ae81050e0e 0x3742528503075e 0x762ce8175047e))) (q (q (w 0x5040a981d70095 0x3c0318015003a 0x762d380290006 0x16ac00e80ff0b31) (w 0x18c01a80290b5e 0x167400586aa803b 0x129407085190b5e 0x16ac171823f0a06)) (q (w 0x5400e85a90256 0xa41ed800300c6 0x73412d400b801e 0x1b405f400f844a) (w 0x61c13682ce802b 0x64c29984bd092e 0xb74028841301aa 0x129428182570a56)))) (q (q (q (w 0xaac10280950a32 0x169c0cc80e1047e 0x7c200ec42b0b5a 0x2c00e4029846e) (w 0x2540288496803b 0xaac252809d04da 0x8fc171829b01ba 0x2c2d685a700aa)) (q (w 0x134a005c5ab003a 0x12fc171401d8472 0xe0410d40358112 0x2e42bd40218042) (w 0x12a413381448077 0x16b421b85a6808b 0x16c2031c32100ab 0x166201dc7a50076))) (q (q (w 0x6c42cc407182b6 0x1e603c859880f7 0x1f203fc1890b31 0x18c42cc407d834a) (w 0x2363c485988103 0x1662047c5390b31 0x3642cc40958c0a 0x2660d287d0812f)) (q (w 0x78a04ec1510b31 0x6941c840a3834a 0xc60188598814b 0x1662025c04b0b31) (w 0x49c2cc40a781f6 0x2b60b085988153 0x1662020c0410b31 0x742cc4007800e))))) (q (q (q (q (w 0x960128598803b 0x1662024c0490b31 0x39c2cc40b38f86 0x2e60b3856c816b) (w 0x2fe202871508e9 0xf4a060c24706a9 0x15e085830500ae 0xe2c37b85eb04c9)) (q (w 0xf9c2b084e4819b 0x15e02b839b0cde 0x15a42bd8227018d 0x422063c81901a6) (w 0x11e2069c10b0b76 0x6a205fc39d017e 0xf4206ac4b10a82 0x8f40a340d78c32))) (q (q (w 0x3661ce8825080e 0x32054c0d30151 0xda41c7857b044e 0x194030804e801b) (w 0xc2410681eb0636 0x99c2288435089a 0x98c00686d703ca 0x150411f80cd0716)) (q (w 0x16bc0cc85ad0962 0x1d042a28454801b 0x7ac3bb83330022 0xc7406a87170d56) (w 0x12dc00685a908c2 0x150411f850f090a 0x6642d6845d0962 0x47c00580030b56)))) (q (q (q (w 0x83c02f8044801b 0xf8408385a9015e 0x11624284b70d56 0x11442d4838b0d49) (w 0x1f6a030c44d08c2 0xc0308045018e 0x6642d684b10a82 0x121a022c00d0b5e)) (q (w 0xb2c1d7842d0182 0x36c01e80390f22 0x1134198831f08a2 0x8fc28a8503089e) (w 0x106c02e84b10a82 0xaac209841d083e 0xb7a030c2050a56 0x1e441d682cb065e))) (q (q (w 0x126c250803d0072 0x104c20f806103d6 0x1142d3805d0556 0x14ac11f85150a06) (w 0x3c0cc85ad040a 0xe607084df0b5e 0x42c02b86170075 0x12a201dc0b902ce)) (q (w 0x169c1358461041e 0x150401d85ad00c6 0x3605c800d0962 0x7b41a940398072) (w 0x6440088185027e 0x149411181b50116 0x8c0a683f107ea 0x16b40cc84c50b5e)))))) (q (q (q (q (q (w 0x129c07084df0416 0x12c42a0854d090a 0x5c006c00d0072 0x840b6857a8023) (w 0x12dc006800b0192 0x3436d85ab090a 0xb1c03940178022 0x341ed800b0186)) (q (w 0x5e00b85a90b56 0x117c07a834b0b15 0xf4c2d385af04de 0x186435382db070e) (w 0x121425b86db0086 0x44006823f0a06 0x65c0094011802e 0x4e1ed82c7063a))) (q (q (w 0x7b40f581c90c95 0x3d41138213009e 0x4c2d380150cba 0x30c38b86ab006e) (w 0x121426c84b7001a 0x38426f85af001e 0x3600b80110b52 0xebc1e983690eed)) (q (w 0x169c155831d074e 0x2e4085811f0076 0x3e11f85150a1e 0x9c08f400d801a) (w 0x9f415b802e8023 0x563e6816e8027 0x1164243842304fd 0xebc0d081470e0e)))) (q (q (q (w 0xda4171840f05b6 0xc00f82c70066 0x5e2d5800b001a 0x5a4010c1eb0499) (w 0x25c0a481650422 0x13c0de81950096 0x3400f820b00ca 0xd2013c48509b2)) (q (w 0xda42d480690186 0x2c16380330e4a 0x5c2d58003001a 0xcc1b4821e802f) (w 0x5c006800b058e 0x1b8c1fe40178006 0x12a43c58169051e 0x12c04b814902ca))) (q (q (w 0x13c1258249037a 0x117400f842b00ca 0xc258854d0b5a 0x82017c20b001a) (w 0x13c10881950382 0x8624284d900ca 0xd60c181bf0be1 0x13c01082490059)) (q (w 0x10ac0cc80bd00ca 0x15340a6845d001a 0x129c01a84b10a82 0x862d68003090a) (w 0x5cc05f86f70685 0x26405284230d62 0x841ff83e90146 0xc006820b002e))))) (q (q (q (q (w 0x840178026802f 0xd54125858a8043 0x3d42bd81c70726 0x16b40108227017a) (w 0x1174006842b0332 0x12c42a0854d002e 0x36408a40218006 0x841ff86710cde)) (q (w 0x3400f820b002e 0x109a006c00f0006 0x342ce400f807e 0x524056809e802f) (w 0x7e15b82670952 0x4ec12886d500b5 0x7c02f8177046a 0xe2c066812504c6))) (q (q (w 0x5c0bc801d028e 0x23404f401f8006 0x112c2bd84510476 0x7c2d4831d065a) (w 0x5c0bc85ab0332 0x12c42a08485096e 0xc404e401f8006 0x1240bb80588043)) (q (w 0xc01584d5013e 0x7e00f801700e2 0x214043839501c5 0x29c17a823b0156) (w 0x1fc19c80d11066 0x11c04080bb103e 0x9e0388761003a 0x8200fc11f003d)))) (q (q (q (w 0x8633782b10136 0x8412f87050511 0x3940a382d705aa 0x7400c801f02f2) (w 0xefc35387dc8043 0x1244044858b025e 0x35a016c76701ca 0xbe1c3838b01ca)) (q (w 0x8402f802d003d 0x18fa010c0170006 0x2a4001402d8b9e 0x5a010c01f0042) (w 0xf5a018c021009a 0x8ec2378745026a 0x5dc03c82d1016a 0x640138077012a))) (q (q (w 0x7c018801b002e 0x1b5424a401b8042 0xb6c10f827f0e0e 0xda400e85ab05c6) (w 0xc16380330e62 0x51a00fc01b002e 0x14c0ce808f0dfa 0x6c00c8499005a)) (q (w 0xabc01480088043 0xbcc00782d5028e 0x6c01084450702 0x11bc05040098032) (w 0x149c211843f00f6 0xbc13f80090d92 0xcc398801f05fa 0x7400d8019058e))))))) (q (q (q (q (q (w 0xa004c0170006 0x24038801b0caa 0x1962004c011002e 0x3d42528819016e) (w 0x240e1823f00b2 0xc02185a9002e 0x66069852e801f 0x127400085450ffd)) (q (w 0x113a000c06b00ce 0x40cb831f0126 0x2054062853f03f6 0x16bc0cc8023040a) (w 0x24001845d001a 0x24408080728003 0x17c03380130b52 0xb1c2d785ab018a))) (q (q (w 0x4001800907b6 0x4c00780008027 0x1d4069811f0003 0x121a000c0010006) (w 0x1c1c211814708b2 0x1cc410f827f03f2 0xb6c1d785690efe 0x16ac171840f0386)) (q (w 0x401983690012 0x121a007c2c70006 0x10940d681a3101a 0x1cc416186b5028e) (w 0xffc16380330dfa 0x5c001800f0027 0x20c03e400f8002 0x1b243378299056e)))) (q (q (q (w 0xb1c01984fd005e 0x14000800f05fa 0x4c0048003002e 0x60008003002e) (w 0xc0008019023e 0x12a2002c00b0003 0xd9409b82670292 0xc00b83870d0a)) (q (w 0xefc32c4009800a 0x17ac193821d0d4e 0x12dc00480af0196 0xe1c0008017090a) (w 0x1f72004c0050006 0x169c02a83a101e2 0x143c086860b0b52 0x240028001047e))) (q (q (w 0x40a004c5af0b5a 0x104012400b8002 0x1c4000802b0406 0x4cc027400f8012) (w 0x1c05981bd02be 0x2400b80710002 0x2c0018017001e 0x20141a3858e800f)) (q (w 0xc2c272839b0a62 0xe6c11d80148013 0x17e421d83e7077a 0x1674001810b0002) (w 0x1a005c00d000e 0x42c0058009023e 0x34003859d0006 0x5c11d8628800f))))) (q (q (q (w 0xc002839b000e 0xe1c0bf80068013 0x361df86a68017 0x3416d826f0ad1) (w 0x121425b838702aa 0x4f2007c10d0c16 0x1964028806d0162 0x242bd8199046a)) (q (w 0x8142958485096e 0xc002800b001e 0x16a40008158801f 0x3c004823f0a1e) (w 0x8d416d800c801f 0x1294005806f019e 0x2bc1b28267047e 0xe1c00780010906))) (q (q (w 0x3f2005c003000a 0x16a4000823f094a 0x6004800f0016 0x19bc27b80ef06a1) (w 0x5c1ff86fd0ce2 0x1c0018001000a 0x22 0x0)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h29 h31 h32 h55 h59 h61 h79 h95 h96 h97 h123 h125 h126
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have u93 := (R u127 (R u126 (R u125 Z3154 125) 126) 127)
  have u15 := (R (R (R Z3965 u29 29) u79 79) u93 93)
  have u17 := (R (R Z3985 u29 29) u93 93)
  have u81 := (R (R Z3986 u29 29) u93 93)
  have u33 := (R (R Z4051 u29 29) u93 93)
  have u45 := (R (R (R Z4055 u29 29) u93 93) u109 109)
  have u50 := (R (R Z4057 u29 29) u93 93)
  have u114 := (R (R Z4058 u29 29) u93 93)
  have u53 := (R (R (R Z4060 u29 29) u93 93) u117 117)
  have u57 := (R (R (R Z4062 u29 29) u93 93) u121 121)
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have u113 := (R (R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117) u121 121)
  have good : Claims4 f s2386916 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1322 82),Z2679,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z384,Z1791,(R u126 (R u125 Z3211 125) 126),Z384⟩,⟨(R u15 Z735 15),Z2047,Z3684,(R u15 Z735 15)⟩,⟨Z1023,Z2252,Z3931,Z1023⟩⟩,⟨⟨(R u65 Z125 65),Z1394,(R (R Z2779 u50 50) u62 62),(R u65 Z125 65)⟩,⟨(R u65 Z447 65),(R u98 Z1839 98),Z3328,(R u65 Z447 65)⟩,⟨(R u32 Z789 32),Z2094,Z3763,(R u32 Z789 32)⟩,⟨(R u82 Z1115 82),Z2271,Z4041,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z213 1),(R Z1441 u96 96),(R (R Z2907 u119 119) u128 128),(R u1 Z213 1)⟩,⟨(R u15 Z530 15),(R u98 Z1944 98),Z3496,(R u15 Z530 15)⟩,⟨(R u82 Z906 82),(R u98 Z2154 98),Z3837,(R u82 Z906 82)⟩,⟨(R u32 Z1187 32),(R u126 Z2374 126),Z4122,(R u32 Z1187 32)⟩⟩,⟨⟨(R u15 Z308 15),(R u98 Z1736 98),(R Z3092 u59 59),(R u15 Z308 15)⟩,⟨Z616,Z2016,Z3616,Z616⟩,⟨(R Z964 u81 81),(R (R Z2217 u111 111) u123 123),Z3886,(R Z964 u81 81)⟩,⟨(R Z1229 u96 96),(R (R Z2619 u55 55) u59 59),(R Z1229 u96 96),(R Z1229 u96 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1329 82),Z2690,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z402,(R Z1796 u97 97),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z402⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z2054,Z3718,(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨Z1052,Z2256,Z3944,Z1052⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1401 32),(R (R Z2802 u114 114) u117 117),(R u65 Z129 65)⟩,⟨Z486,(R u45 Z1854 45),Z3341,Z486⟩,⟨(R u32 Z796 32),(R (R (R Z2116 u97 97) u109 109) u121 121),Z3800,(R u32 Z796 32)⟩,⟨Z1135,(R (R (R u45 Z2299 45) u47 47) u61 61),(R (R Z4054 u29 29) u93 93),Z1135⟩⟩,⟨⟨(R u65 Z231 65),(R u32 Z1512 32),(R u57 Z2922 57),(R u65 Z231 65)⟩,⟨Z548,(R (R Z1979 u47 47) u55 55),Z3524,Z548⟩,⟨Z917,(R u98 Z2163 98),Z3858,Z917⟩,⟨(R u32 Z1197 32),(R Z2459 u47 47),Z4156,(R u32 Z1197 32)⟩⟩,⟨⟨(R u15 Z315 15),Z1754,Z3111,(R u15 Z315 15)⟩,⟨(R u45 (R u15 Z631 15) 45),Z2021,Z3620,(R u45 (R u15 Z631 15) 45)⟩,⟨Z970,Z2223,(R (R Z3902 u29 29) u93 93),Z970⟩,⟨Z1235,(R (R (R Z2642 u113 113) u119 119) u123 123),Z1235,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1363 u31 31) u59 59),(R Z2699 u114 114),(R u1 Z100 1)⟩,⟨(R u1 Z417 1),(R u34 Z1810 34),(R u63 Z3272 63),(R u1 Z417 1)⟩,⟨(R u32 (R u15 Z780 15) 32),Z2058,Z3724,(R u32 (R u15 Z780 15) 32)⟩,⟨(R u18 Z1081 18),Z2261,Z3952,(R u18 Z1081 18)⟩⟩,⟨⟨(R Z190 u66 66),(R u32 Z1411 32),(R Z2881 u55 55),(R Z190 u66 66)⟩,⟨(R u15 Z513 15),(R (R (R Z1903 u97 97) u109 109) u117 117),Z3463,(R u15 Z513 15)⟩,⟨Z818,(R u34 Z2125 34),Z3808,Z818⟩,⟨Z1161,(R u45 Z2330 45),(R (R Z4063 u29 29) u93 93),Z1161⟩⟩,⟨⟨(R u65 Z238 65),(R u126 Z1546 126),Z2965,(R u65 Z238 65)⟩,⟨(R Z560 u79 79),Z1991,Z3546,(R Z560 u79 79)⟩,⟨Z948,(R (R Z2191 u47 47) u59 59),Z3868,Z948⟩,⟨Z1205,(R (R Z2482 u111 111) u128 128),Z1205,Z1205⟩⟩,⟨⟨Z329,(R Z1769 u33 33),(R (R Z3118 u123 123) u128 128),Z329⟩,⟨(R (R (R Z670 u79 79) u93 93) u109 109),Z2039,Z3639,(R (R (R Z670 u79 79) u93 93) u109 109)⟩,⟨(R u82 Z997 82),Z2230,Z3912,(R u82 Z997 82)⟩,⟨Z1264,Z2652,Z1264,Z1264⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1389 u95 95) u123 123),(R (R (R u53 Z2726 53) u55 55) u61 61),(R u1 Z104 1)⟩,⟨(R u65 Z437 65),(R u98 Z1827 98),Z3318,(R u65 Z437 65)⟩,⟨(R u15 Z784 15),Z2064,Z3758,(R u15 Z784 15)⟩,⟨(R u82 Z1103 82),Z2267,(R (R Z4018 u29 29) u93 93),(R u82 Z1103 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1429,Z2898,(R u1 Z206 1)⟩,⟨Z522,(R u98 Z1936 98),Z3488,Z522⟩,⟨(R (R Z827 u79 79) u96 96),(R u98 Z2145 98),Z3829,(R (R Z827 u79 79) u96 96)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2368,Z4112,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z288,(R u32 (R Z1630 u31 31) 32),(R u126 Z3004 126),Z288⟩,⟨Z597,(R (R Z2010 u111 111) u119 119),Z3579,Z597⟩,⟨Z960,Z2198,Z3882,Z960⟩,⟨Z1215,(R u57 (R u53 Z2499 53) 57),Z1215,Z1215⟩⟩,⟨⟨Z342,Z1779,(R (R Z3122 u123 123) u128 128),Z342⟩,⟨Z721,Z2043,Z3651,Z721⟩,⟨(R u82 Z1009 82),Z2240,Z3923,(R u82 Z1009 82)⟩,⟨(R u18 Z1297 18),Z2656,(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1323 82),Z2680,(R u65 Z24 65)⟩,⟨Z387,Z1792,(R u126 (R u125 Z3212 125) 126),Z387⟩,⟨(R (R u15 Z746 15) u47 47),Z2051,Z3686,(R (R u15 Z746 15) u47 47)⟩,⟨(R u53 Z1027 53),Z2253,Z3934,(R u53 Z1027 53)⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1395 32),(R u126 Z2793 126),(R u65 Z126 65)⟩,⟨(R u65 Z449 65),(R u98 Z1841 98),Z3335,(R u65 Z449 65)⟩,⟨(R u32 Z791 32),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3764,(R u32 Z791 32)⟩,⟨(R u82 Z1120 82),(R u45 Z2283 45),Z4044,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z221 65),(R Z1442 u96 96),(R (R Z2909 u119 119) u128 128),(R u65 Z221 65)⟩,⟨(R u15 Z531 15),(R u98 Z1948 98),Z3500,(R u15 Z531 15)⟩,⟨(R u82 Z907 82),(R u98 Z2157 98),Z3847,(R u82 Z907 82)⟩,⟨(R u32 Z1190 32),(R u126 Z2375 126),Z4135,(R u32 Z1190 32)⟩⟩,⟨⟨(R u15 Z309 15),(R u98 Z1739 98),(R Z3093 u59 59),(R u15 Z309 15)⟩,⟨Z617,Z2017,Z3617,Z617⟩,⟨(R Z966 u81 81),(R (R Z2219 u111 111) u123 123),Z3895,(R Z966 u81 81)⟩,⟨(R Z1232 u96 96),(R (R Z2620 u55 55) u59 59),(R Z1232 u96 96),(R Z1232 u96 96)⟩⟩⟩,⟨⟨⟨Z88,Z1341,Z2691,Z88⟩,⟨Z404,(R u34 Z1800 34),(R u63 Z3269 63),Z404⟩,⟨Z777,Z2055,Z3719,Z777⟩,⟨(R (R (R Z1074 u81 81) u93 93) u117 117),Z2257,(R (R Z3945 u29 29) u93 93),(R (R (R Z1074 u81 81) u93 93) u117 117)⟩⟩,⟨⟨(R u65 Z130 65),Z1404,Z2859,(R u65 Z130 65)⟩,⟨Z501,(R u53 (R u45 Z1866 45) 53),Z3437,Z501⟩,⟨(R u32 Z797 32),Z2117,Z3803,(R u32 Z797 32)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R (R u45 Z2300 45) u47 47) u61 61),(R (R Z4056 u29 29) u93 93),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z232 65),(R u32 Z1514 32),(R (R (R u57 Z2933 57) u59 59) u61 61),(R u65 Z232 65)⟩,⟨Z554,(R (R Z1982 u47 47) u55 55),Z3540,Z554⟩,⟨Z926,Z2166,Z3860,Z926⟩,⟨(R u32 Z1199 32),(R Z2460 u47 47),Z4163,(R u32 Z1199 32)⟩⟩,⟨⟨(R u15 Z317 15),Z1763,Z3112,(R u15 Z317 15)⟩,⟨(R u45 (R u15 Z633 15) 45),Z2025,Z3632,(R u45 (R u15 Z633 15) 45)⟩,⟨(R u18 Z972 18),Z2224,Z3906,(R u18 Z972 18)⟩,⟨(R u57 Z1239 57),(R (R Z2645 u119 119) u123 123),(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1364 u31 31) u59 59),(R (R (R u53 Z2721 53) u55 55) u61 61),(R u1 Z101 1)⟩,⟨(R u1 Z420 1),(R u34 Z1811 34),(R u63 (R u32 Z3273 32) 63),(R u1 Z420 1)⟩,⟨(R u15 Z781 15),Z2059,Z3735,(R u15 Z781 15)⟩,⟨(R u18 Z1083 18),Z2262,Z3955,(R u18 Z1083 18)⟩⟩,⟨⟨(R Z191 u66 66),(R u32 Z1412 32),(R Z2883 u55 55),(R Z191 u66 66)⟩,⟨(R u15 Z517 15),(R u34 Z1906 34),Z3464,(R u15 Z517 15)⟩,⟨Z821,(R u34 Z2131 34),Z3810,Z821⟩,⟨(R Z1176 u95 95),(R u45 Z2331 45),Z4105,(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z239 65),(R u32 Z1617 32),(R u57 Z2969 57),(R u65 Z239 65)⟩,⟨(R Z564 u79 79),(R (R Z2005 u111 111) u119 119),Z3559,(R Z564 u79 79)⟩,⟨Z950,(R (R Z2193 u47 47) u59 59),Z3875,Z950⟩,⟨Z1211,(R (R Z2484 u111 111) u128 128),Z1211,Z1211⟩⟩,⟨⟨Z330,(R Z1770 u33 33),(R (R Z3119 u123 123) u128 128),Z330⟩,⟨Z671,Z2040,Z3641,Z671⟩,⟨(R u82 Z998 82),Z2233,Z3914,(R u82 Z998 82)⟩,⟨(R (R (R Z1286 u81 81) u93 93) u121 121),Z2653,(R (R (R Z1286 u81 81) u93 93) u121 121),(R (R (R Z1286 u81 81) u93 93) u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1390 u95 95) u123 123),Z2753,(R u65 Z115 65)⟩,⟨(R u65 Z441 65),(R u98 Z1828 98),Z3323,(R u65 Z441 65)⟩,⟨(R u32 (R u15 Z785 15) 32),(R u57 (R u45 Z2070 45) 57),Z3760,(R u32 (R u15 Z785 15) 32)⟩,⟨(R u82 Z1109 82),Z2268,Z4030,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1430,Z2901,(R u1 Z207 1)⟩,⟨(R u15 Z524 15),(R u98 Z1937 98),Z3489,(R u15 Z524 15)⟩,⟨(R (R Z828 u79 79) u96 96),(R u98 Z2148 98),Z3830,(R (R Z828 u79 79) u96 96)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u126 Z2369 126),Z4115,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z293,(R u32 (R Z1631 u31 31) 32),(R (R Z3015 u114 114) u121 121),Z293⟩,⟨Z608,Z2011,Z3602,Z608⟩,⟨Z961,Z2200,Z3883,Z961⟩,⟨Z1218,Z2594,Z1218,Z1218⟩⟩,⟨⟨Z345,Z1780,(R Z3123 u128 128),Z345⟩,⟨Z722,Z2044,Z3680,Z722⟩,⟨(R u82 Z1011 82),Z2241,(R (R Z3924 u29 29) u93 93),(R u82 Z1011 82)⟩,⟨(R u18 Z1299 18),Z2664,(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1325 82),Z2681,(R u65 Z25 65)⟩,⟨Z398,(R Z1794 u97 97),(R u126 Z3220 126),Z398⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z2052,Z3688,(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨(R u53 Z1039 53),Z2254,Z3936,(R u53 Z1039 53)⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1399 32),(R u126 Z2794 126),(R u65 Z127 65)⟩,⟨(R u65 Z450 65),Z1850,Z3337,(R u65 Z450 65)⟩,⟨(R u32 Z793 32),(R (R Z2112 u97 97) u109 109),Z3787,(R u32 Z793 32)⟩,⟨Z1129,(R u45 Z2285 45),Z4048,Z1129⟩⟩,⟨⟨(R u65 Z225 65),(R Z1446 u96 96),(R (R Z2910 u119 119) u128 128),(R u65 Z225 65)⟩,⟨Z542,Z1955,Z3517,Z542⟩,⟨(R u82 Z910 82),(R u98 Z2158 98),Z3848,(R u82 Z910 82)⟩,⟨(R u32 Z1191 32),Z2446,Z4137,(R u32 Z1191 32)⟩⟩,⟨⟨Z310,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z3094 u59 59),Z310⟩,⟨Z618,Z2019,Z3618,Z618⟩,⟨(R Z967 u81 81),(R (R Z2221 u111 111) u123 123),Z3896,(R Z967 u81 81)⟩,⟨(R Z1233 u96 96),Z2630,(R Z1233 u96 96),(R Z1233 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1343,(R Z2696 u114 114),(R u1 Z89 1)⟩,⟨Z406,(R u34 Z1801 34),(R u63 Z3270 63),Z406⟩,⟨(R u15 Z778 15),Z2056,Z3721,(R u15 Z778 15)⟩,⟨Z1076,Z2258,Z3949,Z1076⟩⟩,⟨⟨Z184,(R u32 Z1406 32),Z2875,Z184⟩,⟨(R Z509 u66 66),(R u53 (R u45 Z1872 45) 53),Z3460,(R Z509 u66 66)⟩,⟨Z814,(R u34 Z2119 34),Z3805,Z814⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R (R u45 Z2302 45) u47 47) u61 61),(R (R Z4059 u29 29) u93 93),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1525 u29 29) u62 62),(R (R (R u57 Z2934 57) u59 59) u61 61),(R u65 Z233 65)⟩,⟨Z558,(R (R Z1983 u47 47) u55 55),Z3542,Z558⟩,⟨Z935,Z2170,Z3861,Z935⟩,⟨(R u32 Z1200 32),Z2472,(R u32 Z1200 32),(R u32 Z1200 32)⟩⟩,⟨⟨(R u15 Z318 15),Z1765,Z3113,(R u15 Z318 15)⟩,⟨(R (R (R Z667 u79 79) u93 93) u109 109),Z2028,Z3633,(R (R (R Z667 u79 79) u93 93) u109 109)⟩,⟨(R u18 Z982 18),Z2228,Z3907,(R u18 Z982 18)⟩,⟨(R u57 Z1251 57),(R (R (R Z2646 u113 113) u119 119) u123 123),(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1366 u31 31) u59 59),(R (R (R u53 Z2722 53) u55 55) u61 61),(R u1 Z102 1)⟩,⟨(R u1 Z421 1),(R u34 Z1812 34),(R u63 (R u32 Z3274 32) 63),(R u1 Z421 1)⟩,⟨(R u15 Z782 15),Z2060,Z3739,(R u15 Z782 15)⟩,⟨(R u18 Z1087 18),Z2265,Z3957,(R u18 Z1087 18)⟩⟩,⟨⟨Z194,(R u32 Z1413 32),(R Z2884 u55 55),Z194⟩,⟨(R u15 Z518 15),(R u34 Z1916 34),Z3465,(R u15 Z518 15)⟩,⟨(R (R Z824 u79 79) u96 96),(R u34 Z2134 34),Z3823,(R (R Z824 u79 79) u96 96)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u45 Z2333 45),Z4108,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z275,(R u32 Z1620 32),(R (R Z2991 u50 50) u62 62),Z275⟩,⟨Z588,(R (R Z2008 u111 111) u119 119),Z3561,Z588⟩,⟨Z951,(R (R Z2195 u47 47) u59 59),Z3880,Z951⟩,⟨Z1212,(R (R Z2485 u111 111) u128 128),Z1212,Z1212⟩⟩,⟨⟨Z333,Z1777,(R (R Z3120 u123 123) u128 128),Z333⟩,⟨Z719,Z2041,Z3642,Z719⟩,⟨(R u82 Z1000 82),Z2235,Z3916,(R u82 Z1000 82)⟩,⟨Z1288,Z2654,Z1288,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1392 u95 95) u123 123),(R u53 Z2756 53),(R u65 Z117 65)⟩,⟨(R u65 Z443 65),(R u98 Z1836 98),Z3325,(R u65 Z443 65)⟩,⟨(R u15 Z786 15),(R u57 (R u45 Z2076 45) 57),Z3761,(R u15 Z786 15)⟩,⟨(R u82 Z1113 82),Z2269,(R (R Z4034 u29 29) u93 93),(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1436,Z2904,(R u1 Z211 1)⟩,⟨(R u15 Z525 15),(R u98 Z1942 98),Z3493,(R u15 Z525 15)⟩,⟨(R Z829 u96 96),(R u98 Z2151 98),Z3831,(R Z829 u96 96)⟩,⟨Z1182,Z2370,Z4118,Z1182⟩⟩,⟨⟨(R Z296 u66 66),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3071,(R Z296 u66 66)⟩,⟨Z613,Z2013,Z3613,Z613⟩,⟨Z962,Z2205,Z3884,Z962⟩,⟨Z1224,(R (R Z2615 u55 55) u59 59),Z1224,Z1224⟩⟩,⟨⟨(R Z347 u79 79),Z1789,(R u126 (R u125 Z3208 125) 126),(R Z347 u79 79)⟩,⟨Z723,Z2045,Z3682,Z723⟩,⟨(R u82 Z1012 82),Z2242,Z3928,(R u82 Z1012 82)⟩,⟨(R u18 Z1305 18),(R Z2673 u50 50),(R u18 Z1305 18),(R u18 Z1305 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1328 82),Z2682,(R u65 Z28 65)⟩,⟨Z399,(R Z1795 u97 97),(R (R u126 Z3229 126) u128 128),Z399⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z2053,Z3716,(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨(R (R Z1044 u17 17) u29 29),Z2255,Z3938,(R (R Z1044 u17 17) u29 29)⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1400 32),Z2795,(R u65 Z128 65)⟩,⟨(R u65 Z452 65),Z1852,Z3339,(R u65 Z452 65)⟩,⟨Z795,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3789,Z795⟩,⟨Z1130,(R (R (R u45 Z2297 45) u47 47) u61 61),(R (R Z4053 u29 29) u93 93),Z1130⟩⟩,⟨⟨(R u65 Z227 65),Z1500,(R Z2911 u128 128),(R u65 Z227 65)⟩,⟨Z546,Z1958,Z3521,Z546⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z2160 98),Z3854,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u32 Z1196 32),(R Z2458 u47 47),Z4139,(R u32 Z1196 32)⟩⟩,⟨⟨(R u15 Z314 15),Z1746,(R Z3096 u59 59),(R u15 Z314 15)⟩,⟨(R u45 (R u15 Z622 15) 45),Z2020,Z3619,(R u45 (R u15 Z622 15) 45)⟩,⟨(R Z969 u81 81),(R (R Z2222 u111 111) u123 123),Z3901,(R Z969 u81 81)⟩,⟨(R Z1234 u96 96),(R (R (R Z2641 u113 113) u119 119) u123 123),(R Z1234 u96 96),(R Z1234 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1355,(R Z2697 u114 114),(R u1 Z99 1)⟩,⟨(R u1 Z411 1),(R u34 Z1802 34),(R u63 (R u32 Z3271 32) 63),(R u1 Z411 1)⟩,⟨(R u15 Z779 15),Z2057,Z3722,(R u15 Z779 15)⟩,⟨(R u18 Z1077 18),Z2259,Z3950,(R u18 Z1077 18)⟩⟩,⟨⟨(R Z188 u66 66),(R u32 Z1407 32),Z2878,(R Z188 u66 66)⟩,⟨Z512,Z1882,Z3462,Z512⟩,⟨Z816,(R u34 Z2122 34),Z3806,Z816⟩,⟨(R (R Z1154 u31 31) u55 55),Z2329,(R (R Z4061 u29 29) u93 93),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z237 65),(R u126 Z1545 126),(R (R (R u57 Z2938 57) u59 59) u61 61),(R u65 Z237 65)⟩,⟨(R Z559 u79 79),(R (R Z1984 u47 47) u55 55),Z3543,(R Z559 u79 79)⟩,⟨(R Z938 u17 17),Z2179,Z3866,(R Z938 u17 17)⟩,⟨(R u32 Z1202 32),Z2479,(R u32 Z1202 32),(R u32 Z1202 32)⟩⟩,⟨⟨(R u15 Z320 15),(R Z1768 u33 33),Z3117,(R u15 Z320 15)⟩,⟨(R (R (R Z668 u79 79) u93 93) u109 109),Z2031,Z3635,(R (R (R Z668 u79 79) u93 93) u109 109)⟩,⟨(R u18 Z985 18),Z2229,Z3909,(R u18 Z985 18)⟩,⟨(R (R Z1256 u17 17) u29 29),Z2647,(R (R Z1256 u17 17) u29 29),(R (R Z1256 u17 17) u29 29)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1375,(R (R (R u53 Z2724 53) u55 55) u61 61),(R u1 Z103 1)⟩,⟨(R u65 Z434 65),(R u98 Z1826 98),Z3317,(R u65 Z434 65)⟩,⟨(R u32 (R u15 Z783 15) 32),Z2063,Z3756,(R u32 (R u15 Z783 15) 32)⟩,⟨(R u18 Z1094 18),Z2266,Z3959,(R u18 Z1094 18)⟩⟩,⟨⟨(R u1 Z205 1),Z1424,Z2897,(R u1 Z205 1)⟩,⟨(R u15 Z519 15),(R u98 Z1932 98),Z3467,(R u15 Z519 15)⟩,⟨(R (R Z826 u79 79) u96 96),(R u34 Z2135 34),Z3826,(R (R Z826 u79 79) u96 96)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u126 Z2367 126),Z4110,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z287,(R u32 (R Z1629 u31 31) 32),(R u126 Z3003 126),Z287⟩,⟨Z590,(R (R Z2009 u111 111) u119 119),Z3572,Z590⟩,⟨Z952,(R (R Z2196 u47 47) u59 59),Z3881,Z952⟩,⟨Z1214,(R (R Z2486 u111 111) u128 128),Z1214,Z1214⟩⟩,⟨⟨Z336,Z1778,(R Z3121 u123 123),Z336⟩,⟨Z720,Z2042,Z3644,Z720⟩,⟨(R u82 Z1007 82),Z2236,Z3918,(R u82 Z1007 82)⟩,⟨(R u18 Z1293 18),Z2655,(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1393 u95 95) u123 123),(R u53 Z2757 53),(R u65 Z118 65)⟩,⟨(R u65 Z446 65),(R u98 Z1837 98),Z3327,(R u65 Z446 65)⟩,⟨(R u32 (R u15 Z787 15) 32),(R u57 (R u45 Z2083 45) 57),Z3762,(R u32 (R u15 Z787 15) 32)⟩,⟨(R u82 Z1114 82),Z2270,Z4039,(R u82 Z1114 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1440,(R (R Z2906 u119 119) u128 128),(R u1 Z212 1)⟩,⟨(R u15 Z529 15),(R u98 Z1943 98),Z3495,(R u15 Z529 15)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z2152 98),Z3835,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u32 Z1184 32),(R u126 Z2371 126),Z4120,(R u32 Z1184 32)⟩⟩,⟨⟨Z300,(R u98 Z1735 98),Z3091,Z300⟩,⟨Z615,Z2014,Z3614,Z615⟩,⟨Z963,Z2211,Z3885,Z963⟩,⟨Z1227,(R (R Z2616 u55 55) u59 59),Z1227,Z1227⟩⟩,⟨⟨(R Z348 u79 79),Z1790,(R u126 (R u125 Z3209 125) 126),(R Z348 u79 79)⟩,⟨(R u15 Z725 15),Z2046,Z3683,(R u15 Z725 15)⟩,⟨Z1021,Z2250,Z3929,Z1021⟩,⟨(R u82 Z1316 82),Z2678,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)

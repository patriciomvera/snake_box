import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2527455 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 14228750536) (lf 131957301805228) (lf 133053390143546)) (node (lf 56628540153895) (lf 132505178595533) (lf 778303) (lf 56628540153895)) (node (lf 62126769446957) (lf 136903762043093) (lf 3359063) (lf 62126769446957)) (node (lf 136901614297269) (lf 63229100089443) (lf 1425454) (lf 136901614297269))) (node (node (lf 1695879) (lf 14027399367) (lf 1666395641519685682) (lf 131955220676686)) (node (lf 3825606697) (lf 120410953375891) (lf 3350935) (lf 3825606697)) (node (lf 63225610002451) (lf 9150562459341049888920) (lf 3162467) (lf 63225610002451)) (node (lf 11584834534455804051498) (lf 127008828350631) (lf 105563317338136) (lf 11584834534455804051498))) (node (node (lf 119309428007061) (lf 128657491853515) (lf 134706416484532) (lf 128657893703776)) (node (lf 10994520702001000833034) (lf 14832803989) (lf 3408175) (lf 10994520702001000833034)) (node (lf 16443154611) (lf 6510321749) (lf 3408241) (lf 16443154611)) (node (lf 4094074909) (lf 136905372803303) (lf 119857237147676) (lf 4094074909))) (node (node (lf 10478164998020239958028) (lf 12322848423588720623686) (lf 1990891) (lf 10478164998020239958028)) (node (lf 12684992653) (lf 14497276102) (lf 3522875) (lf 12684992653)) (node (lf 12349530290) (lf 6510338127) (lf 3187075) (lf 12349530290)) (node (lf 35738222010401) (lf 1630361895557480490) (lf 113261912113206) (lf 35738222010401)))) (node (node (node (lf 4764917767) (lf 47834057990151) (lf 13577380161132188991536) (lf 119859653066816)) (node (lf 100617059377319) (lf 132506252353741) (lf 1056865) (lf 100617059377319)) (node (lf 106114751783081) (lf 123709622509721) (lf 3359067) (lf 106114751783081)) (node (lf 101717107875993) (lf 133606435250403) (lf 1687630) (lf 101717107875993))) (node (node (lf 5570453523) (lf 15638077641) (lf 16309182643) (lf 126458199326806)) (node (lf 15637749927) (lf 1744981) (lf 3514795) (lf 15637749927)) (node (lf 102816619585683) (lf 1558297154291458130) (lf 3359079) (lf 102816619585683)) (node (lf 12685107371) (lf 127558852591782) (lf 123155503644696) (lf 12685107371))) (node (node (lf 118759605084296) (lf 5436448781) (lf 13872528070710125199448) (lf 128658296356966)) (node (lf 1417261) (lf 52232775720983) (lf 3522863) (lf 1417261)) (node (lf 12685058197) (lf 6241755165) (lf 3359091) (lf 12685058197)) (node (lf 106115557187741) (lf 136905372803273) (lf 131951865233436) (lf 106115557187741))) (node (node (lf 35736342732825) (lf 14027448523) (lf 1925307) (lf 35736342732825)) (node (lf 11142112670088899674150) (lf 66526426882133) (lf 3440961) (lf 11142112670088899674150)) (node (lf 66524279136309) (lf 1843297) (lf 3441021) (lf 66524279136309)) (node (lf 96718788228421268288176160) (lf 1062978719843958954) (lf 128655075131446) (lf 96718788228421268288176160)))) (node (node (node (lf 1630343) (lf 127008023060679) (lf 132506990739664) (lf 131954281152576)) (node (lf 127005875364007) (lf 50033618231379) (lf 8658034753) (lf 127005875364007)) (node (lf 132504104607913) (lf 136904298930389) (lf 3318163) (lf 132504104607913)) (node (lf 136902151184565) (lf 1892455) (lf 1884262) (lf 136902151184565))) (node (node (lf 1728659) (lf 1663051) (lf 8121131123) (lf 136353804124246)) (node (lf 12416524425) (lf 5973385237) (lf 3244321) (lf 12416524425)) (node (lf 1089973376486105234) (lf 14832853195) (lf 3342697) (lf 1089973376486105234)) (node (lf 35738222026781) (lf 62129454243913) (lf 133051108442136) (lf 35738222026781))) (node (node (lf 1794205) (lf 15906480331) (lf 136905641238745) (lf 131957099724906)) (node (lf 3288702989) (lf 12617996333166656897046) (lf 3424567) (lf 3288702989)) (node (lf 31339772796951) (lf 123709890928797) (lf 3342709) (lf 31339772796951)) (node (lf 4362592315) (lf 1117020816129196200) (lf 105564793733166) (lf 4362592315))) (node (node (lf 1297071879269613592) (lf 1712209) (lf 7852499005) (lf 1297071879269613592)) (node (lf 11879702695) (lf 66526426882121) (lf 3178821) (lf 11879702695)) (node (lf 66524279136281) (lf 106390194929471084095471648) (lf 3383707) (lf 66524279136281)) (node (lf 12953551032) (lf 7315742765) (lf 105565599039546) (lf 12953551032)))) (node (node (node (lf 5033517067) (lf 1035941177416278150) (lf 1990771) (lf 119860592590926)) (node (lf 1035927981128999046) (lf 12470404365078758055954) (lf 3162371) (lf 1035927981128999046)) (node (lf 32439284441139) (lf 123709622395033) (lf 3473761) (lf 32439284441139)) (node (lf 136901614182553) (lf 1612345848116068390) (lf 2031736) (lf 136901614182553))) (node (node (lf 47832447000599) (lf 58829174300683) (lf 8121131061) (lf 131956025983066)) (node (lf 58827831877675) (lf 14832836821) (lf 3309861) (lf 58827831877675)) (node (lf 7852204085) (lf 6510321755) (lf 3244397) (lf 7852204085)) (node (lf 4094124061) (lf 66528037642313) (lf 102265050841116) (lf 4094124061))) (node (node (lf 1794235) (lf 15906611405) (lf 136905574121688) (lf 136355548954736)) (node (lf 15906218155) (lf 118761685926086) (lf 3391803) (lf 15906218155)) (node (lf 11437260579666835849238) (lf 1008927827197264028) (lf 3424633) (lf 11437260579666835849238)) (node (lf 4228341807) (lf 59930564976683) (lf 133052584837166) (lf 4228341807))) (node (node (lf 1482925) (lf 62128917192783) (lf 1711438234930348092) (lf 1482925)) (node (lf 62125695688749) (lf 66526963769417) (lf 3359055) (lf 62125695688749)) (node (lf 66524816023577) (lf 15101296856) (lf 3506559) (lf 66524816023577)) (node (lf 178126521466952) (lf 132507057873101) (lf 123157785346106) (lf 178126521466952))))) (node (node (node (node (lf 1204359) (lf 1630279) (lf 1974385) (lf 136351925076026)) (node (lf 30239724199943) (lf 123709085573321) (lf 210015311609918) (lf 30239724199943)) (node (lf 62126769446953) (lf 119311441764505) (lf 3424599) (lf 62126769446953)) (node (lf 106115288719529) (lf 194620672491619) (lf 1490998) (lf 106115288719529))) (node (node (lf 1695919) (lf 14564270279) (lf 1666395090623021106) (lf 136353267253326)) (node (lf 7046897705) (lf 133605092909203) (lf 3416479) (lf 7046897705)) (node (lf 11289920815357093109778) (lf 9150593986187708924056) (lf 3260771) (lf 11289920815357093109778)) (node (lf 1414164371881812018) (lf 127558852821190) (lf 113259898847256) (lf 1414164371881812018))) (node (node (lf 101165338624136) (lf 5436448843) (lf 136355885252788) (lf 131956428636256)) (node (lf 129204361732267) (lf 1761367) (lf 3440943) (lf 129204361732267)) (node (lf 12685090997) (lf 6510321741) (lf 3441009) (lf 12685090997)) (node (lf 4094009373) (lf 132506789404873) (lf 123155772080156) (lf 4094009373))) (node (node (lf 12684861589) (lf 1504253957957607498) (lf 1990875) (lf 12684861589)) (node (lf 15906349229) (lf 14430126278) (lf 3350935) (lf 15906349229)) (node (lf 12349530278) (lf 6376087639) (lf 3375485) (lf 12349530278)) (node (lf 35737953509409) (lf 15906726115) (lf 119858981978166) (lf 35737953509409)))) (node (node (node (lf 1122439) (lf 12027736546106405347334) (lf 13577380161132188794928) (lf 123158187999296)) (node (lf 127005338443943) (lf 132506252353737) (lf 1056833) (lf 127005338443943)) (node (lf 132503030849705) (lf 136903762043081) (lf 3391835) (lf 132503030849705)) (node (lf 136901614297257) (lf 15705358563) (lf 1753174) (lf 136901614297257))) (node (node (lf 1220755) (lf 14027399305) (lf 133605898215603) (lf 128657222615126)) (node (lf 12416589993) (lf 6241820755) (lf 3547567) (lf 12416589993)) (node (lf 133603213631667) (lf 1558297154291458122) (lf 3408231) (lf 133603213631667)) (node (lf 1532083) (lf 127008761233574) (lf 126454038577176) (lf 1532083))) (node (node (lf 972878684850651272) (lf 7315628109) (lf 13872528070710125199416) (lf 131956831289446)) (node (lf 4094009387) (lf 48934106488855) (lf 3277107) (lf 4094009387)) (node (lf 16443220149) (lf 123709890978005) (lf 3391859) (lf 16443220149)) (node (lf 106115557138589) (lf 136905372803241) (lf 133051376877596) (lf 106115557138589))) (node (node (lf 53328528777241) (lf 14027448519) (lf 1794235) (lf 53328528777241)) (node (lf 1360121175547961386) (lf 48934106603545) (lf 3506497) (lf 1360121175547961386)) (node (lf 35737953558553) (lf 53332555735073) (lf 3506557) (lf 35737953558553)) (node (lf 96718788228421268019740704) (lf 1941613) (lf 131953610063926) (lf 96718788228421268019740704)))) (node (node (node (lf 13356032135) (lf 127008023109831) (lf 132506990739632) (lf 133053792796736)) (node (lf 127005875298439) (lf 63228026216531) (lf 8657969249) (lf 127005875298439)) (node (lf 864788446912544936) (lf 123709622493337) (lf 3375457) (lf 864788446912544936)) (node (lf 106115288604825) (lf 57731273482311) (lf 1917034) (lf 106115288604825))) (node (node (lf 14161436819) (lf 50033081294923) (lf 7852679253) (lf 123159932829786)) (node (lf 15637881001) (lf 7852499029) (lf 3178789) (lf 15637881001)) (node (lf 4094074931) (lf 1794259) (lf 3359083) (lf 4094074931)) (node (lf 4362575931) (lf 62129454243881) (lf 136349643374616) (lf 4362575931))) (node (node (lf 12550643859) (lf 14832771277) (lf 136905641238713) (lf 133056611369066)) (node (lf 7315365933) (lf 12617996333166656798742) (lf 3506487) (lf 7315365933)) (node (lf 31339772698647) (lf 123709890863261) (lf 3252619) (lf 31339772698647)) (node (lf 4362592311) (lf 1117024664621220008) (lf 126455514972206) (lf 4362592311))) (node (node (lf 160532187676712) (lf 62127843434573) (lf 7315628093) (lf 160532187676712)) (node (lf 96768768688294) (lf 66526426882073) (lf 3293509) (lf 96768768688294)) (node (lf 66524816023605) (lf 106390194929471083827036192) (lf 3408255) (lf 66524816023605)) (node (lf 12953551024) (lf 7584194637) (lf 113262180548666) (lf 12953551024)))) (node (node (node (lf 112711552966797) (lf 1035945575462789254) (lf 64329148424243) (lf 123159127523406)) (node (lf 1384489) (lf 133605092925651) (lf 3285391) (lf 1384489)) (node (lf 63225878454323) (lf 136904298930329) (lf 3490145) (lf 63225878454323)) (node (lf 9150418326558640242840) (lf 1612345298024710182) (lf 85772107743256) (lf 9150418326558640242840))) (node (node (lf 47832446984211) (lf 120410416455883) (lf 13724918087124272185396) (lf 133055537627226)) (node (lf 32438747488267) (lf 16443449557) (lf 3326245) (lf 32438747488267)) (node (lf 12416622771) (lf 53332555816989) (lf 3309933) (lf 12416622771)) (node (lf 4362575925) (lf 66528037642281) (lf 105563585773596) (lf 4362575925))) (node (node (lf 119859250954386) (lf 15906480269) (lf 136905574121656) (lf 136355683172466)) (node (lf 12685025453) (lf 118761685926086) (lf 3440955) (lf 12685025453)) (node (lf 11437260579116744491030) (lf 995415378645057692) (lf 3449251) (lf 11437260579116744491030)) (node (lf 4228309039) (lf 1630362445917470794) (lf 136351119769646) (lf 4228309039))) (node (node (lf 12081004712) (lf 62128917192781) (lf 1711438234393477180) (lf 12081004712)) (node (lf 35737416622121) (lf 66526963769369) (lf 3440975) (lf 35737416622121)) (node (lf 66524279021593) (lf 15101296848) (lf 3539327) (lf 66524279021593)) (node (lf 1679561) (lf 132507057873069) (lf 126456320278586) (lf 1679561))))) (node (node (node (node (lf 1196166) (lf 47834058006599) (lf 62129722695729) (lf 113262583201856)) (node (lf 56628540203047) (lf 132505178595529) (lf 1056889) (lf 56628540203047)) (node (lf 106114751783085) (lf 123709622509769) (lf 3473751) (lf 106114751783085)) (node (lf 106115288719513) (lf 194621209362531) (lf 1523770) (lf 106115288719513))) (node (node (lf 13825851526) (lf 15638012103) (lf 16443662563) (lf 119861129461846)) (node (lf 11879653543) (lf 981902380739747986) (lf 3449251) (lf 11879653543)) (node (lf 100617462112403) (lf 51133398278219) (lf 3309923) (lf 100617462112403)) (node (lf 1414164371881812010) (lf 127558852821158) (lf 117657945423896) (lf 1414164371881812010))) (node (node (lf 118757524668552) (lf 6241755211) (lf 2039929) (lf 133055940280416)) (node (lf 102266259734699) (lf 52232775721043) (lf 3457327) (lf 102266259734699)) (node (lf 12416622741) (lf 6510321693) (lf 3457393) (lf 12416622741)) (node (lf 106115557187765) (lf 132506789404841) (lf 126454307012636) (lf 106115557187765))) (node (node (lf 14832345237) (lf 1504253957957607494) (lf 1990843) (lf 14832345237)) (node (lf 1433647) (lf 1777753) (lf 3375425) (lf 1433647)) (node (lf 12282380454) (lf 6376087631) (lf 3391869) (lf 12282380454)) (node (lf 96718788228421268288241712) (lf 15906726059) (lf 123157516910646) (lf 96718788228421268288241712)))) (node (node (node (lf 11208302727) (lf 118211393167559) (lf 13577380161131920359472) (lf 126456722931776)) (node (lf 127005875314855) (lf 1080978823360118984) (lf 8658034801) (lf 127005875314855)) (node (lf 132504104607919) (lf 119311441666201) (lf 3490139) (lf 132504104607919)) (node (lf 136901614297241) (lf 16242229475) (lf 1785946) (lf 136901614297241))) (node (node (lf 12013707411) (lf 15638143177) (lf 1099011914909499570) (lf 131955757547606)) (node (lf 11879653513) (lf 6241853525) (lf 3383707) (lf 11879653513)) (node (lf 133602945163411) (lf 1558297154224275530) (lf 3424615) (lf 133602945163411)) (node (lf 1532075) (lf 1908841) (lf 128653061865496) (lf 1532075))) (node (node (lf 1286291) (lf 14027432139) (lf 13872528070710125068344) (lf 133056342933606)) (node (lf 7315234859) (lf 52232641470487) (lf 3359031) (lf 7315234859)) (node (lf 1499191) (lf 123709890977997) (lf 3424627) (lf 1499191)) (node (lf 106115557073053) (lf 1117024664621465768) (lf 136349911810076) (lf 106115557073053))) (node (node (lf 53330676293661) (lf 13893198023) (lf 133056612221114) (lf 53330676293661)) (node (lf 1360121175547961382) (lf 66526963769431) (lf 3522881) (lf 1360121175547961382)) (node (lf 66524816023607) (lf 106390194929471084095537232) (lf 3539325) (lf 66524816023607)) (node (lf 106115557171377) (lf 7584194667) (lf 133053121708086) (lf 106115557171377)))) (node (node (node (lf 92919001325703) (lf 127008023044231) (lf 132506990543024) (lf 136352327729216)) (node (lf 819750800968704134) (lf 50033618214931) (lf 8657969217) (lf 819750800968704134)) (node (lf 1080961229026328744) (lf 136903762026649) (lf 3408225) (lf 1080961229026328744)) (node (lf 136902151184553) (lf 1612345848116297798) (lf 1966192) (lf 136902151184553))) (node (node (lf 954862087250813074) (lf 58829979639883) (lf 7852679221) (lf 126458467762266)) (node (lf 1400875) (lf 14564368595) (lf 3227941) (lf 1400875)) (node (lf 4094107701) (lf 1810525) (lf 3391851) (lf 4094107701)) (node (lf 4094124085) (lf 66527500755017) (lf 95667980976156) (lf 4094124085))) (node (node (lf 1532051) (lf 15906513101) (lf 136905641107641) (lf 136355146301546)) (node (lf 11879686315) (lf 12617996332616565440534) (lf 3522871) (lf 11879686315)) (node (lf 11437260579666835947558) (lf 1008927827197329612) (lf 3375481) (lf 11437260579666835947558)) (node (lf 4362592303) (lf 1925227) (lf 128654538260526) (lf 4362592303))) (node (node (lf 1417385) (lf 53331750412361) (lf 1711438234930479196) (lf 1417385)) (node (lf 1450033) (lf 66526963769429) (lf 3342661) (lf 1450033)) (node (lf 66524279119897) (lf 123709890961617) (lf 3441023) (lf 66524279119897)) (node (lf 12953518256) (lf 7584194605) (lf 117660227125306) (lf 12953518256)))) (node (node (node (lf 13691617421) (lf 1646665) (lf 1666395641519816786) (lf 126457662455886)) (node (lf 3288670247) (lf 118211795902611) (lf 3293443) (lf 3288670247)) (node (lf 32439284424723) (lf 136903761928345) (lf 3514795) (lf 32439284424723)) (node (lf 9150449853405299277976) (lf 128108608643271) (lf 100065759117336) (lf 9150449853405299277976))) (node (node (lf 47832446984199) (lf 129206509478091) (lf 136905641320661) (lf 136354072559706)) (node (lf 58827831894059) (lf 14564368533) (lf 3162411) (lf 58827831894059)) (node (lf 12685058227) (lf 6241869901) (lf 3285391) (lf 12685058227)) (node (lf 4362575917) (lf 62129453998121) (lf 113260167282716) (lf 4362575917))) (node (node (lf 1286173) (lf 8707854109071898132620) (lf 136905573990584) (lf 1286173)) (node (lf 11879686285) (lf 14497276114) (lf 3473723) (lf 11879686285)) (node (lf 101167352135846) (lf 6510338139) (lf 3473785) (lf 101167352135846)) (node (lf 1581121) (lf 1630362445917470762) (lf 102266795671606) (lf 1581121))) (node (node (lf 1368103) (lf 62128917192777) (lf 1056863) (lf 1368103)) (node (lf 62125695688745) (lf 66526426767385) (lf 3490127) (lf 62125695688745)) (node (lf 106115288719541) (lf 15101264080) (lf 1245208) (lf 106115288719541)) (node (lf 1745097) (lf 132507057627309) (lf 128655343566906) (lf 1745097))))) (node (node (node (node (lf 1105927) (lf 56630687948871) (lf 13577380161132188991568) (lf 117660629778496)) (node (lf 56628540137479) (lf 132506252353743) (lf 1056881) (lf 56628540137479)) (node (lf 132503030849709) (lf 136904298930391) (lf 3490135) (lf 132503030849709)) (node (lf 136902151184567) (lf 194621209395299) (lf 1572928) (lf 136902151184567))) (node (node (lf 3422740499) (lf 14564335817) (lf 16443662515) (lf 123159664394326)) (node (lf 12416524455) (lf 1089990970819895442) (lf 3482023) (lf 12416524455)) (node (lf 133602945179827) (lf 12765570287955625001034) (lf 3342691) (lf 133602945179827)) (node (lf 1414164371814629418) (lf 1044962122311188646) (lf 119856968712216) (lf 1414164371814629418))) (node (node (lf 118759605084308) (lf 7315529805) (lf 66528306077753) (lf 136354475212896)) (node (lf 128655344107691) (lf 48934106587159) (lf 3506479) (lf 128655344107691)) (node (lf 16443187381) (lf 6241820701) (lf 3482023) (lf 16443187381)) (node (lf 106115557187757) (lf 136904835915945) (lf 128653330300956) (lf 106115557187757))) (node (node (lf 990895282651824268) (lf 1504253957890457670) (lf 1925339) (lf 990895282651824268)) (node (lf 34637770743847) (lf 53332287348821) (lf 3408193) (lf 34637770743847)) (node (lf 1515577) (lf 6376054863) (lf 3416479) (lf 1515577)) (node (lf 96718788228421268288241696) (lf 15772442795) (lf 126456051843126) (lf 96718788228421268288241696)))) (node (node (node (lf 1368199) (lf 127007486189767) (lf 132507057856689) (lf 128655746220096)) (node (lf 100617059360903) (lf 1728595) (lf 8658034785) (lf 100617059360903)) (node (lf 132504104607917) (lf 136903762043033) (lf 3539291) (lf 132504104607917)) (node (lf 106115288703129) (lf 16242262243) (lf 1835104) (lf 106115288703129))) (node (node (lf 1466515) (lf 14564270217) (lf 2007157) (lf 133055269191766)) (node (lf 15637815465) (lf 7852466261) (lf 3490077) (lf 15637815465)) (node (lf 837769598330101906) (lf 14832853203) (lf 3457383) (lf 837769598330101906)) (node (lf 1548349) (lf 66528037642343) (lf 131951596797976) (lf 1548349))) (node (node (lf 1532061) (lf 14832738507) (lf 13872528070709319761976) (lf 136354877866086)) (node (lf 4094042157) (lf 12617996333166656897094) (lf 3408183) (lf 4094042157)) (node (lf 31339772796967) (lf 123709890977949) (lf 3277173) (lf 31339772796967)) (node (lf 851282596235411612) (lf 1080992019110232232) (lf 102266258800686) (lf 851282596235411612))) (node (node (lf 53330676293657) (lf 114363102478534) (lf 7852630109) (lf 53330676293657)) (node (lf 1360121175480811558) (lf 53332287348761) (lf 3547567) (lf 1360121175480811558)) (node (lf 66524279136297) (lf 106390194929471084095537184) (lf 3359103) (lf 66524279136297)) (node (lf 106115490054320) (lf 7315742797) (lf 136351656640566) (lf 106115490054320)))) (node (node (node (lf 109962438189190) (lf 963883583378350214) (lf 132506722107568) (lf 117661569302606)) (node (lf 1035923583082487942) (lf 63227757748243) (lf 8657838145) (lf 1035923583082487942)) (node (lf 1466419) (lf 136904298930377) (lf 3440993) (lf 1466419)) (node (lf 136902151184537) (lf 1612345848116297766) (lf 1982578) (lf 136902151184537))) (node (node (lf 954862087519248530) (lf 50033081278475) (lf 8121131093) (lf 128657491050586)) (node (lf 32438747504683) (lf 14832804051) (lf 3260709) (lf 32438747504683)) (node (lf 3825639445) (lf 53332555817037) (lf 3457387) (lf 3825639445)) (node (lf 4094124077) (lf 66527500754985) (lf 100066027552796) (lf 4094124077))) (node (node (lf 1794195) (lf 14027432077) (lf 136904835801273) (lf 133057014022256)) (node (lf 12684992683) (lf 119311441748167) (lf 3359035) (lf 12684992683)) (node (lf 11437260579666835947542) (lf 1008927827197329564) (lf 3408249) (lf 11437260579666835947542)) (node (lf 4228341815) (lf 59930565173323) (lf 131953073193006) (lf 4228341815))) (node (node (lf 1482921) (lf 62127843434569) (lf 1711438234930479164) (lf 1482921)) (node (lf 35737416622125) (lf 66526426865689) (lf 3293511) (lf 35737416622125)) (node (lf 66524816023593) (lf 123709823844560) (lf 3473791) (lf 66524816023593)) (node (lf 630857) (lf 13429734148749316948012) (lf 119859250413626) (lf 630857)))) (node (node (node (lf 1433735) (lf 5973352521) (lf 1666395641519816754) (lf 128656685744206)) (node (lf 3825541159) (lf 133605361377491) (lf 3326211) (lf 3825541159)) (node (lf 63225878470707) (lf 8265118743802991411352) (lf 3539297) (lf 63225878470707)) (node (lf 1531963) (lf 128108608413863) (lf 102264782405656) (lf 1531963))) (node (node (lf 1253401) (lf 119860593524939) (lf 136905641320629) (lf 126458870415456)) (node (lf 58827831861259) (lf 16443482325) (lf 3359023) (lf 58827831861259)) (node (lf 12148170901) (lf 6241869853) (lf 3375473) (lf 12148170901)) (node (lf 4362575901) (lf 13282160193960348811304) (lf 117658213859356) (lf 4362575901))) (node (node (lf 10478164998020239958036) (lf 1695823) (lf 136904768684216) (lf 10478164998020239958036)) (node (lf 15906250925) (lf 118761685926086) (lf 3506491) (lf 15906250925)) (node (lf 101167352135846) (lf 6510338135) (lf 3506553) (lf 101167352135846)) (node (lf 35738222010417) (lf 1630362445917274154) (lf 105565330604086) (lf 35738222010417))) (node (node (lf 30239724216359) (lf 123709085573325) (lf 1056831) (lf 30239724216359)) (node (lf 62126769446959) (lf 123709622509781) (lf 3162451) (lf 62126769446959)) (node (lf 101717107974297) (lf 1859683) (lf 1277980) (lf 101717107974297)) (node (lf 1745101) (lf 130307833036972) (lf 131953878499386) (lf 1745101))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19762c080ff0b0d 0x14a232fc2270401 0x156c26145298ae2 0xebc32346618a5a) (w 0xbec2d546638c7e 0x199e2b884e48ccb 0x196432182fb0b5d 0x13b625584ec8cd3)) (q (w 0x18fa335c2fb0af9 0x1562332c64f0cca 0x13a6274866d8ab6 0x150a335c66b0b31) (w 0x802337c5590ab6 0x15c425f4671861a 0x15642ad8516897f 0x19d61d784488ce7))) (q (q (w 0x19de256856f0905 0x15c42aa46798aaa 0x12942ac844c8cf7 0x19f62b885128ab3) (w 0x120c28985710add 0x1552340c3730cff 0x15c426b46838a52 0x14be253852e89af)) (q (w 0x19e433a46858736 0x133633d84cc8d0f 0x58233dc6790895 0x8a41e9468982ce) (w 0x1a3605483d28d17 0x1a3e2b785710a7d 0x3a2348c4a90abd 0x19e42264693810a)))) (q (q (q (w 0x1a562bc84828cf3 0x177234bc1d90ba1 0x3aa34cc1d103a6 0x7442e7469b817a) (w 0x5b40aa45cf83aa 0x8941cf83d08d3b 0x1a860d981e48d3f 0x11da351c1470885)) (q (w 0x1a962428439036a 0x1a9e20b82550825 0x3f607e83bb0811 0x1aa6110822705c1) (w 0xebc227866f0811 0x4ba355c48507da 0x2441d246ad8276 0x1ac60c7807a8d5f))) (q (q (w 0x1ace2b285670a29 0x158a35ac28706f9 0x7440f446b7895a 0x1aee28e851a8d73) (w 0xdf235ec11103e9 0x147427e46bf8516 0x1342263c4c709fb 0x159c27344a5894a)) (q (w 0x15c428444d18aca 0x137a360c5130a13 0x159c26c46c38952 0x1b0e361850c8d8b) (w 0x12363c5090ac5 0x36c0e746c9809a 0x1b360f881f50d97 0x12ec0fc84a109e9))))) (q (q (q (q (w 0x1b4614182008d9f 0x1b42369c21304dd 0x15d424146d5869a 0x1b5e06f81f28aeb) (w 0x19c2358c1930d61 0x24407946718606 0x1b6e14f82d88db3 0x1b761b283670c49)) (q (w 0x80236fc4a70989 0x15c00246e184fe 0x1a46348844c8dc7 0x134a372c4e90899) (w 0x156c28144d38952 0x14062b885008a07 0x151c2bb46e78aaa 0x3b4262c483098a))) (q (q (w 0x1bae0c280428dd3 0x141a264c4ab0991 0x4140f946918d22 0x1bbe2b385648ddb) (w 0x191a378c0af08b5 0x1bce2f2860b02da 0x12a6254851b06e1 0x80228dc10900f5)) (q (w 0x41403d46f58696 0x48c24d84ca8def 0x13c40fc4123896e 0x12de0c9807a8937) (w 0x128603984a10975 0x4de0fc813709ea 0x1225dc1090ded 0x4340f744cb80aa)))) (q (q (q (w 0x1bee36284ce8df3 0x144c27cc57109f1 0x1bfe2b3850a8dfb 0x1c0624584850c29) (w 0x191a381c2930651 0x7ca382c48d0926 0x93c1004707821e 0x57a384c37b04de)) (q (w 0x1c2e04884bb027a 0x5240158063006d 0x7c43758049057a 0xa4c31a42bd830a) (w 0x15ba386c64d0dd7 0x7a624181e90cce 0x199e30482930c25 0x199a2dac1bf0b69))) (q (q (w 0xda387c46708c2 0x19601582c100ca 0xda388c3810c81 0xa7416e413f827e) (w 0xf42389c303053b 0x1c5620a84130452 0x19622bcc51d0af1 0x1c163828643091e)) (q (w 0x1c5e113822d082d 0x18ca253c4a70a89 0x10022a2c5c3067e 0x15c4299440184aa) (w 0x101c337844e8a67 0x6e405e81a48cdf 0x1d403c819a8e33 0x15362ad854c8e37)))))) (q (q (q (q (q (w 0xffa2b8c5710a91 0x1c7620b841304aa 0xf4420b471f8166 0xffc0fd82550e43) (w 0x2ac08947238e2a 0x1c9e1ae858c8e4b 0x79a394c0210009 0x18d2395c47909a2)) (q (w 0x14fa396c5e3010a 0x159c267472f8ae2 0x1ade35b85488e63 0x113a399c143039d) (w 0xebc33747358aaa 0x155a337c47d07da 0x35403d47378dde 0x12662b084988e73))) (q (q (w 0x1cee03980010966 0x155239ec5670a95 0x55a39fc41f0ae2 0x1554267844d0592) (w 0x15242a584ad0946 0x1132164c48108fa 0xb341628157099a 0x120423e82c90842)) (q (w 0xb2605e80ee858b 0x572117c22f002d 0x15642b442cd822e 0x12b637785408947) (w 0x1082267c0d7018d 0x133422745498862 0x159c26044cd82b2 0x5b42d944d989b2)))) (q (q (q (w 0x73c0f7454b82d6 0x1d403b85598222 0x180c05e85da8e83 0x1d1614282008e87) (w 0x11e2255c4ab09c1 0x2141cd44e18862 0x1d2626b85628e8f 0x163a162c4310589)) (q (w 0x1bec0aa47278e4e 0x1d2e05280968df7 0x14da3a6c01f0009 0x47c0d145378a8e) (w 0x1d3e05e83de8a8f 0x68229ac5670a69 0x158427f47518956 0x1d4e011858089ff))) (q (q (w 0xdf436ac34b0da9 0xa1c1bb475586f2 0x1d661b1858c8eaf 0x11ea3adc0ff0b29) (w 0x52c03d475d87da 0x1d860b886148ebf 0xb7410682ff0401 0x88c10c476385c6)) (q (w 0x1d9e17182dd0ecb 0x14b23b4c3ed0815 0x4c40b0452d8ab6 0x1dae1a682008ab7) (w 0x8023b6c1b90b75 0x2bc1e8476f8572 0x8023b8c411082a 0x10523b9c2ff060a))))) (q (q (q (q (w 0xc5c1004775850e 0x142e398850a8eef 0x17c2398c0750339 0x1dcc1704779817a) (w 0x1df615b82008ef7 0x116422f81470881 0x1e061a5876a8eff 0xf3a3c1c2f30899)) (q (w 0x1e1622c845d0166 0xf7a3c3c0af08bd 0xa0c37047898a6e 0x100407186d68dc3) (w 0x1b5e143826e8803 0x5843c5c0a7012d 0xd942c6478d82ca 0x7d40a181f28f1f))) (q (q (w 0x1dc03c81150f23 0x1e3e3c785888f27 0x7e4000849909e1 0x13c609e81f08933) (w 0x1cea097c6ad025e 0x110a356c119023a 0x2ac0cd47958296 0x8023cbc1f303e2)) (q (w 0x734033428b8516 0xdf412983788f33 0x7ec0ff83210f37 0x18641b186168643) (w 0xd9c2c446dd8dba 0x1b3e36780728f3b 0x1e7e0fa80db03e1 0xde23cec79d0b15)))) (q (q (q (w 0x11ea3d0c37b044e 0x7fc1ac47a3867e 0x19c4170435786ae 0xb8c11182dc86b3) (w 0x48e09180728ce3 0x12ea221c2bb0885 0x4940b047a582fa 0x1ea621886788f4f)) (q (w 0x15ca3d5c67f06dd 0x120c19387ad8dfe 0x1ebe1ae84890672 0x47c194850b02ad) (w 0x1262285c1d70526 0x1ea11bc233046e 0x6fc0f347b181c6 0x1b940f347b38916))) (q (q (w 0xa341bb44918922 0x1ed612c83fe8dcb 0xdb23dbc1110825 0x1bf613c82630dfa) (w 0x12623dcc3c1082d 0x80214ac2950522 0x105a24cc3190626 0x1dda3ddc0f5075a)) (q (w 0xa2414547778622 0x104406f87b48517 0x84c17147b5882e 0xca4360836e8f7b) (w 0x2c605880168d83 0x134e0ab84d30a0d 0xdca3dfc19500f5 0xbec1b747c184ea))))))) (q (q (q (q (q (q (w 0x120c2bc85068f87 0x1f162b984828af3 0x1eaa3e3c3450f55 0x159c2b947c98672) (w 0x159e24185658aca 0x13d40fc457388ea 0x1f2e0c1807a89eb 0x12a3e6c56308ed)) (q (w 0x19f41b6404b802e 0x1474283456f8ade 0x120c2b2847a8a0f 0x19f6255857a8acb) (w 0x13523e7c483034e 0x55c2bd84d589de 0xe40b884ef8906 0x15960dc85648fa3))) (q (q (w 0x68a3e9c01104dd 0x59c0fa47d58372 0x9bc3e9821a8faf 0x1f6e18387848fb3) (w 0x57a347c68f0905 0x2341d247dd8306 0x4c10b47df878e 0xeaa3f0c3a3074a)) (q (w 0x1162346c3a30d1a 0x2a41e747e38782 0x1f962178478879f 0x120a0fcc4f303f1) (w 0x147428644f38ade 0x68c33e84828a1b 0x19f6087807a8adf 0x1eb624187ad0651)))) (q (q (q (w 0x1f9e1bd82b906f9 0xb623f4c20704c1 0xf0420847eb8426 0x1b9615b86e48fdb) (w 0x11723f7c07d072d 0xb409f47f1830e 0x4fe15f8794805b 0x3f233ac48d0ce9)) (q (w 0x74435040fd891a 0x1a760e9869c8d43 0x1bf2385c1ed0e15 0xd743e446fd8926) (w 0x1b061ae86c08f2b 0x224ec49d0001 0x12cc0394001893e 0x12ce25a8072893f))) (q (q (w 0x120a039c4b900e5 0x15dc24144b58af6 0x12be28e84ae8907 0x12f225cc5610a41) (w 0x154c25944bd8ac2 0x147629e85228967 0x127227bc51109ed 0x14440fc449d8a22)) (q (w 0x6271800083f3 0x1a82271c0a90d3d 0x76438c45118916 0x148e1b086fc8a43) (w 0x142a29ec4890f29 0xba40fc450b86c6 0x80c137455385e2 0x15de06b807a8ac3))))) (q (q (q (q (w 0x1c822bdc2350fd1 0x1dc41ff80df00ea 0x1a860d881e68d3f 0x1bf61da83b70d9d) (w 0x139238cc0030f19 0x1a3c20547218cee 0x1fa6088807a8f2b 0x1b9e22686e705a1)) (q (w 0x9ba3f9c10f0fd1 0x37c1ff47f58482 0xcaa1ffc411082e 0x6e419f847b0d8e) (w 0x1fe621e87e28fef 0x149a3fdc6ff0f89 0x12b423b40018002 0x1ece03487b2895b))) (q (q (w 0x1ff60f584e9089d 0x80c1d6807d0751 0x2006001805a8fff 0x73a401c12d02c1) (w 0x1ed2402c11500ee 0x45c34448078782 0x1e561f687948d13 0xb8a404c2a305c5)) (q (w 0xc443fc480b842a 0x3d40d781f2901b 0x14ae377852a901f 0x1b9a363c6c70651) (w 0x59c0f846e78072 0x1efe0c887be9023 0x3d423d83eb0829 0x1f5e07a87d69027)))) (q (q (q (w 0x1b1e0dc86c708f1 0xc9c20e83d708e9 0x155c28485710dde 0x106c19443d78aaa) (w 0x105240ac4790faa 0xe4168481787f6 0x1b9e0b886e69033 0x107240dc205046d)) (q (w 0x7e429d481d885e 0x207e069853b87ee 0xdea410c0010705 0xcfc363482384e2) (w 0x20960e5807a8d8f 0x1b3a413c10f0222 0x10321fac3f507e6 0x59c22381f501ea))) (q (q (w 0x7c406d81149053 0x20a4227482b83ea 0x1554224853f0aaa 0x5e40d984909053) (w 0x20be0e381f2905b 0x1a3c2034831821e 0x20ce1e087e08d1f 0x104a41ac28f05b9)) (q (w 0xcfc40a483787f6 0x1c660198718902b 0x20e6033802b0069 0x45241dc20305c5) (w 0x7c40fa80db015a 0xb8a41ec2bd030a 0x1aec1b6483f8022 0x13ce13c84f29083)))))) (q (q (q (q (q (w 0x7d2051c0a3077d 0xfb423a43bf896e 0x80c14782d8896f 0xfde29c83f69087) (w 0x14e620a82290825 0x1ea422c20904cd 0x28c2264847824e 0xa414c40a38892)) (q (w 0xf6a014c41f083a 0x28a122c24b048a 0x1acc1b740a383ee 0x10c425b41f788f2) (w 0xeac11283a48533 0x1ace10a82e0896f 0x5820f5c4e503d5 0xa2c1bd4849805e))) (q (q (w 0x6cc39086b89097 0x213e10382ce909b 0x9cc428c3f3080d 0x212c17f837884e7) (w 0x84610882e090a7 0xf0e0fd83c307fd 0x1a52095c12b02bd 0x4c04a44a98952)) (q (w 0x4c204ac3a50746 0x21560b281630276 0xb9422e48578126 0xf24100485982ce) (w 0xc2c180820090b7 0xe8c11187e090bb 0xc7418a82008fc3 0x217e0cb81f4863b)))) (q (q (q (w 0xf043f182bf0efd 0xae4129865e90c3 0x7f41e4877e8cbf 0x21961fc841090c7) (w 0x79a433c19708bd 0x6cc35c48698366 0x7f4114877e8d73 0x127c25e80c08eff)) (q (w 0x15d42a6841c8183 0x21ae0a58440897b 0x44a436c18b08bd 0x60403d486f81aa) (w 0x81401d823690e3 0x213e149884e90e7 0x213a432c28b10c9 0x89c1e145798af2))) (q (q (w 0x21de0e6882490eb 0x158243cc18d08b9 0x6e440a45618462 0xb3c2b08326902b) (w 0x8022b0c5010a12 0x88c3ec487b87f2 0x36c3af487d84de 0x206617788188ebf)) (q (w 0xb4416780090415 0x82e339836e8013 0x40608081030941 0x7c2081c2930ac1) (w 0x93c3b74561830e 0x1a54286832a8ce7 0x220615182dc90ff 0x1b4c441c2510821))))) (q (q (q (q (w 0x9ba442c2810782 0xa043a24887847a 0x7ec11e87d88e8b 0x222e12086d29113) (w 0xffa446c0e303e5 0x8941ff48839106 0x7ec23184610fea 0x2fc1f04225850a)) (q (w 0x224615a82a6911f 0x1ef2449c21305c1 0x8b434648958062 0x66422f48978746) (w 0x2fc39d4199878e 0x226614982d08e77 0x124244dc293059d 0x1b0c0d244918862))) (q (q (w 0x227611187f48d87 0x69244fc2bf0401 0x96420848a18956 0x9fc3bb48a38402) (w 0x229e0ca845e914b 0x11740f882bf10d5 0x22a60e2807a90d7 0x116c455c2bb0881)) (q (w 0x7de1a281f6915b 0x11fc21884a308f1 0x10e421b83f48947 0x22c60e387be915f) (w 0x4da459c6f30895 0x28406882490562 0x17ba02fc06100be 0x6e423d406182f2)))) (q (q (q (w 0xee41dd83f48143 0x5cc0dd81e681a3 0xd4c1a88200826f 0x3dc07d80728377) (w 0xac615187bc8493 0xa92360c33b0d81 0xce41b648b5856a 0x1dae15c876a916f)) (q (w 0x1dda45cc0c701e5 0x7d245dc31110ca 0x63c0f848bd8326 0x7c2460c1cb117f) (w 0xebc3fe48c38396 0x1a0c1cc47fd81fe 0x441704683889e 0x22e04580f2918b))) (q (q (w 0x802454c1c71151 0xc3c2d4420f841e 0x1332463c16b0de6 0xe8c1d583ad00fa) (w 0x1d40838714899b 0x232e44882e09193 0x58a150c2a10ecd 0x41c348cd8122)) (q (w 0x233e23086408003 0x68a463c8c70bc9 0x15c39446fb8df6 0xd842c4872711a3) (w 0x29c2ad47278b1e 0x156e42a809700ee 0x1082469c8cb05c5 0x1cf421048d5823e)))))))) (q (q (q (q (q (q (q (w 0x236626480e891af 0x1d9246dc11f02a9 0x1d9617182dd0022 0x23762ad800f10a9) (w 0x237e00780110755 0x1612470c2b905b9 0x3b42c048e38366 0xb1608f82c491cb)) (q (w 0x3a40d0807d0599 0x11da473c4c90956 0xf041d247378e6e 0x4640da81a091d3) (w 0xd4437041b583ae 0x21ea475c37906fa 0x34423d487b8e2e 0x23be452837a91db))) (q (q (w 0x11da478c72706f2 0xe0420f48f387da 0xf261e4841091eb 0x162247bc20704c9) (w 0x131407748f984f2 0x23ee29e8608898b 0x12d247ec1db0b05 0x133c07947518ea2)) (q (w 0x23fe0c28582899f 0x23fe47f81d70b09 0x64c0c7882f00f5 0x24060e3807a905f) (w 0x1bda417c82f11fd 0x1bde4178193031e 0x1bdc417c8fd0b01 0x7c2c046f7830a)))) (q (q (q (w 0xcbc15b82a691fb 0x1cfe39f844a865f 0x23fe23f87370895 0x59237bc6f70b0d) (w 0xebc47f4903811e 0x82c22648ff87da 0x8401180968417 0x1a5e34b85f0920b)) (q (w 0xeac0b2812d071d 0x7642ef85d10e9a 0x12dc10b45d183ae 0x24261c483aa920f) (w 0x3ca485c2930d8d 0xa92055c0ab014e 0xbc0b2490d856e 0x24460ea8580921f))) (q (q (w 0x74c2c149138dee 0x245602a858483a7 0x74448a4917800a 0x1bde00f80050dee) (w 0x244a48ac80b0ec9 0xa7c02d46f78dee 0x16040ec85849227 0x246e0be807a9233)) (q (w 0x24763b280910049 0x16e248fc7bd1209 0x2472490c59f00d6 0xbc0b280a7123e) (w 0x1b0248ec0050062 0xbec2cd46c188fe 0x7642c0491f8b9a 0x173e2e786969247))))) (q (q (q (q (w 0x1ea34bc28b082d 0x249e0f98925839a 0x246648e801f1231 0x1a642f881d70bbd) (w 0x75e0eb85828d33 0x16e248ec9190b0a 0x262494c5f90676 0x24ae079801f014e)) (q (w 0xe1625085270709 0x19a496c23504c1 0x24be1a9837b04ae 0x161a498c0550e99) (w 0x24442c341d383a6 0x4446589149223 0x16400288cb8042 0x24d60ea85869267))) (q (q (w 0x170249bc1831235 0x194a49cc339068a 0x10c42cb493b8862 0x120423f820a927b) (w 0x16423288d28417 0x234e48e80550022 0x24fe1bc879b06b5 0x234e48e88d30995)) (q (w 0xd6a48ec3810bcd 0x7140f849418572 0x251605680429287 0xd6a417c74d105d) (w 0x15124a3c1fb03fa 0x251c3d045459272 0x20be02a882e9293 0xde24a5c19503e9)))) (q (q (q (w 0xe924a6c33505ca 0x253e2348465071e 0x2546085810700f5 0x254e1f484610719) (w 0x116c22e822d079d 0x2556138837c879f 0x2aa4abc27906e1 0x1022055c075018e)) (q (w 0xa2c1e14959875e 0xf0420943c383fa 0x257611a832a92b7 0x257e1bc82bf127d) (w 0xa9c17080030431 0x121c1f6868e92c3 0x258e11683d28d1f 0x3aa4b2c4570166))) (q (q (w 0x2f40f284e5097e 0x259e05e83dc897f 0x1fd2373c2f30dcd 0x86e3ec821b049e) (w 0x25a6244848b0c15 0x1a161c086850905 0x11a43fc1d910fd 0xbcc2cf496b8dee)) (q (w 0x1bb403d496d8c06 0x8c146496f90ee 0x58c07881f492e3 0x38c38a40f19232) (w 0x59439980911233 0x61c002802f009a 0x8c146810d03ea 0xb943cd837d003e)))))) (q (q (q (q (q (w 0x7cc086897092e7 0xdf40eb819f12e6 0x117a4b9c2e50f36 0x15c4a44975830e) (w 0x7c0028977809a 0x1d7c0fa497392e6 0x1d7e0c3845d03e2 0x25e617682f30b51)) (q (w 0x25e42d982ef0c8d 0x25f6078863092f7 0x169631382fb0b49 0x1d7c4bd897d01e2) (w 0x75c0cf82e512e6 0x1d7e0c181f481e3 0x75c07889738212 0xde4114889e81e3))) (q (q (w 0x8a622f837d0f36 0x3c42c3497f88ba 0x7442c340f183a2 0x25ec2d286309303) (w 0x260e0a0815e92f7 0xe5a35bc6b708ed 0x1ec420a452b8a56 0x261613883768f63)) (q (w 0x3c60ec80f10b01 0x1d32115c22b002d 0xb942c0896b0056 0x1afa078c0f103b2) (w 0x21ea4b5c1fb0932 0x117c38e845b0576 0x261e1e5871c90f7 0x1b824c4c19703e1)))) (q (q (q (w 0xdf24c5c37b05fe 0x74033498d8ee6 0x263e182876a803b 0x1692197c031065d) (w 0x122c35c45a592f2 0x1da624387688d73 0x1382142c2850791 0x121c3ae43c9890a)) (q (w 0x22661b1889889c3 0x213a2bdc3650af5 0x121409b484f86ca 0x231e0ee88c6826f) (w 0x215a4abc49312ad 0xd942bc48578006 0x25e603a89868af3 0x1ea2343c48d0d0d))) (q (q (w 0xd9c42247a9890a 0x13ce24984f2908b 0x2132395c48b0e55 0x7543fe484d83a2) (w 0x20a624688288ffb 0x9ca473c1d911cd 0xd7c40c4273890e 0x226e1b1889a9033)) (q (w 0xa624abc36112ad 0xd842794299891a 0x2136245884c89e7 0x40a3fec4950ff9) (w 0x6c40f4410386c6 0x261e047885486c7 0x1a424c8c1bf0e55 0xf22348c89b0862))))) (q (q (q (q (w 0xa4c3604993867e 0x26561c083968d83 0x1ec24cbc71b03dd 0x7d40f987910306) (w 0x31a3d8c27103ae 0x1fda4ccc0f301b2 0x1ec44c047f7846a 0x266e10383988f63)) (q (w 0x205c03d499d8a52 0x1e9c0b18089102f 0x105c1e58871133f 0x1832438c41507f6) (w 0x59403e80911336 0x181c2aa81250a52 0x234c059844f102e 0x3c423f899f02ce))) (q (q (w 0x8c3028417075a 0x67c2e788710c2a 0x104a092c1d103ae 0x4ec03d80b307ca) (w 0x3cc0b181650186 0x4ee0eb819f0b9e 0xe6403d83ad106d 0x141430a852f0302)) (q (w 0x120423f82cf0d22 0x1834044807d01e2 0x67c2e781d70122 0x744469860702ce) (w 0x81c01186048a0b 0x1c3c30486130a0a 0x234c303846708c2 0x173c0eb80910c1a)))) (q (q (q (w 0x8fa282c1d1033e 0x119c4a98023049a 0x1e9c03d83fb0186 0x4ec04880890a0a) (w 0x4940eb819f0b9e 0xeb44cc8412824b 0xe041cd839500fa 0x13ec29681250c1e)) (q (w 0x181410387b104ca 0x7440cf85cf0046 0x22dc305413b8902 0x182421e84530d2e) (w 0x2ac0a38463033a 0x200c096842d0dee 0xb3c147813b0c26 0x13ec27c85030a26))) (q (q (w 0x18341c5820704ca 0x75c078848108fe 0x8c30281250f62 0x4ee0e8819f0b9e) (w 0x85c096838f096d 0x4ec04885d102ca 0x173c0e882c30046 0x4940eb8003033e)) (q (w 0x181c4698848824b 0x1d340eb81d1024a 0x582092c19f0b9e 0x73449b413b827a) (w 0x25a0a3c1f503e6 0x4920cec1310006 0x61c0fa42178f22 0x14e404883d1072b))))))) (q (q (q (q (q (q (w 0x35c07180f30826 0x49410b807b03ae 0x75c3af812503e6 0xb82092c923024a) (w 0x1b6446442178432 0x7da10cc0e301ae 0x161a0fbc48108fe 0x7460eb81d1072a)) (q (w 0x5921cac091079d 0xf9c1c743cf825a 0xe9425b83d288a7 0x35c0f98980896f) (w 0x26040eb893701e6 0x208a27dc1d702c6 0x7d44c04505866a 0xdec4a0837c8a73))) (q (q (w 0x173e4bb8321051a 0x189c30d899d1051 0x190c331863f0c8e 0x241403e80f10b9e) (w 0x234c002804d00ae 0x22404780910dee 0x14e409281d11302 0x18922e7c1d709f6)) (q (w 0xce430c45d18672 0xe641b685d1040e 0x20a42af85290d76 0x120423f83af089e) (w 0x188447b862c8abf 0x23dc31145d18902 0x12042e8855f12fa 0x241403e80f1033e)))) (q (q (q (w 0x234c00280570b9e 0x224047809102ce 0x14e409281d11302 0xdb229cc4fb03ae) (w 0x14e427c85130a8a 0xda4078848108fe 0x1402680570b9e 0x164427d81d7011e)) (q (w 0x14e60eb84fb0122 0xdf22afc47f0d05 0x173e190837b0ede 0x184e30d85d192ee) (w 0x184c10385d10c4d 0x16541d7855f11f2 0x23c03e80f1000a 0x1664469816704e2))) (q (q (w 0x7d40488089120a 0x260429c81d709f6 0x18fa078c12503a2 0x165430e85d104f2) (w 0x241437b800501e2 0x14e413881f511a6 0x2244c081d1024a 0x75c27d8091011e)) (q (w 0x7f40ff86e481e3 0x7640788580824b 0x746052816281e3 0x23e0b1808f0009) (w 0x76622d814102c1 0x196a27dc1b90791 0x195229cc64d075e 0x18322afc649075e))))) (q (q (q (q (w 0x241c1d545d18f4a 0x116c0a581f08c27 0x5f427881608c4f 0x424082807b03ae) (w 0xcb2078c0f11246 0x3c44c041d7846a 0x13c6216859681e3 0x18ba341c8af0f45)) (q (w 0x8d41f046918862 0x104412d83fe8d2f 0xffe469816084b7 0x1612372c0c301e5) (w 0xd1410546f781e2 0xd4c3b9420b85f6 0xe0429584768ebf 0x1032295c47f07da))) (q (q (w 0x71c49b45058a0a 0x1e8e0fa81f30edf 0x18f23d8c4310cad 0x102240bc5cd067e) (w 0xe041d7841f0e5e 0x32c060472f88fe 0x17b421885ee8197 0x20a61d7844a9047)) (q (w 0x1cfa3f2c7e508b9 0x11fc3e1473f88fe 0x3c0b147c38902 0x14aa438c005106f) (w 0xf22295c431075e 0x25d245bc4850ace 0x42404548ad915a 0x116c455845e8117)))) (q (q (q (w 0x1221e3c195078e 0x55a056c1f5015a 0x1adc20f4157823e 0x1a5427e82668d6f) (w 0x23e605e85849157 0x160c482c0850b21 0x248e1e08094920f 0x18ca4a0c0bd0b25)) (q (w 0x3ca4bbc61b046a 0xb724bec07d016a 0x1ac2be477d8efa 0x236e07888da80d7) (w 0x131e07584c704c5 0x1b6a46cc8d90969 0x120a36dc221044e 0x15ba4c0c0f1090e))) (q (q (w 0xaec351456f81e2 0x47608e815a8577 0x25fa0adc29311a9 0x197430848d58636) (w 0x214324497f8eb6 0x3b434d85e91333 0x267e1f68966933b 0x1cc24d0c3530931)) (q (w 0x1b0c195473180f2 0xd061a081f88d87 0x154213dc27b10a1 0x4e609c843b0202) (w 0xd0217cc2f90f81 0x10e41c243418686 0x5a425043438862 0x6406047c182de)))))) (q (q (q (q (q (w 0x102422384768183 0x214629b83dc888f 0x116a4d1c8df0c25 0xc6c22e49a58782) (w 0xfde25983f6934f 0x21461f688511301 0xe5a450c8a10969 0xf6419549a98dfa)) (q (w 0x1e4403d43d988f6 0x2036406828a9357 0x26b621f819108b9 0x8ba4d7c27f0931) (w 0x5240238043001a 0x3c433b400d8286 0x26c619d8328845f 0x26ce425831106f1))) (q (q (w 0x26d6393897b0cf1 0x1fb22a3c0f10a8d 0xfbc37e49b784e2 0x1c5c12c82009373) (w 0x8a44d34717882a 0x5bc03f81548453 0x26ee1a6877682ab 0x2ec041807f0d59)) (q (w 0x6440f849bd816e 0x1d424dfc87700f6 0x1bea3a8c0f1017a 0x1ddc35f46fb81e2) (w 0x270e3bb837c9383 0xdec1be83530eed 0x1c5e15c8716938b 0x9224d3c197134d)))) (q (q (q (w 0xff442d42498682 0x6821fec415082e 0x3c40d2485b817a 0x21461c08850938f) (w 0x272609e814302bd 0x1d3a4e5c0ff1099 0x2240b1474f846a 0xdec4dd837c8113)) (q (w 0x1a6c26c81a49377 0x340ae41a5817a 0x104a006c13d00ee 0x61c0b044d990f6) (w 0x273621885ca90f7 0x15224e7c16d0b6d 0x14f42c649d18526 0x275619c858c93a7))) (q (q (w 0x1d1a4ebc0f30b01 0x36c4ad4747840e 0x6fc2bf49d981c6 0x2776176859893b7) (w 0xd142bf49df86de 0x16524f1c9df13c3 0x190a4f2c58904f2 0x5ac2be49e7890e)) (q (w 0x1842ce49e98b06 0x1d842d040618a96 0xbbc2be459d8a96 0x27ae07f81e88ec3) (w 0x1662374c0850dd1 0xcec2bf49ed82da 0x19fe2c6867f13be 0x79c2cc816d0b05))))) (q (q (q (q (w 0x27be0df85c893bf 0x58a4f8c9d506dd 0x59c0b1408d811a 0x117a4fac07d13e7) (w 0x91c40f49f78782 0xcaa123c47508f2 0x1f1425486ff0486 0x1d0c32a432b866e)) (q (w 0x1d0e0938160866f 0x344206481f82fe 0x125624a89ea93f3 0x15fa4f5c11f0add) (w 0x2144cd49fb80da 0xae4160804493fb 0x2806103839a93ff 0x280e30f83ed0c41))) (q (q (w 0x1a5a4e7c9cf0b99 0xa4c2114a05817a 0x1b41b14a07823e 0x38c38e4363892e) (w 0x10fc22d44978826 0x282e19d85ba9413 0x2652506c0e30825 0x213c3244a0f810a)) (q (w 0xf424e484f8c3e 0x284e33e81f29423 0x17ec2ff88290c05 0x180c05e8654942b) (w 0x28664a08584942f 0x180c32a85210b99 0x28763e3857e9437 0x287e2ff80bd0ca1)))) (q (q (q (w 0x26021dfc7e9077d 0x2492510c0ed0dbe 0x20c403d4a239182 0x7d40e687e8944b) (w 0x28a617d8602944f 0x15fa335c66b06dd 0x28a42cf406b80d6 0x28ae1a285cc9453)) (q (w 0x22b2516c97b0f55 0x1dc05280af0256 0x1514516412b8306 0x7c44618924945b) (w 0x284e43b8a12945f 0x58235ec1830d79 0x22a40f84847908e 0x18c434884789463))) (q (q (w 0x28d623285969467 0x19aa340c2790d01 0x10a40b04a3793aa 0xe7e1cf82e29473) (w 0x584213845b02c6 0x28340f744279472 0xbec2cc4a39821e 0x225e44b82e09477)) (q (w 0x7660c381d91159 0x18b431486910d0d 0x195a348c63112f6 0x84c44b4a3d8f52) (w 0xcdc4288658912f 0x180c32d864f0caa 0x214651e8658866f 0x16442ca893d0ce9))))))))) (q (q (q (q (q (q (q (q (w 0x19dc2aa8a3d8b32 0x29060c1808c947f 0xebc39ac6770e69 0x24a649485f69487) (w 0x1c72213c187084d 0xf1603a8111078a 0x164c2c281170ea1 0x291e06f8114948b)) (q (w 0x25d24fcc9f90815 0xbb42c549758782 0x7460e881f49493 0x6740b14a4b9056) (w 0x1ec447a419d82c2 0x24ea526c6570ca2 0x10c4479493b87da 0x23ce325864d0c92))) (q (q (w 0x7140e3812b00f5 0x11145248a3e8257 0x11841e28a2e947f 0x21d421e831e9493) (w 0x11844ba89a5084e 0x109e1b48a2c863f 0x58c51c8429073d 0x109a1cfc84702c2)) (q (w 0xe7c2318a4900d6 0xda418f8461078a 0x289c0f8431f8dee 0x20dc04b439f9186) (w 0xc7c072842782c6 0xc7c03a8558863f 0xc7e1cf8161024e 0x15fa0ecc3c103b1)))) (q (q (q (w 0x147c25585850faa 0xda42a2806b0cd6 0x29045178161022e 0xe7e18f81d908ce) (w 0x12841fb85310145 0x5ec0ba81c308ea 0x82c0fb86ef0cda 0x1f0c21885150a2e)) (q (w 0x16e430086031452 0x7641cf80f10b3e 0x119c517806b0a8a 0xe44201836907aa) (w 0x1b8a051c31f1482 0x28c0bdc46d10ae 0x4440ce40a3863e 0x109a0ecc8c303ea))) (q (q (w 0xc7c07281d90e82 0xd1448f40a38146 0x144c0358a1d0cd6 0x13842ca41d98cee) (w 0xc7e270863883ef 0xe7e2cf82ef0be9 0x292a213c6f703b1 0x28e051847581ca)) (q (w 0x21c2046c08d1055 0x24c0b144a19006 0x10c43434531800a 0x19ae02688708ab3) (w 0x1b2a3e1c84910e1 0x19ac0f881f5001a 0x25040d340a38146 0x1bdc25a84ab0b0a))))) (q (q (q (q (w 0x3c0b2811708c2 0x61c21341a78d92 0x69e0518185034e 0x7ca213c42b074d) (w 0x1ec215c10f141a 0x9444a80048d97 0xc04b890e908f 0x16e4218820a90e3)) (q (w 0x3c42cf86010c06 0x1c1e0e687068417 0x1b24035820b1439 0x39442b884712f6) (w 0x61c0c2816706d2 0x237244ac1a70146 0x39444a891f90e2 0x28e0d380a30306))) (q (q (w 0x69e07889210415 0x25fa105c00b0455 0x3c40d1422b81ca 0x68607881a08347) (w 0x1a6a3eac0f10fa9 0xd9c47b469b81e2 0x22561b2892c86cf 0xf1a1aec35d1361)) (q (w 0x64c05643c780ee 0x9ee243827a815b 0x256217cc36105f1 0x3c40d24361891a) (w 0x23de0a1813a834b 0x1b0a092c2b50249 0x50c00646c381e2 0x1ba60ed86e8801b)))) (q (q (q (w 0x26723e7c0f10f9d 0x3c4450492181e2 0x22b60c388ac9143 0x245a40ac0f11029) (w 0xd94455491781e2 0xd7e1af89e29157 0x12fa496c48513f1 0x3c40ab44bf83aa)) (q (w 0xbe624782f882af 0x25720aac1db02a9 0x3c442d436586ca 0x89e113877e90b7) (w 0x123bfc4870f29 0x1fa23cac05511be 0x20c40f881f5038a 0x28c3f4c831126e))) (q (q (w 0x24ce02a893291bf 0x24de32c8a4d0c95 0x145e28b866d1479 0x256620483ed0b25) (w 0x196431687b10f05 0x237c23a495d8b5e 0x12dc04984ca92eb 0x25ec03589f10a2e)) (q (w 0x237c027838f06d2 0x25d40c281870306 0x28c23480a308d6 0x28a28bc0a308ca) (w 0x28c23285171266 0x145e35e807a8147 0x247c46e81831091 0x247e1f6864091bf)))))) (q (q (q (q (q (w 0xd1c22480d108ed 0x22dc0ba866d0dde 0x6e43d485750f8a 0x1072068c43101e2) (w 0x19b444d84490726 0x158c2b485010ae2 0x28c2c741758526 0xe4e48585a6868f)) (q (w 0xe041ee80e7072d 0x107619a898481cf 0x14a429980e70ced 0x39e1f683610a7e) (w 0x18da298c8490a61 0x39c37785c71326 0x10c433a83af0aae 0xcfc0ba83c88ae3))) (q (q (w 0x10c42b885c90c72 0xebc07341758b22 0x16bc485c5ad0ae3 0x5d60ba82f30b56) (w 0x213c23982710205 0x1aac1b0840d0c6e 0xa62081c501075e 0x17143248635067e)) (q (w 0x157437784a70206 0x10c422685550aae 0xbcc48585aa8207 0xcfc1eb41038206) (w 0x172431c895d0526 0x10c40ba81030ca2 0x14fc28483288207 0xfb43f382710816)))) (q (q (q (w 0x205c32a82010526 0x3d408186590c7a 0x25240b3832103e6 0x11d41a3846b009e) (w 0x5f40c1890108d2 0x40e2c5859708ea 0x173c146826b0745 0x60c027894907a6)) (q (w 0x40c234838f1496 0x39441e832108d6 0x15c43154103868e 0x22820bac6290c5a) (w 0x25343d442998372 0x7cc07881af116e 0x15521d1c0f50b0a 0xf4e2ff895d045e))) (q (q (w 0xfa21ebc10308d9 0x45406a840b84d2 0x1ccc06b840a88e7 0xa34200847303e6) (w 0x20f419089490b9e 0x1ca411f440b8306 0x45452380d507d2 0x102c026887703e6)) (q (w 0xd1c41e832107ae 0x60c072838d0206 0x15c42fe40d588ea 0x25543b441158bf6) (w 0x129c17282f30b5a 0x45407889810cf2 0xcdc1d181750862 0x17d208ac0e507a6))))) (q (q (q (q (w 0x3c4251817592da 0x119c08a4337916e 0x3941a3883d01aa 0x35623a81670206) (w 0xbcc07885390e69 0x18bc32d86010cae 0x11d40b380d50b62 0x35608180e5107a)) (q (w 0xbcc4b683930b35 0xa4c07887ac822b 0xe4e31e88170c06 0x40c06a88570009) (w 0x142419f87028747 0x3c42aa85b90bee 0xf4e21887a9089a 0xf4c08ac4310229))) (q (q (w 0x180c0788a2087a7 0x22da1ebc3d30cb2 0x3c40dc840b867e 0x18c42fa86250b7e) (w 0x243c026807d07ae 0x20f40f980f50746 0x119c072808d02ce 0xe8e08180d502f6)) (q (w 0xf4e36483d30725 0x21dc2df80f10815 0x6bc31885f50c4a 0x215c41e83a307a6) (w 0x394046818302ce 0x40c06a817b08ce 0x158c0dc86828747 0x19e42e583b90776)))) (q (q (q (w 0x3c436487350cee 0x196c300865705e6 0xe8c31d85b10c5e 0x2340b3817b08ce) (w 0x20f408180d510ae 0xcfc2dc408d81ca 0x2c00b40d58bee 0x1af44b582bd002f)) (q (w 0x7cc0be867c8207 0x23435e817b83e2 0x7d406d8516857b 0xe8e04682bd11ee) (w 0xcdc33c80f101a9 0x104a08ac431022a 0xe4a1e9c735075a 0x6bc03d8707022a))) (q (q (w 0x16fc19f833687af 0xf5c318862510ee 0x38c1e94337835e 0x180403d82f301e2) (w 0xcdc2d8862f0cb6 0x1af40b3817d03da 0xd1c04687e90206 0xa2a081c3a3057a)) (q (w 0x215c46e42bd8696 0x1fa40818057000a 0x15fa046c0e5011a 0x151445b4103867e) (w 0x212a19bc6470c8a 0x22b21a3c3790626 0x20aa1d1c077015e 0x7d41d183d381ca))))))) (q (q (q (q (q (q (w 0x21ea1ebc08d030e 0xf040ce440b827a 0xe8c1eb840b115a 0x61c2b081f50256) (w 0x18d2046c0e5011a 0x4ae1698899040e 0x173a1d1c18303e1 0x1a6a1ebc37d113a)) (q (w 0x290a209c4830dbe 0x16b4324847385e6 0xd8223ac4130caa 0x18c4314862b07da) (w 0x11d633b853f08ea 0x267c07e86a50709 0x158c29f838587da 0xe443e285350cee))) (q (q (w 0x165423a85930b32 0x1bdc23084758b0a 0x3d420c891b0192 0x7c40b3818508ca) (w 0x128e04683a303e6 0x128a1ebc32107ad 0x1f720bdc3a302f6 0x11940d780a5148a)) (q (w 0x7b4415808d02f6 0x2321d1c17b01ca 0x16121d1c3a308c2 0x5ec1d181f50ede) (w 0x106407884748947 0x60c48d80c902ce 0x614046876f0946 0x11d60bd83a303ea)))) (q (q (q (w 0xe12280ca1f138d 0x162c2be859308e6 0x14d433b85630a7e 0x282239c0f10f8a) (w 0x11cc2cc45178692 0x6140b3841901f2 0x11d4280808d03ea 0x128c07887c50d8a)) (q (w 0xe8c0fa876f035e 0x198c39a40f982f6 0x118407c43a38b4a 0xd240fc40f9811a) (w 0x11942c2447380e6 0x25044734475811a 0x3c40d784b50947 0x11840bd81f501ea))) (q (q (w 0x2282280c475011a 0xbcc2d64571817a 0x1cd42b885a58c56 0x1c1c2158a1b075a) (w 0x6bc3e286c500f6 0x3e423086bd08ca 0x59c23a80f1011a 0x5ec280818502fa)) (q (w 0x1f416686b6811b 0x14ac21883ed0702 0x5ee39b867481f3 0x18fa166c091096d) (w 0x28fc32286430ab2 0x17e223ac97b0dee 0x14e2280c5f505da 0x16aa295c7350f52))))) (q (q (q (q (w 0x23ca29cc62905e6 0x24f434345598372 0x166c27d85b08ae3 0x16fc0dc8a328b97) (w 0xddc19a85cb05e6 0x14fc2b1840d04e2 0xb9407883af0cee 0x170c06885f88c53)) (q (w 0x28fc32286430b52 0x16a64bd88a90dee 0xfb44b6843102f5 0x17d430085ff0bf6) (w 0x69c2fc417b8bfa 0x6e42cd41a781e2 0x17d2317c96d05e6 0x18be31785bf0372))) (q (q (w 0x42445487a503e1 0x1a0e04685810f46 0x1e940f885a90b31 0x5f40f845a98212) (w 0x42403d870b0d0f 0x340e746a5820a 0x16a40c281f1001b 0x1d722d4c1050d4a)) (q (w 0x14ac32386551456 0x1aae33b88510ac6 0x119c23a83930cb5 0x69c0d786910d56) (w 0x61406b86d912f6 0x7cc0fa81cf02ce 0x7c20d3c5a90f22 0x4240d387a5104a)))) (q (q (q (w 0x1a0c0d38147020a 0xf220a3c08d0b02 0x18a41bc8657066a 0x14141e441a785ca) (w 0x155c2ae86ef094e 0x25b421883af0cea 0x17d430085ff0bf6 0x1b8c31c447581e2)) (q (w 0x195c2e485ff102a 0x158c36286ff0ae2 0x6bc23a86770f8a 0x1e940f8883701ea) (w 0x51c04685810d4a 0x3442fd45058d06 0x193432585ab0b8a 0x2342c086a50a0a))) (q (q (w 0x25b451940d18d06 0xb941bc8335034e 0x11d406885390ace 0x7c40d780f5028e) (w 0x1a0c2c086a50f4a 0x7c443b8599011a 0x2342c081090f4a 0x7c4082800c81a3)) (q (w 0x16040848a23030a 0x6140f8808d0d06 0x119c08a400d81a2 0x3c42fa860102f6) (w 0x456295885081a3 0x28cc4b682f30b95 0xb941bc83350ace 0x3460d780d1022a)))))) (q (q (q (q (q (w 0xc841bd87a112e1 0x119c32a84e1066a 0x3c41c986770ac6 0x196c31886590c06) (w 0x51c3e581cd01a2 0x1e4404686830b02 0x6140b381f3035e 0x3ca068c00d03ea)) (q (w 0x344166809108a6 0x160400681f50306 0x4344d5400d811a 0x1602068c6bd0b02) (w 0x34408781f30432 0x163a006c08d001a 0x1bdc23185450f56 0x51e006846512f6))) (q (q (w 0x18bc347841d09c1 0x290c1d785a505ca 0x3423286f682f7 0x8661d78958834f) (w 0x7c408481051049 0x324039439383ea 0xee43d5834100f6 0x113c1d184390776)) (q (w 0x59c0be8183136a 0x25ec33b85550726 0x14f4231863c8683 0x16040a383410c8e) (w 0x25ec0d3800d011a 0x14f42318638828f 0x69c00681470c86 0x59c1d1414792f6)))) (q (q (q (w 0x102407a81f50c8e 0x14fc320866307da 0x174449343418cee 0x59c0be81831486) (w 0x16644bd81dd0726 0x2342c0834100d6 0x51c0d3800d08c2 0x21243a641478b2a)) (q (w 0x11ca1a0c08d0b02 0x22bc03d80a10192 0x10e421b85fb0b8a 0x113452183bb0772) (w 0x59c0be8183089e 0x19dc2b185550682 0xe8e0d3800d08ca 0xfb40508463102d))) (q (q (w 0x107630186550b9a 0xe8c0b3817b0a71 0x158c230841d0682 0x3423281a70cee) (w 0x1e944934147828e 0x5ee1c9817d0306 0x51e0468581028e 0x32437e83ef0a2d)) (q (w 0x1ec2278439086e 0x59c0be81830f06 0x158c2aa85c90682 0x17fc32581a70cee) (w 0x3423284610ca2 0x18b432c85af05e6 0x7343764147828e 0x16040bd8146834f))))) (q (q (q (q (w 0x133c0f94147811a 0x12a0bdc6a50122 0x118c15288b503fa 0x5243d38903085a) (w 0x4240f8814b024e 0x41403d818503ea 0x51c0c281f50212 0x1604230817b0716)) (q (w 0x12e006808d08ca 0x1be43a089190e45 0x223438a4127821a 0x49c0be818300f6) (w 0x2a445c4127821a 0x51e38e87230153 0x4340a38707024d 0x118404684650b02))) (q (q (w 0x1d32025c00d0096 0x12c2c08091079e 0x39a006c00d011a 0x18fc32386410cc6) (w 0x57a025c6450c86 0x14fc08b85290fde 0x1e6c3be8378811b 0x45402c82e51292)) (q (w 0x12c006816711a6 0x1f0c2cc80f50146 0x6409a80ca81cf 0xf7423b844b013e) (w 0x1bbc336839707b6 0x15042a185290a66 0xe0421884090a7e 0x17642ea83af07da)))) (q (q (q (w 0x662eb85db0ba6 0xde41a886a90401 0x24ba04fc79b06fa 0xc141008053006a) (w 0x7c40be809f05fe 0x28c073804b0392 0x67c00680f50032 0x164449e88288033)) (q (w 0x11a400c87a2806b 0x10c4331867a8033 0x12e32286430c8e 0xa9a029c77306f1) (w 0x1543b28059024a 0x59c00688d30096 0x6623280188197 0xffc4698129011d))) (q (q (w 0x13c0ec80ca81cf 0x3407387c30046 0x28c200cc4650032 0x6140b181f5014a) (w 0x2940ce40198032 0x2341b040cb82c6 0xe041d783ed0e5e 0x17fc2fe85fb0862)) (q (w 0x1642046c0f10c02 0x39e33b853f0432 0x4962fd85590b89 0x3d404680e70b29) (w 0x17ea046c5990032 0x18042ff85fd01f2 0x20ec1cc40e781e2 0x58c098807d0066)))))))) (q (q (q (q (q (q (q (w 0x14b41d78161027a 0x3e60d780e70aea 0x57c155807d1351 0xe0408b811b097a) (w 0x22dc23b83ef07e2 0x1ec432889370bfe 0x14b447980f90cae 0x1f142ba85630e7a)) (q (w 0x39e0d780e70cee 0xe5c1d983b10d9d 0x91405c816300fa 0x11ec1ee84350866) (w 0x158c297853708ee 0x8bc4c083ed0702 0x196432786030caa 0x7bc0d780e70cb6))) (q (q (w 0x236046800d0032 0x1cc1ef824303f1 0x3f420382fd017a 0x24ec2d886530c02) (w 0x112c15784310872 0x26e44b340e7875e 0x112c1c082f70236 0x19442d789370bfe)) (q (w 0x49407386570f62 0xb9403d80c9013e 0x15542b185350e7a 0x1f1408a804b0a7e) (w 0x160405188d30cee 0x5f40b38019001a 0x39e0468183030a 0xf741b0809d0181)))) (q (q (q (w 0x14cc253839707b6 0x15542ae81330a52 0x23fc0648a150e7e 0x10c41d783ed0702) (w 0x17fc2fe85fb00f6 0x12a04ec0f10c02 0x101c17d827106fa 0x14fc218893b0b62)) (q (w 0x1554225811505ca 0x2740c283af0cee 0x5f40c180e701ca 0x12e04681670032) (w 0x158c332809f0249 0x15ca060c2e50cee 0x1bf42e483ef0692 0x112c17b811b013e))) (q (q (w 0x16bc49b85ff0cd2 0x12c32b87b10ca2 0xb9403d80c90182 0x1f1408a85550e7a) (w 0x39c072809d0cee 0x5f40b38019001a 0x16640468183030a 0x23600c86f68097)) (q (w 0xfb41b080f503e9 0x23433b853f0b26 0x247a046c5950b22 0x1034172827106fa) (w 0x14fc1d78a4306c2 0x104c324409d8cee 0x234c051809d0bf6 0x6400684bb0b02))))) (q (q (q (q (w 0x23407a817d02ce 0x27e00c8584813b 0x6bc27089250a89 0x9c423181f306fa) (w 0x290c347856305ca 0x12c04f80f10cee 0x2340c1817d02ce 0x10b2051c3af013a)) (q (w 0x171c14d87d5022e 0x1e6c1bc81cd06b6 0x1904217846303e6 0x155417282fb0896) (w 0x12d433b8a430956 0x17f42d6807b01e2 0x641c5800d0146 0x6140be81670096))) (q (q (w 0xebc04e808d0306 0x12e2cc85950b22 0x7d406d813b039d 0x73a046c01903e2) (w 0x2760f8879f0f26 0x3c433b85550069 0x23401ac167013e 0xa6c16e408d8b2a)) (q (w 0x12c230808c813f 0x72c28d80ca811b 0x2340f881f5039a 0x25bc2c040198032) (w 0x165401a8018811b 0x662cc804b08c2 0x211c48a88910d65 0xe3c44b805500b2)))) (q (q (q (w 0xd6006801908d2 0x64025c857108d 0x201201ac035001a 0x244c41f40a381b6) (w 0xaec21640c18006 0x4b417183a10193 0x14151890f1102 0x119404e80c18182)) (q (w 0x27600c800d006a 0x3cc0d480d70e65 0x24435281f503e6 0x1ea04ec019013a) (w 0x592065c8770d0e 0x24c10a8965084e 0x134002883f0d66 0xd400c800d0f86))) (q (q (w 0x60c4664035813a 0xf9c35280f2813b 0x24404e82cd071e 0x5ea073c0350032) (w 0xb34073838908ca 0x6600c8035013a 0x1c1c06540358fd2 0xd601a88de8197)) (q (w 0x1e52073c33f09f5 0xd40258469071e 0x118c02d4035801a 0x6423286bd10e2) (w 0x6435e80cb006a 0x5f450980c08097 0x32e23083c50f86 0x3401a804b08ca)))))) (q (q (q (q (q (w 0x2234068400d8032 0x43407289730e2a 0x7ca01ac019001a 0x23340be807b01ae) (w 0xd404880f3013a 0x3600c800d021a 0x7d200cc5010c05 0x9e41b340358212)) (q (w 0x2760bc87fc8097 0x346424878b121d 0x271a07cc04d0e99 0xcc42a40cd819a) (w 0x10a40b2403382ca 0x46e0bc857c81fb 0xb9417682dd0b15 0x49e5058608824b))) (q (q (w 0x183c30481d70c09 0xc401187648253 0xb72098c58b000a 0xad410b413385ca) (w 0x4d63b382a703fa 0x9bc0fd82510ee1 0xfec464413b8fea 0x57e38c855a828f)) (q (w 0x18042fb86c10b71 0x5ee2c5867f01e2 0xbc16181310f19 0xc4092804d02f6) (w 0x49637184cb000a 0x162c17689170f91 0x3240b041318b1a 0xbc018888102f7)))) (q (q (q (w 0xe2c0928131000a 0x8fa098c12508c6 0x1184098417d84d2 0x1bc2be4125824a) (w 0x4c64fd858680df 0x4940068005009a 0x1a240d141258b32 0x60e27584df03ce)) (q (w 0x162a0c2c7550e4d 0x8ec3bb419f8eb2 0x73e010879c8353 0x11ac00f800311b9) (w 0x6fc24841d788c6 0x17642da849083b3 0xa7c1c783aa83df 0x75c049880b042a))) (q (q (w 0x67c0e7c467039e 0x3c07e883e83af 0x85e00188ca81fb 0x73c10b80fd03ad) (w 0x6cc42d40fd83ae 0x12044c885b8839f 0x75c0d9872a83af 0x1b8414d876283af)) (q (w 0xbfc351421984fe 0x2204401842d060e 0x14393812d0546 0x67c07e84610716) (w 0x5e40eb423f88c6 0x3f437141d78902 0x9a6113828c8487 0x3f4002802301a1))))) (q (q (q (q (w 0x1d9c0188134854b 0x8fc12182a50dba 0x96434f423f81fa 0x4ee09d820d0ee2) (w 0x16f42f9833f0141 0xdf4393420d8c32 0xaae1bd8726854b 0x8fc198820f04dd)) (q (w 0xaac393834b069a 0x12107c79d033e 0x1a32157c38f1012 0x19cc44382af10a6) (w 0x224c18383050ee6 0x3f439386d30426 0x83207ec20f047e 0x90c3c7420d9406))) (q (q (w 0x20b207ec0fd041f 0x84c3bd42af8902 0x8fc393820f04fe 0x9ac34642b581fa) (w 0x8fc14382010622 0xe3c107827f0506 0xde439380fd08ce 0x9fc14186f50e4e)) (q (w 0x67c39380fd041e 0x8642c5423f856a 0x8fc07e8727041e 0x1dca07ec2430eb2) (w 0x8f43b9420f8476 0x8fe36a87268477 0x4ec369824f1115 0x96436987708277)))) (q (q (q (w 0x7642e24243849e 0x1a424841d98c9a 0xad632b85af13de 0x27342cd82af0b71) (w 0x1e3c4c78726855f 0xddc39342ab8556 0xaae39387810556 0x1e3a15dc78106ed)) (q (w 0x168a155c79d0556 0x1a42bf42cd85e6 0x10b421781d70683 0xb5c1c5805b005e) (w 0x19cc38481bb0da6 0xc242be87e7066a 0xaac232872706fa 0x32409f81f083af))) (q (q (w 0xe2c02d802f085a 0x19cc38486d305ae 0x1f9c15582a50376 0x161c09fc4650e4e) (w 0x1843d941d783ae 0x13b41be83090afa 0x161c0df84e10ada 0x6ec09f86590b9a)) (q (w 0x12040eb86550276 0xcd415580fd0e4e 0x11b209dc72706f6 0xdec33987d30996) (w 0x4ec155872706fa 0x7bc04e82b48277 0xd0424082af03b2 0x15f40dd824308d2))))))) (q (q (q (q (q (q (w 0x18423082ab0e4e 0x1dcc172837b01fa 0xaac11d80230da6 0x2762cc87270612) (w 0x31403c871b0d99 0xdec0dd825907d2 0xe3404e858708d2 0x8ec3b986d30046)) (q (w 0xc2423082ab01fa 0x27609d82a50e4e 0x31604e82bb0e4d 0x1c9c10787d30dc5) (w 0x67c062809d0556 0x1c9c3c0837a813b 0xc141be409d813a 0x162c062c09d0e4e))) (q (q (w 0x3143ce413b8eb2 0x88c198826e818b 0x31409d809d054a 0x1f8204ec72706f6) (w 0x2944bc40c58782 0x4ee49183c1074a 0x1c9c1be8307033d 0x26ec04e413f813a)) (q (w 0xb6204ec13f0e4e 0xdd437082b704d6 0x4fe3c7809d0e4e 0x1e3c04e827f00a5) (w 0x1d642c5813f0e4e 0xafc3f587da80a7 0xb6209fc307056e 0x238c23b419f8442)))) (q (q (q (w 0x10c422685570dde 0x1842cc83ed08fa 0x203c3b441d781fa 0x1bbc253847703b3) (w 0x9c423e85570aba 0x1da20f7c3ed013a 0x7c407a81af095a 0x7bc226816703ea)) (q (w 0x274138847d07da 0x15c41f800483df 0x1cca107c0530666 0x88e0fa81f30e36) (w 0x1e7211fc23f0139 0xd2c3688243841e 0x274129872700a6 0xb140b885ae854b))) (q (q (w 0x61432b85ff0932 0x17ac13f846308d6 0x3f404e8727050e 0x1964107862d00a6) (w 0x1c9c04e8243050e 0x75c16285fc830b 0x83c2c581850b2e 0x26bc12142ab82da)) (q (w 0xa943938379013a 0x14c23584630556 0xa94393837905ca 0x193413584cc8557) (w 0x194c2d8866f0072 0x274138848108fa 0xabe1c781850486 0x10c416281ef0bf9))))) (q (q (q (q (w 0x83c2c58185055e 0x16c421881ee841f 0x61410781710b5a 0x9fc15585870932) (w 0x11ac231809d0486 0x1c9c1bc82e500a6 0x7bc2c3420f854a 0x17b4411849903ae)) (q (w 0x9fc07e820f0bd2 0x118c0c2809d0486 0xde4172805308d6 0x2762cc82a50e4e) (w 0x14c121823f11e1 0x119c029409d813a 0xd042be4053813a 0x3f60298676813b))) (q (q (w 0xd920c2c59d0bbd 0x181424281d78ff6 0x1a6430a86090c1e 0x122c0f341ef80a6) (w 0x271c26b84e5041f 0x90e18f8636847f 0x1fda152c1710b59 0x183c30283ed090e)) (q (w 0x14c30885bb0c12 0x121424386588557 0xad6029800d055f 0x159c10684870c41) (w 0x79a106c053055e 0xabc0d985830a96 0x158c4098510857f 0xb1633b81b309ca)))) (q (q (q (w 0x14c078860b0de6 0x2204462800485af 0xc7e078886885b3 0xf62198c80f09c1) (w 0x139427385090dde 0x168c0bc823f063e 0xc240d9848b0c46 0x187c30c8605060e)) (q (w 0x14c07883350c36 0x8d427c8262847f 0x3043e1426380a6 0xcce029884c8183) (w 0x103c3b880c103de 0x1ed438b81bb01ea 0xcd41ba8307060a 0x163c16c846508c2))) (q (q (w 0x13b40c182be8683 0x3c41b2850f0a1a 0x1c0419a82ab0366 0xd2e268831e857f) (w 0xc2418381bb057d 0xd2c05042bf860a 0x1c041f681790b82 0x182431e85a70376)) (q (w 0xc1c19a82bf0c72 0xc7a15fc3050612 0x16b438081790e42 0xc2415f860f0caa) (w 0x118407882d9060e 0xb6411f858f00a6 0x16f211fc34108c2 0xc140dd85a300d2)))))) (q (q (q (q (q (w 0xafe30d86050612 0x14c07887010589 0xd2e03485c68683 0x3040f780610681) (w 0x1c5c0dd840f0ee2 0xc1c18483050f6a 0x1194230833506ea 0x12fc2c040c185b2)) (q (w 0x1f0c03d8167020e 0x190419182d7103e 0x182c0d9896908c2 0x231c16241ef81ea) (w 0x2bc0f784570f86 0x7ec12987b50e2e 0x3041aa89690c16 0x3c415c8461066a))) (q (q (w 0x1fea060c05305b2 0x158c0fb41ef80a6 0x7de0d983650a12 0x7dc2d380690b81) (w 0xc1418483350376 0x7de0dd82aa80d3 0x1a42d681bb0695 0x163c184830503ee)) (q (w 0x8fc15f84610182 0x121414c406985b2 0x187c31185bd017a 0x6e436140c180a6) (w 0x5c439a41f780a6 0x17342cd85b7047f 0x8d40fb429980a6 0x169c11f85e283ef)))) (q (q (q (w 0x3c414c81f70c7a 0x7dc2e6429980a6 0x2f414c84850c7a 0x17a4242823e8533) (w 0x30414c86550b5a 0x4341e885810196 0x1c5c0dd83ad0222 0xc1c18483050f6a)) (q (w 0x1194230833506ea 0x14c07882d905ca 0x230422b83228183 0x444065c07b1186) (w 0x7ec12987b50e2e 0x3041ab83550e0e 0x1a416c82b908c2 0xabc07881ee8183))) (q (q (w 0x17041f68564847f 0x14c15780f10c72 0x23b211fc23f06ca 0x19e42b18119086e) (w 0x5c433b856f0e6a 0xabc15a81b90bd2 0x194432a85ad0b8e 0x14c078820d047e)) (q (w 0xc1c18483050376 0xd92106c2e5066a 0x3c40eb423f8a1a 0x163a0ebc053090e) (w 0x119423080c1041a 0x1822034c06905b2 0x13040d986ff06ca 0x16042c9869b034a))))) (q (q (q (q (w 0xd5c19a804d0e9a 0x1c5c07a858906d2 0xda41aa825308c2 0x30603482d90572) (w 0x90a0d2c54f0875 0x1652106c6090366 0x15aa14cc2350a46 0x18e410682791082)) (q (w 0xa642c9420d80a6 0x3042c482e5041a 0x122416c8461066a 0x2bc06540c180d2) (w 0x11843da87170e0e 0xae41aa825303f6 0x230a065c36906ae 0x2794131420d8322))) (q (q (w 0x18e40ec824284c7 0x129c289859304c6 0xdb428a86ef0a32 0x162402982e513ca) (w 0x118419a80cb0912 0x1a606082d900d2 0x1612060c3310ed1 0x1602034c46500d2)) (q (w 0x1bc2c740cb820e 0x766088894a80df 0x90e02980850989 0x163a131c1670fc9) (w 0x1c1c4df42998912 0xf2c43642ab83b2 0x8be029822e855f 0xad60ca87871295)))) (q (q (q (w 0x252a15fc91f0c85 0x76450941098212 0xb5e1f6874e858b 0x69c03d81930069) (w 0x1bc2c340359182 0x69e07f81e480df 0x161a0f4c05303d1 0x122c2c342d9813a)) (q (w 0xcc624385948647 0xd0630f8a0307b9 0x17aa1a5c2b711c1 0x1ea1aac64b010a) (w 0x12244f3435b856a 0xe4e029857486c3 0x1eb21cbc7930f2d 0xf2c208439980a6))) (q (q (w 0xb741a589608747 0x1d243ea434b80d2 0x1d7c10843b181ce 0x14c16742118376) (w 0xdce0298372859f 0xca21b7c05306dd 0x14c193432980a6 0xdc60298370864f)) (q (w 0xb4a1b6c05306d9 0x14c16a42d380a6 0xb4602982d085ab 0x992196c0530659) (w 0x14c130426580a6 0x99e029826684c3 0x1ea21d9c0530f55 0x14c27743db80a6)))))))))) (q (q (q (q (q (w 0xfbe02987d087cf 0x19e21ffc0530d8d 0x14c25a440f80a6 0x107602987c48827) (w 0x120a213c0530d29 0x14c373442980a6 0x113602987ce8867 0x22229c0531029)) (q (w 0x14c43f400980a6 0x11d6029868e88e7 0x12f223ec0530d09 0x14c254448180a6) (w 0x129e02984c68907 0x22da254c0530ae5 0x14c2b744ad80a6 0xf6602983d8896b))) (q (q (w 0x1dfa25dc0530ea1 0x14c4e544bd80a6 0x131602988d8897f 0xcaa263c0530dd1) (w 0x14c450432b80a6 0xd8e0298362899b 0x27aa24ac0530929 0x14c08a44cf80a6)) (q (w 0x13460298a42822b 0x4aa19bc053066d 0x14c51b412b80a6 0x137e029873489af) (w 0x32273c0530f8d 0x14c094400d80a6 0x13ae02986808253 0x902029c0530249)))) (q (q (q (w 0xa1c20a87d904a2 0x9063c0834a824b 0x21f2128c3cb114d 0x6a618382870352) (w 0x134e23f84d305a1 0x4ba277c10d0b01 0xadc1c5842d005e 0x257c49f87f10fc6)) (q (w 0x119423089b30646 0x1ec19187070b2e 0x165c19189ad04a2 0x4be35f89b30f02) (w 0x10b445a80030049 0x6ec0f886cd027a 0x114422b81f5021a 0x1ed4339887d0716))) (q (q (w 0xc8c2308465100e 0xdd418b83070b2e 0xc5c3b589b3025e 0x262097c9b3025e) (w 0x2f42534099801e 0x4fc370413d846a 0x1c5c1be42518506 0x6044c189a4856f)) (q (w 0x1fb406f87b886eb 0xc38c876688a3 0xfee1fd895a894f 0xbb421386bb06d9) (w 0x194022448f891e 0x1bbc20e406586f2 0x12560ea849489f3 0x5f227dc0bd0899))))) (w 0xa1c228417d849a 0x14161498398849b 0x19a196c2930659 0x25b84b6)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4206335084793312657414),(4,846849518089030855946956030024),(6,136352395354240),(11,13423149193),(12,9150593984536695742522),(14,8117486230121823314068),(20,916177787583101432530488442964),(22,116560246309013),(25,1089987120784138406),(26,106114617417881),(37,12322934004627232448591),(41,9150620989088540393569),(47,47189460052425859839010432891090108445),(48,1116992773347090489),(50,1013428675495010440),(52,1094496220117393614),(53,85772108308513),(55,123158188458017),(57,222104838832168),(68,101167352111273),(69,1040437628540108969),(70,869293695404580910),(71,101167352111250),(74,8560329705972183711912),(76,126456052383911),(78,85772108046369),(79,133605160050901),(80,14020102016151365050397),(81,8855288437976618877084),(84,70730757467960454830981289),(85,1053944579802652841),(86,118760209195161),(88,109963579039878),(96,114861530536284879497953360),(98,75264524642109967430238414),(100,74962366951659658565591218),(101,132503030833198),(102,1414190210405064749),(104,1035928531287302278),(106,981886983817895994),(115,14020070494802197045277),(120,516155),(124,1433757),(126,27717009470),(128,1842034374364004401),(129,10469744731),(132,136902151102633),(138,5030636817228663644870905034162232),(141,83571004416057),(142,93694038682141518159069203),(145,34456525915544702910005266),(146,4888640139939974774716667598012592),(147,8043645193034236928064),(148,104580717454789901032243264),(149,846820508149126327687409426454),(151,1121528813466951794),(152,105563586043937),(153,14430126169),(154,73148498570861901555843206),(155,11806461178467313950752),(156,297140974715081595626671513649),(157,75264524655623515695136942),(158,264946674421302481895047954479),(159,616566683415326501548989210824),(163,9150670557278186627245),(170,11437526291494759424041),(171,11437499272096421175318),(173,111829918476942290041921591),(175,73148498539320759702372486),(186,9150548933144977547322),(189,74962366951659658565574834),(190,14631444683),(193,1059731986707192135532704915488),(194,9150449851754151936057),(204,1121523315305160857),(206,599232499111769452597506064552),(207,972895731106586825),(208,1414163272303001642),(209,172627352576050),(210,14757935755252007075892),(211,792320314938127972792055300143),(212,75264524637605818181296335),(218,1414162722278776874),(221,123709890822301),(231,11585037199187814793263),(232,106115221610665),(233,12886392895),(235,4169446096402129739835),(236,136905372475561),(244,4722659250934311682080),(245,124524082079557739037982752),(247,23287824446),(251,32342160285471893740666909),(252,222656742391880),(261,14027128969),(262,136902151151773),(263,11806208975238779568160),(264,1040455223813529757),(267,133055538454663),(268,1094498418939273423),(269,4746653366473757432139193024839814),(273,74960522097089058780184728),(274,133606837706953),(275,136905439715529),(276,1121520016770400409),(277,131954280636463),(279,27717009467),(283,27506161805062804009533446),(285,8670983143871089336523),(287,1932103070188789839),(288,69521536658088626178605256),(289,4722830387719816208426),(290,1630361895557636173),(291,7707632597100673135379230344486984),(292,29319882544347378251866159),(294,9187564043226247192749),(296,75264487721597473333584079),(301,596757829656280904789178687636),(304,1504246261309063238),(305,114857140314786373384503353),(306,183623811194950),(307,183623744045126),(308,9187568551772603138252),(313,1657386792259280973),(317,1657386792259428429),(322,1121528814205788361),(325,132506252378321),(330,27506272503542194532073478),(332,1835137),(334,118761685950611),(336,8486488680436113498246),(338,8633760840166997958711),(341,136905372475549),(343,1121528812863414441),(344,1094501717474140307),(346,136903694753961),(347,1085491220087177392),(349,1013430327178821832),(350,1085491220087267537),(351,1080992568462647392),(354,1121528811319885981),(356,11142315339769518088230),(358,7600743172038122463310),(359,1540279456911474758),(360,1540279456911474710),(361,1540279456911376406),(362,1540278906820018198),(363,109411956121219791879364655),(364,105563586494497),(380,12987052816778052313120),(398,136903761952921),(399,11806492703664504242208),(400,1117016417008984216),(401,1572993),(403,1558296054712647754),(404,190221686366290),(405,4722803382066447106080),(406,1558308699096408138),(407,16242155731),(408,1966209),(409,35738087718944),(411,614091407762758516924031156284),(416,109416642166234889975349290),(417,4464639043075850993704),(419,132506252443801),(421,69521389070625237620080840),(426,8855473083357954695207),(427,123160135155868),(428,118211191816345),(429,1121515067424538796),(430,1558298803491717149),(431,106394622413779844435992608),(432,16107962497),(433,3578961118364252373021),(434,1558304301117038671),(435,1504258906229702735),(438,12987084341976316444752),(439,12987084341976316444704),(440,12987084341976316379168),(441,12987084341976047943712),(442,9187564043223428407462),(450,517290349550164463064450039035320150122540),(457,28186771518),(458,75264635363083714307678375),(459,74962256122560483807314072),(460,576511335945879614),(463,7896044216647773003834),(465,1121528814205796521),(472,4464630029826597994525),(473,4722803382616941117472),(479,1085473625149374617),(481,1085496168560730313),(482,1085496168560468137),(483,1121529363625943209),(484,1711434386572542012),(487,133602945056915),(489,1080970025790406703),(491,614088989948012807706455433368),(492,940939006663134092960362627115),(493,544998782736515128),(499,4722645736836559159318),(503,38690090731581227435180057),(506,4169455099202062680104),(507,33853944816841031007174696),(509,9187564045425672847533),(510,9187564032779745624237),(511,4722888950459702665245),(512,131957301846209),(517,1121502422772408501),(519,4722911482202137542712),(521,28992077886),(526,27918336062),(531,28723642430),(532,28455206974),(533,132506721984685),(537,38690090862199362336251929),(545,136355885293748),(547,7708226811946639649682388093968432),(550,70372704010282),(552,1121528813870252205),(553,940939013525417476616874319901),(569,4722780864068108902447),(570,508965588744929342),(574,38689869460746876463071270),(576,4722888963654916128830),(577,4722803382616404246560),(583,4464548965584940433470),(584,299616249371295672151908483104),(586,508942496047685664),(587,1085496168627544240),(588,123709622419609),(589,213310893555784),(590,222652312666118),(591,213308745809960),(592,16308961463),(593,1072126802970812784715594334255),(594,3449143),(595,8486470661088258408595),(596,576524531226345534),(597,3547451),(598,544998783004950588),(599,3514653),(601,218256548134952),(602,70372771192882),(603,9150666051479267508390),(604,3187043),(605,4722848401019082522671),(606,508965587134169136),(607,508942495980576800),(610,4722645732437975711782),(611,576517380843634735),(612,3547439),(613,1532038),(614,70372771192874),(615,576523978249035831),(616,38690090848697359949873208),(617,319415129713762427550740922390),(618,3547447),(619,106394622693016217552953376),(620,9187564043773251289260),(623,4722911475605067776056),(624,1711429987989159996),(625,136355079839911),(627,4722803380416172785693),(628,3088705),(629,38689795628726339617931296),(630,3547457),(631,132504104607790),(632,1099002567986659442),(633,4169401060405654708286),(634,224306009833544),(635,3318087),(636,25569525822),(637,576519580135342127),(638,3514703),(639,3187027),(640,8265105217604838694970),(641,3449175),(642,4722884447410435317822),(643,3514711),(645,284754017687187866719888007190),(646,3514715),(648,1441187618846343216),(654,3285347),(656,1414189110826229789),(662,3449191),(663,3481959),(664,15503655095),(666,3416427),(667,3481963),(668,8486466127797655748697),(669,33853944816845430664527916),(670,436899197540089888),(674,123159933321309),(675,1414193508939948087),(676,1666398390298755122),(678,3449203),(681,1824024375511933004),(685,73148498426729119146459270),(687,9150639029324163661929),(688,136902151209143),(699,103915929821352),(700,316947410474810426097557692478),(701,100949254004974105169363023),(722,8634040080387332194393),(743,9150598488137800417432),(777,8523413693231168536710),(787,1121523863517593781),(814,105564794134577),(815,14832836817),(816,2941231),(817,9150621011627119288416),(819,8929206021953145167936),(821,12349530269),(822,3449209),(824,14430126281),(825,121510599155912),(830,1085473625149415592),(836,12281389107),(837,1117024664621293736),(841,91277699689437103546294314),(843,13355924648408021327914),(845,1360145915297792047),(846,11437526296992653131814),(848,792320313167227029267520159773),(851,132506722082992),(854,17833685210871661313736710),(855,1044962122311065775),(856,106115288629401),(857,127008090284167),(858,132506252411087),(860,1441187618846277664),(861,3514721),(862,132504104657065),(863,132506252411081),(866,3416379),(868,1286278),(869,1085495066498597032),(870,869296995013394588),(873,1040449725382910154),(875,1085491219147604166),(877,1094495120404390089),(879,3481903),(880,123709286916303),(881,1794182),(882,1058442681200779430),(885,8486484121853924925523),(887,3416445),(888,1121530459983323305),(891,1523775),(892,1085473625686343855),(893,2213875032013178028070),(895,3416411),(898,136355549806721),(899,132504104575133),(900,8301989710653403234502),(902,8929260079443331440723),(903,1058451471387484224),(904,8634085096041432768608),(905,118211795427475),(907,1085489020795486384),(909,1116994424628682904),(910,1085496168627437740),(911,8892384587557446713513),(914,864792845160399020),(916,1695890),(918,8486484158686758821927),(920,1116998273120706712),(921,851282596570955932),(924,98967926169768),(925,264937001981570260300321669126),(926,3416435),(928,8892199940523017183388),(929,133603012305077),(930,132505379938511),(931,108202661326189092844003375),(933,1035925232752582790),(934,1433746),(935,109411771653779054783848495),(937,1695790),(938,123709756735695),(939,1085491220020134095),(941,131945757810735),(943,1013431426757615773),(944,83569393999959),(947,1035946125889749126),(948,1657386792460615728),(950,864776894657568827),(953,123709622509772),(954,1085497267669557424),(955,136904298930380),(956,7084387452663326171179),(960,123709890977992),(962,9187577558973267247304),(964,1914089222441615402),(966,1035928531555958918),(968,12953493680),(971,9150454358654328406168),(972,8117436682278578323596),(973,15101264077),(975,12953518253),(979,101167352160403),(983,436899197137535038),(986,1085496168627806416),(987,1085497268139204777),(988,1121528813870252208),(989,132505110650929),(990,127008023134415),(991,136902151184556),(992,1842038771873669164),(993,1507511),(998,1855553423006335036),(1002,172627285393437),(1003,12952477745),(1004,8486466158589753508040),(1007,1121523315976364201),(1009,1121530463808970968),(1011,15101239504),(1014,1121528814205984976),(1017,132504104632497),(1018,8634058125577939419334),(1020,9187573055923462799573),(1023,127000640020519),(1024,119859250954375),(1025,133603012305043),(1027,9187564044875917402320),(1030,9187573055923462873297),(1032,12953550905),(1035,1117012564825276509),(1036,12618009843415447429145),(1037,225331384385924658206408327174),(1038,1666466560019808338),(1040,3911169165215450349574),(1043,1085473625753395357),(1045,1080970025790455976),(1047,12550848575),(1048,132504104689837),(1049,75264524642109967228846280),(1050,14497275987),(1052,66498742345067553988214924),(1055,14430126215),(1057,118761684885575),(1058,1504250109599760391),(1059,127008022839430),(1060,12349530259),(1061,132506252443860),(1065,132506252443863),(1066,1089973376687325330),(1067,1089998115900416135),(1068,136905572950073),(1070,136903762043084),(1071,136902151110809),(1072,9187568552323835470040),(1073,1121529364297220297),(1074,8892389116998885998797),(1075,1121523865061171353),(1077,9187568541327712329912),(1079,864788446912536744),(1081,1845914700889494800026899499376646),(1082,1085496168560664777),(1083,106115557032093),(1084,1121530462130856089),(1086,8486479672687237652682),(1088,133605160050835),(1089,1085496168627699915),(1090,9187564043225576104141),(1091,1058460275534569670),(1092,8671005660219488985293),(1095,13355924648406880313355),(1096,1089990971155439762),(1097,127008090284239),(1098,12322906976431257542726),(1099,9150666051479267893455),(1100,12618090910408166268950),(1101,12618090910408166268998),(1103,134705007132872),(1105,8892375600151817486536),(1106,1121520016837714127),(1109,4722776353871411855422),(1111,4464639049123836264488),(1112,1121502422772441273),(1113,62478746394127924395127306217507848288),(1117,9187564045425740357849),(1118,106114684625049),(1119,106115490029721),(1120,106115020071065),(1122,14497276039),(1127,133605696028768),(1128,1794255),(1130,136904298659993),(1131,1878064824006098994),(1133,11437499272096421175334),(1134,8929260061856581927058),(1137,12482781245),(1138,1360182749138649126),(1140,1121528813870399654),(1141,123709555335325),(1143,1121520017039106255),(1146,13651113095330943262770),(1148,102261762416683),(1149,65893541155619141151342624),(1150,1105966),(1153,100617260753031),(1154,126447528566823),(1155,126456051392551),(1156,1094503917571063974),(1158,995415378779332754),(1159,12282282131),(1160,12886327359),(1164,74962293182682366792278184),(1166,8486321992267675230262),(1168,91282533493058972573630511),(1172,8265123232005697019962),(1173,8486335539904828006570),(1174,111225640025564664534827056),(1176,1532079),(1178,12885418031),(1179,916150591401302634678472015922),(1180,119857237205085),(1182,16241336437),(1183,1013429777423040668),(1185,106115422945461),(1186,828759649557880980),(1187,121510666248348),(1188,123709689503900),(1189,136902151110825),(1191,127558852501670),(1192,132503232192687),(1193,1062978720112394410),(1194,15101263953),(1195,12987016787981905813536),(1197,1121528814205984944),(1201,1117024664621359272),(1202,131957033476281),(1203,13355929156955920621615),(1205,132506252288153),(1207,869293695874433181),(1211,8265123242997524987979),(1213,1117015867252736089),(1214,96768767647783),(1219,8929061901823173083271),(1220,136902151209113),(1221,1013430877001801935),(1222,123709488234700),(1223,1013431426891849943),(1226,13208386729564038815782),(1227,74960522106096258035064984),(1228,8634112112688173015079),(1229,13208337187767973437478),(1231,13355951674954057474095),(1232,1013431426757140633),(1233,1040455773099507878),(1234,1121530463808970936),(1235,1121530462734917785),(1238,1121529912375124149),(1239,1013429227197423769),(1241,136905372737756),(1243,1121528814205984849),(1246,2176963526717933445159),(1247,1121502421631434909),(1248,1121528813467566281),(1249,136904298856652),(1250,136904298856605),(1251,172627352576042),(1252,103916131229862),(1255,9150404801458388541468),(1256,13651135613328006242354),(1257,981838050986803232),(1258,14630527069),(1259,96768433111086),(1260,1121528813870096557),(1261,10469515325),(1262,136345952133207),(1263,792356585258650822265140641824),(1264,10469777501),(1266,131955220553809),(1268,100065759207481),(1270,136343804387383),(1273,12282282041),(1274,12281389095),(1275,1121528813870317752),(1278,108202698242195238399959087),(1279,121510330310792),(1280,13208332681419566997542),(1282,109411734719758510718410799),(1283,111829881506892948957519927),(1284,1121529913448792245),(1287,108203104088588605979025455),(1288,14942254543110431457290),(1291,9150639005135377129515),(1292,128655343083563),(1293,94909827478753528008081455),(1295,8855491099955487432747),(1298,1085473625619202216),(1306,1532018),(1309,136345952133145)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2527455,get4 s2527455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2527455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f8a05fc0bf0529 0x160214ac3c11176 0x1fb4444408f811e 0xa1614287450402) (w 0x612066c0d30199 0xcd4193406180c2 0x61608f84d281a7 0x1602269c11f0df5)) (q (w 0xcd41b245098d5e 0x14564a885808a1f 0x17720f5c0fd03d5 0x145e49085fb098e) (w 0xb5228cc2930651 0x3f4272451b8526 0xc42a41e783ce 0xb5628382d48a47))) (q (q (w 0x10720f5c0ff03d5 0x1e24214452991ae 0x25ac0dd83468a57 0x150619c836e8a67) (w 0x1f322a1c1911411 0x152e1f6848701fa 0x25204cc09901e5 0x11a44a7838f014e)) (q (w 0x29e27e8426812b 0x4a2295c2350a55 0x13e423d41298cce 0x9be127826e89f3) (w 0x15ea2a7ca1901dd 0xd1424140a7814e 0x1c5c1bd45578912 0x157621883fe8ab3)))) (q (q (q (w 0x12a227cc1b309f1 0x52c1ad45658862 0x159e3cf832286b7 0x127a04ac4650129) (w 0xdf20e1c1c10386 0x20d41944465862e 0x52e0a58394893f 0x17c21cac33f0b8d)) (q (w 0xfda2b5c60302da 0x2642c0424b8496 0x15be08f844c87ef 0x15c62be81710b31) (w 0x10ea142c3f90509 0x6cc27c84770566 0x163a21dc0fd0ac6 0x1c4431f44f993ca))) (q (q (w 0x146e103851a8ae7 0x15d631d88f50c6d 0x15ee1918935084d 0x108621082930ae9) (w 0x120a095c12b0c31 0x203422845758676 0x16a60c087428b3b 0x1bda2d8c03905a5)) (q (w 0x172e0a685b5905e 0x11fc00681870f85 0x172c2c08583126a 0x117e3bb845e8b97) (w 0x172e2c480230b95 0x27222e8c0910b01 0x16620a5c82b0296 0x102c33e45d3890a))))) (q (q (q (q (w 0x61c35e856103ea 0x1756176836e8817 0x287a1e5c3cb082d 0x7fc432441781fe) (w 0x119614184648baf 0xa820bfc17f0f4d 0x122c18f42a18006 0x122e0ed8692863f)) (q (w 0x7da2a0c4890a81 0x7f409f41f7867e 0x7f607886a0827f 0xd8a2aec4850ab9) (w 0xc068436381e2 0x4f6078813c81a3 0x277a273c48909cd 0x121408a41d583aa))) (q (q (w 0x60e0788182822b 0x90a246c48d09a1 0x12142b241db83b6 0x121624984ea8487) (w 0x136208ac4450229 0x174c00644938782 0xdec37f850e801b 0x4f434d82710982)) (q (w 0x36c0a5807a827b 0x342b0818703ea 0x52c0c381d08297 0x75c467414b801a) (w 0x151432185f90c66 0x7464ec8492830f 0x360a5840b0019 0x5f20a5c9e10765)))) (q (q (q (w 0x1c320bec95308ce 0x102e294873d0842 0xdc417783390b4d 0x5e430142ef86e6) (w 0x5c420743738b3e 0x30e06180988843 0x14aa249c0d701e5 0x18cc30d8641057e)) (q (w 0x198c45942bf86c2 0xd8638286430c8e 0xc7a268c56b0bb9 0xce430444d982da) (w 0xb3e10382ce89d7 0x22ec232889f06ed 0xf0414385d7052a 0xc7618e8866852b))) (q (q (w 0xae615c865f1145 0xb442f380390b55 0x4c42c74377859e 0x119613c85fe8263) (w 0xe8a085c10b0795 0x87c02f43a387f2 0xaee0d482ba80bf 0x4b440184550859)) (q (w 0xac41c5817b1102 0x5ee440812d0546 0xf2e1e082b910c1 0x10ca1d8c11f0761) (w 0x1ad4120442d8526 0x7bc1b24433860e 0x1240a2804488ab 0xc8c0f78128808b)))))) (q (q (q (q (q (w 0x7be05e84cc8253 0xdf2287c00d0b05 0xeca295c9630d16 0x106443145619272) (w 0x76e05d81da8acb 0x1ee208ec03b0239 0xa1212ac95b04aa 0xc0c16e428583fe)) (q (w 0x53c288429b8536 0x3f425d84c509ca 0x17ea181c1b3017a 0x17a2262c5fd0702) (w 0x2f4245456b923a 0x17660dd837a8baf 0x20fa133c4fd04cd 0x26f426645db853e))) (q (q (w 0x10c40ad45ed896a 0x13ae23184ea82b7 0x1ad22fac00d0b0d 0xf361e683d1045a) (w 0xf462c689d10b31 0xb42205c40b0839 0xc4c346018a0e 0x97c2e584128c53)) (q (w 0x11da2e5c00d0646 0xde2202c1e5080a 0x612316c37b135e 0xac400241858526) (w 0xc1c1be42b18042 0x18c6087885e8c5f 0xd0204fc301013d 0xce406043018d2e)))) (q (q (q (w 0x6e00d87988183 0x74c0d589030995 0x16d20d5c9110dee 0x186a0d5c1ab001a) (w 0x120a0e9c64108aa 0x10ea22ac4890672 0x3c607881010aa2 0xaf642982bd1319)) (q (w 0x2042056c31b0159 0x17b41f3843b835e 0x132407580ed137a 0x17b40ac44898826) (w 0x7cc0fa81af02ce 0x104c26a848901ea 0xefe46083be8913 0x15464b58781068d))) (q (q (w 0x26cc1a689c10f01 0x15662ac86b48b6b 0x17a15bc2b706f5 0x139c2ab81e7095e) (w 0x5621a2c345084e 0xbcc2d8455782e2 0x2a603a80a88b63 0x992130c32504c1)) (q (w 0x1b42ba42cb8596 0x1dcc13f888680db 0xc96115869a84ff 0x152a2bac1b90959) (w 0x265c38e463b8862 0x125e006810d092e 0xc7a322c6db0f01 0x1a2131c1b304c6))))) (q (q (q (q (w 0x94c13446458c8a 0x121c0dc84b484a7 0x236c4be81a084d3 0x47c26a84ab0c9b) (w 0x195e48485968ca7 0xe5a130c26106d9 0xe42f54397801a 0xa2c4e2465b8b5e)) (q (w 0x2004012465f86a2 0x7c40c885d28ccb 0xc8a333c323038a 0x174c0ca8331144a) (w 0xcc2334c3230cce 0x19a40fa86670fe6 0x19141e546678646 0x121c2f542418482))) (q (q (w 0x23e2334c323001a 0x283a333c5930cce 0x236a330c48b0cc2 0x1b7c252848b0fae) (w 0x47c0d084dd09b6 0xe3a245c0850646 0x341e0813b0a86 0x1e4448c807a894b)) (q (w 0xe4419188bd10be 0x66c38d871e89b7 0x178226ec323001a 0x16dc2f181f70eea) (w 0x1ec43b85b501c6 0x4bc0ca85930916 0xa64333800d09ba 0x16140a18323035e)))) (q (q (q (w 0x7de19181f509b6 0xc8c0fb88b103e9 0x4ec2c841f78ba6 0x340978419071e) (w 0x39414c81f70646 0x122e143855883ef 0xc8a0fbc1f70ba5 0x241a0fbc1f703e6)) (q (w 0x4bc20c838f0276 0x394191800d0532 0x80c36b85e089b7 0xe6c2f18231046a) (w 0x179c2b585b507c2 0x4bc191800d0bd2 0xe6e0c886268463 0x19841d6807b0646))) (q (q (w 0x8c42c98591025e 0x130426185350a5a 0xe3c09d84db01d2 0x3423f812f0832) (w 0x3d4087811101ca 0x199c19181f70532 0x3448340e98ba6 0x7de2318596825f)) (q (w 0x196a118c4870c71 0xf86191800d090e 0xcc2231c1671055 0x121c2ff40e981d2) (w 0x26cc32f866488ff 0x3a4233846901ca 0x22ec43089b2890f 0x130607484610782))))))) (q (q (q (q (q (q (w 0xa1c35a88890eed 0x121e26080e9090e 0x1ad435f834b06f1 0x119c2608487060e) (w 0x944129434b81d2 0x121e183837906fa 0x19a419184630309 0xcd40b3850a830b)) (q (w 0x165c191837910d6 0x1bc2231c2310cd2 0x1dc0ca894b0882 0x118c1728311030a) (w 0x121c2c583e10462 0x11842cb834b08fe 0x394191846908ce 0x1e442bb40e981d2))) (q (q (w 0x3a42e9418583e6 0x65608888bc81d3 0x262418d835b134d 0x3a42e981970ace) (w 0x162a074c2990646 0x8c617283071132 0x3a42c0810d0661 0x276404c42998646)) (q (w 0x7d40f981d90f7e 0xa642e98323001a 0x26607485810662 0x7d40f980d70f7d) (w 0xc8c08680990ba6 0x26619880e90b02 0x9dc20681e309bd 0x26407e853f0772)))) (q (q (q (w 0x5dc1fa844681d3 0x40404c81e502e6 0x42c2c0410189ea 0x69e04c81a68217) (w 0x9de06e80db1071 0x50c03382570039 0x157c328401d828a 0xa4c218848080cf)) (q (w 0xfcc25441438132 0x1b9212bc099067a 0x6444a14107820e 0xa6614f85968323) (w 0x165a14fc43f0b2d 0xe242cb432388c2 0xd2e20c838e8663 0x7921adc4250b2d))) (q (q (w 0x106415341e58132 0xdbe04c836e854f 0x11221c4c099089d 0x264225438f8132) (w 0xa8e15185968773 0x11ea1f0c099080d 0x26420443f38132 0x102604c8476880f)) (q (w 0xdb21b8c09906e1 0x26423c436d8132 0x10fe20c846c884b 0x165a21ec43d0b2d) (w 0x264206412d825a 0xe3620c838c881b 0xf9a1d9c0990765 0x2641f743e78132))))) (q (q (q (q (w 0x11063fc859687df 0xffa07ec09901f9 0x26420743ff8132 0x104e04c8412881f) (w 0x10721c9c0990725 0x264213441d8132 0x10a604c8428884f 0x1132224c8030b2d)) (q (w 0x264229444b8132 0x113e20c8860889b 0x89a229c41910ad 0x2642bc42278832) (w 0x8be04c822e88c3 0x156a112c2250b2d 0x106442a44638832 0x11de20c88dc88db))) (q (q (w 0x11ca197c419065d 0x26423e44738132 0x11ee04c848088f3 0x120a23ec4191279) (w 0x10641e3447f8132 0x120604c84a8878f 0x22aa241c0990969 0x2641ec44878132)) (q (w 0x12a604c84ba87b3 0x131a0f4c09903d1 0x26412344b58132 0xcae04c832a848f) (w 0xd7a25dc0990999 0x264267435f8132 0x45620c81148983 0xcda0cec4190339)))) (q (q (q (w 0x12842cb43378832 0x130e04c84d68943 0x137a263c419126d 0x26405044cd8132) (w 0x32606485968143 0x57a0c1c0990305 0x106410b415f8832 0xce20c8032842f)) (q (w 0x4d210cc2190b2d 0x26402941358832 0x1a6034859680a7 0x165a1ccc0990731) (w 0x106429144cf9102 0x136e04c850489af 0x165a26ec0990a2d 0x2642b744df935a))) (q (q (w 0x7f604c81fc89eb 0x165a0eac09903a9 0x26405345058a86 0x142e04c85d4814f) (w 0x165a177c09905dd 0x106444845178b3a 0x61e0c385968a47 0x14a20a5c0990295)) (q (w 0x16a42cb45298132 0x156604c85608a87 0x79a094c4190251 0x26427d41e78132) (w 0x108604c842089f7 0x165a216c0990859 0x2640ed417b82f6 0xf2e20c83ca83b7)))))) (q (q (q (q (q (w 0x17b20f7c09903dd 0xac42cb455b8132 0x74e04c81d28563 0x165a0f5c09903d5) (w 0x26420544eb89d6 0x1064314440b8832 0x101604c84048abf 0x165a2b0c80d0b2d)) (q (w 0x264244429b8536 0xc0e04c83028913 0xd12078c09901e1 0x27c2cb43458132) (w 0xf3e1e78596813f 0x1b22b3c5db0b2d 0x264223406d8132 0x98e04c8262888f))) (q (q (w 0x94a2b5c6450b2d 0x26413042538832 0x98632e88e48133 0x1be220cc04d0261) (w 0x61a0e8c10d03a2 0x1b142fc805d089a 0x6ac20e86ef0dfe 0x49c1b241878c66)) (q (w 0xcde0d58336824f 0x158a2b7c0750e3d 0x8fc213457781fa 0x79a11fc1ab067e) (w 0xf644e3416b82d6 0x18f21ecc33f0372 0x31a2bcc63305da 0x31e1f280d9035a)))) (q (q (q (w 0x3662e384790b89 0x6b6323835d0b99 0x2a21aec3af1329 0x283c2ee40a9815e) (w 0xeca1f2c5fd0bf6 0x17ca2cbc5f91252 0x16762ff85f9090a 0x122d4c11f09f5)) (q (w 0x140c1c945b791fa 0x82c02445d39132 0x2b418d819706fa 0x82e4c58378815b) (w 0x6ec1a982831319 0x2294475420b8416 0xa4c2944283938a 0x180c280859686a7))) (q (q (w 0x165e07a895a8a03 0xb0402380b113fd 0x2614980088163 0x61e30d81870b85) (w 0xf6a15fc1ab057d 0xe42e9863d02e2 0x175608f864c8583 0x163a00ac0150085)) (q (w 0xb5421345db8ec2 0x104c27681e485ab 0x20cc06285648bdb 0x189e4988580818b) (w 0x1462314c8e30ed9 0x11c4294433f867e 0x47c14984c109b6 0x14662bb84e088e3))))) (q (q (q (q (w 0x12d22bbc30905b9 0x6bc2ea464581ea 0x238c2f845d582ce 0x27541b846298c52) (w 0x11fa326c5130b1e 0x47c2a4465b93aa 0xc8c1c584f08cbb 0xa9e15380688717)) (q (w 0x760a2801d04b5 0x7fc0fd81bb1095 0x7ee01c8556828b 0x1e440fa80ab00f5) (w 0x111a12dc70703ff 0x7d40f880f5035e 0xacc09c44f182ce 0x152c28c81e703d2))) (q (q (w 0x221442e88928273 0x7441fd87be8aaf 0xb9413141d1821a 0x8ee11d86d284c7) (w 0x2162110c2210519 0x14a41f385d3085e 0x4a6094860687f7 0x274a061c0750185)) (q (w 0x119c05545298bb6 0x1e440fa85b50336 0xe22055c10d001a 0x8dc2434389875e) (w 0x121e0d582f105d2 0x52e0d585db0295 0x104a213c1ab084d 0xb9c11b44138356)))) (q (q (q (w 0x198625589c68c0f 0x5ea0b5c1ab02d5 0x2140fd417b8646 0x268431646678356) (w 0x6ac076466991d6 0x3ae0d580ea81db 0x792077c1ab01dd 0x6ac0ac41e58356)) (q (w 0x83e0d5820e82b3 0x1eba1d9c1ab0765 0x6ac1ed466f8356 0x14f60d5853c87b7) (w 0xfba1f3c1ab07cd 0x6ac07e43ef8356 0x103e0d5840e81fb 0xe4a279c1ab09e5))) (q (q (w 0x6ac20e43938356 0x10a60d58428883b 0x4da230c1ab08c1 0x6ac24841378356) (w 0x11d60d584748923 0x11ea23cc1ab08f1 0x6ac23f447b8356 0x12060d5848088ff)) (q (w 0x12f2256c1ab0959 0x6ac0f444bd8356 0xcae0d5832a83d3 0x123208ac1ab0229) (w 0x6ac266448d8356 0x139e0d584e6899b 0x23ea242c1ab0909 0x6ac1cc46758356)))))))) (q (q (q (q (q (q (q (w 0x136e0d584da8733 0x153a247c1ab091d 0x6ac121454f8356 0x152e0d5854a8487) (w 0x1562053c1ab014d 0x6ac0f345598356 0x10860d5842083cf 0x74a08ec1ab0239)) (q (w 0x6ac0f541d38356 0x102e0d5840a83d7 0x1222202c1ab0809 0x6ac18144898356) (w 0xd160d583448607 0x95a036c1ab00d9 0x6ac08042578356 0x50e0d581428203))) (q (q (w 0x18ea130c1ab04c1 0x6ac0d3463b8356 0x3a60d580e8834f 0x15d206cc1ab01b1) (w 0x6ac16a45758356 0x174e0d585d285ab 0x11522cec1ab0b39 0x6ac28c44558356)) (q (w 0xb260d582c88a33 0x14022f6c1ab0bd9 0x6ac16045018356 0x11c60d584708583) (w 0x4e20fdc1ab03f5 0x6ac1fd41398356 0x4a60d5812887f7 0x274a32dc1ab0cb5)))) (q (q (q (w 0x6ac29446778356 0x6ae0d583528a53 0x5621a9c9e506d9 0x16041aa841309aa) (w 0xa9c48645eb8bd6 0x19e60068796854f 0x94203cc07904ed 0x197c4d94251850e)) (q (w 0x88e006822284ef 0x197e44985230f79 0x165233dc09308d9 0x136432a4495892a) (w 0x17a62f4860f0bfa 0x16422b7c56f0e81 0x11e62c9890708f2 0x1802048c09106e9))) (q (q (w 0x10841f384270836 0x157a1bac1710072 0x223a20dc32308d2 0x3341f942398472) (w 0x1de43074601836e 0x188c0b885a28cfb 0x6fc1a281e88cff 0x81c1338426868b)) (q (w 0x2d605a84f484cf 0x1c72121c3390485 0x1a061918707104e 0x1a0433c801d03e1) (w 0x133200ec7070646 0xeb42cc857105f6 0x342c1806b003a 0x28ec1a9401d80d2))))) (q (q (q (q (w 0x3f4289801d13aa 0xbec210401d83ee 0x342c1859908fa 0x134394401d803a) (w 0x741a9c06b05f7 0x130421d83e6803b 0x27c03c43e7823e 0x83443b807b03e6)) (q (w 0xb944ea84f280f3 0x16240348079056a 0x1e610682c50b2a 0x13403c82170009) (w 0x14400e806b06a6 0x762c7857d00d6 0x1e6301817107b5 0xf3215ac9050a9d))) (q (q (w 0xae433981110da6 0x214c15b8305060e 0x1642088c2870d6a 0x1b4c2cc8571091a) (w 0xdf412782e5060e 0x88a162c98d06f6 0x224c09f85910c8a 0xb1437082ff06f2)) (q (w 0x5c4246413f8222 0x44409f8594858b 0x4fe00e800d0b06 0x15ac12985750b31) (w 0xbfe1bc837d066a 0xc1c1cb80a30445 0x394201857f05fe 0x28e09f8585003a)))) (q (q (q (w 0x263c03482170049 0x1e6c15e866485ff 0x28c2ca885305fe 0x28e072801d027e) (w 0x17fc21c84371259 0x7d407a80ed0ab6 0x104c26480fd0a7e 0x2dc05d86ac827f)) (q (w 0x104c25581a30976 0x140038585016f 0x108409f819b0136 0x3941cb81af001a) (w 0x1c04d80b6827f 0x4fc002860300f6 0xe5c0d781cb039a 0x1dcc2ec814504e2))) (q (q (w 0x3941728305060e 0xa9c0cf409b809a 0xdf41a881bb069e 0x134105809b06f2) (w 0x15f400685830146 0x40c256409b803a 0x146419185928147 0x6bc2c680a30206)) (q (w 0x11141cb81c90b2a 0xf6a081c09b01ca 0x4416d813f85ca 0x5c419780e5004a) (w 0x214c034800d0b06 0x11ac2be81030222 0xa32081c01d0136 0xdf412889470482)))))) (q (q (q (q (q (w 0x166418383790f36 0x40c00e809b08d6 0x94a04dc09b009e 0x15fa081c2270482) (w 0x15ac08185990aea 0x160449880f90b0a 0xde419a837d0136 0x26c2c08023003a)) (q (w 0x16341d8857e8207 0xdec4c78069028b 0xc1c2cc89310b0a 0x8c006858301f2) (w 0x7404d85810206 0xc8c23381448337 0x88c07a84bd0b26 0x66c13882890b2a))) (q (q (w 0x40c18387730b32 0x342c180f90b0a 0x26c2c08931003a 0xde410c856a803b) (w 0xf6a04dc30906fa 0x5403d41038266 0x159c03440158d62 0x64c4a24133804a)) (q (w 0x14015807b117a 0x5164ea836c8057 0x15141cc836d0c65 0x13e441580410036) (w 0x3f4289807505ca 0x1c1c418805a8037 0x159c001809b0036 0x84099801106b2)))) (q (q (q (w 0x231441f828f003e 0xdc03181f08037 0xc00d80150d62 0x7401580158536) (w 0x10624981f28037 0xe841588025020a 0xc3c22180c90716 0xbc26786cd05c6)) (q (w 0x1402a804d0546 0x5600e80150036 0x11c021830d002d 0x63c03b81f10292) (w 0x5600a8017803a 0x7c40fa80db0055 0x9b4135825c8037 0x1f426985848057))) (q (q (w 0x384015802501e6 0x6bc0f680e301ae 0x64c03d805502ce 0x160c00a80170036) (w 0x1c4c10082e3001a 0xc42bb83570ce2 0xbe02b801d009a 0x374082802b0049)) (q (w 0xd5c01781f301be 0x15dc33882e30402 0x13403d80310e26 0x5c00d819300ae) (w 0x231200dc005003a 0x1302015c167027e 0xac30185cd0372 0xc24032402b8d9a))))) (q (q (q (q (w 0x1b340cb802a805f 0x6c10b805900a2 0x160c00e8015002e 0x27541cc4015801a) (w 0x20fc2c7828f0b1a 0x5e00a813100a2 0x5a00dc00b005e 0x2c00d80450612)) (q (w 0xb8429182e2802f 0x18426685988037 0x1bc1d48307075a 0xb9400b8015001e) (w 0x114a00ec2150d66 0xc00d801d08d6 0x13c16c4003842a 0x164a00ec017002a))) (q (q (w 0x16142c4858d027a 0x7c42985810456 0x54010806f00d2 0x17b200ec01d002e) (w 0xc8c00e402b91c6 0x8541718299003b 0xcbc1bc40038006 0x119c10b402f85be)) (q (w 0x1374019883e808b 0x16400f8581001e 0xc143c088530456 0x160402284130992) (w 0x1bc008802f003e 0x85c0018015002e 0xc0fb801d0007 0x5e00a82d88007)))) (q (q (q (w 0x4c200ec0030dc5 0xb944494015802a 0xce00186c8805f 0xc42bb4015802a) (w 0xcc00b804580b6 0xb7200ac015003a 0x6cc3054017865e 0x7621882430812)) (q (w 0xee2019c39d07d1 0x132c00a4047880a 0x33c1f940038006 0xf84203807306d6) (w 0x10dc13d88af03f2 0x123c23783e0802b 0x5a41c7801504fa 0x1bbc29f855502de))) (q (q (w 0xbb420e80fd099a 0x1660b381e6802b 0x18fa030c1b302d5 0x11842f3406388c2) (w 0x124203ac5e10bc6 0x174c09540778366 0x1d41c980390a06 0x3408280c280eb)) (q (w 0x30e0ef85468137 0xe0c292832b03f1 0x32620e873d140e 0x14f2067c1af0981) (w 0x18ca00cc5f70032 0x11842c6406380c6 0xc7a06bc5910b12 0x3f427283330186))))))) (q (q (q (q (q (q (w 0xffa061c41d0d8a 0xa4c2ae40db8526 0x37e0d9813881bb 0x26200ac3af0029) (w 0x16242c682cf040e 0x3f428984f90b22 0x266213850709fa 0x3b2070c1b303dd)) (q (w 0x224a071c0ef082e 0x162a077c2870476 0x9bc3fa402f805e 0x1ae4274838e81e7) (w 0x105420880f5075a 0x1eec1c741058862 0x15a4276866d0d72 0x4141f584090ada))) (q (q (w 0x162a082c4310366 0x4ae17282ed1126 0x4ce449821304fd 0x196209cc8431129) (w 0x198209ec655133e 0x17fc50f813f8366 0x74c31941498826 0x18cc4bb832c82d3)) (q (w 0x5be2af858082d7 0x91a0b5c16b0c81 0x115429e82f905ea 0x17dc2f984310672) (w 0x3f42b185130c06 0x2e41f883dc831f 0x171429985aa8173 0x19c20686508337)))) (q (q (q (w 0xdbc10f824680cf 0x66c31f419f86e2 0x68e172853c8337 0x7262be817903cd) (w 0x3a20e5c23504cd 0x3a6001858b05e2 0x11e0b98439008d 0x17da0b9c4f90cb5)) (q (w 0x11942f941cd88aa 0x6060c087a683a7 0x15920efc0c70829 0x62c04441ed8616) (w 0x1e14147881c8113 0xf642de41f985ba 0xc643c042138c3e 0x8ee15286548433))) (q (q (w 0x18f2120c2cd0c45 0xf5a121c41f0862 0x84a123c2870a66 0x84e37786ff0d8a) (w 0x9463aa878111dd 0x165212ec3750b3d 0x542c542678ed2 0x9041c440158006)) (q (w 0x188430e86230cfe 0x17dc28d85f28483 0x7ec301426b8bf6 0x1ed2137c0850b3e) (w 0x16d41bd85cf045a 0xa1c2a881110eaa 0x9ee0868222845b 0x17fc2cf82c50c05))))) (q (q (q (q (w 0x84c30c427d8bf6 0x9dc10582468427 0x3cc136887c84ff 0xa1c08886b506f6) (w 0xf44108a068223 0xa6605d84f484db 0x1aec1d9850b005d 0x16a42c2402f884e)) (q (w 0x8c2c0829b8b26 0x7c2151c1f708ce 0xa9646d8167019e 0x104c26a812f825e) (w 0x24e2153c5810b0a 0x18f4017c02f05f6 0x162c17380c8857b 0x11fc172821f1126))) (q (q (w 0xe4415e83390766 0xf8c4db82ee8193 0x23a42c58285063a 0x162a10fc5570782) (w 0x19dc17288930a52 0xf1c10f882b032e 0x1614152807d0192 0x135421386bb054e)) (q (w 0xa8c1ea80230826 0x113417d85c28193 0x143406485f90c66 0x158c20984ab084e) (w 0x160414d82a301fa 0x277433b40c98046 0xa9e0648322843f 0x132400689070a9d)))) (q (q (q (w 0xaf601185810826 0x1ea162c54f0b01 0xb941cf84df0c62 0xb360ec85f70a82) (w 0xb2210fc21f0b15 0x87a167c4130992 0x32415382bd0562 0x20aa10fc58f0546)) (q (w 0x14a417281970332 0x1b2a0ccc58b0cee 0x66425281d90782 0x87c2c780230562) (w 0xa8c06482a7057a 0x7c37140c98a1e 0x4343df81f48333 0xc43b3421f8136))) (q (q (w 0xa9e10b80050547 0xaf6064846702e5 0xa9216dc1d30399 0x135400685f70e5a) (w 0xaf42c742df8826 0x7cc2ea818e857b 0xf54086821f03ea 0x104c25584d50806)) (q (w 0xb8e02685b6843f 0x19bc01e803b0c0d 0x73413582750a7a 0xa4c21385070be6) (w 0x13542c082df025e 0xa9c2c58413043e 0x17e42388632825f 0xaf4153858b025e)))))) (q (q (q (q (q (w 0x40a097c0c908ce 0x162c1c185270f82 0x6ac20f81b7051e 0xe4421884c10a92) (w 0x40e1c9854d023e 0x18f421882f5033d 0x27541d982e5093e 0x158c21386bb0a1a)) (q (w 0x67e1ea840301fa 0x73608f8a070485 0x162c0e6837f1345 0x1534152807d033e) (w 0x104c1c9818f09aa 0x119c064840307aa 0x1ea0c7c12f057a 0x7641e0842b0736))) (q (q (w 0x18cc0818646833f 0xaf40cf818f0bf2 0x4be09783d508ce 0x2140c7c1990b01) (w 0x17ec2ff860306ba 0x188c21888f4843f 0x16a42c042438c3a 0x14b402b821f0e9a)) (q (w 0x255a10fc5930726 0x47c263824313aa 0x1aec2c9821f05b6 0x3241c9854d084e) (w 0xa3c3b3421f825e 0xe042c08423003e 0x17cc30e811f0b52 0x11d200fc3930a9a)))) (q (q (q (w 0xa2121c459075a 0x90c217847b0272 0x7e410e849b09fe 0x255c17282ad048a) (w 0x17fc262859d03a6 0x153421386bb09fa 0xb0c20e85350726 0x255c0cc89d48053)) (q (w 0x16042ca84270d76 0x87c00f80290b52 0x7e064812f0b26 0xd0405c84350e75) (w 0x21c20f8423052e 0x47c15283810102 0x104c26a85f30c3a 0x107429a83930a9a))) (q (q (w 0x12c2ff40298b16 0x12e21384fd0bf6 0x121413c82cb07cd 0x12c2ca842709fa) (w 0x164c00f858b0052 0x7e2c7812f0192 0x13e413284750c41 0xe941d583ad0406)) (q (w 0xd2c2c982a500fa 0x104c26a842709fa 0x7c09780c90b0a 0x12e08681fe803f) (w 0x24ac0fa40818b02 0x614043c00d021a 0x10402540b9821a 0xa942c0807d021a))))) (q (q (q (q (w 0x104c26a85850b52 0x7e00f812f0b26 0x7c0fb40418646 0x4be1ec85c88097) (w 0x163c064804b02e5 0x4e604282ce8193 0x5ce38383bf0985 0x16a0c2c2130be5)) (q (w 0x24e41d982e5099e 0x66621386bb02e6 0x163c21386bb02e5 0x15e41ec85cc82e7) (w 0x1434255856305da 0x104c07e85010766 0x5cc49c858b084e 0x5ce2c785930332))) (q (q (w 0x27c03d810f07f9 0x11fc172827109be 0xaac49c81d90766 0xb3448282ce813f) (w 0x2e404f86bb0b02 0x5cc0ec819f084e 0x164c064858f0096 0x342c1801f0082)) (q (w 0x166c22685a6803f 0x15fc1ec858c8083 0x27e17983748097 0x13542d489990549) (w 0x16042c280c98826 0x5ce1b28648821f 0x17ec30183af07c9 0x14b400680c90bfe)))) (q (q (q (w 0xb3c2c941998726 0x7fe0ba827c83f3 0xb7a0b9c1730c69 0xe4135421389b6) (w 0xa942c2421d8b3e 0x39c327421f810a 0x13542b1821f0bf6 0x160416f841301fa)) (q (w 0x82e10580230afe 0x87e20984d5043d 0x87c2fd815b0c9d 0x1604105858b05be) (w 0xc8c01183930a9a 0x82e233801f02b7 0x1e6c1be822105c1 0xb941be42218612))) (q (q (w 0x180c226863c8487 0xec01e8486848b 0x17cc1358461040e 0x99621385070bee) (w 0x180a135c11f07a1 0x15342c5826b04ca 0x1bac32e42658726 0x994135c5fb0c9e)) (q (w 0xa9c1c9854d0b16 0x119c10582658646 0x99623382648417 0xad210cc2190c59) (w 0x8c2c084130992 0x7e604281f884eb 0x7dc02b81990b6d 0x9c4121848c84f3))))))))) (q (q (q (q (q (q (q (q (w 0xebc1f6847509e2 0x166407e85630a7e 0x1602121c5930b2a 0xf6416b85c5006a) (w 0x192c31a861d0c92 0x109c28682430bf6 0x3f42b184130956 0x9e413a841d0a6a)) (q (w 0x1e6c146837c806b 0x5c408a82e5051b 0x3e44a4857f048a 0x12ac213850d0afa) (w 0x160407e85630826 0xd413c82750332 0x3d41338066822b 0x3f429f80f90446))) (q (q (w 0x1a41bd8271006a 0x19e13a8279022a 0x9f403381f90b01 0x454034837905ca) (w 0x164401a827504f2 0x211410280be80cf 0x16c41bb833d07be 0x14e40eb823507da)) (q (w 0x193c31a86490b56 0x7fc12082430c96 0x9e401a80670b16 0x109c28384fd04ea) (w 0x107429a80fd0aaa 0x7c1058035801a 0x17ec22685c480cf 0x14342558563043e)))) (q (q (q (w 0xb7c213841301fa 0x119c19180230b02 0x94c1bc40bf8506 0x5f207cc3070c5e) (w 0x93c1f441158802 0x4544e1837b04b2 0x3e42c5821d016a 0x2fc2138507015a)) (q (w 0x2fe191838d08ce 0x4563aa831704a1 0xd9a014c0290c3d 0x270a0bec37b04e2) (w 0x5f43c0834d044e 0x13f407c858b0052 0x164405f8115084e 0x1324162402983ee))) (q (q (w 0x17120bec0230826 0x1cb42fd864907b2 0x8c2c0817d010a 0x109c286800d0506) (w 0x3f42b184130956 0x25ba0bec029017e 0x171a0ccc109041a 0x12c2c941d78faa)) (q (w 0x7e42c0819903ff 0x12ac213850d0b0a 0x2fc07e85630826 0x6642c041f98052) (w 0xf6416b85c50333 0x192c31a861d0c92 0xa40be81f90bf6 0x104c25584270a1a))))) (q (q (q (q (w 0x107429a80fd0ac6 0x7c0338029817e 0x195433385ac80cf 0x2cc06387b682fb) (w 0x43404380b903ea 0x16141528322810f 0x1604042841309aa 0x2ce0338591010e)) (q (w 0x1372063c22d0221 0x1442c0822301ea 0x104c26485510156 0xd942fe40ab801a) (w 0xa4429d410d8bee 0xca405086010466 0xb3c2e3863708e6 0x162c4fe83b5021a))) (q (q (w 0x160450d8085008a 0x14cc19a80b9030a 0x10742018347032a 0x104c25584270a1a) (w 0xe4c29680fd0ac6 0x6ea022c0ab018e 0x286429875f0d7e 0x1a4050827b021d)) (q (w 0x28605580c710a6 0x21413782cf02f9 0x125a087c41309aa 0x43c2c080b90152) (w 0x11602280a10b16 0x19c00f80b30b22 0x10cc109858a8143 0xc8c2c08335128e)))) (q (q (q (w 0x21c13b89b30b6a 0x109414881a4810f 0x6e419481190a3a 0x171c31b81d7070e) (w 0x5cc09c80c90e8e 0x158c2968185021a 0x14342c0858b0956 0x104c07e8393083a)) (q (w 0x251c21380b90866 0x31c2da81d9066a 0x111404382771366 0x7c03380a1010f) (w 0x28612e860280cf 0x241c783bd0385 0x13dc2a9857f0146 0x167c29284b90cd2))) (q (q (w 0x50c21682570706 0x17fc30185f70862 0x1554213850704be 0x15d4122400981fa) (w 0x18b433483350afe 0x2a406783968153 0x143425585630012 0x162c213841301fa)) (q (w 0xe4423381330046 0x282004c32307aa 0xfd2011c58b02ea 0x1204212857f0382) (w 0xde41dd83350422 0xb9417b82fd0772 0x180c03c843102e2 0x3f42b185550bfe)))))) (q (q (q (q (q (w 0x24110857d0646 0x15fc134859480f3 0x85c03c811f0d92 0x226203cc32308ce) (w 0x14942a983db02a2 0x50c12b81ab0706 0x17fc30185f70862 0x268a050c4270a0e)) (q (w 0x2ce15280a980fa 0x734152837f0151 0x153403c858b0142 0xe44209839309aa) (w 0xc8c233800907aa 0x96072802480f3 0x25a050c0e50225 0x394392409781ca))) (q (q (w 0x31e07284628153 0x11da064c0e50f19 0x3940ce40cf81ca 0x43e072815e821b) (w 0x211a068c0e501a1 0x51c2c0411181ca 0x50e072874a8227 0x21ba09dc0e50275)) (q (w 0x394253414781ca 0x256072809482a3 0x16020afc0e5072d 0x41c2c041718ca6) (w 0x5ce0728260820f 0x16020bac25b0b01 0x3942f5417d83a2 0x246048858081cb)))) (q (q (q (w 0x1602045c08b0b01 0x26c2c041958836 0x67613d85808137 0x1602044c0890b01) (w 0x4242c040b98172 0x696001858a8213 0x9aa038c4b100e1 0xc8c0d5c2a5010a)) (q (w 0x104c26a83930a9a 0x6943a984670b0a 0xd9c0d241bb803e 0x109c27e84f90b22) (w 0x6ec2c4801f0383 0x401e84888387 0xe4c29681db0e8e 0x104c26a8085023a))) (q (q (w 0x153420984d50356 0xb8c39940018726 0x13bc08981f503e6 0x162400085848227) (w 0x7c2338113034a 0x16440dd81c307aa 0x44e14983fa8003 0x65c0f881af0a8d)) (q (w 0x1aa0d5c4130956 0x163c2c281ab137e 0x7c04d81090646 0x11c42c240018002) (w 0x119c00f81a505be 0x15ba000c3230002 0x26e27780b902ea 0x1d4c04d81c10b11))))) (q (q (q (q (w 0x23205cc01f0002 0x1ae035808d841a 0x2e42c881390b09 0xf42000c0010b26) (w 0xe4c2a6811f08ce 0x7c2c28323034a 0xc8c0d5806a8173 0x2340c3406b8212)) (q (w 0x4240be875300d6 0x7c2c280b908ce 0xd2c059406b8002 0x135400181f70ea6) (w 0xb8c025408d8826 0x12ac07e85630167 0x23420e86ff0826 0x7c03585930b0a))) (q (q (w 0x664025406b8002 0x5542598070811b 0x12ac0da84d507de 0x1c605e81a50826) (w 0x4261c281b709c1 0x47e01d82990939 0x20642cf819707a5 0x1ac2fc85f70526)) (q (w 0xc8c1e38467033e 0x6941c985030002 0x169a09cc0b9003e 0x65c0ab803908e2) (w 0x104c26a83d302ce 0x67c03581a50272 0xc8c1e38467003e 0xa6c05cc0010172)))) (q (q (q (w 0x1c209cc1f700d6 0xd0411c80cd0d5a 0x104c255813d12ce 0x1c605e841d0a6a) (w 0x12dc1d280af1179 0x2bc4bd8144815f 0xbec27c807106fe 0x144c000800303ba)) (q (w 0x20c03e813901fa 0x164c2c282cf00fe 0x174035801f0172 0x17417d82be80bb) (w 0x164c2c280bd0272 0x1a6a02ec06b0172 0x1ec3c8807181ea 0x402e83c50e0e))) (q (q (w 0x164c2c284130992 0x12a02ec06b0172 0x107437f80fd0ac6 0x164c20984ab0b0a) (w 0x4e402e80cd8172 0x17fc0e980c080bb 0x217a060c5f90bee 0x4f620984c900e2)) (q (w 0x4f44ea85db06d9 0x30405e82bf09f2 0x40cf859305f6 0x3f42b1853f0a26) (w 0x69403580b900ba 0x332000c139003e 0xcc2000c0010272 0xcc200fc37f140e))))))) (q (q (q (q (q (q (w 0x160a02ec37f039a 0x1952000c00d0002 0x864035c23b07b6 0x2e63aa811505ca) (w 0x864011822d112d 0x2e42d48755022a 0x119c0fb87530696 0x16e2011c0670002)) (q (w 0x1e42c58283067e 0x109c28685f70266 0x8c00080670646 0x55c01c80408183) (w 0xf1c05683d302ce 0x4cc03c858b0506 0x109c28680fd0ac6 0x1d4c20984ab09aa))) (q (q (w 0x8c00080670646 0x54c1ed40c18182 0x141c2fb86031132 0xa5c16840cd884e) (w 0xe0c292811f093a 0x20c06681cd0176 0xb9407a80ed01d6 0x122c3a9858b019b)) (q (w 0x304077819f0d6a 0xe4c28384c90a9a 0xf5419184270826 0x8c03383910002) (w 0x304011843e8183 0x4e606085928267 0x286c084812f0c71 0x19a431683350ea6)))) (q (q (q (w 0x3f42b1853f0722 0x104c25584270a1a 0x1614099841d0a6a 0x403380c10046) (w 0x6bc0f7412f8272 0x5163a9813d82be 0x4be2c28139025e 0x1334169815301d9)) (q (w 0xb9407a83ad0406 0xdec3da80f31436 0x1d4c35a848b01db 0x141c097827f050e) (w 0x104c25584c9084e 0x8c09982b10b16 0x3ce00080670182 0x12ac079828303fd))) (q (q (w 0x109c20985630a1a 0x304011858501fa 0x119c0ad40238002 0x21c05f40c18002) (w 0x30600080c1017f 0x1d4c35a80cd0915 0x109c28383d50012 0xe4c2a684130992)) (q (w 0xe4401181a508ce 0x2600080c10646 0x20c1c1811f0a49 0x16141528a0702ae) (w 0x16343a983d302ce 0xc8c0048295078e 0x13541ea80c10722 0x119c1c9854d0826))))) (q (q (q (q (w 0x2601181a50002 0x7dc3a985a90171 0x12a041c0090002 0x143407e85630cd2) (w 0x164c20984ab084e 0x400485850106 0x242c28593028a 0x122c12380ec8107)) (q (w 0x8b414387530d6a 0x109c28380030106 0x420984ab0992 0x8e0118009034a) (w 0xa0c08a81ff0b09 0x143407e85630046 0x2420984ab084e 0x8e13280098002))) (q (q (w 0x92041c4ef13ad 0x268a05cc009042e 0x20c05c858b00ba 0x161405a82a500fa) (w 0xe4c26a854d08ce 0x8c03c83230826 0x2011c0010012 0x3e4000405d817e)) (q (w 0xde440d80d280f3 0x8c410482eb0242 0xe416a82d10226 0x167c03c858b0526) (w 0x400485f70be6 0x1e6213850d0a0e 0x5e183801706f1 0x23f4309801f0b19)))) (q (q (q (w 0x169a00fc58b08ce 0xe401d80bb04da 0xf4c0b3815709ea 0x1f400b858b003e) (w 0x15340568079054a 0xf1c209839309aa 0xe441918467033e 0x24000802300ba)) (q (w 0xd0c210401787aa 0x1fc0cd83f105e6 0xb3c1ec874f0d2e 0x192430e8635017a) (w 0x11404d85fb0c9e 0x241b480350156 0x109c28680fd0ac6 0x107429a84130956))) (q (q (w 0x19c0d28001002e 0x7c04584b6803f 0x164a011c0170696 0x2d403e80230b52) (w 0x5c20984d5054a 0x5c2c940238b0a 0x8e01181f6806b 0x158c171804b0069)) (q (w 0x12ac213850d01fa 0xe601185850826 0x16c40fd87ff0999 0x109c283858b0b4a) (w 0x1162d6841309aa 0x2bc2c6837f0601 0x107429a8009017a 0xd4167807d0046)))))) (q (q (q (q (q (w 0x161401c8017003e 0x161401c8035027a 0xe603488528047 0xa942d4807d0105) (w 0x17620984d5016a 0x158c2a8853303fd 0x12ac213850d01fa 0x5c00080230826)) (q (w 0xb9403540678b0a 0x1e040fb837900ba 0x5c00080230786 0x1760338585003e) (w 0x8ec08180390089 0x17400486550c6e 0x8c00f858500ce 0x67200fc001002e))) (q (q (w 0x7ca01cc0810e0e 0x1160f781af00e2 0x1614033801f0072 0x5c20984c90046) (w 0x8e47e8612803f 0x171c0dc84c103ed 0xe60288585002e 0xa942d4807d0045)) (q (w 0xd2c07c841309aa 0x400f80170012 0x7c014803903ee 0x232004c5850002) (w 0x109c28680fd0ac6 0x132402284130956 0x161400480350826 0x141403d4009803e)))) (q (q (q (w 0x26ca011c3c10a2e 0xf141e180230796 0x400b8009010e 0xfe40194001803e) (w 0x126415c86730e12 0x1f9c1bd86b512d6 0x42874009850e 0x26200bc5870003)) (q (w 0x7e47e800500ae 0x23f4011c4190009 0xce0d981e68053 0xd600b816d0b0a) (w 0x183430580150c21 0x1d6c28840158002 0x1d4c07e84e502da 0xe601a80150b0a))) (q (q (w 0x1cc08e81db1421 0x3ec325835501ca 0x144421c81a701ee 0xbb4207801f0366) (w 0x540b681a5029a 0x3f42728585006a 0x7e01c841309aa 0x6cc21b84390201)) (q (w 0x198c1b080e904e6 0x158c00f86430c36 0x3f4272853f0aaa 0x540a680010b0a) (w 0x562cc8039006a 0x48c0de80f70bd9 0x10e434e8159004e 0xf6c20784d5076e))))) (q (q (q (q (w 0x17ec0428413099a 0xf405b401f82da 0x104c26a808502b2 0x5b4013c5ed01f6) (w 0xf407d80b6806b 0x104c26a81590bda 0x126405883788073 0x11615b82890516)) (q (w 0xb1c11b80d5064d 0x17dc29982e905e2 0xf42cf801f0be6 0x15e0d981d4807b) (w 0x161400080c30b0d 0x19e0d9849480bb 0x6cc26040698b0e 0xc8c035c585002e))) (q (q (w 0xce4131853c80e3 0x1ce07e856309ca 0x17403cc0010051 0x1fe233867480bb) (w 0x17dc040c33909b5 0x21e039858c8107 0x792045c55105b1 0x236276817101ea)) (q (w 0x161411784e500ad 0x1a42c24057829a 0x12fc32840698002 0x26e46a857c8133) (w 0xc7a055c63b0b31 0x161407e84e513da 0x422057c0010b0e 0x2ba058c61509d6)))) (q (q (q (w 0x2c430540b580f2 0x541c880e10c22 0x14fc2b1841d0a6a 0x1ac2c2859301fa) (w 0x5605a800100e2 0x165422280df0b25 0x161400b806b002a 0x1d6c18140b180e2)) (q (w 0x3c408c8482816b 0xfb428c836b097a 0x163c2c985950366 0x2d605a8592816f) (w 0x5422280b7002d 0x2c4038806b0b0a 0x16b406f85ae802b 0x59c11440b180c2))) (q (q (w 0xc6c171862903ce 0x542c280b10002 0x2bc2228071002e 0x19c2c240b180d6) (w 0x1622033c0170162 0x2c60d28591014e 0x15fc07483490201 0x152c02382b30b12)) (q (w 0x1d4c17186290a32 0x5c2cc80010b26 0x158c2aa853f09ca 0x1654038806701fa) (w 0x6cc28c8592808f 0x2de18d8379066a 0x161405b82e30139 0x19c00b8047002a)))))))) (q (q (q (q (q (q (q (w 0x5a00ac59500e2 0x1c42c28015016a 0x12a40a782c8802b 0xff2023c4130992) (w 0x77c1fb40678196 0x7dc32640b58216 0x1ac05a827101fa 0xccc07a8015015e)) (q (w 0x2be00b8585029a 0x15442e683d90c79 0x42f485b30a66 0x26c00a8071029a) (w 0x1364030831f02ce 0x158c27280af002e 0x143420984ab01fa 0x15c04dc585084e))) (q (q (w 0x1ac0fb4057802e 0x19040398636815f 0x6cc18f80af008e 0x1c407e84e500ae) (w 0x11e00b809b0b0a 0x1ce00a85510af9 0x1cc2c982770095 0x5c023805700c2)) (q (w 0x3f42b180150b0a 0x109c28684130956 0x9c0d2404780e2 0x12e03c8046804f) (w 0x164201cc1e30071 0x6cc18181e3004e 0x164c00b85850096 0x1632013c04700e2)))) (q (q (q (w 0xadc13881f70162 0x1442025c5930ea6 0x139402580f513da 0x1c4035858501fa) (w 0x540238027002e 0x16444aa80a68097 0x16340c285930636 0x1c420e8277013a)) (q (w 0x11c3a98017034a 0x9c035804b03ee 0x1ad401e404b802a 0x7c0ac82e50076) (w 0x1344042803f0aa2 0x42fd826f0c06 0x104c26a8015029a 0x11c0d284270a1a))) (q (q (w 0x7e00b804b004e 0xd632a81b30069 0xd42eb81b30071 0x13242c881a5010a) (w 0x1c400b801f0826 0x164a00fc04b008e 0x18a42c2803583de 0x1c400a800104ee)) (q (w 0x7e013804b003e 0x12ac2b180b30b25 0x7dc07e84270a1a 0x16140d9816d011a) (w 0x16640388413002e 0x16140d98034804f 0x1c400b8027006b 0x139418f8016804f))))) (q (q (q (q (w 0x95201cc58501fa 0x10f414f82010a2a 0x59c4fb89a510ea 0x5401380710072) (w 0x4014805d003e 0x256c07a83028053 0x14d42c2896707d6 0x4ec1bf8593083a)) (q (w 0x1c400a814d0052 0xa600b8027003e 0x26cc40383cb0ac1 0x1c401380290786) (w 0x110200ac015003e 0x9c43a282ef062a 0x9e00a8582803f 0x802014c1670065))) (q (q (w 0xe60f6885d053a 0x170a00cc0190bf1 0xee323863301ba 0x1d4a01ec6e3087d) (w 0x344002403f80d2 0x11e01387530042 0xdba025c0010cf9 0x7f419d806d00be)) (q (w 0x1aec25781b106c6 0x15e07e84e5084e 0x12b40bb80f70495 0xc7c35c8137003a) (w 0xf5420180010366 0x84011401d8c8e 0x104c26480ea8047 0x403f405d81fe)))) (q (q (q (w 0x197a02fc0470256 0x119c02387bd0062 0x1a60b3853080c3 0x119c030801900ee) (w 0x9c02f80470256 0x17c364803a80bf 0x18400c858b08a6 0xee0138467008e)) (q (w 0x1b240d6850d0305 0x18f430a82930366 0x1842c580190076 0x9c000845308ce) (w 0x1b8a00cc323008e 0x9c023803b88a6 0x17c00c843e80bf 0x2f402e405f83ee))) (q (q (w 0x17c017804680bb 0x1904070860a805f 0x104a02fc0010bf2 0x180c30a8a17027e) (w 0x1d4c000805f005e 0x1b242dd40198032 0x430482930aba 0x1ad2017c04708a6)) (q (w 0x62439c405f85ca 0x5fc298848b0012 0x17c1b984908013 0x17e00c80010be2) (w 0x1824387855d0b75 0x169c06e859a80c3 0x1ac179810480d7 0x134314805f00c2)))))) (q (q (q (q (q (w 0x3bc2c580050012 0x114c01f8467050e 0x11c01380190002 0x38c2f8405f8646) (w 0x18620984c90002 0x17fc03089f503d5 0x262030c0010be2 0x18400b814900ba)) (q (w 0x176013805f0ea6 0x1860f480f5056d 0x183a035c0010be2 0x18a4035806103de) (w 0x17414383c30bb2 0x11c3a9800100be 0x12b200cc5990032 0x176000862901aa))) (q (q (w 0x17b402d81671091 0x174017859501fe 0x234419181a50ea6 0x642c182fb0c52) (w 0x136a017c001002a 0xbec017863d102e 0x644688323034a 0x2439880a8805f)) (q (w 0xbc24580050a62 0x160c01180210ea6 0x40238019002a 0x69c1f684468013) (w 0x17f42f885ff01fe 0xc942c9402f8002 0x158c2648629005e 0x3f420984e50a7e)))) (q (q (q (w 0xbec00487530002 0x10fc1e7402f8b32 0xae43c0800509c6 0xf0c1bd87e70e12) (w 0x2401782870d6a 0x642c180210046 0x2600a8001008e 0xa1c0d485650575)) (q (w 0x43c0d182dc8033 0x8401f87530aae 0x162a017c009004e 0x4304802f0102) (w 0x254a017c32308ce 0xa041d18415028e 0x31c01c823d07f2 0x843a980010aae))) (q (q (w 0x20a01cc0090646 0xc8c01c858b08ce 0x21a023c03f004e 0xbc023800908ce) (w 0x73c2c9402f8b1e 0x5c06481170b0a 0x843a984130956 0xf2023c02f004e)) (q (w 0x1201ec02f0042 0x16ea02dc02102f6 0x83c2f8860f0a42 0x13b4255804d0c52) (w 0x1ec228801f0a3e 0x1ca422481670316 0x150c02385570b16 0x1d4c000803d03ee))))) (q (q (q (q (w 0xbc0048027007e 0x1434226401f8b1e 0x16ec2b1857b0956 0x1824141822f0b96) (w 0x5400085f10bbe 0x10fc3a984670012 0x25c02c8162805f 0x18a41428777055e)) (q (w 0x9dc3a980010072 0x9c00c802f0042 0x10fc00f803f0012 0x7c01f80090032) (w 0x50c22b81628033 0x86c09288830eae 0x7dc112805b0fb2 0x6401380210646))) (q (q (w 0x7c3a9803f050e 0x1f7c05040198012 0x54000834b0b06 0x1ee414a824d0ea6) (w 0x2400c801f050e 0xd6c474402f807e 0x2a405089a5014a 0xa1c12687b9005e)) (q (w 0x400f8019007e 0x235200cc0090ea6 0xa0c04e801f831a 0x542c180230bea) (w 0x2600080090032 0x11b42e886e30269 0xa8400cc00902de 0x1a2424140238012)))) (q (q (q (w 0x13942bf81b103fa 0x1b24017c58501fa 0xe6013801702de 0x12ac0ff403d83ee) (w 0x143407e85630826 0xc8c2c282e3084e 0x11b201cc03d0072 0x54400d81350026)) (q (w 0x12fc01c40138012 0xe600b85950b0a 0xb8c2c680a30b31 0x5c2c281b3031e) (w 0x164a01fc323007b 0x5c2c281b30156 0xc4217838a808f 0x18a4002854b025a))) (q (q (w 0xfc02382e30b26 0x542c1800111fa 0x9403e84d68063 0x542c1800902e6) (w 0xc421486df0002 0x784251403f8646 0x1614015841302ce 0xc41158017007e)) (q (w 0x5401c85830002 0x174448785b68063 0x17c4025844a807f 0x195c08b802b0002) (w 0x114c049801102ca 0x24298802502ce 0x160c018803f0456 0xae2ca8001002a))))))) (q (q (q (q (q (w 0x23c2508531019d 0x4c4037804d031a 0xc600a85830002 0x8ac00b88e303c9) (w 0x160c33581670002 0xb8c07e84e5002a 0xac018801f05b2 0x5401c85830002)) (q (w 0x6cc12483c88057 0x17ea01cc333026e 0x11e00485f31336 0x1ea025c6a708bd) (w 0x1744044834b020e 0x542c185090122 0x163a02cc02b0782 0x162c07e851306be))) (q (q (w 0x8e013802300a2 0x18a419b816f00a5 0x9c01182e30002 0x158c17c80388047) (w 0x17bc11784e50a26 0x177c2ee85e50bc2 0xe600480150002 0x6c40fe86890341)) (q (w 0x13942c980bd0afe 0x14e20984ab01fa 0x119c00b858500a2 0x190202dc0230072) (w 0x18cc00e8573140a 0x42fc860b0c36 0x3f42b184e50056 0x7600484290a6e)))) (q (q (q (w 0x742cc82ed01ad 0xe402d80130b16 0x1b2200ec0090046 0x74013802388a6) (w 0x7600b8027005e 0x5c00086290391 0x74015855100a2 0x39c2dd402f8b32)) (q (w 0xe600085f10c12 0xdca022c96b0089 0x3d40bc80450082 0x65431481e903ce) (w 0xe420984ab0002 0x158c213850d05c6 0x74017802701fa 0xbcc23040418056))) (q (q (w 0xbc020843e808b 0x1142d040418b32 0x430286090c1a 0x46c01940458012) (w 0xac29980450b0a 0x7401380130b16 0x15fa00ec02f0082 0x16142c6847d01b6)) (q (w 0x104009858b003a 0x8c00ec02f004e 0x1a40194023804e 0x7401180390b0a) (w 0xbc01380fd0ac6 0x4098401d8b32 0xbe33d80048047 0x542c1804d019d))))) (q (q (q (q (w 0x160c026802f007a 0x8c00e402f802a 0x240124023805e 0x22c4004033807a) (w 0xcc01cc02b0002 0x7600e802f0046 0x8e013816f0d91 0x1343648453019d)) (q (w 0x1b8a011c023004e 0x1092017c02702de 0x21e421785450c52 0x158c017855905ca) (w 0x2354018800101fa 0x740118027031a 0x9c0c688d50b1e 0xa8c00c402f803a))) (q (q (w 0x52a019c16f0012 0xc4019858b06d2 0x74011802706d2 0x19a019c58f005e) (w 0x60414e807b0516 0x2240158019060e 0xaa00cc01d004e 0xf6019801d0b6a)) (q (w 0x42dd833f0c11 0x45c24180468083 0x12c0b0807d075a 0x79c07a816702c6) (w 0x4314804103d2 0x162c0158023004e 0x109c28684290a5e 0xf40198019003a)))) (w 0xbc011800105b2 0xcc01d00b2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1581242),(1,1761313),(4,1695930),(6,1581239),(9,69521278376633501658013743),(10,1523767),(11,1523776),(12,12483190830),(13,981902929555505267),(14,16644522099),(15,136904298651801),(17,12483534963),(18,13825523759),(19,1523894),(20,101709188128800),(21,1966266),(22,116560246309013),(24,136904231567393),(26,128655343231023),(28,1013412181209833505),(29,1040451922929574003),(31,15503646766),(32,104580127014836861292699712),(35,108207347195509928664449062),(41,70728912658384064373710880),(43,3579078213603831316509),(49,569520125960471728564357226575),(50,1013428675495010440),(58,569518312129322200471960215577),(60,123157784936481),(74,8560329684531908362287),(78,85772108046369),(79,544998782669348889),(86,136904298733721),(98,75264524642109967228846195),(103,8486340044052197433391),(108,70730646652354481600380956),(124,9187559536327413842035),(134,569508639911113083534466506799),(136,127008022511663),(147,7018253522754801600077295279267904),(148,70730204191755526925606976),(152,123158188490785),(168,8486470661088258187311),(180,8634085152673193787484),(181,856725237611053849034976133207),(194,126039150752949568481230926),(200,136902151200949),(210,704545),(229,481941791085092943),(234,96723215973921764250345504),(236,136905372475561),(243,35738154893344),(244,35738154827808),(251,1794162),(267,119861196939379),(287,58829979639837),(325,132506252378321),(326,1080987620124246216),(343,1121528812863414441),(348,1085495068377948360),(352,74961444114485487694438425),(364,105563586494497),(369,1286190),(400,1117016417008984216),(401,1925234),(406,1558308699096408138),(415,1558308699096408093),(418,53330676285469),(421,15705333875),(434,1558304301117038671),(458,1053928081825964123),(460,6174761042),(473,53332488683552),(483,1121523313761656947),(489,1080970025790406703),(517,70730646931578211273465906),(521,432),(526,416),(531,428),(532,424),(543,128657491705971),(551,9187564043225978830963),(553,1040433780785995891),(572,8634112154473641590831),(602,56628540211247),(613,1532038),(621,63228093358167),(627,53332219789341),(630,3547457),(637,58827831918639),(643,3514711),(646,3514715),(661,1117024664621424808),(663,3481959),(674,123159933321309),(697,8634112177563386011744),(701,28724166703),(715,1121528814205984817),(730,136905372737755),(745,517963990832963606),(787,1531950),(788,105565599793213),(856,106115288629401),(955,136904298930380),(993,1507511),(1048,132504104689837),(1050,14497275987),(1081,1845914700889494800026899499376646),(1101,12618090910408166268998),(1119,106115490029721),(1183,1013429777423040668),(1187,121510666248348),(1188,123709689503900),(1202,131957033476281),(1241,136905372737756),(1255,9150404801458388541468),(1261,10469515325),(1268,100065759207481),(1273,12282282041),(1279,121510330310792),(1280,13208332681419566997542),(1306,1532018)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2527455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x186c2de80570c31 0x432017c0090be6 0xabc22e81610282 0xecc03140338056) (w 0x59c017803305ca 0x4c2c5804103ce 0x423385450c52 0x33a017c4270a1a)) (q (w 0x2400c802702a2 0x18fc2b98a00807b 0x186c27385bc808b 0x171410380d88097) (w 0x144273804480a3 0xb9402589f300fa 0x18a40f381670066 0x14bc000803d0b16))) (q (q (w 0xbc00b80090852 0x740118019004e 0x5c0298584805f 0x64013802308ce) (w 0x106020858a807b 0x11a022c3f90829 0x10bc22d83ad00a6 0x58408b80450816)) (q (w 0xc443bb807d0516 0x3d40b3803302c6 0x10431481e903ce 0x143401e80130b16) (w 0x421484270a5e 0x7400c80230056 0x102009c02f004e 0x16d4213850d013a)))) (q (q (q (w 0x4c0018031003e 0x8c015801d004e 0x442009c03b0007 0x64001802708a6) (w 0x7a41f185968033 0x104314843f018a 0x143401580090002 0x9c0098019084e)) (q (w 0x4e00e80230006 0x16d422789470571 0xf0400980311366 0xac00e80230006) (w 0x1f0a009c1f70007 0x9c00b85850052 0x164c27d85848033 0x3c0b281170646))) (q (q (w 0x160c001804d000a 0x4c400c8079002a 0x5a000c0190002 0xc19182e3006a) (w 0x6140e58590800b 0xfc20e858d0b26 0xc8c00981a50012 0xc00a80190b06)) (q (w 0x1401c8025000a 0x600480190002 0x714000400388d6 0x262348000800b) (w 0x2009c04f0001 0x28d4000401580aa 0x660e38000802f 0x200ec4cb0001))))) (q (q (q (q (w 0x254000401f9062 0x9e0c880008047 0x136a000c6270001 0x136c2c640298676) (w 0x16fc19d83648057 0xbe31586250c2e 0xa630c80290b79 0xe52002c005117d)) (q (w 0xc626d832d046a 0x1814304823f0b75 0x85400d40338c1e 0xe60098130806b) (w 0xd201dc20308f1 0x170201ac0150006 0x49c307403d868a 0xfe30586050c12))) (q (q (w 0xb9441a83990079 0xfc2a281690766 0xc00984270a1a 0xa4018803c8083) (w 0xfc020858b02d6 0x4c00484270a1a 0xac01740298006 0xae213850d02d2)) (q (w 0xa4010c0210039 0xec00d40298072 0x3400080350012 0x7400180150052) (w 0x1514004802a8053 0x8400180130052 0xae4ed81e68053 0x18f2017c58713d2)))) (q (q (q (w 0xd62f185a7013e 0xbe00982d9005d 0xcc01581670f85 0xb6401780130006) (w 0x27fa017c0090026 0x6fc4e740398016 0xb201dc02b03aa 0x124021815d0626)) (q (w 0x24fc01c801c805b 0xc009831b06f2 0xea01cc029005e 0x16f201dc41309da) (w 0x6942c6833f0062 0x15ec286803b0063 0xce00180130066 0x15ec015850d0061))) (q (q (w 0x6c016812902ce 0x94008800b001e 0xbc00480390066 0x5400980290002) (w 0xcfc2d3401b8006 0x162c17280750afe 0x252400680f9051a 0x1ea012c4270a1a)) (q (w 0x8a015c1d9003e 0x941e383d312ca 0x4c4a48001051a 0x6c0148003001a) (w 0x8e00d80270056 0x174c44d88730b45 0xde417285830582 0xd419684db066a)))))) (q (q (w 0x162c21385070a1a 0xc8410082a9001a 0x8c00980291292 0xc00d801d000e) (w 0xe001801d042e 0x3d425a83a70b21 0x6400f81f30a56 0xdc02181930d62)) (q (w 0x3c03283130b06 0x7405680110016 0xc00280090696 0xa4000801b001a) (w 0x5c01080150026 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h8 h55 h59 h61 h72 h75 h79 h80 h95 h123 h125 h126 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have u62 := (R (R (R Z3917 u8 8) u72 72) u126 126)
  have u77 := (R (R (R (R u79 (R Z773 u75 75) 79) u80 80) u95 95) u111 111)
  have u71 := (R (R (R (R u79 (R Z775 u75 75) 79) u80 80) u95 95) u111 111)
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have u7 := (R u71 Z300 71)
  have u13 := (R u77 Z618 77)
  have good : Claims4 f s2527455 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2805 u114 114) u126 126),Z4062⟩,⟨Z926,Z2040,(R u63 Z3246 63),Z926⟩,⟨Z1197,Z2252,Z3716,Z1197⟩,⟨Z1424,Z2499,(R (R Z3900 u8 8) u72 72),Z1424⟩⟩,⟨⟨(R u79 (R u71 Z344 71) 79),(R u98 Z1826 98),(R (R Z2935 u59 59) u61 61),Z4110⟩,⟨(R u18 Z981 18),Z2103,Z3328,(R u18 Z981 18)⟩,⟨Z1251,Z2273,Z3765,Z1251⟩,⟨(R Z1469 u61 61),Z2636,Z3925,(R Z1469 u61 61)⟩⟩,⟨⟨Z607,(R (R Z1903 u69 69) u97 97),(R (R Z3016 u114 114) u126 126),Z4136⟩,⟨(R Z1044 u17 17),(R u98 Z2161 98),Z3538,(R Z1044 u17 17)⟩,⟨(R u82 Z1323 82),(R u62 Z2341 62),Z3827,(R u82 Z1323 82)⟩,⟨(R u62 Z1519 62),Z2678,Z3951,(R u62 Z1519 62)⟩⟩,⟨⟨(R Z695 u13 13),(R Z1979 u55 55),(R u127 (R u125 Z3161 125) 127),(R Z695 u13 13)⟩,⟨(R u82 Z1119 82),(R (R (R Z2221 u75 75) u111 111) u123 123),Z3596,(R u82 Z1119 82)⟩,⟨(R (R (R Z1390 u75 75) u95 95) u123 123),(R u63 Z2390 63),Z3866,(R (R (R Z1390 u75 75) u95 95) u123 123)⟩,⟨Z1618,(R (R Z2726 u55 55) u61 61),Z4038,Z1618⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1764,(R Z2881 u55 55),Z4069⟩,⟨Z948,Z2051,(R u63 (R u62 Z3267 62) 63),Z948⟩,⟨Z1213,Z2256,Z3733,Z1213⟩,⟨Z1428,Z2525,(R (R Z3906 u8 8) u72 72),Z1428⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1837 98),(R u125 Z2957 125),Z4118⟩,⟨(R u82 Z1000 82),Z2117,Z3337,(R u82 Z1000 82)⟩,⟨Z1273,(R (R Z2299 u13 13) u61 61),Z3784,Z1273⟩,⟨(R u125 Z1482 125),(R (R Z2645 u119 119) u123 123),Z3931,(R u125 Z1482 125)⟩⟩,⟨⟨(R (R Z616 u75 75) u80 80),(R u34 Z1918 34),(R Z3092 u59 59),Z4153⟩,⟨Z1076,Z2177,Z3543,Z1076⟩,⟨(R u82 Z1331 82),(R u62 Z2349 62),Z3833,(R u82 Z1331 82)⟩,⟨Z1529,Z2690,Z3957,Z1529⟩⟩,⟨⟨Z789,(R u71 Z1988 71),(R u127 (R u125 Z3165 125) 127),Z789⟩,⟨(R Z1151 u55 55),Z2226,Z3616,(R Z1151 u55 55)⟩,⟨Z1398,Z2435,Z3876,Z1398⟩,⟨Z1630,(R Z2749 u119 119),Z4045,Z1630⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z1780,(R (R Z2906 u119 119) u128 128),Z4075⟩,⟨Z961,Z2065,(R u63 Z3271 63),Z961⟩,⟨Z1226,Z2261,Z3756,Z1226⟩,⟨Z1433,Z2594,(R (R Z3912 u8 8) u72 72),Z1433⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z1852,(R u62 Z2966 62),Z4122⟩,⟨(R u82 Z1010 82),(R u34 Z2132 34),Z3471,(R u82 Z1010 82)⟩,⟨(R Z1286 u81 81),(R u125 Z2310 125),Z3800,(R Z1286 u81 81)⟩,⟨Z1503,Z2653,Z3937,Z1503⟩⟩,⟨⟨(R u79 (R u77 Z648 77) 79),(R u98 Z1937 98),Z3111,Z4158⟩,⟨(R u18 Z1088 18),(R Z2193 u59 59),Z3575,(R u18 Z1088 18)⟩,⟨Z1344,Z2368,Z3849,Z1344⟩,⟨(R u63 Z1557 63),(R Z2697 u114 114),Z4019,(R u63 Z1557 63)⟩⟩,⟨⟨(R (R Z798 u8 8) u15 15),Z2011,(R u62 Z3196 62),(R (R Z798 u8 8) u15 15)⟩,⟨(R u71 Z1161 71),Z2231,Z3632,(R u71 Z1161 71)⟩,⟨Z1404,Z2459,Z3881,Z1404⟩,⟨(R (R (R Z1655 u80 80) u95 95) u128 128),(R u62 Z2762 62),Z4050,(R (R (R Z1655 u80 80) u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z1795 u97 97),Z2912,Z4104⟩,⟨(R Z967 u81 81),(R Z2086 u33 33),Z3317,(R Z967 u81 81)⟩,⟨Z1236,Z2267,Z3761,Z1236⟩,⟨Z1440,(R (R Z2619 u55 55) u59 59),(R (R Z3916 u8 8) u72 72),Z1440⟩⟩,⟨⟨Z522,Z1868,(R u62 Z2978 62),Z4129⟩,⟨Z1032,(R u98 Z2154 98),Z3495,Z1032⟩,⟨(R u18 Z1303 18),(R u62 Z2332 62),Z3813,(R u18 Z1303 18)⟩,⟨(R u62 Z1510 62),Z2664,Z3945,(R u62 Z1510 62)⟩⟩,⟨⟨(R u79 (R u77 Z660 77) 79),(R u98 Z1948 98),(R (R Z3118 u123 123) u128 128),Z4163⟩,⟨(R u82 Z1109 82),(R (R Z2217 u111 111) u123 123),Z3591,(R u82 Z1109 82)⟩,⟨(R Z1366 u59 59),(R Z2379 u126 126),Z3860,(R Z1366 u59 59)⟩,⟨(R u63 Z1568 63),Z2710,Z4031,(R u63 Z1568 63)⟩⟩,⟨⟨(R u82 Z910 82),Z2019,(R u62 (R Z3200 u61 61) 62),(R u82 Z910 82)⟩,⟨Z1186,Z2240,Z3680,Z1186⟩,⟨Z1413,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3885,Z1413⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2782,Z4056,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1746,Z2859,Z4063⟩,⟨Z934,Z2042,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z934⟩,⟨Z1200,Z2253,Z3719,Z1200⟩,⟨Z1425,(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R Z3901 u8 8) u72 72),Z1425⟩⟩,⟨⟨(R u79 (R u71 Z346 71) 79),(R u98 Z1827 98),(R (R Z2938 u59 59) u61 61),Z4112⟩,⟨(R u18 Z985 18),Z2106,Z3331,(R u18 Z985 18)⟩,⟨(R Z1260 u17 17),Z2275,Z3771,(R Z1260 u17 17)⟩,⟨(R (R Z1470 u13 13) u61 61),(R (R Z2641 u119 119) u123 123),Z3928,(R (R Z1470 u13 13) u61 61)⟩⟩,⟨⟨(R (R Z612 u75 75) u80 80),(R u34 Z1906 34),(R (R Z3017 u114 114) u126 126),Z4137⟩,⟨Z1053,Z2170,Z3539,Z1053⟩,⟨(R u82 Z1325 82),(R u62 Z2343 62),Z3828,(R u82 Z1325 82)⟩,⟨(R u62 Z1520 62),Z2679,Z3952,(R u62 Z1520 62)⟩⟩,⟨⟨(R u77 Z703 77),(R (R Z1982 u7 7) u55 55),(R u127 (R u125 Z3162 125) 127),(R u77 Z703 77)⟩,⟨(R u82 Z1120 82),(R (R (R Z2222 u75 75) u111 111) u123 123),Z3613,(R u82 Z1120 82)⟩,⟨(R (R (R Z1392 u75 75) u95 95) u123 123),(R u63 Z2394 63),Z3873,(R (R (R Z1392 u75 75) u95 95) u123 123)⟩,⟨Z1623,(R u125 Z2731 125),Z4040,Z1623⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1769 u33 33),(R Z2883 u55 55),Z4070⟩,⟨Z950,Z2054,(R u63 (R u62 Z3268 62) 63),Z950⟩,⟨Z1215,Z2257,Z3735,Z1215⟩,⟨Z1429,(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z3907 u8 8) u72 72),Z1429⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),(R u98 Z1838 98),Z2958,Z4119⟩,⟨(R u82 Z1007 82),(R u34 Z2122 34),Z3339,(R u82 Z1007 82)⟩,⟨Z1274,(R (R Z2300 u13 13) u61 61),Z3786,Z1274⟩,⟨(R u125 (R u77 Z1492 77) 125),(R (R Z2646 u119 119) u123 123),Z3934,(R u125 (R u77 Z1492 77) 125)⟩⟩,⟨⟨(R Z617 u80 80),(R u34 Z1922 34),(R Z3093 u59 59),Z4154⟩,⟨(R u18 Z1081 18),Z2179,Z3559,(R u18 Z1081 18)⟩,⟨(R u82 Z1332 82),Z2356,Z3835,(R u82 Z1332 82)⟩,⟨Z1538,Z2691,Z3958,Z1538⟩⟩,⟨⟨Z790,(R u71 Z1991 71),(R u127 (R u125 Z3166 125) 127),Z790⟩,⟨(R (R Z1153 u7 7) u55 55),Z2227,Z3618,(R (R Z1153 u7 7) u55 55)⟩,⟨Z1400,Z2450,Z3878,Z1400⟩,⟨Z1631,Z2753,Z4046,Z1631⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1789,(R (R Z2907 u119 119) u128 128),Z4076⟩,⟨Z963,Z2076,(R u63 Z3272 63),Z963⟩,⟨(R Z1229 u72 72),Z2262,Z3758,(R Z1229 u72 72)⟩,⟨Z1437,Z2597,(R (R Z3913 u8 8) u72 72),Z1437⟩⟩,⟨⟨(R u65 Z452 65),Z1854,(R u62 Z2971 62),Z4124⟩,⟨(R u82 Z1011 82),(R u34 Z2134 34),Z3488,(R u82 Z1011 82)⟩,⟨(R u18 Z1293 18),(R u125 (R u77 Z2321 77) 125),Z3801,(R u18 Z1293 18)⟩,⟨(R u62 Z1504 62),Z2654,Z3938,(R u62 Z1504 62)⟩⟩,⟨⟨(R u77 Z650 77),(R u98 Z1942 98),Z3112,Z4159⟩,⟨(R u18 Z1094 18),(R Z2195 u59 59),Z3578,(R u18 Z1094 18)⟩,⟨Z1349,Z2370,Z3854,Z1349⟩,⟨(R u63 Z1560 63),(R Z2699 u114 114),Z4028,(R u63 Z1560 63)⟩⟩,⟨⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2014,(R u62 Z3197 62),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2233,Z3639,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1407,Z2460,Z3882,Z1407⟩,⟨(R (R (R Z1656 u80 80) u95 95) u128 128),(R u62 Z2767 62),Z4053,(R (R (R Z1656 u80 80) u95 95) u128 128)⟩⟩⟩,⟨⟨⟨Z293,(R Z1796 u97 97),Z2922,Z4105⟩,⟨Z970,Z2093,Z3324,Z970⟩,⟨Z1242,Z2268,Z3762,Z1242⟩,⟨Z1444,(R (R Z2620 u55 55) u59 59),Z3918,Z1444⟩⟩,⟨⟨Z528,Z1880,(R Z2989 u50 50),Z4130⟩,⟨Z1037,(R u98 Z2157 98),Z3496,Z1037⟩,⟨(R u82 Z1316 82),Z2333,Z3816,(R u82 Z1316 82)⟩,⟨(R u62 Z1513 62),Z2665,Z3946,(R u62 Z1513 62)⟩⟩,⟨⟨(R u77 (R Z669 u69 69) 77),(R u98 Z1950 98),(R (R Z3119 u123 123) u128 128),Z4165⟩,⟨(R u82 Z1113 82),(R (R Z2218 u75 75) u111 111),Z3593,(R u82 Z1113 82)⟩,⟨(R Z1367 u59 59),(R Z2380 u126 126),Z3861,(R Z1367 u59 59)⟩,⟨(R u63 Z1571 63),(R (R Z2721 u55 55) u61 61),Z4032,(R u63 Z1571 63)⟩⟩,⟨⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2025,(R u62 (R Z3201 u61 61) 62),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1187,Z2242,Z3683,Z1187⟩,⟨Z1414,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3886,Z1414⟩,⟨(R u98 Z1735 98),Z2783,Z4059,(R u98 Z1735 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),Z1751,Z2872,Z4067⟩,⟨Z935,Z2043,(R u63 (R u62 Z3265 62) 63),Z935⟩,⟨Z1210,Z2254,Z3721,Z1210⟩,⟨Z1426,(R (R (R Z2512 u17 17) u33 33) u50 50),(R (R Z3902 u8 8) u72 72),Z1426⟩⟩,⟨⟨(R (R u71 (R Z349 u69 69) 71) u72 72),(R u98 Z1828 98),(R u125 Z2943 125),Z4114⟩,⟨(R u82 Z997 82),(R Z2112 u97 97),Z3333,(R u82 Z997 82)⟩,⟨Z1264,Z2281,Z3773,Z1264⟩,⟨(R (R Z1471 u13 13) u61 61),(R (R Z2642 u119 119) u123 123),Z3929,(R (R Z1471 u13 13) u61 61)⟩⟩,⟨⟨(R (R Z613 u75 75) u80 80),(R u34 Z1910 34),Z3071,Z4138⟩,⟨(R (R Z1070 u69 69) u81 81),Z2171,Z3540,(R (R Z1070 u69 69) u81 81)⟩,⟨(R u82 Z1328 82),(R u62 Z2345 62),Z3829,(R u82 Z1328 82)⟩,⟨Z1527,Z2680,Z3955,Z1527⟩⟩,⟨⟨(R u77 Z704 77),(R (R Z1983 u7 7) u55 55),(R u127 (R u125 Z3163 125) 127),(R u77 Z704 77)⟩,⟨Z1129,Z2223,Z3614,Z1129⟩,⟨(R (R (R Z1393 u75 75) u95 95) u123 123),(R u63 Z2396 63),Z3874,(R (R (R Z1393 u75 75) u95 95) u123 123)⟩,⟨Z1628,(R u125 Z2735 125),Z4041,Z1628⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1777,(R Z2884 u55 55),Z4073⟩,⟨Z952,(R Z2060 u72 72),(R u63 Z3269 63),Z952⟩,⟨Z1217,Z2258,Z3739,Z1217⟩,⟨Z1430,(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z3908 u8 8) u72 72),Z1430⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1839 98),(R Z2962 u123 123),Z4120⟩,⟨(R u82 Z1008 82),(R u34 Z2128 34),Z3341,(R u82 Z1008 82)⟩,⟨Z1277,(R (R Z2302 u13 13) u61 61),Z3787,Z1277⟩,⟨(R u125 (R u77 Z1493 77) 125),Z2647,Z3935,(R u125 (R u77 Z1493 77) 125)⟩⟩,⟨⟨(R u79 (R u77 Z645 77) 79),(R u98 Z1932 98),(R Z3094 u59 59),Z4155⟩,⟨(R u18 Z1083 18),Z2183,Z3572,(R u18 Z1083 18)⟩,⟨Z1341,Z2357,Z3837,Z1341⟩,⟨Z1540,(R Z2695 u114 114),Z3959,Z1540⟩⟩,⟨⟨Z793,(R u71 Z1997 71),(R (R u125 Z3175 125) u126 126),Z793⟩,⟨(R (R Z1154 u7 7) u55 55),Z2229,Z3619,(R (R Z1154 u7 7) u55 55)⟩,⟨Z1401,Z2456,Z3879,Z1401⟩,⟨Z1643,(R u62 Z2755 62),Z4047,Z1643⟩⟩⟩,⟨⟨⟨Z175,Z1792,(R (R Z2909 u119 119) u128 128),Z4077⟩,⟨(R Z964 u81 81),Z2077,(R u63 Z3273 63),(R Z964 u81 81)⟩,⟨(R Z1231 u72 72),Z2265,Z3759,(R Z1231 u72 72)⟩,⟨Z1438,(R (R Z2615 u55 55) u59 59),(R (R Z3914 u8 8) u72 72),Z1438⟩⟩,⟨⟨(R Z509 u66 66),Z1866,(R u62 Z2972 62),Z4127⟩,⟨Z1023,(R u98 Z2145 98),Z3491,Z1023⟩,⟨(R u18 Z1299 18),Z2329,Z3803,(R u18 Z1299 18)⟩,⟨(R u62 Z1507 62),Z2655,Z3943,(R u62 Z1507 62)⟩⟩,⟨⟨(R u79 (R u77 Z656 77) 79),(R u98 Z1943 98),Z3113,Z4160⟩,⟨(R u82 Z1103 82),(R Z2196 u59 59),Z3579,(R u82 Z1103 82)⟩,⟨(R Z1363 u59 59),(R Z2376 u126 126),Z3858,(R Z1363 u59 59)⟩,⟨(R u63 Z1562 63),Z2700,Z4029,(R u63 Z1562 63)⟩⟩,⟨⟨(R u82 Z906 82),Z2016,(R u62 (R Z3198 u61 61) 62),(R u82 Z906 82)⟩,⟨Z1182,Z2235,Z3641,Z1182⟩,⟨Z1410,Z2472,Z3883,Z1410⟩,⟨(R (R (R Z1657 u80 80) u95 95) u128 128),(R u62 Z2768 62),Z4054,(R (R (R Z1657 u80 80) u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),Z1799,(R (R Z2933 u59 59) u61 61),Z4108⟩,⟨(R u18 Z971 18),Z2094,Z3325,(R u18 Z971 18)⟩,⟨Z1247,Z2269,Z3763,Z1247⟩,⟨Z1446,Z2623,Z3923,Z1446⟩⟩,⟨⟨Z532,Z1881,Z2994,Z4131⟩,⟨Z1038,(R u98 Z2158 98),Z3517,Z1038⟩,⟨(R u82 Z1319 82),(R u62 Z2337 62),Z3823,(R u82 Z1319 82)⟩,⟨(R u62 Z1515 62),Z2666,Z3949,(R u62 Z1515 62)⟩⟩,⟨⟨Z671,Z1955,(R (R Z3120 u123 123) u128 128),Z671⟩,⟨(R u82 Z1114 82),(R (R (R Z2219 u75 75) u111 111) u123 123),Z3594,(R u82 Z1114 82)⟩,⟨(R (R Z1388 u75 75) u95 95),(R u63 Z2385 63),Z3862,(R (R Z1388 u75 75) u95 95)⟩,⟨Z1606,(R (R Z2722 u55 55) u61 61),Z4034,Z1606⟩⟩,⟨⟨Z917,Z2028,(R u63 Z3235 63),Z917⟩,⟨Z1189,Z2243,Z3686,Z1189⟩,⟨Z1421,(R (R (R Z2486 u80 80) u111 111) u128 128),(R (R Z3895 u8 8) u72 72),Z1421⟩,⟨(R u98 Z1736 98),Z2795,Z4060,(R u98 Z1736 98)⟩⟩⟩⟩,⟨⟨⟨⟨Z88,Z1763,(R Z2880 u55 55),Z4068⟩,⟨Z937,Z2045,(R u63 (R u62 Z3266 62) 63),Z937⟩,⟨Z1212,Z2255,Z3722,Z1212⟩,⟨Z1427,(R (R (R Z2513 u17 17) u33 33) u50 50),(R (R Z3903 u8 8) u72 72),Z1427⟩⟩,⟨⟨(R u1 Z420 1),(R u98 Z1836 98),(R u125 Z2945 125),Z4115⟩,⟨(R u82 Z998 82),(R Z2115 u97 97),Z3335,(R u82 Z998 82)⟩,⟨Z1265,(R Z2297 u61 61),Z3774,Z1265⟩,⟨(R (R Z1473 u13 13) u61 61),(R Z2644 u123 123),Z3930,(R (R Z1473 u13 13) u61 61)⟩⟩,⟨⟨(R (R Z614 u75 75) u80 80),(R u34 Z1917 34),Z3086,Z4139⟩,⟨(R (R Z1074 u69 69) u81 81),Z2174,Z3542,(R (R Z1074 u69 69) u81 81)⟩,⟨(R u82 Z1329 82),(R u62 Z2348 62),Z3830,(R u82 Z1329 82)⟩,⟨Z1528,Z2682,Z3956,Z1528⟩⟩,⟨⟨(R Z723 u80 80),(R (R Z1984 u7 7) u55 55),(R u127 (R u125 Z3164 125) 127),(R Z723 u80 80)⟩,⟨Z1140,Z2224,Z3615,Z1140⟩,⟨Z1394,(R u63 Z2399 63),Z3875,Z1394⟩,⟨Z1629,(R u125 Z2744 125),Z4044,Z1629⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z1778,Z2898,Z4074⟩,⟨Z960,Z2064,(R u63 Z3270 63),Z960⟩,⟨Z1223,Z2259,Z3741,Z1223⟩,⟨Z1432,(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z3909 u8 8) u72 72),Z1432⟩⟩,⟨⟨(R u77 (R u65 Z449 65) 77),(R u98 Z1840 98),Z2965,Z4121⟩,⟨(R u82 Z1009 82),(R u34 Z2131 34),Z3456,(R u82 Z1009 82)⟩,⟨(R Z1282 u81 81),(R u77 Z2309 77),Z3789,(R Z1282 u81 81)⟩,⟨Z1500,Z2652,Z3936,Z1500⟩⟩,⟨⟨(R u79 (R u77 Z647 77) 79),(R u98 Z1936 98),(R Z3096 u59 59),Z4156⟩,⟨(R u18 Z1087 18),(R Z2191 u59 59),Z3574,(R u18 Z1087 18)⟩,⟨Z1343,Z2359,Z3847,Z1343⟩,⟨(R Z1551 u126 126),(R Z2696 u114 114),Z4018,(R Z1551 u126 126)⟩⟩,⟨⟨Z796,(R (R Z2005 u111 111) u119 119),(R u62 Z3194 62),Z796⟩,⟨(R (R Z1155 u7 7) u55 55),Z2230,Z3620,(R (R Z1155 u7 7) u55 55)⟩,⟨Z1403,Z2458,Z3880,Z1403⟩,⟨(R (R Z1654 u95 95) u128 128),(R u62 Z2761 62),Z4048,(R (R Z1654 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),(R Z1794 u97 97),(R (R Z2910 u119 119) u128 128),Z4103⟩,⟨(R Z966 u81 81),Z2080,(R u63 Z3274 63),(R Z966 u81 81)⟩,⟨Z1235,Z2266,Z3760,Z1235⟩,⟨Z1439,(R (R Z2616 u55 55) u59 59),(R (R Z3915 u8 8) u72 72),Z1439⟩⟩,⟨⟨(R Z510 u66 66),Z1867,(R u62 Z2977 62),Z4128⟩,⟨Z1025,(R u98 Z2148 98),Z3493,Z1025⟩,⟨(R u18 Z1302 18),Z2331,Z3806,(R u18 Z1302 18)⟩,⟨(R u62 Z1509 62),Z2656,Z3944,(R u62 Z1509 62)⟩⟩,⟨⟨(R u79 (R u77 Z657 77) 79),(R u98 Z1944 98),Z3117,Z4162⟩,⟨(R u82 Z1107 82),Z2198,Z3589,(R u82 Z1107 82)⟩,⟨(R Z1364 u59 59),(R Z2378 u126 126),Z3859,(R Z1364 u59 59)⟩,⟨(R u63 Z1566 63),Z2706,Z4030,(R u63 Z1566 63)⟩⟩,⟨⟨(R u82 Z907 82),Z2017,(R u62 (R Z3199 u61 61) 62),(R u82 Z907 82)⟩,⟨Z1184,Z2239,Z3649,Z1184⟩,⟨Z1412,(R (R Z2482 u111 111) u128 128),Z3884,Z1412⟩,⟨(R u34 Z1719 34),(R Z2776 u50 50),Z4055,(R u34 Z1719 34)⟩⟩⟩,⟨⟨⟨(R u79 (R u71 Z343 71) 79),(R u34 Z1810 34),(R (R Z2934 u59 59) u61 61),Z4109⟩,⟨(R u18 Z972 18),Z2102,Z3327,(R u18 Z972 18)⟩,⟨Z1248,Z2271,Z3764,Z1248⟩,⟨Z1447,Z2630,Z3924,Z1447⟩⟩,⟨⟨Z565,(R (R Z1900 u69 69) u97 97),Z2995,Z4135⟩,⟨Z1043,(R u98 Z2160 98),Z3536,Z1043⟩,⟨(R u82 Z1322 82),(R u62 Z2339 62),Z3826,(R u82 Z1322 82)⟩,⟨(R u62 Z1516 62),(R Z2670 u50 50),Z3950,(R u62 Z1516 62)⟩⟩,⟨⟨(R Z694 u13 13),Z1958,(R (R Z3122 u123 123) u128 128),(R Z694 u13 13)⟩,⟨(R u82 Z1115 82),(R (R Z2220 u75 75) u123 123),Z3595,(R u82 Z1115 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 Z2388 63),Z3863,(R (R Z1389 u95 95) u123 123)⟩,⟨Z1617,(R (R Z2724 u55 55) u61 61),Z4035,Z1617⟩⟩,⟨⟨Z922,Z2039,(R u63 Z3236 63),Z922⟩,⟨Z1191,Z2250,Z3697,Z1191⟩,⟨Z1423,Z2488,(R (R Z3896 u8 8) u72 72),Z1423⟩,⟨(R u98 Z1739 98),(R (R Z2804 u114 114) u126 126),Z4061,(R u98 Z1739 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

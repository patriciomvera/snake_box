import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2577123 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 132503030849681) (lf 977398781112287384) (lf 102264782405656)) (node (lf 927837190347636870) (lf 101717107875993) (lf 827491) (lf 15369355310)) (node (lf 102265051635850) (lf 1630279) (lf 576522881959002160) (lf 16241942642)) (node (lf 1876141) (lf 132506252353743) (lf 1056887) (lf 16912449656))) (node (node (lf 11208351879) (lf 102816619602099) (lf 68725718605853) (lf 95667980976156)) (node (lf 14161240211) (lf 12953542829) (lf 15504007367) (lf 126456051843126)) (node (lf 51679194202126) (lf 14564335817) (lf 139104664576213) (lf 14362034262)) (node (lf 12416524455) (lf 1728595) (lf 3162371) (lf 12416524455))) (node (node (lf 1812062219) (lf 1515701) (lf 6510338139) (lf 11678277678)) (node (lf 118207768879251) (lf 1135012671697354924) (lf 15906726115) (lf 131953878499386)) (node (lf 35736342732817) (lf 1679437) (lf 66528440393785) (lf 16912449626)) (node (lf 129205167038635) (lf 9003002018649834406036) (lf 3318163) (lf 129205167038635))) (node (node (lf 112710479126669) (lf 101167352135846) (lf 4722803383716452892704) (lf 16107462768)) (node (lf 7969714099905612644488) (lf 811075) (lf 8855504637150434525356) (lf 138551351017536)) (node (lf 864779649611399312) (lf 423381800648753166) (lf 8255332411) (lf 1876088)) (node (lf 26391433527334) (lf 118211594469526) (lf 13087408144) (lf 26391433527334)))) (node (node (node (lf 1597575) (lf 106114751733905) (lf 67626072694811) (lf 113259898847256)) (node (lf 7674566190327676371080) (lf 864792845361676440) (lf 1908965) (lf 133052584837166)) (node (lf 10537361557) (lf 127008023060679) (lf 1990771) (lf 16913031292)) (node (lf 56628540203047) (lf 123709085556881) (lf 974943) (lf 56628540203047))) (node (node (lf 13356032135) (lf 102816619585683) (lf 139103322218709) (lf 13087506460)) (node (lf 99516339658901) (lf 16980074677) (lf 1044962122311188646) (lf 12214796342)) (node (lf 2214830105) (lf 14564270217) (lf 8121147507) (lf 128657222615126)) (node (lf 11879653513) (lf 133605092909203) (lf 3178785) (lf 11879653513))) (node (node (lf 13624254603) (lf 2007221) (lf 6376087639) (lf 12886237248)) (node (lf 118209782145171) (lf 70373106712624) (lf 1062978719843958954) (lf 12885450816)) (node (lf 53330676293657) (lf 14832738507) (lf 66528305946681) (lf 131956428636256)) (node (lf 129205167022219) (lf 4353854988144777773078) (lf 3309933) (lf 129205167022219))) (node (node (lf 3154255887) (lf 100617260679318) (lf 123709622460577) (lf 1335416)) (node (lf 7969822190145161560200) (lf 1859779) (lf 1974503) (lf 14362894422)) (node (lf 811043) (lf 936862535504150670) (lf 2072701) (lf 133056342933606)) (node (lf 792729753094504590) (lf 66526426882073) (lf 123154966773776) (lf 792729753094504590)))) (node (node (node (lf 1335443) (lf 7084346957107568115856) (lf 4501428942933745877018) (lf 15369175064)) (node (lf 7674638256168252833928) (lf 67074169126954) (lf 65427989127267) (lf 105565330604086)) (node (lf 10537312397) (lf 127008023044231) (lf 133605898215603) (lf 13825253454)) (node (lf 127004935774343) (lf 132505178546321) (lf 8658067553) (lf 127004935774343))) (node (node (lf 92919001391241) (lf 6863008549520194945170) (lf 139103322218653) (lf 123155772080156)) (node (lf 1237015) (lf 12953493661) (lf 1080992019110461640) (lf 13087752250)) (node (lf 2214797329) (lf 50033081294923) (lf 7986896999) (lf 138552827412566)) (node (lf 8560118009301034123400) (lf 14564368595) (lf 3350935) (lf 8560118009301034123400))) (node (node (lf 13624369291) (lf 531455546046693414) (lf 778327) (lf 13825761358)) (node (lf 1253401) (lf 12953526449) (lf 110016824868412175078228012) (lf 12885639232)) (node (lf 123705863938201) (lf 15906611405) (lf 4464643554372395663416) (lf 15435874405)) (node (lf 7315267629) (lf 119311441748119) (lf 3219847) (lf 7315267629))) (node (node (lf 5301723143) (lf 66524279136281) (lf 123709555343520) (lf 105564793733166)) (node (lf 50031738724379) (lf 1745091) (lf 1925327) (lf 1876163)) (node (lf 1859747) (lf 53331750412305) (lf 576529479968391260) (lf 133056611369066)) (node (lf 62125695688721) (lf 103972048106303450790821912) (lf 131951059927056) (lf 62125695688721)))) (node (node (node (lf 9597689991) (lf 32439284441139) (lf 53332555817045) (lf 133051108442136)) (node (lf 10403111059) (lf 12550824107) (lf 531481937547378726) (lf 117659958689846)) (node (lf 1812127759) (lf 1646665) (lf 133605831098546) (lf 131955220676686)) (node (lf 6715398561535624495238) (lf 8855378520966094717072) (lf 8658034753) (lf 6715398561535624495238))) (node (node (lf 900803498022609030) (lf 12416622771) (lf 1008927826794610844) (lf 131951865233436)) (node (lf 5838675991) (lf 16980123805) (lf 549498535348551754) (lf 123157785346106)) (node (lf 6509830161) (lf 129206509461643) (lf 7986798647) (lf 15704342618)) (node (lf 32438747488267) (lf 14832836821) (lf 3293509) (lf 32438747488267))) (node (node (lf 95117487743115) (lf 101717107957927) (lf 53332555735073) (lf 15435874339)) (node (lf 119307280490633) (lf 1597507) (lf 139104396091597) (lf 128655746220096)) (node (lf 106113677861009) (lf 44535523139655) (lf 8389615707) (lf 16108003440)) (node (lf 1417357) (lf 972895731106496662) (lf 95667175669776) (lf 1417357))) (node (node (lf 96216999387271) (lf 106115288719541) (lf 106994141370980030466244642) (lf 117659421818926)) (node (lf 102814874558611) (lf 1745101) (lf 1695919) (lf 15705071722)) (node (lf 1417385) (lf 123709085573325) (lf 16980549853) (lf 16107110512)) (node (lf 106114751783081) (lf 123709622509721) (lf 85772107743256) (lf 106114751783081))))) (node (node (node (node (lf 1138823) (lf 106114751766673) (lf 1008925627771322520) (lf 105563317338136)) (node (lf 114909770817679) (lf 106115288703129) (lf 893029) (lf 126455514972206)) (node (lf 102264984453258) (lf 56630687948871) (lf 576522881958805552) (lf 983107)) (node (lf 1876149) (lf 123709085573265) (lf 1056863) (lf 1876149))) (node (node (lf 13355835527) (lf 100617462112403) (lf 68725987057749) (lf 100066027552796)) (node (lf 14161436819) (lf 12953542813) (lf 15504007335) (lf 128655075131446)) (node (lf 51679194169358) (lf 15638077641) (lf 139104664576181) (lf 123159664394326)) (node (lf 11342766217) (lf 63228026216531) (lf 3187075) (lf 11342766217))) (node (node (lf 9597722763) (lf 12416622741) (lf 6510338135) (lf 12215148598)) (node (lf 100615582834823) (lf 1135009372759752860) (lf 15906726091) (lf 133053390143546)) (node (lf 53328528777233) (lf 6241787981) (lf 66528440295513) (lf 15369764960)) (node (lf 129204227498123) (lf 1761367) (lf 3162467) (lf 129204227498123))) (node (node (lf 918828892453707914) (lf 101167352135830) (lf 123709890961617) (lf 16241279011)) (node (lf 7969822190145161576596) (lf 1630403) (lf 9298226494919463764140) (lf 13825065027)) (node (lf 1008894837687255184) (lf 14027448523) (lf 8255266907) (lf 16913309820)) (node (lf 26391433527310) (lf 1777753) (lf 113259361976336) (lf 26391433527310)))) (node (node (node (lf 1204363) (lf 132504104607913) (lf 67626072629275) (lf 117657945423896)) (node (lf 7674638247921714299016) (lf 1531963) (lf 1941733) (lf 11677925422)) (node (lf 10537361549) (lf 118210990497927) (lf 134706483716307) (lf 117661569302606)) (node (lf 100617059377319) (lf 132505178579089) (lf 70376932425822) (lf 100617059377319))) (node (node (lf 7305658333200028598407) (lf 133603213631667) (lf 123709890928797) (lf 113260167282716)) (node (lf 117108525703317) (lf 12550774941) (lf 1908841) (lf 138550679928886)) (node (lf 2214830097) (lf 15638012041) (lf 8121147495) (lf 131955757547606)) (node (lf 15637815465) (lf 963886882651390098) (lf 3178789) (lf 15637815465))) (node (node (lf 10403045515) (lf 1499191) (lf 6376087631) (lf 1335363)) (node (lf 118209782145159) (lf 70373106712608) (lf 1941613) (lf 13087801408)) (node (lf 87046201075363972785569808) (lf 14832771277) (lf 4722911483303528562776) (lf 133055940280416)) (node (lf 6862972516324592599178) (lf 4353854988144777674774) (lf 3309941) (lf 6862972516324592599178))) (node (node (lf 5301739535) (lf 1515577) (lf 123709823844560) (lf 16912769148)) (node (lf 1269787) (lf 11953940565911115726914) (lf 1974479) (lf 737347)) (node (lf 1368227) (lf 1712209) (lf 68727732019293) (lf 15436021862)) (node (lf 1450033) (lf 66526963769429) (lf 15369109520) (lf 1450033)))) (node (node (node (lf 1597587) (lf 8855301943827497320616) (lf 4501428942933745811482) (lf 126454038577176)) (node (lf 3422773267) (lf 67074169126938) (lf 65427989127239) (lf 12214362166)) (node (lf 121506572181645) (lf 8486430125394151096454) (lf 134156727894226) (lf 15369617486)) (node (lf 100617059360903) (lf 132506252353681) (lf 8658067521) (lf 100617059360903))) (node (node (lf 110511187435657) (lf 8929061900174174208146) (lf 139103053717661) (lf 15369207836)) (node (lf 1677910035) (lf 16980123829) (lf 1049465172316979368) (lf 113262180548666)) (node (lf 4362346521) (lf 58829979639883) (lf 7986896983) (lf 15033172058)) (node (lf 1400875) (lf 14832804051) (lf 3178821) (lf 1400875))) (node (node (lf 13624500363) (lf 531455546046693398) (lf 778319) (lf 14362632278)) (node (lf 84122774184073) (lf 12953526433) (lf 139104396091627) (lf 123158187999296)) (node (lf 106113677893777) (lf 14832738445) (lf 4722911483302723125304) (lf 15436914790)) (node (lf 1417387) (lf 119311441649815) (lf 83572547584016) (lf 1417387))) (node (node (lf 5301985295) (lf 35737953542169) (lf 1013430876934635680) (lf 11677491246)) (node (lf 6107127827) (lf 1679561) (lf 1925295) (lf 15435874371)) (node (lf 10773348927599370633250) (lf 62127843434513) (lf 576529479968325724) (lf 15704457322)) (node (lf 62126769446929) (lf 123709622509781) (lf 133050571571216) (lf 62126769446929)))) (node (node (node (lf 11208302727) (lf 32439284424723) (lf 53332555817037) (lf 10201530392)) (node (lf 12013723795) (lf 12550758555) (lf 531481937547149350) (lf 12214550582)) (node (lf 17593931055118) (lf 14027399367) (lf 2007157) (lf 133054732320846)) (node (lf 8486285992611741450374) (lf 8855446076609906966672) (lf 8657969249) (lf 8486285992611741450374))) (node (node (lf 900812294115631238) (lf 1482931) (lf 1135030266232471708) (lf 133051376877596)) (node (lf 47832447000599) (lf 16980025501) (lf 549498535348551722) (lf 15369453626)) (node (lf 6510092321) (lf 1053955576194228418) (lf 7986667575) (lf 16107044954)) (node (lf 58827831894059) (lf 16443449557) (lf 3342661) (lf 58827831894059))) (node (node (lf 112709673787531) (lf 101717107957911) (lf 4722803383716721393744) (lf 15436374118)) (node (lf 119309428007061) (lf 581699) (lf 139104127393965) (lf 131954281152576)) (node (lf 123705863905425) (lf 423382350740144198) (lf 8389615675) (lf 16241279077)) (node (lf 1941677) (lf 118761685926038) (lf 100065222246416) (lf 1941677))) (node (node (lf 113809185431687) (lf 101717107974297) (lf 133606435250403) (lf 11677679662)) (node (lf 102814874558603) (lf 1876173) (lf 1080992568866095278) (lf 16107044931)) (node (lf 1482921) (lf 114912858316945) (lf 16980484317) (lf 138554572243056)) (node (lf 97318524493969) (lf 119311441666201) (lf 10939990040) (lf 97318524493969))))) (node (node (node (node (lf 1204359) (lf 132504104607917) (lf 67626206978131) (lf 10201096216)) (node (lf 114908697043081) (lf 106115288604825) (lf 958565) (lf 128654538260526)) (node (lf 1286173) (lf 98531217821732469624815622) (lf 576522881690370096) (lf 1597560)) (node (lf 1026919682631073954) (lf 132505178595473) (lf 1007735) (lf 1026919682631073954))) (node (node (lf 11208417415) (lf 133602945179827) (lf 68725987057741) (lf 102265050841116)) (node (lf 7748434236364146507923) (lf 16980123835) (lf 127008828350631) (lf 131953610063926)) (node (lf 51678791516174) (lf 14027399305) (lf 1103514964915290292) (lf 15369683030)) (node (lf 15637749927) (lf 133605092925651) (lf 3293443) (lf 15637749927))) (node (node (lf 10403029131) (lf 16443187381) (lf 6510338127) (lf 12482723875)) (node (lf 118207768879239) (lf 1135012671294636188) (lf 15906726059) (lf 12483231802)) (node (lf 53330676293661) (lf 7315628109) (lf 66528440295481) (lf 126458870415456)) (node (lf 102816082649227) (lf 65426781003799) (lf 3309923) (lf 102816082649227))) (node (node (lf 1171471) (lf 828762948696850582) (lf 123709890961569) (lf 16241680498)) (node (lf 7969822186296669536392) (lf 1663171) (lf 9298240007367613317292) (lf 13826023502)) (node (lf 1008911880453062808) (lf 14027448519) (lf 8255266875) (lf 128658296356966)) (node (lf 26391433494542) (lf 66526963769431) (lf 117657408552976) (lf 26391433494542)))) (node (node (node (lf 1335435) (lf 132503030800529) (lf 4501428942933745877066) (lf 10201284632)) (node (lf 7674638256168252850316) (lf 67623924949019) (lf 2007269) (lf 138550143057966)) (node (lf 14832345243) (lf 127008023109831) (lf 134706483716275) (lf 13825163342)) (node (lf 100616656707719) (lf 132506252353737) (lf 8658067577) (lf 100616656707719))) (node (node (lf 84122371432583) (lf 133602945163411) (lf 139103322218701) (lf 117658213859356)) (node (lf 954862087250813074) (lf 16980074669) (lf 66528037642343) (lf 105565599039546)) (node (lf 4362346525) (lf 8560262142083443769480) (lf 8121147479) (lf 133055269191766)) (node (lf 12416524425) (lf 1089987672217763986) (lf 3309861) (lf 12416524425))) (node (node (lf 11476787339) (lf 65424767508519) (lf 778331) (lf 1597603)) (node (lf 819738705199775878) (lf 70373106647072) (lf 68727060930667) (lf 113262583201856)) (node (lf 88521223381137) (lf 15906513101) (lf 4722911483303528562744) (lf 15033368672)) (node (lf 8633913991695816810658) (lf 4353854987594686316566) (lf 3252619) (lf 8633913991695816810658))) (node (node (lf 43433863553039) (lf 35737953558553) (lf 123709823844512) (lf 100067235512366)) (node (lf 3959660571) (lf 1646787) (lf 1974447) (lf 1597530)) (node (lf 1400995) (lf 53331750412361) (lf 4722929499901061333084) (lf 138553901154406)) (node (lf 35737416622097) (lf 66526963769417) (lf 126453501706256) (lf 35737416622097)))) (node (node (node (lf 873787397950750854) (lf 8855234388183685070992) (lf 4501428942383386017818) (lf 128653061865496)) (node (lf 10134659219) (lf 67074169061402) (lf 65427989127207) (lf 13087719478)) (node (lf 14832345237) (lf 8486466154191170060422) (lf 134156727894194) (lf 126457662455886)) (node (lf 127005875364007) (lf 8855446076609906966728) (lf 8658034801) (lf 127005875364007))) (node (node (lf 110512261177481) (lf 3825639475) (lf 139103053652125) (lf 126454307012636)) (node (lf 1677910023) (lf 12953428125) (lf 1080992018976014504) (lf 117660227125306)) (node (lf 6509830169) (lf 113813212455051) (lf 7986896951) (lf 1876058)) (node (lf 32438747504683) (lf 16443416787) (lf 3195205) (lf 32438747504683))) (node (node (lf 7453250302387237781643) (lf 531455546046595094) (lf 1843297) (lf 1335386)) (node (lf 119307817394327) (lf 12953460897) (lf 139104127639757) (lf 15369502784)) (node (lf 123705863938193) (lf 8707854109071898132620) (lf 8389615731) (lf 15705350250)) (node (lf 1450157) (lf 118211661586583) (lf 85771570872336) (lf 1450157))) (node (node (lf 96216999387275) (lf 35737953443865) (lf 1859683) (lf 13087653934)) (node (lf 6107127819) (lf 1745097) (lf 1892559) (lf 15436636262)) (node (lf 1384611) (lf 62128917192777) (lf 139104664527069) (lf 138554169589866)) (node (lf 106114751783085) (lf 119311441764505) (lf 9664659472) (lf 106114751783085)))) (node (node (node (lf 13355786375) (lf 63225878470707) (lf 68725987057755) (lf 138548666662936)) (node (lf 14161207443) (lf 102816283967642) (lf 531481387455791142) (lf 123157516910646)) (node (lf 423355958903881742) (lf 14564270279) (lf 68727597867123) (lf 13825409102)) (node (lf 1384489) (lf 8855446076609906933904) (lf 8657969217) (lf 1384489))) (node (node (lf 900812294652502150) (lf 12148170901) (lf 1135030266232406172) (lf 10469965852)) (node (lf 5838921751) (lf 16979959965) (lf 549498535348355114) (lf 126456320278586)) (node (lf 35736342732825) (lf 1053954476615417994) (lf 66528440393833) (lf 16241279066)) (node (lf 102816082665643) (lf 16443482325) (lf 3211591) (lf 102816082665643))) (node (node (lf 112710479093899) (lf 101717107859607) (lf 4722803383716721393696) (lf 15704809578)) (node (lf 119309428007049) (lf 614467) (lf 9298240007368016167116) (lf 133053792796736)) (node (lf 123708011454617) (lf 423382350740144142) (lf 8255332459) (lf 16242221170)) (node (lf 15906218125) (lf 972895731106496662) (lf 102264245534736) (lf 15906218125))) (node (node (lf 927837190414786698) (lf 106115288719529) (lf 8634112179769926238370) (lf 123156980039726)) (node (lf 85772310036618) (lf 1876181) (lf 1974385) (lf 16107724912)) (node (lf 1876137) (lf 123709085573321) (lf 139104597410012) (lf 16241328242)) (node (lf 106114751783057) (lf 123709622493337) (lf 95667712540696) (lf 106114751783057))))) (node (node (node (node (lf 1335431) (lf 132503030833297) (lf 67626206978075) (lf 13087473688)) (node (lf 6493974569610265067656) (lf 864792845495992488) (lf 1876195) (lf 131953073193006)) (node (lf 10805813403) (lf 118211393167559) (lf 1085497268139327664) (lf 16912449603)) (node (lf 1368103) (lf 132506252353741) (lf 1007711) (lf 1368103))) (node (node (lf 13355901063) (lf 133603213615283) (lf 68725987057693) (lf 105563585773596)) (node (lf 86321931657363) (lf 12550840477) (lf 15503777959) (lf 133053121708086)) (node (lf 1318945) (lf 15638143177) (lf 1135041811574325428) (lf 126458199326806)) (node (lf 12416589993) (lf 118211795902611) (lf 3326211) (lf 12416589993))) (node (node (lf 11476770955) (lf 1482901) (lf 794719) (lf 12483584058)) (node (lf 118209782161559) (lf 1581121) (lf 15772442795) (lf 138550948364346)) (node (lf 53328528744465) (lf 14027432139) (lf 66528440164409) (lf 128657893703776)) (node (lf 129205167055019) (lf 4353854988144777773126) (lf 3244397) (lf 129205167055019))) (node (node (lf 25839664226311) (lf 101167352037526) (lf 123709890896033) (lf 983075)) (node (lf 7969822190145161576584) (lf 1728707) (lf 1974507) (lf 14362001475)) (node (lf 417827) (lf 13893165199) (lf 8255135803) (lf 131956831289446)) (node (lf 25841342136334) (lf 53332287348761) (lf 9664413712) (lf 25841342136334)))) (node (node (node (lf 1597579) (lf 132504104607889) (lf 3468402267056396386330) (lf 123155503644696)) (node (lf 7674638256168252850312) (lf 67623924883483) (lf 1892455) (lf 102266795671606)) (node (lf 14832378013) (lf 118211393151111) (lf 134706483585203) (lf 123159127523406)) (node (lf 127005875314855) (lf 123709085524113) (lf 8658067569) (lf 127005875314855))) (node (node (lf 110511187370119) (lf 133603213598867) (lf 123709890863261) (lf 10469720092)) (node (lf 954862087519248530) (lf 16980074653) (lf 132506789159081) (lf 12482797626)) (node (lf 6509830173) (lf 1663051) (lf 8121147447) (lf 14362280022)) (node (lf 15637881001) (lf 7852466261) (lf 3309875) (lf 15637881001))) (node (node (lf 13624270987) (lf 65424767508503) (lf 6376054863) (lf 13825064995)) (node (lf 963853893275631750) (lf 576496490189815840) (lf 62129722712109) (lf 117660629778496)) (node (lf 106113677893785) (lf 14027432077) (lf 4722911483303528431672) (lf 138553498501216)) (node (lf 8633859947400709554314) (lf 119311441748167) (lf 3187075) (lf 8633859947400709554314))) (node (node (lf 3154239495) (lf 66524816023607) (lf 123709823778976) (lf 102266258800686)) (node (lf 6107144219) (lf 1679555) (lf 1925351) (lf 15033983072)) (node (lf 1466531) (lf 62128917192783) (lf 576529479968391276) (lf 131957099724906)) (node (lf 62126769446959) (lf 66526963769369) (lf 128652524994576) (lf 62126769446959)))) (node (node (node (lf 4764852231) (lf 1466419) (lf 1810525) (lf 131951596797976)) (node (lf 12013707411) (lf 549471593488007194) (lf 531481937547378758) (lf 113261912113206)) (node (lf 8117288054694580748428) (lf 8486466157489704943750) (lf 134156727763122) (lf 128656685744206)) (node (lf 127005875298439) (lf 8265082710607389065360) (lf 8658034785) (lf 127005875298439))) (node (node (lf 110512261243017) (lf 7852204085) (lf 1135030266232471756) (lf 128653330300956)) (node (lf 3691192343) (lf 16980123821) (lf 1925227) (lf 12482986042)) (node (lf 4362346513) (lf 129206375243915) (lf 7986798679) (lf 15435874394)) (node (lf 58827026571307) (lf 14295916693) (lf 3227973) (lf 58827026571307))) (node (node (lf 86321394720907) (lf 531454995955236886) (lf 53332555800657) (lf 15033720928)) (node (lf 119307280507017) (lf 106115221553312) (lf 139104127639725) (lf 126456722931776)) (node (lf 123708011454621) (lf 1695823) (lf 8389615723) (lf 16107044965)) (node (lf 15906250925) (lf 118761685926086) (lf 10939924496) (lf 15906250925))) (node (node (lf 113809185431691) (lf 66524816023577) (lf 63229100089443) (lf 113261375242286)) (node (lf 6107389979) (lf 1876169) (lf 1892527) (lf 15704342595)) (node (lf 1482915) (lf 62128917192721) (lf 16980549869) (lf 133057014022256)) (node (lf 97318524526737) (lf 123709622509769) (lf 138548129792016) (lf 97318524526737)))) (node (node (node (lf 10134610055) (lf 92487031319405306755432466) (lf 53332555816989) (lf 10940022812)) (node (lf 12013756563) (lf 12953542837) (lf 15638257891) (lf 15369420854)) (node (lf 51679194202134) (lf 13490512009) (lf 112434528969722038816768052) (lf 138552290541646)) (node (lf 11879653543) (lf 8855446076609772716176) (lf 8657838145) (lf 11879653543))) (node (node (lf 1138699) (lf 16443154611) (lf 1135028616360984732) (lf 138548935098396)) (node (lf 100615582834835) (lf 864793395117523100) (lf 549497984988561450) (lf 128655343566906)) (node (lf 53328528777241) (lf 1053955576127045770) (lf 66528440393817) (lf 983130)) (node (lf 102815948431499) (lf 14832803989) (lf 3211609) (lf 102815948431499))) (node (node (lf 95118293082253) (lf 100617327796375) (lf 4722803383716721328160) (lf 16107044899)) (node (lf 6789122479188201341064) (lf 680003) (lf 9298240007368016167084) (lf 12885884992)) (node (lf 123708011454609) (lf 423382350740111374) (lf 8255332443) (lf 983141)) (node (lf 1433647) (lf 118761685827734) (lf 105562780467216) (lf 1433647))) (node (node (lf 927837190414786694) (lf 106115288719513) (lf 8929278099347788546210) (lf 11677769774)) (node (lf 102265051635858) (lf 1026937276964864194) (lf 576522881959002192) (lf 16241279043)) (node (lf 1482925) (lf 114912858284177) (lf 1056891) (lf 138554706460786)) (node (lf 132504104607919) (lf 123709622395033) (lf 100065759117336) (lf 132504104607919))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e0e2f481f10cf9 0x19c2241c48309a1 0x177a3c2c1f103e6 0x1e163c285d903de) (w 0x1e1e1b7844506b5 0x125a3c4c32105fd 0x1e1428244978a56 0x1e3603481e28f17)) (q (w 0x12723c7c1ed059d 0xfbc309449d8312 0x1e4e07b811e8f23 0x1cfc36284410276) (w 0x1d241f786168f2b 0x1e443a247978ef2 0x7cc16747918ed6 0x1e6e19084028f33))) (q (q (w 0x152a3cec3fb05fd 0xb3a3cfc4ad0a56 0x7cc28247a184ee 0x1e962b3858a8f47) (w 0x162a3d3c1a104c5 0x9bc12847a98a56 0x1eae0c3849884a3 0x1e223d6c26b04c5)) (q (w 0xdfc17f47af868e 0xd5417f47b186f6 0x16dc2e685c68f67 0xb3a268c2eb09a2) (w 0x107c31c45b783de 0x3141ef45c78e76 0x158c2b286b68b9b 0x14ac29687268f6b)))) (q (q (q (w 0x1dac29b872e8f6f 0x3dc09047b98f6e 0x1a2c29686788f77 0x14b429d86a88f7b) (w 0x1cbc29786988f7f 0x14bc35047c18f7e 0x14e43b547c38a56 0x1a923e1c7c30d52)) (q (w 0x1e2a3e2c767031e 0x1134399478b895a 0x6ec0f147c7888e 0x4ec09b85e88f93) (w 0x1f361f284608f97 0x1f3e0b7822f0029 0xf7a3e8c2450a4d 0x66a3e9c31b0642))) (q (q (w 0x154a3eac0290612 0x129c1ef47d7895a 0x4d405b81228fb3 0x1f7611c82308fb7) (w 0x16443efc13b0595 0x53c0a886d28fc3 0x1b8415186c68fc7 0x1f9e1ff84708fcb)) (q (w 0x1f9415c82af0d59 0x1fa61c084708fcb 0x1fae37486530029 0x11c23f6c20b05ad) (w 0x156436347ef871a 0x164c3a747f18d6e 0x1bb432a80148fe7 0x1adc07c80fb0cab))))) (q (q (q (q (w 0x19ac38480148feb 0x1b2c32480148fef 0x195c37780148c93 0x1ac432380148caf) (w 0x10a41be82fe8c8f 0x1fe62368471085a 0xbfc216837908dd 0x1fee3fc83ff07fa)) (q (w 0x1ff6216842905fd 0x1c823cec3f50f39 0xafa3ffc44b089e 0x95215fc1810306) (w 0x2c07f480184d6 0x13e433840ff8202 0xde417f41018d9a 0x1ffc228870a9007))) (q (q (w 0x201610b82928fff 0x201e245848d0af9 0x2026398852d0f01 0x202e38e852f0d2d) (w 0x2036367853b0d21 0x190e34a86430029 0x1b3c34c826f0e5d 0x204629d86aa901f)) (q (w 0x1d32409c19504d1 0x1b1a40ac7230a5a 0x1ac435d86b30ff6 0x20662aa8570902f) (w 0x194e39286530309 0x6122d9c5b305d5 0x1b12335c7630cd6 0x207635a881b8a5a)))) (q (q (q (w 0x9a240fc3f90f81 0x123428a48218fb2 0x9a2412c4871047 0xf82413c16b02de) (w 0x1b72414c2e305ce 0x1b7a415c6df0a52 0x1d32416c6910a5e 0x1b72417c69d0a5e)) (q (w 0x1b7a418c6cf0a66 0x1cba419c5930b1a 0xe043bd48358b32 0x167436f48378e3e) (w 0x16343a648398b2a 0x166c3a6483b8b22 0x165c36f483d8b2a 0x16643a6483f8da6))) (q (q (w 0x1aa241fc83f0b3e 0x11ba420c69d0b2e 0x45405748438692 0x19e2123c247077e) (w 0xb8c18a484588a2 0x1afc2b38738862b 0x25412347b58f6a 0x211e2298676848f)) (q (w 0x2126228844d0e41 0x1cfa425c5550b15 0x19d400a484d889a 0x209c00a484f8c82) (w 0x194400a48279052 0x8f405746518dca 0x1d142cb876a90a3 0x121c246851290a7)))))) (q (q (q (q (q (w 0x215e1d383da90ab 0x5ac0cd485987ea 0x2176076863490b7 0x165c3bc485f8d7a) (w 0x98a41ec83d0e92 0x1a2a430c0bf0452 0x1cca431c67907ca 0x2196318874f0842)) (q (w 0xa4a433c1bb0529 0x1340434869843a 0x12b427f4047808e 0x8460d3821090d7) (w 0x1cda015c30f0055 0x15b2436c69b0312 0x6bc196486f899a 0x21ce12082c290e3))) (q (q (w 0x79a43ac1eb03c5 0x173c2d048778376 0x16ae0b980010b56 0x16862d185a10001) (w 0x9522d1c4cd0ae5 0x9b412a487984e2 0x9b4137861a90f7 0x1b140dd868a90fb)) (q (w 0x19b4137867090ff 0x220e0c482549103 0x79a2a7c2710a9d 0x9bc16748858312) (w 0x22260f88504910f 0x1492445c1f103c5 0x6240f2488d8776 0x224605b8252911f)))) (q (q (q (w 0x11aa449c2490af9 0xca404848958702 0x1a1c0f685f0912f 0x226e1f485529133) (w 0x22760ef81ef1131 0x1f5a44cc7851131 0x153244fc5890b06 0x9c436f48a18a36)) (q (w 0xc1c1f982fe9147 0x1b42452c3e107b6 0xc1c1ef48a7889a 0x133428148a987ee) (w 0x1e9e3d3885a9157 0x22b6012802907c1 0xda2457c3b905fd 0xf7a458c0210052))) (q (q (w 0x161c14a48b38052 0xfcc1fb82fe916b 0x22e618783e0916f 0x22d245dc1790511) (w 0x85c14b48b58376 0x22fe03681e2917b 0x12e2460c4ad0a01 0x133427f48c388ea)) (q (w 0x200e1be8802918b 0x9a2463c1a110b5 0x17ec00a48c98f4e 0xd941eb45fb8c0e) (w 0x90416b48cb88e2 0x5ec0bf8215119b 0x13dc279847c919f 0x86410d85aa91a3))))) (q (q (q (q (w 0x15e412485268433 0xa94151843e8437 0xf6c1d9846c8b57 0x5d60ba801491a7) (w 0x9a246ac38d05fd 0xd2c23648d78456 0xbe420088d988e2 0xd8c42148db85e6)) (q (w 0x1412421c4f1067a 0x7c40f248dd895a 0x11b2470c5e511bf 0xa723d7c46f0f5e) (w 0x75416b48e38456 0x239e1b988dc91cb 0x23a6237832108d9 0x19e2475c3bb0af9))) (q (q (w 0x18b2476c677089e 0x19da477c72101e2 0x226427585e303da 0x23c621085729133) (w 0xbfa23ec48708f9 0x19f201ac17d006a 0x1b82479c677088a 0x10f247ac5910b3e)) (q (w 0x118221dc43b05f2 0x1e742e6443d86ee 0x23de1de85128b9b 0x176a47cc88104a5) (w 0x23f633688fb80d2 0x1cea47fc5670e75 0x161c08f49018ac6 0x114405c811e8b0f)))) (q (q (q (w 0x241611585189207 0x241e0af838908dd 0x162a484c5290b15 0xb2a485c4410b22) (w 0x1664165490d8b26 0x11b40aa8398921f 0x244617c82f508d6 0x162a271c35109c5)) (q (w 0xf4c1e049138b3a 0x146c2a543c187aa 0x245e1b7835c922b 0x24662ab84cd0971) (w 0x7600e831f0079 0x3dc209491b835a 0xffc1fe82fe923b 0xe1e1c388d4923f))) (q (q (w 0x158c19980ef0825 0x12fe19984be91ab 0x47a490c06b0241 0xfbc2a9492381da) (w 0x4ac2fc4925895a 0x6401e49278ba6 0xf8200cc091011a 0x10742094929861a)) (q (w 0x6b401d492b8ab2 0x24be1158514925b 0x13fa498c5590cf5 0x85c28b493386de) (w 0x17640358360926b 0x24d628d8934926f 0xd7249cc0ef023d 0xd6a49dc06b06e2))))))) (q (q (q (q (q (q (w 0x1ac091493d86d6 0x1a1c269868c927f 0xf2a269c5950b1a 0x2f408f4941817a) (w 0x25162ac868c9287 0x238a4a3c05700a9 0xfbc22e49498392 0x253620e845c9297)) (q (w 0x15b24a7c37108c1 0x109c22e4951883a 0x255604c88c892a7 0x107c34682af0c41) (w 0x25443464957883a 0x99a4a8c51b0a42 0x256e0c689598502 0x2516290894512a1))) (q (q (w 0x162a2ddc5bb05d5 0x148434689518ab6 0xb406f495d8a56 0x24144ae866e92bf) (w 0x1a1a4aec5130d16 0x258e44a89618f3e 0x1a1c4b2c4ad092d 0x23e433649678d06)) (q (w 0x25a60ae87fa91f3 0x144a4b5c4ad1265 0x25be1dd896d8982 0x15642c5497187ae) (w 0x132c4a2896c92e7 0x25d6225858a928b 0xc0c29b844b1281 0x1a0c33689418cee)))) (q (q (q (w 0x20c02a801492ef 0xe6411680ff03ba 0x1464482891109ca 0x139c262846d08d6) (w 0x14841dd82f90982 0x19d43408641077a 0x251433e897712da 0x19d418989710cf2)) (q (w 0xe62041c67b09e2 0x139c235846d02b6 0x25de17c83bd09cb 0xf8c1f485fd12da) (w 0x251433e868b0106 0x19d418989710cf2 0x48a041c67b09e2 0x17640358971817a))) (q (q (w 0x19dc236812702b6 0x258e4b1868292f3 0x1a0a041c4c30105 0x25e42fe44c392c2) (w 0xf5c01383da92c3 0x258a4b7c96f12f3 0x1a2c1de83bb0a36 0x1a0c286895c92c7)) (q (w 0x130626085188a1b 0x52422e450d8a1a 0x2114286896c92bb 0x19da286c08312de) (w 0x2502422c9670606 0x1a2a4a0c68312c6 0x25044b649638f16 0x143433689450cfa))))) (q (q (q (q (w 0x20c33d896f0cf2 0x20c4b788628a1b 0x17f427889769283 0x25b41f1868b07d2) (w 0x19f4041896f0cf2 0x1172041c50d1282 0x24f4235450d828a 0x25060d782d6927b)) (q (w 0x154a4a2c36b09fd 0xfa44b0496f84e2 0x13bc041496187c6 0x20c269868a8107) (w 0x25e418983d68107 0x25ee29b858a92ef 0x1a044bec23f0a4d 0x19d417f84d512da))) (q (q (w 0x216a041c0830d02 0x984131896d804a 0x20e04184c092ff 0x13062fe80b90795) (w 0x984131817b12d9 0x260607b841092db 0x19da499c59b1265 0x1a2c256893309e2)) (q (w 0x19f434184cb0d0e 0x260e18183c69267 0x19e2499c4e71265 0x19ea4c2c3a1078e) (w 0x14ac498898792ea 0x13c433b868d0d16 0x262626a868b09a6 0x1a0a4c5c15b0bf9)))) (q (q (q (w 0xecc23549899312 0x1a0433a82ff0762 0x251404189331312 0x134c2658687095a) (w 0x20e27386830d16 0x116a269c27d04c1 0x274131493386de 0x26362a184fe9313)) (q (w 0x20a4c7c0f70529 0x2514235408389de 0x26460758410928b 0xa5a4c9c4f112ed) (w 0x2dc08f429781ee 0x11bc0aa85d8932b 0x100a4cbc36b06e6 0x26661eb83e1018e))) (q (q (w 0x116a2dcc5b905d5 0x19ea4cdc36f0b2a 0x162a4cdc99b083a 0x14624cec559089a) (w 0x26724bec51312fa 0x1a1c345852b0b2a 0x125a4cfc67b0d06 0x245428944978606)) (q (w 0x12b4295859508ea 0x23e24d0c6870d06 0x245428b8217054a 0x2c42c585670cde) (w 0x259c18083e11332 0x13c44bb83e31342 0x165433a867d0882 0x1a1c34584ad0a56)))))) (q (q (q (q (q (w 0x23e64cf868d0d06 0x9dc48ac13d0595 0x25dc1f1854a9347 0x1ff42be851b09e2) (w 0x1a0433a808311f2 0x1a2c256852b0b2a 0x267c34686830d0e 0xc0c4d0896691f3)) (q (w 0x1a0c43184f10cee 0x152a4d0c6790d16 0x2696256852b0b2a 0x5743c549a78d16) (w 0x11b42fe836b0712 0x269c1f183e908d6 0x146c33c868b0b2a 0x268433e87fd0afa))) (q (q (w 0x267c346867b11f2 0x19d417f86830106 0x134247cc6870d02 0x255c22d44d183a2) (w 0x267e035835c92af 0x23e24d0c41d08bd 0xf8c22e48f989ce 0x24762b3891c934f)) (q (w 0x26a62b380f10825 0x218c3cf84e70d0d 0x1a0c33a84f112ee 0x23e41dd851b0d16) (w 0x264e33a89928f3f 0x17f425683e90a95 0x13c427384e50d0e 0x19f44c986790a56)))) (q (q (q (w 0x1a0c34582f90f3e 0x23e41de83bb0a36 0x139c4cd868689cb 0xfcc33e84f10cee) (w 0x15f434683e30d16 0x20c27288f90772 0x13c427388448f3f 0x19e428984750d06)) (q (w 0x1e7e272868b0f3e 0x1a1c33c84ad092d 0x13c4273867712ee 0x11d434586830cea) (w 0x125e3cf84e50a26 0x23b4272c3f312ed 0x125c278867511e6 0xc044b3449791f2))) (q (q (w 0x2116214857c8f3f 0x1a3433e88ed8a42 0x1a2c24b858d0b2e 0x11c224bc08311f2) (w 0x15f2479c46f0772 0xc341eb48f98ffa 0x266e18087869327 0x19da24bc4ef092d)) (q (w 0x13c4341852b130e 0x1a342c7867b0ab2 0x19d4041850b11f2 0x125c27386870d02) (w 0xecc49e49878d16 0x13c433b84970762 0x11ac1f18984927b 0x24f417f8349068e))))) (q (q (q (q (w 0x112c24b86750d02 0x19e418185370cf6 0x132419784f10cee 0x24f64c386830106) (w 0x98c13481a10335 0x14dc4ce867a8337 0x154a4c2c6830cf2 0xa94336888112c2)) (q (w 0x2c04e81cb0336 0x1a2c1d584ad000a 0x23e41da850f03a6 0x24f44c2868d0ffa) (w 0x1a0432086790a6e 0x1a0c24b80830cea 0x19ec22584e70d0e 0x243a0cdc4f10cee))) (q (q (w 0x3bc20841cb84ee 0x1a342ac86210896 0x10b421784170742 0x1a0433a83a505fe) (w 0x13c433b867b0336 0x130c3454641892e 0x14ac4ba44c387c6 0x23e4346868b0ab2)) (q (w 0x19d433d86830a1e 0xc041af493d8d02 0x1a0c295868a92c3 0x9b613682ce92eb) (w 0x1a3433782a512c5 0x25d42c585590ace 0x1a0c235836b0712 0x19ec22584e70d0e)))) (q (q (q (w 0x146c26184f10cee 0xbfc320893d0a2a 0x19d4340819b074a 0x19dc27384970106) (w 0x1a2a041c98709e2 0x1a1c041819b8b2a 0x1ac2ec408389ce 0x25e04b88508987)) (q (w 0x8ca23ec17108f9 0x5ac0cc423382de 0xeae17383aa8333 0x11fa292c48d0a49) (w 0xb8c18b447f82e2 0xeb617383ac862f 0x73a0e6c16d0399 0xb8c18941cf82da))) (q (q (w 0x8c60b782308627 0x149a320c48d0fa1 0xb9419e4527891a 0x138624584e0867b) (w 0xcfa19dc2e50675 0x1224258433f85ca 0x12d624484b48963 0x137a26ec48b09b9)) (q (w 0x122425944df8916 0x1f460b787dc8967 0x23423eec48d1119 0xef410d485182e2) (w 0x1f560b587d48437 0x147a182c2db0609 0x59c10f451f890a 0x5a60b48478843f)))))))) (q (q (q (q (q (q (q (w 0x216223cc4470fb5 0x11343c947db8182 0x2236163889890b3 0x24aa44cc0c312b5) (w 0x166c21e48d18882 0x1ebe17287ae887b 0x242a433c55b10cd 0x10ac488490b8ab2)) (q (w 0x229641488a49223 0x1032221c4430795 0x167c22e492b8ab2 0x256e2298920927b) (w 0x25aa4b1c4411299 0x1104208496b8b36 0x24962cb892492eb 0x24c2c53b0b15))) (q (q (w 0x169c00045a58b4a 0x5ce2d681728003 0x170a175c5b505d5 0x174417545a78b9e) (w 0x16962e085a485d7 0x22d6c5c10b71 0x5ac00a40018b62 0x5de0bb801482d7)) (q (w 0x520b8c1710029 0x5bc00a416d82da 0x16c6325801482df 0x522dac65b0029) (w 0x198400a45b98cca 0x170e30f80148b83 0x522e7c6690029 0x175c00a45d18cba)))) (q (q (q (w 0x1e0038184802b 0x612006c00d0309 0x19340c240118022 0x12041708168830b) (w 0x1206174847c82d3 0x214223fc48708fd 0x123410d45d7890e 0x5c617481708437)) (q (w 0x61216cc2d90b61 0x1bd42da41858de2 0x16d638085b88b63 0x170a2dcc6fd0b81) (w 0x1c142e745c18c52 0x173e37c85d08b87 0x94200ac5e10029 0x11444a142518a5e))) (q (q (w 0x178617288428ba3 0x247230fc445122d 0x16543c5464b889a 0x196e09c895a8c9b) (w 0x249232ec59112c5 0x16544c646618a56 0x19a63d4868a8ccb 0x20a378c5590f51)) (q (w 0x158c2c5408389de 0x210e04186850f17 0x5ba3e8c25b0fa1 0x210a428c00d000e) (w 0x1a0c33d844d0a56 0x245e226867a9087 0x1a2a492c2770595 0xccc20648439086))))) (q (q (q (q (w 0xeac05185149287 0x1404e88c892c7 0x26360e981ce930f 0x3dc14949ab853a) (w 0x85c152866f135b 0x166434686710a32 0x19d423e868b0b1a 0x26be04186850ac6)) (q (w 0x3dc4d8c3330829 0x13ac15286770cde 0x165434686710d0e 0x158c345858d0b32) (w 0x16942d749b38b06 0x26bc1d089b28b5f 0x19ec04186851086 0x66e0cd86869087))) (q (q (w 0x23da4d7c0ef0ba1 0xed428c48f78766 0x163434549b38a2a 0x94e05e8252936b) (w 0x246249bc15f126d 0x19dc34389b78666 0x1ef24dcc4f509d2 0x12841eb49bb8786)) (q (w 0x19ec4dc8684937b 0x10a447b84750d1a 0x26ee4dd858a9373 0x158c4de89bf8cf2) (w 0x26f41f989be937b 0x14b42c549bd8ac6 0xf5c180835a9383 0x19ea4e1c9c10cf2)))) (q (q (q (w 0x1a0417f8685137a 0x26f604188430cea 0x270a4e2c4f50ced 0x1a2c33b867b0666) (w 0x26e41dd846b06d6 0x144c290868d0aae 0x1a0417f8843137a 0x26e604186850cea)) (q (w 0x155c4dc8993137d 0x144c1dd85210d1a 0x1a0417f8685137a 0x26e604188430cea) (w 0x21144dec1db09c1 0x1a143de878a908b 0x26e41d2867b1387 0x20c33a868105fe))) (q (q (w 0x26e427a88469373 0x11d448c49b99086 0x271e3c282cc9233 0xd724e4c42111a9) (w 0x235434244c38986 0x273627486869397 0x1e862fe87850f41 0x267a4e7c09d0755)) (q (w 0x554237499f86e6 0x130c4e8c42f0712 0x2724310842f132e 0x265e34283330d0e) (w 0x26e24e9c04d039d 0x210c4e28083132e 0x271619989c4932f 0x213a4eac52f0b15)))))) (q (q (q (q (q (w 0x275e0068011000e 0x85c4ecc3a10a2d 0x210c274899693b7 0x277604189c2932f) (w 0xde433b83330985 0x20c342836b0712 0x267c4e644c39372 0x241c2ec84f50cee)) (q (w 0x24924e2c42d138a 0x2714338846f024e 0x17f434586851086 0x10b4261846b07f2) (w 0x27744cb868d1372 0x4a448140838106 0x265e09989028987 0x162a3d6c2170f59))) (q (q (w 0x67c13049b98aca 0x26364c688e2938b 0xf82041c0830cf5 0xc441f049cd8752) (w 0x66c48b808293bb 0x256a041c84309d2 0xccc495419b8256 0x24ae07884109087)) (q (w 0x13fa4efc55f0b15 0x277c34449e18996 0x20c34485290106 0x1e8433849e38d16) (w 0xf7a3d0c15702a2 0x242434549e58162 0x27842be49e78abe 0x27a62af890893c3)))) (q (q (q (w 0x27ae34182770fad 0x1ac4f6c0ef0241 0x27c6274897693df 0x26924c1c3a31305) (w 0x15742c549f38a3a 0x27de2aa890893eb 0x19ea4fcc5610b15 0x13342b749e393c6)) (q (w 0x476077811c93f7 0x17624fec33306b5 0x75410a49219242 0x2e4091421585ae) (w 0x2806298858a93ff 0xf6a4dec9bd0af9 0x2c408f4a038742 0x3bc2108410940b))) (q (q (w 0x261e0518986940f 0x272e34384e71395 0x14923d0c1270f41 0x5543d04a098492) (w 0x282e2af840c8f43 0x1a12506c30107c1 0x28242be4a0f9286 0x4ec15c86709413)) (q (w 0x275e34089d69423 0x250a509c1451279 0x24cc3434a158742 0x5e00b8304942f) (w 0xc16219843505fd 0x256250cc3a10819 0xee44754959831e 0x5a50dca0911d7))))) (q (q (q (q (w 0xbac1ae835b0b7a 0xf5a00bc3ed08ae 0x1e1c20683010742 0xf5c04e83ac86b7) (w 0xe84208440d87be 0x4bc508862088af 0x1a1c1b7868d08be 0x1e1e27786848b7b)) (q (w 0x19943418a11899a 0x1a2c2de858b0a56 0x98a2dec68706de 0x13a4341466584f6) (w 0x1a2c50ec58b0a56 0x16f649985bd143f 0x1a2c2de8a1d0d0d 0x5c19987868b7b))) (q (q (w 0x106c339867f0d06 0x162c29583e50832 0x144a00bc5bd0d16 0xf7a510c521074a) (w 0x148c28a4a23818e 0x1182513c225144b 0xdbc15c86710276 0x188400b8a1f0d0e)) (q (w 0x16f420e841f0d1a 0x14141a284d0802f 0xf5a1a2c4ad09fe 0x147443744d18612) (w 0x5e00b867a8b7b 0x1182437c09701c9 0xab40e74a1f86de 0x9ac1654a29853a)))) (q (q (q (w 0x149c320896c9457 0x28b6124852692db 0xc0c1e3840508b5 0x1a1c1b784ef0d06) (w 0x158c342858509ce 0x158c3c34a2f8cf6 0x28bc00b47878cf6 0xf7a431c8630cf2)) (q (w 0xc2c17f4a2f8622 0x116c20c83449463 0x220409782ca868b 0xabc15286210ce2) (w 0xf6c2fe8881818e 0xdbc1a283e307de 0xc6427386830d0e 0x19cc33f849709de))) (q (q (w 0x1a24342868d0cf6 0x159c4ab866e9467 0x1e7c1ef495786de 0x17f42e281691102) (w 0xfb41f583ef0b5a 0xbfc1a0895707c6 0x19fc340867509de 0x139c34383a50ce6)) (q (w 0x1a1434588631466 0x1a242ac868d0ac6 0x19ec2b3866f0abe 0x22041ef479f802e) (w 0x156434685670cde 0xfbc2fe83e30cf6 0x1324028829c9103 0x15f40e4850b0a1e))))))) (q (q (q (q (q (q (w 0xc2c4b5884f0996 0x13bc34183451102 0x1a1c1b7879f0632 0x19fc51983a909ce) (w 0x19bc431868b0ce6 0x1a342af86890ace 0x19ec2b186850ab2 0x4bc5024345802e)) (q (w 0xf8c31083df01de 0xe9417f845b086a 0x1a343408675092e 0x142e20b86890d0a) (w 0xbcc17a82af0871 0x1a3433d850b0f3f 0x5a44b3450b88aa 0xfac1a085ad0b8a))) (q (q (w 0xe9450b82ff07da 0x1a0433a849709de 0x1a1434586730cfe 0x1e7c2af86890ac6) (w 0x1a1c1b7850b0602 0x159c337845509ce 0x158c34285590d1a 0x218c00b867b0abe)) (q (w 0x11ba00bc345082e 0xffc2604345870e 0x15242b843eb87c6 0x125e4e3867087db) (w 0x125a260c9a30c41 0x176431086710282 0x125c260898a892f 0x284428144978ce2)))) (q (q (q (w 0xe3c32687850d06 0x125a260c08306d6 0x24c44df44978f42 0x91c074450b8d1a) (w 0xfcc236424781ce 0xc6c2064549868a 0x27dc344479f85ea 0x1fba3d0c68b0d1a)) (q (w 0x1032427c9e307ee 0x11c2431c2f50612 0x1a2c3f786870982 0x1e8404183f70d1a) (w 0x130600b867d0a16 0x2872440c0b11405 0x1a34345867b0ab2 0x255c24b868692af))) (q (q (w 0x5c33e868b0982 0x1a0c2778a0e892f 0xe84498867b0f52 0x11c420b831b07ae) (w 0xfdc346868b08da 0x19f428587a10106 0x27bc33d44c1802e 0x1e8605881228a17)) (q (w 0x57c310850b0bb1 0x125c260812702ae 0x19ea24bc0170cfa 0x1762260c68913ce) (w 0x1364504450b93de 0x213c27389c29263 0x213e00b867d0cf6 0x19324abc22b04c1))))) (q (q (q (q (w 0xe3c27786830b56 0x23a417a82f306d6 0x1a1a4b5c6870106 0x16ac338498b93d6) (w 0xffc2fe84ef1316 0x1a144b5847107c6 0x162c2b385630cde 0x19ec17a82f30d16)) (q (w 0x19f4260808311d2 0x267a4b5c84f002e 0x13bc2ec86850666 0x1a0c1fb8471071e) (w 0x1a1c4b5852b0f7a 0x20c345867b109e 0x1ef600b867d0982 0x2ba1f5c30307d5))) (q (q (w 0x25607380e9012a 0xd72427c3f7137d 0x1a14035896b8666 0xe3c277898b8bb2) (w 0x14ac341846b06d6 0x1304041868b0b16 0x213c33d80170cfa 0x130400b867d0106)) (q (w 0x56c2858620909f 0x49c00b867d02a2 0x1024481450b8f7a 0x16143de81270792) (w 0x17f405c868b07d2 0x142e427867b0a16 0x1f4c2ec80b1127d 0x142c33c846b071e)))) (q (q (q (w 0x130400b867d0106 0xfaa285c7bd024e 0xfdc33c884f0b0a 0x19f426080830a16) (w 0x1e1c34143eb802e 0x10421f5c84f07d6 0x2c449c450b9102 0x14ac341830907be)) (q (w 0x1a2c4dd86790b16 0x119409384c10106 0x19ec21886210f7a 0x125c00b867d07d6) (w 0x49c0ad89208f0f 0x17240e88482909f 0xd642d6850509fe 0x11d420789670662))) (q (q (w 0xebc28b85150742 0x8ac2a685530a36 0x19fc13b89950cda 0x49c18c85690ce6) (w 0x213c2fe8585082e 0x12b4218862101de 0x1a0c3de84e70d0e 0x20c2b1868509de)) (q (w 0x19ec3c385670cde 0x130400b867d07d6 0x24820e8c68b092e 0x3bc0e8867102be) (w 0xfac21886210cf6 0x19f424b87bd024e 0x109c22f4017802e 0xcc610782d683a3)))))) (q (q (q (q (q (w 0xf7a1f5c36f08bd 0x8e4119440f8616 0x28ba11cc26904ce 0xd2c3c444838196) (w 0x3b414a44978772 0x68412e81988983 0x6661ef84a9004a 0x260a27fc22904d1)) (q (w 0x52449e454d8a62 0x19be07b88d08b93 0x25fa33fc9630a25 0x14e42c547878456) (w 0xbfc26a8a088f13 0xbd4183840c8f7b 0x206628e8818909f 0x147a440c2f50871))) (q (q (w 0x22ba28fc5ad0b96 0x280c20845ad8692 0xea406483da8b97 0x234610589d6915f) (w 0x8c2490c0bd10b1 0x8bc14e49638476 0x259e1d883ac845f 0x24a605080991251)) (q (w 0xf22498c2f91261 0x1ee42c549838746 0xc1c1d483d69377 0x270e2108570937f) (w 0x19a23dec7fd0f79 0x13d434286830ac6 0x19ec00b867709e2 0x19f42cb868a802f)))) (q (q (q (w 0x19f6077895a8cd3 0x24c24dac9b5002d 0x19e41fb88b70106 0x19d423789370606) (w 0x1a1c2cc86710d02 0x24de00b868b0b2a 0x271e19983a31415 0x15d4283820511a1)) (q (w 0x271c344867f0a46 0x1ff41fb83270cf2 0xccc49b84170852 0x139c341868508fa) (w 0x1654338868709d2 0x1a0433a868b0b32 0x5c33489b50d1a 0x272a23ec67b0cee))) (q (q (w 0x10c4310868b0b2a 0x1a3423e846b082e 0x19a433b867b136a 0xe4c4c5447d802e) (w 0x1a2c2ca868709ce 0x19dc334847d06d6 0x1a1a23ec67b002e 0x1a2c23e859509d6)) (q (w 0xdbc2824017802e 0x9404e816a88fb 0x19a618783de8a47 0x1a8a33ac5590d35) (w 0x107c49e46778ac6 0x1a0e0d981e28d03 0x1aa2342c3f907bd 0x25841ef48d184ee))))) (q (q (q (q (w 0x168e2ab85a2926f 0xb3249ec0730241 0x3d42d2496183de 0x10ac17f40f381e6) (w 0x14c44fc40f5885e 0x4400686428b4b 0x144a321c0070d3e 0xbfc4c5c3bb0762)) (q (w 0x271e1d889ce936b 0x11ba321c69f0c85 0xa1416b49cb8706 0x167c2c549cf8412) (w 0x2340d4801c93af 0xac432149e38112 0x14cc4c149e7856a 0x27ae27786a29307))) (q (q (w 0x104a4f7c0f110cd 0xa1432149f78666 0x113409046438506 0x8ac3a54a0381de) (w 0x282e2ad85550d72 0xda2507c1bb0975 0x792508c30f00f6 0x9dc2db4a17830e)) (q (w 0x148c1ef4a1d914e 0x259c1ef4a2f87ae 0x28d604d816e9467 0x1464289823f0461) (w 0x28de18e8312847f 0x99a51cc3e107b6 0x5243064a3b832a 0x22e41d883de947b)))) (q (q (q (w 0xe142f44a3f861e 0xe160f781ed0e92 0x98a520c30905fd 0x216c0bd81a10466) (w 0x7c42ee4a438472 0x9b60f7826c948b 0xa42523c06d03c9 0x133425e42918376)) (q (w 0xf6c0118a369493 0x7bc0f14a3787c2 0x29362c182cc9497 0x11c4527c42b1005) (w 0x21e605d887894a3 0x1e8a529c1ed0599 0x25423d1c59d06e6 0x1a42f14a558b1e))) (q (q (w 0x211c00b4a5780e6 0x29661b98504908f 0x287a52dc0730245 0x14ec1e44a5d8b36) (w 0x4e42ef4a5f817a 0x3b43154a618da6 0x18e2532c6b314c7 0x18aa533c6c101da)) (q (w 0x1c824a9c71f12a6 0x2982534c69b0a76 0x1cc36647cb8f96 0x3400385b494c3) (w 0x1c3234a6b8eba 0x1952536c6bb001a 0x29b2537c00d000e 0xbf433f4a6d8022))))))))) (q (q (q (q (q (q (q (q (w 0xdcc4554a71891a 0x169e2d3816894e7 0x1c00680110c91 0x26cc3204a758daa) (w 0x13cc36c4a778a2a 0x1b5c18186ce94f3 0x29f61d983aa94f7 0x7a2017c02f01c1)) (q (w 0x1c6253fc1a70342 0x18fa540c37106ee 0x1b6a541c41d083e 0x175c28a4a858cc2) (w 0x18f41f785f8950f 0x1cfc1f7860c9513 0x2a3627b8a389517 0x28ca547c3a91471))) (q (q (w 0x26c2548c8ad0052 0x64c13449b18742 0xe9e1d382fe9527 0x2a0c31784270e81) (w 0x17ca54ac45d1507 0x120254bc5f70a3a 0x10fa54cc4e709d2 0x268254dc46d11b2)) (q (w 0x146c4ec49a186ee 0x2a761d0841493b3 0x2a7e17982f5087d 0x23a2432ca8310c9) (w 0x25e40664a83953e 0xe3c17f4aa187b6 0xdac2384aa38712 0xe72552c505024e)))) (q (q (q (w 0x23021cdc39b05e6 0xcc070439d83de 0x24ae2b3892a954f 0x141c554c4e90965) (w 0x2ab61c3846a9557 0xc4a1c8c39105fd 0x2abe1d6840d000a 0x12d2462c58f1189)) (q (w 0x98a558c1af064e 0x165c3c04ab394ee 0x1b4a41dc83b0e9e 0x18023f9c8f50fe6) (w 0x17fa47ac6c507d2 0x183a55ac6a907d2 0x1d3255bc3e507d2 0x2ade55b861b07ce))) (q (q (w 0x2ae639183ef0c15 0x7e455dc27d05ad 0x2afe0518232957b 0x2ade55b8ab90e5d) (w 0x1faa55cc3330ee9 0x26c1194ac1904e 0xea561c26704c2 0x247c3f74ac5864a)) (q (w 0x7cc2814ac785e6 0x265609489949593 0x140c22d856b0b15 0x116e1b784450b36) (w 0xa418fc31f0075 0x482281c3df01ce 0x1a5a2b5c0ed0252 0x18a565c6a506de))))) (q (q (q (q (w 0x1cc0924acd8092 0x11bc1f98802959f 0x2b4e45b847095a3 0x162a56ac0ed10cd) (w 0x3b41494ad78f82 0x2b6e039869695b3 0x11fa56ec0b10249 0xba42eb447f85d2)) (q (w 0x148e17385228baf 0x138a4e3c3d1138d 0x9fc32144e38916 0x2b7e0ac89ce8c87) (w 0xb322d6c2e50b59 0x163c4554ae18b26 0x214600888509157 0x168a40cc58d1031))) (q (q (w 0x114452f45a38b1e 0x1126224898294bf 0x2352549c0cb1525 0x113450348d58896) (w 0x272622589c8940f 0x1eea3cfc3210f3d 0x112c2a64ae3889a 0x25c622889708a9b)) (q (w 0xfaa4ebc44713ad 0x159450743eb8b36 0xe762ca839c941f 0x25f22e6c0090b99) (w 0x156c478497d90aa 0x16f62ae85bc91e3 0x2422242c4850a3d 0x166c2c5451f8b1a)))) (q (q (q (w 0x267e229899e95cb 0x27fa573c5971249 0x165c230445188a2 0x2ba62c6858a93ff) (w 0x1fa575c44108b9 0x214203ec07d0006 0x1564503407f830a 0x281e27c8a8c90a3)) (q (w 0x16f21f5c44507d5 0x111452e45bd8b2a 0x9b62ce826c94bb 0x2b9228fc5550a3d) (w 0x112c3c54445888a 0x7462c881d0951b 0x27d2572c14915cd 0x16742db49f58a62))) (q (q (w 0x1d3c097863e95cf 0x29b635d8a6c95db 0x2bbe4d985270a29 0x2bc638f83710bed) (w 0x1cc2579c23b04c5 0x746316872303a2 0x2bd6119800510b5 0x99a57bc31307bd)) (q (w 0x28428c4af9803e 0x340c2816a95f7 0x1db4256878095fb 0x2c06251851495ff) (w 0x1c3a581c19f1585 0x170a582c5e906e6 0x1d84003800d0022 0x1cb428e8730960f)))))) (q (q (q (q (q (w 0x2c2e19984bc9613 0x29da586c0c704c5 0x63c2404b0f8456 0x8ac4ab8b1195de) (w 0x2c5621788b69627 0x255a58bc3731155 0x3f258cc787033e 0x440b84b1b800a)) (q (w 0x2c762438007001a 0x5aa58fc22100fd 0x6140068b218022 0x18f4210873e9647) (w 0x2ad655a8698964b 0x168a593c4210b45 0x109c1f54b29883a 0x2cb60a2845e9657))) (q (q (w 0x8ac4ab802504c5 0x2be60108af8965f 0x2962598c0990539 0x3241314b3383e2) (w 0x99c0c78b1e966b 0x27642b84b3784c6 0xf9422e49d98822 0x11b40d482469673)) (q (w 0xb5a59dc15d05ae 0x24ba59ec28502ba 0x11343064b3f8492 0x3400885fa9683) (w 0x2d0e30880070c22 0x4400680070b9d 0x1ac5714b458eaa 0x44003816c968f)))) (q (q (q (w 0x9f458e8aee9693 0x3400386509697 0x1a5a5a6c7130022 0x18ba5a7c7150312) (w 0x4845718b5181da 0x15940dd84bc96a7 0x1c3c199873296ab 0x2d662b2829496af)) (q (w 0x2d42434c56110d1 0x1ff42364b5181ee 0x2d76199864a96b7 0x1afa5afc4ed002d) (w 0x182a5b0c5610aba 0x126a5b1c0bd016e 0x162a5b2c1890a72 0x165c4a54b678b2e))) (q (q (w 0x252e3e386b90c02 0x3400880070cad 0x50c09f85d296d3 0x50e0778624827f) (w 0x2dae30080b90d69 0x2d8c2ff80b90d31 0x1a8c4b5869696db 0x4c409a85e896df)) (q (w 0x2dce006801496e3 0x16c25b4c74316d1 0x1d4c0068011000e 0x2dde48b801696eb) (w 0x280a535c01114d5 0x1a43e44b7980d2 0x1aa40c4876a96f7 0x2dfe229836096fb))))) (q (q (q (q (w 0xd86181807306c1 0xb225c0c0bd04a9 0x4cc1654b8383de 0x2e1e03981e4970b) (w 0x1d2a5c4c12d0245 0x48a5c5c74f1096 0x1e1436d4b8d80d2 0x69c1094785913a)) (q (w 0x16742cc8778913b 0x283e2668a0e971f 0x18b421786e9123d 0x84a5c8c3f90e4a) (w 0x2e4e04680890352 0x25f25cac1330c25 0x2e5e17482e705e2 0xf6a5ccc22b0a2d))) (q (q (w 0x131c0e74b9b8136 0xc0c1af4b9d8bae 0x22ee0bf88ba973f 0x2325d0c5670825) (w 0x4820ebc1dd03ae 0x2e8e07b81dd80d2 0x168a5d2c5670529 0x1244280445988b2)) (q (w 0x109421185ba8923 0x2e9e197864a884b 0x2ea64ab826b0591 0x2eae280853d0add) (w 0x10925d6c5590e41 0x150416544258002 0x15042c285708a83 0x263e4c787208a83)))) (q (q (q (w 0x1c825d7c8490b15 0xe0c23849ad935a 0x11b42158aa29763 0x274448f8bb388e2) (w 0x1c8c2f2862d176b 0x49c09d8137025a 0x4cc30586e90e4a 0x14644d983aa976f)) (q (w 0x14644d887289773 0x13e438585d709e6 0x194a4d8c0f70ab6 0x21244d84bbb856a) (w 0x11e430549b18e42 0x26c64d886b488f3 0x8744d6c55b1359 0x2ef635a872d0d32))) (q (q (w 0x2ef25ddc2b11775 0x163c4d049b19362 0x2ef61bc891e9343 0x1e4a56cc55b15b1) (w 0x26b435a4447888e 0x1c823c9c9b1042e 0x167456b49ad8ace 0x1c8442485670d9e)) (q (w 0x26c635a84ed0e56 0xb3a56bc5990b15 0x200c2354bbf8b3a 0x11bc1fe8aa29783) (w 0x15943944bc388da 0x2f1e3ff858a978b 0x7d40fc82b30ca5 0x2f264d887930e62))))))) (q (q (q (q (q (q (w 0x1c8c3e3856716cd 0x1ad439787c10e42 0x265607689949797 0x182c15c862d0d6a) (w 0xacc15b8653167a 0x2f2c5e487930e62 0x1ffa3c9c6991362 0x1cb23c9c79309f2)) (q (w 0xadc32947ff8ac2 0x2f2603981e29363 0x13345e5c33316a9 0x2f3e03981e6979b) (w 0x272a4d8c2b31361 0x6ec4c749cb82be 0x165439584e70e52 0xf8c235498f975e))) (q (q (w 0x1f044c7872e975f 0x26b43c986790d6a 0x3dc4ec47938d6a 0x2e824c7c55b083a) (w 0x167c3ef49ad8666 0x3dc402898e8fbf 0x167c4b0498f8ab6 0xe2e1c583909743)) (q (w 0x1cb21c8c22512fd 0x132c1ce4bd18a52 0x2f563e389ba97a7 0x9825ebc0730f91) (w 0x2b8a5ecc23b0482 0x2f763858bdb80e6 0x2b0a5e3c7b9178d 0x13a45e34bdf8316)))) (q (q (q (w 0x2f8e4b0867897c3 0x1c842b384eb17c1 0x2f8639785990d6a 0x159c27b84f9178d) (w 0x2f8c39785990e42 0x1cbc2cc8be10e56 0x2f0a5e3c6b50d9e 0x2edc3674bc382b6)) (q (w 0x2eea5e3cbc7176f 0x2f863c98bc704fa 0x2f8416b82091775 0x9f44d84be1978e) (w 0x26c25f1c793178e 0x2f1c5f182d70412 0x2f8e13782ca9363 0x2f962ab85590e71))) (q (q (w 0x1df25f3c5550e79 0x87a299c52d0a66 0x107439f421f8b5e 0x221e0f688868b5f) (w 0xb125f4c86508b9 0x27625f5c29d03a6 0xb7c1e649d98ab2 0x24c10f43cd85b6)) (q (w 0x1a42f3409382ce 0x2fb61f586a4843f 0x1dc25f3c55917cd 0x1dba5f7c5570aaa) (w 0x1cc4b84bf187d6 0x1dfc2af874097e7 0x2fde2ac86d097eb 0x175210fc21f12e1))))) (q (q (q (q (w 0x87c4d7897100d2 0x178c1b785f0843f 0x2f9c5fa49af9502 0x18f449c873e9503) (w 0x2fd62ab874697cf 0x1c725fcc06f01e5 0x155c3554bfb94b6 0x14ec29b86a097fb)) (q (w 0x10741b8870c97ff 0x17fa600c45d08c2 0x180a468c87d11a2 0x5ca43ec87d1146) (w 0x2e452d417384ea 0x6140068b4884eb 0x4400680fc9147 0x157c2b1877081fb))) (q (q (w 0x94e13782529693 0x1d722dbc26f0b6d 0x158c3a34c0390aa 0x29ae3ae8a6a980b) (w 0x1182603c9710d49 0x277c3684c09935e 0x1c342b187169817 0x22fe0f688be981b)) (q (w 0x982607c55d0eed 0x1b42ef4c1182d6 0x10e44034c138d9a 0x305e2ae8754982b) (w 0x30663bd841d0e75 0x306e2fb841d0bcd 0x18e460ec0731405 0x30865018626983f)))) (q (q (q (w 0x308e31c80ef0e75 0x309603f88a30539 0x24f2613ca030c79 0x2a3431b4c299846) (w 0x18f4501873e9857 0x482617c073185b 0x30ce0398c3181da 0x2b0a61ac55b0e81)) (q (w 0x1ed42c54c37831e 0x30ee5ed87329873 0x30f6311852f0c79 0x30fe39080bd0d35) (w 0x161e22e84070b0d 0x1cf2620c1711771 0x310e5a487390aba 0x2dca58dc0031635))) (q (q (w 0x162a5b9c0070022 0x18408b4c459502 0x312605480de988f 0x30d2608c16f1821) (w 0x21fc3b94c358ace 0x9361268b8690ff 0x2c32625c5290e35 0x1c72626c27b044a)) (q (w 0x16642db4c4f97b6 0x94e29682528b6f 0x1d12628c5670e65 0x2f443974c538f52) (w 0x310c2c54bd18a66 0x1d042b1877498ab 0xefc0704be597ca 0x24043b74c578772)))))) (q (q (q (q (q (w 0x19de33b869a9203 0x31663bd85590e75 0x316e38b84cd0e31 0x317634b826f0e39) (w 0x1a62408c8110e61 0x2ffe5ff87270a72 0x170262fc41f07d5 0x318600680070022)) (q (w 0x318e15e82bb14d9 0x3400380110b71 0x319e0a2862a98cb 0x1ce2634c4190b75) (w 0x1b42635c775083a 0x2fdc3704c6d8ac6 0x31be416858a97ef 0x189a638c55f0da1))) (q (q (w 0x4bc6184c73825e 0xa5e0dd829698eb 0x107c46a4c77842e 0x14d429886a098f3) (w 0x31f6097862498f7 0x31fe53685651689 0x2d8436185650ee1 0x1dd2640c58b16c3)) (q (w 0x31e431e4c838aba 0x321e199899e990b 0x322603f80111771 0x2e8e35f8ba30bdd) (w 0x1c5c31b807318e9 0x4bc5a94c758d7e 0x162a645c62f00e6 0x322c3864c8d8f86)))) (q (q (q (w 0x110a647c6b71917 0x110e05e830307ca 0x324615b82b31639 0xa14321852f160d) (w 0x6ec2604c938506 0x1cfc297869a992b 0x32660758124992f 0x326e15b82b318fd)) (q (w 0x327636285650ee5 0x327e09781390ba9 0x328615b82b3160d 0x328e3b985630e7d) (w 0x32963b285630e6d 0x329e2ea8a030bcd 0x1452654c07f1771 0x27bc39f4cab8492))) (q (q (w 0x1b143b987810c7a 0x32be2ad86be995b 0x256a658ca03191d 0x32d62fb8cb381da) (w 0x32de2b285570d8d 0x32e636081bb0edd 0x1e0265dcbe50b15 0x22aa65ec6ab0a5e)) (q (w 0x2f442c54cbf960a 0x31c4378b0c9983 0x330e65985f490df 0x1aca198c1590661) (w 0x29143604cc580e6 0x18b4595870a948b 0x2cae063872b0e62 0x178a663ca030e6d))))) (q (q (q (q (w 0x1f22664c71903e2 0x280c35b4ccb83d6 0x30d43f84ccd8c4a 0x1dea61ac58b0fe3) (w 0x4bc4914ccf92a2 0x32c6658862499a3 0x156c3354cd396a6 0x156c3bf4cd594da)) (q (w 0x15543614cd78ac2 0x2d9a66bccd70d8e 0x336634b871d0a5e 0x17a266dcc970b15) (w 0x179a66ec6311966 0x156439b4cdf8ab2 0x337e66f85f699c3 0x18c25d6cbad0e61))) (q (q (w 0x14b438e4ce38256 0x339e52b812099cb 0x1cea477c8ef0d69 0x329c46f86391406) (w 0x325431f4ca794ae 0x1ce264ac6c70eea 0x1e943994ba39746 0x19d633a86aa99d3)) (q (w 0x1a4675c12b1405 0x185c0a486da99db 0x157c2b386c299df 0x4ec09a860299e3) (w 0x1adc2b0873c99e7 0x2f6c3004cf199e2 0x180267ac6090c1a 0x1de267bc60d0ace)))) (q (q (q (w 0x184a67cc6a50a5e 0x186267dc5ff0a72 0x1a3a67ec60d0abe 0x161a67fc69b0ace) (w 0x2e42c583e787ce 0x4458e8ca88b0f 0x29be0088a6e9953 0x340629680b90c35)) (q (w 0x340e09a812f0bf1 0x1802632c75918c9 0x30ce2fc86091866 0x1c2c682c8ef1279) (w 0x342603984509a0f 0x342e3858a1f0e55 0x343630483ef0e39 0x27da614ca5d1851))) (q (q (w 0x9d439749f78ac6 0x1cd45374d0f8c36 0x34461f786c494df 0x2a2c6868cf517b6) (w 0x17d41f785d299eb 0x117422f8d0d06e2 0x344e2f58b7286e3 0x4fc2fc81470ba9)) (q (w 0x18741f78780827f 0x32c66628cb0828f 0x48a688cd110c01 0x109c31e4d1594ae) (w 0x18ac213871e9a2f 0x117420e8af09a33 0x10f460c4af188c2 0x51a60cc45d1836)))))))) (q (q (q (q (q (q (q (w 0x319268dc371083a 0x1e0268ec203041e 0x346c5784d179a2e 0x7760ee85e495e3) (w 0xb5a68dc52d0ca5 0x34861048d1f82a6 0x348e30684510e41 0x1c7a692c3eb0e75)) (q (w 0x1e5a693c63f183a 0x117422f8d0d06de 0x4d42e94d2988aa 0x9f43f64d2b8272) (w 0x3396672870a8fdb 0x34b639f852d0e41 0x27be31689ef0e51 0x237c386806d0bcd))) (q (q (w 0x27ba697c73b0bce 0x202440e8cad0a5a 0x147c53548099a5a 0x1cac296877893df) (w 0x34ce5ec8ac29a63 0x316e38f8c5b0ae5 0x29aa69ac3eb0db5 0x32dc6574d378562)) (q (w 0x34e60348450995f 0x29ba13ac2750e19 0x34f615a8d3b8562 0x1acc69fc8590e19) (w 0x3446878ce49a83 0x343e29683c3026a 0x343c6a1c4f50f71 0x131c4c64d0f8786)))) (q (q (q (w 0x261c04c822f120a 0x63c4c6c0cf0016 0x8ac4ab8b2f04c6 0x350652d8d409a8b) (w 0x9d264dc4e71935 0x9d609a8d0f0b0e 0x343c13a84f11871 0x1e1c54c8b0e84eb)) (q (w 0x7c46b4d4789d2 0x2bbc1508b1c9a93 0x9d46a5c22b053e 0x2fbc641877e9a9b) (w 0x3112641c58b17df 0x9d41528d0f1a9a 0x32dc65787749a9b 0x1d926a7c58b195f))) (q (q (w 0x35126a8c6bd0aca 0x9f41e180d103be 0x343c62282751a9a 0x28e213ac275054a) (w 0x343e13383e10052 0x1cac1b78bbb03a1 0x14620e8c4550e16 0x29926a6c2610946)) (q (w 0x2996091811f00e6 0x354e17a83bb12ed 0xc24250898b0805 0x355612d83e107b6) (w 0x287a6a9cd530c81 0x1154385872b156e 0x35660f888aa9aaf 0x54c5f04d5b86ee))))) (q (q (q (q (w 0x5e40bd82c297c3 0x1c845ee86b49abb 0x70c0ed84c897bb 0x357e20e83ea8387) (w 0x29bc5a6866b18ca 0x77c4bf816f0386 0x80c0ec808a8387 0x358e15a81629ac3)) (q (w 0xbdc03f88e51ac2 0x6c1ef84030f36 0x32c57c82670052 0x19ac3378a6c8037) (w 0x2194694466f94de 0xcbc33782b51acb 0x894288801b0386 0x139c22a81df12fe))) (q (q (w 0xe941d48b9709de 0xcbe22a8d648387 0x359e13c82b51695 0x319458386610ea5) (w 0x359c15a8d6980fe 0x70c1358279065e 0x2f7427784e701a2 0x2a2a0e1c13504ea)) (q (w 0x3024223cd11088e 0x2c4472832f02a6 0x25fc687822500fe 0x17c1974d6783be) (w 0xe5460482030116 0x741f1840305f2 0x28dc1f083db0616 0x145c58e825b1472)))) (q (q (q (w 0x359c13c8d530a26 0x13bc5cb81c310aa 0x2f74068845509ce 0x19ba0e1c13504ea) (w 0x29bc5a68b450666 0x1545d3870c8cdf 0x334c0328073198a 0x7640e9886501fe)) (q (w 0x6c0b7866f056a 0x11540ef897f044a 0x2a320b7c3a50752 0x2c1c3a9866f8a56) (w 0x1fc5378b4d168a 0x1d045458c00946f 0xdc61b88af11836 0x3dc4ba4af182a6))) (q (q (w 0x21946588c8f174f 0x30063f8813508aa 0x9842518cab15dd 0x29b420e8ba69963) (w 0x2e9e3f88a6f0cd6 0x32c41128cd3856a 0x334a6a9c3a11802 0xe846008d5304f2)) (q (w 0x9e415a8a3699a7 0x334c240816f14ee 0x2e5c06883a11802 0x4d413a8bdd0386) (w 0xcbc57888e482df 0x3446a6822500fe 0x13a40b78855026a 0x9e403f8b4a865f)))))) (q (q (q (q (q (w 0x149c1dd83d6946f 0x355453b85170942 0x34422a832f04f2 0x5bc09a827517ba) (w 0xbd44c58976865f 0x5bc197848112fa 0x9d45ee81c3172e 0x3441b8416f826a)) (q (w 0x358c10a41c3826a 0x4d40588d40865f 0x357469083708a4f 0x82468f8d5c86e3) (w 0x5bc13e837095e3 0x21620b7c13501a2 0x31dc1314371826a 0x13c439483710162))) (q (q (w 0x2f763f887210d6a 0x1e5c3b98d5b0be9 0x115460c814707de 0x29b2600c13501a2) (w 0x2a2263bca6f06e2 0x219422e8d1119a2 0x25fc1128c77056a 0x34422a81df09ea)) (q (w 0x31de058816f026a 0x2bf615a82b115f9 0x2a2c3cb89a10be9 0x34422a814707de) (w 0x216c51f801a9343 0x98c112826709ea 0x11540ef8bdd18ee 0x6e0b7827501a2)))) (q (q (q (w 0x29da5eec4f502dd 0x6c12d8bdd0902 0x253253bc16f09e2 0x11543908731156e) (w 0x5ba5eec13501a2 0x268460c4c7789d6 0x1af429586c49343 0x334e2408ab299a3)) (q (w 0x215268fc2b517d1 0x2e9e03f8ba70742 0xf448d832907bd 0xdec4da83de9237) (w 0xdfe414836506fe 0x246c03b80590115 0xca42014059904e 0x28fc03d83df0056))) (q (q (w 0x80c1bf8059061e 0x8b412c8ba70302 0x13d42408c0119a6 0x13c453b8bdd18ee) (w 0x5bc13a80d108aa 0x177200dc01b04f2 0x47c03485e701ee 0x13ac4d040598246)) (q (w 0x9f4578816f026a 0x2c44269401b8036 0x9e45a5416f82f6 0x13c41518d6484b3) (w 0x1202413c4e708aa 0x98c46b8b0f0946 0x32c0b8491b8456 0x9f458949a18192))))) (q (q (q (q (w 0x209c4dac29f1a96 0x6e09a80d10036 0x27be33589ef160d 0x4d44f782b514c9) (w 0x14a4295876894ef 0x115468f89ee9623 0x2e9e52d87129697 0x3245d38afd14c9)) (q (w 0x2c413a813503a2 0x25fc27484f5004a 0x29da012c1df04c2 0x9e400d84eb0162) (w 0x14c43be41d1804a 0x1df42988a5495fb 0x51c1f787970f22 0x29dc27a8b4b1a22))) (q (q (w 0x1154012827903a2 0x2c400d813501a2 0x17cc29485f4804b 0x97c5ec823283a3) (w 0x9600d80250136 0x1cc4397851f0e59 0x13a42758a3894ef 0x8e413480050146)) (q (w 0x22b651988ac9697 0x13a442d80051521 0x940ef8a771696 0x18f2519c2750036) (w 0x2a46362878115b2 0x1a43608ae30e75 0x11742308c1b06ee 0xf8c15a8a949697)))) (q (q (q (w 0x28c4f78a7707b6 0x9411c82690446 0x88e09a82750036 0xbe403f83951ac1) (w 0x743ea840305fa 0x28c04083e107b6 0x7613182330016 0x1cac3938b091349)) (q (w 0x1dda040c72f156e 0x346211cc77b0a3e 0x1f5622e846106de 0x345a53bc27915e5) (w 0x1f5622e87d50472 0x2c2638d851f0e3d 0x1401488ad0101 0x77c11184ef10b6))) (q (q (w 0x9d400d802508aa 0x72040ca3301a2 0x1154133819714ee 0x9451981df1aae) (w 0x34409a82750036 0x1f541f78d168447 0x9e44f782b51a52 0x6c06881350446)) (q (w 0x70e27a81c31466 0x17d43b98d5b0ef1 0x2c442c542238f02 0x1b1c0dd87748fab) (w 0x1411d8232915b 0x77c131826710b6 0x11743ea8d169467 0x3b4433877294ef))))))) (q (q (q (q (q (q (w 0x34440a383ef1512 0x9e44f782b514ee 0x2045b081c31466 0x6c09a80d1004a) (w 0x1df42d2876a804b 0x16841b685b28103 0x197c3ab87190846 0x70e1a1877b0df6)) (q (w 0x193c37184250e3d 0x70c1b783750e22 0xd0e50f871c8387 0x48a211c17b186d) (w 0x253c3854425826a 0x290c4c38d0f0bca 0x77c52b84250162 0x2bc42118275026a))) (q (q (w 0x5ec13e8ac3031a 0x1096275801b004a 0x109409a8af11695 0x1df2212c02504fa) (w 0x10941f787911402 0x335c012827d0846 0x9600d80d108aa 0x2c45fd8b111889)) (q (w 0x100c5174425826a 0xbdc17e80030052 0x2c7c0c2865310b6 0x25fc15082670442) (w 0x117415a8d168443 0x139c5f745a18faa 0x9e42d089ee8b4b 0x34422a84250442)))) (q (q (q (w 0x942748275026a 0x88600d85a503be 0x10965888afd0ed5 0x2c7a110c4eb0441) (w 0x2ac425445a18542 0x193e584871c8b67 0x2d3232fca5b1699 0x1de2388cc65143e)) (q (w 0x193c50f82398472 0x88609a801b0442 0x10942c5464f89ea 0x13c44a7cbef0eaf) (w 0x6c32782211403 0x193e27487568443 0x14a43bc45a58b4a 0x312c38e4a338eee))) (q (q (w 0xa8c52d89529487 0x2cdc05884f512a7 0x29de13e817d02f2 0x2a263bb85310ecd) (w 0x70a558c0b112a5 0x118422e80b3016a 0x2b0401f813512a6 0x99c131818d0452)) (q (w 0x8842d2827d1562 0x6c09a8275004a 0x941108a771402 0x1692012c1350036) (w 0x2c449b41c38036 0x3434039836f14b6 0x34422a8ab70ef2 0x941f783e3026a))))) (q (q (q (q (w 0xc341ef41c38386 0x70e27a81c28443 0xc363be84251095 0x6c06881c3028e) (w 0x197a00dc02507de 0x2a6451380b1056e 0x2f1435a402589d6 0x169603988768387)) (q (w 0x197e03f80071191 0x2a645138877856e 0xae421c493789d2 0x288449b82fb100e) (w 0x77c0128c9b17aa 0x9654c84e908aa 0x1c7249bc0b114c9 0x254e36287730b4a))) (q (q (w 0x1af43b285a50e29 0x99c0c389530f52 0x9f415c89370f6a 0x13ac27484e7004a) (w 0x1c5904025854a 0x193a0c2c00d030a 0x6c01284e716c2 0x9600d82a5026a)) (q (w 0x29922d2c27d1941 0x13d4327c0b10572 0x1cac52e870a926f 0x280615b807e92a7) (w 0xf7c510840305ee 0x63c25384a312a6 0x24dc1318267044a 0x342a253c4f508aa)))) (q (q (q (w 0xae46144937826a 0x9e413e82b7169a 0x4d406884f5094e 0x129e00d802504ea) (w 0x1ea431a89390e6d 0x1ed415c8be712a7 0x4d4058864f09e2 0x1c3253bc4a70036)) (q (w 0x1c72558c6b30ace 0x25d439d4afd985e 0x1e924baca670b8e 0x1c54359870d0a56) (w 0x25d4584c46106de 0x2c8647f86c092eb 0xae457e89751612 0x4d46858d0f0742))) (q (q (w 0x129c00d802504ea 0xc74201497594ee 0x26ea584c3db07c2 0x2e9e2788b4b8f6a) (w 0x1e6c179833d1161 0xc1878a2f0806 0xbfc18383688f37 0x1dc045805b0092)) (q (w 0x58a02dc82906fe 0x67c16b805b0572 0x2b0442d817d0346 0x2e9c4148a210f36) (w 0x8b44ba84f10902 0x11540ef826304ce 0x129c00d827501a2 0x1984397405b94ee)))))) (q (q (q (q (q (w 0x21da0b1c7270e56 0xa4517840305ee 0x115413488c90006 0x35a2183c1df1052) (w 0x3441d28307056e 0x6c13e827914ee 0x129c02d826b02c6 0x100a183c275004a)) (q (w 0x197c18e84d711d6 0xc1c42a83db07c2 0x11540ef84fb02c6 0x6c012827501a2) (w 0x9e41358a77094e 0x26ea0b1c05b04fa 0x1e6c46441c38386 0x3052183c82904d2))) (q (q (w 0xae415b807f05f6 0x12040e18a21060e 0x9e413e816309e2 0x77c2538a7700b6) (w 0x6c13a80d108aa 0x58e058844680b7 0x1dcc10b82971515 0x13c41318d11193a)) (q (w 0xfbc0b185a519ea 0x6c09a80d100b6 0x58e1e985b280b7 0x8ca0e1c4f50a4d) (w 0xdfe05183078566 0xacc03f801d065d 0x98c2118b0905fa 0x98c1bf8267032e)))) (q (q (q (w 0x16c068845503be 0x9400d89370386 0x2974632401d84ea 0x9f40e1c2b7169a) (w 0x9409a801d04f2 0x33d200ec4f50036 0x7427a813501a2 0x343c4c38306803b)) (q (w 0xc1e0ef864f04c6 0x9e413e82b70e21 0x3442197cd0b060e 0x34419783ef0102) (w 0x9400d8275026a 0x3202012c01d00b6 0x74012842509e2 0x6e00d82a500b6))) (q (q (w 0x1b043b78b7b0be1 0x9615a8c64803b 0xad45a2405b8562 0x7c43e440818562) (w 0x340a197c06904eb 0x19aa1bfcb430562 0xac415a8d3d129a 0x174a223c45517d2)) (q (w 0x99c0588af1171a 0x82460c44a7831e 0xb0c0a782d70416 0x111c0bd8179094e) (w 0x2bc41bf44a78036 0x49c16b81d50ba6 0x17ac1588b7286ff 0x22aa26bc139193e))))) (q (q (q (q (w 0x20402d866b08b2 0xb5c0ea81eb0562 0x2704316405b824e 0x18f4312855b189a) (w 0x16a040caed0586 0xb5c0ea84d7041e 0x27042f2405b824e 0x88c2f780c7196e)) (q (w 0x63c105820904ce 0x7541bf808100b6 0x49c097813905ae 0x13bc00d8455094e) (w 0x1b0456c863880b7 0x98c10b843d0ef6 0x772040c0690f42 0x242430c41dd91de))) (q (q (w 0x10f64848a6a86ff 0x129e1588459960e 0x219431e88190c75 0xb5c0ea84a715da) (w 0x11542238127025e 0x16e02d842319ae 0x111e15882b508b1 0x2d0a22cc9090efd)) (q (w 0x2b542fc82b50562 0x129e300861d0c2a 0x295226bccd70b15 0x31c28145278a52) (w 0x18f4676873e8a07 0x8f407245a58bea 0x25a072c2330076 0x2c341ed80e3076e)))) (q (q (q (w 0x356c398423d818e 0x18546ad85d2876f 0x1caa2d9c61d0c2e 0xede39485e5076e) (w 0xc240a7803b10dd 0xf7c1d2818f0a06 0x31c24183db04ce 0x88c1f285b3076e)) (q (w 0x2bc4253403b87c6 0x16c27484ef0076 0x14fc2b744a78036 0x319458384cd0b16) (w 0xb5c1048b450cd6 0xad40ac8caf0562 0x1cc456a86b48a07 0x32b41f287290c5a))) (q (q (w 0x564281853f847a 0xf8c00d803b094e 0xee27784e900b6 0xf6c18480a301c9) (w 0x31c586848307be 0x88c2d983e5076e 0x1862072c42307c6 0x187430b861b0a4e)) (q (w 0x108c22342238c02 0x39411181590a7e 0x13a42778caf0076 0xee00d805b07c6) (w 0x16e25683771111 0x184c072c55b0f51 0x6c300861d0c36 0x17dc22d85e28447)))))))))) (q (q (q (q (q (w 0x30243dc81390be2 0x7ac0cf8267018e 0x77c278821505ae 0x53c273803b0446) (w 0x1521bbc03b0446 0xbfc19b8355098a 0x4440848317065a 0x3a40638a350156)) (q (w 0x6a41338261048e 0x5f444c81ab033e 0x85416b839b00fa 0xddc1f1814f09e2) (w 0xec273822308aa 0x175203ecb9703be 0x20422e85f7084e 0x206273807d193e))) (q (q (w 0x2cac1338187194d 0x25fc10b8a9107ca 0x357464f803b03be 0x139c01d822309e2) (w 0x21ba03ec08100fa 0xf6c13383a50346 0x335c3ab4081818e 0x1f601d807d0213)) (q (w 0x17d431e80691861 0x88a0d4c6c50223 0x23743a942238076 0x2d34583807f06de) (w 0x7ac1048d1d12fe 0xad427882b105ae 0xb0a123c1df02b2 0xb5c47282090722)))) (q (q (q (w 0xec0ef8247062f 0x1f603e822302b2 0x91e4bf8af51585 0x1f601d807d0211) (w 0x1fc19bc7a90ea5 0x17b21bbc2b5160e 0x1d9c3b687651ab6 0x25fc11283768723)) (q (w 0xeda1cdccaf03be 0xe4413380c712f6 0x32bc16b820b033e 0x25fa1c8c39b029e) (w 0xac416b820906ee 0xec1c8814f03be 0x88e111807d195e 0x1af43b68ad90c69))) (q (q (w 0x32bc3d48a9086ef 0x25fc10b837700fa 0x357401d822303be 0x14744fd42238446) (w 0x1f4657875686ef 0x1fa01dc2230076 0x2c346268267031e 0xad45a1407d818e)) (q (w 0xec13f827d04f2 0x25cc30642238036 0x2bbc23d86130a56 0x219c30a88190c32) (w 0x109c56c80ed042e 0x187430d82230bf2 0xec13c827f0c02 0x15943d4403b8036))))) (q (q (q (q (w 0xe4615c803a8447 0x184c27a893d0c11 0x17e40768d030a56 0x6c30d86010722) (w 0x340c2788c328737 0x18521dbc01b0722 0x18041cd83b71372 0x13c457e439b8036)) (q (w 0x109e27a8afc876f 0x109c3dc88bd1619 0x16140ef83b710fe 0x9fc362863d01da) (w 0x162a213c63d025e 0x24f438e4447993a 0x111c31e812f09e2 0x109c362863d01da))) (q (q (w 0x17b2213c39b0722 0x14ac42f87150cb6 0x13ac274827f0662 0x3b44dc8636888f) (w 0x111c6668c9f0242 0x139c2758c9f14ae 0xe6c13f83910662 0x1cc6634447884e)) (q (w 0x13bc27886350e2a 0x3414672445b8a56 0x1f641f181c28907 0x31c6268267031e) (w 0x120c0e1c4f504fe 0x6ec45e448389ea 0x217c3b28b0d094f 0x116c24187b70d7a)))) (q (q (q (w 0xec1cd827f0722 0x14b42958585088e 0x1f4316445b884e 0x4bc47286350c66) (w 0x14ac296845b024e 0x109c1cd827f0722 0x162c2b28c7488b7 0x1ad41b787cc8907)) (q (w 0x70c24186c10d66 0xe6c1c884ef09ea 0x116c22384270076 0xacc1048b4c8387) (w 0x30240ac82d711ca 0x2394104807e8907 0xdbc0ac875905ae 0x98c1128461135e))) (w 0xe442418a650162 0x111c01d839b04fe 0x907 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,11677712430),(12,515043509127709532471063355532),(13,58337422881250920301453337),(14,72544183090852949597225007),(18,8855306449075989356656),(21,64987400504012844940984455),(23,65289410570967669760229511),(26,7822338328240803946633),(29,623980117333641088933854691375),(35,6494024117452704669832),(44,6862837365446495436822),(45,38690090848697360553730065),(62,601708682971461231134605934745),(63,1026919683100868776),(64,601704149019882718219608490137),(65,1094498417932353582),(73,282270278373146871828672757766),(74,534854176828936409132123234440),(75,116560246309013),(114,4722929499350432989243),(121,14942272563556993163270),(122,8412728729037172129949),(126,8412526040113757782171),(127,12483526811),(128,105558351282222),(132,9298249010715758166110),(136,47153420167747402455179296),(142,3468397731017618800654),(159,702645114417979425),(161,837755298705260571),(163,1134990677303369817),(177,594281042661970997432192123031),(180,194621209395299),(181,873790146729820294),(182,873792345753075846),(183,76171292807289888807731369),(184,124804368777350),(185,1000285777286411091199117246489),(186,873791246241448070),(187,873797843311214726),(194,1026919682631073959),(204,574474002033400409435051335854),(205,43432655667217),(212,56220806644815577351577632),(225,40379986086486340142174782701370204192),(229,66524815818777),(230,1053944579064430763),(231,1053937981860438154),(232,133050571612176),(235,8744693534779314937998),(238,529894557620787558939988713504),(264,7084382987553988771984),(266,72542670448848202592682128),(268,16616688732438838669006218255830958086),(269,2007261),(271,5756032717176168636448),(272,1040450275608486038),(273,4722911477255342112827),(279,1094477525197996179),(280,837769598330101906),(281,1089973376486105234),(284,1135040163111370846),(286,65289927187904618030137497),(287,8966135548799832473746),(291,599232499111769452597506064552),(294,4390680905253208326191),(296,544971292731129894),(297,544983388030165042),(300,76171292622637906039029932),(310,4169256924873861890073),(314,4169446078257234583566),(328,549497982371119151),(331,4501487489176998133807),(351,125906967806108),(364,80273610948675),(373,14499591248083033849922),(386,9335079443521531822237),(387,2821373699164969402807651082626250803352297504),(390,8929260029966851965022),(393,1035941177416278150),(394,1035945575462789254),(395,343045005822110047907609249878439028293777),(399,896308694488260742),(407,508965585724760081),(408,1085473625417654417),(411,8486533668597994037342),(413,128656686547147),(414,128656552321162),(415,128656686538890),(417,510069986239531879172837933088),(418,72846193360509895997669536),(429,35893516906349038996672578884435828810),(432,3800452665383198474287),(440,436899195593629718),(443,38690238463192243689627755),(447,73145620473411303407075352),(450,67707557569739948162424879),(451,8892357587952331268290),(453,8892357580805304238225),(456,477901076966984332862133354543),(461,477901076966961814863996502063),(462,4464621031976145002543),(467,68916704768357243050016915),(469,117661972979858),(470,133055135768722),(475,1058431682392481824),(480,73752592532275843088703636),(486,531476438915244054),(499,2596452991836997541228885225709590),(501,508960090381475872),(502,38690238463192242145927225),(518,1089989871509602502),(519,972895730502123655),(529,8929264565456276480169),(530,16242229367),(531,477901076966853724074893099055),(541,138553499295900),(542,599217387022443347834454351966),(545,36574359938868021761269815),(546,549504033309335631),(547,596745436469362722886073958447),(548,517963990832963606),(552,47830903496718),(555,7785075489943191248922),(556,76171255436382243642089566),(557,4929103434764322766742707199787055),(572,7895891064023134167054),(574,4722875446808652931120),(575,16242262243),(576,15705358563),(577,330788692183009270582592995492564088250400),(578,297140974714950986839901093940),(584,38690017061723814897672240),(587,1026942225639678146),(590,4353895526037841174575),(595,6604483876370390573082),(600,131957033582792),(601,128108541313192),(602,131957033337000),(607,4501487493027436552234),(608,67074169061405),(609,47830702178329),(616,1040450275608510665),(617,869295345343209638),(619,9298248986522609959006),(622,1135039063399416012),(623,1135039063399415980),(624,1080994218401956012),(625,1135037413930541228),(626,569520428081687583222958457026),(639,842273746773524627),(645,534855081235517508008307539991),(646,38689205319407381657427997),(655,68727597850718),(657,116009685147786),(658,134706416484532),(665,16241320023),(672,38690238458687543006732320),(676,72846193360509896198996128),(678,4243215057748501389391),(679,38690090871222504912248857),(693,423370802512207886),(707,316948316947827720633073270809),(720,8412584595156257628328),(721,68727060914268),(722,85771571626031),(723,213862662881379),(725,995412079573213371),(726,1026942225639629000),(727,68727530594397),(728,1035908187906162790),(730,1089951383434608754),(731,4464621008333423632416),(732,1080944184179867760),(733,15052993570294320398402),(734,4612231017211802509404),(736,702641815480746012),(737,80273610948728),(739,1080949679992873053),(740,3579091739248066830361),(741,534855082268661278025188073498),(742,8412683683694915035271),(743,1053922586415644778),(744,47832447057946),(747,1859759),(752,1013423729236246666),(765,684627416971264024),(783,508960089509019662),(800,138554908508345),(801,869296444452053046),(803,837749804301860922),(804,864771402066083904),(805,50583642390587),(806,58034859457024725688836176),(808,927821796849270862),(809,963869287847886934),(810,80273610948698),(811,1008886590141939808),(814,563003285842886688),(815,569521333595312034896233693334),(816,4464621029226963206169),(818,824258249557745814),(820,972895730904776839),(821,1135006073687965820),(823,4722911477255342088271),(826,138550679920694),(827,128655075270710),(830,409870998947733521),(831,1099011914909532372),(832,29319919523416563847004189),(833,94011465785358),(834,1013428126947156118),(888,4722929499350432989275),(939,1089997562251788382),(961,8264925050529462878257),(962,8855301942176215605295),(963,73450729886136926427529384),(964,576527829425700919),(965,576525630670880859),(966,26391433527313),(967,4722659247634904252433),(968,1035951069798907993),(969,117660227911766),(970,837735507898671126),(971,1080987066072694873),(972,4722875425365424341009),(974,8412692696941886718105),(975,133055337078985),(977,508963937799643153),(978,576525629798441019),(979,69519986937908557633470598),(980,576527830633734238),(981,752166015937077346),(982,100615380738099),(983,8412728728488221696160),(984,8412670175645416308881),(985,4787213233618450788608549353701516),(986,15704998011),(987,126458199482487),(988,15436791927),(989,423388396711575566),(990,626470808561485763231843156162),(991,12214788183),(992,14362787959),(993,15436529783),(994,8855198355534348337206),(995,1835103),(996,481917598943272974),(997,123158188392481),(999,8965991420966902775942),(1000,837771247530205330),(1001,118211527385238),(1002,8929260029966650646622),(1003,38690090871220856651710520),(1005,118211795427475),(1006,134706416525492),(1007,6510092344),(1008,68725986828344),(1009,725165861937872960),(1010,86319984803898),(1011,1013424278857842841),(1012,1085491219751624864),(1013,963850593868234838),(1014,1085473625350676640),(1015,1085491219751575712),(1016,16912957563),(1017,138553499058305),(1018,707150362641645626),(1019,1134987379708313724),(1020,76472970819351584162988192),(1021,76472970819346635487969433),(1022,9335079445721964413122),(1023,1089988765822926907),(1024,833230805940879382),(1025,8412728724089973891266),(1026,98414478450714),(1027,16980418780),(1028,76170960675820719385272367),(1029,113261912449102),(1030,963875885588340800),(1031,963875885588070457),(1032,1135024766056366199),(1033,1040432131183337622),(1034,123159664582752),(1035,68008940262778372371365946),(1036,68727597850716),(1037,102262568050746),(1038,117660227395642),(1039,1013429225385042039),(1040,8523368657783107240086),(1041,133606032556210),(1042,16309330098),(1043,5111749110276255638870853579161632),(1044,14430003350),(1045,133053792837696),(1046,105565331054656),(1047,123157517099104),(1048,1089988770453708864),(1049,12885958781),(1050,117656401920065),(1051,9298172437973059895374),(1052,12885958769),(1053,16913268865),(1054,16107962497),(1055,15033958529),(1056,123157517180982),(1057,37782879889577884168896591),(1058,76473561182725834091962572),(1059,13825851438),(1060,1753183),(1061,576529479699947614),(1062,983135),(1063,1089989871509561545),(1064,68725584314397),(1065,126458870636646),(1066,16309330130),(1067,972895731307430035),(1068,50031738748950),(1069,1035923583082487942),(1070,1035913683047768091),(1071,1035930179346415643),(1072,842274297670213779),(1073,1089998117913944265),(1074,138553498763357),(1075,563008781253206042),(1076,63225878470682),(1077,4722911480554212614224),(1078,1035927975893524519),(1080,65289669010057027776749704),(1081,1135009373095297180),(1082,97309933518862),(1084,4464643538426188316697),(1085,4353724365610353369110),(1086,105563317280823),(1087,1053944579064004651),(1088,1008927826257715356),(1089,4353895502947090292758),(1090,463901001343385614),(1091,38690090632498186805313553),(1093,508932599234830350),(1094,783705505234690097),(1095,463901001410535438),(1096,531455546046693401),(1097,139104060407989),(1098,1085491220020134095),(1099,65591900464948588764602508),(1101,38690090871215907775381529),(1102,8855301948225745174700),(1103,4464621029226829250616),(1104,9039481123398356893752),(1105,1026919682631098536),(1106,68917073721256414755258518),(1107,12885680192),(1108,1013428127551529110),(1109,563012083009585200),(1110,9298212957725321977899),(1111,1094493471136735379),(1112,936862535503896711),(1113,972895728220422279),(1114,481937390890770458),(1115,8412728726839155589314),(1116,968389382498336903),(1117,105565532823704),(1118,806211407468380186),(1119,355820107844632593),(1120,4722911480554212614192),(1121,1022384192871030858),(1122,563012083009781840),(1123,1035929630799093894),(1124,8486326530506415587462),(1125,8302007728900404797600),(1126,106115020226720),(1127,8855306449626147848336),(1128,100065759207481),(1129,8302007728900605739158),(1130,481935743771074589),(1131,1094477526070509718),(1132,123709555318944),(1133,1013427577661161624),(1134,4722911480553876881456),(1135,508932598966394894),(1136,64682844520629929244934158),(1137,1094477526070542490),(1138,106115221528736),(1139,38690090848697359345778705),(1140,123709823721632),(1141,139104060383445),(1142,1139544312227045589),(1144,4722929492202801815581),(1145,123709354016928),(1146,837753099548024890),(1147,133605831188693),(1148,76473561164708137047490754),(1149,819734300642893839),(1150,819750799357165583),(1151,131949650640955),(1152,131957099815024),(1153,47830903504921),(1154,1094498968359362743),(1155,1013430876196315281),(1156,576527830633832542),(1157,68727396376667),(1158,68723839270944),(1159,66524816015392),(1160,8855450584058294812829),(1161,549504033309311041),(1162,576496490189660185),(1163,11677720622),(1164,1022385842474016842),(1165,9298253516514476351638),(1166,423388948615217211),(1167,8412728726838417309849),(1168,409875398806396960),(1169,423370802713567254),(1170,576527277119242265),(1171,702645114417455128),(1172,1040449725315375251),(1173,3468402267056396263453),(1174,900821639964467334),(1175,1099011914909311159),(1176,1139543762806735053),(1177,38689795628729639025442895),(1178,133604756594739),(1180,423388394899611670),(1181,436900846203650065),(1183,423381797829787665),(1184,1049444827861950624),(1185,36876185524866912287866959),(1186,68010194893563219120324712),(1187,61057026490673648194666635),(1188,8966176068551893532811),(1189,67706708771828323725033504),(1191,9298249012917734211678),(1192,576529479699775547),(1193,569499570901155885542357073942),(1194,69519986937908556828139654),(1195,1094477526137757862),(1196,1040432130579177622),(1197,43432856993809),(1198,38689205319407381657427993),(1199,55616491349509745386070151),(1200,576522879072854048),(1201,102266796662930),(1202,544997684231815238),(1203,133055471313042),(1204,76472970819346635488239769),(1205,3948026620171965292558),(1206,76171366576262230496919726),(1207,38690090871215907842482201),(1208,47832447057934),(1209,576529479699775579),(1211,69521204589670402503540930),(1212,118761685926023),(1214,1135040711928479954),(1215,8486331036855090659496),(1216,4501428942933745877051),(1217,4243174525351855054870),(1218,576527828821663799),(1219,1035943925054292115),(1220,950360688727310483),(1221,133605831155925),(1222,4929195050789858443866263400931462),(1223,73446966471074878052851771),(1224,5719040153687721467986),(1225,1040450275608510671),(1226,423370804257071129),(1227,47833118097433),(1228,67707778953249512037597367),(1229,896278454763905098),(1230,70377133752411),(1231,62127709175825),(1232,1022435325195247754),(1233,576527277119217689),(1234,544999334170386520),(1235,8006463442074871758880),(1236,3468402267055859392541),(1237,8633918497494601515146),(1238,32342234076958386618327066),(1239,1080977169931051089),(1240,9335016373882610393174),(1241,133605831123122),(1242,9298253516514879037623),(1243,4612194984015730270287),(1244,576525630670880827),(1245,1035945570630320222),(1246,9335151511563212128460),(1247,8966090515553747280019),(1249,4722929499901061193757),(1250,828762948696940713),(1251,14564352151),(1252,563008783400951837),(1253,1013430876330533009),(1254,1094492920239800467),(1255,869287647553724561),(1256,123708816728209),(1257,1053937981860438159),(1258,576527830633660471),(1259,67078128934977),(1260,601692661014597149105536589850),(1261,134156726722611),(1262,1040449725516660871),(1263,576525631207751771),(1264,76473561092595559911194704),(1265,62871485144761566481203340),(1266,118761685827607),(1267,869294794916208694),(1268,576527280475193435),(1269,127005807689782),(1270,423388394899611662),(1271,9298248983227028275294),(1272,72845750593610632733982914),(1273,4612231017211802476632),(1274,576523981403512926),(1275,3948026620722459303962),(1276,576525631207751739),(1278,3948026620171965292614),(1279,4464548966684519170080),(1280,9335079428127026733224),(1281,50029926785038),(1282,83019436392474),(1283,968389380350853254),(1284,1139543762471190740),(1285,8264965602168368226400),(1286,118211594076231),(1287,4612194984015730008111),(1288,7933036814230610911367),(1289,3579091739248066830365),(1290,63775338472162517446254671),(1291,91812442529806),(1292,7785075489943191248970),(1293,1139543762471190745),(1294,475407665176434718520415354905),(1295,38689795628729638756933664),(1296,1139544311555875029),(1297,972895730301067417),(1298,1139544311555596466),(1299,1139544311555612853),(1300,76473192009122789901680778),(1301,101713416036384),(1302,16913440980),(1304,68916704772860842610278535),(1305,133057014063216),(1307,623995230455957841328267952296),(1308,8486470663288824971398),(1309,1040432681274695830),(1310,684600475714592801),(1311,968391031765778567),(1312,69823878766432928203858114),(1313,133054732361806),(1314,8855274904080005603375),(1315,355810761995763729),(1316,4612235519711515328554),(1317,508942495175229454),(1318,52231164788768),(1319,68917073748277462763585693),(1320,564568668145920500156685615261),(1321,576496489585704977),(1322,563014832191422523),(1323,113259361722383),(1324,4722875446807444717585),(1325,423381798836502550),(1326,508960090113040416),(1327,48384350765111),(1328,927847080649941007),(1329,927827290380263451),(1330,62266542601562044521250838),(1331,1080966175620202523),(1332,117659958960218),(1333,1089970077414260850),(1334,837768498281513018),(1335,98967590600794),(1336,133606032556246),(1337,38690238422652148045447185),(1338,864790096045736000),(1340,105564861186112),(1341,8486466149785069477952),(1342,121510397894802),(1343,833262149740863630),(1344,16913416315),(1345,1135030814645682332),(1346,594269251760900024081905549337),(1347,1099011912761753775),(1348,1090003066655006832),(1349,83569394008153),(1350,576525630670856271),(1351,73450730012249808406995078),(1353,968374537145409671),(1354,76168082596386720312918048),(1355,9298248963432396005392),(1356,1974499),(1357,9298172441827256565916),(1358,7785075489943124000794),(1359,138553297805468),(1360,7969961829223346929810),(1361,8412728724089973784721),(1362,68010046923285615293628449),(1363,65289410570967669760229521),(1364,132506789150888),(1365,8892393607402695819432),(1366,72846193360509896266252482),(1367,599232500218713724553526886600),(1368,113262180917326),(1369,9298253512116161364118),(1370,963870386016690230),(1371,123159664853081),(1372,9298212923638247186507),(1373,869295345208991904),(1374,869295345141883040),(1375,1089987120784113843),(1376,6752183951195412414550),(1377,8929061902373466046630),(1378,941344690761965702),(1379,72846193360499449428967577),(1380,4722875449006535221265),(1381,8855364996965891448886),(1382,918845935957803149),(1383,423381798836453398),(1384,564568668109031520007813087392),(1385,68917073721255315042222240),(1386,563008781253206045),(1387,549505682912297025),(1389,927841582420713487),(1390,83019436343310),(1391,106114214731921),(1392,68723839205408),(1393,50031738748942),(1394,66526963572761),(1395,508942495779250208),(1396,563017031751745630),(1397,4722803382617142657056),(1398,1135030261869674529),(1399,1135040711928217778),(1401,101167352160406),(1403,69521204589668203077222534),(1404,101167351849095),(1405,1094498966211616915),(1406,927827293198737440),(1407,1135033558256984169),(1408,1099011915244781735),(1409,73146875104243433854083241),(1410,8265069165717538734161),(1411,98967590600824),(1412,8265109735504090431638),(1413,4501492001574866247722),(1414,968375087236792473),(1415,9298253512116429856951),(1416,133056342990967),(1417,623995230677291748065262600361),(1418,68917073748281861346967709),(1419,4612194984014454849553),(1420,73450729886136926427553966),(1421,10470252679),(1422,124806650757288),(1423,8412557571359201657000),(1424,131953878589552),(1425,8412526040113757872262),(1426,85770296557661),(1427,563012083009675293),(1428,563012083009724507),(1429,41875550155616336695268997042327437344),(1430,38689205319407381120557085),(1431,1094477526137757831),(1432,842270998262898835),(1433,4722875446807444709393),(1434,968375087236792467),(1435,69823878640316744065187990),(1436,38690090776634818378260512),(1437,8302007716804031750297),(1438,1013416030842986649),(1439,1094498966815826101),(1440,10201325592),(1441,810742502202212376),(1442,1053941280395296874),(1443,409871000759697425),(1444,133056611442779),(1445,8634112172070592839774),(1446,927840490828922958),(1447,8486430115490425069607),(1448,10469466139),(1449,702613222875987982),(1450,486447588594638895),(1451,1008919573410086987),(1452,58827831853082),(1453,76472970819351583693226144),(1454,481935743771074619),(1455,16174006318),(1456,133056611958907),(1457,117657945169943),(1458,468430990793433135),(1459,549505682912321630),(1460,1008905284121591904),(1461,963872585039691799),(1462,117659959230487),(1463,579418204780306353283685335054),(1464,123154966257689),(1466,1035926881885814886),(1467,1425454),(1468,409853406761689105),(1469,481917598943272977),(1470,1035927977906790439),(1471,43435675926542),(1472,531472588544073766),(1473,576522879072927791),(1474,70373106712601),(1475,43433930907686),(1476,423374101047066638),(1477,76171255868730006624272478),(1478,423364205643743249),(1479,16107184193),(1480,8302030247994227081244),(1481,4868293345967603203088656224075916),(1482,1035911484024561697),(1483,16913424579),(1484,1099011913835569335),(1485,972895731106341011),(1486,124806113878154),(1487,3800452665383265624078),(1488,508960088569274400),(1489,70729023284827853439754272),(1490,50031738830874),(1492,73449143448122289600077872),(1493,316950433490470862504453832752),(1494,138552827404374),(1495,123709823778905),(1496,1013428677307007121),(1497,68917073725751215135105169),(1498,68917073626653331433922705),(1499,117660629778465),(1500,1094498968627724434),(1501,963876434404941910),(1502,68917073730263064254103705),(1503,508942495779258400),(1504,68917073743777711762563266),(1505,8412728728487013326993),(1507,117660630597718),(1508,43433930907690),(1509,3984978655114472939567),(1510,37783101309053013278023727),(1511,43433863757862),(1512,16242098295),(1513,8744301688622559010863),(1515,481928594797756463),(1516,12282405030),(1517,409871000759820320),(1519,73146875104243433854066857),(1520,7896075760540889260118),(1521,576527277119430688),(1522,16913350779),(1525,76169411027718040785748122),(1526,72542264228620327451017248),(1527,138554707361915),(1528,72544182730539139542409248),(1529,391856601981902880),(1530,1053965466496622688),(1531,138551351009344),(1532,122407096840666035289022479),(1534,1135007169910759478),(1535,126458199982199),(1537,15369650290),(1538,1053965466362183771),(1539,8855256872091256094734),(1540,594273483849931492667354185760),(1541,7084126249935675572288),(1542,128656685883470),(1543,1090003059474301035),(1544,7158165463545855164550),(1545,7600923328665922953231),(1546,9335083948771232022684),(1547,128658229387379),(1550,409870999954391069),(1551,72541305065481939209019424),(1552,7084252335878411911182),(1553,131951865233435),(1554,8412557569709464420506),(1555,702627518674632718),(1557,70727916408132433697431580),(1558,85769960292366),(1559,702627517869449248),(1562,1135009369269649502),(1564,1053944575976980574),(1565,8264573734020775796768),(1566,100066028085276),(1567,117659958722583),(1568,8966081488009433268358),(1569,16242262139),(1570,1135040155595227230),(1571,66498483964537087903039633),(1572,55617266144289887205113992),(1574,1094492919233421465),(1575,7600599040355358597152),(1576,123153557487675),(1577,69521499345714030058405982),(1578,1089999761275011166),(1579,8154420235271450837128),(1580,138554572234864),(1581,623994323983012574695881670734),(1582,927841584031473721),(1583,4169401059855294529565),(1584,8412526040113757782044),(1585,1139512971581694010),(1586,1080962878159519856),(1587,7600761173241754034209),(1588,1010189298781447905144931418178),(1589,1135035756072149085),(1590,105561371533376),(1591,7084369449813581480000),(1592,105561371598912),(1593,864776896872185889),(1596,481938492550144029),(1597,126456051982451),(1598,837755299107913761),(1599,8633913994994351669371),(1600,8929278076251399962718),(1601,9298249012910889025630),(1602,5755924641783046955087),(1603,508965587872505873),(1604,73450656274817509529845928),(1605,62265435531205246819196975),(1606,1035927978444275806),(1607,62266542601563696943284271),(1608,139103456207016),(1609,869296444452053111),(1610,76170960549703434997022767),(1611,12214788186),(1612,85218459566094),(1615,85771571437601),(1616,139101174300792),(1617,15704481912),(1618,128658296496230),(1619,72543149938076828679061536),(1620,8966144558197707735208),(1621,133605830860978),(1622,9298212957727470059567),(1623,138554170097787),(1624,9298253514865007583410),(1625,355816808303009809),(1626,76167639856504654820278301),(1628,8855491099955487432747),(1629,1135035757548716126),(1630,138550679928951),(1631,554659402592785821868665602096),(1632,1089988766158766174),(1633,5313202768618304307229),(1634,927843781712404495),(1636,8855364976073895190575),(1637,797195961876471822),(1638,837755296490455054),(1639,76171181649402649597689915),(1640,126456320417850),(1642,9297996781647895527547),(1643,138554706968699),(1644,7600878280577236320334),(1645,819725509113659482),(1646,67705601931141359365218336),(1647,138548129783824),(1648,126452226809958),(1649,1008892084880678929),(1650,117661569572942),(1651,7600707128394877501466),(1652,8264717870651811807291),(1653,50029725360142),(1655,8855301930079440609313),(1656,16241868923),(1657,105563317608481),(1659,102264782938136),(1660,131953610121328),(1661,1035927980054863896),(1662,133051108515864),(1663,102266796204086),(1664,83570870378519),(1665,85772108308513),(1667,529900603356744319703963787296),(1668,391856601444909081),(1670,927825092632322126),(1671,69521167673662056447795350),(1673,810742502202146832),(1674,7600707128394877501462),(1677,7896017206049890050167),(1681,963853889181057038),(1682,8854874055128015036448),(1683,76169927396909724039766048),(1684,594273484145079397846707044384),(1685,83572548182049),(1686,14362271834),(1687,8855364976074700480550),(1688,131955757604976),(1689,1089973376754573478),(1690,72542633163501801642131488),(1691,8929093420972781052018),(1692,391839008252174353),(1693,869289297358069850),(1694,106114147655770),(1695,927784408151490582),(1697,14362992759),(1698,601703543523955242777621897368),(1699,76171292838811787664408744),(1700,8965959893569615552647),(1701,9298253493974487982248),(1702,8966158066797835116722),(1703,9298212957725590995038),(1704,1053968769125146726),(1708,4612194984014521950225),(1711,4612194978517702271008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577123,get4 s2577123 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577123 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe4424183e51a0d 0x216a213c4f1084e 0xb5c06f8209005a 0xe9404b8ca702b2) (w 0x2c341338d0f030e 0x25e13f81df018e 0x109a06fc36f173d 0xe6c1c884f1012e)) (q (w 0x116c61c81c3088e 0x70e1048c60812f 0xb5c47286330566 0x109e093812f193e) (w 0x9fc1c8803b012e 0xcc40d440978736 0x108c65041a984fe 0x2164317433184fe))) (q (q (w 0x25c19844479246 0x1d5c198c03b0736 0x1cc06f445b812e 0x120e3bb87690e36) (w 0x1af43598cc501bd 0x37e24185610d82 0x116c06f87ff0d69 0xe6c04b81a90662)) (q (w 0x9fc27883070722 0xec198839b012e 0x25c19884251902 0x6ec07688bc81bf) (w 0x1b0c3b8863b161a 0x32045b0852917a2 0xe6c13f839109de 0x1f520d4c0df012e)))) (q (q (q (w 0x25c0d480df19e2 0x9fc1c8803b084e 0x6c30d403b8736 0x35340068522812f) (w 0x98c3b082a1053e 0x37e4ab818f0456 0x16820d4c9df0e75 0xc1e5868b3702f2)) (q (w 0x9fc3b08bd1018e 0x13bc5f7858b0076 0xec04b827f01be 0x1e1c1db816e81bf) (w 0xa8c06f81df0456 0x25e01d809704fe 0x37c04b830d0f01 0x4bc151863c812f))) (q (q (w 0x32c204bc03b012e 0x18542ab837f0456 0x2d0a06fc61d09de 0x8ac14f82a102de) (w 0x25c06f803a861b 0x212c30c40df8036 0xcc4413830c8663 0x184c295861d0076)) (q (w 0x37e04b801b01be 0x25c6a5851f0c31 0x187401d80df04fa 0xa8c01d401b8036) (w 0x2bba00dc01b1a06 0x8ac4ab829f0946 0x1d74595830681bf 0xa8c294852d17a2))))) (q (q (q (q (w 0x13d4274827f01be 0x9fc06f8bef0b16 0xec27780970036 0x2cac1f28c08860f) (w 0xb5c27884e702b2 0x1e1c58c826302de 0xc1c04b81df0456 0xec00d827f0546)) (q (w 0x2a041838757012f 0x18cc6304097812e 0x25c1518c9e860f 0xa840e1430d8076) (w 0xa8c31982d7053e 0x49c186812f0387 0xec00d827f012e 0x6c152803a8037))) (q (q (w 0xee29587528037 0x18b204bc5a30e75 0x1db2186c6350a6e 0xd340eb43318f52) (w 0x1cfa0ebc4df09ba 0x18aa1bfc7370a56 0xe4631786371796 0xf21cdc52b0ee5)) (q (w 0xf6043808d064a 0x1c721dbc3a11255 0x1e12213c5f500da 0xabc631445b83be) (w 0x13165f08bc68907 0x27f226ec44f173d 0x158c25f45038896 0x149e1768ac6897f)))) (q (q (q (w 0x2e021b0c44f06c1 0xa1459d444f8a76 0x16862ca88c08a7f 0x16a148c5650521) (w 0x156c2b9405b8b2a 0x16ce1208af28ae7 0x2ed22f5c52f10f1 0x4dc529464f829a)) (q (w 0x1c4609b8b8c8cb7 0x70a14bc563052d 0x59c10c41c382b2 0x866220893882cf) (w 0x260a3c2c45314b5 0x14ac2a947878882 0x1e860bd8b128f37 0x263a2a0c5810a81))) (q (q (w 0x11044f447cd8882 0x149e17b85268883 0x2112225c44b13ed 0x166444347d58a42) (w 0x86609782188fb3 0x1f323ffc12f1405 0x109462247cd8b22 0x29b44fc8a6a904f)) (q (w 0x1b429685e4908b 0x17d2437cce5084e 0x2c1a43bc5e50a5a 0x9d439548799a36) (w 0x9d43b948878e52 0x21dc443852d0ef2 0x2aea437c81d10de 0x159c53748878412)))))) (q (q (q (q (q (w 0x16c39d48898b16 0x16e39b85e70e7e 0x22661318abf1a1d 0x26e414980f10c6d) (w 0x23062668746917b 0x23be00d8bd11715 0x24de2f98d390c31 0x15542fb8d390c39)) (q (w 0x24de49b8bd10b16 0x24dc398884b0e59 0x23bc0af815d17a2 0x35144bf484b824e) (w 0xa8427788ef84b2 0x156c50587470d72 0x77c2c5874f0aae 0x24de00d884b102a))) (q (q (w 0x61c3a4878303c9 0x282c3a3826109ce 0x17a4034858b0aae 0x1d3c49b827f02b2) (w 0x24de00d81df102a 0x23ba49cc9b5195d 0x23be277822b0542 0x24e649c84f11a29)) (q (w 0x156c30a88ef16d5 0x24f605c861d0aae 0x24e24a6c5570bdd 0x5740ef858b127a) (w 0x49c425893702be 0x1ca447786b49273 0x1cc42c585570ab6 0x57442581df1272)))) (q (q (q (w 0x7c458b48ef926e 0x1a468081229273 0x48c058891a927b 0x13bc034893d03ba) (w 0x57447787b910ee 0x212c49b815702be 0x13bc3a2484b824e 0x26e435c48ef8e8e)) (q (w 0x212c3a382a5126f 0x1144307493d8036 0x1f8c66e49758e46 0x1cc35c897502b2) (w 0x24f4278870f054a 0x212c093801b058e 0x18542b286008fc7 0x25d61528c38927b))) (q (q (w 0x25ee2ee85670bcd 0x18224c1c0b914c9 0x17e42e986011966 0x13c415281dd1306) (w 0x55c0af815d12ea 0x77642581270fc6 0x13a43f1c4f510dd 0x2054277815f054a)) (q (w 0x6c42581dd0f72 0x212e03684dc83bb 0x226a437c2e70a25 0x23cc200489b95fe) (w 0x236c1cc88f388e2 0x260e078863e92eb 0x263e2f381310c19 0x33024e0c1310ba9))))) (q (q (q (q (w 0x4a431f49df9502 0x27e6094863893ef 0x27ee150829f160d 0x27f6150829f14d5) (w 0x2c1a505c1291245 0x28d615a8a2f8562 0x270253bc91f08e1 0xd12493c9270252)) (q (w 0x2a4623689c187fa 0xa941598b0305ad 0xadc42281dd13be 0x2f444ef82b3054a) (w 0xa9415b88449577 0x277c1598abb04fa 0x2c5c359484597a2 0x2aee47386b293bf))) (q (q (w 0x1b1436085dd0d7a 0x2b1e1b984dc957f 0x17dc57f8a590e3d 0x37e06f8b1895b3) (w 0x1dba49bc9370e8d 0x353a578c6c11372 0x77c42282d101be 0x1ee444387e295e7)) (q (w 0x21e4158880895eb 0x7745798af51607 0x211416880df03aa 0x1ee452a4af383be) (w 0x2afc56c84ef15eb 0x13bc27881dd110e 0x211416880df15e6 0x2afc66781eb03be)))) (q (q (q (w 0x37c0f581dd110e 0x1ee427881df05a2 0x2b664228af309de 0x25fc1128cd50b15) (w 0x2bcc27787b915b2 0x77c16881d501be 0xa8412c42d1908a 0xb5c6a78ad98456)) (q (w 0x2bce42281dd05a2 0x202643c82b51011 0x2b6413e88cd15e6 0x21140ee82d105ae) (w 0x23d43eb86bc95e7 0x1ad63dc86b50d8a 0x6623888970031 0x2bd4398889b0c39))) (q (q (w 0x29543c047d78f72 0x9fc13586b50fae 0x77416882d715b2 0x211457984ef0f72) (w 0x1dec4a886c08d6b 0x2bcc27787b90d6a 0x77416882d715b2 0x2c0c6a742d1908a)) (q (w 0x351c27382d703aa 0x211416881dd0fda 0x351c6a746b583be 0x139c0ef81dd0fda) (w 0x9e4404884505a2 0x1fb46a384e70d6a 0x77c42282d103ba 0x1ad640a893685a3))))))) (q (q (q (q (q (q (w 0xbfc474821b0cfd 0x1f5e3fc88db1316 0xd5c2b486b1102e 0x1be44b487d69013) (w 0x120427d88091372 0x1ada3ebc2a503be 0x1acc03686bf12d6 0x177435983730bba)) (q (w 0x1f5c27a8af1110e 0x5f400d82a50d6a 0x1ad642282d103ba 0x26e43da88bd0e71) (w 0x134c10b82b90d6a 0x9f415282d7033e 0x1ee235ac1dd05a2 0x221c15286b50fc6))) (q (q (w 0x2d1235ac2d103ba 0xadc53688791372 0xb4415986b5054a 0x1cdc473870c8d6b) (w 0x25ec2b3873f0e76 0x7ac55f87b90b16 0x77413e888705ae 0x1ad427784f1054a)) (q (w 0x1ebc26447d785a2 0x26cc28a85770436 0x2da453888a300fe 0x1ad43eb82b71922) (w 0xb4415988450036 0x29c4644407f83ba 0x1fc15b87ed1532 0x21140ee82d10566)))) (q (q (q (w 0x7765f78cc080ff 0x774168c4f3002d 0x13dc00b41dd80fe 0x1ebe28f874a8d6b) (w 0x1f5e64f8ce30bd1 0x18d23f1c4170b79 0xa7c57748098252 0x8ac00b85d7102f)) (q (w 0x21e62798cae908b 0x1fc42280170b16 0x5c27b81dd0f72 0x7d451741dd80fe) (w 0x25fa0fac2d703f2 0x8ac58784ed02de 0x1b120b7c4e70902 0x27e430b45538aa6))) (q (q (w 0x1d3c1bb8746908b 0xdde5f7874b0e92 0x17d244bc1290c61 0x120440b489b8262) (w 0x1bc439948bd8456 0x1d143a6874f0de3 0x31640f88cde91b7 0x1d9c0f885ec926f)) (q (w 0x57c52b811a92d7 0x46e093801b11b6 0x19ec346842113b1 0x3ec075811b0c42) (w 0x5ac16b80b11292 0x255c06f8b3504c6 0x13c41508259165e 0x209c1158b97117a))))) (q (q (q (q (w 0xbc44cc40df83ba 0xc044f2411b85c6 0x253c115881684b3 0x37e06f84f30902) (w 0x97c0518a0d0935 0x8ec5618233030e 0x8ee06f8d4e8467 0x126e2b984210e6d)) (q (w 0x1d940f584cd1755 0x107439b46218a56 0x18d40ab87450d1b 0xb5c266849b0b46) (w 0x1db435e87650c42 0x37c657823b0a56 0x205e3d487668c43 0x188606f8caf0c42))) (q (q (w 0x2dd415a849b0c69 0x1db435e8765099a 0x9e406f823b0a56 0x32bc40b862104fa) (w 0x2c942b9423b81be 0x1de452a86c48937 0x126c36245738f02 0x1e043bc8773099a)) (q (w 0x1d342d785a28937 0x16be3bc878102ae 0x7ac00b8491141d 0x1b142d782d703ea) (w 0x7d63c08779099a 0x9e413e82b5160d 0x1dcc2b9849b03ea 0x7d606f823b0ed6)))) (q (q (q (w 0x11c2084c0df0211 0x233c161423b8732 0xc5e279831711ca 0x1af424dc7f10f51) (w 0xa4c4ed892a8ae7 0x156c4e187368b5f 0x146c2d746218c6a 0x217439b86210842)) (q (w 0x156c52a852b0c6a 0x108606f81090ae6 0x3963b380e50d81 0x1db2210c0df0842) (w 0x108606f84210936 0x1d122d7c17b17bd 0x188600d81570de2 0x12b41048a590bb9))) (q (q (w 0x7ac35e8a6d0d66 0x21762958a548de3 0x17b405881310245 0x1cc0cf820904ce) (w 0x2174309871516ea 0xb5c15880170de2 0x2da40148684919f 0x31c133819f10b6)) (q (w 0x236c46780e491b7 0x188416b88e50562 0x2dd2310c0170036 0x9e42b9885d056a) (w 0x108431080e504fa 0x7d427981dd09e2 0x29642fb40e581be 0xac40f5866b0412)))))) (q (q (q (q (q (w 0x1d3c0ab82d711ca 0xad451b45738036 0x1c7c2b9862184fa 0x3943b1877b15fe) (w 0x42427984f1002e 0x330a072c1f50842 0x108638e812702be 0x186c39f812917b5)) (q (w 0x18f4210831704fe 0x1d34278871d0d8a 0x42427980170036 0xc5e07280df03ea) (w 0x162c0f284951665 0x1cc58382090bea 0xb5c47282b103d6 0x6c3a681570ed6))) (q (q (w 0x5c38e83170c42 0x156c08484f309e2 0x1d843c087790d8a 0x37e06f81f501ca) (w 0x1dc2072c9090e95 0x14a40e88a431272 0x1ebc0af8c8303eb 0x5c22c84f50036)) (q (w 0xc5e06f84ef17de 0x2fbc18b8a330b15 0x37c27b80df09de 0x7d60fa84d6862f) (w 0x1b1c31f8cb50e3d 0x108a0fac4f503ea 0x13bc4da442184fa 0x1ae456a87468847)))) (q (q (q (w 0x277c2ee44958c62 0x2d4c35f8a4509af 0x57c27784f514ae 0x5c00d8127092a) (w 0x37c18b84ef0846 0x1dbc53388668ae7 0x108c00b85730d82 0x15ce06f831709de)) (q (w 0x17dc310c1f10f19 0x1dec456874f02be 0x5c00d84ef0ae6 0x13dc06f83170846) (w 0x6c072431781be 0xf4c46c823a81cb 0x6ac59b84a90612 0x75410a817d031e))) (q (q (w 0x221c21e423b85ae 0xb5c0ea80e50476 0x13d45f78317053e 0x77406f84ef08fe) (w 0x2e1c52140e5802e 0x4a431d423b8b16 0x13d411d443d8c32 0x335c6998187002e)) (q (w 0x37c16b81eb01ca 0xa844f740e5862e 0x17dc64387408477 0x8ea2b9c7750e3e) (w 0x8ee072827d04f2 0x7d649381f50471 0x2d145a68bd714d9 0x1ebe0f582030473))))) (q (q (q (q (w 0x20a455188b711a5 0x47439e48cf8712 0x105c40c863b087a 0x58c01e846d00ca) (w 0x233c058825d0196 0x21cc0ec81810032 0x9f413f82790f5e 0x116423f84f5002e)) (q (w 0xc5c06f837703ea 0x7740728cd704fe 0x13bc11d80170036 0x12543a740e581be) (w 0x7d65c386b282c7 0x4a430a8bd70c11 0x18e20fac1f514ca 0x189431b8391099a))) (q (q (w 0x2c427a8c9503ea 0x31345ec8263030e 0x7ac0ea82c3044a 0x5c2778caf05ae) (w 0x2d4c26b86be83eb 0x291200eca57003a 0x249c00e823b96a6 0x15cc3bd401d94ae)) (q (w 0x4a408e401d803a 0x97631286010d6e 0x19412e8b510249 0x233c05880cb007a) (w 0x21cc0ec81810032 0x9f413f82790f5e 0x6600b801b02c6 0x7d413f84f5003a)))) (q (q (q (w 0x3942778423002e 0x13dc18b80df03ba 0xf6151801d81be 0x1e0c2778b7b0e8d) (w 0x54c35c87490bd2 0x6c00e80df02ae 0x29aa072c03d002e 0x10841588d3d13d2)) (q (w 0xf400e80df056a 0x97665f874682c7 0xf4c1ea891112f9 0x326408b42c38952) (w 0x22dc056842f00ba 0x128428883d707e6 0x2e5c058825d0586 0x2b645681e280bb))) (q (q (w 0x2b402e8cb903c5 0x2e5c27a8c1114ae 0x1f4133822d0196 0x5f40c784d30356) (w 0x85415a82b103d6 0x17600b84ef05ae 0x1afc2ee8a730d65 0xad43e48b4480fb)) (q (w 0x97626882fe842b 0x20a41ef88d91481 0x9e410a807c8587 0x17413e84f514ae) (w 0x37c27781dd0036 0x2f342f3407d802e 0x291466481f10bde 0x37c27784f500fa)))))))) (q (q (q (q (q (q (q (w 0x7c4056407d802e 0x13d452b807d0bee 0x9400b80df09de 0x6c02e827904fa) (w 0x960ee80df002e 0xb5c15881eb0471 0x2f34537405d856a 0x31943358b45169a)) (q (w 0x13d402e827914da 0x13bc0128887056a 0xf400b80e502c6 0x37c27b801d01be) (w 0x9649c85f4803b 0x1dca01ec71d02be 0x1a2c3bc84ef004a 0x221c4fd40258e3a))) (q (q (w 0x1dcc27a803d004a 0x96345877909de 0x49c0ab815f0221 0x6c3a680250d8a) (w 0x7406f87810d16 0x9fc1fc823c807b 0x1eec094861b00bb 0x18f427a871d00e6)) (q (w 0x6c3a6873f0d8a 0x28d400e81dd01be 0x37c0128421007a 0x1a2c00d874d0f02) (w 0x13d400c4025803a 0xcbc2fa815f03ea 0x1de427787730d8a 0x74345801b0e9a)))) (q (q (q (w 0x77406f80250846 0x17d40af8887146a 0x108c3b986c5065e 0x6c3a6802509de) (w 0x743bc80df0d16 0x42200cc0df09ee 0x219a00ec01909d2 0x1db43b286bd10be)) (q (w 0x25f2012cd4f0a56 0x139c012403d91ee 0x7400c816f002e 0x940ab8c52804b) (w 0x5bc00b801b195e 0x1f600c801d09ce 0x1f43a681571959 0x5bc00b801b09ce))) (q (q (w 0x21ca03ec01d0032 0xe4c16b8aab03b6 0x1d3454185a5041e 0x5bc00b801b004a) (w 0x6403e87ed003a 0x2c1c3d48b74804b 0x9415a82b1015b 0x5bc657807d0fda)) (q (w 0x13a400c801d09ce 0x9f42d7401d8032 0x64276801c804b 0x762128c548033) (w 0xa9400c407d89e6 0x3961b2846a81bf 0x14941da842907ae 0x88c3a341098fba))))) (q (q (q (q (w 0x44635c87450e9a 0x17d20b1c9c512fd 0x7c400b887f0f1a 0x5be00b87790bea) (w 0x1d942f6896b16f5 0x30e4668816f0a56 0x5c00d811102be 0x1d342958ce88223)) (q (w 0x6c0b7c6b90e8a 0x1b1455d86c083bb 0x1af42b3873683eb 0x29140fa85dc842b) (w 0x256c2f641f596a6 0x295c0fa871510be 0x8e65a98cd083eb 0x57c0fac4f103e9))) (q (q (w 0x49c15c811102de 0x6406f80170036 0x5be5a882928223 0x85c3da8c3919a2) (w 0x37c16b82b902c6 0x88c5ba42798032 0xadc6508b4514da 0x37c13c827d062f)) (q (w 0x9e600c81110566 0xd9636286f10d81 0xae40fa82091111 0x13c416b88e506ca) (w 0x6408882b304f2 0xc1a0fac0df002e 0x249c1048b430252 0x7d42c2816e86ef)))) (q (q (q (w 0x236c10b836506ee 0xb5c47282b902c6 0x6408882b30036 0x5c03f827909e2) (w 0x2d44673411181be 0xc1c039856a83eb 0x2d3453683659686 0x9fc13e82b9056e)) (q (w 0xacc13c84f10222 0x44606f8019002e 0x162c13cc4f30f69 0x37c08887b906ef) (w 0x10860fc82d68723 0x116635c85650e8d 0x44427980df1871 0x13e450f8714892b))) (q (q (w 0x134e088812709a3 0x13e4269852b0685 0xd0e24a8111024e 0xd0c3a2852b0e99) (w 0x54c2e34343892a 0x1d2422e8461135e 0x44409384f90686 0x2af463f80ac8687)) (q (w 0xd0c056c2b3056e 0x6408884f301be 0x13cc5b087568687 0x280224ac0df0222) (w 0x9fc0a78b0d0102 0x2061f187530f22 0x18f40a9899f0be9 0x1c7439f833318be)))))) (q (q (q (q (q (w 0xddc29587730e9a 0x125451384f90102 0xe44279848101be 0x49c1a180190222) (w 0x319451387768103 0xadc133818b13ea 0x1dbc3cb80c704fe 0x2b20a9c4810ece)) (q (w 0x37c1a181530102 0x64088839109e6 0x1adc64386b28103 0x1ea20a9c6bf0bba) (w 0x321c38a43438f6a 0xdde3b285ed0e6e 0x17d439f8c870e39 0x13e41bb83430ee6))) (q (q (w 0x57c08884f301be 0x3c422540818102 0x37c04080ac8687 0x20600c811109e6) (w 0x1d9c3b782230d81 0x44427980810ef2 0x77400b408181be 0x8e461c40ad81be)) (q (w 0x55c0af84eb14ae 0x5c04084e7024e 0xc5a056c0ad01be 0x139c05687ed0566) (w 0x13b404080df0032 0x30ec38740818102 0x5c00d86b909ea 0x2b6040812701be)))) (q (q (q (w 0x1e0c44382b716d1 0x1c3c03987c90566 0x1d2447786b909ea 0x2b415280170036) (w 0x2b600c8081091e 0x78a088c1530d81 0x179a0a9ca571992 0x54c5ed873b1116)) (q (w 0x57c52b81270376 0x5c27a81111746 0x13bc093815f01be 0x29b206fc0ad0102) (w 0x13bc0888887056e 0x78a088c4f50566 0x2e8c52b81bb0476 0x1fc088805d124e))) (q (q (w 0x13bc06f82a5002e 0x64056808109ea 0xadc1b28b4c82a7 0xae402e8153110e) (w 0x5c03f84f50222 0x2b406f82b3054a 0x20427b80190102 0x2cd202ec08109d2)) (q (w 0x11d43d5407f8452 0x37e0588446815b 0x44617682e70235 0x185a08dc22d1669) (w 0x12b42a941538172 0x145c1dd8b0883bb 0xea4457822d0192 0x8e63dc8c448447))))) (q (q (q (q (w 0x17ec11dc27715cd 0x180218bc6490b72 0x2bba1b2c6ad0292 0x8ac2eb8a870492) (w 0x2cfc5774377972e 0xe4611589490902 0xeee11587a711ad 0x8e611c8377131a)) (q (w 0x30d224ac2770cc1 0x232211cc7b90472 0x135e11484d38192 0x154e1c880fb1529) (w 0x15645454317862e 0x1e440a3852b0b16 0xddc1118017062e 0x17422a882719e6))) (q (q (w 0x184a0a3cc350472 0x51c29586d715ca 0x231c27f414780ba 0x2b0211cc0bf10c2) (w 0x3ec3134317818e 0x4ec324812f0722 0x5c45878c108ad7 0xf942a98573972e)) (q (w 0x2ee424084f11656 0x15ac2b9839101f6 0xddc1dd8239018e 0x51c02e88270456) (w 0x1b8442e86ac828f 0x1745d085538dae 0x5c02e85530276 0x1ea436b4553828e)))) (q (q (q (w 0x14ac34685408b4b 0x169409d83310b16 0x1740a3855310f2 0x1cec295890a828f) (w 0x51e0a3877b0ece 0xcc611487a709fd 0x25242a0c4811771 0x98c135879a8aa7)) (q (w 0x171e3c386d08b5f 0x3f40c58a7f12ad 0xa7415482ad0096 0x1b72346c22b038a) (w 0x154a2e3c6cf0b8e 0x171e2e385538456 0x1b62378c52b1815 0x1ea44a4878398da))) (q (q (w 0x1b42378c6f10dba 0x1e1e07d86270432 0x1bc605886490de2 0x32436785870da1) (w 0x180c36b852b0de2 0x1b7463885a48de3 0x1b42378c6f10776 0x33cc37844418882)) (q (w 0x19243c385c68de3 0x171e05880c7017e 0x11061dd84410db9 0x31c22045c78b8e) (w 0x1bc42e383e50d9e 0x2c2a9444180ba 0x171e341829c8aa7 0x1a0e00b89610881))))))) (q (q (q (q (q (q (w 0x2ee2378c961002d 0x157c38647878456 0x305c3ae47978e36 0x110409d86828f37) (w 0x86415786388883 0x6a210cc0b10e76 0x8641dd87770a56 0x6a62208767028e)) (q (w 0x1b4210cc55d0edd 0x1106356852b0f4a 0x1a0e35987a50e19 0x31a23d3c4f10f69) (w 0x118422e800106ea 0x2ac21bac3ef0166 0x150c28247ab89e2 0x11022a1c1ef0b16))) (q (q (w 0x6a402e86d700ba 0x191c2b386548883 0x4ec37884408c8f 0x159c36844418882) (w 0x129e25388c88de3 0xf8c1f283db178d 0x1eee04f89548f5f 0x6a436088ff0f51)) (q (w 0x33da0d4c4410ece 0x13cc6214441892a 0xa74115807c892b 0x2d41ba407d838a) (w 0x3205ac0f7023e 0xaf45ba43758062 0xb3c13582670316 0x1edc5888c4d0a56)))) (q (q (q (w 0xaf41ba80868fbb 0x7cc2f68057029a 0x1f741bac75303d6 0x2c44626852b00ca) (w 0x2d43098ae30f6e 0x117420d841f0c6a 0xfc39b80f7140a 0x14ac3a886f30cb2)) (q (w 0xdd403a85ec816b 0x107c31a82cf03e6 0x31343d783a11302 0x2d42a38791018e) (w 0x2c44668852b0e6e 0x1742d2858b0f6e 0x29e205ac07d08aa 0x2d21bac6ad0aca))) (q (q (w 0x6a40a3807d04f2 0xdbc27c871480fb 0x1a342128b66816b 0x196607d87a90ea6) (w 0x151616785450a09 0x53418987d30119 0x7ac0f985ed09f2 0x162c2a382cf01fe)) (q (w 0x1e445e380c707be 0x2d44ff83e307ca 0x17432c85a50f52 0x1140d4814708aa) (w 0x145a05ac07d0096 0x1a3424a40ff874a 0x24bc5a4454781f6 0x121c246873509e6))))) (q (q (q (q (w 0x2d413c85478a8e 0x1f603e81470352 0x29205ac3170bf5 0x22bc08d822301b6) (w 0x162c588822d0752 0x16c422a89bb0192 0xa7218bc07d0f52 0x16d22d2c1c70452)) (q (w 0x5c432a855f0f0e 0x5dc06882888b6b 0x2d605a8c1102ea 0x16d4088c3c30222) (w 0x62c45141778c8e 0x24bc04e848d09fe 0xab462185b5920a 0x169414e82a90902))) (q (q (w 0x1bc435646598452 0x16bc05f84408de3 0x12b4678822d0de2 0x110632c8bc707ca) (w 0x62c45185b50f35 0xa741548481055a 0x32411485a509fe 0x1da213cc27909ff)) (q (w 0x1d94156855d0b6a 0x169414e82a90902 0x13cc6a845af8452 0x5dc13c84410b5e) (w 0x51c22a805d062e 0x16c213cc07d0352 0x2ce439343178f52 0x11044d383da8883)))) (q (q (q (w 0x1ea439b8635083e 0xc5c050809901f2 0x1342220c27900fa 0xc5c05080990f5e) (w 0x1f422087a904f2 0x5da18bc05d0352 0x175c482417788aa 0x1462220c0a1092a)) (q (w 0x12b46788269015a 0x28422082150b0a 0xc5c0bb809f0132 0x6a402e807d04f2) (w 0x2b609d8c7280fb 0x4ec3664177855e 0xc5e09d86d684f3 0x4ec32444d18f52))) (q (q (w 0x1f402e84d08b5f 0x5dc09d83748cb3 0xdd609d86f082ef 0x17403e81770cb1) (w 0x2c8203ec1a9028e 0x110459041778a8e 0x205a0bbc1770b72 0x13cc10c465980fa)) (q (w 0x71414e822b0eee 0x16d460742199642 0xab414e84810ede 0x16e411485a50552) (w 0x51c32c82191642 0x196210cc07d0352 0x6a40a3821902ee 0x2584345407d80fa)))))) (q (q (q (q (q (w 0x1f43bc805d0dbe 0x5de4718424828f 0x6a60a381c50b16 0x9040de818b0021) (w 0x32403f822f11ae 0x170c2c587b9084a 0x51c03e87610352 0x6a627c814680ff)) (q (w 0x16fc00080b307e1 0xc4c18c82eb0b76 0x2b8c058807107be 0x199c23083e30f2a) (w 0x17436f875f0e06 0xdbc3b58537007e 0x1c741f584190836 0x1b142c587b90352))) (q (q (w 0x1f439f877900fe 0x90c06d82888003 0x22bc13480a50316 0x32411683a90236) (w 0x170c4dd8757007f 0x1f402e81470002 0x1b142a9877c8003 0x1c639f85670abe)) (q (w 0x8e431e8ab70d01 0x1b143c085a5055e 0x1cfc65185670ab2 0x1c7203fc5c308aa) (w 0x1c403f40b387d6 0x402e807d0dbe 0x1b144a4877c80e3 0x1cfc65185670abe)))) (q (q (q (w 0x13fc01f8bee80ff 0x1cfa01fc4d70b4a 0xfc08dc6c50ace 0x4038807f0b86) (w 0x2412000c05d00fa 0x13c4059403f88ae 0x162c212803f0902 0x3ec31e873f083e)) (q (w 0x4075807d0ef2 0x232410b8296807f 0x1b1434587950162 0x1b7c01f873f0ee6) (w 0xf6a038c07d00ba 0x1e541f180b1153a 0x1cfc199836f08c2 0x1dcc03884f90e3a))) (q (q (w 0x1b7c01f89bb01d6 0x1f4000877900ba 0x1b142788c4e80e3 0x13cc34540b38e7e) (w 0x1f401f80710166 0xfc3dd85c2807f 0x1202038c00100fa 0x162c212851909e6)) (q (w 0x170c050809f00e2 0xfe03e8001007e 0x3ec2788afd0d15 0x15643c08ca30a8e) (w 0x110411c40718e7e 0x161c30d80710b86 0x1cfc00085850e5e 0x135a059c07d007e))))) (q (q (q (q (w 0x2cc03885c30882 0x46c03e8001007e 0x1b7c09d807d007e 0x2bda000c05d00fa) (w 0xfe1d682f50762 0x254a038c4ed0001 0xabc0e283bb0162 0x1d5c1158391053a)) (q (w 0x2ce26b811080fb 0x74c27684e7039d 0x43ab822b053a 0x1ea439b407d80fa) (w 0xfe01f8a38828f 0x2c406383710c25 0x13ac5ed87148353 0x162c668852b0002))) (q (q (w 0x172a03ec07d002e 0x13b403e421981ee 0x261c28c407d8002 0x1f40a3422f845a) (w 0xa5e2738c4280fb 0x1872175c4e70db1 0x2cc11c873107ce 0x115402e83910fee)) (q (w 0x13b41dd80b10ab2 0x2b9430a40b38002 0x139c5148553018e 0x13b41dd82eb0166) (w 0x158c000805d0456 0xbae27387b48167 0xa5c05983198002 0x2f92059c07d0002)))) (q (q (q (w 0x72c306437189ce 0x139c5148553018e 0x8ac27683bb06e2 0x2cc36882970632) (w 0x1f6000805d00fa 0x15ca059c0a31311 0x29ec36643198722 0x12bc01a832c86e3)) (q (w 0xec627380008723 0x7600084e70039 0x23221f3c1110fd5 0x84458c43f189da) (w 0xbfc25783910a0e 0x19bc30a421186aa 0xfbc54587911a1a 0xf54108836b08c2))) (q (q (w 0xfc407e80c7138e 0x1a34156857709d6 0x3ec124821b15de 0xeac0888051008a) (w 0x26cc17380a1091a 0x1741158905125e 0x7403e800108aa 0x8465a581118902)) (q (w 0x129a1c8c1111871 0x334429587650352 0x84403e80eb0722 0x4443da8147002e) (w 0x2bea03ec00109da 0xec403e409f813e 0x8e4157856a80fb 0x162a088c0ad19e6))))))))) (q (q (q (q (q (q (q (q (w 0xc5c295811106ea 0x13b400e807d00ba 0x4ec36a407d8002 0x170c03f87568223) (w 0x321438e407f80fa 0x25243b984eb055e 0x313a0d4c5c30632 0x1cfc0d486c509d6)) (q (w 0x17436f813b0002 0x1c403f807d0d16 0x1cbc2c3861a80e3 0x1fe26b82390f72) (w 0x7411684d31375 0x1fc362856700e2 0x1f436f813b0e7e 0xa4a00ec07100ba))) (q (q (w 0x72038c2cb0f5a 0x1c3200ec00109da 0xe7203fc44d08a6 0x2c3c59741a9899a) (w 0xac415a865e8423 0xf7c1d28a308473 0x243e388b712f2 0x1adc5a888b48723)) (q (w 0x1cda1f7c44d0e72 0x8e41f743f1889a 0x20c133827d0473 0x2124065839105e6) (w 0x11343a044198f8e 0x10640c682388837 0xe4417987c70106 0x2b9a11cc8490196)))) (q (q (q (w 0x1ec226873b131e 0x9ac14481ad0056 0x1a141348267044a 0xbcc3e38083061e) (w 0x229c42480cb0722 0x1cec11d860c8057 0x22c42f08127089a 0x20c11c88a70056)) (q (w 0xde4179884d0006 0xc3c3e386850722 0xae27c88490196 0x11bc58d81570511) (w 0x289451487fd031a 0x8ac10888d71526 0x1204001802b165e 0xeb418786851152))) (q (q (w 0x1f1c40180051172 0x32c03f8a3f0012 0x113439a402b9092 0x23e2015c02b00f7) (w 0x1fa11cc2f309aa 0xae015839189e2 0xac20cc4eb00fd 0x110627a807e8057)) (q (w 0x113432a402b8056 0x1f1c10d846a88a7 0x26cc24689c71006 0x1fc3e385150a32) (w 0x21240648453001e 0x1cea253c4810056 0x7ac0d844d3889a 0x132c26d85a1001a))))) (q (q (q (q (w 0x10c03b83550072 0x22dc258833506d2 0x200c23583f707a6 0x28843e3800f100e) (w 0x22dc4e388548073 0x1adc19785e68363 0xcbe22687390cf6 0x13c426983d382be)) (q (w 0x1fe43e3807f09f2 0x229a258c07f0f8e 0x1fe409384b10476 0xe42168b410362) (w 0x8ac12f825b109a 0x12042538917144e 0xfc406384f109f2 0x324229800f00fe))) (q (q (w 0x212403d84d30056 0x148407f40398f8e 0xfcc4e3897c81ff 0x1f1c1d28bc08363) (w 0x3943e3425f801e 0x12c60f78a4c81cb 0x6c412f80e507ad 0x324229807f0f8e)) (q (w 0xe4424807b0056 0x97e1c8848081cb 0xf4c3e340e581ca 0x8ac4268a1d07a7) (w 0x11c448b84a7024e 0x2d04269858309f2 0x13c401c81b1018e 0x1f1c07288f71006)))) (q (q (q (w 0x114c03f807b001e 0xe601588490192 0xe2072c4b1114d 0x2694426403984be) (w 0x145c0d8c3e30a36 0x129e11683a9115e 0xfba197c32f09a5 0x1f1c1e9846f085e)) (q (w 0xcba1f7c91709a6 0xda427c80770776 0xe9417f8335079e 0x1ec3e388a91052) (w 0xfc426984a708a6 0xf3e01588490072 0x129e3e387fd08d5 0x135e27c891b07a5))) (q (q (w 0x229c27c84b1122d 0xbfc46c812709ae 0xf3c25384d3074a 0x20a43e388a900f6) (w 0xf6a1e7c8490072 0x13c41e785130362 0x212401c83f109a6 0x200c1d288a48363)) (q (w 0x97c0d843cf86f2 0xe4414807b079e 0x146201cc7c71092 0x1fa0d8c22d0752) (w 0x6a445340398072 0x4413e823284bf 0xcc42be88a509b6 0xacc08488c9130e)))))) (q (q (q (q (q (w 0xe4015858909f2 0x1fc06488a90ffa 0x1f1c03d80131092 0xfc4269884d095a) (w 0xf6c5e98a1a8467 0xfc427c8917130e 0x1fc06488a90ffa 0x21343e3807b0026)) (q (w 0x4c1d388a4879f 0xf3c45343a79152 0x212426980390466 0x1cf2119c02b08a6) (w 0xfc44f983cf889a 0x13e446444a789a6 0x97a051c0c90146 0xac48b833107a6))) (q (q (w 0xde423784f907e2 0x1fc03d80c9074e 0xf8c253425f8f8e 0x212412f841a87a7) (w 0x113439c425f89a6 0xfbc49380e48963 0xd9c48b833113c6 0xd4c21784d309f2)) (q (w 0x28c1f0846507f2 0xe9c1bc84b104be 0xac03f87c700f6 0x261a051c8490192) (w 0x8cc05183db09f2 0x1fc01584530192 0x179a015c84d1092 0xe4401540a3889a)))) (q (q (q (w 0x584152832e8057 0x8ec45389cb02ae 0x2d04401846f024e 0xac00783f907e6) (w 0x13e448b807b09a6 0x21343e3884900fe 0xadc270857c81cb 0x1f1c01c82b30212)) (q (w 0xdac1c183790c9a 0x134c1f880e508d6 0x1f1c424807f09f2 0xfdc42740e5909a) (w 0x3c3fe80e48213 0x1fc084807b0056 0xae3e380391092 0x106c426803907a5))) (q (q (w 0x160c4a240e58056 0x39426684ad0f8e 0xac20d83f1109a 0x106a072c4b109a6) (w 0x213401580e50fc6 0x12c401c83cf09a6 0xf5a015c07f09e2 0x114a01cc2e705c6)) (q (w 0x28a072c00f0026 0xaa051c4d303e2 0x2732015c07f09d6 0x8ce23f81711342) (w 0xae03f84f50055 0x97e45b834d1435 0x229a197c3a51325 0x113434d433182ba))))) (q (q (q (q (w 0x153c5a0402b8056 0x160c44a83e307f2 0x1fc42487c70b12 0xf3c426851d0056) (w 0x13d45d784a686cf 0x213403f87c706ce 0x133443583f086cf 0xe0426984f5074f)) (q (w 0x160c258836706d6 0xe44426807f0f8e 0xcc45a043678836 0xac3e3827104de) (w 0x13ac44f84d28663 0xf8c19884f507e2 0x1f1c03f846b08de 0x240724391909a))) (q (q (w 0x160c45089bc81cb 0x22dc3fc83310b12 0x1ec072836706f2 0x212427a83f1095a) (w 0xe441c084d3109a 0x1ef21e9c07f0f8e 0x1f1c23583f307ee 0x12b42c189e087df)) (q (w 0x134c426844107e2 0xfbc1b587c70702 0xd9c1e9807b01ca 0x12b4450884900fe) (w 0x2134198844107e2 0xe0426985890b06 0xf4c1f7825f0ff2 0x1ec07283671092)))) (q (q (q (w 0x262a12fc07f0f8e 0x21ac42643679186 0x264c20d83f1099a 0x134c45b83a50faa) (w 0xdac1c083791006 0x1f1c2c184b10722 0x2124072807b00fe 0x97e03f84f104be)) (q (w 0xfdc3b0870505fd 0x10642de84d286f3 0xf3c42684170962 0x1fc08487fd0836) (w 0x97c03d80e51092 0x42603f84f10f8e 0x229c0af80a30a01 0x12b43e385830352))) (q (q (w 0x28e26984cd109a 0xf8c1fc896f1681 0x16242c180a308e2 0x12b401588490f8e) (w 0x952051c84d09a6 0x22a43fc80b10662 0x28c20d87fd07ee 0x13e41f889170312)) (q (w 0x1f1c2c4841909ea 0xac03d807f04be 0x12c4424884d01ca 0x106c4c983a68057) (w 0x200c3fc84d3074a 0xdac23384630702 0x1f1c2c184b10056 0x39403d807f04be))))))) (q (q (q (q (q (q (w 0x13c44248109109a 0x4f4486402b80fe 0x1fe18583d880f7 0x1b02051c8d1059d) (w 0x3962ee86b30f46 0x1afc36085a30d8d 0x6a645b87f88213 0xbfa12fc31b07ad)) (q (w 0x8fa198c7590dfa 0xe0617482e70026 0xe46300813d0c49 0x27521d3c52f0d45) (w 0xac2c543cf8056 0xfbe43e869087a7 0x1dea1f8c52f15d1 0x1d0220cc5950b1a))) (q (q (w 0x106e3ba871f0896 0x1ce2220c9830e81 0x27243124097812e 0x1adc35986bf0d8e) (w 0x8c00f83de889b 0x114e220841a803f 0x1b4436c8b270dc1 0x111a23fc6db0c4e)) (q (w 0x2d743a044478056 0x1de2253c7750e3e 0xf6a258c58d0b1e 0x4b42ea40df81be) (w 0x133447844d3826e 0x4a442286150c1a 0x1c4c5ae875489af 0x13861c3873509b7)))) (q (q (q (w 0x1e94091806b0bcd 0x13fe01586830056 0x17da280c02b1301 0x14bc546452180d6) (w 0x1c7429587148a8f 0x154e1d085008a9f 0x31ba2b5c02b1285 0x14e454645838056)) (q (w 0x1d1c5ab864a8b0f 0x34ac5b8860e8b13 0x9e613c870e8b43 0x1d1c2d2c13b0db1) (w 0x16ee09d86d08b6b 0x18222c4c5890e65 0x164c2dec71d124a 0x1c3c38f86cd07f2))) (q (q (w 0x182409e862a8b7f 0x1b341fc83f701ea 0x30f209ec70f0e26 0x17862c58c970686) (w 0x18ba326c7890d39 0x4a43014659825a 0x4cc2fc465f8c4e 0x1a5a26bc4d70ccf)) (q (w 0xac38f871d07e2 0x178601585e087e3 0x163439f83430c79 0x110422545e18bc2) (w 0x12c466d44418e82 0xac52a46818056 0x1d4651e86d08d07 0x16d23a9c02b08b9))))) (q (q (q (q (w 0x115404b875316ba 0xe9e1d387728eaf 0x1cea3c3c02b00ba 0x4ec1f5478996ba) (w 0x1e5609986ca8f23 0x1e6e274854f0b15 0x2a321dbc3b712ed 0x6ec45f47ad987a)) (q (w 0x1ebe39c86d10bce 0x1c5c2768867108d 0x2d4a3dbc71f14c6 0x2d7431b8073025a) (w 0x112c36c47bb8056 0x1f1e5a888668f7b 0x1dcc2c687871339 0x115c4bb47dd96ba))) (q (q (w 0xa2c3f880f709d2 0x115e0158417153e 0x211c22b87c70e71 0x11043ba445789da) (w 0x139c20b87b708ae 0x1b344468ae08883 0xccc48e44578e3e 0x1ebc52b8ae28f6f)) (q (w 0x49c0ab815508ae 0x13842768471108e 0x1104273842b082e 0xbcc17a84368883) (w 0x13864168a8c88af 0x1b4c36f882d16cd 0x154c4bb47af8056 0x1fc420b84e90f8f)))) (q (q (q (w 0x1f8e22084570516 0xac22e83ed0fbd 0x121411b87e087db 0x11742b8836d075e) (w 0x10dc1a0802b08be 0xfb4274848111ee 0x1f8c39986eb0e1a 0xa2c3f88509082e)) (q (w 0x1b6211bc4410fe6 0x1b44366834196ba 0x16d211bc417046e 0x8dc13c84170f6e) (w 0x1cca1b6c02b0882 0x8dc1b683af8b76 0x201428b42378882 0x8de273823686db))) (q (q (w 0xfb6015828b0935 0x1d1a242c28b1869 0x28641ed449b96ba 0x1f7e23a803c8f6f) (w 0x120447b855312f9 0x1fc420b84e90fc3 0x85c44847eb8516 0x20160dd88848ff3)) (q (w 0x174423869b00e6 0x1c34274873709da 0x1a6a40bc02b0e72 0x1ea439f48278a72) (w 0x205c27787370fe2 0x8dc3f187330b22 0x8de015828b0882 0x8dc2738417094d)))))) (q (q (q (q (q (w 0x106e20b841a846f 0x106c27783ed0ed9 0x1d0407b883b0f02 0x97642a825c87db) (w 0x316a20dc02b1085 0x972220c4b1082e 0x10ac21784a78aa6 0x205e3dd86b48fc7)) (q (w 0x105c3f1802b082e 0x11043de828b0fe2 0xa2c3f8841701ee 0x14ac36b4441846e) (w 0x11043f047bd8dbe 0x25c14587f1082e 0x1212220c237082e 0xe9a242c02b0962))) (q (q (w 0xe9a3f0ccf90b46 0x1f342c447e396ba 0x105c2208097082e 0x8dc2424441846e) (w 0x212650c825c9087 0x23c461e842b085e 0x33e4266880b0666 0x17442187870f86)) (q (w 0x12c414587f1082e 0x21360158441046e 0x1ad23c4c6830f11 0x1c3c2a7880b0036) (w 0x2d7435ac02b0962 0x5c27b876490bb 0x1d1c3b9801b0a56 0x121435a87e310ba)))) (q (q (q (w 0x8dc2588417109a 0x1a02242c02b0882 0x121401584b100ba 0x8dc14587f10882) (w 0x12161c784708883 0x146c2a980f706d9 0x1fc420b8571082e 0xdb611b84b10516)) (q (w 0x2bba2b8c7cd0e99 0x8c2340c183090e 0x7c444746b58752 0x182409a8d288f9b) (w 0x1cda426c02b0e1e 0xf4c295885d89de 0x1cfc258828b0fe2 0x1cdc295884290bf))) (q (q (w 0x11041b6873f09de 0x1b6c2d186d886db 0x1c5429c86968883 0x1f4604d87d09087) (w 0xfaa430c07316a5 0x14e43524867826a 0x14e42ed486b8ece 0x105c277845290e7)) (q (w 0x13bc3ba487986da 0x4cc42c487d951a 0x221605880c70c3a 0x221443eccbd10f9) (w 0x21e407a830907be 0x16743a0871f0ec6 0x21e611b836d0ef6 0xccc1adc02b06b5))))) (q (q (q (q (w 0x21e43a784ef0eea 0x1c7c14587f1082e 0xdb43bd86e10e82 0xedc31f4879846e) (w 0xede3a08417153e 0x2216015836d10f2 0x49c0aa8b470bed 0x17dc09b8b469113)) (q (w 0x10ac44484711546 0x1d0438f8763110a 0x2602442c36d0dc2 0x115c4bb88898742) (w 0xa2c3f88417110a 0xac43c836d0e82 0xac02e887c90f3 0x1dec3a087810b2a))) (q (q (w 0x21e41b6871f046e 0xede01583b6846f 0xf5a442c4190f01 0x3d4238831b0aa6) (w 0x1fc420b83b702ae 0xdb43a087630516 0x1f1a1dbc23710f2 0x105c11b83b708ae)) (q (w 0xdb43a0828b0fe2 0x2b7c158866a846f 0x4f42df436d856a 0x13a440b847e827b) (w 0x1154277813d082e 0x1ea1dbc02b046e 0x1b44317807b84ee 0xfe41db873f0c1a)))) (q (q (q (w 0x106c3aa43b7846e 0x215427783a108ff 0xedc58a87350e26 0x4f21dbc237082e) (w 0xd0209ec23708aa 0x139c27680170f76 0x1ec31c43418056 0x1ee36d87790c2e)) (q (w 0x1b5c2a9c52b1339 0x18522dfc8330dbe 0x135e26b8773124a 0xb42333c12d0ccd) (w 0x135c3338ae103de 0xd0403d85bf0b46 0x1ee015883307f2 0x183436889a30c5d))) (q (q (w 0x105c09e807b0e7e 0xedc11b883307f2 0x2c5419b876080f7 0x1fc441983b700f6) (w 0x1ee01582370516 0x1c741f8858d00b9 0x4f6015828b0fe2 0x1ce42c6805d0bc1)) (q (w 0x13bc09e87dd0e7e 0xa2c03d87f1082e 0x174118413d8056 0x1a041d4858d05a3) (w 0xac0c188550ec2 0x153c2c6899c866f 0x32321a0c70d0e3a 0xfc601583b780ba)))))))) (q (q (q (q (q (q (w 0x139c31e83430ee5 0xd041f884b10b1a 0x1cdc2c687a88683 0x2c5409e83410e7e) (w 0x1fc420b807b066e 0x1ee01582370516 0x316a09ec80b0b15 0xa2c3f8841709d2)) (q (w 0xcde03d84ef0fe6 0xcdc27487570b11 0x13bc3f983e3082e 0x1d2219bc23700f6) (w 0x14ac3b343419182 0xa2c3f8850087e3 0x1ccc2dd845c89af 0x12044be83a109ae))) (q (q (w 0x135e01587f307c6 0x19722a9c5530e89 0xac3f9855309a2 0x217a268c3e30ae2) (w 0x105c26b84d109ce 0x8dc1dc828b0fe2 0x182219bc33700f6 0x1172268c6cd12ba)) (q (w 0x17441744d799e6 0x105c32545538056 0x15c638787470666 0x17409e45bf8e66) (w 0x1ec19b85bf0b22 0x1786015828b0fe2 0x1f8c22287890edd 0x164402e85e10fd6)))) (q (q (q (w 0x1fc403d83370b7e 0x178601584170516 0x83c55580310121 0x117439d81390bce) (w 0x17843868c97088a 0x105c201805d029e 0x115c21d83e30fe2 0x10dc1a983510696)) (q (w 0x1ec2df85910772 0xac1458337046e 0x1c341b7873a829f 0x1fc441d83b68b7f) (w 0x1d122f0c02b0516 0x1782325c02b0c9a 0xcdc03d814f09de 0x53e29c83d280f7))) (q (q (w 0x1cda19bc2850841 0x10643d44421904e 0x114c27784e70eda 0x1fc420b8b150f02) (w 0x1ec3b182370516 0x32f42c542378056 0x1e04337876c8833 0x1ec1f644538eea)) (q (w 0x14e4355407b846e 0xfb60dd8b58846f 0xe9a2f0ca630e2e 0x30e22b5cc970ad6) (w 0x1976015864d8516 0x1972337c02b0821 0x15ae14587b50ad6 0x178601585e116bd))))) (q (q (q (q (w 0xac2768861002d 0x153c28584fe8eaf 0xac145870d14c6 0x142e3f18c9689ff) (w 0x34fc27b8a5b002d 0xac18483df0162 0x16f62de86cc8f13 0xdfa1cdc39b0ec9)) (q (w 0x19745a8839b0896 0x112e3c485bd06ff 0x112c0938485124d 0x34fc285865c8897) (w 0xc241ef80b1018e 0x1ed41bf84fe8a17 0x56c238437f8516 0x142c1bf44ff871e))) (q (q (w 0x1b3409b85e286ff 0xf5c06383a10ad6 0x49c238831b0fa6 0x105c22584ff06fe) (w 0xa2c21882bf0ffa 0x166438e437f80f6 0x3c44d6444b8d9a 0x166431e87730a17)) (q (w 0x1664368456b8056 0x2e3c36d45bd8e7e 0x2f6c00b47899072 0xc2c2e647bb8056) (w 0x49c27687ba8b9b 0x112c2de87890fde 0x10c415f87fd06fe 0x30f21bfc28b00f6)))) (q (q (q (w 0x1f1e417882d028a 0x1f761e98943074d 0xac3998a8b08b9 0x17262e486088fc7) (w 0x33e461e8c5f105d 0x18c45ab89a88fd7 0x209e01588178e8e 0x1b4431781450e65)) (q (w 0x33e41f5882e9073 0x1d463a887e290bf 0x17843ab80ad104d 0x17840a3873e8bc3) (w 0xa2c3da841709d2 0x1786015837f107e 0x202c30480c70431 0x1b3438e858b15ca))) (q (q (w 0x866015883f0e1e 0x172a3abc02b1a51 0x126c0158757018e 0x3dc14587b50fd6) (w 0x18c224dc83f0cba 0x2b605686d3025a 0xa2c3da849b0431 0x34943994219815a)) (q (w 0x2b410c870d0937 0x8661bf84170bc2 0x172e015883f0f35 0xf6c11f809b0a31) (w 0xdfc41f864c8bc3 0x2d741cd464d8056 0x105c32684e90eaf 0xa2c3da837f0b96)))))) (q (q (q (q (q (w 0x14ac27487368b97 0x1ed42e5873f07a6 0x172e1bf883f0516 0x193614587b50a01) (w 0x10cc14587b5094d 0x10ce20b807b086a 0x197421987570a9d 0x8641bf883f082e)) (q (w 0x1cec2dd83ea8433 0x86438687330867 0x86620b837f0b96 0x1de208fc02b023d) (w 0x304070437f87e2 0xac3d243f1814e 0x172e2738788894f 0x37a337c5670cdd))) (q (q (w 0x3dc015866f0742 0x13bc62940df882e 0x1d3441f82190f37 0x37c015807b0862) (w 0x2c408f40df8ace 0x25ea3d2c30907be 0x9dc67b84ff12b6 0x1cdc29583d30596)) (q (w 0x1ff42188b510f4a 0x1cfc36887330b7a 0xa2c06f87350e1a 0xbcc44040df80f6) (w 0x19be07b866e8f4b 0x1fae38684e71a49 0x1e944bb83a10cde 0x115410c841709de)))) (q (q (q (w 0x129c3f5486181be 0x37c22a883f082e 0xec3b047eb8432 0x103e065840e8077) (w 0x1f0c01d83050762 0x1ec43084ef0fd6 0x37c22a883f0432 0xe8433740df8056)) (q (w 0xac49586308763 0x1fac15f87fc8fd7 0xa2c20b89770742 0xc6c44483d690c3) (w 0x13bc43087a508e2 0x49c10c807b082e 0x2186015856701be 0x2184218879b0e99))) (q (q (w 0xac2b3821900f6 0x2a8c0a085e690c3 0x10a421884710c5e 0x218439a86d10e66) (w 0x86406f81270b96 0x514317414180f6 0x1ef42c548618da2 0x172c09d802b0ace)) (q (w 0x86406f814109de 0x37e06f81410b76 0x5062cd859f0db5 0x322a10cc5390d39) (w 0x2d74405459f8056 0x16242cf865d0f0e 0x1c745ae87728b3f 0x142c3aa45cb8b2e))))) (q (q (q (q (w 0xac39a87130c66 0x165c2e5873e8a17 0xacc118805d0b12 0x144c1d485150ffa) (w 0xa2c28584e90902 0xac20b807b01be 0x49c0af81f48b13 0x5c2c487a50fde)) (q (w 0x7d601580df09da 0x165428a83a905a1 0x60c24388550ec2 0x10b421487fd0662) (w 0x20bc1e942d18056 0x162642f858a8663 0xf6c28b80c10461 0x17420b859e8b97))) (q (q (w 0x1ad4543459f8056 0x167c00b84f712ee 0xa2c168883d00ba 0x1ec06f81f50566) (w 0x165438c459f8056 0x16543b7465d8e3a 0x165439d48558ee6 0x1ad428948798e7e)) (q (w 0x1ad627b8481150e 0x145c2e5809b0199 0x2b3a04dc3db12f2 0x1ed4280870d16a2) (w 0xf7c058802b0516 0x8c428a84810612 0x5c04d83a10752 0xac159828b0d6a)))) (q (q (q (w 0x8c612e84808137 0x172e17a82f30a26 0x172c1d0850110f1 0x7d42cf809b00ba) (w 0x37c3da807b082e 0x1ec15c802b0516 0x165c38e409b81be 0x165c58341f58e1e)) (q (w 0xac09e450196d2 0x8c611885e08b3f 0x6ec43f85970e8d 0x172e015828b002e) (w 0xbfa04dc21b0135 0x10a421682d1091a 0x179c0958b5285a3 0xac38680730c5e))) (w 0xbc3 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,72544035503384064554704990),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,11677712430),(12,1135013221251416158),(13,7121267441558950232111),(14,69519986829800173726343262),(15,118761685377159),(18,8929093428670369226921),(21,95),(23,65289410570967669760229511),(26,7822338328240803946633),(28,14497276099),(29,15436914807),(30,1135040711928553682),(31,73148498557346151113310342),(35,6494024117452704669832),(44,6862837365446495436822),(45,8855473062466227486767),(46,106115154051166),(56,453131393819600686969402949658),(61,76171292748755189823455291),(62,69519986739724882174287966),(63,7969961829224621981831),(64,1035934029449265246),(65,1094498417932353582),(73,282270278373146871828672757766),(74,534854176828936409132123234440),(75,1080992561818730586),(77,601709589407576045718154526779),(79,133605830647955),(81,6715299460346743750688),(86,123158188490785),(89,116010826260627),(90,532372856879338791031484235862),(111,601705660214190348888006197307),(114,72543150073184821325602874),(121,14942272563556993163270),(122,8412728729037172129949),(126,8412526040113757782171),(127,1139544310817661106),(128,105558351282222),(132,9298240005715526385722),(136,125906967076897),(141,12483256440),(142,3468397731017618800654),(143,2147696662),(158,7600878283877448925262),(159,702645114417979425),(160,131954281291873),(161,837755298705260571),(163,8486078801737027403866),(167,70376932302903),(169,1080947480969535511),(177,8486331036855090684078),(179,2028404386284037923462673126735878),(180,194621209395299),(181,873790146729820294),(182,873792345753075846),(183,85770094731314),(184,124804368777350),(185,1000285777286411091199117246489),(186,873791246241448070),(187,8486344547653435736183),(194,1026919682631073959),(204,574474002033400409435051335854),(205,43432655667217),(212,626466576952123673864243265696),(216,1094498968694874259),(225,7121285486747543805980),(229,66524815818777),(230,1053944579064430763),(231,1053937981860438154),(232,133050571612176),(235,76171182140358783877128334),(238,3772845135503627740111879551795256),(250,123159127793742),(264,9298253512116429840519),(266,126456320450662),(268,1008906380075917408),(269,2007261),(271,5756032717176168636448),(272,1040450275608486038),(273,8966126544349155229843),(279,8966153571994233585811),(280,40380046990669158686786263525182881974),(281,70730536237648054674604166),(283,1135007169977966695),(284,76473561160204537420161218),(285,4464621008332886638617),(286,65289927187904618030137497),(287,8966135548799832473746),(291,599232499111769452597506064552),(294,4390680905253208326191),(296,544971292731129894),(297,544983388030165042),(300,118761684787223),(302,601708682528739388760551686338),(303,972895731106586825),(310,4169256924873861890073),(314,4169446078257234583566),(316,1008919579114192929),(328,58827831918639),(331,16242319483),(351,125906967806108),(353,571997215223571449766892273814),(360,42041764586510880925261036769775198394),(364,80273610948675),(373,16174760059),(386,9335079443521531822237),(387,810742502202245148),(390,1035945572509343772),(393,1035941177416278150),(394,1035945575462789254),(395,1035933474257379361),(396,623995230529717794923883937926),(399,896308694488260742),(407,8966158070098450620623),(408,1008906380680052832),(411,869290946692645017),(413,128656686547147),(414,128656552321162),(415,128656686538890),(416,8855491120847081283680),(417,3948017612972643278877),(418,72846193360509895997669536),(429,4381532825482060424397408585769034),(432,463918595677175855),(434,7084387477404552478753),(435,73450250387850510396645450),(438,9298028294199628144764),(440,8486466157489234174016),(442,864793391291703329),(443,1135040709310996655),(444,8302012232500166361208),(447,131956831346800),(448,133603750527158),(450,67707557569739948162424879),(451,8892357587952331268290),(453,8892357580805304238225),(456,6862891440529069260833),(461,128658296463466),(462,4464621031976145002543),(467,128655075237994),(469,117661972979858),(470,133055135768722),(471,123158187950113),(472,116004651491387),(475,1035934025758228574),(477,73450729886136376067539078),(480,73752592532275843088703636),(486,531476438915244054),(487,70376932450359),(489,8590934134),(499,67706930272382543671115862),(501,508960090381475872),(502,58827831894042),(503,864791194214334521),(504,65289927079803932852248712),(518,1089989871509602502),(519,972895730502393991),(524,9297978738658862121054),(525,4612167954171159003215),(528,126456051982426),(529,9298253514865611595959),(530,16242229367),(531,927820696128970767),(537,8855301899841528610895),(541,138553499295900),(542,1089956881932107809),(544,8855491103254895099968),(545,36574359938868021761269815),(546,549504033309335631),(547,85765866651670),(548,517963990832963606),(549,113262583619662),(550,9298212968724599898170),(551,47832514355238),(552,47830903496718),(553,76170960747846425438281807),(555,138553499295945),(556,1053965470590263392),(557,1080969473349263407),(572,7895891064023134167054),(574,4722875446808652931120),(575,70730609619242102758719567),(576,15705358563),(577,139099496489018),(578,1013428676904353937),(584,38690017061723814897672240),(586,16241778811),(587,1026942225639678146),(589,8855446012280691089440),(590,4353895526037841174575),(595,70376663769147),(600,16107184253),(601,128108541313192),(602,131957033337000),(607,481939042305957930),(608,67074169061405),(609,47830702178329),(610,963872585375948886),(616,4178651793271233642098320388849742),(617,85771571175457),(619,58034047728214693015945304),(621,8634107664066610421819),(622,463918595744325646),(623,1135039063399415980),(624,58035154532864612945748032),(625,1135037413930541228),(626,569520428081687583222958457026),(639,1013428676904296593),(640,1008905284121591937),(641,481935193277063238),(645,8634107664070905397307),(646,38689205319407381657427997),(655,68727597850718),(656,1134986279256711183),(657,116009685147786),(658,134706416484532),(659,1085491218744606873),(665,16241320023),(671,1013428676367556761),(672,8966171588593846730898),(673,2596450523211174877942813053952047),(674,316949224453934733192304394272),(675,4722911477254536683575),(676,72846193360509896198996128),(678,4243215057748501389391),(679,126457662595150),(681,1008912427993981024),(693,579403091252197291406467276859),(696,70730425584209602389172283),(697,76171292595615206279823494),(705,864791192604196928),(707,4722848424660730241079),(708,4868332957024848460549829971009568),(719,927841587387383886),(720,123155504037921),(721,68727060914268),(722,1053947873035296801),(723,213862662881379),(725,995412079573213371),(726,1026942225639629000),(727,7084207325725359611937),(728,1035908187906162790),(729,12282405014),(730,1053965470992777249),(731,4464621008333423632416),(732,1080944184179867760),(733,105559626563617),(734,12885958746),(735,1080977166776877137),(736,702641815480746012),(737,80273610948728),(739,6899884008966661201934),(740,510077238945813768415144951873),(741,8634085128478770290731),(742,8412683683695116361863),(743,1053922586415644778),(744,47832447057946),(747,1859759),(752,7600761199081082544175),(757,544983387358937113),(765,684627416971264024),(783,508960089509019662),(784,62125561430033),(800,138554908508345),(801,869296444452053046),(803,837749804301860987),(804,864771402066083904),(805,8486511180287073796192),(806,1053892896447152187),(807,8412728714190879137937),(808,927821796849270862),(809,963869287847886934),(810,80273610948698),(811,1008886590141939808),(812,85767947296801),(813,70373106638865),(814,131955220815950),(815,864776900563173409),(816,4464621029226963206169),(818,824258249557745814),(819,85772108046369),(820,972895730904776839),(821,1135006073687965820),(823,50583642456123),(826,138550679920694),(827,128655075270710),(830,409870998947733521),(831,1099011914909532372),(832,138554774429874),(833,68727396507707),(834,1013428126947156118),(838,626471110534501579180253347979),(888,105565599522880),(904,423374102255026193),(936,67706930132761056866173018),(937,576514084792107040),(939,70730646485708652413575227),(961,128655746359360),(962,43433863675926),(963,1053948424267685994),(964,16107700353),(965,576525630670880859),(966,26391433527313),(967,4722659247634904252433),(968,508960090381475905),(969,117660227911766),(970,107215268880409),(971,133054732394574),(972,4722875425365424341009),(973,71032656620232316526788702),(974,8412692696941886718105),(975,133055337078985),(976,76171292807286590339997865),(977,508963937799643153),(978,123160135016604),(979,13893058683),(980,576527830633734238),(981,129205099520078),(982,55011880753136207112298524),(983,1008911881862070336),(984,8412670175645416308881),(985,4787213233618450788608549353701516),(986,15704998011),(987,534855082268661278025188073546),(988,15436791927),(989,783676368243613728),(990,126456723071040),(991,12214788183),(992,14362787959),(993,15436529783),(994,8855198355534348337206),(995,8265006136216362344481),(996,481917598943272974),(997,123158188392481),(998,4169428061659701846030),(999,8965991420966902775942),(1000,102266997989527),(1001,118211527385238),(1002,76473524289237686672859340),(1003,123155772473377),(1004,4464404830053214715921),(1005,118211795427475),(1006,4746534496118918414234787418619983),(1007,1135040711592919139),(1008,8855491097757337182300),(1009,8264825962540158369824),(1010,86319984803898),(1011,1013424278857842841),(1012,1085491219751624864),(1013,67705601714966379033673787),(1014,1085473625350676640),(1015,1085491219751575712),(1016,16912957563),(1017,138553499058305),(1018,707150362641645626),(1019,1134987379708313724),(1020,806209208243904537),(1021,76472970819346635487969433),(1022,9335079445721964413122),(1023,53332421091342),(1024,833230805940879382),(1025,8412728724089973891266),(1026,3948067134974747598862),(1027,16980418780),(1028,1035913683047555097),(1029,113261912449102),(1030,963875885588340800),(1031,963875885588070457),(1032,1135024766056366199),(1033,1040432131183337622),(1034,123159664582752),(1035,4746638506657526256268458934886459),(1036,68727597850716),(1037,102262568050746),(1038,117660227395642),(1039,1013429225385042039),(1040,8523368657783107240086),(1041,133606032556210),(1042,16309330098),(1043,579423645832217560579511640123),(1044,14430003350),(1045,133053792837696),(1046,105565331054656),(1047,123157517099104),(1048,1089988770453708864),(1049,12885958781),(1050,117656401920065),(1051,9298172437973059895374),(1052,1008911880116977697),(1053,16913268865),(1054,16107962497),(1055,15033958529),(1056,123157517180982),(1057,1035941176207663182),(1058,1080949682677350433),(1059,13825851438),(1060,2709854998422022788042582637495756245604982858),(1061,3800421136337515962385),(1062,72543814246047867074216014),(1063,1089989871509561545),(1064,68725584314397),(1065,126458870636646),(1066,131957099864170),(1067,972895731307430035),(1068,50031738748950),(1069,1035923583082487942),(1070,15771418714),(1071,72543814137943331659440160),(1072,864776896872398881),(1073,1089998117913944265),(1074,138553498763357),(1075,508960090381475865),(1076,63225878470682),(1077,1080990366620901488),(1078,1035927975893524519),(1079,134156727894211),(1080,65289669010057027776749704),(1081,819734305005428752),(1082,97309933518862),(1083,117657408823312),(1084,16107184218),(1085,4353724365610353369110),(1086,76170849851209201067188303),(1087,1053944579064004651),(1089,4353895502947090292758),(1090,138554572284028),(1091,869295344739156113),(1095,463901001410535438),(1096,531455546046693401),(1097,139104060407989),(1098,1085491220020134095),(1099,1008892084880678937),(1100,4908912641489139218137072927146134),(1101,79172890533913),(1102,8855301948225745174700),(1105,1026919682631098536),(1108,1013428127551529110),(1109,563012083009585200),(1110,9298212957725321977899),(1111,1094493471136735379),(1113,972895728220422279),(1115,8412728726839155589314),(1117,105565532823704),(1118,76171292807310230444007607),(1122,563012083009781840),(1124,8486326530506415587462),(1125,8302007728900404797600),(1126,106115020226720),(1127,68917073721255861844885649),(1128,100065759207481),(1130,481935743771074589),(1131,1094477526070509718),(1132,123709555318944),(1134,4722911480553876881456),(1135,508932598966394894),(1136,64682844520629929244934158),(1137,1094477526070542490),(1139,38690090848697359345778705),(1140,123709823721632),(1141,139104060383445),(1142,1139544312227045589),(1144,4722929492202801815581),(1145,8301998717852187885720),(1146,837753099548024890),(1147,133605831188693),(1149,819734300642893839),(1150,819750799357165583),(1152,131957099815024),(1153,47830903504921),(1154,1094498968359362743),(1155,1013430876196315281),(1157,68727396376667),(1158,68723839270944),(1159,66524816015392),(1160,8855450584058294812829),(1161,549504033309311041),(1162,576496490189660185),(1164,1022385842474016842),(1167,8412728726838417309849),(1168,409875398806396960),(1169,423370802713567254),(1171,85772108693537),(1172,1040449725315375251),(1174,900821639964467334),(1175,1099011914909311159),(1176,1139543762806735053),(1177,38689795628729639025442895),(1178,133604756594739),(1179,9298239956233274925103),(1180,4612194984014454841361),(1181,436900846203650065),(1182,1053944577587634200),(1183,423381797829787665),(1184,1049444827861950624),(1185,36876185524866912287866959),(1187,61057026490673648194666635),(1188,8966176068551893532811),(1189,67706708771828323725033504),(1190,1053921486031511568),(1192,576529479699775547),(1195,1094477526137757862),(1196,1040432130579177622),(1197,43432856993809),(1199,55616491349509745386070151),(1200,576522879072854048),(1201,102266796662930),(1202,544997684231815238),(1203,133055471313042),(1204,76472970819346635488239769),(1206,76171366576262230496919726),(1207,38690090871215907842482201),(1208,47832447057934),(1209,576529479699775579),(1210,594279228830470169875484704912),(1211,69521204589670402503540930),(1213,102264246067216),(1214,1135040711928479954),(1215,8486331036855090659496),(1218,576527828821663799),(1223,83572548124705),(1224,5719040153687721467986),(1225,1040450275608510671),(1226,423370804257071129),(1227,47833118097433),(1228,67707778953249512037597367),(1229,896278454763905098),(1230,70377133752411),(1231,62127709175825),(1232,1022435325195247754),(1234,544999334170386520),(1237,8633918497494601515146),(1239,1080977169931051089),(1240,9335016373882610393174),(1241,133605831123122),(1243,4612194984015730270287),(1246,9335151511563212128460),(1247,8966090515553747280019),(1248,596756016009297070761687908505),(1251,14564352151),(1252,563008783400951837),(1255,869287647553724561),(1256,123708816728209),(1257,1053937981860438159),(1259,67078128934977),(1262,1040449725516660871),(1267,869294794916208694),(1268,576527280475193435),(1269,127005807689782),(1270,423388394899611662),(1272,72845750593610632733982914),(1275,1134992876326101017),(1277,106115422814328),(1278,1089977225246474354),(1279,4464548966684519170080),(1281,50029926785038),(1283,968389380350853254),(1284,1139543762471190740),(1285,423370802512207894),(1288,7933036814230610911367),(1289,3579091739248066830365),(1290,63775338472162517446254671),(1291,91812442529806),(1292,7785075489943191248970),(1296,1139544311555875029),(1297,972895730301067417),(1299,1139544311555612853),(1301,101713416036384),(1302,16913440980),(1308,8486470663288824971398),(1309,1040432681274695830),(1314,8855274904080005603375),(1315,355810761995763729),(1316,4612235519711515328554),(1317,508942495175229454),(1319,68917073748277462763585693),(1320,564568668145920500156685615261),(1321,576496489585704977),(1323,113259361722383),(1324,4722875446807444717585),(1326,508960090113040416),(1327,48384350765111),(1328,927847080649941007),(1332,117659958960218),(1333,1089970077414260850),(1334,837768498281513018),(1335,98967590600794),(1338,864790096045736000),(1339,68917073689727917956006041),(1342,121510397894802),(1343,833262149740863630),(1344,16913416315),(1345,1135030814645682332),(1346,594269251760900024081905549337),(1347,1099011912761753775),(1348,1090003066655006832),(1350,576525630670856271),(1351,73450730012249808406995078),(1352,72846193360509894789431449),(1353,968374537145409671),(1355,9298248963432396005392),(1356,1974499),(1357,9298172441827256565916),(1359,138553297805468),(1360,7969961829223346929810),(1361,8412728724089973784721),(1362,68010046923285615293628449),(1363,65289410570967669760229521),(1364,132506789150888),(1365,8892393607402695819432),(1366,72846193360509896266252482),(1367,599232500218713724553526886600),(1368,113262180917326),(1369,9298253512116161364118),(1370,963870386016690230),(1372,9298212923638247186507),(1378,941344690761965702),(1379,4169428079254035374094),(1380,4722875449006535221265),(1381,8855364996965891448886),(1382,918845935957803149),(1384,564568668109031520007813087392),(1385,68917073721255315042222240),(1387,549505682912297025),(1389,927841582420713487),(1390,83019436343310),(1391,106114214731921),(1393,50031738748942),(1395,508942495779250208),(1396,563017031751745630),(1397,4722803382617142657056),(1398,1135030261869674529),(1399,1135040711928217778),(1404,101167351849095),(1407,1135033558256984169),(1408,1099011915244781735),(1410,8265069165717538734161),(1411,98967590600824),(1413,4501492001574866247722),(1414,968375087236792473),(1415,9298253512116429856951),(1418,68917073748281861346967709),(1419,4612194984014454849553),(1420,73450729886136926427553966),(1421,10470252679),(1422,124806650757288),(1423,8412557571359201657000),(1424,131953878589552),(1425,8412526040113757872262),(1426,85770296557661),(1428,563012083009724507),(1430,38689205319407381120557085),(1431,1094477526137757831),(1432,842270998262898835),(1433,4722875446807444709393),(1438,1013416030842986649),(1442,1053941280395296874),(1446,927840490828922958),(1447,8486430115490425069607),(1448,10469466139),(1449,702613222875987982),(1450,486447588594638895),(1451,1008919573410086987),(1453,76472970819351583693226144),(1455,16174006318),(1457,117657945169943),(1458,468430990793433135),(1460,1008905284121591904),(1461,963872585039691799),(1462,117659959230487),(1463,579418204780306353283685335054),(1466,1035926881885814886),(1467,1425454),(1468,409853406761689105),(1470,1035927977906790439),(1471,43435675926542),(1473,576522879072927791),(1474,70373106712601),(1475,43433930907686),(1476,423374101047066638),(1480,8302030247994227081244),(1481,4868293345967603203088656224075916),(1482,1035911484024561697),(1483,16913424579),(1484,1099011913835569335),(1485,972895731106341011),(1486,124806113878154),(1490,50031738830874),(1492,73449143448122289600077872),(1494,138552827404374),(1496,1013428677307007121),(1497,68917073725751215135105169),(1499,117660629778465),(1500,1094498968627724434),(1501,963876434404941910),(1502,68917073730263064254103705),(1503,508942495779258400),(1505,8412728728487013326993),(1507,117660630597718),(1508,43433930907690),(1509,3984978655114472939567),(1511,43433863757862),(1512,16242098295),(1515,481928594797756463),(1516,12282405030),(1517,409871000759820320),(1521,576527277119430688),(1522,16913350779),(1525,76169411027718040785748122),(1526,72542264228620327451017248),(1528,72544182730539139542409248),(1529,391856601981902880),(1530,1053965466496622688),(1531,138551351009344),(1532,122407096840666035289022479),(1534,1135007169910759478),(1535,126458199982199),(1537,15369650290),(1538,1053965466362183771),(1539,8855256872091256094734),(1542,128656685883470),(1544,7158165463545855164550),(1545,7600923328665922953231),(1546,9335083948771232022684),(1550,409870999954391069),(1551,72541305065481939209019424),(1552,7084252335878411911182),(1553,131951865233435),(1554,8412557569709464420506),(1555,702627518674632718),(1557,70727916408132433697431580),(1558,85769960292366),(1559,702627517869449248),(1564,1053944575976980574),(1566,100066028085276),(1567,117659958722583),(1568,8966081488009433268358),(1569,16242262139),(1571,66498483964537087903039633),(1572,55617266144289887205113992),(1574,1094492919233421465),(1575,7600599040355358597152),(1576,123153557487675),(1579,8154420235271450837128),(1580,138554572234864),(1581,623994323983012574695881670734),(1582,927841584031473721),(1586,1080962878159519856),(1587,7600761173241754034209),(1589,1135035756072149085),(1591,7084369449813581480000),(1592,105561371598912),(1596,481938492550144029),(1597,126456051982451),(1598,837755299107913761),(1599,8633913994994351669371),(1603,508965587872505873),(1606,1035927978444275806),(1607,62266542601563696943284271),(1609,869296444452053111),(1611,12214788186),(1617,15704481912),(1618,128658296496230),(1620,8966144558197707735208),(1621,133605830860978),(1629,1135035757548716126),(1630,138550679928951),(1634,927843781712404495),(1637,797195961876471822),(1638,837755296490455054),(1640,126456320417850),(1643,138554706968699),(1644,7600878280577236320334),(1645,819725509113659482),(1647,138548129783824),(1648,126452226809958),(1653,50029725360142),(1655,8855301930079440609313),(1656,16241868923),(1657,105563317608481),(1659,102264782938136),(1660,131953610121328),(1661,1035927980054863896),(1662,133051108515864),(1663,102266796204086),(1665,85772108308513),(1668,391856601444909081),(1673,810742502202146832),(1681,963853889181057038),(1683,76169927396909724039766048),(1686,14362271834),(1687,8855364976074700480550),(1688,131955757604976),(1690,72542633163501801642131488),(1691,8929093420972781052018),(1692,391839008252174353),(1693,869289297358069850),(1697,14362992759),(1700,8965959893569615552647),(1708,4612194984014521950225),(1711,4612194978517702271008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577123 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x178235ac15f0909 0x178635a87c3094e 0x22063b585950ecd 0xec40158add07b5) (w 0x295c2f0887901ee 0x105c16884ef0d6a 0x139c14584f3002e 0xac03d80df0136)) (q (w 0x222641e84a68bc3 0x1f0c4448c8f0e65 0x5c27385e109de 0xac145809b09e6) (w 0x178603d80df0572 0x22262ca83730be9 0x2c407b8a570249 0x1ad41d8802b07b6))) (q (q (w 0x139c41e887905a2 0x13cc00b85e100ba 0x37c14584170136 0x202a04dc02b00f6) (w 0x20bc1d38c3d18f2 0xec605b811e81bf 0x1b322f0c3f70ff9 0x2b422e488b98ce)) (q (w 0x20fc1f18417104e 0x1ec04d82bf0bc2 0x18ba413c02b0516 0x209c36887330a1a) (w 0xafc2f0883f09ce 0x26c1f1828b082e 0x1c3a286c02b00f6 0x1d12446c747151a)))) (q (q (q (w 0x1d34446852b09d2 0x1ec2868431107e 0x1c4c5468754913f 0x105c3ce84d69143) (w 0x10c441f843507c6 0x105c44f84db0056 0x135e286809b00f6 0x1cd4399879d0ea1)) (q (w 0x20fc27384d709b7 0x105c2868431086a 0x178226bc09b00f6 0x51431c42bf857e) (w 0x117444584450db6 0x24d4149450d8056 0x1d1407883a1134a 0x1d3431887490fd6))) (q (q (w 0x24cc2a742938ace 0xa4c286875186fe 0x105c2b3882709de 0xafc26b878907c6) (w 0xac04d828b00f6 0x1ccc509862e8527 0x105c15f82930da2 0x26c1f1807b0516)) (q (w 0x4cc5ed42938056 0x14ac3a284f7002e 0x1d34307870f111a 0x1b4c3ce879b0056) (w 0x1e2404d87430e9a 0xa4c21a843109ae 0xafe015856700f6 0x33bc22285c90d99))))) (q (q (q (q (w 0x228422e879d0a1b 0x13422e4c02b07c6 0x1d5a268c02b0f12 0x4ec22e475789ee) (w 0xac3c484170fd7 0xccc530861e904f 0x5c41386d90db6 0xf8c20b84d10eae)) (q (w 0x44422e44d18056 0x105c2e484d10f3a 0x135c3c4809b07c6 0x159c03d8293086a) (w 0x1172088c02b057e 0xac3c483e30a1a 0x1c4c222875889a3 0x1d42268c4d10f3a))) (q (q (w 0x1e241f1841709de 0xafc08884d10056 0x135c04d84170ace 0x136c03d8293086a) (w 0x1e241498431086a 0x26c03d841709ae 0x142c2f088168223 0xac03d809b082e)) (q (w 0xa4c21885708527 0xfdc168429380f6 0x159c3cd42bf89ce 0xafc273883d0e9a) (w 0x1ec04d81110526 0x144a149c02b0516 0x19341d082bf8af2 0x1ec2748481082e)))) (q (q (q (w 0x18ac222863885a3 0xac2b3845d025e 0x115441e805d01be 0xf8c20b82d10056) (w 0x37e14981110136 0x37c03d82b90221 0x115441e83b681bf 0x44427784e70056)) (q (w 0x37e06f82930ace 0xf8c20b812f08b9 0x18bc39f87330b2e 0x26c06f87350bc2) (w 0x1f8a088c02b00f6 0x1cfc3998597026a 0x44421a879d0c1a 0x26c39a85e1082e))) (q (q (w 0x181a03dc0df00f6 0x20a41fc80b11416 0xbc421c85c10072 0x4c004800f05de) (w 0x10c44cc409b8056 0xbc41c0809b172e 0x1ec17682e705c6 0xac646407b8516)) (q (w 0x1e042cc86e08137 0x334454640df9066 0x1afc149c4e90223 0x25b2168c0df0d66) (w 0x26c1dbc92f0456 0x13a424084ed088b 0x2f9406f807b05a2 0x1b6446a862688bb)))))) (q (q (q (q (q (w 0xecc4f844d18d9a 0x323222eca9f08ba 0x13a424084ed076e 0x1ec22e83b905a2) (w 0xb460158be501be 0x25843bc81cb0c2d 0x20c69380df0882 0xb4454f841709ee)) (q (w 0x37c63744418876 0x199c32f445d8056 0x18aa220c44109af 0x104407784db9856) (w 0xeda208c02b0f86 0x142e1d0841106ee 0x37c220848112fa 0x1ec168810917ca))) (q (q (w 0xb342684441882e 0x20c22d80df082e 0x25da286c15b09ee 0x2a7c28684810a16) (w 0x11041fc8be501be 0x10ec168807b0212 0xac65d450b882e 0x14343f08cbc8a1b)) (q (w 0x2aca2b8c0df082e 0x31c13483df094a 0x10ec1fc85710456 0x1044587823c8ae3) (w 0x15c424089770742 0x2f9406f8a9f0a16 0x1ec084844107f2 0x8f620b843b05a2)))) (q (q (q (w 0x4b431587ad0c6d 0xc4a208c0df09a2 0xf7c5598029094a 0x104411580c704d2) (w 0x42422083f9047a 0x10ec54f807b082e 0x12844bb410985a2 0xecc47b83f307ae)) (q (w 0x42621d8a9f0212 0x139211ec7f107a5 0x334411e42d18766 0x42427780df00f6) (w 0x235c45983ba847b 0xac06f8c8c8823 0x131c4c888e28883 0x13cc20b8441076e))) (q (q (w 0x349a272c02b0742 0x11944bb84e50ab2 0x8f42798083024e 0x10ec08484ef05a2) (w 0x116c0f14465953e 0x119454d44e594ae 0x2a7c21d84ef05a2 0x2c6c464450b8212)) (q (w 0x131c28b88e3138e 0x110411583b712da 0xb4411e84f30a16 0x2a7c21d810909de) (w 0xfe411d861c847b 0x31643c086e11536 0x20c273823d0ab2 0x42427782d109e6))))) (q (q (q (q (w 0x4262328a9f0876 0x8ee31f812d0dc1 0x42426b83f90a15 0x13a40a341098876) (w 0x4245f2873f01be 0x1d0420b80970056 0x4b44b040978212 0x139c39d84f30106)) (q (w 0x42431786d1012e 0x25e21d8a9f01be 0x1acc35b841711a9 0x42603d86250d7e) (w 0x136a0a3c07b0899 0x214431e423d90a2 0x49c693823d0b1a 0x113611e8d268883))) (q (q (w 0x119655589410a0d 0x163426dcb7d03c9 0x249c3e1844d1a4e 0x11940f5820f14ae) (w 0xe842208a9b07f2 0x10fc4be834b06a2 0x20c45e82d10f86 0x2a7c27684e91532)) (q (w 0x10fe21d8097028e 0xf61eb84a10079 0x25f2220c3b307e6 0x202c1998a191232) (w 0x143465e878719f2 0x108c2208be5082e 0x2212211c02b0876 0x108e21184418962)))) (q (q (q (w 0xe8411e84530e3d 0x120416887c312fa 0x10fc22084230032 0x10ec04b8147153e) (w 0x6466d41478056 0x51c3a0873f0b1a 0x51e015809717ca 0xac22080191919)) (q (w 0x337c49b8a58847b 0xec2211cc5902be 0xfe430e843f8252 0x1aac07784231536) (w 0x316438f863f15fe 0x13cc041823d0ab2 0x139c220801905a2 0x13bc04b843b153e))) (q (q (w 0x183211ec02b028e 0x2a6c1f183f912de 0x20c0c48d2f02be 0x1cec34d84f3095a) (w 0x1f0c11e873f0e6e 0x139c16884410032 0x2a7c04b814709de 0x1b42041c02b0876)) (q (w 0x18aa04bc7410b26 0x163c2b6414790a2 0x29840f1423d899a 0x17b40c485da83c7) (w 0x108e0c48d2e85a3 0x24ea226cb9b1541 0x14bc4eb44538056 0x1d1c4178a8c8963))))))) (q (q (q (q (q (q (w 0xe9a28bc70f0a17 0x114e229890b0666 0x114c2fa84b10bb5 0x10643d785170b3e) (w 0x48220cc02b0fe6 0x151c34741218056 0x114e36286b30d7e 0x235a258c02b0f6d)) (q (w 0x1ae228bc1970196 0x1afa2a3c6ad0276 0x1112088c6b30222 0x167a222c0df0902) (w 0x2f94222456d81be 0x1ec06f84ed0222 0x446274848111ee 0x1d1c3a285870d39))) (q (q (w 0x14ac04b858a888b 0x44401587370e7e 0xa4a04bcbe509d2 0x1afc36386c50b1a) (w 0x11c2088c07b0d66 0x20ec2c5429387f2 0x25c15181108ae3 0x8643a241118106)) (q (w 0x1c3c2c8871e8433 0x164e15186b68b0f 0x20c04b807b0222 0x10bc58a825c812f) (w 0x1f7c4db41118856 0x1b1c360841b0742 0x167e20b86b30d7e 0x37c20b87dd18b5)))) (q (q (q (w 0x13922e4c02b0742 0x1e8444e81ad008e 0x5c14e800d0366 0x3ec15382ab021e) (w 0x14442e485170466 0x121c07a81110612 0xb22088c02b09ee 0x454074845d11a2)) (q (w 0xc8c192845b0332 0x37c08784711546 0x44421584f7002e 0xac58a80f50612) (w 0x105c2b6887d08fe 0x4444be83a101be 0x86c49741998856 0x44608881990593))) (q (q (w 0x10620ccc0f902e1 0x43c14e89d31726 0xd2c1a9810d0556 0xf41d98511086e) (w 0x25c2cf811109ee 0xf603d808317ca 0xc8e06f84e10db1 0xf8c2b6850b0fd6)) (q (w 0x44406f8417007a 0x20c5f280970b3e 0x5a01ec02b00f6 0x6b40d9804709ca) (w 0x255c4718b1d113a 0xa9c155810f0466 0x145c25084a3021a 0x25c2cf84f7007a))))) (q (q (q (q (w 0xf6015807b0106 0x142c191813b0b11 0xb2401580df0ada 0x105c2cf8111007a) (w 0x25c5f2808300f6 0x43e07d8198807b 0x1942088c3410e9d 0x117a0ccc0fb01f2)) (q (w 0x105c2d143238056 0xf439d87390e82 0x1104229403d812e 0x106629787608683) (w 0x110402e82a30681 0xf403d80970056 0x20c03d85930106 0x3ac090403d807a))) (q (q (w 0xc8e4d783228683 0x1acc35f841b0d8d 0x84404d441b882e 0xc6404d44378902) (w 0xea42208437021a 0x25c4be83a10836 0x23dc03d808317ca 0x32ea20dc03d0902)) (q (w 0xac39f852b0882 0xf404b841b0e6e 0x25e0e2816c807b 0x162a20dc4f30079) (w 0x13bc01e443799a2 0x1b142c687f1086e 0x10de015807b0d8e 0x114e35c83651295)))) (q (q (q (w 0x117637087910e9d 0x162a22fc4e70079 0x11fe01587c30882 0x2b9a242c1550909) (w 0x7bc13784e1954a 0x1b84355878115fe 0x5c23f855918b2 0x106c22f84ef0882)) (q (w 0xac0418b15007a 0x11fe04184370546 0x1f0c23f89730ec5 0x117c220803d09de) (w 0x43c18c447f8056 0x2c5407a88af081e 0x8ac2778681076e 0xf4041842b08fe))) (q (q (w 0x25da18cc41b086e 0x2bba1dbc3b30772 0xa7614e82a7098e 0xee601587c30ae1) (w 0x156462c845d0e3d 0xf427784170772 0x10dc151831908be 0x43414e43198106)) (q (w 0xa76115803d0106 0xee61d983bd1731 0xc6621b829d0631 0xef63b381890d49) (w 0x1c4221bc3eb0d81 0x55430685e7016e 0x1cd407a87ef02a2 0x1214697445d8056)))))) (q (q (q (q (q (w 0x19ec39b818908ba 0x2c5407a841b09de 0x1b4439a803d0106 0x10ca22ec3190d36) (w 0xf4386841709ce 0x10ce22e83190e66 0x1ad433d84230e6d 0x3d420d84e709de)) (q (w 0x1cd401e8083162a 0xa1469d441b8632 0x16c30682b50386 0x139c33d873b10ce) (w 0x1ccc386810509e6 0x105c219841b09de 0x1ec35b803d0106 0x1cea01ec3190d36))) (q (q (w 0xa7401e405b89ce 0xf618c807b0d6e 0x8c435f87b51429 0x10a421686b7082e) (w 0x20e01586bb0bc2 0xb3c07284ff0721 0x139c36084ad03de 0x13cc00b84ef0d7a)) (q (w 0x1a3c362859904de 0x17843fe802b0d5a 0x1acc04184310d76 0x239a072c07b007a) (w 0x139c3608a450b2a 0x1ec35985dd0d8a 0x1af401584f3002e 0x20c07286b509de)))) (q (q (q (w 0x1aec01e87fd0bc2 0x30e2041c07b0d66 0x1b142cb868f0a5e 0xac03d80830d72) (w 0x4ec273843681cb 0x39435984170d5a 0x70e03d80830d72 0x13cc00b8cc50ffd)) (q (w 0x1ec31286b90d6e 0xae404180e50056 0x4f2041c03d0386 0x3960158c0d0896) (w 0x1d8436a85991141 0x158c2f7413d8e6a 0x70e015858b0fb2 0xec2118c7d90bcd))) (q (q (w 0x158c31b861501de 0x13fc0e1409b8136 0x1f0c27680170136 0x26e01587ef024e) (w 0x2dc30684ff0461 0x13b400b809b0f0a 0x26e01587ef024e 0x4820e1c4d10da1)) (q (w 0x307431e423180e6 0x70c04d8c2e853b 0x1fbc093801701ca 0x1f0c09e85e10ffa) (w 0xf420b84ed09d2 0x1664613409b8056 0x16f418cc0731842 0x49c00b80e50136))))) (q (q (q (q (w 0x4f42f087fd0fde 0xf427684e90f86 0x158c56b409b8056 0x1a6c35486a30d22) (w 0xac27487c30136 0x1d84297813c8137 0xac5c486368723 0x2a345c4862e8763)) (q (w 0x14bc0e180730762 0x2c427b80170f12 0xec6015830907be 0x1cfc3b98ca31285) (w 0x178412e83a10762 0x10b420b83910ffa 0xf404d80e50852 0x1784424425d8056))) (q (q (w 0x1a7c35185630666 0x10b420b825d0d36 0xac072803d0852 0x1b4454686d884bb) (w 0x13fc3cc85ee8723 0x4b4077843f0c2a 0x9bc54686370ede 0x18f446a87728763)) (q (w 0x106c1d884d08837 0xec620b87c30f12 0x2f8a20dc02b127d 0x18bc368873f025a) (w 0x39404d87890762 0x1f0c09e87fd0bc2 0x1a8a072c03d04ba 0x1e24072869b0f16)))) (q (q (q (w 0xac12e87c30136 0x1c3c6068cd88137 0xfac3a340e58056 0x20fc20b8a8d0ede) (w 0x18dc0a28746827b 0x4f641f813d151a 0x9760158ca30b15 0x1cec399836f1659)) (q (w 0x20fc20b813d0c5e 0x4f641f83910056 0x39409e87c710bd 0x4f6274809b082e) (w 0x162a1c8c02b0f15 0xac3e1883f181a 0x18dc0a286d88763 0x1a6c54686a28847))) (q (q (w 0x2a3460e86368867 0x10dc5f1873e886f 0xec421980ad0386 0x1f0c41f84ed002e) (w 0xac04d813d082e 0xec641f84448387 0x20fc1d88a8d17e1 0xec2219c49b0f86)) (q (w 0x1f0c41f8a8d0846 0x70c07284331072 0x26e20b809b027a 0x178425681ef09c1) (w 0x1c7462e87190e2a 0x3963c487130d9a 0x4f60158c1f002d 0x5c09e85b70539)))))))) (q (q (q (q (q (q (q (w 0x16dc39d413d8056 0x5c072813d0e7e 0x26c27784e709e6 0x291a09ec02b007a) (w 0x1e120e1c5df08b6 0x13fc301829d816e 0x1ff42f081890386 0x39409e86d50dae)) (q (w 0x13bc27384f3002e 0x4f6015803d0136 0x4f434d8c1d0c45 0x139c279801701ca) (w 0xac01e809b09de 0xec60968632827b 0x17842388aa309a5 0x49c01e84290762))) (q (q (w 0x1a440c481c28867 0x1b5c2f084711546 0x4f409384330daa 0x139c214801701ca) (w 0xf404d84f309de 0x2b9c38c40e58056 0x2f8c3bc413d98ba 0xfac3a64433907e)) (q (w 0x4f420b84330b6e 0x10cc5f6869c8867 0x13cc00b84e7027a 0xac072809b082e) (w 0x34d209ec0e5015a 0x1b4c366841709ce 0x39404d813d015a 0x39609d874c8137)))) (q (q (q (w 0x20a09ec13b0d39 0x26e01e809b055e 0x10ce30a85630c19 0x26a21bca030c45) (w 0x20e01e8083054a 0x1d1c3a48c870bd1 0x4fc191409b8e66 0x26e048809b0282)) (q (w 0xac20784e900f9 0x4fc1fd8452827f 0x1ae436286ad0b32 0xfec1b283ea827f) (w 0x1ae409f86c106b6 0x10c418286bf0666 0x1adc35987b50212 0xf403d84170d76))) (q (q (w 0xac09141098106 0xac2b189428247 0x2a8c52b8122827f 0xaa458e81ad065a) (w 0x2c406388bb09ae 0x127c1ef8957108e 0x1ff42f083090946 0xb2424384810bae)) (q (w 0x42404183b9007a 0xc8e54c82c88283 0x59404d883f1099 0x255c0d381ad0502) (w 0xaa41568b01001a 0xf0c28b83e70af2 0xbec115803d082e 0xee421c83530696))))) (q (q (q (q (w 0x20c08481410646 0x26c24082c88137 0x28e204dc0830212 0x2fc0d882330942) (w 0x1400582230752 0xabc04181410136 0x27b204dc03d0212 0x1ab435b8cc5025a)) (q (w 0x26c27980170c4a 0x772084c02b00f6 0x139c30086c104ee 0x334420785cd07c6) (w 0x1ae4277807d0d7a 0x42421a8431060a 0x1aec04d8083007a 0x1ec36286ad0b32))) (q (q (w 0x135c08f41098056 0x3ac05880c70283 0x131c2f088e30822 0xb2427784f3090e) (w 0x20c084809b007a 0x1b4c4b087488363 0x100c20880cb0002 0x77601588470f12)) (q (w 0x2c3414080070775 0x2b40ee80c7189a 0x13bc21c82fb09e6 0xee411581b10f4a) (w 0x26c01e84e7055a 0x42415780830212 0x295c501409b807a 0x189435a8017024e)))) (q (q (q (w 0x1ff42f084ed0fde 0x165435c86c10862 0x1b1435d805d0b2e 0x26c01e86b70056) (w 0x26c152807b0106 0xafc5cb4017807a 0x5e00b82e905ce 0x5c4bb83b7155d)) (q (w 0x14bc29a877c807b 0x1a9c29486a880f7 0x3240b6408380f6 0xf1a04dc2691526) (w 0xac23041098056 0x49601581248363 0xf2a0eec02b0825 0xac1e442238056))) (q (q (w 0xafe01584148467 0xd7a164c02b06b9 0xac28f43238056 0xd6e015892286a7) (w 0x2ba21aec02b1309 0xac4f4435f8056 0xede01589fe86cb 0x2d4a1dcc02b16dd)) (q (w 0xac4ca43c78056 0xf2e01589508793 0x1c421e6c02b0799 0xac48943e78056) (w 0x103e01587a88807 0x47200dc02b0035 0xac02c411d8056 0x10460158b5e80b3)))))) (q (q (q (q (q (w 0x6202ec02b00b9 0xac03e40198056 0x206015808080fb 0x150a000c02b0001) (w 0xac00e44138056 0xae07582be803b 0x21ba20ac0ed0241 0x2ec111443585d2)) (q (w 0x10fe0c482568873 0xa52222cb6d0245 0x138c283445381e2 0x48a22ec179034e) (w 0xf1c666445f8162 0x11fe2c0822288c3 0x12162c083030445 0x50e08f88590285))) (q (q (w 0x179224dc0690245 0x3f4612449f80d2 0x1286327863a81fb 0x9360f7824d15cd) (w 0xb0a12cc2590645 0x15c08b42c38766 0x134627b8b76898f 0xb3a270c5810361)) (q (w 0x4c409144e58b02 0x144603984d08a17 0x2dda28fc3330591 0x2584268454389f2) (w 0x15c61da83ac8adb 0x1a222bcc4f70849 0x74409b857914a6 0x1a9c2c0805d0dba)))) (q (q (q (w 0xb0c1ed41d180f6 0x56c06383f908da 0x1a9c5e884250eba 0x1c6a0e8c1d100f6) (w 0x13a421242c389ea 0x109457384d08b13 0x17436e82770266 0x1df403d86a70b02)) (q (w 0x16243bb81d10c32 0x96612c812283a3 0x1b722c5c0c910ad 0x1a9c2c0801b03de) (w 0x164e0e8874b00f6 0x2dda2cfc0cb0cd1 0x160436e801b0af2 0x7443a5807b0d4e))) (q (q (w 0xc00580ce8b93 0x74409d874a8bd3 0x14cc396464d8b92 0x133c24884ba8cbf) (w 0x6de2c28581036e 0x198c37f80f30e79 0x2b9c139817281e7 0x1724331875b01e6)) (q (w 0x18642bc868900de 0x1ec353865f018e 0x164c0db811f0c9a 0x13c43b8864d0162) (w 0x15e434480730e36 0x1ec275877680f7 0x1a24039871b0ed2 0x1cc38d84f50af2))))) (q (q (q (q (w 0x2c409185790d12 0x13843a5407b8c9a 0xf8c12c40f383a2 0x1a2403985330e5a) (w 0x88439641738af2 0x104c0d841b78a66 0x9ce2c2858104b3 0x1d2c079836f0585)) (q (w 0x3ce2c4877703a2 0x7443a5836f02e5 0x5ce07985890eee 0xf8c0b981b70e35) (w 0x4ec212807b01e6 0x1ee0e8874b0b92 0xa0c53540f387a6 0x6de16b8173850a))) (q (q (w 0x3a20e8c2091a6d 0x492161c117092e 0x7440db441381ee 0x18642f9863b056a) (w 0x49c09a8139025e 0xf4a0dbc13b0dba 0x1ad407a41d18b2a 0x1cc092449188da)) (q (w 0x141c15a84e28977 0x11bc193843109ce 0x133e107839311e6 0x1df43bb859501e5) (w 0x22dc26782b91502 0x1c043ae89d10922 0x12460db874b024e 0x186424881310be5)))) (q (q (q (w 0x133e2bd85068923 0x17ca21ec4910879 0x18ec232820f0256 0x11bc48f80f506a2) (w 0x149c380875d08e2 0x10f40db874b024e 0x3d4095863a8923 0xe1c2f983fd08da)) (q (w 0x1d7429384910726 0x6dc3a581270e02 0x335c0794491887a 0x18ec2ca82a30572) (w 0x8242f9812b0efa 0x49c16b84910eee 0x15e62c783d289c3 0x27f4159877f19ae))) (q (q (w 0xb5c0ea84e114d6 0x12443bb812700f6 0xadc66b83d289c3 0x1df42ca807b0542) (w 0x1ddc21e84e102e6 0x4dc36e41738922 0x128221ec5f302e6 0x1c040b986dd025a)) (q (w 0x6dc3a5875d087a 0x45c06c8090836f 0x4cc30c443d80c2 0x5ce0b986dd036e) (w 0x2dfa0dbc4f316ed 0x247c239449180e6 0x7bc27387768943 0x8a459844e19886))))))) (q (q (q (q (q (q (w 0x164e2af83d28b13 0x17260ea81d90121 0x1ab22f9c4eb0f11 0x1df2326c6c50b32) (w 0xafa32fc6dd0b32 0x166436c46638afe 0x166453a46678ee6 0x16643244669960e)) (q (w 0x20d4367467b8b86 0x1a9e2f9844a8d03 0x1bfe36b85990ed5 0x2400780130cf5) (w 0x166421382c88cf7 0x1c0460982c88e03 0x139c33385bd0666 0xe4c1b585f30d4e))) (q (q (w 0x1c0641f84ed16ee 0x16f4199857f06cd 0x23b426586670d4e 0xd9e41f80df09ce) (w 0x1c4630180bb0d21 0x166430d80bb0d51 0x13a437f47118e22 0x1a04353854d0e2b)) (q (w 0xd9c32f83e307e6 0xfba1b3c83f0b7a 0x15342de43ef91a2 0xf8c45b86ff0d02) (w 0x19ec2f9844b107e 0x5f40c086688a9b 0x10b4498472d8306 0x1aa42cc86908e97)))) (q (q (q (w 0x1d2c274854c8ea3 0x20fc32f80df0e5a 0x193407b83ec8a9b 0x95405b861a87db) (w 0xfbc3a881890aa2 0xf8c2c083ed12ae 0x12ac2be851b0cce 0x2ddc25981a5035e)) (q (w 0x1534193848f09da 0x12121f6c5bd01be 0x1a041338751017a 0x6941f683f901aa) (w 0xf8c24784b3035e 0x1c0423785f30896 0x35638a8327107e 0x304c37f888f0ea1))) (q (q (w 0x754334820d0be6 0x13b45bb80df1126 0x354274850703d6 0x117c13343ed8e02) (w 0x11bc09383ed090b 0x17cc60981a7033e 0x20fc0ea8669041a 0x2ddc28380df1126)) (q (w 0xfb638080d509da 0x7ac58c87c90c99 0x166421384db16ee 0x19a410681a707da) (w 0x13b40f581d516ee 0x224c06a850709d2 0x199c38080df0be6 0x1cc22540d58a9a))))) (q (q (q (q (w 0x49c22843ed8be6 0x22dc340870108de 0x19ec396891f0c36 0x35426c883f07da) (w 0x11421f6cb7701be 0xfb42cc860314c2 0x11bc09385f316ee 0x22dc340891f0e02)) (q (w 0x1cb406f80d509b2 0x139c276883f0cf6 0x17cc0f581e281ab 0x19340dd856b0a0e) (w 0x88c1d08711120a 0x15d42768b770212 0x120437f83030cfe 0x16f4333868109d2))) (q (q (w 0x17841ff84e7064e 0x35420b87fd0862 0x1534225867b0e5a 0x37c2c0870106ce) (w 0x1e2441f83e30be6 0x426611895a81ab 0xccc0f1c06d0591 0xd9e01c86e88447)) (q (w 0x1be21f6c7ef16b5 0x280c2de444b89ce 0x1ac06f83ed024e 0x1e2406a867b0e5a) (w 0x177c31384ab907e 0x19ec1f6815b02a2 0x37c06a87890e5a 0x12ac31e44b3907e)))) (q (q (q (w 0x12cc2cc85f502a2 0x1cb433d83ed02b6 0x20fc06f80d50f12 0x13b418c8b768957) (w 0xfb409384310b7a 0x1e2441f872d0cf6 0x2b8a18cc0df01aa 0xabc32684b3824e)) (q (w 0x19ec1f6839302c2 0xc6406a846b0e5a 0x37c3c4883f0956 0x17d42cc85de81bf) (w 0x1ac06f85bc8957 0xc6423583930956 0x35606a8789107e 0x37e67981330da5))) (q (q (w 0xf4c06ac0d50d4d 0x12ae2ae83d28633 0x1ada26dc53707a5 0xf4a0a1c4470286) (w 0x33843b644478ac2 0xf161e2811e8a9b 0x182a2a8c7c107a5 0xb5c13f855d8252)) (q (w 0x1e4c262820f0c5a 0x157213fc127178e 0x194c262c62d050a 0xa8446682d70546) (w 0x2edc13f8127041e 0x163c00c879284ff 0x49c4d8872b0e62 0x9fe14f801984fe)))))) (q (q (q (q (q (w 0x82416b82a30989 0x64150827f0ca6 0x1c8a00ccbb7024e 0x9fe00c85e50272) (w 0x165402e82a30f25 0x2e4439783450e56 0x49c39286e907fa 0x2eea1fec10504fe)) (q (w 0x4dc36783fd0a7e 0x9fe13f80190bca 0x179413f812b0c59 0x4c4305427f8032) (w 0x6600c85e504fe 0x9fe29380f51521 0x2ba1fec0a7022d 0x14ec35140af877e))) (q (q (w 0x93c27244c58e52 0x5ec0bf8212849f 0xa7c15086528427 0x14fe2ab83d289cb) (w 0x16543e083910e41 0x13bc1c8c7290e5e 0xa944ce87308abb 0x139610484e48ad7)) (q (w 0x15ae3e0856b0f25 0x1ca22bac80f15cd 0x1b3c201856309e2 0x1c2c2cd87c10ad6) (w 0x2b9a201c67900e6 0x139416b456b8032 0x100e201872089cb 0x127c2cdc15f09c9)))) (q (q (q (w 0x15d4367449f8cf2 0x1e4c2018723093e 0x223a201c6790032 0x19e434c86cf03de) (w 0x1c8c0ac8478893f 0x1e4c24f859b09ca 0x100c47084030d32 0x56633c86990312)) (q (w 0x5660ac855d0e4d 0x1ff4201c3ff09fd 0x15ac33c44799786 0x1b3a0acc15904d6) (w 0x5663c98159054a 0x564398858f0aa1 0x127c0ac8bac893f 0x564279839082b3))) (q (q (w 0x9fe0a8827e82b3 0x1cba1c8c26f121d 0xa943c9449f8b1a 0x64165880f09cb) (w 0x139627286cf01aa 0x1ca227fc38b0a0d 0x127c3e084e70a7e 0x56439584e50e62)) (q (w 0x89c54c8caa82b3 0x127e15c8440844f 0x31c436e44e581aa 0x15ae09381208abb) (w 0x1aa22bac2c70631 0x13e438c458f9032 0x17c4034806b0d0e 0x1ff4220459b82be))))) (q (q (q (q (w 0x1d6437e831d0b7b 0x22415b8acc863b 0x16b4194844109ca 0x17c418e83690692) (w 0x1d6427c868700d2 0x166c238846f00ca 0x764632431d81aa 0x23c466808d035a)) (q (w 0x17c434381fd05ae 0xc7438c806b00e6 0xdac06a859b00ca 0x11fc1ac81dc83b3) (w 0x15fc1fb872b10f2 0x11020eec3e3082e 0x7720fec46f0862 0x185a0a9c3ff02a6))) (q (q (w 0x16f20eec8451206 0x308c3ac86fd02a6 0x1bf42f0844082a7 0x25a40ee431d8eb2) (w 0x308c0a987190882 0x1cac06a87590dfa 0x11c423781fd063a 0x15aa0a9c74906d6)) (q (w 0x54c0ab8c2303b2 0xb2a0a9c74901aa 0xab463241d9825a 0x3ec2dc41dd8552) (w 0x12ac3b741fd81f2 0x1ddc27b84f31512 0xca61528440863b 0xca402e434981aa)))) (q (q (q (w 0x240413e831886b3 0x319427984f706fe 0x12ae099812288ff 0xc7223fc24108fd) (w 0x11fc1a482ad06ee 0xa84632434984c2 0x13cc4808319053e 0xd240ca818b06fe)) (q (w 0x20619480808693 0x13dc04080d50639 0x2412040c3490456 0x255c0ca85230902) (w 0x16e218ec1c5038e 0x47a194c0c90196 0x19643684349825a 0x1b1413786ac88ff))) (q (q (w 0x1b7c096863c89cb 0xfe46a183188ad7 0x2ec43fd84f117ca 0x207c278850c8b37) (w 0x83c5d8844100ba 0x1b02286c7fb0b36 0x138a2cdc73b01ee 0xe72271c1db0af6)) (q (w 0x19444741118222 0x16f629a83d28af7 0x1ea1f4c3e90871 0x1a43e6407b8a62) (w 0x17961f287528873 0xb322f9c58d0ef9 0x10c031460b8afe 0x182a021c08f0122))))))))) (q (q (q (q (q (q (q (q (w 0x534553406383de 0xe5648883948c17 0xb32326c4f10f2d 0xa942ae857f09c2) (w 0x13860b98a8119e2 0x310c27084f30d11 0x16ec23c873289c3 0x2b9c39d46538bce)) (q (w 0x4cc135865989ce 0x7bc1a085c68cbf 0x171e2568b648683 0x199e54082a519e1) (w 0x2ddc0c4858504a9 0x199c2ae826f092a 0x19a6270855f0d36 0x1bb439a81370ca5))) (q (q (w 0x194c13786588ca7 0x1cfc33480b719fa 0x12545bb8c431502 0x157c34d86670aba) (w 0x157c621885d09c2 0x2964326465389c2 0x11e439b85e7095a 0x1bb439a857f09de)) (q (w 0x7bc6218a810e7e 0x13842af82970e76 0x12545bb86670aba 0x7bc2bf847c8cb3) (w 0x13bc39b84ad0c9a 0x310c39f86590e66 0x13842af82970e76 0x12545bb86670aba)))) (q (q (q (w 0x63432f8266852f 0x99c1568b1e84cf 0x2c439a8a810caa 0x1cc1a082290246) (w 0x2ddc333855d0266 0x33f46788c43092a 0x194c270855f052e 0xc277803e84cf)) (q (w 0x2c405c872104ce 0x1cc1a082290246 0x13842af8c4306ae 0x33f40998cf10ca6) (w 0x2ddc333855d052e 0x16c621864d092a 0xfe62184e10abe 0x1c7a02dc3e314b9))) (q (q (w 0xf4a114c74f0c3e 0xfc1e9426780f6 0xd060938784852f 0x37e67980df0c1d) (w 0x11f630e85550c31 0xcf224ac53307a5 0x3ec263433d885a 0x138609380ad0f96)) (q (w 0x15764d78b050e91 0x19922afc52907a5 0x165c35c4225844a 0x21422e5c87f0b96) (w 0x18e21e2c0ef078a 0x1b7a30cc4e912c2 0x18645bb461f8a5a 0xf1406a82ab09ee))))) (q (q (q (q (w 0xaac18646198c3e 0xc361e286190786 0x2ee44d986410165 0x2ce115892f120a) (w 0x14cc1e1847b0f71 0x228c153863c8c33 0xa046544641831e 0x255c46b8bd90bd2)) (q (w 0xf0c4d588e30c82 0x1906299822b0a5a 0x18f2326ca2b12ad 0x19043268197021e) (w 0x14b42eb86190902 0x15a405984870a66 0x228a059c3c30a66 0x1efa087c1a10482))) (q (q (w 0xf1406a830d0166 0x126c2ee40b38c3e 0x2ce059881a832f 0x17542fc8d390c59) (w 0x18ac52b8414861b 0x165458343c582ae 0xacc15b853398ca 0x11040af88870bab)) (q (w 0x187e02e8619907a 0x1882148c2170521 0x13e4310cb7710fe 0x19062ca85f509e2) (w 0x18e2326c87505ad 0x1a43268157082a 0x21545bb81bb0262 0x25a430b84f109f2)))) (q (q (q (w 0x190436086fd0be2 0x9f432e883d0882 0x190630f805d02fa 0x110415982b718c9) (w 0x165431085f48c9b 0x197427c84f10c9a 0x187e320861f00ba 0x2c1c310c58d0cd5)) (q (w 0xc3620a830c8c83 0x2daa20ac5f30efd 0x172186c123061a 0xacc28045f39076) (w 0x187a280c7ed056e 0x57c1e2464d89d6 0x19343598b77024e 0xadc1598b4c878b))) (q (q (w 0x193430f83c50fda 0x194e2c6871c878b 0xf1438f865580ba 0x7d400d43c58c9a) (w 0x2ddc32683c50e1e 0x17200dc61f09da 0xd6400d41f5907a 0xa7c31089fa878b)) (q (w 0xf1427586548c3f 0x1884275871e8c43 0x6e00d82a5078a 0x8ac1e2c2ad15dd) (w 0x2bbc2bb85068c43 0x193628a81a7035e 0x69428385770f41 0x2d34326895702c6)))))) (q (q (q (q (q (w 0x13a411384e70c42 0x26cc1c3851509da 0x1b94389822b1532 0x2a641e2416389d6) (w 0x1c721e2c22b044e 0x58c38781490396 0x526275801b0d9a 0x18241408b0d1771)) (q (w 0x8bc1e28b4d0292 0x13a42758a99044e 0x235a0a4c22b09da 0x3522014c029004e) (w 0x74c2c441638042 0x89e1a4862a8397 0x208a117c96116ed 0x74c0878349963a))) (q (q (w 0x9040d0822b11c6 0x5c41738904821f 0x2e7448243c582da 0x2c2c4809d0396) (w 0x98c08782688c43 0x128c1dd410f8456 0x9a4087809f0bae 0x188611580050c42)) (q (w 0x18ae38c8b830d99 0x128c5bb848109e2 0x52400d80d50bae 0x8ac134826304d6) (w 0x1c15682108c9b 0x68428a8245091a 0x846115826904c6 0xab438681470e3d)))) (q (q (q (w 0x2c8c07d84f5028f 0x1884108816b0776 0xb9c13481a1021e 0x91424689050742) (w 0x8ac131864d0a2a 0x2c8c0cc81468423 0x914108819309f2 0x241428a83a1091a)) (q (w 0x98c08781a10c9a 0x1b320a3c22b04d2 0xaac5f580eb044e 0x6c0bf82ad0456) (w 0x1204587897e82ff 0x5fc27c84f109ea 0xab411581790162 0x2a1c580885a82ff))) (q (q (w 0x5ec1248bd9086a 0x18841158c408333 0x178c23c870e8423 0x13c4366865b0002) (w 0x121c2eb848116ee 0x3c07d82c51772 0x6c06a80cf0422 0x5240a3817f0c42)) (q (w 0x502108c22b0332 0x3ac058801b01f6 0x89e0a38211018e 0x17ec27c8133045d) (w 0x89c32485b90ca2 0x6c06a8211018e 0x8460a386210292 0x1684166849b0bbd))))) (q (q (q (q (w 0xda43d8880308b6 0x2c406a80cf07aa 0x33c0638bb8819f 0x241428a89b3091a) (w 0x7142408b7709f6 0x134029800f1292 0x6c10888e3078a 0x8ac0a481470c42)) (q (w 0x7bc0c78ba880a7 0x2ddc38c86cd169a 0x66402984f709ea 0x5fc115801b01aa) (w 0x18aa029c149028e 0x33e135801b01aa 0x33c27884f50a81 0x2cbc310822b16ee))) (q (q (w 0x4cc487871c819f 0x77c27c81010c12 0x30c065826b019e 0x52400d8053165e) (w 0x13fc2f74053828e 0x1be40f781ed0ede 0x4062bf8be2819f 0x2f920a3c2a917c9)) (q (w 0x245430a4149854a 0x5fe2bf826b0502 0x15dc0678b8700a5 0x69424085151366) (w 0x255c0c3819f031e 0x1b645a2863702fe 0x2f9415282ad055e 0x51c3aa8c4316ee)))) (q (q (q (w 0x2d141568be4819f 0x51c62189570316 0x1a345f2417f819e 0x27a0cccc4301f6) (w 0x2d12108cc430bae 0x64c53f81e903aa 0x66410885cf02c6 0x1d54621829b02fe)) (q (w 0x18520bfc0cf028e 0x9f414086d9170a 0x6f418e8b4504d6 0x33c0bf810f11c6) (w 0x33e0a38c430afe 0x6542c481cb039d 0x148c482848102e2 0x4b43c241479886))) (q (q (w 0xabc31786d100a6 0x7145bb814917ca 0x51c05880cf0ac6 0x310c597895704c6) (w 0x31c55181648293 0x26cc5dc80870116 0x63c32d84810bce 0x1b445bb819f0346)) (q (w 0xa94156868d001a 0x1145f287350552 0x52447187f50096 0x98c0a3800f0016) (w 0x310c2bf8b2f12ae 0x11606785630516 0x15fc368847f0595 0xa2c3fa8be5054a))))))) (q (q (q (q (q (q (w 0x5061528140828f 0x18fc39884c30c39 0x50606785570282 0x30c0a082af17c9) (w 0x238c07581470196 0x9ac06785631886 0x228a0a0c0b1008a 0x245436841478692)) (q (w 0xabc2bf862f0866 0x9ac0678563054a 0x9040e981470502 0x2f940228c430282) (w 0x9041568a6e8283 0x11446b81a117ca 0x33c2b18c430282 0x4ac2ef40458f6a))) (q (q (w 0x108a067c4d30c4e 0x1cca0a0c8610ac6 0x158c2da4147980a 0x17ba0a4c4550b76) (w 0x4cc09b861508f2 0x51c36c86f90eaa 0xabc23f41498292 0xa943da81490ac6)) (q (w 0xde20a4cbe50f6a 0x186406a416587e6 0x64e17c87d482ff 0x3520cac5810aa5) (w 0x165c03e41998a02 0x67e17d823880fb 0x14320d1c2f30b99 0xa9430f41cb82b6)))) (q (q (q (w 0x7a601c897683a7 0x10fa0d7c1af08b9 0x165446e42118a72 0xf601c803c844f) (w 0x10f2117c59d0ad9 0xbd41ca4239829a 0xa6e06a8582848b 0xb32162c59907a5)) (q (w 0x67a166c2c701aa 0xbdc0d1419f85de 0x74e0e980d48347 0x106a179c595081d) (w 0xbe412242f7826e 0xa141418006848b 0xc765fe86a28507 0x1e021a4cbf50e9d))) (q (q (w 0x17aa1bcc7730aae 0x158c37c43958312 0x9bc65143bb8dda 0xa943c180450cee) (w 0x15fc1658be50f6a 0x1ed415287830292 0x55c236414997ca 0x108e03681e684df)) (q (w 0x1ae42e584530c61 0x139c27682a50572 0x1ccc2f9805d0afe 0x10f602e883d0b2e) (w 0x1a2c39f80730965 0x17cc0cc86c509da 0x17cc152801b00ba 0x141a0ccc43d03ea))))) (q (q (q (q (w 0x22240a941f5895e 0x17d42ca85f0887b 0x17d433e873e887f 0x19f42fb44538c7a) (w 0x114c2c687410c7e 0x57c0ab81270036 0x1d02229c05d0332 0x17d222ec73f0b1a)) (q (w 0x17e2257c5f70b1a 0x348a259c62d08a2 0x57409384b31406 0x1ada259c19902ae) (w 0x55c09382a5078e 0x1212261c19908a6 0xb545558507034a 0x5c23583f705a6))) (q (q (w 0x12cc00d8357024e 0x280c31d41a58332 0x55c09381a505ab 0x10d20d2c4c30332) (w 0x5c23588b70aee 0xd5c0d284d905aa 0x114c0ab81270036 0x69625984c30332)) (q (w 0x122c3ae80170af9 0x13a40f44435891a 0xe455682d5074a 0x6941c6846908ce) (w 0x130c0cc8157024e 0xd5c22984b3086a 0x147c3b741a58036 0x6c0d2815382a6)))) (q (q (q (w 0x1654261819908aa 0x426084843e834b 0x49c00d81a509ce 0x16540cc815f02ae) (w 0x49c084801a834b 0x16540cc815f02ae 0x49c186410989ce 0x6640af815702ba)) (q (w 0x114c152802516ee 0x2262012c1a50a12 0x9f4152802508be 0xd5c274812702f6) (w 0x114c0d285090036 0xa941698246804b 0x13a422984ed0566 0x960d28509004a))) (q (q (w 0x424012815310f1 0x66422a801b0b2a 0x6640ab8127185a 0x8ac3da402580ba) (w 0x13b421f4045808a 0x1cc03585d900ba 0x66400d815f004a 0x426208843e804b)) (q (w 0x2ddc08484ed02fd 0x17400d807300d6 0xad454184648213 0x54e10281db056e) (w 0x696362858d0d8d 0xdac08482c90035 0x54e012819902a6 0xccc2c684e70ee5)))))) (q (q (q (q (q (w 0xadc02e845d02a6 0x139c3ba41998036 0x11740a983330332 0x54e15b801b00ba) (w 0x23345ec81eb142d 0x1fb4084805d0c82 0x42601281530822 0x2d140dd80f11749)) (q (w 0xc1c1528a6d09ce 0x1fb408482b314de 0x42601281530822 0xac402e82b90c81) (w 0x54c01287ed0212 0x18e2084c359004b 0x1720a9c63d0b2a 0x1b120ccc025093e))) (q (q (w 0x10fa102c6c10b2a 0x6640a980f10336 0x42400d817f040a 0x6e02e802510f2) (w 0x1ae2012c18b16ed 0xcea02ec74f0ab6 0x225c3074109868e 0x1564355417f9a06)) (q (w 0x183405b869a8317 0x33cc1518d028333 0x1c3407b86b28337 0x9f643985ec848f) (w 0x40a16ac32d0f65 0x2ae43a0404b8096 0x8a638f877b0452 0x2f5a11bc2370ed9)))) (q (q (q (w 0x39436f430d83de 0xcb6272868e81cb 0x1b5c36f8a850c05 0x14e435e433b8da6) (w 0x9b430443478d1e 0x1cc38c43598d2e 0x1ccc2ac874e871b 0x29606080a488a7)) (q (w 0x15340c4818b10d9 0x62427a8ca48317 0x1e0c1288ca288bf 0x117c2d58149042e) (w 0x1ed42168429002e 0x224222fc0450cee 0x10cc13882170b0a 0x524115867707f2))) (q (q (w 0x10ce65187b5007e 0x5c27c845f16ed 0x328a22fcbe5007e 0x19dc15287830202) (w 0x117c23681270456 0x2f9401f87b50292 0x2f8c65141018866 0xa9415787830282)) (q (w 0x8ac33b8be50afe 0x51c3da803f0292 0x16dc65141418202 0xa943da44339202) (w 0xdc04a445f97ca 0x2f1c00d8158806f 0x1cd42b386ba812b 0x1b6c1b786cc88cf))))) (q (q (q (q (w 0x12161b786c088d3 0x127e2ee855b0bed 0x12ce312855b0c7d 0x130e15282af09ad) (w 0x912269cc430abd 0x22dc1c18aa30726 0x1ff2122c9d115a6 0x5f4142891f006e)) (q (w 0x10b4214843102f6 0x5ee55185d2806f 0x382142c78307a5 0x1892121c0e70486) (w 0x1ff226cc0ef01ee 0x1ff2272c6cb0daa 0x13ee21886330c52 0x13665a884d90d6d))) (q (q (w 0x13fe2f7812b0c6d 0xd610480350085 0x176a021c04f06a9 0xa12280c691026e) (w 0x4b431c428581aa 0x148e2b183188a1b 0x218a2a0c01b0631 0x2a3c3dc4553916e)) (q (w 0x14547455b884a 0x8b404c88128b07 0x8b623d809e8133 0x16261d283f507b5) (w 0x17c22ccc6f10631 0x19ba2cec6db026e 0x3dc15f45a18746 0x116022803e857f)))) (q (q (q (w 0x31222d5c1330c35 0x60463f427b84f6 0x139c02245cd82fa 0x176662886b88b9f) (w 0x119a2f1c4f10089 0x121c246803f125e 0x28404e810e8bdf 0x17ce11589051772)) (q (w 0x186630685590c39 0x1b522cbc5970ee5 0x11c446783b18762 0x135c1fc80cf024e) (w 0x135c063861f815a 0x49c23846218036 0x192409685c08c57 0x18f429481d08b83))) (q (q (w 0x2ef423641d18aaa 0x5c236455588de 0x18c627580168c5b 0x1f0a0f4c25f03d1) (w 0x1f0a12fc24b09d2 0xad4008463b8496 0x55412240118562 0x1b7c06a8070848b)) (q (w 0x2c43b985650036 0x3dc39f464d823e 0x9c43fc464d8c9a 0x195601f80f28ca3) (w 0x1df232cc0b70935 0xa9420a465f8b2a 0x5cc5ed44158caa 0x1b0c275871b0e7a)))))))) (q (q (q (q (q (q (w 0x1dda0b9c4150d12 0x5ce32a81730cbe 0xfc0b980d501e5 0x5ce0ae855481e7) (w 0x3ca20ac4f301e5 0x23a44ba465589ee 0x1df417987768cbf 0x3cc32a876909da)) (q (w 0x57453b40f39886 0x3ce20a80f28cab 0xb1c06a853d07a5 0x168c2b788c5164a) (w 0x13342ab82c701aa 0x105620986d0858f 0x14f600d84f70ce1 0x11c093878500a5))) (q (q (w 0x142a332c53d0162 0x14f405884f514c2 0xc62285c01b0bbe 0x199428546678a5a) (w 0x180c0ef81cd039e 0x6c27781ad02f2 0x52433341cd8a7a 0x4c424d450b89de)) (q (w 0x135c08e46658bbe 0x1ab447180fb0c4e 0x1924368801b0826 0x13d406580c914c2) (w 0x96c0e6850b0d9e 0x6c36f80b10a7a 0x1ab40588414823b 0x47400d818f12ae)))) (q (q (q (w 0x47427a8a60823b 0x182208ec01b0a7a 0xbcc30b418f89e2 0x184c30d860909d6) (w 0x63c30484f50282 0x186428d819e831f 0x22dc1f183d30a96 0x165429586110c0e)) (q (w 0x67e309861b095a 0x13bc0cf84e70c2d 0x1654297853e833f 0x18720e6c01b0bfe) (w 0x185c30a81cd054a 0xdcc0f141cd8c36 0x17e426b8c1c83c7 0xccc0f185d313a2))) (q (q (w 0x96e26980f283c7 0x17f430a81e30c19 0x13dc27481cd0c2e 0x181c45b818f033e) (w 0x9d430b41cd8c22 0x13dc2fe806d09d2 0x18040cf8615031e 0x22dc48385d3039a)) (q (w 0xfdc30886070ffa 0x13dc18685fc83c7 0x18540c781cd0c02 0x78e0f18603033e) (w 0x78e0f184e90c2d 0x14f213ac2450ba5 0xd7c29785ff1592 0x9142e9893906e6))))) (q (q (q (q (w 0x185c26688f10bf2 0x78c30e858d09d2 0x734300893d0c1a 0x185430d86070c22) (w 0x5020e6c18f033e 0x14ac1e981e3833e 0x184c30d86170b2a 0xd7c30e430d839a)) (q (w 0x24f430d86130a56 0x20121afc19f039a 0x6c48385ff14ae 0x13b42fe83d301aa) (w 0x180449e835f0ffa 0x18541ab88b707ee 0x184c295819f031e 0x181c186861b039a))) (q (q (w 0x78c18c418f8c22 0x734309852b054a 0x184a0c7c18f0c36 0x163430a8557081e) (w 0x7340f1c61b0c3a 0x78a0c7c18f033e 0xe940f4419f89ce 0x73644a846b155a)) (q (w 0x13a40cf41e38c62 0x184427481e2833f 0x17f20f1c18f0c0e 0xfb405884ed0682) (w 0x78c3fe884f0c12 0x181c308818f155a 0x185419984b1033e 0x105c427860909ce)))) (q (q (q (w 0x2ab401f860d0ffa 0x67c3038611031e 0xabc30041e383c6 0x48407780f70bf2) (w 0x18441f681270c1a 0xe4c2e9806b0c0e 0x10a444a860908d6 0x3be0c7819f03c6)) (q (w 0x3ca0cfc88f0c25 0x13d400b41e38c5a 0xd06218846c861b 0x111a1afc12709ae) (w 0x186a209c0f301aa 0x180407984130a52 0x135c09b82748827 0x9d630186070c22))) (q (q (w 0x2efc55181f30ba5 0x15141e94415874a 0xc34235836b00c6 0x35420982750c36) (w 0x13dc2fe81ef031e 0x9d607786170c06 0x3541e9852b0c35 0x9d667b82750c26)) (q (w 0x14c1e984f519f5 0x35430c801706ae 0x13bc30a430d84ea 0x105c07786170b46) (w 0x104c13386128827 0xc3423e861d01aa 0x184c03d859284cf 0x10b406a80f30aa6)))))) (q (q (q (q (q (w 0x183430886070ffa 0x13c419e430d84ce 0x3340b080031422 0x26fc45481a900a6) (w 0xc3400b835706fa 0x99c21684310ffa 0x9d40c786070c22 0x3fc1d2844c8353)) (q (w 0x18441ab880300a6 0x6a423582750c0e 0xbdc0bd4267831e 0xf6c22680b101fe) (w 0x11ac30186070c22 0x63c0d482670c12 0x181c30883ef082a 0x185c235835f0c06))) (q (q (w 0x5ee0c781a901de 0x3fc55182af02c1 0x181c308817b0456 0x63c236846b04ea) (w 0x157c30d40ff8352 0x3fc07980d51886 0x10942c9860c82c3 0x3cc06a816109de)) (q (w 0x13bc0f440ff81fe 0x18441c18aa3074a 0x6a40c7846b0c0e 0x2ccc249832282c3) (w 0x13cc27785fd0c26 0xcbc67d417b80d6 0x184430480531006 0x174a133c18f0c0e)))) (q (q (q (w 0x185c06a816102f6 0xc64133836b01de 0x6a423580ff0c32 0xb1a0b0c275031e) (w 0x185c3038611048a 0x3fc30e860301de 0x63c0d4846b06d6 0x174a0bdc1610c2a)) (q (w 0x1854266817b1592 0x354077861702c2 0x11ac1b5861d0c06 0x5860c781a901fe) (w 0x58403d856d0c25 0x35423681270632 0x186407786170c06 0x1ee0c781a901fe))) (q (q (w 0x17f40c4806b11bd 0x13c427986130c12 0x1ec00d85ff09de 0x183207fc0ef0c2e) (w 0x187415c85f919d6 0x1a430a807b1156 0x586077861703e2 0xdcc30484f5033d)) (q (w 0x17fc03481f102c2 0x3fc07786170036 0x321c306416180f6 0x5845bb84f90c12) (w 0x3fc30a80ef0c2e 0x1ff430c83d281ff 0x18440af86b508da 0x185c2ca818f0c0e))))) (q (q (q (q (w 0x6c2ff852f01de 0x7c411340ef80f6 0x3bc07f85d282c3 0x2ffc1e940ef8c36) (w 0x5ee224860c81ff 0x63e2ed806b0d2d 0x67e2fa81390e99 0x1c720d4c4510bfd)) (q (w 0x106a0f8cb4f0bd6 0x17842a4426796da 0xf2431b427587da 0x35400d86a302ae) (w 0x1d92163c5970e8e 0x56405d84e91106 0x160413882c704ea 0x1be406a801b0d46))) (q (q (w 0x2ee2cb87470eaa 0x149c1f687fd1381 0x22b405d861502ba 0x35435f887f0b1a) (w 0x1d1c3aa86f903be 0x35205dc76f0b2e 0x16343b94275854a 0x2ee05d82750eea)) (q (w 0x2ee05d84fd10a9 0x1892163c1df0b95 0xbde2188ccd0252 0xdac1c982230bb9) (w 0x1adc27586b308de 0xc3610784ce8447 0xc342ee806d05ed 0x118c48f83270c02)))) (w 0x1acc111842d0ffa 0x35410284eb07da 0x2ec0dd86bb0d62 0x111c0d5054a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8855473083909187567713),(3,1026919682631073927),(6,1026919682631073931),(8,1026926829188128915),(10,657604719695413264),(11,133605495595214),(12,14362001441),(13,1581239),(14,8486326517309591519329),(15,118761685377159),(18,100616656707630),(20,1094484123408851079),(21,698125018559299658),(23,65289410570967669760229511),(26,35228761134636006231303454306778448017),(27,626465670110090427011580559513),(28,14497276099),(29,15436914807),(30,8486497688185728516296),(31,1982587),(33,71334740861516985543000203),(34,15704973435),(35,6494024117452704669832),(37,102264984453263),(41,133603213631566),(44,837748698682490902),(45,977343248056573984),(46,1135030263882932320),(49,554004880936001568),(56,453131393819600686969402949658),(61,1013428126544494616),(62,1035928528602734689),(63,7969961829224621981831),(64,1080966727188471920),(65,16241836151),(73,282270278373146871828672757766),(74,14362820694),(75,7158178969948368552070),(76,8966158051953823932563),(77,532372856547274895651708911754),(79,133605830647955),(81,6715299460346743750688),(82,64987511238522682488291475),(86,123158188490785),(87,995394484165582994),(89,58033051563499017048899616),(90,532372856879338791031484235862),(93,1053913238418612267),(103,105563586428961),(106,1572993),(111,123158188458017),(114,123158188195873),(119,123709487775768),(121,1982578),(122,8412728729037172129949),(126,8412557569709464420508),(127,1035945574254248058),(128,128657961705595),(132,128656887890123),(135,1094477526070411414),(136,41875550224953369093449086852609351727),(141,12483256440),(142,601708681311078615866861084736),(143,2147696662),(144,2147696654),(145,2147663886),(146,1745010702),(158,1008906376451637281),(159,481935743771099215),(160,15705235579),(161,102265050628118),(163,128657893843040),(164,15704932475),(167,70376932302903),(169,131951865372700),(172,14362787926),(176,4464621029225822281745),(177,1094477526070321287),(178,1013429227600052344),(179,2028404386284037923462673126735878),(180,194621209395299),(181,873790146729820294),(182,873792345753075846),(183,85770094731314),(184,124804368777350),(185,68917073743772762752163993),(186,873791246241448070),(187,8486344547653435736183),(189,5608328160749201588246),(191,123155772538913),(194,1026919682631073959),(197,9298194941127722131495),(199,927841588460568591),(201,9335147007963584798933),(202,123158255296608),(203,6862837345655286136854),(204,100065759412247),(205,102814538539041),(207,123154966970401),(209,118210990121095),(210,138550948405306),(212,6715299437806017052686),(215,76171219020328988810092713),(216,576514084523606048),(219,1925166),(225,72542633375163836296192038),(229,68917073685218819629588625),(230,4929222290307938822881349476212930),(231,1053937981860438154),(232,702630269064978460),(233,102815881298049),(235,76171182140358783877128334),(236,70373106712605),(238,1139542659670802544),(241,8302007728900135977074),(244,8486475169637500330190),(248,569514684465991778738597388313),(250,8892393607402762928297),(254,8855279414832968810608),(258,131953878638650),(264,463901001544753174),(265,1080969475833340078),(266,126456320450662),(268,1035951071812313184),(269,2007261),(271,5756032717176168636448),(272,1040450275608486038),(273,76473192180249677116334123),(274,1094475326912929942),(275,544997684231667760),(276,76171182126842490523713550),(278,1094503917570711699),(279,127001176842272),(280,43433863675930),(281,531473140380483606),(283,1135033562149388407),(284,4462667441652123926058495919726737),(285,1135012669683630113),(286,4612235521361185693788),(287,8966135548799832473746),(289,7969808679346279465096),(290,8412728725738234290321),(291,113262180548635),(294,35969712453515984687718432),(295,4390617853758443618327),(296,544971292731129894),(297,544983388030165042),(300,2596450523211174891448663126958112),(301,133056611483769),(302,128651451367542),(303,16174211127),(307,7896026202248055095313),(310,4169256924873861890073),(311,1013430876934512797),(313,299617459219596615550576746528),(314,16980074625),(316,1008919579114192929),(317,55315034689386229911437448),(318,1035927979517992976),(319,8892357587951122882713),(321,8412584594056007590023),(322,128655746318400),(328,98413471817775),(329,1013428127618302105),(331,16241393782),(333,105565331079232),(334,355814610286411801),(351,549489187821797435),(353,310372248648528833011484091986929035346056),(354,67078330433601),(355,8634085135075839959083),(356,43985767317518),(358,4362469408),(360,8486322008206566809616),(362,2631803753350576706432392227539197707133485192),(364,80273610948675),(373,16174760059),(377,67078330392679),(386,9335079443521531822237),(387,810742502202245148),(393,1035941177416278150),(394,1035945575462789254),(395,1035933474257379361),(396,12885901430),(398,1135035761172635702),(399,896308694488260742),(401,43985767284750),(404,8855405529915917942896),(406,864793395250806841),(408,1008906380680052832),(411,869290946692645017),(413,72544035688063536724443192),(415,128656686538890),(416,1139534415279685789),(417,3948017612972643278877),(418,72846193360509895997669536),(419,1035930181091385402),(420,1135035763991208032),(425,8389599347),(428,510086307918688286936800813088),(429,32437740740630),(430,70376932171831),(432,463918595677175855),(434,70376865292379),(435,14497112150),(438,9298028294199628144764),(440,8486466157489234174016),(442,864793391291703329),(443,1135040709310996655),(444,138554169581688),(447,131956831346800),(448,133603750527158),(450,67707557569739948162424879),(451,8892357587952331268290),(453,8892357580805304238225),(454,1080977167783157775),(456,66524816007200),(458,4464575984431777832985),(461,128658296463466),(462,4464621031976145002543),(467,128655075237994),(469,117661972979858),(470,133055135768722),(471,123158187950113),(472,125906967560225),(475,544988887132012576),(476,70729761325719340385222670),(477,15705071739),(478,8855473083357954695207),(480,73752592532275843088703636),(482,73449143448125039587704966),(483,85765866651662),(485,70377133752379),(486,64877025058838),(487,70376932450359),(489,8590934134),(499,35737282199569),(500,4464643538427195088921),(501,508960090381475872),(502,76473450448213247899746464),(503,105565331324985),(504,65289927079803932852248712),(510,66496823744058005826723980),(513,123708548259985),(518,1089989871509602502),(519,70376932450407),(520,1974318),(524,15368904759),(528,126456051982426),(529,355810211904405521),(530,16242229367),(531,927820696128970767),(537,72544182807082738538373152),(538,1139536614236209266),(539,6715317454403549790222),(540,508963386433069073),(541,138553499295900),(542,8855085744651869233231),(543,131951060066320),(544,16913399937),(545,36574359938868021761269815),(546,963870386016223246),(549,16174833770),(551,47832514355238),(552,47830903496718),(553,138553498493024),(555,138553499295945),(556,1053965470590263392),(557,1080969473349263407),(558,16912490586),(559,15705055355),(560,102265050628110),(562,72846488431842885293703328),(563,15369453691),(564,8855365002463449587776),(572,9335079445720152088721),(575,105563585986593),(576,15705358563),(577,139099496489018),(578,8855274878243026100282),(584,43435675926575),(586,133049497894999),(587,1026942225639678146),(589,25840670916625),(590,4353895526037841174575),(591,1135009370343432208),(592,564568668108990981562980106393),(595,70376663769147),(597,35735805804558),(599,138548129832976),(601,1135009371148738588),(602,131957033337000),(605,43433863626774),(607,481939042305957930),(608,67074169061405),(609,139100771516449),(610,1053959972763656298),(611,66496823744058005491163275),(616,1892398),(619,105563586494497),(620,12483526683),(621,70376932302935),(622,463918595744325646),(623,1135039063399415980),(624,67707963330605608711839777),(625,15906717917),(626,9335065932722649694272),(637,1139534415615557660),(639,1053928084376207393),(640,864791193677381665),(641,481935193277063238),(646,1080949679992610849),(648,15502794767),(651,8966158069546815512711),(655,481935193277063182),(656,1134986279256711183),(657,105561035989083),(658,134706416484532),(659,1085491218744606873),(665,1080962878159519873),(670,127005874454574),(671,70377133752427),(672,12281921654),(673,1695790),(675,1008911882129981473),(676,72846193360509896198996128),(678,138553901146214),(679,126457662595150),(680,117659959033978),(682,68917073743772762751893657),(685,8486430097902870249591),(686,1080987069696835665),(693,105563586232353),(696,134706416476306),(697,76171292595615206279823494),(698,8188248129),(700,68727664984177),(701,644071375254192175),(705,8966153565948462940307),(707,1135030265225158734),(708,1094492921246458006),(709,972895731307700371),(711,819723859376439350),(716,105565599481920),(717,131953878499355),(718,1080969473349779489),(719,972895730905047175),(720,517964540790104123),(722,1053947873035296801),(723,213862662881379),(725,83570937307169),(726,1026942225639629000),(727,7084207325725359611937),(728,1035908187906162790),(729,12282405014),(730,1053965470992777249),(731,4464621008333423632416),(732,1080944184179867760),(733,105559626563617),(734,70376932401207),(735,1080977166776877137),(736,7084252366119948566561),(737,80273610948728),(739,4464621029225151258671),(740,936843840987472008),(742,1053968219369799803),(743,16174735483),(744,47832447057946),(746,1139542660073455745),(747,1859759),(748,123157785567328),(753,13893034107),(754,4722911471757045719072),(756,117657945956491),(757,544983387358937113),(759,15369429115),(761,1094498968627798199),(765,684627416971264024),(773,65289410557456870878118033),(780,138548666654744),(783,968379483471134753),(784,118209782186017),(789,123709555343393),(797,15436013623),(800,1135006073687965825),(801,869296444452053046),(803,837749804301860987),(804,864771402066083904),(805,8486511180287073796192),(806,1053942926172184608),(807,8412728714190879137937),(808,806210861672095769),(809,113258355728462),(810,68917073689727917956276377),(811,1008886590141939808),(812,247723820176318481),(813,70373106638865),(814,131955220815950),(815,594279229051867130855553171600),(816,4464621029226963206169),(817,581014385213390874),(818,7084198277838335582230),(821,1135006073687965820),(823,50583642456123),(826,138550679920694),(827,128655075270710),(831,1099011914909532372),(833,68727396507707),(834,1013428126947156118),(838,626471110534501579180253347979),(858,1013428676904624273),(888,105565599522880),(937,576514084792107040),(961,128655746359360),(962,43433863675926),(966,26391433527313),(967,4722659247634904252433),(970,107215268880409),(974,8412692696941886718105),(975,133055337078985),(977,508963937799643153),(979,13893058683),(981,129205099520078),(984,8412670175645416308881),(986,15704998011),(988,15436791927),(989,783676368243613728),(990,126456723071040),(992,14362787959),(993,15436529783),(994,8855198355534348337206),(996,481917598943272974),(997,123158188392481),(999,8965991420966902775942),(1000,102266997989527),(1001,118211527385238),(1003,123155772473377),(1005,118211795427475),(1010,86319984803898),(1011,1013424278857842841),(1012,1085491219751624864),(1015,1085491219751575712),(1016,16912957563),(1018,707150362641645626),(1019,1134987379708313724),(1022,9335079445721964413122),(1023,53332421091342),(1024,833230805940879382),(1025,8412728724089973891266),(1027,16980418780),(1028,1035913683047555097),(1029,113261912449102),(1030,963875885588340800),(1032,1135024766056366199),(1034,123159664582752),(1036,68727597850716),(1038,117660227395642),(1039,1013429225385042039),(1040,8523368657783107240086),(1042,16309330098),(1044,14430003350),(1045,133053792837696),(1046,105565331054656),(1047,123157517099104),(1048,1089988770453708864),(1051,9298172437973059895374),(1053,16913268865),(1054,16107962497),(1056,123157517180982),(1057,1035941176207663182),(1058,1080949682677350433),(1061,3800421136337515962385),(1065,126458870636646),(1066,131957099864170),(1068,50031738748950),(1074,138553498763357),(1075,508960090381475865),(1076,63225878470682),(1077,1080990366620901488),(1078,1035927975893524519),(1080,65289669010057027776749704),(1083,117657408823312),(1084,16107184218),(1085,4353724365610353369110),(1088,131956831428710),(1089,4353895502947090292758),(1095,463901001410535438),(1101,79172890533913),(1102,8855301948225745174700),(1105,1026919682631098536),(1109,563012083009585200),(1115,8412728726839155589314),(1117,105565532823704),(1125,8302007728900404797600),(1126,106115020226720),(1127,68917073721255861844885649),(1128,100065759207481),(1131,1094477526070509718),(1132,123709555318944),(1135,508932598966394894),(1137,1094477526070542490),(1140,123709823721632),(1141,139104060383445),(1145,8301998717852187885720),(1146,837753099548024890),(1147,133605831188693),(1149,819734300642893839),(1150,819750799357165583),(1152,131957099815024),(1154,1094498968359362743),(1155,1013430876196315281),(1158,68723839270944),(1168,409875398806396960),(1171,85772108693537),(1172,1040449725315375251),(1174,900821639964467334),(1175,1099011914909311159),(1180,4612194984014454841361),(1187,61057026490673648194666635),(1188,8966176068551893532811),(1190,1053921486031511568),(1196,1040432130579177622),(1199,55616491349509745386070151),(1201,102266796662930),(1202,544997684231815238),(1203,133055471313042),(1204,76472970819346635488239769),(1208,47832447057934),(1213,102264246067216),(1223,83572548124705),(1225,1040450275608510671),(1227,47833118097433),(1229,896278454763905098),(1230,70377133752411),(1231,62127709175825),(1232,1022435325195247754),(1234,544999334170386520),(1237,8633918497494601515146),(1241,133605831123122),(1246,9335151511563212128460),(1252,563008783400951837),(1255,869287647553724561),(1262,1040449725516660871),(1267,869294794916208694),(1269,127005807689782),(1275,1134992876326101017),(1281,50029926785038),(1283,968389380350853254),(1284,1139543762471190740),(1296,1139544311555875029),(1297,972895730301067417),(1299,1139544311555612853),(1302,16913440980),(1309,1040432681274695830),(1316,4612235519711515328554),(1317,508942495175229454),(1319,68917073748277462763585693),(1320,564568668145920500156685615261),(1323,113259361722383),(1326,508960090113040416),(1327,48384350765111),(1328,927847080649941007),(1332,117659958960218),(1334,837768498281513018),(1335,98967590600794),(1338,864790096045736000),(1342,121510397894802),(1345,1135030814645682332),(1350,576525630670856271),(1353,968374537145409671),(1355,9298248963432396005392),(1357,9298172441827256565916),(1359,138553297805468),(1361,8412728724089973784721),(1364,132506789150888),(1368,113262180917326),(1370,963870386016690230),(1378,941344690761965702),(1379,4169428079254035374094),(1381,8855364996965891448886),(1384,564568668109031520007813087392),(1385,68917073721255315042222240),(1389,927841582420713487),(1391,106114214731921),(1393,50031738748942),(1395,508942495779250208),(1397,4722803382617142657056),(1398,1135030261869674529),(1399,1135040711928217778),(1404,101167351849095),(1413,4501492001574866247722),(1415,9298253512116429856951),(1418,68917073748281861346967709),(1419,4612194984014454849553),(1422,124806650757288),(1424,131953878589552),(1428,563012083009724507),(1431,1094477526137757831),(1438,1013416030842986649),(1446,927840490828922958),(1447,8486430115490425069607),(1448,10469466139),(1450,486447588594638895),(1451,1008919573410086987),(1457,117657945169943),(1460,1008905284121591904),(1462,117659959230487),(1466,1035926881885814886),(1467,1425454),(1468,409853406761689105),(1470,1035927977906790439),(1475,43433930907686),(1482,1035911484024561697),(1496,1013428677307007121),(1497,68917073725751215135105169),(1505,8412728728487013326993),(1508,43433930907690),(1509,3984978655114472939567),(1511,43433863757862),(1512,16242098295),(1516,12282405030),(1517,409871000759820320),(1522,16913350779),(1529,391856601981902880),(1531,138551351009344),(1532,122407096840666035289022479),(1535,126458199982199),(1537,15369650290),(1539,8855256872091256094734),(1542,128656685883470),(1544,7158165463545855164550),(1546,9335083948771232022684),(1552,7084252335878411911182),(1566,100066028085276),(1567,117659958722583),(1569,16242262139),(1571,66498483964537087903039633),(1572,55617266144289887205113992),(1574,1094492919233421465),(1575,7600599040355358597152),(1579,8154420235271450837128),(1580,138554572234864),(1589,1135035756072149085),(1597,126456051982451),(1598,837755299107913761),(1609,869296444452053111),(1611,12214788186),(1617,15704481912),(1618,128658296496230),(1630,138550679928951),(1634,927843781712404495),(1637,797195961876471822),(1640,126456320417850),(1647,138548129783824),(1656,16241868923),(1659,102264782938136),(1660,131953610121328),(1661,1035927980054863896),(1663,102266796204086),(1668,391856601444909081),(1673,810742502202146832),(1686,14362271834),(1688,131955757604976),(1708,4612194984014521950225),(1711,4612194978517702271008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577123 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbde384858d0e09 0xc360c1817d0c81 0xd44232820b03a5 0xc3445b83870a92) (w 0xfcc22082a105ee 0x74e11180d507ee 0xb5a186c29f01a9 0xc34320820b035e)) (q (w 0x118c06a84410542 0x13743b543278446 0x1db2197c71d084e 0xcbc2c688371096) (w 0x11bc1b58393095e 0x110427e84e909d6 0xcbe06a801b02b2 0x74e11181d3064e))) (q (q (w 0x4fc193c6530e3d 0x117447b80f30746 0x11c42368387082e 0x5f427482f70902) (w 0xc34320413f8fd2 0x2ec09f80d50542 0xf209fc1d30446 0x11b43f7803d89d2)) (q (w 0x6c3f4813f02b2 0x88c22081d301aa 0x2ec0dd8223034a 0x696152883a827f) (w 0x4fc16381d381aa 0x88e05b80ee827f 0x1654354430d96da 0xcf606a801b0d4a)))) (q (q (q (w 0x354163815f032d 0x4fc09380bb0376 0x1d142c8876c832f 0xd7e0ae80ee86a3) (w 0xdce09f81270935 0x12ba0e9c1d3032d 0xdcc13a81d302be 0x65e09f80d5032e)) (q (w 0x1aa42c682a50d55 0x6c34780d50036 0xd7c0d241d381aa 0x65c05e8159016e) (w 0x2ec0dd813f03a6 0x18020d2c0d50036 0x2dc0d282c702ba 0x4fc0e980d5032e))) (q (q (w 0x1aaa05dc0bb0376 0x35400d869d0b22 0x1aac2c686a8827f 0x11bc2168034832f) (w 0xf1a01ac0d51546 0x6c0cb41a58256 0x13ac2c3419781aa 0xd440c481e700e6)) (q (w 0x4fe05d813f09d2 0x6242758423064d 0x65e05d8197095e 0x13a43b6858d0ed5) (w 0x15241974197832e 0x23320d7c13f035e 0x2aa213ac0d502be 0x76c2e485070656))))) (q (q (q (q (w 0xe4c06a815f0c82 0x9d609f819704ea 0x57c16b82f7035d 0x4fc0cb839301aa) (w 0x1e3209fc27502fa 0xb4405d813f03d6 0x4fc107801b09d2 0x12fc537419781aa)) (q (w 0x65c0f041af969a 0x4fe05d813f03d6 0x3ca0cbc4dd02b1 0xa5435941e18a32) (w 0x3542bf82a5048e 0x83e09f80bb09d6 0x13a44298189179d 0x2ec107801b1082))) (q (q (w 0x15fc25e424781aa 0xb1e2bf8b0a84eb 0x18a415283430d61 0x4fc06a86f90dda) (w 0x15fc26042d1841e 0xadc159830714da 0x4fc05d82a50572 0xe1c0fa42f781aa)) (q (w 0x10a427182d10ffa 0x82c0be8247082e 0x35409f82b905ee 0x1afc16386b683eb) (w 0xf1a163c20f0176 0xf1a168c46f024e 0x694317432789fe 0xc9c13a83330bce)))) (q (q (q (w 0xb1c03982d10726 0xa94123820f0176 0x15f426580d50572 0x28220d2c13f03ea) (w 0x35400d82f10702 0x21b457181d284eb 0x49c06a801b0312 0x74c5ed86bc83a7)) (q (w 0xd1409381e710da 0x13a40be80bb0036 0x6942bb827500e6 0x7d417b80d5054a) (w 0x74e1078247027e 0x23ac1f6812708c1 0x15dc13a807303a6 0x5f4123820f034a))) (q (q (w 0x4fc15c82a505ee 0x110409fc1f501aa 0x3c60788878834b 0xae41028153052a) (w 0x3542bf81a5054a 0x14ca05dc13f0176 0x4fe0c1817d0302 0x2ea0d2c5d501a9)) (q (w 0x13bc05d41d389ce 0x2ec273844083eb 0x91e2ca8616841f 0x1c142ca844b0df9) (w 0x139c0d24275896e 0x186a163c20f0176 0xae406a4247848e 0x10fc03381e485a3)))))) (q (q (q (q (q (w 0x1d7c0f5820902ce 0x9ac13882d70e06 0x67406a858104aa 0x6d40dc833d0312) (w 0x16042bf8257052a 0xcf40fa88810312 0x354152820501e2 0x83c16382d102a6)) (q (w 0x10fa033c33d016e 0x19c093815f0cb2 0x139c12380d5067a 0xfe40cb40678176) (w 0x57400d803708da 0x197421e843f00da 0x110423c80d512d2 0x2ec13a8067027e))) (q (q (w 0x11040d2888108aa 0xde0e980bb09de 0x20f2033c20b1679 0xde05d803709ce) (w 0xdc5bb84ed1079 0x3c601b84108177 0x6da09fc22316c5 0x7e40d24167806e)) (q (w 0x35401b8b7703fe 0x19741998662832f 0x13b45a8887910aa 0xe840b382b909f2) (w 0x67606a803716ee 0xdc5bb84ed0349 0x1f442c1865e834b 0x146411f80350436)))) (q (q (q (w 0x64c27c83810a26 0xadc00d82d309da 0x12040be82a50572 0x35401b8b7709ee) (w 0x4fc1ad403582ce 0xb5c09382b902a6 0x69459e819d006a 0x2ddc27680d5032e)) (q (w 0x8740b74035806e 0xae42bf803501e6 0xcf201ac0bb01aa 0x81201ac03501e2) (w 0x2ddc152803509da 0x110201ac0d5006e 0xdc5bb803509da 0xf4a01bc551006b))) (q (q (w 0x3563e180bb806a 0x1f0c212868d06ed 0x3c63b080fb09ee 0x2a4c2e180c90ab5) (w 0x1f0c21287b90456 0x3c627c80f109ee 0x1f0a0a9c0c70511 0x97407884f702ee)) (q (w 0x1cfa078c03509e6 0x3ca0b3c7810ab2 0x1884348416f8b06 0x3b428488691062) (w 0x14b42b540ed8c4e 0xa2c310809502ef 0x2ec400b8bc28327 0x64c40f880d032f))))) (q (q (q (q (w 0xec409380ed01e6 0x1b2c05684d7019e 0x64e1fc819681db 0x1b8407680350795) (w 0x33c1d886cb08f2 0x62076c0ad09ae 0xd9c0c9417782ee 0x5dc1e183f9032f)) (q (w 0x135c06783b1024e 0x267423f4177815a 0x1b2c0cec4790476 0x33c26b81770762) (w 0x26720d2c035015a 0x18a40ce41b5806a 0x5dc1d881a5025a 0xd405680cf09ae))) (q (q (w 0x65e1e1819682ef 0x67630a85570c39 0x69638f85570e2d 0x3fa0dcc5570ec9) (w 0x13742a640ff806a 0x7d601a835c83a7 0x1412076c0ed0d59 0x4cc2e941f9806a)) (q (w 0x17cc0ac41ff826e 0x1d44a34205812a 0x83e01a85bc8417 0x1b9210dc5590e3d) (w 0xd41e7421d80e6 0x8fe28a80f28447 0x1492123c47b01e5 0x1f3c079425d8a12)))) (q (q (q (w 0xa5601a82ce84eb 0x6c2163c5090759 0xd43a941b1806a 0xb461d280f2859f) (w 0x3ca169c3a901e5 0xd42b742f18a1e 0x8ae11580f285ef 0x20aa165c0350595)) (q (w 0x241407943278a12 0xcbe4a480f28657 0x103219ec8d701e5 0x288407943438a12) (w 0xd4601a8a8c868b 0xd921adc9b301e5 0x14243cf435d806a 0xd9633f80f286bf))) (q (q (w 0x2a5a1b9c03515d5 0x2c3c07943778a12 0xe1e57780f28703 0x3ca1d1cb2f01e5) (w 0x289c07943a5925e 0xeb601a84a68753 0x1e3a1d8cc4d01e5 0xd432d43c7806a)) (q (w 0xf2e2848bd08793 0x10921e7c035081d 0xd400043d38a12 0x1c601a80708003) (w 0x3ca1f6c57301e5 0xd400e43f38d1a 0x27e04f80f2803b 0x3ca041c5090105))))))) (q (q (q (q (q (q (w 0x145c0794017802e 0x28e01a80a2881b 0x33c2207c8e301e5 0xd40ec44118a12) (w 0x104e01a84da83b3 0x179220ac0350a7d 0xd424a441b806a 0x14c07944238a12)) (q (w 0xfe284803e80a7 0x3ca1e2c3c501e5 0x14244b3410f821e 0x109e2848c42884b) (w 0x3ca0b1c16301e5 0x14242b8443d904a 0xa601480f2887f 0x192a198c0350661))) (q (q (w 0x8b40794441806a 0x53e01a814e845b 0x3ca12cc03504b1 0x26407944478b12) (w 0x11262f980f28133 0xa5e01a8509052d 0x96a08ec11d01e5 0x3ca01ac509006a)) (q (w 0x64c07941cd839a 0x5de0bb80f28327 0x3ca0cbc19701e5 0x8140794225844a) (w 0x81629880ba81e7 0x7de0fd81f70019 0x4fa0fdc0830175 0x11e42ed425b82ba)))) (q (q (q (w 0x7ee01f81fa8897 0x190a226c1310bb5 0x4a4311445d856a 0x4ac225869c88c3) (w 0x112e34a869f025e 0x1a42231c1390d39 0x11e409e84658572 0x188a23dc6950d3e)) (q (w 0x17fa225c47b0896 0x1192230c44b08c2 0x112c2ff84610266 0x112c15c85008897) (w 0x1184095862288c3 0x2ea225c44b0bb6 0x6d435544618cea 0x1f04225846088cb))) (q (q (w 0x1a745e185da88f7 0x4a4097812b0bfe 0x11f631186950d3e 0x10ee23e844b0875) (w 0x1a5434f858f0325 0x105c22586ab024e 0x124e3e081b488ff 0x4ac2ed847f08f5)) (q (w 0x10ec23e81290bfe 0x2b7c4f3443b8c46 0x10ec327813d0d22 0xb0209ec69f0d2a) (w 0x904143447d83aa 0x18404284a0850f 0x1a82042c03301ea 0x137449c847f93d6))))) (q (q (q (q (w 0xfe434b836b02b2 0x11b40b9846f0d4a 0x4e447e869d04fe 0x1a7c4f383370cda) (w 0x112c35581270d2a 0x140409e85db0876 0x4f42804337827a 0xc9422e80e8892b)) (q (w 0x10ec093839901d3 0x1a5424b813d092a 0x117619b834b0d3e 0x117413f80e9072d) (w 0x125409e843b024e 0xd2c34f8695092e 0x1fa423140e9866e 0x115c1cf4397824e))) (q (q (w 0x125c1cb834b0896 0x293c2ed869f0d2a 0x10ec34a869f01d2 0x1952074c337027a) (w 0x12540748463085e 0x10ec34a869f066e 0x11b2074c13d0bb6 0x1a740748127022a)) (q (w 0x4f42ed843b0272 0x2b1c58b847e822b 0x36c0ac82d703d6 0x1aac093811507f2) (w 0x14040c780e90896 0x4e434e827f0d4a 0x1a5421d813d0bb6 0x11ba08ac6970d3e)))) (q (q (q (w 0x1a7c34a8803024e 0x45421d80e90156 0xcdc3f380f4866f 0x49c34a869f1006) (w 0x45421d80e90156 0x3a609e85db08c6 0x1a7c34a824508f5 0x3a42ff844d0876)) (q (w 0x45409a869c822b 0x2eca08ac0e90bfe 0xabc230413d82aa 0x1a7c34a82450f82) (w 0x1a9434186aa866f 0xfbc16543978d1e 0xcdc1cb82b90d22 0x1f0432781150726))) (q (q (w 0xcde34f8695048a 0x1a6c21884930d55 0x554122833708de 0x2ea19bc69f0d2a) (w 0x102411943978cee 0x1aac1528691132e 0xeb434780bb0ab2 0x2ad40ac85ff16da)) (q (w 0x2b44137439f8d36 0xdf4569443b82ae 0x55c21d80f5085e 0x10be1e3866c86fb) (w 0xfbc2ed811509f2 0x1a7c1cf837d0d22 0x1f0a1cfc3370d2a 0xee21cfc39f09ea)))))) (q (q (q (q (q (w 0xee63e1836b09de 0x454217c4f7085d 0x11bc0ab869107de 0xcdc2ed818f0772) (w 0x1a5458a87c3073e 0xee63e0869b0d3e 0x45434883ef078d 0x58435243c78cda)) (q (w 0x55c237854906d6 0x1004279866d078e 0x176c34a869f05f2 0x58635086a9066e) (w 0x5641e3c5590825 0x1a7c2188b150d56 0x1142200c69b0d2a 0x4541fb8159031e))) (q (q (w 0x45422843f7866e 0xfdc0b088b702b2 0x1a5434f84010bfe 0x5861cf84ef0d42) (w 0x58403684f30cd9 0xcdc2ed839f0d2e 0x5a036c3b9072e 0x11b20b0c7c10106)) (q (w 0x31ec14b43b994a2 0xee41ff80f487ef 0x1a7c1cf81510aaa 0xcdc0c7439f8d2a) (w 0xe7c347811515c6 0xabc23244018d36 0x100434d846d103e 0xe7c0b080ba8803)))) (q (q (q (w 0x100421886ab0ab2 0x5c22241618d36 0x1b40c7846d0803 0x7ec19b8115073e) (w 0x454200416182c2 0x63c0b0815103f6 0x99a0c7c337073e 0x10bc0e64267822a)) (q (w 0x99c08a86950d3e 0x1b41f78697031e 0xcdc2ed81fb073e 0x5840a881570d22) (w 0x54408a80a280db 0x5840ab869103e6 0xcdc2ed806d0d4a 0x28e4b8815880db))) (q (q (w 0x1bba0abc6470175 0x3c00981618b5e 0x2d44434418f8012 0xcde3da80ba84cf) (w 0xefc071892d18ad 0xc5e18b8744873f 0x586004800f02c1 0x81e103805f0121)) (q (w 0x18921dfc4f1002d 0x5ea200c62f0b42 0x1ad41f184010252 0x6c225813f124e) (w 0x135c152801902fe 0x1ff4094860682f7 0x5fc20b817b09f6 0x1844094863282f7))))) (q (q (q (q (w 0x18a45518ad28803 0x10040bd80ef0252 0x249c0bf8429085a 0x14d414b417b824e) (w 0x100600d844b02ff 0x5ee0bd843101be 0x1392214c401019d 0x100c27d812d0802)) (q (w 0x83a0bdc42902f6 0xccc39f420f8ac2 0x141c1c98d128803 0x5f40c181eb03da) (w 0x1d6424584890302 0x13bc3aa439383de 0x1c4c35d80730f92 0x1d8429484f5074a))) (q (q (w 0x2ddc1c9848d090e 0x6040be8a7509ee 0x2ea1c9c03b0306 0xe921c9c39308ce) (w 0x121c3b0839306ba 0xd921c9c735091a 0xbf4246848706ba 0x201a201c7610e6a)) (q (w 0x15640a08763077e 0x100c05d8735007e 0x1a7c3b0852f077f 0x9443b043938726) (w 0x85c5bb8b750312 0x10f4279869f09de 0x5f453a803f0bde 0xe42128c1810306)))) (q (q (q (w 0x1d0c2418633028a 0x1d542ab87630aca 0xe9453a87610d3e 0x123421381830b9a) (w 0x5f40c0848704a2 0x94618c81458726 0x19aa201cb750a62 0x60c0c0817d036a)) (q (w 0x14a43b044298e6a 0x2dd2214c429085f 0x60c0be84e9029e 0xe9434f81450302) (w 0x10a624684870852 0x100a148c2910879 0xa440c1817d0302 0x13a43aa8b770d76))) (q (q (w 0xa4621484ed09ce 0x13ac5ba8477035d 0x6040be818309d2 0x2ddc27387550376) (w 0x13ac21a41af89da 0x123424381af06ca 0x30520d7c29105fa 0xbec0d786bb055e)) (q (w 0x6be148839305fa 0x15f420b866f0e69 0xe8435d848b091a 0x10bc05d41bb9806) (w 0xea0a2c1bb028a 0x1cd201dc25109de 0x1d641c987431652 0x5f40a2866b035e)))))))) (q (q (q (q (q (q (q (w 0xec3aa81810306 0x121c21783a48077 0x1a7a01dc03b091a 0x94401d81458832) (w 0xec00d81448077 0x16bc32b403b877e 0x5f63e58077028b 0x1d2436983851155)) (q (w 0x26f4000874f0e8e 0x13c45bb83b50766 0xdac1c187b106f6 0x13ac1b484f509f2) (w 0xec2cf801b05ce 0x192425585fa8303 0x2c40c0806500ee 0xf442cf801b013a))) (q (q (w 0x9dc2fa4181818e 0x7fc14a83e70ba6 0x6c22d80c70162 0x6be33286028307) (w 0x13ac27c8b770306 0x31c00d80b10302 0x60e00d81ae8303 0x17b402c820500a5)) (q (w 0x2ddc0c181ff07ce 0x178c1ab84f909ea 0xca202cc0b1018e 0x13e42758b7715ce) (w 0x27432485fb0266 0x31c1e8859f0036 0x904144418384d6 0x22ec44e808b035a)))) (q (q (q (w 0x6be23880de8117 0xd8c04541bb824e 0x1dc00d84f909d6 0x60c02c80c70092) (w 0x4443a240778302 0x26f43a686d30e92 0x10fc1d9801d08d6 0x22e2cf801b0686)) (q (w 0x743a683cf0e89 0x7409e8142803b 0x178c173808b00a6 0xec1ab8b770b3e) (w 0x13d427583630376 0xcd419c805109f2 0xf4400d809d0162 0x304402c8181018e))) (q (q (w 0xb9c1e8859f00ee 0x1ee405d401d813a 0x13d400e85e300b3 0x1240288116803b) (w 0x1460a684c68093 0xeac17a84f50629 0x741ea809d004e 0x9e5f280ba803b)) (q (w 0x13d42788bff137a 0x624227407785f2 0x29f400e80768117 0x13ac04e83ab076a) (w 0x49c02480ac80ef 0x2760a080ba8093 0x13c40a084f501a9 0x200a00ec01d00ee))))) (q (q (q (q (w 0x5740b984710766 0x2ea03bc03b05ce 0x6c06a41118202 0x6061638016829b) (w 0xfc05d801b0105 0x60e31d80ba8107 0xdca122c03b0489 0xec17f425198d6)) (q (w 0xa4601d87fc84d7 0x200a17ac03b0f39 0xec45b42fb8076 0x3601d800c85fb) (w 0x1522003c03b000d 0xec24b42ff8076 0xc1601d8304862b 0x2a8a194c03b12d1))) (q (q (w 0xec2d643358076 0xd0e01d864e8673 0x233a1b1c03b1145 0xec07a43658076) (w 0xda601d838a81eb 0xb0a07ec03b01f9 0xec13f42c38076 0xdce01d8ad284ff)) (q (w 0x11e20e5c03b0395 0xec3d843858076 0x61601d81848717 0xb52141c03b0505) (w 0xec00842d58076 0xe4e01d85548023 0x7320b9c03b02e5 0xec0c941cd8076)))) (q (q (q (w 0x65e01d81968327 0x19521d5c03b07e5 0xec0fb43b38076 0x21601d808483ef) (w 0xdf209ec03b0279 0xec1dc437d8076 0xd261a480ba8077 0xd22198c01b0661)) (q (w 0x13dc2204349905e 0x1baa0a3c1470036 0x7411043b58ac6 0xb6c248401d9326) (w 0xb7415f422185ba 0x88437142bf85be 0xafe2b382be8773 0x14e417082db0939))) (q (q (w 0xed437b43bf8de6 0x1b8c27a83be876b 0x259437942218442 0x8861108672877f) (w 0xed605d83b509e6 0x14e41e8c4f70de5 0xe02110c221076a 0x150434943b58bae)) (q (w 0x173c34943d58442 0x14ac38143f38442 0x14ac16243d587aa 0xfcc00d86c90e06) (w 0x13a437982210d26 0xae015810e858b 0x1c0c1f9c52d0175 0xaa201c6eb0ab2)))))) (q (q (q (q (q (w 0x88434982df05ba 0xae37587070ab2 0x1e1429583d10ce5 0x31c30281330176) (w 0x1b9c029802b0162 0x1b2438385590806 0x1bac11086930036 0x1e14339402b8e06)) (q (w 0xb6415784c30756 0x1a4c06380cb0192 0x32e058802b0442 0x1b9a16cc4f70ce5) (w 0xb7638180cb07e6 0xb7e11080530d25 0xf3637387b90799 0xf34123804505b9))) (q (q (w 0x2c416f80cb0892 0xcf2065c2210d26 0xab40c242dd8946 0x68401582dd0752) (w 0x32c19e822b04c6 0xb6c1df82210d26 0xb1437d870305c2 0xac15f86ae8057)) (q (w 0x1bcc1ea803f0dd6 0xb641dc84f50057 0x13bc1dd402b8056 0x8861d686d08197) (w 0xa2c3fa85590fed 0x2fda156c0fb01f2 0x2ddc66f80b107ce 0x69c0d68087067a)))) (q (q (q (w 0x58c1d1818d09e6 0xa9c15582ad000e 0x11415781070216 0x162156c01b007e) (w 0x634123833d1342 0x91e1d180070702 0xafe07d80f907d9 0x47405d83c910ed)) (q (w 0x120419e8087081a 0xa040d381ad16ee 0x91c1da8381031a 0xafc0b183a3000e) (w 0x41c08582a70556 0x41e15680fb055e 0x280a085c1330539 0x4c42ef411d82ee))) (q (q (w 0x181a0b1c1ff0c06 0x241c17e418d8f2a 0x1d3c12285f683ff 0x1c244fb81350262) (w 0xa062778be4848f 0xb3c0d8841f0b7d 0xab63e183188363 0xac0918bf9023d)) (q (w 0xafe29b8498823f 0x18e2162c4f11201 0xe3415282af023a 0x13cc5bb8c590e76) (w 0x476480803f058a 0x474162ccf90175 0x38a16cc40d059f 0xfe40a883f1035a))))) (q (q (q (q (w 0xe344b841ad814e 0xb761c68c0685b7 0x3d2000c0010e91 0x21404642df87fe) (w 0x2161c181cb011e 0x72e01d82df0725 0x72a16fc86b0175 0x10b423741cb82a2)) (q (w 0x47459042e186e6 0x33e41b9c0bb023b 0x29616980a48703 0x103a015c02b0125) (w 0x6c1c04093820e 0xe4e1bf80ba820f 0xa221b9c37f06e5 0x9a413187c50b66))) (q (q (w 0x41c67c852f0456 0xdcc24780bb0ef2 0xdce1fc8289823a 0xb7a014c02905bd) (w 0x7741c342df80a6 0xec413487c5094a 0x123c162824b0456 0xa241b983df023a)) (q (w 0xb7a0eec11d0726 0xa2144c357003a 0x4ec36d402985b2 0x47414442c58e92) (w 0x33e411588208513 0xa2408e83130176 0xc241c9428987be 0xa41ef811d0512)))) (q (q (q (w 0xe4a014c11d07be 0xb3a08ec11d05b2 0x6c431c81fd021e 0x41c0ee82c50e92) (w 0xa608e802907c6 0x4761ab80530701 0xe3425540298052 0x2040638b770c2e)) (q (w 0xa4058811d0702 0x29f2014c1070db6 0x14b41f440818302 0x47629d8256820f) (w 0x2ea000c3f90001 0x109c05d418187a6 0x19ac1418c488363 0x18404382090406))) (q (q (w 0x4ec2fb86e1005a 0x49c3a78aed0272 0x7f61fc88d883bb 0x1fdc0d1826b03ba) (w 0x187422381270e12 0x273c00841dd848e 0x4e409d85f70dc2 0xf6c1fc874f15da)) (q (w 0x49c0ee828385a6 0xa0a0eec2470c3a 0xa0e123861d024e 0x32f405d85670fc9) (w 0x2bb409d86e10036 0x1fdc00f83f90e9e 0x18743a081dd0506 0x7f430e41dd848e))))))) (q (q (q (q (q (q (w 0x1b820fec127048e 0x1874576813b06da 0x1d3c09c85f7026a 0xdb457641fd83fa) (w 0xa0c1b283b28507 0xa0e0fe81270e12 0x8ec09d813d0e9d 0x187417a82830dc2)) (q (w 0x8ee38481fd048e 0xc6c1f882c707b1 0xecc07a842b064a 0x18fc370874f04de) (w 0x17dc09581370272 0x91c30e82f50476 0x49c38481dd03fa 0x77601f82048273))) (q (q (w 0x185a0fec52d0a45 0x4ec09987490686 0x1b6c37e850d0b3a 0x454111861a840b) (w 0x9be09d86e08477 0xbb425484e90969 0x61c0f3428385c6 0x5e427a821d0506)) (q (w 0x5b427b8b770366 0x13bc0e7418782e2 0x3320c3c4f7030e 0x20a40e7c03907f2) (w 0x5c414c81e0843b 0x16c40ee816d05ce 0x14ac3824171830e 0x5c40ab85b103bb)))) (q (q (q (w 0xeea0abc18702da 0x4c0ab416d89e6 0x26e04d8a9302af 0x1c620b8c5290175) (w 0xb4121418789d2 0x83c08a4283818a 0x6c11d420f8036 0x4d40cd8cf68477)) (q (w 0x45209ac1350476 0x186405d419b82fe 0xa26077860e8477 0x11bc31f81d1002d) (w 0x5941b342cf85c2 0x7a20b2c2ef0786 0xe2419a82fd05a2 0x13e442282cf03a2))) (q (q (w 0x91c09484f709da 0x91409381350512 0xbf4148846c83d3 0x7a41708389071e) (w 0x33450341e9824e 0x7a400482e70026 0x88c2fa40cd8036 0x4c415182b9093e)) (q (w 0x4d4144801b022a 0x51a066c0cd124e 0x33609a80cd09e6 0x4d400d82b90691) (w 0x4d427784408263 0xa8c15c805d0036 0x872098c131026a 0x91400481478026))))) (q (q (q (q (w 0x18d2098c01b0262 0x2dc61e84ef1106 0xa2400d81150252 0x3345bb8131026a) (w 0x6c61e809c819b 0x33409a82890252 0x7fc23640cd8262 0x18f413880cc83d3)) (q (w 0x4c4094801b022a 0x5a066c1350512 0x15644c7412982fe 0x226c11182b9048e) (w 0x4d414480cd124e 0x4a2066c01b022a 0xe41fc846d06fa 0x74431c412987f2))) (q (q (w 0x13c427f41318c7e 0x17d42fb8377047a 0xe64098812b0be2 0x105c23888d9153e) (w 0x4a41fc846d02f6 0x49c00d8115019a 0x13ac293803c8253 0x3341fc846d0252)) (q (w 0x1dc465403d824e 0x4a61fc846d002e 0x334094803f0079 0x5fc0cb403d824e) (w 0x33401e812b87f2 0xf600d8115024e 0x4c609389cf0199 0x4d615882b50cd5)))) (q (q (q (w 0x5ee16b8c930175 0x5ea0cbc66f14d9 0x49c15c82b50fe2 0x257a0bdc2a3019a) (w 0xe840f041d1818a 0x29bc20e820f032e 0x4d45368b1d16d2 0xae4158801112c6)) (q (w 0x4c40bd82030546 0x2da2008c03d0036 0xcc2098c307025e 0x4d601e82b700ba) (w 0x4d4098cadf0261 0x4d6008803d019a 0x5ee05d801b1879 0x4c409782b70966))) (q (q (w 0xf400880cd026a 0x4d41508130826b 0x33601e8011019a 0xcc4008812f02f5) (w 0x4bc02e4131807a 0x4409882b30966 0x33414f80cd007a 0x454111819e8023)) (q (w 0xa8c15c87f10036 0x4601e80110fae 0xbe1fd80c5005d 0x2ea01ec2230229) (w 0xd3c043405d99a2 0x13bc0a0408f811e 0x69c0ea8006819b 0x21c2098c091025f)))))) (q (q (q (q (q (w 0x17c13580070616 0x22202fc00900c2 0x4d6093802d003e 0x49c09a84710f95) (w 0x4409381af0022 0x5ee00881ba826b 0x11cc07a8113005d 0x2ac02f402f8012)) (q (w 0xb414180e701c2 0x5ec062802f0f96 0xbe0088127026a 0x49c01784710159) (w 0xa1c0e8402f8022 0x83400380a904f6 0xb404880c5040e 0x2417a8061024e))) (q (q (w 0xbc1fc87cb015a 0x4c457c405f8022 0x22403c80910426 0x1f2c0568061024e) (w 0xc5c06680ba8227 0x44c08a852f0af6 0x2440f580e500be 0xb4044807916ee)) (q (w 0x2417a8061024e 0xfe400887cb015a 0x9140b1402f805e 0xbc06f805f89ae) (w 0x11b2017c0090022 0x1f2c06783f901ea 0x24008812702c6 0x135a03cc02f064a)))) (q (q (q (w 0xb406f8113848a 0xb6004801100f2 0x1e6004801100bd 0x11b407a808100fd) (w 0x2400280ab05f6 0xfe406280e1005e 0x1fe016812700f2 0x38403f80af08d9)) (q (w 0x1e406283f90486 0x1e60168005024e 0x23c141812f01cd 0x2ac00f81a304d6) (w 0x37c01680c501c2 0x443e58009015a 0x89a00fc079024e 0xc44047831703d6))) (q (q (w 0xb41b581270046 0xda410282f501ca 0x1f2c06f801f07ea 0x44017800900f2) (w 0x3943f882f28047 0x7c1fa8369040a 0x2403c87cb01be 0x16ea03fc011005e)) (q (w 0x11d425c8b570666 0x5e401084b50952 0x133423e82c1011e 0x13bc08b85b50152) (w 0x2b401681270206 0xe2c13c834f0642 0x1f2c1fa8369040a 0xc5c06680030272))))) (q (q (q (q (w 0xc541a6857d00fe 0xbd40118005005e 0x37c0628009003e 0xf2010c01100f2) (w 0x314066819104ca 0x1e400880df01ca 0xb61ba85d88047 0xc441f082f10045)) (q (w 0x45c06d89a5062e 0x97415e80070206 0x8428d8249145a 0x2b40028003024e) (w 0x39418a83e3018a 0xda410282f5069e 0x1f2c06f801f07ea 0x44017800900f2))) (q (q (w 0xc5c206803c800f 0xda410280e505e6 0x7c1fa80090f96 0x1e400380df005e) (w 0x10944ee40218022 0x15641798021062e 0x1c1578139075e 0x31405680050006)) (q (w 0xfd41b4820501ca 0x1e43e580df003e 0xe008802f0012 0x11f2002c26f0e9d) (w 0x3d2003c0510152 0xec236801706be 0x860078244803f 0x454133812d0c49)))) (q (q (q (w 0x8e0bb80ed0c42 0x8a017c0110042 0x162c05a40238022 0x441e1833505fa) (w 0xe201dc3890006 0x4401d818d07f2 0xc0a382448077 0x8e01780230076)) (q (w 0x3041f881ad1589 0xbe1fc8003024e 0x5600a81370c91 0xfe4093817f03c5) (w 0xee008802302c6 0x31c3e988d90731 0x3c13f803b022a 0x33c1fc802f002a))) (q (q (w 0x44093802302c6 0xff416340238006 0xee17c834b069e 0xdac28184ef0b69) (w 0xc4c1808279075e 0x44011831b0006 0xaf415d800c80a3 0xec05082c680f3)) (q (w 0x1fe11180e48077 0x2d5426840818022 0x13bc2da8333099a 0xc5c0088005075e) (w 0x44072820505e6 0xc5c1798000811f 0x4406f80e50006 0x44ac80788003))))))))) (q (q (q (q (q (q (q (q (w 0x5140478223022a 0x49c1f0803b05a6 0xda407280ad0006 0x37c17a83f50f96) (w 0x31c01e40018022 0x14413c85470002 0x4401180df01ca 0xee16883d68003)) (q (w 0x37c511807f0229 0x44011818f0002 0xd74072400180a2 0x3a406384468047) (w 0xc5c05d85390a62 0xdec1c582f5003a 0x4406f87cb031e 0x3c0e540518002))) (q (q (w 0x58c067802f002a 0x4400080510706 0xa4c3e540018006 0x146008812702c6) (w 0x39203fc0010c55 0x4403f8317079e 0x441e78316811f 0x4404783f901ca)) (q (w 0x37c0c68112811f 0x40088051011e 0x23e2d586de80a3 0x37c057c18d00bd) (w 0xbda062c011016b 0x28462340c78a3a 0x29c3ed83db04d6 0x20408a40a18182)))) (q (q (q (w 0xd4c07240819476 0x1427a8017019b 0x4c00880f5060a 0xfec30540db80a2) (w 0x2ddc04c803c81c3 0xccc1aa84cb16aa 0x2c11685b5067e 0x3941ae8279075e)) (q (w 0xfe44948547075e 0x36c03080a1022e 0x4409380e104d6 0x1f6c06080130002) (w 0xfc201ec0a700a2 0xfe40d68685063e 0x44093803d0f96 0x30430f80c10006))) (q (q (w 0x44011403d8022 0x4403f83af002e 0xeba011c051003a 0x394008807f06ba) (w 0xea030c07f0022 0x8045bb403b8782 0x132c0eb809996aa 0x38c01d826b06aa)) (q (w 0x3419982490482 0xcc0ea85b500f2 0x22404684ef0062 0x49c08b80490096) (w 0x151c1e183670002 0x14400e8279075e 0xc01e814500ae 0x4403f87cb015a))))) (q (q (q (q (w 0x16d2019c0610046 0x1945bb84ef0f92 0x24404481eb03ee 0x151c000812701a6) (w 0xf40a2805700a2 0xcc05487cb0006 0xee008807f015a 0xc404881a701cd)) (q (w 0x76c021808c80c3 0x18403c800d08fa 0xec1ef830904d6 0xf0c1b38001024e) (w 0xf40a2805700a2 0x2a401187cb0006 0x1fc05680330156 0x206400240238022))) (q (q (w 0x63c0568417060a 0x13545e585b48067 0xd5411c80070996 0x2b402b85470066) (w 0x332c2da40078f96 0x1c00b84ef0472 0x1d4025827916ee 0x4032817d009e)) (q (w 0x9ac1d7854700a2 0x3940c783f507f6 0x2b4001803d028a 0x4401183f90f96) (w 0x132c04c84de8067 0x1242da83550666 0x15c1d7801709de 0x4413c87cb015a)))) (q (q (q (w 0x10e26580c68077 0x2b402b804906a9 0x1c5bb40498f96 0x12419c810d0102) (w 0x1e4002803b0086 0x35c06c80dd03aa 0x22404682790062 0x39402b803309ea)) (q (w 0xebc0c7814504d6 0xfec05687cb0a8e 0xf401183f907ea 0x40018011024e) (w 0x600880b500a2 0x49c0bb83410fe1 0x3141fc80010022 0x44000803f005a))) (q (q (w 0x3e405380a48003 0x4001814504ea 0x440c780ad01be 0x13bc0a78316800f) (w 0xebc15780050ab2 0x1c07d832f022a 0x8e0008011015a 0x223c16a8309062d)) (q (w 0x7ac0d582f504d6 0x63c093809106aa 0x82c5bb8093022a 0xc427080ab00ca) (w 0x5c15582a7001a 0x2c001805502fa 0x2b4003805701f6 0x443e580df0002)))))) (q (q (q (q (q (w 0xcc1b5851e8067 0x8c2da83af09be 0xabc155827900ca 0x2c001805502fa) (w 0x1f2c003805701f6 0xce00880ad0002 0xcc1b4820d0121 0xa9c055800d0062)) (q (w 0x5f400b84e10556 0x37c001812700aa 0x407d800b031e 0x1f2c056800700ae) (w 0x2f2413c400b8022 0x69c16180ab0716 0xc4023808903d6 0x7140268b77001a))) (q (q (w 0xa9c0c781b3037e 0x1c07d87cb00ae 0x400880df015a 0x2ac1614033824e) (w 0x21c08481a70716 0x32018c0310112 0x2c02780310556 0x15c01182a70066)) (q (w 0x4093800701f6 0x63c3e580ad01be 0xabc00280cd0022 0x600880ad0002) (w 0x49c3ed833508e1 0x1e1fc83c306ce 0xd9c003813d0b81 0xfe400180110786)))) (q (q (q (w 0xbc23840078002 0xfe400380cf002a 0x40018011024e 0xe0008011015e) (w 0x3c00080d100bd 0xa003c0110006 0x66a005c0010042 0x4400581770c42)) (q (w 0xfe400f84708017 0x1c03d800b019e 0x49c001800f0002 0x117c2da40018022) (w 0x6c26280bb08aa 0xe9a001c5a50002 0x1e0a080bb0036 0x1ce400182a504a1))) (q (q (w 0x3649086be8017 0x1ca400583e50ee5 0xc39c800d000e 0x6c35180070e52) (w 0x1e22f80ba8007 0x1d3a005c1bd16ed 0x1e140db400d836a 0x5622f87828023)) (q (w 0xf1c36b401f8176 0x1cca010c6d10dc2 0xc3a3400d801a 0xbe14080ba8047) (w 0x1c32018c0b100e1 0x7d400c40338436 0x5c411787788077 0xa5a01ec4e9007e))))) (q (q (q (q (w 0xf4021c0010796 0xf41938296807b 0x11e5ed84d0807b 0x1c64274873b0d82) (w 0x266c1ef404989d2 0x297442c80b107c6 0x13bc3da404b8666 0x8bc024404d8176)) (q (w 0x2f6c29e404989ea 0x1b3414d86ad0da2 0x12627a80490de2 0x124000881d0099) (w 0x1c141a1808e809f 0x64296881510ee 0x4dc09d81770002 0xf402785670176))) (q (q (w 0x34b4026403d8092 0xf60248001007a 0x180a026c001006d 0xfcc36f404f820e) (w 0x400c803d0de2 0xf4c14b403d8092 0xd02028c03d0093 0xf402e405582a2)) (q (w 0xcd447488f280af 0x10c41c2824502aa 0x1861e7873680bf 0xf402b80f70e7e) (w 0xfac27886b280e3 0x101c175859b0f6a 0x1aca03ac0710d6e 0xa5203cc5e30f46)))) (q (q (q (w 0x17740f98079065a 0x46c25686b1048a 0x2dda03cc03d042a 0x178c27986b306c2) (w 0xf8c02a88f480ff 0x1fc34780bd0466 0x1d435c8079012a 0x102420582eb0b36)) (q (w 0x1fc43da85850d6e 0xf4038821509b2 0x1cec03181b680ab 0x1ed402a856705d6) (w 0x3314090405580e2 0x1ed42f184f316ee 0x18c19682ca80c7 0x1cfa02bc05700aa))) (q (q (w 0x13b42758b77189e 0x2ddc279864c80c7 0x7bc1664071989e 0x1e627c8b7700eb) (w 0x18c3bc873f00e2 0x18e02b803d01aa 0x14ac2a78bdb0e6d 0x1c62768b770176)) (q (w 0x1d1430983850bd9 0xf4275807080ff 0x20603981b680e3 0x21e09080bb0a9e) (w 0x17c13b81d90c69 0x17b4025874500fe 0x1bd439b8333133e 0x14ac1bf854f0736))))))) (q (q (q (q (q (q (w 0x21c05d8481068a 0x15c0318071007a 0xf402c805100aa 0x2ec03c837e8097) (w 0x15c0318071007a 0xf3c3b6404b8096 0x12e01e80630096 0x4843da80811561)) (q (w 0x12c3d380550096 0xc601888588097 0x3dc02585690fe2 0x1fc406a86c50e7e) (w 0x15601e804b0ad2 0x15a402bc7f100b9 0x17407b806080bb 0x1cda02ec5690fe2))) (q (q (w 0x15c05d852b0062 0x15402e85690fe2 0xf406a803d0096 0xc602585690fe2) (w 0xc435687bd0441 0x402c4031807a 0xc4016804b807a 0x18041c286c6805b)) (q (w 0xc202ac6b10bba 0x159c376404b8096 0x33dc2b4834300aa 0xb402587f112f6) (w 0x4cc09b805102ee 0x1ee42cc402d8062 0xc4000802d007a 0xc624286b2805b)))) (q (q (q (w 0x5ba01ec4f30f75 0xd1c05d404b8192 0x156277800680a3 0x267c2fa815f03d1) (w 0x33e464b83330e0a 0x97c1d3852f1016 0x13bc00d801700aa 0x117c00d80370106)) (q (w 0x11c347405789de 0x15c023c69b0d2e 0x144416440578036 0xdbc27787730666) (w 0x14bc4058c9719f2 0x15c00d819504be 0x11e00d804700aa 0x11a001c00308b1))) (q (q (w 0x401d404789ea 0x11e02680468077 0x11a001c5650005 0x11e277801b0f6a) (w 0x6c3e180030175 0x407f4003808e 0x15e279800280ab 0x2b8a02ec0470305)) (q (w 0x2ddc278869b15b6 0x6c02e800300ae 0x46443681e680bf 0x18e108821480c3) (w 0x159c146828f00c2 0x13c4118870c80c3 0x2ddc02f80610ace 0x6c023800300ae))))) (q (q (q (q (w 0x17e00d805f19fe 0x11c02f801b00a9 0x15c0318b7680c3 0x400c80bd008e) (w 0xa3402f801b022a 0x1cc3d5405780c2 0x400c80bd024a 0x2ddc02b801b022a)) (q (w 0xc02f806109e6 0x15e25d8ab08007 0x11c001801b00a1 0x95411a802a80bf) (w 0x1040c4806f04ae 0x6c02380508057 0x17c279845e8083 0x16e02d83de80a3))) (q (q (w 0xc466283230602 0x2f404a84f10d66 0x2ddc36086b90162 0xc00d868f00a2) (w 0x13c43c286b28063 0xc0288b770062 0x1fc2018c05f08be 0x1ae40188c7d0572)) (q (w 0x117c273805f0006 0xc3c1cf400380be 0x2a6c03b83dd1506 0x72c0b9812b07f2) (w 0x4fc12d80950652 0x1ac400180b1017a 0x5a018c01b0d1e 0x2541fc846d0822)))) (q (q (q (w 0x2f409f825b0062 0xc600d868f0006 0x5a42e2811f0d6d 0x13cc5bb81890932) (w 0xd1c32284b7007e 0x1b14256801b0d1e 0x1b0402080310d7a 0xf434b4031808e)) (q (w 0xc400d805d0d36 0x96c094403d89e2 0x6c67f8c3f0332 0xae40a1403f8006) (w 0x15842b3803f0fe2 0xc62738031007a 0xf6023801b00aa 0x17ac67b832900ad))) (q (q (w 0x13642798b770312 0x8543f8811b0572 0x6405e8003008e 0x6c01881150002) (w 0x4c3234003807a 0xf40018009001e 0x11c00d87c3066e 0xc60e38b768007)) (q (w 0x2dda01ec1c516ed 0x77c4d5403f9526 0x11e04d8b768083 0x2dda028c0f116ed) (w 0x25c5bb40558756 0x1760b68b7680af 0x17e004800f02ad 0xafa00cc0010031)))))) (q (q (q (q (q (w 0x1ba2030c5a90b4e 0x5c17f406383ea 0x1c60da86d080df 0x1b82027c371009d) (w 0x6840c2407180e2 0xb9402f84c880ef 0xc016405f85d2 0xb603e86568007)) (q (w 0xa03cc28b0005 0xaa4001407d853e 0x2060e0800280ff 0xa041c1c90005) (w 0xa8c00140318062 0x2261578002810f 0xa046c22b0005 0xf4001400b8016))) (q (q (w 0x2461528002807b 0xa04ac2990005 0xcf400140978656 0x26e15080028133) (w 0xa050c3a50005 0x103c00140418082 0x29e07e8002814b 0xa054c0790165)) (q (w 0xf14001405380a6 0x2be08780028157 0xa059c4c30005 0x14400140b58892) (w 0x15602a800280a3 0xa02bc0570005 0xa400140938126 0xa603c802a8007)))) (q (q (q (w 0xae3b98a490f01 0x35203cc0450175 0xf4c03c40c1884e 0xb601685c2818b) (w 0x504652844301e5 0x35433b8ca3181a 0x12042a183f70f86 0xd4439940c78062)) (q (w 0xc4063870f0e8e 0x52063c5430f86 0x3540db86770722 0x244056805180a2) (w 0x1dca056c0c70112 0xae015871d0802 0x1f0c05d81b717c9 0x6dc03c40ad815a))) (q (q (w 0x312063c3d3015a 0x15451640c5836e 0x12c01680570126 0x2841ab835b007e) (w 0x31c029808d016a 0xb605681b70902 0x25c4035894d0a41 0x94a025c1a5063a)) (q (w 0x19dc02bc159042e 0x4046518149002a 0x56018802d01aa 0x8fa016c2cd0d21) (w 0x1ae04a8031945a 0x30200ac01500a1 0x2240134051836e 0x543e1800702ee))))) (q (q (q (q (w 0x1b7a00ac051036e 0x11c02c4027809e 0x25403f8363004a 0x2c0db8015008a) (w 0x31400a400b807a 0x2341ad806a804b 0x6dc2408015004a 0x604052400b8016)) (q (w 0x540db80450016 0x9a45ec8152807b 0x5ac0ba801b04c2 0x27c02a8059007e) (w 0x1204012808d0126 0x54005803d008a 0xd6c018400b836e 0x540058025011a))) (q (q (w 0x1a72005c1b70902 0x2a453440159abe 0x9605d81591022 0x1c72005c4d10015) (w 0x1a6a018cb7d170e 0x1e14005403d886e 0x188c0368014807f 0x1aac352869b1392)) (q (w 0x12200ac6a30d2e 0xd43bc404789de 0x6c19380ba806b 0x1d40fd8047084e) (w 0xd602380350016 0x139c01a404789d2 0x10c02383d30362 0x2d3c43d8608806b)))) (q (q (q (w 0x13bc573833a8087 0x37c1f780350006 0x2b9c16e40478016 0x37c1f7833b0093) (w 0x2c023815909de 0xa74366404789ce 0x1ec573804f8d22 0x2c1f780470002)) (q (w 0x144273800280a3 0x13c3014051806a 0x139c1f78049009f 0x2c02881590166) (w 0x2c407580ae8093 0x14c00587850242 0x14c0058073006a 0x1240598051806a))) (q (q (w 0x1b5c29c80708093 0x13c00540558d22 0xc3448686aa809f 0x16600580730246) (w 0x2d3c421830d04a9 0x2c02480590d2e 0x23442778047009e 0x220c5ca4047809e)) (q (w 0x2db45ff83ef004e 0x11c0008019022a 0x144013c00b09de 0x1242778020808f) (w 0x185a010c0470032 0x14c03981331496 0xd404981b30016 0x139c02381770042)))))))) (q (q (q (q (q (q (w 0x13a010c035004e 0x9b40c3402781be 0x2db401f86090d2e 0x37c0058021013a) (w 0x2b2c1394047804e 0x2c126882f0d52 0xc1ac80350006 0x12627480350016)) (q (w 0x16629d8adb0245 0x11c024815916da 0x11e01380df0016 0x272024c1a50175) (w 0x1ae02387c30042 0x2ea03ac19d0175 0x2db401f407f863a 0x2540218696812b))) (q (q (w 0x11c0358b6d17fe 0x9e01380df0016 0x442021c30d007d 0x2a023c0270042) (w 0x1b401e406b8216 0x202c005807300d6 0x9c03d804f008e 0xfc6068574804f)) (q (w 0x9c5b68021009e 0x9c0ac8b6d00b2 0x105437040278016 0x1d2023c53b0db2) (w 0x14ec05980470266 0x840138019022a 0x9c0008050804f 0x2bc2f48040808f)))) (q (q (q (w 0x10601a808d0016 0x180c36780b90975 0x3ac01a80530016 0x8401380470082) (w 0x18540fe860c8083 0x14400c8133011e 0x860208021004e 0x82013c6610dbd)) (q (w 0xef42f5404189e2 0x11e35286170ef2 0x1a4436b83950dbd 0x5641f78ae70c06) (w 0x16627a8020809f 0x14c348814f0dad 0x1ae01a802106ae 0x180c36980270dad))) (q (q (w 0x841ab805307de 0xfbc0058ae7006a 0xd4010835700a6 0xc02c87c30222) (w 0x104010835700a6 0x9e01084eb006a 0x2c02c804f008d 0xd5c029802702b2)) (q (w 0x82013c0350042 0x2cc013c02709d6 0x1045fb806a8083 0x22c5ca404180b2) (w 0x45400c800b00b2 0xd5c029802707de 0x8602080350042 0xfc01940278122))))) (q (q (q (q (w 0xfe05d80b7004e 0x108410c841d10cd 0x6c01f8843046e 0x139c00184ef004e) (w 0x8ea01fc0350042 0x9c00d803f19f6 0x188a01fc02109de 0x1a7434d87ff010e)) (q (w 0x2c00d803f15b6 0x1e14019403f8042 0x2c05b80418176 0x342400540478f86) (w 0x1665f98608809f 0x2ec11d804f0065 0x8400d8bff02b2 0x1ae56d81a8809f))) (q (q (w 0x13bc01f8027009d 0x118400d8046807f 0x8400d80ef0f86 0xfe01f84ef004e) (w 0x564005801103e1 0x8400d803f16da 0x564005805909de 0x1ac010801b007e)) (q (w 0x6c005803f02b2 0x357c30640118042 0x11e0dc876c807f 0xa7430e803f0c1d) (w 0x2c01a84e90006 0x6c00580730146 0x12201fc021004e 0x6c01f80499016)))) (q (q (q (w 0xfe00880270042 0x124010801b0085 0x44013801b007e 0x9c00d80150042) (w 0x5601084e90022 0xde40a486510339 0x8400d87c30176 0x1f0c008802700fe)) (q (w 0x46010801b002a 0x13c422f401589ea 0x1f0c05d80210022 0x46010801b002a) (w 0x563a08d590bcd 0xb5a013c8090c25 0x8201fc2091002 0xfc053404380fa))) (q (q (w 0x9c04d81890086 0x14ec093800b124e 0x45b681150032 0x84277801b0022) (w 0xfe2a680ba804f 0x9e0108087004d 0x45400c853b000d 0x8400880270036)) (q (w 0x4616d800a800f 0xd400580290ba1 0xcc05d4021817a 0xa62298440804f) (w 0xc0409180b100b5 0x298436684690646 0x106a021c00b09e2 0x5641f28a5f080a)))))) (q (q (q (q (q (w 0x1b7c36880bb0086 0x13bc3e186910da6 0x7bc2db80308087 0x13bc00584f10063) (w 0x2b2c0fc40498086 0x1aa425684f103de 0x10c024869d0d42 0x25c2021c4ef0016)) (q (w 0x1a943b381590042 0x10c3e180350006 0x86273805109de 0x1060ac80bd0081) (w 0x4600580310021 0x1b341c284e70385 0x1b5c0c4800700aa 0x2c348802109de))) (q (q (w 0x72c0348c208087 0x1c00583850bbe 0x1f0c368804300e2 0xa021c02109de) (w 0xfe400b81cd0062 0x1c01a84ef0016 0x56427380108063 0x10c01084ef0062)) (q (w 0x1b456d84368023 0x8400580110d36 0x5da008c05109e2 0x8600880350112) (w 0x1c2018c4e70589 0x4400c81150a76 0x114c2bc40438042 0x6401080050a76)))) (q (q (q (w 0x44021813b022a 0x2aa002c0110062 0x1c01a80bf0186 0x98c11280768043) (w 0x20c04080210132 0x1c01a808d0126 0x12b4030814a8043 0x1b5c36f84390312)) (q (w 0x34401a800b0db6 0xfa018c019000e 0x22427780190a76 0x5dc01fc021022a) (w 0x3162021c011006a 0xc0c05d81670b8e 0x10c01380190a76 0x22400580190a76))) (q (q (w 0x454002800704fe 0x4401a81770042 0x7bc03281e4804f 0x22466f8c59010a) (w 0x2c0c4800704fe 0x4dc013803f0176 0x41425b84ef0062 0x115400c81150a76)) (q (w 0x49c010800504fe 0x1c01a801102ee 0x461278122800b 0x86002882d0509) (w 0x33e412684f51015 0x2c01084330aea 0x13d45654021800a 0x1aa4352867704b2))))) (q (q (q (q (w 0x2c01086910d3a 0x522010c4e9000a 0x9e651814100ae 0x843e18005003d) (w 0x7c01380ba803f 0xe5c01087c3000a 0x14401087c3000a 0x16d42b183ae803f)) (q (w 0x14ec05d801f000a 0x8600f8019022a 0x7c00c852d01c9 0x1401080450176) (w 0x19dc10f8158803f 0x2c1c280890202 0x2f9400f8005000e 0x2de43684021800a))) (q (q (w 0xe1400585df0c4e 0x9e00f8089000e 0x2ec018c45b0021 0xfe400e84e914ae) (w 0x1c1c280210016 0x15d201fc027003e 0x9c010803f0f82 0x9c47d803c804f)) (q (w 0x22400383850016 0x9e01082ad003e 0xd40ad81930049 0x7c00380270042) (w 0xf6010829a804b 0x32f201fc0210631 0x7bc01f83a71156 0x1bc239800306d6)))) (q (q (q (w 0x9c002800b02b6 0xfe400e8017007a 0x5e01a801f000e 0x30f4036827f0061) (w 0x325c65e880b1392 0x5c52b803f074e 0x1c00583f9003a 0xf4013801f000a)) (q (w 0x5c3e0803e802f 0x7b4008802c802f 0xf405d827d00d2 0x2c00b8021004a) (w 0x22429d802e8023 0x4400c811502ee 0x62408e4017806a 0x2c0a48047042e))) (q (q (w 0xd40bb8089000a 0x4400c8115017a 0x45429d80bb002e 0x144008c0110032) (w 0x440028078802f 0x34c4296802a803b 0x22404981b3003a 0x5c000801902ee)) (w 0x141ab804509d2 0x1601a801100a6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1761313),(1,131955824672880),(2,15503737024),(3,1589400),(5,1589294),(6,138553498452064),(10,76167639806980454162759727),(11,13020692512),(12,704545),(13,1581239),(14,13020692598),(17,128657894416490),(20,1135033564968435808),(25,138552290533454),(26,1589363),(27,14362787962),(28,14497276099),(29,8187732001),(32,623986464932059319585399496736),(37,623992509561157407029487919136),(38,12214812705),(46,13087236142),(47,15839617219),(49,117660831399991),(51,1085491218207809689),(62,1581237),(67,1581213),(72,2072769),(75,124258908299378),(77,1581229),(83,98967590600860),(93,999542),(101,15503745147),(106,15436529786),(138,12214255649),(148,8302003213202793635954),(166,15436619898),(172,14362787926),(176,1008913531800797217),(178,123709488128120),(197,9298194941127722131495),(202,123158255296608),(218,8389574747),(231,68010010331576579214426246),(233,76170812691986132691968014),(238,13087203431),(250,8187994167),(276,76171182126842490523713550),(300,302093943761077183414962348064),(319,1085491218274820249),(462,4464621031976145002543),(475,544988887132012576),(477,15705071739),(501,508960090381475872),(521,8188125271),(529,8188223575),(559,15705055355),(560,138550679879734),(616,1892398),(686,1080987069696835665),(732,1080944184179867760),(988,15436791927),(992,14362787959),(993,15436529783),(1029,113261912449102),(1074,138553498763357),(1135,508932598966394894),(1323,113259361722383),(1391,106114214731921),(1522,16913350779),(1580,138554572234864),(1611,12214788186),(1630,138550679928951),(1647,138548129783824),(1711,4612194978517702271008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577123 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x5c00087b90039 0x160488001800a 0x564002804b0175 0x46000801b0f82) (w 0x2b7c04d807d014d 0xca00bc0070002 0x1400680bb07d6 0x2194000801b0f86)) (q (w 0xd40018087000a 0x1184020800109de 0x13bc3e1800b000a 0x2ea006c0010036) (w 0x6c3e1836f03a6 0xcc01d401d8002 0x1d9c62c8412803f 0x8400e80288043))) (q (q (w 0x64002800b00e6 0x45400f80010036 0x6c2778005001a 0x21c00b400d8002) (w 0x62c46f40178002 0x400d800b19be 0x36273800c803b 0x157411481b50029)) (q (w 0x202c6af8c96802b 0xc00a8195197a 0x1400d80350022 0x295c000800d0046) (w 0x352001c0170016 0x400d800309d2 0xe002800d17ca 0x4001801b0099)))) (q (q (q (w 0xe002800d17ca 0xf8c1db400d89ea 0x3164034801c8023 0x5c002800b19be) (w 0x5340004005801a 0xa002c00d000a 0x3162001c00509d6 0x1a422f84ef003a)) (q (w 0x400b809119be 0x26c05340058016 0xc03e827f00ce 0xdc00280070002) (w 0x57400d80350252 0x600080070006 0x24000400385d2 0x1e1738000800b))) (q (q (w 0x2004c2e30001 0x4c000400b801e 0x3e0658000801b 0x1ba401c80110e09) (w 0x41b781f50032 0x1b2c12c87048023 0x4434a801b02c2 0x16e437286ef06de)) (q (w 0x2c0068001001e 0x73c1f04011800a 0x1c0008005001a 0x3c12580630012) (w 0x14a40b240098002 0x108c00086e90176 0x440048695012e 0x1c0018001001e))))) (q (q (w 0x774000400389a2 0xe7404886ca800f 0x17c38484cb0e0a 0x1bd42dc83bb0ab2) (w 0x2c00086ed0006 0x1c05d8005001a 0x1600080030dea 0x1c002805d0175)) (q (w 0xe00080030dea 0x400184e70775 0x1bd400380ba800b 0x4002800309d2) (w 0x41dd84f10007 0x1c27a86f4800b 0x400180050176 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h15 h31 h79 h94 h95 h109 h119 h123 h124 h128 h136
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2577123 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1218,(R Z2273 u124 124),Z3924⟩,⟨(R Z352 u79 79),Z1428,(R u34 (R u18 Z2551 18) 34),Z4027⟩,⟨(R (R Z668 u79 79) u109 109),Z1746,(R (R Z2881 u55 55) u184 184),Z4098⟩,⟨(R u82 Z912 82),Z2045,(R u63 Z3233 63),(R Z4167 u124 124)⟩⟩,⟨⟨(R u65 Z126 65),Z1262,Z2339,Z3943⟩,⟨(R u65 Z450 65),(R u94 Z1528 94),(R u119 Z2632 119),Z4044⟩,⟨(R (R (R u15 Z748 15) u31 31) u143 143),(R u98 Z1836 98),Z2997,(R Z4114 u109 109)⟩,⟨(R u82 Z998 82),Z2064,Z3317,(R u82 Z998 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u94 (R u82 Z1325 82) 94),(R u63 Z2385 63),Z3982⟩,⟨Z542,(R u94 Z1548 94),(R u119 Z2727 119),Z4061⟩,⟨Z791,Z1905,Z3075,(R Z4132 u109 109)⟩,⟨Z1058,Z2166,Z3756,Z1058⟩⟩,⟨⟨Z288,(R (R Z1389 u95 95) u123 123),(R Z2460 u176 176),Z4010⟩,⟨Z613,(R u34 (R u1 Z1669 1) 34),Z2802,Z4078⟩,⟨(R Z824 u79 79),(R (R Z1984 u55 55) u167 167),(R u63 Z3137 63),(R Z4150 u124 124)⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R Z2222 u111 111) u123 123),Z3905,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1225,Z2295,Z3928⟩,⟨Z401,(R Z1446 u124 124),(R u98 (R u82 Z2583 82) 98),Z4031⟩,⟨(R u94 Z703 94),Z1780,Z2912,Z4102⟩,⟨Z935,Z2052,(R u63 Z3242 63),Z935⟩⟩,⟨⟨(R u65 Z130 65),Z1273,Z2367,Z3948⟩,⟨Z497,(R u94 Z1533 94),(R Z2644 u123 123),(R Z4048 u124 124)⟩,⟨(R u15 Z778 15),(R u98 Z1840 98),(R u63 Z3019 63),Z4119⟩,⟨(R u82 Z1008 82),Z2106,Z3469,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u94 (R u82 Z1332 82) 94),(R u63 Z2394 63),Z3988⟩,⟨Z554,(R (R (R Z1628 u30 30) u31 31) u160 160),(R Z2751 u125 125),Z4065⟩,⟨Z796,(R u98 Z1936 98),Z3087,Z4137⟩,⟨Z1069,(R Z2193 u171 171),Z3816,Z1069⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z1393 u95 95) u123 123),Z2479,(R Z4014 u124 124)⟩,⟨Z617,(R u98 (R u65 Z1695 65) 98),(R u127 (R u119 Z2837 119) 127),Z4082⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2006 u111 111),Z3177,Z4155⟩,⟨(R Z1176 u95 95),Z2233,Z3909,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1229,(R Z2299 u173 173),Z3933⟩,⟨Z405,(R (R (R Z1469 u30 30) u31 31) u157 157),Z2596,Z4035⟩,⟨(R u94 Z714 94),Z1792,Z2958,Z4106⟩,⟨Z953,Z2056,(R u63 Z3267 63),Z953⟩⟩,⟨⟨Z184,Z1282,Z2371,Z3952⟩,⟨Z512,(R u94 Z1538 94),(R Z2694 u124 124),Z4052⟩,⟨(R u15 Z782 15),Z1854,(R u63 Z3029 63),Z4123⟩,⟨Z1021,(R u98 Z2145 98),Z3613,Z1021⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1363 u31 31) u155 155),(R u63 (R u15 Z2401 15) 63),Z3994⟩,⟨Z565,(R u94 Z1643 94),Z2778,(R Z4069 u109 109)⟩,⟨Z816,(R u98 Z1948 98),(R Z3095 u188 188),Z4141⟩,⟨(R u18 Z1089 18),Z2200,Z3868,(R u18 Z1089 18)⟩⟩,⟨⟨(R u15 Z318 15),Z1404,(R (R Z2486 u111 111) u128 128),Z4019⟩,⟨Z628,(R u98 Z1732 98),(R u127 (R u119 Z2846 119) 127),Z4090⟩,⟨(R u82 (R u65 Z866 65) 82),Z2020,(R (R Z3200 u30 30) u190 190),Z4159⟩,⟨Z1192,Z2247,Z3914,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1236,Z2330,Z3937⟩,⟨(R u65 Z443 65),(R u94 Z1478 94),(R (R Z2616 u55 55) u179 179),Z4039⟩,⟨(R u15 Z735 15),Z1799,(R (R Z2964 u123 123) u125 125),Z4110⟩,⟨Z964,Z2060,(R u63 Z3271 63),Z964⟩⟩,⟨⟨(R Z189 u66 66),(R u82 Z1316 82),(R Z2377 u109 109),Z3957⟩,⟨(R u15 Z519 15),(R u94 Z1542 94),(R (R Z2721 u55 55) u181 181),Z4056⟩,⟨(R u15 Z786 15),Z1894,(R u63 Z3036 63),(R Z4128 u109 109)⟩,⟨Z1037,(R u98 Z2154 98),Z3639,Z1037⟩⟩,⟨⟨Z276,Z1369,Z2450,Z4005⟩,⟨Z606,Z1659,Z2793,Z4074⟩,⟨Z820,Z1959,(R u63 Z3127 63),Z4146⟩,⟨(R u94 (R u82 Z1119 82) 94),(R Z2218 u111 111),Z3900,(R u94 (R u82 Z1119 82) 94)⟩⟩,⟨⟨Z332,Z1421,Z2513,Z4023⟩,⟨Z650,(R u98 Z1739 98),(R u127 (R u119 Z2852 119) 127),Z4094⟩,⟨(R u82 Z906 82),Z2039,(R u94 Z3222 94),(R Z4163 u124 124)⟩,⟨Z1213,Z2256,Z3918,Z1213⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1222,(R Z2275 u124 124),Z3925⟩,⟨Z388,Z1432,(R u34 (R u18 Z2560 18) 34),Z4028⟩,⟨(R (R Z670 u79 79) u109 109),Z1763,(R (R Z2883 u55 55) u184 184),(R Z4099 u124 124)⟩,⟨(R u82 Z914 82),Z2046,(R u63 Z3235 63),(R u82 Z914 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1264,Z2341,Z3944⟩,⟨(R u65 Z452 65),(R u94 Z1529 94),(R u119 Z2633 119),Z4045⟩,⟨(R (R (R u15 Z749 15) u31 31) u143 143),(R u98 Z1837 98),Z2998,Z4115⟩,⟨(R u82 Z999 82),Z2076,Z3318,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1328 82),(R u63 Z2388 63),Z3984⟩,⟨Z546,(R u94 Z1551 94),(R u119 Z2729 119),Z4062⟩,⟨Z792,(R u34 Z1916 34),Z3079,Z4134⟩,⟨Z1059,Z2170,Z3765,Z1059⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1390 u95 95) u123 123),Z2472,Z4011⟩,⟨Z614,(R u98 (R u65 Z1689 65) 98),Z2804,Z4079⟩,⟨(R Z825 u79 79),(R u119 Z1987 119),(R u63 Z3138 63),Z4152⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2223,Z3906,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1226,Z2296,Z3929⟩,⟨Z402,Z1447,(R u98 (R u82 Z2586 82) 98),(R Z4032 u124 124)⟩,⟨(R u94 Z705 94),Z1781,Z2946,Z4103⟩,⟨Z948,Z2053,(R (R u63 (R (R Z3247 u31 31) u55 55) 63) u191 191),Z948⟩⟩,⟨⟨Z139,Z1274,Z2368,Z3949⟩,⟨Z498,(R u94 Z1534 94),Z2647,Z4049⟩,⟨(R u15 Z779 15),(R u98 Z1841 98),(R u63 Z3023 63),Z4120⟩,⟨(R u82 Z1009 82),(R Z2112 u109 109),Z3488,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1341,(R u63 Z2396 63),Z3991⟩,⟨Z558,(R (R (R Z1629 u30 30) u31 31) u160 160),Z2753,Z4066⟩,⟨Z803,(R u98 Z1942 98),(R Z3092 u188 188),Z4138⟩,⟨Z1070,(R Z2195 u171 171),Z3848,Z1070⟩⟩,⟨⟨(R u15 Z309 15),Z1394,(R (R Z2482 u111 111) u128 128),Z4016⟩,⟨Z618,(R u34 (R Z1729 u2 2) 34),(R u127 (R u119 Z2840 119) 127),(R Z4083 u109 109)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2011,Z3185,(R Z4156 u124 124)⟩,⟨Z1182,Z2235,Z3911,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1230,(R Z2300 u173 173),Z3934⟩,⟨(R u1 Z423 1),(R (R (R Z1470 u30 30) u31 31) u157 157),Z2602,Z4036⟩,⟨Z715,Z1795,(R (R Z2959 u123 123) u125 125),Z4107⟩,⟨Z960,Z2057,(R u63 Z3268 63),Z960⟩⟩,⟨⟨Z185,Z1286,Z2374,Z3954⟩,⟨(R u15 Z513 15),(R u94 Z1539 94),(R Z2697 u124 124),Z4053⟩,⟨(R u15 Z783 15),Z1866,(R u63 Z3030 63),(R Z4124 u109 109)⟩,⟨Z1023,(R u98 Z2148 98),Z3632,Z1023⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1364 u31 31) u155 155),(R u63 (R u15 Z2402 15) 63),Z3996⟩,⟨Z593,(R u94 Z1644 94),Z2781,Z4070⟩,⟨Z817,(R u98 Z1949 98),(R Z3096 u188 188),Z4142⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2205,Z3895,(R u94 (R u82 Z1107 82) 94)⟩⟩,⟨⟨(R u15 Z320 15),Z1406,(R Z2487 u128 128),Z4020⟩,⟨(R u15 Z631 15),(R u98 Z1735 98),(R u127 (R u119 Z2847 119) 127),Z4091⟩,⟨(R u18 (R Z900 u2 2) 18),Z2021,(R (R Z3201 u30 30) u190 190),(R Z4160 u124 124)⟩,⟨Z1202,Z2250,Z3915,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1247,Z2331,(R Z3938 u124 124)⟩,⟨(R u65 Z446 65),(R u94 Z1481 94),(R (R Z2619 u55 55) u179 179),(R Z4040 u109 109)⟩,⟨(R (R (R u15 Z745 15) u31 31) u143 143),(R u98 Z1826 98),Z2965,Z4111⟩,⟨Z966,Z2061,(R u63 Z3272 63),Z966⟩⟩,⟨⟨(R Z190 u66 66),(R u94 (R u82 Z1319 82) 94),(R Z2378 u109 109),Z3958⟩,⟨Z522,(R u94 Z1545 94),(R (R Z2722 u55 55) u181 181),Z4058⟩,⟨(R u15 Z787 15),(R Z1899 u109 109),(R u63 Z3037 63),(R Z4129 u109 109)⟩,⟨Z1038,(R u98 Z2157 98),Z3641,Z1038⟩⟩,⟨⟨Z277,Z1370,(R Z2456 u176 176),Z4006⟩,⟨Z607,(R u34 (R u1 Z1663 1) 34),Z2799,Z4075⟩,⟨Z821,(R (R Z1979 u55 55) u167 167),(R u63 Z3128 63),Z4147⟩,⟨(R u94 (R u82 Z1120 82) 94),(R (R Z2219 u111 111) u123 123),Z3901,(R u94 (R u82 Z1120 82) 94)⟩⟩,⟨⟨Z333,Z1423,Z2525,(R Z4024 u109 109)⟩,⟨Z652,(R u98 Z1740 98),(R u119 Z2855 119),Z4095⟩,⟨(R u82 Z907 82),Z2041,(R u94 Z3223 94),Z4164⟩,⟨Z1214,Z2258,Z3921,Z1214⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1223,Z2282,Z3926⟩,⟨Z392,Z1437,(R u34 (R u18 Z2561 18) 34),Z4029⟩,⟨Z671,Z1770,(R (R Z2884 u55 55) u184 184),(R Z4100 u124 124)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2047,(R u63 Z3237 63),(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1265,Z2343,Z3945⟩,⟨Z455,(R u94 Z1530 94),Z2636,Z4046⟩,⟨(R (R (R u15 Z750 15) u31 31) u143 143),(R u98 Z1838 98),(R Z3015 u124 124),Z4117⟩,⟨(R u82 Z1000 82),Z2093,Z3325,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1329 82),(R u63 Z2390 63),Z3985⟩,⟨Z547,(R u94 Z1552 94),(R u119 Z2730 119),(R Z4063 u124 124)⟩,⟨Z793,(R u34 Z1922 34),Z3080,Z4135⟩,⟨Z1063,Z2186,Z3773,Z1063⟩⟩,⟨⟨Z300,(R Z1391 u123 123),Z2474,Z4012⟩,⟨Z615,(R u98 (R u65 Z1692 65) 98),Z2805,Z4080⟩,⟨(R Z826 u79 79),(R u119 Z1990 119),(R u63 Z3139 63),Z4153⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2229,Z3907,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1227,(R Z2297 u173 173),(R Z3930 u109 109)⟩,⟨Z403,Z1466,(R u98 (R u82 Z2587 82) 98),Z4033⟩,⟨(R u94 Z707 94),Z1789,Z2947,(R Z4104 u109 109)⟩,⟨Z951,Z2054,(R u63 Z3265 63),Z951⟩⟩,⟨⟨Z172,Z1277,Z2369,Z3950⟩,⟨(R Z509 u66 66),(R u94 Z1535 94),Z2652,Z4050⟩,⟨(R u15 Z780 15),Z1850,(R u63 Z3024 63),Z4121⟩,⟨(R u82 Z1010 82),(R Z2115 u109 109),Z3495,(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1350,(R u63 (R u15 Z2398 15) 63),Z3992⟩,⟨(R Z559 u79 79),(R (R (R Z1630 u30 30) u31 31) u160 160),Z2755,Z4067⟩,⟨Z814,(R u98 Z1943 98),(R Z3093 u188 188),(R Z4139 u124 124)⟩,⟨Z1071,(R Z2196 u171 171),Z3854,Z1071⟩⟩,⟨⟨Z310,Z1400,(R (R Z2484 u111 111) u128 128),Z4017⟩,⟨(R u15 Z621 15),(R u98 Z1730 98),(R u127 (R u119 Z2841 119) 127),(R Z4084 u109 109)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2016,(R Z3198 u190 190),Z4157⟩,⟨Z1190,Z2240,Z3912,Z1190⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1231,(R Z2302 u173 173),Z3935⟩,⟨(R u65 Z434 65),(R (R (R Z1471 u30 30) u31 31) u157 157),Z2603,Z4037⟩,⟨(R u94 Z716 94),Z1796,(R (R Z2960 u123 123) u125 125),Z4108⟩,⟨Z961,Z2058,(R u63 Z3269 63),Z961⟩⟩,⟨⟨Z186,(R u18 Z1290 18),Z2375,Z3955⟩,⟨(R u15 Z517 15),(R u94 Z1540 94),(R Z2699 u124 124),Z4054⟩,⟨(R u15 Z784 15),Z1882,(R u63 Z3031 63),(R Z4126 u109 109)⟩,⟨Z1025,(R u98 Z2151 98),Z3633,Z1025⟩⟩,⟨⟨Z244,(R (R Z1366 u31 31) u155 155),Z2435,(R Z3998 u109 109)⟩,⟨Z598,(R u94 Z1646 94),Z2787,Z4072⟩,⟨Z818,Z1955,(R u63 Z3125 63),Z4144⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2211,Z3896,(R u94 (R u82 Z1113 82) 94)⟩⟩,⟨⟨Z329,Z1411,Z2488,Z4021⟩,⟨(R u15 Z633 15),(R u98 Z1736 98),(R u127 (R u119 Z2849 119) 127),Z4092⟩,⟨(R u82 Z901 82),Z2028,Z3220,Z4161⟩,⟨Z1210,Z2253,(R Z3916 u124 124),Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1248,Z2332,Z3939⟩,⟨(R u65 Z447 65),(R (R Z1499 u95 95) u125 125),(R (R Z2620 u55 55) u179 179),Z4041⟩,⟨(R (R u15 Z746 15) u143 143),(R u98 Z1827 98),Z2966,(R Z4112 u124 124)⟩,⟨Z970,Z2062,(R u63 Z3273 63),Z970⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1322 82),(R Z2379 u109 109),(R Z3959 u124 124)⟩,⟨(R u15 Z531 15),(R u94 Z1546 94),(R (R Z2724 u55 55) u181 181),Z4059⟩,⟨Z789,(R Z1903 u109 109),Z3073,(R Z4130 u109 109)⟩,⟨Z1051,(R u98 Z2160 98),Z3644,Z1051⟩⟩,⟨⟨Z282,Z1375,(R Z2458 u176 176),Z4008⟩,⟨Z611,(R u34 (R u1 Z1666 1) 34),Z2800,Z4076⟩,⟨Z822,(R (R Z1982 u55 55) u167 167),(R u63 Z3135 63),Z4148⟩,⟨(R u82 Z1121 82),(R Z2220 u123 123),Z3902,(R u82 Z1121 82)⟩⟩,⟨⟨(R Z350 u79 79),Z1425,Z2537,Z4025⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1742 98),Z2859,Z4096⟩,⟨(R u82 Z909 82),Z2042,(R (R Z3224 u125 125) u128 128),(R Z4165 u124 124)⟩,⟨Z1216,Z2262,Z3922,Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1224,Z2286,Z3927⟩,⟨Z400,(R Z1442 u124 124),(R u98 (R u82 Z2577 82) 98),Z4030⟩,⟨(R u94 Z700 94),Z1777,(R Z2911 u128 128),Z4101⟩,⟨Z917,Z2051,(R u63 Z3239 63),Z917⟩⟩,⟨⟨(R u65 Z129 65),Z1268,Z2345,Z3946⟩,⟨Z486,(R u94 Z1532 94),(R u119 Z2639 119),Z4047⟩,⟨Z777,(R u98 Z1839 98),(R Z3017 u124 124),Z4118⟩,⟨(R u82 Z1007 82),Z2094,Z3327,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z226 65),(R u94 (R u82 Z1331 82) 94),(R u63 (R u15 Z2392 15) 63),Z3986⟩,⟨Z548,Z1606,(R u119 Z2739 119),Z4064⟩,⟨Z795,(R u98 Z1932 98),Z3081,Z4136⟩,⟨Z1064,(R Z2191 u171 171),Z3813,Z1064⟩⟩,⟨⟨Z306,(R (R Z1392 u95 95) u123 123),Z2476,(R Z4013 u124 124)⟩,⟨Z616,(R u98 (R u65 Z1694 65) 98),(R u127 (R u119 Z2834 119) 127),Z4081⟩,⟨(R u18 (R u1 Z838 1) 18),(R u119 Z2003 119),(R u63 Z3140 63),Z4154⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2230,(R Z3908 u109 109),(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1228,(R Z2298 u173 173),Z3931⟩,⟨Z404,Z1467,Z2594,Z4034⟩,⟨(R u94 Z713 94),Z1790,Z2948,Z4105⟩,⟨Z952,Z2055,(R u63 Z3266 63),Z952⟩⟩,⟨⟨Z176,Z1280,Z2370,(R Z3951 u109 109)⟩,⟨(R Z510 u66 66),(R u94 Z1536 94),Z2692,Z4051⟩,⟨(R u15 Z781 15),Z1852,(R u63 Z3025 63),(R Z4122 u124 124)⟩,⟨(R u82 Z1011 82),(R u34 Z2131 34),Z3560,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1351,(R u63 Z2399 63),Z3993⟩,⟨(R Z560 u79 79),(R (R Z1631 u31 31) u160 160),Z2757,Z4068⟩,⟨Z815,(R u98 Z1944 98),(R Z3094 u188 188),Z4140⟩,⟨Z1072,Z2198,Z3866,Z1072⟩⟩,⟨⟨(R u15 Z317 15),Z1401,(R (R Z2485 u111 111) u128 128),Z4018⟩,⟨(R u15 Z622 15),(R u98 Z1731 98),(R u127 (R u119 Z2843 119) 127),Z4086⟩,⟨(R u82 (R u65 Z864 65) 82),Z2019,(R (R Z3199 u30 30) u190 190),Z4158⟩,⟨Z1191,Z2242,Z3913,Z1191⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1235,Z2329,Z3936⟩,⟨(R u65 Z440 65),(R (R Z1473 u31 31) u157 157),(R (R Z2615 u55 55) u179 179),Z4038⟩,⟨Z719,Z1798,(R (R Z2961 u123 123) u125 125),Z4109⟩,⟨Z963,Z2059,(R u63 Z3270 63),Z963⟩⟩,⟨⟨Z187,(R u18 Z1303 18),(R Z2376 u109 109),Z3956⟩,⟨(R u15 Z518 15),(R u94 Z1541 94),Z2700,(R Z4055 u109 109)⟩,⟨(R u15 Z785 15),Z1888,(R u63 Z3035 63),(R Z4127 u109 109)⟩,⟨Z1027,(R u98 Z2152 98),Z3635,Z1027⟩⟩,⟨⟨Z275,(R (R Z1367 u31 31) u155 155),Z2446,Z4000⟩,⟨Z600,(R (R Z1657 u95 95) u128 128),Z2788,Z4073⟩,⟨Z819,Z1958,(R u63 Z3126 63),Z4145⟩,⟨(R u82 Z1115 82),(R (R Z2217 u111 111) u123 123),Z3899,(R u82 Z1115 82)⟩⟩,⟨⟨Z330,Z1413,Z2499,Z4022⟩,⟨(R u15 Z634 15),(R u98 Z1737 98),(R u127 (R u119 Z2850 119) 127),Z4093⟩,⟨(R u82 Z903 82),Z2031,(R u94 Z3221 94),Z4162⟩,⟨Z1211,Z2254,Z3917,Z1211⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1260,Z2333,Z3942⟩,⟨(R u65 Z449 65),(R u94 Z1527 94),(R u119 Z2621 119),Z4043⟩,⟨(R (R (R u15 Z747 15) u31 31) u143 143),(R u98 Z1829 98),Z2989,Z4113⟩,⟨(R u82 Z997 82),Z2063,(R u63 Z3274 63),(R u82 Z997 82)⟩⟩,⟨⟨Z194,(R u82 Z1323 82),(R Z2380 u109 109),Z3960⟩,⟨Z541,(R u94 Z1547 94),(R (R Z2726 u55 55) u181 181),Z4060⟩,⟨Z790,(R Z1904 u109 109),Z3074,(R (R Z4131 u109 109) u124 124)⟩,⟨Z1057,(R u98 Z2161 98),Z3726,Z1057⟩⟩,⟨⟨Z287,Z1381,(R Z2459 u176 176),Z4009⟩,⟨Z612,(R u34 (R u1 Z1668 1) 34),Z2801,(R Z4077 u124 124)⟩,⟨Z823,(R (R Z1983 u55 55) u167 167),(R u63 Z3136 63),(R Z4149 u124 124)⟩,⟨Z1129,(R (R Z2221 u111 111) u123 123),Z3903,Z1129⟩⟩,⟨⟨(R Z351 u79 79),Z1426,Z2539,Z4026⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 (R Z1745 u66 66) 98),(R (R Z2880 u55 55) u184 184),Z4097⟩,⟨(R u82 Z910 82),Z2044,(R u63 Z3232 63),Z4166⟩,⟨Z1217,Z2267,Z3923,Z1217⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

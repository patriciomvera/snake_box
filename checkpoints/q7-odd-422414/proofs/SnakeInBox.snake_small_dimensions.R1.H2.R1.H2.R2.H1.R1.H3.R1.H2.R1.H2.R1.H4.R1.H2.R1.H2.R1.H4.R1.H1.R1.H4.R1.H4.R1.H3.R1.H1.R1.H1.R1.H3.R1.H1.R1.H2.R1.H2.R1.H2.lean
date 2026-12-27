import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 548871) (lf 101717107957927) (lf 120960977551514) (lf 9664225296)) (node (lf 1253401) (lf 581699) (lf 61029808136231) (lf 113261912113206)) (node (lf 1008894837687255184) (lf 61028331806791) (lf 7449927759) (lf 15369764960)) (node (lf 1433647) (lf 14564368595) (lf 8255266875) (lf 1433647))) (node (node (lf 112710479126669) (lf 8120639513) (lf 123709890928797) (lf 10201096216)) (node (lf 14698127515) (lf 98531217785703672605851654) (lf 66527500755017) (lf 123157785346106)) (node (lf 56628540203047) (lf 62127843434573) (lf 16175145169) (lf 131956831289446)) (node (lf 3288719377) (lf 423386749323493398) (lf 67077592039486) (lf 3288719377))) (node (node (lf 7674638247921714299016) (lf 4501284810151336165402) (lf 436900847076180048) (lf 113260167282716)) (node (lf 8117414155484147122316) (lf 15638077641) (lf 61030211084363) (lf 16107044931)) (node (lf 11879653513) (lf 123709085573265) (lf 133605831098546) (lf 11879653513)) (node (lf 1466419) (lf 66526426882073) (lf 3350935) (lf 1466419))) (node (node (lf 14295474325) (lf 8389107757) (lf 106993846205060452603936802) (lf 102266258800686)) (node (lf 53328528777233) (lf 128657491869899) (lf 68727060930637) (lf 15369683030)) (node (lf 129205167055019) (lf 12470512453668838203458) (lf 66527433523256) (lf 129205167055019)) (node (lf 7852171315) (lf 136904298930329) (lf 3228003) (lf 7852171315)))) (node (node (node (lf 4765048839) (lf 101167352135830) (lf 68725987057755) (lf 123154966773776)) (node (lf 119309428007061) (lf 598083) (lf 495452590436827174) (lf 12214640694)) (node (lf 811043) (lf 4058707078566841466894) (lf 1974385) (lf 133055940280416)) (node (lf 4058562945784431853582) (lf 16443449557) (lf 68727732019261) (lf 4058562945784431853582))) (node (node (lf 1171471) (lf 136901614297257) (lf 1008927827197264028) (lf 123155503644696)) (node (lf 1532059) (lf 127008023109831) (lf 108807456308923179341512744) (lf 128655343566906)) (node (lf 127005875314855) (lf 62127843434513) (lf 1990771) (lf 131957099724906)) (node (lf 7583703085) (lf 118211661586583) (lf 16644964576) (lf 7583703085))) (node (node (lf 1269909) (lf 102816351084699) (lf 15101305049) (lf 15369207836)) (node (lf 10403111055) (lf 15638012041) (lf 130307900334283) (lf 119860592590926)) (node (lf 15637749897) (lf 132505178579089) (lf 68727597867093) (lf 15637749897)) (node (lf 102816619602099) (lf 123709622509781) (lf 3260741) (lf 102816619602099))) (node (node (lf 47832447000599) (lf 103915929829532) (lf 128658297356515) (lf 119858445107246)) (node (lf 6509830169) (lf 7315529805) (lf 132507057873069) (lf 133055269191766)) (node (lf 128655344124075) (lf 133605361361107) (lf 16712016089) (lf 128655344124075)) (node (lf 12685090997) (lf 9150593986187843141784) (lf 3309933) (lf 12685090997)))) (node (node (node (lf 109962438312073) (lf 3825655861) (lf 68725987057749) (lf 131951059927056)) (node (lf 7969822190145161576596) (lf 1745097) (lf 127008828350631) (lf 131953610063926)) (node (lf 1876137) (lf 114912858267791) (lf 62129722695729) (lf 15705350250)) (node (lf 96218744414351) (lf 16443416725) (lf 563017031415988284) (lf 96218744414351))) (node (node (lf 113811198713999) (lf 1116994424628740264) (lf 6510338135) (lf 131951596797976)) (node (lf 33537319477275) (lf 1646665) (lf 136904835915977) (lf 12483264570)) (node (lf 126456052383911) (lf 53331750363153) (lf 549502933931802674) (lf 133057014022256)) (node (lf 97318524526737) (lf 118211594469526) (lf 3178789) (lf 97318524526737))) (node (node (lf 1466519) (lf 103366643761306) (lf 15101304993) (lf 133051376877596)) (node (lf 10738679950) (lf 99740291233316286277107722) (lf 129758144512202) (lf 128656685744206)) (node (lf 58827026571307) (lf 8265082710607389065360) (lf 134706483601589) (lf 58827026571307)) (node (lf 133603213615283) (lf 136904298930391) (lf 3162443) (lf 133603213615283))) (node (node (lf 14429659287) (lf 4228341815) (lf 860261) (lf 126455514972206)) (node (lf 15100813469) (lf 14832771277) (lf 1080994217999302828) (lf 14630559834)) (node (lf 11879686315) (lf 14698602707) (lf 8389615731) (lf 11879686315)) (node (lf 16443220149) (lf 4501428942933745877066) (lf 3252619) (lf 16443220149)))) (node (node (node (lf 2885902347) (lf 66524279136281) (lf 123709890977997) (lf 85772107743256)) (node (lf 50031738724379) (lf 125358554317000) (lf 127558852591782) (lf 12482797626)) (node (lf 125356406571176) (lf 114363102445710) (lf 508967238012370992) (lf 16643981413)) (node (lf 96218677297294) (lf 48934106488855) (lf 1007679) (lf 96218677297294))) (node (node (lf 88520417992841) (lf 1531963) (lf 6376054863) (lf 95667980976156)) (node (lf 121508719730837) (lf 14564270279) (lf 9150634525732254580904) (lf 15033172035)) (node (lf 12416524455) (lf 114912858316945) (lf 134156727894226) (lf 16241361010)) (node (lf 132503030849681) (lf 53332287348809) (lf 3162407) (lf 132503030849681))) (node (node (lf 1728691) (lf 8389107771) (lf 15101206689) (lf 14362001443)) (node (lf 18143888220177) (lf 129207314800843) (lf 129207784521898) (lf 13825441870)) (node (lf 90068884532266470469812234) (lf 50033618231379) (lf 66528306077785) (lf 90068884532266470469812234)) (node (lf 16308953267) (lf 136903762043033) (lf 3162451) (lf 16308953267))) (node (node (lf 1499287) (lf 34088887451680) (lf 1941733) (lf 136351119769646)) (node (lf 88521223381137) (lf 8707854109071898132620) (lf 7584210991) (lf 131956025983066)) (node (lf 12685025453) (lf 1744981) (lf 8255332459) (lf 12685025453)) (node (lf 279253966913945638) (lf 121510733439179) (lf 85771570872336) (lf 279253966913945638))))) (node (node (node (node (lf 548875) (lf 101717107859607) (lf 120410617757850) (lf 113259361976336)) (node (lf 101715094462613) (lf 614467) (lf 495453140528414790) (lf 117659958689846)) (node (lf 319523) (lf 4058707078566841499718) (lf 7449927727) (lf 126458870415456)) (node (lf 61026184060971) (lf 14832804051) (lf 8255135803) (lf 61026184060971))) (node (node (lf 94568470151309) (lf 101717107974297) (lf 123709890863261) (lf 113259898847256)) (node (lf 12550643867) (lf 118211393167559) (lf 66527500754985) (lf 12483076154)) (node (lf 88858040197222780681601030) (lf 53331750412361) (lf 16175145137) (lf 133056342933606)) (node (lf 7583703087) (lf 423386199232135190) (lf 2040049) (lf 7583703087))) (node (node (lf 7674638256168252850312) (lf 4501284809600976371738) (lf 436900847076180000) (lf 117658213859356)) (node (lf 10805797015) (lf 14027399305) (lf 4501501009324950700106) (lf 16643981379)) (node (lf 15637815465) (lf 132505178595473) (lf 2007157) (lf 15637815465)) (node (lf 63225878454323) (lf 66526963769429) (lf 3178821) (lf 63225878454323))) (node (node (lf 117108525703317) (lf 8389107741) (lf 106994141352965631956762658) (lf 11677491246)) (node (lf 6509830173) (lf 1679437) (lf 68727060930605) (lf 126458199326806)) (node (lf 102266259734699) (lf 120410953392339) (lf 16712114409) (lf 102266259734699)) (node (lf 12416622771) (lf 136903761928345) (lf 3342691) (lf 12416622771)))) (node (node (node (lf 110511187435657) (lf 101167352037526) (lf 53332555816989) (lf 15369109520)) (node (lf 119309428072601) (lf 630851) (lf 128108608643271) (lf 15369420854)) (node (lf 10773348927599370633250) (lf 4058707078016750108686) (lf 62129856946225) (lf 136354475212896)) (node (lf 4058562945784431820814) (lf 14564368533) (lf 68727731888189) (lf 4058562945784431820814))) (node (node (lf 43433863553039) (lf 136901614297241) (lf 995415378645057692) (lf 15369175064)) (node (lf 1794203) (lf 117661570236615) (lf 136905372803303) (lf 131953878499386)) (node (lf 127005875364007) (lf 53331750395921) (lf 67627817787443) (lf 133056611369066)) (node (lf 3288670225) (lf 118761685926086) (lf 3162371) (lf 3288670225))) (node (node (lf 1466517) (lf 846779546229620890) (lf 123709890961569) (lf 126454307012636)) (node (lf 87971266216078) (lf 1663051) (lf 130307900334251) (lf 123159127523406)) (node (lf 8560118009301034123400) (lf 132506252353737) (lf 68727597867061) (lf 8560118009301034123400)) (node (lf 12282405043) (lf 136903762043093) (lf 3293509) (lf 12282405043))) (node (node (lf 47832446984199) (lf 516155) (lf 133056343867619) (lf 123156980039726)) (node (lf 6509830161) (lf 14027432139) (lf 130307900154029) (lf 136353804124246)) (node (lf 1417261) (lf 14698586323) (lf 16712016057) (lf 1417261)) (node (lf 12416622741) (lf 9150593986187708924056) (lf 3211631) (lf 12416622741)))) (node (node (node (lf 2885787659) (lf 3825655849) (lf 68725987057741) (lf 133050571571216)) (node (lf 7969822186296669536392) (lf 1876169) (lf 127558852821190) (lf 133053121708086)) (node (lf 1482925) (lf 113813078204559) (lf 508967238281003088) (lf 16107044965)) (node (lf 96768768688294) (lf 9003002018649834406036) (lf 563017030879117372) (lf 96768768688294))) (node (node (lf 13892968591) (lf 1116994424628740248) (lf 6510338127) (lf 133051108442136)) (node (lf 3394471143134332141580) (lf 5973352521) (lf 136904835915945) (lf 13825065027)) (node (lf 1384489) (lf 62128917192721) (lf 549502383035138098) (lf 136355548954736)) (node (lf 132503030849709) (lf 1777753) (lf 3227941) (lf 132503030849709))) (node (node (lf 1728663) (lf 102816283967642) (lf 15101272273) (lf 136349911810076)) (node (lf 10738647182) (lf 120410416455883) (lf 129758144512170) (lf 131955220676686)) (node (lf 58827831894059) (lf 8855378520966094717072) (lf 1103514964915290292) (lf 58827831894059)) (node (lf 16308936883) (lf 123709622509721) (lf 3195211) (lf 16308936883))) (node (node (lf 12282175639) (lf 4228309039) (lf 893029) (lf 128654538260526)) (node (lf 10805780625) (lf 15906513101) (lf 7584211051) (lf 15369715802)) (node (lf 12684992683) (lf 16309215443) (lf 8389615723) (lf 12684992683)) (node (lf 16443154581) (lf 4501428942933745877018) (lf 3187075) (lf 16443154581)))) (node (node (node (lf 5033385995) (lf 8120639541) (lf 123709890977949) (lf 95667712540696)) (node (lf 50031738707979) (lf 1630279) (lf 127008761233574) (lf 113262180548666)) (node (lf 1368103) (lf 113813011087502) (lf 16175177961) (lf 16644874360)) (node (lf 1450033) (lf 52232641470487) (lf 909407) (lf 1450033))) (node (node (lf 97316511015049) (lf 67624059232307) (lf 1843297) (lf 100066027552796)) (node (lf 6936696433977169445004) (lf 15638012103) (lf 9150666052578913616040) (lf 827459)) (node (lf 11342766217) (lf 123709085573321) (lf 134156727894194) (lf 16644014200)) (node (lf 132503030833297) (lf 66526963769431) (lf 3244331) (lf 132503030833297))) (node (node (lf 945853788618670228) (lf 68723570860085) (lf 1013430876934635680) (lf 14630469667)) (node (lf 2214830105) (lf 119860593524939) (lf 1941613) (lf 119861129461846)) (node (lf 102816082665643) (lf 63227757764691) (lf 66528238960728) (lf 102816082665643)) (node (lf 16308986035) (lf 123709622493337) (lf 3277139) (lf 16308986035))) (node (node (lf 1761431) (lf 34088887386144) (lf 2007269) (lf 11677958190)) (node (lf 123705863938201) (lf 1695823) (lf 7449960551) (lf 133055537627226)) (node (lf 15906250925) (lf 5973385299) (lf 8255332443) (lf 15906250925)) (node (lf 279253966913945622) (lf 121510733373595) (lf 95667175669776) (lf 279253966913945622))))) (node (node (node (node (lf 1161964990027087878) (lf 828762948696850582) (lf 1810525) (lf 117657408552976)) (node (lf 119307817394327) (lf 680003) (lf 495453140528414758) (lf 119858981978166)) (node (lf 352291) (lf 3468348217263261270030) (lf 7449731119) (lf 128657893703776)) (node (lf 61026184060967) (lf 16443416787) (lf 68727732084797) (lf 61026184060967))) (node (node (lf 112161729937549) (lf 136901614297269) (lf 1008927827197329612) (lf 117657945423896)) (node (lf 14698127515) (lf 127007486189767) (lf 66528037642313) (lf 15369453626)) (node (lf 100617059377319) (lf 62128917192783) (lf 16174948529) (lf 136354877866086)) (node (lf 62125695688721) (lf 119311441748167) (lf 2040033) (lf 62125695688721))) (node (node (lf 7674638256168252833928) (lf 103916399648939) (lf 436900847076114464) (lf 119857237147676)) (node (lf 10805797007) (lf 15638143177) (lf 4501501009324950700074) (lf 1015875)) (node (lf 12416524425) (lf 132506252353741) (lf 68727597867123) (lf 12416524425)) (node (lf 63225878470707) (lf 66526963769417) (lf 3195205) (lf 63225878470707))) (node (node (lf 954862087519273109) (lf 103916399665309) (lf 106994141370980030466244642) (lf 113261375242286)) (node (lf 2214797329) (lf 5436448843) (lf 110016382146554406048989228) (lf 128657222615126)) (node (lf 128654538801323) (lf 133605092925651) (lf 16712114393) (lf 128654538801323)) (node (lf 12685058227) (lf 9150593986187843240136) (lf 3211625) (lf 12685058227)))) (node (node (node (lf 109961364504713) (lf 100617260679318) (lf 68725718605909) (lf 126453501706256)) (node (lf 6789122479188201341064) (lf 11953940565911115726914) (lf 128108608643239) (lf 126456051843126)) (node (lf 1417385) (lf 114912858300615) (lf 62129856913457) (lf 15033401440)) (node (lf 4058562945234340462606) (lf 16443482325) (lf 563017031416119388) (lf 4058562945234340462606))) (node (node (lf 11745239183) (lf 136901614280857) (lf 1008927826794610844) (lf 126454038577176)) (node (lf 14698373275) (lf 126457663258823) (lf 132506789404873) (lf 133053390143546)) (node (lf 100067236446375) (lf 62127843418129) (lf 549502933931933778) (lf 136355146301546)) (node (lf 7583703081) (lf 118761685926038) (lf 3293443) (lf 7583703081))) (node (node (lf 1728661) (lf 103366643826858) (lf 15101305041) (lf 128653330300956)) (node (lf 87971266216078) (lf 58829979639883) (lf 130307900137643) (lf 15369617486)) (node (lf 1400875) (lf 123709085524113) (lf 136905641320661) (lf 1400875)) (node (lf 133602945179827) (lf 119311441764505) (lf 3342661) (lf 133602945179827))) (node (node (lf 1253527) (lf 516151) (lf 133056612303075) (lf 11677769774)) (node (lf 10805813401) (lf 14832738507) (lf 132507057627309) (lf 14362312790)) (node (lf 3020251149) (lf 16309199059) (lf 16711884985) (lf 3020251149)) (node (lf 16443187381) (lf 1794139) (lf 3285391) (lf 16443187381)))) (node (node (node (lf 2885804043) (lf 3825655833) (lf 68725987057693) (lf 136349106503696)) (node (lf 7969822190145161576584) (lf 1745101) (lf 127558852821158) (lf 136351656640566)) (node (lf 1876141) (lf 114363102478534) (lf 508967238281003056) (lf 16108003440)) (node (lf 96768768688270) (lf 1761367) (lf 1007727) (lf 96768768688270))) (node (node (lf 113261375783055) (lf 1116994424628641944) (lf 6376087639) (lf 136349643374616)) (node (lf 103914654638229) (lf 7047094345) (lf 132506789159081) (lf 14362001475)) (node (lf 7046897705) (lf 123709085573325) (lf 134706483716307) (lf 16107143280)) (node (lf 97318524493969) (lf 53332287348821) (lf 3309861) (lf 97318524493969))) (node (node (lf 1466523) (lf 1548349) (lf 123709622460577) (lf 10469998620)) (node (lf 10335993998) (lf 129206509478091) (lf 1062978719843958954) (lf 133054732320846)) (node (lf 58827026554891) (lf 8855446076609772716176) (lf 1117027413064843444) (lf 58827026554891)) (node (lf 12550856883) (lf 136903762043081) (lf 3244363) (lf 12550856883))) (node (node (lf 14429659287) (lf 4228358201) (lf 1876195) (lf 131953073193006)) (node (lf 15100813465) (lf 15906611405) (lf 7584211047) (lf 126458467762266)) (node (lf 11611234445) (lf 16309248211) (lf 8389615707) (lf 11611234445)) (node (lf 1499191) (lf 4501428942933745811482) (lf 3219847) (lf 1499191)))) (node (node (node (lf 42333143965709) (lf 3825541145) (lf 121510733455517) (lf 100065759117336)) (node (lf 1286299) (lf 47834058006599) (lf 1908841) (lf 117660227125306)) (node (lf 30239724216359) (lf 1712209) (lf 16175177937) (lf 1876092)) (node (lf 3288719405) (lf 423386749323591750) (lf 909375) (lf 3288719405))) (node (node (lf 114909770817673) (lf 4501284810151336230954) (lf 53332555800657) (lf 102265050841116)) (node (lf 8117288054694580748428) (lf 13490512009) (lf 1925227) (lf 15435874371)) (node (lf 15637749927) (lf 132505178595529) (lf 134156727763122) (lf 15637749927)) (node (lf 132503030800529) (lf 53332287348761) (lf 3326251) (lf 132503030800529))) (node (node (lf 10537345173) (lf 68723570860061) (lf 1859683) (lf 16643981347)) (node (lf 53328528777241) (lf 128656686547147) (lf 68727060930667) (lf 123159664394326)) (node (lf 129204361732267) (lf 63228026216531) (lf 66528238960696) (lf 129204361732267)) (node (lf 1089973376620331187) (lf 136903762026649) (lf 3318163) (lf 1089973376620331187))) (node (node (lf 14429905047) (lf 34088618950688) (lf 1892455) (lf 102266795671606)) (node (lf 123705863938193) (lf 61028331806795) (lf 7449960527) (lf 136354072559706)) (node (lf 15906349229) (lf 6241820755) (lf 8255332411) (lf 15906349229)) (node (lf 279253966913847318) (lf 120960977617098) (lf 100065222246416) (lf 279253966913847318))))) (node (node (node (node (lf 4764917767) (lf 101167352135846) (lf 53332555817045) (lf 119856431841296)) (node (lf 119307817394325) (lf 811075) (lf 495453140528185382) (lf 123157516910646)) (node (lf 417827) (lf 4058707078566841499662) (lf 110620845065368920025317422) (lf 131956428636256)) (node (lf 4058562945784431853606) (lf 14832836821) (lf 68727732019293) (lf 4058562945784431853606))) (node (node (lf 112161730035853) (lf 101717107875993) (lf 1008927827197329564) (lf 119856968712216)) (node (lf 120409073885339) (lf 127008023060679) (lf 66528037642281) (lf 126456320278586)) (node (lf 127005338443943) (lf 53331750412305) (lf 1085497268139327664) (lf 15436054630)) (node (lf 3288702993) (lf 119311441649815) (lf 1974497) (lf 3288702993))) (node (node (lf 1237141) (lf 103916399583387) (lf 436900846807679008) (lf 123155772080156)) (node (lf 10805764239) (lf 14564270217) (lf 4501501008774590709802) (lf 117661569302606)) (node (lf 15637881001) (lf 123709085556881) (lf 68727329415253) (lf 15637881001)) (node (lf 11289920813158069854242) (lf 66526963769369) (lf 3227973) (lf 11289920813158069854242))) (node (node (lf 1237015) (lf 103916399599773) (lf 133606435250403) (lf 117659421818926)) (node (lf 53328528744465) (lf 6241787981) (lf 132507057873101) (lf 131955757547606)) (node (lf 128655344107691) (lf 14430150867) (lf 16712114361) (lf 128655344107691)) (node (lf 16443154611) (lf 8265118743802991411352) (lf 3244397) (lf 16443154611)))) (node (node (node (lf 109962438246537) (lf 1515577) (lf 68725718605853) (lf 128652524994576)) (node (lf 7969714099905612644488) (lf 1679561) (lf 128108608413863) (lf 128655075131446)) (node (lf 1482921) (lf 114912858300559) (lf 62129856716849) (lf 15436914790)) (node (lf 97318524510375) (lf 14832803989) (lf 563017031416119356) (lf 97318524510375))) (node (node (lf 13892722831) (lf 136901614182553) (lf 6510338139) (lf 128653061865496)) (node (lf 14698373275) (lf 126458200129735) (lf 132506789404841) (lf 136351925076026)) (node (lf 126455515512999) (lf 62128917192777) (lf 549502933931933746) (lf 15704490090)) (node (lf 7583703057) (lf 118761685827734) (lf 3350935) (lf 7583703057))) (node (node (lf 1269911) (lf 103366643826842) (lf 123709890896033) (lf 131951865233436)) (node (lf 10738679958) (lf 99740291179273090748661770) (lf 129207851638955) (lf 126457662455886)) (node (lf 32438747504683) (lf 132505178546321) (lf 136905641320629) (lf 32438747504683)) (node (lf 12550840499) (lf 123709622509769) (lf 3162439) (lf 12550840499))) (node (node (lf 12282175639) (lf 516143) (lf 827491) (lf 15369355310)) (node (lf 10805813393) (lf 15906480331) (lf 1067481769849749676) (lf 123159932829786)) (node (lf 7315365933) (lf 133605361377491) (lf 1121530463204868280) (lf 7315365933)) (node (lf 12685058197) (lf 52233044189259) (lf 3342703) (lf 12685058197)))) (node (node (node (lf 5033287691) (lf 8120639543) (lf 123709890978005) (lf 9664692240)) (node (lf 1269787) (lf 1876173) (lf 1044962122311188646) (lf 12214829110)) (node (lf 1876149) (lf 114363102478478) (lf 508967238280806448) (lf 16242221170)) (node (lf 96768768655502) (lf 52232775721031) (lf 1007711) (lf 96768768655502))) (node (node (lf 1187857) (lf 1116994424494424216) (lf 6376087631) (lf 10201563160)) (node (lf 121508719763613) (lf 14027399367) (lf 8855486620552901755048) (lf 14630469699)) (node (lf 11879653543) (lf 132505178595533) (lf 133605898215603) (lf 136355683172466)) (node (lf 132503030849705) (lf 66526426882133) (lf 3326245) (lf 132503030849705))) (node (node (lf 1728667) (lf 4094124061) (lf 15101272225) (lf 548899)) (node (lf 1318945) (lf 129207314784459) (lf 129758144315562) (lf 136353267253326)) (node (lf 90068884478223274941366282) (lf 1728595) (lf 2039929) (lf 90068884478223274941366282)) (node (lf 133603213631667) (lf 119311441666201) (lf 3342667) (lf 133603213631667))) (node (node (lf 118209782161559) (lf 34088887451696) (lf 1908965) (lf 133052584837166)) (node (lf 15100813457) (lf 15906480269) (lf 7584211023) (lf 128657491050586)) (node (lf 15906218155) (lf 1089990970954121427) (lf 8389615675) (lf 15906218155)) (node (lf 31339772796951) (lf 4501428942383386017818) (lf 83572547584016) (lf 31339772796951)))) (node (node (node (lf 95118293082253) (lf 8120639529) (lf 121510733389981) (lf 102264782405656)) (node (lf 12550643867) (lf 56630687948871) (lf 66528037642343) (lf 119859250413626)) (node (lf 30239724199943) (lf 53331750412365) (lf 16175177905) (lf 128658296356966)) (node (lf 3288719401) (lf 423386749323591702) (lf 778303) (lf 3288719401))) (node (node (lf 114910844690577) (lf 4501284810151336230938) (lf 53332555800609) (lf 10469531676)) (node (lf 8117414157133615939732) (lf 14564335817) (lf 61030211084387) (lf 15704342595)) (node (lf 12416589993) (lf 132506252353743) (lf 1099011914909499570) (lf 12416589993)) (node (lf 1080961228892078224) (lf 66526426882121) (lf 3277107) (lf 1080961228892078224))) (node (node (lf 12147990677) (lf 8389107765) (lf 63229100089443) (lf 100067235512366)) (node (lf 2214830097) (lf 128657491853515) (lf 68726792478765) (lf 14362124374)) (node (lf 129205167038635) (lf 12470404365078758056002) (lf 66528238829624) (lf 129205167038635)) (node (lf 3825639475) (lf 123709622395033) (lf 3162467) (lf 3825639475))) (node (node (lf 14429905047) (lf 32989107322912) (lf 61029942616163) (lf 12214362166)) (node (lf 123705863905425) (lf 52232238784583) (lf 7449960495) (lf 14630748250)) (node (lf 15906218125) (lf 7852499029) (lf 8255266907) (lf 15906218125)) (node (lf 279253416822489110) (lf 120960977617050) (lf 102264245534736) (lf 279253416822489110))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17ea39ec36f0755 0xc0a39fc1af0346 0x1d0619284f70866 0x1d0e27a84f70d9d) (w 0xc5a3a2c2bf0531 0x14623a3c31b056e 0x13e433847498e7e 0x140c33a474b8e42)) (q (w 0x9f23a5c74b09ea 0x127c385474d8342 0xf1c316474f8e06 0x1c1c1e386308ea3) (w 0x13c12747538e66 0x1d5e19c83168eab 0x1d4438147598062 0x6bc13e47518e4a))) (q (q (w 0x1d7615f83ea8eb7 0xa623afc4670925 0x127c2ad43d787ae 0x9bc136865e8ec3) (w 0x1d96110827c8ec7 0x16823b3c1af0a31 0x4e410447698b06 0x1db60ec812c8ed7)) (q (w 0x7e23b7c4f50b41 0xff23b8c26d042e 0x83c104477385b2 0x1dde09e84ba8eeb) (w 0x1d123bcc36f07f9 0x1df618c877b85d6 0x1dfe03781d90411 0xe723c0c0550a81)))) (q (q (q (w 0x5840cc47838536 0x1e1e0eb82088f0b 0x193a3c4c1a304f9 0x193a3c5c6f90816) (w 0x13c068478d84ae 0xeec2af478f81a6 0x76c054824e8f23 0x1e56107855e8f27)) (q (w 0x1e5e244811b0419 0x1e662bf85810d3d 0x1e6e135826d0cf9 0x1e7627984fb0e41) (w 0x1e7e21784310db5 0x1bba3d0c0ab07fd 0x1e7e3cf86dd086a 0x9bc13580330cc1))) (q (q (w 0x1df63be831a8f47 0x6223a4c49f0e91 0x9ac33047a582a6 0xeec22347a784de) (w 0x1b6c15486f48f53 0x1eb61a083188f57 0x3523d7c0f701a5 0xe2429c47b180fe)) (q (w 0x12e23d9c365075a 0x9da3dac2bb091e 0x7b42aa47b784b2 0x1eee0d181868f73) (w 0x96e2a5825b0b1d 0xa623dec49f0ac1 0x1efe15b82ad066e 0x19323e0c25904f1))))) (q (q (q (q (w 0x1f0e322864105b2 0x33a3e2c12b0929 0x1f2633387c780ea 0x33c03980750d05) (w 0x1f3601980d08f97 0x1f3e32f80330d01 0x1ac23e8c26b04f5 0x1a7a3e9c69f0aea)) (q (w 0x1e7a3eac0a3014a 0x16bc2e647c78f8e 0xa623ebc5b7051a 0xaa418a47d98676) (w 0x1f6620c87d88fb7 0x1b221ebc3cd07ad 0x1b6a3eec6690066 0x1b723efc4370872))) (q (q (w 0x19aa3f0c4330872 0x199a3f1c6cb0066 0x1f8c21886c70066 0x199c218866a8fc7) (w 0x1f9e19a82988fcb 0x1fa634184350d09 0x1fae380842f0de5 0x1fb6386842f0dfd)) (q (w 0x1fbe34182170dd5 0x1a523f8c12b0419 0x1fce34386830776 0x1fd634382170e15) (w 0x16423fbc0330329 0x1b8408c47f98ae2 0x1ff62e1828c8ff7 0x16da3ffc71d0231)))) (q (q (q (w 0x9322d7c10b0b5e 0x56c2dbc25100aa 0x200e03680ce9003 0x11ec29d48058152) (w 0x352404c475100f 0x10c434e480b815a 0xdc41d6480d8d42 0x9bc13687ce901f)) (q (w 0x204e13686869023 0x33a40ac03301a9 0x119c269481780f6 0x186c01986229033) (w 0x207605580ce9037 0x150240fc4310889 0x12ac39a482188ce 0x12bc24c48238e4e))) (q (q (w 0x12ac33a4825824e 0x160c37b48278ce2 0x6623ccc7990d52 0x95c32a48298256) (w 0x15c42d0482b84b2 0x18e4131867a905b 0x1934131872e905f 0x1b1c28086e29063)) (q (w 0x11d423d85389067 0x57427584d4906b 0x13b429344d585aa 0xd9c1d644ed866e) (w 0x1ca241cc3cd106f 0x82241dc4fb09ea 0x20fe037883d83aa 0x210639484ff0ce9)))))) (q (q (q (q (q (w 0x210427c84f30ce5 0x199c1dd86789083 0x211627f87049087 0x103c37748478cd6) (w 0x135a424c6470e1a 0xd52425c17302fa 0x157a426c291052a 0x98c13c484f8a8a)) (q (w 0x8d4087823290a3 0x8d62cf874c8467 0x8fa429c3c10abd 0x127c2894855838a) (w 0x33a42cc4dd10af 0x217603a885b81da 0x217e08681130461 0x1f7401782350c0d))) (q (q (w 0x2186219842f0d92 0x218e34281210de9 0x1632432c3570a59 0x714297486789ba) (w 0x21ae0e0852e90d3 0x13ba436c09d019d 0x166c42c44ef88f2 0x78c0f4824e90b3)) (q (w 0x21c60e281fe90df 0x1bba439c1530319 0x16aa43ac6cb086e 0x142d885ab8be6) (w 0x5460a881550216 0x165c298839b03f5 0x46c24441558b3e 0x21de163800e8737)))) (q (q (q (w 0x62243cc2170e59 0x21ee2cf859b0342 0xaba43ec25d0ff1 0x15142c8487f856e) (w 0x220e26e85929103 0x221638481c50479 0x7f2443c21903f9 0x21fc18b4889842a)) (q (w 0x5c40b3487f8636 0x22363f782789117 0x9ea447c3830859 0x7040fd48918336) (w 0x225612a82789127 0x225e10a82170c69 0x1a0244cc2170cbd 0xffa44dc6870866))) (q (q (w 0x10cc364489d815a 0x157a43ac875085e 0x10542c8489f8432 0x228e19e82989143) (w 0x167c2cb81c50485 0x229e090818c914b 0x11aa454c4050b19 0x21f4323446b88ea)) (q (w 0x2a4350809d1092 0x15140aa48ab8e1a 0x1b2c21886c682ab 0x1f843cf82d9115b) (w 0x22c610b827c915f 0x22ce08d814d0331 0x167c45ac25704f1 0x22e60b08194916f))))) (q (q (q (q (w 0x7e245dc1a30a2d 0xccc28c41f9838a 0x71429948bd893e 0x23060558402917f) (w 0x100a456c7e11159 0x229a461c0af06e2 0x33a453c59f0b36 0x4840c548c580a6)) (q (w 0x5cc0bc8194918f 0x232e09b81949193 0x9ea466c86507fd 0x10bc35048cf84aa) (w 0x2ac05488d18d3e 0x1c0c21786f491a7 0x1c1421786f691ab 0x17662f985d891af))) (q (q (w 0x17cc2e848d98b86 0x236e03481fa8ba3 0x1bf246ec5450db1 0x105c3ec48df8156) (w 0x238616c84028fb3 0x1d6a471c895049d 0xaec0a5475b8b3e 0x684308414b857a)) (q (w 0x6040d188e58cea 0x239639f88e491cf 0xff4474c0570801 0x23b639f851691d7) (w 0x100420184511189 0x192478c0ab11df 0x23ce02d81eb0716 0xeb415183c90531)))) (q (q (q (w 0xae415648f58762 0xeba47bc3b1075a 0xec247cc3cf0546 0xdbc20148fb80ae) (w 0x23fe26e851691fb 0x33a225c44b0759 0x1dac097490188ae 0x240e154831a8ed7)) (q (w 0xa62482c4190801 0x10641fe49078832 0x242e24f855c9213 0xc5a486c3870531) (w 0xa8c18a490f8066 0x244e22c80d29223 0xffc48ac04f0759 0x112e22583fe922f))) (q (q (w 0x1ec48cc0ab01a9 0x247617687a09237 0xa6248fc113037d 0xeb2490c3c9079e) (w 0x1514296492380ae 0x249e0868236924b 0xeba494c2ed07fd 0xe0c14c492b9242)) (q (w 0x24be20b8906925b 0x33a498c5450ab9 0x11441d6893380ae 0xc4406949358892) (w 0x24e60908484926f 0xeaa49dc45101a1 0x166c28c493d861a 0x25062cb8592927f))))))) (q (q (q (q (q (q (w 0x12524a1c4dd0a25 0xcec3f34945825a 0x251e019831a8fcf 0x8324a4c33f0629) (w 0x33c02a894b8ed6 0x1bca4a7c079129b 0x157a4a8c6cd086e 0x170a4a9c53d0a86)) (q (w 0x16ae14680050b56 0x155249cc49f1271 0x10dc37e495583e2 0x166c49c49578dae) (w 0xd2e1a5829892b3 0x256e34284370d01 0x257631184370c4d 0x1b1a4afc1d70419))) (q (q (w 0x25863ef86c9086a 0x1b324b1c1a50315 0x94a4b2c6e10872 0x1f5c085496783ae) (w 0x25a62a185908faf 0x25ae30284390c05 0x25b633284390ccd 0x25be37384390da5)) (q (w 0x25c634e84350d3d 0x25ce36d80990c85 0x1bd24bac59f04f9 0x19a24bbc6e3086a) (w 0x189a4bcc667086a 0x1be24bdc625086a 0x11a24bec6e7086a 0x10cc335446988ea)))) (q (q (q (w 0xae4155497f8cca 0x109c14a84289303 0x260e1998446884f 0x14e24c2c36f0759) (w 0xda41ff8987871a 0x262e12b87d09313 0xc524c6c0f51009 0x19943f3898f85b2)) (q (w 0x19bc2338671053e 0xef422149918536 0xe242aa49938b2e 0x100a4cac53d075a) (w 0x75c2a049299252 0x2666248846a932f 0xfca4cdc42f0b41 0xadc24c499d86ba))) (q (q (w 0xf441d6499f8582 0x268e16e83fc9343 0x16824d2c0ad049d 0x133c12949a78ec6) (w 0x26ae05684031353 0x26b627b8325060d 0x15cc27984dd0985 0x26c615e8010935f)) (q (w 0xd642d549b3828a 0xf7c1ed829886b3 0xd161a2834a8b57 0xd2e0f381f10499) (w 0x1124dac0ef0f1d 0xaa41d840458022 0x15d420483f4936f 0x232e46581989373))))) (q (q (q (q (w 0x16824ddc2210ac1 0x3cc06949bd8e96 0x2706036802f137f 0x3424e1c1d70a75) (w 0x13a425d49c58142 0x271e2a8854d0232 0x32a4e4c0690741 0x19c1d040cb81e6)) (q (w 0x273612786609397 0x19ea4e7c40b0885 0x274e2d089d18aea 0x275609484af0929) (w 0x111a4ebc4090885 0x101422149d9864e 0x277619385fa93b7 0x103c12a80c10c71))) (q (q (w 0xe824efc58d0b1e 0x10242c649e1853e 0x279620a844293c7 0x19c44f3c5010b41) (w 0x150c4f1867a93d3 0x173414649eb93a2 0x27b62bb85a08b9b 0x19d24f7c9eb0cd5)) (q (w 0x27ce2d389f18ec2 0xe244fac07d0759 0x27e624f848293ef 0x186a4fdc6750e96) (w 0x76429e49fd80ee 0x1441d649f793ee 0xf2c500c53d13ff 0x136c4f14a038a9a)))) (q (q (q (w 0x281633d85750a86 0x1364503c45d0905 0x2826278849f02ee 0x19ac2d386750e96) (w 0xe241d5829b140a 0x282e33882950cde 0x9e24fdc9fb0ce1 0x9c412c8a0d81d2)) (q (w 0x86433d81db0cc2 0x14f432f83cd0c36 0xc7422243cd9416 0x14f41e689fe941f) (w 0x27dc50186791416 0x169c4fd43cd8cd2 0x24841d5829b13ef 0x14e422e83cd0cd6))) (q (q (w 0x19bc50186791416 0xd521e6c669052a 0xa5421d85a3005e 0xc5418d85a50cd6) (w 0x10242204a03855e 0x215a508c67b1417 0x284242bc6750e96 0xabc18a8843063a)) (q (w 0x252442b4a119406 0x280c33c8a110cd6 0x25e41578315063a 0x19a433884db079a) (w 0x15d421b89a6879b 0x1fc42bc5010cf6 0x16824a4c6710762 0x35c0674a038aea)))))) (q (q (q (q (q (w 0x284e42b86709423 0x140450ac7a70b41 0x19842c184370ce2 0x19aa509ca1303ae) (w 0x284c29e4a178b4a 0x75c50a4a138a9a 0x19ec2ba88571433 0x10dc28089eb0a7a)) (q (w 0x282433a485789b6 0x14042d382950cde 0x19ac33c829f0cca 0x25243338a1310ae) (w 0x19a41e68665055a 0x11744fd43cd8ce2 0xe3402a853c90af 0xf3420183fd1293))) (q (q (w 0x13245028538879b 0x19ac4f98670940b 0x153433c8543140a 0x27ce26485390cd2) (w 0x198432f82710b41 0x28160ed874b03b2 0x19ec504c5750b4e 0x277e2ba89de9427)) (q (w 0x27cc4218a130cd5 0x15342a0866912f2 0xffa4f9c4c90a72 0x27fc4f98a1380aa) (w 0x14e42a08389071a 0x19c21e6c3cd0992 0x35c22149f193e2 0x26411f49f3819e)))) (q (q (q (w 0x3a42214a1b84ba 0x287e18e8440943b 0x19e2510c5a31085 0xa6c2414a2393f2) (w 0x15d42a189e2944b 0x289e071844293c7 0x227a514c9ed0cc1 0x3d40674a2b8782)) (q (w 0x28be10c8560945b 0x1252518c24d0cc1 0x119c08689c70eda 0x13c42d389ee8edb) (w 0xa5426d86690eda 0x119c29c85410cde 0x1544c4476d879a 0x119c2a0876d138f))) (q (q (w 0xab41d543cd879a 0x27be2a1858c8edb 0x17ea519c74b134d 0xabc18a4a35805e) (w 0x28162ba8a04946f 0x27bc29e4a39885e 0x15d427384db1472 0xf3414c867b0812)) (q (w 0x76c0b149ef8cde 0x11742d28a229473 0x19d451c84d91447 0x150251dc74b0ce2) (w 0xc5414d8a3b1446 0x288e3a586710cea 0x19ea50cca19134d 0x199421b8a05940a))))) (q (q (q (q (w 0x13ac4f7866b1446 0xa6417784e705e6 0x81a51dc3cd0cde 0x155408789a7025e) (w 0x28ec29e85a50f72 0xbbc5118665086e 0x139c3a584eb05e6 0xf3414c867b0aea)) (q (w 0x27be4f7866b0cde 0x288e103810f025d 0xbbc4f783fd0cd1 0x19bc1e6829905ea) (w 0x150451c84d893df 0xbbc27589ef08ce 0xf3633783cd0532 0x13ae13582590479))) (q (q (w 0x75c26c8661029a 0x27be1e681c10a6e 0x164c12a82591461 0x27bc4f1853b0996) (w 0x19ec2ba84091466 0x278e335842f09b6 0x27be204842f143d 0x25c05880bf0c71)) (q (w 0xe72058c0d704aa 0x28dc3328a31853e 0x199c2d1884313de 0x139c33d829906ca) (w 0xf341ab866f13c6 0x278e335842f0ce2 0xfc24f7c1d70f4d 0xdb414c4a33885e)))) (q (q (q (w 0xf3433782ef1473 0xdd433449e393c6 0x278e1e689e31477 0x199c3a58431134d) (w 0x28f60568660934f 0x197a51fc5a513c5 0x3fc30d4a2f945e 0x177c2f985c29483)) (q (w 0xca428945c3851a 0x116c30d80ff0bf6 0x25b451883b30782 0xdcc3338a370cca) (w 0x136c17782f505e6 0x1d2c4f183cd06ae 0x28fc33c8675093e 0x28e41e64a3f8ce2))) (q (q (w 0xfc251fc66f147e 0x169c51f4a438596 0x210c22149e393c6 0x29161928440947f) (w 0x1252523c0530411 0x73429d4a498252 0x171c1464a4b8a9e 0x293615584928b8f)) (q (w 0x1dde24987770935 0x19ec29d854313bd 0xbdc02b8059009a 0x136c337829905ea) (w 0xdb44f18467079a 0xf361e68a3b079a 0x15d44efc4091465 0x14f42b283ac93c7)))))))) (q (q (q (q (q (q (q (w 0x280a519c1d900fa 0x1d8c33d842f0e96 0x10bc5014a339466 0x293e1388a3c9477) (w 0x19a4528c0ab1251 0x285c33782991466 0xc9421884409467 0x269e2ba89a694a7)) (q (w 0x28f62d085771479 0x269c3348929149e 0x1d2c33782990862 0x28da4d3c65f0cce) (w 0xa643f38a4f85aa 0x28cc4d38a1694ab 0x242616b8908934f 0x207a4d3c9a70cf5))) (q (q (w 0xc7419c85fb01d6 0x295e33382d5146e 0x82225bc13d096d 0x186c115807313de) (w 0x19942d08a53077a 0x10c433a874b14ae 0x295e2ba84090cce 0x24a452cc0ad0f4d)) (q (w 0x1d2c51e866f0532 0xa6449486670862 0xa6452b86690cde 0x285c4d38a330cde) (w 0x7cc02d49a78cf6 0x2a403d853d132a 0x19bc138866103b6 0x1dc1f541f38b42)))) (q (q (q (w 0x2894138c3ab0762 0x10bc2ba81f30cbe 0x11743358679093e 0x19bc14c82d509a2) (w 0x44c2aa41f3879a 0x2bc02a81630a7a 0x135c0f986691252 0x19bc14c83cd05aa)) (q (w 0x285e2e5828c83e7 0x102433482d707f9 0x1db41d98a45080a 0x19ac0f9866512fe) (w 0x19d433782990ce2 0x186a0f9c9a70e96 0x11745124a338442 0xcd42688315144b))) (q (q (w 0x19d424f874b05aa 0x79c2aa4a3d8ce2 0x19e252bc5390a82 0x295c22e8a5b93f6) (w 0x1fc5174a5d8cde 0x127c52e829b0762 0x186c33886750cf2 0x28f43b683b307a6)) (q (w 0x19bc14c83cd03e6 0x28da0f9c9a70cf2 0x291433282d5143e 0x199c21a88430812) (w 0x199414f8482945f 0xa64517866b14aa 0x19d433c849f0e96 0x269c52b845d0ce2))))) (q (q (q (q (w 0x28be0f986670cde 0x19944b688431489 0xbc420c8a370cd6 0x19a416b83fd080a) (w 0x19bc14c81f3145e 0x9e20f9c9a70cea 0x28be11089a781b6 0x15520f9c1f30cf5)) (q (w 0x75c29e87b91446 0x29762d181f2947b 0x186a51ac0eb1469 0xf1c1d68a5f80e2) (w 0x28d42218a618766 0xb5419b8a37062e 0x19e40f9866f0532 0x19ac204842f14ba))) (q (q (w 0x1f2404e863894c7 0x1f261ca80d701c6 0x1e9a4cdc5011335 0x19944cd8763147a) (w 0x19c42ba866b14c6 0x7cc2d3866f14ba 0x10242224a3d8cf6 0x58c089899494bb)) (q (w 0x168c0578055009e 0x7cc1e684d71252 0x19a4337829905ae 0x23641464995947a) (w 0x28dc4b68a3e91b3 0x18e433580e3132a 0x101420f82f10832 0x19a42d182d707fa)))) (q (q (q (w 0x19bc14c81f3147a 0x26561e589fe83e7 0x28124f7c9ef0ec5 0x26541f689790b46) (w 0x28160f9854d0a7a 0x135c20182491451 0x199414f87409453 0x28a451ec2cb05b2)) (q (w 0x153429e89ef0cf6 0x1d2c4ca86670862 0x16942d1866b0cea 0x19c41e68a050cd2) (w 0x26560f9854d0a7a 0x28162c1809907e9 0x156a51fc40914a5 0x13842894a538782))) (q (q (w 0x25b41e4876c94c7 0x27bc4cd497f92fe 0x19e414f89f70cd6 0x266e2ba86670ce2) (w 0x28da4fbc051019d 0x53411e4a65863a 0x2744f94a6789ae 0x226446d861b00da)) (q (w 0x199c21481d90cbe 0x10a64f7866b0382 0x236e31c80e313ad 0x27ce30d80e913ad) (w 0x10a41c988db00c6 0x282433584091086 0x265433c81f3052a 0xe4e33d853d07da)))))) (q (q (q (q (q (w 0x33a214c2db09a1 0x1d8c07a80730152 0x294c30d48db8f4e 0x1d2c24f85a111b6) (w 0x265433c85a70cea 0x19ec2ba85430ce2 0x13940b7859094a7 0xa342e585dd0bd2)) (q (w 0x28fc2208323063e 0x12f433686630cca 0x16422e5c4090aea 0x15d422189b90162) (w 0xb2c53240b18812 0x172c20480b10882 0x294c335884313d6 0x150c1c8838d0cf6))) (q (q (w 0x26540f983790726 0x3ac4eb43938cce 0x19ac1f489c10bf6 0xecc4cd86651412) (w 0x14e429e845d0cf6 0x26540f983930712 0xfa603f87628727 0xa6c4ff88570a81)) (q (w 0x7cc2d383c90756 0x27ca2e5c9950cf2 0x19bc50083b307ae 0x172c33581f3052a) (w 0x8844fe48578726 0x29842af899b9132 0x215c2a18389075a 0x19e40f985cb0cd6)))) (q (q (q (w 0xe4e33d8393132a 0x16842bb81db0cc1 0x299c33045cb8a02 0x100c41785950492) (w 0xb6420e84d71452 0x27bc2e586650ee6 0xf3429e81c10cf6 0xe4c334867103e6)) (q (w 0x15dc4d5866090af 0x19ec2e585a10a82 0x19a452c86710a02 0xffc3b986650726) (w 0x19a40f98857071a 0x105c33543938726 0x199c4bc84310ee6 0x19bc02888f48b97))) (q (q (w 0x215e4bf85cb052a 0x10bc33482d91181 0x127c51249c18cd6 0x215c33a83ab0a82) (w 0x172c4e085a70792 0x7cc1c9859b12fe 0x7ce33889950cf2 0x25121c9ca3d0805)) (q (w 0x58c0ec810d0976 0x150429c854d03b6 0x295a42bc66f0b4e 0x119c33788570b4a) (w 0x215e1e681f31032 0xb6c4bfc9c70a81 0x210c0584995852a 0x2c621785390a86))))) (q (q (q (q (w 0x2c44e0c2a90755 0x19ec4ca82d90cd2 0xe241c8838d0a9a 0x119c26882cb0a72) (w 0x215c33581f3079a 0x1ddc14d87408163 0xe4633286750cde 0x15942b189ff1499)) (q (w 0xe462a085390722 0xb541c885a314ad 0x215c33580b10532 0x119c26882cb0cde) (w 0x9e2058c3cd03e6 0xa6c18441f38442 0x215e10a827c8723 0x236c30d83c11375))) (q (q (w 0x169c33c8675093e 0x265633888db8b4a 0x15d44bc85a71379 0x199c4ca867b0cd2) (w 0x26ee09d8010932b 0x1ed22a9c47b0aa5 0x11ec3dc47b588ee 0x155623d85548f73)) (q (w 0x13c225dc4770975 0x11dc25c44f188f2 0x25561c689548973 0x12a20abc10502ad) (w 0x15dc12d44a988e2 0xb4614182d084b7 0x562167c283059d 0x41c0e34159820a)))) (q (q (q (w 0x40e0818122820f 0xd82091c47309c9 0xa141af41c7850a 0xa8614082a086bf) (w 0x11821b0c10908c5 0x42423244618212 0x118e03888388213 0x1eda232c42f1371)) (q (w 0x13d43a4447384d6 0x416082815089cb 0x111a0a8c4310741 0x10bc4eb47498866) (w 0xd6614283588f6f 0x272241cc42f07e5 0x16b400249b9877a 0x16b62d8810a800b))) (q (q (w 0x42a2d8c5b30215 0x1714146410b8b6a 0xa362e4828c8b67 0x141a2dac5eb0a0d) (w 0x17cc2ef45078bde 0x17262f985ce8b8b 0x174a2dcc5f30b71 0x17d42d945cf8bea)) (q (w 0x174e2f885e08b67 0x171a2d8c5f10b61 0x17b414645c78be2 0x162ee8004851b) (w 0x16f22eec5dd142d 0xa1c1b045bd8b82 0x1186143846086c3 0xd82084c2870211))))))) (q (q (q (q (q (q (w 0x11bc230436188de 0x426237810888c3 0x1ed2236c47508d9 0x11ec4aa446f827a) (w 0x177e3f087e28b83 0x26522f0c4331359 0x2c414c836506d2 0x236c33345eb8cde)) (q (w 0x17b41f4894a8bdb 0x17b633889ef0ec6 0x2954332850113a6 0xa54338866f12f2) (w 0x13922f7c6690bd6 0xc522f8c31d068e 0xdcc05845f38536 0x296a2f7c5ef0beb))) (q (q (w 0x134422e85a70b4a 0x199c268899105ae 0xf342f7836f05ae 0x17ae2f582950162) (w 0x7c40b18057049d 0x16429d85550226 0x19bc51c82950b4a 0xf3423388190162)) (q (w 0x3d430d45eb8bd6 0x1ed627d85a08bdf 0x25e43d9899b0ab9 0x150c4f7849f0b42) (w 0x150429c86750cf2 0x13ec23485a70b4a 0x15fc33782990ce2 0x1ece2f586730cd2)))) (q (q (q (w 0xe144bc8a190a75 0x19a42bf87b306ca 0x19cc33884fb08d2 0x1ece33782990bd6) (w 0xa643d9836912fd 0x1ece2f584690cde 0x1f5a3f0c57f0b41 0x252a250c4a10946)) (q (w 0x5cc0b247e380a6 0x2556129824f11b7 0x9643e8497f80ae 0x16841b98978932b) (w 0x15fc2d28a570bda 0x13ec234866f0cd2 0xa542f586730ce2 0x1a41cf45ed8f66))) (q (q (w 0x27bc4aa87a6935b 0xb4c51b49c794b2 0x27244b685a09393 0x15cc1b785f1138e) (w 0x19ec52b86750cf2 0xa542f685a70b4a 0x13ec234866f0f66 0x17b62f586730ce2)) (q (w 0x15022f8c383130d 0x1f823d9c53b070a 0x21042d0498789fa 0x274e27e85a09393) (w 0x19924f5c2df0629 0x1f8433949f39382 0x268c33447e19082 0x19944b6843706ca))))) (q (q (q (q (w 0xda41b2897893fb 0x108441785929403 0x13742b98a09880a 0x26bc33d4a178cf6) (w 0x1eca512c6750ce6 0x289422e8a299432 0x19cc33d85731082 0x285c4d18669059a)) (q (w 0xa642d386750cca 0x28f62f586730cde 0x19cc33a845d135d 0xda433482cd1452) (w 0x199433d85731082 0x28f42f586730b4e 0x19ea514c66f0532 0xd044764a099412))) (q (q (w 0x31c10648ed863a 0x116c18a83170922 0x117451282cb11da 0x21044f787630a82) (w 0x19d4339867b09ba 0x289613085ae91db 0x137450488ed0b41 0x19cc33d85730cea)) (q (w 0x14f2476c5a71082 0x210447683891432 0x169c339867b0ae6 0x20bc13d48ed86da) (w 0x28a250cc73f1413 0x19bc14c85ed11da 0x285c4fe48ed8bd6 0x27044bc49fd8ce6)))) (q (q (q (w 0x25e250bc387082e 0xf244e04a298f42 0x28044fe8a171452 0x17ac2d3867511da) (w 0x23b633782990bda 0x14f24fec9d30ce5 0x1cfc3b24a0192fe 0x11c05e4a178c36)) (q (w 0x25fc3d34047819e 0x44c0b2834a817b 0x27bc05e853d0aaa 0xa542f585a50f4e) (w 0x98c13d40bd91da 0xb343ed866493df 0x17ac3f04a3d8596 0x157a05ec5a7017a))) (q (q (w 0x1e41044a3f8442 0x1dd252ac1d914a7 0x17ac4e34a5b8382 0x29962b985a0938f) (w 0x2f433489c70b41 0x19ec2b985a71082 0x272205ec5eb0ce6 0xbac1fe45eb8ae6)) (q (w 0x299e1b983b0938f 0x1994534c2a900f6 0x29ae3348979086e 0x25b4169837507f9) (w 0x29b41b78a5094db 0x23b405e8a6b0832 0x20bc2c840bd8bda 0x23b603980908bdb)))))) (q (q (q (q (q (w 0x108433d84050bd9 0x151420b86690af6 0x19bc14c867b0cee 0x14b22f6c679017a) (w 0x10dc4f94a5188ba 0x17b24f9c66912f2 0x2641f945ed8b4a 0x29b62bd85a094d7)) (q (w 0x103c537c2630b21 0x19e4538c5450af6 0x29d603c80ce94e7 0x29de3d38763013e) (w 0x13dc53986390b42 0x19ec33a857b0cca 0x2fa53cc0bd0cee 0x88412a861b00c6))) (q (q (w 0x198205fc27d04f6 0x9ec05f8259013e 0x83c4768898817f 0x18c4c6866108e6) (w 0x19ec05f80e50c36 0x29dc22d83410bf6 0xd0439f8a730c72 0x19bc14c845b14f2)) (q (w 0x19dc33d86750bda 0x17ba031c679017a 0x3dc39f827f0442 0x18c06b80f1105e) (w 0x285a031c6750cf2 0x24dc1d740bf81f6 0x17be0bb84f081f7 0x23b6268889989b2)))) (q (q (q (w 0x213a49bc4f70b41 0xecc33c867b0442 0xa6403183db0c36 0x18e05e86770cde) (w 0x19c21edc2210f79 0x169c0314a179462 0x48c2ee85e880c7 0x28c2539c16f0bd3)) (q (w 0xdac1ff4a3186ba 0x19bc14c8a5914ef 0x15143b04a598bda 0x18c52c866894f3) (w 0x29ee1ab839c94b3 0x9f253ec5790b41 0x13cc2d04a7f841e 0x2a0e1b189169503))) (q (q (w 0x15c4542c9370ce9 0x2722543c0bd0cee 0x19941b585710ee6 0x19bc14c867b150e) (w 0x19a405e86770bda 0x24a031ca5900c6 0x169c0314a59801e 0x2a1e2be85a080c7)) (q (w 0xeb433d899b1261 0x25e44f98671093e 0x25e41b385a70cea 0x25e6110875a9263) (w 0x19cc41784dd0b1d 0x165c1ff85cb0142 0x15141b5896d0cf6 0x169c541867b0cea))))) (q (q (q (q (w 0x28a22e5c6771262 0x18c2e583c90702 0x17b43378299017a 0x103c43e40638cf2) (w 0x138c27087d68b97 0x138e072827c89c3 0xb6447645ed8442 0x23b612b827a90fb)) (q (w 0x1f8a031c5a500c5 0x15ec49b47e380b2 0x3f406b80be9263 0x25b60e0824e817f) (w 0x11024cdc66f0231 0x27ce2d083f105fa 0x27ca09ac1350951 0x1d41d644a986ba))) (q (q (w 0x2a0e22e85329453 0x2062544c35707e1 0x15d45424a8b829a 0x2a3e3e4861a951b) (w 0x2a461d780530755 0x16343fc816f0245 0xa9c25684928247 0x171c2f3812282df)) (q (w 0x198c336831f0247 0x1f242a2844509fa 0xf0c1e3861b0cf6 0x24c433c8843078a) (w 0x1dc09645e794da 0x24c60748a8e8f93 0x12a43338a8f8886 0x102433d44a98bce)))) (q (q (q (w 0x19ea254c4a90bcf 0x119c0b74a8d951a 0xeba54ac9e91527 0x17d433b4a9780ea) (w 0x19cc54a89d30ce6 0x210c546867713a6 0x119c52b45f58952 0xf3414889e9151b)) (q (w 0xd5c25486770cde 0x2a564fe85f513e6 0x10a44f384670ce1 0xfb417d80b1051e) (w 0x27f44f983570cee 0x12a62fa84a9152a 0x12a22fac46709a1 0x71c1ce44a98bce))) (q (q (w 0xf34256875e838f 0xa6c53d8a568bcf 0x19bc1e685e70522 0x19cc23388430cce) (w 0x23640e349f389fa 0xa3246cc3010646 0xd5c2ed80b10562 0x198c336839d038e)) (q (w 0xda405841c78cee 0x295a2edc66f0532 0xb5c2ed829106ea 0x19bc23389f30bea) (w 0x157a4f9c4fd0ce6 0x16cc2f2855b026a 0x179605283fe826b 0x2a661ce8a9586ae))))))))) (q (q (q (q (q (q (q (q (w 0x19b454c829d0269 0x23141ff429d8cc6 0x199c202829c9533 0x151420985091086) (w 0x105431c86790cee 0x168433489f30cf6 0xa7625489e70ce2 0xa7614e84110cf5)) (q (w 0x7040fb82090cbd 0x7de10780670a62 0x14b214ec29d1509 0x151409a435f86be) (w 0xdbc54980b093e7 0xb5c1eb89149527 0x2a6e33783fd07fe 0x2a7627382d709a1))) (q (q (w 0xa6416b80a10801 0x27cc15885e506c6 0x19bc20a84130c72 0x19dc20286630cda) (w 0x19d427e86731526 0x19a4280867109ee 0x12a433c867b0822 0x5c16842b1853a)) (q (w 0x168200bc3090606 0xdc454d42b18562 0x19a42d084fd0ce6 0xa741e3861b080a) (w 0xa7633c82b10952 0xe72158c36f122d 0xc8c18f89f306b6 0x19ec22085010602)))) (q (q (q (w 0x168433c86630cda 0xb4614e89370cce 0x4d20fbc1f7073d 0x4d618f83230a02) (w 0x4d41bc8a7b1519 0x152446c41358602 0x19b4337831f026a 0x19ec33386790cc6)) (q (w 0x19dc49b84fd0ce6 0x12a4280867105a2 0xb4616b85da826b 0x4d614e81350881) (w 0x168218fc29b14f5 0x9642c84135826a 0x2a3414880b08647 0xa74547435b8cde))) (q (q (w 0xb141d54135826a 0x236605882a70ebe 0xb8c14c8a5102dd 0x29841ab83630246) (w 0x198c336866f097a 0x142433483c3078a 0x27a433b89fd0a8a 0x245c1b78a60922f)) (q (w 0x12a43348843053a 0x4d633d8679026a 0x2a1214ec54510cd 0x15c433d4135826a) (w 0x219e09a86770953 0xf340bb828f09e1 0x245e23385f509b2 0xdd42338a130a81))))) (q (q (q (q (w 0x179c48b493790ce 0xd6c1fc831f0bea 0x125218fc8430cce 0x24da2f3c49b0576) (w 0x111a18fc867063e 0x83c13c4937864a 0x19cc2b9867a93e7 0x19ea18fc135063e)) (q (w 0x22743308a138aee 0x272c0674a51826a 0x3bc4ee87489397 0x19c414f89cb01ae) (w 0x29c3338843063e 0x2c41478291085a 0x294443385730ce6 0x19ec2bb86610876))) (q (q (w 0x7c42aa49cb826a 0xa7c53d89ca93bb 0x210c333831f0ce2 0x272e4e88668863f) (w 0x227218fc135063e 0x15f433089d186e2 0x294618f81350cee 0x2c415c804f0761)) (q (w 0x2272530c5810ce6 0xffc530866106de 0x4d4528836f0562 0x76c1294a51863e) (w 0x23f4547c4cf14c3 0xa4452b842d014e 0x15cc33980b1051e 0xdbc21d866f0cf6)))) (q (q (q (w 0x2944509866110ce 0x4d44e5831f026a 0xc7e0e8853a826b 0x2422433c05d00b5) (w 0x272e20c82d711d2 0x13c509c0550411 0x6b410f847294a3 0x1446288855c9527)) (q (w 0x245c1ad82cb1511 0x4d42d3866a86b7 0x25fe02c897e9537 0x28be31c882f145d) (w 0x17ec31c80df1431 0x28645178a409433 0x290626e86729433 0x290254fc75f0ce1))) (q (q (w 0x1cfc33885170ebe 0xd3416082b709ca 0x13c2272c0bd063a 0x2fc50c473f82be) (w 0x290654d8a849433 0x19bc48b83f91519 0x28cc1d985609543 0xdd45464a3387be)) (q (w 0x116a551c2910cde 0x19c424f8a3309ca 0x2f42ca86791546 0x15cc3398a9b0cea) (w 0x15d433485710cee 0x4d43358a410cf6 0x28bc4c6861a89cb 0x1cfc2684a338836)))))) (q (q (q (q (q (w 0x28cc272473f89b2 0x19842ba86690cf2 0x19ac33d8a410aee 0xc8453144e5826a) (w 0x19ac50c86788643 0x139454d8675026a 0x139615b8a90826b 0x116a520c2a71521)) (q (w 0x280c3344a199432 0x15c16e840094c7 0x75c1034a9b9346 0x2a9620a84449547) (w 0x2a1654285a30269 0x107e20f841d0531 0x134426c82f50bdd 0x2a9e19284448bdf))) (q (q (w 0x174600b85d10ff9 0x2aa605080ef1531 0xe42555c5a30ce9 0xe4606a83af0052) (w 0x12a633b84a91509 0x13423bdc3810ef5 0xf2c14c4aad89ce 0x12c42494aaf87aa)) (q (w 0x124c15c8a4c9563 0xf8c1ee82989567 0xe1c178874487bb 0x2ad601380408e8b) (w 0x154a55bc1d50419 0xa540314ab983e2 0x13dc4134abb8522 0x2af62d088278a02)))) (q (q (q (w 0xae455983a50161 0xeaa559c75f08ce 0x2afe1b780b10576 0xb4625882d1122d) (w 0x764560c3750a81 0x170e2e183609587 0x2b1620082cb135d 0x93a563c2f10531)) (q (w 0x2af409a4ac983ae 0x2acc4f44abd8aea 0x2af44fe84a905f6 0x15cc4e949e98aea) (w 0xf5405889d38ce6 0x27a4334813506de 0x17d450b49fd8952 0xf342ed835705ae))) (q (q (w 0x19ca1e6c6690162 0x209c1e685db94ca 0x27a41d98135058a 0xf364fe86670952) (w 0x198453d80ad0725 0xecc33589e70aee 0x19c414f89e90cd2 0xbec25483cd1566)) (q (w 0x14f21c9c9fd0cce 0x2aaa1e6c54f03a2 0x19ec4e981350726 0x209e27b8aaa8727) (w 0x274e33d81351406 0x279e14d829f153d 0x71c2ea83b90b8d 0x19b425e89e7002e))))) (q (q (q (q (w 0x71a00bc5290cc6 0x14a44f38017087a 0xed419085d0802f 0x19c414f8a450772) (w 0x19b4284832505a2 0x1274413867b0cc6 0x19cc3348abf0cce 0x71c2c38512838f)) (q (w 0x12742d18675064a 0x71e33d8573104e 0x23f4168ca8f0a81 0xc861b7891503b6) (w 0x38c31c80a701a1 0xc24014844501ae 0x199c41389e7064a 0x19cc2bb86610642))) (q (q (w 0x71c334867b0ae6 0xe4c33589d3150a 0x4d455581350952 0x104441380168643) (w 0x101415886670826 0x15cc33986690642 0x274c54281c70cf6 0x12a409a866b0726)) (q (w 0x14e402c853a802f 0xc8606b827c838f 0xe4e08485c50b59 0x5e09a85a5002d) (w 0x34209ac2cb0be5 0xfc2254c02f01de 0xecc09ac39d026a 0x161e2f788ea8a27)))) (q (q (q (w 0x34a2e8c2a90925 0x17ec01785f380f6 0x342413c0d701ce 0x17ec05089d3805e) (w 0x35c06e80e70c72 0x279e1ae839c81bb 0x27a618a82b9146d 0x110a4fec3810ee5)) (q (w 0x144a413c61b104e 0xb4c4754513943e 0xecc49887b6942f 0x199c1ae8512948b) (w 0xecc00b8665148a 0x2aa2289c6770ae2 0x18e42fd83e3083e 0x37407180eb0c36))) (q (q (w 0x144c33484430cde 0x5c33283b30cf6 0x1ec41b40dd8cd6 0x20de0bb81628a27) (w 0xcbc2e385470a59 0x173c2e985b508c2 0xb9400d82cf0baa 0x198c33683f107e6)) (q (w 0xe143b9401b8af6 0xef44d6432f871a 0x171e2bc87b48a8f 0x26f42e7c2a91521) (w 0x168c06e80170cca 0x37633b867b0ae2 0x3ac31c89b50bf5 0x11122e9ca3501c6))))))) (q (q (q (q (q (q (w 0x199418b8a350036 0x12f4416835d002e 0x19ec2b88a430cf6 0x168c4e4847d06ba) (w 0x111200dc67b0ae2 0x6c18e86650ba6 0x1d2c416401b802e 0x19a406e86670036)) (q (w 0x19dc33d85a30cd6 0x37616c85868037 0x143c475841f1411 0x174c15285a1088a) (w 0x199433782d9062a 0x15c42d18675002e 0x174c50786770cf6 0x6c4e480dd08d6))) (q (q (w 0x19942d1867b0ae2 0x6e33b866b002e 0x10022eac1f1049d 0xf5c413466d883e) (w 0x199433787db05aa 0xa82413c3b3002e 0x1e1cf839d000e 0x29b209ac35d0269)) (q (w 0xa8c54842a18e96 0x27f61c389fc935b 0x173a504c2a50629 0x209e00b8665104e) (w 0xecc1e38a5f075d 0xaa4413831d0882 0x19e433580170cca 0x19a41508a458036)))) (q (q (q (w 0x283c41342a18cee 0xb5455648279262 0x283c2318298941f 0xecc1e389ad0c36) (w 0x24c4413846b0886 0x5c332866f0542 0xa8600d86790cd6 0x13640bb88c302c5)) (q (w 0x291423582d909a2 0xa8600b86650542 0x5c332857b0269 0xb644748772904f) (w 0xc5c51a844291d3 0x19dc413866905b2 0x287c33380170cca 0x6c33582a11086))) (q (q (w 0xa5454482708543 0x28f416282df025a 0x186a138c5cf0fb6 0xecc1e383af0f92) (w 0xd8c03e89b68f93 0xb141698299025a 0x4f433785cf0fb6 0x1fe62a287f8904f)) (q (w 0x4f4339857904e1 0x19a4154849b0ba2 0x1484160877684e3 0x24c441382709263) (w 0x19bc15485d10936 0x209e2e9844284e3 0x24c642180170cca 0x19ac00b866504e2))))) (q (q (q (q (w 0x19dc150846d0036 0x9c63da86708037 0xa8433985790036 0x6b42d7401b8cee) (w 0xb2c18b42a18352 0x28d615180b0943f 0xa9451cca390161 0x12c451c4a3d8cde)) (q (w 0x245c16a8a3d0ebe 0x209c3354a398cde 0x19ca413c0170cca 0xb6448b45eb8bd6) (w 0xa44052842c922f 0x2c43b98403051e 0x100a058c36f05b2 0xdcc46c4a3d86ea))) (q (q (w 0x19cc48b866891b3 0x245e33d85730aea 0x19e448b8a391391 0x27d248bc0170cca) (w 0x153429c49f586e6 0x28d651a83aa8a9b 0x199433380b114c5 0x2c633d801b002e)) (q (w 0x28e61ba80af0805 0x15d4330866905b2 0x19ec48b89bd0aee 0x176c00b86650036) (w 0x6c33d89170e96 0x19a446c87e0922f 0x155c42182a90e7a 0x1f8600b86650766)))) (q (q (q (w 0x1f843a583bb0161 0x19ac00d8827122e 0x1f843a5867b0bb6 0x245c335801b104e) (w 0x176e16a87568163 0x19aa3abc3731469 0xe9418a47e18886 0x210e16a8314904f)) (q (w 0x2442451c3371145 0xdcc1d648d9867a 0x19cc2b987b49223 0x245e1478a4e8f6b) (w 0x2c605885a30cf1 0xf9251ac2df0fb5 0x1f821f2c28f052a 0x174c33547e18766))) (q (q (w 0x174e00b86650fc2 0x173c33887570f69 0x1d5e33d80170cca 0x8223dac5571261) (w 0x1d5c3da47e180e6 0x2c400d866b0ba6 0x2c6176892c8037 0x15d42d0835b0e95)) (q (w 0x174e4e4835b8cf6 0x20b23abc1c10a65 0x12ac2e847b59082 0x126c25787c8925b) (w 0x23a23e4c2a90ba2 0x6c2048669080a 0x24c600b86650cd6 0x1ed633d86770f6a)))))) (q (q (q (q (q (w 0x127433c85450ab5 0x15c413885d1125a 0x199433386730cf6 0x1f2433c4a45802e) (w 0x199c5228271125a 0x15c400b86650cd6 0x7da138c6730cf6 0x18e4202855f152a)) (q (w 0x15c42048669082a 0x19e4335801b0a8a 0x24c423682710b46 0x288433b87b50cf6) (w 0x24c42368271072a 0x19ec33b866b0f6a 0x9c61ba83fe83ef 0x18e420287b5814a))) (q (q (w 0x19ec2048669082a 0x6e0fb866b0036 0x26da0fbc0531381 0x1dda3e4c057009e) (w 0x2ac2496c493058a 0xbcc14c4931854a 0x29161ae839e9443 0x2a5a3c1c35d0f05)) (q (w 0x27406643d787ae 0x2aec3f38134949f 0x19bc00b86650036 0xd6c4f541358aea) (w 0xb544208a6c86b7 0xae405e80630cee 0x2aec3f387ad062e 0x169c33780170cca)))) (q (q (q (w 0x1f9c22d802f0036 0x199407e866f1576 0x17aa3d6c01b002e 0x1eb433485eb91d2) (w 0x169c33d80170cca 0x9644e647ad8036 0x13c028859104aa 0x186c02e800b011e)) (q (w 0x26b433381350782 0x3f400b86650a8a 0x3f633485750036 0x19da09ac1db049d) (w 0x19e42d380fd0ba6 0x18c22484050b4a 0x106c33485750846 0x3f633d801b0f5a))) (q (q (w 0x227a2e9ca430629 0xb5442047ad8a8a 0x248441689cd8fb6 0x5c3328abb0fce) (w 0x290e00d85a70cde 0x1ddc18a82d508d9 0x1e0e2948783051e 0x1e0c2d58a3f0c35)) (q (w 0xecc4f88a430cce 0x5c3328abb0fce 0x19e42a285a70cde 0x174a3c1c01b0b4a) (w 0x199400d8abb0fce 0x19a42ba866f002e 0xd74501874b054a 0x108c03189ad0cce))))) (q (q (q (q (w 0x1f9c3c1845b080a 0x19bc00b86651576 0x174e334801b0b4e 0x19e41ef85ed0c35) (w 0xd6a2f6c01b017a 0x17b422d8405051e 0x17ec2d388e50cd2 0x19ec2e98677017a)) (q (w 0x19bc55d87e701fa 0x6c2d280170cca 0x3f415289bc81fb 0x19942e98677017a) (w 0x15d400d85a7002e 0x19d405f867b0cd2 0x6c2d286790b4e 0x2fc20d85ea817f))) (q (q (w 0x5c332801b0b4e 0x103c2c840bf8cf6 0x20bc2b886390cd2 0x169433c8545017e) (w 0x11aa07ec67b0036 0xc542f78063054a 0x272447482d90832 0x14a42b885a701fa)) (q (w 0x199400d8abb0fce 0x18e33d866f002e 0x21f422e899113f5 0x28bc30d40fd9542) (w 0x19dc05e80bf07be 0x6c2d2867900c6 0x1f9c2158a1886b7 0x19bc00b86651576)))) (q (q (q (w 0x18c33b80bd051e 0x169433c85a70cea 0x2fe1ad80bf0036 0x23a21efc2a30e79) (w 0x169c1478abb01fa 0xf7c33385a50cf2 0x6c05e835b017e 0x5c33280630cee)) (q (w 0x18e00d85a71392 0x19843348a3311d1 0x15cc2bb85750ce6 0x6c2d2867900c6) (w 0x5e33d80170cca 0x121200dc07301a5 0xbc069406388ba 0x3f60a684c4817f))) (q (q (w 0xd6e2a5854909c1 0x1dda1efc3bd0ccd 0x44c278442b88ce 0x10c422145d38aaa) (w 0x17b6036861c8bd7 0x26ac2a045fb81d2 0x1a144ed83fe8ccb 0x18741de86970f6e)) (q (w 0x14c03d806d0d06 0x10ec064802f1136 0x102434b46738bf6 0x1a5c0f085908f07) (w 0x1a0c2df835d020e 0xd5c1bd8a29051a 0x8fc1fa83f305ca 0xacc1d986890cfe)))))))) (q (q (q (q (q (q (q (w 0x17ec43641078132 0x78606b80e30c76 0x3b4146c09d1005 0x19f4056868485cb) (w 0x6221bdc5770aea 0x10e42d043f3829a 0x60417d80348b7f 0x17b406745fb806e)) (q (w 0x16822f6c0d701ca 0x20be055837b0fd2 0x1a3c34982d91479 0x15d42b985710d0a) (w 0x127c249868c9323 0x130c28a845d093a 0xb64189868f09ba 0x16843f488ef0596))) (q (q (w 0x1a54348882f1322 0xe542d285a70d2e 0x17ec34081a104de 0x1874172863a8987) (w 0x1fa622283bd082a 0x9bc417c9910b41 0x1a1c21885fb0d02 0x19f22fdc6970986)) (q (w 0x274054863b1316 0x130c34381e10bf6 0x9bc2d044c38342 0x19f42c184390bf7) (w 0x23be05580a90d0a 0x3bc4c8c9e50c75 0x78433980cf137b 0x168c34387f30d2e)))) (q (q (q (w 0x1a0421c83950b4e 0xef422349c9805e 0xc9406780f30c3a 0x1a4421c81e10ce6) (w 0xbc34088ef1392 0x1a4a339c4c30bfa 0x15c44e4c5430a7a 0xf0411085a10abe)) (q (w 0x1b402980510c3a 0x3dc34b8695019e 0x23bc33986870b4a 0x17f401786810872) (w 0x2642261c26f0986 0x9f4110861d05ca 0x1a543f981a103c2 0x168c2fe86870d2e))) (q (q (w 0x1a04348802f0b4e 0x130c2cd850509f2 0x2982261c39504de 0x23be349867382c2) (w 0x1fcc19381e1088d 0x1a442d385a30d0e 0x1f3c21c839509ee 0x130c32f802d0bfa)) (q (w 0x19f4477868e93e3 0x15dc2b9857106f6 0x197c3e786970b7e 0x1fa22dfc9f10986) (w 0x169434886870666 0x17b43e784390b46 0x17f42df879b0152 0x1fa6261865f005a))))) (q (q (q (q (w 0x1fcc1e0898d0c39 0x1e6c1ca87e90d2a 0x3c406747e98b7e 0x98c127863b00a2) (w 0x6bc110827f04aa 0x169c4c686910c3a 0x1fce3cd80a90bda 0x1a543f989d90d0d)) (q (w 0x1e6c05485ed0872 0x1a444c186868fe7 0x1fa43f985a30b4a 0x2a42f687cf0872) (w 0xb42fe85bf0f36 0x130e34b84c30cbe 0x16fe27b84f90f9d 0xc9c0f0859b088d))) (q (q (w 0x169c343802d0bfa 0x197c3e785bf0d22 0x151420481228bdb 0xa64349868505c6) (w 0xa9c1b3837306e2 0xf141e183af075a 0x1a3403d85ed0766 0x1a2c3e784fd0a02)) (q (w 0x130c34186890cfe 0x168c34a86970b2a 0x16fc34885a70d0e 0xdc44eb86848247) (w 0x1ec2e789b70766 0x141428186810d1a 0x1a1c34b81e10246 0x166c2df86910b4e)))) (q (q (q (w 0x20ba091c4c30d06 0x20443db86850156 0xdc01a82fb0246 0x27431d42e38302) (w 0x16fe06b80e1019e 0xdc41d883130805 0x10bc34280ab0bdb 0xdc01a85bf05c6)) (q (w 0x130c341807b0302 0x1a26110869485c7 0x26f4067809d1321 0x17f4017889b03c2) (w 0x130c341807b05c6 0x16820f0c6970876 0x48c01a82fb1022 0x1a142bd842f0302))) (q (q (w 0xeb41b9869306e2 0x130c341807b0766 0x2a9c348412383c2 0xf1c20586950b46) (w 0x3bc340861d0c76 0x10bc091802f01e6 0xdc4067868501ae 0x7841d983ad00ae)) (q (w 0x48e261868300f6 0xdc43498a710d09 0x3c41d6863b06e6 0x1a5c03d80cf1202) (w 0x16420f0c5a50d2a 0x103c171ca711392 0xdec31d868504c6 0x274055805500ae)))))) (q (q (q (q (q (w 0x169434b869503c2 0x130c34181230d0e 0x1fa620584448247 0x10cc1d683b3088d) (w 0x20be0b082528fe7 0xdc434287830889 0x10cc19385bf0fe6 0x1ec01685fd0f9e)) (q (w 0x130c34181230cbe 0x130c0f086828b7f 0x26520f0c5bf0d0e 0x2a431d867d01be) (w 0x1a440d781e1013a 0x16fc34385a70d2e 0x48c32f802d0bfa 0x7861e387b68247))) (q (q (w 0x1a5a261c46709b1 0xeb434145bf881e 0x16fc51383b3077a 0x2ac02b8685085e) (w 0x3cc30e87af0d0e 0x13c06980ef0c76 0x1a123c1c5fd0246 0x11123f9c42f0156)) (q (w 0x160c12b8443020e 0x1a1433e879b0b7e 0x2ac054863b0202 0x10ec3c18037013a) (w 0xef42f541078fe6 0x48c083878e8bd7 0x129425384e0820f 0x1fce27988fe89c3)))) (q (q (q (w 0x1a5c05689950cf9 0x1e0c2d38691035e 0x9ea44dc1070d0e 0x23fe13188ef835e) (w 0x98c02a805705c5 0x1a5404e863b0b7e 0x1a1c34b837b0b4a 0x41e44d8685020e)) (q (w 0x41c04e80df0c75 0x1ec34141078f06 0x10c422342e38862 0x6bc13f437b877a) (w 0x18ec30e82630442 0x1a5c34a86910bfa 0x169c07b80f101ea 0x41c06880d70b4a))) (q (q (w 0x1e8434245bf8246 0x16fc34384050812 0x48c08380d500a6 0x1a0a3c1c6970886) (w 0x1b403d861d077a 0x260e2bb867c9137 0x48c08382e301a9 0x220a171c5bf0d0e)) (q (w 0x226c3c148838ae6 0x41c06880d701aa 0xb8c2df86870246 0x16fe448819485c7) (w 0x9e23c1c1a304f5 0x16b244dc21b04be 0xa624c8c19d033e 0x289a4dec4230842))))) (q (q (q (q (w 0xb543ac49c98816 0x9440f282528eb3 0x27ee345811893e3 0x17f250cc5a70d21) (w 0x14043404a2f864e 0xe241c085389467 0x282e2cd8a0a947b 0x9423cac3b30f29)) (q (w 0x6844ca4a3f82c2 0x297e2338a3c9487 0x352531c1b30329 0x66253dc0ab00da) (w 0x2662542c8cb0262 0x222c0cc49998a52 0x6e40cb488b832e 0x2a3e09384949513))) (q (q (w 0x27c54ac0f101a1 0x2a7e0198318952f 0xb6a550c2eb05bd 0x1364554c4d305de) (w 0x2ab609e81309557 0x22662fa84671131 0x14ea558c1db1581 0x64a559c1d10a9e)) (q (w 0xfcc1294abb824e 0x1f3c0168a2e87e7 0x167c13c47cf8cbe 0x2af60a984c4945f) (w 0x2afe14c838707fd 0xc52560c10f0aa9 0x245447e4acb867a 0x28f44ff87b2922b)))) (q (q (q (w 0x1e5e2cd8796947b 0x1e5a263c153098d 0x127428c47978536 0x85411a4acd8932) (w 0x2b463ab820c959f 0x230243dc15310f5 0x177c019887506e2 0x247455f4ad38302)) (q (w 0x1ec1d683b10572 0x6042ef83710156 0x2b4c380803310ea 0x65c0cd898a923b) (w 0x246c4564ad381ae 0x9e256ac91d10ea 0x2b662cf8ad7842a 0x5e456dc1e504d1))) (q (q (w 0x2b7e12b8ad895bb 0x2b62570c21503f5 0x354036862901ae 0x2b8e48e86a1015a) (w 0x354571807905c5 0x2b8e350891d015a 0x1d43438ad90c51 0x352572c0d700fe)) (q (w 0x1e7c5728ae791a6 0x2b9a571c91d15c6 0x93a572c91d00f6 0x2ba606a8ae780a2) (w 0x954572879f015a 0x2b8e350891d15c6 0x247457188d301a1 0x10041c18ac695c7))))))) (q (q (q (q (q (q (w 0x2b9615b8ac78806 0xc6401f85251099 0x213643887088a4b 0x191c29e825d1109) (w 0x5341ff841f071a 0xa443868525032a 0x14438085970b3e 0x1a1c02780d100a6)) (q (w 0x247456a8ae300f2 0x4c408681668a4b 0x2502438c88b150a 0x101438684dd04b2) (w 0xa6419e870707fe 0x14c38083190a4a 0x22bc38282d3009e 0x247456a8ae300f6))) (q (q (w 0xa644c4884c867b 0x21c419e82a50922 0x22bc169888b0236 0x1ec03387010b3e) (w 0x8e402780790d0e 0x100c48e8ad515c6 0x247448c804f00a6 0x11a41b98780867b)) (q (w 0x247419e879f01aa 0x15c3cb83b08a4b 0x1494384845f00aa 0x8e43e488d510e2) (w 0x1e7c38280d515c6 0x149648e8ad5067a 0x251c3c0caa10631 0x2abc1ed870a8f2f)))) (q (q (q (w 0x4040dc87590e0e 0xeb41d9808b0c52 0x15c46a8a850412 0x1c043e4809d00aa) (w 0x35419e879f15aa 0x24740ca852501a6 0xc643bd83ae909b 0xd0c1ed87068ef7)) (q (w 0xf2c314870b0202 0x24fa442c3b308c6 0x4040d783d90e9e 0xa6438387590c12) (w 0x34c18e88850f7e 0x1f2446a809d0a4a 0x15c1d882a3075a 0x2b5448e80d50e02))) (q (q (w 0x22aa3a7c33d0f3e 0x1c2c38487ed0a8a 0xb542678aaf0a82 0x15c1d6874f062e) (w 0x149406a884d00aa 0x247456a833d0f3e 0xcf43cf807b0e02 0x149648d8874867b)) (q (w 0x21d43a7c07b1039 0xdc447b484d915a 0x22ae1b78540910b 0xeb449482b9157d) (w 0x1ec1b8891d8762 0x25060558874927f 0x2652550c929157d 0x1b3449f4abf835e))))) (q (q (q (q (w 0xcf421884330d8e 0x82a49fc94110ea 0x1e406a49418256 0x24fc571c03315ab) (w 0x964127869c95d7 0x35c3768ad904aa 0x144575868301a2 0xcc06a806d0c4a)) (q (w 0x2b6619e8431127e 0x2b62575c11b03fd 0x2ac49f80331236 0xf6c0dc86f895b3) (w 0x22c46f86270202 0x2a140ca82090ada 0xecc3e488d500aa 0x2740698057075a))) (q (q (w 0x10bc56c84310db6 0x24fc01980d5067a 0xa540898ab495db 0x26cc1f582370202) (w 0x824092856d0116 0x229645286fa956b 0x1a1443884cf0a82 0x2bb40a6818f156a)) (q (w 0x1a7c04b80d315a6 0x19143e480550152 0xec4151830d013a 0xcc06a8057075a) (w 0x10bc56c86db127e 0x1be255ac33d0862 0x34c08083db0686 0x2ad44a387ab121e)))) (q (q (q (w 0x15c1d683b3013a 0x1b6c49f803301aa 0xcf421786270862 0x25c45247ab95b2) (w 0x1552452c0a90d3e 0x229429e83890aca 0xaa43428131021e 0x229602b8055128e)) (q (w 0x15b404587ab11bd 0x2bb40a688a50412 0x15c32283ad15a6 0x1a7c069809d00aa) (w 0x1b6c01980d50152 0x10bc56c8431156a 0x4023d5c93f067a 0x167c42b48a58116))) (q (q (w 0x2ad62cf8888927f 0x2b6436d807b0f55 0xcf619e8431085e 0x21d403d87c9019d) (w 0x4f409647ab8f3e 0x332569c4930936 0xbc03a8a2900ae 0x3ac07486070c4e)) (q (w 0x1f1c1ec892295b3 0x85c31386fd00ea 0x17ca3e3c79f042a 0xe9c05f45f390c2) (w 0x17cc0758ad90c0e 0x17cc074862690c3 0x23ec06745f380ea 0x21d43e388610be6)))))) (q (q (q (w 0x25322f9c6ef0f3e 0x1eac3cf833d00fe 0x1eac2f986848f57 0x1eae06d8ade8be7) (w 0x191c0d080df1315 0xbc469809d0c12 0x21d403d80d3019e 0x17cc217866b0f3e)) (q (w 0x17404845f3867a 0x2186072875a8f8f 0x23ee0d080e512e9 0x2ac53a494d842a) (w 0x138a56cc5f312eb 0x33c0368629042a 0x68456c86870b3e 0xcf4335802f0c12))) (q (q (w 0x2ac2f944e381a2 0x1342271c84d09c6 0x189241bc4d9106e 0x32453a4ad980f6) (w 0x177c3a686048193 0x167c074821500f6 0xb8c01784e30862 0x2b62064c84d0192)) (q (w 0x138c21880c900da 0x138e3d286e48193 0x326064881d0be5 0x167c05688b51019) (w 0xc6c57283168bbf 0x32405580d08f4b 0xc98be6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1823994135250550790),(3,807167736690852362737047683144),(11,95663820357678),(13,100616052613262),(34,515043509127709532471063355532),(35,990879889489084556),(49,1022377595532795942),(88,1026942225236975816),(94,1094498417932353582),(95,113810192122001),(100,15033696351),(101,693638465322098830),(110,1080993118353580239),(125,7969961828675268903062),(126,6309335972843594014818),(129,10846928735012546469894),(130,264949393987766175309473579014),(131,12215083062),(132,194621209395299),(133,14905419600110310195234),(145,12214984758),(154,133603280773274),(165,7416487435123968778406),(168,436897548205604886),(170,309521584070567438007627341874),(171,10994736874783114616842),(172,10994736881380184383498),(183,1085494518957662409),(227,16376553698),(240,4612231007314720849945),(249,544969643799085081),(251,1040450275608486039),(252,4243030392569445408806),(281,136351858475160),(282,427872754080153617),(301,563016481123033141),(312,133605428519066),(326,10738704537),(334,37783433413509931254767708),(336,15089945614031377539106),(344,1094495670428696791),(359,12175328513094859710474),(360,73450914457170900581499034),(369,1490998),(370,1286297),(399,1099011914909311157),(400,88514847244336),(401,563017031415988283),(407,1103511116020621519),(414,15033819231),(418,1085492869623087313),(421,134702725243050),(428,2028466291749516060052333485178886),(429,20771641895413477735266988153133924386),(431,836884343074577904961510359124),(432,194621209362531),(445,436896997979717657),(456,534855082416361340200658010191),(457,282282369181081190045405478946),(461,752161617823416390),(486,1121529911972421813),(491,1026938926232289433),(493,544997684231733273),(494,1121521666105114777),(495,7895990143215137570841),(498,1117015867454570701),(500,118209178165311),(505,463043377573797678560181608462),(527,1026942225773822109),(531,123160135155868),(532,8707921672962785788108),(533,614091710584585833374241325254),(549,68010157995616555272192150),(560,194620672491619),(561,14430150809),(562,563003285842771994),(564,15705358563),(565,16242229475),(566,16242262243),(567,136355079839911),(569,68723436617776),(592,20106703344301110340738612848971055138),(596,113809990828177),(603,8855486620552901755047),(604,1117020816129196200),(605,1117024664621220008),(609,1094503917571096746),(611,36876296263881447094837295),(618,8670987641972487217325),(624,20771641885508748347590385332159676450),(625,4746613718839938180599909684994062),(626,118761685917897),(629,563017027590438954),(630,8892375592454766067885),(631,130307833036972),(632,131957301805228),(643,123314566171322526359732270),(648,4464634545524208762929),(649,14497276117),(658,1008924527856566367),(675,3579091736498885025817),(678,1121529913046376658),(681,134706416484532),(682,136355885252788),(707,1080993118353580234),(725,1026944424662892697),(726,14315123789751604543522),(727,15089887040847405711394),(728,14647165183078376472610),(729,14499591248083033849922),(730,118478862892864009660907566),(731,12617998506),(732,3186983),(734,3350827),(735,6457126115804482863136),(736,136355885326525),(737,282281160255261593010564563010),(738,3187043),(739,517972787932676158),(740,3187015),(741,4612208499212188868637),(742,15052993570294320398402),(743,127008090284239),(744,1044962122311327951),(745,9150688574425945243852),(746,1103484725191131290),(748,3187027),(749,1058459725644046478),(750,14942313105852063088706),(751,554663334184378837822614011933),(752,508960089509019662),(754,120960977617053),(755,127008761258150),(756,2271899778577775247328590166507564),(757,436899747228549145),(758,8080642292014457733263),(759,1080993118353596618),(760,133605831188693),(762,1094504467595583690),(765,67077592039471),(818,8966176086145891786930),(822,8412701696994047139994),(825,1094503914618085530),(836,1116992766971658265),(926,1094495120471548102),(927,8855495625551522644155),(928,508960089509019718),(929,126457662546031),(930,125359158403281),(931,113813011112078),(932,436897547735916576),(933,131956831797359),(934,279253966376927249),(935,14698602656),(936,9150621011629736509529),(937,9150666047626010296409),(938,103366643826839),(939,806211411226935378),(940,1058459725644292241),(941,508958988453543953),(942,9150593986187708997784),(943,1094503917638443206),(944,544999334170386520),(945,12215238719),(946,544969642993778713),(947,508967238012370961),(948,495447642164674619),(949,8486326530506415726742),(950,8486475169637500305608),(951,549501283859152958),(952,66524144877606),(953,1058466873409683663),(954,100617260548153),(955,74962256293719262832951494),(956,1094495670428688586),(957,564565645462396047514156581006),(958,8412692695292820635790),(959,133603012305049),(960,8634058125027915120782),(961,508940846780244000),(962,1058448728514674830),(963,1094477526137757846),(964,508940846511808544),(965,8855419025868775497821),(966,1080949679992578107),(967,1310862),(968,544999333096513592),(969,16308994235),(970,119309427744884),(971,8634058125027579388046),(972,128657491705979),(973,12483739711),(974,131956831281259),(975,123159933796447),(976,14765744338),(977,113811936895039),(978,8412701699742960402574),(979,12483674175),(980,4464548966684452061216),(981,427874403884441625),(982,4612231017210124361753),(983,123705125642382),(984,118209782169742),(985,133605831123122),(986,133605428519069),(987,563003285842886688),(988,136355885252793),(989,4169459590705384341542),(990,544997684231733304),(991,8892366596800853450951),(992,562984042241654816),(993,7490080713748104462364),(994,1044962122311065775),(995,7969822190145430036630),(996,127008023109787),(997,720660613042978870),(998,113811198836890),(999,6715258910908740976686),(1000,32989308649504),(1001,119859250683962),(1002,86322065391674),(1003,2028448957264014187371642338213922),(1004,8412728729038447321295),(1005,1040449725382910154),(1006,981863339888590894),(1007,119861129502799),(1008,101167352135833),(1009,126457998663854),(1010,1008923975952883758),(1011,1026944424327389391),(1012,3579091738697773875229),(1013,125909115551839),(1014,123159933059167),(1015,1117010367546572857),(1016,1040432131183337622),(1017,563012083009585200),(1018,1117015865104793657),(1019,113811266068650),(1020,563016481593065532),(1021,963869287847886934),(1022,14315123807345938333762),(1023,98967590600828),(1024,103366643802285),(1025,10738679961),(1026,12550668441),(1027,133606032556210),(1028,16309330098),(1029,120409073827982),(1030,1008923976758190138),(1031,120411020517526),(1032,100065155334207),(1033,123157516910655),(1034,113811198787734),(1035,14429716634),(1036,1094504467595583658),(1037,684625763676569624),(1039,436899747228942368),(1040,1094503917571162290),(1041,1121524408642306150),(1042,1085494517078286505),(1043,8006855317922267128010),(1044,1040432130981970062),(1045,10469482555),(1046,563013182722654270),(1047,1058448728716075162),(1048,128653330300989),(1049,1035945575864721494),(1050,16309330130),(1051,1058470170803519662),(1052,4501442453732627988506),(1053,131957099716711),(1054,102816686727318),(1055,102816686727321),(1056,131957100232815),(1057,1058460275534569670),(1058,1053965465556877359),(1059,1053965469784858720),(1060,1008926173768187997),(1061,129206173802669),(1063,563016481593032760),(1064,562984042040131613),(1065,544999332425170969),(1066,36876480528639309231087642),(1067,279253416688222233),(1068,37783396483988588099002448),(1069,86321998798998),(1070,118208037339289),(1071,136351858475181),(1072,508958988453486609),(1073,8486484158686758821927),(1074,950326599370039394),(1075,7748434238013682426006),(1076,4501528034770401321015),(1077,806211411294183522),(1078,10738704534),(1079,102816753819802),(1080,8634112156677162000526),(1081,33249407921889691792883726),(1082,123159933730911),(1083,119308287082633),(1084,1117021357562339383),(1085,3948031106177191518222),(1086,8855495625552529318092),(1087,1035945575932575886),(1088,4612235524110098858044),(1089,563012083009683516),(1090,1035948325248549014),(1091,4464391319253728567318),(1092,279253416017076246),(1093,1053944579131490446),(1094,74961296842272971862540320),(1095,1008927826727501980),(1096,97310940299296),(1097,806178421918326806),(1098,103908010033184),(1099,136349642858551),(1100,8966198612941531087050),(1101,563016478035976224),(1102,120960977617083),(1103,544999332492271641),(1104,4612235521360111566877),(1105,1085492868750647503),(1106,8265118727856649896080),(1107,3800457151388492054542),(1108,995364245313847404),(1109,1094498968963571890),(1110,123159665295455),(1111,1058469072097337439),(1112,544969643463671840),(1113,96216797241383),(1115,427874403951575069),(1116,1058448728581857422),(1117,508967238280806447),(1118,36574175502955781263065105),(1119,4501523521823851372599),(1120,14698561738),(1121,120410953302203),(1122,14161281178),(1123,33249260347934903160397838),(1124,103915594293390),(1125,96218677321870),(1126,66499000446330310002368610),(1127,103908009967648),(1128,1008926175781445690),(1129,123155704963130),(1130,1035951074228093023),(1131,1053965472737607775),(1132,1085485721589465289),(1133,128655545450667),(1134,927808051544481870),(1135,136349844701274),(1136,1058466323049865370),(1137,6899884008967600799776),(1138,131953073455153),(1139,131951059410991),(1140,129207382008015),(1141,14765744330),(1142,279255615711477789),(1143,508940846780121105),(1144,15101288650),(1145,537329452481481841116341010582),(1146,68917073721256414755258518),(1147,1035946125889749142),(1148,1013428127551529110),(1149,427872754080096273),(1150,1094495120404332698),(1151,4612194959272288952337),(1152,123709622010006),(1153,1040449725315760270),(1154,1013430326440575130),(1155,8412728729038447345864),(1156,1058469622188753101),(1157,544999334170386488),(1158,1026942225639637192),(1159,114363102478511),(1160,133605160050838),(1161,123709085106318),(1162,8966104026902922150090),(1163,8671005660219488985293),(1164,14698070158),(1165,14698602638),(1166,8412701704141543784598),(1167,1080963428250878096),(1168,1026944424662982860),(1169,118761685475478),(1170,4612235524110098907218),(1171,1116994424494465176),(1172,120410617782426),(1173,8412728725738905714838),(1174,74962256293719262833090758),(1175,1026944424931451080),(1176,1121523315976560841),(1177,14161281174),(1178,123709890945174),(1179,4169401061505166336032),(1180,36574175502955781330231343),(1181,123709890445454),(1182,7969961829225159319755),(1183,427872204391448601),(1184,1040432681274695830),(1185,4612194985665601798224),(1186,8560329705972183711912),(1187,113813011087535),(1188,1094496219781808283),(1189,1035928531555958934),(1190,427872204324282385),(1191,126456119541920),(1192,125908712800351),(1193,8966063473609245655096),(1194,1053945129088696474),(1195,1117012568180719711),(1196,36574175471427834958241839),(1197,981897980679020598),(1198,981897978665754648),(1199,1094477526070509718),(1200,119861130412127),(1201,34156212967058508257304590),(1202,125908444364895),(1203,1094477526070542490),(1204,1103450636370542652),(1205,963883579619401744),(1206,103366643630131),(1207,1080981572138434655),(1208,981902378993967162),(1209,8043744272225300602907),(1210,14698340512),(1211,1035947775424774239),(1212,4464621024824554364945),(1213,981902376712265752),(1214,1080983771698561119),(1215,128657021952174),(1216,119311374598343),(1217,837769594638655542),(1218,1094495120471548054),(1219,481936843282702398),(1220,1094498968963555482),(1221,32438814507037),(1222,15101026457),(1223,1058466322915647686),(1224,14315123789751940145186),(1225,4538335941879778246681),(1226,68723436552224),(1227,1094498968359362743),(1228,124807925784691),(1229,810743601982406702),(1230,36876480672772091640733722),(1231,127007620407462),(1232,1121520016703504534),(1233,8634067138824709456076),(1234,120409141239986),(1235,279256166004138009),(1236,8670992143371883397274),(1237,8670992152169519997106),(1238,118761685901513),(1239,563012083009732682),(1240,109412682498185),(1241,109413823348873),(1242,10537279630),(1243,1040449725517127830),(1244,3579091736498079719449),(1245,109962371203209),(1246,1026944424931295389),(1247,84122707042446),(1248,1040450275608510671),(1249,1099011914909311159),(1250,120407261945998),(1251,990912328639324365),(1252,436900847009071133),(1253,129207717552333),(1254,594281042256102091017231384687),(1255,3579091738698310746141),(1256,120960977658043),(1257,113810192154769),(1258,1085494518957400233),(1259,4612122919274396975136),(1260,3579091737048439324689),(1261,995348850271780896),(1262,136355885252797),(1263,4612235510914348630090),(1264,3800452665933491200022),(1265,563003285842837578),(1266,4612122919274195189789),(1267,4243174525351855054918),(1268,8486479672687237652682),(1269,8634058125577939419334),(1270,563010432869580859),(1271,562984041503260701),(1272,102816485294234),(1273,101708986810400),(1274,133605160050871),(1275,12013797530),(1276,4464621033075656900678),(1277,819754099772031030),(1278,1058466323519676623),(1279,118761685926067),(1280,9003105611335123484846),(1281,563010432869818430),(1282,3468402267055859392541),(1283,1022377595532795974),(1284,1040445877025063113),(1285,4612185971318447603792),(1286,436883252742389785),(1287,1085496717980852429),(1288,10335993889),(1289,101167351947414),(1290,837765196390711390),(1291,120960977592525),(1292,123707272855606),(1293,37783433278372801751171101),(1294,436900847076179993),(1295,114363101986891),(1296,1067478470241165512),(1297,8486331036855292018862),(1298,123617277192007761833295906),(1299,436900847076179997),(1300,118761685926041),(1301,544999332425162777),(1302,123705394143382),(1303,52230829309984),(1304,34760417766588171598618703),(1305,927841586246377526),(1306,70730683825120790760251596),(1307,8486466158589753508040),(1308,133605361270971),(1309,563010433071145022),(1310,1094498968695120082),(1311,1058449279075868826),(1312,127008090284233),(1313,562982392168710161),(1314,4243174525351855054870),(1315,116010826260658),(1316,1044962122311065769),(1317,1121529913046130869),(1318,8560329705974331457736),(1319,87971467542670),(1320,12349530267),(1321,12349530290),(1322,16308961463),(1323,9150679560628882538706),(1324,534850550051423518200377278608),(1325,100615380738099),(1326,4612122919274396909600),(1327,1094503917571219669),(1328,133603213525146),(1329,1085463729074946190),(1330,563010433742258238),(1331,133605092802710),(1332,133606166683855),(1333,36875705900513246224801821),(1334,517974436596113470),(1335,563017031415988253),(1336,563016481593057309),(1337,2271899778577775247328590166507581),(1338,12282232986),(1339,120960977641626),(1340,4612231017211802476632),(1341,14698094734),(1342,517974437468553278),(1343,101708986712096),(1344,549501284127588414),(1345,1022384193340588082),(1346,1035927981598785678),(1347,517974436595875899),(1348,1085463728604979342),(1349,1094504467595583531),(1350,74962366992199753001500882),(1351,1044962122311000233),(1352,14497276102),(1353,563016481458577449),(1354,123705595478158),(1355,123707608768654),(1356,120960977207450),(1357,1053963273782280396),(1358,1085496717980950733),(1359,114363102445743),(1360,8412701705241055789210),(1361,1094477526137757862),(1362,4612122919273658318877),(1363,4169401061505434771488),(1364,8670987648019868508330),(1365,1058470171877425322),(1366,128108541165735),(1367,1121521666105204940),(1368,133605831172283),(1369,1121529913046163637),(1370,427872203720302614),(1371,102816619479190),(1372,134706416484541),(1373,1040428282691272873),(1374,36876296268389996135145519),(1375,563012079787966481),(1376,136355885252777),(1377,133605831172279),(1378,66499000446331959068418146),(1379,8412701700842472407194),(1380,1094478076094898330),(1381,1085481323207401670),(1382,69822771741057691754823728),(1383,3505129097824991125521),(1384,55314481242008778347135058),(1385,1040455772025569454),(1386,12282183822),(1387,279256165937053721),(1388,83573017853976),(1389,103915862720668),(1390,103915862761628),(1392,279253416822382614),(1393,113811735830682),(1395,103366643630231),(1396,103366643630222),(1397,752135226322731030)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19aa2f9c2a915a5 0x286a40ec33d0346 0x1222426c709038a 0x213445ac54108ba) (w 0xa6c2cb859b0b3e 0x1bbc06480c30762 0x1c3419e866b0242 0x252c46a86470d0e)) (q (w 0x213606480c3067a 0x97445a88550df5 0x165c2cd859f0fda 0x10bc3348121012e) (w 0x10bc3228685067a 0x252c1d8829b109a 0x27402a805711aa 0xcf405587c911a6))) (q (q (w 0x18223f6c0c90186 0x68c42b484d929a 0x1824217860691a7 0x19ac217866895bf) (w 0x2bb62cf88d295cb 0x1fb4577c07b01a9 0x11dc2e8870e8fdb 0xcf45724af188ea)) (q (w 0x240c3bd89b695cb 0xe943be477b8552 0x48424349038702 0x1b342198700890f) (w 0xb1415d83ae95e7 0x2bde0cd899495eb 0x32406b859f11d9 0x1824079862891db)))) (q (q (q (w 0x149257cc1a10442 0x31c44245258fda 0x1fb643a85250192 0x2a8257dc17d09e1) (w 0xa9e1d883ad054e 0x2bcc3f68aa186e2 0x149406380c510ea 0xdcc23647ed8192)) (q (w 0x31c06285ec90eb 0x2bce29287ed0192 0xeba57ec1a115c9 0x167c4634aff8766) (w 0x2bf457280290b36 0x14943f6802f15be 0xc4c41b4b0195e6 0x76402c846b0762))) (q (q (w 0x2c04091894b03aa 0x324063833d11aa 0x2c0e2928af30fda 0xa6442185210b51) (w 0x12641c08af50ad2 0x2c0c15489b70b9e 0x1fac3f680c9018e 0x126a3f5caf30a4a)) (q (w 0x21d615489b710ea 0x252c0ea887b11a1 0x21d446a8b010246 0x2b9456f87eb11ae) (w 0x31c014833d15e6 0x14943f6802f0192 0xd9c1c383ac8247 0xbc57e8ade8fd7))))) (q (q (q (q (w 0x167c0c587ed0a4a 0x48c08d80290b36 0x1fb42f6852515ca 0x32429280c5018e) (w 0x48c19e87e48247 0x32406b8a428a4b 0x14c06a45ed8a4a 0x17b437647e58156)) (q (w 0x17b62188123101a 0x1fb616c87f30dc9 0x22b43f687e50805 0x48c376879f015a) (w 0x14940d284310bda 0x83c11a45ed8666 0x35c20180590412 0x8340ea869c8fdb))) (q (q (w 0x62c0c4811b02a6 0x167c3f682d90dca 0x31c06281a50b36 0x100c189849a8fdb) (w 0x94c530805908da 0x46c090814d0dc6 0x166c2cf818b0312 0xfca43ac1a50862)) (q (w 0x21d4457840300b2 0x1a0c062859b0b3e 0x14942f681a50fda 0x10c406488ad0f3e) (w 0x22fc37448758246 0x100c22e835706ea 0xcf42cb88af106e 0x138c091880d0f3e)))) (q (q (q (w 0x1fb43418875101a 0x167c0d285ed018a 0x1e7c45680c90b36 0x138e21885250246) (w 0x17b629281a311d9 0x1fb645688af0f49 0x35457680790d05 0x190c2f6869d015a)) (q (w 0xbc07980ef0c4a 0x32406b84e30c0a 0x1494091879f115a 0x233c57344e38862) (w 0x2b406a80d70b3e 0x1e7c27180290192 0x262c32145ed8246 0x20343cf80d70142))) (q (q (w 0x149421881a30bda 0x1e7a43ac1230192 0x1f423f6c1230fda 0x1a0a43dc0c901ae) (w 0x3b43128ad511a6 0x21d443d82570c86 0xa40d185ed101a 0x35c2cf843109c6)) (q (w 0x138e29281230192 0x5522f6c2590e1a 0x20743e84875838a 0x17b406480d709c6) (w 0x21ee02882068bdb 0x1fb40b248d18416 0x5340b981890052 0x167c0ea824f04a6)))))) (q (q (q (q (q (w 0x1c04292833d0b36 0x203405684e3103a 0x2356091879f0bda 0x11b44538ad30e05) (w 0x53420182d90626 0x93c12881db00b2 0x20340568525067a 0x2354343879f0bda)) (q (w 0x138c09188ad0052 0x1c14441870c914f 0x100c1ff82d9080a 0x17b440680ad00b2) (w 0x138c09188ad0f3e 0xa41f988a704aa 0x2074292859b0b3e 0x17b440680ad09c6))) (q (q (w 0x94a1f9c1230f3e 0xcf402880ad11b6 0x35427187010fda 0x17b440680ad07e6) (w 0x35457381230f3e 0x17b440680ad07e6 0x1c1a19ec1230f3e 0xcf409186e70862)) (q (w 0xfce0908702867b 0x138e314884d0a49 0x138c07788510c8d 0x1c3406480d70b3e) (w 0x168c21887f50d0e 0x29ec3cf44e3867a 0x1e427145ed8246 0x18a2271c0d50bda)))) (q (q (q (w 0x32406b859f0eca 0x18240d085a30e16 0xcf421884e3005e 0x17b62928123115a) (w 0x1c2434387f502a9 0x94c53081c103aa 0x6240a685a30e16 0x684014859b0e1a)) (q (w 0x10c4271802f0c12 0x167c09188ad067a 0xbd444741558a4a 0x22bc26b84010806) (w 0x55440681530e0a 0x17b40768189029a 0xa401786090342 0x3242cd859f09c6))) (q (q (w 0x22b43cf84310a4a 0x2be44ca41538246 0x149406480d70bbe 0x28432380ad101a) (w 0x1c2c0a981230f3e 0xcf42d184310e1a 0x556029853c82a7 0x35c07981f30c49)) (q (w 0x190a271c5a30dd6 0x1bb407784e304c6 0x3b43b2862489c7 0x1bb406b82630c86) (w 0x18140d085a30dd6 0x54c2cf80c909c6 0x9ec2928123067a 0x54c27186050342))))) (q (q (q (q (w 0x149406480d70b3e 0x25ea064c123067a 0x3dc07a8607159e 0x10d4064812381ae) (w 0xcf6072893e82a7 0x2402271c06d0f8d 0x1b406484e3013a 0x191406f89ee89c7)) (q (w 0xcf431386ff09c6 0xcf60a984350b3e 0xbc271c06d01a5 0x25ec0348ab48a4b) (w 0x258419e86070a4a 0x25f20a9c153086a 0x3240a981a30b4e 0xcf6034888682a7))) (q (q (w 0x1e3a2efc04f01a5 0x166c56689610622 0xd0430381a5063a 0x32419f897d086a) (w 0x46c090897712c2 0x85c37e431182a6 0x33a1f0c0c907c2 0x1b41f080910092)) (q (w 0x13121f0c2150c4e 0x119c22e86f7020a 0x127427086fb092a 0x15842a2854b0a92) (w 0x25f437f86fd0abe 0x166c1d985a70b4a 0x196c37880c90b2e 0xf8408e811f0d6e)))) (q (q (q (w 0x54c09089770236 0xefc1ad4105886a 0x166c2b085150aba 0x97c1db84e0877f) (w 0x165c1ad85910abe 0x9843eb435b894a 0x164c2a58549065a 0x12941ad858d0a2e)) (q (w 0x25f437e81a1077e 0x1bfc2d385a5080a 0xbc303810508b6 0x166c18883e10f1e) (w 0x1bc44b080c90b2e 0x47421a86b70cb6 0x10d4064812302a6 0x4760d0827a820b))) (q (q (w 0x3c4303864504ae 0x354067802f01ae 0x8240ea805512e2 0x2584064859f00f2) (w 0x41621a81050d0a 0x1bfa091c74d0c0d 0x8d20a9c6fb0a8a 0x181c04e864501be)) (q (w 0x34c067802f046b 0x83c21a896100f2 0x8d40674311820a 0x1694119806d0a4a) (w 0x83c21a89610192 0x48a11ac311020a 0x83c11a80d701ee 0x10d4064859f020a))))))) (q (q (q (q (q (q (w 0x48e2d280c8820b 0x2afa11ac5a70191 0x1f743c7431181be 0x41608287df086a) (w 0x10d42cf88510dfd 0xd6e2cf8850865b 0x1bf21dbc77504f1 0x3242d2832d0442)) (q (w 0x3c432280d7086a 0x41407a897b086a 0x167c3b241058192 0x134c17784d8865b) (w 0xf861948766877f 0xca428c44e189ee 0x1be43db87068a2f 0xfcc34345258e6a))) (q (q (w 0x17b616b890487e7 0x28ea32dc4e909a5 0x2bec12846f189f2 0x94a3b2c3bf09a6) (w 0x2ac4014767815a 0x1e7e2a285ca8eeb 0x20023e3c59f0889 0xd7429847d782f2)) (q (w 0x1f7e19487f28fbb 0x1fb6131840f1105 0x1ee2401c15b0231 0x1fe2406c53b0f66) (w 0x4c40c9481d882a 0x221e05480d4909b 0x22c06948a780da 0xcc09748ad9452)))) (q (q (q (w 0x93a457c0d3025f 0x111246ac25302e6 0x179c15548d7864e 0x83402a8a7491b7) (w 0xb2415e849891db 0x24fe0548252920b 0x126a4b8c0f50ee9 0x119c24a497788ce)) (q (w 0x262e0f4824c92fb 0x27be09f81390325 0x167c2ce82cd0615 0xcc16e4ab5853e) (w 0x1a7255fc4031252 0x28a434d83270f52 0x22c01985ff0d42 0x35406b80f301ea))) (q (q (w 0x8ac357859f019e 0x222a566c7a704d6 0x2b32567c19902ba 0x2b3610681d500b2) (w 0x2b7e129815f12fd 0x9bc3d388d51335 0x2b3410082270446 0x94c0c888a691ab)) (q (w 0x1ac42cf8aa495cb 0x2bce06b826b064e 0x1a823d1c7a301a9 0x3b407a863d15e6) (w 0x35401685ff019e 0x235457287a30d36 0x1e8e1358acd0402 0x23560ad88c904a1))))) (q (q (q (q (w 0x1fa2566c40b11ad 0x9b413787cf0b3e 0x1a340a384968fd3 0x64414f846d13f6) (w 0x94c341816102b6 0x100c51c805906e2 0xc24183829b0596 0x21bc014859f0b3a)) (q (w 0x1f3c31d87e90d0a 0x35406b80ed1022 0x19f43b1826f019e 0x125e135826d0f46) (w 0x1e8c24b8a2d0d0d 0x262a24bc06d04da 0x41c24b47a383c6 0xccc369410784da))) (q (q (w 0x102c32a47cf864e 0x2a435047e98812 0x2b9607a80d29317 0x1aac35388bd0bfd) (w 0x934135859d0d5e 0x8040958ae51316 0x23240cd81b30362 0x125c13581950332)) (q (w 0x22f608380730456 0x18f434f80eb1599 0x27405585ff0d36 0xb4135859f0152) (w 0x127c1f04acd8066 0x4ac35385a70d56 0x1a6c357859d041a 0x2a402a85ff04d6)))) (q (q (q (w 0x262c019802d0456 0x22f40838073159a 0x1e9a1f0c26b092e 0xf861f084970152) (w 0x462456c0731159 0x2b3605488bd8d4a 0x88c24b826b07c2 0x27221f0c107044e)) (q (w 0x167c572898b0776 0x8ac34e86af00e6 0x1a7c04e863d020e 0x272613584970156) (w 0x1544e481910419 0x125c08380730f4e 0x272624b80a907c2 0x15c10681911159))) (q (q (w 0x272405487a700aa 0x125c083807307c2 0x10a41758836820f 0x1f242488035008a) (w 0x252c0ba817102ee 0x3140c8816302d2 0xae402a820d0156 0x1fc02b83b1075a)) (q (w 0x4041e88236808b 0x834069813902d3 0x2aba1f0c11300fe 0xf8402082370672) (w 0x4e4089811502ea 0x4ac156818f1366 0x5d615c807f041a 0x1ac442788b50d59)))))) (q (q (q (q (q (w 0x46435382250d5e 0x1e9c352812b02ea 0x83c2ce804504d6 0x4e408d809d020e) (w 0xeb41d98055041a 0x1fc02b83b10536 0x6e422b88a4808b 0x89435783db0d56)) (q (w 0x9ac30f86a7159a 0xecc09c809d020e 0x154106812b01a6 0x5d603f8057075a) (w 0x5d408981b102d1 0x4e404e8107032a 0x15c1d68055041a 0x1e9c03f80d3008a))) (q (q (w 0x23dc0958034808b 0x4be4db812e82d3 0x4bc47b812b0f4d 0x15c1068139008a) (w 0x1862022c07f00aa 0x189a0bac653078e 0x1ac219cc6fd078e 0x4042d286af14e2)) (q (w 0xdc41b9869f0d5a 0xcc067810711ee 0x1143d8802d00fe 0xca418443e18c7a) (w 0x17fc34d859f0b3a 0x22962cf89d8892f 0x1a842d384970d55 0xec41d9829b114a)))) (q (q (q (w 0x4ac1068059075a 0x1fc06780d70052 0xb42ff80330d36 0xecc1c844978f62) (w 0x3c43508327114a 0x1a6c2ff849707c2 0x33c06b859f0b3a 0x1143d88033005a)) (q (w 0x1163d3826b00fe 0xf861d683b31149 0x125e2d785e306c1 0x23da45ac09d102d) (w 0x1143cd49b386e6 0x27260548816808b 0x64412949d9808a 0x2bce0ea820d159b))) (q (q (w 0x273a479c8f30759 0x24a416e49cf8b3e 0x9b42fe4af58806 0x1ec06a802d15e6) (w 0x246a579c0450152 0x5840568371157e 0x1f1e19387c6957f 0x7541d6856d0465)) (q (w 0x11403d810711e6 0x21bc134824e8adb 0x1142b6805902b6 0xb8a2b6c0450152) (w 0x64455b8af984da 0x15b404f8aef018e 0x31e02289c9008a 0x204a2b6c26d0d09))))) (q (q (q (q (w 0x2ada1f0c81107c2 0xf441f0481182d2 0xdc1d688110466 0xcc4ec80d715e6) (w 0x1ec02280a901aa 0x1641294233820e 0x11406380a90466 0x8ce1b38298818f)) (q (w 0x1fe21f0c26f1335 0x2b412848118812 0x4bc07781689337 0x2adc47980d50272) (w 0x1fc05489c903aa 0x2b7c43783e0825f 0x2adc09c876303aa 0x1d8c097807f0152))) (q (q (w 0x1160838045018e 0x1bfa063c03501a9 0x4be3f48645082a 0x110a0b4c8dd0da9) (w 0x151430947e9825e 0xecc2af48dd8c2e 0x1eb61e087ac91e7 0x276634182730ccd)) (q (w 0x1a3256fc02b0611 0x73c1254af3853e 0x2bf64fb824e95f7 0x93a52ec33314b9) (w 0x2bcc0a84b018146 0x2aae0b08aaa95e7 0x18ea581c26d13f5 0x58426c4b0584da)))) (q (q (q (w 0x2c264f78118960f 0x2bd2585c26d0d2d 0x9b43494b0d918a 0x21260978848961f) (w 0x2bc2018059049d 0x4d402b853c9623 0x2c5624f84849627 0xd1e1a3834d0531)) (q (w 0x11ac1a6c15d0cb5 0x2c5e0ec81cb0232 0x27ba58cc29506a1 0xa6258dc10d02ce) (w 0x10dc5364b1d8f66 0x29ae2c18a6a963f 0x287621d80c91439 0x29c1ff4b21877a))) (q (q (w 0xb1415c875e9647 0x2c9e2598494964b 0x2512594c4f90b41 0x4340ae8b2b8976) (w 0x2cbe4068208965b 0xa62598c5a30ec9 0x2b4a599c4e7095a 0x69428a4b358302)) (q (w 0x2cde16c8316834b 0x2ce61a08031062d 0x187a59dc1070121 0x12ea59ec6af0782) (w 0xf043144b3f8582 0xef43854b418776 0x18925a0cb410c6a 0x23b25a1c6dd078e)))))))) (q (q (q (q (q (q (q (w 0x2d0c37548ed80f2 0x102c5354b419682 0xb36166872e94d7 0x2d0e31183bd0d8d) (w 0x2d1631983bd0e11 0x65a5a3c4690a81 0x1d1a5a4c143027a 0x20f25a5c28f05be)) (q (w 0xa7c0a84b4d80f2 0x2d461368682969f 0x2d4e20283ff1091 0x3a2ebc5bd0bad) (w 0x5841a54b55857a 0xbce17984d68697 0x9ea5abc4ff0b41 0xf9a5acc25701c6))) (q (q (w 0x4125adc28f052a 0xe3455c4105872a 0x12de23b84b69573 0x298a5aec4351489) (w 0x15d450d4b5f82ba 0x139615f84e49437 0x2cca518c4371461 0x13dc28b4b3388f2)) (q (w 0x2af62c08abc8a2f 0x26e252bc83514ad 0x15e414e49b98862 0x234e13688d2853b) (w 0x2c325b0c0e313c9 0x10d41fb4b0d8156 0x626137818896c7 0x27b242bc26d10ad)))) (q (q (q (w 0x11c42504b6584d6 0x128627e8b1e88e3 0xe724a1c4f31285 0x9bc3c44b1f8872) (w 0x2da6217844296cf 0x279a2a3c4310a8d 0xf544d64435886a 0x279e2198aa6935b)) (q (w 0x2af2553c1db1625 0x10cc49b4abd89fe 0x24de21b89868867 0x1e5a4c3c0e903e5) (w 0xc9c56f47978066 0xb7a56fc431053e 0x155429d42df87f6 0xb6459c4b138f66))) (q (q (w 0x2db627a89f896d7 0x1e925b7c2ab0ebd 0x240814b7185b2 0x1b6419386168013) (w 0x17e419386408207 0x2dd6112820896e7 0xb6a5bbc25d0ff1 0x2a943764b7985d6)) (q (w 0x23da5bdc6430dba 0x2df6022820900b2 0x2dfe36c829f0e4d 0x29d25c0c1e50411) (w 0x7641064b83813a 0x1fc5be4b8580f2 0x2d2e5a582ae96fb 0xb2c5b14b878f2e))))) (q (q (q (q (w 0x12542f384ba9713 0x2e2e45286148bcf 0x1cea4f0c59f13c1 0x29d25c6c727093e) (w 0x1e3a509c0791426 0x2e463088b8f805a 0x33a5c9c07901a5 0x58c2694b9580e6)) (q (w 0x182419486ca972f 0x2d8e1ae8b629733 0x13c25cdc02d0f5d 0x1cda5cec4d3077e) (w 0x4625cfc723093e 0x236c24d4ba18e36 0x1e4528881491b7 0x1ba42a286ec9747))) (q (q (w 0x2e9e03c820c974b 0x8225d4c06701a9 0x5740c94bab808a 0xbde17b8026975b) (w 0xc625d7c0310081 0x8225d8c19708de 0x75c4064bb380ee 0x145e24f8516976b)) (q (w 0x1c725dbc4dd0a29 0x2ee638d87170a8a 0x11d408c4bbb8232 0x2efe0e48118977b) (w 0x1b521c2c3850aa5 0x1cc25e0c6130652 0x1bea5e1c7350a8a 0x16da5e2c651081e)))) (q (q (q (w 0xdbc29c4bc782c2 0x2f2e0eb824c9793 0x110a5e6c0a30495 0xae44864bcf9682) (w 0x832486c3ad0762 0x2d725e8c12b009e 0x13c1294bd38782 0x2f5e0bc819297ab)) (q (w 0x134a5ecc4db0a29 0x93a5edcb9d02f6 0x1f41044bdd83aa 0x2f86095820697bf) (w 0x8241058129177d 0x2f9603f894097c7 0x2ef25f3c5710a5d 0x2f8a5f4c7a313de))) (q (q (w 0x4a424a814710f6 0x17562ea89c297d7 0x69624f84dd0349 0x13742cb82630b25) (w 0x1f9c51a4bed880a 0x106c211842112f6 0x18ac3178bed0c32 0x27044bd4a358192)) (q (w 0x1f9c3ec87450706 0x173a4e0c0c90c56 0x18ac3ed82ed1242 0x18c25f6c9c10192) (w 0xa944c785a7146a 0x105c20c82990c6e 0x18ac4e08bed12f6 0x166c0d249c18192)))))) (q (q (q (q (q (w 0x28d62d38630834b 0x17dc0918635034a 0x324019802f0c36 0x24ec31786370c5a) (w 0x3244e083fb05b2 0x24320d2c0c911e2 0x18ac17680b115b2 0x108c538861887f7)) (q (w 0x1fac1b982990c66 0xc541518ad9075a 0x25ec31381050c56 0x69409186350892) (w 0x2b6447c44238192 0x25ec082842307f6 0x69631b80c9034a 0x18642cf80df11fd))) (q (q (w 0x18c421085f70c6e 0x69419f87e70682 0x29ba0d2c0c90c56 0x113406443fb8a8a) (w 0x18941b8895c8843 0x108e0d286230872 0x24842118ad90759 0x257421c84190c4a)) (q (w 0x18ac06481a50c46 0x13e427b881a834b 0x11360198bb08847 0x46240dc7110231) (w 0x9ac12048ff8d9a 0x140c27f871e92f7 0x2b663d380169383 0x21525f6ca310d4d)))) (q (q (q (w 0x28c437748558afa 0x28c6518869a97df 0x2fc603483bd16b9 0x2fce2be85790d51) (w 0x7e25fac1c503f5 0x1c0408c41f984d6 0x2fe6387811897ef 0x24725fdc0c90b41)) (q (w 0xb1439e491d86de 0xafc39e42c58576 0x14429e4bfd856e 0xb1414c838d17ff) (w 0xdbc1ff8929123a 0x300e135823e9803 0x61a602c5770e19 0x133c4cb4c07829a))) (q (q (w 0x2bc51c837504a6 0x2ed42b389c29813 0x302e0af8bca976b 0x14f4606c3890f71) (w 0x3046090833c981f 0xb425ebcbd717d1 0x76c0578a3906ea 0x1bbc384870505a3)) (q (w 0x1c342ba85710ae6 0x149a602cc050d42 0x147c5ed4c138686 0x640ab451f89a6) (w 0x66135823d047e 0x30560ec81550411 0x16820aac05102a9 0x13fc3684c178a06))))) (q (q (q (q (w 0x137455e4c198a0a 0x306e0eb853c957b 0xc224ffc05913fd 0x249a60ec29f0a02) (w 0x160c1fa49278226 0x20345118b12983f 0x168c3dd86e69447 0x4840c089d90a06)) (q (w 0x152c2ae49d98d06 0x4242f185af1843 0x2e942ae4c238a52 0x1bac32c86df1846) (w 0x1dd42144c238dda 0xd2660985270692 0x16342bb88050d39 0x1174376834909b6))) (q (q (w 0x226c23843498dca 0x10fe1e18413087e 0x35c07c88510c85 0x15645a0843f0692) (w 0x1b7437586590d6a 0xd2624e86ed0b4e 0x178c2d7854b0abd 0x308c1a4882d0212)) (q (w 0x1bac32c86df0fde 0x9bc28186ed046a 0x1a740eb8a228693 0x1bb42b885770dd2) (w 0x18141a485a1087f 0x9bc0cf819d0342 0x11f422e81810a06 0x304a1a4c19b046a)))) (q (q (q (w 0x65418b8bb1099a 0x1682238c3430062 0xd2c18f4559846a 0x15c42bb86e90d3a) (w 0x11c44198559063f 0x4cc0d581190c0a 0x66c376847d0dc2 0x152c1c9434b869a)) (q (w 0x2f1c34e43938a8a 0x1bb4511c25504b2 0x104c2f4858e9763 0x18140d383930b22) (w 0x1ad42ca883308e2 0x2ec437686590dbe 0xf141e186e50336 0x1bac37385a70dba))) (q (q (w 0x1a740ed8b128827 0x15c42bb831f0dd2 0x104c2d0431f8dda 0xc7c11a847d0696) (w 0x117437283490cce 0x2d3434e434b8dce 0xd2c1358b51020e 0xd2e37385a71682)) (q (w 0x1bac251821f0ac1 0x69c1c9855a8827 0x20cc23f84710c0a 0x1bac23e86590dbe) (w 0x199c209819b0dda 0x8d42d086e50692 0x1b941a48667063e 0x1e8c584441388ba))))))) (q (q (q (q (q (q (w 0x2d4434e8161169a 0xd341a5841304d6 0x117437083490cce 0x9ea1a4c6e70dca) (w 0x1b74238860501d6 0xd2e3728bb10b4e 0xc7c1a588330b41 0x1b9c1a4823508fa)) (q (w 0x26521a5c6e508ba 0x584302869d01d6 0x11741a5851f0372 0x1bb42d386dd0dca) (w 0x15721a5c3490dce 0x1564209c2770b0a 0x1bb437584a3043e 0x199c28183490dce))) (q (q (w 0x97c512421f8696 0x4243f785e304ee 0x196436f8571087e 0xd24376847d08ba) (w 0x140c2d0821f0696 0x1b9c11a834b0cce 0x1e8c0838236843f 0xd260c98b4d024a)) (q (w 0x1a7433381610a3e 0x87c135826f16a2 0x181210fc6e508ba 0xd2e06b80eb171e) (w 0x284a21fc83f0d39 0x9dc10787ef01ae 0x27c57e447f84f6 0x95413e80d70947)))) (q (q (q (w 0x98c32182590d3a 0x156e41f86248ab3 0x17a610787ef0442 0x1bb412c869d0ab2) (w 0x284a23fc6eb08fe 0x83c2d4855981fe 0x308c11086250fde 0x6a40d681af0c0a)) (q (w 0x87c3758509093e 0x5f42db447f88fe 0x28960b084d3173a 0x2c262a189c31749) (w 0x1424512826f0ccd 0x87c23f826b0d3a 0x1f2a10fc45d0dca 0x14ec0e0823f012e))) (q (q (w 0x26542c780d70a86 0xecc22d423f84b2 0xb9c441447f880a 0x177415987bc8f97) (w 0x152c2a4810b0f96 0x157432c86df0d6a 0xace24f869d04b2 0x15742a181db0a75)) (q (w 0x127c4a1849f0566 0x156431242b38dda 0x83c3f785498442 0x6a40d686050566) (w 0x127c27d8515035e 0x16a437684dd0dd6 0x117c374845d0a12 0x128c32142b3843e))))) (q (q (q (q (w 0x9f412a80d701c6 0x14c4cb455984ee 0x156434e45dd8f0e 0x2994376455988e6) (w 0x13ec15986e7046a 0x7c458942b3843e 0x1f2e4e181d70f26 0x250e135869d16a2)) (q (w 0xaca3c3c0530f0d 0x87c22f86e91286 0x20b4374421f88ba 0x5600a81588567) (w 0x1b9c27a89ed0dd9 0x169406482b282b3 0x168c37384f50dda 0x5ac5ce49ed843e))) (q (q (w 0x844109814d0b5e 0x178c2ee868313b2 0x1b7c4f685290212 0x1bb42ac820f0cb2) (w 0x56434e8a250cce 0x168c2d280c90dba 0x42622e86e5043e 0x1a742bb84f517f5)) (q (w 0x68c33385a5144a 0x1bb42d186e70212 0x42622e86e5043e 0x2fea0acc1df0031) (w 0x15cc27a81df8b4a 0x87c2d186e70dda 0x2ed43c341098212 0x117c37485dd932e)))) (q (q (q (w 0x1a743338a250dca 0x4241358b5104de 0x42622e821f0b46 0x4ac10fc87b1281) (w 0x21ee10787ef0f0f 0x169408486e308e6 0x58c5ce49d98d3a 0x2a4c10d85af02d6)) (q (w 0x1b7c34e89d908e6 0x178c372845d0cb2 0x169c373810908c2 0x1baa0b5c5a50dd6) (w 0x62a4ecc5a50bd2 0x179c08d8187002a 0x97c13085af0266 0x199c27c89d904ee))) (q (q (w 0x1b7c0b58239144a 0x1b94371845d0cb2 0x42423085e30b7a 0x562d285a70dce) (w 0x1b6a099c80d040d 0x5ae2c884090eea 0x3242d18b290dcd 0x2e0c3f7418b8aee)) (q (w 0x38c33386430316 0x15644ca80d70696 0x1a0a0c5c0150dba 0x62c34e480d9706) (w 0x3a440286248317 0x156c34149d981ae 0x9842d78213043a 0x1564107827b04be)))))) (q (q (q (q (q (w 0x62c4ec86590dbe 0x11842f180150dba 0x68c33340158212 0x9e20c5c6e7144a) (w 0xa84333834b02b2 0x1b7437381a30352 0x196436f85a50b46 0x56612c85770b7a)) (q (w 0x86c12d85110dcd 0x2a4c0d482a10726 0x1bac32c86df0dce 0x11842f1801502b2) (w 0x21ec13c421d8212 0x8742d386dd0696 0x56412c86e30cce 0x42423085e3002a))) (q (q (w 0x261c0b58624843b 0x226c2d380d70dba 0x6744c886e70726 0x1bac10e81a3033e) (w 0x1b7c2bb825902b2 0x11842e285e30cb2 0x1fba0acc0150212 0x2ec40c982790256)) (q (w 0x226c4c8866702c2 0x168c36e86eb13b2 0x56434e818b0b4e 0x1b8c22e86590dbe) (w 0x42423085c50dca 0x4ca00ac0150336 0x1b8c22e812b03b2 0x203432141338212)))) (q (q (q (w 0x2a04373415981c6 0x5ae2d285a30192 0xb9c1bf85450b85 0x220c2c78515056a) (w 0x15cc27984dd0fe6 0x15142a584968317 0x13740d481ad0b1e 0x25b4298419d8ae6)) (q (w 0x1734206837d0faa 0xd8414e854505ce 0x129425385af0bc6 0x13cc26e87f30a2a) (w 0x15cc0b5419f8ae6 0x1b7c35a818a843b 0x87437582590212 0x674375418b802a))) (q (q (w 0x1b7c373818b043a 0x96400a81090cb2 0x35c0ac418b8d3a 0x11cc4ca821702b3) (w 0xd2c099888c84b7 0xd842e289910cce 0x1b7c5d285450a96 0x4ce37581090cb2)) (q (w 0x9e41078be10fdd 0x12fc2d042a18696 0x8d400a85730b1e 0x1b74375825b0266) (w 0x9640c585a30b4e 0x2c242c741338d3a 0x15cc22e82770fde 0x1374099821d0dd6))))) (q (q (q (q (w 0x4345f5418b802a 0x62a15ac12b0bce 0x196436f86e7033a 0x5410e86eb0212) (w 0x6765ab86668317 0x1894107883f0fdd 0xb9e4ec898704f2 0x1bac0c585a70dba)) (q (w 0x62e0998015043a 0x196436f86b5033d 0x87437386eb0472 0x97c13082630c86) (w 0x54099818b04aa 0x17a42ac419f8212 0x1bac0cf85a70dba 0x67e00a8133043a))) (q (q (w 0x181412fc02d152d 0x16a40d181af0cce 0x98c321821d0dce 0x62c0cf80150266) (w 0x9862578a8e833f 0xd8605181cf049d 0x16dc0ad82610ff6 0x67408486e308ba)) (q (w 0x98c321819f046a 0x15cc099818b04aa 0x179a00ac6ed002a 0x2a02099c4951692) (w 0x15ac468418b8ae6 0x199c3e2819d8256 0x1b8c22e8b5104de 0x199a0cfc0150212)))) (q (q (q (w 0x1b845a8826f056a 0x1a7408486e308ba 0xad60cf801504d6 0x12a21bec107107d) (w 0x142415a437f813e 0x148422688da856b 0x199c3e2812b0a46 0xad43738b5104de)) (q (w 0x4243718015033e 0x288c13d401588ba 0x169436e834b0dda 0x4240c586e48213) (w 0x4262d280c90dda 0x4ac2f38147043d 0x46c5d3418b8f8a 0x5411e84850382))) (q (q (w 0x127c27a84d3029a 0x288c375818b0dc6 0x289434e8109063e 0x127c27a8bd90a12) (w 0x1bac284818b0dc6 0x2edc372419f8212 0x1b8c24f84f5033e 0x42437585090316)) (q (w 0x71c5d2419f8dda 0x288c13b421f8a86 0x53404f8250856b 0x9541318643098a) (w 0x11cc34e8277063f 0x15cc27984dd0727 0x1bb400a82b50dca 0x4260cf81090fde))))))))) (q (q (q (q (q (q (q (q (w 0x61c08d8aa30565 0x29c23286da833f 0x136459882cb012e 0x67a159c5a50dba) (w 0x169406482b3029a 0x98c34e8643041e 0x5642ac827b132a 0x199c27c85a50dba)) (q (w 0x83c468415983ea 0x5340c3811b04ee 0x67e27c84db09a6 0x18942c7823f1749) (w 0x7d42bb82770442 0x1f820cfc19f0dd6 0x1ba42b8852f0382 0x67c34e8b090f96))) (q (q (w 0x9dc10782210c4a 0x5643758667002a 0x27c0788afc833f 0x1a7415ac643047f) (w 0x95412c840d84c6 0x14240ac85a9033e 0x276413d41598212 0x199a0cfc5770d3a)) (q (w 0x1b740cf80c91652 0x46c6038b9c833f 0x11364a28495021a 0x11320cfc5a5033d) (w 0x4843fd86e30966 0x57c37481871566 0x16841598571029a 0x169406486830cce)))) (q (q (q (w 0x1a7433384f90a12 0x67c131864304b2 0x954206419f8dca 0x1fbc2d4827708e6) (w 0x14243728159033e 0x15cc2c741598212 0x1a74584831f09ba 0x77c3758015157a)) (q (w 0x199c27c857309ba 0x16da0cfc1590212 0xace13d81df84aa 0x5410e87ef0725) (w 0x15cc084866709f2 0x1bb40cf815909ba 0x56649c86e28213 0x20ba0cfc9950d39))) (q (q (w 0x75455b821d809e 0x67e1a5819e863f 0x81c206c20f04ed 0x11365d2852f0382) (w 0x67c36e85a50dd6 0x165400a86ed04b2 0x1ba427a86e30256 0x119c095831f0d3a)) (q (w 0x67e37284f50dc6 0x1b6c34e81d71811 0x15c42ba85770dd2 0x169406485a108cb) (w 0x4ac22686e8892f 0x9642bb801508ce 0x2a7c363444d8dda 0xbfe14d831d05fe))))) (q (q (q (q (w 0x82c252c0730c49 0x129e13b820f0442 0x127c4fc82ff0a31 0x168422682ff8dc6) (w 0x125c37580150aee 0x4ac18f444d8dda 0x121408d831e898b 0x5426286e3093e)) (q (w 0x1a7437684970dd6 0x199c372819f089a 0x1b741a58994833f 0x14bc5d286eb0b4a) (w 0x1ba42ca8015038a 0x584159431f8dda 0x95413b42b38696 0x2e9429781c1049a))) (q (q (w 0x169437587ef089b 0x1a740b082b30dba 0x16543418015063e 0x13d437184670dd2) (w 0x67c33386e50212 0x2e9443442b38212 0xc7e37685770dd2 0x3242d287ef08e5)) (q (w 0x125e37685770b42 0x98c12880a70c85 0x15d436d827b04aa 0x32436e85a10696) (w 0x113437444c582c2 0x98c15a444d802a 0x119c17f42b584aa 0x58400a85a1089a)))) (q (q (q (w 0x1bb426285a50dd6 0x1b8c24f841285ff 0xbfc2b886e908ce 0x13142d286eb0fde) (w 0x42437684970d3a 0x424333819f0566 0x1294104419f8dca 0x9dc159c20f0442)) (q (w 0x1ba45d2852f0382 0x3242d286eb002a 0x96427c85a105ff 0x46c25344138dda) (w 0x119c371849f090a 0x1bb400a82590826 0x168406485a50dd6 0xad4064441389f2))) (q (q (w 0x1bb434e82ff056b 0x46c2068aa285ff 0x119c371849f090a 0x104c34e82b505fe) (w 0x168406485a50dd6 0x119437684f9002a 0xad413b42ff8dda 0x1bb400a831f0d3a)) (q (w 0xad606485a50dd6 0x1fbc15a846702b1 0x168406485a50dd6 0xbfc34184f9002a) (w 0x233c4cd41598212 0x1bac2d286dd13b2 0x12140c3849f029a 0x1a7423386e30242)))))) (q (q (q (q (q (w 0x15d42bb86e90db6 0xbfc34181590ae2 0x13e408480150dda 0x61e1078b6682b3) (w 0x5663728159033d 0x137427980150725 0x2af421f419f8ae6 0x88431287870cce)) (q (w 0x1bac0cf820f0fde 0x11a400a857302d6 0x4260848159097a 0x1bb20acc3751139) (w 0x26d45bd41098212 0x143c27b86c70062 0xd2c06481af0c0a 0x68c33385a50dba))) (q (q (w 0x3245b2416b8212 0x5ae0b585a50dda 0x67e0b0802d0329 0x199c0cd816b0d3a) (w 0x4240d786050346 0x74c29d416b8dca 0x15742678543174a 0x1fec37585a91672)) (q (w 0x4ac093815d0fde 0x1b1c0188197032a 0x13d428684f70dc6 0x68c333819b0a12) (w 0x1b9408481af0c0a 0xc7c34142b582d6 0x1baa17fc6eb002a 0x83c2a4431f8aba)))) (q (q (q (w 0x62c371849f063e 0x68c3338ba505fe 0x1bac08481af0c0a 0x3421c9c5090b52) (w 0x35c04b840d805a 0x90426d8a8a8827 0x9e410f84130b1e 0x1a7412c85770cce)) (q (w 0x199c0c587ef0dda 0x4240d786050346 0x1a741c985090dd6 0x27e400484848483) (w 0x7042dd80188013 0x150c2a5853b0b62 0x127c00440198aee 0x86c004c5ad0b72))) (q (q (w 0x7d400c831f0437 0x6a400a86590dbe 0x96408481a3035a 0x127c15a83930dda) (w 0x157200cc16b0dd6 0x127c00c87ef043e 0x1bac37282410dc6 0x65a00cc69d02d6)) (q (w 0x906095821f805a 0x5ac37582b50011 0x4240d481a3035a 0x308436f8659002a) (w 0x86c0b586eb093e 0x1b7c0fa82410dc6 0x6a40cd80150cb2 0x18140d18667035a))))) (q (q (q (q (w 0xad43758109035e 0x87a004c6ed02d6 0x127c00a84850236 0x18140d186670336) (w 0xbfc23386e3035e 0x1a7400480190dca 0x4240b586eb056a 0x68c333819b033e)) (q (w 0x1b9408481af0c0a 0x6625289408013 0x105436d87b50c85 0x6520b5c4050812) (w 0x15cc26e802d01fa 0x181400484f3002a 0x68c333819b035e 0x2a8a004c6ed0212))) (q (q (w 0x3f610787ef0256 0x98c12780a30c85 0x12a44b9410984aa 0x67e36d8c1f012e) (w 0x1b720d4c0af14c1 0x1bac37685a704b6 0x6b600486e70b46 0x169c36e85590dd9)) (q (w 0x1bac2f480090dce 0x1a7400486e70b46 0x5ac36e41ad835a 0x2c5a0b5c6ed0b4e) (w 0x1bc1058209024a 0x16bc283847d0437 0x11c430281ab034e 0x196437086df05f6)))) (q (q (q (w 0x1b940c086e70b46 0x1444a041a78336 0x18940d388330542 0x9e44c3820f0fde) (w 0x6b42d186eb1136 0x1b741a586ed04b2 0x69e00486e70b4e 0x261c10780190fdd)) (q (w 0x69c27d86e304f2 0x1bb412c85a30dd6 0x1b9c2d386dd0696 0x15dc11a85a10012) (w 0x2437386ed0d3a 0xb2c16c819e8033 0x1b1c233883702d6 0x140c28286e50dc6))) (q (q (w 0x181434e823509fe 0x2437386670342 0x1a742bb82350b42 0x1b9c0d680190dda) (w 0x17644c8416b8012 0x1044297835f0386 0x1ba45d287f90812 0x96400c866702d6)) (q (w 0x196436f869d0aee 0x1bb42d386dd002a 0x2437385a30dd6 0x86c3f74019835a) (w 0x9e41508625041e 0x1b8437281db130e 0x644ec85a30dd6 0x2437385a70dba))))))) (q (q (q (q (q (q (w 0x1b8c07e827882d7 0x27642d1816b09f6 0x1b9c2d386dd0032 0xa9458e40fd8012) (w 0x1f2c5078ad303b6 0x1b9437186c708ce 0x199c27f85030a0a 0x4220b5c5a30dc2)) (q (w 0x5ac07e86ed03b6 0x3f600c80090dce 0x16842ba82d10db5 0x3f400c86ed046a) (w 0x299437280090dce 0x2437386ed046a 0xb9c00c40fd81fa 0x168c37585a70dba))) (q (q (w 0x4220b5c0090dce 0x1bac5d2801510d6 0x3f437485710b46 0x1b9c0b580190dda) (w 0xacc5a840098012 0x2a441740198012 0x9ac34e81d701fb 0x24137866716a2)) (q (w 0x5ae03c8ab68213 0x1a745a8819f8256 0x24137866704d6 0x27bc3d18236834f) (w 0x147c2d183488357 0x4240d3846b144a 0x2d44135869d02c2 0x426004826f0cce)))) (q (q (q (w 0x4ac0d3c07912bd 0x1a744a18469035b 0x9bc3338b5104d6 0x41c3f041c38012) (w 0x190c4328b228437 0x101420484150db6 0x70c3748ba50ff2 0x166400a85a30dd6)) (q (w 0x24135869d0212 0x42444186e48483 0x2b1212dc2410dce 0x105436d8643014e) (w 0x1b9c12d84050812 0x9ac34e80150482 0x90608486e50012 0x1b8c0e080191215))) (q (q (w 0x11b45d2818b17ce 0x1b9c37581c30dd2 0x90436e85a70b4a 0x9bc5a886670212) (w 0x221a00ac009002a 0x2d4400440198322 0x190c04f8bdc8213 0x24135869d04c6)) (q (w 0x424376801504aa 0x561ba853c8013 0x4262338127164d 0x9640c5c26b04f1) (w 0x90613585a08387 0x96e27382d509ad 0xa8627382d709ad 0x285a159c2170385))))) (q (q (q (q (w 0x13ec37142b58832 0xb9e135885485a3 0x300a17fc1af0fa1 0x68c4ca431f838a) (w 0x96413589f28693 0xd7e0c281f88697 0x2d5a11ec26b0479 0x305c371439384d6)) (q (w 0x104e18e87f28823 0x204211dc23b0ee1 0x5ec26b443f84b2 0x9ac543417b82e2) (w 0x51e0a38a48889b 0x2342232c40513cd 0x151432a4471824a 0x20ec38f44858ca2))) (q (q (w 0x85c13c44978f3a 0x1cac27e86d4894b 0x15cc2ba86f6894f 0x141e10b863a898b) (w 0xeec36b8327103d 0x15c437d450d8886 0x1cec20486fc8a23 0x14660e087708a2b)) (q (w 0x22c2298c7b70df9 0x19c5ae45498342 0x94c0b982688a97 0x12142af4559849e) (w 0x15ae42886528ab7 0x16b614082850745 0x16c620485750b21 0x1caa288c5750a21)))) (q (q (q (w 0x19022dcc5730ae2 0x13cc37c45bb84c6 0x110c1dd86148b7b 0x13cc369450d8a1a) (w 0x2dcc3d445c389fa 0x40c3d445d98ca6 0x14342ec84150e76 0x1766164800e8a1b)) (q (w 0x1f3c30183250c21 0x1bfc2bd87388bc7 0x140c36745118a22 0x140438745e98a0a) (w 0xa4c23b86cd149a 0xeec399460588ea 0x196622284430666 0x126236dc5730e09))) (q (q (w 0xc9c36446df8966 0x1b8622184470812 0x56c3cec1b10329 0x225c344861c8f47) (w 0x1ea6137861a8d13 0x6d43e5c125032d 0x1f464e085a08f9f 0x4623eac503118d)) (q (w 0x2da20ddc1bb037a 0x29b439b47ef8816 0x204610b8788901b 0x4620c6c0290319) (w 0x15fc368481f8e2e 0x13e436948338d92 0x85c2fe483b8a0a 0x9ec13c81a10c2a)))))) (q (q (q (q (q (w 0x2196137866a90ab 0x21a630b84090c0d 0x21ae32782630e69 0x1fe243dc5710dd1) (w 0xa7c243488d84c6 0x1f762ca87dc9137 0x22c636480990c81 0x622463c5770dfd)) (q (w 0xba45394189829a 0x1a5a2c6c58d0b22 0xeec3db48cf8aea 0x9e43c4886a9273) (w 0x1d2c23388408f13 0x1cd42bb86aa9287 0x231e2c188c692db 0x73611181cd1765))) (q (q (w 0x25ce07180eb0bf1 0x266e39a85730e51 0x131437f857f0e5d 0x85c1dd8560898b) (w 0x1cd42ba86f8936b 0x141e283865293b3 0x27b634082170dad 0x27e64fd82171741)) (q (w 0x19024fdc26f04f5 0xd742994a1781c6 0x102437b4a23838a 0x26c0024a498e5e) (w 0x26e0b88118800b 0x2fcc35685810e55 0x15e62bc872e82e3 0x299635785810e59)))) (q (q (q (w 0x1ac2539c5770d51 0x1fca540c5810ae6 0x231c3e947f3864a 0x22f42bb87fe8fa7) (w 0x15f42bb8738918f 0x1ac42b886ac950f 0x15d43034a87950e 0x2a4e2ba86f49517)) (q (w 0x18c2545ca8b0c2d 0x160c3564aa381d2 0x15f437d4abd8af6 0x46255ecabd0d3e) (w 0xf1c36b4ac58e2a 0xf1c3574b098c46 0x18541e385f6962f 0x110c2228b09064e))) (q (q (w 0x130c0bb85f4963b 0x18dc1e3873a964f 0x2c5e58b861e9653 0x40a598c4150ca5) (w 0x2ce622384430812 0x2d4639a84150c9d 0x2d5e58e84091651 0x2dce31b83bd0dd9)) (q (w 0x2ce2598cb310e75 0xac3034b3996ae 0x2a045394b578d92 0x2dee16c883694e7) (w 0x2e9639485810d55 0x15e62dc85790e71 0x1cba2dcc7b70e4d 0x2f7a540ca8114e6))))) (q (q (q (q (w 0xcbc3dc4ba783b2 0x1bfc19c86e0865f 0x1b8658e8b3910d2 0xfaa58ec92d075d) (w 0xc9c3094b39858e 0x2bc458e4bb18daa 0x24b40fb4b1d8552 0x7de23e82a915e2)) (q (w 0xeb2496c47d1639 0x133c2db4b1d8fc6 0x2f660ea894a976f 0x1f441e4be180fa) (w 0x2fae15483ae97cf 0xeb41d882b907d5 0x301e4fa8b4097f7 0x1ffa580c1d71601))) (q (q (w 0x192408c4c098ae2 0x161e16b85869843 0x308e31883bd0dcd 0x309630f83bd0d39) (w 0x309e30c83bd0c85 0x33c06987c90069 0xbb416f4c2980fe 0x5fe0bf82f685bf)) (q (w 0x3002176c07f1755 0x9941b042f788ee 0x90e135824286c3 0x307250dc26b1435) (w 0x10bc5354bab8872 0x1d56028875494d7 0x175256fc50515bd 0x10bc52e45d58392)))) (q (q (q (w 0x1d36137874c94bb 0x28025c0c1e91701 0x16041c94a0183b6 0x152613785488727) (w 0x226a3eac2730fa9 0x9cc408489b8a02 0x288e2bd8a229023 0x1962600c26f04ed)) (q (w 0x10bc52246598862 0x10c6218850c885f 0x2fd2286c4670a71 0x9ac5ac4a4584d6) (w 0x161e54e858696b3 0x46258cc2911631 0x2fbc3654bf582ee 0x1a9c14f869a97df))) (q (q (w 0x30ae2be85fe983b 0x18cc616c57d0c3d 0x17fc2c18606985f 0x30ce0158baa9863) (w 0x18f259ecb3d0d39 0x168261ac69f081e 0xca45d54abd957a 0x2e342a28b9e986f)) (q (w 0x1a741dd86a0971b 0x2e7e3cf86468d3b 0x1d0c39085010da5 0x30e62a286368e87) (w 0x1c8a61dc2410d5d 0x1c9a61ec72b09f6 0x1b9261fc72f09f6 0x140436542d185a2)))))))) (q (q (q (q (q (q (q (w 0x140436c46e58e06 0x310e20288ea9883 0xeec3764c458b26 0x13ec3534c478e1a) (w 0x13ec3264c498d52 0x13ec37b4c4b8c96 0x15c439a4c4d8dea 0x1cea628c731189f)) (q (w 0x315639b8c538ae2 0x2fe262bc1d505d9 0x2b145dd855d093e 0x316e0ba864698b3) (w 0x1db252eca5d0bfd 0x31761b789091242 0x24b262fc7b70df1 0x303429f41f783ee))) (q (q (w 0x27d40ec83b10922 0x284c03f837311da 0x24b627e86ce8a7f 0x1a9a606cc410e4d) (w 0x1c0a620c6ab09ea 0x2fda630c70709ea 0x318e3fd8ba10776 0x3196350857d0e11)) (q (w 0x1c1a633c57d0d55 0x31a639986e70776 0x31ae39b857d0d5d 0x1bf2636c69d0d5d) (w 0x1145094c6f8816 0x1ccc27a872498e3 0x31d6029840298e7 0x16c2407c07d101d)))) (q (q (q (w 0x3a430f4c7784b2 0x17562ea8b1298f3 0x1dae0eb876b12bd 0x252a4afc0ef14e9) (w 0x9bc33a4c7b80fa 0x31f607988048ceb 0x8324dfc02d137d 0x10ec2d44c7f80b2)) (q (w 0x320e01681009903 0x315c21d837d1681 0x321e01780d4990b 0x22644c18904a5) (w 0x322e1d983bb075a 0x584646c1d504a5 0x111c287827c991f 0x21dc046450f8b42))) (q (q (w 0x160c37c48778122 0xd2439d4c918d56 0x32560ec894a9927 0x2d0436b802d1715) (w 0x1e4083881501aa 0x2e2e21d8c57169a 0x4940f58089046d 0x2e9c4fa820d00b6)) (q (w 0x22603e81d906e6 0x2e9e37e85750e75 0x325e39685730e75 0x1b5264cc0ed1729) (w 0x31342d04c9b853e 0x327e03c8bd8993b 0x402650c3bb0dd1 0x33c06a802d06fa))))) (q (q (q (q (w 0x1b62651c43b00f2 0x257c5718869114a 0x321465184430812 0x275c61f4ca3993e) (w 0xb442d04ca58b42 0x328c65283bb05a3 0x2f7264fcc9f191e 0x3296107827904aa)) (q (w 0x327e6518c9f17ce 0x1752651c0790ed5 0x75c129816108d2 0x181a651cca30bab) (w 0x1b2406a802d114a 0x19a46428ae300f2 0x305c3344ca784de 0x32a664f86f5194e))) (q (q (w 0x329c6548c8f1939 0x326c3914c9d993e 0x327e61f85a09937 0x1c8c21fc43f0e4d) (w 0x2b6450a85030d4e 0x140c2dc4ca7993a 0x241dd8ad9142a 0x329c0ec8c7b193a)) (q (w 0x9d613a855e8b73 0x1ab435885450b62 0x28c250ac5a104d6 0x9ac35386ad15c6) (w 0x275c3584a318776 0x31da653c3bb18f7 0x140457186d902d2 0x28c42d08ca718ef)))) (q (q (q (w 0x10fc64e80090b72 0x10fe64e8009194e 0xeec21f89d70e71 0x1edc358443f8012) (w 0x102463b87269463 0x285650a8a310886 0x16e263bcae316f9 0x149a50acc9d142a)) (q (w 0x1aa445e81b309d2 0x31dc3df85c70446 0x1a9435386ad162e 0x10242a283228b8f) (w 0x1ffa45ecc3f0f7f 0x1efc5948223069a 0x1efe2358241117a 0x32043df87c10e71))) (q (q (w 0x11bc2e3826b041e 0x16463f8bdf024a 0xecc64583af06ce 0x327421f807d142a) (w 0x1b6221fcc810b72 0x90428089d715c6 0x11be2dc8c9d18f6 0xeec23789d70e4d)) (q (w 0x16e421f80890012 0x9ac60b86f48113 0x1a7a237c69f087f 0x4940c945b98482) (w 0x11c408c45c7836e 0x3e400747bf8396 0xa441c080910126 0x81402d812506ee)))))) (q (q (q (q (q (w 0x1644424805d0f7e 0x83c110862700de 0x1bfc2a2825904f2 0x1a7c13586f30876) (w 0x16e4626834d0df6 0x224640846f15b2 0x2b6202ec46b193a 0x822049c69f087e)) (q (w 0x1bcc13c820f0f7e 0x1bfc12c807d04d6 0x16e4626834d0d3e 0x3204235805d0126) (w 0x189a02ecc9d0112 0x9e410782210efe 0x1a7c13586ff04b2 0x17664e808900ba))) (q (q (w 0x1742888ca30fa5 0x41c09c823680bb 0x7545a6820d10de 0x14c1db408980f2) (w 0x2f7412a83ff03aa 0x22604489db00ba 0xb42049c7e307fd 0xecc02e8c85101e)) (q (w 0x104207cc0890776 0x321400b8be10776 0x22607c8c8f0112 0x2243d387d115b1) (w 0x14145bd86ce81f3 0x2b6423585a10a06 0x17404480f90f4e 0xeec407800881f3)))) (q (q (q (w 0x136c45442d18766 0x22021bbc4d10802 0x233213ac54504ea 0x151422f8275080a) (w 0x1a9c35686b10d52 0x16452343b784d6 0x101410783ff0823 0x964221843f84f2)) (q (w 0x327c1db85a11892 0xc9c2ff43b7876e 0xb6434d895f0e92 0x101420a84010c7a) (w 0x9ac35686b104ea 0x1a9c280869a84eb 0x96421f888088df 0x16841bb82d908de))) (q (q (w 0x136c62243778a8a 0x140436a82d909a2 0x1ab439182590b42 0xedc13a846b06ee) (w 0x10fe0298c7e86ef 0x1e9420184d90322 0x168428086d905b2 0x9d41bb87270e3a)) (q (w 0x22407c846b076e 0x9c402e82d100ba 0xe343dc408980ba 0x3e60ec8a550a7a) (w 0x174138c2d113b5 0xb46496871e84eb 0x9a2044c2750111 0x5cc02d8b810172))))) (q (q (q (q (w 0x2f3a05cc1d504a6 0x2f745f080b900de 0x2240498405150e 0x326a05cc43b00ba) (w 0xa6c5658b7f0ae2 0x21ec3764275873a 0xddc1dd827486ef 0x10b423c866d17c2)) (q (w 0xd5c1fc838309a2 0x2a1c21d80930172 0x32040448579153a 0x15e4647846b00ba) (w 0xffa044c089150e 0xc5205cc05d04e2 0x15dc60e42719146 0xdd405c427596fe))) (q (q (w 0x322a02ec08900ba 0x1fa2044c04f00ae 0x174044805d013a 0x2e613188a08113) (w 0x17602e80ab0111 0xb4427d85010da1 0x15402b85408113 0xdde2bb86d885a3)) (q (w 0xede07580e90bed 0x1742dcc0d714e9 0x17406b894e8e3f 0x34c01689728f4b) (w 0x1c7c06b804f013a 0x1bf202ec7a500ba 0x19e4281826f101a 0x1e464a805d0e4a)))) (q (q (q (w 0x14045c585a08e3f 0x140439b857b1876 0x9022bdc05d0e4a 0x15ec2ea86af0fa6) (w 0x1c7c57186d70a02 0x16e402e87250dfa 0x9bc62a85a08af7 0x17439286790a06)) (q (w 0x32922eac079192a 0x1c7e2dc8b4d1716 0x1c7c3578c6b0481 0x2b8c36b87250a02) (w 0xffa2eac05d0baa 0x15ec2ea837501f2 0x9e452d8c028af7 0xb64563898e8bab))) (q (q (w 0x1e96110874c8e3f 0x1efe39d832d0c6d 0xe5e2cd83970905 0x1c3c38a8bb90ec1) (w 0x200a241c9210e36 0x1f060cb8199027e 0x22270c49f09c1 0x10dc36747d1820a)) (q (w 0x10dc36947e38dea 0x10dc30347e98df2 0x5a421b8152901b 0x1aba43dc55f02a7) (w 0x220630a873b1486 0x2ac53a845107fd 0x295a454c0c906ea 0x1f9c18a48bd8b4a))))))) (q (q (q (q (q (w 0x233606483c9074e 0x295429e83c90f71 0x3240ec837313ea 0x22a43e880c90b4a) (w 0x24b622f89ae9153 0x8ce47c823311e9 0x1c6a47cc93d07f9 0x1c5c388871d053a)) (q (w 0xa6c5b6493d8e2a 0x275e53c8716929f 0x1c724edc5970b1d 0x216638a871110b2) (w 0x23aa50ac0ab14ed 0xcb43114a4785de 0x1bac21c86d6865b 0x2ac571809294b7))) (q (q (w 0x29de22889748127 0x1b5a049c0c90126 0x1b1a196c439065a 0xcb437186eb0a2e) (w 0x3d407b896b035e 0x25bc064897501ae 0x1fc442432d8126 0x3242d28093065a)) (q (w 0x2c72196c7d10127 0x145e03f8ae31202 0x83422b8125115d 0x15c02a83ad1296) (w 0xcb403f80c90a2e 0x255c0a9890a865b 0x104410780c90b4a 0x1f8c3f4807f11ee)))) (q (q (q (w 0x22a4049832d12c2 0x1a7a049c0c90b4e 0x1b62196c69b086e 0x104228bc6ff086e) (w 0x35c07b88e514fe 0x2ac4ba8ae30f42 0x3242d380c90b3e 0x1bac53b80c88dd7)) (q (w 0x25e44b546eb8fa2 0x35c07a80f70c46 0x1f4621c896f0192 0x1b5c3e8897512c1) (w 0x3242d280090872 0x1bae06485a70dd6 0x11b4442c07d14cd 0x22a42d387769153))) (q (q (w 0xf441e789211086 0x32457882a90b9e 0x1dde375809308fa 0x203a454c2d711d5) (w 0x2ac03f80c91202 0x180a457c6eb101f 0x299e3ad880d901a 0x3dc5334a778442)) (q (w 0x257411080d70fd2 0x22bc2d2895701ea 0x116a533c0c90eee 0x54c5338a130f2a) (w 0x1ddc45785a512ae 0x29dc4ae47958192 0x14fc06b80f501ee 0x3242d289570f2a))))) (w 0x22bc3f486eb0126 0x32403f89350eee 0x53f8dd6 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,122407096840672632358789126),(3,807167736690852362737047683144),(4,1753174),(10,134156727836850),(11,95663820357678),(12,842269349062697110),(13,100616052613262),(34,14429921343),(35,990879889489084556),(46,9150620989087667724382),(49,1022377595532795942),(68,128658297176175),(73,15436537951),(77,1026919682966642856),(88,1026942225236975816),(92,563017031416029213),(94,1094498417932353582),(95,113810192122001),(99,927837191085932688),(100,1835103),(101,693638465322098830),(110,1080993118353580239),(124,1117026313083437239),(125,7969961828675268903062),(126,129205167079599),(129,927820696397815889),(130,14630510679),(131,12416393279),(132,9187573052624927580329),(133,14905419600110310195234),(142,279256165400182801),(145,2039903),(151,119857237205085),(153,74962256293718159898493070),(154,133603280773274),(163,1040455771153162409),(165,7416487435123968778406),(168,436897548205604886),(169,8929206029652008542303),(170,16376553623),(171,10994736874783114616842),(172,133605428519099),(180,1089984367642452046),(181,12550856870),(183,1085494518957662409),(184,133056611958907),(186,9150287705671201398812),(189,129206173704365),(191,15906078861),(195,101712409255968),(196,770176012641493006),(197,32989308715040),(198,5276264235127957438502),(206,1121524415823536303),(207,127006143865007),(210,121506236194840),(211,133603213631654),(212,133605361148074),(213,9150427335406826897560),(214,1094501715594895535),(221,1085492866602901649),(225,68723436617760),(227,16376553698),(230,1094492919233421465),(239,12550750269),(240,4612231007314720849945),(249,544969643799085081),(251,9150666051479267893455),(252,517946396499173414),(269,100617260572735),(270,1058448728716075159),(271,96768768655505),(281,8412728725739107090582),(282,1974367),(285,4538444011226526048294),(286,549472143847866410),(287,123707676123293),(288,67077592039483),(289,549471593488007194),(301,1085496716705767594),(303,1013412732240896145),(304,1085494518957334697),(312,8892357580805170086086),(314,8486430117692468551751),(326,10738704537),(334,4612231017211802509404),(336,1085496717511073962),(339,69823878784448976383066262),(344,1094495670428696791),(345,563016477834666016),(346,123709756661965),(354,1094502817254269129),(358,1053910488633172043),(359,12175328513094859710474),(360,16309305499),(367,128657693171867),(369,1490998),(370,1286297),(371,517946946456313882),(374,118209782366271),(377,1058460825156141226),(379,1094502817254269082),(383,508939747201384465),(392,563012079787941905),(399,4501523500931586908186),(400,88514847244336),(401,563017031415988283),(406,981897980947456058),(407,9150688571675958173881),(412,9150566928848098377817),(414,4464503913093844484121),(418,1085492869623087313),(419,1026944424327389329),(420,563012079788089376),(421,101713214660640),(422,1085496717980590253),(428,2028466291749516060052333485178886),(429,563002183981989917),(431,34760712756848120325087279),(432,12550840477),(443,113257952690235),(445,436896997979717657),(446,102816619372607),(447,113812004118673),(450,134706416476340),(456,534855082416361340200658010191),(457,58830180802607),(459,3837386691975651729495),(461,752161617823416390),(475,83572548182049),(479,129207784546474),(486,1121529911972421813),(491,1026938926232289433),(493,544997684231733273),(494,1121521666105114777),(495,7895990143215137570841),(496,810743601982406719),(498,1117015867454570701),(500,118209178165311),(505,8486511180284925698087),(509,4612235524110098858013),(518,96218006110353),(520,14161477815),(521,941321049181347888),(527,1026942225773822109),(528,14832771167),(529,684625766025912344),(531,123160135155868),(532,8707921672962785788108),(533,614091710584585833374241325254),(535,4243188036150737166358),(536,74961001577306090384318496),(537,508960090113040416),(538,517963990832963654),(543,14161469606),(549,68010157995616555272192150),(550,63229301342267),(560,194620672491619),(561,14430150809),(562,995357646566055968),(564,15705358563),(565,16242229475),(566,16242262243),(567,1035941176476033082),(568,101167352111273),(569,68723436617776),(575,1013424276105830489),(577,5030636817228664081772853971222616),(578,1089956879851757596),(579,4058752127206894788655),(587,131957100691567),(592,517972787127246910),(593,103366643679389),(594,544969643799273504),(595,1089999766509469807),(596,113809990828177),(603,1080992019110232231),(604,1117020816129196200),(605,1117024664621220008),(609,1094503917571096746),(610,15705260155),(611,36876296263881447094837295),(618,8670987641972487217325),(624,544997684231659537),(625,10738671758),(626,14430118089),(629,563017027590438954),(630,8892375592454766067885),(631,130307833036972),(632,131957301805228),(643,1116992773615460380),(646,1099011915513651410),(647,302091525319128637396870430752),(648,16242131067),(649,14497276117),(650,1117012562409168989),(651,119860592869471),(652,98414411309094),(655,129207784317098),(658,8855446081551400108064),(664,74961444159539076825546784),(671,131955355476063),(675,436896998114123801),(676,544965794635972625),(677,680106771759169623),(678,1121529913046376658),(681,134706416484532),(682,136355885252788),(684,842272098311438490),(685,8928926759743652298780),(693,74959156763273934492074016),(694,119858981978175),(700,16242262139),(701,9150620989089882316894),(707,129207784661197),(710,170161456540441796331366764112777616883778),(725,1026944424662892697),(726,51682885525526),(727,15089887040847405711394),(728,563013731606028348),(729,14499591248083033849922),(730,118478862892864009660907566),(731,12617998506),(732,12282183713),(733,927827293534535741),(734,1080983764786307162),(735,6457126115804482863136),(736,136355885326525),(737,131955220668523),(738,3187043),(739,1085468127255675049),(740,3187015),(741,4612208499212188868637),(742,15052993570294320398402),(743,127008090284239),(744,1044962122311327951),(745,9150688574425945243852),(746,453131393597969539358467031066),(747,2711851),(748,128104380104841),(749,1058459725644046478),(750,133605830910135),(751,10738688142),(752,508960089509019662),(753,1080977169931051089),(754,120960977617053),(755,9150666051479267508390),(756,126457662529583),(757,436899747228549145),(758,1058469622188712090),(759,1080993118353596618),(760,133605831188693),(761,8523413693780991590574),(762,1094504467595583690),(765,67077592039471),(770,125908444364911),(812,74962255690162136645107729),(813,1085496717980573866),(818,8966176086145891786930),(822,8412701696994047139994),(825,1094503914618085530),(826,131953073193023),(836,136351656902713),(846,8265105217604838694970),(877,1053965466496622688),(879,1121523314097201318),(880,614084153543460798323030212640),(882,1035951073422860384),(885,14362796127),(888,4612194978517702131759),(911,71032804604059206840533146),(926,1094495120471548102),(927,8855495625551522644155),(928,508960089509019718),(929,131956832059503),(930,125359158403281),(931,113813011112078),(932,436897547735916576),(933,131956831797359),(934,30789479956497),(935,14698602656),(936,9150621011629736509529),(937,9150666047626010296409),(938,12617998487),(939,806211411226935378),(940,1058459725644292241),(941,508958988453543953),(942,9150593986187708997784),(943,1094503917638443206),(944,544999334170386520),(945,12215238719),(946,8855495625550381531290),(947,120409074057386),(948,495447642164674619),(949,8966153550553756844182),(950,8486475169637500305608),(951,549501283859152958),(952,66524144877606),(953,1058466873409683663),(954,14698152089),(956,1094495670428688586),(957,8523422700980246069390),(958,8412692695292820635790),(959,133603012305049),(960,8634058125027915120782),(961,508940846780244000),(962,1058448728514674830),(963,127005942538415),(964,8855139751011073515552),(965,8855419025868775497821),(966,1080949679992578107),(967,1310862),(968,544999333096513592),(969,16308994235),(971,1053962173465280687),(972,128657491705979),(973,12483739711),(974,788225053955334286),(975,4612231017210325721117),(976,14765744338),(977,842269349196734606),(978,544961395582771217),(979,12483674175),(980,95667712679960),(981,427874403884441625),(982,4612231017210057252889),(983,123705125642382),(984,118209782169742),(985,133605831123122),(986,133605428519069),(987,563003285842886688),(988,136355885252793),(989,4169459590705384341542),(990,544997684231733304),(991,9150269675879394574368),(992,68915671633582329186009230),(993,7490080713748104462364),(994,1044962122311065775),(995,3579082724900308516881),(996,127008023109787),(997,824255500577480846),(998,113811198836890),(999,824254950418817166),(1000,72543445311171340215771223),(1001,14631256187),(1002,463901001410535438),(1003,102816216899757),(1004,8412728729038447321295),(1005,1040449725382910154),(1006,4280162600086766542898),(1007,4612194984014454849553),(1008,101167352135833),(1009,1035947774887903327),(1010,14698569870),(1011,1026944424327389391),(1012,1080983771161690207),(1013,121510465020054),(1014,563012083009675293),(1015,436899197539844125),(1016,1040432131183337622),(1017,4612194984015663063088),(1018,1117015865104793657),(1019,113811266068650),(1020,563016481593065532),(1021,963869287847886934),(1022,14315123807345938333762),(1023,98967590600828),(1024,103366643802285),(1025,8412557569709665771688),(1026,12550668441),(1027,133606032556210),(1028,16309330098),(1029,120409073827982),(1030,981897978128883728),(1031,120410953146463),(1032,544997681010171936),(1033,123157516910655),(1034,113811198787734),(1035,14429716634),(1036,1094504467595583658),(1037,1053941280395296874),(1038,4612231017210728382493),(1039,1089970077414260850),(1040,1094503917571162290),(1041,1121524408642306150),(1042,1085494517078286505),(1043,8006855317922267128010),(1044,1040432130981970062),(1045,10469482555),(1046,563013182722654270),(1047,1058448728716075162),(1048,128653330300989),(1049,1053962173397557326),(1050,16309330130),(1051,1058470170803519662),(1052,4501442453732627988506),(1053,131955220668463),(1054,102816686727318),(1055,102816686727321),(1056,131957100232815),(1057,1058460275534569670),(1058,1053965465556877359),(1059,1053965469784858720),(1060,123159933321309),(1061,129206173802669),(1062,8486322025807343861928),(1063,563016481593032760),(1064,562984042040131613),(1065,544999332425170969),(1066,74960116079502274337300512),(1067,30239791251481),(1068,72544183284495088586842192),(1069,86321998798998),(1070,118208037339289),(1071,136351858475181),(1072,508958988453486609),(1073,8486484158686758821927),(1074,123156980039743),(1075,7748434238013682426006),(1076,981863890114289680),(1077,131951865233469),(1078,10738704534),(1079,102816753819802),(1080,8634112156677162000526),(1081,33249407921889691792883726),(1082,309521584070567438007828676663),(1083,55616786528941771532173456),(1084,1117021357562339383),(1085,73148055794909252502093880),(1086,8855495625552529318092),(1087,1035945575932575886),(1088,9150422809263519162400),(1089,563012083009683516),(1090,133605092802743),(1091,12550586510),(1092,279253416017076246),(1093,1053944579131490446),(1094,563016481593065501),(1095,1008927826727501980),(1096,97310940299296),(1097,806178421918326806),(1098,103908010033184),(1099,136349642858551),(1100,8966198612941531087050),(1101,3837386685927263756335),(1102,120960977617083),(1103,544999332492271641),(1104,4612235521360111566877),(1105,1085492868750647503),(1106,3579064710501799034897),(1107,12550611086),(1108,129207382008013),(1109,1094498968963571890),(1110,7933045809333962743950),(1112,8043708243427744768027),(1113,96216797241383),(1114,14429716637),(1115,427874403951575069),(1116,1058448728581857422),(1117,508967238280806447),(1118,1094498969366200530),(1119,4501523521823851372599),(1120,14698561738),(1121,120410953302203),(1122,14161281178),(1123,837768498281513083),(1124,103915594293390),(1125,96218677321870),(1126,68916778573349585799012447),(1127,100063813263414),(1128,12349530278),(1129,508936997617008665),(1130,842269349196808334),(1131,3579091739247462580241),(1132,1085485721589465289),(1133,1040455773099507878),(1134,1089950282781990928),(1135,136349844701274),(1136,1058466323049865370),(1137,6899884008967600799776),(1138,131953073455153),(1139,131951059410991),(1140,129207382008015),(1141,14765744330),(1142,12282282144),(1143,508940846780121105),(1144,15101288650),(1145,119305132736568),(1146,68917073721256414755258518),(1147,1035946125889749142),(1148,66499000725604620499034319),(1149,427872754080096273),(1150,1094495120404332698),(1151,927840490828922958),(1152,123709622010006),(1153,8412692696942356586638),(1154,127007083249801),(1155,8412728729038447345864),(1156,1058469622188753101),(1157,544999334170386488),(1158,8412710711340798935190),(1159,114363102478511),(1160,133605160050838),(1161,123709085106318),(1162,8966104026902922150090),(1163,8671005660219488985293),(1164,14698070158),(1165,14698602638),(1166,8966144560948835467414),(1167,1080963428250878096),(1168,1026944424662982860),(1169,118761685475478),(1170,4612235524110098907218),(1171,136351858401432),(1172,120410617782426),(1173,8412728725738905714838),(1174,4612203994514123972682),(1175,1026944424931451080),(1176,1121523315976560841),(1177,14161281174),(1179,58829979639870),(1180,4612231007314721300512),(1181,123709890445454),(1182,9150675063626861944924),(1183,12550815914),(1184,1040432681274695830),(1185,1094506666081501295),(1186,8560329705972183711912),(1187,113813011087535),(1188,1094496219781808283),(1189,1035928531555958934),(1190,427872204324282385),(1191,896282853884354658),(1192,125908712800351),(1193,8966063473609245655096),(1194,1053945129088696474),(1195,1117012568180719711),(1196,36574175471427834958241839),(1197,981897980679020598),(1198,981897978665754648),(1199,100615851294865),(1200,119861130412127),(1201,34156212967058508257304590),(1202,125908444364895),(1203,1094477526070542490),(1204,1103450636370542652),(1205,963883579619401744),(1206,131953878589552),(1207,1080981572138434655),(1208,15101288601),(1209,85771571437601),(1210,14698340512),(1211,1094503917571063974),(1212,4464621024824554364945),(1213,549472143847800858),(1214,1094503917638443174),(1215,128657021952174),(1216,119311374598343),(1217,837769594638655542),(1218,1094495120471548054),(1219,544988885387018265),(1220,1094498968963555482),(1221,123155704971322),(1222,15101026457),(1223,1058466322915647686),(1224,14315123789751940145186),(1225,4538335941879778246681),(1226,68723436552224),(1227,1094498968359362743),(1228,124807925784691),(1229,131957099815024),(1230,36876480672772091640733722),(1231,127007620407462),(1232,1121520016703504534),(1233,8634067138824709456076),(1234,120409141239986),(1235,279256166004138009),(1236,8670992143371883397274),(1237,8670992152169519997106),(1238,136903627759817),(1239,563012083009732682),(1240,109412682498185),(1241,1094501167718318230),(1242,544992736026746935),(1243,1040449725517127830),(1244,436896997308817433),(1245,109962371203209),(1246,1026944424931295389),(1247,96217536315537),(1248,128658296397871),(1249,1099011914909311159),(1250,120407261945998),(1251,990912328639324365),(1252,14429937824),(1253,129207717552333),(1254,594281042256102091017231384687),(1255,3579078226248483471389),(1256,120960977658043),(1257,113810192154769),(1258,1085494518957400233),(1259,73148461258487305503301720),(1260,131956026073200),(1261,563013732344258620),(1262,136355885252797),(1263,4612235510914348630090),(1264,3800425643785434161174),(1265,563003285842837578),(1266,4612122919274195189789),(1267,508960090381475872),(1268,8486479672687237652682),(1269,8634058125577939419334),(1270,1117005969499996217),(1271,101716571013289),(1272,102816485294234),(1273,101708986810400),(1274,133605160050871),(1275,12013797530),(1276,9150404814659709632569),(1277,32988570443808),(1278,1058466323519676623),(1279,14497276083),(1280,1099011915446182062),(1281,563010432869818430),(1282,3468402267055859392541),(1283,1022377595532795974),(1284,1040445877025063113),(1285,4612185971318447603792),(1286,436883252742389785),(1287,1085496717980852429),(1288,10335993889),(1289,12349530272),(1290,14765744341),(1291,927827291655487521),(1292,123707272855606),(1293,562999985160208413),(1294,53332488683545),(1295,114363101986891),(1296,1067478470241165512),(1297,4243192539750297198647),(1298,1080993118353318063),(1299,436900847076179997),(1300,118761685926041),(1301,544999332425162777),(1302,123705394143382),(1303,52230829309984),(1304,6862625694617493258272),(1305,927841586246377526),(1306,123705259589656),(1307,8486466158589753508040),(1308,133605361270971),(1309,563010433071145022),(1310,1094498968695120082),(1311,1058449279075868826),(1312,127008090284233),(1313,562982392168710161),(1314,517946396499173398),(1315,130306893635789),(1316,1053962166686457949),(1317,1121529913046130869),(1318,8560329705974331457736),(1319,87971467542670),(1320,12349530267),(1321,12349530290),(1322,16308961463),(1323,1117026313418997970),(1324,534850550051423518200377278608),(1325,1117010369157464159),(1326,460557220555862567430465732640),(1327,1094503917571219669),(1328,133603213525146),(1329,1085463729074946190),(1330,1117021362931589240),(1332,133606166683855),(1333,436899197137412125),(1334,517974436596113470),(1335,563017031415988253),(1336,563016481593057309),(1337,128655343722619),(1338,12282232986),(1341,14698094734),(1342,517974437468553278),(1344,15704998011),(1345,1022384193340588082),(1346,1035927981598785678),(1347,16241868923),(1348,1085463728604979342),(1349,119856432111632),(1350,74962366992199753001500882),(1351,1044962122311000233),(1352,14497276102),(1353,1035947769452257382),(1354,123705595478158),(1355,123707608768654),(1356,120960977207450),(1357,1053963273782280396),(1359,114363102445743),(1360,8523422703179806228630),(1361,1080947480969617441),(1362,4612122919273658318877),(1363,134156727582907),(1364,8670987648019868508330),(1365,8670987648019868377263),(1366,128108541165735),(1367,1121521666105204940),(1368,133605831172283),(1369,1121529913046163637),(1370,32342566113845914739662862),(1371,102816619479190),(1372,134706416558269),(1373,1040428282691272873),(1374,8929206018656153878590),(1375,986406528444915883),(1376,136355885252777),(1377,133605831172279),(1378,1080962878159519856),(1380,1094478076094898330),(1381,1085481323207401670),(1382,6899884020519520125071),(1383,837765749569536142),(1384,55314481242008778347135058),(1385,1040455772025569454),(1386,12282183822),(1387,279256165937053721),(1388,102266259095598),(1389,103915862720668),(1390,103915862761628),(1391,3800466176182080364561),(1392,279253416822382614),(1393,113811735830682),(1394,123705327009934),(1395,103366643630231),(1396,103366643630222),(1397,752135226322731030),(1398,4169392032862683004953),(1399,14429667470),(1400,125908511481958),(1401,569507427775132106981965742102),(1402,1053962723422486682),(1403,97315168149536),(1404,1491007),(1405,846779546430947482),(1406,103366643679386),(1407,118210788769881),(1408,1094478076094898333),(1409,819754099772031039),(1410,100066027626524),(1411,1058470170803527855),(1412,9150512885652569923662),(1413,12214829119),(1414,128657558978720),(1415,133053121708095),(1416,120410080772283),(1417,1117026313418735794),(1418,4464621033075656900646),(1419,9150422813660022513722),(1420,1008923428546789520),(1421,1053944579802652841),(1423,396364601467985990),(1424,53332488675353),(1425,990912328639144093),(1426,1094503917571219657),(1427,1094503917571096749),(1428,1116976278793887833),(1429,614090803558139179633424580776),(1430,5030631863957386563715866889134251),(1431,9150679559526484951190),(1432,1116978477548707933),(1433,8892398125847945208020),(1434,1040455772025569327),(1435,1058466322915647630),(1436,9150593986187708530825),(1437,7969714099905612644415),(1438,9150548933144977547322),(1439,1117024664621293736),(1440,1117015867252736089),(1441,7896134288640320413774),(1442,8929233021562488823895),(1443,1094503367748239538),(1444,128104850071694),(1445,70730646931632093518160014),(1446,12550865079),(1447,3800466176732373311510),(1448,1080949679992873053),(1449,1008921775722152029),(1450,109412682432649),(1451,8043708236831480209423),(1452,53330273763357),(1453,1008925627905581208),(1454,517963990832963606),(1455,1085496714558021774),(1456,563003286044213277),(1457,4501523517975896342554),(1458,68726859481147),(1459,62126165450784),(1460,436899747497443360),(1461,8670983144970063831185),(1462,544997684231815238),(1463,73450914556265487358607560),(1464,8670996655768945770638),(1465,963853891463290969),(1466,1121496924677357718),(1467,4612231017210392829981),(1468,119860794867915),(1469,8670987648569691291822),(1470,1035946125621125183),(1471,1035941172315086919),(1472,103916131229846),(1473,12282232989),(1474,16308953254),(1475,70730646931632093517963406),(1476,7489927583114235363354),(1478,74962330076133126856122473),(1479,11745362065),(1480,1080960128574685200),(1481,12282232974),(1482,100616052621465),(1483,8707921672960638042284),(1484,8265069165717538734161),(1485,123706803404945),(1486,1080993118353195178),(1487,554644290319046350903282720827),(1488,1116991675178483832),(1489,113811803005103),(1490,1080992565912625264),(1491,136354072584312),(1492,10335928343),(1493,463918595744325646),(1494,1058442681200779430),(1495,62871780364736984255660168),(1496,8929151952371149709393),(1497,968375087236792473),(1498,1094498966815842487),(1499,1058470720626458811),(1500,136355684065397),(1501,9150675030637351862389),(1502,124806650757288),(1503,8412557571359201657000),(1504,8929151952371149840465),(1505,1090003059340124272),(1506,8929206002164486258781),(1507,129205234262191),(1508,1099011914909573335),(1509,1094478076094898346),(1510,846779546229620893),(1512,1040432131183337627),(1513,4464630029828476837910),(1514,102816283967639),(1515,68613513974664914764382374),(1516,1035930730914758806),(1517,1080993118353236138),(1518,103366643867802),(1519,118209849516210),(1520,1035946124346056878),(1521,69823878640316744065187990),(1522,1040449723772100783),(1523,118210050850999),(1524,8375664084311025746090),(1525,1040450275608486038),(1526,569508637365048019613859307578),(1527,554663031657595889401604014167),(1528,4243188036150669795353),(1529,128655343706227),(1530,1067478468093370536),(1531,1008905284121591904),(1532,1035926881885814886),(1533,74961665925842512922214550),(1534,1094495120404390089),(1535,134156727763095),(1536,32989107322927),(1537,549472143847866394),(1538,15033393248),(1539,74962366942651907742826585),(1540,810742502201974899),(1541,8966176069101918019757),(1542,126457662636143),(1543,9150679554580494622898),(1544,36573806464468972835561497),(1545,8892393620597305114769),(1546,134156727550135),(1548,128656685785135),(1549,1099011913835569335),(1551,3468402267055859392538),(1552,810742502202245148),(1553,8855401009271242760281),(1554,7896044216647773003834),(1555,7895909108658951888924),(1556,8523364136590689697936),(1557,837748703783444496),(1558,837753101829955608),(1559,1089973374606598168),(1560,981886983012835344),(1561,3800421136337515962385),(1562,8043618171438351753274),(1563,4169428079254035374094),(1564,684613671666475032),(1566,1089999768120082543),(1567,128658296504431),(1568,1080990366889271354),(1569,14698496093),(1571,1008923972597653593),(1572,1053968769125048378),(1573,1053968767111782428),(1575,131949650665584),(1576,133057014095984),(1577,136347697217651),(1578,136355683197048),(1579,118210050842687),(1580,5030636817228663879086128573128760),(1581,9150593952648576835612),(1582,4929207435027467398317500863725768),(1583,72543592520305420429623328),(1584,1080990369439408224),(1585,74961665921321318558793817),(1586,1089994267609227360),(1587,1080966173405634672),(1588,9150666047630171045977),(1590,9150593984536695742522),(1591,9150566911255912357917),(1592,118209782218815),(1593,1117024664419237999),(1594,120410080493719),(1596,837753100084658209),(1598,12550611089),(1599,116010759012502),(1600,16644964449),(1601,8264929563477825224847),(1603,113809789468817),(1604,56523849801488973494083598),(1605,945838393240854617),(1606,102816619511962),(1607,1058448729051619482),(1608,1080983769819603056),(1609,9150125554641588838432),(1611,136355146326136),(1612,100615851294873),(1616,8929187968523784953945)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dde32084370c89 0x54c2c8479590a2 0x3242d3853e915f 0x30a409588ec8a7f) (w 0x3241e48455068e 0x11564a880930a7e 0xeb449984590a7d 0x32403f880f08aa)) (q (w 0x2bc4154892a88ab 0x32403f8455066a 0x1bac29f809308fa 0x116c06b8a2e8127) (w 0x1514064825911e6 0x271c4d14455842e 0x1bae0338a448a7f 0xff2407c2d31241))) (q (q (w 0xb5449043fd904e 0x19e413189fa904f 0x1c6a495c73b0ca6 0x45c088811518b2) (w 0x295c05885ee926b 0x112406440b18be2 0x167c43582788893 0x17c606480f101ae)) (q (w 0x1ac44e3c0ad15f9 0x299e12a882b04c6 0x28ba53bc0df0bed 0x2740234a2f81b6) (w 0x21ea010c7770042 0x218440640478766 0x169c3f483d312ba 0x98c4d3487b8192)))) (q (q (q (w 0xf4c4ae89a78b3e 0x21ec01080c90a2e 0x225c58689511242 0xf4c04982e308ae) (w 0x115c3a740218192 0x8644d3487b8192 0x1f8c1b98a8c94f3 0x25441e483b30f7a)) (q (w 0x3241e9895d0432 0x11c4ab809312b6 0x257410c85a70fd2 0x8443d895b12ae) (w 0x8606483d30126 0x1dda023c4370ded 0x11240104437934e 0x11e02386d08043))) (q (q (w 0x1126049821705c5 0x185a43dc0d706b5 0x17c443d89a790c2 0x276a2f8c0c901ee) (w 0x1374131887b8a8a 0x18dc318863309bb 0x32407a85f10c5e 0x17e443086188be3)) (q (w 0x30c1ff49db8c9e 0x17c41b7898514ff 0x3c407a80f713b6 0x1124064845b0b4e) (w 0x2ee42c845f18042 0x19245e489db84c6 0xa6423a847b0e3a 0x101420c84170836))))) (q (q (q (q (w 0x17c606485970be2 0x24422d838f120d 0x83c344807501ea 0x24638d80930192) (w 0x116c06b80f10ad5 0x24449780c90b3e 0x17c4048c71b0e76 0xeb21c7c0210192)) (q (w 0x11241ad456b94fe 0x84064845b01ae 0x17b4056863c86b7 0x1924328829908aa) (w 0x3c404982e306b6 0x32422d856b06c6 0x1ac21adc021071e 0xa642f680ad116e))) (q (q (w 0x11241ad871d0caa 0x15ac1b180f101ae 0x841c780c908b6 0x32422d856b06de) (w 0x276c324435b8042 0x115614c85970e3a 0xdbc41a8a8d0ed9 0x106420b841b08aa)) (q (w 0xe3c064835b080a 0x8406480910042 0x35c07887948123 0x85c064859f08b6) (w 0x145c4ab809312b6 0x26fa1adc0910042 0x220c3f4438f80ea 0x98c20280470b4e)))) (q (q (q (w 0x3241ad89bd0eee 0x11e04889510a2e 0x2c423383730ed9 0x25441ad80210b4e) (w 0x8602380c90122 0x11e03a89331451 0x1ddc1318021115d 0x145c1ad8405137a)) (q (w 0x165c048895112ae 0xda44d140218192 0x1f445864091852a 0x2406485a712c2) (w 0x10e436c40b18042 0x2c452d435b8012 0xf0431140b18042 0x115650a82988833))) (q (q (w 0x258449780b11396 0x86064802112ca 0x2c606d80e50bf1 0x35c07a868910a1) (w 0x17b604980c90b3e 0x1fb437d45f18ca6 0x12142a28bc30e56 0x21ac485864a8edb)) (q (w 0x165c3b6859104c6 0x205405488708eef 0x24c0198a9f074e 0x18ac4bc860a8f2b) (w 0x32406b80f501ee 0x1c9c3f6864a8fa3 0x1ec48848838dea 0x22de0648457115f)))))) (q (q (q (q (q (w 0x1be43bbc40f0eed 0x1572483c64f0e6a 0x269c31b476d8eda 0x241c441849f0eda) (w 0x1bda3b6c0c90b4e 0x1db4326872f0eee 0x1cca3b6c0c90b4e 0x1cec39686530fda)) (q (w 0x22dc3b687778dfa 0x3dc22b88970b9e 0x169c01080f101ea 0x220e064809305c6) (w 0x32403d87c91201 0x11a41b988bc8f93 0x8445783c90f92 0x85c3b648b78192))) (q (q (w 0xc5a3b6c09305c6 0x1dda16fc0d105be 0x11c16f802f0eda 0x7dc441845b137a) (w 0x11b406485a70042 0x29dc30c42df916e 0x15845c68bc28edb 0x1dde06485a70abe)) (q (w 0xf2406983a70ef9 0x7dc3bb43a78192 0xb8c44b846d0b4e 0x19e23bec0c90126) (w 0x1df431a861511f6 0x1e5444b83a7005e 0x7dc16f83b307a6 0x169c01088b708da)))) (q (q (q (w 0x220c064809305c6 0x22bc1d2883485bf 0x24f423f89d68efb 0x2bc438a89eb0efa) (w 0xb7c14b871b0e3a 0x8406485a71106 0x185c53785f885bf 0x8ca23fc59711ba)) (q (w 0x243c16a859780f6 0x21ec33d477d8192 0x93c64482550cee 0x136c4ff80a911ca) (w 0x134441b8029005e 0x169c2cd82d5062e 0x136e2e7846b0192 0x24aa2cbc5970191))) (q (q (w 0xc5c01788e509b6 0x35c3be859705aa 0xeb402b80cf01e2 0x3242d388af00f6) (w 0x1c5c538871c89b7 0x136c32486f30e36 0xeb402b80cf01e2 0x166e06488af00f6)) (q (w 0x157c31a894d0c29 0x2f402a853d0a86 0x272441b40bd8192 0x24041d280bd08d6) (w 0x243c4668315005e 0x115c1d98827074e 0x166c1e988970f92 0x24c171802105be))))) (q (q (q (q (w 0x1ef438a40bd8192 0x225c05e871b15e2 0xb8c2cd83b307a6 0x24c06482df0b4e) (w 0xdc42b540bd8042 0x2f4497845b05bf 0x174462c43158192 0x11dc38d89f91792)) (q (w 0x11d4088847b022a 0xff21d3c093022e 0xe9c4978315101e 0x8406480bd0b4e) (w 0x10040628316817b 0xc561ba87a0818b 0x32449782b508a9 0x2f400481050042))) (q (q (w 0x24ec02983fe856b 0x25140558033102a 0x41401080c90126 0x44423a80bd0012) (w 0x24d21d3c2b508ee 0xe5a1fec3f9106a 0xc5438b89d708be 0x1c3c51b849f07fa)) (q (w 0x21f44fc8711074e 0xa5c38d871d0e2a 0x45c23a8111022a 0x169c0048105056a) (w 0x24c0648021017a 0x3241e78a408043 0x22ba05ec02112c2 0x157215ac0c9079e)))) (q (q (q (w 0x1f8c24f82b502a6 0x11242d387e9017a 0x324010896112ae 0xa8c26d89ea817b) (w 0xa3c0648009079e 0x2f408280210526 0xad623f8614817b 0xf3c05e845105bd)) (q (w 0x9f216fc0c90042 0xb7c3a743978162 0x10e432042df817a 0x3c42f683a78c86) (w 0x32416f835b07fb 0x28bc3ba81a48893 0xe9c53382e3042e 0x296c04980c90836))) (q (q (w 0xc5405e82df0892 0x10e436a4455817a 0x22341d3447f8dd2 0x2f406484050836) (w 0x2a6226dc2df14b6 0x85c43a869b015a 0x136c00482e30872 0x2f4049845508fe)) (q (w 0xb7c1ad844914b6 0x35c4bc886a8893 0x98c2fc80c901e2 0x115606480f701e2) (w 0x185c39a81af0f7d 0x167c22a827889b7 0x114418a445581ae 0x136a2aec0c9017a))))))) (q (q (q (q (q (q (w 0x32407b80f501ae 0xa9454f8ad289b7 0x15ae22480210126 0x18cc31884dd0c31) (w 0x3d407884550c5e 0x157426d85f10192 0x169c22880c505b2 0x1a240788449017a)) (q (w 0x31604980c901ea 0x167c34483970349 0x169c472841b0126 0x324055837507fe) (w 0xc6401780bd153e 0xe5e2248021054a 0x115606287750179 0xdd452b4397872e))) (q (q (w 0x2f4010829108d2 0xb644784397872e 0x2f4064839709b7 0x263c23643978892) (w 0x2f401082a50ad6 0xf043bb83970892 0x861cb82df0012 0x3440198aed0cf1)) (q (w 0x1eac06d86af015a 0x8434a87330ca6 0x31422480930d12 0x2f4064841b046a) (w 0x2ac54c4021834a 0x115406280bd0042 0x1a0c21c86808043 0x10e431240bd8126)))) (q (q (q (w 0x85442840c58c46 0x3242d2802085bf 0x21821cbc4210043 0x3dc4ae880d112e) (w 0x24c4ad80c901ea 0xf2445789608843 0x324430880d068e 0x8644a889610042)) (q (w 0x1fa44ab809312b6 0xf4c4574449846a 0x2584064844912ba 0x203428983468893) (w 0x258401080c910c2 0x256c10c88f312a2 0xf4c02344558126 0x54c22a895d008f))) (q (q (w 0x258406484210892 0x54e11a87e912ae 0x54a210c07b12c1 0x1d6a0a9c0c90b4a) (w 0x112604980810d12 0xcd422ac921115d 0x13760a980c90042 0x137438d885915e1)) (q (w 0x3240a9833f063a 0x39422444dd8042 0xa741f7892c8893 0x181c30b86130c1a) (w 0xd0422486150c1e 0xcfc26e846d03ee 0xa7601080c902a6 0xcd414e87150b2d))))) (q (q (q (q (w 0x840648153067e 0xcd41d98482853b 0x32419f846d03ee 0x1fb431841f78042) (w 0x186431b86270c5e 0x54c19f80f101ea 0x165a1f7c0210192 0x3240a98021066a)) (q (w 0x3c03a80948893 0x45c088862b0462 0x7dc14e83ef0892 0xcec1a0809309ba) (w 0x240a980210192 0x104c01041f7820a 0x16940fb4231835e 0xd8c29f41f78192))) (q (q (w 0x7dc010844f068a 0x17b4327429d8192 0xa7606480f1053a 0x3c414e85ed0c91) (w 0x24bc29f429d8192 0x840648bfd06de 0x1d3c0fb434583ee 0x169c38a429d853a)) (q (w 0xa7411a873487df 0x1a2443082b4853b 0xd1c15b83d7034a 0xbc420b841b125e) (w 0x8404980c9080a 0x6961a2829d03ee 0x8420082eb05b9 0xdc429f42b583ee)))) (q (q (q (w 0x6960fb8021034a 0xd4c06480f70e9d 0x14240d28293052e 0x6960fb8021053a) (w 0xa7601087d90191 0xa64490836311f1 0x84064833b066a 0xa760d281f7053a)) (q (w 0xcc06880ad10e1 0x117c3e889590cde 0x2f2440f85d10e1e 0x1c6c34587110e2a) (w 0x44423d811508ee 0xcfc14e811708ea 0x8404980c9034a 0x69606485a503ee))) (q (q (w 0x1a6a14ec7150531 0xc444b542b790ea 0x21d423f8091068e 0x7dc01080c9042e) (w 0x1a6c0d28965017a 0x28400483a70872 0xe5c0fb82b5015a 0x69411a896f14b6)) (q (w 0x7da048c1a506b6 0xcfc14e8397142a 0x8404883350676 0x1a452241a58192) (w 0x1f9a14ec219046b 0x32401082b5942a 0x1c44118860a85bb 0xd041cb81f705ba)))))) (q (q (q (q (q (w 0x69401080c90122 0x69438e82b4834b 0x7dc04880c90042 0x24606485a5072e) (w 0x11fc21c8219056d 0x2f41ad800914b6 0x86421b8516834b 0x20320fbc09312b6)) (q (w 0xf2413c834701ca 0x258401080c90b3e 0x24c4ad821912a2 0x203407282fe8127) (w 0x3242d387e912ba 0x27fc030805a8463 0xd1c2108367013a 0x9640fb80930462))) (q (q (w 0x258428b80210192 0xcb44ae895712a2 0x1152030c0c90b4a 0x1de41b782d7106a) (w 0x2f2049c0910192 0x1ed41d38a5b14f2 0xe5c030809306b6 0x1841cb8093018a)) (q (w 0x32422c874e8127 0x1840d280bd8042 0x2f406240938126 0x18609180610126) (w 0x3244b084591391 0xd2049c0610042 0x2594129834702c2 0x33c068807b00a2)))) (q (q (q (w 0x84064844f082e 0x322062c091015a 0x2f41ad88c507fa 0x24c05680c507fe) (w 0x954600406180c2 0x3242d280608127 0x116403d80fa80c3 0x2f601080c908a6)) (q (w 0x31603081050012 0x21f423a892f11d5 0xcd404880c505b2 0x324030833b067e) (w 0x11e426840618042 0x25c406440c588ea 0x2f4030c15300c2 0x1f6447540bd8012))) (q (q (w 0x41416c887d08ea 0x18419a833f017a 0x8604880210192 0x18f2030c0b10ed9) (w 0x1682048c61f01b6 0x13dc39440bd8042 0x3ac30140c98b86 0x8450240fb8d96)) (q (w 0x48e0108240820b 0x110a0a9c0e90c5d 0x8446b41a58042 0x18a4072860883ef) (w 0x13f43644231876e 0x32436842418dee 0x11d458942b58b86 0x8422242b7822e))))) (q (q (q (q (w 0x54e0a9870485bb 0xbfe36584fd0e09 0x62a188c9f31281 0x38c322418b84ae) (w 0xcee2dd86d8865b 0x1e0a19fcaf90179 0x234c31b434184de 0xd1e0fb86a0868b)) (q (w 0x1b821a9c1d11005 0xd4c127435b8042 0x76c4aa435384a2 0xe9e01085fa872f) (w 0xfc20fbc0eb03ed 0xad405e43b78042 0xfc6051813487af 0x234a1fec1270dbd))) (q (q (w 0x1b4c340862301d2 0x68c3f944138d96 0x176010805c8843 0x8fa0efc1df04f1) (w 0x484348423f84aa 0x16244fd44378e42 0x110e50b86ca8873 0x111632780e30e0d)) (q (w 0x11260678c8301a9 0x1b5a227c0e313cd 0x13f4396416982d2 0x13f439744538dae) (w 0x841ce44558db2 0x111e0108446873b 0x11021fac02107e9 0x841d044418042)))) (q (q (q (w 0xe8e01083a28743 0xfda1cfc021073d 0x8418343f78042 0xc260108308860f) (w 0xc0a182c0210609 0x8418543038042 0x1166010882c8617 0xe4222fc02114d9)) (q (w 0x8455243918042 0x1136010844c88ff 0x1a00bc021002d 0x845b240078042) (w 0x13760108b608907 0x289a28bc02114f9 0x8456c453f8042 0x15ae0108c1e8abb))) (q (q (w 0xe4a2cbc0211405 0x843b443938042 0x167e01085ac8b37 0x26722d0c0210edd) (w 0x8455e45ad8042 0x17b601089e48b77 0x15ea287c0210a1d 0x25c1fb40218042)) (q (w 0xe7e034839e8af7 0xe822f8c40f0209 0xa6c1d045fb80d2 0x71c2a781188c0f) (w 0x1a0e03889108c4b 0xe8236fc2cb060d 0xa45d546e1853e 0x1da655681928eb7)))))))) (q (q (q (q (q (q (q (w 0x19423b6caaf0b9d 0x168c398476f88fe 0x1df62d287088eef 0x5a3c1c1c30d59) (w 0xd0413c820f0f0e 0x1eae4ca87388f2b 0x1d323dacb670ced 0x169c39847bf81ca)) (q (w 0x1f4633b81a30f93 0x8241d681e70709 0xe160ea8bcc83cf 0x1cda3f1c0eb04f9) (w 0x102439c47e98b46 0x1fce107874c8fdb 0x200e04f80ef019d 0x82a0f3c1e70add))) (q (q (w 0xebc0f382bb096e 0x32620f3c3d90456 0xc7422044b7813a 0x203e27c80bc901b) (w 0x21b432848278e62 0x2f2416c0d701c6 0x1b441648358a0a 0x1442416c0e90c66)) (q (w 0x2f2428ca871646 0x218636a885989ee 0x1942438c4f30179 0x21d630980df05ca) (w 0x2a405587a70b75 0x13dc03680cf137e 0x1e3a2ddc0d710ea 0x16ec36a887b805e)))) (q (q (q (w 0x1c243e4887501ae 0x272c28845bb905a 0x8fc35648758af2 0x8fe39c847304ee) (w 0x9bc356825f0ced 0x2e3c00b425f84d6 0x1cc4110823f0346 0x35c2d285a70e6e)) (q (w 0x184c06d865104be 0x1c242dd863301ca 0x261c39b423f905a 0xb1c008425f8e12) (w 0x9de13183408023 0x1a4a163c3f90bdd 0x13e41d3447391a6 0xafc15c898e8b77))) (q (q (w 0x81e0ea82068573 0x2f5215fc0290615 0xd741d1430b83aa 0x1e063c0831a8747) (w 0x9a21c2c2670709 0x584542482d8836 0x22361ae83b69107 0x2ada45bc3bd0865)) (q (w 0x5cc64648bd8252 0x822466c0ad17ba 0x4ac24d48d78452 0x2d2429185e691bb) (w 0x2a443748f1892a 0x23e66388af891e7 0x13a626984e90ec9 0x16b23b2c05101a9))))) (q (q (q (q (w 0x2d7c08c48fb881e 0x242e12b82e6920f 0x244604c82cb0ad5 0x5a495c4fb0e09) (w 0x22405e47638ec6 0x24ce5498726925b 0x55a0efc16103bd 0x1d0a0abc2cf0bae)) (q (w 0x1e72167c2b508ce 0x10140d245d782ba 0x24d619982dc8f3b 0x13cc49ec5730179) (w 0x254627c8962929b 0x2f24abc4fd0179 0xbc18c495989fe 0x25762b9895892b7))) (q (q (w 0x13062c984c107e9 0x258613382650231 0xed61da83b90b99 0x25ea1dcc051105d) (w 0x140405e45cd84b2 0xd661ac839c92c7 0x1ff619583310ff9 0x8224b2c4970179)) (q (w 0x1c545df8ac503d2 0x31444b2496b824a 0x1b4c55a86f892cb 0x20543738029119a) (w 0x1ca44b28c5701aa 0x2a44b3846b09a6 0x1c844b5817d02e6 0x25965ee88cd8256)))) (q (q (q (w 0x23340ad824d00aa 0x1ccc5e18a6e849b 0x1cd40f68225154e 0x2764207883d0c9e) (w 0x93456280af0df2 0x193c4668735024a 0x1e455b89650146 0x233627a8122849b)) (q (w 0x2596397840f0c99 0x100a4b5c2170d5d 0x2384540496f80aa 0x1e440949798fa6) (w 0x204c60280bc9027 0x5c41787049027 0x2aea4cec50309f6 0xf042fd49a3836e))) (q (q (w 0x269e1dd81a48bf7 0x9ac395817110e1 0x25fc57a41718d5a 0x12744da49bd815e) (w 0x275e16c87469397 0x5840ca81370f09 0x146628c869293b7 0x34a295c52b1455)) (q (w 0x127c24349e581ae 0x88c0e48208890f 0x100444784028393 0x27ae0d98118911f) (w 0x2f2501c5110179 0x15c43194a058e96 0xa7c1d14a158c6e 0xbce17582f28747)))))) (q (q (q (q (q (w 0xf7a50bcb530349 0xf7e3d4886504de 0x9ea3d4cc230e0d 0x2e643834a2790d6) (w 0x30641d345e38bc6 0xf7e1ef81a4945f 0x1be251bc16109a5 0x15dc3934a5b885e)) (q (w 0x1d0c05e4a678d4e 0x1ac452e869e94db 0x160c3774a5d8d56 0x29e61338b0094ef) (w 0x10443dc88d70c49 0x265c3d9847b00a6 0x4623dcc1d71386 0x6924cbc13910de))) (q (q (w 0x168c3554a7d984a 0x2a4e2d286a094ff 0x1f3254cc12b11b5 0x19822efc0330bbe) (w 0x197a54ec26b0152 0x22f402e4aa580f2 0x46443288d70cf2 0x94c2ac817301e2)) (q (w 0x33c5ee81d51702 0x19bc1358661154a 0x9bc1368a9d0cbe 0x205404b83f48cbf) (w 0x243c165859900f2 0x19e605488148cc3 0x205433c80ab0d3d 0x198454ec07904d6)))) (q (q (q (w 0xcc03c89128cc3 0x198632f8af90cc2 0x2be4330840f1539 0x1e457c46618cbe) (w 0x3c4443863c9227 0x9ac330891301a6 0x2e22330c65f0066 0x19e43584a9d86ba)) (q (w 0x2be4330807904d6 0x27440a46618cbe 0x4040838ba2954b 0x244c01980d3154a) (w 0x1986330865f15f2 0x1544e782ed1849 0x2ac4c5863d0d3e 0x692489c26b110e))) (q (q (w 0x35c48949cf9092 0x2e6c019881501a6 0xcc06980ef137e 0x2be432f866100f2) (w 0x9ac054869a8cc3 0x197a489c0d50cc2 0x1984135869b159a 0x244c05481d5041a)) (q (w 0x2be413586610d36 0x2f432fcaf900f2 0xc6c17583188cc3 0x2ef453c864085d7) (w 0x1f8418dc22709ba 0xeec36c81d71626 0x1f8636586d70d8e 0x169c3f080730391))))) (q (q (q (q (w 0x9544c347e18b46 0x244e26e86411602 0x1b1c1dd87e10c46 0x168c36b85a70d96) (w 0x244a3f0c6d90cbe 0x2bfa489c65f078e 0x2c4c106831b0922 0x188c0e68bb300ee)) (q (w 0x1b5c3f0805d1226 0x169c0eb86cb0db2 0x2a464741cd8b46 0x1bc5da876b08d2) (w 0x29bc329431b8efe 0x28c2a185731662 0x119c4aa8a010e5a 0x1dfc0378bb50fe2))) (q (q (w 0xc6c3f0c73b03ae 0x27d40048b410776 0x1f82489c5a30766 0x150c0f682370abe) (w 0x82460d8129041e 0x75c0278057041a 0x1ee623387b88fc3 0x5cc0eb8ae312aa)) (q (w 0x221253cc9671592 0x1f8453c48858552 0x18d2489c9130b46 0x168c489805d0636) (w 0x21244b48c1a8637 0x99c12a80af00ae 0x4e408c8801105e 0x8243b581c908d2)))) (q (q (q (w 0x75c15b8b2f041a 0x1c34602806f0b46 0x29ba489c31b0c52 0x2bc2a186471092) (w 0x15cc4aa8a010146 0x1fc459784670e0a 0x1c34314891300de 0xc6e2d181d70636)) (q (w 0x4a449381ed17ed 0x834104876b1836 0x244e0eb804f00ae 0x1c0c3b585031025) (w 0x2b241cb81730f72 0x1ee600b891312ce 0x204a489c0790fe1 0x6aa4b4c04f133a))) (q (q (w 0x2cbc104846902c2 0x1ee40d6870312d2 0xc6c2d1808103ae 0x30544cb820c8357) (w 0x225456441ad82aa 0x3a41e382210fc2 0x5cc0eb81ac8f73 0x1bf20d6cac912ce)) (q (w 0x150c2e085b102b2 0x2b2412a81ad12d3 0x1cec0eb82b70fc2 0x111a3dcc5a30f72) (w 0x2d043dc47e181ce 0xc6c04085a3110a 0x9544b447b98356 0x306c02b81ac92d3))))))) (q (q (q (q (q (q (w 0x2c0426e8652835b 0xecc603496992d2 0x75c15b81ad12d2 0x6ac3dc805d0e76) (w 0x6ae2d1831b0102 0x73215bc3bb088d 0x6ae32f85a70356 0x2ed20e6cb67002d)) (q (w 0x1b4c36b849f00c6 0xc6e36781ab0e86 0x1b3418d85670359 0x119c4bf431b8236) (w 0x75c3f889c31836 0x20cc05e46cf8406 0x1fc400b84f9137a 0x6ac369865f03ae))) (q (q (w 0x302c0be88188f73 0x7b408c87b902be 0x80c09c831b0d9e 0x69c0eb8a530d9a) (w 0x1b3e5de88068637 0x75c4b38173132e 0x2a40f4c1e90272 0x1ee60eb820d0412)) (q (w 0x250c248818d0f01 0x2bc0a680170ed6 0x2b245e588011816 0x6b40f68bbd0f72) (w 0x82409c811b08ea 0x8245da81d7041a 0x197c18d807903ae 0x7a4564418d8356)))) (q (q (q (w 0x6ae0eb8209041a 0x259a0d6c24712a9 0x13142bc81ad015e 0xb445e88468835b) (w 0x6aa0d6c1ad0af2 0x15e40d681e980f2 0x6b40548ac8835b 0x11e45fa41ad8af2)) (q (w 0x1b3e36781188637 0x19320d6c1ad1501 0x3223b5c63d0b02 0x57c32d40c985f6) (w 0x1ee604e895e8cb7 0x291a403c8a50cbd 0x1f1c32f483385ea 0x1eee13787ba8f8f))) (q (q (w 0x2722452c9e10cbd 0xcc5c3495f81ae 0x2156137885492cf 0x17523c4c26f0f11) (w 0x9ac18845d584d6 0x1762ab805c8623 0x79a3ddc4f90f75 0x584274407780ee)) (q (w 0x13a615283fc83cf 0x4624b4c17d09dd 0xe34234829909d2 0x14f449483cd15ea) (w 0x15e4404889d0a82 0x94c4d2817302ca 0x13a654084c5015a 0x13a236dc6db0e19))))) (q (q (q (q (w 0x13a62bc84c506ea 0x15e444e85c10a79 0x13a42628a81134a 0x13a6262857906ea) (w 0x1a624bfc0a110b5 0xc5a4cec6bf0b02 0x25ea4f0c7471442 0x2643234a01812e)) (q (w 0x291e2bb80bc9443 0x6b60d681d70f31 0x30da0ebc11b040d 0x15dc35042078056) (w 0x15e405e4a798e1a 0x2dcc2048626954f 0xe5422382dd077a 0x2ad663c86a0955b))) (q (q (w 0x2af630f82210d5d 0x19f2166c2cd0dfd 0x85c399496b92d6 0x13a405e4ac78d22) (w 0xc1c2f08b989593 0x2b363e980bc860f 0x155c34f8b170f6d 0x52e0a582ac95b3)) (q (w 0x1b62576c3250611 0x234c3114aff8812 0x15d43864b018d02 0xecc3db4b1d8dde) (w 0x18f413186b096bf 0x233c431482b9056 0x1b22431c9330242 0x6dc4f548cf95fe)))) (q (q (q (w 0x1b5c280872493d7 0x560ed801495ff 0xc6e268831b09b1 0x1fc226cc0330fc9) (w 0x117423585330382 0x13d43934b618a52 0x2143e64b658e6a 0x2f1439c4085902a)) (q (w 0x19f42be8692970f 0x260e4c186969713 0x2e2e37985830d49 0x1b8229fc3b30a7d) (w 0x37c30446e180d2 0x14e25c6c9730c8e 0x15dc30f42c7858e 0x281c1634b998c6e))) (q (q (w 0x299c24e85a30b2a 0x2a04160898f04ea 0x2a1c16280090576 0xaee2b184b10fa6) (w 0x1cf2162c0e91731 0x1d7c13a800907aa 0x2a043e98a870536 0xdde1bb869a858f)) (q (w 0x29e42ca8aed0e69 0x15dc57686aa87ab 0xf5653c859507aa 0x279c3e980d71389) (w 0xa420286ab0e7b 0x15dc39e8734931f 0xf540148405131e 0x168c2d28a79085a)))))) (q (q (q (q (q (w 0xaec1638291051e 0x29447043d586ee 0xae443e856f0a6a 0xaec2d2842d07aa) (w 0x168c543828f0522 0x2522052ca810fa6 0x107c14c888f06d2 0xaee16c85ef08ea)) (q (w 0xbc448b836f1229 0xb642f784670576 0x27a405588fc8577 0x11d423382bb0e8a) (w 0x168c54382d90bde 0xaee0528a810fa6 0x1c7420f844f0ca9 0x2943e984050aee))) (q (q (w 0xddc53c85a312da 0x279c4b643d58576 0x18f4071837714f2 0xaec1ea86a5083e) (w 0x1f4c2d1840514f2 0x20ac13c42bb814a 0x19542cc80e307ab 0xaec1078a79083e)) (q (w 0x15dc38e87d3125e 0x20e041897e889f 0x68c04180930175 0x28400f840d002e) (w 0x8bc11686170ffe 0x166406b82c501d6 0x29e4107896d0fa6 0x15dc4b689e7003f)))) (q (q (q (w 0x168c202842d14f2 0x113c0528291051e 0x185a049c5a506ee 0x9f400b81af0062) (w 0x83c2bb859916ce 0x1d1c2d2842d003e 0xa44052809305b2 0x1f4c2bb844f051e)) (q (w 0x7e2d1896d1502 0x24e3e9837512f1 0x24a052c9e706ed 0x1f4c54380a50156) (w 0x29e42d1840512da 0x20c036808e8127 0x3ac1f185ff0016 0x38c31e841f058a))) (q (q (w 0x1a943e9809301ae 0x169415d8a79003e 0x44408a88c68017 0x2c475401f822e) (w 0x1f4c00f83dd05ae 0x10cc1bb40839502 0xb142d1896d0766 0x24e04185a514f2)) (q (w 0x24c15c89fd07cd 0x20c54087d30b4a 0x15dc30b4083872a 0xb5c55740938bfe) (w 0x2a1c04180090ef2 0x7c54087d30016 0x25b43a08a788107 0xddc16585a30b4a))))) (q (q (q (q (w 0x2963e98a8105b2 0x2413a84b1058d 0x2c3e980830562 0x2c3d04083950e) (w 0x20c05240bb8fa6 0x2a1c05d83690532 0x2a0416c801f05ae 0x15dc32a40838fa6)) (q (w 0x23ac3e940a58c7a 0x111a005c00b0106 0x3b44e240838bc6 0x28e0518a3e8177) (w 0xe9a116c1c51435 0x22145a342b98a06 0x188a15dc1d906e6 0x2eac30142c58a02))) (q (q (w 0x127c44d42c78c1a 0xf7604c83f4872b 0x7ae04a81eb011d 0x2f21f1c2570c81) (w 0x13f440d43e78016 0x12c60228a54889f 0x14d638580eb0c29 0x255a2f7c2210c31)) (q (w 0xbec330473d8ae6 0x15e40e884e89037 0x226e23382d083a3 0x18a21b2c3651479) (w 0x191a463c61901c6 0x1b44df491581b6 0x25260af8996922f 0x94a4abc50508b1)))) (q (q (q (w 0x76c33249499292 0x25e64c48a568ccb 0x122609085030911 0x1f722ecc1490bb1) (w 0xa624c4c545038a 0x17924c7ca5f164a 0x23124f4c36b083e 0x76c2bc48c5813a)) (q (w 0xc9c3f04a0789d2 0x28f617d818c8fc3 0x281252fc3bb0739 0x6b42884aed8302) (w 0x18c41bd86e6835b 0x20de16a8836964b 0x1c325a3c3930e21 0xd2635087070692))) (q (q (w 0x2e2a53bca770d41 0x18da5d9c5111386 0x31d25dac6270aea 0x144416c830b048e) (w 0xc2e3aa8a3d0af2 0x11aa5dcc0af1919 0x15c43844bbf917a 0x275420d805d0e1a)) (q (w 0x161c39f826918aa 0x2e0408c88d7177e 0x100c2008bdd00b2 0xc2c5dc815f018a) (w 0x28f42bc851105b2 0x31651e8511015e 0xcbc104430b950e 0x31400583750a7a))))))))) (q (q (q (q (q (q (q (q (w 0x1f4c18581d909d2 0x3143e9430b818a 0x14c02788e0818b 0x31618580c5065f) (w 0xc2e2bc81d909d1 0xbd429340c5818a 0x210405e42f185e2 0x100641d83a685eb)) (q (w 0x5a2c3c505074d 0x1e2412a882b1002 0x2a42ac473f84f2 0x1cfc135863d03aa) (w 0x8a430c8c2101d2 0x168c107822b044a 0x2c145a6863c9003 0x4ac3254a3d84d6))) (q (q (w 0x2ee627c84f5002e 0x2f7c0378c270349 0x2f162d286470412 0x1441058bb90179) (w 0x28f42d1864f178a 0x2d4c2dc8b4d014a 0x2f1652884110b4a 0x18625e5c9950ca9)) (q (w 0xb43c780f315ae 0x68c0d780170bf2 0x18ec51e85a30c9e 0x2f3632a8259178a) (w 0x2f2a5e7c29b1371 0x21643204bcb979a 0x35c5c6878f005e 0x193c2d285771796)))) (q (q (q (w 0x2f2e51e86550b46 0x35c0748805118d 0x2a444a8afc979b 0x2bf62d28647179a) (w 0x7323aac8950ea9 0x168c32787550892 0x8543238bcd0152 0x28f45e2863b0c32)) (q (w 0x95447741cd8b4a 0xcc3204755849e 0x13e427b8017178b 0x76c3288571017a) (w 0x229c63e85f90eaa 0x191c0548bcd039a 0x19542d1864f0b4a 0x7365e5863d147a))) (q (q (w 0x1d564178adb147d 0x194432287c31471 0x2f251ec5710aea 0x20045824bcb814a) (w 0x20060e685a50c8e 0x73410785a30e7d 0x16943238bcd1002 0xb40808afc8e7f)) (q (w 0x308411781390f82 0x73410785a50c92 0x73439f88f31002 0x5c0c381cc845f) (w 0x168c3278801045e 0x61e2d28647179a 0x20ac40089f30399 0x68c600422f830e))))) (q (q (q (q (w 0x2e343c7802d002e 0x61c415822f01ae 0x168c32785a51002 0x247a0c3c1cd041e) (w 0x13f432041cd821e 0x5c281864a845f 0x25e239fc67308ce 0x141a3e0c2d106ea)) (q (w 0x20060c3820f0822 0x93c4158a1104f1 0xb4459789dd160a 0x14ec0c3836d00a6) (w 0x18e2479c80100b2 0x13dc27c8641102a 0x23cc2a0805105a2 0x160c13580bd0c9e))) (q (q (w 0x1f0432281db0c7a 0x247e4798541030e 0x169c323882b0b61 0x150c0ed8655123e) (w 0x191447985390a82 0x2c1229cc1870f82 0xe2459c44b18962 0x192a1c4c07102aa)) (q (w 0x16c60c38653129e 0xdcc1d583890761 0xb240a484ba8713 0x10ec0c385a891e7) (w 0x1dac0ed84e8923f 0xec40388010929f 0x17409849799522 0xec29341318276)))) (q (q (q (w 0xd0c14c84e70bb6 0x12e4156800f08c6 0xab64bc82bd1362 0x304c264802f062d) (w 0x149a2edc5390686 0x118c451829909ce 0xaf40a585db001a 0x5140a081490712)) (q (w 0x10ec3248373055a 0x4c429c8469123e 0x2f2006c1870ca6 0x13f432a85730962) (w 0x119c32682a90c82 0x10ec00683890a72 0x253c1eb400d830e 0x12c429c84670552))) (q (q (w 0x193c29c845d0b62 0x51600686470b4e 0xf240aa8ac10021 0x5141d583b107a6) (w 0x34323818706e6 0x2f42818638801b 0x19344ae86388023 0x2d5424c41458caa)) (q (w 0x2a240cb85d9036e 0x51629c8467028a 0x526326894d0ca9 0x19340a288710c9d) (w 0x51629c8467129e 0x14e4233894f0179 0xab65e286388297 0x19340a584ff09fa)))))) (q (q (q (q (q (w 0x5160a2853908ce 0x9b431e81a70c75 0x6842fc438984d6 0xa401c86391912) (w 0x35406786730e7e 0x2f2a01cc5390152 0x140c15643ab8712 0x51432583ab0a02)) (q (w 0x1b8432042ad8712 0x3cc18c861918b6 0xf60c387af007a 0x1d340a081970c71) (w 0x35c01e85f9001e 0x192c32182ad0f1e 0x341c48145055e 0xe2007cb850c76))) (q (q (w 0x514234800f03b6 0x1862007c5390712 0x554036854310a6 0x343218653001e) (w 0x28f4052400f830e 0xf60ed893e8073 0x15d401e81610021 0x195421681590c8a)) (q (w 0x11a43258291051e 0x3c48283890a72 0xf624f89b48023 0x149c01d8b8d0f6d) (w 0x2b2c18c87c30992 0x195405289630c82 0x18ec008803d0c9e 0x194c32383bb00ba)))) (q (q (q (w 0x192c16482c3057a 0x241429c8469097a 0x190c0c38389001e 0x120c31e4011801a) (w 0x1684327403b8caa 0x17045db403d8b4e 0x19140ac80151472 0x13d401d803d0aea)) (q (w 0x442d386550c9e 0x3c482864b08d2 0x3e0c385390712 0x117432984f51629) (w 0x193c08d81870a72 0x119c0a440118b4e 0x14e400780110c96 0x18e201dc5a70c9e))) (q (q (w 0xec582826f0256 0x4600780110c96 0x4ac31d826d0295 0x194c00886470262) (w 0x29ea01dc00f030e 0x1a430c87970066 0xec27e864103fa 0x46c095863b04da)) (q (w 0x1934248800d0c86 0x44323813108ce 0x14e40c38653001e 0xee27f83a6801b) (w 0x19344a7800d0c72 0x44323813108ce 0x61c29c8653001e 0x17bc3bf8506801b))))) (q (q (q (q (w 0x194c006800f841e 0xe42d0400d830e 0x253432684670c96 0x28e405240118a72) (w 0x6a201cc5750c8a 0x15d43228039099e 0x13dc05e8539014a 0x24f432640398022)) (q (w 0x4600884f70072 0x3e0c3800f0ca5 0xeec0ba86830011 0xe60c386530766) (w 0x7a2008c0110ca9 0x9ac31e8b050152 0x1e42008c011007b 0x55432181418a86))) (q (q (w 0x3c0ec87f100fa 0x191c0c3865300ba 0x3e008864f0b4e 0x13a400789590c71) (w 0x1740ec84670c9a 0x191c29c81870ca6 0x44327803d0b4e 0x234607808e801f)) (q (w 0x186402a804900ae 0x61c06b80e91422 0x193c2d38647001a 0x15c4a9400d8022) (w 0x169c32386530072 0x193c0c3800f0a0e 0x157c32940498022 0x150c0c3800f0a0e)))) (q (q (q (w 0x70c31e407d8a7a 0x21242ba8838811b 0x2b432a86470c8a 0x25c008864f0b4e) (w 0xf4471408f86ae 0x2340c3800f0a0e 0x61c00785070caa 0x2d4a024c049001a)) (q (w 0x4432785a700aa 0x69429c80490a6e 0x3402485371916 0x169c32385390ca6) (w 0x36008864f030e 0x141c31d803d1125 0x340338187001e 0x93c047807c8093))) (q (q (w 0x9e402482551056 0x61c0078507007a 0x3a40368618801f 0x4432785a70c8e) (w 0xe4007400d801a 0x193c2d38647001a 0x93c415400d8022 0x1214424859104aa)) (q (w 0x15c0c386530caa 0x3e00683710a22 0x1902008c2ed1609 0x13d427b864b0b9e) (w 0x4600880bd0073 0x322c21d89ff001d 0xeec0ba800900e2 0x3e1d981870ca6))))))) (q (q (q (q (q (q (w 0x15c432789ff0021 0x4600686510caa 0x3432884590ca9 0x19340ef808c807b) (w 0x204431c803d09e6 0x1954327863b0a0e 0x194c00786470b4e 0x20ac1884049830e)) (q (w 0x192c31c8ab70c7a 0x2f427a84f91772 0x15c4327804900de 0x186400686510caa) (w 0x169c00886430782 0x194c1d9800f0c8e 0x263431e4049830e 0xf0430c804904d6))) (q (q (w 0x191c2d380110c86 0x61c32983b3001e 0x19042ef8638801f 0x169c32784f709f2) (w 0x61c32983bb0c8e 0x2842008c00f01ae 0x2403883ad00ae 0x4600783b30022)) (q (w 0x194431e857d017a 0xe45e54049801a 0xf042d380090c9e 0x194c024861918b6) (w 0x2201cc3b3030e 0x194c30c83c112be 0x1562007c00f030e 0x4401e404990de)))) (q (q (q (w 0x2be2008c039001e 0x9ac31e800f06fa 0x265c55b400f8022 0x4641e89270152) (w 0x194c00685ef0ab5 0x2c1201cc00f030e 0x18f401c8107107e 0x56c129403984d6)) (q (w 0x89c0548c2103aa 0xf603c81c9107a 0x20fc55b894912a9 0x1902037c0a903aa) (w 0xf4037407d906a 0x192400880790c92 0x2f2a008c079030e 0x169c320864f09ee))) (q (q (w 0x1e401c8449102a 0x169c327403d8022 0x192c02e85a10c8e 0xf4037c0550fe2) (w 0x15f401c81870ca6 0x1e400686510c7a 0x1bc329403d8022 0x1be03c8039030e)) (q (w 0x1744a0820f0ab5 0x1bc06780f50c8e 0x3c0c38653007a 0x4431e857d00f2) (w 0xf5201ec00d0ca2 0x200450b406f8072 0x1bc2f780f50c8e 0x61c32980cf01ae))))) (q (q (q (q (w 0x2942046c079001e 0x236008808d041e 0xe45c6802f00f9 0x34328863d0afa) (w 0x23403780d701a6 0x1e4008803d0c72 0x193c27c84588023 0x18e400885a70caa)) (q (w 0xe40068651007a 0x194c006855a8023 0x61c0088507001e 0x3e2858592801b) (w 0x1dea008c6890385 0x15942864039805e 0x1be0d7860e807b 0xbe203ec2eb0531))) (q (q (w 0x273a011c2e10046 0x2bc403e408d8766 0x2e14236407d8552 0x1f5c5f4408f8256) (w 0x1ab446881610326 0x9ac095808f08ce 0x2a41cb408f95f2 0x23c3d3867708ce)) (q (w 0x177433b408f84de 0x236a0a2c26f0f4e 0x4ac0a4c65f05f6 0x5560228be48297) (w 0x5140bac12b11b6 0x197c17d8af9011e 0x197c17d8174811f 0x8040548048828b)))) (q (q (q (w 0x5143d3814902eb 0x315c0a287a7169a 0x8220a4c1450f4e 0x5d43d341a98eae) (w 0x11742ba81a915a2 0x1e9c62b866706ba 0x1e4047826f0292 0x241ae8b6082eb)) (q (w 0x5d40aa80790aea 0x9b4171808f0292 0x5262368144811f 0x4ac04f8c8f034e) (w 0x4ac5c2814882eb 0x52e233814a8293 0x5141ae807916c1 0x240a4814b0d5a))) (q (q (w 0x516135815502ea 0x35c07883df10c9 0x1e9c04f8c99019e 0x5143d38c5700f2) (w 0x51657c808f0aea 0x19ac04f80f114e9 0x23b20a4c26f0f4e 0x4ac0ba86a101e2)) (q (w 0x2be40a284090292 0x2b52047c26b011e 0x10240fb4145813a 0x3c45c141498cbe) (w 0x17fc0a486a10297 0x1e6c1358145005a 0x6441c28118828b 0x2adc5a088d7044a)))))) (q (q (q (q (q (w 0x1c045f781d5169a 0x17da0aac6dd0e12 0x2420481490bd6 0x35c4018c9918ae) (w 0x5540a2809f019e 0x6ac06a80cf01e2 0xfb462b865f05f6 0x1e40a2809f1932)) (q (w 0x5562048b208293 0x2adc00cc01904a5 0x55438141a783aa 0x18b40a5808f0dc6) (w 0x2be462b81491932 0x5160478145013e 0x3520a4c0f51729 0x156443782050322))) (q (q (w 0x51405481d504a6 0x55613682e300f2 0x6bc13f85a51579 0x9ac07b80f50bfe) (w 0x279c35041a981ae 0xfb461a865f0352 0x55406b81451056 0x2df453e41a984d6)) (q (w 0xbec07b80f30d42 0x72606b826b0cbe 0x5540d485a70d55 0x7242ff834704d6) (w 0x30d43cd808f0cbe 0x55406b83ed028a 0x3d459e41a984d6 0xfb461a8a7c8393)))) (q (q (q (w 0x2443cd81a918e2 0x2461358155028a 0x2cf42d383db0d55 0x1e6c0d48c710d5e) (w 0x1a8430f808f0d4e 0x16940aa826b0122 0x9ac0aa80910d42 0x1e6c0838a548123)) (q (w 0x2cec025821a828b 0x31c400484350766 0x51413586ad00e6 0x31c4004829f0122) (w 0x554353879b0352 0x246047865f04d6 0x1e9c1378bd90ec5 0xfa41d18666828b))) (q (q (w 0x9bc338865f00ce 0x23c0a2808f0122 0x7a433b408f8122 0x23c3d3826f0ec6) (w 0x2443d380a90122 0x168c2d3825e811f 0x246319873904c6 0x2a1c04888590e61)) (q (w 0xee440a88608123 0x2bd402981a6828b 0xbec39c808f0df6 0x20bc13686930cbe) (w 0x9ac356826f0cee 0x55613586ad0152 0x55413581d50d59 0x69e05e8155961e))))) (q (q (q (q (w 0x6a62bc88e10a21 0x13e40d341e980b2 0x256439541f78cee 0x19dc0aa883484bf) (w 0x88407487b484ff 0x15e40178b36855b 0x1014474825e855f 0x5541a182af034a)) (q (w 0x1cc41e380e90cee 0x161439c425f855a 0x14140d3855f130e 0x8841e3825f0daa) (w 0x97e319867702aa 0x1b542e7846b01b9 0x1ba42d1873113ce 0x15e450e83b3168a))) (q (q (w 0x1cdc31980e90876 0x7dc3bb42af84be 0xabe12f8737055e 0x554413825f0fd1) (w 0x162c39c42bd8cee 0x19dc0d180e913f6 0x1cdc15782bd0eee 0x69a12fc63304be)) (q (w 0x1ba2157c25f0a22 0x10ec1d98b450b9e 0xabc2818723034a 0x19dc3f6827f0daa) (w 0x1bec288863301d2 0x75c4a8425f84be 0x55410782150d26 0x1cdc005874d0cee)))) (q (q (q (w 0x3a401581f7055a 0x97c30986770c66 0x3a4062847283af 0x75c36a81f70cee) (w 0x8843f441d78c66 0x184c31980e90e9a 0x19dc0eb873104be 0x7de07487a483af)) (q (w 0x1c2212fc0c50179 0xab60eb827f8b4e 0x19dc1568b670e61 0x75c3be42ad847e) (w 0x18cc15682210e6e 0x19dc27c87c883af 0xabe43a85aa855b 0xaf620d82770ca1))) (q (q (w 0x2f02161c4391175 0x8fc33b82c311d2 0x1f442d387310e72 0xab40d385110af2) (w 0x22ec2c4827a8587 0xb0c07f845b063a 0xabc11f867702aa 0x1cc439c871703ae)) (q (w 0xab40d387d10b4e 0x169c39c8731057a 0xab40d38511047e 0x1b7c20140ff8cee) (w 0x75c079828c855b 0xaf60798774855f 0x3b425142c383ae 0x96413186ad0ca2)))))))) (q (q (q (q (q (q (q (w 0x9ec164c1d704aa 0x265440286ac85c3 0x3b415786130342 0xabe0eb823f0cee) (w 0x8fc384876f0e72 0x3fe39c831d01fe 0xb8611f815505c1 0x554161811d0c25)) (q (w 0x476164823f0cee 0x1b542f8802f143d 0x201435680bd0a0a 0xb840d0861301e6) (w 0x194408e85110df6 0x75c33b8155055e 0x28fa07fc73901fe 0x2a24080411d815e))) (q (q (w 0xabe0288bd483af 0x18cc26e80711941 0x1ce43288737130e 0x9540aa82650b46) (w 0x2b9c07f815b103e 0x30f4279873104c2 0x3fc157872b08da 0x15e40aa80bd009e)) (q (w 0x876028821c855f 0x3fa157c0ff055e 0x15e40d3421d843a 0x13cc3e442c3843a) (w 0x1cac15787090586 0x27cc3c3421d843a 0xabe07f846b02aa 0x16fa161c15504f5)))) (q (q (q (w 0x9740aa897b029a 0x261c3f442c981fe 0x3dc319870905c3 0x1372176c15501e6) (w 0x1d439b86e90776 0x194438481010b46 0xb2404b88150b4e 0x97454380d705da)) (q (w 0xcc39c86ad0ca2 0xf72164c73101fe 0xb2c59b86fb170e 0x1cac07f8033062e) (w 0xbb632881a709e6 0x25c04c8b710df5 0x740ab42f98e2e 0x25ec1fa816d0026))) (q (q (w 0x2ac5b840138166 0x60438b80130df6 0x1cac17c82fb01ae 0x1dca00ec0ff0066) (w 0x742028b870fca 0x1cac176803f0c26 0x194412e81a709e6 0x7607f80330e72)) (q (w 0x5344bd82f902e1 0xcc164801d032a 0x194412e8a8701fe 0xb8200ec7390d5a) (w 0x18cc398870902aa 0x3cc5d882dc8167 0x1c2420a88590166 0x194412e80d702aa))))) (q (q (q (q (w 0x55404840b38daa 0x194400e86d501ea 0x1ce4356801d0166 0x15dc2e64091950e) (w 0x8ac10440b38e72 0x5b61cc830882af 0x1e0a0b8c1e30fe1 0x8fc07f815503be)) (q (w 0x172164c21703bf 0x2a1c0d342e18256 0xc2602c82ac85db 0x20bc0f486d5064a) (w 0xbb445c80af0052 0x3fc0d385790a22 0x46c170851885db 0x5840578193105e))) (q (q (w 0x2a1c07f85790a22 0xbb439885a30e6e 0x8fc16142ed834e 0x47412a82ed0336) (w 0x69c288857901fe 0x1eaa08ec1a7150e 0x28a0d3c19b047e 0x2a43aa40a384ca)) (q (w 0x6cc40f80a30587 0x1b52051c0ff036e 0x28c39884f70cf2 0x28e07f821d023a) (w 0x8740518679094d 0x1ab2051c11d01fe 0x1a4a051c0a3034e 0x55403380791112)))) (q (q (q (w 0xcc0cb811b0c66 0x27440a80ff0146 0xbe405941a781fe 0x58435681a70ca2) (w 0x3fc01987f7029a 0x87433c41a78146 0x2ea444442ed81fe 0xbb435680b3012e)) (q (w 0x69c61e812b0d26 0xcc0a681970236 0x47407f81550fee 0x1ce2059c6330146) (w 0x129c319821503be 0x207a0d3c11d0166 0x9640f182af028e 0x57403c87390fe2))) (q (q (w 0x3fc09587870326 0x1c8c25380a3047e 0x77e08e86d50a02 0x2cc0ef81a70d25) (w 0x2a44b08448834f 0x8745e381611576 0x140439181a70d5a 0x1c5c05986d5094e)) (q (w 0x28c08e843b01fe 0x1cdc64584dc8147 0x1cc402c85a30e72 0x20542538145105e) (w 0xb94328859502aa 0x3fc08e821d0146 0x7406940b38152 0x1b405982e50066)))))) (q (q (q (q (q (w 0xb7200ec0a301fe 0x745d880ab170e 0x8fc07f806d137e 0x33a00ec0a305ca) (w 0x28c172806d0122 0x2b2a00ec01d0166 0x4dc24c4091854a 0xcd442140a38286)) (q (w 0x47600e827e8167 0x1ce40aa894d0e55 0x1df208ec11d0e62 0x5543ca4137803a) (w 0xb243494145847e 0x1ab439c8259028a 0x4de39881370e6e 0x1a4c2d282c90e6d))) (q (q (w 0x51639c801d0e12 0x5140958bd71281 0x4dc5128161043a 0x3fc09b8bc701fe) (w 0x47400e87090b4e 0x4de2d08730823b 0x15e454385a71449 0x11ac00e870901fe)) (q (w 0x169c09b40ff823a 0x1c8c00e870902aa 0x18c200ec0ff023a 0x1d8207fc62309ee) (w 0x165c31b411d9872 0xe9448481378c4e 0x197c31589211086 0x24f431b41458c46)))) (q (q (q (w 0x18b431784fb0cbe 0xb4c262866082ab 0xf243f381550fb6 0x55631589210c46) (w 0x18bc0aa84f31469 0x18c427a814482ab 0xb543ed862d0b4e 0x248431187e702aa)) (q (w 0x720a2c3c90c56 0x4da08ec635023a 0x4de3138637011e 0xf3c1d9811d18ba) (w 0x51428082fb0c56 0x47651a83d10c5a 0x18c427b84590039 0x2a320aac1450b4e))) (q (q (w 0x18ac0aa842b074a 0x4741e483cf07a2 0x23e208ec6370b4e 0x47608e815588ae) (w 0x18ba0d3c40f07b9 0x18dc0aa81450e7a 0x315c30e411d823a 0x516135826d0c3e)) (q (w 0x1174512893d0c5d 0x4741d7829b16da 0x169431a84f5028a 0x5562d386310c6e) (w 0x2a43ef882f0c5d 0x18b45f5862300b2 0x2e6c2fb81af02aa 0x47431b807b075a))))) (q (q (q (q (w 0x2f820aac5a70c62 0x18b20efc0350b9e 0x68c01a85cf0faa 0xa42d386310c36) (w 0x2a406a81df0c3a 0x4740aa807b006e 0x17dc07b89c882ab 0x1fc1c8415582aa)) (q (w 0x108c0a280bc83bf 0x22bc61785a70c62 0x1ec06a8155023a 0x47403d8922828b) (w 0x27d400e411d828a 0x188c04e84a8828b 0x5565c7861b0a0a 0x15aa10ec9770039))) (q (q (w 0x2e0c19f423f8812 0xfb45da815501ae 0x9fe06b8231118e 0x9fc31380a10951) (w 0x258a157c231118e 0x1994410862d1732 0x2c3431b8459003a 0x554067805100a6)) (q (w 0x9fc31380a115f2 0x8c446380d71706 0x720aac2af0c46 0xb1431642af9156) (w 0x182461986ca858b 0xb262f1866b0e06 0xb4e31880690d21 0x1bfa176c70714b6)))) (q (q (q (w 0x150400e42f997e2 0xe1625a8526868f 0x94c1c4c0511029 0x2bfc05e43918152) (w 0x9b45308c550722 0xe6612981d50d2a 0x1bf41d1c08f0b2d 0x2de42468526874b)) (q (w 0x114c399884b146e 0x5f40c983a509ee 0xe4436b825102f2 0x1cca1d2c3991742) (w 0x23c1d5c9a310b2 0xe4436b86fd074a 0x1cec0b0839913e2 0xeac36b43c998aa))) (q (q (w 0xeae0b083990722 0x16a42168b190a4d 0x16444e80cf08a2 0xb5c0c9848d00a2) (w 0x212c0bc817d04ce 0x94c12883911742 0xe6423383c913e2 0x5d434a417982c2)) (q (w 0x4341d58adb04da 0x3154129825102f2 0x5d60b0839908ce 0x2e820bcc02d01a9) (w 0x5844f889db11aa 0x79c016817482fb 0x5f40b089f11742 0x2f4156851082eb))))))) (q (w 0x323c34a805904da 0x25f40be802904a6 0xca427b81270286 0x6d430a89a30e66) (w 0x1b5c0ba83991576 0x2a40bac1610722 0x2fb 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,122407096840672632358789126),(3,98531217830747915955060808),(4,1753174),(5,16711630971),(6,1277980),(7,37783433377478933802876977),(8,9150404799263391834144),(9,1360489752121910333479434318603987711279972369),(10,134156727836859),(11,11677450286),(12,6899884020519520125078),(13,100616052613262),(14,1982578),(15,15369453691),(16,1117019163707261025),(17,39216972504261784159051219078604882064),(28,8523422700980246069393),(29,8188157999),(30,9187573052624927924434),(34,14429921343),(35,123709487841433),(36,842274847090507930),(46,126456119107681),(48,85772108693537),(49,1022377595532795942),(55,1053921485226065969),(59,75264561576132710384459929),(62,69823399137573463825432678),(65,72543814246043466947297312),(66,977394930338185369),(68,128658297176175),(70,8265123249048127283232),(71,8389353535),(72,1085494517682487497),(73,102264246067216),(77,1026919682966642856),(81,127006882013353),(82,102265051373596),(88,85771570913305),(89,1058469621383405766),(92,563017031416029213),(93,120407060586638),(94,8188182590),(95,113810192122001),(98,13893034107),(99,927837191085932688),(100,131957099716687),(101,693638465322098830),(110,1080993118353580239),(124,1117026313083437239),(125,1008919575892967457),(126,129205167079599),(127,1080977170468036632),(129,927820696397815889),(130,414381198463688733),(131,12416393279),(132,9187573052624927580329),(133,14905419600110310195234),(142,123709487775768),(145,8188182587),(151,119857237205085),(152,1035919732711039073),(153,74962256293718159898493070),(154,133603280773274),(155,119856968876056),(160,1103448435669524536),(162,118761685704818),(163,1040455771153162409),(164,123707340308633),(165,15100993693),(168,436897548205604886),(169,1053965468308422689),(170,123155503128600),(171,1121496924475826326),(172,133605428519099),(180,1117025762320228430),(181,12550856870),(182,33248743951704575952740366),(183,1085494518957662409),(184,8523229028602338467990),(186,9150643509288452178040),(188,96217603424401),(189,129206173704365),(190,1117021912754937976),(191,15906078861),(195,16711385116),(196,770176012641493006),(197,32439351377949),(198,133603213631566),(206,1121524415823536303),(207,127006143865007),(210,53332488683552),(211,4612235507614672707613),(212,1089986572437373051),(213,1094477526070411414),(214,128657491681403),(221,1085492866602901649),(225,68723436617760),(227,16376553698),(228,74961702814812763773935674),(230,131953543487632),(232,128655411290235),(235,596754805238559823592804253838),(239,65289927183385072128098383),(240,4612231007314720849945),(243,8670987630975357657242),(244,1089984921290883195),(245,7969808679346279465096),(249,544969643799085081),(251,544988884380098577),(252,517946396499173414),(259,4169428079254035619857),(269,100617260572735),(270,1058472919313989746),(271,96768768655505),(278,4612203982416274448413),(279,927827292595249180),(280,123155504037921),(281,8412728725739107090582),(282,4243142982560129671193),(285,4538444011226526048294),(286,549472143847866410),(287,4612122917623988445210),(288,1053962173397459034),(289,549471593488007194),(294,1080966727188471920),(301,1085496716705767594),(303,113811735298110),(304,1085494518957334697),(312,8892357580805170086086),(314,8486430117692468551751),(315,563012078982660125),(319,1008889885521879064),(326,10738704537),(334,4464630027627574779929),(336,1085496717511073962),(339,69823878784448976383066262),(342,66196436950026726450782222),(343,1017933926738837618),(344,1094495670428696791),(345,563016477834666016),(346,131957100494959),(347,544988887064903712),(348,8188125231),(349,1094503366741582007),(350,14698094737),(351,644075225155715142),(353,1058448728514723996),(354,1035941174194331672),(355,69520835334965726346870798),(356,594280740356679555341418758231),(358,1053962167894270027),(359,1094506666081763439),(360,16309305499),(361,8855256894083166822423),(366,53332488618016),(367,4611965271843002359833),(368,824254950284402785),(369,1490998),(370,1286297),(371,517946946456313882),(373,113813212414094),(374,4868332967907173220560988210397271),(376,1085495068377850032),(377,129206643695786),(378,1080992565107310654),(379,1094502817254269082),(380,65891032479494859290763289),(383,1053965471932342368),(385,495439944778072134),(386,360331405865566222),(387,554659402592731777021990486030),(388,66195293251894156458582030),(389,15704973435),(392,69822218379288214724108320),(394,16309256411),(397,1058470170803470504),(399,4501523500931586908186),(400,88514847244336),(401,563017031415988283),(406,981870487184031777),(407,129207314800791),(412,9150566928848098377817),(413,113260167282749),(414,4464503913093844484121),(415,12214812782),(416,62126433886240),(418,5608368706887595974688),(419,124258908258418),(420,8855446063958139985952),(421,101713214660640),(422,1085496717980590253),(425,73450656103665879947215002),(428,16617195864489124568339110882378334214),(429,74961444524348241982791712),(431,34760712756848120325087279),(432,12550840477),(434,133605831139541),(443,113262180917326),(445,436896997979717657),(446,102816619372607),(447,113812004118673),(450,8892393607402762928297),(452,113811467395226),(455,118209245290641),(456,113812004266154),(457,7181131823),(458,36574175471421786570547247),(459,1094503364862263450),(460,74961887160650264221007992),(461,752161617823416390),(462,48384350765126),(463,396364601467789337),(464,48384350666774),(465,8389509211),(466,41210489897669970935911450598913843320),(467,8188182575),(474,123314123386405015691821122),(475,549489738181656650),(476,1058448728514576535),(479,129207784546474),(486,1121529911972421813),(496,810743601982406719),(497,927827290380279867),(498,1117015867454570701),(499,136901680807998),(503,15369773168),(504,133603280773277),(505,8486511180284925698087),(507,549489187821797402),(509,4612235524110098858013),(510,1121523314097250473),(512,131955220758575),(518,96218006110353),(520,14161477815),(521,72543814246064361359130671),(524,7600743172038122463310),(527,1026942225773822109),(528,4612194984015663063087),(531,123160135155868),(532,8707921672962785788108),(535,4243188036150737166358),(536,74961001577306090384318496),(537,508960090113040416),(538,517963990832963654),(539,8855473083357954695207),(543,14161469606),(544,53332488683600),(545,1008919576698273825),(546,1080987066341130273),(547,53332220182560),(549,68010157995616555272192150),(550,7718420539),(551,8633886968998272032847),(553,1117021364273741935),(554,128656685891695),(556,68727195156542),(559,63229301317694),(560,194620672491619),(561,14430150809),(562,995357646566055968),(564,15705358563),(565,16242229475),(566,16242262243),(567,1035941176476033082),(568,101167352111273),(575,563003285104230429),(579,36574175502955779451183151),(580,463924642386993199),(587,131957100691567),(592,517972787127246910),(593,103366643679389),(594,544969643799273504),(596,113809990828177),(603,12282208409),(604,1117020816129196200),(605,1117024664621220008),(608,309521886154502435021900972058),(609,1094503917571096746),(610,15705260155),(611,36876296263881447094837295),(618,8670987641972487217325),(620,120410684907695),(621,129207717552335),(622,68725987016733),(624,544997684231659537),(625,10738671758),(626,14430118089),(628,15704932475),(629,563017027590438954),(630,8892375592454766067885),(631,130307833036972),(632,131957301805228),(643,1116992773615460380),(646,1099011915513651410),(647,36876406899304394714972192),(648,16242131067),(649,14497276117),(650,1117012562409168989),(651,63229301448766),(655,129207784317098),(658,8855446081551400108064),(661,37178933583177474428526617),(664,74961444159539076825546784),(666,1117015862554853409),(671,119303521927197),(675,436896998114123801),(676,544965794635972625),(677,680106771759169623),(678,1121529913046376658),(681,134706416484532),(682,136355885252788),(684,842272098311438490),(686,12483674158),(694,119858981978175),(700,16242262139),(701,698125018559299658),(707,8187928623),(710,170161456540441796331366764112777616883778),(715,68726859456574),(717,60479246942267),(719,5839020054),(720,67077793439806),(726,4501523518525920698394),(727,15089887040847405711394),(729,14499591248083033849922),(730,118478862892864009660907566),(731,12617998506),(732,12282183713),(733,8188207151),(734,1080983764786307162),(736,136355885326525),(737,131955220668523),(738,3187043),(739,1085468127255675049),(740,3187015),(741,4612208499212188868637),(743,127008090284239),(744,1044962122311327951),(745,9150688574425945243852),(746,55313890820063541456011290),(747,1058442131310518414),(750,133605830910135),(751,13892968608),(752,508960089509019662),(753,1080987069696835665),(754,120960977617053),(755,9150666051479267508390),(756,126457662529583),(758,563003285641101341),(761,8523413693780991590574),(762,1094504467595583690),(765,544983388365709337),(770,125908444364911),(771,109407313256470),(786,9187573048776301314216),(812,74962255690162136645107729),(813,1085496717980688557),(815,639039),(822,8412701696994047139994),(825,1094503914618085530),(826,131953073193023),(836,136351656902713),(846,8265105217604838694970),(871,1094473677444317352),(877,128657893843040),(882,1035951073422860384),(885,680106769611423799),(888,4612194978517702131759),(911,71032804604059206840533146),(928,508960089509019718),(929,131956832059503),(930,125359158403281),(931,113813011112078),(932,436897547735916576),(933,131956831797359),(934,30789479956497),(935,14698602656),(936,9150621011629736509529),(937,9150666047626010296409),(938,8670811983992618975386),(939,806211411226935378),(940,1058459725644292241),(941,644071377401937999),(942,9150593986187708997784),(943,1094503917638443206),(945,12215238702),(946,12013748366),(947,120409074057386),(948,8597218666330316988586),(949,1053944577856069660),(950,9187519005580034957516),(952,66524144877606),(953,1058466873409683663),(954,14698152089),(956,1094495670428688586),(957,8523422700980246069390),(960,1053962173465280654),(962,1058448728514674830),(963,127005942538415),(964,1080949676234367008),(965,8855419025868775497821),(966,1080949679992578107),(967,1310862),(968,544999333096513592),(969,16308994235),(970,8523219982912189857824),(971,1053962173465280687),(972,128657491705979),(974,121502545149984),(975,4612231017210325721117),(976,14765744338),(977,842269349196734606),(979,12483674175),(980,8855446079355061403737),(982,4612231017210057252889),(984,118209782169742),(985,133605831123122),(987,563003285842886688),(988,12282208401),(989,62125561430054),(990,544997684231733304),(991,30789479899153),(992,136355751149787),(994,1044962122311065775),(995,436899745617936401),(997,824255500577480846),(998,113811198836890),(999,824254950418817166),(1001,14631256187),(1004,8412728729038447321295),(1005,1040449725382910154),(1006,4280162600086766542898),(1008,436897547668365329),(1009,436883252473888785),(1010,14698569870),(1013,121510465020054),(1015,436899197539844125),(1016,1040432131183337622),(1017,101707979948049),(1018,1117015865104793657),(1019,113811266068650),(1020,563016481593065532),(1021,963869287847886934),(1022,117269494288329120636485649),(1023,98967590600828),(1026,12550668441),(1027,436897546594680849),(1028,16309330098),(1029,120409073827982),(1030,114905475416152),(1031,67077793103919),(1032,544997681010171936),(1033,123155436650592),(1034,113811198787734),(1035,14429716634),(1036,1094504467595583658),(1037,13892534382),(1038,4612231017210728382493),(1040,1094503917571162290),(1041,1121524408642306150),(1042,1085494517078286505),(1044,1040432130981970062),(1045,12483526717),(1046,8302030249096155398316),(1047,1058448728716075162),(1048,128653330300989),(1049,15906595021),(1051,8670987641972487307438),(1053,131955220668463),(1056,131957100232815),(1057,1058460275534569670),(1058,1053965465556877359),(1059,1053965469784858720),(1060,123159933321309),(1061,129206173802669),(1062,8486322025807343861928),(1063,563016481593032760),(1064,1089992070196863099),(1066,9150404794860983148576),(1067,30239791251481),(1068,67077793243198),(1069,86321998798998),(1070,118208037339289),(1071,136351858475181),(1073,8486484158688973414439),(1075,7748434238013682426006),(1076,981863890114289680),(1077,131951865233469),(1078,10738704534),(1079,102816753819802),(1080,67077793472574),(1081,33249407921889691792883726),(1083,55616786528941771532173456),(1084,1117021357562339383),(1085,13892845713),(1086,8855495625552529318092),(1087,1035945575932575886),(1088,9150422809263519162400),(1089,8671005645374336917646),(1090,1094501717474140343),(1091,12550586510),(1093,1053944579131490446),(1094,4501523518525920698442),(1095,8265127745504016564378),(1096,97310940299296),(1098,103908010033184),(1099,136349642858551),(1100,8966198612941531087050),(1101,133606435250331),(1102,120960977617083),(1103,544999332492271641),(1104,4612235521360111566877),(1105,1085492868750647503),(1106,463919145969770518),(1107,12550611086),(1108,129207382008013),(1110,7933045809333962743950),(1111,16309223639),(1112,8043708243427744768027),(1113,96216797241383),(1114,14429716637),(1115,4169401057656271274009),(1116,1058448728581857422),(1118,1040434330542088342),(1119,4501523521823851372599),(1120,14698561738),(1121,120410953302203),(1122,14161281181),(1124,103915594293390),(1125,96218677321870),(1126,67077793439803),(1127,981897974974750798),(1128,12349530278),(1129,508936997617008665),(1130,842269349196808334),(1132,1085485721589465289),(1133,1040455773099507878),(1134,1040455772025577647),(1135,136349844701274),(1136,1058466323049865370),(1138,131953073455153),(1139,131951059410991),(1140,129207382008015),(1141,14765744330),(1142,12282282144),(1143,508940846780121105),(1144,74961924229779896954830990),(1145,136355549880457),(1146,68917073721256414755258518),(1147,1035946125889749142),(1149,37783433386475137605541914),(1150,1094495120404332698),(1151,927840490828922958),(1152,123709622010006),(1153,8412692696942356586638),(1155,72846451628415734097707150),(1156,1058469622188753101),(1157,517946396431851546),(1158,8412710711340798935190),(1159,114363102478511),(1160,914281307998478365),(1161,127005875388591),(1162,1008892084880678937),(1163,11745304721),(1164,14698070158),(1165,14698602638),(1166,8966144560948835467414),(1168,1026944424662982860),(1169,118761685475478),(1170,4612235524110098907218),(1171,136351858401432),(1172,120410617782426),(1173,1053965465556934752),(1174,1053968770467315774),(1175,1026944424931451080),(1176,1121523315976560841),(1177,126458467934310),(1178,508960090381090833),(1179,58829979639870),(1180,4612231007314721300512),(1181,123709890445454),(1182,68726859587646),(1184,1040432681274695830),(1185,1094506666081501295),(1186,8560329705972183711912),(1187,113813011087535),(1189,1035928531555958934),(1190,68727060914238),(1194,1053945129088696474),(1195,563013180642017327),(1197,114363102445713),(1200,1026924631440031901),(1202,1053928081825964123),(1203,8634112174271495790767),(1204,130307833036989),(1205,1116994974383554617),(1206,131953878589552),(1207,120410617757875),(1208,15101288601),(1209,85771571437601),(1210,14698340512),(1213,549472143847800858),(1214,1094503917638443174),(1215,120407060586646),(1216,119311374598343),(1217,102266796204086),(1218,1094495120471548054),(1219,544988885387018265),(1220,309521584070639497802768932919),(1221,123155704971322),(1222,15101026457),(1223,8966176092744169758924),(1224,14315123789751940145186),(1225,4538335941879778246681),(1226,68723436552224),(1227,8412557572458243481754),(1228,124807925784691),(1229,131957099815024),(1230,128655343706179),(1231,127007620407462),(1232,1121520016703504534),(1233,1085494515534741673),(1234,120409141239986),(1235,544988887400505376),(1236,8670992143371883397274),(1237,8670992152169519997106),(1238,136903627759817),(1239,563012083009732682),(1240,109412682498185),(1241,1094501167718318230),(1243,1040449725517127830),(1244,436896997308817433),(1245,109962371203209),(1246,1053962723153895598),(1247,96217536315537),(1248,128658296397871),(1249,1099011914909311159),(1250,120407261945998),(1251,120409141239968),(1252,14429937824),(1253,1049405240141078583),(1254,594281042256102091017231384687),(1256,120960977658043),(1257,113810192154769),(1258,1085494518957400233),(1259,1058466322848489614),(1260,131956026073200),(1261,1058448728514699406),(1262,136355885252797),(1263,4612235510914348630090),(1264,8744783628215493673102),(1265,563003285842837578),(1266,10067492897),(1268,1026941125859541149),(1269,1085492866602901679),(1270,1117005969499996217),(1271,101716571013289),(1272,102816485294234),(1273,101708986810400),(1275,12013797530),(1276,9150404814659709632569),(1278,1058466323519676623),(1280,698125016478736426),(1281,133055537594430),(1282,1080990366084055102),(1283,15705006203),(1284,1040445877025063113),(1285,4612185971318447603792),(1286,436883252742389785),(1287,1085496717980852429),(1288,10335993889),(1289,12349530272),(1290,133051108515864),(1292,123707272855606),(1293,562999985160208413),(1296,8264843959346414444571),(1297,4243192539750297198647),(1298,1080993118353318063),(1299,8855139778499266871328),(1300,118761685926041),(1301,544999332425162777),(1302,123705394143382),(1303,128656685875247),(1304,6862625694617493258272),(1305,927841586246377526),(1307,1062978719843836079),(1308,133605361270971),(1309,563010433071145022),(1311,1058449279075868826),(1312,127008090284233),(1313,562982392168710161),(1314,517946396499173398),(1315,68726859219003),(1316,1053962166686457949),(1317,1121529913046130869),(1318,8560329705974331457736),(1319,87971467542670),(1321,12349530290),(1322,16308961463),(1323,1117026313418997970),(1324,534850550051423518200377278608),(1326,72543592795042589885022240),(1327,544988887064920134),(1328,133603213525146),(1329,1085463729074946190),(1330,1117021362931589240),(1331,126456320450662),(1332,133606166683855),(1333,436899197137412125),(1334,1080990368231538750),(1335,563017031415988253),(1336,563016481593057309),(1337,128655343722619),(1338,12282232986),(1339,1008926175781675104),(1340,123157785567328),(1341,14698094734),(1343,136901680824378),(1344,15704998011),(1345,1022384193340588082),(1346,1035927981598785678),(1347,16241868923),(1348,1085463728604979342),(1349,119856432111632),(1350,74962366992199753001500882),(1351,1044962122311000233),(1353,136901680693306),(1354,123705595478158),(1355,123707608768654),(1356,8523413693231168676015),(1357,1053963273782280396),(1358,7489927596308643373082),(1359,114363102445743),(1360,8523422703179806228630),(1361,1080947480969617441),(1362,113811198812310),(1363,133056611336254),(1364,8670987648019868508330),(1365,8670987648019868377263),(1366,8043465016612877893664),(1367,1121521666105204940),(1368,133605831172283),(1369,1121529913046163637),(1370,1008908581313396769),(1371,102816619479190),(1372,134706416558269),(1374,1116994972370288697),(1375,986406528444915883),(1377,133605831172279),(1378,1080962878159519856),(1379,1117024661197946937),(1380,128654806728766),(1382,119859250577470),(1383,837765749569536142),(1385,1040455772025569454),(1386,12282183822),(1387,279256165937053721),(1388,539798077787411095000730517536),(1390,103915862761628),(1391,3800466176182080364561),(1392,279253416822382614),(1393,113811735830682),(1394,123705327009934),(1395,103366643630231),(1396,103366643630222),(1397,752135226322731030),(1398,1080990362593902639),(1399,14429667470),(1400,125908511481958),(1401,569507427775132106981965742102),(1402,1053962723422486682),(1403,97315168149536),(1404,1491007),(1405,846779546430947482),(1407,1117019165250486383),(1408,62266395009605503776317472),(1409,819754099772031039),(1411,1058470170803527855),(1412,9150512885652569923662),(1413,12214829119),(1414,128657558978720),(1416,120410080772283),(1417,1117026313418735794),(1419,9150422813660022513722),(1420,1008923428546789520),(1421,1053944579802652841),(1422,123159933050976),(1423,396364601467985990),(1424,53332488675353),(1425,990912328639144093),(1426,72543445067950020692148256),(1427,1094503917571096749),(1428,1116976278793887833),(1429,614090803558139179633424580776),(1430,5030631863957386563715866889134251),(1432,1116978477548707933),(1433,8892398125847945208020),(1434,1040455772025569327),(1435,1058466322915647630),(1438,9150548933144977547322),(1439,1117024664621293736),(1440,1117015867252736089),(1441,7896134288640320413774),(1443,128658228863023),(1444,128104850071694),(1445,70730646931632093518160014),(1447,3800466176732373311510),(1448,1080949679992873053),(1449,1008921775722152029),(1451,8043708236831480209423),(1452,53330273763357),(1453,1008925627905581208),(1454,517963990832963606),(1455,977349845126438944),(1456,68613292559673589710610514),(1457,4501523517975896342554),(1458,131956831387759),(1459,62126165450784),(1460,436899747497443360),(1461,8670983144970063831185),(1462,544997684231815238),(1463,73450914556265487358607560),(1464,8670996655768945770638),(1465,963853891463290969),(1466,1121496924677357718),(1467,4612231017210392829981),(1469,8670987648569691291822),(1470,1035946125621125183),(1471,1035941172315086919),(1472,103916131229846),(1473,12282232989),(1474,16308953254),(1476,1089973376619864118),(1477,125908712636539),(1478,123155772473377),(1480,1080960128574685200),(1481,12282232974),(1482,100616052621465),(1483,8707921672960638042284),(1484,102264782938136),(1485,123706803404945),(1486,1080993118353195178),(1487,554644290319046350903282720827),(1488,1116991675178483832),(1489,113811803005103),(1490,1080992565912625264),(1491,136354072584312),(1493,463918595744325646),(1494,1058442681200779430),(1495,62871780364736984255660168),(1497,9003042556544374202491),(1498,119856968982552),(1501,9150675030637351862389),(1502,124806650757288),(1503,8929246551607455588502),(1505,1090003059340124272),(1508,1099011914909573335),(1511,896269657999597593),(1513,4464630029828476837910),(1517,1080993118353236138),(1518,103366643867802),(1521,69823878640316744065187990),(1522,1040449723772100783),(1523,118210050850999),(1524,8375664084311025746090),(1525,1040450275608486038),(1526,569508637365048019613859307578),(1529,128655343706227),(1532,1035926881885814886),(1533,74961665925842512922214550),(1534,1094495120404390089),(1535,134156727763095),(1537,549472143847866394),(1538,15033393248),(1540,810742502201974899),(1542,126457662636143),(1544,36573806464468972835561497),(1548,128656685785135),(1553,8855401009271242760281),(1554,7896044216647773003834),(1557,837748703783444496),(1558,837753101829955608),(1560,981886983012835344),(1562,8043618171438351753274),(1567,128658296504431),(1568,1080990366889271354),(1569,14698496093),(1571,1008923972597653593),(1572,1053968769125048378),(1573,1053968767111782428),(1575,131949650665584),(1577,136347697217651),(1579,118210050842687),(1583,72543592520305420429623328),(1584,1080990369439408224),(1585,74961665921321318558793817),(1586,1089994267609227360),(1587,1080966173405634672),(1588,9150666047630171045977),(1590,9150593984536695742522),(1591,9150566911255912357917),(1593,1117024664419237999),(1598,12550611089),(1599,116010759012502),(1600,16644964449),(1603,113809789468817),(1605,945838393240854617),(1607,1058448729051619482),(1608,1080983769819603056),(1609,9150125554641588838432),(1611,136355146326136),(1612,100615851294873)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fc41cc8191156d 0x9b434a81d500f2 0x4d455343298152 0x914564439988a6) (w 0x114c05483290732 0x1d9a1ccc17d0066 0x1bf21d5caf500b2 0x1cb41cc83ab126e)) (q (w 0xca636b80a90652 0x721ccc17d0066 0x5f419443c994c2 0xca64d9801c82fb) (w 0x14ec3d989dd0269 0x6921e7c1db05a2 0x20bc00b43d19916 0x18bc2b9863687ab))) (q (q (w 0x1b642b986d087af 0xf7604786b087b7 0xf7e54685510a19 0x721f4c1b31759) (w 0x5a42af43f59032 0xdbe1b7801c8847 0x720e9c1d30039 0x14f400e442b8a9e)) (q (w 0x1126233801c8873 0x7222bc5290aa5 0x14a423641db83b6 0xda61b4801c88b7) (w 0x721b6c36d0039 0xdcc00e437586ea 0x77629481dc86e7 0x720ecc1d90039)))) (q (q (q (w 0x23f400e44678f26 0x11ae294846a88db 0x72239ca570039 0x1d7c00e4483951a) (w 0x126652a801c890b 0x72253c7b30039 0x71c00e44b18bea 0x12d651c801c838f)) (q (w 0x72273c8990039 0x2ac400e450b9566 0x14de2948ab88a33 0x7209ac1350039) (w 0x2dbc00e45399626 0x14f65e4801c8a77 0x2eea2a0c5291785 0x270c00e454f8a52))) (q (q (w 0xf361e6801c8aa3 0x722a9c9850039 0x2ff400e42f785ee 0x159648e801c8ab7) (w 0x722b5ca4b0039 0x56400e44c38986 0x426084801c82b3 0x722c4c9430039)) (q (w 0x143400e458b964e 0x16ae2948a868a1b 0x319207cc0f90039 0x2b0c00e45b18a52) (w 0xb46168801c8b7f 0x721f8c3f10039 0xd4c00e45cd8ef2 0x1766457801c86a7))))) (q (q (q (q (w 0x5a21cbc3970039 0xc5400e41698a52 0x176e2948850862b 0x7203bc52900ed) (w 0x208400e45eb8c4a 0x17c64be801c8bdf 0x720c6c18d0039 0x6ac00e45f58d9e)) (q (w 0x184e2948aa68357 0x15e2288c5290a21 0x14a450a45798a52 0x1896404801c8c37) (w 0x72319c8850039 0xac400e454d8a9a 0x18e62948b888563 0x72321c5291405))) (q (q (w 0x5400e42bb8576 0x194644d801c802b 0x72330c98f0039 0x2ffc00e466594d2) (w 0x19ae2948bbe8ccf 0x72338c6730039 0x14a40d4436586ca 0x17762ee801c8353)) (q (w 0x72339c7c10039 0x2e1400e403d807a 0x7a629481e88cef 0x721e7c3cf0039) (w 0xf7c00e42cf859e 0xf7e2948422803b 0x2f2211c78d0d55 0x317c39a45299076)))) (q (q (q (w 0x2e321a4c34909f2 0x34c067802f013a 0xcc3bd467981ae 0x15b40478b0a8d07) (w 0x1a4e637870a8adb 0x1c32356c26d0179 0x23c34b46cf9652 0xdbc57a46d18d0a)) (q (w 0x112c3f5842c8dab 0x112e4e880b71252 0xec44cc88910325 0x2054136844b1556) (w 0x16dc12a89c901ae 0x1ec054825300b2 0x1cbc3fc83a48dbf 0x25842d385a316a6))) (q (q (w 0x205415a80891346 0x16dc12a80a913e2 0xeac05e871100f6 0x9b412980590dbe) (w 0xe96054807b102a 0x1ab415a82610111 0x1ec40a81cf0232 0x116c388815b0152)) (q (w 0x9a236fc3a502c2 0x1b8602d81ef016a 0x56c4e486df049e 0x1b7e1d280a900f6) (w 0x14844b084270045 0x125413082990a36 0xad4044816f0b4e 0xd9c02c824f0d5a)))))) (q (q (q (q (q (w 0x644388845b0dbe 0xe940ad8161157e 0x1ec06a802d102a 0x56c37040238152) (w 0xf240ed813506e6 0x2a403d89c90046 0x2d40f780648047 0xeb402d80870716)) (q (w 0xad4255808880b7 0x12544964065817a 0x16422d82530322 0x21e25e826d06e6) (w 0x258205ac05b049d 0x178c08084470e02 0xecc06b85a307b2 0x5bc3b8839882df))) (q (q (w 0x2a3c08d81910b6e 0x7040ed845b092a 0x23dc1d68901016a 0xb44e48815010e) (w 0x1ec06a8023097a 0x9b425240878152 0x5bc032817c82df 0x9b402c824f04aa)) (q (w 0x12f44e480d7102a 0x196054807b01aa 0x85c05e84fd07bd 0xeb41d985690732) (w 0x2a440a80d504da 0x7bc0ed80b483df 0x2724011808700ca 0x16a032c0a900f6)))) (q (q (q (w 0x27240ed813506e6 0x2254125405b80f6 0x75455b820f0322 0x35c1718be718ae) (w 0x19403d89c901aa 0x16422540658152 0x19c44178a3f0a22 0x2a403d89c9140e)) (q (w 0x2ac550406580ca 0x2d606b88b4810f 0x2c408e83d31245 0x34c01680b5171a) (w 0x2c606b807b019e 0x2d634d84fd0d51 0x5a02fc05f0181 0x19a2060c59d09fe))) (q (q (w 0x7be33d8017011e 0xe2e13583dd0d3d 0xe963858a6b0ca5 0x1a421eec5bd0ded) (w 0x197a213c68f09e6 0x9fa225c26b17da 0x10cc350427f81d2 0x19f431c81228957)) (q (w 0x15a620a8b768a37 0x6d609381b5043d 0x10e210fc0d70519 0x112451245bd80ae) (w 0x29dc0758c308cd3 0x18f407186a08cf7 0x1b8622980bc8dbf 0x242a371c18b0c81))))) (q (q (q (q (w 0x56c42646e98132 0x288437746fb821a 0x194c04c86fc8e13 0x1c8e13980bc8e2f) (w 0x1cae0aa80e91229 0x203a398c529002d 0x38c32547378afa 0x1442b247398e06)) (q (w 0x2172157c2af05a2 0x2d2408c42d1813a 0x1cfe27b86aa8e7b 0x1d7e14984771499) (w 0x1b423b0c2b50c85 0x38416e46d184e6 0x38638686170206 0x40e34d88590d55))) (q (q (w 0x1bfa3b7cb4116b9 0x1dde0348b5d08b2 0x1de631189570c6d 0x141436b81691455) (w 0xbf450547778eee 0x116a17ec35d076e 0x29ac32743b78f0a 0x11d43af477d8d56)) (q (w 0xbfc1dd84528ebf 0x32e01680ca8eff 0x236a3c1cb430d95 0x2ba2099c1330066) (w 0x1e4e05485b70322 0xad40db844f11fd 0x21c4435444f817a 0x12a42bc827b1062)))) (q (q (q (w 0x66c17d865f037e 0x2a42ef852301ae 0xcc0cb84950286 0x1a240fe452388b6) (w 0x2a406a88a700ce 0xbec32f80330d2a 0x63c02081008f37 0x24ec05b8027061a)) (q (w 0x24a42018767134a 0x229c4d885df0f42 0x2a406a8053024e 0x10bc382418f8066) (w 0x2f417683dd09e6 0x21bc0f8856f0766 0xc362d285790ab2 0x258430581af1589))) (q (q (w 0x9ec18680ef04ca 0x168c3c980d704aa 0x1440c780a9024e 0x229c2ef80d500ce) (w 0xbec32f80330152 0x148c08d879b091e 0x13cc007872e831f 0x208c26e8706861b)) (q (w 0x215c317448f8f52 0x2f4247830d09e6 0x101412a85a9030e 0x27a406b82e30a42) (w 0x1f9444e89a5082e 0x1e0445385df039e 0x11dc39e82c10532 0x63c2498a9f05d6))))))) (q (q (q (q (q (q (w 0xcc23e857908b6 0x27c20c3c2fb0cbe 0x147c5de818f8152 0x61c0b088b913b6) (w 0x23c40cb41878066 0xb8a160c45b0066 0x197c160811b03fa 0x155c453868905f6)) (q (w 0x2a406a83b900ce 0x67c00481870066 0x67e219865e830f 0x584160c45b11b5) (w 0xa4422b856e85d7 0x3c44c082ab0b52 0x27ac06781430146 0x27c43aa8051177a))) (q (q (w 0x116c0548be9105e 0x64c0c3875f11b6 0x2bea051c18705d6 0x1d820a1c1910152) (w 0x168c0f287670ada 0x2594207822e85d7 0x115412087f908aa 0x5f4117c0bd04aa)) (q (w 0x14442b682c305d6 0x50c4b081e50ece 0x4ac0c8875f0232 0x28e0c380a3024e) (w 0x1b842b68579045d 0x91c0298af50ada 0x22e40ca8579110e 0x35c12a889104ca)))) (q (q (q (w 0x61c57c80a901a2 0x4640f9862a8287 0x113c0cb417d9742 0x5f44ed81270af2) (w 0x35c0a1826901da 0x61c12a80a901a2 0x15e419f414395f2 0xd744d2824082fb)) (q (w 0x15e4297852d0382 0x114c22a8545097e 0x11542a285790b1e 0x169c3bf41e588a6) (w 0x114c2a282b50abe 0x11540f2868f10f2 0x1e4c3c241e582fa 0x240c381e4845f))) (q (q (w 0x5f20f2c143045e 0x1b43444241845e 0x20c427e833a848f 0x34412383208587) (w 0x904161809f01aa 0x2be43c981970336 0x61c0a181e5045e 0x63c08c41438146)) (q (w 0xad20c7c16113b6 0x1d7c0c7817d0b46 0x5f605181870286 0x5f409583b71531) (w 0xf820bec1870146 0x1e45f1886f117a 0x2b43b1866f002e 0x2f720bec17d03de))))) (q (q (q (q (w 0x1c720c7ca9b105a 0x18aa0f2c6f3011e 0x2a6c1be84051642 0xbec14b870103ca) (w 0x28dc62b87fb0cbe 0x11d413586a508f2 0x8be08b8111022a 0xbec14b80ad031d)) (q (w 0x11e423a8a370cbe 0xf84117826b0d4a 0x45408b81111606 0x79605e818f83ca) (w 0x71a117c2590e39 0x5a120c47b08ea 0x13ec2818711146e 0x2f4123c47908ea))) (q (q (w 0xbae27a83ee8587 0xbac3528b8b0245 0x45c088811517f2 0xc3422f8550861b) (w 0x11ec23a8bf905d6 0x63c08a81170222 0x11d45d9430d8de6 0x1c5427c80bd08f6)) (q (w 0xc343e280170b4e 0xc360c7847708ea 0x44408b85a513f1 0x15d438e4321822a) (w 0x1254387433b8de6 0xcfe23b847505d6 0x28a21dbc33b0179 0x63c1db43b987a6)))) (q (q (q (w 0x1c3c0588944876f 0xc3423a847705d6 0xc7a058c3b70222 0x1f343528097045e) (w 0x2c412086050286 0x1a2c2d2811501ae 0xbac38789450676 0x444186847508ee)) (q (w 0x7e435240b1876e 0xc8434582410286 0xcfc08d85a5022a 0x11dc175870f128a) (w 0xedc088830d08ea 0x1a9411784a4863f 0x2514058831f00ca 0x1c6c1db82eb0e1e))) (q (q (w 0x11d4186868b0b4a 0x2c60c7811108ee 0x1c42117c41b1645 0x13dc27986cd10fa) (w 0xbae14b84750e2a 0x2fe2186c0b10b4e 0x21f4366853b072a 0x1c6c00b85a70e2a)) (q (w 0x1fec34585a5146e 0x15cc29e85510e22 0xc340f28c09003e 0xa4c23a80b10ffe) (w 0x11e423b829708f6 0x63c08a81170222 0x11d416c84d0803f 0x302412040b188f2)))))) (q (q (q (q (q (w 0xc3608a8111022e 0x19c034897f0c55 0x318c26e864903f6 0x1c040c785a313f2) (w 0x1fec31281c1003e 0x44408b81150a7a 0x11d423d85510d16 0x79618681e4863f)) (q (w 0x141438880b10d99 0x5c0f280b18182 0xb0c5fc4321831e 0x11dc23a83210f8a) (w 0x454088830d031e 0x318c2af42c3822e 0x13f438786cd0ba2 0x28dc38881e5048e))) (q (q (w 0x63c23c847708ea 0xc7c2a7871b003e 0x44408b89f90ffe 0x2f2161c1150586) (w 0x63c16180170162 0x182a058c5a3061a 0x63c0cd81b90fc6 0x318a161c01f0e02)) (q (w 0x2f42af824715e2 0x44414b829306a2 0x7c0c78115022e 0x1b32149c71b061a) (w 0x153c14983430942 0x11dc16185270b46 0x44405886f3031e 0x28dc3888117022a)))) (q (q (q (w 0x27e2149c47908ea 0x4440fa82930b46 0x165a149c115022e 0x1a2c3e28bf9048e) (w 0x63c23b84750526 0x45c08a81110ffe 0x117a123c0b10de6 0x318c21a4293831e)) (q (w 0x14143668af10ff6 0x1c3c249829b0526 0x4540888475022e 0x63c00b801f08ee) (w 0xa4c28184588527 0x1ffc05886f30b46 0x5c08b81150222 0x11d40e3818f048e))) (q (q (w 0x3b43e640b188f6 0x261c04b86490c56 0x1bcc204823f020a 0x1b3418d82cb05b2) (w 0x11d427d85010e22 0x96400f8701031e 0x63c05e81170222 0x1ffc05886a5061a)) (q (w 0x1c6c08b81150222 0x2e5c5a341058b46 0x11d4082823f802e 0x2c4352818f08f2) (w 0x11e411f4105822a 0x45405886a5031e 0x7e4120423f88ea 0x8fc3e2868b13f2))))) (q (q (q (q (w 0x41438784950236 0x1a9423b84750b46 0x45c08a81110162 0x85c1dd850e8163) (w 0x2fe427a844c820b 0x45c08880b10e2a 0x291a0fcc6a5022a 0x1c540c7801709f2)) (q (w 0x45c08887ff0162 0x192211fc6a5022a 0x7fc50d8067154a 0xbac27b86f30d9a) (w 0x1f1434581c503ca 0x11d424a811b047e 0x2c438a818f08ee 0x45408887ff0d4a))) (q (q (w 0x1c42088c1f9022e 0x444120411590e2 0x63c17580bc8223 0x5a08bc0b1061a) (w 0x11e423a8a370de2 0x1c5400f8701031e 0x45c37981110162 0x1c54186818f022a)) (q (w 0x206a00fc71d0162 0x24ac38140b1818a 0x45640786aa8223 0x1cea08bc8e504f5) (w 0x13d437a418f988e 0x162405e41e58df2 0x8fe2d580bc83f3 0x1b443bc877705c5)))) (q (q (q (w 0x1bdc5248b688483 0xa4e00f8298848f 0x248214bc01f11e9 0x7c2414299803e) (w 0x46600f81188587 0x1d12175c01f155d 0x7c20f430d803e 0xc8600f877a863f)) (q (w 0x240a153c01f054d 0x7c3ec433b803e 0xd4600f88a2867f 0x15921cac01f1219) (w 0x7c33643b7803e 0x9c600f827087c3 0x1c7a119c01f0465 0x7c1a943ef803e))) (q (q (w 0x6ee00f81ba86a7 0x241a20fc01f125d 0x7c2f54435803e 0x26e00f809a889f) (w 0x278222fc01f132d 0x7c4f54475803e 0x11e600f8b7088ef 0xe223dc01f0cc1)) (q (w 0x7c00e4039803e 0x120e00f876c803b 0x21a247c01f0d05 0x7c1574087803e) (w 0x7e00f873c855f 0xa1c14189af0d89 0xa1414389248927 0x131a252c6c50943)))))))) (q (q (q (q (q (q (q (w 0xa1c141855d0182 0x12fe34c84bd133a 0x131e3618a5f0d71 0x1b0a247c07b091d) (w 0x15cc362451f8b46 0x1acc27e86ac8a43 0x297c35a44fd8a42 0xa0c4ef86b68a47)) (q (w 0x170421c452d850a 0x2bc0ac8375026a 0x169c36286b90a5a 0x56629081db0b46) (w 0x168c252c4a50d85 0x1ada0acc1590a42 0x2ac31f86b914d6 0x34c31080ed01ea))) (q (q (w 0xa140338069102a 0x56425f80330d32 0x1ad2290c59f09fa 0x56425f8521091e) (w 0x15c4250415989fa 0x12fe4fe82708943 0xa14143857d117d 0x14862bb86c489fb)) (q (w 0xb642e782a9097d 0x168c2d384c6897f 0x131e35a82850502 0x169c35c89e30d89) (w 0x14b635b82850506 0x56435f8449055e 0x12843624159898e 0x5660ac85a30d86)))) (q (q (q (w 0x1802263c3b30bb1 0x149c22081bb064e 0x133c26486b313e2 0x11b4470855b08e6) (w 0x101418f841d05ee 0x6ee1b78b23014e 0x1adc0dd8a470d31 0x1b1426e863f1476)) (q (w 0x1dcc46c831e8377 0x180217bc36f05b2 0x694075827f071e 0x1acc17b86b70812) (w 0x6ec28185010cc6 0x168c26384dd0c7e 0x6ee36285a70d72 0x13ec51d82af0d6d))) (q (q (w 0x1af40dd86bf08d2 0x6ee36285a70d72 0x148a13fc4fb1279 0x1ae436284a10376) (w 0x168c2d3826d0d86 0x5660ac82850502 0x6ee142828114bd 0xa1c14084890cc5)) (q (w 0xbde5b686c2855f 0x1b041438283135d 0x1c8a20ec6c502b2 0x1164362444189f2) (w 0x56436084f904e6 0x11b62b886c484e7 0x1ada139c2730cc5 0x112436285750a32))))) (q (q (q (q (w 0x1afc13982af0d7a 0x11043314273883a 0x9cc157c1590d82 0xa0c140874084e7) (w 0x11063a086b8883b 0xaba239c59b0d6d 0x9ce13986990a42 0x11ca157c44916f5)) (q (w 0xcc03286991236 0x1b0435e84f504e6 0x11ce17d865f02b2 0x122617d865f0b35) (w 0x1b0435e84f51035 0xe6c3c244a182b2 0x1a64250857f0d7e 0xa1c14086b70912))) (q (q (w 0x56436086bd09ea 0x167a1cdc2730066 0x11cc35a881500ce 0x2c17b447384e6) (w 0x56436082870502 0xe6c23980ad017a 0x56436086bd09ea 0xbda056c2fb0cbe)) (q (w 0xa1c14082f78b4a 0xe6e35e81590d82 0x1102239c5a10d79 0x1b0414182810736) (w 0x2b605686b302b2 0x56433485210d31 0x76c274439b84e6 0x2b4236839b133a)))) (q (q (q (w 0x14c02885ee8737 0x9cc3288441902a 0x1afc05684f70d66 0x13f40ac86c109e6) (w 0x1286136839b017a 0x19a429981c101f9 0x1afc1428287015a 0x9b41cd80bd09e6)) (q (w 0x128434c81590d82 0x2cc14c40ad84e6 0x26454a863e8167 0x11242df40fd812e) (w 0x9ce056867f02b3 0x9ce13984930d7d 0x9ce13985a70d81 0xa042d382f70d81))) (q (q (w 0x9ce13986bd050e 0x2b433f841d0319 0x19fa17bc2730d72 0x1afa1cdc0ad04be) (w 0x19fc1cd84f302b2 0x1acc0628473015a 0xbdc34c826b083a 0x9cc35c80ad0cfe)) (q (w 0x107435c41598d82 0x18fc26e86c485ef 0xedc2a980a10766 0x1ae4056867f00fe) (w 0x6ec28f439b84e6 0x56413986b9083b 0x65a0acc39b0d6a 0x5642964273836e)))))) (q (q (q (q (q (w 0x19fc42c818c8737 0x23c1cd86c1015a 0x1b140ac86b70aea 0xa2c1408358811f) (w 0xc00086570d76 0x60ac86b70512 0xf04310857b0291 0xa0c0dd86b90002)) (q (w 0x160c056867f050a 0x56435b808f0d32 0x23c24486988003 0x2b3a001c1590d6e) (w 0x15ac18d81190626 0x1124084812b11ba 0x13cc35e86630d7e 0x2b433f84f509f2))) (q (q (w 0x6ee047839b0d82 0xa144c1d9094d 0x1ad400086c30376 0x18cc4a540018d66) (w 0x19fc03f803303b2 0xe00086b3015a 0xa14141857b0f61 0x1a642c180ad0cfe)) (q (w 0x40ac86b7011e 0x1b0417b80018006 0x3f435b40038736 0xc047869902b2) (w 0x160c142828307ee 0x56435b808f0d32 0x1b0400084f7057e 0x614182810736)))) (q (q (q (w 0xc9c3a483b303bd 0x33c06b80ef0c02 0x274056867f00fe 0x197c12f86b28007) (w 0xe056867f0006 0x173c35b8b5f0d89 0x1afc36086bd097e 0x198c06084f90a06)) (q (w 0xc9c182408f8066 0x1804001808f0d66 0x33c01480d701de 0xa0403f809d0f62) (w 0xe056867f0506 0x3f60568b830cfd 0x3b431083bd0739 0x1ad4142828101fa))) (q (q (w 0x1882001c6b90006 0x9ac34c83bd06fa 0x1ad458f80ad0cfe 0x9ac32f869918ae) (w 0x2b433f82850502 0x2f4236800081fb 0xc8207ec6b901fa 0x198c28286b3011e)) (q (w 0x2b433f807f0fe2 0x13e420e86c0811f 0x23c35a89130cc6 0x19fc001863f01c6) (w 0x23e07e86b9015a 0x566102822303ad 0x5641708b750d85 0x13d436080030d72))))) (q (q (q (q (w 0x198c03c803301a6 0x1acc056867f0a06 0x1f2a001c0fd0a02 0xcc0018435036e) (w 0x1b0435f86b30cc6 0x13d427d85010a06 0xe07e80ad0cfe 0x1d5c001808f0d79)) (q (w 0xa1414380fd0b2a 0x169425240038002 0x423680030002 0xe0578c8e8003) (w 0x174c26981910631 0xa4427381c705b6 0x169425d8b3f051e 0x874242813d0b4e))) (q (q (w 0x14e2047c44915a6 0x17740b181d90226 0x874047812b0892 0x174c0e340ad8b4a) (w 0x2b41fa83bf1666 0x121404782890b4a 0xa9416d408f8892 0x11241df84c30526)) (q (w 0x43459540ad811e 0x169c2788bdb032a 0xfd40ec82db0626 0xa4404783bf0986) (w 0x169422480ad094e 0xa9416a8292815b 0xb0c1b982aa81fb 0x10a4147813d8b4a)))) (q (q (q (w 0x12c4047844901fa 0x46400f8a8e82b3 0x7640e98b2d02c6 0x169c18981db0b4a) (w 0xa4414a84a70852 0x23c22484b102b2 0x169c273401f815a 0x7c266829502b3)) (q (w 0x4f40474195815a 0xa3c0ac408f832a 0x4f6056801f099a 0x4b408785a50aa9) (w 0xa4c0c888370bba 0x23c23a8449038e 0x2b400f84cd027a 0x12cc2aa4159832a))) (q (q (w 0x113c2f341bb821e 0x5640e384950376 0x4f4149808f141e 0x2b400f8177032a) (w 0x49c139401f8892 0x2b612686aa811f 0x144209ec3630525 0x23da0acc5ab1186)) (q (w 0x56416c8371010e 0x56603d85110af2 0x4620bbc3f90729 0x5844ed88d513e2) (w 0x6ee1b983ac832b 0x75e21283830729 0xf9a09ec13d0729 0x2dfc2fd41df8e86))))))) (q (q (q (q (q (q (w 0x2743dc80c6840b 0x4bc07040c780f2 0x1952070c6550876 0x27c40b421d81b6) (w 0x87610e87d301ae 0x1cec10e82050dd9 0x28446283fe840b 0x1954386821d8836)) (q (w 0x88e06b80db01d2 0x81212fc0e90e19 0x195454585a506fe 0x144400f80db01ca) (w 0x97c11184c50fa6 0xac44848298840b 0x281c540422386de 0x9ce06d818a84bf))) (q (q (w 0x11241b983650585 0x6ec1b9803c8503 0x3bc527403d8502 0x9ac05686748377) (w 0xa0e22486728503 0xa160048b3d1149 0x9b413589750cf9 0x41c0f18236850f)) (q (w 0xa2e143838a8513 0xa663d380ab02f1 0x19c14c88070bfd 0xa7c06b86a10742) (w 0x169c32f826b0d4e 0x1ef214cc26b0d3e 0xac613586af157a 0xa0435380f50b4a)))) (q (q (q (w 0x19f4145844b0532 0xa04255826d04d6 0x19f432f844b0532 0x9ac14580d704da) (w 0x197c17d8b7c857f 0xb0e136826b0cfa 0x72613581c918d9 0xb0c00482bf0b4a)) (q (w 0xc2410d42e18516 0xb843508c25064e 0x5e406a85ff0052 0x1e9c32f859d0156) (w 0x19f41618009057e 0x2a4a10dc26d04d6 0x72410d8073184a 0xa2c1618009057e))) (q (q (w 0xe2c136826b0cfa 0x9ac612819e8393 0x12620cfc26b14fe 0x9b4135867d0392) (w 0x724083819e8393 0x1a8414580d70586 0x174357410784d6 0x9ac33e86a1020e)) (q (w 0x1384357410784da 0x3dc2ff86a70cbe 0x41c2d382810516 0x1694136826b0cfa) (w 0x4ac33b4107820e 0x19f408387a7033f 0x1f1a0e4c26d04d6 0x1e842ff86a1080a))))) (q (q (q (q (w 0x2ac63f81790b4a 0xa2c06b838b00f2 0x9ac33e81070256 0x1fc20bcc7a704da) (w 0x4ac03c88d10512 0x9b4135867d020e 0x2342083c1790f4e 0x9b433e81251636)) (q (w 0x86e13581070f4e 0xd743f8896f0d3d 0x112403c8009099e 0x23440a3804513de) (w 0x1e9c08381250436 0x51e136826b0cfa 0xa1210dc22908e1 0x82c033807300fe))) (q (q (w 0x9b433e8107024a 0x1a9c105c26b0f4e 0xac4140428584d6 0xd7434f82870532) (w 0x19f41138b3d0d4e 0x24135810704da 0x5e433b8285008a 0x19f40838125028e)) (q (w 0x51e3d3826d04d6 0xac43538b610265 0x11459e81c900f2 0x4942cc8229044e) (w 0x19f414087a7020e 0x19f2099c26d04d6 0x1e9c136826b0f0e 0x1a9c0bc820a8393)))) (q (q (q (w 0x9ac09981798392 0x9ac0bc4133828e 0x133c1308298828f 0xfb414380ab0806) (w 0x11459e80090716 0x59c0a38229044e 0x9ac33e81330b8e 0x41c08687a704da)) (q (w 0x41c092843e808b 0x1e9c136826b0cfa 0x294c0ea8045808a 0x4ce0548044820f) (w 0x1120a3c16b0089 0x80400c416784a6 0x11408381470406 0x5cc22f40198266))) (q (q (w 0x640b381ef134a 0x41c09981470402 0x9b4171804504de 0x224022c0bd0033) (w 0x4ce2f182b6820f 0x4340db84ef0a4d 0x59e00c81fa828f 0x16da0b5c78b0349)) (q (w 0x230a0bcc26702be 0xecc40641c985ae 0x10242e782d50fb6 0x1be439a85a50e0e) (w 0x1fc400b41c98392 0x7ee0c0894a83df 0x80600c8c670179 0x2552101c4e90089)))))) (q (q (q (q (q (w 0x1ec1db420b849a 0x2102126c0ab0453 0x1212135c8e1102a 0x1d0c15a850d0ac6) (w 0x308c0d2426d84d6 0xdd405583ff080a 0x25fc216426f849a 0x9b413582ab0522)) (q (w 0x1b405e83ff1252 0x1c1c137800b049a 0x9ae00c83750156 0x9aa136c01907cd) (w 0xc8c39a426b8b4a 0x2ac1ff84050a86 0x27dc21c426f86ea 0x1aac055837504de))) (q (q (w 0x9ae13580d70016 0x162442080dd1075 0x2052137c019002e 0x9bc33982cf0cce) (w 0x9642c880bd0a86 0xffc202873512da 0x6435583750156 0x31a40d2426b84d6)) (q (w 0x76c4d4834684df 0x2ac1ba840304d6 0xff40ad85f48503 0xa941e689550792) (w 0xffc21c838d0526 0xa042348af51252 0x9ac0ed8375068e 0x17041f842858156)))) (q (q (q (w 0x2ac21c83ff050a 0x10b41ba826b03b6 0x76c21c838d1252 0xdd405583ff04d6) (w 0x193c5378734850b 0x281c2028285045e 0xa041ff84390a86 0x2ac1ba826b03b6)) (q (w 0x9ae00c8a6c845f 0x236c0cd84cf0325 0xab43a18b590256 0x178c01a840315ea) (w 0x3cc32780290e0e 0x25d464c80d50292 0x1aac02c80510156 0x2d4416e42818da6))) (q (q (w 0x35c07a87070bc6 0x26fc43b80ed050b 0x78c08780510096 0xa04398822f03ba) (w 0x12e00c822f18ce 0x70434882d315c1 0x6402586310dce 0xa060e1873483bb)) (q (w 0x8dc0d885a50462 0x133c4f78193158a 0x4ac20188db041e 0x1b4c06487431282) (w 0x16402880ab017a 0x12c1178c670d56 0x1cc400c81dd0396 0x12e00c822f18ce))))) (q (q (q (q (w 0x16402882a70e85 0x319c055804b017a 0x1aaa025c019045e 0x5a0e5c7290726) (w 0x238402881cb102a 0x6402c80ab0096 0x77600c82f48097 0x7a40ee80ab0711)) (q (w 0x2ac02c822f11c2 0x2274028839483bb 0x12c05580591252 0xe1c4f9856e83d3) (w 0x1ccc24685a5085a 0x193c56e83fb0326 0x11ac12a8735080a 0x5e405142878032))) (q (q (w 0x28fc512846b050e 0x1cc45088929032a 0x7a457a889d045e 0x14402c804b03ba) (w 0x1cc2051c0190156 0x77457a80a302c2 0x6402580ab00b2 0xf52051c22f189e)) (q (w 0x32600c80c90a0a 0x11ac06e827f0e51 0x6439a822f0e42 0x319c5418b7a83d3) (w 0x82a13fc357045e 0x125c226420b83aa 0x1aac11780ab11c2 0x4ac189888a850f)))) (q (q (q (w 0x82c14382f511ba 0x238422d84030352 0xa1e00c822f0156 0x72e00c81cb002d) (w 0x2ac0e5827f11c1 0x72e11786ab038a 0x1cca13fcaeb1115 0x136408b42898a82)) (q (w 0x6402c89a504aa 0x14c017880a8517 0xa44508828a8523 0x2842145c0530156) (w 0x13640e542918156 0x1fcc10441cb8516 0x14c0e586910522 0x184426c801700b2))) (q (q (w 0x136417a41cb8032 0x64117828b18ce 0xa2c01784788517 0xbd20e5c0ab0396) (w 0x72c470822f0352 0x9fa145c0190156 0x238440a803300ce 0x71414580ab0396)) (q (w 0x9fe00c822f0d56 0xa1a145c4970089 0x9fe13f86910396 0x6413c80d70bbd) (w 0x1c60388394850f 0x18c4038818703d1 0x9540b98287042a 0x24a4117824f04a6))))))))) (q (q (q (q (q (q (q (q (w 0x23841058691113a 0x77413f80ab0396 0x72c0d488e105ea 0x1c600c822f0156) (w 0x8bc44e838d08ad 0x93c0e780a300b2 0x14dc1ff41738156 0x2f4627822e830f)) (q (w 0x1c436980ab0192 0x61c05140c98032 0x2ac0b980c900b2 0x8bc10080a3845e) (w 0x1d0c41d81ee8193 0x22a41b5829282e7 0x5ca0c3c31f07fe 0x21c37341738032))) (q (q (w 0x3243a1806705a6 0x20410a8a4500e2 0x1a4405186ab045e 0x32c4bf82848103) (w 0x204318806d0eea 0x32441d80170156 0x5ca040c01900e2 0x32405180790096)) (q (w 0x1c1a025c08100e2 0x8e407680f50efa 0x20540fc850a8103 0xb742f189d90ab2) (w 0x1c1c308878b0cb2 0x263463e80d701da 0x1b402581db100a 0x205408b40a38032)))) (q (q (q (w 0x38c21d85e30193 0xbc29440cb8032 0x26fc0798017019a 0x1e2c07182dd0196) (w 0x6432784231922 0x32c51687068197 0x28e051806d0096 0x324463e8035114d)) (q (w 0x5c025883b017a 0x3b451340cb8032 0x1b4402898d0cf2 0x20406741178032) (w 0x1be41ae81170d56 0x206373806d0096 0x1b9c036885b0145 0x3cc01780cc8147))) (q (q (w 0x239404080a2819b 0x206065806d019a 0x1c1c2f1878b05b9 0x35c07680a381ea) (w 0x20440a89bf019e 0x28a040c06d0096 0x26fc067885d01ae 0x204036804b102a)) (q (w 0x2812065c0cb0147 0x12c2ec8beb0a22 0x1d3208bc01900da 0xf643838ac701d6) (w 0x334308811707a6 0x20405180170196 0x193a040c01900da 0x28e025878b0a7e))))) (q (q (q (q (w 0x5145f580771901 0x9ba03bc7070146 0x28e02587070f16 0x7640ea835d0ef9) (w 0x1dc37380a302ae 0x29d406b806d0df2 0x2040a487071932 0x178c16e40778096)) (q (w 0x1c1c3c580770147 0x52464c80d701e6 0x1de025808114ea 0x193c3c580e307a1) (w 0x175435540818e66 0x274211804b1922 0x48a065c0970152 0x37c308802f02e6))) (q (q (w 0x193c64886ab0196 0x55c040870715ca 0x15c054809d00aa 0x206036804b00ee) (w 0x12c37c840f0e69 0x32e03b809d0c9e 0x1b9a06fc5ad0df1 0xad432880df0772)) (q (w 0x324402b80970e86 0x32c03b804b0152 0x12c0548c91017a 0x48a06fc01900ee) (w 0x45e355804b1922 0x1d2c420822d0ca1 0x1aac02586f9022e 0x37c2ef8735022f)))) (q (q (q (w 0x27432780a901ea 0x37e040869100ee 0xb7418e8911121d 0x1aac37c8735022e) (w 0x1a44327804b0152 0x37c383809d088a 0x20603b80810196 0x2f43a186510569)) (q (w 0x25c37c85ad01eb 0x3d208bc0191922 0x3d600c804b1922 0xf6439a85690e65) (w 0x45c37380f5075a 0x2a4355805700da 0x1dc04e864f0096 0x20406f87070196))) (q (q (w 0xf603d803c80ef 0x2063738c2302a1 0x3c432782df0e69 0x1b9c16980810e0e) (w 0x177c14d82a901ae 0x18c402582b50f2e 0x640cf869100ee 0x35c0738b908103)) (q (w 0x7c01e8707164a 0x1dc318804b0102 0x32e4dc86e68103 0x1b4c15a8301007a) (w 0x67c34880770c62 0xaa406540df8102 0x18c406f8a9f0536 0xc740cf869100ee)))))) (q (q (q (q (q (w 0xb7c32740818102 0xad42ef80d701e2 0x204383801f0e6a 0x18c4025819f0d22) (w 0x2b2040c01900ee 0x1aaa065c64f0316 0x88406588830316 0x3c42d2864f0e66)) (q (w 0x125c01980770c62 0x2043a185df01ae 0x642118ad68197 0xcc31886911106) (w 0x37e06b84970e86 0x2b8c64085670b79 0xd1a07ac49903b2 0x14403d887f099e))) (q (q (w 0x37c04e881500a6 0x32c38380f5150a 0x1d0c24b85df0066 0x1efa040c0770102) (w 0x5c34880cb842a 0x17741a440df8032 0x18c4077861101be 0xf461180170b12)) (q (w 0x210400f870700ee 0x35c02580810e96 0x308c06b816b0032 0x7c3838077007a) (w 0x12c040874b1082 0x1a445e78ad281bf 0x1c1c37380df14ea 0x1624328801f007a)))) (q (q (q (w 0x12c040874b1082 0x1b4a040c0770c62 0x1cd4254840905fa 0x18c437c80e70c22) (w 0x37e61186e70b2a 0xdea073c0ef0819 0x20ec00b80e70bc6 0x64373843b0c62)) (q (w 0x1be42a5881481eb 0x1a08bc09d0096 0x419887fd0b92 0x140c5b4840706f6) (w 0x1c4c3088117002e 0x1b9c611835d0c62 0x27406f80f505f6 0x12c37c80770102))) (q (q (w 0x151c34840078032 0x1dc31880070f72 0x1be404086e706ba 0x150451540078096) (w 0x37e34885a50e66 0x27407880f594ea 0x20437380070e0e 0x18c2003c0770c62)) (q (w 0x3dc040807701ea 0x5c43d883a81eb 0x3dc07a804f1736 0x321c0b9404f8032) (w 0xbb403380a903aa 0x1c1c3d4842f0efa 0x1b9c1ae8077009e 0x1c02586f90102))))) (q (q (q (q (w 0x2a40808a74809f 0x1c1c3d4877d05da 0x12c37c86e706ba 0x12410440f580ee) (w 0x64064404983aa 0x1d0c18880348193 0x12435584230192 0x184406c807901aa)) (q (w 0x13c32780770c62 0x13c07a80df000e 0x18c404086e7000e 0x23ec39a404980ee) (w 0x1c3278049012e 0x165402586f90dce 0xb5424b40078102 0x1d2a024c3170642))) (q (q (w 0xcd40248033139a 0x1efa027c07b0466 0x1d2c4db8411041e 0xbc0198611002e) (w 0x1c03d80770c62 0x1d6417540c98032 0x125c64083ad0202 0xc8402b809d0e96)) (q (w 0x1c1c06480d301aa 0x1c03d8077009e 0x20e04187068193 0x1ccc327879f0e69) (w 0xecc04189a101e2 0x29d41d6802d01ae 0x15402c80ad0f62 0x32441d8173002e)))) (q (q (q (w 0x1ec040804b0df2 0x1cd2041c019000e 0x193c04b82e704ba 0x1ec04088b5019e) (w 0x16542e180230d56 0x5c0418691000e 0xa02056c0191076 0x1aac05680d7042a)) (q (w 0x20ec2e180170046 0x1c2ca80770c62 0x8e00c80830d22 0x274077881511c9) (w 0x1ec139827d0c9e 0x85406b8023000e 0x1dc31880830d22 0xd5c54140ad8032))) (q (q (w 0x16543a589b70be6 0xd540e4875c8193 0x94c26787db09ca 0x17cc1b38059009e) (w 0x210401785cf136e 0x2a403280d50e96 0x20c003807b00ee 0x177c064404f8046)) (q (w 0x13c35581c5015a 0x1ec04186910046 0x1eda003c081000e 0x6460840238f52) (w 0x12c4ec80bc809f 0x112025c019000e 0x64321408393b2 0x2f600c827c815b))))))) (q (q (q (q (q (q (w 0x7f2064c01904f5 0x6413c40d98032 0x3d600c81fe81bf 0x16ca08bc01908b1) (w 0x644c341458002 0x5e00c80168293 0x28320a8c0190a2d 0x6419e41578032)) (q (w 0x5ce000858c82d7 0x143a002c0010009 0x643ca41c98032 0x73e00c894c8397) (w 0x184a000c0010769 0x6447741dd8032 0x7be00c81f283d3 0x4120f9c01910b1))) (q (q (w 0x6408141058032 0x7e600c823e8207 0x1cda0fec01910e5 0x6408a41ff8032) (w 0x80600c8acc822b 0x2bb20efc01903bd 0xad402240198032 0x8b60e081668417)) (q (w 0x8be3a186690569 0xc1a119c4f5090d 0x1940a1423f85f6 0x9764e080448287) (w 0x1932137c4b909d9 0x24d42fe427389e6 0x1cb213cc6910d0e 0x1a3c354827b8566)))) (q (q (q (w 0x2a04022427d8e5e 0xa061b783fe84ff 0x9ba142cc0d0089 0x58c2d1810d02f6) (w 0xa3c19b825b0fb6 0x2a40d5410d85aa 0x2dcc5a7425b80f2 0x18dc034826f8dda)) (q (w 0xa427142878dda 0xa1c37683271756 0xdc17d80e08523 0xa1c1488a7b01da) (w 0xde37683270eb6 0xb2c4058b070599 0x2eac18180170052 0xc9c12d846b15be))) (q (q (w 0x1bb414f850108fa 0x802070c0370d2e 0x3845d580291232 0x1bb4280832700ce) (w 0x63c070826c850f 0xa1c1378b4f00e6 0x1bb428080370d2e 0x13dc39a40378876)) (q (w 0x9be0cd80bc81c3 0x188a143c46f0089 0x2e32148c6d70432 0x10ec0748155043e) (w 0x14144368640843f 0x35c0368917002e 0x10ec07480e302aa 0x245c00b4299843e))))) (q (q (q (q (w 0xac627c804a854f 0xa6406b85df002e 0x19442ca8b62857f 0xcb403680cd012e) (w 0x2cdc21d80e902aa 0x2401783170596 0xafc1a1895b0552 0x6ea066c299043e)) (q (w 0xbc06681bb80da 0x3a40aa821f0532 0x1ec04340cd8876 0x5a427b8288810f) (w 0xa2628283a282d3 0xa6636484f70df1 0xafe39a84f70db1 0xa6420480e1119d))) (q (q (w 0x5c60b8894081c3 0x90e3b888b30485 0x1abc58b889f0c3d 0xb363c380168587) (w 0x10e2167c0d70e9d 0x10e216bc1d30856 0x1120f1c1ed03c6 0x131402241ed94f2)) (q (w 0x5660ac804485bf 0x1c1c35088cd0e05 0xb9e445801685c3 0x65c0cc813f0135) (w 0xbb620d85e48137 0x48a17ac07513c9 0xbc17bc4430a0a 0x26fc00b86df05ea)))) (q (q (q (w 0x22d43958075171a 0x35c023407581ae 0x22d406d800c808f 0x1d4023811d01ae) (w 0xc60188016808f 0x1f4a03ac1b9002d 0x35c4e48047059e 0x47607788b4808f)) (q (w 0xec20dcc21501b1 0x1932167c3af0676 0x10ec0a980e3051a 0x177c00b415381ae) (w 0x10f4303831885eb 0x15143c842fd863a 0xdc403d83ac8603 0xc1611684e88607))) (q (q (w 0x5aa183c08903b9 0x1a40b343098236 0x86610c830482cf 0x1c320adc15b002d) (w 0x10144c943058746 0x5242c287908623 0x5aa189c0450442 0x65400b43178902)) (q (w 0xc6e3348016832b 0x5a190c11b01b1 0x9640e543239532 0xc1618286ee865b) (w 0x5a19bca63002d 0x41437c433b960e 0xd2600780c8867b 0x1a5c1abc40904b2)))))) (q (q (q (q (q (w 0xd8e519868c86b3 0xd9634f8c6d1461 0x1cb21b9c1110089 0x1a3a1bec72509f6) (w 0x6cc37d437f89f6 0x1a4427a868c8367 0x9ce139864e8707 0x1a8204dc09b1281)) (q (w 0xe8c358436586ca 0x1cd4279872e870f 0x1c340e787048713 0x73c348438b8e0e) (w 0x5c404d438d8d1e 0x30d41fd409b8256 0x1bf40f78626872b 0xe7611081c28737))) (q (q (w 0xa4c15284ad0909 0x112450781d9094e 0x1b2c0f9870683b3 0xebe14c804483e7) (w 0xec61d985cf18d9 0xecc1dd85cf0011 0x3f21dbc1c9076b 0x72435040fd86f2)) (q (w 0x2f20e4c3b112d6 0xaa40594379835e 0x26c00b40b38b9e 0xee61c480448137) (w 0x2072000c5af0001 0xefe358863d1056 0xf063018a430db1 0x40a1e6c57d0b0d)))) (q (q (q (w 0x324c39943d18b56 0xc7e18f88e887a7 0x241dd879d11d1 0x72e41581ca87ab) (w 0x28221ecc82b02dd 0xb64475841f067e 0x82e2bc820a867f 0x1aaa1d4c3a918fd)) (q (w 0x137c00041c98392 0x616e859305d2 0x1cca174c84f0d61 0x7721f3c72d09e6) (w 0xacc38643f189fe 0xfe62dd873287ef 0x546347842702a1 0x1aa435581cf0d61))) (q (q (w 0xf9c1598388839f 0xdfe1bf868c8713 0x185a1fec49703b9 0x1fe457f4407806e) (w 0x103e2378c0d04b2 0xf0c284817305b9 0x25ac204855f078a 0x5ce2a286a300ba)) (q (w 0x7721e1cc730089 0x169c38143c586fa 0x175c3e781188837 0x157c2c2816e883b) (w 0x108e2808640883f 0x70a212c1e30231 0x17437244278fea 0x1abc2bb873a8853))))) (q (q (q (q (w 0xe1e1c3869e8857 0x1f20cec19d002d 0x1f623e85cf0796 0xf2e36584f70e0d) (w 0x1a6a20cc4190dad 0x151437e442f8e7e 0x11ea21ec52f0dfe 0x1441a3443f87ca)) (q (w 0x7c347444b80a6 0x2e7c38644598d0e 0x1ccc27b86d688bf 0x3040a9884688db) (w 0x54e0a987048183 0x11218bc3171371 0x177c3a543838706 0x11ce1d1869688e3))) (q (q (w 0x7ca23dc74303f1 0x288c21e44818b62 0xf7a21ec1c50a22 0xa4636b8b090522) (w 0xf7e1d985cf0ea1 0x5a03ec9ad00f9 0xa7c2fd4485921e 0x15a4211864a853f)) (q (w 0xbe617c86368847 0xa7631b829d0e75 0x1f8210cc0690431 0x187c2ff869b162e) (w 0xf7e1ef8b40890f 0x4b2092c125002d 0x57400b412d8302 0x5860b0801682bb)))) (q (q (q (w 0x5a01ac1810069 0x65c00b41938326 0x6de0db8016832f 0x5920b1c18102c5) (w 0x66400b41658302 0x4ae09580168333 0x5a244c1810e95 0x64400b402d805a)) (q (w 0xce01980168323 0x5a093c127002d 0x60442041b18362 0x124e26a8016891b) (w 0x5a250c947002d 0x232c00b44a59192 0x12c60c089448957 0x5a259c825002d))) (q (q (w 0x2a1400b44b98eb2 0x131e0c085f28977 0x5a264caab002d 0x205400b434d869a) (w 0x13565d1801689a7 0x5a26cca9f002d 0x20a400b44df975e 0x138e5cd801689c3)) (q (w 0x5a272c967002d 0x98400b44e797ca 0x13b65b5801684c3 0x5a084c109002d) (w 0x6045bd44ef8f46 0x142e2e3801689fb 0x5a286cc8f002d 0x6044aa435386a6)))))))) (q (q (q (q (q (q (q (w 0xe5e0c083968a1f 0x5a21ac435002d 0x103400b45178ed2 0x147e51f8016881b) (w 0x5a290c82f002d 0x1fdc00b41e783ce 0x14a63e680168a47 0x5a296c1811379)) (q (w 0x26fc00b438f871e 0x21604280168a67 0x5a23bc477002d 0x19c400b45379512) (w 0x14ee51280168a73 0x5a29ec181106d 0x604164453f8eaa 0x5d60ba80168593))) (q (q (w 0x5a1ccc399002d 0xfa400b43918722 0x6d60da801687d3 0x5a0d9c1b3002d) (w 0x50c00b406580ca 0x123e24780168287 0x5a220c441002d 0x23c00b40038006)) (q (w 0x150e4418016811f 0x5a063c181018d 0x67c00b4147828e 0x39e0738016833f) (w 0x432117c22f002d 0x5c400b410d8302 0xabe0c082ae82e3 0x5a060c1810181)))) (q (q (q (w 0x86c00b4181883a 0x5e12180168437 0x13f2121c0470011 0x35c17a406380c6) (w 0x1c2c22f86ee883b 0x16002810a88bf 0x134a085c0ed05e9 0x291400b8067012e)) (q (w 0x152e0c586528a8f 0x25ca2a7c78d02dd 0x3a40aa82a7051a 0x19ec022455181ae) (w 0x15565b3896c8aa7 0x5a238c0d708e1 0x1ec2698017812e 0x155e35881c50066))) (q (q (w 0x156e10b818b0ca9 0x1a41bd82fd134d 0x242ad810b0c6e 0xbf635880330aae) (w 0x274055808d0bb1 0x11e2046c07b09a6 0x18da1bdc0330142 0x242ad810b062e)) (q (w 0x1ac439382fd011a 0x2ac23c408d808a 0x12f40b9869f05fb 0x27400641738066) (w 0x1ec1d984d309ba 0xdec56c43178bb2 0x1a7426e863d0216 0x2342d48173062e))))) (q (q (q (q (w 0x1c9a046c08d0566 0xae435341738572 0x23604681730566 0x107a0b9c37b07b1) (w 0x4f42e643178d3a 0xb6403d810d11b2 0x16ac3e9817307aa 0xa14046c5a9011a)) (q (w 0x43604682870566 0x28464584dd0149 0x1d3c1b782290186 0x30e35887d30b56) (w 0x1ac40618217062d 0xdbc47b40c3821a 0x4f63e985ab00f6 0x1274077817f0a4d))) (q (q (w 0x4c42b080430082 0xc7403a802d0a6e 0x63c01b84470126 0x15dc5338377027a) (w 0x48411d816e806f 0x43453380c3006e 0xde10b85a9011a 0x11e425d814d1401)) (q (w 0xdc1fb86a08083 0x1ce401781ba806f 0x11410f85030bd2 0xdc2a880e902aa) (w 0x19c1ba88668087 0x85c3b880d90382 0x1f4c05281210142 0x154402185ab14ce)))) (q (q (q (w 0xdc07180e902aa 0x2361468b8c8087 0x1032052c0d7054e 0x8c4061c72b013a) (w 0xae4052c0d7014a 0xdc021870314f2 0x10e0e1873a806f 0x2cdc16c851d09a1)) (q (w 0x1c5c00940e38066 0x3cc30a80410dfa 0x42c3298b3105ea 0x11457f85010066) (w 0x1c9438584bd03ea 0x10c44b873b04b2 0x1abc215870b0aa2 0x10ac39282b9006e))) (q (q (w 0x62c3274013806e 0x43607882f4806f 0x169c1ec84890e86 0x24a098c013008a) (w 0x24e3e984ed06f2 0x243a784510445 0x2e640498377053e 0x1f4c2d5896d12e2)) (q (w 0x25b2049c5a7042e 0x299c04985a71022 0x182049c0130262 0x24a098c37b09da) (w 0xdda09ec26b083a 0x1dd45cc8131053e 0x4c09e8a670fa6 0x169c049824301ae)))))) (q (q (q (q (q (w 0x4f600c81318026 0x8ca031c0630fa5 0x48424f806304ea 0x122409e8a6712da) (w 0x169c09880930486 0x10ac1e180638026 0x69c329406380c6 0x169c00940938dfa)) (q (w 0x18e136801380c6 0x2652090c2150469 0xd5c3934131801e 0x1e0f2800709ea) (w 0x17fc09ec09d01cd 0x3ae35086df01d6 0x96400380330081 0x3184620874316ca))) (q (q (w 0x7d4009800b00c6 0x1694009800b0032 0x11c43a140078026 0x1952003c00700c6) (w 0xd7417c810b14d6 0x106358870d0dfe 0x1e00985a3000d 0x1442009c21501bd)) (q (w 0x18e0e4803305fa 0x1bf20b9c03305f9 0x1bac269417f867a 0x7d40858689013a) (w 0x5fe0bf86ee8317 0x1df453581050ca5 0x242be817f06ba 0x191c384890a834f)))) (q (q (q (w 0x18c0b9818b034e 0x1c24781f5000e 0x2418883fe80c7 0xa9c04387e5185a) (w 0x6bc615802d0156 0x1aac0818511017a 0x11340c5c6a112d6 0x69e003806303ea)) (q (w 0xf2c58484f70ea5 0x4742f182d1088e 0x1ba400641af8796 0x21c0d38299035e) (w 0x7d400380630316 0xf2c15b846c835f 0x28407385e3034e 0x41401b41bb80c6))) (q (q (w 0x69c1e5846d042e 0x62c2be80090376 0xde003806303ea 0x11b4016801701cd) (w 0x69c1e5846d0266 0x62c2be8009038a 0x5e0fa800700c6 0xf2c23681050ef9)) (q (w 0x5fc1ae8017034e 0x62c2be8009006e 0x6bc0fa800700c6 0xde07888b4802f) (w 0xa64236879f057d 0x40c01b800d008a 0x1c05980870a22 0xe543584037802e))))) (q (q (q (q (w 0x10bc086863d067e 0x1abc00b8007008a 0x2ce295816680c7 0x872031c5ab00c5) (w 0x85c371410581e2 0x43427b854e821b 0x43619f810508da 0x4ce20c839f0c45)) (q (w 0x13dc31882d317a5 0xa641ae828d0266 0x7d407882f508da 0x70c2ad4133889a) (w 0x1cea099c1330a96 0x11b408585071436 0x4cc44b82170dfa 0x18c0e2844d021a))) (q (q (w 0xdc0048017000e 0x3341e5401783ea 0xbd4075844d006f 0x18e003801701ae) (w 0x5c06b82f507a1 0x3fa086c44d01d7 0x11b414681691456 0x25c406d80fe8267)) (q (w 0x36e06b82f5001a 0x5a415f85cb0019 0x43409980db0532 0x35c17a806301d6) (w 0xb0a00bc0170486 0x22031c6a105a2 0x1abc35080630f22 0x18f2031c1f512d6)))) (q (q (q (w 0x18c2d5882b1142 0x1a8435786b10a8a 0x21c247835a80c7 0x36e08e83f705a2) (w 0x85c0e182e50539 0x1c1ec80db0012 0xb9444b40db80c6 0x1c5c2d640438086)) (q (w 0x3f40a240eb8dfa 0x1b5c2da848509b2 0xc7419583270662 0x225c153861505ba) (w 0x10c39d8b310386 0x113406d87190e16 0x1c23e84bd00c6 0x1caa021c0170a12))) (q (q (w 0x10a06dcb8d054e 0x169c00b4043814a 0x204435540178086 0x48a021c0170d5e) (w 0x85c2be80bd06be 0xfe402180a5802e 0x10e021857d002e 0x13f207ec115002d)) (q (w 0x14bc37c810d88ba 0x13e441d85410fba 0x16ac07e81c5089a 0x10e0218243002e) (w 0x10c35781ff0e65 0xec41744043802e 0x3f6357896b0d36 0x173c25f83b30a61))))))) (q (q (q (q (w 0xf8208ac5050dae 0x5ec0b141238142 0x223c24582a105e2 0x48c47588df07de) (w 0xfb416c84fd0122 0x17144c889948247 0x4cc230843c8267 0x2409181c30422)) (q (w 0x1c2c36b873b022a 0x3f4052865d0e32 0x1c23e84bd03ea 0x5c0fc85050086) (w 0x7e2052c0430b4e 0x3d207ec6a1019a 0x1bba035c06b023e 0x15144c4852f021a))) (q (q (w 0x90c06686cb0e1a 0x1134282857d038a 0x1c052801701fa 0x5c066870a802f) (w 0x29400380fd089a 0x2cd200bc0430b4e 0x10e03383a10536 0x3540c88aa90985)) (q (w 0x110400e88db00a6 0xf432886730232 0x76224834d04c2 0x742d48673003d) (w 0x1554022401d8892 0x5c00e82b1042e 0xf4c35740a5800e 0x1c00b801d014a)))) (q (q (q (w 0xa4c1528b34814b 0xa0c01e836481eb 0x3d650780f481fb 0x242248141038d) (w 0x85c0038017007a 0x1c00b80fd07ee 0x300c0a7800481fb 0x84c108806b047a)) (q (w 0x3d425381c10386 0x96402285050dae 0x1abc32e87190e76 0xa0c3e980fd0dfa) (w 0xf40048449014a 0x7d40038017003a 0x1ae141801e800b 0x1600b8007000a))) (q (q (w 0x23cc2f8813b0961 0x4e408c40a58892 0x10c04a81eb10be 0x272c2f8404383ea) (w 0x3a41dd81550086 0x29412180d70892 0x11c21f81ed03ea 0x5c00e82b1000a)) (w 0x43800e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,11419342032762259776208434668396253442521178587168),(1,1058466321506164782),(2,1117021912686845984),(3,129208052826167),(4,1753174),(5,16711630971),(6,1277980),(7,37783433377478933802876977),(8,9150404799263391834144),(9,32989040082969),(10,134155116961906),(11,1117021912687337527),(12,131956831371311),(13,100616052613262),(14,1117021915707228206),(15,1058472921126355058),(16,1117019163707261025),(17,4868332966697140474703096249540640),(22,9731956782),(24,113809185431598),(25,13892706350),(26,113259362508847),(27,72544220187047067021860897),(28,1040449725315334289),(29,8188157999),(30,129208120172658),(32,4543799555643876513126101601935406),(33,74962256311731459634176055),(34,999534),(35,1761313),(36,594276206294564710765768589423),(37,1966192),(39,4464575984431777832985),(45,118210050605170),(46,126456119107681),(47,8117414168678488031372),(48,85772108693537),(49,9150593969138767970359),(50,14429937710),(53,1117021915708137586),(55,1053921485226065969),(56,131956093870192),(58,132503030603822),(59,16107380848),(62,1121523315238363278),(64,131949046661231),(65,131956025983086),(66,977394928928890926),(67,15503941847),(68,128658297176175),(70,1008894287730049057),(71,1085494515131858990),(72,1085494517682487497),(73,614084151698664781669051482171),(77,1040432129304018990),(81,72543814246043466947330080),(86,14630674542),(88,13893034094),(89,37178933583177474495668249),(90,1053955574985515066),(92,563017031416029213),(93,120407060586638),(94,3758489632),(95,113810192122001),(96,1053965465556475937),(97,8264862004534873276449),(98,13893034107),(99,113261979869231),(100,4026925088),(101,30239724085265),(102,1058472913474953249),(108,30790016876566),(109,123155771670561),(110,1080993118353580239),(111,4026990624),(112,8855419053356499083357),(113,8892389113699948421166),(115,86321998733358),(117,5030577370715351201958480659013691),(122,596758131850869344097116012591),(124,1117014217717112946),(125,1008919575892967457),(127,1080977170468036632),(129,1080977172749828154),(130,15101288605),(131,128658297176186),(132,9187537021624724111406),(133,113809990819886),(136,1053968771675185248),(139,8389550190),(140,12081004712),(142,14429692049),(144,517961789863288857),(146,100616656707630),(147,127004935774254),(149,127005875298350),(150,100066833784879),(151,119857237205085),(152,309521886228307425713168277536),(154,103366643630194),(155,119856968876056),(158,10537279534),(161,74961924054142260064706606),(163,72846414752957380297039918),(164,66526963531801),(165,15100993693),(168,1080992565644124214),(169,128657893703713),(170,123155503128600),(171,53330340937753),(172,14429347950),(173,102815948431406),(174,129204227498030),(176,129205167022126),(177,102266125508655),(178,128654404575279),(181,544983387358937113),(182,33248743951704575952740366),(183,66524480462880),(184,1040432131384459310),(185,129207314800686),(186,9150643509287042613294),(187,8154447287109207810198),(188,129205167038621),(189,129206173704365),(190,8523359635189950996526),(192,8670793972341076508718),(195,1058466322378367130),(196,770176012641493006),(198,102816619053134),(199,1117015867252506713),(201,96768433111086),(202,1058448727105191982),(203,96768164479022),(204,93469629595694),(206,1121524415823536174),(207,127005874864174),(210,53332488683552),(212,945869731537051763),(213,842273745968218226),(214,128657491681403),(216,97318390079534),(217,8892366574258851520558),(218,127004935594030),(219,132503030800430),(220,30239120105494),(225,68723436617760),(229,8523233532200287608864),(230,131953543487632),(231,131957100331066),(232,128655411290235),(233,12148170866),(235,8265136760400725508246),(236,8892389116447921987698),(237,12550824050),(238,15704416366),(239,1121528264047313082),(240,4612231007314720849945),(241,115461137539186),(242,1080990369036755034),(243,8670987630975223283758),(244,62126433763345),(246,123157785460832),(247,66524480274457),(249,1080987069696655456),(251,544988884380098577),(252,12483190894),(253,1035928531555762223),(254,4058765613814977445902),(256,14631256174),(257,15704932462),(258,558513977450307609),(259,4169428079254035619857),(261,131957100494963),(268,8633630235776529129497),(269,136901479964718),(271,9664471073),(278,98410049232918),(279,8855364999715811614766),(280,123155504037921),(287,67705159069679698469011470),(288,5030577385829137700545378296455215),(289,704545),(291,8634058069495463477280),(294,14698602610),(301,12550856818),(302,128658296487983),(303,1917051),(310,16711630958),(311,11878727712),(312,1085484072322023622),(313,1080992563899260956),(315,563012078982660125),(316,72543814137957075554582560),(317,74962034455341736399396896),(318,9150639005139538362400),(319,15704997998),(320,990912328974418034),(321,1117021915708088434),(324,68725584289839),(325,131957100691578),(328,74961001559275748956160055),(329,14228750536),(331,8302003222551797006486),(332,1080983771161682010),(335,4464575984433388511257),(339,10268844078),(342,66196436950026726450782222),(343,71032915284523648157630511),(344,16107036719),(345,563016477834666016),(346,131957100494959),(348,8188125231),(349,1053960524197716082),(350,14698094737),(351,131955220775023),(352,8634116675671562698867),(354,1035941174194331672),(355,69520835334965726346870798),(356,594280740356679538845523042351),(358,127005942538286),(359,968387732626915470),(360,14429692057),(361,8855256894083166822423),(363,136903292002418),(366,53332488618016),(367,15705260142),(368,8855473106452665548896),(369,1490998),(370,1286297),(371,1053944578527313966),(373,136903762043084),(374,123709756686493),(377,129206643695786),(378,13892845614),(379,67707446659606218157711393),(383,1053965471932342368),(384,4612231017210728603704),(385,14698610903),(386,123159932944480),(387,128658297176179),(388,752167664063275033),(389,15704973435),(390,14832836817),(393,4612231014461949534233),(394,14765744242),(397,8855495628299160141870),(399,1058466322848481437),(400,91812979466262),(401,8523413693231168675886),(404,1035946125620854898),(406,8523219989512682168352),(407,129207314800791),(411,1085462629361762350),(412,9150566928848098377817),(413,1058470170803527726),(416,62126433886240),(418,5608368706887595974688),(419,124258908258418),(420,37783433377478933802876960),(421,101713214660640),(424,132505379938511),(425,6936818037214422122542),(428,3691700639390439668142308420141088),(429,74961444524348241982791712),(432,12550840477),(433,1035941176207597622),(434,74961665939354409704570912),(436,120410819158130),(438,14295916658),(441,1053968771675275360),(442,14698569842),(444,62126165327889),(446,1117021365884354671),(447,1053968768856612918),(449,1080990366620926006),(450,8892393607402762928297),(451,119859250577466),(452,74962256307165729076469792),(453,131957100642400),(454,1080992565644206134),(455,118207768829998),(456,113812004225070),(457,7181131823),(459,1053945127477592111),(460,1116995521522630702),(461,9150566928847628369952),(462,563016477834477593),(465,8389509211),(466,74961665660079549385949243),(467,8188182575),(468,968389931717550246),(469,8634062628076712706202),(471,1080983771161772122),(472,74961924220789191112073274),(474,1040445321497026649),(475,571990864562561295732145848352),(476,131957099823226),(479,6862891423489994793018),(480,7600707119599589908512),(482,1117021365884354675),(484,102815746965618),(485,1080987069696565344),(486,63227220680751),(487,136354609979506),(491,128653062004760),(492,837755300718501920),(493,128656685883470),(494,1080992568060010586),(495,9150593980686123450457),(497,927827290380279867),(498,1117015867454570701),(499,1117024664687673455),(500,1085496714423746606),(503,8670956116774760267930),(504,128650578845743),(505,8486511180284925698087),(506,1062978720179241074),(509,4612235524110098858013),(510,131957100691571),(512,131955220758575),(515,7895855050070663372879),(518,87971266175022),(519,74961887246224700763660380),(520,14161477815),(521,72543814246064361359130671),(525,132506587021408),(526,13891911713),(527,37783470306983231441264672),(528,4612194984015663063087),(529,4665464287288788970168875716714555),(530,945857638117474418),(531,74961665777175888812007456),(532,8486511193484904308847),(533,136351925100664),(535,1080977172749738042),(536,74961001577306090384318496),(537,508960090113040416),(538,8892389088407757897774),(539,8855473083357954695207),(540,134154512908402),(545,1008919576698273825),(546,1080987066341130273),(548,129208120270962),(549,15167840370),(550,7718420539),(551,1121520563573293170),(553,1117021364273741935),(554,128656685891695),(555,134704402956403),(556,69823509682878783662325814),(557,15705333875),(559,74961665939322519102947387),(561,14430150809),(562,995357646566055968),(563,12617998450),(564,15705358563),(565,15436898419),(567,1035941176476033082),(569,100062940848182),(570,1067469673812541582),(571,132503232192558),(572,1058466322848104590),(573,1080990368232063091),(575,563003285104230429),(576,8855446074959296618592),(577,1121523315238363340),(578,114363102478382),(579,74961001712418480406143034),(580,131956831281199),(582,131957099716655),(583,127008023109678),(585,8670987641972487200814),(587,131957100691567),(588,12349530226),(592,113813011087406),(593,103366643679389),(594,103915459821614),(595,124259109585010),(596,113809990828177),(597,93469830922286),(601,1085494517078237230),(602,120410080764018),(603,12282208409),(604,1058459725644046382),(608,309521886154502435021900972058),(610,15705260155),(611,8523413693780991590447),(612,8670987648019868377134),(617,113809789468718),(618,113811803004974),(620,114363102445614),(621,129207717552335),(622,68725987016733),(623,62871780364720491245666350),(624,1040432130646196270),(625,123705125642286),(626,8634112174271495790638),(627,1040449723772100654),(628,15704932475),(629,563017027590438954),(631,842268247806033966),(632,131957301805228),(638,8670987648569691291695),(643,1116992773615460380),(645,1085468126920122414),(646,1058448729051447342),(647,1053945129088532527),(648,14630740083),(649,14497276117),(650,1117012562409168989),(651,8597218666330316947502),(652,124259512311922),(653,837769593967460406),(655,1058449279075696686),(656,1058448728715903022),(657,113811266027566),(658,8855446081551400108064),(660,113810192154670),(662,1053962723153895471),(665,84122707042350),(666,1117015862554853409),(667,1085458779393343534),(668,1058448727104962606),(669,1080993118353317934),(670,8670987641972487307311),(671,8670811982342277775406),(673,8671005645374336647214),(675,34396654795192360583279217923586408494),(676,544965794635972625),(678,1121520566325100658),(681,8265123232004891852833),(684,842272098311438490),(692,4612231017210728374301),(700,15704481907),(707,8187928623),(709,1058472919582482546),(725,12483256435),(731,12617998506),(732,12282183713),(733,8188207151),(743,127008090284239),(749,990907377279524979),(752,508960089509019662),(753,1080987069696835665),(756,126457662529583),(758,563003285641101341),(781,83571139043352),(796,837769594504372278),(808,129208119681138),(813,1085496717980688557),(818,127008023109746),(821,8375664083211111284851),(827,12282282098),(828,123159195074593),(836,136351656902713),(841,9150593986731289845789),(871,1117015863091757145),(874,8634062633025789968498),(877,128657893843040),(879,1008908581581832225),(882,1035951073422860384),(917,123155772538913),(929,131956832059503),(931,113813011112078),(934,30789479956497),(946,12013748366),(947,120409074057386),(949,1053944577856069660),(951,614085967227338109502823784470),(959,74962034901253078580404311),(960,1053962173465280654),(961,8265105228602035347534),(964,1080949676234367008),(967,1310862),(968,544999333096513592),(972,128657491705979),(976,14765744338),(980,8855446079355061403737),(982,4612231017210057252889),(984,118209782169742),(987,563003285842886688),(988,12282208401),(989,62125561430054),(1001,14631256187),(1010,14698569870),(1015,436899197539844125),(1026,12550668441),(1033,123155436650592),(1045,12483526717),(1049,15906595021),(1053,131955220668463),(1057,1058460275534569670),(1058,1053965465556877359),(1060,123159933321309),(1061,129206173802669),(1066,9150404794860983148576),(1067,30239791251481),(1073,8486484158688973414439),(1076,981863890114289680),(1079,102816753819802),(1084,1117021357562339383),(1087,1035945575932575886),(1088,9150422809263519162400),(1094,4501523518525920698442),(1099,136349642858551),(1107,12550611086),(1110,7933045809333962743950),(1112,8043708243427744768027),(1115,4169401057656271274009),(1120,14698561738),(1129,508936997617008665),(1133,1040455773099507878),(1136,1058466323049865370),(1139,131951059410991),(1140,129207382008015),(1141,14765744330),(1142,12282282144),(1164,14698070158),(1171,136351858401432),(1172,120410617782426),(1176,1121523315976560841),(1177,126458467934310),(1178,508960090381090833),(1180,4612231007314721300512),(1181,123709890445454),(1204,130307833036989),(1210,14698340512),(1213,549472143847800858),(1215,120407060586646),(1217,102266796204086),(1221,123155704971322),(1222,15101026457),(1229,131957099815024),(1231,127007620407462),(1234,120409141239986),(1235,544988887400505376),(1237,8670992152169519997106),(1243,1040449725517127830),(1245,109962371203209),(1248,128658296397871),(1250,120407261945998),(1251,120409141239968),(1252,14429937824),(1257,113810192154769),(1258,1085494518957400233),(1259,1058466322848489614),(1260,131956026073200),(1262,136355885252797),(1270,1117005969499996217),(1272,102816485294234),(1289,12349530272),(1292,123707272855606),(1293,562999985160208413),(1303,128656685875247),(1312,127008090284233),(1313,562982392168710161),(1316,1053962166686457949),(1324,534850550051423518200377278608),(1326,72543592795042589885022240),(1330,1117021362931589240),(1336,563016481593057309),(1337,128655343722619),(1338,12282232986),(1340,123157785567328),(1341,14698094734),(1344,15704998011),(1349,119856432111632),(1355,123707608768654),(1358,7489927596308643373082),(1361,1080947480969617441),(1366,8043465016612877893664),(1370,1008908581313396769),(1371,102816619479190),(1386,12282183822),(1394,123705327009934),(1395,103366643630231),(1399,14429667470),(1401,569507427775132106981965742102),(1403,97315168149536),(1407,1117019165250486383),(1408,62266395009605503776317472),(1414,128657558978720),(1416,120410080772283),(1420,1008923428546789520),(1422,123159933050976),(1432,1116978477548707933),(1440,1117015867252736089),(1445,70730646931632093518160014),(1448,1080949679992873053),(1449,1008921775722152029),(1451,8043708236831480209423),(1452,53330273763357),(1453,1008925627905581208),(1459,62126165450784),(1460,436899747497443360),(1472,103916131229846),(1473,12282232989),(1478,123155772473377),(1481,12282232974),(1482,100616052621465),(1486,1080993118353195178),(1490,1080992565912625264),(1491,136354072584312),(1493,463918595744325646),(1498,119856968982552),(1502,124806650757288),(1518,103366643867802),(1529,128655343706227),(1533,74961665925842512922214550),(1538,15033393248),(1542,126457662636143),(1548,128656685785135),(1567,128658296504431),(1569,14698496093),(1572,1053968769125048378),(1573,1053968767111782428),(1577,136347697217651),(1598,12550611089),(1599,116010759012502),(1600,16644964449),(1611,136355146326136),(1612,100615851294873)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xac4021842b0089 0x10e00b8007003a 0x19e204ac0cd0089 0x1b2c07a84a700a2) (w 0x112404a80450a0a 0xa0c3e98005003a 0x7d400380170086 0x16003801700d6)) (q (w 0x21c003401784da 0xb640b184d68087 0x25605584d280d7 0x10545ac800f0095) (w 0x48407f82e5001a 0xf2c15f842f04b2 0x24002800b02e6 0x3c035883a801f))) (q (q (w 0x13c4007c043002e 0x3a035c0050b46 0x142d1806b1066 0x1a7c204888c801f) (w 0x1400586a10d62 0x534275804080d7 0x714002800b173a 0x1ae007800900d6)) (q (w 0x6fc01f84910631 0x148c3c781990956 0x1c03584cf0066 0xfc0cb406b8596) (w 0xbd43a3849106aa 0x13442508033090a 0x1c002848300d6 0x10bc1c3403f89e2)))) (q (q (q (w 0x2904289829280d7 0xb9400640a585d6 0x3360908a1b01fe 0xa640e280a50012) (w 0x140358017057e 0xfe01f800f000e 0x1a8200bc037002d 0x20ac4bd40a594ba)) (q (w 0x2d6c042810b012e 0x73409f84570ade 0x122c2488197037e 0x2c17984d1029a) (w 0x1f424284a10972 0xb5414a803308ea 0x12e40078005014a 0x2e32042c007007e))) (q (q (w 0x12e404282310216 0x4c07f403f807e 0x38412c80a3071e 0x4e02283cb057e) (w 0xebc02280cd057d 0x1ac0e280130012 0x112009c0050016 0x1c01f8013006e)) (q (w 0x3e00780050016 0x2c01bc2b10089 0x3c035c005007f 0x148a007c0050b46) (w 0x3c0ae82d902f6 0x2940d88522810b 0x28e042800f02ba 0x1c03ec03300f9))))) (q (q (q (q (w 0x2bdc29140a5800a 0x28c05280090082 0x1ac007815d010a 0x112007c0050b46) (w 0x178c23f4041857e 0x3fc17282bd001a 0x10c0048121008a 0x3c08181f30082)) (q (w 0x4a020c0050016 0x168c007804100d6 0x4e20e800f800a 0x1400985a300d5) (w 0x3c00b80068027 0x169400285a30026 0xdb42a6400f800a 0x113c24982928027))) (q (q (w 0x112449881090026 0x140058037002f 0x1e0a020c00f000e 0x101421681a505ca) (w 0x19441ba83151252 0xfd2021c3cb09ee 0x162c0ae82db05de 0x2040098043089e)) (q (w 0x2c0848045007a 0x3c00380050892 0x2c02084010082 0x10600285a5000a) (w 0x5c009853d0525 0x8c2009c4491262 0x1034067804380da 0x35c00780070ca2)))) (q (q (q (w 0x100400285a50082 0x2c003800f0026 0x1600285a3000a 0x1e06b808d0461) (w 0x1054098400f805a 0x11140858aa28027 0xad40a984f30e0e 0x1ae24680448083)) (q (w 0x1a7a042c005039d 0xc84173408d8f6e 0x1414540a380ce 0x1dac05080e6814b) (w 0xde430780df04ae 0x1e6410b815316ce 0x2945328ba50b02 0x1c12052c085000a))) (q (q (w 0xf9c2798217076e 0x2940028045056a 0x10402240a58096 0x1454080a48083) (w 0x3c05180d2814b 0x102051c0d7000a 0x1ac05280051502 0xa2a052c0051502)) (q (w 0xee2066c0051502 0x9fa06fc0051502 0x96400940e1800a 0x3bc03788568027) (w 0x9cc085862f05ea 0x2a0404284f30026 0x1407082b501be 0x2d4404c84c080df)))))) (q (q (q (q (q (w 0x8a04cc2590c9e 0x1c41ee80990216 0xad4037872900fa 0x2a0404280df01c2) (w 0xe2c06680a5000a 0x123413f4023800a 0x8e002802300df 0x14540806b0081)) (q (w 0xe2407040238046 0x8c2d28005010a 0x185c07286368047 0x38417a82b48083) (w 0x1bc01180d7000a 0xcc1734023800a 0x1be0198a7a80d7 0xcc10b81c50a8d))) (q (q (w 0x194c34980ea80e3 0x1be5f9810b00de 0xdf203ec03b0e59 0x146248c3f0566) (w 0x21601180e10b46 0x3a410f82a70c59 0x384060811109f6 0x169c002808502a6)) (q (w 0xa9c29a40858046 0x2660518217112e 0x1c622a80710e75 0x70c10b848f08a5) (w 0x1407080850147 0x225c0378452814b 0x29400481c3042e 0x3840028a8100e2)))) (q (q (q (w 0x9ec397406f80c6 0x14031806f09fe 0x30404c406381c2 0x384002806300df) (w 0x274140808c80c7 0xaa42e784d9061a 0x1405a86b1010a 0xc24173407181c2)) (q (w 0x42c30f80710012 0xec401984dd0c7a 0x2d435886af0d42 0x18c0708085000a) (w 0x1c617283d880c7 0x18dc0b5811b00d5 0x1cec247800900e2 0x384042800508aa))) (q (q (w 0x236159845280e3 0x2cc426e82590001 0x21e428387190cba 0x70c10b82110426) (w 0x2400881f50216 0x38403180710146 0x7d40028a81010a 0x7d40318071084e)) (q (w 0x140318071011a 0x13fc13e400181c2 0x38400281f50002 0x169c070800500de) (w 0x601185a30046 0x27426940058706 0x31464082e08023 0xb8a011c00105c6))))) (q (q (q (q (w 0x1e404d40638002 0x1c6019806300df 0x21613680238046 0x16011800b0009) (w 0x8ac11281810201 0x1e4069801109aa 0x160118033000a 0x1600284970109)) (q (w 0x1a5a008c0790129 0xc7c022863b0026 0xc413c401393ae 0xb6447584050026) (w 0x4e0a886870d22 0x4c34283590159 0x433e86910d0e 0x64a005c0230016))) (q (q (w 0x4ac08c815d04de 0x86c166820f044a 0x4e01180050016 0x4c22d819d0929) (w 0x8c002800b0256 0x5c1c686968017 0x401180050016 0x4ac00b806a8027)) (q (w 0x8c002800b0026 0x35c0078b92800b 0x16000800505c6 0x18a005cb4b0f01) (w 0xcd402440138162 0x2a7443f4017852e 0x79402b80170012 0xcc00880c50026)))) (q (q (q (w 0x1e42698097000a 0x4e4212401380c6 0x135433b8057124e 0x134c57280130b4a) (w 0x14031803300f2 0x4e0198b92800b 0x18c002803300dd 0x137a00bc0e3000b)) (q (w 0x40401380750686 0x27410689bb124e 0x4c26a805508c6 0xb3c151829309a6) (w 0x1cea009c03300f2 0xb2c22f805d0126 0x134c019887f013a 0x11ac00b836500f2))) (q (q (w 0xeb200bc063018a 0x15c14a88ad07d6 0xb3c00984d50546 0x134c0198005002e) (w 0x142d3806300f2 0xecc0d281108027 0x2741d68849008a 0x2c03f87b100ae)) (q (w 0x1400985a70022 0x168c0198063018a 0xaec0054013800a 0x78c0928434802f) (w 0x134c26a80570cee 0x5a011c03300f2 0xcc00280230022 0x107403880630026))))))) (q (q (q (q (q (q (w 0x18c0628018800b 0xae43464011800a 0x260a009c0050002 0x2c4009c0130002) (w 0x1c9402e841a802f 0x4400280170a06 0x18e42dd40118026 0x124463f40138002)) (q (w 0x24405583ef11c2 0x1427e82d900f2 0x2e0402f40178022 0x4044938237004a) (w 0x33c421808b03ae 0x104402b83510252 0x26dc1c0803918fe 0x4415485cf00fe))) (q (q (w 0x7dc31b4023802e 0x2743dc8c9910d2 0x1437f8b691092 0x18c00883b5002e) (w 0x3b450940258b52 0x24e41cd820f0c8a 0x9412c85690386 0x5c01183650012)) (q (w 0x18a2012c5a900c6 0x1c3412c84b703de 0x8c1b2802508be 0x9603185a9002e) (w 0x2da41ef84b70749 0x1bf4385851506ba 0x8c0048365004a 0x18c2d4847d002e)))) (q (q (q (w 0x76400840178022 0x5e2d48063002e 0x884326897f0c5d 0x1cbc03c81c30ad2) (w 0x5c00283f10d52 0x5c002807d00c6 0x18ba011c063018a 0x1ee464c860f03ee)) (q (w 0x2da4205864d013a 0x4403183b5000a 0xfc401180170dee 0x1403e8017000a) (w 0x8e03180c5002e 0x14011884503b9 0x3e418a4023802e 0x9e031802586ea))) (q (q (w 0xed412340238046 0x31400b80050076 0x8e01180630022 0x1f2018c8450089) (w 0x5c00280310046 0x286200bc063018a 0x400b80050026 0x4c15784588027)) (q (w 0x440028001097a 0x1a3a008c0170876 0x433e80110726 0xdc0024011800a) (w 0x169c0088005818a 0x12dc36f4011802e 0x4e00082e3156a 0x2e343958073017d))))) (q (q (q (q (w 0x5e06b8b8301ae 0x16000800505c5 0x417180170b4e 0x168c00240118022) (w 0xcb415f40058022 0x14136842f0e86 0x14ca008c0631902 0x44025401780e6)) (q (w 0x77a008c0050902 0x18c0cf8c81000a 0xfc64040118022 0xf2c0f640118022) (w 0x11ea008c011000a 0x16940138023800a 0x1d0c10040278022 0x25d2013c027000a))) (q (q (w 0xd44e2403181ee 0x1e4271403781e2 0x9c0a581ca8073 0x46025801100c6) (w 0xb8c01180250401 0x8e00287430002 0x30a013c09d0e55 0x4a00bc0d7002e)) (q (w 0x44002883b089a 0x19440fe81528077 0xa4476811b0076 0x20ec3958b950036) (w 0x1ee40028013002e 0x44171802301ae 0x7e400f40138002 0x4c01c883b0062)))) (q (q (q (w 0x1400082e30046 0x142008038802f 0x4c01880170f32 0x154a009c00105c6) (w 0x8c427b8c990142 0xb8c00280fb171a 0x5e00980010022 0xc606b812b11d9)) (q (w 0x1406b80350035 0x417180230062 0x7e200dc0130022 0x8c01880051076) (w 0xe6008800105c6 0x11201bc037003d 0x184020803714e6 0xc441d801b0072))) (q (q (w 0x140118013002e 0x12c000801105c6 0x5e1158a128027 0x35c00b87b90e55) (w 0x5c5c18b8c802f 0x169400082e301ae 0x169c008c0110026 0x1400083628027)) (q (w 0x303200bc0010a36 0x11bc57f86e50846 0x1cc002897f03f2 0x103c0fc401b802e) (w 0x1400d84b71092 0xe743144017802e 0x6e350870b0e1a 0x2bfc606839d0589)))))) (q (q (q (q (q (w 0x16ac022800508de 0x28464c4017802e 0x8e00283bf090e 0x2ef420184cf0a15) (w 0x2ac0b88c7f0646 0x141f48079010e 0x8da018c12b0022 0x23b418180378116)) (q (w 0xc8c03f84e702e2 0x4ac018845b13aa 0x4400b800500c6 0x18ec1e387ee8063) (w 0x1a1c34a86850c3a 0xa9c09e85370256 0xe60088001005a 0x2c644cf8bfb0555))) (q (q (w 0x89c4ea84cb0a4e 0x11dc28584b3095e 0x1e40b88c7f0232 0x4400283e9059a) (w 0xdc476403b8256 0x139c1d483ad02e2 0x275424d832300fe 0x18c095803b08b6)) (q (w 0x5c00280310072 0x18e42c340318022 0xde00280010d02 0xefc35740398062) (w 0x14142b486d88077 0xec2d58005008a 0xee01880390f72 0x1cea01fc0f312e9)))) (q (q (q (w 0x2d0400d803b0bda 0xfc3dc800d010e 0x8a00bc039002e 0x6e4408037089a) (w 0x8e28283c10d35 0xc400b80050036 0x1824521870c8037 0xc400b801b0d42)) (q (w 0x32200dc0ad002f 0x22c41f1897b0306 0x1400d85050d36 0x1ee400b85110062) (w 0x8c00d40178072 0x169c00b8031000a 0x2e0c17140178022 0x6e06d80d70002))) (q (q (w 0x8e00b80110b4e 0xb8c0118005018d 0xf3422140318002 0x8c00b80050dbe) (w 0x442d180130062 0x5e23986848027 0x8e215805d14f1 0x18c022842915fd)) (q (w 0x169c0318023000a 0x4c01240238022 0x67c011402580c6 0x1262011c0630026) (w 0x9410040138026 0x1b641a580128063 0x8c01885050d36 0x3ea009c063000a))))) (q (q (q (q (w 0x1f4c00287b90b0e 0x6c00082e3004a 0xbdc36f40018026 0x1f4c002801b0002) (w 0x442d38013004a 0x1620387268003 0x600885a30001 0x11ac29d40118472)) (q (w 0xb6425a40138002 0xcec235801b8002 0x2011c00105b2 0x4c05780258a72) (w 0xeac00040138002 0xde13280008063 0x201cc15f0001 0x76c000403b82c2))) (q (q (w 0x1060578000807f 0x2024c0a70001 0x27c00040558492 0x17e054800080af) (w 0x2031c2510001 0x94c000406b849e 0x1c6125800080df 0x203ac15b0001)) (q (w 0x914000407d83aa 0x21e1338000810b 0x2045c8050001 0x26ac000408d931a) (w 0x24e54b80008123 0x204ac3c90001 0x146400040978b6e 0x46008898a8133)))) (q (q (q (w 0x204dc8a70001 0x1324000409d826a 0x28655b8000813f 0x2051c9c90001) (w 0x2b9c00040a590de 0x2a65888000814f 0x2055c3610001 0x143400040af89de)) (q (w 0x2d663e80008163 0x205fcbdd0001 0x156400040c386a6 0x3362518000818b) (w 0x2069c50f0001 0x147c00040db872e 0x386290800081bf 0x2071c1e70001))) (q (q (w 0x14b400040e5938e 0x3ae0c6800081cf 0x2078c1ab0001 0x269400040f58cb6) (w 0x3ee0e8800081f3 0x200ac0150001 0x14ec00040fd8cd6 0x40e29f800081ff)) (q (w 0x2084c1750001 0x27c4000410b879e 0x4561cc8000821b 0x208dc3910001) (w 0x6cc000411f8ece 0x16e02d80008243 0x2032c0650001 0x5f400041238286)))))))) (q (q (q (q (q (q (q (w 0x4c618d8000824b 0x2001c0030001 0x65400041338a86 0x4e60bc8000826b) (w 0x209dc25b0001 0x119c000413d845e 0x4fe25581188003 0xd1a0a0c01307f9)) (q (w 0x11a404c414386ea 0x52e01f84e8828b 0x5040098497008a 0x50601d82028027) (w 0x5041bf816f06f9 0x50603582550076 0x30fc62585450171 0x1241b9804506fa))) (q (q (w 0xec27481410093 0x2e601d84690286 0xdf461f82170601 0xdcc00481dd06fe) (w 0x2a43d0892902ee 0x21402a805100b2 0xfc01d85790172 0xc3c0a340558172)) (q (w 0x4fc20189290a2e 0x1bc02c84770232 0x1240908031021a 0x12602a80130af2) (w 0x1638680050db1 0x1561be805d0221 0xc02a830b0089 0xa2a001c0130b46)))) (q (q (q (w 0x4e288846b01fe 0x27a02ac4c50515 0x46c04f40b988d6 0x1741e2409f8076) (w 0x3fe0d6804480bb 0x1e8406780b70205 0x38406f805900a2 0x12406fc04101c6)) (q (w 0x14a4586404988d6 0x10406f804901ae 0xcc099404988d6 0x12427280df8172) (w 0x37c288810700ca 0x19427240498092 0x11a422584d281bf 0x41c0248041004a))) (q (q (w 0x52c0248041004a 0x40e0248041004a 0x126024805f0049 0x124083810301be) (w 0x1260248103098a 0x122044c08905bd 0x27c02e40038006 0x17617d80eb08d6)) (q (w 0x134c03380730edd 0x17437786dd0022 0x17603282fb01d6 0x2c204fc05f0041) (w 0x27c37280ff0022 0xe024800300ba 0x97c02285a3092d 0x2e72008c0230006))))) (q (q (q (q (w 0x9423580e30b46 0xe02080030076 0xc12f8011020e 0xcc09a800a8007) (w 0x2e4012400b80ca 0xc00580890016 0x169c1fe400380be 0xc1a005c0230006)) (q (w 0xbb2008c00b0076 0x1bc071826900b2 0x44018810d012e 0x2e005846b0006) (w 0x4620b836907fd 0x2e00580250289 0x4a011c0850405 0x9400185a70016))) (q (q (w 0xc2d3800b00aa 0x25a4293400380be 0x4e42489a68017 0x115417f877f09b9) (w 0x4f40224025808a 0x12604380628063 0x45202ac25f0089 0x9542d4809302de)) (q (w 0x1d409182e3013a 0x14a4018405d8006 0xec12f805d01ae 0x31400180750246) (w 0xc03a8123007e 0xcc25280628077 0xb8c12a816e80bb 0xec0848085812e)))) (q (q (q (w 0x194092805d0416 0x182044c0030076 0x10345c68093811a 0x494024808901ae) (w 0x254001803b00ca 0x14c269403b8076 0x10e4018c0310093 0x74c06180fb03e2)) (q (w 0x43c08981230262 0xee02f80030076 0x2260228349057d 0x14442b882ad0db1) (w 0x178c5a980890b2a 0x164014802d0096 0x4e409a85a504aa 0x1d402e809701c2))) (q (q (w 0x2ba044c065024a 0x224105402d805a 0x1d402f805d0076 0x1760018065024a) (w 0x18c00780870125 0xb402e80d701a2 0xc092807500be 0x954064400f80ca)) (q (w 0x134c0cb80a70336 0x17600181270066 0x8c402e813d0045 0x6d404e826905ca) (w 0x4c401d85a50232 0x8e03a8003001e 0x8c16b80fb0061 0xc00781310076)))))) (q (q (q (q (q (w 0x3e02f800f012a 0x19409280750109 0x49403a8337022a 0x21c030402380ca) (w 0x8c06b808b00c6 0x1d402f802d0b46 0x3c0328003024a 0x267c00580008047)) (q (w 0x12cc01982ab051e 0x49c04784af036e 0x7403280750232 0x3c00180230b46) (w 0x402f80948003 0x12401240018046 0x169c0e981f10872 0x43c0618037001a))) (q (q (w 0x407d80650012 0xc01185a3003a 0xb02000c05f001e 0x17c27080b10066) (w 0x4ac032812500ea 0x40cf80030002 0xe00c80018006 0x2005c25d0001)) (q (w 0xe408c400d945e 0x83403780a50252 0x772007c07d0412 0x1f406940199832) (w 0x304022401d8002 0x960de85268047 0x1d92016c03501a1 0x47a018c001006a)))) (q (q (q (w 0x10405640338312 0x2d408b8344806f 0xee17180010096 0x126000803515dd) (w 0x14c2dd80b70bb5 0x26c06a804b0202 0xb4018803500d6 0xca018c03b0002)) (q (w 0x186201dc0590052 0x85431b863104ee 0x1784209405d8f12 0x14c46082cb1026) (w 0x4016804b016a 0x35c06780d10052 0xbc0214061815a 0x2d401a809a8087))) (q (q (w 0x6a401d847880c7 0x68c1d380010af2 0xc405680010096 0xa456a4031806e) (w 0xee000807d0066 0x401d81a30095 0xac402f80ad0062 0xdc03040318002)) (q (w 0x3442dc80430062 0xc406b8037019e 0x168c018c0010562 0x186c05986968077) (w 0x114344857118a6 0x18c01d81590012 0x2d04120403b8002 0x2e0406240438012))))) (q (q (q (q (w 0x1f405f8079018e 0xee01d80618002 0x2962032cb8100e1 0x168c1f2810f014a) (w 0x4042168269051e 0x134067884b016e 0x2a4017837106d6 0x238419782d911d2)) (q (w 0xec056804d88f2 0xee02f81dd0062 0x1ae34080630521 0x4035807f001d) (w 0x5aa007c05f0b46 0x18c31180bd030a 0x3c363868113da 0x17a460c85a30dae))) (q (q (w 0x1b2c03080010a0a 0x401d85050062 0x1b243f7864080c3 0xeec030804100ae) (w 0x168c36b800f0d8e 0xc42f48c190d96 0x3e000803b0a0a 0x16413884cf00dd)) (q (w 0x131c15489b706ce 0x3b41ef40598002 0x1514538855f0c96 0x1a343928727042e) (w 0x1ec05180590dea 0x140c01885a3009a 0x16600780010076 0x16422d84c71381)))) (q (q (q (w 0x166007803b0002 0x3cc329826310a9 0xf7c1dd818f0116 0x18609781a50012) (w 0x1a240d2874d10d1 0x18425482e51682 0xfec32340618a06 0x1eb431482e51092)) (q (w 0x184343870b0e1a 0xec2ca80310b46 0x134004800f0002 0x3e02c800f0062) (w 0x1cb43c885450e5d 0x211434785a310f2 0xc402c8009001e 0x3e000803b09fe))) (q (q (w 0x3f44ea80210e05 0x1bc5c080390232 0x1e42d1807d017e 0x401d85030062) (w 0x17c007801d001e 0x12b40128118801f 0x13340c380ab069e 0x47c39588c10072)) (q (w 0xb4028806300a6 0x35c06780310002 0x18c021401d801e 0x168c00780470002) (w 0x35c53a801d0062 0xd3c1c2401d801e 0x6f44608187099a 0x1cac0558119015a))))))) (q (q (q (q (q (q (w 0x144037806300a6 0x11ac2f480f5005a 0x33c0188001003a 0x8a00ec00f01ae) (w 0x3c000801d0af2 0xdc2828442803b 0x3c000801d00ae 0x3440178006803b)) (q (w 0x8602f800781ae 0x28a007c00f003a 0x76007804901ee 0x8e01a80f7019d) (w 0xca012c7e500a6 0x169c02585e90346 0x314087812d11b6 0x34402880290122))) (q (q (w 0x7401280f7019e 0x24ea00ec001001e 0x943d0801d006a 0x35200ec00f0002) (w 0x400e80790046 0x169c41d401d801e 0x3c0008023815a 0x414011401d803a)) (q (w 0x7600e800f0002 0x3a011c0f713a5 0x7600e80ad09b6 0x7427c85a70095) (w 0x3a00ec00f0002 0x7400c40258b4a 0x740ee40198002 0x183c065868e805f)))) (q (q (q (w 0x401784ff0c5e 0x3c00c8023003a 0x8dc0b280648033 0x8240fd8129124e) (w 0x9403e80790142 0x66000801d0032 0x17c00c808d001d 0x66224810a801f)) (q (w 0x11200ecb670095 0xf5c022402387b6 0xbe007803c804b 0xc602084650501) (w 0x4395805701b5 0xa40c44033801e 0xd600080d500de 0x1ec007802f0651))) (q (q (w 0x3c2248098805f 0xe61a08000806f 0xe401dc0e902a9 0x1eea01cc0f904aa) (w 0x47c0a6803907e6 0x234c57940398002 0x3bc02e4043877a 0x187431682070bee)) (q (w 0x10e00480010086 0x12631488d30d0d 0xe6007803f0071 0x18c4026c4370371) (w 0x403380390d22 0x10c0b684328073 0x35c41d8009064a 0xa400080490002))))) (q (q (q (q (w 0x10406780d71232 0x18c4169804c8087 0x401c80430d22 0x401b84130012) (w 0xc945564039805e 0x441d83050076 0x104c000883b0106 0x401780090072)) (q (w 0x660078018805f 0xc6023800f0061 0x5a01cc04716cd 0x5e000883b042a) (w 0x5c31b84210c5d 0x12c00080310072 0x12c02380010092 0x12c0238b01005e))) (q (q (w 0x10436a40178002 0xe645b80248063 0x8a021c6db0089 0x112011c0430072) (w 0xcc011883b1336 0x24000883b005e 0x212200bc5a3002e 0x1b3c0d2835b023a)) (q (w 0x16142af4023808e 0x15d437e83390292 0x9340228bb50046 0xf42f44023801e) (w 0x8e00780010046 0x1b2c38682890ddd 0x3c000824d0046 0x11401884c48047)))) (q (q (q (w 0x3c00080231832 0x3e2011c0170d12 0x1a40ab8255045a 0x18dc20f8634805f) (w 0x13c381402f805e 0xc600086290e16 0x1a24018803b005d 0x8c00c8b410012)) (q (w 0xc4c34b402f802e 0xbc30e86870d2a 0x8c00c85e90012 0x362017c001002e) (w 0x44318bb500d2 0x8c00c80090d12 0x114171802f002e 0x400b80190bd2))) (q (q (w 0x325c10c83d6805f 0x306400b8009008a 0xb8c011802f0002 0x2ed2011c5a5002f) (w 0x52017c9d911a6 0x74000401593ba 0x8c34480170b4e 0x3940088014803b)) (q (w 0x4606b800f0082 0x15d4364829f0df9 0x11412182051266 0x17a409b80010bd2) (w 0x74008801f0002 0xb8c0118017001e 0x5600080e70023 0x40088c1905bd)))))) (q (q (q (q (q (w 0x3c09d4011802a 0x112406e40118022 0x234c4cd83a6802b 0x5e0128001091a) (w 0x200dc00f0035 0x1ea4292401d91a6 0x745da85ba803f 0x168c0008015003e)) (q (w 0x168c2d28017001e 0xbec07582e30cca 0x20200ac00f0022 0x42d1801509f2) (w 0x6412f4015801e 0x760228015002f 0x15c25480cb0c1d 0xf7c42284dd0c9a))) (q (q (w 0x123431785a70e5e 0x5400c801d09fe 0x3ac000847d05c6 0x56007801105f6) (w 0x3ac171802f0001 0x4400d800f05f6 0x540008489008a 0x36a00fc5a3003b)) (q (w 0x8e00780010082 0x13140054025803e 0x2e00f8015004a 0x7e02f800f00b5) (w 0x24cc5da804f174d 0x400f80090036 0x9600880150016 0xbe00082b90e49)))) (q (q (q (w 0x106c39381e10de9 0x2400e8001009e 0x94017801f0036 0x2e00880150016) (w 0x9400582b90c59 0x3ac17180150002 0x2e007801105f6 0x2c12e401d84be)) (q (w 0x2e0008015003a 0x5a003c027000d 0x4400580070b4a 0x169c00c848d008a) (w 0x2c00380010b4a 0x169400340158022 0x5aa00ec0110016 0x6c5d38bb510c6))) (q (q (w 0x3ac17182430002 0x44005800f05f6 0x7612f801d002a 0x169c00e80150005) (w 0xe008800b000e 0x212449a40078116 0x3cc54580ed0017 0xdc58e89d9000e)) (q (w 0x310a003c0030b46 0xac11f82dd0596 0x1c12f40118666 0x16ec03b4007802e) (w 0x5600380030002 0x3600786650019 0x21143968a49134d 0x24011804509fe))))) (q (q (q (q (w 0x542d18019001a 0x22a003c001000e 0x1c001800d81ae 0xc0368034800f) (w 0xa00ac00f007e 0xb741824017816a 0xc168824d1092 0x4003800f0912)) (q (w 0x190400885f88033 0xa40f482c68023 0x3b406680bb04aa 0x413b80030022) (w 0x2d5c5d586c88023 0xb241d180110dea 0x122400c8009000a 0x1c00b85e30002))) (q (q (w 0x15c00a40058096 0x2c740058a8a8023 0x239c24480110b76 0x6c0008007002e) (w 0x1400d8083000a 0x1600380010912 0x14003848905bd 0x3400280230002)) (q (w 0x2a2c02240058006 0x1142a48ba68017 0x934005c2e30016 0x3c2d180010bd2) (w 0x360038005002e 0x17a402284311809 0x3400485a30002 0x3b40028017000e)))) (q (q (q (w 0xc0008041005a 0x142d1800b002e 0x1c00085e9002e 0x68400880128017) (w 0x16545458ba7163a 0x242d180170002 0x2c002801f0036 0x15243064009808a)) (q (w 0x24281868d0e4a 0x1400380010b46 0x270402a4005802e 0x160038001000a) (w 0x35c01080570059 0x400b8005171a 0x3c2000c003011a 0x3c000807300be))) (w 0x6 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  intro h32 h59 h67 h69 h73 h79 h95 h96 h126 h128 h136
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u206 := (R u136 Z3392 136)
  have u208 := (R u136 Z3393 136)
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
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1369,(R (R Z2326 u111 111) u125 125),Z3904⟩,⟨Z565,(R u34 (R u1 Z1663 1) 34),Z2613,Z4038⟩,⟨(R Z829 u96 96),Z1964,(R u63 Z2823 63),Z4134⟩,⟨Z1129,(R u98 Z2145 98),(R u63 Z3139 63),Z1129⟩⟩,⟨⟨Z288,(R u32 Z1413 32),Z2368,Z3926⟩,⟨(R u79 Z648 79),Z1769,Z2655,Z4056⟩,⟨Z935,Z2014,(R u128 Z2902 128),Z4154⟩,⟨(R u32 Z1190 32),(R (R Z2195 u59 59) u171 171),(R (R (R u63 (R Z3247 u59 59) 63) u64 64) u191 191),(R u32 Z1190 32)⟩⟩,⟨⟨Z402,(R Z1471 u157 157),(R (R Z2456 u64 64) u176 176),Z3949⟩,⟨Z722,(R u98 Z1837 98),Z2703,Z4095⟩,⟨(R u82 Z1008 82),Z2046,(R (R Z2964 u123 123) u125 125),(R u82 Z1008 82)⟩,⟨Z1235,Z2233,Z3613,Z1235⟩⟩,⟨⟨(R u73 Z492 73),(R u32 Z1515 32),Z2511,Z4018⟩,⟨Z792,(R (R Z1904 u69 69) u97 97),Z2767,Z4117⟩,⟨Z1064,(R Z2089 u9 9),(R (R (R Z3096 u59 59) u64 64) u188 188),Z1064⟩,⟨(R u18 Z1297 18),Z2268,Z3769,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1390 u95 95) u123 123),Z2332,Z3909⟩,⟨Z607,(R u34 Z1714 34),(R (R Z2620 u59 59) u179 179),Z4042⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1983 u167 167),Z2859,Z4138⟩,⟨(R Z1153 u151 151),(R u98 Z2157 98),Z3186,(R Z1153 u151 151)⟩⟩,⟨⟨Z300,Z1429,(R Z2379 u126 126),Z3931⟩,⟨(R u79 (R u73 Z656 73) 79),Z1789,Z2670,Z4060⟩,⟨Z952,Z2021,Z2912,Z4158⟩,⟨(R u32 Z1197 32),Z2211,(R u128 (R (R Z3316 u96 96) u126 126) 128),(R u32 Z1197 32)⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),Z1490,(R u128 Z2473 128),Z3954⟩,⟨(R u79 Z761 79),(R u98 Z1841 98),Z2732,Z4104⟩,⟨(R u82 Z1012 82),Z2053,Z2977,(R u82 Z1012 82)⟩,⟨Z1262,Z2250,Z3637,Z1262⟩⟩,⟨⟨Z522,(R (R Z1552 u96 96) u126 126),(R (R Z2537 u81 81) u97 97),Z4024⟩,⟨(R u32 Z796 32),(R u34 Z1917 34),Z2783,Z4121⟩,⟨(R (R Z1075 u69 69) u81 81),Z2096,(R u128 Z3114 128),(R (R Z1075 u69 69) u81 81)⟩,⟨(R u82 Z1325 82),Z2274,Z3816,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u32 Z1395 32),Z2341,Z3914⟩,⟨Z614,(R u98 Z1736 98),Z2636,Z4046⟩,⟨(R u82 Z909 82),Z1991,Z2872,Z4144⟩,⟨Z1167,(R u98 Z2163 98),(R (R Z3200 u64 64) u190 190),Z1167⟩⟩,⟨⟨Z336,(R Z1442 u96 96),(R u63 Z2388 63),Z3936⟩,⟨Z674,Z1799,Z2681,(R Z4064 u126 126)⟩,⟨(R (R Z967 u67 67) u81 81),Z2029,(R (R Z2935 u59 59) u185 185),Z4162⟩,⟨Z1211,(R (R Z2222 u111 111) u123 123),Z3488,Z1211⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R (R Z1497 u95 95) u125 125),(R u128 Z2477 128),Z3958⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z1877,(R (R Z2747 u119 119) u125 125),Z4109⟩,⟨Z1027,Z2059,Z3001,Z1027⟩,⟨Z1268,Z2255,Z3661,Z1268⟩⟩,⟨⟨(R u73 Z542 73),(R u63 Z1566 63),(R u34 (R u18 Z2557 18) 34),Z4028⟩,⟨(R u79 Z807 79),(R u98 Z1942 98),(R Z2805 u126 126),Z4125⟩,⟨(R u82 Z1103 82),(R u73 Z2103 73),(R u63 Z3125 63),(R u82 Z1103 82)⟩,⟨(R u82 Z1332 82),(R Z2297 u173 173),Z3854,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1404,Z2357,Z3918⟩,⟨Z628,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2645 u119 119) u123 123),Z4051⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R (R Z2009 u111 111) u119 119),(R (R Z2884 u64 64) u184 184),Z4149⟩,⟨(R (R Z1181 u95 95) u119 119),Z2179,(R u63 Z3240 63),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z384,Z1447,(R u63 Z2399 63),Z3943⟩,⟨Z716,(R u98 Z1827 98),Z2697,Z4085⟩,⟨(R u82 Z998 82),Z2041,(R (R Z2959 u123 123) u125 125),(R Z4166 u126 126)⟩,⟨Z1218,Z2228,Z3498,Z1218⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R u32 Z1504 32),(R u128 Z2481 128),Z3995⟩,⟨Z788,Z1892,(R (R Z2752 u119 119) u125 125),(R Z4113 u126 126)⟩,⟨Z1048,Z2065,Z3085,Z1048⟩,⟨(R u73 Z1277 73),Z2259,Z3697,(R u73 Z1277 73)⟩⟩,⟨⟨(R u79 (R u73 Z550 73) 79),(R (R (R u32 Z1629 32) u64 64) u160 160),(R u98 (R u82 Z2586 82) 98),Z4032⟩,⟨Z814,Z1955,(R u63 Z2815 63),Z4129⟩,⟨(R u82 Z1113 82),Z2117,(R u63 Z3135 63),(R u82 Z1113 82)⟩,⟨(R (R Z1363 u59 59) u155 155),Z2307,Z3896,(R (R Z1363 u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1375,(R (R Z2328 u111 111) u125 125),Z3906⟩,⟨Z594,(R u34 (R u1 Z1666 1) 34),(R (R Z2615 u59 59) u179 179),Z4039⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1979 u167 167),(R u63 Z2824 63),Z4135⟩,⟨Z1133,(R u98 Z2148 98),(R u63 Z3140 63),Z1133⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z1423,Z2370,Z3928⟩,⟨(R u73 Z650 73),Z1777,Z2656,Z4057⟩,⟨Z938,Z2016,(R u128 Z2903 128),Z4155⟩,⟨(R u32 Z1191 32),(R (R Z2196 u59 59) u171 171),(R u128 (R u127 Z3295 127) 128),(R u32 Z1191 32)⟩⟩,⟨⟨Z404,(R Z1473 u157 157),(R (R Z2458 u64 64) u176 176),Z3950⟩,⟨(R u79 Z751 79),(R u98 Z1838 98),(R Z2721 u181 181),Z4099⟩,⟨(R u82 Z1009 82),Z2047,Z2965,(R u82 Z1009 82)⟩,⟨Z1242,Z2235,Z3632,Z1242⟩⟩,⟨⟨Z498,(R u32 Z1516 32),Z2512,Z4020⟩,⟨(R u32 Z793 32),Z1905,Z2768,Z4118⟩,⟨(R (R Z1070 u69 69) u81 81),Z2091,(R u128 Z3108 128),(R (R Z1070 u69 69) u81 81)⟩,⟨(R u82 Z1316 82),Z2269,Z3774,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨Z185,(R (R Z1392 u95 95) u123 123),Z2333,Z3911⟩,⟨Z610,(R u34 Z1715 34),Z2623,Z4043⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1984 u167 167),Z2863,Z4139⟩,⟨(R Z1154 u151 151),(R u98 Z2158 98),Z3187,(R Z1154 u151 151)⟩⟩,⟨⟨Z310,Z1430,(R Z2380 u126 126),Z3933⟩,⟨(R u79 (R u73 Z657 73) 79),(R (R Z1794 u67 67) u97 97),Z2678,Z4061⟩,⟨Z961,Z2026,Z2919,Z4159⟩,⟨(R u32 Z1199 32),(R (R Z2217 u111 111) u123 123),Z3317,(R u32 Z1199 32)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R Z1494 u95 95),Z2474,Z3955⟩,⟨(R (R u79 Z771 79) u95 95),Z1852,Z2733,Z4105⟩,⟨Z1021,Z2054,Z2978,Z1021⟩,⟨(R u73 Z1264 73),Z2252,Z3639,(R u73 Z1264 73)⟩⟩,⟨⟨Z532,(R u63 (R u32 Z1557 32) 63),(R (R Z2538 u81 81) u97 97),Z4025⟩,⟨(R u32 Z797 32),(R u98 Z1932 98),Z2789,Z4122⟩,⟨Z1076,(R u73 Z2097 73),(R u128 Z3115 128),Z1076⟩,⟨(R u82 Z1328 82),Z2275,Z3820,(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R u32 Z1399 32),Z2343,Z3915⟩,⟨Z615,(R u98 Z1737 98),(R (R Z2641 u119 119) u123 123),Z4047⟩,⟨(R u82 Z910 82),Z1997,(R (R Z2880 u64 64) u184 184),Z4145⟩,⟨(R (R Z1177 u95 95) u119 119),Z2166,(R (R Z3201 u64 64) u190 190),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u79 Z346 79),(R Z1443 u96 96),(R u63 Z2390 63),Z3937⟩,⟨(R Z695 u142 142),(R u34 Z1810 34),Z2682,Z4079⟩,⟨Z970,Z2031,(R (R Z2938 u59 59) u185 185),Z4163⟩,⟨Z1212,Z2223,Z3491,Z1212⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R (R Z1499 u95 95) u125 125),(R u128 Z2478 128),Z3959⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),Z1880,(R (R Z2748 u119 119) u125 125),Z4110⟩,⟨Z1038,Z2060,(R Z3016 u126 126),Z1038⟩,⟨(R u73 Z1271 73),Z2256,Z3663,(R u73 Z1271 73)⟩⟩,⟨⟨(R u79 Z544 79),(R u63 Z1571 63),(R u34 (R u18 Z2560 18) 34),Z4029⟩,⟨(R u79 Z808 79),(R u98 Z1943 98),(R u63 Z2808 63),Z4126⟩,⟨(R u82 Z1107 82),(R u73 Z2106 73),(R u63 Z3126 63),(R u82 Z1107 82)⟩,⟨(R u82 Z1334 82),(R Z2299 u173 173),Z3866,(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R u32 Z1407 32),Z2359,Z3922⟩,⟨Z638,Z1746,(R (R Z2646 u119 119) u123 123),Z4053⟩,⟨Z917,(R (R Z2010 u111 111) u119 119),(R u128 Z2896 128),Z4150⟩,⟨Z1182,Z2183,(R u63 Z3244 63),Z1182⟩⟩,⟨⟨Z385,Z1454,Z2435,Z3944⟩,⟨Z718,(R u98 Z1828 98),Z2699,Z4087⟩,⟨(R u82 Z999 82),Z2042,(R (R Z2960 u123 123) u125 125),(R Z4167 u126 126)⟩,⟨Z1224,Z2229,Z3521,Z1224⟩⟩,⟨⟨(R u73 Z455 73),Z1507,(R Z2483 u111 111),Z3997⟩,⟨(R u32 Z789 32),(R (R Z1900 u69 69) u97 97),Z2753,Z4114⟩,⟨Z1051,Z2067,(R (R (R Z3092 u59 59) u64 64) u188 188),Z1051⟩,⟨(R u73 Z1280 73),Z2262,Z3703,(R u73 Z1280 73)⟩⟩,⟨⟨(R u79 (R u73 Z551 73) 79),(R (R (R u32 Z1630 32) u64 64) u160 160),(R u98 (R u82 Z2587 82) 98),(R Z4033 u126 126)⟩,⟨Z816,Z1958,(R u63 Z2817 63),Z4130⟩,⟨(R u82 Z1115 82),(R u34 Z2119 34),(R u63 Z3136 63),(R u82 Z1115 82)⟩,⟨(R (R Z1364 u59 59) u155 155),Z2311,Z3900,(R (R Z1364 u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),(R Z1388 u95 95),Z2329,Z3907⟩,⟨Z598,(R u34 (R u1 Z1668 1) 34),(R (R Z2616 u59 59) u179 179),Z4040⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1980 u167 167),(R u63 Z2826 63),Z4136⟩,⟨Z1136,(R u98 Z2151 98),Z3184,Z1136⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1424,(R Z2376 u126 126),Z3929⟩,⟨(R u73 Z651 73),Z1778,Z2664,Z4058⟩,⟨Z948,Z2019,(R u128 Z2905 128),Z4156⟩,⟨Z1192,Z2198,(R u128 (R u127 Z3296 127) 128),Z1192⟩⟩,⟨⟨Z405,Z1478,(R (R Z2459 u64 64) u176 176),Z3951⟩,⟨(R u79 Z752 79),(R u98 Z1839 98),(R Z2722 u181 181),(R Z4101 u126 126)⟩,⟨(R u82 Z1010 82),Z2051,Z2966,(R u82 Z1010 82)⟩,⟨Z1248,Z2240,Z3633,Z1248⟩⟩,⟨⟨(R Z511 u66 66),Z1532,Z2513,Z4022⟩,⟨(R u32 Z794 32),(R u34 Z1906 34),Z2776,Z4119⟩,⟨(R (R Z1072 u69 69) u81 81),Z2093,(R u128 Z3109 128),(R (R Z1072 u69 69) u81 81)⟩,⟨(R u82 Z1319 82),Z2270,Z3794,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R Z1393 u95 95) u123 123),Z2335,Z3912⟩,⟨Z612,(R u34 (R Z1729 u2 2) 34),Z2624,Z4044⟩,⟨(R u82 Z906 82),Z1985,Z2866,(R Z4140 u126 126)⟩,⟨(R Z1155 u151 151),(R u98 Z2160 98),(R (R Z3198 u64 64) u190 190),(R Z1155 u151 151)⟩⟩,⟨⟨(R u79 Z334 79),Z1436,(R Z2381 u126 126),Z3934⟩,⟨(R u79 Z660 79),(R (R Z1795 u67 67) u97 97),Z2679,Z4062⟩,⟨(R (R Z964 u67 67) u81 81),Z2027,(R (R Z2933 u59 59) u185 185),Z4160⟩,⟨(R u32 Z1200 32),(R (R Z2219 u111 111) u123 123),Z3325,(R u32 Z1200 32)⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R (R Z1495 u95 95) u125 125),(R u128 Z2475 128),Z3956⟩,⟨(R (R u79 Z772 79) u111 111),Z1866,Z2736,Z4107⟩,⟨Z1023,Z2055,Z2994,Z1023⟩,⟨Z1265,Z2253,Z3641,Z1265⟩⟩,⟨⟨(R u79 (R u73 Z539 73) 79),(R u63 (R u32 Z1560 32) 63),(R (R Z2539 u81 81) u97 97),Z4026⟩,⟨(R u79 Z804 79),(R u98 Z1936 98),Z2795,(R Z4123 u126 126)⟩,⟨(R u18 Z1082 18),(R u73 Z2100 73),(R u128 Z3116 128),(R u18 Z1082 18)⟩,⟨(R u82 Z1329 82),Z2276,Z3823,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u32 Z1400 32),Z2345,Z3916⟩,⟨Z616,(R u98 Z1739 98),(R (R Z2642 u119 119) u123 123),Z4048⟩,⟨(R u82 Z912 82),(R (R Z2005 u111 111) u119 119),(R (R Z2881 u64 64) u184 184),Z4146⟩,⟨(R (R Z1179 u95 95) u119 119),Z2170,(R u63 Z3238 63),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R Z1445 u96 96),(R u63 Z2394 63),Z3938⟩,⟨Z709,(R u34 Z1811 34),Z2692,Z4081⟩,⟨(R u18 Z985 18),Z2039,Z2946,(R Z4164 u126 126)⟩,⟨Z1214,Z2224,Z3495,Z1214⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),Z1500,Z2479,(R Z3960 u126 126)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1881,(R Z2749 u119 119),Z4111⟩,⟨Z1039,Z2063,(R Z3017 u126 126),Z1039⟩,⟨(R u73 Z1273 73),Z2257,Z3665,(R u73 Z1273 73)⟩⟩,⟨⟨(R u79 Z545 79),(R u32 Z1607 32),(R u98 (R u82 Z2577 82) 98),Z4030⟩,⟨(R u79 Z810 79),(R u98 Z1948 98),(R u63 Z2811 63),Z4127⟩,⟨(R u82 Z1108 82),(R u73 Z2109 73),(R u63 Z3127 63),(R u82 Z1108 82)⟩,⟨Z1341,(R Z2300 u173 173),Z3868,Z1341⟩⟩⟩,⟨⟨⟨Z262,(R u32 Z1411 32),Z2362,Z3923⟩,⟨(R u79 (R u73 Z645 73) 79),Z1751,Z2647,Z4054⟩,⟨Z922,Z2011,(R u128 Z2899 128),(R Z4152 u126 126)⟩,⟨(R u32 Z1184 32),(R (R Z2191 u59 59) u171 171),(R u63 Z3245 63),(R u32 Z1184 32)⟩⟩,⟨⟨Z397,(R Z1469 u157 157),Z2446,Z3945⟩,⟨Z719,(R u98 Z1829 98),Z2700,Z4091⟩,⟨(R u82 Z1000 82),Z2043,(R (R Z2961 u123 123) u125 125),(R u82 Z1000 82)⟩,⟨Z1227,Z2230,Z3525,Z1227⟩⟩,⟨⟨(R u73 Z486 73),Z1510,Z2488,Z4013⟩,⟨Z790,(R (R Z1901 u69 69) u97 97),Z2755,Z4115⟩,⟨Z1053,Z2076,(R (R (R Z3093 u59 59) u64 64) u188 188),Z1053⟩,⟨(R Z1283 u81 81),Z2265,Z3756,(R Z1283 u81 81)⟩⟩,⟨⟨(R u73 Z554 73),(R (R (R u32 Z1631 32) u64 64) u160 160),Z2594,Z4034⟩,⟨Z818,Z1961,(R u63 Z2820 63),Z4131⟩,⟨(R u82 Z1120 82),(R u34 Z2122 34),(R u63 Z3137 63),(R u82 Z1120 82)⟩,⟨(R (R Z1366 u59 59) u155 155),(R (R Z2323 u111 111) u125 125),Z3901,(R (R Z1366 u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z1389 u95 95) u123 123),Z2330,Z3908⟩,⟨Z604,(R u34 (R u1 Z1669 1) 34),(R (R Z2619 u59 59) u179 179),Z4041⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1982 u167 167),Z2829,Z4137⟩,⟨(R Z1151 u151 151),(R u98 Z2154 98),Z3185,(R Z1151 u151 151)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1428,(R Z2378 u126 126),Z3930⟩,⟨Z654,Z1780,Z2665,Z4059⟩,⟨Z950,Z2020,(R Z2908 u119 119),(R Z4157 u126 126)⟩,⟨(R u32 Z1196 32),Z2205,(R u128 (R u127 Z3298 127) 128),(R u32 Z1196 32)⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),Z1481,(R (R Z2460 u64 64) u176 176),Z3952⟩,⟨(R u79 Z755 79),(R u98 Z1840 98),(R Z2726 u181 181),Z4103⟩,⟨(R u82 Z1011 82),Z2052,Z2971,(R u82 Z1011 82)⟩,⟨(R Z1259 u9 9),Z2242,Z3635,(R Z1259 u9 9)⟩⟩,⟨⟨Z512,Z1534,Z2525,Z4023⟩,⟨Z795,(R u34 Z1916 34),Z2782,Z4120⟩,⟨(R (R Z1074 u69 69) u81 81),(R u73 Z2094 73),(R u128 Z3110 128),(R (R Z1074 u69 69) u81 81)⟩,⟨(R u82 Z1323 82),Z2271,Z3813,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1394,Z2339,Z3913⟩,⟨Z613,(R u98 Z1735 98),Z2630,Z4045⟩,⟨(R u82 Z907 82),Z1988,Z2869,Z4142⟩,⟨Z1156,(R u98 Z2161 98),(R (R Z3199 u64 64) u190 190),Z1156⟩⟩,⟨⟨(R u79 Z335 79),Z1440,(R u63 Z2385 63),Z3935⟩,⟨(R u73 Z663 73),(R (R Z1796 u67 67) u97 97),Z2680,Z4063⟩,⟨(R (R Z966 u67 67) u81 81),Z2028,(R (R Z2934 u59 59) u185 185),(R Z4161 u126 126)⟩,⟨(R u32 Z1202 32),(R (R Z2221 u111 111) u123 123),Z3328,(R u32 Z1202 32)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R (R Z1496 u95 95) u125 125),Z2476,Z3957⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z1875,Z2745,Z4108⟩,⟨Z1025,Z2056,Z2995,Z1025⟩,⟨(R u73 Z1267 73),Z2254,Z3642,(R u73 Z1267 73)⟩⟩,⟨⟨(R u73 Z541 73),(R u63 (R u32 Z1562 32) 63),(R u34 (R u18 Z2551 18) 34),Z4027⟩,⟨(R u79 Z805 79),(R u98 Z1937 98),(R Z2804 u126 126),Z4124⟩,⟨(R u18 Z1094 18),Z2102,(R Z3121 u123 123),(R u18 Z1094 18)⟩,⟨(R u82 Z1331 82),Z2278,Z3825,(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R u32 Z1401 32),Z2356,(R Z3917 u126 126)⟩,⟨Z618,(R u98 Z1740 98),(R Z2643 u119 119),(R Z4049 u126 126)⟩,⟨(R u82 Z914 82),(R (R Z2008 u111 111) u119 119),(R (R Z2883 u64 64) u184 184),Z4148⟩,⟨(R (R Z1180 u95 95) u119 119),Z2175,(R u63 Z3239 63),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z353,(R Z1446 u96 96),(R u63 Z2396 63),(R Z3939 u126 126)⟩,⟨Z713,(R u98 Z1826 98),Z2696,Z4083⟩,⟨(R u82 Z997 82),Z2040,Z2958,Z4165⟩,⟨Z1215,Z2226,Z3496,Z1215⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R u32 Z1503 32),(R u128 Z2480 128),Z3989⟩,⟨Z777,Z1886,(R (R Z2750 u119 119) u125 125),Z4112⟩,⟨Z1046,Z2064,Z3071,Z1046⟩,⟨Z1274,Z2258,Z3670,Z1274⟩⟩,⟨⟨Z548,(R (R (R u32 Z1628 32) u64 64) u160 160),(R u98 (R u82 Z2583 82) 98),Z4031⟩,⟨(R u79 Z812 79),(R u98 Z1950 98),(R u63 Z2814 63),Z4128⟩,⟨(R u82 Z1109 82),(R Z2111 u97 97),(R u63 Z3128 63),(R u82 Z1109 82)⟩,⟨Z1344,(R Z2302 u173 173),Z3895,Z1344⟩⟩⟩,⟨⟨⟨Z287,(R u32 Z1412 32),Z2364,Z3924⟩,⟨(R u79 Z647 79),Z1763,Z2652,Z4055⟩,⟨Z934,Z2013,(R u128 Z2900 128),Z4153⟩,⟨(R u32 Z1187 32),(R (R Z2193 u59 59) u171 171),(R u63 Z3246 63),(R u32 Z1187 32)⟩⟩,⟨⟨Z399,(R Z1470 u157 157),Z2448,Z3947⟩,⟨Z720,(R u98 Z1836 98),Z2701,Z4093⟩,⟨(R u82 Z1007 82),Z2045,(R Z2962 u123 123),(R u82 Z1007 82)⟩,⟨(R Z1234 u96 96),Z2231,Z3559,(R Z1234 u96 96)⟩⟩,⟨⟨(R u73 Z491 73),(R u32 Z1513 32),Z2499,Z4017⟩,⟨(R u32 Z791 32),(R (R Z1903 u69 69) u97 97),Z2762,Z4116⟩,⟨Z1058,(R Z2086 u9 9),(R (R (R Z3094 u59 59) u64 64) u188 188),Z1058⟩,⟨(R u18 Z1290 18),Z2267,Z3765,(R u18 Z1290 18)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R u32 Z1632 32) u64 64) u160 160),Z2595,Z4036⟩,⟨Z821,Z1963,(R u63 Z2821 63),(R Z4132 u126 126)⟩,⟨(R u82 Z1121 82),(R u34 Z2134 34),(R u63 Z3138 63),(R u82 Z1121 82)⟩,⟨(R (R Z1367 u59 59) u155 155),(R (R Z2325 u111 111) u125 125),Z3902,(R (R Z1367 u59 59) u155 155)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

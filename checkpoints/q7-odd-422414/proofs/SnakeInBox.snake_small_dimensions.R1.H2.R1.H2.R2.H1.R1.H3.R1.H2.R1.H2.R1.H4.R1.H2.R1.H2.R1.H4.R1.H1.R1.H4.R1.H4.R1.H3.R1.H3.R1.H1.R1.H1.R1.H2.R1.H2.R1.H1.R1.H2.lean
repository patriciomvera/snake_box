import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2577435 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 132504104607917) (lf 4353854988144777674774) (lf 3162451)) (node (lf 13892706439) (lf 279256166205636634) (lf 893029) (lf 136349911810076)) (node (lf 12550627475) (lf 1646787) (lf 132507057660081) (lf 133053792796736)) (node (lf 15637815465) (lf 3468348217263261270030) (lf 136905574121656) (lf 16241279077))) (node (node (lf 13355786375) (lf 11289920812058490978322) (lf 53332287234073) (lf 102264245534736)) (node (lf 3422773267) (lf 68723570860061) (lf 127558852821158) (lf 1335402)) (node (lf 1286289) (lf 98530627489893313900199942) (lf 16443662547) (lf 16107044931)) (node (lf 837765199679471754) (lf 53331750412305) (lf 16980549821) (lf 138554572243056))) (node (node (lf 11476770955) (lf 12685090997) (lf 1810525) (lf 10939990040)) (node (lf 954862087519273109) (lf 139100905971869) (lf 8855486620552901755048) (lf 15369355310)) (node (lf 1466531) (lf 7047159881) (lf 139104933028083) (lf 136353267253326)) (node (lf 4058562945784431853606) (lf 50033618231379) (lf 576525630872207422) (lf 4058562945784431853606))) (node (node (lf 918828892453732493) (lf 66524279021593) (lf 6510338127) (lf 138548666662936)) (node (lf 1253401) (lf 576496490592534576) (lf 1135039063399366860) (lf 12483117114)) (node (lf 127005338443943) (lf 99740291179273090748661770) (lf 7986798679) (lf 16107044954)) (node (lf 35737416622097) (lf 14564368595) (lf 3178789) (lf 35737416622097)))) (node (node (node (lf 1597575) (lf 132503030800529) (lf 119311441649815) (lf 3178861)) (node (lf 1187857) (lf 12685107379) (lf 1941733) (lf 12483584058)) (node (lf 51131384569869) (lf 1745097) (lf 132506990543024) (lf 13826023502)) (node (lf 1400875) (lf 114912858300615) (lf 1121530463204868280) (lf 16913309820))) (node (node (lf 11208417415) (lf 12550824083) (lf 136903762043081) (lf 113259361976336)) (node (lf 14161191059) (lf 106115557187765) (lf 1908841) (lf 16643981347)) (node (lf 1581201) (lf 127007486189767) (lf 16309313747) (lf 16643981379)) (node (lf 11879686315) (lf 53331750363153) (lf 139104664527037) (lf 11879686315))) (node (node (lf 13624270987) (lf 16443154581) (lf 53332555816989) (lf 10201096216)) (node (lf 10268893331) (lf 9298023808194401632412) (lf 495455339820105802) (lf 133052584837166)) (node (lf 1417379) (lf 13490512009) (lf 139104933028053) (lf 14362124374)) (node (lf 97318524510375) (lf 102158438002440724053245970) (lf 8658067521) (lf 97318524510375))) (node (node (lf 9731956875) (lf 12953526441) (lf 53332555800657) (lf 105563585773596)) (node (lf 119309428007061) (lf 12953526449) (lf 7584211047) (lf 138550948364346)) (node (lf 15503581351) (lf 113263322349706) (lf 66528440393785) (lf 827488)) (node (lf 35737416572945) (lf 14832836821) (lf 3326251) (lf 35737416572945)))) (node (node (node (lf 1335443) (lf 8855234388183685070992) (lf 118761685827734) (lf 3277173)) (node (lf 11879456911) (lf 12550824091) (lf 4353927054535982596166) (lf 13825761358)) (node (lf 12684861581) (lf 1876181) (lf 65428794531939) (lf 1597530)) (node (lf 90068884478223274941366282) (lf 936862535504150670) (lf 16913416378) (lf 136354877866086))) (node (node (lf 900812294115631238) (lf 1482805) (lf 136903761928345) (lf 15369109520)) (node (lf 12013756563) (lf 103916399665309) (lf 108807751488355205353373736) (lf 105564793733166)) (node (lf 12953264273) (lf 127007486173319) (lf 1099011914909499570) (lf 117661569302606)) (node (lf 12685025453) (lf 132505178595529) (lf 1056863) (lf 12685025453))) (node (node (lf 7453250302387237781643) (lf 12013854871) (lf 139103053717661) (lf 10201284632)) (node (lf 14429659287) (lf 4362592303) (lf 1941613) (lf 12482797626)) (node (lf 1876137) (lf 14564270217) (lf 9150688575524852891828) (lf 131955757547606)) (node (lf 792729753094504590) (lf 1089988771796639938) (lf 8657969249) (lf 792729753094504590))) (node (node (lf 113809185431687) (lf 16711622825) (lf 576514084926357584) (lf 117658213859356)) (node (lf 1269787) (lf 614467) (lf 7449960527) (lf 117660629778496)) (node (lf 3825541159) (lf 15906480331) (lf 4722911483303528562744) (lf 16107044960)) (node (lf 132503030849709) (lf 16443416725) (lf 3350935) (lf 132503030849709)))) (node (node (node (lf 4764852231) (lf 1466419) (lf 66526963769431) (lf 83572547584016)) (node (lf 14027202705) (lf 35738222026805) (lf 128108608643239) (lf 786467)) (node (lf 1237135) (lf 56630151028807) (lf 531488535422451762) (lf 15435874371)) (node (lf 102816082649227) (lf 1712209) (lf 576529479565541436) (lf 16643981418))) (node (node (lf 2885787659) (lf 12416622771) (lf 423388948615282762) (lf 133050571571216)) (node (lf 117110136316053) (lf 139101174472885) (lf 136904835915977) (lf 117659421818926)) (node (lf 417827) (lf 8486466154191170060422) (lf 68727329415221) (lf 126457662455886)) (node (lf 8707709976289488486540) (lf 132505178546321) (lf 974911) (lf 8707709976289488486540))) (node (node (lf 112711552868493) (lf 12349390998) (lf 138553297895580) (lf 10201415704)) (node (lf 1237127) (lf 35738356260921) (lf 139104396091597) (lf 12482986042)) (node (lf 1026919682631073954) (lf 58829174317131) (lf 8121147495) (lf 786522)) (node (lf 96218677297294) (lf 1744981) (lf 3187075) (lf 96218677297294))) (node (node (lf 11745222795) (lf 9150449853405299277976) (lf 63229100089443) (lf 126454307012636)) (node (lf 10537361547) (lf 1663171) (lf 7449731119) (lf 15369502784)) (node (lf 12416524455) (lf 15906611405) (lf 136905641238713) (lf 15436914790)) (node (lf 106114751783057) (lf 65426915254343) (lf 3342661) (lf 106114751783057))))) (node (node (node (node (lf 1138823) (lf 132503030833297) (lf 4353854987594686316566) (lf 3277139)) (node (lf 113811198697607) (lf 279256166205571098) (lf 958565) (lf 138548935098396)) (node (lf 12550627467) (lf 1679555) (lf 132506789224625) (lf 136352327729216)) (node (lf 12416524425) (lf 4058707078566841499662) (lf 136905573990584) (lf 16242221170))) (node (node (lf 10134610055) (lf 12550840499) (lf 66526963769369) (lf 105562780467216)) (node (lf 5570256915) (lf 68723839311901) (lf 1044962122311188646) (lf 16107462768)) (node (lf 1581213) (lf 98531217785703672605851654) (lf 16443662515) (lf 16107724912)) (node (lf 1417261) (lf 62127843434513) (lf 16980484317) (lf 136355683172466))) (node (node (lf 13624254603) (lf 12416622741) (lf 53332555817045) (lf 95667712540696)) (node (lf 1237015) (lf 139100905906333) (lf 9150634525732254580904) (lf 126455514972206)) (node (lf 1859747) (lf 14027399367) (lf 136905641320661) (lf 138552290541646)) (node (lf 4058562945784431853582) (lf 63228026216531) (lf 8658067577) (lf 4058562945784431853582))) (node (node (lf 1171471) (lf 12953526453) (lf 6376087639) (lf 10940022812)) (node (lf 101715094462613) (lf 576496490458316848) (lf 1080994217999302828) (lf 131953878499386)) (node (lf 11342766215) (lf 113813212455051) (lf 13798705064518622167126) (lf 16241279066)) (node (lf 62126769446959) (lf 14832804051) (lf 3309861) (lf 62126769446959)))) (node (node (node (lf 1204363) (lf 132504104607889) (lf 118211661586583) (lf 3309933)) (node (lf 360314359609671692) (lf 12685107355) (lf 2007269) (lf 12886237248)) (node (lf 414364153013288980) (lf 1876169) (lf 132506722107568) (lf 14362001475)) (node (lf 58827831877675) (lf 114912858300559) (lf 2072819) (lf 15435907174))) (node (node (lf 13355901063) (lf 16308986035) (lf 119311441666201) (lf 117657408552976)) (node (lf 10403111059) (lf 106115557187757) (lf 66528037642343) (lf 16644333688)) (node (lf 10537345169) (lf 127008023060679) (lf 16309313715) (lf 16644595832)) (node (lf 12684992683) (lf 62128917192721) (lf 1139544861982818492) (lf 12684992683))) (node (node (lf 11476885643) (lf 12416606375) (lf 68725718605853) (lf 13087473688)) (node (lf 1253527) (lf 9298010295745849426076) (lf 495455339820105770) (lf 136351119769646)) (node (lf 1482915) (lf 14564335817) (lf 139104933028021) (lf 15369683030)) (node (lf 97318524510351) (lf 133605092925651) (lf 8658034801) (lf 97318524510351))) (node (node (lf 96216999387275) (lf 12953526425) (lf 4722803383716721393744) (lf 10469531676)) (node (lf 14564139161) (lf 106115490054320) (lf 7584211023) (lf 12885450816)) (node (lf 127005338427527) (lf 1679437) (lf 66528440164409) (lf 1876064)) (node (lf 62126769446929) (lf 16443449557) (lf 3162419) (lf 62126769446929)))) (node (node (node (lf 1597587) (lf 8855301943827497320592) (lf 118211594469526) (lf 3309941)) (node (lf 14026940559) (lf 12550758555) (lf 4353927054535982596134) (lf 14362001443)) (node (lf 8117414155484147122316) (lf 1026937276964864194) (lf 64329148555347) (lf 786499)) (node (lf 102816082665643) (lf 114363102478478) (lf 2072701) (lf 138553901154406))) (node (node (lf 900812294652502150) (lf 3825639475) (lf 977398781112287384) (lf 126453501706256)) (node (lf 14161240211) (lf 103916399599773) (lf 136905372803303) (lf 11677491246)) (node (lf 105563586494608) (lf 127008023044231) (lf 2007157) (lf 13825163342)) (node (lf 11879686285) (lf 114912858284177) (lf 1056831) (lf 11879686285))) (node (node (lf 42333143965709) (lf 101167016493206) (lf 139103053652125) (lf 10201333784)) (node (lf 1237139) (lf 4228341807) (lf 68727060930667) (lf 13087752250)) (node (lf 1482925) (lf 15638012041) (lf 9298262528114529304756) (lf 133055269191766)) (node (lf 96768768688294) (lf 963886882651390098) (lf 8657969217) (lf 96768768688294))) (node (node (lf 11745239183) (lf 16711622809) (lf 576514084926324816) (lf 10469720092)) (node (lf 50029725442059) (lf 680003) (lf 7449960495) (lf 12885639232)) (node (lf 7046766631) (lf 13758980237) (lf 4722911483303528431672) (lf 16241279072)) (node (lf 106114751783081) (lf 9003002018649834406036) (lf 3178821) (lf 106114751783081)))) (node (node (node (lf 4764917767) (lf 63225878454323) (lf 53332287348761) (lf 85771570872336)) (node (lf 7674638247921714299016) (lf 35738222026797) (lf 128108608413863) (lf 1335392)) (node (lf 10403111055) (lf 56630687948871) (lf 531488535422320690) (lf 15436636262)) (node (lf 837765199746654370) (lf 53331750412365) (lf 576529479028670524) (lf 16912449642))) (node (node (lf 1812062219) (lf 12685058227) (lf 423388948615282714) (lf 136349106503696)) (node (lf 810733705035423890) (lf 106115557073053) (lf 136904835915945) (lf 11677679662)) (node (lf 811043) (lf 5436416071) (lf 68727597867093) (lf 13825294414)) (node (lf 1433647) (lf 941365585509941392) (lf 909407) (lf 1433647))) (node (node (lf 112711552966797) (lf 11946737814) (lf 138553297830044) (lf 131951596797976)) (node (lf 14429642887) (lf 4722659250934311747632) (lf 139104396091565) (lf 12483035194)) (node (lf 1368103) (lf 58829979639883) (lf 8121147479) (lf 1876058)) (node (lf 1450033) (lf 5973385299) (lf 3293443) (lf 1450033))) (node (node (lf 13892706443) (lf 1531963) (lf 1035953273856082082) (lf 10469851164)) (node (lf 12550643867) (lf 1728707) (lf 1974385) (lf 126456722931776)) (node (lf 11342766217) (lf 8707854109071898132620) (lf 136905641107641) (lf 1876074)) (node (lf 132504104607919) (lf 4353854988144777773126) (lf 3162439) (lf 132504104607919))))) (node (node (node (node (lf 1204359) (lf 106114751733905) (lf 119311441748167) (lf 3318163)) (node (lf 13892968591) (lf 279255615845777434) (lf 1876195) (lf 11677319203)) (node (lf 837755303000948874) (lf 1745091) (lf 132506990739664) (lf 138551351017536)) (node (lf 15637881001) (lf 4058707078566841466894) (lf 1121530463204868280) (lf 16643981413))) (node (node (lf 11208351879) (lf 12148170899) (lf 136903762043093) (lf 9664225296)) (node (lf 10134659219) (lf 68723570810909) (lf 127558852591782) (lf 16241279011)) (node (lf 1253521) (lf 98531217821732469624815622) (lf 134706483716307) (lf 16241279043)) (node (lf 3020251149) (lf 62128917192781) (lf 16980484285) (lf 138554706460786))) (node (node (lf 10403045515) (lf 16443187381) (lf 53332555817037) (lf 102264782405656)) (node (lf 47830433718291) (lf 9298023808194401697964) (lf 9150666052578913616040) (lf 11677810734)) (node (lf 10773348927599370633250) (lf 14564270279) (lf 136905641320629) (lf 14362034262)) (node (lf 4058562945784431820814) (lf 50033618214931) (lf 8658067569) (lf 4058562945784431820814))) (node (node (lf 43431850270727) (lf 12416622745) (lf 6376087631) (lf 95667980976156)) (node (lf 12416393367) (lf 12953559225) (lf 1135037413527748780) (lf 133053390143546)) (node (lf 15503532199) (lf 113263389532354) (lf 2039929) (lf 16643981402)) (node (lf 62125695688721) (lf 16443416787) (lf 3326245) (lf 62125695688721)))) (node (node (node (lf 1335435) (lf 7084346957107568115856) (lf 118761685926086) (lf 3342701)) (node (lf 9731956877) (lf 102816351084699) (lf 1892455) (lf 1335363)) (node (lf 414364153013288972) (lf 1745101) (lf 1085497268139327664) (lf 14362894422)) (node (lf 58827831894059) (lf 114912858267791) (lf 2072763) (lf 131956831289446))) (node (node (lf 13356032135) (lf 16308920467) (lf 136903762043033) (lf 9664413712)) (node (lf 12013723795) (lf 106115557187741) (lf 62129454243913) (lf 16912769148)) (node (lf 12953297049) (lf 127008023109831) (lf 16309182643) (lf 16912449603)) (node (lf 11611234445) (lf 132505178595533) (lf 1056887) (lf 11611234445))) (node (node (lf 13624369291) (lf 12416606359) (lf 53332555702301) (lf 113259898847256)) (node (lf 14429659287) (lf 9298023808193998979228) (lf 495455339819909162) (lf 138550143057966)) (node (lf 1417385) (lf 15638077641) (lf 136905641074869) (lf 126458199326806)) (node (lf 97318524477583) (lf 118211795902611) (lf 8658034785) (lf 97318524477583))) (node (node (lf 9731956871) (lf 16711688377) (lf 436900847076180048) (lf 13087506460)) (node (lf 119309428007049) (lf 1597507) (lf 7584210991) (lf 13087801408)) (node (lf 15503515783) (lf 14027432139) (lf 66528306077785) (lf 15435874400)) (node (lf 106114751783085) (lf 14564368533) (lf 3326259) (lf 106114751783085)))) (node (node (node (lf 873787397950750854) (lf 8855301943827497287824) (lf 1777753) (lf 3277175)) (node (lf 14026940553) (lf 846779546229620890) (lf 4353927054535982366758) (lf 14362632278)) (node (lf 1269911) (lf 1630279) (lf 65428660183123) (lf 1597536)) (node (lf 96218878664843) (lf 114363102445710) (lf 576529479565672540) (lf 16107044970))) (node (node (lf 900812294652559497) (lf 7852171315) (lf 1117012018828214424) (lf 9664544784)) (node (lf 14161436819) (lf 139100906021037) (lf 132506789404873) (lf 13087653934)) (node (lf 319523) (lf 7896134315035445444742) (lf 68727597867123) (lf 13825212494)) (node (lf 15906250925) (lf 132505178595473) (lf 974959) (lf 15906250925))) (node (node (lf 95117487743115) (lf 12349489318) (lf 138553297895628) (lf 15369175064)) (node (lf 14429642899) (lf 1432179870104240174) (lf 68726792478797) (lf 113262180548666)) (node (lf 1876141) (lf 1663051) (lf 9298276040562678857908) (lf 136353804124246)) (node (lf 96768768688270) (lf 1089987672217763986) (lf 8657838145) (lf 96768768688270))) (node (node (lf 13892722831) (lf 136902151184565) (lf 576514084792107088) (lf 10469769244)) (node (lf 50031738724379) (lf 811075) (lf 7449927759) (lf 12885688384)) (node (lf 3825606697) (lf 14832771277) (lf 4722911483302723125304) (lf 16643981408)) (node (lf 97318524493969) (lf 1761367) (lf 3260741) (lf 97318524493969)))) (node (node (node (lf 4765048839) (lf 63225878437907) (lf 66526426882073) (lf 10939924496)) (node (lf 1204243) (lf 35738222026781) (lf 127008828350631) (lf 1876131)) (node (lf 10335993998) (lf 56630151012359) (lf 531487984525656114) (lf 868419)) (node (lf 783720904639398026) (lf 53331750412361) (lf 16980549869) (lf 133057014022256))) (node (node (lf 9597722763) (lf 12148170901) (lf 423388948615217178) (lf 138548129792016)) (node (lf 954862087250813074) (lf 139101174472877) (lf 136905372803273) (lf 11677728814)) (node (lf 1368227) (lf 5973286983) (lf 112434528969722038816768052) (lf 131955220676686)) (node (lf 61026184060971) (lf 1080978823225868432) (lf 909375) (lf 61026184060971))) (node (node (lf 918820095555379338) (lf 1515577) (lf 6510338139) (lf 133051108442136)) (node (lf 1761431) (lf 576496490592567352) (lf 132507057627309) (lf 15369453626)) (node (lf 10847144904496058220550) (lf 50033081278475) (lf 7986896999) (lf 15435874394)) (node (lf 35737416622125) (lf 6241820755) (lf 3326211) (lf 35737416622125))) (node (node (lf 113811198697611) (lf 32439015923739) (lf 1089996469384528034) (lf 131951865233436)) (node (lf 102814874558611) (lf 1859779) (lf 132507057856721) (lf 12885770304)) (node (lf 15637749927) (lf 1695823) (lf 136904835801273) (lf 16107044965)) (node (lf 132503030849681) (lf 3468384250458863616022) (lf 3342663) (lf 132503030849681))))) (node (node (node (node (lf 1335431) (lf 132504104607913) (lf 119311441748119) (lf 3309929)) (node (lf 7600842263877932630150) (lf 103916399648939) (lf 1908965) (lf 11678277678)) (node (lf 1286173) (lf 1679561) (lf 132506990739632) (lf 13825065027)) (node (lf 15637749897) (lf 4058707078016750108686) (lf 136904768684216) (lf 16644874360))) (node (node (lf 13355835527) (lf 16308936883) (lf 119311441764505) (lf 13087408144)) (node (lf 12013707411) (lf 68723570745373) (lf 127008761233574) (lf 16241680498)) (node (lf 1581209) (lf 118211393167559) (lf 134706483585203) (lf 16241942642)) (node (lf 7315234859) (lf 53331750395921) (lf 16980353213) (lf 138555109113976))) (node (node (lf 11476787339) (lf 16443220149) (lf 68725987057755) (lf 105563317338136)) (node (lf 10268893331) (lf 9298023808194401697948) (lf 59930565173323) (lf 131953073193006)) (node (lf 1384611) (lf 15638012103) (lf 134706483601589) (lf 14362083414)) (node (lf 4058562945234340462606) (lf 63228026183699) (lf 8658067553) (lf 4058562945234340462606))) (node (node (lf 43433863553039) (lf 16711622837) (lf 6376054863) (lf 102265050841116)) (node (lf 14563877015) (lf 12953559217) (lf 7584211051) (lf 136351925076026)) (node (lf 11745419399) (lf 112163810721930) (lf 66528440393817) (lf 16912449626)) (node (lf 35737416605713) (lf 14295916693) (lf 3162407) (lf 35737416605713)))) (node (node (node (lf 1597579) (lf 8855301943827497320616) (lf 118761685926038) (lf 3285391)) (node (lf 97316511015053) (lf 12550824107) (lf 65427854647335) (lf 1597603)) (node (lf 14832345243) (lf 1876173) (lf 1990771) (lf 737347)) (node (lf 58827831861259) (lf 114363102478534) (lf 1990843) (lf 133056342933606))) (node (node (lf 7305658333200028598407) (lf 8929061900174174208146) (lf 136903762026649) (lf 9664462864)) (node (lf 14161207443) (lf 139101174472891) (lf 62129454243881) (lf 102266258800686)) (node (lf 12953297041) (lf 118211393151111) (lf 133605898215603) (lf 16913031292)) (node (lf 15906218155) (lf 114912858316945) (lf 1056879) (lf 15906218155))) (node (node (lf 13624500363) (lf 12416508055) (lf 68725987057693) (lf 117657945423896)) (node (lf 10268893319) (lf 4362592315) (lf 495454789460115498) (lf 105565599039546)) (node (lf 1482921) (lf 15638143177) (lf 139104664330421) (lf 14362165334)) (node (lf 96218744414351) (lf 133605092909203) (lf 8658034753) (lf 96218744414351))) (node (node (lf 96216999387271) (lf 12416524441) (lf 576514084926357592) (lf 113260167282716)) (node (lf 7969822186296669536392) (lf 581699) (lf 7449960551) (lf 113262583201856)) (node (lf 8486285992611741450374) (lf 14832738507) (lf 4722911483303528562776) (lf 868448)) (node (lf 97318524526737) (lf 16443482325) (lf 3162431) (lf 97318524526737)))) (node (node (node (lf 2617368583) (lf 8855301943827363070096) (lf 53332287348809) (lf 3187075)) (node (lf 114910844559497) (lf 1548349) (lf 4353927053985891008550) (lf 1335386)) (node (lf 1269903) (lf 47834058006599) (lf 531488535422451794) (lf 1876163)) (node (lf 102815948431499) (lf 113813011087502) (lf 576529479565672508) (lf 16241279082))) (node (node (lf 1138699) (lf 7852236853) (lf 51133398278219) (lf 131951059927056)) (node (lf 7748434236364146507923) (lf 106115557138589) (lf 132506789404841) (lf 113261375242286)) (node (lf 352291) (lf 8486430125394151096454) (lf 66528306159669) (lf 15369617486)) (node (lf 15906349229) (lf 132505178579089) (lf 974943) (lf 15906349229))) (node (node (lf 95118293049483) (lf 12349489302) (lf 121510263619740) (lf 126454038577176)) (node (lf 14429642899) (lf 1581121) (lf 110016824881924623227781164) (lf 117660227125306)) (node (lf 1876149) (lf 50033081294923) (lf 8121147507) (lf 138552827412566)) (node (lf 96768768655502) (lf 1089988771729391762) (lf 3162371) (lf 96768768655502))) (node (node (lf 113811198713999) (lf 136902151184553) (lf 1859683) (lf 15369207836)) (node (lf 10537361555) (lf 1630403) (lf 7449927727) (lf 12885729344)) (node (lf 11879653543) (lf 15906513101) (lf 136905641238745) (lf 16912449632)) (node (lf 132503030849705) (lf 65426915254355) (lf 3293509) (lf 132503030849705)))) (node (node (node (lf 11208302727) (lf 11289668610479358230546) (lf 53332287332377) (lf 95667175669776)) (node (lf 5570207763) (lf 68723839311931) (lf 127558852821190) (lf 15436374118)) (node (lf 1286297) (lf 56630687883271) (lf 16443662563) (lf 1597546)) (node (lf 837764100167843978) (lf 62128917192783) (lf 16980549853) (lf 136355548954736))) (node (node (lf 10403029131) (lf 16443154611) (lf 423388398255423514) (lf 85772107743256)) (node (lf 954862087519248530) (lf 139101174472861) (lf 136905372803241) (lf 11677769774)) (node (lf 1400995) (lf 5973352521) (lf 112434676557187076642734132) (lf 133054732320846)) (node (lf 34637770743847) (lf 1728595) (lf 778303) (lf 34637770743847))) (node (node (lf 918828892453707914) (lf 66524816023577) (lf 6510338135) (lf 136349643374616)) (node (lf 14429642887) (lf 576496490592567344) (lf 139104127393965) (lf 126456320278586)) (node (lf 11745435815) (lf 58829174300683) (lf 7986896983) (lf 868442)) (node (lf 35737416622121) (lf 7852466261) (lf 3350935) (lf 35737416622121))) (node (node (lf 11745222791) (lf 279256166205636650) (lf 860261) (lf 133051376877596)) (node (lf 102814874558603) (lf 11953940565911115726914) (lf 132507057856689) (lf 131954281152576)) (node (lf 12416589993) (lf 4058707078566841499718) (lf 136905574121688) (lf 16108003440)) (node (lf 106114751766673) (lf 4353854988144777773078) (lf 3342667) (lf 106114751766673))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ea631781e50d79 0x1eae0f281eb0d61 0x1eac30f81e30c45 0x1eb6275837e8f57) (w 0xe7c275846106fd 0x13a427587388f5f 0x4d409d84928f63 0x1ece1a583128277)) (q (w 0x1ed61cb83430725 0x1b0a3dbc5590921 0x1b1a3dcc78d09da 0x1ee63dc84e909ee) (w 0x1dd23ddc1e105c1 0x195a3dec76d0956 0x108c32d47bf8846 0xe4a3e0c79f0ee2))) (q (q (w 0x1db23e1c077075e 0x10d23dfc7910f7e 0x10ac18947c58696 0x12ac2ac856e8857) (w 0x1f2612f82e08f8f 0x1f2e3c683ab0c65 0x17023e6c17904ad 0x56c24947cf89d2)) (q (w 0x5f426247d184aa 0x1f5601183948fa7 0xe543ebc36d0f65 0xebc1d983128fb3) (w 0x1f6e18a83fa8767 0xb823eec39908e5 0x112433e47df83c6 0xa7433e47e18ec2)))) (q (q (q (w 0x1f9618a83948fc7 0x11ca3f3c4190ae5 0xb4c35847e98756 0x15642ad874c8fd7) (w 0x139c277878c8fdb 0x117422f87448fdf 0x1e442b087548fe3 0x118c3ac47f38fda)) (q (w 0x1aba3fac7f10e8e 0x1fde16882cf010a 0x70a3ecc7d9072d 0xb3c35747f9831a) (w 0x106423947fb85a2 0x112408f86708ffb 0x106421187450c9e 0x1d723ffc47308e2))) (q (q (w 0x17aa400c745065a 0x51411085e10c2e 0x17ae06e811c8443 0x200e1a3849b0985) (w 0x1552402c363071d 0x78c0e04555848a 0x142c1bb8506900f 0x202e00f80329013)) (q (w 0x20361a1834b0821 0x13bc407c4ab0929 0x12ac2ba48118ab2 0xcdc1d683129027) (w 0xa7c16e48158686 0x20660b484a0902f 0x1bfc35886fb0966 0x10b42c3481b8e06))))) (q (q (q (q (w 0x1c3434a8014903b 0x1b3403c8014903f 0xb7a410c6ad0e5e 0x175436d4823859e) (w 0x17243bb48258d9e 0x1d642ea86f2904f 0x1c4434b80149053 0x1ab439780148d2f)) (q (w 0x1bb434580149057 0x1a6c38a80148d17 0x1b4c34480148d37 0x20b6196838e8d13) (w 0x1cca215c4270855 0x1cca417c6bb010a 0x1cd2418c69700f6 0x1af2419c69b00f6))) (q (q (w 0x5241ac735010a 0x1d6a34ec3130d3a 0x1d9a41bc76b08ba 0x1e9a41cc77708ba) (w 0x75241dc7570ab6 0x5a412d483d832a 0x21062168582907f 0x1bca421c17d02b1)) (q (w 0x1dd2422c3bf0876 0x95a423c7470ab6 0x7b40ac484984e6 0x1e2435686cd1097) (w 0x213e04281d4909b 0x213642681f30d99 0x1a563a5869502b1 0x562428c5f305fd)))) (q (q (q (w 0x1b9a356c7890d5a 0x1792429c6d70ab6 0x160a2efc1450bbe 0x7cc42545e58a82) (w 0x122c2a288429097 0x210e09e85830b0e 0x215634d845d0d2d 0x1ada42bc07b0d15)) (q (w 0x96a42cc07b00f2 0x1a5a42dc13d0282 0x141242ec1030202 0x1e408e485f89b2) (w 0x1bba431c10310c3 0xbec209485790ae 0x21408e486585ee 0x1c0c2ab870090cf))) (q (q (w 0x1bc42af870090d3 0x21b60fd82ea90d7 0x1e82437c3c30875 0x15fa438c6cd03f6) (w 0x12cc3a648738a82 0x170c3ba48758ea2 0x17443ba48778b8e 0x173438148798b96)) (q (w 0x173c3ba487b8dea 0xce243dc87b0baa 0x5a4252487d85ee 0x22060b481d890ff) (w 0xe541c98339009e 0xf0c3ae488380fa 0xa7434148858f1e 0xa7433c4887853e)))))) (q (q (q (q (q (w 0xa7437248898dbe 0x6640ec488b8cfe 0x199415186cc911b 0xbdc17e84a6911f) (w 0x1a1c35a80149123 0x216e42d80148d0f 0x1a4400a489390ca 0x11e43b746918e12)) (q (w 0x225e11e80be912b 0x1f444cc19903a9 0x227640a850a9137 0x44a44fc1f11011) (w 0x1412450c4530586 0xf3420748a389ba 0x5be09e816e914b 0x1424283834d0985))) (q (q (w 0x13bc2748794914f 0x8fc291822e9153 0x57c0f981d69157 0x15842ae8752915b) (w 0x1dc42e6879e915f 0x122c2c048b190f2 0x8a412b48b3890e 0x142a45bc0c9116b)) (q (w 0xef245cc34b069e 0xe541cb834b06da 0x1e5427986c69177 0x13b427386c4917b) (w 0x106436548bd917a 0x13cc3b748bf8d72 0x1d62461c6bd1183 0x231633a87770896)))) (q (q (q (w 0x231e184830d0779 0x15d2464c5350ae5 0xcc41ca48cb8f7a 0x233e15182dc919b) (w 0x2346150818d0505 0x132a469c41d0ae5 0x1408248d589a6 0x23660bf820c91af)) (q (w 0x165246dc4230ae5 0x117441848dd89a6 0x237e0ed81c29063 0x166a470c48909c9) (w 0x6340e348e38542 0x1cd4232875891cb 0x23a630b85d691cf 0x70a475c1db0389))) (q (q (w 0x23b62df85bb03c2 0x2477c2a10b31 0x21f22ebc5d90bae 0x134c2cd45d98686) (w 0x23ce29a859891e3 0xe4a47ac5330b2d 0x67a2ecc3970bb2 0x76c16f48f78352)) (q (w 0x23ee0ed82e091f3 0x81c47ec2cb05d5 0x24060a6814f11ff 0x240e373818d0d95) (w 0x239c22e84610e65 0x24161d8831291cf 0xb72483c0c30239 0x7940e04909853a))))) (q (q (q (q (w 0x24361f585509217 0x243e0d581b103a9 0xbaa488c17703a9 0x12d4282491384d2) (w 0x245e1d58474922b 0x1d7248cc29705bd 0x20ca48dc76d08ba 0x239c1be80811062)) (q (w 0x1b6422e86da9063 0x1d7a48fc101123b 0x1802490c76f08ba 0x1d0a300c5f30c2e) (w 0x21434349238a6a 0x12a42ba49258102 0x1b1c0f08636924f 0x24ae0dd81e31253))) (q (q (w 0x702494c7ab1251 0xa408e492d831a 0x90c1f680c0925f 0x11743794931816e) (w 0x24d619384109267 0x1bd249bc0250729 0x1f340b749339266 0x24e619683968f9b)) (q (w 0x15c249dc2a10cd1 0xb4209493d8956 0xfa4189493f8052 0x250e04283929283) (w 0x2516012802d0721 0x215e377808110ad 0x85a4a3c04b03a9 0x604261494982a6)))) (q (q (q (w 0x9624a5c5050a12 0xcbc209494d84ba 0x25460a68278929f 0x1b3a4a9c4d10b29) (w 0xf8c1894955831a 0x161c122855292af 0x53410949598afe 0x6ac0e84213842a)) (q (w 0x256e03381c2842b 0x15fc2c181850981 0x16ec2db849492bb 0x2586042839692bf) (w 0x96a4b1c17902dd 0x190400a49658f9a 0x23a42f946418c96 0x522f9c2ff0002))) (q (q (w 0x8ac12d4147828e 0x259e12e825491d3 0x25a63a280f50ce1 0x134c4b5c44b0b35) (w 0x11ee242847a92db 0x25be2e385d50e09 0x116a4b8c3450669 0xe5a22cc459061a)) (q (w 0xa74411445b809a 0x25d620d846e92e7 0x25de2bf81850b05 0x25e62098345081d) (w 0x95a4bdc2631095 0x212c4bd897d844a 0x25ee2ab85c09097 0x25fe22e85c70b81))))))) (q (q (q (q (q (q (w 0xd5e1ab835d0be5 0x13921aec5c9119d 0x174c2e044e586f2 0x133c13e851c919f) (w 0x2606103850684fb 0x13224c1c39f0705 0xca4c2c4e709a6 0x60c010c0210692)) (q (w 0x2626259850a930f 0xf161e283c10be5 0x15d40ed84a90a15 0x13924c5c25f05c2) (w 0x13962858505036a 0xc4a4c6c35b099d 0x263e45c850709ba 0x264625584230ae9))) (q (q (w 0x10f24c9c32d0825 0x24440ec4995888e 0x13402283929223 0x26662ac85c0932f) (w 0x10024cdc0750729 0xe841c1499d8186 0x2686224846e933f 0x268e0b284b70941)) (q (w 0x11ba4d2c42308dd 0xe8423949a7888e 0x26ae1d0861e9353 0x10024d6c17702dd) (w 0x113c23749af8636 0x26ce27a85c09363 0x1eda2fcc5f905fd 0x1b0c36387b90956)))) (q (q (q (w 0x26de03d811c936b 0x15fa4dcc39908e1 0x111c23549bb89fa 0x26fe18d837e937b) (w 0x103a4c5c98b0d61 0xe3a4e0c40d0056 0x11aa4e1c393004e 0xeec28549c58732)) (q (w 0x272610382ea938f 0x272e4e083370819 0xce61c789c30671 0x95412b802902dd) (w 0x273e1cf846a939b 0xfea4e8c39f08e1 0x117421c49d38636 0x275e0bf825893ab))) (q (q (w 0x11ba4bac9750c85 0x2bc12b49d9917e 0x12840bc858693b7 0x59425049dd8976) (w 0xcd24f0c4bb13bf 0x278e24f84a1005a 0x129a4f2c331094d 0x15fa3e9c49f0fa6)) (q (w 0x111c4ea49e78966 0x27a6078843a93ab 0x161c4f5c17d0981 0x104c068843493db) (w 0x17dc17f49ef881a 0x27c622386ba8bef 0x15ba4f9c25f05b9 0x27d625585590b96))))) (q (q (q (q (w 0x124424b81730961 0x12c62e485c082e7 0x11ba4fbc44708e1 0x180417f49f9882a) (w 0x27ee4dc85088c03 0x10f24fec31b0921 0x47c08249ff81ea 0x280e22084709403)) (q (w 0x1032502c29705d5 0x12cc2824a07865a 0x282e2e285c09413 0xe12506c0870239) (w 0x9b42c14a0f862a 0x202e0bd880a9423 0x11ea44bc0a7112d 0x504117447b8286))) (q (q (w 0xf4e17d83d2845f 0x154a2a8c48b0aa1 0x50c23e45538916 0xcd617b833488fb) (w 0x66a1eac2fb07a9 0x4fc0cf419b827e 0x67609f819c833f 0xf5a1e8c2fb07a1)) (q (w 0x121c40143d785f6 0xcde17b83369007 0x6822aac48b0aa9 0xbe41b341a1827e) (w 0x138e24484e286cf 0xda21b2c2f906c9 0xbe43eb436985f2 0x130624384c08faf)))) (q (q (q (w 0x1382262c4870989 0x121c26144e18912 0x22ae0a088aa8987 0x2492494c2d71251) (w 0x122c486492580f6 0x23de09f88f6921b 0x6424b8c2f712e1 0xbbc1924137826e)) (q (w 0xc9617883608323 0x14f21b0c4830a7d 0x4e410f453d8906 0x120624084d6843f) (w 0x5721e4c2f30791 0xbbc1914135826a 0xc86177832082bb 0x265202dc05b1141))) (q (q (w 0x17443f4432388ba 0x14fe17b881489af 0x1f1a09cc1390441 0x4442542218b9e) (w 0x1fc63f887fe8f8f 0x10023ffc00f1105 0xbc41ab481588be 0x212e2ea846e86af)) (q (w 0x269a441c46108e5 0xbcc1e248a188ba 0x26562e8846a878b 0x2112509c45d0875) (w 0xbdc44e48459266 0x26462e68990913b 0x245a40bc2cf102d 0x176c00049178ba2)))))) (q (q (q (q (q (w 0x62ee80008bb7 0x5122eec5e10289 0x17bc16a41458bc6 0xbfe2fa82fe85ab) (w 0x17ea2b1c6150ac5 0x185c2f345e18c2e 0xb5630b82d48bc7 0x176a17fc60f05fd)) (q (w 0x18142fb45db8c0a 0x17a62f885e88bcf 0x22f6c5f10bd9 0x4f400a40018be2) (w 0x52e0a58014827b 0x520a1c1430029 0x50400a413f827e 0x5260a480148283))) (q (q (w 0x522f7c68d0029 0x1a9c00a45f18d3e 0x17de35180148beb 0x522fdc6630029) (w 0x1a8400a46058d56 0x5630e80148c1f 0x562003c00702b1 0x440ac400d801a)) (q (w 0x56634781588023 0x11f230ac2fd08f5 0x5f4401447d890a 0x50e17e81428c2f) (w 0x5622f7c2ed0bdd 0x1c6c2f841598e2e 0x17d639385f48be3 0x17ea2fbc7230bed)))) (q (q (q (w 0x1cac30245fb8cda 0x183e38f860e8c0b 0x234200ac6270029 0x17343f8461d85a6) (w 0x198e00187fe8c4f 0x2112346c5c71141 0x118c437468f81e2 0x1a862ac89908d3f)) (q (w 0x26fa351c315071d 0x1702353c4ef06b6 0x1c5e36286ab89de 0x1b323f8c26d0d61) (w 0x7c0b747ff8b16 0x2116012825a9007 0x21be00680070281 0x10e2468c5590e2d))) (q (q (w 0xde4284499186b6 0x95406c89ac937f 0x2bc4b24a1584ae 0xa7c4114a17800a) (w 0x286e1ad843e9433 0x170250ec4d91295 0x22f42e04a1f89e2 0x288e02483669443)) (q (w 0xdfa512c395071e 0x6d44704a27862a 0x25aa514c5050a16 0x150c4f3496b8542) (w 0x28b61df89929457 0x962517c0af07a5 0x20b435b4a3182da 0x1a1a519c35506b6))))) (q (q (q (q (w 0x28d60068011000e 0x95a51bc0f1087d 0x28ee1168a3981a6 0x12cc2724a3d84da) (w 0x12cc47c850a947f 0x35c06f868691f3 0x290e19984129483 0x13d4032831d0709)) (q (w 0x9d413b8a3480cb 0x134428442778d82 0x131c2ca4a458b36 0x1fc2263c4390a2e) (w 0x3d421d47f18ff6 0x27f627789fc948f 0xc524c87d0729 0xce41b38a4b8092))) (q (q (w 0x3640698686949b 0x294627585c0949f 0x4f2529c0dd0821 0x97c4094a55804a) (w 0x274e1e189d294af 0x2926001807b1491 0x27d252cc0490d0d 0x11e42644a5b8a6a)) (q (w 0x297e12e82e094bb 0x2946365855714a1 0xdfe278835b06fd 0x1b32530c44b11dd) (w 0x287c3624a638a6a 0x299e2ae85c094cb 0xb7a534c3bf081d 0x2d450b4a6b853a)))) (q (q (q (w 0x104a537c3d514db 0x3742074a71804e 0x29d618a8a5294e7 0x120253bc1db1045) (w 0x29e626784c9034e 0x11b251ac6c11469 0x18041e44a7b8742 0x1ebc00c81908c03)) (q (w 0x6461cf84eb0706 0x17f253ec35b14b9 0xf1c01d80190002 0x10f43d783830322) (w 0x103a00cc39f0872 0x114c189403b819a 0xefc01d419188a2 0xefc21c44518872))) (q (q (w 0x1b141ad84508bfb 0x29fe1018a3488a3 0x1032540c27d087d 0x10e418a8a83877e) (w 0xf52543c7af150b 0x2a26208840d015e 0x49430f4a8b8656 0x127a546c4710742)) (q (w 0x190a547c32b096a 0x11bc3658423151a 0x112408f8664951b 0x2a3436584230c86) (w 0x4bc4c586429523 0xe641d0861f0256 0x1994365855708e6 0x29443638a8d0892)))))))) (q (q (q (q (q (q (q (w 0xcac24f412b9522 0x294606884109317 0x190c45f841508a1 0xf22228c6cb0846) (w 0xd0c28240a38146 0xd3428343c9868e 0x28c21c4a8d8a12 0x135417f86030646)) (q (w 0xd6c35986bf0b2a 0x1146228846e8147 0x1b2422884470ffd 0xe7c239412b8256) (w 0x11ca26ac6c708a3 0x37c5214603917e 0x237629a88dc8fff 0x3ba095c12b0d75))) (q (q (w 0xd1c2504a43912e 0x26ac4414a91894e 0x2a4e19984109357 0x108c20880cd0c85) (w 0x2a5e0588256952b 0x2a6618483431511 0x28a2545c3091515 0x95254dc307096a)) (q (w 0xd6c1c14a9d8456 0x4ae09586bc953f 0xb72550c44f08e1 0x26e447c4aa384ba) (w 0x2a4e06d8a9291f3 0x26ca552c9d10d8d 0x9b417549b38aba 0x96411c822e954f)))) (q (q (q (w 0x3640b68aa984b6 0xcac21484109557 0x10440318a0e955b 0xf843eb4aaf823a) (w 0x5fc53f83ba9563 0xc4a53fc5070a0a 0x10941894ab3897a 0x12e424f4ab58852)) (q (w 0x262e25c898a956f 0x2ae624f834513c5 0x10c6218842f0625 0x1ece1f483750f65) (w 0x2aee18484bd12b1 0x160255ec4f114cd 0x17e255fc54b04ce 0x8a412d43dd87ba))) (q (q (w 0x2b0e13385829583 0x12ec562c2710b0d 0x2b260d4820c958f 0x2b2e260814f0aa5) (w 0x134c2ca85111309 0x157436184b30d8e 0xd6c364812b14ca 0x144635d84470d8a)) (q (w 0x15344a98a7f1549 0x161c184830d0a66 0xdf436089590afe 0x144435d84470256) (w 0x28d2288c6bd0d9a 0x138a4c2c2c10586 0xc34343811300ae 0x2a2454983e7079a))))) (q (q (q (q (w 0x145421f80f1081a 0x13443d783150992 0x1ae4362835b09e2 0x1b242ae86c30abe) (w 0x35c45545158d8e 0x2a2424d825904aa 0x16342d585490af2 0x112433289850a2a)) (q (w 0x12cc2af86b90882 0x1b242ae86c30976 0x265419e80188a2b 0xe7c1ad84f10f5e) (w 0x1b0c25986c70a2a 0x1acc532855f0aba 0x1aec36286c90d0a 0x6609585110d7a))) (q (q (w 0x141424f8399144d 0x2cc054805a8a2b 0x1284127840f07aa 0x2b1c51a8a8b0626) (w 0x1ae436185490a96 0x157c2ae857f0b0e 0x1b04224866514ca 0x1ad423e86bb0d92)) (q (w 0x6409585110d7a 0x28d426f8514932b 0x1524189854b158e 0x2a9435a86c10afe) (w 0x29942af86b91516 0x13c435a847d0d92 0x1af435d86c506b6 0x265400c812b0a22)))) (q (q (q (w 0x6455e86c28033 0x1a3200cc6c50d92 0x144635d8019082a 0x1af420a84b309a9) (w 0x220a26ac0190256 0x217c3634515882a 0x135428a8399073e 0x2ad435e85110d9a)) (q (w 0x64364855f0d72 0x6635a86c10256 0x299226ac9850b55 0x15744e940198032) (w 0x644d986c28a23 0x151456140198d92 0x217e20382568a2b 0x14324cac415134d))) (q (q (w 0x2a6a4d9c4dd0406 0x265436649d38696 0x27e435e49958d7a 0x642c58994944f) (w 0x111c1ad8a86932b 0xdf435a89ca94ff 0x12cc25e84470bfa 0xd6c0958a7f0d8e)) (q (w 0x137451a4a7f8d8a 0x2a6e4d386cc950f 0x143c210841f0145 0x190a051c4470032) (w 0xfd454d80a304e6 0x29fc2bf85330b0e 0x28e09586c50d9a 0xe7c4e783f90f59)))))) (q (q (q (q (q (w 0x111c1ad84b30d8e 0x25d21fcc5610d86 0x111c095858704e6 0x1b3405186b907f2) (w 0x26542c586c50256 0x28c200cc6bd0032 0x6435d40a3819e 0xaac175401994ca)) (q (w 0xfe611589cc8257 0x1a8a3d6c4bd1451 0x1a8e1fd843906aa 0x264c12b80b50d0d) (w 0x20142538a4102da 0x20162ae86c3065a 0x1b0a4bac1810981 0x1b1427788bd0966))) (q (q (w 0x273e196849e932b 0xce2518c3c307f5 0x273a520c38f068a 0x1b242ae86c308fa) (w 0x11bc35e4a658d6a 0x93c23e84a694ff 0x2a2420883e50b06 0x1ae43618a07065a)) (q (w 0x1b2435a855f0aba 0x2a9629985989537 0xc5436184790921 0x104255ec38f105a) (w 0x25723eac32f0faa 0x1b0a566c3090a92 0x11f44ca84ef139e 0x1adc35a85c10d8a)))) (q (q (q (w 0xf941894acf8032 0x2b4e492839695a3 0x6435b8a9b159d 0x12cc0b74acf944e) (w 0x8d41b04ad5897e 0xfea11ac5170a3a 0xc5413986430836 0x13bc2c386c3093e)) (q (w 0x1704362847d132a 0x2a6c56786b90786 0x1af400c86b70d6a 0x161a1b0ca270d92) (w 0xeac238499584e6 0xd861b086ba959f 0x20b43ea8a590729 0x6c0ae4a59865a))) (q (q (w 0x1a8a0aec3ff07f6 0x2bc2084ad78786 0x2966503832d14b2 0x2b6618483271511) (w 0x27ba56dc0470725 0x1241b3830d0bfa 0x20b41ca8a33069e 0xcb4362836114b2)) (q (w 0x1adc35a847d139e 0x1af2519c6bb0032 0x28ce519839908d6 0x28cc56ec4151529) (w 0xd8436586bd065a 0x1ada519c0190d6e 0x1aec1e180190d46 0x1b2435c89c50aae))))) (q (q (q (q (w 0x1b2c35e8a33117e 0xefc20946a386c2 0x28ce35586c2938b 0x1b2c2ab86c50d46) (w 0x28d21b0c6c906c2 0x4e2351c2bd0572 0x5bc12c41398466 0x179c309853c8467)) (q (w 0x25061b789408a7b 0x8de11b83df0a79 0xf3c1efc0d7081d 0x166c11b859495bf) (w 0x134c238833f074a 0x143c35986bf0d8a 0xd8435e86cd0d8e 0x8de1b0858b14fe))) (q (q (w 0x1564361832d14a1 0x22fc21186431442 0x6435b84150aca 0x8de35e8a7f046e) (w 0x20b419fc3710a09 0x2412570c3ad0966 0x14944e74905875a 0x2b8e25989e7140e)) (q (w 0x103c2c1824d0a61 0x1eb2572c3cb0a86 0xe4a3d6c3130762 0x28d2573c36300f6) (w 0xeb44514ae9840e 0x2b1c28a87ad146a 0x158436184b31456 0x2a1a451c6c10d6a)))) (q (q (q (w 0x142c514854502fe 0x12cc4f385870a0a 0x1a1c57387ac950f 0x11ec3608adf15ca) (w 0x1f543658ae30d6a 0x2b1e00c86b7082a 0x2b1c1d68ae50f59 0x1b0435a8ae308f6)) (q (w 0x105436580190d6e 0x1b145438a32958f 0x105456386b91146 0x26e400c86b70d96) (w 0x8dc1b086bd14fe 0x29fe0bf850a9147 0x228e1b0858b1145 0xcb44168a230729))) (q (q (w 0x29641e589049447 0x2a1e36086b5140e 0x1b0a563c3271449 0x6435b8a8711a2) (w 0x2a1e2b289d891a3 0x95a19fc33f1451 0xd1c5144ae38196 0x2b961d88307144a)) (q (w 0x1af451388d1150d 0x8de451823706c2 0x10021b0c36f12ad 0x12cc4e748a3862a) (w 0x1b2c1968adc91a3 0x5b44f2495791a2 0x5b419884a4944f 0x1af44f886cc894b))))))) (q (q (q (q (q (q (w 0xddc4024a87846e 0x12ec4c2847d0b56 0x299455a857d0aee 0x157436586c31536) (w 0x1b2436086b50aae 0x29961f083d4900b 0x12434380231326 0xcb44168a59072a)) (q (w 0x10440578a068093 0x266c30f4a59865a 0x1b1c23984d70732 0x6435b86b9065a) (w 0x2a44f74a9b8d7a 0x1241b9830d0226 0x288e196882d1446 0x16ac1f283eb140d))) (q (q (w 0x288c1d684fd0626 0x2344547817d130a 0x2a6c23e84a7093e 0x2a1c22086c10d6a) (w 0x8dc35d84490cca 0x6435b832d0d7a 0x2ac4c948d18d72 0x1f740244a238166)) (q (w 0x1ae435e88d11446 0x2024c0190d6e 0x124430683c7003a 0x1204540818f0926) (w 0x14140d386af0952 0x136426484cf0b1a 0x1acc1c78a2506aa 0x1aec22285930d0a)))) (q (q (q (w 0x1b1423c84ef09f6 0x12438b86c28003 0x112433286b9100a 0x110454386bd0d76) (w 0x12600c86b7046e 0xf943e9824f0b05 0x129c4ab8a890822 0x1b041968a071516)) (q (w 0xefc53941a7882a 0x12a42bf85330a2e 0x10544da84910d96 0x183636184ef08f2) (w 0x124c2558a830469 0x17843098321003a 0xc5419e88510bce 0x1acc35f86c70c1a))) (q (q (w 0x110c2228a870b26 0x6435c86bd046e 0x1b0c2778479082a 0x25dc4dd84d4803b) (w 0x2a5436543218a92 0xeb41d883130642 0x110436086b50002 0x105435d84490cca)) (q (w 0x145c21b8a788003 0x181c30581730ada 0xc5424883410bce 0x11e400e84fb0002) (w 0x11f40d386c309de 0x1ae440280490d8a 0x1adc35986bf0d6a 0x2a1c2c984410032))))) (q (q (q (q (w 0x19943648443088a 0x1af411b86bb0892 0x127c1a787d28003 0x126299851a803b) (w 0x5ce25987db093d 0x15441248a370225 0xd541b989850b56 0xe3c25b830d09b2)) (q (w 0x11f435d849f144a 0x199422087db0d6a 0x8dc51081730892 0x1aec1e186b508fa) (w 0x2a1c00086c90abe 0x1f7400c86b70d7a 0x157c3628a330d7a 0x288200cc6c90002))) (q (q (w 0x8d20b9c9950966 0x5cc36186c508f2 0x106c2f386430c26 0x105420c88bf082e) (w 0xfd42af83c30032 0x1aec22284430002 0x8dc35e86b30d7e 0x63648a870b26)) (q (w 0xe3a00cc329156d 0xc34271417386e2 0x2a1c2c58000834f 0x8de26b861e8003) (w 0x2942190c3c307fd 0x1fcc2e043418856 0x135620e86ca886f 0x95228dc3451449)))) (q (q (q (w 0xc1c28d456d8432 0x87c2f685f88a37 0xb9c2bb85aa843f 0xbaa2f6c5090a0a) (w 0x169413b858109fe 0x11b22fcc59d09b6 0x17e420a85ed0882 0x173436585c70d9a)) (q (w 0x174436385d50d62 0x181e2a5858288db 0x187c1d0846d04ee 0x604100820b146a) (w 0x1ac42fc85090a0a 0x1b1c2e686cb0baa 0x11b62e386cd0ba2 0x9dc51a854b0b11))) (q (q (w 0x141428584db040e 0x12fc35182ea8b13 0x16aa305c5030afa 0x8043518a350a96) (w 0x1ecc30585071302 0x182e2fc86c10d6a 0xdd4306c1290775 0x1a8c17585790b56)) (q (w 0x17e41a68503097e 0x161c10082768e2f 0x17e430587170a0e 0x175435886b708da) (w 0x174436385cd0d96 0x11b635e85c70d9a 0x1a7a38bc4490879 0xf0c21c47db81ea)))))) (q (q (q (q (q (w 0x11b623680008fbb 0x17b2402c20115d1 0xde428245ed8bf2 0x2af452048d18626) (w 0x12cc25e831306de 0x17e436485050952 0x17b41f486c50b16 0x16bc2d686c10d6a)) (q (w 0x173436585d50d62 0x174436385c70d9a 0x1b2c2ea86b10c16 0x1b1c2e386cd0b9a) (w 0x181c51a45ed8ba2 0x12fc284820104ee 0x284213bc5890bf2 0xeb41d883130a92))) (q (q (w 0x1b1c36685ed04ee 0x17442e386b10d96 0x1b0435a85d50b9a 0x635e846d0002) (w 0x184a13bc4b3093d 0xeac550446d8bb6 0x176e1f585528b13 0x91c2c045ed8b02)) (q (w 0x182e2d984728bf3 0x95412c80d3045d 0x255e22785988c27 0x16622cbc5b30b2d) (w 0x16cc46449858b66 0x16cc2ba49958b72 0x16cc47949b58b72 0x28ce567861e9443)))) (q (q (q (w 0x1ae251bc5b308dd 0x4a45194a518836 0x1af436380010b66 0x27c635e86cd13e2) (w 0x28ce01480af0279 0x104253cc0db0239 0x111c4254a81865e 0x2a1e224884a9507)) (q (w 0x11c254ac44f1095 0xf843ec4a9b8892 0x2ade4a7832f0822 0x11ca55ec42309ad) (w 0xb7a56ec41b08be 0x77c0a24ae783c6 0x1124509414583ba 0x1be03781d683bf))) (q (q (w 0x2862574c1fd03a9 0x7c40ea4aeb83c2 0x75c47b81d895db 0x2bc60cf81d295df) (w 0xe52579c1610941 0xf845174af5810a 0x2bde1b68366945f 0x74a57cc3a11105)) (q (w 0x6c42844afb82c2 0xc862af832095fb 0x10f257fc0f50c39 0x60c01a4b0186b6) (w 0x63426540ed81da 0xcbc03883909607 0x2c160ad81c480e3 0x2572583c477099d))))) (q (q (q (q (w 0x132a4acc9591596 0x12a4249495d89a2 0x103451984109597 0x2c2e0c684ce9613) (w 0x2c360a681f1114d 0x1042587c08511cd 0xcbc4a78b1194ca 0x247c081869b1627)) (q (w 0x163c3fa80dd023a 0x247e36d88e7161e 0xe5258ac0ad0281 0x2c5e4b08af795ee) (w 0x10d458cc26d0265 0x1f0e075830d0f86 0x2c6e28381af0021 0x1dcc58ec479092d))) (q (q (w 0x1f0c18983eb0a62 0x1dac2db85bb0712 0xc9c18a815b0e2a 0x1fd4473832d1236) (w 0x440f7809a963f 0x10d413682670266 0xe4c1b3830d06e6 0x103c0758021163e)) (q (w 0x2c4059815f04ae 0xc9c09e847b01ee 0x1dac58b832f065a 0x4743fa88e70e2a) (w 0x4ca23dc76f161e 0x2c861398b1f85d2 0x2c8412b88ab0b01 0x1dc4260895f0f7a)))) (q (q (q (w 0x2e413280ee9643 0x4cc00684270173 0x2c8429f81fb03e2 0xcb404c891b0062) (w 0x25840ea8911062a 0x265c026804b101a 0x11ec001800b01f2 0x9ec473876b02b6)) (q (w 0x2c3c08e87f5123e 0x7640258aee88f7 0x247c13d847b1643 0x104223dcb0f023a) (w 0x258448fc3951562 0x1fd2558c32f129e 0xcda23dc47b01ba 0x104c2078b0f868a))) (q (q (w 0x2c9607584349647 0x2bba593c1eb1431 0x5a412c4b2982ce 0x4fc09e81d89657) (w 0xbdc17c8960965b 0x21406d8ab0965f 0x10d404d8b189563 0xc341b980eb130e)) (q (w 0xe241b388f704ae 0x99c3b248f7864e 0x7bc3b0801114ae 0x24cc099865103fa) (w 0x75412b87c701d6 0x103c20a88f71222 0x2c4059891b0826 0x13434b8a2301ee))))))))) (q (q (q (q (q (q (q (q (w 0x47442e85b70b62 0x117c3a28ab1010a 0x239c23d845d0eb6 0x1f1c07581329633) (w 0x1f1e0ea82570132 0x4cc52b83b50ec1 0x250c2db85b11266 0x3dc58c89611002)) (q (w 0x474059840f082a 0x117c3a288e7010a 0x2cc623d845d0ca2 0x4a41318b1b0779) (w 0x2ad43b284c31662 0x57c0e480eb0f86 0xc9c597825b04ae 0x2c4059840f0f8e))) (q (q (w 0xcb434b811d01ee 0x2ac458c894312c2 0x11743ad845f0e8a 0x1f0e473808508f6) (w 0x10d23e3c0eb163d 0x7ec46384c10b02 0x2c6e04c87c70266 0x1d943b084ab12bd)) (q (w 0x2c6c215842d075a 0x2cbc3e382571156 0xc9c400831510ba 0xcb448880f90016) (w 0x117c3a28ab112c2 0x56c23d845d0eb6 0x12c0ea809903b2 0x2c644a1811d0f86)))) (q (q (q (w 0x4ca400c8e7010a 0x231c077895f83f6 0x14b411783d5047a 0x3e4005885d0496) (w 0x75404c803103b2 0x2c644b083271286 0x12c488875b1562 0x239c042811d0f86)) (q (w 0x11743a28801081e 0x24ca400c47b08be 0x95c12e82e905c2 0x12c0ea81db1002) (w 0x16fc2d8811d0f86 0x15fa3e1c8e7010a 0x3743e148018a06 0x11ec22e845f0e8a))) (q (q (w 0x11ee496876e88bf 0x12523e1c18d0edd 0xf842084ab1862a 0x18ba58cc32f129e) (w 0x78c0f08771076a 0x2c7e1aa84ce9637 0x96c12c8263045d 0x2cce19684a69663)) (q (w 0x53c0bc822f04ad 0xcb459acaa902de 0x2154081804d072e 0x2cde287845f022a) (w 0x20e259ccb110825 0x3c43af861d0b16 0x19cc22f845d0d76 0x40c22e86d901f2))))) (q (q (q (q (w 0x215422e8b370ec6 0x117c08a8b34966f 0x162c57f88389677 0x1b6c49c876f1676) (w 0x2cdc35e87590cea 0x215407c804d0206 0x2c44b2485588be 0x45422f88551446)) (q (w 0x219441b8ab690ab 0x208a42ac11510aa 0x23d42c14b3783c6 0x2cf645987869677) (w 0x18b259fc3750779 0x1aea5a0c62f08ba 0x1de25a1c6bd08ba 0x2d162428487139e))) (q (q (w 0x264a5a1c45f1685 0x247e1968939123e 0x2d1e3b8845d0ec1 0x2d263b9845d0ec5) (w 0x124a5a5c2010255 0x48c4994b4d88f2 0x215642a85ea969f 0x2d461a783470821)) (q (w 0x9fa01ac0950069 0x21544734095831a 0x103c0138b0e90ab 0x945544b538826) (w 0x25343ef4b55966a 0x16c62df85b11266 0x2d5e0128027094d 0x16c25acc1e30385)))) (q (q (q (w 0x16c642a8b430232 0x21525adc0b5081d 0x2d3c22c48319062 0x2d3e5a1859311da) (w 0x9b45aec435081d 0x117c4b28259016a 0x215447380810232 0x103a5afc1271062)) (q (w 0x2d7c05a813301d6 0x46422f896504b2 0x2154473808100ea 0xfa42074b619062) (w 0x6445b04b63879a 0x20c45b1883710ca 0x2b1a5b0c8550232 0x20e2563c307101a))) (q (q (w 0x2d040318b4f16c2 0x4644738ac700ea 0x24845a1818d10aa 0x2d3e11689649073) (w 0x239c040811908be 0x25742d54b6190aa 0x3ac2dd813305ca 0x5fc0c2850a92bb)) (q (w 0x48c2d88279168e 0x219455a890d12ba 0x2d84490883700ea 0x103c0758225071a) (w 0x239c0408965016a 0x46412c883108be 0x16c00845b190aa 0x2d7c21a813304e2)))))) (q (q (q (q (q (w 0x103c07585b1061a 0x96411280a7016a 0x1d408b845f12ca 0x2b1c41b88310102) (w 0x16c642a811911ce 0x16c420980b512c9 0x117c41c8b610b22 0x215447380810232)) (q (w 0x2d0c0c6827b1062 0x92406045b19242 0x8b429880b707d6 0x23b44998123024e) (w 0x11e45a483cf081e 0x45c031818d0b62 0x2d0c30a88310232 0x215447380751682))) (q (q (w 0x1422060c9211236 0x7945a383ad02e6 0x25920b9cb4303b6 0x30448e82498452) (w 0x239c040811908be 0xc4a060c83110aa 0x7940b98b471172 0x2d0c41b886503b6)) (q (w 0xf8447380751682 0x215408c84110826 0x129c294847c82e7 0x2194060832d1326) (w 0x30642a88e70232 0x714473832d02e5 0x56c03185bb0b7e 0x5ce42a8b430182)))) (q (q (q (w 0x16ec24b84791241 0x2d2448d815b0b6e 0x2d42098315045a 0x4f422f817312ca) (w 0x2194040807b0182 0x30642a88e70232 0x5ce06c80d3103d 0x56c0e0445f823a)) (q (w 0x9fc0ad856c8b63 0x36458a456d8382 0xe522dbc25904aa 0x16ee1d88a29068e) (w 0x23f2418c4b30941 0x53c41bc14d02ee 0x95c12a80d902de 0x21561d8887c9073))) (q (q (w 0x1fd246dc53511b5 0x20446640c18182 0x239e1b783668feb 0x32476c34710f9) (w 0xd1443e48fd8372 0x764146825a9237 0x248623c8518923b 0xe12499c4bd0a09)) (q (w 0x1744228495d8636 0x1d84346877088a3 0x2d0e22886fe9683 0x10ea5a3c68d0de5) (w 0x16fc38b4b49888e 0x18e40fc87008e2f 0x3400385f496bf 0x7b40034b618f06))))) (q (q (q (q (w 0x7b44374b6383e6 0x6ac0cf4b6583e6 0x34003868896cf 0x1c34b4b698dba) (w 0x4f40e94b6b801a 0x5640068007027e 0x16fc2d9847096db 0x74c0228a5496df)) (q (w 0xf0c5094a5583aa 0x2dce0088b6896e3 0x2db25bac35b0e2d 0xe8c54f4b6d8022) (w 0x25b6151896c96ef 0x1a2a5bcc5b311e1 0x6640038b7b8022 0x24f25bec6f90326))) (q (q (w 0x2dea49ec5b90b66 0x2dee37c8007001a 0x2dda5bfc1f114a9 0x1a2a5bbc5bf0b7a) (w 0x113c5104b8180fe 0x142c1bb88e09443 0x14ec2f94b838a0e 0x15c41ac835f0632)) (q (w 0x12ac4c1838500ca 0x16fc2de85b90b66 0x40408e43198742 0x1bca1afc0c706b3) (w 0xa4c0ec453b86b6 0x1c0429a89208ae3 0x16e410c822d0be7 0x49c13987030df6)))) (q (q (q (w 0x2e161508a209307 0x260e065898304b5 0x2e025c3c0b104b5 0x32c12d4b8180f2) (w 0x2e2e03f813e9713 0x7c40e981d7032a 0x2e3e5c0811c971b 0xb4c36788e90be5)) (q (w 0x32c2dc8b8f0d62 0xefc5a486f28be7 0x105420c86f10076 0x16cc2b980f10b7e) (w 0x188a2f9c5f30b72 0x47c09286690b12 0xb4c3588b8d0dfe 0x14d438088e90d9e))) (q (q (w 0x1bb42df85b30be6 0x3ac01d45f38196 0x8642f986f49693 0x2dec38189831712) (w 0x974132827304de 0x291a2f9c1270df6 0x1bcc08f86690896 0x14c42c783bf0d9e)) (q (w 0x1c0429985bf0496 0x1b3a4c1c1270a6a 0x18544c14a478b1e 0xc6c24b49838be6) (w 0x145a5c4c5bd0b72 0x2c3c01d4b8f8b72 0x2e3c1df8413127e 0x1bec23c8b890de2))))))) (q (q (q (q (q (q (w 0x2dd2587c37d02b6 0x47c33486f501ea 0x1c042c786cf1713 0x260c2f980cb161e) (w 0x1f9c3784b0f824e 0x3ac37a803b0fcf 0x49c12e85b90b66 0x94042816e971f)) (q (w 0x2e444f4811c9723 0x2e3c33483bf0896 0x16fc58786ef023e 0x260c2f981790196) (w 0x106437845f3824e 0x49c2f986f29307 0x17cc13987028be7 0x40c34545f3824e))) (q (q (w 0xb4c3674b0f8202 0x5a40b686b1161e 0x2e4e1d08470971f 0x16fc2de83a1153d) (w 0x215c52c87e6972b 0x1bcc29a8b950dde 0x1bd4367858f0e02 0x49407582d30c46)) (q (w 0x1c0c08e86b100c6 0x2e3c13980cb02d2 0x49c12e85b90b66 0x8a436747e78be6) (w 0x215c358825b05a6 0x1b3a5cbc6ef010a 0x2c3c57787eb8fd6 0x4744dc87f5132e)))) (q (q (q (w 0x16fc2d986ef172e 0x8b423e4b97889e 0x1ac45c084a704b6 0x2e5a5ccc6ed05a6) (w 0x188c37a844f1726 0x47c09280e50cd2 0x17cc09385bf0b66 0x2a4419a45f38fce)) (q (w 0x1bec18d86f08fcf 0x49c2f986fc972f 0x5fc0bc81d28be7 0x2d365a687009737) (w 0x2e7637d87e71731 0x16f45cfc35b070d 0xe843fe4ba18b7e 0x16fc2de83869747))) (q (q (w 0x1bc4347803a974b 0x19a437a844916e2 0x47408f80eb01e2 0xc6c5d0468f824e) (w 0x2145c486ee9743 0x1ac406586fd0d1e 0x1c04379812705a6 0x1c142c6858b0d9e)) (q (w 0xf4a2f9c1270be6 0x1634367468f87c6 0x1bc435386f29713 0xe843fe86d6974f) (w 0x188436d803b0daa 0x47409280eb010a 0x9cc37385bf0b66 0x1ff62f987fb059e))))) (q (q (q (q (w 0x2ea612d8229016a 0x223c364853512ad 0x16cc2c6858f0d9a 0xb4433286cb0ff6) (w 0x17cc16886bd023e 0x111c3394bab84e6 0x261629a8985089e 0x1d9c3a18b950f35)) (q (w 0x1e7418c873e975b 0x1e04352878f0f2e 0x1d9218cc9850e4a 0x1e643a0879f16ee) (w 0x24f218ccbad0632 0x18dc319893d8a6a 0x261631e86390c76 0x20d43ac8b770ee1))) (q (q (w 0x2c344c283190ede 0xa5c1668155036e 0x18c0e78085052a 0x163c08e811f024a) (w 0xc6604e82d10b1a 0x26162df85b31541 0x2c325bbc3cf0c4d 0x11e43704baf89b6)) (q (w 0x2ebc37184ab0926 0x26143748b770dca 0x1b742de85b90742 0x261616786df0dce) (w 0x1b6a3fbc7f70239 0x1ff408f8667130a 0x1b5408e80730c42 0xc6436e80110fee)))) (q (q (q (w 0x56c1258bab02d2 0xb3c093825d1752 0x9bc13982650be6 0x1fde03f811c8633) (w 0x224c40f8ba30d35 0x24943488605002a 0x47403f807900e6 0x17cc16885bf0b66)) (q (w 0x180a3fec31904e6 0x16f455785bf0b66 0x1adc35e83a10b7e 0x180e092861f124a) (w 0x180a4c2c4490d75 0xb4418c827301d6 0x182a18cc7fd0be6 0x11245c946038b7e))) (q (q (w 0x39418c811c8c17 0xe841d5873c81cb 0x111c22486828633 0x2dde0b381d88ffb) (w 0x1b543338b750db1 0x3c40818ba38dc2 0x3c40808ba29753 0x1a245ba885c9747)) (q (w 0x2e8c30786910bf6 0x1a6a5d1c0f11752 0x2ea636d81030202 0x199c36c83ab1535) (w 0x40407b86e30c42 0x2eae16785bf0b66 0x3e43338a9b0db1 0x1b8c31086890756)))))) (q (q (q (q (q (w 0x2eac16785bf0b66 0x2cb45978ba29763 0x2eac5d8810301f6 0x7540f881ef1752) (w 0x3942f982cf16ee 0x27625d5c0e5022e 0x16fc2d983bf1692 0x1af435d844904e6)) (q (w 0x3943fd80fb0cca 0x112450985f305a2 0x3ec33289d98d7a 0xb445d587fb0d76) (w 0x2eae07280f10be6 0x2da40818b771125 0x9bc1328b490166 0x1b740084bb38196))) (q (q (w 0x1fc4494bb58202 0x2da408180cb1766 0x2ece132826f176a 0x1e0c5dbc44916e1) (w 0x23a433b876b0eb6 0x28d40658167000e 0x1a5442d8bb985a2 0x2da408180fb1766)) (q (w 0x2eac0ac8a35176a 0x3c42f982d1059e 0x32c137826501ca 0x2da407d8bb890b7) (w 0x5645da8695027e 0x2eae02580f1059e 0x199435d80f113b1 0x2eac0c982d101f6)))) (q (q (q (w 0x394132826f10b6 0x1fc0eb49d98be6 0x6a44ec87fb02ce 0x394132826f1756) (w 0x26824ecc85b0be6 0x16fc2d98ba90832 0x199c13986d70dce 0x276434486d901ee)) (q (w 0xb3c072885b0096 0x73c12d4bb38be6 0x4040c986869773 0xb445d589d91766) (w 0x12c13782650be6 0x2c22137c0e510b6 0x4fc12d802d01d6 0x21940258101051a))) (q (q (w 0x1450045f38196 0x224c0598b4893b3 0x12c13785f313b2 0x39607280cb10b6) (w 0x10d447b88c71285 0x7240bc826d114e 0x37412d8169066e 0x4cc0d78155068a)) (q (w 0x9e41d78ab484df 0x6b413781290136 0x5e4432815302aa 0x5a419b81c9130e) (w 0x67c1a280dd04b6 0x104c20780f70342 0x224c05881170166 0x1f1a137c0dd01ca))))) (q (q (q (q (w 0x295c37183af83fa 0x1b7c5da82670dce 0x16e42d982cf0c8a 0x10540bc80f701ca) (w 0x103c058825b02d2 0x103a2f9c0dd0166 0x204c37f43af875e 0x2dec1338703075e)) (q (w 0x16e42d985f30df6 0x10540bc80f704ba 0x96c0b480b3081e 0xebe06e82e90162) (w 0xba41d781ef0265 0x224c07b80e503aa 0x2ea2137c0dd04de 0x1b121d7c6bd05a6))) (q (q (w 0x199435b85f396ea 0x16fc26b47c78d76 0xb4c31086e310b7 0x142c1d788f78f8e) (w 0x4a421a830d0776 0x288c24d826d05d2 0x9bc3fd8965171e 0x96c07b80f101ca)) (q (w 0x103c1a284150162 0x37444980b30826 0x2d4c0b4808684df 0x28064c98b9093b3) (w 0x2592137c11704dd 0x288e06e87fb171e 0x19a437981df0de9 0xefc13780f901e2)))) (q (q (q (w 0x92c51181691646 0x77c3334a5781ba 0xefc07c80f11752 0x92c51181691646) (w 0x295c16786d901ba 0x2640994a5784de 0x288c52b899714aa 0x12c005886501ca)) (q (w 0x92c06e826f01f2 0x2dfc19689649447 0xc34463800d0776 0x295e025800b0622) (w 0x19ba5a4c3e10869 0x1d825bac67d08a2 0x2dd40ef873308a2 0x77c36c4bab8b7e))) (q (q (w 0x24e43e382d30cce 0x3740788965075e 0x2ed62df843a9767 0x2eee34084230c7d) (w 0x2ef63b284230ca1 0x12c1df81d51765 0xba412580f9009a 0x2ece13780451446)) (q (w 0x3740b489431645 0x24e428588f6977f 0x295c5df8965075e 0x10541a28617086a) (w 0x4a45d9840f0826 0x288c136826305d2 0x219407281790496 0x11407c804d01e2)))))))) (q (q (q (q (q (q (q (w 0x1f1a47bc0dd04de 0xebc0788ba305a6 0x1fae3fd87ea8f8f 0x1f1e13780f90f8d) (w 0x1b6437384231341 0x16fc2d986450cce 0x2a8252bc0e51447 0x136c4cb86cd0732)) (q (w 0x112421189170d8e 0x1994321861f0372 0xb4c51a86cb0d76 0xb941d787c714ae) (w 0x9b413482e90252 0x3942df85b30fd6 0x9bc01f80f90096 0x37447b825b0472))) (q (q (w 0x11402588f703b2 0x2e54370426f84de 0x188436a80630db6 0x17ac04286d900e6) (w 0x2d4426143af84de 0x23de1d183848f8f 0x26a62df85b31351 0x16fc2de83a1155d)) (q (w 0x203c3b84a5781ba 0x1bd4136850b0eea 0x16f42dc8a570eda 0x96c0ad8411062a) (w 0x295e06e840f016a 0x142c3a086a10e79 0x193439c883504da 0x39412e8a570dde)))) (q (q (q (w 0x3d40ef4a578bd6 0x18b4091861b03bf 0x2d4452b86230c5e 0x5a40e683371532) (w 0x2b7c1df80b504b6 0x1cc0dd840f0822 0x17ac03c8893010a 0x18b252bc2cf01ba)) (q (w 0x164254cc3bf03be 0xfac1f48bb38b56 0x74c21a822d035e 0x104c4ec834504b6) (w 0xb9430d80111532 0x9b4131826905d2 0x188c31786310246 0x224c042807301ca))) (q (q (w 0xb3c06e85eb00f2 0x2a6613783af14ae 0x74c1f481af1765 0xb9448684350022) (w 0x1cdc136826905d2 0x104c1a289a90dde 0x96c11c822d016a 0x2ece20a80e502d2)) (q (w 0x1d843ae86a10ca1 0x2eac5ba80f50eca 0x9742df81230a16 0x22e437f4b7581ca) (w 0x191c37d87030d42 0x10d43e387c516ea 0x105416780e504ba 0x96c0bc83cd077e))))) (q (q (q (q (w 0x3742f58b53016a 0x2dec4c78b4296eb 0x99c2be86f90dde 0x5e40e68b7504da) (w 0x2d4c1e680b504b6 0x37443285bf1766 0x105416785eb010a 0x142c46587709687)) (q (w 0x2d4c3e383cd0f8a 0x39412e85b90b66 0x9a41368775082a 0xc341dd85089197) (w 0x128421a84c516eb 0x6bc209847d068a 0x96c0e9822d016a 0xba400888cb02d2))) (q (q (w 0x1bd4136826304d2 0x295c54c8b430ed6 0x214039886501ca 0x9bc2f580791126) (w 0xebe1d782cf01ba 0x1aec33281df0d79 0x108c4d448cb85a6 0x188437386db14af)) (q (w 0x232c54cc6450daa 0xefc05a814100f6 0x1af452b88589687 0xb4c36586430c3e) (w 0x259419680871532 0x219420784111686 0xefc4654b4381ba 0x1ada5d9c9931197)))) (q (q (q (w 0xb4c35e861f1352 0x2f0e35086c69783 0x2d4209838d0a16 0x2ecc4b287c70d86) (w 0x190c35e8bc1124a 0x39412e82d30d96 0x2ece134826d01ba 0x142c05a838d0825)) (q (w 0x2f0606e807b1126 0x1b543708b950db1 0x1b7c35086e31782 0x18c06e89650f8e) (w 0x2a625e0c6e70c42 0x135c3714a999326 0x2a641f084351172 0x191431086db1782))) (q (q (w 0x4a45a184151766 0x48c136826905d2 0x9bc2f583af0fd6 0x374072825d0b7e) (w 0x96c29784a684df 0x2aac0b687ff0666 0x96a1d7c00501ba 0x1fac13c81670472)) (q (w 0xf844c7452f81ca 0x2194016893f1612 0x1b523ffc6dd0006 0x2cc4296894f1352) (w 0x1a8437187ff04b6 0x2da436d86210846 0x14bc13182e90252 0x1406e825d0f8e)))))) (q (q (q (q (q (w 0x1b7c37380e50c8a 0x7421d7c26f075e 0x5e43f5807f033e 0xc0a6826902fe) (w 0x2a66082811c8fff 0x2cc6002800300fe 0x232c4a78af90d6d 0x1b2c321861f0846)) (q (w 0x4a41698b310d7a 0x3942d983af0246 0x9bc06e87ff0a5e 0x1b0c5e186bc875f) (w 0x1b8a3ffc6cb0c86 0x1b7c36d88cb8d42 0x3b257cc6450dce 0x3b6208802f0852))) (q (q (w 0x2cc65b482cf16f5 0x59c03f800315dd 0x9bc1d7826d0fd6 0x48c025810484df) (w 0x1b6c2248666875f 0x103c20a89a89687 0x2f06224843a9767 0x105426b4bc381ea)) (q (w 0x2f1e1e78b22978b 0x1fc03980790029 0x24fc0168b109793 0x24760b3891c9797) (w 0x37408e81031126 0x425e6c26f1792 0xb9412081330566 0x96c0bc81cf052a)))) (q (q (q (w 0x24c42074bcf8452 0x16fc2d989a09263 0x1cc3188bce97a3 0x2f3408080d5023a) (w 0x1fda318c26f01ca 0xe845b747f781b6 0x2f3652b876496df 0x354072828f1261)) (q (w 0x9bc0cc87f7027e 0x193446d874097a7 0x9742dc85b3172a 0x2eb43bb48db81ca) (w 0x3545dc811c975b 0x1fdc09f8bd3016a 0x1c525e9c26f0332 0x19b42df85b30c16))) (q (q (w 0x182e3888b2f0e12 0x2f4a336c0dd1125 0x224a305c6310c16 0xefc50d4bd38202) (w 0x2f5e0b3825a97ab 0x182e13782930c15 0x73c4328ac1027d 0x3ec3fb85eb0232)) (q (w 0x2f6613781990c16 0x40c5edc0790bd5 0x224c03f8b7697bb 0x9bc5ec8bdd01ba) (w 0x20d44d0866e97bf 0x2140dd85bf0b66 0x103c20a8123023a 0xb9414a80d5016a))))) (q (q (q (q (w 0x2f7c1378bd90202 0x2ecc5cf876e97c3 0x18c2df85bd17c2 0x104c18a8631023a) (w 0x3540808295016a 0x2f7c1378bd905ca 0x20bc5d9875897c3 0xb9414a80b517c2)) (q (w 0x4745ec86310376 0x2f7c06a826f0202 0x144ec8ac0905f 0x2145ee86310112) (w 0x3541378101023a 0x26a43b54bdd97be 0x121c39b857f082a 0x154c5cd8279179e))) (q (q (w 0xf3c14a858d0482 0x20bc5ee80b5079a 0x40406a811d010a 0x18c40448bd917be) (w 0x273a318c26f01ca 0xc4a417ca590afa 0x6dc1bd8931079a 0x24c166845902aa)) (q (w 0x21c1b48121011a 0x47414a898b105e 0x14005810102de 0x21942c7847d0b1a) (w 0x28d2046c17904f2 0x4ca166cb7b05a2 0x474012813d00d2 0xa2e432828b0566)))) (q (q (q (w 0x40c5e5cbcb1125 0xb341458295179f 0x5e406e80e5011a 0x9bc2c786310496) (w 0x40c0808bca811b 0x163c0468241052a 0x23612580dd04de 0x374034806d1125)) (q (w 0x96c144826e8517 0x26843344bcb81ba 0x1af25ecc6f30dea 0x16cc35d86651342) (w 0xb445ec4bdd8b7e 0x16cc207841517ba 0x2f043344bd98b7e 0x2f762df86f30dea))) (q (q (w 0x1aec3328bc10d79 0x2f641df8bdd05a2 0x16fc2f580f101f6 0x2f0631880dd04de) (w 0xf45ecc1130265 0x104401388930206 0x3741f083e707c6 0x9e25eec3d50516)) (q (w 0x11f425081850afa 0x9c449807b16a6 0x2f045ee840f0826 0x96c56082391796) (w 0x2194137808d11d2 0x224a046c0dd01ca 0x96a5e0c047004e 0x40c1468893127e))))))) (q (q (q (q (q (q (w 0x3742098bc10bd6 0x280409089d89797 0x2b04498811d02f2 0x1400581010452) (w 0xdea500c0dd1796 0xda4090809308b2 0xc4c0d6882f010e 0x5540d782791316)) (q (w 0x163423e819d02a6 0xf3c50b811d02f2 0x4041148ac1079a 0x37443280050016) (w 0x9bc318808d1402 0x23a41ea436981ca 0x224c208802507c2 0x37408e80471782))) (q (q (w 0x394137808d1402 0x9bc046829306d2 0xa4e2c783d4811b 0x1af21b4c0270239) (w 0x1aec35b86650be6 0x262e58a8a0c8be7 0x24c21b4c0db06d1 0x9b4046493181aa)) (q (w 0xc341ea8b5c9403 0x236c39f4a17860e 0x2eb45d987330e76 0x2d742ba863a96bb) (w 0x105412e85b90b66 0x15d43ba4b5d881e 0x105425084a916ba 0x16e42d9840f16a6)))) (q (q (q (w 0x219423e806304ba 0x1cd45cf875896bb 0x2e7e2df85bd0ede 0x18d432c8a570f31) (w 0x1d0a52bcba506b6 0x18a439d873f11b6 0x18b246dc0e514ae 0x295e3998651179a)) (q (w 0x104418a8b9f11b6 0x16345ae83d507c2 0xa54031807b0496 0x40c0cb85eb0b1e) (w 0x9bc07280dd1126 0x23417281291402 0x10d4149840e91b7 0x224c006830b0622))) (q (q (w 0x236c06e826904c6 0x234500826f01ca 0x236e22789a48527 0x29641e68ac70869) (w 0x40411489651262 0x35408e808701aa 0x394149800b0202 0x48c500863104de)) (q (w 0x1d9a149c08d0252 0x1ff63fe8673089e 0x3c43fe8a1314ad 0xf541f0841106d2) (w 0x163c002812901ca 0xa4c500812301b6 0x24c61df826f011a 0x11ba491c9230e7d))))) (q (q (q (q (w 0x270420a8a578ffa 0x48c2df85b31262 0x18e2498c08d0526 0x15ca5aec63d0a6a) (w 0x26525cfc5b90b66 0x2c4c49849958846 0x36c002826f0b1e 0x10542b949318526)) (q (w 0x10444f48368974b 0x16fc1df83d507c2 0x27025d6c0db000a 0x1d644628bad174a) (w 0x1ddc2c787730a6a 0x16e42d989310eea 0x48c500826f04ba 0x115a046c293011a))) (q (q (w 0x1634046429387d2 0x163c59c408d84de 0x24c62df8a3688af 0x27da4e0c1f302b1) (w 0x16fc5d349f78756 0x23163fe88c49403 0x75a51bc4d30b2d 0x11f42504b3982d6)) (q (w 0xa40eb4ba58b1e 0xd3c4f54ba78046 0x27b25d6c5810b06 0x2eb42a983eb0612) (w 0x2ece18683ba93db 0x2e6c0eb8047033d 0x2f060bf8179029a 0x141a5e5c2af05d5)))) (q (q (q (w 0x119454f4bcd8966 0x2f762ea85c0953f 0xb72425c0c11095 0xf0c28e4bdf8baa) (w 0x16ac120858097c3 0xee41894be38a96 0x1f40418b1497cb 0x2f9e0eb825504b2)) (q (w 0xf545448005066d 0x2a0e0608a829513 0x15f40c2834f0989 0x2fae25d84a097d3) (w 0xb1e16381530591 0x2892164c26d0255 0xdbe19c887d06de 0x21dc3bb85cd0f4d))) (q (q (w 0x25bc41386f497db 0x64416185aa904f 0x2fc6136825497df 0x50409e858d1662) (w 0x22fc35e4bf382b2 0x1b9c20e8644917f 0x190420e860497eb 0x2fe6136858697ef)) (q (w 0x194a5fdc13d0b6d 0x1dd25fec419083a 0x2ff65fe865f0836 0x2ffe3a384230c9d) (w 0x8ba500ca010df9 0x8fc2938c01816a 0x125618d84949807 0xd34260850303a9)))))) (q (q (q (q (w 0x301e4b086ee980b 0x16e42c58b4d0df9 0x1bd25a6c2cf0b7a 0x191c3788c098836) (w 0x108c37a4c0b859e 0x95c60185830e06 0x302c06e826f081e 0xb3c13d84150c8e)) (q (w 0x2cc1d78a5484df 0x2ffc3aa43af85f6 0x30361368c0b97fa 0x12c08280b104ae) (w 0x45c08a81d5081e 0xebe1d784150246 0x16fc3408bc30ee9 0x231c4a18336981f))) (q (q (w 0x104429683d50612 0x2ff46078bff081e 0x414455804d1422 0x95c0b481670162) (w 0x1054091811504b2 0x9ec1d782e903f6 0x302a5ffc08904de 0x103c05888ab1422)) (q (w 0x304620a811504ae 0xebc1748bff077e 0x18ea5ffc26f04f6 0x95c60184231422) (w 0x186408a8c110c5e 0xebc1748bff03f2 0xebe137827b082a 0x1dbc3b88b790eed)))) (q (w 0x2ffe1ad879a96f3 0x95a608c23f04a9 0x2844609c40f1806 0x106c3b2874504da) (w 0x194408a87590846 0x9bc13d8415075e 0x75f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,95663820357678),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,1121523315976560841),(14,74962256293719262833090758),(16,109412682498185),(26,941362284558745737),(29,118761685926041),(36,1103446787610001458),(45,9334975834338937225364),(50,3800452661534907310087),(55,792729752825897095),(56,7933036814230610911367),(70,14429921343),(74,3947882487940049682479),(81,127005942292615),(92,7969952806079227412616),(96,95),(114,12416393279),(118,5050852365374812762992500056113287),(149,869297544769175725),(154,1324114368224616454),(155,10994736874783114616842),(156,34458075464564892649193490),(157,531485236149411875),(158,873790146729820294),(159,873792345753075846),(160,873796743799586950),(161,124804368777350),(162,122105197422654854925770786),(163,873791246241448070),(164,873793445264703622),(165,873797843311214726),(172,107214464712872),(174,6612357715470792692375182931247176),(183,1035923583082487942),(185,117657878741078),(200,9335079443521531822237),(205,102266259734699),(206,95669055742090),(207,102266125508746),(208,102266259726474),(211,131957301878956),(239,436899197137412125),(265,1080969475564880016),(266,6973661989615506342030),(271,2028448957264014187374941410058258),(272,4464634545523806371905),(279,1089973376486105234),(281,8486331031906617049222),(282,921064870356481043704182374482),(283,52593586324489687966351406),(292,8486344542704291176582),(311,864774697312051259),(315,1121528813870399686),(318,2393609092689340831520927024373787),(325,118207299068047),(329,121510599164060),(355,1135012671898730652),(356,1121502422638133421),(358,7084360467906450227263),(362,1751935443647545390),(383,14794739153262386675778),(396,1080977166776803345),(400,4243174525351855054870),(401,563003285842771994),(402,12175328513094859710474),(410,963883583378350214),(411,1035941177416278150),(412,69521130771167260737863874),(415,1135039612819472587),(416,8412683683694915371161),(427,2028466290842674116885172300431366),(428,102814404731022),(430,562985691710423069),(431,102814606057614),(432,8412710709141305884866),(434,13826097355),(435,13691871370),(436,118210855911559),(439,569519219118951960798557651078),(447,3948026620171965292614),(471,6457058567309442408507),(473,8412670175645416308881),(482,2028466291749516060052333485178886),(484,132506990485703),(488,133055269994707),(489,117661972979858),(490,133055135768722),(491,133055269986450),(494,123314123368387317909225538),(495,118761685926035),(508,8966153550553823953064),(533,8412692696941886718105),(536,9187505488733100589209),(539,74961887282221611609735230),(552,508960090515767375),(555,968382784086392978),(556,16913244316),(557,932353984919879819),(559,963854992183214166),(566,13761568335255637671942),(573,33249002093520070249930790),(574,16242204866),(576,13429788193594314162220),(586,35667370430758768689668134),(594,127558852665479),(600,4612217503662865915966),(608,1080992019110232232),(609,1117020816129196200),(610,1117024664621220008),(611,21270183525948022788615549289702842450),(618,9150368735829206351897),(619,508960090515767313),(624,138554573168844),(625,131957301805228),(626,9298244508218461757648),(648,34760417766588171598618703),(650,136905506881717),(653,119310971953353),(663,614076294787912172270412423231),(669,864749957629435968),(670,2434178864865468816033824912195636),(671,72846267160992591470190726),(680,1117027414004367540),(681,1135041812513849524),(682,1135043461982617785),(689,14757935756351518851158),(694,455595182204725857021623394346),(696,842269348727054478),(708,38690238422646651493785617),(715,563013732343996476),(728,6161707950666083065898),(731,106664977285258),(733,9298244494472955633806),(747,14351864145614343323654),(748,8486466158039661658246),(749,1135041812513890484),(750,14315123789751604543522),(751,15089887040847405711394),(752,3187015),(753,3186983),(754,1139547611231617208),(755,14942313105852063088706),(756,3350827),(757,14429667470),(758,76171514204269013099806900),(759,80273610948675),(760,1035908187906162790),(761,7600842270469632933914),(762,1089951383434608754),(763,1080944184179867760),(764,1121523863249158325),(765,702641815480746012),(766,950311204596441162),(768,2312442308819152052944432278290450),(769,53332220182591),(770,1116972981198831736),(771,1139547609419415733),(773,7932933213844915060799),(774,941365585509941441),(775,80273610948714),(777,1089973376754548902),(778,1884387),(779,136355079839911),(782,4612167936026263920666),(787,117655865139280),(792,118209916559423),(800,684627416971264024),(817,7896143326083057836171),(822,118207299010694),(835,783706608773414958),(836,837749804301860922),(837,864771402066083904),(838,68725987041368),(839,121510397894802),(840,927821796849270862),(842,963869287847886934),(843,80273610948698),(845,80273610948704),(846,64080595611984007657504902),(847,517964540790104090),(848,4464621029226963206169),(849,9334921799940642766894),(851,32342566127358913182040143),(853,4722897966456460001342),(854,1135006073687965820),(907,3579078218551902052378),(980,783705507583754289),(981,864786795631353905),(982,623997044324460250020454170818),(983,508960089509019718),(984,126457662546031),(985,1026942225639678146),(986,113813011112078),(987,4464607518978239905862),(988,131956831797359),(989,4722659250934043238417),(990,1117019159009239136),(991,1117019161626460249),(992,1117024659184681049),(993,52780517941291),(994,1117012018828288152),(995,9150634525731381903510),(996,4722911454162846089241),(997,8855473062466563088465),(998,8486304010308785717382),(999,4722897969754994884670),(1000,55617155274648418786271330),(1001,74962256293719262832951494),(1002,972895730972352647),(1003,1026940026280878283),(1004,68916778559838786648817806),(1005,4243165518152532975645),(1006,4243174525901812195402),(1007,4722875425365827190831),(1008,1080949679992873053),(1009,8855139778499468304443),(1010,114363101986887),(1011,69823804974949734867583110),(1012,4722875442960160981009),(1013,105565599940671),(1014,126458199482487),(1015,131956831281259),(1016,9187316319954550644782),(1017,136354878636151),(1018,127007553347719),(1019,118209245298823),(1020,33249407921889691860066318),(1021,102266258858047),(1022,138548934877277),(1023,74962256289185971424395310),(1024,9187577559522083479729),(1025,1035923583082487945),(1026,8892199937224012578862),(1027,34156212980577554080808998),(1028,132506722082992),(1029,109962371203209),(1030,118211527385238),(1031,36574359983911165934223398),(1032,4464621031426389229606),(1033,38690090871220856651710520),(1034,4353868498943659786262),(1035,576529476142719032),(1036,127558852821167),(1037,68311392898444387619962926),(1038,1121523864993988761),(1039,963850593868234838),(1040,9297816617319285096494),(1041,576496490458341424),(1042,105565599572026),(1043,16913006721),(1044,12885958746),(1045,1134987379708313724),(1046,1040449725382910154),(1047,75264155684704447117074579),(1048,1121528813870399654),(1049,657604169670852686),(1050,78621524475950),(1051,623980117333645621125616820380),(1052,623991300155740482876298608796),(1053,1135043459901522039),(1054,792729753295634571),(1055,127005539819670),(1056,1121530462063755417),(1057,9187573042176412975271),(1058,97866602373255),(1059,136353804116064),(1060,136901144289430),(1061,53332488683585),(1062,9298028306845622304814),(1063,113811266068650),(1064,14315123807345938333762),(1065,1117010367815278650),(1066,72846267097940547285344390),(1067,864771402401169472),(1068,78624410157102),(1069,508960090112909329),(1070,102814740168794),(1071,977399330800861362),(1072,96217603424395),(1073,102816082477195),(1074,14430003350),(1075,113811198787734),(1076,1117025761380720704),(1077,1089988770453708864),(1078,1085473625686343855),(1079,68915929865480813025755282),(1080,9298028305192797995054),(1081,1139547611231748312),(1082,9187528005075795230806),(1083,16644055165),(1084,16644055153),(1085,16644571265),(1086,1035945575462789254),(1087,127558852591791),(1088,127005338452110),(1089,576514084523606095),(1090,1089997560506671187),(1091,1134992872366907451),(1092,8486340029205837258813),(1093,8929061886975671803965),(1094,842269348726947979),(1095,9297942725251046023214),(1096,15503745190),(1097,968356393055764614),(1098,63228831621216),(1099,116560246309013),(1100,842269899086741643),(1101,932347939015483531),(1102,596757225119620152176533700742),(1103,1085495067303862445),(1104,576529478290464856),(1105,7342335617775384059926),(1106,972895731307430035),(1107,74962293209726508034556072),(1108,16107036775),(1109,134702658117778),(1110,106114617516174),(1111,133055269232743),(1112,16644964481),(1113,16711983288),(1114,102816686456979),(1115,102816686481555),(1116,132505715417264),(1117,8855414550312466382990),(1118,16107552879),(1119,1117010367009726510),(1120,7449870383),(1121,11677851744),(1122,16912711773),(1123,131955691233424),(1124,38690238458686994794610744),(1125,594267438372170602137740836889),(1126,1040445877024571527),(1127,4353940568632795340862),(1128,596757225045801650684908077250),(1129,38690090871222504845148185),(1130,4612194985665601749034),(1131,837755303000883335),(1132,7084382987553988771984),(1133,38690238458675448512749593),(1134,38690238458685345393107036),(1135,6530642832140206948366),(1136,138554371571884),(1137,4722929492202868924445),(1138,33249407921889691792883726),(1139,14832722058),(1140,133603213492374),(1141,6530642832140206915598),(1142,1049465171377447046),(1143,4722929496600915435549),(1144,4722929494952654897212),(1145,4722929499351238279228),(1146,1103452285839441980),(1147,34156213111191290666688526),(1148,41377110001486973951868260422294945852),(1149,797207507151339576),(1150,4787213223945863495938016134922379),(1151,5111763965556690314089785361506460),(1152,76171218835662161023672476),(1153,9150422825756194070571),(1154,8892357580805304344770),(1155,10335928343),(1156,4722659250934244638749),(1157,34156212967058508525912081),(1158,1117027414004408500),(1159,103915594293390),(1160,96218677321870),(1161,106115489988777),(1162,1085497268072218825),(1163,508960090381549585),(1164,851250702679785520),(1165,1035947225669755014),(1166,6899870498724380786823),(1167,8523422700980246069390),(1168,4353954082181329248306),(1169,9298248997517256466510),(1170,113809252540462),(1171,8596759265629327523896),(1172,1080959577744744497),(1173,1080943079768596527),(1174,33249407921889691860066342),(1175,91819556847751),(1176,53332488683583),(1177,1121528814205796553),(1178,972895730905194646),(1179,936862535235461255),(1180,1040449725315760270),(1181,7084252354570109820987),(1182,37783396492999085888364600),(1183,118211594215559),(1184,8412710712439840768194),(1185,114363102478511),(1186,936862535503896711),(1187,792729752087675019),(1188,8855301946026721869968),(1189,74962293209726508034818248),(1190,11141300281),(1191,968389382498336903),(1192,9150449853405299318936),(1193,1067423488820543580),(1194,7084387452663326171179),(1195,4722929496601250988061),(1196,5111783787408652626005325860470984),(1197,33248374904215516744073233),(1198,33249260492067685570043918),(1199,8892127876879786115216),(1200,113813011087535),(1201,1035929630799093894),(1202,1035925782508257414),(1203,11946737721),(1204,963856087936098331),(1205,4722929492202801815581),(1206,38690238422652148850892829),(1207,138551351058529),(1208,977398780709625990),(1209,576496490391142429),(1210,1080992019110232241),(1211,136905573990569),(1212,118211594494102),(1213,4722911481653858385982),(1214,101167217688723),(1215,4612217503663067455550),(1216,1085497268139204777),(1217,7896071221203106996288),(1218,783679667717914653),(1219,109413823348873),(1220,1121528813870252208),(1221,510089935692546072168654520454),(1222,4058765635258407313450),(1223,596757225045783636285458874541),(1224,3948026620722459328591),(1225,1040449725517127830),(1226,37783396492990287110930457),(1227,114363102093451),(1228,4722911478904609554494),(1229,114363102445713),(1230,5571448186699267104838),(1231,33249039131134402605752334),(1232,4722803383716654284829),(1233,132506655146153),(1234,4722911471757179977753),(1235,4722929486155689451608),(1236,436897547668676625),(1237,52593586392043681974181934),(1238,1035925232752582790),(1239,35667112131297494145032214),(1240,4722929486155689426973),(1241,8892375593004521857169),(1242,544992735422570552),(1243,113809789468811),(1244,941322697374941276),(1245,9187577559523492823249),(1246,38690238350587407987572816),(1247,1085489020191482032),(1248,7195099482442733838508),(1249,114363102478471),(1250,118210788769875),(1251,72846340848885295855566992),(1252,1085473625686343849),(1253,69521204589670402503540930),(1254,1035929081311772840),(1255,1044962122311327951),(1256,4722875442960161013839),(1257,1135039612752437449),(1258,563003285842837578),(1259,97318121816214),(1260,4361238061867450599157256686747782),(1261,116010826219667),(1262,1121523315976634537),(1263,127558852821161),(1264,136904701657257),(1265,70126220951341723301773506),(1266,1040455772629418119),(1267,1121530463808970968),(1268,698109625463693394),(1269,8855486620552901755047),(1270,5111783787408652626005323712725159),(1271,9150553451042149302470),(1272,9298239983174732726318),(1273,4722911454162846187545),(1274,544999334170386520),(1275,38690238422646651494293521),(1276,977351494393905244),(1277,72846488287688108356124764),(1278,35667259750294327170621519),(1279,3468402267055859392541),(1280,64684615363021712700997695),(1281,995365892903387216),(1282,106115221553213),(1283,1040450275608510671),(1284,1121528814205984976),(1285,4612217505313207337022),(1286,62266099870727869073277062),(1287,7342299588977828159502),(1288,136905573990593),(1289,436899747497394202),(1290,1035929081311797422),(1291,74962330008625314283045010),(1292,576529476142719024),(1293,3948026620172099510298),(1294,626472622171585122908373622984),(1295,4722897966455855898686),(1296,37783396492990287110963229),(1297,74960263707547540048568378),(1298,114363102494918),(1299,127008761307271),(1300,1135039612819472588),(1301,9187573055923462799573),(1302,1040449725315334227),(1303,119311374639255),(1304,35667554853156912508887110),(1305,950366185211486346),(1306,810743601982406702),(1307,4612208498113751015484),(1308,12349489299),(1309,16308961427),(1310,136905506693267),(1311,76171514199764864455123152),(1312,69521241478653850850771138),(1313,534854176828931903333271257224),(1314,72845455270019982500266044),(1315,133603548201018),(1316,8486466158589753491595),(1317,69521130771167260804972683),(1318,69521130771167260872081602),(1319,95667646185518),(1320,7895990143215137570841),(1321,14497276102),(1322,7158129430352400441490),(1323,9297861645066738319448),(1324,1040450275608486035),(1325,4612231017211802476632),(1326,4243246592293017018442),(1327,833236304170303536),(1328,4722929496600848326685),(1329,9297942706013082640430),(1330,133055471313042),(1331,4722884457306845331518),(1332,118761685434451),(1333,4722659250934244573213),(1334,126457998590099),(1335,1089997567889662126),(1336,968389378673074311),(1337,14497276114),(1338,14497275975),(1339,797207507151323195),(1340,118207835914375),(1341,3579091739248066945041),(1342,34760676084064395415216207),(1343,1085495067505270953),(1344,972895730904776839),(1345,563003285842886721),(1346,65289926782530619156545607),(1347,3579091738698311016477),(1348,599232500218713724553526886600),(1349,1089998117913944265),(1350,132506990485680),(1351,1085494518957662409),(1352,127008761258150),(1353,127008090284167),(1354,4612122919274195460125),(1355,101165472858259),(1356,6862891439434994139274),(1357,4722803383716654219293),(1358,133603213639846),(1359,4058765631409378418702),(1360,4722929486155689361437),(1361,833236304170303548),(1362,1103452285839310908),(1363,136902151209136),(1364,1089973375546343570),(1365,1089998115900113031),(1366,1121523315238314134),(1367,534855082416361340200658010191),(1368,7342335626572550955046),(1369,75264524651118265860980930),(1370,9187505488733838868674),(1371,68916704750337343626526855),(1372,70126220951343373106135234),(1373,76171514204273961640591561),(1374,4464621025928226742289),(1375,139104932921525),(1376,102815478497427),(1377,136905573990581),(1378,136904768684201),(1379,118211393167510),(1380,7084346957107501006992),(1381,8596714223584733315110),(1382,76473745650164372365574357),(1383,4722875442960161013777),(1384,9039931532844889342146),(1385,932356186828849198),(1386,9187564044322335940742),(1387,4219253740403366448772298970955863),(1388,1089989871509561545),(1389,936862535503929483),(1390,576514084456497177),(1391,133605160050835),(1392,9187564043225576104141),(1393,12349489305),(1394,138554640031945),(1395,4722875425365827223599),(1396,1085463728873414798),(1397,4722929468561154236433),(1398,1085463729074946190),(1399,837765749099577482),(1400,6862981525173181923466),(1401,1044962122311000233),(1402,114363102445743),(1403,932356736584630410),(1404,74962256289192568494178360),(1405,1040428282691272873),(1406,1085497266528559277),(1407,4612167953619255418909),(1408,3948026620722459303962),(1409,4058770143806306607151),(1410,6161707950666083065870),(1411,1022377595733884970),(1412,7969961822627082592394),(1413,4058765635257266298927),(1414,74962293209726508034547885),(1415,864793943195304000),(1416,8929192521607073153170),(1417,8929192519404828639367),(1418,873796744135131270),(1419,932353986262057098),(1420,968391031765778567),(1421,7711671320714378879023),(1422,35667554925223303646330918),(1423,914291204677189674),(1424,837765749099683982),(1425,8486470663288824971398),(1426,1117012018828214457),(1427,4722929494949836054545),(1428,837765747488931975),(1429,127005942472854),(1430,7158124910807975280774),(1431,13893132463),(1432,58035302341040122541260863),(1433,1040455773166624934),(1434,73148498426724169733521542),(1435,4722875425365692997679),(1436,1040428282691043463),(1437,75263602093183217221599292),(1438,15369437304),(1439,1080985420631179408),(1440,131949784858712),(1441,837755298839748666),(1442,125908511481958),(1443,864759854442152000),(1444,1117012018761105560),(1445,1085473625619234989),(1446,76471642108780590091690022),(1447,8966153543404716449926),(1448,128107534688406),(1449,8486470663288824971407),(1450,73148498426724169733521551),(1451,127008760782983),(1452,34156212980577554080808974),(1453,972895729025728659),(1454,9298248963432396005392),(1455,8929021365024385925136),(1456,8929034874177625145458),(1457,8412584591307564245127),(1458,564559297937638673671957897362),(1459,103916332474506),(1460,6862999537922155364410),(1461,8412526040113757700186),(1462,8412526042313250930856),(1463,436899746691932177),(1464,4243188036700694306842),(1465,8412553066109837049914),(1466,72846488454364182435201168),(1467,96218677100679),(1468,9298239929842915598396),(1469,864790096045736000),(1470,58035339234529919429312576),(1471,72844938756707061037490322),(1472,864787345521631296),(1473,1135039612819210412),(1474,37783396492990287110955037),(1475,91269868208275),(1476,139101106339898),(1477,7158124924552139104394),(1478,8892204438074592379026),(1479,8523260545001891299391),(1480,1035941725024346255),(1481,4722803383716721319953),(1482,32342344752912631104413710),(1483,8486466149785069477952),(1484,4685726900733657214673910539739195),(1485,101716571013289),(1486,2520275523371560263465178698821799489179213883),(1487,544999332492337208),(1488,32342566113845914739662862),(1489,62265435792436015909036090),(1490,1044962120163614886),(1491,96768768532615),(1492,85221144526906),(1493,594273484292513733899327103002),(1494,75264635363109006095089831),(1495,76473708761179824573505709),(1496,594267439626733867078294970431),(1497,959381633421082768),(1498,414381199000592410),(1499,4243188036150669582362),(1500,801736952416223375),(1501,9150287705671201398812),(1502,1116976276981891161),(1503,64987511373657061065023622),(1504,102266997956777),(1505,3579091738697908314141),(1506,977343248056696849),(1507,73450730012249808406995078),(1508,96217066496016),(1509,1139516821147680944),(1510,1121528814205984944),(1511,73147945028901710119223442),(1512,436899197540098077),(1513,7932942210047644090502),(1514,7785007935948713484314),(1515,97868280152199),(1516,544751652661578232786224021644),(1517,118209245298827),(1518,4353927050687087648830),(1519,436884902144081976),(1520,4353949569234779168818),(1521,9335174027362191507637),(1522,72846193301957052991029393),(1523,7637825846010346594470),(1524,131957033476281),(1525,1121523315976249510),(1526,16913465473),(1527,626471413061289044948746084509),(1528,136902151127206),(1529,5132066178271445055940234295951423),(1530,9150422813659485626426),(1531,74959009283906837427200087),(1532,136904768684225),(1533,873799492578656390),(1534,136349643120727),(1535,1134975281925840971),(1536,1089987120784113843),(1537,134704335896755),(1538,70428415436174596618125454),(1539,7453376424069739167808),(1540,864740062561566745),(1541,136353804386393),(1542,963876435545751641),(1543,74959156740739994778853435),(1544,134702523916454),(1545,9039877491847176061078)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577435,get4 s2577435 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577435 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x272a60ac893103d 0x2dd260bc40d068e 0x2fe44f68553097a 0x106c32c4b759422) (w 0x106c3b94c198ede 0x18c46064c1b8cba 0x1e405a88928c63 0x17ac3fb840f04ae)) (q (w 0x6dc5ba4c0d81ba 0xbac5b685a10a46 0x7340af8169047e 0x47412c8257010a) (w 0xb2a5baca111166 0x2d9210ac2e7042a 0xbac0f981ed02b2 0x8fc1178541042a))) (q (q (w 0x243c175421584a2 0x2db2421c84303da 0x27b40fd886d121e 0x1f743284c1d9166) (w 0x1dda60fc5bf0836 0x307c3ac867514c2 0x307e46285b31836 0x1d1c33889690e2d)) (q (w 0x1441aa8c1f0e8a 0xc04183813d00c2 0x21b417589eb0392 0x14cc60e8153048e) (w 0x210c06c8bf902be 0x22cc10a825502d2 0x34c08c827b0246 0x302c508812916ea)))) (q (q (q (w 0x9bc31883af181a 0x345f94843882a 0x22cc2d082eb03da 0x9540af88430a96) (w 0x34c06c8119042a 0x4a4091827b16ea 0x30346058a111166 0x105413783af0c62)) (q (w 0x7b415e82ea842b 0xebe02381d284df 0x1fc450880dd1825 0x108c20d86cb0d72) (w 0x8543f586430d7a 0x856169827b082a 0x1bc2318c1270fd5 0x161c38184190682))) (q (q (w 0xc418383530692 0x105412c815f02ce 0xd0606586ed0df2 0xec2c189830e05) (w 0x3bc44b83e707e2 0x1054092811f0682 0x39437a80cb04ae 0xb3c13d8631024e)) (q (w 0xebc0eb4215842a 0xd262e38aea8683 0xebe309828904a9 0x18c60c0817d03ad) (w 0x17ac08181011829 0x30141ca47f181ba 0xc1c2dd484391da 0xef4215895e8b77))))) (q (q (q (q (w 0xd9c3da48978132 0x12fc5c148ed860e 0x22d606988b492bf 0x47244cc0791131) (w 0x3ec5d149698206 0x4f434d8b2f023a 0xd6613d835912d2 0x302a4b4c31b1029)) (q (w 0x2c724c1c4150b0e 0x16e424b4aeb8636 0x16fc50d44978b7a 0x1c9c1e1871f1747) (w 0x207c59787090b1e 0x21740808bd3027a 0x15fa5e9c0f10206 0x122c18884870866))) (q (q (w 0x2cbc3484bf38616 0x17a42ff4c13827a 0x17e021805e8bd3 0x10ca2ffc4f30ff1) (w 0x307e1838c1d861a 0x28ca23ec2fd08f9 0x101c5174a3385f6 0x27ae24389ea880f)) (q (w 0x25020b9c0dd02e5 0xbec1b0494185f2 0x28be2e48a1886c3 0x21ba4d9c3b71365) (w 0xec4499486f8022 0x23ce2e188f29267 0xc82478c5c511e1 0x5545d74c2188c6)))) (q (q (q (w 0x308e06f8bd6975f 0x1442353c4650d4d 0xc2c55d451188ca 0x30962af8a309577) (w 0x27c228dc34b0a35 0x118422849f18182 0x117e2f5845e88a3 0x205a4e8c5d113a1)) (q (w 0xbcc3004c278b8e 0x2b361888acc8c03 0x14f2555c0051555 0x174c593453d8906) (w 0x2d661688b58964f 0x2fba5d6c8b31759 0x5344af4bef82aa 0x170e2e1897a92bf))) (q (q (w 0x16524c7c155131d 0x17242cc4c298b8a 0x27ce2e689f29857 0x10e221fc463087d) (w 0x11742384c2d88c6 0x30c62e38956985f 0x2ada619c2d10385 0x171423a4ab78012)) (q (w 0x25b62e9896c88eb 0x11ca61ac46707f5 0xb443ef4c378b9a 0x276601289d88fbf) (w 0x15b259dc5c51675 0x1174237456d85a6 0x21be0ac886e9873 0x2b62612c4631849)))))) (q (q (q (q (q (w 0x11844e84ad98852 0x27462798b0288c3 0x2a1a2e5c5cb11b9 0x55458648dd88ba) (w 0x2c362768b589607 0x287a5acc4f11319 0x171c5504a1f88ca 0x28662ea8a189543)) (q (w 0x2c5a518c4631461 0x15743554c3b810a 0x1f7623187dc8d57 0x210a3efc5d30fbd) (w 0x118c56b48439222 0x23e62ea88f888c7 0x2dca56bc55f0b81 0x8c5384b738dba))) (q (q (w 0x30f60b38aa894e3 0x742615c2a31855 0x91c5b64b6796ce 0x141c3188b6c987f) (w 0x18c648785a50572 0x310622480f516e1 0x47446bc00311ad 0x6dc5b68a349887)) (q (w 0x31162858509090e 0x97413685750d95 0x26c22bac5b90b66 0x24c2623c5bf0b66) (w 0x1af43328985042a 0x2bc2624c2d30246 0x312e456815f00f2 0x313613182b905d5)))) (q (q (q (w 0x312e6258c4f96da 0xe8431e4c5189b6 0xe843374c538e86 0x8546298c470c36) (w 0x315e0d7819e98ab 0x2144a181d5009e 0x17ac2198a1098b3 0xc1c186804b0986)) (q (w 0x316e0d788e1033e 0x19d42d9896b0eb1 0xe6428484d10eee 0x31246288c5918aa) (w 0x48c2858509090e 0x31261cc827b0252 0x315a62ac215188d 0xbaa62bc1d30682))) (q (q (w 0x98c5b64c5d84c6 0xc1c4704c5f84d2 0x3c009868a98c3 0x1bec0ad8b4c98c7) (w 0xb3c13d87eb02d2 0x142462b850b0952 0x312413d87eb0732 0xc1c092880a969b)) (q (w 0x67c02088e10136 0x315c03981d5035e 0x188c1d086f498cb 0x142462c86ef18ca) (w 0x2d3413d87eb0732 0x25f25a6cc49059e 0x3094379497d81a6 0x16f42dc8aca9893))))) (q (q (q (q (w 0x111c5b84c598df6 0x11e462c850698cb 0x1bec0eb815b0dfa 0x14c4059811c98b3) (w 0x9e4283857918cf 0x34c51d822d01ca 0x31a462c870098d3 0x67c30a8153035e)) (q (w 0x75c0ea816902be 0x2c13d87eb059e 0x16f44ae86fa98b3 0x1bbc0318b4d0b7e) (w 0x9ec3f58c59010a 0x11f45484c69859e 0x2e6412d8335045a 0x31640428c6902d2))) (q (q (w 0x9ec3f582cf07ea 0x2c8a5ccc0d3000a 0x2c40b4811d010a 0x23412b85b7016a) (w 0x2c0698b990de2 0x1fac16780050026 0x205437a4b9984f6 0xc6c4ce811c98b3)) (q (w 0x1bec10a85bf0b72 0x12c2f586f102d2 0x7540eb81670d16 0x9ec3f58b991702) (w 0x21544b04c69859e 0x31a437748559286 0x12c02785eb10aa 0x7540b481670d16)))) (q (q (q (w 0x1fac5cc8b8103ae 0x10025ccc2cf04f6 0x1d1a634c5bf0b72 0x16cc6348c6b88e6) (w 0xc6c6354c6d8b7e 0x8542df85b318da 0x30741dd4c6d969a 0x229c2848a8d0b06)) (q (w 0x18c41238b8318b6 0x4a4636877916da 0x30c12780cb05d6 0x5a45cc88ad04f6) (w 0x18c60ea819503ae 0xbac62dc23b04ad 0x271a636cc5f16da 0x31b4185830f090e))) (q (q (w 0x17ac0ca86310252 0x18c65cc88ad03aa 0x6bc4878aa7114d 0x5a445681d502aa) (w 0x25a434d49c783ae 0x117c06180d30be2 0x5a40b38631023a 0x18c610a85b903ae)) (q (w 0x4a430f89a90d79 0x2e6410a82d30c62 0x1cd462a866e8c63 0xbac15c81230e86) (w 0x22b44e38c5f16da 0xb4c31886b70e6e 0x2a843ab46319732 0x67a4b4c6710e8e))))))) (q (q (q (q (q (q (w 0x2c8a637c27b0096 0x23412b8893016a 0x7544e38c6e98e3 0x28d2318c6311732) (w 0x180a637c26904c6 0x1af45a68603842a 0x18c63188c7385a6 0x31d6117800502dd)) (q (w 0x374596804f10a9 0x22b40ea8c6d12fa 0x59c0b48b2f138e 0x271c165815703ae) (w 0x141a636c2e50246 0x31b263bc4870912 0x317c5b682eb0572 0x31cc45689c718ee))) (q (q (w 0x18c65cc827b0c62 0x98c175811918b5 0x2dd24e3cb990c62 0x4641dd8c71183a) (w 0x130c1368127022e 0x74c2838a8d02d2 0xb4c62281ab036e 0x1cc03c807f010a)) (q (w 0x31dc4e38b6d0c62 0x14ac23e4c1d9732 0xcd40b4825b094e 0x1e4a622ca8d1606) (w 0x1db262fc7430636 0x5a4301883512ba 0x3114628896918ae 0x48c08c808d04da)))) (q (q (q (w 0x271c5b68c1d05d6 0xb4c13d85bf0b7a 0x2e6463b8063169a 0x20d6318807f010a) (w 0x57c4b4c11904b1 0x2e64318883504d2 0xe34253463198e6 0x271e19b8410906b)) (q (w 0x2d360b4815f114d 0x130a5ccc02304b1 0x16cc4ab44c398c2 0x2084618869a92af) (w 0x27c4487807f00f2 0x41c16582c7147a 0xa5c31882d304f6 0xb1e12385410a66))) (q (q (w 0x243c03f80790bf5 0x28f409189f10596 0x25764ae86f0947b 0xe8c60ec08d0df6) (w 0x1bbc3118a3b02d2 0x2140398b8103a6 0xb1448781ab00c6 0xb1c51e86ff0fd6)) (q (w 0x16fc2de8541048e 0x18c416782d304f6 0x99c1388010858f 0xd042db8b810356) (w 0x5a444881d703a6 0x16cc4de4a3d8df2 0x854379839f0b7e 0x99c5d649bd859e))))) (q (q (q (q (w 0x2140eb890f058a 0x1c1437a89bd0dde 0x1bfc3f58a3d0b16 0xb1c31882cf04f6) (w 0x28f60b48bac937b 0x311651e896903ad 0x9b4622858b13e1 0x18c416982c7137a)) (q (w 0x15140ca8b7a858f 0x57c0b38a3d0d16 0x28ec5c081d703aa 0x19a407b811c937b) (w 0x1c1437a82cf18aa 0x7540ca868b059e 0x1504138826716f6 0x1fac4de824f02ce))) (q (q (w 0x18c41638aa704f6 0xc6c47b4c51859e 0x1cc377862311ef 0x3144630c063010a) (w 0x16fc2de81690df6 0x26f404686f10dfe 0xb1c553827b0fd6 0x96a628c2cf0c62)) (q (w 0x31ce0698c6d845a 0x31ee0eb8c799702 0xb3c2df85bd18c1 0x1a2a630c27b0fd6) (w 0x7540ca861518ce 0x92c1278c5118c2 0x99c13886f116f6 0x18c437f89bd011a)))) (q (q (q (w 0x31ec0b486fb02ce 0xb1c553827b0fd6 0x6540a442c7859e 0x318c113822d16f6) (w 0x95c0b48c1c937b 0x18c2df85bd04b6 0x188c1d18b8101a6 0x1fac04286ef00e6)) (q (w 0x2e7260ec2cf04f6 0x92c378847d18c2 0x1fc0428c45011a 0x1bfc1638c1d01a6) (w 0x9ec3f58b810c62 0x27645004b9d859e 0x34c03c81690df6 0x1bbc03986230746))) (q (q (w 0x1bfc60e80b5010a 0xb3c13d87eb1702 0x128463086fa93b3 0x2342bc86f108fa) (w 0xb1c60e82250c26 0x1fac5c086310dfe 0x27645ce82cf04f6 0x30c40a49d98c62)) (q (w 0xb3c37882150b72 0xf0c5d186fc9403 0xb3c08e80f10de6 0x16fc2dc831b133a) (w 0x1bec1638701042a 0x1fac4ec81d702d2 0x31c24cec2cf04f6 0x1bc406e85eb0096)))))) (q (q (q (q (q (w 0x754167837d133a 0x27640eb816702d2 0x21f24cec27b0fd6 0x2e7661d88ed91da) (w 0x2c407b82570c16 0x5a408e804b0d16 0xb3c13d87eb02ce 0x307602785d88c17)) (q (w 0x182c06980dd0d16 0x754167899d0dde 0x27640eb816702d2 0x3112305c27b0fd6) (w 0x2a9c456890f187e 0x26761368565167a 0x1684309817d0b01 0x26744f886a30572))) (q (q (w 0xb1c31882d304f6 0x2676305826d154e 0x1a8c2d081651759 0xb4c08c89f104b2) (w 0x16842ed46a384da 0x4646228b75048e 0x9b45538129022e 0x182c553899d0d46)) (q (w 0x1af2163c631058e 0x182e0948237846e 0x1b2435c8c410d75 0x1a8e16986650d7a) (w 0x9624cec8c516f1 0xe7c44149d9947a 0x3744d786f096eb 0x12c4494b798186)))) (q (q (q (w 0x964058816714aa 0x30fe046886504ae 0x59c0258c630281 0x2c45c081d703aa) (w 0x97440986fa988b 0x16cc12d8257171e 0x311438182150b72 0x1fac16386310dfe)) (q (w 0x2952622c2cf04f6 0x318c3458a558096 0x1fac62280d901a6 0x301a622c2cf04f6) (w 0x1bec63483150636 0x75c0ea8169009e 0x34c3788b810d16 0x85406180d901ba))) (q (q (w 0x301e167827b0fd6 0x21fa628cc45023a 0x8e413c8185141e 0x16f412c825b01ca) (w 0x188c1d180630b7e 0x219c3778c5100e6 0xb3c37f8c45180e 0x9ec3f582c70c62)) (q (w 0x1bec638895c941f 0x1bbc1d185bf0b7a 0xb3c13d87eb10ce 0x25740b48a0e92bb) (w 0x1cc03f80790c46 0x31146038c5100c6 0xb3c13d86ff0fd6 0x2a44262495d8c62))))) (q (q (q (q (w 0x8b45c544c58942 0x96c13484c508fa 0x2574163863104b2 0x75c1a081d31122) (w 0x2e2e069813e941f 0x74c1a08a0f0046 0x204a507c89103ae 0x97410a85b90b66)) (q (w 0xe8c239876c980f 0x16cc60386330e72 0x18ea603c2150b7e 0x1d043c8875511ee) (w 0xb1c2df85bd180e 0x1dc247bc08d00c6 0x23dc31b873d1352 0x18c410a8073010a))) (q (q (w 0x75c4b481d7141e 0x216e10a885a91ef 0x1d044b4c9a90c75 0x26d610a89b4941f) (w 0x1cd2603c97d0021 0x1ef43b68747092a 0x2ac65588af4892b 0x1db431783a30e6a)) (q (w 0xb1c2de85b90f7a 0x4a447b816902b6 0x2ac2622c39912ba 0xeac31d86290956) (w 0x16e462287cb073e 0x56c16386310b7a 0x257409488f702d2 0x30fc4764ab18732)))) (q (q (q (w 0x17dc61fc0d310ce 0x2bd44a181d5009e 0x1dc431b8319010a 0x59c31883991562) (w 0x257409488f702d2 0x18c423987709563 0x2ac42df85b3042a 0x1ed42f5887c988b)) (q (w 0x3146027804b072e 0x7546288c3f0279 0x59c0b48085165e 0x7546288c3b11ee) (w 0x23dc0b48167010a 0x34c0058c709877 0x16f42dc8494987f 0x16f42dc880e892b))) (q (q (w 0x30fc239849498c3 0xb1c10a85bf0b66 0x23dc0b4816702b6 0x125661d8c451562) (w 0x59c06e8b111645 0xc241ea4c3f82d2 0x2c8c61fcc3f066e 0x5a40b3874701ba)) (q (w 0x30ec55888f70c06 0x14443ac4c67892a 0x1db439a877318f7 0x5a410a8c670c06) (w 0x319e61d8ab111ee 0x1db439a831b18c1 0x8542df85b308e6 0x5a46228ab102b6)))))))) (q (q (q (q (q (q (q (w 0x1dd2622c8f71876 0xb1c10a8c45141e 0xb1e61d895d0252 0x1dac4ce826f0019) (w 0x3c417582971756 0x95c2f583bf044e 0x85404680dd1646 0x5a40b3815f0c62)) (q (w 0x30ec4ae812311ee 0x16cc635807918ce 0xb1c55882150b7e 0x207c0b98c70933b) (w 0x59c24a82c7133a 0xb1e61d88f702d2 0x182a24ac21513e9 0x1b1c4ae82150b7e))) (q (q (w 0xb1e16982c70c62 0x182e1d581290c3d 0x4a4169885b0c3d 0x1af416982cf0d62) (w 0x315435e463185a6 0xb3c35881230cca 0x273c2f948f785a6 0x11f435d86a301ea)) (q (w 0x48c33284a90b16 0x257616982cf0d62 0x18c44ae88f710e1 0xb4c16382cf0d62) (w 0x1ac410a85748c63 0x11ca2bac2d3059e 0x16fc2d986c70c16 0xb4c16786b1042a)))) (q (q (q (w 0xb1c35e88050c17 0x201616982cf0d62 0x284c06e8a2d0be5 0x162c35d86a301ea) (w 0xb4c33286bd130a 0x95424e8ad291ef 0x25f411385310be6 0xd5450983bf100a)) (q (w 0x1aec2df80f5087a 0xb4c33286bd130a 0x96424d8580900b 0x2e1406e84130d96) (w 0xefc40286c90d46 0x261435d80f51426 0x1af41508c310a66 0x1602402c2d30cca))) (q (q (w 0x23dc438495d8966 0x1af430584fb100a 0xb4c16786b1058e 0x1ac22bac6310aea) (w 0xb4c2ba82cf0246 0x182e11282528aeb 0x1a8c06e894f0465 0x284c2f983bf0b16)) (q (w 0x15d435d844901ea 0x81c09186650d7a 0x1ac4163820118de 0x1b32119c2d3059e) (w 0x16fc2d982331362 0x48c33286bd042a 0x8ce16982cf0d62 0x54c2bac1290421))))) (q (q (q (q (w 0x216c35e45f3829e 0x8cc36382050c3e 0xb4c16382cf0d62 0x28d40ff8236840b) (w 0x1b1c10a85bf040a 0xb3c35882330be6 0x4f2102c2d3058e 0x1bca119c5b702ce)) (q (w 0x48411bc6691342 0xb3c10a85bf0b66 0x9ec06c852e8be7 0x34c06c8b2c8a5f) (w 0xb3c2f986228c63 0x186c4d0862c8be7 0x8542df85b30246 0x17cc10282c703f2))) (q (q (w 0x301c11945f38756 0x1dac39a8b2f05d2 0xe8c37a81ed03e6 0x81416382cf0c5e) (w 0x7e437a46a38be6 0x81416382cf0d46 0xb3c37a46a38be6 0x31a43a348058be6)) (q (w 0x219c2f580c310b7 0x1cd457a8997062a 0x20140fc862f0746 0xb1c10a86a300f2) (w 0x17ce2f98399040a 0x1a8e31783a30e69 0x952402c3c3087d 0x8fc12b48f7844a)))) (q (q (q (w 0x89c23e49858b02 0x26861138254933b 0x89c2a28a3d04a9 0x283e23986f493eb) (w 0x34516c0111659 0x7b40f9815916c6 0x16e42d9856e946b 0x442f84ab1842a)) (q (w 0x7cc0f68b63001a 0x59c06c825295a7 0x2eae26b876c970b 0x1de437d826315a5) (w 0x30ee131801095a7 0x1c00680110c09 0x9b462ac787188b 0x319e0bf81ed04c6))) (q (q (w 0x8542df84d70de9 0x8140f78c6b8c46 0xb1c0bf826716f6 0x2e1c08e4c7d859e) (w 0x1f9e3f384a698ff 0x320637e85f30d4d 0xb3c6338c7d0e05 0x2a5a633c205058e)) (q (w 0x18c44338a9781a6 0x31f659780850466 0x231c018842d1485 0x265c07c80990266) (w 0x37412b85eb158e 0x2140018c511222 0x2646354a4398fa 0x161a635c2cf058e)))))) (q (q (q (q (q (w 0x31ac5128a4b068a 0x290c2ec884306c6 0x21463e800318a2 0x13ec10282c70dde) (w 0x300c51e4a43859e 0x95c12c81671646 0x13ec102827b01ba 0x31ac64086f098d7)) (q (w 0x1bcc2468a4306fa 0x2c1c3f34a43859e 0x5a42de837d06b6 0x62416786fd040a) (w 0xc5450086f498d7 0x13c63586ef072e 0x36406e80791102 0x5a44488b2b0b6e))) (q (q (w 0xb3c3798a430df6 0x34c08e4a01840a 0xb3c50087029487 0x2eac3194a0198ce) (w 0x31ae10a85bf1757 0x301c11980090c09 0x5cc4324c818f0e 0x1a6a641c009103e)) (q (w 0x320c1e18bb50892 0x48c2fa85fb01ea 0x240ac869713ea 0x32044598c070466) (w 0x7cc0f68c6709f6 0x2ed616382051402 0x1dcc3ac8c210e8d 0x16cc642c4731903)))) (q (q (q (w 0x30c2f982150b7e 0x22cc00689f501ba 0xb1c0f98bb503da 0x81427d8a0118ce) (w 0x322630a8530990f 0x321c31d84d70ee9 0x28040fc82150b7e 0x1f12643c205058e)) (q (w 0xd545df840f118e 0xf0c07a87170eaa 0x49c6078681077e 0x96400184fb0246) (w 0x1e8c3ba876503f2 0x7b43c3800d044e 0x81450081f3176a 0x319c6438257058e))) (q (q (w 0x28f411f800c977f 0x96412b8bbf1166 0x7b40f98bb5190e 0x8141638c671402) (w 0x22542494a0189f6 0x16e43b987bd0eda 0x11cc50085650b7a 0x96412b815b044e)) (q (w 0x16fc2d982631656 0x2ed610285f3042a 0x11ac223858b1099 0x16cc12b822f0eb6) (w 0x854169827b0b7e 0x343b5800b0be6 0xb1c0f981ed176a 0xb4e16382e9040a))))) (q (q (q (q (w 0x96c250848510dd 0x12a42558ad302d2 0x2804167825d136a 0xb1c10281f303da) (w 0x73454b811c88d7 0x56423582590466 0xb1c10281f303da 0x59c301869a88d7)) (q (w 0x11ac131897d04b2 0xb4e10285f305a6 0x1bc42098bd50df9 0x1344b086ef0636) (w 0x3c454b86f30466 0x318c6308315023a 0x1bec0ad81cd02ce 0xb3c2df8b2b04b2))) (q (q (w 0x28041698205058e 0x96c0b486fa88d7 0x9e44da82390956 0x11ac12e80e502fe) (w 0x81416382cf05a6 0x2052169ca010aca 0x180e37a846b862a 0x12a425586fb10fe)) (q (w 0x8542dc825d136a 0x1bc41028a010186 0x2b4e16782d301ba 0x26f64de847d0989) (w 0x26f40c088a310fd 0xb1c10a85bf0b72 0x37437880c309f6 0x15940ec8ad304aa)))) (q (q (q (w 0x34c06c8b811402 0x26f6167820505a6 0x1bec62889af0ddd 0x16fc2dc81d9137a) (w 0x8145c080c3042a 0x1bc406980d90d16 0x26be16782d301ba 0x144c23b85310e01)) (q (w 0x14cc1ff8493077e 0x94437d84950956 0x1bc44d7815b02d2 0x8542df85bd0b72) (w 0x30c5008205059e 0x1dca24ac2d301ba 0x144c298863909ae 0x7e42de849308ee))) (q (q (w 0x814163815b092a 0x16e41ff83bf04a2 0x8542df82d30186 0x2eac5008ab10a66) (w 0xb1c0b4849503f2 0x144e10a85bf040a 0x12ac31984d70f79 0x159410a85bf0a26)) (q (w 0x5a424a81f91402 0x1d1a289c205058e 0x16fc289862b09ae 0x7e416980dd042a) (w 0x144e1638205092a 0x8542df82271909 0x17cc16980dd0186 0x26d412e82550b66))))))) (q (q (q (q (q (q (w 0x1cda2f9c5131402 0x1e418d81d918a2 0x1a5411987790802 0x16e42f9815910de) (w 0x34c06182150b7e 0x7b416980dd01b2 0xb1c102849503e6 0x28044da825d04aa)) (q (w 0x267400645f38a26 0x22442628233090a 0x34c2b284fb0be6 0x12540f981ed05a6) (w 0x97412a82c7040a 0x17ce2898a01136a 0xb1c24a81f918d5 0x28042f984ab040a))) (q (q (w 0x98c4d0847c8be7 0x13142428143001a 0x7b40f985130be6 0xb4c06980d9092a) (w 0xb1c27d8a010aca 0x231c21942d3840a 0x1f9c5088943092b 0x89c23e8a91098a)) (q (w 0x9542f580cb047e 0x98c027804b1656 0xc03c800d03b2 0x98c5b1451382d2) (w 0x7ec3bf85f70466 0x17cc61d85b68be7 0x7b40f9877f0a26 0x5a444881f903f6)))) (q (q (q (w 0x17ce069814a8a27 0x8e4133825b0a5e 0x7dc0f88b7b0b6e 0xb1c10282d30dfe) (w 0x140c4a1452f859e 0x228a4cec4a10fce 0x1bc410a85bf0b72 0x21fa451c2cf0bd6)) (q (w 0x16e42d988a3124e 0x99c381825d042a 0x2dec11c825b0186 0x76402581f703e2) (w 0x5a4448852f00f2 0xb4c16785130dfe 0x89c12a82c7040a 0x12c2f5899d08fa))) (q (q (w 0xc03c81d9009e 0x7c40fb8b7b0a5e 0x5a444885130dfe 0xb4c10282c7059e) (w 0xc6c10a8c688a27 0x144c37d85eb0de2 0x3162451c907059e 0x1bc416782150b72)) (q (w 0x151c2984907859e 0x2bd41cc8a0e8a8f 0x228c3778907062a 0x16cc2f5811d0186) (w 0xb3c10282150b7e 0x1bcc38b86689147 0x13459686f501ee 0x318c102896106aa))))) (q (q (q (q (w 0x1c5e45180f1059e 0x3e4099889701dd 0x37412b8c7d047a 0xeb442a8031011a) (w 0x1be428983890686 0x7dc0f88b7b03fa 0xb1c10282d30dfe 0x1c5c45182cf18c6)) (q (w 0x1c5e0468256847b 0x2cb43188225173a 0x144c377823d132e 0x1bfc0fb81f116f6) (w 0x318c163820505a6 0x322211ec8a3059e 0x21561128a3b048a 0x225e10a85b91461))) (q (q (w 0x225c38080b310a9 0x31c437886f30636 0x2dec28986fb165a 0xb4c37f81f703e2) (w 0xb3c63182c7040a 0x215611e837d1146 0xd6c29883bf087d 0x91437886fd0c2a)) (q (w 0x144c11382570e2e 0x1bfc0fb81f116f6 0xb3c163820505a6 0x81461f83d6920f) (w 0x225e18d8896924f 0x249c44b8b230de1 0x76437989070e02 0x81442a800b0096)))) (q (q (q (w 0x3c416785130df6 0x2de411e837d1146 0x8542df85b9047a 0x8f616785130df6) (w 0x734069822504b5 0x7c45bd823d1702 0x81416986ff03ee 0x1c1211ec2cf058e)) (q (w 0x59c29742cf888e 0x81411e80030012 0x19f45e88760847b 0xb4c10a81230ee2) (w 0xb1c102823d03f6 0x8561438252840b 0x103a11ec423173d 0xd4c01942c787ca))) (q (q (w 0x144e2128a1085a7 0x26a297c419188d 0x3194415485580ee 0xaa45b648978bea) (w 0x80416448a38556 0x244e1038912920f 0x1b32493c0d104ad 0x268633286bd1442)) (q (w 0x284a4d7c44b11e5 0x2e7a4dac3bf01e2 0x5dc54e49bd8a66 0x14d43c44a0187f2) (w 0x2d82507c7870f06 0x44302882b0a6a 0x283e5078007001a 0x138402ec05d0371)))))) (q (q (q (q (q (w 0x3400881429443 0x21ba518c485000e 0x4409e4ab18446 0x2de60ac800d15a7) (w 0x154a095c1ed0255 0x11e428e4bab87ca 0x1e8429a879c976b 0x1a042258764977f)) (q (w 0x19fc225876297ab 0x30ee0af88a2981f 0x100a490c5b91241 0xe3a61fc5bf0b72) (w 0x23c2520ca4105ee 0xb41ca4c51888e 0x16fc2d98ace98b3 0x2b3e15188f08b7f))) (q (q (w 0x318615882230529 0x962631c0fd0529 0xa412b4c658056 0x95a633c22b153a) (w 0x31a601481631562 0x3082635cc0b08dd 0xfa42c14c85883a 0x945cc4c878a92)) (q (w 0xd341a585869733 0x8ac1118552869b 0x322607f8c608aa7 0x8a414a80ab04ad) (w 0x28de29a8a369917 0x2e0a646c1810989 0x35c12b44c38986 0x32460b48254991f)))) (q (q (q (w 0x95c12c81651561 0x17b62f68bf89927 0x176c2c34c95897e 0x3745954c978b02) (w 0x2bbc027899c9933 0x1f9c042888103ae 0x267623e8aab02d2 0x326e13382711461)) (q (w 0x327606980d90c81 0x195400680110c81 0x4fa32ac655000e 0x1a4264fc011000e) (w 0x1cdc008800d000e 0x328e10282829943 0x1a42652c4ff0b01 0xe3c060869b14f6))) (q (q (w 0x16042c18503082a 0x5465285ab0882 0xbdc007801305f2 0x52c3094a7b8012) (w 0x13dc279878a994f 0x410286ae9953 0x4456a88f69957 0x24bc2db4cad800a)) (q (w 0x2b54653492f9732 0x162c6568105125e 0x2cf42c084bd0322 0x82c1008a7b0aca) (w 0x163417585ab1392 0x374219492f90da 0x329e59a80e714f7 0x12cc49780030016))))) (q (q (q (q (w 0x321c2c08583097a 0x21b42c6858b0b56 0x321e10285fe925f 0x24be1758ca5125d) (w 0x952652c47913a1 0x8040ac8cad827a 0x21bc008800d000e 0x2724497848b0a96)) (q (w 0x252497c2eb0402 0x1c6564095840a 0x2726006886f0022 0xaf40ac8565167a) (w 0x1b7a656c92f0572 0x16a44c04caf8a22 0x32b449784bf0b02 0x24be2a085808b53))) (q (q (w 0x260639a835b0eb1 0x1b6436b85110da9 0x141a656c6e50dbe 0x9b42d44cb185d2) (w 0x32ce20d8c208b53 0x1cfa02ec1a100b9 0x17342384cb580ce 0x31161318c44996f)) (q (w 0x191465cc5cd1349 0x1a6a65dc0c10db6 0x3400880071972 0x311413582630caa) (w 0x112434b4cb98182 0x1c65ec5fb0d36 0x19e265fc00d0022 0x330633f867b194a)))) (q (q (q (w 0x1a6a65fc263197d 0x330e0068011000e 0x195434d8423186d 0x3040068011000e) (w 0x311465f812d04c6 0xe6424482691972 0x32c426d82e90a16 0x16942834c458b52)) (q (w 0x32e63b58cc29963 0x3400880070be1 0x17342e04cbf8ef2 0x311465882ea9987) (w 0x2d860088b60998b 0x3744c183210e8d 0x7040ad82590186 0x1af4102818d024e))) (q (q (w 0x1d6436d876f1186 0x162c2c680c10ee6 0x33140fd81db188a 0x8642d88254998f) (w 0x6342798205050a 0x30c642863e9993 0x17ac08e81270ce2 0x1a0433f85ff00c6)) (q (w 0x81466480f101ea 0x49c4d28658990b 0x1e6433d85cd0892 0x76c2c585a9190a) (w 0x163466380c11956 0x31140918cc503f6 0x2d0c0938cba934b 0x16342d489a50dce))))))))) (q (q (q (q (q (q (q (q (w 0x81466149a58246 0x1b643b284f30aae 0x16a44d2875f0ec6 0x331c0608cab0b16) (w 0x269666281fb0b1a 0x282a622c3b50a15 0x8141404c85840a 0x15561f585548503)) (q (w 0x32ee413854b10f5 0x1702661c0d30465 0x3042e04cc5840a 0x122c243857e998f) (w 0x11c01e88fc9993 0x24ac3d586fe91fb 0x13e4279873a8f57 0x226445a82329997))) (q (q (w 0x333e1a085b6999b 0xe12668c07315d1 0x2542669c31b09ea 0x1754501495182a6) (w 0x7bc0fa86949407 0x335e067825899ab 0x323266cc50f0c25 0x4d2646c81902d2)) (q (w 0x178c0e081c3002e 0x9743ef40178bba 0x178e2738c84826b 0x1f9a66dc07d03a9) (w 0x15a416e4cdd96ae 0x39457145698b32 0x2ee65dc845e95c7 0x2faa66fc1db145d)))) (q (q (q (w 0x81416e416182c2 0x1a525f5c29f0b92 0x1d12670c1f703e2 0xd6c2644ce38d1a) (w 0x339e078886699cb 0xa02674c3a10c55 0x8146634ceb81e2 0x151413a858299db)) (q (w 0x27de2e289f699df 0x21b2678c2a10501 0x29da679c23b0472 0x246253bc7470baa) (w 0xb7a48cc5d5040a 0x8143a38cf58baa 0x33e62e982e099ef 0x18aa535c5d514d5))) (q (q (w 0x13bc3a64bc5978a 0x33f626d869499f7 0xe4a67fc20511f5 0x33f259fc7b5167e) (w 0x49c6354cfd9782 0x340e0f18a2e9a03 0x1724551c2051545 0xfac4c74d05853e)) (q (w 0x25745c18587131f 0x1d34386875110ea 0x274623b89d09a0f 0x142445c83790625) (w 0x3426279874e9173 0xc4a685c2190129 0x15244824d0d89b2 0x22e61f488b89a1f))))) (q (q (q (q (w 0x19c2251c47d0945 0x27cc327811f06ba 0x1b5c14f8747040a 0x23ca688c7570eaa) (w 0x344e3a98745088e 0x47268ac5690b81 0x1c34119807919d6 0x95c10c86d7053e)) (q (w 0x111c68a4ceb8196 0x33ac35c8d090e8a 0x175406082051476 0x1b5c3ab829f0e8e) (w 0x344412f864f04ba 0x1d1c3aa8d130eaa 0x33ae36b8757053e 0x342613382710d29))) (q (q (w 0x2aca2b1c2ff0ac5 0x2ace284850b09ba 0x2acc1dbc3b717c9 0x1d1c2ea8aa297cb) (w 0x2a8e36b8757053e 0x76c52285d51371 0x3043a284471432 0x1d5c14f87470baa)) (q (w 0x28409c4a458dae 0x286102828304fe 0x57c0ea81950d29 0x28ec66782331792) (w 0x9740ed81eb13ea 0x81438682dd145e 0x1d4436b829f0baa 0x1d5c3a38ceb148a)))) (q (q (q (w 0x4e468186b88273 0x29143a887570dae 0x1d5c14f8a768273 0xa7c67b427f8dae) (w 0x28f2141c6d70eae 0xa0c0ed8ccf154a 0x1c343a284471546 0x1d5c14f87470baa)) (q (w 0x291435c8ceb0dae 0xd045d38b148507 0x29160b48b2b04aa 0x299a13fc27f0de1) (w 0x9fc5518d0709ee 0x1d1c2ea80c1040a 0x4e43a98ceb0dae 0x175459b86f10506))) (q (q (w 0x1b5c3ab829f0e8e 0x299a09cc6f10506 0x8fc4f6427f840a 0x208c36b4283975a) (w 0x25ec3a94a778baa 0x2a961a08af09547 0x13bc3a6858b1339 0x162c5518af18e9e)) (q (w 0x175406086d7040a 0x4e437887550e8e 0x24243384b378ea2 0x141c546857917de) (w 0x99c6848ce119fa 0x1b5c102870d04ba 0x22bc2e04ceb8baa 0x21d42778cf78b16)))))) (q (q (q (q (q (w 0x17541028ce1157e 0x33f636b874f0ea2 0x161c2c0898f0d29 0x11e424984a9157e) (w 0x56c0af8753115e 0x2914667874d0b16 0x33ac3a78af119fa 0x3043868751166e)) (q (w 0x263e09c86f10e8e 0x2bc62ea8cff0dad 0x207a59bc5570ea5 0x162c23e4ccf8192) (w 0x2f040b484c519d7 0x1754102843699fb 0x33f467fc4e70dae 0x1d1c06086f10e9e))) (q (q (w 0x1ae44c784fb0272 0x1d1c0608cfe99fb 0x29146758c8c99ff 0x1d3c67f84fb0e1a) (w 0x263c09c86f119fa 0xd3c4ba4c8d8d72 0x1d4a4bac5e5125e 0x8143a6858b14ce)) (q (w 0x139c36b85d514cf 0xeac5014cfd8e9e 0x1f9c2d580770c56 0x11f440c8b570af2) (w 0x74c62b81ab0b16 0x33f40b48af103ae 0x160a501c25d1a12 0x2afc2a584c1069e)))) (q (q (q (w 0x11bc1d283dc95e3 0x86c20a85df08e6 0x68c28c85170b0e 0x14cc25484ad095e) (w 0x57c5d684930d2a 0x1d24385861302b6 0x22bc3a984fb0d26 0x2bc20d1c6d70e9a)) (q (w 0x1d4c23c81a3029e 0x1d1c060874d0b16 0x2f120d1c4e709f6 0x13ec4fa85e519aa) (w 0x2c5404c86628437 0x54c0158335042e 0x184c4f08a91094e 0x291412a821b08fa))) (q (q (w 0x280c0d181691656 0x263c27d8c8d0e9e 0x1754060870d0d72 0x68e09c86f10e8e) (w 0x2a8a10dc18513bd 0x175406082050b16 0x1b5c27987550e8e 0x128426889d0874b)) (q (w 0xf7625b81650a0e 0xee625a83b90a15 0x4e437883a50e9d 0x81467b43a58346) (w 0x17543a686d709ee 0x136c1ee8694895b 0x1b5c41181db179a 0xf763a784b3157e))))) (q (q (q (q (w 0xf244f18d0f17dd 0x127c34a84db1412 0x19c42c5847d13c2 0x12cc55f83dd053a) (w 0x1b5c386874b095a 0xf263a385d50182 0x24621eec1e314ed 0x299a256c6d703c6)) (q (w 0x1cc2257c75109da 0xddc1b880630726 0x16ac2718b0d08a2 0x12e42c18191082a) (w 0x278434a8abf0a96 0xa74338858b08fa 0x1c343a58d0907ba 0x12b4257874f031a))) (q (q (w 0x1d1c2ea83c90ea2 0x184a1eec6d70182 0x162c0e0815b14be 0x1d3c0c683dd02a6) (w 0xf243a884ed03c6 0x1b5c10281a3074a 0x4e437887470baa 0x68e20a84508273)) (q (w 0x9521d2c2050f9d 0x328a1e4c23b0482 0x57c30943dd853e 0x7140ad8612895b) (w 0x138e0338c32895f 0x14663f788a90f15 0x177e3cb84f10e7d 0x1e8a3f7cb470e09)))) (q (q (q (w 0x2ac2454c55b0abe 0x30c61049198326 0x274625b8c44931f 0x1e624efc4f315ad) (w 0x20c59c49f58d56 0x299e03e89109407 0x2f3253bc4470b31 0x11c2551c1b70362)) (q (w 0x105c40a4b0d918a 0x1242c14317862e 0x111c3794049882a 0x205604181d8882f) (w 0x279259cc4e70ec1 0x139c39e49e588fa 0xeac23a4b4789e2 0x18a41cf863688eb))) (q (q (w 0x13dc39c43198632 0x113c2df4bc589f2 0xfbe1f785528b7f 0x1cca646c5c50ee1) (w 0x11bc23984470742 0xfa41a7843299ab 0x142a67bc5830b02 0x33f61da84bf0412)) (q (w 0x33fe0c981ef03a9 0x341e32382d10c85 0x34260fa815f03ad 0x327e0ac800d193d) (w 0x3446101820910dd 0x344e33d84491871 0x2d8268ac3151849 0xc642394b618f06))))))) (q (q (q (q (q (q (w 0x27e622089f89a2f 0x1cf2271c1e109c5 0x188a68cc4f909da 0x1e4268dc6ef00ce) (w 0x1af24fac7a313ea 0x1a2a68ec6f505a2 0x30ba68fc68705a2 0x111c3b04c2f888e)) (q (w 0x111c3164d218f42 0xdd41dd4d238c7a 0x18262eb86089a4b 0x349e3a385d50de1) (w 0x19fa694c2190501 0x3d43374d2b8abe 0x5943094d2d8e66 0x120c23f856e9a5f))) (q (q (w 0xb840ad894c88ff 0x12cc2c34483838a 0x5c60b881c0929b 0x34c617e82f7093d) (w 0x19fa699c47d0941 0x273269ac7630892 0x10643464d379562 0x1d7c20c8d129a73)) (q (w 0xa5c0dc4d138f32 0x34f60be86129a77 0xcda481c9030f31 0x155c39f4d3f8006) (w 0x99411389269a83 0x274610489d09a87 0x15b20a2c2310289 0x154c2c14d45831a)))) (q (q (q (w 0x22a459b87549a8f 0x2cde22387929153 0x352639d84d30e79 0x17ea6a5c44908c1) (w 0x353600680070022 0x22bc3a6855f0f1d 0x34ae6958670915f 0x17da6a7c2d105bd)) (q (w 0x354600680070022 0x1d7a401c17b1005 0x22ba6a9c79b088e 0x25726aacbcd0b16) (w 0x157c5da4d578a8a 0x35662a28580976b 0x17026adcc210de5 0x11e45f04d5d8fd6))) (q (q (w 0x358622486689abf 0x2e526b1c1b70a0d 0x6a464f4d6580c6 0x237e46f82ea9acf) (w 0x1e6c3ca85a90f31 0x1b9c0c687989ad3 0xaf415c8c549ad7 0x1a0457f87649adb)) (q (w 0x2bfe37387990f4e 0x2c3628483991619 0x35be2e885c70f41 0x35c6371818d0f29) (w 0x17fa6b9c0f50eb1 0x17fe39a862f00ce 0x27226bac0cb04b1 0x54c10849c982b2))))) (q (q (q (q (w 0x15743c54d77829e 0x35ee2ad87409af3 0x1d3a6bec3ad0a11 0x8041754d7f9a26) (w 0x2dae0088b6a9b03 0x1d026a8c77f1aa1 0x2daa6c1c64d0846 0x108c3734b6b8eb6)) (q (w 0x18ec21186189b0b 0x11bc2388d830742 0x361e13386069b07 0x362633084230f4d) (w 0x314a6c2cd850c89 0x314e239846f088e 0x348669184d71a41 0x111c6c44d8b88de))) (q (q (w 0x106c3ab4d8d9b06 0x363462946618cc2 0x35fe2798d7e9b1b 0x31aa6c7c8c511e5) (w 0x35ec3984d91918a 0x1d142b0875c9af7 0x1d5c2b087929b27 0x365e20d86569b2b)) (q (w 0x36663b2855b0e89 0x184a6cdc5c316c1 0x35242cd4d9d8792 0x105c3824d9f8e86) (w 0x36862a68432882f 0x1e4a6d1cb3d10dd 0x103a6d2c75d1142 0xb45914da787d6)))) (q (q (q (w 0x11826d4c2590826 0x2ef466a4dab888e 0x360c6c68d230ece 0x14b442f8a1099ab) (w 0x126429845218a42 0x15dc24f44998b02 0x126c5fc485f881a 0x126428f885f0812)) (q (w 0x1266290825717e2 0x217e1288409094d 0x9646c6c49b0825 0x148c508858110be) (w 0x126629084990a56 0x14861008d6305d5 0x160242fc3eb0a61 0x27dc31d4d639806))) (q (q (w 0x36242118bbd0f82 0x742084dad81c2 0x36c61ba84549b5f 0x2d1456385290fa5) (w 0x14a62468993065a 0x36ce36f85590dcd 0xcc4c383510821 0x36d61868434930f)) (q (w 0x36de06b80df0285 0x366e3568d9b18a9 0x36e62ab85590f1d 0x178a6ddc55d0f45) (w 0x155c31d45e38aba 0x9b44c285ec9b7b 0x1cfc1d086389b7f 0x63427981c09b83)))))) (q (q (q (q (q (w 0x338a6e1c6d70e9e 0x36ba671c7571816 0x17026d7c32d168a 0x6343cd4dc59b72) (w 0x2a2c3e94dc78dd2 0x12341968b45003a 0x1e642f1879e803b 0x1b9c3d387a30f22)) (q (w 0x2aa40b68c148bc7 0x2a2e2468dae8fa7 0x2aa45aa8c591669 0x2aa40168b3496ab) (w 0x53c6974c5994da 0x271618a89c49a5f 0x9b445989071a6d 0x36e46dd87909a6f))) (q (q (w 0x11f45458ce29b5f 0x338e6d785c09517 0xbac0a78165075d 0x32526ddc269040e) (w 0xeba64ac269029e 0x155c3cf4dc982fa 0x35066a087409b97 0x1e746e6c55d0f19)) (q (w 0x1ce42ae873e9b9f 0x1d146d587509ba3 0x134c2238c289ba7 0x375619684109853) (w 0x328a6c0c2bd1b01 0x1c5694dd7831a 0x2692569c00d02b2 0x317411f85ab09fe)))) (q (q (q (w 0x32a42e04dd98572 0x104c1a284349bb7 0x15045d64ddd881e 0x25161b389448a83) (w 0x232e37388cb0dbd 0x9544e6817705d5 0x24e417c87d89bbf 0x144c1ea4de1865a)) (q (w 0x8ba289c0b51806 0x5f40b789cd000a 0x2fe42c1854b0c26 0x2d0e5a186d89bc7) (w 0xb1e48682c70aa1 0x2e0a6f2c26d0931 0x379e0a68207096e 0x34da6f4cd3d0a19))) (q (q (w 0x10244b84deb992a 0x6342d849718056 0x37b66b881c08b63 0x12cc5fc80e71b7d) (w 0x37c64bd87a49bdf 0x103a6f9c4b317f1 0x3444938df58a5a 0x35dc1238aa69bef)) (q (w 0x71424783849bf3 0x7960f284f70b82 0x123e45989ed0c25 0x184a6fdc02d02dd) (w 0x1d8a63ac9cd18ea 0x6042504dfd8892 0x19dc6a64dff82ca 0x274c2a184328cef))))) (q (q (q (q (w 0x35366f9895d1bca 0x14b443783111bb9 0x379606e8257044e 0x964290852d1b19) (w 0x379606e8de504ae 0x3794700c1231b21 0x1d3a6f2cd4d1bce 0x2c326f3c78b0ac2)) (q (w 0x368c1008aa7036e 0x48c41c82270aca 0x117a586cde50376 0x5bc0018b99020a) (w 0x28ec1fa80dd04b2 0x32a40dd8b0d086e 0x23fa586cde50246 0x106c4d448ff829a))) (q (q (w 0x1ba422789fa9c07 0x80417581b70cce 0x23fc51d820516d2 0x6ec0918839044e) (w 0x20e411388ff161a 0x23fe0dd8de50246 0x8bc0058a971315 0xfac204843293f7)) (q (w 0x9dc4e98dbf161b 0x11f46f984b312ba 0x23fe47f859096d3 0x18843738abd0dc5) (w 0x106c3a84de58c8a 0xeac33e4e058cb6 0xe5418c4e078c36 0x30643a74e098732)))) (q (q (q (w 0x126c70484709c17 0x148c12b82550232 0x362c20a89830b06 0x48c47f8499118a) (w 0x364406e85288933 0x3746fa82569c13 0x382468b84151816 0x126609188ff0932)) (q (w 0x188433385890dc5 0x1d422c4c2050dd2 0x19c26fac78d0ac2 0x1b5a706c6790ac2) (w 0x160a707c6450836 0x20e468b84150a46 0x26c47034d178376 0x1fa43d04e1188e6))) (q (q (w 0x381a3f4ce110c7a 0x19c2234c46911de 0x113c31fc63f0836 0x160c299846908e2) (w 0x1fa420a86611c1e 0x253c41b816e88d3 0x37412c8bad1806 0x89c47f8d1708d2)) (q (w 0x12640dd81231072 0x1fa660587e888d3 0x18f46e3890b0f41 0x2ef241bc1bb0f72) (w 0x2eec20783bf1786 0x20dc6f28e11082a 0x1fa406e825902b6 0x126409188ff08d2)))))))) (q (q (q (q (q (q (q (w 0x11a647f81230b12 0x9646df85131b19 0x383a24cc0dd04ae 0x160c299863f11de) (w 0x126452b84150cc2 0x126609188c508d2 0x20e46bb823b05d5 0x1602289cce3091e)) (q (w 0x1b8a2c4c5ed1bf2 0x1ba431086670b7e 0xeac61b463f840a 0x384431e87a70f42) (w 0x10441968d82906f 0x2eec605844f01ba 0x126441b84151b12 0x22f428988ff0246))) (q (q (w 0x23fc23481230c7e 0x16da234c1290376 0x23ca24ccbfb02da 0x20ac2fd8605089e) (w 0x49c23445138bea 0x18fe465864488d3 0x11a4135826d1c01 0x217a465c0dd106f)) (q (w 0x96c2098ddd093a 0x224c11683cf15be 0x48c136826b1b22 0x17ea24ec8cb08d2) (w 0x1904302882b11b6 0x12740b7825b045a 0x48c134826d0376 0x1276465846904d6)))) (q (q (q (w 0x335442fc07b123d 0xba4135826d18ee 0x20dc24e88cb08d2 0xba44dc850a91b7) (w 0x231446582690f8e 0x11a4136883711b6 0x382466a48378246 0x11a4135812304da)) (q (w 0x14b459148db906e 0x23fe2ac879891df 0x362c6c48cf11775 0x23bc03d85eb01e2) (w 0x96c10c863f0fd2 0x127441b88db02de 0x9b412e81bb1196 0x11a4135812304d2))) (q (q (w 0xc0408a98893b 0x127406c8cd5000a 0x48c234826d04d6 0x265437344698252) (w 0x81432286e90dca 0x11a62348590893b 0x1f4c52c80b31419 0x37420783f51556)) (q (w 0x93c44881488fa7 0x2da46f547e981a6 0xc8434b483784da 0x34c06185f502e6) (w 0x18ec03387409197 0x23be65a863891b7 0x195462a8a0f0479 0x242e08189b68cab))))) (q (q (q (q (w 0x163c093883718d5 0x48c23488c50376 0xc441ea8ddc932b 0x2d2c12b8c930452) (w 0x10441968cd49373 0x265406e846f082a 0x49c41b8123118a 0x2a660dd84690b1e)) (q (w 0x2b920c3c18705a5 0x37438b42d38b16 0x1eae0dd87aa8e2f 0xa12572c0cb1939) (w 0x81416a4285840a 0x2d2e0078c8285ab 0x334a3f8c3f50fe1 0x11941bf446788ce))) (q (q (w 0x2616133898486ff 0x27da469c55b11a5 0xb443dd49f788ba 0x2f0e2d48c948f77) (w 0x31c2453cc77114d 0x90462d4c7181ba 0x138e27c84e298b7 0x22723f4c0d90fd1)) (q (w 0x15844fe489d98ee 0x15ce2e6857293fb 0xb6a641c4f90385 0x55455942db85a2) (w 0x2f960aa8be49567 0x2392190c45d0641 0x9b42f6445d89e6 0x118e2af84628bdb)))) (q (q (q (w 0x282a4f6c8b313d9 0x11941c34a0b89e2 0x15a62d68568992b 0x17fa141c8b30505) (w 0x4c5a545ff840a 0x29de2e38a769697 0x29aa232c4651601 0x31dc45c4a6b840a)) (q (w 0x2c061018be49173 0x37aa2b4c5b90ad1 0x2a6241bc8371bde 0xc245d94a998252) (w 0x2e64103816e9767 0xa44144811d05d6 0x17025f2c25904ae 0x3746548be5011a))) (q (q (w 0x20dc54c8daf132a 0x26560dd84690b1e 0x2b9422f841b1195 0x3645c54a9981b2) (w 0x48c4628d009717 0xeac2698634993b 0x284429984710b2a 0x11bc20a86611c0a)) (q (w 0x23144ca81270252 0x1c2a64ecc9d0246 0x32d61778725184a 0x31aa669c00d0931) (w 0x1ec66a4c6b8196 0x2d2c2f58b99027a 0x964093812907ea 0x335606e82570452)))))) (q (q (q (q (q (w 0x33545e7c0dd179d 0x37412c82570452 0x27b424d845699ab 0x88c1148cd50b12) (w 0x4a406e825704b2 0x11c0dc8d9a99ab 0x13841b48c15007a 0x3741fa8a1708ae)) (q (w 0x2a2c4b243698bd6 0x140058229010e 0x17ac1b483f50376 0x234131826901ba) (w 0xda60dd88bd04da 0x96c1468a211b35 0x40c0808bcf142e 0x3740dd88bd06d2))) (q (q (w 0x9a409381290246 0x9b404682e904c6 0x11a40dd8cd505ca 0x2c421b4cc9d132a) (w 0xda24caca71004e 0x186a1b4c4690b1e 0x1f8426b862d0892 0x6bc64f446988de)) (q (w 0x207c5b885f48c37 0x40c078885d197a 0x2c462c683689517 0x2d8433b8c4116e5) (w 0x1d7a5b8cb6b0d2a 0x11243ae8763194a 0x6346894c9d9982 0x2d0c10281c11b86)))) (q (q (q (w 0x22f4309815b08de 0x32960ed81bb1aee 0xe540e2856f11b5 0x14cc24d811902b6) (w 0x8144e6825704aa 0x11045a18dd90b56 0x13fc2818d7f08de 0x81c4d28b710952)) (q (w 0x2c440dd8ca51b02 0x302c09481231152 0xda417581db024e 0x288e1028a228adf) (w 0xe646f484d11939 0x302c23784731686 0x11a4173847d1346 0x49c605856f0572))) (q (q (w 0xda458881230252 0xae40918b1116e2 0x15be1b4856f057a 0x2dc464ec4db0a11) (w 0xba423484730732 0xda42b7826904c6 0x302c09481231622 0x48c234456f824e)) (q (w 0x10542344b718252 0x9b40918d2f1bc6 0x334a234c5a90252 0x2dc2652c159180e) (w 0x32f61b4856f0b52 0x383c102892d1c15 0xaf417581db197a 0x184c63a815b194a))))) (q (q (q (q (w 0x22f4093826d1166 0x2c442b784690b52 0x3172234c1bb06d2 0x11a4496c2b91aee) (w 0x15bc2d481bb0252 0x11a61b4858b06d2 0x262a2b7c1a90339 0x2c05880b51326)) (q (w 0x77c5de498b845e 0x2eec6c2840f077e 0x48c06e8b71082a 0xda4234858d024e) (w 0x53c1348d3c9623 0x30046d44b718f8e 0x2dc44d24bbb84ae 0x2c445b8c58b0b1a))) (q (q (w 0x2ef61b4846901ba 0x217c4c98b490fa5 0xa4c2084c0181ba 0x32946ec8617142e) (w 0x95c6c08259180e 0x36ec093812301ba 0xa4e4d284870b16 0x185c2088b490825)) (q (w 0xa4c131898b04b6 0x162c4d28aab16a2 0x6ec588858d177a 0xfd45a580dd06d2) (w 0xa4e093812908d2 0x31d40bb85a1154d 0x8bc002898b175a 0x95c1fa8b4b0b1a)))) (q (q (q (w 0x24b406e826d04b2 0xa4c2c581290b52 0xa4e23483690376 0x172a1b4c4d30edd) (w 0x19c2cb808b0212 0x18bc39a86a31416 0x134c29a81bb0f52 0x4262768cc48117)) (q (w 0x131a234cc7b0e69 0x1dbc3ac88c50786 0x1ddc3b985350e8e 0x1dd41498123098f) (w 0x328a2cbc293108e 0x63415085cb9ae6 0x163c3b786db1317 0x48c33a87770b2e))) (q (q (w 0x331436d45978526 0x211c0dd88c30b1a 0x124a2cbc2930b2e 0x6fe23c84cb037e) (w 0x105421988c708c5 0x10e429989810b06 0x1d6446283c30b2a 0x17040df876d0972)) (q (w 0x1dc42c484d30952 0x1ddc3a3826d106e 0x1dbc0dd88c30ee6 0x2da43b844638526) (w 0x15b410c87a91072 0x1b6c150818d012a 0x4a4093867508c6 0x1ddc2cb826d0246))))))) (q (q (q (w 0xa4c3b781bb1186 0x184c10285b088c7 0x9b43b7858d0db6 0x1dc43d4892d09da) (w 0x6ec2cb84630b52 0x20e2231c1290526 0x2543b882191a9a 0xa8413681bb0212)) (q (w 0xa4c36d87770cea 0x163c3b78123024e 0x162c149859708c6 0x1ea42b6410988c6) (w 0x19d46a682a10ee2 0x6340918129024e 0x6ec2c786db0ede 0x1db42c5877704da))) (q (q (w 0x16d42af85610ee6 0x165c14987470212 0x134c0df85c08213 0x331437441bf89da) (w 0x124e5fa86d688c7 0x199a265c0f50d05 0x1dda2c4c6d90896 0x16563ba87731b1e)) (w 0x17b22cbc2631b35 0x2dca41bc14f0302 0x41ccd51190a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,95663820357678),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,149741191130553662249109534473439156699170),(12,1121523315976560841),(14,74962330121229603585056975),(16,109412682498185),(26,941362284558745737),(29,118761685926041),(36,75262421204317775162130482),(45,9334975834338937225364),(46,39216363952735839507381492535377657994),(47,918845935957803149),(50,3800452661534907310087),(55,792729752825897095),(56,7933036814230610911367),(69,2297172778863642542023096310209708934211952669),(70,14429921343),(74,481918149437308975),(80,282280554316432100968563556392),(81,127005942292615),(92,7969952806079227412616),(96,95),(114,12416393279),(118,5050852365374812762992500056113287),(132,963876431720071215),(149,869297544769167533),(154,101712409403439),(155,10994736874783114616842),(156,117660630597718),(157,531485236149411875),(158,873790146729820294),(159,873792345753075846),(160,873796743799586950),(161,124804368777350),(162,122108185952827929656680482),(163,873791246241448070),(164,873793445264703622),(165,873797843311214726),(172,107214464712872),(174,6612357715470792692375182931247176),(176,1121523315976298665),(183,1035923583082487942),(184,33247747692399012482465833),(185,10134569046),(195,128103306305670),(200,9335079443521531822237),(205,102266259734699),(206,95669055742090),(207,102266125508746),(208,102266259726474),(209,119304595710031),(211,131957301878956),(223,21270183525947720483373674835867320367),(239,436899197137412125),(242,21269940099887927406602969670811262990),(258,516155),(265,1080969475564880016),(266,6973711534159075524758),(269,127008761127081),(271,2028448957264014187374941410058258),(272,4464634545523806371905),(279,1089973376486105234),(281,873799494524878986),(282,921064870356481043704182374482),(283,58034195302167282692325440),(286,4464634536725028732953),(292,8486344542704291176582),(311,1139516820946280621),(315,1121528813870399686),(318,2393609092689340831520927024373787),(319,4722884457306845331515),(320,32989308665882),(321,623997044361407791257462661287),(322,32438948806682),(325,118207299068047),(329,869265103337013295),(355,9150688575523980214422),(356,1121502422638133421),(358,7084360467906450227263),(359,9298023757610624966720),(361,133606837706953),(362,213859307085870),(365,4722659249834531618863),(383,14794739153262386675778),(395,4353868498393367126038),(396,1080977169931051089),(400,4243188036150737166358),(401,563003285842771994),(402,12175328513094859710474),(410,963883583378350214),(411,1035941177416278150),(412,69521130771167260737863874),(415,1135039612819472587),(416,96768768655499),(420,4612122903329330552849),(422,136903225057464),(427,2028466290842674116885172300431366),(428,56523739179593322934091839),(430,562985691710423069),(431,102814606057614),(432,1026942225236975816),(434,13826097355),(435,13691871370),(436,68727060930656),(439,569519219118951960798557651078),(447,481935193277063238),(466,4722897969754994884667),(471,1089975026021990566),(473,8412670175645416308881),(475,8892357580805304238225),(476,1085494517279621265),(482,2028466291749516060052333485178886),(484,12685058214),(488,133055269994707),(489,117661972979858),(490,133055135768722),(491,133055269986450),(494,562985691508981786),(495,118761685926035),(503,1135041811104358579),(508,8966153550553823953064),(515,14564352151),(523,1135012665723953216),(533,8412692696941886718105),(536,9187505488733100589209),(539,74961887282221611609735230),(543,409875400350056474),(552,62128917250127),(555,968382784086392978),(556,16913244316),(557,932353984919879819),(558,3947882487389488463886),(559,84671925928022),(560,62128917282895),(561,76169189401045987903783006),(562,481935743771074586),(563,463918595744325646),(564,7600576528956774875223),(565,7342335619424651501590),(566,13761568335255637671942),(570,4612194978517769453585),(573,33249002093520070249930790),(574,1982691),(575,576527280676577368),(576,13429788193594314162220),(577,371420701470418214883290374158),(583,623997044361407791257596919988),(585,9150548933144977547322),(586,72543556027690973073178768),(587,463924642387058726),(588,1040438178899705994),(590,623996742129709650333498073144),(593,1089998668676251814),(594,127558852665479),(598,8929061902373264679081),(599,4908803693395547429627021853319182),(600,4612217503662865915966),(608,1080992019110232232),(609,623996742093045888653330841768),(610,9150666051479267508390),(611,5111766447782522380948697403621470),(613,9297861642867312123931),(618,9150368735829206351897),(619,508960090515767313),(624,138554573168844),(625,355820107844632593),(626,9298244508218461757648),(648,4243215057748501389391),(649,5111781311525474623888540631310396),(650,136905506881717),(652,16108011631),(653,14564319433),(656,1085495066498629805),(660,74962367014717750265897110),(663,4612231007314452668445),(669,864749957629435968),(670,297140974714950986839901093940),(671,72846267160992591470190726),(672,76473745663680668939780263),(675,8966135550450710519986),(680,1117027414004367540),(681,1135041810500378803),(682,1135043461982658745),(689,19940833825797732897540601842516951106),(692,4612231019409416134716),(694,55614646256217574594699306),(695,97318457401482),(696,842269348727054478),(697,4464643554371925901368),(698,8855306447427124691112),(708,837755300987248698),(714,9298276038908578627644),(715,41875712504027872121725539000806785086),(724,139104932995265),(728,50476711734526233094258735),(731,106664977285258),(733,1135039611141693582),(735,4612194978515822813201),(737,4612231017211601076286),(741,432378553536167965),(747,14351864145614343323654),(748,8486466158039661658246),(749,1135041812513890484),(750,14315123789751604543522),(751,133054732320879),(752,3187015),(753,623996742129952887600302719070),(754,1139547611231617208),(755,14942313105852063088706),(756,2711851),(757,14429667470),(758,9298280542513307066548),(759,80273610948675),(760,1035908187906162790),(761,873797843646759046),(762,1089951383434608754),(763,1080944184179867760),(764,1121523863249158325),(765,702641815480746012),(766,950311204596441162),(767,62264992854384571494826031),(768,282280555275775397087943393298),(769,60151143607025246289788950),(770,1116972981198831736),(771,1139547609419415733),(772,13466420430076284846086),(773,828761848379785363),(774,941365585509941441),(775,80273610948714),(777,1089973376754548902),(778,1884387),(779,136355079839911),(781,1067478468093370536),(782,4612167936026263920666),(787,117655865139280),(792,873794545111908490),(799,614090803521065521106926387256),(800,684627416971264024),(810,41875712504023942633178422344065474616),(816,9298122867041077305433),(817,7896143326083057836171),(822,118207299010694),(827,810742502202245148),(835,783706608773414958),(836,837749804301860922),(837,864771402066083904),(838,68725987041368),(839,121510397894802),(840,927821796849270862),(842,963869287847886934),(843,80273610948698),(845,80273610948704),(846,64080595611984007657504902),(847,517964540790104090),(848,4464621029226963206169),(849,927820695659610193),(851,3948067152569081397327),(853,4722884455657577889854),(854,1135006073687965820),(907,14429863999),(980,783705507583754289),(981,1080969473349263407),(982,623997044324460250020454170818),(983,508960089509019718),(984,126457662546031),(985,1026942225639678146),(986,113813011112078),(987,4464607518978239905862),(988,131956831797359),(989,576496490189807633),(990,1117019159009239136),(991,1117019161626460249),(992,1117024659184681049),(993,52780517941291),(994,1117012018828288152),(995,9150634525731381903510),(996,4722911454162846089241),(997,8855473062466563088465),(998,8486304010308785717382),(999,4722897969754994884670),(1000,55617155274648418786271330),(1001,599232802450168613914685866122),(1002,972895730972352647),(1003,1026940026280878283),(1004,68916778559838786648817806),(1005,4243165518152532975645),(1006,517964540790104138),(1007,62126769504303),(1008,1080949679992873053),(1009,8855139778499468304443),(1010,114363101986887),(1011,8523413693231168536710),(1012,1040433230359224458),(1013,105565599940671),(1014,126458199482487),(1015,1135012665723912256),(1016,118210050506886),(1017,136354878636151),(1018,127007553347719),(1019,118209245298823),(1020,33249407921889691860066318),(1021,102266258858047),(1022,138548934877277),(1023,74962256289185971424395310),(1024,9187577559522083479729),(1025,126455515504777),(1026,517963990765748250),(1027,34156212980577554080808998),(1028,132506722082992),(1029,109962371203209),(1030,118211527385238),(1031,36574359983911165934223398),(1032,4464621031426389229606),(1033,38690090871220856651710520),(1034,932341341542989959),(1035,576529476142719032),(1036,127558852821167),(1037,68311392898444387619962926),(1038,1121523864993988761),(1039,963850593868234838),(1040,9297816617319285096494),(1041,576496490458341424),(1042,105565599572026),(1043,16913006721),(1044,12885958746),(1045,1134987379708313724),(1046,1040449725382910154),(1047,75264155684704447117074579),(1048,1121528813870399654),(1049,657604169670852686),(1050,8523413690482456576143),(1051,9298280542510689689769),(1052,4868238872979023382502736525115486),(1053,1135043459901522039),(1054,792729753295634571),(1055,127005539819670),(1056,1121530462063755417),(1057,576949579437753854169768378502),(1058,97866602373255),(1059,136353804116064),(1060,136901144289430),(1061,53332488683585),(1062,9298028306845622304814),(1063,113811266068650),(1064,14315123807345938333762),(1065,1117010367815278650),(1066,62871780364736984255660168),(1067,864771402401169472),(1068,78624410157102),(1069,7895638857495125418006),(1070,102814740168794),(1071,8523422700980246069387),(1072,96217603424395),(1073,102816082477195),(1074,14430003350),(1075,113811198787734),(1076,1117025761380720704),(1077,1089988770453708864),(1078,1085473625686343855),(1079,1026919683100868776),(1080,9298028305192797995054),(1081,1139547611231748312),(1082,9187528005075795230806),(1083,16644055165),(1084,16644055153),(1085,16644571265),(1086,1035945575462789254),(1087,127558852591791),(1088,127005338452110),(1089,576514084523606095),(1090,1089997560506671187),(1091,1134992872366907451),(1092,8486340029205837258813),(1093,8929061886975671803965),(1094,842269348726947979),(1095,9297942725251046023214),(1096,15503745190),(1097,968356393055764614),(1098,63228831621216),(1099,5111766427230119391721749702434842),(1100,102816149790859),(1101,932347939015483531),(1102,72846340956976084891861126),(1103,1085495067303862445),(1104,576529478290464856),(1105,68915893012529460567990440),(1106,972895731307430035),(1107,9150670557827942449320),(1108,136355683942519),(1109,134702658117778),(1110,106114617516174),(1111,133056343752823),(1112,16644964481),(1113,16711983288),(1114,12550865043),(1115,102816686481555),(1116,8892326058356624605360),(1117,8855414550312466382990),(1118,16107552879),(1119,1117010367009726510),(1120,7449870383),(1121,11677851744),(1122,16912711773),(1123,131955691233424),(1124,38690238458686994794610744),(1125,8928904251094451601496),(1126,1040445877024571527),(1127,4353940568632795340862),(1128,596757225045801650684908077250),(1129,4722911482202070384665),(1130,4612194985665601749034),(1131,102265051635847),(1132,7084382987553988771984),(1133,9150512881256066572303),(1134,436899197540114461),(1135,477901681466575922854413811726),(1136,138554371571884),(1137,4722929492202868924445),(1138,33249407921889691792883726),(1139,14832722058),(1140,133603213492374),(1141,6530642832140206915598),(1142,69521130766659259036942470),(1143,8929151952371149299727),(1144,563012083009683516),(1145,563016481593065532),(1146,1103452285839441980),(1147,101167217819795),(1148,5050916748227246663339448310677564),(1149,797207507151339576),(1150,584376614251204040031361687691),(1151,136347428667495),(1152,76171218835662161023672476),(1153,1116994973847191595),(1154,8892357580805304344770),(1155,1121528811319943341),(1156,4722659250934244638749),(1157,113812004061323),(1158,1117027414004408500),(1159,103915594293390),(1160,96218677321870),(1161,132504104698025),(1162,1085497268072218825),(1163,508960090381549585),(1164,8412557569159909957800),(1165,1035947225669755014),(1166,6899870498724380786823),(1167,8523422700980246069390),(1168,4280162597888548397106),(1169,9298248997517256466510),(1170,113809252540462),(1171,118209849475225),(1172,1080959577744744497),(1173,1080943079768596527),(1174,9335133471322622247056),(1175,1139547611231748280),(1176,53332488683583),(1177,1121528814205788361),(1178,972895730905194646),(1179,936862535235461255),(1180,1040449725315760270),(1181,7084252354570109820987),(1182,37783396492999085888364600),(1183,118211594215559),(1184,1026942225639629000),(1185,114363102478511),(1186,7674777891947433508999),(1187,792729752087675019),(1188,8855301946026721869968),(1189,74962293209726508034818248),(1190,1121528813870317752),(1191,968389382498336903),(1192,1116998273120706712),(1193,1067423488820543580),(1194,7084387452663326171179),(1195,4612208489314705178653),(1196,5111783787408652626005325860470984),(1197,33248374904215516744073233),(1198,1121530463808970936),(1199,1135044011469701289),(1200,113813011087535),(1201,1035929630799093894),(1202,1035925782508257414),(1203,11946737721),(1204,74958714018885524687282239),(1205,4722929492202801815581),(1206,4612194984015260295197),(1207,138551351058529),(1208,119310837670039),(1209,576496490391142429),(1210,76473745663680668939780273),(1211,136905573990569),(1212,118211594494102),(1213,4722911481653858385982),(1214,12349513875),(1215,4612217503663067455550),(1216,113256879095883),(1217,1044952773643403353),(1218,136904768397462),(1219,64986588856281901023961222),(1220,1121528813870252208),(1221,4612167956368034488349),(1222,4058765635258407313450),(1223,680106771759169623),(1224,3948026620722459328591),(1225,1040449725517127830),(1226,8929192488068478787719),(1227,114363102093451),(1228,4722911478904609554494),(1229,114363102445713),(1230,8929309626193575100591),(1231,33249039131134402605752334),(1232,623974373828914044696697208878),(1233,132506655146153),(1234,139104396050625),(1235,4722929486155689451608),(1236,436897547668676625),(1237,52593586392043681974181934),(1238,1035925232752582790),(1239,4612231017210325729309),(1240,4722929486155689426973),(1241,1085495067303846033),(1242,950344740036640859),(1243,113809789468811),(1244,41210976809213398098865900679595229334),(1245,9187577559523492823249),(1246,1103448435065348152),(1247,1085489020191482032),(1248,7195099482442733838508),(1249,114363102478471),(1250,118207566995527),(1251,69521204589668203077222534),(1252,1026921882191233192),(1253,69521204589670402503540930),(1254,1035929081311772840),(1255,1044962122311327951),(1256,1085494517682217105),(1257,1135039612752437449),(1258,563003285842837578),(1259,97318121816214),(1260,9187577558970179903638),(1261,116010826219667),(1262,1121523315976634537),(1263,38689869460741929801596975),(1264,136904701657257),(1265,70126220951341723301773506),(1266,1089998117309563015),(1267,1121530463808970968),(1268,698109625463693394),(1269,1080992019110232231),(1270,623997044361407791257462669479),(1271,9150553451042149302470),(1272,1135039060446134318),(1273,4464548950739855573017),(1274,74962330076136975347990590),(1275,563012082338586641),(1276,995414823251222622),(1277,40213325529249014481999689100739870854),(1278,3948071662766516789327),(1279,3468402267055859392541),(1280,8966153550553823977646),(1281,1040445325188653191),(1282,106115221553213),(1283,1040450275608510671),(1284,1121528814205984976),(1286,62266099870727869073277062),(1287,76171477310752275358351477),(1288,136905573990593),(1289,436899747497394202),(1290,1035929081311797422),(1292,563003284097818672),(1293,3948026620172099510298),(1294,626472622171585122908373622984),(1295,4722897966455654572094),(1296,41875550150666088433361839619449159818),(1297,9150422815862736822335),(1298,114363102494918),(1299,127008761307271),(1300,1135039612819472588),(1301,9187573055923462799573),(1302,4624869764775942602002249773301894),(1303,68723839295536),(1304,124806650757288),(1305,116009685147786),(1306,8412584591307564245134),(1307,37783396492999086156800060),(1308,12349489299),(1309,16308961427),(1310,9187577558970179903655),(1311,76171514199764864455123152),(1312,8486479672687237652682),(1313,10335969422),(1314,1040438178899951791),(1315,133603548201018),(1316,8486466158589753491595),(1317,69521130771167260804972683),(1318,69521130771167260872081602),(1319,95667646185518),(1320,7895990143215137570841),(1321,14497276102),(1322,7158129430351393734795),(1323,9297861645066738319448),(1324,1040450275608486035),(1325,4612231017211802476632),(1326,4243246592293017018442),(1327,833236304170303536),(1328,4722929496600848326685),(1329,9297942706013082640430),(1330,133055471313042),(1331,932341341543014539),(1332,118761685434451),(1333,436884901942657053),(1334,126457998590099),(1335,1089997567889662126),(1336,118211594018951),(1337,14497276114),(1338,14497275975),(1339,563013731606028348),(1340,118207835914375),(1341,977397680794960023),(1342,34760676084064395415216207),(1343,1085495067505270953),(1344,972895730904776839),(1345,563003285842886721),(1346,65289926782530619156545607),(1347,3579091738698311016477),(1348,599232500218713724553526886600),(1349,599227663445258366043215151201),(1350,132506990485680),(1351,1085494518957662409),(1352,127008761258150),(1353,127008090284167),(1354,4612122919274195460125),(1355,12349300883),(1356,73145694363981385931956318),(1357,4722803383716654219293),(1358,133603213639846),(1359,4058765631409378418702),(1360,563003286044147741),(1361,1121528813870096557),(1362,837766299459616934),(1363,136902151209136),(1364,1089973375546343570),(1365,133056410632327),(1366,1121523315238314134),(1367,534855082416361340200658010191),(1368,1026923531391565992),(1369,75264524556531677361733805),(1370,9187505488733838868674),(1371,8412683685340961161351),(1372,70126220951343373106135234),(1373,9298280542513911234761),(1374,4464621025928226742289),(1375,139104932921525),(1376,102815478497427),(1377,136905573990581),(1378,136904768684201),(1379,118211393167510),(1380,7084346957107501006992),(1381,8596714223584733315110),(1382,9335174029561080512725),(1383,4612194984015327404061),(1384,9039931532844889342146),(1385,1026919682631073959),(1386,9187564044322335940742),(1387,4722884457306241294398),(1388,1121529362552316105),(1389,936862535503929483),(1390,576514084456497177),(1391,133605160050835),(1392,9187564043225576104141),(1393,11946631231),(1394,10134568984),(1395,4722875425365827223599),(1396,1085463728873414798),(1397,292188609947429303471884066854),(1398,1085463729074946190),(1399,837765749099577482),(1400,76473745650164369412497576),(1401,1044962122311000233),(1402,114363102445743),(1403,932356736584630410),(1404,74962256289192568494178360),(1405,1040428282691272873),(1406,1085497266528559277),(1407,9298276008122253246511),(1408,9187564032778806075537),(1409,9150670557827942441133),(1410,6161707950666083065870),(1411,1022377595733884970),(1412,7969961822627082592394),(1413,4058765635257266298927),(1414,9039881987201338376343),(1415,864793943195304000),(1417,8929192519404828639367),(1418,873796744135131270),(1419,932353986262057098),(1420,968391031765778567),(1421,7711671320714378879023),(1422,35667554925223303646330918),(1423,914291204677189674),(1424,837765749099683982),(1425,8486470663288824971398),(1426,1117012018828214457),(1427,563012080190840849),(1428,837765747488931975),(1429,127005942472854),(1430,7158124910807975280774),(1431,13893132463),(1432,58035302341040122541260863),(1433,1040455773166624934),(1434,73148498426724169733521542),(1435,9298194897145512566875),(1436,131948845293658),(1437,75263602093181567148851260),(1438,15369437304),(1439,8855432564711244300430),(1440,131949784858712),(1441,102265051127866),(1442,125908511481958),(1443,131955220668523),(1445,1597526),(1446,74962293209725405033259175),(1447,8966153543404716449926),(1449,8486470663288824971407),(1450,599232499923529776281020448914),(1451,127008760782983),(1452,481939042305957930),(1453,972895729025728659),(1454,9298248963432396005392),(1455,8929021365024385925136),(1456,1089970077414260850),(1457,8412584591307564245127),(1458,564559297937638673671957897362),(1459,57128607958316401283940490),(1461,98967590600794),(1462,8412526042313250930856),(1463,436899746691932177),(1464,76473708761179823701237910),(1465,837768498281513018),(1466,576522881220673615),(1467,96218677100679),(1468,8412526040113757872262),(1469,864790096045736000),(1470,58035339234529919429312576),(1471,72844938756707061037490322),(1472,864787345521631296),(1473,1135039612819210412),(1474,101167016566919),(1475,91269868208275),(1476,139101106339898),(1477,106664104747146),(1478,8892204438074592379026),(1479,8523260545001891299391),(1480,1035941725024346255),(1481,4722803383716721319953),(1482,32342344752912631104413710),(1483,8486466149785069477952),(1484,12349202567),(1485,101716571013289),(1486,69521130766646064897409158),(1487,544999332492337208),(1488,32342566113845914739662862),(1489,3948013104425213616154),(1490,1044962120163614886),(1491,96768768532615),(1492,85221144526906),(1493,1135041812513841332),(1494,9187577558973266985127),(1495,9335169526511208620205),(1496,594267439626733867078294970431),(1497,117112015798416),(1498,4243233078744013488178),(1499,4243188036150669582362),(1500,53803656103477005360644182),(1501,599232500181779689713998135446),(1503,9298249016208954138736),(1504,102266997956777),(1505,1121529364297031849),(1506,126457662529583),(1507,73450730012249808406995078),(1508,96217066496016),(1509,1139516821147680944),(1510,1121528814205984944),(1511,8929192508410853286034),(1512,436899197540098077),(1513,56523739179596072250032191),(1514,1116978477884440669),(1515,97868280152199),(1516,544751652661578232786224021644),(1517,118209245298827),(1518,4353927050687087648830),(1519,436884902144081976),(1520,4353949569234779168818),(1521,9335174027362191507637),(1522,72846267003352858938949782),(1523,7637825846010346594470),(1524,131957033476281),(1525,68723839295544),(1526,16913465473),(1527,76473561164692741804105885),(1528,136902151127206),(1529,136904567341208),(1530,9150422813659485626426),(1531,74959009283906837427200087),(1532,136904768684225),(1533,873799492578656390),(1534,136349643120727),(1535,1134975281925840971),(1536,337600321818244633549673609228082222399632),(1537,134704335896755),(1538,70428415436174596618125454),(1540,864740062561566745),(1541,136353804386393),(1542,972895729361477786),(1543,1089956880120168541),(1544,134702523916454),(1545,6457112607209724887118),(1546,675620217716523094),(1547,70428415467721786926940354),(1548,83569997979735),(1549,1089954680358510679),(1550,69521130766643865874161798),(1551,119311374590104),(1552,517963990832963606),(1553,118209446797447),(1554,517963990832963654),(1555,563003284097818680),(1556,4612208498113751294043),(1557,563013731270271005),(1558,414381199336292426),(1559,576529478290464848),(1560,563013731605774365),(1561,4058576456583313965070),(1562,4353827965996922167366),(1563,544988887534731344),(1564,576514084792131672),(1565,68915893012529460567990439),(1566,8929061897423448850567),(1567,391858252256108566),(1568,4243188036150669828125),(1569,837755302665371783),(1570,1085495067438088337),(1571,563003285641355293),(1572,7084067686645966094400),(1573,76472970675219901332185260),(1574,139101174407344),(1575,76472970675214403706912936),(1576,4612194984015663161404),(1577,623984044792780619264933191768),(1578,1116991675178483832),(1579,1067455378080784550),(1580,73148498539327906729279638),(1581,12685058198),(1582,106115490029744),(1583,9298194954321929101383),(1584,842272647530389658),(1585,6936818042713054355603),(1586,109413756354695),(1587,133603213639815),(1588,8412557571908487667847),(1589,74961296702684475507327068),(1590,133601804075155),(1591,869296444586426414),(1592,8486470661085238181951),(1593,16308813971),(1594,73148498426729669305155752),(1595,16175112368),(1596,8965982407169705893952),(1598,113811802939530),(1599,91269532639374),(1600,1089988764011003926),(1601,2914864813214439653390),(1602,4612217505313207337019),(1603,481917598943272974),(1604,842272647530389643),(1605,846779546632274067),(1606,131950053400672),(1607,118209849475219),(1608,127005942497455),(1609,8523422685585539956886),(1610,4058693567217867997198),(1611,9298280542513306992820),(1612,127008022921391),(1613,136904432885932),(1614,1139543210835968173),(1615,1026919682631098536),(1616,927840490828922958),(1617,32989308600346),(1619,4908912642093823551924765719675014),(1620,15435948079),(1621,102266259095598),(1622,73148498552842553901383738),(1623,569508637365048019613859307578),(1624,1139543212446687408),(1625,4243188036150669549590),(1626,1089988763675459651),(1627,544988887534764112),(1628,98967590600800),(1629,134703060787329),(1631,1035926881885814886),(1633,873799494524919946),(1634,576525630872207419),(1635,70376663924798),(1636,16711983320),(1637,13825335343),(1638,873801144396546223),(1639,7895895597313065795670),(1640,132502896590993),(1643,101166211080327),(1644,837770697841623155),(1645,932341891634380939),(1646,8523413693231168536719),(1647,97315168198715),(1648,8892294512816187367510),(1649,74962330076136974676901950),(1650,4058770143806306869327),(1651,113811198754843),(1652,7895855035226115416143),(1653,2072803),(1654,70376663924795),(1655,1121529912375124149),(1657,1085473625216540847),(1658,436884902144081968),(1659,9187577548526832779416),(1660,508942496181977136),(1661,1035945569489346646),(1662,1121528812259319953),(1663,842269349196734606),(1665,563012080190840879),(1666,101713214709819),(1667,864786796167815192),(1668,96218610016398),(1669,806203161198420015),(1670,76473450488747293545136322),(1671,626472924550663518751311913154),(1672,8892357563211104788625),(1674,896279553872953431),(1676,131955220668463),(1677,7600923328665922953231),(1678,105564793995327),(1679,7084333430913241235519),(1680,76171181721448697555558488),(1681,1134986277444886544),(1682,995410430440046736),(1683,117660630130774),(1684,98410317701146),(1685,1089988768037789724),(1686,927827290380263451),(1687,1089998115900424361),(1688,15571148995),(1689,133056478109862),(1690,1089956879381831773),(1691,75264524637588223847415976),(1692,563016480385097815),(1693,8707655931444491026493),(1695,1035941177416278155),(1696,1117025762320244814),(1697,133605092663449),(1698,55614646467887307575132207),(1699,76171514087164425658630323),(1700,1080977168656080974),(1701,508960090314367005),(1703,576496490458251311),(1704,1080962878159519856),(1705,138545579434077),(1706,76473745654671269587976311),(1707,9187573055923462537397),(1708,1121529913448792245),(1709,7084067686645966045206),(1710,58035302313994332165488734),(1711,35667554911710304935796786),(1712,7084252339178893434944),(1713,9187523499831867146419),(1714,43223046091353963775909905),(1715,1026919682966642856),(1716,869262905857409130),(1717,1116994970222714923),(1718,9335169500120178032760),(1719,138554572284001),(1720,1080966172666880043),(1722,12349391001),(1723,1080963428250927248),(1724,126451824091242),(1725,1117010369157455950),(1726,1085497266461581488),(1728,1139543209829400749),(1730,9150422813660022513722),(1731,139104932790453),(1732,9298275989428407902297),(1737,126458199466074),(1738,1135033564296872055),(1739,8486186877131357364311),(1740,136353804116058),(1742,1089975026156241062),(1743,76171182000688916748419132),(1744,75264672153005564112576664),(1745,6789212565475876470904),(1746,9298194911439499305048),(1747,1103500120501665942),(1748,8486470663288825249942),(1749,563012082338586703),(1750,623996742055733492617539428377),(1751,136355684073591),(1752,138553297895633),(1753,1117019163908300858),(1754,1117012018358452376),(1755,124808999395466),(1756,133056342990967),(1757,1090003616478535849),(1758,1116971880411979792),(1759,9298280542513307066518),(1760,8929151952371149709393),(1762,73148498165486251603116094),(1763,1135009369000632363),(1764,8929273574304798638249),(1765,1117024656970113136),(1766,1080990362393010288),(1767,1090003066655006832),(1768,1089997567486255182),(1769,8855400994426829062223),(1770,1040450275608486038),(1771,481918149437284378),(1773,8486078799536191946799),(1774,9150553451042148909206),(1775,8486371572000918749358),(1776,69823878775441777262977166),(1779,126458199466090),(1782,594267438040160714766235852838),(1784,623994924534843339365503713342),(1785,1121528813870317761),(1786,1080990368768385136),(1787,1094493471136743577),(1788,75264672256576809394880656),(1789,1035937327380496551),(1790,1089933788496764957),(1791,127008761061545),(1793,3579060206902171607057),(1794,8855401009271242760281),(1797,117657945587801),(1798,1035945572509343772),(1799,7896044216647773003834)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577435 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b8c5fa88130dbd 0x1b6a409c6d70dce 0x1b82505c76f012a 0x1f9a50bc6e911e2) (w 0x1c0068011027a 0x3d43ae4b1182b2 0x7cc4f84b498cf2 0x2da608c81d096a3)) (q (w 0x184c12a8259050e 0xbac0a789f102be 0xa1e134810916a2 0x1b2c3628a370d99) (w 0x2d4636486c70002 0x219a165c1230595 0x6645c58253051a 0xa525decb2f0392))) (q (q (w 0xd640818bf584a2 0x76464581671826 0x2ef61be8085177a 0x4543188a990e29) (w 0x94c146811c9533 0x7240cc81cb1532 0xd6408a8bf484a7 0x1a6a54cc1d902ce)) (q (w 0x1a5c348860f1aca 0x2a6403c8bc900fe 0xba45de82531916 0x288e51186da84a7) (w 0x49c091820504a6 0x502129c51919c6 0xa541818a998452 0x1e408b807f1442)))) (q (q (q (w 0x165a510c19303aa 0x165e12e8cb90caa 0x288421b82051445 0x94c62e82eb0b2e) (w 0x146408489f1050e 0x94e09381230252 0x2e7c5ae8917177d 0x9fc37345979a42)) (q (w 0x245e0b484c48cab 0x27c4143847d04a6 0x135c36d42538212 0x288610286e30c42) (w 0x1b6a511c4e91b49 0x28845dec6d70832 0x13d439e4bc9840a 0x37123d8c7b10f1a))) (q (q (w 0x19dc50786ad12ae 0xa5c15482ab1972 0x16fc33346778a32 0x1ba437186db0c42) (w 0x146433b8dc5040a 0x1a046238ce28cef 0x302c33b87750f4e 0x146409181270252)) (q (w 0x1b6c29786668cef 0x14be10286d70dd2 0xebe0b483c9075d 0xa1c08489f10cee) (w 0x2912129c25305ca 0x8f2143c1691122 0x1af429a85dd04c2 0xa9c36486bf0d0a))))) (q (q (q (q (w 0x45c14a423d854a 0x6bc0e981d50496 0x98c4538c7716da 0x986489886d03f6) (w 0x30c400082d50479 0x1af432186650a6a 0xb5c13086c90d9a 0x49c09182610d96)) (q (w 0x1b6a152c10904a6 0x1dca153c205093a 0x1aac3c9449d8b86 0x17042ef88c90f36) (w 0x2e4415389f51152 0x13bc3c742a79816 0x13bc3c945c38f2e 0x33ec3a746778f36))) (q (q (w 0x170c46486768d0b 0xa9c0ea46bf8b82 0x31dc5b681af03a6 0x7ec12e8263114e) (w 0x244c1528cab10da 0xa960848253024e 0x2db2153c46f098d 0x7ec13181d30326)) (q (w 0x1e1c365886d02d2 0x48c46282a6898f 0x302c48988a9098e 0x94c1528109024e) (w 0x129c1c687e6854f 0x6bc23e8b570a12 0x74c0eb8c7716da 0x21b40b481fb04c6)))) (q (q (q (w 0x244c15282a71956 0x2152c2530212 0x852153c6c91342 0x57c45681d30232) (w 0xb9c1728c771146 0x85415386ca842b 0xab414b82530212 0x130c4534215854a)) (q (w 0x1db427a8734855b 0x229c0db82ac8987 0x85448082e7098f 0x48c12982a505ca) (w 0x42410a8cab075e 0x170210ac2a505ca 0xe9437342538a32 0x94a152c79f0f22))) (q (q (w 0x163c65581f91442 0x302c3f98109042a 0x14ac12a43a5824e 0xe9448b83af82d2) (w 0x163c65582e903e6 0x204a1d2c109042a 0x9ac2e087f3040a 0xe942c782eb04ba)) (q (w 0x1b5e10a85190fe6 0x2dcc36a815f17cd 0x1b6c15b82bb08a2 0x81437186d30a5e) (w 0xe9410286e70926 0x854084858f1956 0x1fcc2e086d705ca 0x14bc37342b78a32)))))) (q (q (q (q (q (w 0xadc09685c1040a 0x8542c787f30a32 0x14ac3f4825a856f 0x29140cf8269122e) (w 0x5a444881d30682 0x163c65583a5056e 0x1e4a15bc2150212 0x20e442643a59332)) (q (w 0x21b448084c68a5f 0x2e5436a44c783f6 0x4a404286210db6 0x18c10286e10db2) (w 0x6bc0ea87f30b82 0x98c1348b6d114e 0x6be0fd8c77098e 0x2e0c156817d1549))) (q (q (w 0x6be09181ae855b 0x1b5e37084ef0dbd 0x204e33c84ef0cf5 0x20e63ae84ef0ebd) (w 0x20e433b896b1025 0x13440d786d70246 0x32ac0fd82ad1606 0x85415b81090b1e)) (q (w 0x2e2c6368b8c835f 0x22441a0819f109b 0x32ac0fd816903a6 0xadc08481af0b1e) (w 0xaec15641af842a 0x32ac0fd886d098e 0x1ef40df42158b1e 0x1dc43b687770ede)))) (q (q (q (w 0x6fe1498daf0ee6 0x11e449082190fa1 0x1b1415bc4ab0a6a 0x1b2c36686c30d92) (w 0xba40df86c70002 0x1dc2263c8bd1b5e 0x2d423e8c1290f52 0x6fc000808d140a)) (q (w 0x6fe2c781af098e 0x8cc0b380790fe1 0x1c5c046822904b2 0x131e1fa8b4b01ba) (w 0x36bc0df81af0b82 0xc144f741bf8a32 0x163c0df48c985ee 0x6ec28c852e837f))) (q (q (w 0x1b7a297c1ed03e6 0x1b9437186e1056e 0x170428c82050dd2 0xade0df8daf0a32) (w 0xadc3d186550f21 0x1b7a15bc1bf0a32 0x1ba437286e3127a 0x6fc28c85c1040a)) (q (w 0x178c15b825d1b5e 0xa4c36d42b7837e 0x2c522f1c2051956 0x95412c80df0682) (w 0x166a32ac6d302be 0x19545b982bb0b12 0x134c29782eb052e 0x178c10286e90dc2))))) (q (q (q (q (w 0x1c5a297c1af037e 0xadc297859b844e 0x14be28c85c1035e 0x1956471844b0eb9) (w 0x195c3198abd0ed9 0x195433c812d025e 0x1e2c26985590dbe 0x111c3ae46558ab2)) (q (w 0x156432a87929243 0x14be0df852f0cab 0x1f0249ec0dd04ad 0x1dc44d884151bee) (w 0x268633e87a1035e 0x268409687c11681 0xade15b852f0f42 0xadc135825d15f1))) (q (q (w 0x118c28c8c85037e 0x6fc32a81bf0a32 0x1b8c2ac8cc4856f 0x6fc28c82b70f1a) (w 0x1a045ea88e2856f 0x1e7c3cc84d30dce 0x36b426b44638f4e 0x1dd432f879f0c76)) (q (w 0xadc231812f025a 0x27dc310412f837e 0xade5308760837f 0x191436d8abd0c41) (w 0x12b60a784ac88c7 0x134e15d81ed05d5 0x22a297c2930ee9 0x1dac3b9849910be)))) (q (q (q (w 0x4a4114876f0cea 0x16e406e8b4b0e2e 0x1dca045c29307ea 0x22c32ac29312f6) (w 0x27c445e81af025e 0x1b3414987768117 0x1272045c08b0f83 0x224ec293011a)) (q (w 0x12746f848e3811a 0x6bc04588e3011a 0xa4c3b8408b917a 0x2912045c08b0d8e) (w 0x245c44882691bfe 0x4bc23e808b02d2 0x1b6c15085948117 0xa4c24ec7770cea))) (q (q (w 0x238e04585959956 0x245a4bdc2691a5d 0x25ec47189a188fa 0x17fa045c12f0116) (w 0x1f4436d876f0a52 0x32ac14980dd0252 0x6bc097808b0b1e 0x14ac0f984c48a53)) (q (w 0x5a44488255148a 0x14ac6db825a91c7 0x9a417489170682 0x22c294816911c6) (w 0x22e091812f035e 0x14a636d85ff0edd 0x17fe13481f31489 0x96c17483411b6d))))))) (q (q (q (q (q (q (w 0x1b2a471c52b11c6 0x27be045852f8a5e 0x22c39585ff1341 0x1314471812f13de) (w 0x1cac4f781690bfe 0x22e0d7812f0116 0xba44628953114d 0x6bc06e8be504d2)) (q (w 0x1054534412f8116 0x1dcc29a812e91c7 0x8f4618412f8526 0x1af432182d50a6a) (w 0x4bc00086650d92 0x4be3e082d7024e 0x4ba11ecddb0001 0x48c24e412f8246))) (q (q (w 0x32aa16accab0526 0x4bc16a449d9bb6 0x49c4dc412f8a5e 0x195416ac08d01ba) (w 0x230c0d7808b025e 0x6bc16a80010526 0x48c2ca808b025e 0x262c3b7412f8a5e)) (q (w 0xa4c36d87c10cea 0x48c097858f1956 0xb560ed8c86825f 0x333413488a304c1) (w 0x9860fd8c771696 0x4ba297c4f10e71 0x6bc1fa808b04c2 0x165613484ac84c3)))) (q (q (q (w 0x14c2130c2610b21 0x203418983cb1b4e 0x92c43287c70a16 0x2c0c26e8c57049e) (w 0x85430a82ad04d2 0x6ec0d782610b1e 0x22c09781fb18ee 0x64c4268590835f)) (q (w 0x17fc522826316da 0x5a40e988910682 0x4bc0fd8c77035e 0x4be2c6808b8116) (w 0x178c3b689990ee9 0x4bc6558293117a 0x8145e486e6835f 0x14643f981290b82))) (q (q (w 0x10643b84215825e 0x1b9a130c79f0ea2 0x7e451042ad977a 0x9bc12e86a08bc7) (w 0x1b9c36f86db16e6 0x9ac13746558c8a 0x178c6268b730caa 0x4bc2ca808b040a)) (q (w 0x1b8a0d7cce3035e 0x6bc3c6879d04fe 0x1dd20d7c519025e 0x6ba2f1c76d0ab2) (w 0x1eda0d7c08b0b16 0x197432c831508f2 0x12ac06e81270822 0x1d72255c423082a))))) (q (q (q (q (w 0x4b43e586791536 0x146425587bf0262 0x1242096c215035e 0x1ef43b9847914ea) (w 0x1464096876d0ede 0x8546d781af082a 0x184422682fe825b 0x107c210823508e2)) (q (w 0x1a0432f83bf0756 0x48c093840f0c76 0x1ca420a80dd0252 0x1e643ba84790f0a) (w 0x36bc09687910f46 0x6bc04582150b26 0x1e72096c08b0b16 0x1b8c10286ab0b16))) (q (q (w 0x4bc096878d0f2a 0x3d4232412d8116 0x42406e8b70835f 0x4bc655812d0116) (w 0x2ebc63b8c4a842b 0x4bc096821503f6 0x19c643412d8116 0x1cd409487d10c5e)) (q (w 0xa4c36d847d003a 0x19c64142159956 0x1dbc2c5821485ff 0x4bc65582930212) (w 0x245a084c08b025a 0x162c2c6847d0b2a 0x426045812d0212 0x162c3b985571989)))) (q (q (q (w 0xa4c36d88c30eea 0x4be045858d1956 0x96c05a8bb31bb9 0x24c1c6833501ae) (w 0x3274013814904d6 0x129c1a081d70c26 0x5a46268b6d1122 0x121c25a812f03f6)) (q (w 0x16344d28dbb08fa 0x22c09681090b16 0x4261148c8e8117 0x2322096c193193d) (w 0x2d92097c30105f6 0x95452282290446 0x118c371421582d2 0x296c37243358dce))) (q (q (w 0x118e37486e30dbe 0x323a255c15f0681 0x13a421b44b5845a 0x97c32046118f22) (w 0x135c31146558d16 0x1ffa32fc2d10dfe 0x341c32f86b104be 0x1c144d886688f6f)) (q (w 0xb4444782a68f7b 0xa9e3db81210f7a 0x1c023dbc17b02dd 0x10da3dec70514b6) (w 0x22c60582a70f72 0x1bec3de86fe8f83 0x1f460698ac08f7b 0x85c12882b30529)))))) (q (q (q (q (q (w 0x66444c891103b2 0x474099810300f2 0x165c32a80790206 0x165e3e08c0b0116) (w 0x1956605812114ad 0x165a3ffc0fb1515 0x135c5df45978caa 0x474039857316ba)) (q (w 0x22d4069810104ba 0x1f0460587f30b2e 0x10de28c84368b2f 0x10da32ac51919c5) (w 0x48433344378b2e 0x81437483351362 0x29da19ac4371816 0x2efc3b08597853e))) (q (q (w 0x1ef46718a230f42 0x22c605833508c6 0x1f344744335886e 0x163c19a44378456) (w 0x191412f86a0866b 0x81436786e30dbe 0xa7c4f944638116 0xcd423182528d43)) (q (w 0x108c15343358fe6 0xcd4263808b1a0e 0x8a406b8964854f 0xa9e1538654866b) (w 0xa9a07fc0ff14ad 0x1a8432b42a78b1e 0x36cc2ac87930df6 0xa9c231808b04a6)))) (q (q (q (w 0x1b342df86c684a7 0x47c32f861f0cca 0xd6412c42a7824a 0x118e07280cb00f2) (w 0x17c441585350441 0x22d4431868b0bea 0x16fe15380e50196 0x197e45a88630bed)) (q (w 0xa9c2df80e50196 0x189a153c08b04a6 0x1ec1f383190076 0x49408e811f017e) (w 0x88c3db810301de 0x22dc12b82591a3e 0x16fe065841501ca 0x22dc2638463103d))) (q (q (w 0xa9c20c85bf01ca 0x3052153c2530116 0xa9c32a446381a2 0x1ee46ae42a78b1e) (w 0x16fe1538daf0116 0x2f245d884151819 0x1b9429a81250442 0x1b3c37486e30dbe)) (q (w 0x2aa2110c20501ca 0x1952313c25b016a 0xa9c04582530442 0x49451042218b7e) (w 0x19564cc86fa8b7f 0x15a2350c68d0db1 0xa7c2e085591242 0x146432a83a50d42))))) (q (q (q (q (w 0x22c12982a70b7e 0x1b840ad88108cab 0x39437186df04b2 0x3442088315040a) (w 0x1d74614878a8d43 0x1ede2e085590ace 0x96a3dec39f06fd 0x1564407815b0a5a)) (q (w 0xc5428c87b70f26 0x1a84068840f0822 0x195420a84190272 0x22c12982a70442) (w 0x156428c897e8443 0x8843d0878d0ec2 0x105420c81390d42 0x22c12982a70caa))) (q (q (w 0x19a2129c58d0443 0x2cbc59642a7976e 0x1a8603981328cab 0x32c45a8863103d) (w 0x131c20c8c0b01ca 0x191412f863e8f6f 0x94c36785bf040a 0x2ec22dfc08b040a)) (q (w 0xab40728c0d024a 0x16fc10284151b0a 0x22c12987eb0d9e 0x1d408e4253840a) (w 0x18ac610862c8b7f 0x344667463f8c72 0x40407d85fa8f83 0x4042fb47cd8206)))) (q (q (q (w 0x15ac3ef480f8206 0x2d0c237456b8b82 0x63410c82849023 0x103c09c428592ca) (w 0x1902426c4150832 0x2b023e0c0ab0f82 0x118c320488f81ae 0x17042c58db888c7)) (q (w 0x88628c82530442 0x51c0a580e104f1 0xfd4097846317f6 0x94e6b086f281c3) (w 0x1bf43798a1b0ddd 0x230e2c78ce28c83 0x1e7c168879109d2 0x1f3e16887ce9193))) (q (q (w 0x1e7a464c8c90d95 0x1b2c04587030f9e 0x1b2c0f18a6a8f9f 0x7943a049218dce) (w 0x18ec031807b0756 0x1c0c16881210bd6 0x1b2c3e787f30116 0x232449086810f22)) (q (w 0x8843cf808b0e06 0xb4427488ce83cb 0x1f3e04587030d96 0x1fcc6d780d7169d) (w 0x1e7c0f286050f9e 0x1e8a0f2c2210f22 0x32c60583210b1e 0x131c43187550186)))))))) (q (q (q (q (q (q (q (w 0x13a4045870317ba 0x794110879f0f22 0x36ba3e7c2210eca 0x25a23e7c7cf0b1e) (w 0x474605874100e6 0x22d406980e510ce 0x1f3c30288c3098e 0x8843cf879109d2)) (q (w 0x88415287cf83ca 0x1fcc5ed81e4854b 0x34c43342a5854a 0x814308879e9187) (w 0x184611087cf0dce 0x232623788e30875 0x57c12180e904f1 0x12d456f825b016e))) (q (q (w 0x3a606b822d079e 0xa94302861119c6 0x7943e786e7040a 0x1e7c3c884e90116) (w 0x302c54341e58442 0x40c0f242a58d02 0x1fcc66286e68c23 0x2322274c79109d2)) (q (w 0x13a4078876501ba 0x884308879f03ca 0x112407c868089d3 0x8840f2876509d2) (w 0x13a4080860489d3 0x1a02308c1e50442 0x2a5c07b825d1212 0x13a430286e7040a)))) (q (q (q (w 0x1844110808b0e06 0x162c2aa41e583ca 0x263c08e42218a62 0x2e5c61a44e980f6) (w 0x1bc41e184e90dde 0x1c0437986f10832 0x1ec635811c89d3 0x1cc40928ce88aab)) (q (w 0x32dc23784191816 0x32c09945558aaa 0x6644318cd10c23 0x309403d87e48f9f) (w 0x30dc28883990cde 0x19e4338867f0832 0xb444ef47e58892 0x1aec3af87450ec6))) (q (q (w 0x1f3c2c785550fca 0xc8435c45558116 0x309432747cf8d92 0xe5412f83150cba) (w 0x30dc31f83990f76 0x47c0618c0b0f9e 0x18fe090807b023a 0xb4445f89ab0d6d)) (q (w 0x1f961f881128f9f 0x322434a832116c1 0x13c53381f10186 0x176431f8899023a) (w 0x155408f8c0b00f6 0x22c3f9858f09d2 0x1f3c11e463f83ca 0xeec282423d8fe6))))) (q (q (q (q (w 0xc2c18784870912 0x322448881f1001a 0x8f40cc80791132 0x13a42aa81210c7e) (w 0x79404587f30b1e 0x32240f88b6a847b 0x66403c88991222 0x18fc3dd86ba8c7f)) (q (w 0x8f4328862d04be 0x13a42aa8121023e 0x163c3f981e50116 0xc241f089c6847b) (w 0x10dc5a984e987aa 0x17ac5ed80dd00f6 0x18211ec23d0016 0x13bc37e4061875a))) (q (q (w 0x13c56d45558df6 0x1a560358ae88c7f 0x22c68f80d30491 0x22fe19a80e08f9f) (w 0x147419d8537043d 0xf0c1fd809d0a2e 0x1e943c9882b08f2 0x110c2228d530eae)) (q (w 0x30dc3468cb508fe 0x1f3c671421f88de 0x16346d24517847a 0x145c27b874d0832) (w 0x22c3e78001117e 0xa8c2894517847a 0x22d4415868b0bf6 0x474039813301ca)))) (q (q (q (w 0x1d0a289c08b1196 0x4844618d231352 0x144c23784471056 0x145c11e858d0f6e) (w 0x106434285c08a27 0x183a10fcdaf043e 0x87a29bc5f109de 0x9ec11e85130b1a)) (q (w 0x1c0435586fc843f 0x76c44e46858df6 0xf34342c68505c2 0x1afc20a840f0822) (w 0x1634084825d01ae 0x35c560815f0f8e 0x145c289821f01c2 0x8f40f2808b1b5e))) (q (q (w 0x26a4316421f8b1e 0x34c399811d00e6 0xb4435d87b71186 0x145e4cc875c8a27) (w 0x8f434b85131072 0x87e10f808b0de6 0xf1211ecdaf0939 0xffc352831f0676)) (q (w 0x30843c78c210802 0x30c0058b34863f 0x30dc222847f063e 0x4e420c803708de) (w 0x13a62748b22878b 0x22c1e280dd1669 0xf1610f8daf0016 0x11fc18f80c310c1)))))) (q (q (q (q (q (w 0xdc2378c37088a 0x36bc5ed81390832 0xc7e045821f078a 0x7c407782650019) (w 0xf1634a81d50062 0x32ac654808b1ab9 0x17aa289c21f08ff 0x287418946bf90ae)) (q (w 0x1ede14f85688f1f 0x162c3c947c7888e 0x36cc2ac86fb0f8e 0xc7c10f808b0a26) (w 0x2f6c15689308f9f 0x1b5c374844712fe 0x19dc1d2489d8b16 0xe9610284190d1a))) (q (q (w 0x22741d28bdb0271 0x1e4a1d2c58b0116 0x36cc2ac86fb0f8e 0x22c3e7858b074a) (w 0x17aa18fc31f043e 0x7dc25543a580f6 0x22c3f5823c8957 0x88456f423d843e)) (q (w 0x38425a822d14da 0x185411e85130fda 0x2e7a11ec31f0116 0x1ba429a8a7705b2) (w 0x170410286cf0dca 0x1a244618cac85b3 0xdc44a54513840a 0x28941c78307061e)))) (q (q (q (w 0x10642898ce28a6b 0x87c18f823d0272 0x230c39d45138116 0x8f43e7c4ef09ea) (w 0x1ce23f6c31f0a6e 0x1fb43c584f11186 0x8f418f85130a6e 0x1fb64d386e88a27)) (q (w 0x1d0c49185970ddd 0x1ba22cbc4f51186 0x22c16c489d8d1a 0x165c3c942d99b5e) (w 0x22c44e846f088e 0x230c63842d985b2 0x36bc36b85c10b2f 0x338a45fc08b01c2))) (q (q (w 0x8f428988bf040a 0x1e3a45fc21f063e 0x12b23c7c30d075a 0x2dc1128cbf1782) (w 0xc4c1e6840f07da 0x13c439c8ac70f1e 0x22fc3e787790f16 0x79410f82d9175e)) (q (w 0xc7c07080d7025e 0x2de289808b047a 0x1b942cb86ab0dc1 0x81434242d98dbe) (w 0x323c30b825d05b2 0x10441e680b50c4e 0x35c05b8415109a 0x87c045851301c2))))) (q (q (q (q (w 0x2de0f2823d063e 0x1fb216cc25f11a5 0x1a3441545138b16 0x269c46187428b2f) (w 0x1fcc2cb8cc509ea 0x162c10f831f0a26 0x1e4a289c23d016e 0x2dc2c58513134e)) (q (w 0x3a607480e08a27 0x3a409c84190a25 0x22c18f823d016e 0x8ec2d540b7843e) (w 0x145a074c22f047e 0x8f641c86d9040a 0xc7e0fb815f03a5 0x2de10f80b70479))) (q (q (w 0x276a10fc1190c61 0x29b459a4513816a 0x1a1614e8ca28a2f 0x156437d87b70f25) (w 0x14bc3c547b79b66 0x3f607e8a568a5f 0x207a07fc0ff016d 0x3c40808697112e)) (q (w 0x1f3c07e80e08f9f 0x3f605b808b01fe 0x103a07fc103016d 0x2dc07f87cf0f82) (w 0x3f42118419082a 0xf5c081846281ff 0x106421180ff0166 0x3f62c880b701fa)))) (q (q (q (w 0x22c08180e10ffd 0x3fe05b8101016e 0x2042231c0e1103d 0x36bc07f85c1040a) (w 0x20e446e88128f83 0x8de04582370f82 0xe641fd83150a69 0x144423983c30d22)) (q (w 0x1a5c2fa85f108c6 0x2dc045823701f2 0x1cea11bc1e51b5e 0x14be29784ef09ea) (w 0xc441f383c50265 0xf540af87b50d2a 0x134022804b01f2 0x213455484e9166a))) (q (q (w 0x4e420a80dd08c6 0x79404582370832 0x199a11bc0ff016e 0x81437286d9176e) (w 0xc466d781390b82 0x3ac0cf8ae90265 0x25942078baf010a 0x2c40058c8f1646)) (q (w 0xf1607b80b30156 0x170c36b8c411025 0xf1409c83111072 0x3f407881e501ee) (w 0x22c07f80b7046e 0x13402285d881fb 0x8de2c780fc81ff 0x314a188c7eb0939))))))) (q (q (q (q (q (q (w 0x165c025869501fe 0x14cc12e8572878b 0x2ac059853104ae 0xc442c583c50162) (w 0x1fcc11e81390832 0x3f405b81e50116 0x11fa055c2370c2a 0x374142423d846e)) (q (w 0x8f46d985590f16 0x32ac05580b701e2 0x166c598423d846e 0x20e43468676850b) (w 0x2cdc3ae43118b82 0x36221e2c5590f6e 0x2322231c6ad1a86 0x28bc36c447f888e))) (q (q (w 0x22c06e847f0de6 0x76c142831108c6 0x12c25581d516fe 0x2dc07880e1008a) (w 0x162c1e280ab025e 0x8dc0f280fd047a 0x88464740e18116 0x2c40598adf025f)) (q (w 0x3f405b80ab01c2 0xb4467140ab8c2a 0x1b2c27b808b0e06 0x1e9a05bc0ab0f22) (w 0x163c3738a190b16 0x1b2c31d81e1016e 0x38604580ab0e06 0x48409285eb0549)))) (q (q (q (w 0x22c38180e100d2 0x38605586050eca 0x1e8c2c5868d0f4d 0x30c0658c0b0642) (w 0x3845ed88610eaa 0x38605587650c0a 0x3840698b4f016d 0xe1419e8356816f)) (q (w 0x11cc221899f00ca 0x2743c286a908e2 0xe84055879109ea 0x230c03987410c76) (w 0x34c08e8063016e 0x196055876501c2 0x2bba04ec25f0f75 0x4b205bc1670106))) (q (q (w 0x3860eb81d902fe 0x265207ec0051625 0x21432a412d800a 0x28d441e800c8443) (w 0x8f61138546846f 0xe3a142c0bd0225 0x1032152c2f705f2 0x9e2188c2fb05ee)) (q (w 0x5045fd825b0196 0xcf60a58147027a 0x14121abc0b10bd5 0x28a21c7c4870912) (w 0x2cca1bcc3790b46 0xcb452c8b090286 0x118e10d8d2e878b 0xd9a23fc7df0efd))))) (q (q (q (q (w 0x298c364449d8006 0x151e2cf857e8a6b 0x1ba22b9c4b31571 0x199c37086e3159e) (w 0x17061b383968b37 0x47232ac29f11e1 0x371c17f46778102 0x1d9a17fc63d0e86)) (q (w 0x13ac3ca44cb8996 0x6346414695968e 0x1b5e62b85088d53 0x1ede01380230821) (w 0x1044296861704b5 0x156439c47c1881e 0x2c9c37947cf8e82 0x1f023f6c62d0ec2))) (q (q (w 0x3044c847c181ba 0x1dbc50c86fc8fff 0x10443db83369023 0x12f419bc0dd0bd6) (w 0xe3c27287c1147e 0x43e2c58459021e 0x4840878bb31b61 0xdfa087c58b08b2)) (q (w 0xdfe060835b150a 0x209c377829f1b3d 0x1f06593862e89cb 0xdfa409c6f50ee2) (w 0x2042409c8130632 0x1bf43ca863503d6 0x139409087ed1026 0x1dc432a876e89cb)))) (q (q (q (w 0xe7c1bf46558dea 0x116422084e48fdb 0x1e82272c58b021e 0x1e6c3a187670fda) (w 0x162c22084e50eee 0x48c22c410f821e 0x43e08784e58b16 0x18821bfc3a106fd)) (q (w 0x1164220837f0242 0x1b6c37086d50db2 0x43e2c7858b021e 0x1bd41ba8cdf1171) (w 0x43c1f484550eee 0x3c4232437f8b16 0x110432a877688b3 0x18721bfc37f0b16))) (q (q (w 0x1cec3a1866f1a5a 0x1fb606089fe8cab 0x32121bfc4e506fd 0x25bc4fc48118182) (w 0x162c1bf810f0182 0x204e060846e86ff 0x1b6a1bfc4e506fd 0x43c20a844108de)) (q (w 0xdfc37486cf0b92 0x1394060858f0b16 0xc141818454821f 0x19a2087c58b021e) (w 0x138a182c6fd035e 0xc14379437f831a 0x11be1a48628860b 0xbfa272c0c11725)))))) (q (q (q (q (q (w 0x9ec102863d03c2 0x1bbc27886fc85ff 0x1d7c27887328b93 0xdd61ba89be9073) (w 0x1dba2fec5fd081d 0x2b1241ec73508ca 0x156437d484d897e 0x1a5439d48978e06)) (q (w 0x9cc4934695968e 0x11c60608470917f 0x1e321b4c3690ee1 0x156434048c98ab2) (w 0x10ea444c889053a 0x23fc3c5443b8182 0x41469f84109197 0x19d2469c33701ba))) (q (q (w 0x13c43b748ff835e 0x23243cf49098e6a 0x222613d88889193 0x1dbc3ac88ff0e69) (w 0x17442ea86fe91ff 0x1cd42e687409243 0x240c2e6876e9247 0x30413d8cab031a)) (q (w 0x1f8e3f186fe924f 0x2b9a2cdc59b0d9d 0x3044f4493185a2 0x2fe425f8d369297) (w 0x1be0b5806e92a7 0x5ae37784e50c45 0x18ba2fec0c10bf9 0x30421c49698f76)))) (q (q (q (w 0x1cd42e387428873 0xda61b4877692df 0x29e24bfc31908e1 0x66409f498b81f6) (w 0x35bc64687769323 0x1a86350811c932b 0x95a4d0c17f12e9 0x13c43cd49a7880e)) (q (w 0x35c09f44f18e86 0xfea4d4c25b1846 0x30423943fb8182 0x135e06084d688e7) (w 0x100221ec0c10879 0x30420144018182 0xffe06083fe8807 0xe0a1fec0c107f9))) (q (q (w 0x3041c243838182 0xe060608380870b 0x12c21c3c0c1070d 0x30455744b18182) (w 0x26e60608aa09357 0x9fa47cc0c111f1 0x304000427f8182 0x576060815c8003)) (q (w 0x1aaa4dfc0c11529 0x30456b46ab8182 0x276e0608caa938f 0x233a4efc0c113bd) (w 0x3044cc48cf8182 0xa4e06082929333 0x26c24cfc0c1133d 0x30404549b18182))))) (q (q (q (q (w 0x2ae06080aa8117 0x792320c0c10c81 0x3042b541e58182 0x19606080648ad7) (w 0x1e92060c02316ed 0x17442e3879d0b52 0x27be64386e493d3 0x14c24f9c2271b45)) (q (w 0xbdc2b949a7934e 0x112c3f649f584ee 0x27fe0168c6493f3 0x27e2502c3150801) (w 0xc6c1c34a0f86b6 0xce400188e69437 0xc6c200436f86de 0x1ffe22587fe91cf))) (q (q (w 0x28761e1835b1859 0x18e2096c0230259 0x16343d24a2189ae 0x25341228baa9447) (w 0x111c3b14a3f93ce 0x296e2d6847294af 0x1392530c8170dc9 0x250c5374a63888e)) (q (w 0x374207836107c6 0x299e511888a86c3 0x29a61338c110b05 0x7bc037847d0fcd) (w 0x29de51787a494eb 0x2d8413881f51489 0x29d60b4872714ea 0x297a53cc3e507a9)))) (q (q (q (w 0x2a160f585b90b5a 0x56c36488ef0389 0x7ac54282591656 0x71631c85b50b72) (w 0x2792542c47d094d 0x11f410d4a8782da 0xb741ae8a669517 0x299e33f85b90b5a)) (q (w 0x229254ac225191d 0x78c38048a581ae 0x2a6e3b985ad0526 0x2aa40e882711231) (w 0x37c0b38c2304b2 0x93c4c34919800a 0x65402a81d10136 0x2464133827316c2))) (q (q (w 0xfdc30049198f06 0x29cc3a943db87b6 0xfde20a83bf07ee 0x1f542fa89970749) (w 0x1806139894c874b 0x10ea550c8a91836 0x29a4309443b87ee 0x2a0606f8a80955f)) (q (w 0x161c2c184bd15a1 0xe6c2228470957b 0x2b5e1378b6095a3 0x2cac12b8283047e) (w 0x16b4149800104b2 0x2b6e13685b90ee6 0x22bc0b48215155d 0x2abe26b8b5e842b))))))))) (q (q (q (q (q (q (q (q (w 0xa4c0008727148a 0x9b42dc87730b5a 0x2abc5534ae78e02 0x1c041498001048e) (w 0x10543b985b90b5a 0x2abc56b85da955f 0x22bc21484c10b02 0xa4c000841515ce)) (q (w 0x13ec2dc87730b5a 0x2b6a557c70104da 0xa4c000825902be 0x9b42dc87730b5a) (w 0x1c0450884fb01ba 0x43938783042a 0x16e43b985ad0526 0x96210ac70104da))) (q (q (w 0x2b9c0af88af01ba 0x9b410a8415155e 0x16b438082930002 0x1c0210ac5b90ee6) (w 0x854557c5ad0116 0x24f6679893c842b 0x37f456bc39908e1 0x134c0db867f0a12)) (q (w 0x2914457893d16c2 0x2abc1368bc3154e 0x410a879d03f6 0x16b439387010526) (w 0x17d210ac7730b72 0x10242c344d381ae 0x291406e88ae927b 0x251c4334aaf8e4e)))) (q (q (q (w 0x13a24a3cc7d010a 0x59c4a38b230a26 0x29144578aaf04b2 0x29ac33f49478e4e) (w 0x1b9454b85f501f2 0x73445787f10bd6 0x1dcc12c8b2b02ce 0x85a522c1db042a)) (q (w 0x1f9c4a184b30132 0x6a4027881902c2 0x5a403c81d908fa 0x34c06c88af0bea) (w 0x85416b8a4501ba 0x37c2694947928e 0x1e0c55a840e89a7 0x93412586270e4e))) (q (q (w 0x1dc53a4a45928e 0x2884457894704ce 0x29143a98c1b15de 0x251c125877304e6) (w 0x29162be840e9443 0x7c426d85071aaa 0x16c4458bde94d7 0x29c535879d1442)) (q (w 0x92c11786270162 0x8543b985b9049a 0x9c41338b6104ba 0x1fa44574a21928e) (w 0x99c5b0825b09a6 0x14fa269c94704e2 0x141c2be8411114a 0x29ae0f884db0a12))))) (q (q (q (q (w 0xc4c02d81df0cfd 0x99c5b087270f06 0x251c372877304e2 0xc9c3de873e94eb) (w 0xefc05980a914ea 0x1044566840f062a 0x1d8c3cb879d0ee6 0x99c5b0816714d6)) (q (w 0x5a412788af0f06 0x299a3dec94704e2 0x1ef4214857b17de 0x99c5b0825d0e4e) (w 0x22bc10a894704e2 0x2ad43de4a6782d2 0x5a44578a6709be 0x251c138826716c2))) (q (q (w 0x59c09e87830e4e 0x16343938a2109a6 0x16b447d81d489a7 0x8544a3825d0b72) (w 0x134c0ca80790f7b 0x251c138826716c2 0xeac576879c89a7 0x18e40f7891891f7)) (q (w 0x22bc3b9839911f6 0x99c5b081951102 0x11c247dc94704e2 0x1e943b985ad14ae) (w 0x23ee03c88fb09a6 0x74a48cc22918c5 0x64c48c85f5004a 0x76c33f86e5052e)))) (q (q (q (w 0xb841ae881705ba 0x2d8412e85b90b5a 0x8544a3827104ce 0x1ef447d84d30f4a) (w 0xd740c98a6086bb 0x9742d684d30f4a 0x251c138826716c2 0x16b4530435d842a)) (q (w 0x1ef60bf84ac89a7 0xd746d78c991151 0x16b40e981db14be 0x36bc0b482150b72) (w 0x6443d248fb86ba 0x2a2c12c49478226 0x28861ae8daf02d2 0x29c0588a91128d))) (q (q (w 0x2aa4445847d102e 0x2d840c981ad0dca 0x1e0c16e82971442 0x8542dc85ad0e4e) (w 0x96c11c825d11f6 0xd746d7816904b2 0x6b61ae88a901ba 0xd761338c1112b9)) (q (w 0x11ca40bc04f1271 0x48469a48fb8732 0x16b426b88130c72 0x1d4c60d89478ee6) (w 0x212a510c0cb01ba 0x8543b9867f1bfa 0x37406587531836 0x83423e8dfe94af)))))) (q (q (q (q (q (w 0xe642858a09036a 0x12cc0d6821505ae 0x16b452b812108e6 0x32c3a98c1b0ee6) (w 0x22a44578a210f3a 0x107c2b14a2181ba 0x296c3b9441f8846 0x2d842f381448ac7)) (q (w 0x136418984b707b2 0x14241dc850b09b6 0x1c943c087270f06 0x6b436482150d4a) (w 0x136c57e414583b6 0x11f44f08b608773 0x282425984db157e 0x295e2a489e68bcf))) (q (q (w 0x2884145894b0239 0xe9252dc773088e 0xcde2f58337071a 0x1d8c223843b01e2) (w 0x1dcc4578411114a 0xe9618484151442 0x18c39f8dc10709 0x10443f88315065a)) (q (w 0x28843b985b51526 0x105455087528877 0xd2421d86e494c3 0x6b436482150c72) (w 0x22943b18a5b0ee6 0xfdc20a83a514c2 0x19fc2278c2a874b 0x108c2b3865d023e)))) (q (q (q (w 0x29842078a3f0f46 0x105451082150ee6 0x29bc20743f78b26 0x6b41d283f7115e) (w 0x31621d2c4151442 0x22bc208840f0b1a 0x1f4a1fbca21035a 0x295c1db83d50016)) (q (w 0x6b439387830bce 0xfdc2c68a21081e 0x23bc0f089ee8877 0x108c32e81250c72) (w 0x1e5c2c6843b0f46 0xfdc5308411065a 0x1dcc20a83a50f4a 0x28840d686c9042a))) (q (q (w 0x19fc0908dc0874b 0x1cfc37281df1106 0xcb41df858d0ec6 0x1dcc2d68411081e) (w 0x108e1fb83a51442 0x108c45488fb0bcd 0xe943b985ad07ee 0x28240da898887ef)) (q (w 0x26145b088fb036b 0x1dcc2d684b3109a 0x158a211c3a51442 0x26fc33f443b874a) (w 0x10ec6e081210ac7 0x108c4548411065a 0xe9451082150ee6 0xcda211c3f70f4a))))) (q (q (q (q (w 0x29b44df867f01f6 0x2aec208840f18b2 0x1e9421188af1b5e 0x6b410a877307ee) (w 0x2d5219bc3a51442 0xfde2028a6d08ae 0x17d2211c4d30429 0x6b412487f100f6)) (q (w 0x160221dc8af1442 0x9742ed85b715aa 0x2d54211800b044a 0xfdc4a789650876) (w 0x6b43938783120a 0xcdc45784251442 0x2c8a1fbc5931b5e 0x24fa211c00514da))) (q (q (w 0x2cd4269caa907aa 0x108c6d78337084a 0x6b451088af07ee 0x1f4e12e87ba8acf) (w 0x16b41458b990c72 0x26fe0d686c9042a 0x1dcc4df898b0ac5 0x159c27483a5042a)) (q (w 0x28840d683f70846 0x163459a43f7915e 0x288a2b1ca21035a 0x28842b184d307ee) (w 0x22bc19b8daf084a 0x31d2269c3f70f4a 0x89428284bf0afa 0x9242118965120a)))) (q (q (q (w 0x1e9426c84d3000a 0x36bc2128ab507ee 0x6b43938783115e 0x1aa21fbc3371442) (w 0x179c1db879711de 0x1b242dc87270f06 0x76c53b873f035a 0x2ad4212880915c2)) (q (w 0x85439387830966 0x1d8a269c3f7066e 0x1e8c10a87730f8e 0x320a2b1c6e509a6) (w 0x47c600873f11de 0x1e0c46e867f0242 0x63410a87730b72 0x159e37281ad0d92))) (q (q (w 0xe641ce839b0289 0x16b44c9873f1106 0x78431c8a210ee6 0x1d8c23e8a8f0ace) (w 0x134c2b187a50f2e 0x1b241d283f70dca 0x10d20a2c215035a 0x18e40a283e1024a)) (q (w 0x1d8c547856703c2 0x1b94269847d0f2e 0xe940d686c9042a 0x1e8a0a2c3f7066e) (w 0xa8c227856911f2 0xfdc10a87730b72 0x16b43e487a2889f 0x78408f865d0b72))))))) (q (q (q (q (q (q (w 0x113c33f81210c72 0x1b240a2858d0f4a 0x1cfa269c215035a 0x2ad4570876314c6) (w 0x19fc090863909a6 0x5142c687a5089e 0x1dcc2d687270f06 0x15ca0a2c3f7066e)) (q (w 0x113e454872708fa 0x2744622820316c1 0x113e45484b3089e 0x6d42ed88d912b9) (w 0x113c47d89890bce 0x51445484b3130a 0x16b41d2833707ee 0x6b410a82d70ee6))) (q (q (w 0x37543a941459442 0x47c4458d4e866f 0x1e7454d82150b5a 0xe960d686c9028a) (w 0xe9445b890b0be9 0x306c139825902da 0x135c20a83371442 0x18e43ce8a210ee6)) (q (w 0x15ac2394337828a 0xe962da85b90b5a 0x1e8c19b8a210389 0x1dcc31c83ab074a) (w 0x6b436481450f3a 0x111c51141c5842a 0x16b440987730ec6 0x5c400b43378ee6)))) (q (q (q (w 0x5c0c68796802f 0x16b4352878105c2 0x1b2454d85b50b72 0x5143ce848d035a) (w 0xcdc37282990536 0x8542d68931042a 0x6b436481450f3a 0x107c2268460802f)) (q (w 0x49433f865d0842 0x1c943c083f50242 0x1dcc00b81c5091a 0x306a0b8c1450f3a) (w 0x5c414cc753024a 0xa620b8c017038a 0x10540b8873f1baa 0x5e51081c5002e))) (q (q (w 0x1044207843b18b1 0x6b451084151502 0x1e720b8c017115e 0x5c60b88145128e) (w 0x161c1a389eb04b1 0x10b413981c58822 0x85409a81c48533 0x22bc6d7879d0d92)) (q (w 0x6b45108145002e 0x6b620a8472802f 0x5c439f839f002e 0x1dcc2d681450f3a) (w 0x5162768cc6802f 0x22a0b8c017198d 0x1e457641c597f2 0xa6e0058a54842b))))) (q (q (q (q (w 0x233a19bc1890529 0x8140b843a585a2 0xe9627683a487ef 0x107e2e689e90f45) (w 0xa9e07880fb054d 0x32c45b88630465 0xc6c61f423381ca 0x47407886408843)) (q (w 0x18c1c3443b8186 0xdf42de843b089b 0x1086210831b06b6 0x204a21dc84512c9) (w 0x134e323844f8836 0x191a2b1cc67179d 0x1f40a04567824a 0x179e1e184028ad7))) (q (q (w 0x100a320c41d0801 0xe8c1c2465d8186 0x1a9605587028747 0x1861c9806100a1) (w 0x95c0b382290279 0xacc48c472584b2 0xf0c21086fc8f03 0x111c37a44218dde)) (q (w 0x21160c4898c8f93 0x1c1245bc205148d 0x8145c448cf8b1a 0x32c604864691df) (w 0x22dc38080c31ab6 0x23ee20d89b0916f 0x129a485c27104ad 0x15c408e494782d2)))) (q (q (q (w 0x163445087048ae3 0x95c07286470836 0x1b3c08e88570452 0x1bd437988b7040a) (w 0x2792450c37d0b66 0x1b3c4508b0f171e 0x191a45bc50f040a 0x48408f86231c06)) (q (w 0x134a4c5c6f50dde 0x1bcc33484490b66 0x4940b544d38dea 0x262c334844909a6) (w 0x16cc37a86f3116e 0x1bcc450842089a7 0x1b3c15384d30df6 0xa9e37a86f3040a))) (q (q (w 0x1b3c153858f0e01 0x2641de42a7840a 0x4042b182588843 0x37437844d381b6) (w 0x111c0b54563854e 0x1afc145837d0de6 0x8ac12c8bcf023a 0x2342d987050212)) (q (w 0x81436782a70de2 0x1c5c47785630dea 0x10e20b5c2a70de2 0x182424042a78882) (w 0x340038a2c8903 0x3bc05480be8ac7 0xee099803b019a 0x35402d80a9081d)))))) (q (q (q (q (q (w 0x832054c0f70022 0x46408a805b0ac6 0x2a405e83d5081e 0xc44413803b023e) (w 0x2dec2ea8cb88077 0xc465d803a8153 0x12f425f87d50626 0x17942c38583120a)) (q (w 0xee18888271992 0x136c2bf8cbb0151 0x209c49984bd017f 0xf5613380a8819b) (w 0x182643d803b02fe 0x18241dc83610b55 0x1364282857915c2 0x209c0bf80cd0626))) (q (q (w 0xec1888cc9120a 0xee413858b10f6 0x142c28484bd1a19 0x21ec66489050076) (w 0x1bd201dc311104e 0xd8649087710ba6 0x169c413403b8076 0x38c05280ba8c13)) (q (w 0x3162052c40f07e6 0x294c1c681d50816 0x6c40d58609014a 0x136c5f783b9056a) (w 0xc4418482410152 0x162c2a4858312ee 0xec1b0887b14ae 0x136c1ea40a5904e)))) (q (q (q (w 0x160c4bb83e30b56 0x209c1b0887b0a92 0x38e2c688248177 0xec05280bb14e5) (w 0xee454a80a88077 0x2961b088270b56 0x3a215ac3b90419 0x95c0998453014a)) (q (w 0x14142bb857d097e 0x10b42128ab5120a 0xd84413858b01ba 0x5440aa80a8814b) (w 0x136405240e982ae 0x3a41b08827156a 0x1754376403b8076 0x163441340a58e2a))) (q (q (w 0x21ec052803b08a7 0x24142a4857e8077 0x16340cf46098a06 0x1afe0d488270c7e) (w 0x209c07480a50c11 0x182643d86bf06c2 0x17543b987db0ce9 0x19a43ed87008d7f)) (q (w 0x162c41286bf0fb7 0x2286220882708a6 0x67c001807d1839 0x64445048b78336) (w 0x20a401d8d270762 0x209c3048c77014a 0x175437d48a186c2 0x6ac2d548ef8eda))))) (q (q (q (q (w 0x163445b492189b6 0x152452b88a11242 0xd8463b80a5120a 0x182443d803b104e) (w 0x12f41b383389143 0x142c152863f09b2 0x1c02499c9890a12 0xd824bbc79d0ba6)) (q (w 0x209c30488a11266 0x1bf2304c87b0076 0x19a2450c76f0baa 0x24ce37a87011882) (w 0x3d44278dd70001 0x2fbc49985d50cea 0x162c2c182410152 0x141c22984bf104a))) (q (q (w 0xec69386090b66 0xc4c2a488011052 0xec441380a5075a 0xa5c450887b01d2) (w 0xeb418985491376 0x21ec05280e90762 0x64435f4609904e 0x162c2d588250882)) (q (w 0xc4c2a489bb08a6 0xec441380a5075a 0x11040c887db01d2 0x114c2c585ab104a) (w 0xec69386091376 0xeb418985491052 0x21ec05280e90762 0x12fc53f4441904e)))) (q (q (q (w 0x136425e8a4c8c13 0xa9428489890a16 0xee412080a88d7f 0xdbc2d547db904e) (w 0x12f425984ff0af2 0x14121b7c6bf054a 0xec3ed836f017e 0x21ec2208609104e)) (q (w 0x15e627f8586817f 0x152c05481f118e9 0x141425f858d0b06 0x2fc2f285791412) (w 0xec41384410d7e 0x1c0205fc36110f6 0x1f6a220c7730baa 0x2fa2bcc87b0c12))) (q (q (w 0x73469945e58a36 0xfac4ae88d90b16 0x28240da84d90626 0xce41c986bf0966) (w 0x1794074887b014a 0xce6413803b017e 0x18262598ceb093d 0x1102400c58b104d)) (q (w 0x182418a8801184a 0x20a401d8d27082a 0x31d2304c0bf104e 0x6c4283857d109e) (w 0x136c49085ab08a6 0xfac4138153029a 0x6c2364921817e 0x22dc42789cc8037)))))))) (q (q (q (q (q (q (w 0x2a42d584530476 0x160425f84fd0a06 0x9c41ea4453904e 0xfac3d9892108a6) (w 0xce430480a5120a 0x21ec01d80bf01d2 0xce61b088270b16 0x11e42c68b0b0d9d)) (q (w 0x209c2d7858b12ee 0x16aa1eac33906aa 0x14142bb84bf056a 0x209c1d684d90d7e) (w 0x114a15ac0bf0076 0xec1b38a4b11b2 0x250415a831307d6 0xce417c85e50df2))) (q (q (w 0x3425f8cb1017e 0x209c08982c10586 0xc01d80ff0086 0xad418983ed06ce) (w 0x179437c89410376 0x4cc05f833905f2 0xbe41ea82b50862 0xce437c89410df6)) (q (w 0x21ec0dd85e5017e 0x10fc0158ce68583 0x11041e18af51236 0xd5441383d58b16) (w 0xce4379803b0de2 0x1bf41608001017e 0x2afc00644538b66 0x13c4888c05042a)))) (q (q (q (w 0x114c1d6838b06ce 0x419c882706c2 0x16cc37c86fd0582 0x31400d42c190f6) (w 0xf0c6108c25046a 0xdc2c5844108f2 0xf6421783670ca6 0x164c2d687d7075a)) (q (w 0x21ec2e78415104e 0x20a401d8d2706c2 0xce434c871311de 0x1754074876f017e) (w 0xf5415a401b8582 0x250400d8a4b06ce 0xd840748d271052 0x2fc01d882710f6))) (q (q (w 0x6e19c83550bca 0x6c43d860906c1 0xf0c07a843e8037 0x6c1da8360806f) (w 0x21ec56180a88077 0x142428281810406 0x209c00d85a30b3e 0x16aa05fc3610076)) (q (w 0x2a465d85830af2 0x33f441385090406 0x6c01d80bf10f6 0x2ec1f940c586c2) (w 0x2a418985830486 0x136c26c85a50b3a 0x21ec67e80cd018a 0xa94413801b017e))))) (q (q (q (q (w 0x2ee1b080e90076 0x2ad418a8c251a4d 0xec15284d9144a 0x20a405d841501d2) (w 0x21ec413858b0882 0x127452040bf86c2 0xa945128ab51236 0xdec0478392818b)) (q (w 0x63406284cf06aa 0x7f4477800108f2 0x110405f85091412 0x16bc43d88251142) (w 0x162c2c6801b0b66 0xd84074803b104e 0x18c3fc408f8176 0xe4c41288a10002))) (q (q (w 0x22e44a081db03fa 0x3a405d851b011e 0xec2c682a506c2 0x209c2d985af0036) (w 0x1bbc2ea87348037 0x16b4248403b8036 0x1472047c4790b5e 0x2ee2d683c7043a)) (q (w 0x26340c7818b0901 0x4ec2c985af0176 0x16b404782ef063a 0xd8427d88270b5e) (w 0x12a426484790076 0x2ad41b584d90a0a 0x16bc23c85111a4e 0x3a41b08415104e)))) (q (q (q (w 0xec1ad887b014a 0x2ee2c58440811f 0x22844138829011e 0x23e41380e311de) (w 0x136455a8ceb1571 0x209c04784b31412 0x3a41b0887b0036 0x16bc672408f814a)) (q (w 0x175431740bf88f2 0xec00d80671a36 0x16cc35488a0819b 0x15cc477413b8076) (w 0x16bc54f88288317 0x23c45083990076 0x1054288818a831f 0x20a42128d270076))) (q (q (w 0xedc2c584410036 0x3a41b0808f014a 0x11f20c5c82710f6 0x3340c5c18b1002) (w 0x7c4054418f831e 0x12cc5e6816117c6 0x5861b0887b104e 0x7c40fb8be30151)) (q (w 0xd8443d88270a06 0x8d60318382843b 0xd6c42285af03aa 0x87445084791052) (w 0x110423e816111de 0x62c1dd858b06ee 0x1ecc1a5818f0002 0x29401d808f0732)))))) (q (q (q (q (q (w 0x209c2d985af01d2 0x12cc698408f8036 0x62e2ce857e82c3 0x4e20c7c3110e19) (w 0x23c413858d14e6 0x209a121c3c3077e 0x2ec41340e381c6 0x90e41482430177)) (q (w 0x209c43d808f0a8d 0x1aa41db80cc856b 0x15fc41288a10a92 0x76c10e80010b1a) (w 0x16cc15a85050a0e 0x21ec1b0808f104e 0xf4215ac0a501d2 0xf3446942c19512))) (q (q (w 0x2a435382c31a4e 0x16ac3ed82410732 0xb041868549157a 0x23c00d858d1142) (w 0x12f441480a501d2 0xad425988ef097e 0x209c43d858b06c2 0xf8c2c582c08587)) (q (w 0xad425e84b30586 0xd84047801b104e 0x297422042b590f6 0x16bc25988ef1002) (w 0x22841ad887b06c2 0x21cc05f84408583 0x2fe413887b011e 0x127c189832b07a1)))) (q (q (q (w 0x11f405f88ef14ae 0x136445082c110e6 0x23c41382b509a2 0x294074887b06c2) (w 0x16744f340bf9052 0x228435480e2856b 0x7c400080cd03b6 0x12cc2c3817f0152)) (q (w 0x16cc5e689e70a96 0x29415a8a09076e 0x23c413887b14ae 0x349a071c0e906c2) (w 0x14142548c1713fa 0x11e4052808f0036 0x2ec07188ef1142 0x349a074c361017e))) (q (q (w 0x23c00d8c170d4e 0x4ea00dc8ef014a 0x15240008b01019a 0x15fc0ed821d0152) (w 0x209400d850717c6 0x23c41385b30b1a 0xe64052887b06c2 0x38c450882901d2)) (q (w 0x21ec047884d017e 0x22841ad82a706c2 0x228200dc8290486 0x23bc00d84d114fa) (w 0x16bc41480bb01c6 0x23e69889e28037 0x11f44ee40a58966 0x472054c4bf10e6))))) (w 0x1404389650162 0x5dc0d30016 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,11677450286),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,16241320050),(12,1121523315976560841),(13,12885958735),(14,74962330121229603585056975),(16,109412682498185),(26,941362284558745737),(27,4243161012353009934365),(29,12885958734),(36,75262421204317775162130482),(45,9334975834338937225364),(46,39216363952735839507381492535377657994),(47,918845935957803149),(48,40047192331988312521137636160897663115),(50,9150620973145621790817),(55,1040428282691068039),(56,7933036814230610911367),(69,16644579456),(70,14429921343),(71,8560329705974331457736),(74,481918149437308975),(78,4722911454161839267857),(80,282280554316432100968563556392),(81,127005942292615),(82,75264524642109967228846280),(84,9335174030110903435433),(85,9150620962150102802529),(91,932347389192257671),(92,7969952806079227412616),(93,1035941175671021712),(96,96218677174407),(98,75264118800224598531629260),(112,68915671633582329186009230),(114,12416393279),(118,5050852365374812762992500056113287),(126,1089989321216409735),(127,8486466158036507517062),(132,118210050850963),(135,133605495595214),(149,869297544769167533),(150,133055336538247),(151,614091710067995925719780049043),(154,101712409403439),(155,10994736874783114616842),(156,117660630597718),(158,873790146729820294),(159,873792345753075846),(160,873796743799586950),(161,124804368777350),(162,576525631073271855),(163,873791246241448070),(164,873793445264703622),(165,873797843311214726),(172,107214464712872),(174,807172572689278726433099333704),(176,136905372786883),(181,12885426239),(183,1035923583082487942),(184,1089941486219149374),(185,10134569046),(195,128103306305670),(197,1139547610829095128),(199,14497112150),(200,9335079443521531822237),(205,102266259734699),(206,95669055742090),(207,102266125508746),(208,102266259726474),(209,119304595710031),(211,131957301878956),(214,119305602342992),(215,3948017612972643278877),(218,1121528813870252205),(223,56220363837385567313289274),(226,127557845917824),(239,436899197137412125),(242,9150666050923337351265),(258,516155),(265,1080969475564880016),(266,1085463729074946187),(269,127008761127081),(271,106664373182602),(272,932341339932147846),(279,1089973376486105234),(281,873801143792377919),(282,644075225222864970),(283,68915892971990466314748043),(286,1094498968560877749),(292,8486344542704291176582),(297,864776896872423488),(304,1117024663345430617),(311,1139516820946280621),(315,1121528813870399686),(318,2393609092689340831520927024373787),(319,576523981604839483),(320,32989308665882),(321,623997044361407791257462661287),(322,4462655056206179551408873255616652),(323,127005942481071),(325,118207299068047),(329,106111462809647),(332,9187559539076192477334),(333,873795096478441611),(338,13960339651),(342,1117010367815032890),(347,72540272106374352739983389),(355,9150688575523980214422),(356,1121502422638133421),(357,9298028311794029068460),(358,7084360467906450227263),(359,9298023757610624966720),(361,133606837706953),(362,797195961876471822),(364,4722911482202070458393),(365,4722659249834531618863),(383,76169927342866526766587951),(386,7084252336429174620219),(392,14497276099),(395,4353868498393367126038),(396,1080977169931051089),(399,132502896591017),(400,4243188036150737166358),(401,563003285842771994),(402,12175328513094859710474),(410,8486470650642293743750),(411,846779546229489707),(414,9150458864450562769030),(415,1135039612819472587),(416,96768768655499),(420,4612122903329330552849),(422,136903225057464),(427,118209513676942),(428,56523739179593322934091839),(430,1121528813870031014),(431,102814606057614),(434,13826097355),(435,13691871370),(436,138554572120160),(439,5132066196709814515039994125975737),(442,132505983885488),(444,1085497817895248080),(447,3947959051882494025745),(448,360331405865566222),(449,495439944778072078),(450,495439944778039310),(451,495439394686681102),(455,16175112400),(465,4169459600052776476686),(466,64878769872943),(471,1094501718279258287),(473,8412670175645416308881),(475,8892357580805304238225),(476,1139543210836074669),(482,69823436044572409723961478),(484,12685058214),(489,117661972979858),(491,133055269986450),(493,294664187425529203101050404882),(494,562985691508981786),(495,118761685926035),(503,1135041811104358579),(507,1089941486219149371),(508,8966153550553823953064),(509,531473140380483654),(510,396364601467912214),(511,531473140380483606),(512,531473140380385302),(513,531472590289027094),(515,14564352151),(523,1135012665723953216),(527,1089977221353717857),(528,1080978823225868465),(529,8486470661087654232211),(533,8412692696941886718105),(536,9187505488733100589209),(539,8966153550553152667782),(540,50583642456138),(541,1035925782508257423),(542,50583642390554),(550,644075225155715142),(551,576514084792098841),(552,62128917250127),(555,968382784086392978),(556,698116772289273935),(557,932353984919879819),(558,3947882487389488463886),(559,84671925928022),(560,62128917282895),(561,1089998118584795305),(562,481935743771074586),(563,463918595744325646),(564,7600576528956774875223),(565,7342335619424651501590),(567,510074822127205710385287487535),(568,70375254491216),(569,70375254458448),(570,4612194978517769453585),(573,33249002093520070249930790),(574,1982691),(575,1080989809012834351),(577,371420701470418214883290374158),(583,623997044361407791257596919988),(585,9150548933144977547322),(586,72543556027690973073178768),(587,463924642387058726),(588,1040438178899705994),(593,1089998668676251814),(594,127558852665479),(597,132502896582795),(598,1089973376754507945),(599,4908803693395547429627021853319182),(600,563014831989858366),(602,133605092688019),(608,1080992019110232232),(609,126457662529632),(610,9150666051479267508390),(611,118210050777151),(613,1134992876326314011),(617,968376736571154567),(618,9150368735829206351897),(619,62128917250065),(624,138554573168844),(625,355820107844632593),(626,576514084792033297),(628,73148498557346151113310342),(632,138552290541679),(648,4243215057748501389391),(649,14161477779),(650,136905506881717),(651,73148498539320759098196102),(652,16108011631),(653,14564319433),(656,1085495066498629805),(660,7600896307070306222127),(663,15436726383),(666,9298248979925070422062),(667,1035908187906162799),(669,864749957629435968),(670,297140974714950986839901093940),(671,72846267160992591470190726),(672,76473745663680668939780263),(680,1117027414004367540),(681,1135041810500378803),(682,126456723005504),(689,68915929865478614002499726),(691,105562847576088),(692,4612231019409416134716),(693,62569069307998209462886534),(694,55614646256217574594699306),(695,97318457401482),(696,842269348727013518),(698,8855306447427124691112),(708,837755300987248698),(714,1089977225179422889),(715,76167713706561583562055768),(717,76171181937670412097519674),(724,139104932995265),(728,50476711734526233094258735),(731,106664977285258),(733,1135039611141693582),(735,113809789468817),(736,932357286340444298),(737,133056342933615),(740,113262583472192),(741,432378553536167965),(747,14351864145614343323654),(748,8486466158039661658246),(749,1135041812513890484),(750,14315123789751604543522),(751,133054732320879),(752,3187015),(753,136354877857888),(755,4353949565386219896854),(756,2711851),(757,14429667470),(758,9298280542513307066548),(759,80273610948675),(760,1035908187906162790),(761,873797843646759046),(762,1089951383434608754),(763,1080944184179867760),(764,1121523863249158325),(765,702641815480746012),(766,7969961796231957798986),(767,1040438179503923369),(768,1121528813870317721),(769,60151143607025246289788950),(770,1116972981198831736),(771,1139547609419415733),(773,828761848379785363),(774,941365585509941441),(775,80273610948714),(776,105563586486416),(777,1089973376754548902),(778,1884387),(779,136355079839911),(781,1067478468093370536),(782,4612167936026263920666),(787,1089987120783999126),(792,873794545111908490),(799,114363102224523),(800,4464643538427194843158),(810,9298086840439994277935),(814,680108420758126662),(815,72542449087919866625704048),(816,9298122867041077305433),(817,7896143326083057836171),(822,118207299010694),(827,113809789468807),(834,292766414190911514),(835,783706608773414958),(836,837749804301860922),(837,864771402066083904),(838,68725987041368),(839,121510397894802),(840,927821796849270862),(842,16107815023),(843,80273610948698),(845,80273610948704),(846,64080595611984007657504902),(847,517964540790104090),(848,7084337940011500634262),(849,927820695659610193),(850,74961887183145719550451776),(851,3948067152569081397327),(852,32341680539510592244146190),(853,576523981403512894),(854,1135006073687965820),(863,76473745654659174557671600),(875,8892267494516890919078),(907,14429863999),(914,7158178974896439345290),(960,842268249483878547),(967,5132063720829625326864846963671234),(980,783705507583754289),(981,1080969473349263407),(982,623997044324460250020454170818),(983,508960089509019718),(984,131956832059503),(985,1026942225639678146),(986,113813011112078),(987,118761685377159),(988,131956831797359),(989,576496490189807633),(990,1089973376284745897),(991,1117019161626460249),(992,5313225305310622130235),(993,52780517941291),(994,1117012018828288152),(995,37783396511004687499534395),(996,864759854173741120),(997,8855473062466563088465),(998,102814740168732),(999,1117019165250478158),(1000,12550717587),(1001,833236304170180625),(1002,972895730972352647),(1004,68916778559838786648817806),(1006,517964540790104138),(1007,62126769504303),(1008,1080949679992873053),(1009,8855301932278463569979),(1010,74054823978158554413744268),(1011,8523413693231168536710),(1012,1040433230359224458),(1013,105565599940671),(1014,414381198463688733),(1015,1135012665723912256),(1016,118210050506886),(1017,136354878636151),(1018,127007553347719),(1019,118209245298823),(1021,102266258858047),(1022,138548934877277),(1023,4612167953620799184925),(1025,126455515504777),(1026,517963990765748250),(1027,34156212980577554080808998),(1028,132506722082992),(1029,109962371203209),(1030,118211527385238),(1031,1080966725309087856),(1032,563014832191553595),(1033,70375254491224),(1034,932341341542989959),(1035,8523364149784627757195),(1036,127558852821167),(1037,68311392898444387619962926),(1038,1121523864993988761),(1039,963850593868234838),(1040,9297816617319285096494),(1041,576496490458341424),(1045,1134987379708313724),(1046,1040449725382910154),(1047,75264155684704447117074579),(1048,1121528813870399654),(1049,657604169670852686),(1050,8523413690482456576143),(1051,9298280542510689689769),(1052,13825335386),(1053,1135043459901522039),(1054,927794305971216410),(1055,127005539819670),(1056,1121530462063755417),(1057,576949579437753854169768378502),(1059,136353804116064),(1060,136901144289430),(1061,53332488683585),(1062,136905372663977),(1063,113811266068650),(1064,14315123807345938333762),(1065,1117010367815278650),(1066,62871780364736984255660168),(1067,864771402401169472),(1068,78624410157102),(1069,7895638857495125418006),(1070,102814740168794),(1071,8523422700980246069387),(1072,96217603424395),(1073,102816082477195),(1074,14430003350),(1075,113811198787734),(1076,1117025761380720704),(1077,1089988770453708864),(1078,1085473625686343855),(1079,1026919683100868776),(1080,9298028305192797995054),(1081,1139547611231748312),(1082,9187528005075795230806),(1083,16644055165),(1084,16644055153),(1086,1035945575462789254),(1087,127558852591791),(1088,127005338452110),(1089,576514084523606095),(1090,1089997560506671187),(1091,1134992872366907451),(1092,74961887021007882399752251),(1093,8929061886975671803965),(1094,842269348726947979),(1095,118210050703507),(1096,15503745190),(1097,968356393055764614),(1098,63228831621216),(1099,1117019164310954048),(1100,102816149790859),(1101,932347939015483531),(1102,9297996736012726501434),(1103,1085495067303862445),(1105,68915893012529460567990440),(1106,118761685950611),(1107,9150670557827942449320),(1108,136355683942519),(1109,134702658117778),(1110,106114617516174),(1111,133056343752823),(1112,16644964481),(1113,16711983288),(1114,12550865043),(1115,8486466158038588162219),(1117,8855414550312466382990),(1118,16107552879),(1119,136903627522201),(1120,7449870383),(1121,113811198787731),(1122,16912711773),(1123,131955691233424),(1124,1117024664419229808),(1125,136354877857898),(1126,1040445877024571527),(1127,105565666639936),(1128,596757225045801650684908077250),(1130,4612194985665601749034),(1131,102265051635847),(1132,7084382987553988771984),(1133,9150512881256066572303),(1134,436899197540114461),(1135,477901681466575922854413811726),(1136,138554371571884),(1137,118207567044691),(1138,33249407921889691792883726),(1139,4353895520541424082966),(1140,133603213492374),(1141,6530642832140206915598),(1142,69521130766659259036942470),(1144,563012083009683516),(1145,563016481593065532),(1146,1103452285839441980),(1147,101167217819795),(1148,616566985867583820107105157180),(1149,4722929486155219181593),(1150,584376614251204040031361687691),(1151,927827291588493371),(1152,76171218835662161023672476),(1153,1116994973847191595),(1154,8892357580805304344770),(1155,1121528811319943341),(1156,13825335392),(1157,136901144420502),(1158,1117027414004408500),(1159,103915594293390),(1160,96218677321870),(1161,132504104698025),(1162,1085497268072218825),(1163,9150666051479267565736),(1164,846779545692643475),(1165,1035947225669755014),(1166,6899870498724380786823),(1167,8523422700980246069390),(1169,136353267327054),(1170,113809252540462),(1171,1116988373757026347),(1172,1080959577744744497),(1173,1080943079768596527),(1174,9335133471322622247056),(1175,1139547611231748280),(1176,576522879072960559),(1178,972895730905194646),(1179,936862535235461255),(1180,1040449725315760270),(1181,7084252354570109820987),(1182,9187523502031762817175),(1183,118211594215559),(1185,114363102478511),(1186,7674777891947433508999),(1187,127008761233583),(1188,8855301946026721869968),(1189,85218325913682),(1190,1121528813870317752),(1191,968389382498336903),(1192,1116998273120706712),(1193,75264524637600868633895086),(1194,7084387452663326171179),(1195,4612208489314705178653),(1196,5111783787408652626005325860470984),(1197,33248374904215516744073233),(1198,1121530463808970936),(1199,1135044011469701289),(1200,113813011087535),(1201,1035929630799093894),(1202,1035925782508257414),(1203,11946737721),(1204,5313238806761574957103),(1205,4722929492202801815581),(1206,4612194984015260295197),(1207,138552290582606),(1208,119310837670039),(1209,576496490391142429),(1210,76473745663680668939780273),(1212,118211594494102),(1213,1089998116370202793),(1214,12349513875),(1215,8855364976077251027036),(1216,113256879095883),(1217,1044952773643403353),(1218,136904768397462),(1219,64986588856281901023961222),(1220,1121528813870252208),(1223,680106771759169623),(1224,7158178969948368552070),(1225,1040449725517127830),(1226,16913399937),(1227,114363102093451),(1228,576527280139722814),(1229,114363102445713),(1230,8929309626193575100591),(1231,4058720588815631785998),(1232,76473745663680668939722921),(1233,132506655146153),(1234,139104396050625),(1235,9003105606939090288818),(1236,64986920942723869862838410),(1237,65289927052778483911098447),(1238,1035925232752582790),(1239,4612231017210325729309),(1241,1085495067303846033),(1242,950344740036640859),(1243,113809789468811),(1244,68725986951197),(1245,9187577559523492823249),(1246,1103448435065348152),(1248,7195099482442733838508),(1249,114363102478471),(1250,118207566995527),(1251,576523981604708414),(1252,1026921882191233192),(1253,69521204589670402503540930),(1254,1035929081311772840),(1255,1044962122311327951),(1257,1135039612752437449),(1258,563003285842837578),(1259,97318121816214),(1260,9187577558970179903638),(1261,12483674158),(1263,4722884455656503885871),(1264,136904701657257),(1265,70126220951341723301773506),(1267,1121530463808970968),(1269,1080992019110232231),(1270,623997044361407791257462669479),(1272,1135039060446134318),(1273,8965946380572113043576),(1274,75264524642109967430238414),(1275,563012082338586641),(1276,562999986166915101),(1277,40213325529249014481999689100739870854),(1279,13356171399),(1280,8966153550553823977646),(1281,1040445325188653191),(1282,896281202939060246),(1283,1040450275608510671),(1284,1121528814205984976),(1285,837722311275986991),(1286,62266099870727869073277062),(1287,4612167953620597694493),(1288,136905573990593),(1289,436899747497394202),(1290,1035929081311797422),(1291,9297996744808886403130),(1292,563003284097818672),(1293,4058747614811778531342),(1294,4243233072696968011855),(1295,4722897966455654572094),(1299,127008761307271),(1300,1135039612819472588),(1301,9187573055923462799573),(1303,68723839295536),(1304,124806650757288),(1305,116009685147786),(1306,8412584591307564245134),(1307,37783396492999086156800060),(1308,12349489299),(1309,16308961427),(1310,9187577558970179903655),(1313,10335969422),(1314,9187528005632128393366),(1316,8486466158589753491595),(1317,69521130771167260804972683),(1319,95667646185518),(1320,7895990143215137570841),(1323,9335174030110903435477),(1324,1040450275608486035),(1327,833236304170303536),(1329,4722929486155488026641),(1330,133055471313042),(1332,136903694655654),(1334,126457998590099),(1336,118211594018951),(1340,134706416476306),(1341,977397680794960023),(1344,118761685901447),(1345,563003285842886721),(1346,133056410730662),(1347,133056410804359),(1350,132506990485680),(1351,1085494518957662409),(1352,127008761258150),(1353,127008090284167),(1354,118209849499795),(1355,12349300883),(1356,873801144060690566),(1358,133603213639846),(1361,1121528813870096557),(1362,837766299459616934),(1363,136902151209136),(1364,1089973375546343570),(1365,133056410632327),(1366,1121523315238314134),(1368,1026923531391565992),(1369,75264524556531677361733805),(1370,9187505488733838868674),(1371,8412683685340961161351),(1373,9298280542513911234761),(1374,616566985757439349450776002744),(1375,139104932921525),(1376,102815478497427),(1378,136904768684201),(1379,118211393167510),(1380,7084346957107501006992),(1381,8596714223584733315110),(1382,9335174029561080512725),(1383,4612194984015327404061),(1384,576514084724924493),(1385,1026919682631073959),(1386,9187564044322335940742),(1387,114907555831900),(1388,1121529362552316105),(1390,576514084456497177),(1391,133605160050835),(1392,9187564043225576104141),(1393,11946631231),(1394,10134568984),(1396,1085463728873414798),(1397,292188609947429303471884066854),(1398,1085463729074946190),(1399,837765749099577482),(1400,76473745650164369412497576),(1401,1044962122311000233),(1402,114363102445743),(1403,932356736584630410),(1405,1040428282691272873),(1407,9298276008122253246511),(1408,9187564032778806075537),(1410,6161707950666083065870),(1411,1022377595733884970),(1414,9039881987201338376343),(1415,864793943195304000),(1416,571997215260455925765106925736),(1418,873796744135131270),(1419,932353986262057098),(1420,968391031765778567),(1421,7711671320714378879023),(1422,35667554925223303646330918),(1423,914291204677189674),(1424,837765749099683982),(1425,8486470663288824971398),(1426,1117012018828214457),(1428,837765747488931975),(1429,127005942472854),(1430,7158124910807975280774),(1431,13893132463),(1432,58035302341040122541260863),(1433,1040455773166624934),(1434,73148498426724169733521542),(1436,131948845293658),(1437,75263602093181567148851260),(1438,15369437304),(1439,8855432564711244300430),(1441,102265051127866),(1442,125908511481958),(1444,1035913683047768091),(1445,1597526),(1446,74962293209725405033259175),(1450,599232499923529776281020448914),(1451,127008760782983),(1452,481939042305957930),(1453,972895729025728659),(1456,1089970077414260850),(1457,8412584591307564245127),(1458,564559297937638673671957897362),(1459,57128607958316401283940490),(1460,792729753094504599),(1461,98967590600794),(1462,8412526042313250930856),(1463,436899746691932177),(1466,576522881220673615),(1468,8412526040113757872262),(1469,864790096045736000),(1470,58035339234529919429312576),(1472,864787345521631296),(1473,1135039612819210412),(1474,101167016566919),(1475,91269868208275),(1477,106664104747146),(1478,8892204438074592379026),(1482,32342344752912631104413710),(1484,12349202567),(1485,101716571013289),(1486,69521130766646064897409158),(1488,32342566113845914739662862),(1489,3948013104425213616154),(1490,1044962120163614886),(1491,96768768532615),(1492,85221144526906),(1493,1135041812513841332),(1494,9187577558973266985127),(1495,9335169526511208620205),(1497,117112015798416),(1498,4243233078744013488178),(1500,53803656103477005360644182),(1501,599232500181779689713998135446),(1505,1121529364297031849),(1506,126457662529583),(1507,73450730012249808406995078),(1509,1139516821147680944),(1510,1121528814205984944),(1511,8929192508410853286034),(1512,436899197540098077),(1513,56523739179596072250032191),(1515,97868280152199),(1516,544751652661578232786224021644),(1517,118209245298827),(1520,4353949569234779168818),(1524,131957033476281),(1525,68723839295544),(1526,16913465473),(1527,76473561164692741804105885),(1528,136902151127206),(1529,136904567341208),(1531,74959009283906837427200087),(1533,873799492578656390),(1534,136349643120727),(1535,1134975281925840971),(1537,134704335896755),(1538,70428415436174596618125454),(1541,136353804386393),(1543,1089956880120168541),(1545,6457112607209724887118),(1546,675620217716523094),(1548,83569997979735),(1549,1089954680358510679),(1551,119311374590104),(1552,517963990832963606),(1553,118209446797447),(1554,517963990832963654),(1555,563003284097818680),(1558,414381199336292426),(1559,576529478290464848),(1561,4058576456583313965070),(1562,4353827965996922167366),(1564,576514084792131672),(1565,68915893012529460567990439),(1566,8929061897423448850567),(1569,837755302665371783),(1572,7084067686645966094400),(1574,139101174407344),(1575,76472970675214403706912936),(1576,4612194984015663161404),(1578,1116991675178483832),(1579,1067455378080784550),(1581,12685058198),(1582,106115490029744),(1583,9298194954321929101383),(1584,842272647530389658),(1587,133603213639815),(1588,8412557571908487667847),(1591,869296444586426414),(1592,8486470661085238181951),(1593,16308813971),(1594,73148498426729669305155752),(1595,16175112368),(1596,8965982407169705893952),(1598,113811802939530),(1599,91269532639374),(1600,1089988764011003926),(1601,2914864813214439653390),(1603,481917598943272974),(1604,842272647530389643),(1605,846779546632274067),(1607,118209849475219),(1608,127005942497455),(1609,8523422685585539956886),(1610,4058693567217867997198),(1611,9298280542513306992820),(1612,127008022921391),(1613,136904432885932),(1614,1139543210835968173),(1615,1026919682631098536),(1616,927840490828922958),(1617,32989308600346),(1619,4908912642093823551924765719675014),(1620,15435948079),(1623,569508637365048019613859307578),(1625,4243188036150669549590),(1628,98967590600800),(1631,1035926881885814886),(1633,873799494524919946),(1635,70376663924798),(1636,16711983320),(1637,13825335343),(1638,873801144396546223),(1640,132502896590993),(1643,101166211080327),(1644,837770697841623155),(1645,932341891634380939),(1646,8523413693231168536719),(1648,8892294512816187367510),(1654,70376663924795),(1655,1121529912375124149),(1657,1085473625216540847),(1658,436884902144081968),(1659,9187577548526832779416),(1660,508942496181977136),(1663,842269349196734606),(1665,563012080190840879),(1666,101713214709819),(1667,864786796167815192),(1668,96218610016398),(1669,806203161198420015),(1671,626472924550663518751311913154),(1672,8892357563211104788625),(1674,896279553872953431),(1676,131955220668463),(1677,7600923328665922953231),(1678,105564793995327),(1681,1134986277444886544),(1682,995410430440046736),(1684,98410317701146),(1685,1089988768037789724),(1686,927827290380263451),(1688,15571148995),(1691,75264524637588223847415976),(1692,563016480385097815),(1693,8707655931444491026493),(1696,1117025762320244814),(1697,133605092663449),(1698,55614646467887307575132207),(1699,76171514087164425658630323),(1700,1080977168656080974),(1701,508960090314367005),(1703,576496490458251311),(1704,1080962878159519856),(1705,138545579434077),(1707,9187573055923462537397),(1708,1121529913448792245),(1711,35667554911710304935796786),(1713,9187523499831867146419),(1715,1026919682966642856),(1716,869262905857409130),(1717,1116994970222714923),(1718,9335169500120178032760),(1720,1080966172666880043),(1722,12349391001),(1723,1080963428250927248),(1724,126451824091242),(1725,1117010369157455950),(1726,1085497266461581488),(1728,1139543209829400749),(1731,139104932790453),(1737,126458199466074),(1738,1135033564296872055),(1739,8486186877131357364311),(1740,136353804116058),(1742,1089975026156241062),(1744,75264672153005564112576664),(1745,6789212565475876470904),(1748,8486470663288825249942),(1749,563012082338586703),(1751,136355684073591),(1753,1117019163908300858),(1754,1117012018358452376),(1755,124808999395466),(1758,1116971880411979792),(1759,9298280542513307066518),(1760,8929151952371149709393),(1764,8929273574304798638249),(1765,1117024656970113136),(1766,1080990362393010288),(1767,1090003066655006832),(1768,1089997567486255182),(1769,8855400994426829062223),(1770,1040450275608486038),(1771,481918149437284378),(1774,9150553451042148909206),(1775,8486371572000918749358),(1776,69823878775441777262977166),(1779,126458199466090),(1782,594267438040160714766235852838),(1785,1121528813870317761),(1786,1080990368768385136),(1788,75264672256576809394880656),(1789,1035937327380496551),(1791,127008761061545),(1794,8855401009271242760281),(1797,117657945587801),(1798,1035945572509343772),(1799,7896044216647773003834)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577435 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ada00dc01b0075 0x2f3431481f10f76 0x1bbc65084db1602 0x12cc6988a570036) (w 0x9744f3854b0152 0x6434e403b929a 0x44006800709b2 0x24140da8a091462)) (q (w 0x2a4245854b0076 0x279c52b84b31a62 0x2a61668cc68077 0x2a205fc18b0a09) (w 0x162c5b0855d16da 0x340038cbf0a6e 0x6c26d84ff0022 0x2a605f84bf071e))) (q (q (w 0x1574663858d1661 0x32fc29b858b16c2 0x6c008800d000e 0x33605f84bf071e) (w 0x265c1c985eb1495 0x12f4066814900f6 0xf7c1b740e3817e 0x162c2c6861314da)) (q (w 0x331a074c509135a 0x3a4071413b8036 0x3341dc81f1017e 0x331a071c0a90a12) (w 0x2852074c0011952 0x1f540f883b906de 0x1634117418b8a12 0x162c07180050316)))) (q (q (q (w 0x2a605f80a9019a 0x2a205fc997136d 0x1f7436c40a99b0e 0xec05440cd8dca) (w 0x122c68740a9854a 0x3d41aa843c81c7 0x876277876e8317 0x1c5bd87bb0029)) (q (w 0x90e0a4801b0022 0x2db4153cbef0265 0xb400185c0856b 0x36455442c195aa) (w 0x229433642c3800a 0x32166c3670bb2 0xb0416182cd054e 0x9cc133857f109a))) (q (q (w 0x34c12142cd8b06 0x10ec153886e8487 0xb3403d80810486 0xed448282b513b6) (w 0x162c2c683ad0762 0x140c4dd884d1992 0x9cc133825d0afe 0x2b7432542438b06)) (q (w 0x9cc1218715031e 0x63e1cc801b0b06 0x1ad400a87d318e9 0x3c00986ed165e) (w 0x63c2a580e30012 0xed42c6858b109a 0x2a601d801b0152 0x1b54297827f0e7d))))) (q (q (q (q (w 0x6c39c858d0b16 0x127a01dc03b0152 0x4da0c7c9e30686 0x142209bc3250bd2) (w 0x12dc2854243876a 0x1d442308730854f 0xb3612085f8856b 0x1d4213ac2751ab1)) (q (w 0x139c663432596ea 0xce66a587468657 0xd2e4ae85db1299 0x331a1b0c4f3198d) (w 0xac45b6436b89ee 0x11243f6436f8566 0xe2e07a868486f7 0x21421dcc44b08c9))) (q (q (w 0x95a1d3c3a70752 0x1dfc5588d510482 0x59c40743d182be 0x1e8428c84b087ab) (w 0x2e843b043d99b9e 0x219c3a880630e7a 0x1e541ec84c7023a 0xaac37f83d50b1e)) (q (w 0x16340b4878d07a2 0xa54125865e87a3 0xf561e881670326 0x2ac414a81cf0239) (w 0xf440af877f07aa 0x9641e8c167101e 0x2e6c0d88d5087ab 0x22a1ecc24103a6)))) (q (q (q (w 0x1fc07043df84da 0x1dfc1ea822307a2 0xf5643182290bee 0x96a1f1cb571101) (w 0x17da1e8c3d107aa 0xf4406980d91132 0xfce6a8817f07ab 0xd040ec806b042d)) (q (w 0x34c1e8443f8332 0x66402282948883 0x1c8c01184410296 0x110612083d1049a) (w 0x76221fc14f087d 0x98c220843f1716 0xf44127872307e6 0xf6408d829487e7))) (q (q (w 0x934127877f01c2 0xfcc0c9815307a2 0x944407829481c3 0x1e41e880c103b2) (w 0x3040708c8b0bee 0x26bc33e40c187a2 0xf540d88d510562 0xa5c144825502be)) (q (w 0x1e843ce87610182 0x1e7c070858d0b1e 0x3040cc8b8a8183 0x330a060c3d10e46) (w 0x46e07083d10e46 0x16344f682471479 0x3841e88251052a 0xc407858f0182)))))) (q (q (q (q (q (w 0x46c0cc80791102 0x46c0cc807903b2 0x5240a3820e8183 0x46e2ad8cc681c3) (w 0x229a107c0dd108d 0x30121e8c14d09b6 0xf5604289970096 0x17ac4218199116d)) (q (w 0x99c63e800307aa 0xf560a9814f010a 0x13021ecc55d002d 0x16040a783f3869e) (w 0x1064409443f891e 0x114e2798cec8883 0x81400b832b0f2d 0x13ac1c1446d8dca))) (q (q (w 0x12061ec8cc68707 0x1304184834f1a8d 0x1246111822b192e 0x74c24ec1f110dd) (w 0x308218fc223063e 0x157c34b83c30092 0x17d412680c30432 0x1260b9822b0452)) (q (w 0x331a254cbc31a6d 0x357c39844b18f72 0x1ccc39f873b0e72 0x22543b644b7915e) (w 0x13461f78cf68993 0x5a27ec41b0c31 0x2bdc1cb45378abe 0x15ce18d85e68a8f)))) (q (q (q (w 0x12202fc37300bd 0x66418f404981b2 0xfbc3f28552863f 0x13441f6811286e7) (w 0x37415980570866 0x12f402481030196 0x8ac64b84bf10de 0xfb6111824d1166)) (q (w 0x26c1f7c3b506c9 0x46409980511a22 0xc3408180cb0446 0xc7c25480cb030e) (w 0x1240cb800304a2 0x22cc64b84bf10de 0x8ac12682230696 0x308435d44d187da))) (q (q (w 0x5aa2bbc6c90d72 0x22141ff457985a2 0x154099459d91ce 0x32c1f6843309a2) (w 0x94418f84a9097a 0x12fc437804901ba 0x88c1a588b3192e 0x29421f6c22b049a)) (q (w 0x13466838d1d0af2 0x12a4308459f998e 0x22cc0248251063e 0x93411582230696) (w 0xacc02b8372863f 0x26c1f780508697 0x40c688806900aa 0x65c00180cb030e))))) (q (q (q (q (w 0xd2c18f822310de 0xfb42c18553061a 0x8ac64b84bf10de 0x40c12688b30446) (w 0x15e4663431f8092 0xc7e2c6831e8697 0x22321a5c01b0695 0x2654149437380f6)) (q (w 0x8ac2c68c8107db 0x22bc18f85190696 0x1241b980dd0aee 0xfbe11580c304a2) (w 0x2cea1f6c58d07d9 0x1dc43bb8369052e 0x265441b829305d6 0x934115858d0922))) (q (q (w 0x38143b844a9863e 0x1464254834a8aa7 0x8ac06e88af063e 0x1af21a5c3ef082a) (w 0xd2c32186b90836 0xdcc06580dd07de 0x19c21a5c2510092 0x1d3c3788757159e)) (q (w 0x14dc20043ef90ea 0x277c60d44a987de 0x382c268800107de 0x84c09088c50952) (w 0x1f743a34213932a 0xfb446287590ee6 0x6e4109812313e2 0xd54021836309c2)))) (q (q (q (w 0xb2409943ed832e 0x1560d9805700aa 0x61c09982130135 0xacc1f640578006) (w 0x40c02a80510b1a 0xfb20c3c19700f6 0xe240c380570556 0x21bc0cb805500a2)) (q (w 0x278418a84870b1a 0xd2c24684a70942 0x30c111807b06e6 0x32c06e831f04a2) (w 0x8ac23e80490206 0x16343f3849080ab 0xc7c0018251049a 0xbaa02bc04901ba))) (q (q (w 0x15c12688370512 0x15e2c6822b08fa 0x320425b859d0649 0x22bc2cf88af0036) (w 0x6c34a847d0fce 0x32c06e80030186 0x12418f805500ae 0x15610c822b04a2)) (q (w 0x15e0cc807903b1 0x156024825100aa 0x435e84d10641 0x60424841878d72) (w 0x325c03c888103a2 0x94412682230456 0x1260248199063e 0x7465328a790b05))))))) (q (q (q (q (q (q (w 0x84e18c86a30ee1 0x325a18cc40910f9 0xa0a18fc271097e 0x9c418f82591926) (w 0x154111822b10de 0x22cc1398bf2863f 0xd2e2688812864b 0x315463785cd0525)) (q (w 0xfb613482631972 0x1b621f7c4d70c79 0x2cf44e441bf837e 0x184a254c56504da) (w 0x282a270c1771342 0x19c22e45778526 0x167636d862f0ede 0x167e46288ff0db5))) (q (q (w 0x240c49385cd0db5 0x248c2d4896e8b4b 0x17561338d568b9f 0x89c2a289a70a29) (w 0x2d5c577451584ce 0x176e0b487e70006 0x13322f2c1610e45 0x2e9c60944cd86d2)) (q (w 0x179e04281d71136 0x17a6102858d0d5d 0xa4412d802d0a8d 0x4045278687124a) (w 0x17e610286af0206 0x47404082491249 0x1b1c51b86ca8c13 0xa545c18c97052e)))) (q (q (q (w 0x9440a7814d02fa 0x1b344d6816f12c6 0x1abc362858f0d92 0xb940c34611840a) (w 0x163c364829504aa 0x184406580c30d76 0x249406e85d9009e 0x182406c8a4f01a6)) (q (w 0x30820c3c2050d5e 0x61c02a84d589aa 0x37406586b90c86 0x163c36486090186) (w 0x61e10286af0d76 0x15435c84d50c85 0x26dc2f580c30196 0x1abc1148141124a))) (q (q (w 0xb6226ac6b5040a 0xb6629a816b0b66 0x2f3426884750d8d 0x3474564861b088e) (w 0x99c00881330f02 0x81435782d90d96 0x1ae435d86cd0d82 0xf7c30f86430e2e)) (q (w 0x96c343807502f2 0x16cc4db811d04ae 0x61c54384d515c6 0x1abc2c786c90d76) (w 0x32cc35e42d9840a 0x2b8c32182d90186 0x2a1c26a87170d72 0x163c36486bb030e))))) (q (q (q (q (w 0x17a42fc82050d5e 0x2f843a341878d6e 0x3f43ac87730992 0x1b6c5d4822b150e) (w 0x81412b82190e6a 0x16cc045826d0b72 0x163c64b42d9822a 0xaac1548cb902fa)) (q (w 0x16cc045826d055e 0x24141f5895c855f 0x59431f82111be6 0xa546ef82eb032e) (w 0x1c5439a869b055e 0x1b6c02a82550252 0x2cf410280d901a6 0x16cc045826d0aca))) (q (q (w 0x8a441942af85b2 0x47412b8b990db6 0x22c13682d9055e 0x16cc14985b3040a) (w 0x85a0c3c1870af2 0x24441288295121e 0x179c081819906e6 0xabe005808510c6)) (q (w 0x163464b80651971 0x210c12781331912 0x7c448888810b1e 0x22640cc8373055e) (w 0x37406c85b30206 0x21459786310196 0xfac3ec42af830e 0x161c16cc5811236)))) (q (q (q (w 0x2204421824f00ca 0x16cc026804f03b2 0x2cbc31880dd01b2 0x11ac4b0404d810a) (w 0x4e4707804d0b72 0x32c15786dd0db6 0x61c10280c301ba 0xabe00180fe809b)) (q (w 0x219c0728b2b18fa 0x3dc5948b2c87bf 0x2cbc1ef813301f2 0x2b5a1efc08510ce) (w 0x31f407c89971686 0x81436d83df011a 0x2e121efc8670b66 0x59c40a80e5051a))) (q (q (w 0x40407d8b2d0266 0x13443383df10c6 0x1360c38085165e 0xf7e4c28b2b07a9) (w 0x2cbc1ea82d90389 0x31f400188b3010a 0x125216cc08b04da 0x18fc534835d0f6a)) (q (w 0xb644408169009e 0x8dc1ef80dd0196 0x22c13688b318fa 0x2142d9804d115a) (w 0x220407f404d830e 0x2640eb40ff8096 0x8de44081690c7e 0x161c605806510b5)))))) (q (q (q (q (q (w 0x93c57a83151236 0x213c0ec88430132 0x3fc11b85d9009e 0x36406e80cb0c62) (w 0x21459785b30186 0xa6c04c8996846f 0x2f4438b8e0e8537 0x2ea433386d90162)) (q (w 0x8140b38359027a 0xf7e5c38b2c86bb 0x214433835d04b5 0x764082828d165e) (w 0x219c1ae83df000a 0x4840928b2f010a 0x2cbc11b88670536 0x2cb2026c187009a))) (q (q (w 0x1b543848101123a 0x4740268187040a 0x1cf45658506846f 0x1d0c39981b712da) (w 0x11e4337816b1942 0xdbc45182410b1a 0x73c2c782950e7e 0x16e40ad815f039a)) (q (w 0x61c39d87370b7a 0x96c02682050daa 0x61c45a883f0e72 0x13436a81010452) (w 0x8dc03f8691040a 0x61c4318187009a 0x8de102804d0daa 0x2164102888d0da9)))) (q (q (q (w 0x8dc06c80d30d22 0xd7602681870376 0x105420e85830e81 0x1ccc65082471842) (w 0x9441278295121e 0x163c39f835d02be 0x193442c81030332 0x36406980cb0d22)) (q (w 0x131c39882370186 0x61c0dd804d0daa 0x102448d404d840a 0x4ac0af8ab0830f) (w 0xa0a11bc25904ae 0x8fc6d1826f0a46 0x95c4ec8b2b02be 0x22c136856504b2))) (q (q (w 0xf7e1288b6886bb 0xf7c5f888f51479 0x1d0c14b81ab1a92 0x9b40f6826f05d6) (w 0x19ba1efc35d0116 0x1cc4326873511f6 0x1d0c06e80cb0246 0x57c51e8ca10a96)) (q (w 0xf7c1ae808b04da 0x11d654284c088d7 0x8fc4b88581069e 0x7cc5b289f314d2) (w 0x1c2413688b30aca 0x13460458bf1015a 0xf246ce858b0595 0xf7c23584d105d6))))) (q (q (q (q (w 0xf7e1ae808b04da 0x11ae5b6815f1549 0x11ac0d5c1ab109d 0xa1c45986150a2a) (w 0x1346045826d05d6 0x28f42d08247091d 0xa1c17584d11b3a 0xb62268c08b04da)) (q (w 0x9b40b4848f01ba 0x125431f42d98116 0x22ec015832d027e 0x15aa24ac0e703b2) (w 0xd3c44884950046 0x29a411f8581087e 0xb645f88613015a 0x8e0fc808b04da))) (q (q (w 0x224416cc0850929 0x29a455f834f0982 0x9b45f88613015a 0x152c51a443f8116) (w 0x8c21f8a3d039a 0x7e4045826d1166 0x151451a402383e6 0x27cc5f88a3d039a)) (q (w 0x13440f981ed0046 0x22cc2b2835d07be 0xe5a011c08b04da 0xe520f9c2f705f2) (w 0x22ea17cc39706da 0x9b450885810936 0xca4219435d8116 0x39c1f588bb1bc2)))) (q (q (q (w 0xe5417c83bc8653 0xca40e284b90936 0x5dc5bc81ff06ba 0x22c13688b3142a) (w 0x1e821b6c2510052 0x13b433e86e3056e 0x331c29b8746856f 0xf942a18a07056e)) (q (w 0x126c29982f90626 0x22cc0e28a110972 0xaf40f980010526 0x22c13682eb0576) (w 0x4a4194835c838b 0xa40b28b79038a 0xdb4045826d1166 0x5342d082ca838b))) (q (q (w 0xbac0e289cd175a 0x944045826d06da 0x22c6fc835c838b 0x7140a7816f0252) (w 0x1dba0e2c1190052 0xade36d8297012a 0x19d43bb82a10ad9 0x1b6c3b7818d0246)) (q (w 0x2a9c0ed829304da 0x35dc30988bd0b16 0x4a4045826d154e 0xa4c15b8001038a) (w 0x7140458bf10432 0x13b42d841c58002 0x9643d4876f0ee2 0x1b6c045826d038a)))))))) (q (q (q (q (q (q (q (w 0x4a400082930ee2 0x7141498734838b 0x8e02680230002 0x71615e81ff154d) (w 0x1ea436d8d450edd 0x5dc00082eb052e 0x4a42d7804d02be 0x7fe01185d104d2)) (q (w 0x7fc15bc58b0c25 0xada0ffc269029e 0xe42165c269029e 0xd143b087e10316) (w 0x1dc46538119069a 0x62e069867d0dc6 0x15240c58d0b04ad 0x15045628297057e))) (q (q (w 0x5f400082eb175a 0x57c0b1817702ca 0x1cf437187950596 0x62e134804d03fe) (w 0x22c40c589950045 0x22c4011418b8046 0x23dc16c84c083ff 0x181c4ec8a3d069e)) (q (w 0x9b4496854b157e 0x40ed8dec857f 0xaf4137815b154e 0x162c15f8d510c26) (w 0x2654391826d0b5e 0x4a4011804d0e7a 0x1b6a165c1ff0316 0x184c0ad800108f6)))) (q (q (q (w 0x76c2c5826d125a 0x5b45bc82bd154e 0x22cc2c5861318ea 0x16bc026826d125a) (w 0x17440ff818b0252 0x11d2165c0230596 0x28f42c5834f12e2 0x152c55f860713b2)) (q (w 0x9b41378ca105b3 0x224415f86128653 0xafe2c5826d02d2 0x2bc40038b790c25) (w 0x9bc194858b057e 0x22cc0c581290596 0x27aa0c5c1ff04da 0x33bc13a8bf1069e))) (q (q (w 0x62c4ca41ff844e 0xc641ca40238046 0x2a9c28182c30232 0x25740c5c3c9044e) (w 0x22ac2c084bd1422 0x9b45f88259015a 0x27e433a42758046 0xafe2e386db0eb2)) (q (w 0x1ba43b384cb0879 0x3742ec8355057e 0xaec462811901b2 0x9d46d1820105d6) (w 0x96405688ab12ba 0x8c2b2826d17e2 0xa5c2bb427597da 0x15946d18201154e))))) (q (q (q (q (w 0x62c045826d0432 0x25745088581097a 0x2fc412c80ad1156 0x8c13a808b04da) (w 0x25742818b548317 0x894113823f130a 0x10ca13ac26d04a2 0x39c08c80dd0b76)) (q (w 0x28546f9895d0a9a 0x9d6136827504ae 0x8ec123895d1399 0x8ee1368275154e) (w 0x27340148aa316f1 0xeb4160402984ae 0x6dc56a85091732 0x2a9c0148da30a42))) (q (q (w 0xa613688b30aca 0x22cc014820115a5 0x22a014c23b04da 0x62c014823b97da) (w 0xa6011804d0002 0x62e0b78dfb126d 0xa4103895f0475 0x16a448140298046)) (q (w 0x16bc6b688de84eb 0x1d5215dc5a90116 0xd5412c80dd0fba 0x11241ca83930c2e) (w 0x18c4d287650a06 0x17346b682eb0576 0x16a4045858b083e 0x53c6e489a48577)))) (q (q (q (w 0x9d415d82bf9226 0x162c00085cd0d02 0x16a41f6808b0246 0x244c14b85ca84eb) (w 0x20ca15dc0230db6 0x182160c1190c16 0x52c12c8115163e 0x1c544d682c111ee)) (q (w 0x20406c8c4280c3 0x1dcc26480608297 0xdc3a340618ede 0xe541c9832d06aa) (w 0x26943ac88330a06 0x82c0a5806112fa 0x19d415d8cb9189a 0x66c13a86db0ee6))) (q (q (w 0x48c2d7858b07da 0x16a404585a5009a 0x345201bc0230052 0xe5c3a380619816) (w 0xfc02185eb0297 0x13c49c814a8337 0x1dcc3ac819b0372 0x5340aa815311fa)) (q (w 0xe5c03087548297 0x13c0dc40619272 0x107c3b280610086 0x17447e814b0b9a) (w 0x32741358243075a 0x80426d83d1057a 0x54c0a681551b02 0x22c2c58123006e)))))) (q (q (q (q (q (w 0xa601180290b52 0xa439a85cf0525 0xa6011804d0002 0x75401bc11904ad) (w 0x328c14081890432 0xa5c13681231a5a 0x7ec2e7808b154e 0x17601180290daa)) (q (w 0x5a423e883503ad 0x2fb42c583d1193a 0x9b4134808b16da 0x1860fd8c7704c6) (w 0xb320a5c26f189d 0x184143886d07aa 0x2db20cdc23b03f6 0x31dc0a5819b0356))) (q (q (w 0x1860fd806110da 0x1840a7814d08d5 0xa402e81fb18ee 0xa62c680238046) (w 0x377c50088370921 0x17b202ec26d154e 0xaa465c825502fa 0x8ec13682ab0512)) (q (w 0x116c09e40618b1e 0x46464582950936 0x15d40a981a90bda 0x9b412a825702da) (w 0x5f6553883700ba 0x126c20989df0e8d 0x8a46df825903a2 0x18402e817d00aa)))) (q (q (q (w 0x1cd43b7858f0ee6 0x13400082930e2a 0xa411d826d132a 0x45414a405d8046) (w 0x2de41548c5d0392 0xc7c12a815f02ce 0x22cc02e812b046e 0x8c014823b04da)) (q (w 0x17624d89ea8053 0x2fc4030c05504b1 0x163c011411584da 0x274c0738b0c8257) (w 0x11f46f9895d04ee 0xaa462e886d142a 0x95c0958bc316f2 0x454483831f18d2))) (q (q (w 0x8c13688b30b52 0x163411d40298052 0x104a011c0290046 0xa619683cf01ae) (w 0x1bc43808d5f0de5 0x4ae45786fd0df6 0x9c4030c06104a9 0x2ad4054417d82c6)) (q (w 0x122430d40a986fa 0x6ae20f801a8337 0xcd201dc5a90075 0x174c49841b9800a) (w 0x7460ca82148393 0xe8a10ac26d07d9 0x2e54026423789d6 0x98e102845c8487))))) (q (q (q (q (w 0x922055c5cd0155 0x2dbc0264249800a 0x9ae168880684d3 0x261a13ac3111395) (w 0x174423941838306 0xa066f9895284ef 0x63a144c2050d51 0x6c352418f9a62)) (q (w 0x5660ac85628557 0x100215dc2fb1579 0x11407f42c18abe 0x3fe007829a808b) (w 0x2e7214dcba30099 0x33244ac42cb810a 0xc6616884828623 0xb5e16b801b05bd))) (q (q (w 0x2aa0c3c02b030d 0x13b413540ab8aca 0x116001804484d7 0x2f3a194c26715e1) (w 0xc0c3c743358202 0xd3e06b8422868b 0x103214cc0d10531 0x256c317435d8a4a)) (q (w 0x8c62681db0416 0xafc65c420b93b6 0x2eca15fc58b1b02 0x15441748c9d0252) (w 0x85417284db0b56 0x16bc2d2820b057e 0x22c42c6858b0b66 0xdf411d808b0b9a)))) (q (q (q (w 0x87c16342158046 0x5a42ed85ab0682 0xb94163cbaf09b6 0x7ec626814b08d6) (w 0x1c5423e82150b2a 0x163445885cd0ed6 0xdf4045823b0b16 0x24c1dd414b8046)) (q (w 0xdd4546850903ae 0x8c1be81fb169a 0x22c45889a5090e 0x1832049c23b0b46) (w 0xba464e8375151a 0x169410582bf1972 0x168c2d389130126 0x8c1be87750296))) (q (q (w 0x22c42d985af0b1a 0x18ea0a5c23b0116 0x17342d7899f0252 0x4a446d420b86b6) (w 0x82e2e6837d0416 0x35b462682c716d9 0x42ca81fb0126 0x1d946b4872b0416)) (q (w 0x11f4243814b0b9a 0x21e443b88b1134a 0x8ec2c5858d0b66 0x22e011837d0116) (w 0x21c2049c1291259 0x1dda0a5c1db190e 0x1382105c5c50ba2 0x8560a7808b04da))))))) (q (q (q (q (q (q (w 0x119a11dc3291971 0x1744011837d0d46 0x24bc4bd42bf8252 0x1db42c682c78976) (w 0xb96045826d1972 0xb1e045826d058d 0x22a172c5d105c9 0x69c2d542e98952)) (q (w 0x9b40988cf70866 0x89c54241318116 0x28f464881a792e2 0x12e4098892d13b2) (w 0x2afc30382b90652 0xdf4172814f0a96 0xfd4045826d0046 0x85616382148263))) (q (q (w 0x4c615f81310415 0x22c1368b0500c1 0x162c25785b30b5e 0x9bc175800103b6) (w 0x54c2d985af057a 0x1ddc045826d0262 0x172098c5c50ba2 0x16344ca405d868e)) (q (w 0x2eec55589fa8417 0xdf40a9826f0b16 0x9b406e82570046 0x5a411d42b98116) (w 0x1c540bb82b90422 0x9b406e82590252 0x2ec59a42118116 0xb1c0b1815f0a82)))) (q (q (q (w 0x2a9c62682bd1b46 0x37412b82590422 0x1594011837d0252 0x26543a3808b04da) (w 0x4c410580bb8ba2 0x4033862e8263 0x9b4011826f038a 0x162c2ca41c58116)) (q (w 0x11f406c87e68417 0x8ec0b48b2b0b16 0x18bc03386bd0416 0xdf43bb81c50252) (w 0x16cc045826d0046 0x17142e880bb07ea 0x2ec2c687768177 0x2ee2e885c50262))) (q (q (w 0x3542098c0670c6d 0x4137820b05b2 0x9b4011837d00ce 0x18da0e2c58d0116) (w 0x7162d981c50252 0x9b4137820b05d1 0x9b415b420b8116 0x1f840d742118116)) (q (w 0x8c3b88d690ec2 0x164c083808b0aca 0x2083c0bb0dc6 0x3045e5815b11d6) (w 0x9b40e2810700c2 0x2ec2d985af0116 0x48c33e4107932a 0x84205dc1070176))))) (q (q (q (q (w 0x2a12083c08b022a 0x69c19441af92e2 0x8c1be814f0c0e 0x22c136825917e2) (w 0x2a9c15482e8834f 0x31d20e2c08b0592 0x85419482e904de 0x846045826d12ea)) (q (w 0x9bc0b481a705d1 0x1db41028480834f 0x41c14985410db6 0xb1c3d880bb13b6) (w 0x313455382bd05d2 0xdf4045826d1796 0x31345e5820b0046 0x69a105c08b04da))) (q (q (w 0x84410a808b04da 0x24e04981a78416 0x24c08385b10edd 0xa4c27c86db040a) (w 0x2ec01181a713b6 0x24e2c6820b03b6 0x1b6c3a385611021 0xfe429382510826)) (q (w 0x5344f689cd1bf6 0x1dc401184f902a6 0x27c4149876d0eee 0x9b45d680bb0126) (w 0x27cc14141078116 0x22c1368565139a 0x28ec34d414d8126 0x5340a7816313da)))) (q (q (q (w 0xa4c045826d020e 0x16dc05d809313e2 0xa4c38a808b04da 0x41e04980bb13e2) (w 0x1c54045826d0b6d 0x24c05d89f10526 0x1d1c29b8810829b 0x36fc36d805d0826)) (q (w 0x13e4128822d0452 0xa4c3bb87710046 0x144c04980bb13e2 0x1a6c51c808b04da) (w 0xa4c083814d02da 0x2ec045826d13e2 0x2e6457741078126 0x2cac08a8891162a))) (q (q (w 0x22c13681691922 0x29a41f98580829b 0x9b42478595047e 0x2fc4083814d0126) (w 0x2a9a0d3c08b022a 0x2e645b1820b96ce 0x4541368565167a 0x41c0a681a703fe)) (q (w 0x45410542118116 0x7b44e0420b8116 0x85408c820a842b 0x69c0ff821117f6) (w 0x9b45f88259015a 0x69e083814d0116 0x91c4f68523006d 0x2eb404981cd154e)))))) (q (q (q (q (q (w 0x41c0a6826d034e 0x243c55340378116 0x22c0ff82e903da 0x41c0a681a702be) (w 0x10541884037806e 0x17dc00a830109ae 0x7e44be813d0d36 0x27b4123854d05d6)) (q (w 0x9b45d68093006e 0x69c0b3808b029a 0x300c5d64037820e 0x95c12c8b23020f) (w 0x9b4011837d01ba 0x53601b80030116 0x1db20d3c3390045 0x8c0d385611a96))) (q (q (w 0x48c70641a79bea 0x5360a68d93034e 0x23144bf8ced0db5 0x24c05d814d0246) (w 0x536011837d0f62 0x57c14a82e70389 0x24c43181990092 0x40c045826d00c2)) (q (w 0x163c4f64049806e 0x1845d680491bf2 0x24c045826d029a 0x1ea429440498252) (w 0x27c414987710252 0x24c05d802306fa 0x29a208ac08b022a 0x7b45b289f3035e)))) (q (q (q (w 0x96408a82870bfe 0x2cf4011837d17e2 0x3c045826d0aca 0xde02480370016) (w 0x1a8c4c080670705 0x8c1be81290c5e 0x27c4149876f0ee2 0xdc05d809302d2)) (q (w 0x285428640378092 0xc1c1a689d311c2 0x22c01b85a904da 0x7ec61d886c8093) (w 0x18401b8565167a 0x29ea049c08b04da 0x39c2c0804907d6 0x95c049828115aa))) (q (q (w 0x1844838c69063e 0x16a41368565167a 0x18f2024c0370116 0x1e6a049c0670252) (w 0x16a4374809304c6 0x22c0118049006e 0x39e2e382928177 0x81401181290b39)) (q (w 0x56c05d80e70db6 0x24c0a540bb8092 0x8c27d8d9d05d6 0x39c3cd86e904da) (w 0x24e04580370b52 0x1594100820713e5 0x45601b808b04da 0x45455382970129))))) (q (q (q (q (w 0x1ba43cd8093022b 0x12401b85a901ce 0x22c05d8bf10432 0x2fc410c81148127) (w 0x2ec04580490db6 0xb5417540e78126 0x1b6c13680e71b3a 0x4a431780670092)) (q (w 0x8c04980bb0116 0x1642049c0930ede 0x142205dc13d045a 0x10cc1868bb311c2) (w 0x95c25e8a1101ba 0x327c67982cd048e 0x8c1be81d5121e 0x4a44368565167a))) (q (q (w 0x7ec0918901024e 0x16a4024809313b6 0x39e01b808b04da 0x2a341dd83030175) (w 0x33cc17481b70a12 0x46403c825704b2 0x48c48080e71732 0x276c0fd886d0252)) (q (w 0x8c1be80490126 0x22c01b85a904da 0xde0f0862e8047 0x106c33084470ca1) (w 0x1261fa847308e2 0x22e06f80d70291 0x1b9a049c25f184d 0x2bea05dc64504be)))) (q (q (q (w 0x18f2073caf30302 0x45631086231432 0x275a094c4610e65 0x2ffc3b3414b82ee) (w 0x45608a862e829b 0x1d0a0bbcdab0db1 0x2d643704181888e 0x199c15186e8834f)) (q (w 0x60439941af910e 0x7160fb849c8303 0x7b63a084f50f21 0x1e920fcc8c707a5) (w 0x1ecc46841ff981e 0x8c09c420187d2 0x81e20a884a8273 0x82e37f839f0ddd))) (q (q (w 0x10da108c35301dd 0x6245ac421598ce 0x91e1bc85048477 0x8b425a857b0a61) (w 0xa430a812f15be 0xa656f822d079e 0x4be337829d0ddd 0x28a09dc0230275)) (q (w 0x145e340a384e6 0x9b62878aba84c7 0x9be5e683771311 0xa061e58427081d) (w 0x1f2421c89c5070d 0x1bf42e4870506b6 0x1bbc08e80630b1a 0x1bf427981c68507))))))))) (q (q (q (q (q (q (q (q (w 0x223c0ad81cf0002 0x5ac0c48047027e 0x143c09680630dda 0x314437f413f823a) (w 0x23cc3818aa30dea 0x1f2414b80dd12ca 0xa4c46182828527 0x16345bd87050de6)) (q (w 0x8a40bc82950482 0x163c37e87010212 0x9062f5802501ba 0x299420983151929) (w 0x1bcc1ad87c90bfa 0xa0e46784f90dfa 0x9045c088570002 0x18c06e858f02d6))) (q (q (w 0x37414142418bd6 0x5ac5c0800100c6 0x17ac1208ac110ae 0x1c0409f80dd0b1e) (w 0x331a09fc0dd0b1e 0x9060b5801b112e 0x331a141c27319ad 0x162c20b42938aaa)) (q (w 0x28c01a802e8553 0xdf442b80d90fea 0x12ec198816d0046 0x1c0c37d84a50972) (w 0x1a2c378855b0ac2 0x1341b040358046 0x8c051c01b06fa 0x8c05186fc856f)))) (q (q (q (w 0x28c05b80008147 0x8c345837d009a 0xae606c86768147 0x289c14942bd81e2) (w 0x6c1be804d08fa 0xd4051858f0046 0x22ba01ac0230d16 0x2a1a051c58f150e)) (q (w 0x7c407442938b1e 0x142426e836681d3 0x4ea15fc0031386 0x134000804d1952) (w 0x28e14980a306fa 0x59c58b802b0ae1 0x28e00180a30106 0xa4e011801b0961))) (q (q (w 0x59c00180a315dd 0xfc418942c78106 0x10c4077834d0b06 0x240c582f9064a) (w 0x941638273019e 0x7c016816302da 0x340c3c9401f8506 0x4e46fa85610dbe)) (q (w 0x1dc46818776804b 0xb1c14940cf8db6 0x151a0b1c37d009a 0x62e19880030102) (w 0xb6a141c0051879 0x158436f8793053e 0x1c15f81db01d2 0x97413382710b16))))) (q (q (q (q (w 0xe5401689ff0586 0x62c011801b0102 0xc0028035071e 0xb1c00080a30272) (w 0x2ada074c37d009a 0xe3c07480df0102 0x2ad4239876a81d3 0x6c0048a81082a)) (q (w 0x3a41d683990046 0x106c3dd8618857f 0x8c00d896908e6 0xd407483b50732) (w 0x28c09c8003000a 0xdf402682c70002 0x195a161c2bf003e 0xb2609c841b06d6))) (q (q (w 0x22bc164836b0ed9 0x13420a85830a86 0xb56011801b06fa 0x1343b6856106d5) (w 0x97416a847306fa 0x2fcc00089050586 0x28c09c82c7003e 0x1340748399057e)) (q (w 0x8c00d800906fa 0x7c6cb40e98316 0x62c20a8a810272 0x1f2c011801b08e6) (w 0x2a0200fc18b01d2 0x1f2c00f80a3035a 0x62c07480230036 0x95c4f58d62803f)))) (q (q (q (w 0xdf40268a5e835b 0x8c07489290036 0xafc0d68258857f 0x2a0406f894f0852) (w 0x15841ec858f0272 0x7c0dd80e90316 0x6c1be804d0962 0x62c07481bb0046)) (q (w 0x3f606f80fc803f 0x3a407e88af02c5 0x1f7c6fa41ad8316 0x9740c580e902c6) (w 0xb740ed8d3a857f 0x164038837105c2 0x11fc0038ab50766 0x37c58c858f0342))) (q (q (w 0x9c40d682bf1502 0xdf4026825d04ce 0x8c00d80090006 0x1e00f81bb01d2) (w 0x253c12c810704ad 0x7e074818b01be 0x3f2038c12111ad 0x9207ec0a318ce)) (q (w 0x7c0b188af0b16 0x3a40c5800701fa 0xbc04b8394800f 0x2a0406f832f1176) (w 0x20c0b381d7058e 0x34143bb402581d2 0x163c2c5801f0db6 0x37c4a7800514ca)))))) (q (q (q (q (q (w 0x9400080071502 0x58a00fc37d009a 0x1db400f87470ac2 0xdf40268001000e) (w 0x1e0c580e9004a 0x284c223858b0e09 0x1bd41ec86f3057a 0xefc011818b0df6)) (q (w 0x1c01a80df129e 0x200fc003000a 0x941be804d056e 0x1c01186fd003e) (w 0x7e00180b6800f 0x2522012cdfb0821 0x6142624097829e 0x3642fd40b78942))) (q (q (w 0x1d448f40e981a6 0x41e232879881fb 0xc4c1a1835d151d 0x28ac4f388731452) (w 0x58463b826f156a 0x28c441841638966 0xbe4189418595a6 0x10941e582748317)) (q (w 0x111c3b641a18612 0x1e840f5863c835b 0x16e42d68beb05c2 0x17dc681868a83d7) (w 0x4843e042759056 0xcb45a2818a856f 0x2aa4147825a8317 0x2a143f380050056)))) (q (q (q (w 0x365c3b642bd88fa 0x1b143ff8664857f 0xac2b88aaa8587 0x5a44a387e7004e) (w 0x6240cc81a6858f 0x3640a180791102 0x31cc23b804d040a 0x20fa0d3c16908fa)) (q (w 0x69e23e81a70a56 0xb56364858f0fd5 0xb520d3c579034e 0xdf42ed42d98af2) (w 0x23464c42e5809a 0x20fc11c8d6685cf 0x9c015821b03ae 0xb9c3f389ff07c6))) (q (q (w 0x5a44a38819090e 0x1341be81a705b2 0xdf417382c6834f 0xb0c02642e9809a) (w 0xba42bc86b90786 0x1af2161c1a70a1e 0x187c36285790486 0x5b43f880630516)) (q (w 0x23406e810904b2 0x15e417487eb0586 0x143c23e81a70a1e 0x66444041a7834e) (w 0x5a4448821f0232 0xba623e82e88587 0x1fc57742eb8b1e 0x8ec44043018286))))) (q (q (q (q (w 0xb9423b830100f2 0x13437082e918e6 0xbac173820502d2 0x3474134861e85cb) (w 0x9a617285790242 0x47c2d9834b1a39 0x69e13481a685cb 0x111c68e82eb0db5)) (q (w 0x1b6a0d3c205034e 0x16cc090862114c6 0x472134c205009a 0x16cc53142e781b2) (w 0x19464042eb809a 0xc0e06180551816 0x144569830f06c9 0xacc08881d91222))) (q (q (w 0x47c4308303052a 0x1e40cc8c610b1e 0x1341be85b30006 0x17d2028c4c701f6) (w 0x34c06c81730ae6 0x44602685b90186 0x99c0e7878115a5 0x22d45608c0b1216)) (q (w 0x1dcc3b584690452 0xc0e03f869b0e8e 0x16cc175844f0c31 0x90c31542eb888e) (w 0x18c18182eb0e9e 0x163c0888121023a 0x47c263804d06fa 0x69c134805101f6)))) (q (q (q (w 0x1db4223844e80a3 0x195c0d3874d0b66 0x9a42638051023e 0x22143ff4051834e) (w 0x1343a686790f16 0x163c2638051034e 0x16f4226811c8223 0xc6c2dc865c8487)) (q (w 0x1ffc0264269809a 0x175c18e849685d7 0x14e40e985dd02b6 0x16640ed81e901e6) (w 0xa8c2d982e308ca 0x11e4349870b0e92 0x112c088858f0ea6 0x134263874f02d6))) (q (q (w 0xa3c5c58bb881e7 0x79c17141e98332 0x7a415185b301e6 0x3ce263816b0e1a) (w 0x56c14a8acb0599 0x1d5467080610446 0x3cc12e825f199a 0x16f42dc8acf0182)) (q (w 0xf1c23c816b0896 0x1d4c088874f05d6 0x131c38681e90b1e 0x1c3431582330c9e) (w 0xc6c12140c1898e 0x1d42079c04d06b6 0x7a46688471073e 0x19c438687470182))))))) (q (q (q (q (q (q (w 0x2314263804d0b66 0x14f2060c0510b26 0x2ac4ab82310736 0x1dcc5b08471062e) (w 0x30b43ee82f30782 0x1342dc85b306b6 0x79e0b582a3034e 0x1dbc3cb8e0b0641)) (q (w 0x49406180d903ce 0x1cc08e8cff1a12 0x164c462858f098e 0x1a820f3c0c100a2) (w 0x1e5c11983c304d2 0x144088858f0e3e 0x370435341e98182 0xd6c61683c30ee6))) (q (q (w 0x163c1be81e703d2 0x3040288593118a 0x19fa088c04d0222 0x304088867b143a) (w 0x1442c9804d118a 0x3a45eb40c18b1e 0x2f4a074c1030f9a 0x5ca088c25b02ce)) (q (w 0x183c2fa835b0fba 0x3a4225811101b2 0x30408081030522 0x306028804d0b1e) (w 0x1b9c05d89bd0a61 0x145411383bf0926 0x7440ac8c2d019a 0x46410f81390956)))) (q (q (q (w 0x1b4c36e80dd0196 0x116443040bb840a 0x119402640cd809a 0x3a4078811c81d3) (w 0x31c450d813881d3 0x334074806300fe 0x1b7c1be85bd0176 0x14406082050b12)) (q (w 0x1854026835b02d6 0x23c437140bb834e 0x6bc10285890176 0x5ac02885930182) (w 0x14610280c10dc2 0xefc1e18da90d71 0x1b1205dc04d06fa 0x86427486b9176a))) (q (q (w 0x2ec12b82491732 0x1b0c026837d023a 0x2ee28787eb0af2 0x30c06e85730d71) (w 0x15e4361804d0b72 0x1b12060c1a700a2 0x2ec04686b901e6 0x15e40d386c30182)) (q (w 0x2ee02882d900a2 0x3062bc805105a9 0x1a7c35c808d09a5 0x40408186870182) (w 0x199422580bb01e2 0x2ee02887eb0af2 0x6e4274812d0bd5 0x1341be86b901ba))))) (q (q (q (q (w 0xb6428787eb0af2 0x1442238d1c8183 0x3ec06083f505ca 0x69c02887eb0176) (w 0x171c61740518046 0x5c50f873e8177 0x1443d240cd8ec6 0x814372858d0ec6)) (q (w 0x17d2079c17101d3 0x6ac3b941198662 0x1b242798796825b 0x3ca0b8c12d01e6) (w 0xb0c2e141a78356 0x3a400b8cc702e2 0xb7c38040178356 0x5e00b877283cf))) (q (q (w 0x3363cb80e90199 0x1dca0f3c1fb03cd 0x230a0f4c3991372 0xb465185f501e2) (w 0x7540eb81890c7e 0x5c404283950dca 0x87c0ed81e6843f 0x5c4074879d03d2)) (q (w 0x1b9433f82a1025a 0x7fc3f640e98f4a 0x2141c983550ec6 0x1d8a0f3c67f02e2) (w 0x14c09b41e981ea 0x328c21e81a50072 0xdf40dd8763021a 0x18e40ff817103d2)))) (q (q (q (w 0x3cc27381e70132 0x1e9433f82a1025a 0x6240f48ca28073 0x214074803903aa) (w 0x1b9433f82a102e2 0x4b406640398f4a 0x2140b840398072 0x9ec091803880a7)) (q (w 0xe61ee87010b26 0x177c2e1849b15e9 0x3360b8850b0dae 0x280c3a988170789) (w 0x7543d185c30832 0x1c9c1be80530076 0x11cc2ef841502e2 0x14e3b980cd0732))) (q (q (w 0x24140c8854f0b55 0x1e0c28085df0762 0x7dc0f88b610e4e 0x8fc64840cd82e2) (w 0x5c42d585c3048a 0x64448a85c281d3 0x2d84393878301d2 0x3a60b881f703e2)) (q (w 0x13fc23e88190b85 0x1c0444580cd01d2 0x328c14b805303f6 0xe43d2827b02e2) (w 0x11b201cc12d07ee 0x1e7413d87730356 0x12cc0c740398072 0x8e441f4053836a)))))) (q (q (q (q (q (w 0x3a60658b2a819b 0x3ce1cb804f162d 0x2aa086c1691581 0x2202091c16702d2) (w 0x5c42ef85c3010a 0xe601c8189034e 0x219c0808119162d 0x218c2ef85c3010a)) (q (w 0x5e0d38171002e 0x3c443380dd1339 0x5c400b86e50072 0x1e5c273879d0bbe) (w 0x127a00bc1a70b86 0xe64c484b3071a 0x4fa00bc0170ee5 0x1bba08cc023161e))) (q (q (w 0xe34284412d810a 0xa1c0b480b7128e 0x4dc2e48cc6826f 0x1ac423e816b0036) (w 0x14ec1c341378046 0x251c18a86fd0dde 0x206a09fc0230d62 0x6c09b85650656)) (q (w 0x11f437e848d02d6 0x2ccc09f41378046 0x315c09b85b510d6 0x11f40b480630396) (w 0x29a209bc0230d62 0x4fe4a3816912e2 0x4fc59989c70de1 0x6c2b2881b09ce)))) (q (q (q (w 0x5c37e848d02d6 0x8c358816908fa 0x250c2f587e6827f 0x4fc262850302e3) (w 0x2c025804f1552 0x75c5778d670006 0x5a437c8463026e 0x8c358847d1032)) (q (w 0x10746244137851e 0x99437887030c8e 0x6645be89a904ce 0x254209fc0230dda) (w 0x8c0cf81490192 0x140c02381708193 0x2dc0648341009e 0x86c09f88190dda))) (q (q (w 0x4dc41f8c910056 0x5c23e8947062a 0x5c601186b102d2 0x359c5bd83410fd1) (w 0x20fc0b486f904ce 0x11f409b8c910436 0x5c20c8c0230d62 0x4fc0c880c90096)) (q (w 0x20fc648802b0436 0x5c0b486ed026e 0x1ac423e8947062a 0x1e4440402b8046) (w 0x17cc01186b10056 0x1bb426281f116f6 0xf8c073816903a6 0x8c358802b08fa))))) (q (q (q (q (w 0x1bbc11b8622826f 0x34c345807d00d6 0x123409b85651036 0x11f41f18947062a) (w 0x1ac4015888100c6 0x8dc096407d8046 0x7140f786ff0c46 0x2cac41f823916f6)) (q (w 0x74c073806300fa 0x251c18a802b1102 0x1ac40b486f908fa 0x8c63c402b8046) (w 0x8c35881690056 0xa1c11381c480fb 0x5fc1d740e79922 0x6a401582171bfe))) (q (q (w 0x5a403e81d71102 0x2582096c0230d62 0x1bc42ad841d0c06 0x13c06186471272) (w 0x11dc29d84ce826f 0x172437785eb0fce 0x1bf4001804b026e 0x9942ea87030312)) (q (w 0x89c41f86f901ce 0x6a409681f716f6 0x5a403e81d71102 0x2e2c01186b10056) (w 0x7dc5bd8227107e 0x22040eb81a9025a 0x1ac40b486ed00fa 0x1bba025c0230056)))) (q (q (q (w 0x13c49c86f316b2 0x36dc03588810312 0x2dc23b883f0dfa 0x89c648826702d2) (w 0x7bc0fa8b7b0056 0x12c01186b103fa 0x1ac08d86f080d7 0x89c64882670e06)) (q (w 0x7d437f8b7b09ce 0x5ac00d81fd03de 0xac01186fd0d62 0x163c064406b8096) (w 0x1bfc46a870480fb 0x99c0cd8bcd0b16 0x62414386fd00fa 0x1f9c23b883f0b92))) (q (q (w 0xac345822d1352 0x1dc37681d30682 0x1ac037816903ae 0x1f601186b10096) (w 0x1f4138811b0e05 0x172411689a90de2 0xd0403780770d16 0x1ac14381d303ae)) (q (w 0x1ac40b4802b0096 0x8c376816b0036 0x12e1aa8b068057 0x19a2035caa30589) (w 0x1eac643406f81ea 0x21c52c81b880ef 0x1f61fa87b7182a 0x214205bc0dd1355)))))))) (q (q (q (q (q (q (w 0x5a064c443088a 0x8c00d411b8b1e 0x4b6601840e8037 0x5a09bc50f0b21) (w 0x260c610413f8b16 0x64603f82e682e3 0x5a0cdc01b143d 0x14437441a584c6)) (q (w 0x4c6098873c834f 0x8ba0d4c01b19d9 0x89c00b41ab8a1e 0x72e2988016838b) (w 0x5a0eac50f08f9 0x147c00b41e78a56 0x7ee00d82e083d3 0x11ca0ffc01b05c5))) (q (q (w 0x6c409421b8036 0x89e1e58016843f 0x5a117c50f07ad 0x6c23842318a5a) (w 0x8ae1158016846f 0x5a11cc543002d 0x6c16e422d845a 0x90e00d8822847f)) (q (w 0x21a2124c50f10d5 0x143c486425f8a1e 0x9a600d888284c7 0x5a143c8e9002d) (w 0x28ec00b428f9456 0xb0e00d896a8543 0x9fa16ac50f1555 0x143c56c427f8036)))) (q (q (q (w 0xb4e169801685bb 0x2cd216fc01b1871 0x143c55442e18a1e 0xb9600d897285c7) (w 0xb6a173c01b0d55 0x6c4e342db8036 0xc0e54e801685d7 0x1eea188cd43002d)) (q (w 0x143c45443178036 0xc7e00d8d4e863b 0x34aa192c50f115d 0x6c4cc432b8a1e) (w 0xce62878dae865f 0x2eea00ec50f0039 0x143c6e843438a1e 0xd2e2878d40868f))) (q (q (w 0xcd21a6c50f0959 0x6c0f243358a1e 0xd4e287851683cb 0x13a21aec50f0c4d) (w 0x6c03243658a1e 0xd9e287846280cb 0x139211ec23d002d 0x43c00b436b8036)) (q (w 0xdb600d8ad0821f 0x1ef21b8c50f0945 0x6c18c43758a1e 0xdde2878baa8633) (w 0x11021bcc01b15b9 0x6c02443838036 0xe1e2ea80168093 0x325a095c50f0255))))) (q (q (q (q (w 0x143c25b438d8a1e 0xe462878a64871f 0x114a1cdc515002d 0xa400b439f8036) (w 0x85610a80168053 0xba2164c01b0591 0x6c04e42e98a1e 0xe8e00d8968813b)) (q (w 0x5a0a2c01b0289 0x6c22742a98552 0xa0e2878282875f 0x5a163c50f058d) (w 0x6c1b042818502 0x58e0b180168037 0xaf20d0c1a1002d 0x31cc00b42bd8a1e))) (q (q (w 0x5e073801686c3 0xc2073c7e30dc5 0x14077817b024a 0x2b612580ad014e) (w 0x1d843af818d04d5 0x10b409640ef8db2 0x9cc42088bf01a2 0x2b40538210825b)) (q (w 0x9cc6c385870356 0x5ee2ab813a815b 0x1db4261827f0db5 0x21459588b50542) (w 0x1fc03c869b01a6 0x1b6c1ac8ac08423 0xec60698005040a 0x6921dec0d318fd)))) (q (q (q (w 0x15743a383c18052 0xec4069813b0ac2 0xec61de81690eda 0x5a410ec21d0ed9) (w 0x1d1a1d8c3b1077a 0x1db42b0855d034a 0x64c3c086a0877b 0x1401186db1752)) (q (w 0x227c0f543c781a6 0x1a842be8ab500b6 0x29c2af8747081e 0x20fc1b080b1016a) (w 0x34c00983bd02d2 0x8c37a825d010a 0x9c41338011078e 0x1cc10882730ed6))) (q (q (w 0x24240d441eb8762 0x99c00883c703d6 0x214108827304e2 0xf120f5c76b0762) (w 0x2c0098005156a 0x15c401684568423 0xba06dc0db000a 0x377421a840506a2)) (q (w 0xd4641e8758805f 0x1e6a06dc07f01b5 0x20aa1d8c75f00a2 0x884348858d0772) (w 0x40c3e6885d0c1e 0xee606d80f10202 0x73c14a8297047d 0x131c1148ac104ba)))))) (q (q (q (w 0x35408e81090232 0x2f6c1dc80db0cda 0x7bc00640db8772 0xdac37741f583ea) (w 0xee61cc823686d7 0x21dec0f910c1 0x1aea1e2c5bd09e6 0xf1e366800100a2)) (q (w 0x69e10281a70db1 0x1bf43778a0f0cd1 0xe1c30a839a8793 0xf2e59c875e870f) (w 0x5a437980ef13b5 0x1d92077c15b0046 0x8141e5813f02f6 0xca20bdc58d0db2))) (q (q (w 0x9fc09f4329829e 0xf3e2c686d90796 0xf462c681a90db1 0x26a434b808b16b5) (w 0x22e38881d30682 0x81404581db19f1 0x4e41998be90db2 0x2dac25083d10abe)) (q (w 0x9741b3817b04ce 0x1d841e580230de6 0x4fc0ea84a70b1a 0x276a045c3cf0eba) (w 0x1bcc3b0808b0fbe 0x3bc011858d04ba 0x22e1e7875d0b1a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,11677450286),(3,16711803015),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,8892371100398601494642),(12,1121523315976560841),(13,64878367195183),(14,74962256293718162583183475),(15,113811937157255),(16,109412682498185),(17,193),(18,69521204589650608743833750),(20,118211392725106),(21,15502671918),(23,5030574912670249091632906623893639),(26,963884129509785664),(27,648571127261962287),(28,75264524642109966758838415),(29,1139547611097399374),(34,963884131456082059),(36,1134990675491348560),(37,1022428723226173482),(38,639039),(40,8389353535),(41,75264524642109967228846253),(42,136901748482199),(43,102816082608267),(45,9334975834338937225364),(46,131957033328807),(47,111611974221965),(48,136901748523174),(50,1117019161760940129),(53,623997044324473749823011897524),(55,7084252335878412132379),(56,102264984445063),(59,72542633375179229123436558),(62,534855083633954557450133823626),(69,139104328556634),(70,14429921343),(71,8560329705974331457736),(73,4612231007312976240665),(74,481918149437308975),(75,1080969475833340048),(78,544971292194054161),(80,282280554316432100968563556392),(81,117661637238919),(82,75264524642109967228846280),(84,5132066196709630052102306700738752),(85,126452830773345),(86,5132066189152293990857102515683443),(91,7969961798432188923983),(92,7969952806079227412616),(93,68725987041360),(95,114363102052491),(96,8486367060702695964735),(98,75264118800224598531629260),(100,117269494288334069109948482),(102,1040433230896291990),(103,9298239979321207300143),(109,14429937839),(112,594269858843580798572375916678),(113,76473745672688416541237442),(114,12416393279),(115,8855301948774091194429),(116,127005942472857),(118,5050852365374812762992500056113287),(119,1080990916645544026),(121,932353986262294670),(126,8523422700980246069393),(127,932341340536184971),(131,9150125543098864492570),(132,118210050850963),(134,1040434330005061779),(135,121510464962674),(136,6899884020518714785855),(138,9298023806542314602512),(140,118210050441280),(141,1532018),(145,96218475602017),(148,927803652155605082),(149,8486466149787485339698),(150,136903627587737),(151,7600923335263932358715),(152,8855364976076176875535),(154,101712409403439),(155,16912957555),(156,14362820694),(157,7919747134),(158,873790146729820294),(159,2072690),(160,873796743799586950),(161,124804368777350),(162,64878769848367),(163,873791246241448070),(164,873793445264703622),(165,11879653526),(166,138546787246155),(172,8412526041763293757582),(174,807172572689278726433099333704),(176,136905372786883),(177,9187564043225575850098),(181,12885426239),(183,1035923583082487942),(184,574468862548852259710541946902),(185,10134569046),(187,6862751807502291689530),(189,139104865878106),(190,136901748400263),(192,1135020362305347662),(193,7932933201199121899654),(194,75264524642111064458494120),(195,126458401448087),(197,571993285735001815661434486886),(199,8560329705974331482318),(200,11745312903),(205,531483586009358398),(206,95669055742090),(207,102266125508746),(208,9187514494833447780466),(209,119304595710031),(210,8486470661086043594866),(211,16912957503),(212,7919747131),(213,837768498751094899),(214,1035896640617816155),(215,1135009371148263485),(218,1121528813870252205),(220,1035946124345983123),(223,6862837382493355384890),(226,12148170866),(228,62126769537071),(229,1099002567986659442),(232,132502896615563),(234,1859699),(239,436899197137412125),(242,1117024664419352673),(243,15235178610),(244,16443531378),(245,136900942913632),(246,1117019165250486383),(249,13893132430),(250,8412526042863006523531),(252,8855401041713345740944),(253,35738289111088),(255,35738154893360),(256,72846340947973834647601346),(258,516155),(259,119303521927233),(261,8855365002463449587776),(263,136349576257632),(264,75264155693711646371971219),(265,131955220938833),(266,8486344548203459952754),(269,6510280784),(270,15435948128),(271,6510313560),(272,932341339932147846),(275,118211795902578),(277,12550824050),(278,12013690994),(279,117661905338483),(280,14161436786),(281,873801143792377919),(282,644075225222864970),(283,6510313552),(284,136905641074802),(285,770174366729855055),(286,1017930627868434546),(287,35738289143864),(288,1117019164310880320),(289,35738154917936),(291,132506722214096),(292,963875881360449600),(297,864776896872423488),(303,1116998268691046464),(304,1117024663345430617),(305,1117027412326383731),(308,53332220182607),(309,508942495175229478),(310,9298280541962477576307),(311,1121528813870227632),(314,623994322433215862025000280111),(315,62128917250128),(318,2393609092689340831520927024373787),(319,63229301415995),(320,968391028141899890),(321,837765748025778291),(322,4462655056206179551408873255616652),(323,102815478497394),(324,3947959048583220944910),(325,118207299068047),(327,9187564043225643262066),(329,1080990366084022334),(332,1121528264047386777),(333,481935193411149850),(336,12349235314),(338,13960339651),(339,1085494517749383337),(340,864753807128240192),(341,9150620994036342464576),(342,1117010367815032890),(343,1035945575932190859),(346,8855401038957050036310),(347,5792840651227070472251),(348,13892796551),(349,75264524628593670587252920),(350,8523359645635244769395),(351,1035911484024758359),(352,517962341498273814),(353,563009333156601885),(355,8523413693231168610419),(356,4665484103397357294022277265342511),(357,8486466158037849686150),(358,136904768463029),(359,9298023757610624966720),(361,132505044328562),(362,127006076362867),(363,35738289143856),(364,105564794142783),(365,292766964886405167),(366,1121514518608420979),(367,53332488708184),(368,69520097600345405832347763),(369,837760800223543411),(370,35738087718941),(371,63229100089406),(372,127005338001471),(373,63229301284926),(380,113813212414094),(383,76169927342866526766587951),(384,8375659575213236043914),(385,102816686588018),(386,7084252336429174620219),(392,118209647943794),(395,35737886384145),(396,5534518653809225752590),(398,136353804116083),(399,35738154827823),(400,4243188036150737166358),(401,563003285842771994),(402,126458199466099),(404,1139547611030405301),(405,963856090151149596),(407,66527836299326),(410,968376735430303859),(411,846779546229489707),(412,136354877857907),(414,9150458864450562769030),(415,1135039612819472587),(416,96768768655499),(417,569517405434975541837914357875),(418,626472622171585122908306514120),(419,1035941171979771982),(420,4612122903329330552849),(421,1117005965272440910),(422,837770697506103411),(423,1035946125621051539),(424,113256140865562),(425,69521019991605481246343283),(427,118209513676942),(428,56523739179593322934091839),(430,950361787097858163),(431,102814606057614),(432,11141275762),(434,69521167655616869062197363),(435,1040455771220156531),(436,138554572120160),(437,7600923302829278887953),(438,53332421501005),(439,68915745429563624255717533),(440,1044962120431878259),(441,932347938948300939),(442,837766849215406195),(443,1135041810433212531),(444,53332153073689),(445,436899196600541213),(447,3947959051882494025745),(448,360331405865566222),(449,66526963794007),(450,495439944778039310),(451,136905372377202),(453,409863304178384925),(454,9298280537012527595635),(455,8486466157484066848818),(456,119311172780147),(461,136904365744242),(463,64878367170607),(465,648571127262019631),(466,64878769872943),(467,117269494288329120636485649),(471,53332488675353),(472,16912302143),(473,8412670175645416308881),(475,8892357580805304238225),(476,14026547292),(478,96217804750987),(480,1035946121862733938),(482,11677851755),(483,16912859182),(484,62266763962507974419152955),(487,139104327884890),(489,117661972979858),(493,294664187425529203101050404882),(503,9297807599673260384344),(509,531473140380483654),(510,396364601467912214),(511,531473140380483606),(513,531472590289027094),(515,14564352151),(528,1080978823225868465),(533,8412692696941886718105),(541,1035925782508257423),(552,62128917250127),(559,84671925928022),(560,62128917282895),(562,481935743771074586),(565,8412553066110105542828),(567,510074822127205710385287487535),(588,1040438178899705994),(597,132502896582795),(609,126457662529632),(611,118210050777151),(612,126451555524704),(614,76171181568331807917162538),(625,355820107844632593),(632,138552290541679),(638,5608458770086332391440),(648,4243215057748501389391),(649,14161477779),(652,16108011631),(653,14564319433),(663,15436726383),(671,72846267160992591470190726),(681,1080981568514555993),(691,105562847576088),(692,4612231019409416134716),(695,97318457401482),(697,35667554893689309088047126),(700,12885418031),(715,76167713706561583562055768),(717,76171181937670412097519674),(719,1135020368278552672),(724,139104932995265),(731,106664977285258),(733,1135039611141693582),(735,113809789468817),(736,932357286340444298),(748,8486466158039661658246),(752,3187015),(753,136354877857888),(754,136904701403248),(757,14429667470),(759,80273610948675),(760,1035908187906162790),(763,1080944184179867760),(768,1121528813870317721),(770,1116972981198831736),(775,80273610948714),(778,1884387),(782,4612167936026263920666),(792,873794545111908490),(799,114363102224523),(800,4464643538427194843158),(810,9298086840439994277935),(816,9298122867041077305433),(817,7896143326083057836171),(822,118207299010694),(827,113809789468807),(836,837749804301860922),(837,864771402066083904),(838,68725987041368),(839,121510397894802),(840,927821796849270862),(842,16107815023),(843,80273610948698),(845,80273610948704),(848,7084337940011500634262),(854,1135006073687965820),(863,76473745654659174557671600),(907,14429863999),(914,7158178974896439345290),(981,1080969473349263407),(982,623997044324460250020454170818),(983,508960089509019718),(984,131956832059503),(988,131956831797359),(991,1117019161626460249),(993,52780517941291),(994,1117012018828288152),(995,37783396511004687499534395),(999,1117019165250478158),(1000,12550717587),(1008,1080949679992873053),(1009,8855301932278463569979),(1011,8523413693231168536710),(1015,1135012665723912256),(1017,136354878636151),(1018,127007553347719),(1019,118209245298823),(1021,102266258858047),(1022,138548934877277),(1025,126455515504777),(1026,517963990765748250),(1028,132506722082992),(1029,109962371203209),(1030,118211527385238),(1036,127558852821167),(1038,1121523864993988761),(1039,963850593868234838),(1040,9297816617319285096494),(1045,1134987379708313724),(1046,1040449725382910154),(1047,75264155684704447117074579),(1048,1121528813870399654),(1049,657604169670852686),(1052,13825335386),(1053,1135043459901522039),(1055,127005539819670),(1057,576949579437753854169768378502),(1059,136353804116064),(1060,136901144289430),(1063,113811266068650),(1065,1117010367815278650),(1066,62871780364736984255660168),(1070,102814740168794),(1071,8523422700980246069387),(1073,102816082477195),(1074,14430003350),(1075,113811198787734),(1079,1026919683100868776),(1086,1035945575462789254),(1087,127558852591791),(1088,127005338452110),(1092,74961887021007882399752251),(1095,118210050703507),(1096,15503745190),(1097,968356393055764614),(1099,1117019164310954048),(1102,9297996736012726501434),(1106,118761685950611),(1114,12550865043),(1115,8486466158038588162219),(1118,16107552879),(1119,136903627522201),(1120,7449870383),(1121,113811198787731),(1122,16912711773),(1123,131955691233424),(1124,1117024664419229808),(1125,136354877857898),(1126,1040445877024571527),(1132,7084382987553988771984),(1133,9150512881256066572303),(1134,436899197540114461),(1137,118207567044691),(1138,33249407921889691792883726),(1142,69521130766659259036942470),(1144,563012083009683516),(1148,616566985867583820107105157180),(1154,8892357580805304344770),(1156,13825335392),(1157,136901144420502),(1163,9150666051479267565736),(1164,846779545692643475),(1165,1035947225669755014),(1167,8523422700980246069390),(1172,1080959577744744497),(1173,1080943079768596527),(1178,972895730905194646),(1181,7084252354570109820987),(1182,9187523502031762817175),(1183,118211594215559),(1186,7674777891947433508999),(1187,127008761233583),(1189,85218325913682),(1190,1121528813870317752),(1192,1116998273120706712),(1194,7084387452663326171179),(1198,1121530463808970936),(1202,1035925782508257414),(1203,11946737721),(1212,118211594494102),(1216,113256879095883),(1218,136904768397462),(1220,1121528813870252208),(1223,680106771759169623),(1224,7158178969948368552070),(1225,1040449725517127830),(1227,114363102093451),(1229,114363102445713),(1233,132506655146153),(1238,1035925232752582790),(1241,1085495067303846033),(1242,950344740036640859),(1243,113809789468811),(1244,68725986951197),(1255,1044962122311327951),(1257,1135039612752437449),(1258,563003285842837578),(1264,136904701657257),(1267,1121530463808970968),(1269,1080992019110232231),(1274,75264524642109967430238414),(1275,563012082338586641),(1282,896281202939060246),(1283,1040450275608510671),(1286,62266099870727869073277062),(1287,4612167953620597694493),(1291,9297996744808886403130),(1292,563003284097818672),(1303,68723839295536),(1305,116009685147786),(1313,10335969422),(1314,9187528005632128393366),(1316,8486466158589753491595),(1323,9335174030110903435477),(1332,136903694655654),(1336,118211594018951),(1344,118761685901447),(1345,563003285842886721),(1351,1085494518957662409),(1352,127008761258150),(1353,127008090284167),(1354,118209849499795),(1355,12349300883),(1356,873801144060690566),(1361,1121528813870096557),(1366,1121523315238314134),(1369,75264524556531677361733805),(1370,9187505488733838868674),(1371,8412683685340961161351),(1375,139104932921525),(1376,102815478497427),(1379,118211393167510),(1382,9335174029561080512725),(1385,1026919682631073959),(1386,9187564044322335940742),(1392,9187564043225576104141),(1393,11946631231),(1394,10134568984),(1396,1085463728873414798),(1397,292188609947429303471884066854),(1398,1085463729074946190),(1399,837765749099577482),(1407,9298276008122253246511),(1416,571997215260455925765106925736),(1418,873796744135131270),(1419,932353986262057098),(1420,968391031765778567),(1421,7711671320714378879023),(1422,35667554925223303646330918),(1424,837765749099683982),(1425,8486470663288824971398),(1426,1117012018828214457),(1429,127005942472854),(1430,7158124910807975280774),(1431,13893132463),(1433,1040455773166624934),(1439,8855432564711244300430),(1442,125908511481958),(1444,1035913683047768091),(1445,1597526),(1452,481939042305957930),(1469,864790096045736000),(1477,106664104747146),(1478,8892204438074592379026),(1490,1044962120163614886),(1492,85221144526906),(1495,9335169526511208620205),(1497,117112015798416),(1498,4243233078744013488178),(1506,126457662529583),(1516,544751652661578232786224021644),(1517,118209245298827),(1524,131957033476281),(1525,68723839295544),(1527,76473561164692741804105885),(1531,74959009283906837427200087),(1534,136349643120727),(1537,134704335896755),(1541,136353804386393),(1546,675620217716523094),(1548,83569997979735),(1551,119311374590104),(1552,517963990832963606),(1553,118209446797447),(1554,517963990832963654),(1561,4058576456583313965070),(1562,4353827965996922167366),(1576,4612194984015663161404),(1581,12685058198),(1583,9298194954321929101383),(1584,842272647530389658),(1588,8412557571908487667847),(1595,16175112368),(1598,113811802939530),(1601,2914864813214439653390),(1603,481917598943272974),(1607,118209849475219),(1608,127005942497455),(1612,127008022921391),(1613,136904432885932),(1615,1026919682631098536),(1617,32989308600346),(1620,15435948079),(1623,569508637365048019613859307578),(1636,16711983320),(1637,13825335343),(1644,837770697841623155),(1645,932341891634380939),(1646,8523413693231168536719),(1658,436884902144081968),(1665,563012080190840879),(1667,864786796167815192),(1672,8892357563211104788625),(1676,131955220668463),(1677,7600923328665922953231),(1681,1134986277444886544),(1682,995410430440046736),(1684,98410317701146),(1686,927827290380263451),(1692,563016480385097815),(1701,508960090314367005),(1704,1080962878159519856),(1705,138545579434077),(1715,1026919682966642856),(1717,1116994970222714923),(1720,1080966172666880043),(1722,12349391001),(1724,126451824091242),(1725,1117010369157455950),(1726,1085497266461581488),(1737,126458199466074),(1738,1135033564296872055),(1740,136353804116058),(1744,75264672153005564112576664),(1749,563012082338586703),(1753,1117019163908300858),(1754,1117012018358452376),(1758,1116971880411979792),(1765,1117024656970113136),(1766,1080990362393010288),(1769,8855400994426829062223),(1770,1040450275608486038),(1771,481918149437284378),(1779,126458199466090),(1786,1080990368768385136),(1794,8855401009271242760281),(1798,1035945572509343772),(1799,7896044216647773003834)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577435 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf3c3ae858d01dd 0x1024160813881df 0xc540618a69082a 0x3bc253825919b2) (w 0x5ec1e7875d0116 0x22e09f81d50b1a 0x3be1028caf0099 0x36d20bdc4df17dd)) (q (w 0x6c416241d3860e 0xb160ca8cda8583 0x1d92037c06f0de5 0x35f207ac68101ea) (w 0xe7c3b743cb89b2 0xf461cc821a879f 0x98a1eac3c302b9 0x121c04742638af6))) (q (q (w 0x84c11b408f8616 0xf666058c2087af 0xa3641f828d1101 0xf7637181df0cf9) (w 0x18ba047c485011d 0x19c18c43df89fa 0x279c122818487c7 0x7de0fb81f1129a)) (q (w 0x9c41338c9b1621 0xd6c348408f811e 0x40442e88050c1e 0x139c09d424581e2) (w 0x2e2c086899087d3 0x5a4051888106e6 0x1f9a086c085165e 0x5a403f810d03aa)))) (q (q (q (w 0x2944fa826c87d7 0x4340ea82c6814b 0x1c12086c58d078e 0x1e221f6c1af1276) (w 0x1b743ad80510b1a 0xfce09d83f1840a 0x1dea1fbc8190ef1 0xe6405d43f989de)) (q (w 0x122424385050803 0x5540a886ad0ed6 0x1dea202c75b02ae 0x76c18f4409878a) (w 0x5445bd800118ee 0x105e1f8815502ae 0x157c2ae8b450e95 0x31dc0fe83bb0276))) (q (q (w 0xc3c18584170a0a 0x7f61f88489090e 0x2d1420a82690e6d 0x1e1c3a5877913ce) (w 0x122c2ab855f0aba 0x16ac12383990276 0x121c24581fd052e 0x10143b583f10912)) (q (w 0x10220fec405027e 0x121c24283f907ee 0x37c14141fd83fa 0x13b42af83f2848f) (w 0xfc400081fd0efe 0x139c0d486dc8617 0xc3e0fe877f0ef6 0xc3c1fbc55d07ed))))) (q (q (q (q (w 0xc3e09f8487090a 0x2d1466481a30e6d 0x1dac2ab855d0f0e 0x1d2c1f981fd0efe) (w 0x1dec273830f0616 0xc2e0fe877f027e 0xc3e243848507ed 0x1dfc3b58c510eb5)) (q (w 0xc2c356829f03fa 0x5540ab815116f6 0x2072185c77b0dba 0x4d42c243f384e6) (w 0x5445bd84870916 0x7f43bf815502ae 0x1de44e787370346 0x157c2ae87870e96))) (q (q (w 0x121c242811b0aae 0x7f43bf830b0ed6 0x46a0a8c3f10002 0x5461858151061e) (w 0x1dfc1f883e90ef5 0x546011815103fa 0x1b3a0aac22f0235 0x7620abc3ed035e)) (q (w 0x321c36d40f381e6 0x55409c41a38ede 0x22da0d7c0dd015e 0x213c0eb82c502d2) (w 0x108433141fd810a 0x7f41e98309061a 0xbec0428b2d02aa 0xc2e06e80d9015e)))) (q (q (q (w 0x72458d83dd0ec1 0xc3e1be804d05ae 0x19a437a89b90e09 0xefc09f8157061e) (w 0xe641be804d0002 0x48405780dd02aa 0x374117830b0046 0x2ff41fe430f815e)) (q (w 0x2bc18781f887d3 0x106c13b41f981ba 0x2bc572869b0bee 0x191a13bc1af01b2) (w 0x106c70786611a06 0x8bc09f83fd0aa6 0xefc0618395062a 0x40d780cb0046))) (q (q (w 0x55403d837d009a 0xc2c0fc80af01ba 0xd5409f84cc861f 0x22f403d8393045e) (w 0x3740aa86db031a 0x1341858001015e 0x7e4187876f06fa 0x26c090805e861f)) (q (w 0x1d41ca83930042 0x38413b83ab002a 0x1a6c0a481470bee 0xbec18581f9061e) (w 0x3640658023015e 0x30c18a83fc8043 0x2b940d7841b077e 0x266c18b801480bf)))))) (q (q (q (q (q (w 0x134110800100be 0xbec58a896706fa 0x36451980dd006a 0x2b9420d83d1015e) (w 0x15841644015835e 0x302c20d89e70cae 0x241410d83e107ca 0xbec1be804d0732)) (q (w 0xf9c5ec403582a2 0xe4c1e9868f0086 0xa5c01a807b132e 0x13404481e105ae) (w 0xd60aa802306fa 0xe641da83df0435 0x2264f383e880bf 0xc5418483e51492))) (q (q (w 0x17c1ca840707a6 0x32c05783bf0186 0x1ec01081af01ba 0x8bc1cd405f802a) (w 0x11443f861500ca 0x86c4f38c0a808b 0xe64281804510fa 0xc241f083e50cc6)) (q (w 0x7440fe815907a6 0x13401a80010956 0x6bc06c80cb06fa 0x540aa807b0042) (w 0x54402f80af01ba 0x4fc16783ae802b 0x191c011822f0de6 0x32c01180af002a)))) (q (q (q (w 0x22200ac1af01ba 0x176448283e107ca 0xefc17d80c30726 0xdf44198021035e) (w 0x37406c80150196 0x100a01ac151015e 0xf9452489e7041e 0xe2420383d30612)) (q (w 0x6bc06e83bf0186 0x2bc00a869b0042 0xc5401a831501b2 0x210c1d18000806b) (w 0xaec4f3857f04ba 0x1160a8837d009a 0x1145fe820f07fd 0x241402783e107ca))) (q (q (w 0xe541cb82f9076a 0x20cc37a869b006a 0x3740d78021002a 0xdf401180cb01b2) (w 0x2bc1df82fb0186 0x18540e5401582a2 0xd625f881c8043 0x14fa022c1510625)) (q (w 0x544215405f82a2 0x460a880108113 0x1eb2006c1510019 0x54455a40af82a2) (w 0x51e0a88ab681c3 0x21ba0a4c151123d 0x544482415582a2 0x72e0a88c68835f))))) (q (q (q (q (w 0x217a0fcc151193d 0x5441a241fd82a2 0x8be0a88d10841f 0x56213bc151076d) (w 0x544062415982a2 0xaee0a8836e818b 0xeca164c1511acd 0x54423542cf82a2)) (q (w 0xc260a88ad285f7 0x802054c1510151 0x5440c2420182a2 0x3f60a880fc830b) (w 0x84200bc151002d 0x5440fa421182a2 0x5460a881f683eb 0x54c13381cb00c1))) (q (q (w 0x281c00a8dd482a7 0x2b840fbc0e10397 0xbcc17889d48617 0xbc417787ae861f) (w 0xbcc17a851c8627 0x4fc187872c85eb 0xbcc17783fa861f 0xdbe0758278868b)) (q (w 0xc3e389830f0e1d 0xe841348415016d 0x104205bc1210c4a 0x17bc49f802d0722) (w 0x3ec07c80f705c6 0x2dc134c0dd061e 0xe260f08318816f 0x2dc38380850d66)))) (q (q (q (w 0x17ac03180230dd6 0x37413481210c4a 0x2141e2871c816f 0x1c1c1d08380872f) (w 0x48431280b7072e 0xbbc13485eb00c6 0x106c1fd40b785e2 0xbcc177811f0c92)) (q (w 0xc3c05b870b0abe 0x106c1198648816f 0x1acc10286d105da 0x30d401186eb05a2) (w 0x2de05b87128467 0x1acc26382330e15 0x16e402682d10da2 0x1bac17982ef040a))) (q (q (w 0x157c1a242338046 0x1ebc3904269861e 0xbce17a830e85a3 0x192406588490432) (w 0x9a420c841b0e52 0xe32134c30f0abe 0x12cc2c68ba50496 0xbb411183130e42)) (q (w 0x2441374223861e 0x17ac35080e1010e 0x2c05a80b1081e 0x12cc09689850356) (w 0x37405b802305da 0x88c168830f05aa 0x1c2c17882ef0e0e 0x1ca42ae871904d2))))))) (q (q (q (q (q (q (w 0x1c4c10c82f30aae 0x2d42f74091861e 0x244003899303fa 0x15742ab87190e52) (w 0x374187821905e6 0x24638982690e16 0xa74396858d0da1 0x8c375823f0546)) (q (w 0x374048825704ba 0x19ac11982690e16 0x7e2048c713016e 0x1c1205ac15302fa) (w 0x2de1be83c9027e 0x54e25d82710719 0x4ea036c06d0239 0x484506417d8f62))) (q (q (w 0x34c07b800b000a 0x88e0dd829283f3 0x5ac3fd82e9027d 0xf0c14d42338046) (w 0x81407786d884d3 0xd0c112836481df 0x37438b808d0506 0x5ac3fd804d06fa)) (q (w 0x81415642838046 0x32c05682588527 0x1b6c7078ae304e6 0x3bc20a8293034e) (w 0x2b610282830272 0x69a077c2731ae9 0x69a056c0ad027e 0xf1a056c0ad0466)))) (q (q (q (w 0x81605681a78b1a 0xba4119c0230af2 0x69a141c0ad0236 0xcd406041a781b6) (w 0x37406d8259042a 0xa0c056802307ea 0x16e458e86c48183 0x30435c831b0b7a)) (q (w 0xa0c01185790d86 0x341a10ac15b009a 0x1b2c06180cb0c82 0x16e410a806104b2) (w 0x30435c831b015a 0xa0c01185790d86 0x8c16c4215809a 0xf0c3884215842a))) (q (q (w 0x864115860f176a 0x95c004870d0e36 0x30414188630e4a 0xa4e0568215116a) (w 0x1d5c62f8b1d0f25 0xdf42de85b900a2 0x2bac3a2429b809a 0x46c1d8829b0eba)) (q (w 0x1342de85b90b1a 0x56c0608283015a 0x2fdc61087108183 0x30c45a8b1502e6) (w 0x18414980cb01b2 0x30412a80ad0606 0x85405680c100ae 0x1442c6882a80af))))) (q (q (q (q (w 0x40408180d910ba 0xdf412240c1815a 0x85602680ad0206 0x9a4056858d0761) (w 0x76c0eb424581e2 0x1d9a12ac16700fe 0x9540ff82a30b1a 0x2b402b825d02d6)) (q (w 0x85412286730046 0x4420b5c0ad01f6 0x2b4060816b0456 0x8ec0ec40c18466) (w 0x1d3c3a68479009a 0x1fc0b3828d050e 0x1ae440f81730e8a 0x15e408181010182))) (q (q (w 0x15c011808d015a 0x2b2088c1910183 0x2d6434b416b8236 0x13430785f108f2) (w 0x2d6402641918312 0xfac3e8819083ff 0x6640888057011a 0x1a5a0b5c16b015a)) (q (w 0x34c415805180a2 0x304056811d0b1a 0x2b4088819902d6 0x11e40ff86ba82d7) (w 0x15e408d81890d8a 0x1b0c056816b0046 0x5ae0b580230af2 0x234026837d0579)))) (q (q (q (w 0x5ac056811b00ae 0x15e40288820809b 0x76403c87d10046 0x13411981110b1a) (w 0xaec350404d815a 0xd640e781cd052a 0x5e407280230222 0x15c026824f0496)) (q (w 0x15e410280c1015a 0x14609d804d8046 0xafc3a640578a5e 0x2b63f0821e811b) (w 0x8fa060c83f0001 0x39602686ff01ce 0x282073c1bb12c9 0x134121823f02ea))) (q (q (w 0x446130821e8143 0x3020b5c04d05cd 0x30602687b11a32 0x5d63f082070dfd) (w 0x5d46ea829903c9 0x4420bac771000a 0xf72088c7710fc2 0x21241168a990786)) (q (w 0x140ba87510222 0x49c3b0800b0026 0xf5c3b8811f018e 0x47c09287710fc2) (w 0x4460b48360818f 0xde2093c8bd0a32 0x1d4432d81210426 0x1d844c7886682eb)))))) (q (q (q (q (q (w 0x17840ae417981ee 0xde404883a9074e 0x427b82df0886 0x196c3be863702f2) (w 0x1d4470283c30b6a 0x31c093817506fa 0x1dc4090804d0ec2 0x8a42df80c082bb)) (q (w 0xc841ee80c30202 0xf0c06387710aa6 0x5743b081270ea2 0x49e01181328183) (w 0x3060ae80c1018e 0xc5a0aec1490a31 0x264c289817584ba 0x21431b80010f72))) (q (q (w 0x30406a86ff00ea 0x3540ae804d0046 0x392060c6950182 0x230c63e80f704ba) (w 0x396011827b0016 0x18c03a89290631 0x144b280b10bd6 0x401186ff0182)) (q (w 0x5d431b415d809a 0x5744c980fd0a26 0x8c37f80e50002 0x18c18c40e5809a) (w 0x5d6060805082bb 0x1d843b885531505 0x1e8401186ff018e 0x1d440ba855f027e)))) (q (q (q (w 0x154c05640e581ca 0x34c07241758ee2 0x34c08881a481cb 0x98c0bd87a082f3) (w 0x103c5f58d5101c2 0xd7412e826704e2 0x373455681691932 0x4c0fc81791b96)) (q (w 0x8c37f80d304f6 0xde43a8417981ca 0x4843b8821302f2 0x4ec07280c70cb6) (w 0x77a072c04d0182 0x1dc40ba80ad11c6 0x31c069867d0ec2 0xcdc0e340ad81ca))) (q (q (w 0x396026823f052e 0x223c08c825d02b6 0x403182290212 0x1406a80db023a) (w 0x2b437181010182 0x16343d040c1809a 0x2b437187610d1a 0x31c06085530ee2)) (q (w 0x30602681c2815b 0x7ea063c04d0381 0x13416b40d5809a 0x4ee026823e81b7) (w 0x23e20bac04d0335 0x1340004179809a 0x5ee02682ea8003 0xcba0c4c04d1905))))) (q (q (q (q (w 0x13467a4191809a 0x51602681448333 0x32200dc04d0035 0x13447240918122) (w 0x5f6026817c8193 0x142026c04d0445 0x16a4054419b89f2 0x7062ae85728153)) (q (w 0x264a0e1c0230679 0x1b8a0e3c1cb0722 0x18043cc41cf942e 0x7fe654805083f7) (w 0x8160118375042d 0x81e4c282671279 0x2bba10ac33900a1 0x59c118800314e2))) (q (q (w 0x3e40ab42179846 0x1fcc02842238206 0x8c606983c08457 0x14206ac1db01a9) (w 0x332c0284233978a 0x8fe19280508477 0x1bf206fc0df028d 0x5ec40f414792aa)) (q (w 0x9560d48688848b 0x279a130c55700a1 0x2caa131c26f01c2 0x82415340cd819a) (w 0x9a613087748413 0x104a141cd1900a1 0x2146c4110722 0x5fc164429395de)))) (q (q (q (w 0x72a0bfc1d703b2 0x25e40224299882a 0x8e4010429b90ca 0x54206429d844e) (w 0xaee12f8050854f 0xe1420a83150821 0x1bd4377820b08a2 0x554058805a8417)) (q (w 0x5560a080a7044a 0x20f8c1f10001 0xc7402841938326 0x1b540498742844b) (w 0x25746d0894c8127 0xf542f08090857b 0x87c10d8c250676 0xafe57680008123))) (q (q (w 0x1e62164c367122d 0x2caa168c79102d6 0x9cc07442d782fe 0x36e14b80da81d3) (w 0xb5a050c1dd0141 0x4ea0eec169019a 0x5c09f825d02ae 0x4e216bc1bb0056)) (q (w 0x6042b442998532 0x18c06441818e86 0x326253839502b6 0xab620a81cb0559) (w 0x105420c81cb0271 0xc740ea801c85b3 0xb26164800085cf 0xd72174c9470001)))))))) (q (q (q (q (q (q (q (w 0x13c57742eb8816 0x5ec09c42ed9102 0x28bc14f80a085df 0x1d644c0880485e3) (w 0xbd612381e485e7 0x5fa181c12304b1 0x96a0bfc3030246 0x48e091817f038a)) (q (w 0x11200fc01f0001 0x23620bfc089126a 0x27d44c4894d02a2 0x14e259818f00a6) (w 0x6d41048abf0309 0x109452b41518966 0x12cc0a88277031e 0x5e42cf415182c2))) (q (q (w 0x20620bcc8c502ae 0x99c54a418f83aa 0x35e06b81a4838b 0x98c0708377081d) (w 0xbac25341a584de 0x98e214826c8413 0x542136c2710699 0x10940c5415183aa)) (q (w 0x62e0f9848d0396 0xc0e39a84eb0ee1 0x5fa185c1610615 0x1141938089054e) (w 0x1b64156889c82ff 0xe0c14c42a78db6 0xe8405d421f843e 0x10540e587be8533)))) (q (q (q (w 0x11943c542ad9816 0x2187c75d1692 0x59c000415f82be 0x20e041800082cf) (w 0x21a03fc07f0001 0x75c00040878376 0x6760dd819c83af 0x2106c1bb0419)) (q (w 0x5a400041d983b2 0xc4e0dd87b882d3 0x203cc0790001 0x734000407380e6) (w 0x2160428000839b 0x20f7c1ef0001 0x6ec45e4195832a 0x5be0dd816e862b))) (q (q (w 0xb8218dc6630001 0x2cb400042e18376 0xc9e59780008643 0x2197cbaf0001) (w 0xd040004335971a 0xcee4338000866f 0x219ec6310001 0x6ec56a434198fa)) (q (w 0xd1657480008687 0x21a6c8550001 0xb2c00043599102 0xd9e42180008597) (w 0x21bac8190001 0x6ec0dc43779932 0xd4e0dd83528373 0x21bccbdb0001))))) (q (q (q (q (w 0x12ac00043819186 0xe160dd89ac8707 0x21c8c1bb1005 0x6ec21d43978d42) (w 0xd3e0dd834e8743 0x20acc1590001 0x74400043a3962e 0xe9e41f800083a3)) (q (w 0x21d4c1bb0add 0xdcc00040ff81fe 0xbee17d800086e7 0x21d5cc910001) (w 0xc0400042c7858e 0x960dd80248603 0x21d7c7f70001 0x6ec03e4017802e))) (q (q (w 0xec64c8800080fb 0x20fac1f50001 0x7ac00042c5858a 0x886110800083d7) (w 0x21d9c3bd0001 0x6ec0fc43b79642 0x44608880008377 0x20fcc2050001)) (q (w 0x3a40004205842e 0x336066800081d3 0x210bc2f50001 0xb5c000418f831e) (w 0x9b6136800085af 0x2079c0f30001 0x48c00042ed85da 0x7760ee80008247)))) (q (q (q (w 0x1192000c2470001 0xa040bf42478892 0xa06090863282ff 0xb740708acd0089) (w 0x236046868c85eb 0x1bcc1dec4190121 0x1b8a1e0c7030dea 0xc5402843c5828a)) (q (w 0xf2621681ca878f 0xf4604283b70675 0x2aca1e9c01b0f31 0x1bc6eb43d583e2) (w 0x124217828e87af 0x13ec2f28399035e 0x50c09e88308093 0x8840b382928287))) (q (q (w 0xecc19d808501ee 0x1db40c88774835f 0x64628c801f03ca 0x644147c1d50591) (w 0x2f406d81128593 0x4cc59f8097118e 0x10431f81db0132 0xedc17681d70196)) (q (w 0x4440ee83590526 0xb2404281690056 0x201206dc0230322 0xd320c8c3c304fa) (w 0x4cc0f782cf00b2 0xb740d7830d0066 0x8c06e82f5025a 0xca40ac8327000e)))))) (q (q (q (q (q (w 0x5c2019c26d010a 0xd9c06180cb049e 0xabc027833b03b2 0xcc09c82cb0bb2) (w 0x4dc04280070116 0xb1417d403381b6 0x27ac601858480b3 0x3442168259081e)) (q (w 0x3fc09988bf04e6 0x17ac11081af158e 0x214011802901ba 0x1154142408b800e) (w 0x94401081330472 0x7d40ec80150196 0x10c1b1833b0582 0x2c1578059009e))) (q (q (w 0xe6c04585d90596 0x214003813f0c2a 0x8606d80230066 0x65431f809903f1) (w 0x5a41ac81d70526 0x62a019c021010a 0x44a021c1f7060e 0x2cfc09980bd0582)) (q (w 0x10404c88c7012e 0x75c14982ed0c7e 0x3a408883b703b2 0xcc0b4813f010a) (w 0x8601180db0042 0xeaa019c8ed0745 0x2294022404183ce 0xc22045c26301c2)))) (q (q (q (w 0x3cc15f8367157e 0x1764019891b009e 0x224a04bc021003e 0x61c0ac8363038a) (w 0xeb417c83d50726 0x8404b80a9084a 0x22405c4097803e 0x3fc07c80310266)) (q (w 0x11404280dd0bd6 0xd140994031864e 0x8840cf826501ee 0x57c18480310682) (w 0x3742f58ac707a2 0x7c04280210046 0x1d640c8876e8063 0x19436d821d0992))) (q (q (w 0x17640198355055e 0x22600f83390272 0x374563820f0061 0x8419780850112) (w 0x25c01d4031826e 0xc9c018826d026e 0xc6010837d010a 0xe0c00681f100b1)) (q (w 0xa419040598042 0x4ca019c1f30066 0x17ac18883b301fe 0x112044c08501ba) (w 0xd8c1698015047a 0x22415785d90676 0x7c30a803300b2 0xc9c04280210046))))) (q (q (q (q (w 0x140c18d40158062 0x214149401f866e 0xdd45998a91003e 0x540b4802103aa) (w 0x21406a81d6803f 0x5c12e81690056 0x560108015003e 0x7e06c807100d9)) (q (w 0x17ac07380b105c1 0xc4c10a402181ba 0x8b40734031802a 0x8c0a3403381a6) (w 0x18c03a8076808b 0xc4c011824080b3 0x232c026406d802a 0x1c41cf83c480e3))) (q (q (w 0x22241214071802a 0x37433689b701f2 0x36cc3f981e30052 0x1b401880711192) (w 0x25140174031802a 0x41408f81d30f8a 0x1343f98a811632 0x1406c80810cee)) (q (w 0xbe00a80310006 0x52018c0370345 0x5fc099403783fe 0x2fc07c83b5075a) (w 0x374432866d136e 0xdc19c87f30052 0xda017c02f0046 0xbc04080df0fe6)))) (q (q (q (w 0x20b402580c8805f 0x12e0c684f3065a 0x12a036c1450029 0x24410d81390732) (w 0x1b3c37b86fd0de6 0x123400a837d0046 0x27432c407185b2 0x19ec090811f0c6a)) (q (w 0xb6400a82df0892 0x6c3af802f00e2 0x6e00a83d3002a 0x5400d88c100a1) (w 0x144c1e68b248037 0x745478413038e 0xc7419681cb01ba 0x6e01781d50036))) (q (q (w 0x281200ecd53043d 0x1ec05f83950186 0x97418b8d2280e3 0x1c40e182a10242) (w 0xa943fa804b0272 0x87c10d88c50732 0x4fc3f7801d054e 0xbc00a802305b2)) (q (w 0xbc43bb401d8036 0x1dbc37a818d027e 0x12e01186db0ed2 0x35ac09f82f10f4d) (w 0x7437387850e06 0x6c00a80230096 0x5240408892803b 0x12e06e802903fa))))))) (q (q (q (q (q (q (w 0x54156811f15fd 0x1a342ad802f091a 0x211c09f883b1b32 0x6c00e804b0272) (w 0x13400a401b805e 0xbe27682ee803b 0xe4a026c1570391 0x38c2d5407180c6)) (q (w 0xc2426d81b51546 0x89c126840e80ef 0x38411c8583053a 0xcfc1c94089815e) (w 0xcfc0388c328123 0x12cc13783ad03b6 0x1e340b5879480e3 0x574010406d80da))) (q (q (w 0xc9437d81e301ba 0x8c036855d1b9a 0x6c00380150626 0x3c430e866880db) (w 0x19b431189b70242 0x4e44fb802901ba 0x1bec38285610de6 0x1b3c37f86fd0dea)) (q (w 0x6c00380150046 0x25e00e806d027e 0x1b641118447039d 0x158403d81390bd6) (w 0x1b7c36d86e90d12 0x4fc00d80070046 0x34a204cc01d00da 0x17ac07380f10446)))) (q (q (q (w 0x26413a807b01ba 0x6c003806d027e 0x23c204ec023002a 0x364c2b0829f035a) (w 0x4e46fa8de71b2a 0x1b409f8099013a 0x1c0198097003a 0x7600d801500da)) (q (w 0x52036c0dd1325 0x3740e34097878e 0x4fc04b855f0272 0x9d43444099803a) (w 0x55c1eb409d8046 0x1bcc4fb86230242 0x1bfc37e86f50e0a 0x5404c80230d9e))) (q (q (w 0x111c090859a8153 0x8c37486d9037e 0x32611182428173 0x2374341812107dd) (w 0x3244db80cb0cc2 0x540f180230ece 0x78c05c8a2f0172 0x157c05040b9802a)) (q (w 0x35c450c829f0efa 0x5405c86e30f42 0x25c05480cf0272 0x274007807b0086) (w 0x1c00a801d0132 0x55409940438036 0x84407e882f191e 0x2c00980070792))))) (q (q (q (q (w 0x75401789e101a6 0x6c00e8023027e 0x25e02180ad002a 0x3c407b81571945) (w 0x1bf402280591486 0x16600a80230d9e 0x1b40ea882f0a25 0x4d4150404b8096)) (q (w 0x5402c81450abe 0x12c09c8097015a 0x7600d801d0086 0x4cc02d814b0419) (w 0x1d405380b10796 0xb8407383530536 0x37409684250042 0xec00380150046))) (q (q (w 0x8609f801b06fa 0xe1460f82730b6d 0xa9435f80c51492 0x54010821b0732) (w 0xec28d8415000e 0x8600e801b06fa 0x278455f820100ed 0x8425981611062)) (q (w 0xec09f851b03aa 0x8600d801d06fa 0xeb405f403b826e 0xa45a5866d0112) (w 0xa600383f501ba 0x1bcc34584011491 0xd2431940438e0a 0x1b7c2f88a49076a)))) (q (q (q (w 0x10c01b85611b2a 0x5416980070046 0x8401d80290272 0x54019801b003a) (w 0xce01d801b000e 0x24201bc1610285 0x1c01b807b0092 0x4e4259803b0042)) (q (w 0x6c00e80330616 0xc2402481b4806f 0xdc150836104e2 0xe1c019830b0272) (w 0x6c00e80210076 0x841e786da8043 0xa409c4033802a 0xcc2ae8561027e))) (q (q (w 0x8400d801d0eda 0x76c58d89888053 0x20c40ad80c68067 0x8e44ae403783aa) (w 0x1c416d80af04ba 0xdc09f8777053e 0x23040c680290066 0x1b6c38a86f50ede)) (q (w 0x54011801d0042 0xa3c10b40158036 0x59c06c82e28037 0xb1c0f2801d800a) (w 0x6e00d801503aa 0xd6c05982350bd5 0x374591875d06ca 0x1441a3855d1af2)))))) (q (q (q (q (q (w 0x2cc2f580730426 0x5434a8b2306ca 0x2912010c0dd0002 0x5a41bb83750412) (w 0x75400d80dd0042 0x6e00a869505de 0x374171816906c9 0x9a2000c0150002)) (q (w 0xc0c177800103d6 0x51400dc0150036 0xb8c1ab825a8043 0x9ac060815b00c6) (w 0x155c12f81e31ad6 0x6c68c80230042 0x6a010c0dd002a 0x622014c0150506))) (q (q (w 0x19a409087ab1a36 0x1bbc02286f31a96 0xce00d8023002a 0x95a01bc15d0bd5) (w 0x17410381ab026a 0xee06e82e3051a 0xec01b8135152d 0x78c06e80151a32)) (q (w 0xee011804c806f 0x6c01080370065 0x4e42af80288043 0x1eac18c40218042) (w 0xa606e80630516 0x6c68c8dcb0351 0xce01080150dc6 0x6c68c827f0f19)))) (q (q (q (w 0xde01080150dc6 0x1f8401f83b90135 0x24ac14581210bd6 0x10e05686ff03b6) (w 0x11668c81310631 0x11409087e3063d 0x1741f9880b0086 0xb5455685f7051a)) (q (w 0x6c06e82e3006e 0x2b437180230dfe 0x860198021002a 0x8400a8d1905dd) (w 0xf8c31740218036 0x1dc40f187351a32 0xde17286748067 0x37401b81210065))) (q (q (w 0x1bd40f180150db6 0x6c01087710046 0x6c0108771005e 0x8600a817c8037) (w 0x30541df894b06f1 0xbe06e83f51646 0x4a2019c1770dd1 0x30541d988c5005e)) (q (w 0x81406e83f5002a 0xbe00d8231027e 0x77403f80791829 0xfd406e802f0222) (w 0x1ec4115402f8036 0x35ea01bc02f002a 0x79c66e404388a2 0x1160b481dd074e))))) (q (q (q (q (w 0x32c5fe804300a1 0x5401b8695008a 0xde00d802f0272 0x36546c98dab0e71) (w 0x4e400a80210ac2 0x8600d802f027e 0xe9c03f80790281 0x326c020404383ba)) (q (w 0xc0403c8359032a 0x224402180d90fce 0xdc01081690222 0x8600d8015005e) (w 0xa22012c02504b1 0x2dc09087ab1a36 0x1bbc37e86f3005f 0xde00a80230d9e))) (q (q (w 0x1b54681813f0e85 0xf8c08a4041802a 0x10409f803b0242 0x8c01b81e301ba) (w 0x6c00a80211a32 0x1bbc01786ce806f 0x6c37e8023002a 0x8c37980230042)) (q (w 0xbc00d8040805f 0x4fc019403b8042 0x10668186608067 0xcc09f80cb08a2) (w 0x8401b802f0076 0x49408a40458036 0x8c020831900ce 0xec019813f03c6)))) (q (q (q (w 0x5468c8037005e 0x1144022801b0042 0x1fc09140218076 0xdec33e402f81b2) (w 0x1e8405d82130242 0x1cf43b0813f06b6 0x1e5400a801b0dc6 0xadc33a40218042)) (q (w 0x4fc3bb83690586 0x1bd436d87710eb2 0x6e00d80210046 0x8634b81c10d21) (w 0xb8a019c3af0cd9 0xd3c1468365005a 0xde192801501ba 0x9201dc0b70de5))) (q (q (w 0x96139842d006a 0xd600d84b3031d 0x15a020c0ab0d35 0x12619c8045802a) (w 0xbac20780cd06dd 0x129c16380dd06ee 0x8c0b481d51346 0x12600d8049002a)) (q (w 0x1b3c37782530609 0x41a026c0150046 0x1d9407a86810892 0x542ab834b0dce) (w 0x328c0de819880b3 0x13e436a8d2d025e 0x8c026805900a2 0x1360908049002a))))))))) (q (q (q (q (q (q (q (w 0x1d6433a87c30715 0x48402686db0dea 0xaea026c0490046 0x19c1c440598046) (w 0x236c06e838880b7 0x1442ab831d1b7a 0x134024801500b2 0x12602480151996)) (q (w 0x1cd431780670061 0x10442be88088063 0xf5402f880d0776 0xd74008845f039a) (w 0x71407b8513079a 0x37400083b31646 0x9b401a801507ea 0x484024801b003a))) (q (q (w 0x12401a823e8023 0x5401a852f0022 0x349414240118092 0x6140da8aa31766) (w 0x59408e8985007a 0xb8c07c84b3155a 0x48406e866d05c2 0xf600a81bb0036)) (q (w 0x157c026c0150465 0x14a02cc03d0272 0xf402c812103aa 0x12400d8023023e) (w 0x18b201ec011002a 0x16c31983df0a22 0x2f1401b805080b3 0x54008803d05aa)))) (q (q (q (w 0x3a4096823e8023 0x3a400a852f0092 0x2cc1cb403d8092 0x8c06e80011646) (w 0x15a000c01d002a 0x4400a8001064a 0x60248035007a 0x760008037009a)) (q (w 0x600080150475 0x6940a982030309 0x3744c2801502a2 0x12cc000855f0272) (w 0x49c024801d0036 0x42af8139025a 0x2aa000c0110092 0x2f140f684c3005e))) (q (q (w 0x4600a800100a2 0xeda00ec001027d 0xbe019807f02ce 0xce06e83b30386) (w 0x15643c987c70eb9 0x18ec1a487a6806b 0x8c44b801d006a 0x8c401981211b66)) (q (w 0xde00080110fe6 0x1a3404f839d07b5 0x42c0ef836d046e 0x1e9c340876501ea) (w 0x7446280350f0a 0x36cc2f180371112 0x8c00887cf112e 0x1bba008c001002a))))) (q (q (q (q (w 0x5401186cf0076 0x242434684f0806b 0x32c60580511072 0x5408880330086) (w 0xde0008011027e 0x1bcc38282990c45 0x5401186ef0dea 0x193404987348077)) (q (w 0x5402884f90e82 0x48401b811f0076 0xb5a01bc001027e 0x6c00880010046) (w 0xde00a823b006e 0x97441d8beb10a5 0x5c08880330056 0x6c0088001027e))) (q (q (w 0x4fc01d4011806e 0x602015c1210002 0x1b543a08743053e 0xa643104033802a) (w 0x18f201dc6d90dd2 0x348a01ec79b06fe 0x18ea021cd5306fe 0xa7c02185690692)) (q (w 0xf6019803b007a 0x1cd4317837f0edd 0xac01e80308087 0x4fc00a81210022) (w 0xd2008c0370002 0x15a4374402b8002 0x5341bd40318dce 0x41a01ac6830ece)))) (q (q (q (w 0xd42b4876501ea 0xac2cf80330062 0xdc0088157118a 0x400a8023027e) (w 0xc8c090806e8023 0xaa4367836b0c46 0x1bcc1ad813f0e0a 0x5437780010dfa)) (q (w 0xae01186f50046 0x35a017c02f0cd9 0x3741d9802f0222 0x23a018c001002a) (w 0x5c0888169066a 0x540188045002f 0xce00880010036 0x409f81210075))) (q (q (w 0xde00a86d50db6 0xce00a823b0065 0x401182d70089 0x5411d80330036) (w 0x400a80168067 0x23200bc01b0022 0x364c6ca876d023e 0x4fc09c8561002e)) (q (w 0xc601980010062 0xc400e846f05fd 0xf60158037002a 0x3c410c83a10bd5) (w 0x18b41ad8323012a 0xa7c06e84e30c6a 0x6341a48634808b 0xbfc01e8045808a)))))) (q (q (q (q (q (w 0x5400e80370056 0x48402180310242 0x5401880370056 0x1ce42718280807b) (w 0x4e46f38561031a 0xdc019802b007a 0x3b201bc0150062 0x224c24c833302da)) (q (w 0x2f4089811701f2 0x8340d981b51766 0x43c0b1812d0296 0x74011806b01ba) (w 0x6c0088001070e 0xc40dd80370242 0xeec0da4031802a 0x274c139808f183e))) (q (q (w 0x14c0f489e712ba 0x7401b81210062 0x400880150046 0xe0c00640318036) (w 0x8c4017403783a2 0xc3c36f403d8002 0xf409c85610e72 0x744628033002a)) (q (w 0x41c380370062 0x5a01ec01b0022 0xdc01e8111005e 0x6c0088001070e) (w 0x2c8c4da85ea802f 0x1b6401d801f0516 0x742cf88c50daa 0x411880150062)))) (q (q (q (w 0xe4412c402f81ba 0xfc117809b0306 0x9dc60a80e70bd6 0xd4022801f0516) (w 0x8c4012802f0caa 0xac1fa80dd0342 0x5400b859f070e 0x40088031003a)) (q (w 0x283c36f40018036 0x365470685610e72 0x409c8d931bce 0xc400e8033002a) (w 0xac018801d02f2 0x6c00880150046 0x158427a82548003 0x4e400a87090e36))) (q (q (w 0x2400780130cda 0x66c17440118002 0x5417e870905ee 0x440b0872b0ab6) (w 0x2433681390036 0x6000800f0026 0x1634000400984f6 0x461588000801f)) (q (w 0x2009c2910001 0x3ec00040158206 0x6e0808000802f 0x200ec2950001) (w 0x64c000401f8236 0xae1148000804b 0x2017c1970001 0xa1c00040318566))))) (q (q (q (q (w 0x260048ba88067 0x201ac35f0001 0x318400040379582 0xf60dc80008077) (w 0x201fc1090001 0x24640004043911e 0x1261b98000808b 0x2026c0610001)) (q (w 0x28c000405380aa 0x16e08c800080ab 0x202ec07d0001 0x69c000405f8762) (w 0x19e086800080c3 0x2035ca990001 0x394000406d816a 0x15404180de8003))) (q (q (w 0x106020860480df 0x1c603780ab05a1 0x96012806d00bd 0xf6202fc071003d) (w 0x2419d80c30196 0x7c02f87590e8e 0x472004c06100de 0x17e03280d900fe)) (q (w 0x1d1439882470ce1 0x14bc032c17b0e9e 0x10406c81670066 0x3c400b80150036) (w 0xce004806100be 0x2401984c300a1 0x17c2004c0610fe6 0xb341c640218042)))) (q (q (q (w 0x1241b3801d049e 0x3c19e802500a6 0x21400383810676 0x15c0308009003e) (w 0x96030801f064a 0x15c03080070595 0x7c00a8061064a 0x5ca004c009004a)) (q (w 0x8606180d90042 0x4601880110611 0x19a012c1d519b9 0x2600f800900c2) (w 0xce13881650099 0xfcc068849b0821 0x13e41304041885a 0x15e1d280088093))) (q (q (w 0xe3202fc24b0039 0x1341a1816f029e 0x8c15586f4809b 0x19e199828c80c3) (w 0xc6401481e30159 0x1bfa036c06301ba 0x17ac031806d0416 0x104077406f81ba)) (q (w 0x17ac036805a8083 0x1d5c6e9873080e3 0x1c62af80710e8e 0xdc45f48a930049) (w 0x5b424c845f004e 0x240388003000a 0xe028855f001e 0x1bec01e80290bd5))))))) (q (q (q (q (q (w 0x1442ae8003064a 0xad43a340038012 0x157c0b98c1500ce 0x3734230876c804b) (w 0x23142ae8025068e 0x5400b801b00a2 0xf2012c00f0006 0x3744db866d0096)) (q (w 0x188a014c0070012 0x1fbc4fb841b0ace 0x1bfc38286f50de6 0x32c2a9404b8de2) (w 0x1e843b089b70d1a 0x15c05687710bee 0x12e00380290096 0x18ac15181210655))) (q (q (w 0x111c3a789f711e2 0x1d5c3a287470ea2 0x3c025855f0492 0x912025c0250052) (w 0x12c00a801b0cda 0x2418a8025000e 0x4940438034800f 0x11441e040258016)) (q (w 0x1c0c378848d0832 0x1bdc37f80610dea 0xd6003805b04be 0x17aa025c06f0449) (w 0x15c01a405180da 0x186173833880af 0x1d440f2848d0779 0x1df43b8879f0ec2)))) (q (q (q (w 0xdf4030805700a2 0x1c00480350006 0x36433b804a8007 0xe00380090006) (w 0x36400d80670429 0x5400d81c3044a 0x2418a80070006 0x4402f838c8007)) (q (w 0x12cc0238133130a 0xa2c01980411062 0x3742f583650cda 0x12cc4d98184800f) (w 0x71404580871216 0x1c005802b007a 0x17ac06e80030012 0x18ec0248628800f))) (q (q (w 0x374145831903c2 0x72019c06300b6 0x268c0ce830918b6 0xf4021803f12a2) (w 0xcc005802b004a 0x2406e85eb000e 0x1e001800f03aa 0x231428483b90de9)) (q (w 0xc40d881b70276 0x34017801d052e 0x2e06980530042 0xe3c02c83170c55) (w 0x86403580690256 0x2c0738273023a 0x13412e826704e2 0x3c0ea8009014a))))) (q (q (q (q (w 0x1c11280070006 0x754052823e800f 0x474013828d044a 0x3c003800501b2) (w 0x106c2cb40058006 0x2b94007869b0d2e 0xe32003c0d302e6 0x64259824f057a)) (q (w 0xc4099400b9062 0x9c41da801d001a 0x134524804f04ce 0x14c00585bb0bb2) (w 0x1c03d800f044a 0xc00480dd0196 0x16a003c00503aa 0x2408e80630002))) (q (q (w 0x95c12e825b02b6 0x112005c9b700d6 0xe409983a90022 0x1bc2006c9a31092) (w 0xc7400086f70782 0x4f412e800b001a 0x96c12b848d02b6 0x1ac031807501ce)) (q (w 0x75400389b7023a 0x141be80030012 0x96a000c0050572 0x19b4146802d0026) (w 0x406e801b002a 0x1e0328350800b 0x2e3b782f30e8d 0x1c005800f0ff9)))) (q (q (q (w 0x400b80f1000a 0xcc41d685c0800f 0x154122400b919a 0x5400d8007000a) (w 0x2466580018002 0x4cc0ce803a800b 0x594075895104f2 0x17401b803f007a)) (q (w 0x17ac4db80750cda 0x1e004802901ba 0x34e420a81fb1831 0x3c6a9879b05be) (w 0x32a4460874f0ebe 0x42798003000e 0x1415c80050012 0x6c00a860e800f))) (q (q (w 0x2040058ca8801b 0x140038015001a 0xc004800109e6 0x7a000c01f0046) (w 0x5d438840038abe 0x1600087090e3e 0x2d2a003c00f0e5d 0xe00280010006)) (q (w 0x1c5438880bb000d 0xe6415240058002 0x8003000a 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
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
  intro h79 h80 h91 h95 h109 h111 h112 h117 h119 h123 h128 h184
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u61 := (R u125 Z3124 125)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2577435 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1223,(R Z2195 u171 171),Z3697⟩,⟨(R u79 Z344 79),(R (R Z1470 u61 61) u157 157),(R u34 (R u18 Z2560 18) 34),Z3959⟩,⟨(R u79 Z656 79),(R u98 Z1730 98),Z2901,Z4076⟩,⟨(R u82 Z1009 82),(R Z1980 u167 167),(R (R Z3119 u123 123) u128 128),Z4147⟩⟩,⟨⟨(R u65 Z118 65),(R Z1259 u27 27),Z2241,Z3902⟩,⟨(R u1 Z423 1),Z1510,(R (R Z2642 u119 119) u123 123),(R Z4008 u117 117)⟩,⟨(R u80 (R u79 Z805 79) 80),Z1768,(R u125 Z2944 125),Z4095⟩,⟨(R Z1075 u117 117),Z2020,(R u125 Z3210 125),Z4164⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1325 82),Z2329,Z3921⟩,⟨(R Z511 u66 66),Z1545,Z2696,Z4027⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1813 34),Z2992,Z4112⟩,⟨(R Z1151 u151 151),Z2065,(R (R u63 (R Z3247 u61 61) 63) u191 191),(R Z1151 u151 151)⟩⟩,⟨⟨(R Z299 u66 66),Z1414,(R u63 Z2390 63),Z3939⟩,⟨Z565,(R (R Z1631 u16 16) u160 160),(R Z2800 u117 117),(R Z4060 u117 117)⟩,⟨Z950,Z1875,(R u63 Z3035 63),(R Z4129 u109 109)⟩,⟨Z1190,(R u98 Z2145 98),Z3488,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1227,Z2205,Z3810⟩,⟨Z353,(R u125 Z1480 125),(R u98 (R u82 Z2586 82) 98),Z3986⟩,⟨Z691,(R u98 Z1736 98),(R (R Z2909 u119 119) u128 128),Z4080⟩,⟨Z1023,Z1985,(R Z3123 u128 128),Z4152⟩⟩,⟨⟨(R u65 Z128 65),(R u91 Z1273 91),Z2257,Z3906⟩,⟨(R u65 Z441 65),Z1527,Z2647,Z4013⟩,⟨(R u80 (R u79 Z811 79) 80),Z1778,(R u125 Z2955 125),Z4099⟩,⟨(R u82 Z1103 82),Z2029,Z3221,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1334 82),Z2333,Z3926⟩,⟨(R u91 Z541 91),Z1550,(R (R Z2721 u61 61) u181 181),Z4031⟩,⟨(R u82 Z902 82),(R u98 Z1829 98),Z3003,Z4116⟩,⟨Z1156,Z2088,(R u63 Z3268 63),Z1156⟩⟩,⟨⟨(R u79 Z328 79),(R u91 Z1425 91),Z2446,Z3946⟩,⟨Z607,(R u80 Z1649 80),(R u63 Z2811 63),Z4064⟩,⟨(R u91 Z961 91),(R (R Z1904 u109 109) u117 117),Z3075,(R Z4133 u112 112)⟩,⟨Z1199,(R u98 Z2154 98),Z3525,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1231,(R (R Z2221 u111 111) u123 123),Z3847⟩,⟨(R u80 Z387 80),(R u125 Z1492 125),(R Z2615 u179 179),Z3994⟩,⟨(R u80 Z711 80),(R u98 Z1742 98),Z2914,(R Z4084 u109 109)⟩,⟨Z1046,(R Z2006 u111 111),(R u125 (R (R Z3175 u109 109) u117 117) 125),Z4156⟩⟩,⟨⟨(R Z190 u66 66),Z1288,Z2269,Z3911⟩,⟨(R u65 Z449 65),Z1532,Z2673,Z4019⟩,⟨(R u80 Z820 80),Z1791,(R Z2962 u123 123),Z4103⟩,⟨(R u82 Z1113 82),Z2043,(R u63 Z3235 63),(R u82 Z1113 82)⟩⟩,⟨⟨Z244,(R u91 Z1381 91),Z2374,(R Z3930 u109 109)⟩,⟨(R u91 Z548 91),(R u63 Z1562 63),Z2753,Z4051⟩,⟨(R u82 Z909 82),(R u98 Z1840 98),Z3015,Z4120⟩,⟨(R Z1176 u95 95),(R Z2111 u109 109),(R u63 Z3272 63),(R Z1176 u95 95)⟩⟩,⟨⟨Z333,(R u91 Z1429 91),(R (R Z2459 u16 16) u176 176),Z3950⟩,⟨Z618,(R u34 (R u1 Z1666 1) 34),(R u63 Z2820 63),Z4068⟩,⟨(R u18 Z972 18),(R u98 Z1937 98),(R Z3093 u188 188),(R Z4137 u112 112)⟩,⟨Z1212,(R u98 Z2163 98),Z3613,Z1212⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1235,Z2229,Z3895⟩,⟨(R u80 Z399 80),Z1501,Z2624,(R Z3999 u112 112)⟩,⟨(R u80 (R u79 Z755 79) 80),Z1752,(R (R Z2934 u61 61) u185 185),Z4091⟩,⟨Z1063,Z2011,(R (R Z3200 u61 61) u190 190),(R Z4160 u117 117)⟩⟩,⟨⟨(R u1 Z200 1),(R u82 Z1316 82),(R (R Z2297 u61 61) u173 173),Z3915⟩,⟨Z501,Z1539,Z2681,Z4023⟩,⟨(R u18 (R u1 Z838 1) 18),Z1796,Z2972,Z4108⟩,⟨Z1126,Z2056,(R u63 Z3243 63),Z1126⟩⟩,⟨⟨Z289,(R (R (R u91 Z1392 91) u95 95) u123 123),(R (R Z2378 u109 109) u112 112),(R Z3935 u117 117)⟩,⟨(R u91 (R u79 Z555 79) 91),Z1607,Z2793,(R Z4055 u109 109)⟩,⟨(R u82 (R Z916 u66 66) 82),Z1855,(R u63 Z3023 63),(R (R Z4124 u109 109) u112 112)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2117,Z3318,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u79 Z340 79),Z1446,Z2499,Z3955⟩,⟨(R u79 Z646 79),(R u98 (R u65 Z1692 65) 98),(R u63 Z2826 63),Z4072⟩,⟨(R u82 Z998 82),(R u98 Z1948 98),Z3112,Z4142⟩,⟨Z1216,Z2178,Z3641,Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1224,(R Z2196 u171 171),Z3703⟩,⟨Z345,(R (R Z1471 u61 61) u157 157),(R u34 (R u18 Z2561 18) 34),Z3960⟩,⟨(R u79 Z658 79),(R u98 Z1731 98),Z2904,Z4077⟩,⟨(R u82 Z1010 82),(R Z1982 u167 167),(R (R Z3120 u123 123) u128 128),Z4148⟩⟩,⟨⟨(R u65 Z125 65),(R u91 Z1262 91),Z2242,Z3903⟩,⟨(R u1 Z424 1),Z1516,(R Z2644 u123 123),Z4010⟩,⟨(R u80 (R u79 Z806 79) 80),Z1769,(R u125 Z2945 125),Z4096⟩,⟨Z1076,Z2021,(R u125 Z3211 125),Z4165⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1328 82),Z2330,Z3922⟩,⟨Z512,Z1546,Z2697,Z4028⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1826 98),Z2994,Z4113⟩,⟨(R Z1153 u151 151),Z2076,(R u63 Z3265 63),(R Z1153 u151 151)⟩⟩,⟨⟨Z300,(R u91 Z1421 91),(R u63 Z2394 63),Z3942⟩,⟨Z594,(R (R Z1632 u16 16) u160 160),(R Z2802 u117 117),Z4061⟩,⟨(R u91 Z951 91),Z1882,(R Z3042 u27 27),(R Z4130 u109 109)⟩,⟨Z1191,(R u98 Z2148 98),Z3495,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1228,Z2211,Z3816⟩,⟨(R (R Z377 u16 16) u136 136),(R u125 Z1483 125),(R u98 (R u82 Z2587 82) 98),Z3988⟩,⟨(R (R Z694 u16 16) u142 142),(R u98 Z1737 98),(R (R Z2910 u119 119) u128 128),Z4081⟩,⟨Z1032,Z1988,(R u127 (R u125 Z3151 125) 127),(R Z4153 u117 117)⟩⟩,⟨⟨(R u65 Z129 65),(R u91 Z1274 91),Z2258,Z3907⟩,⟨(R u65 Z443 65),Z1528,Z2652,Z4014⟩,⟨(R u80 Z814 80),Z1780,(R u125 Z2956 125),Z4100⟩,⟨(R u82 Z1107 82),Z2031,(R Z3229 u128 128),(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u91 Z1369 91),Z2339,Z3927⟩,⟨(R u91 (R u79 Z544 79) 91),Z1551,(R (R Z2722 u61 61) u181 181),Z4032⟩,⟨(R u82 Z903 82),(R u98 Z1836 98),Z3004,Z4117⟩,⟨Z1158,Z2093,(R u63 Z3269 63),Z1158⟩⟩,⟨⟨Z329,(R u91 Z1426 91),(R Z2456 u176 176),Z3947⟩,⟨(R u80 Z610 80),(R (R Z1654 u95 95) u128 128),(R u63 Z2814 63),Z4065⟩,⟨Z962,Z1905,Z3081,(R Z4134 u112 112)⟩,⟨Z1202,(R u98 Z2157 98),Z3553,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1232,(R (R Z2222 u111 111) u123 123),Z3848⟩,⟨(R u80 Z388 80),(R u125 Z1493 125),(R Z2616 u179 179),Z3995⟩,⟨Z722,(R u98 (R Z1745 u66 66) 98),Z2920,(R Z4085 u112 112)⟩,⟨Z1051,(R (R Z2008 u111 111) u119 119),Z3177,Z4157⟩⟩,⟨⟨(R Z191 u66 66),(R u18 Z1290 18),(R Z2271 u112 112),Z3912⟩,⟨(R u65 Z450 65),Z1534,Z2678,Z4020⟩,⟨(R (R u80 Z829 80) u112 112),Z1792,Z2965,(R Z4104 u109 109)⟩,⟨(R u82 Z1114 82),Z2044,(R u63 Z3236 63),(R u82 Z1114 82)⟩⟩,⟨⟨Z262,(R (R u91 Z1388 91) u95 95),Z2375,(R Z3931 u112 112)⟩,⟨(R u91 (R u79 Z550 79) 91),(R u63 Z1568 63),Z2755,Z4052⟩,⟨(R u82 Z910 82),(R u98 Z1841 98),Z3016,Z4121⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2112 u109 109),(R u63 Z3273 63),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u79 Z334 79),(R u91 Z1430 91),(R (R Z2460 u16 16) u176 176),(R Z3951 u109 109)⟩,⟨Z627,(R u34 (R u1 Z1668 1) 34),(R u63 Z2821 63),(R Z4069 u109 109)⟩,⟨(R u18 Z974 18),(R u98 Z1938 98),(R Z3094 u188 188),(R Z4138 u112 112)⟩,⟨Z1213,Z2166,Z3632,Z1213⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1242,Z2230,Z3896⟩,⟨Z402,Z1502,Z2630,(R Z4000 u112 112)⟩,⟨(R u79 Z761 79),Z1763,(R (R Z2935 u61 61) u185 185),Z4092⟩,⟨(R Z1071 u117 117),Z2013,(R (R Z3201 u61 61) u190 190),(R Z4161 u117 117)⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1319 82),(R (R Z2299 u61 61) u173 173),Z3916⟩,⟨(R Z506 u66 66),Z1540,Z2682,(R Z4024 u109 109)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1800 34),Z2977,(R Z4109 u117 117)⟩,⟨Z1129,(R Z2059 u112 112),(R u63 Z3244 63),Z1129⟩⟩,⟨⟨Z293,(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R Z2379 u109 109) u112 112),Z3936⟩,⟨(R u79 Z556 79),(R Z1628 u160 160),Z2794,(R Z4056 u112 112)⟩,⟨Z917,Z1866,(R u63 Z3024 63),(R Z4126 u109 109)⟩,⟨Z1182,(R u34 Z2119 34),Z3325,Z1182⟩⟩,⟨⟨(R u79 Z341 79),Z1447,(R Z2537 u117 117),(R Z3956 u117 117)⟩,⟨(R u79 Z647 79),(R u98 (R u65 Z1694 65) 98),Z2859,Z4073⟩,⟨(R u82 Z999 82),Z1955,Z3113,(R Z4144 u117 117)⟩,⟨Z1217,(R Z2191 u171 171),Z3642,Z1217⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1225,Z2198,Z3756⟩,⟨(R u79 Z346 79),(R (R Z1473 u61 61) u157 157),(R u98 (R u82 Z2577 82) 98),Z3981⟩,⟨(R Z669 u109 109),(R u98 Z1732 98),(R (R Z2906 u119 119) u128 128),Z4078⟩,⟨(R u82 Z1011 82),(R Z1983 u167 167),(R Z3121 u123 123),Z4149⟩⟩,⟨⟨(R u65 Z126 65),(R u91 Z1264 91),Z2252,Z3904⟩,⟨(R u65 Z434 65),Z1519,(R (R Z2645 u119 119) u123 123),Z4011⟩,⟨(R u80 (R u79 Z808 79) 80),Z1770,Z2946,Z4097⟩,⟨(R u18 Z1082 18),Z2025,(R u125 Z3212 125),Z4166⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1329 82),Z2331,Z3924⟩,⟨Z516,Z1548,Z2699,(R Z4029 u117 117)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1827 98),Z2995,(R Z4114 u109 109)⟩,⟨(R Z1154 u151 151),Z2077,(R u63 Z3266 63),(R Z1154 u151 151)⟩⟩,⟨⟨Z307,(R u91 Z1423 91),(R u63 Z2396 63),Z3943⟩,⟨(R u80 Z597 80),(R u80 Z1644 80),(R Z2804 u117 117),Z4062⟩,⟨(R u91 Z952 91),(R (R Z1899 u109 109) u117 117),Z3071,(R Z4131 u109 109)⟩,⟨Z1192,(R u98 Z2151 98),Z3496,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1229,(R (R Z2217 u111 111) u123 123),Z3817⟩,⟨(R u80 Z381 80),Z1490,Z2594,Z3991⟩,⟨(R (R Z695 u16 16) u142 142),(R u98 Z1739 98),(R Z2911 u128 128),Z4082⟩,⟨Z1038,Z1991,(R u127 (R u125 Z3154 125) 127),Z4154⟩⟩,⟨⟨(R u65 Z130 65),(R u91 Z1277 91),Z2259,(R Z3908 u109 109)⟩,⟨(R u65 Z446 65),Z1529,Z2653,Z4016⟩,⟨(R u80 Z815 80),Z1789,(R u125 Z2957 125),Z4101⟩,⟨(R u82 Z1108 82),Z2040,(R u63 Z3233 63),(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u91 Z1370 91),Z2344,Z3928⟩,⟨(R u79 Z545 79),Z1552,(R (R Z2724 u61 61) u181 181),Z4033⟩,⟨(R u82 Z906 82),(R u98 Z1837 98),Z3007,Z4118⟩,⟨Z1161,Z2094,(R u63 Z3270 63),Z1161⟩⟩,⟨⟨(R u79 Z331 79),(R u91 Z1427 91),(R (R Z2457 u16 16) u176 176),Z3948⟩,⟨Z611,Z1659,(R u63 Z2815 63),Z4066⟩,⟨(R u91 Z963 91),(R u98 Z1932 98),Z3085,(R Z4135 u112 112)⟩,⟨Z1210,(R u98 Z2158 98),Z3561,Z1210⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1233,Z2223,Z3855⟩,⟨(R u80 Z397 80),(R Z1494 u95 95),(R Z2619 u179 179),Z3996⟩,⟨(R u80 (R u79 Z751 79) 80),Z1746,Z2926,(R Z4086 u112 112)⟩,⟨Z1052,(R (R Z2009 u111 111) u119 119),(R (R Z3198 u61 61) u190 190),(R Z4158 u117 117)⟩⟩,⟨⟨(R Z193 u66 66),(R u18 Z1297 18),(R Z2275 u112 112),(R Z3913 u117 117)⟩,⟨(R u65 Z452 65),Z1535,Z2679,Z4021⟩,⟨(R u18 (R u1 Z833 1) 18),Z1794,Z2966,(R Z4105 u112 112)⟩,⟨(R u82 Z1115 82),Z2047,(R u63 Z3241 63),(R u82 Z1115 82)⟩⟩,⟨⟨Z276,(R (R (R u91 Z1389 91) u95 95) u123 123),(R (R Z2376 u109 109) u112 112),Z3933⟩,⟨(R u79 Z551 79),(R (R Z1574 u15 15) u27 27),Z2761,Z4053⟩,⟨(R u82 Z912 82),Z1852,Z3017,Z4122⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2115 u109 109),(R u63 Z3274 63),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u79 Z335 79),Z1433,(R (R Z2461 u16 16) u176 176),(R Z3952 u112 112)⟩,⟨Z628,(R u34 (R u1 Z1669 1) 34),(R u63 Z2823 63),(R Z4070 u112 112)⟩,⟨(R u18 Z981 18),(R u98 Z1942 98),(R Z3096 u188 188),(R Z4139 u112 112)⟩,⟨Z1214,Z2170,Z3637,Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1254,Z2233,Z3899⟩,⟨Z406,Z1503,Z2636,Z4004⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1765,(R (R Z2938 u61 61) u185 185),(R Z4093 u117 117)⟩,⟨(R Z1072 u117 117),Z2016,(R u125 Z3208 125),Z4162⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1322 82),(R (R Z2300 u61 61) u173 173),Z3917⟩,⟨(R Z509 u66 66),Z1541,Z2690,(R Z4025 u112 112)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1801 34),Z2989,Z4110⟩,⟨Z1133,(R Z2063 u112 112),(R u63 Z3245 63),Z1133⟩⟩,⟨⟨(R Z295 u66 66),Z1394,(R u63 Z2385 63),Z3937⟩,⟨(R u91 (R u79 Z557 79) 91),(R (R Z1629 u16 16) u160 160),Z2795,Z4058⟩,⟨(R Z941 u27 27),Z1867,(R u63 Z3029 63),(R Z4127 u109 109)⟩,⟨Z1184,(R u34 Z2122 34),Z3327,Z1184⟩⟩,⟨⟨Z342,Z1464,(R Z2539 u117 117),Z3957⟩,⟨Z650,(R u98 (R u65 Z1695 65) 98),Z2897,(R Z4074 u117 117)⟩,⟨(R u82 Z1000 82),Z1958,Z3117,Z4145⟩,⟨Z1218,(R Z2192 u171 171),Z3651,Z1218⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1226,Z2200,Z3799⟩,⟨Z349,Z1478,(R u98 (R u82 Z2583 82) 98),Z3982⟩,⟨Z671,(R u98 Z1735 98),(R (R Z2907 u119 119) u128 128),Z4079⟩,⟨(R u82 Z1012 82),(R Z1984 u167 167),(R (R Z3122 u123 123) u128 128),Z4150⟩⟩,⟨⟨(R u65 Z127 65),(R u91 Z1265 91),Z2253,Z3905⟩,⟨(R u65 Z440 65),Z1520,(R (R Z2646 u119 119) u123 123),Z4012⟩,⟨(R u80 (R u79 Z809 79) 80),Z1777,Z2948,Z4098⟩,⟨(R u18 Z1083 18),Z2026,(R u125 Z3213 125),Z4167⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1332 82),Z2332,Z3925⟩,⟨(R u79 Z539 79),Z1549,Z2706,Z4030⟩,⟨(R u82 Z901 82),(R u98 Z1828 98),Z3001,(R Z4115 u112 112)⟩,⟨(R Z1155 u151 151),Z2083,(R u63 Z3267 63),(R Z1155 u151 151)⟩⟩,⟨⟨Z310,(R u91 Z1424 91),(R u63 Z2399 63),Z3945⟩,⟨(R u80 Z598 80),(R u80 Z1646 80),(R u63 Z2808 63),Z4063⟩,⟨(R u91 Z960 91),(R (R Z1903 u109 109) u117 117),Z3074,(R Z4132 u109 109)⟩,⟨Z1196,(R u98 Z2152 98),Z3498,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1230,(R (R Z2219 u111 111) u123 123),Z3823⟩,⟨Z382,(R u125 Z1491 125),Z2614,Z3992⟩,⟨(R u80 Z701 80),(R u98 Z1740 98),Z2912,(R Z4083 u109 109)⟩,⟨Z1043,(R (R Z2005 u111 111) u119 119),(R u127 (R u125 Z3163 125) 127),Z4155⟩⟩,⟨⟨Z139,Z1286,Z2265,(R Z3909 u112 112)⟩,⟨(R u65 Z447 65),Z1530,Z2654,Z4018⟩,⟨(R u80 Z817 80),Z1790,Z2958,Z4102⟩,⟨(R u82 Z1109 82),Z2041,(R u63 Z3234 63),(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u91 Z1375 91),Z2345,Z3929⟩,⟨(R u91 Z546 91),(R u63 Z1557 63),(R (R Z2726 u61 61) u181 181),Z4050⟩,⟨(R u82 Z907 82),(R u98 Z1839 98),Z3010,(R Z4119 u117 117)⟩,⟨Z1167,Z2106,(R u63 Z3271 63),Z1167⟩⟩,⟨⟨Z332,(R u91 Z1428 91),(R (R Z2458 u16 16) u176 176),Z3949⟩,⟨Z615,(R u34 (R u1 Z1663 1) 34),(R u63 Z2817 63),Z4067⟩,⟨Z966,(R u98 Z1936 98),(R Z3092 u188 188),(R (R Z4136 u112 112) u117 117)⟩,⟨Z1211,(R u98 Z2160 98),Z3606,Z1211⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1234,Z2228,Z3866⟩,⟨Z398,Z1500,(R Z2620 u179 179),(R Z3998 u109 109)⟩,⟨(R u80 (R u79 Z752 79) 80),Z1751,(R (R Z2933 u61 61) u185 185),Z4090⟩,⟨Z1057,(R (R Z2010 u111 111) u119 119),(R (R Z3199 u61 61) u190 190),(R Z4159 u117 117)⟩⟩,⟨⟨Z194,(R u18 Z1306 18),Z2281,Z3914⟩,⟨Z455,Z1538,Z2680,Z4022⟩,⟨(R u18 (R u1 Z836 1) 18),Z1795,Z2969,Z4107⟩,⟨(R u82 Z1120 82),Z2053,(R u63 Z3242 63),(R u82 Z1120 82)⟩⟩,⟨⟨Z281,(R (R (R u91 Z1390 91) u95 95) u123 123),(R (R Z2377 u109 109) u112 112),Z3934⟩,⟨(R u91 Z554 91),Z1606,Z2779,Z4054⟩,⟨(R u82 Z914 82),Z1854,(R u63 Z3019 63),Z4123⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2116 u109 109),Z3317,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z336,Z1438,Z2488,Z3954⟩,⟨(R u79 Z645 79),(R u98 (R u65 Z1689 65) 98),(R u63 Z2824 63),Z4071⟩,⟨(R u82 Z997 82),(R u98 Z1943 98),Z3111,(R Z4140 u112 112)⟩,⟨Z1215,Z2173,Z3639,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1256 u27 27),Z2236,Z3900⟩,⟨(R u1 Z415 1),Z1504,(R (R Z2641 u119 119) u123 123),Z4006⟩,⟨(R u80 (R u79 Z804 79) 80),Z1766,(R u125 Z2943 125),(R Z4094 u117 117)⟩,⟨(R Z1074 u117 117),Z2019,(R u125 Z3209 125),Z4163⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1323 82),(R (R Z2302 u61 61) u173 173),Z3918⟩,⟨(R Z510 u66 66),Z1542,Z2691,Z4026⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1810 34),Z2991,Z4111⟩,⟨Z1140,Z2064,(R u63 Z3246 63),Z1140⟩⟩,⟨⟨(R Z298 u66 66),Z1413,(R u63 Z2388 63),Z3938⟩,⟨(R u91 Z558 91),(R (R Z1630 u16 16) u160 160),Z2799,Z4059⟩,⟨(R u91 Z948 91),Z1868,(R u63 Z3030 63),(R (R Z4128 u109 109) u117 117)⟩,⟨Z1187,(R u34 Z2131 34),Z3328,Z1187⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z1469 u61 61) u157 157),(R u34 (R u18 Z2557 18) 34),Z3958⟩,⟨Z652,(R u34 (R Z1729 u2 2) 34),Z2898,Z4075⟩,⟨(R u82 Z1007 82),(R Z1979 u167 167),(R (R Z3118 u123 123) u128 128),Z4146⟩,⟨Z1222,(R Z2193 u171 171),Z3670,Z1222⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

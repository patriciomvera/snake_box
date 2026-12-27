import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2577049 : Store4 := (node (node (node (node (node (lf 90119) (lf 1071952929991475342) (lf 66526426882073) (lf 3309861)) (node (lf 11745239183) (lf 35737953542169) (lf 1089996469384528034) (lf 105563585773596)) (node (lf 972878684850667656) (lf 4228309039) (lf 7449960495) (lf 868406)) (node (lf 30239724199943) (lf 14832738445) (lf 4722911483303528562776) (lf 14362124374))) (node (node (lf 10134560903) (lf 132504104607919) (lf 136904298930377) (lf 3342691)) (node (lf 936845489248239752) (lf 1116998273120665752) (lf 128108608413863) (lf 1335350)) (node (lf 103914386186389) (lf 811075) (lf 132507191877809) (lf 131953878499386)) (node (lf 12416589993) (lf 132505178579089) (lf 8255332459) (lf 15369764960))) (node (node (lf 900812294652502150) (lf 32439284424723) (lf 68725718605853) (lf 117657408552976)) (node (lf 99516339658901) (lf 846779546229620890) (lf 136904835915977) (lf 16107462768)) (node (lf 10335993998) (lf 1630279) (lf 134706483585203) (lf 639043)) (node (lf 102816082649227) (lf 133605092909203) (lf 1056879) (lf 131956831289446))) (node (node (lf 95118293049483) (lf 12416622741) (lf 1843297) (lf 13087473688)) (node (lf 963853893275631750) (lf 106115557187757) (lf 62129722712109) (lf 11677810734)) (node (lf 1400995) (lf 14564335817) (lf 1103514964915290292) (lf 16644595832)) (node (lf 1433647) (lf 1761367) (lf 8658067577) (lf 1433647)))) (node (node (node (lf 1204359) (lf 35737416622097) (lf 123709622509781) (lf 3211577)) (node (lf 1187857) (lf 94300641436780481776877608) (lf 958565) (lf 10469720092)) (node (lf 50031738707987) (lf 4722659250934311747616) (lf 16175194343) (lf 1015862)) (node (lf 127005338443943) (lf 4058707078566841499718) (lf 136905641238745) (lf 131955757547606))) (node (node (lf 11208351879) (lf 132503030833297) (lf 9150593986187843240136) (lf 3342711)) (node (lf 10403094675) (lf 4501284810151336230954) (lf 1071984270166999206) (lf 1597603)) (node (lf 121508719730837) (lf 1859779) (lf 1085498367919587504) (lf 13087801408)) (node (lf 15637881001) (lf 132506252353681) (lf 8255266875) (lf 133055940280416))) (node (node (lf 9597722763) (lf 133603213615283) (lf 123709890863261) (lf 126453501706256)) (node (lf 954862087519248530) (lf 1126002723126591642) (lf 8855486620552901755048) (lf 11677384750)) (node (lf 35736342732817) (lf 56630687883271) (lf 1126034063570518194) (lf 737347)) (node (lf 4094009387) (lf 1744981) (lf 1007727) (lf 16107044970))) (node (node (lf 112711552868493) (lf 9002857885867424759956) (lf 4722803383716452892704) (lf 123155503644696)) (node (lf 3246879176145877778440) (lf 106115557138589) (lf 68727060930605) (lf 11677958190)) (node (lf 1384611) (lf 14564270217) (lf 8121147479) (lf 737358)) (node (lf 4058562945234340462606) (lf 119311441748167) (lf 8658034801) (lf 4058562945234340462606)))) (node (node (node (lf 1335435) (lf 62126769446929) (lf 136904298930391) (lf 3260741)) (node (lf 97316511015049) (lf 106115288604825) (lf 2007269) (lf 10469851164)) (node (lf 102814874558611) (lf 106115490054320) (lf 1974385) (lf 12482887738)) (node (lf 1035920284480454790) (lf 1712209) (lf 136905574121656) (lf 15033172058))) (node (node (lf 13356032135) (lf 132504104607889) (lf 4501428942933745877066) (lf 85771570872336)) (node (lf 14161207443) (lf 103916399648923) (lf 1908841) (lf 14362632278)) (node (lf 990895282651873420) (lf 1745091) (lf 1990771) (lf 123158187999296)) (node (lf 32438747488267) (lf 1080987069898621072) (lf 70926889492573) (lf 1876074))) (node (node (lf 11476787339) (lf 1089970077883973778) (lf 123160135041180) (lf 136349106503696)) (node (lf 47832447000599) (lf 68723570860085) (lf 59930564976683) (lf 13087653934)) (node (lf 53328528744465) (lf 127008023044231) (lf 2007157) (lf 15435874371)) (node (lf 15906218155) (lf 14832804051) (lf 974943) (lf 133057014022256))) (node (node (lf 1171471) (lf 4353710855362368028694) (lf 15101296848) (lf 131951596797976)) (node (lf 119307280507017) (lf 864795044787617948) (lf 130307430383788) (lf 1597494)) (node (lf 1482921) (lf 58829979639883) (lf 7986896951) (lf 15435874382)) (node (lf 97318524477583) (lf 972895731106496662) (lf 8657969217) (lf 97318524477583)))) (node (node (node (lf 873787397950750854) (lf 106114751783081) (lf 136903762043033) (lf 3277139)) (node (lf 792713258540826760) (lf 864792845361676440) (lf 4353927054535982366758) (lf 10469998620)) (node (lf 837755303000948874) (lf 12953518256) (lf 4722875450107926020144) (lf 12483076154)) (node (lf 3825606697) (lf 62127843434513) (lf 8389615731) (lf 16107044954))) (node (node (lf 84122371432583) (lf 8855301943827363070096) (lf 1810525) (lf 102264245534736)) (node (lf 15944596496403) (lf 102816351084699) (lf 108807751456828358694338600) (lf 1876131)) (node (lf 10335993998) (lf 1745101) (lf 138005152948451) (lf 131954281152576)) (node (lf 90067113590792198824411146) (lf 50033618214931) (lf 4722929499900524331068) (lf 16644874360))) (node (node (lf 24740957921293) (lf 12685058227) (lf 6510338127) (lf 95667712540696)) (node (lf 14429659287) (lf 68723839311917) (lf 4501501008774590709802) (lf 123156980039726)) (node (lf 352291) (lf 14027399367) (lf 112434528969722038816768052) (lf 16107044931)) (node (lf 12684992653) (lf 16443449557) (lf 778303) (lf 16241361010))) (node (node (lf 9731956875) (lf 35737953558553) (lf 63229100089443) (lf 10940022812)) (node (lf 119309428007049) (lf 4362592311) (lf 7584211023) (lf 15033172022)) (node (lf 1876149) (lf 14832771277) (lf 113038991888536552793096246) (lf 16643981390)) (node (lf 792729753094504590) (lf 118211594469526) (lf 3293443) (lf 792729753094504590))))) (node (node (node (node (lf 286727) (lf 1450033) (lf 53332287332377) (lf 3326245)) (node (lf 11745222795) (lf 35737953443865) (lf 827491) (lf 13087506460)) (node (lf 972878684850651272) (lf 1581121) (lf 7449927759) (lf 16107044918)) (node (lf 56628540203047) (lf 8707854109071898132620) (lf 4722911483303528562744) (lf 15369683030))) (node (node (lf 11208302727) (lf 132503030849681) (lf 123709622395033) (lf 3309929)) (node (lf 1204243) (lf 1531963) (lf 131407143526599) (lf 12482723875)) (node (lf 121506572230805) (lf 1630403) (lf 132507057856721) (lf 133053390143546)) (node (lf 11879653513) (lf 132506252353737) (lf 8255332443) (lf 126458870415456))) (node (node (lf 900812294652559497) (lf 63225878470707) (lf 68725987057693) (lf 9664413712)) (node (lf 117108525703317) (lf 1126003273486450858) (lf 136904835915945) (lf 16241680498)) (node (lf 18143888220177) (lf 47834058006599) (lf 138005018599635) (lf 1597518)) (node (lf 783720904639398026) (lf 1089988771796639938) (lf 1056863) (lf 133056342933606))) (node (node (lf 112710479093899) (lf 16443187381) (lf 4722803383716721393744) (lf 10201186328)) (node (lf 1253401) (lf 106115557187741) (lf 68726792478797) (lf 131953073193006)) (node (lf 1466531) (lf 15638077641) (lf 1117027413064843444) (lf 1015875)) (node (lf 4058562945784431853606) (lf 4353854988144777773126) (lf 8658067569) (lf 4058562945784431853606)))) (node (node (node (lf 1335431) (lf 62126769446959) (lf 136903762043093) (lf 3350935)) (node (lf 44532435656719) (lf 106115288703129) (lf 1876195) (lf 123155772080156)) (node (lf 10537361555) (lf 4722659250934311682080) (lf 16175194287) (lf 105565599039546)) (node (lf 127004935774343) (lf 4058707078566841499662) (lf 136905641107641) (lf 133055269191766))) (node (node (lf 13355835527) (lf 106114751733905) (lf 8265118743802991411352) (lf 3187075)) (node (lf 12013707411) (lf 4501284810151336230938) (lf 1044962122311188646) (lf 639011)) (node (lf 846763051944411276) (lf 11953940565911115726914) (lf 1085498367919390896) (lf 12885540928)) (node (lf 15637749897) (lf 1008921229187940496) (lf 8255135803) (lf 136354475212896))) (node (node (lf 10403029131) (lf 133603213598867) (lf 123160135106764) (lf 9664544784)) (node (lf 1237015) (lf 1548349) (lf 9150634525732254580904) (lf 102266258800686)) (node (lf 53328528777233) (lf 98531217821732469624815622) (lf 1126034063570387122) (lf 1597530)) (node (lf 11879686315) (lf 6241853525) (lf 1007711) (lf 16241279082))) (node (node (lf 112711552966797) (lf 65424633258023) (lf 123709890961617) (lf 15369175064)) (node (lf 101715094462613) (lf 106115557073053) (lf 132507057627309) (lf 12482723894)) (node (lf 1417379) (lf 15638012041) (lf 8121147447) (lf 15033172046)) (node (lf 97318524510375) (lf 119311441748119) (lf 8658034785) (lf 97318524510375)))) (node (node (node (lf 1597579) (lf 106114751783085) (lf 123709622509721) (lf 3293509)) (node (lf 114908697059465) (lf 136902151184553) (lf 1892455) (lf 131951865233436)) (node (lf 102814874558603) (lf 106115490054320) (lf 62129856946257) (lf 117660227125306)) (node (lf 1035923583015338118) (lf 44535523123217) (lf 136905573990584) (lf 1876058))) (node (node (lf 7305658333200028598407) (lf 7084346957107568115856) (lf 4501428942933745877018) (lf 10939924496)) (node (lf 12013756563) (lf 138001394393267) (lf 66528037642343) (lf 737315)) (node (lf 990895282651824268) (lf 1679561) (lf 4501537042520553046098) (lf 15369502784)) (node (lf 58827831894059) (lf 1728595) (lf 4722929499901061333084) (lf 16107044965))) (node (node (lf 13624270987) (lf 1482805) (lf 121510263619740) (lf 9664692240)) (node (lf 10268893331) (lf 68723570860077) (lf 4501501009324950700106) (lf 11677581358)) (node (lf 53330676293657) (lf 963880284776317062) (lf 68727597867123) (lf 15436636262)) (node (lf 12685025453) (lf 16443416787) (lf 974911) (lf 136355548954736))) (node (node (lf 43431850270731) (lf 4353710854812276670486) (lf 15101264080) (lf 133051108442136)) (node (lf 119309428007063) (lf 851282596235411612) (lf 1957999) (lf 639030)) (node (lf 1876137) (lf 50033081278475) (lf 7986798679) (lf 868430)) (node (lf 131403519221903) (lf 118761685926038) (lf 8657838145) (lf 131403519221903)))) (node (node (node (lf 1105927) (lf 97318524493969) (lf 136904298930389) (lf 3318163)) (node (lf 936828446616682632) (lf 1116998273120764072) (lf 4353927053985891008550) (lf 11677319203)) (node (lf 1286173) (lf 581699) (lf 4722875450107657584688) (lf 15369453626)) (node (lf 11879653543) (lf 62128917192721) (lf 8389615723) (lf 16241279066))) (node (node (lf 92919001325703) (lf 1466419) (lf 68725987057755) (lf 105562780467216)) (node (lf 46731190542357) (lf 138001260109995) (lf 136905372803303) (lf 15436374118)) (node (lf 1261718) (lf 1876173) (lf 138005152948435) (lf 133053792796736)) (node (lf 102816082665643) (lf 102158438002440724053245970) (lf 4612235521360850026556) (lf 1015909))) (node (node (lf 86321394720907) (lf 12148170901) (lf 6376087639) (lf 10200989720)) (node (lf 118207768879239) (lf 68723839311901) (lf 1941613) (lf 11677769774)) (node (lf 417827) (lf 14564270279) (lf 136905641320661) (lf 16107724912)) (node (lf 15906349229) (lf 14564368533) (lf 4722915986902753198142) (lf 16644014200))) (node (node (lf 96216999387275) (lf 66524816023607) (lf 106993846205060452603936802) (lf 95667980976156)) (node (lf 828746454143238280) (lf 4362592303) (lf 7584210991) (lf 827446)) (node (lf 1026919682631073954) (lf 15906513101) (lf 2039929) (lf 1015886)) (node (lf 1071953480082866342) (lf 1777753) (lf 3350935) (lf 1071953480082866342))))) (node (node (node (node (lf 9518817198302440800262) (lf 35737416622125) (lf 53332287234073) (lf 3162407)) (node (lf 11745222791) (lf 66524816023577) (lf 860261) (lf 10469621788)) (node (lf 1269787) (lf 2398355985748246003744) (lf 7449927727) (lf 16241279030)) (node (lf 56628540137479) (lf 44535523139655) (lf 4722911483303528431672) (lf 126458199326806))) (node (node (lf 13355786375) (lf 106114751766673) (lf 136904298930329) (lf 3285391)) (node (lf 5570256915) (lf 33539064422427) (lf 127008828350631) (lf 12483584058)) (node (lf 103914386186381) (lf 1663171) (lf 132506789224625) (lf 136351925076026)) (node (lf 15637815465) (lf 123709085524113) (lf 8255332411) (lf 15033253984))) (node (node (lf 1138699) (lf 63225610002451) (lf 68725718556701) (lf 123154966773776)) (node (lf 954848893111279762) (lf 1126003273486450842) (lf 136905372803273) (lf 16644333688)) (node (lf 35736342732825) (lf 56630687948871) (lf 133605898215603) (lf 14362001475)) (node (lf 837764100167843978) (lf 963886882651390098) (lf 1056831) (lf 136354877866086))) (node (node (lf 95118293082253) (lf 12685058197) (lf 4722803383716721393696) (lf 117657945423896)) (node (lf 3246771085906328846344) (lf 103916399665309) (lf 68726792478765) (lf 133052584837166)) (node (lf 1859747) (lf 14027399305) (lf 8121147507) (lf 1597564)) (node (lf 4058562945784431853582) (lf 4353854988144777773078) (lf 8658067553) (lf 4058562945784431853582)))) (node (node (node (lf 1597575) (lf 62125695688721) (lf 119311441764505) (lf 3178821)) (node (lf 97316511015053) (lf 136902151184565) (lf 1908965) (lf 15369207836)) (node (lf 10537361547) (lf 4722659250934043246624) (lf 16040911023) (lf 12482797626)) (node (lf 127005338427527) (lf 4058707078566841466894) (lf 136904835801273) (lf 136353804124246))) (node (node (lf 11208417415) (lf 132504104607913) (lf 9150562459341049888920) (lf 3219847)) (node (lf 10403111059) (lf 4501284810151336165402) (lf 1071984270166769830) (lf 1335374)) (node (lf 990878240020267148) (lf 1646787) (lf 1085498367650955440) (lf 117660629778496)) (node (lf 1400875) (lf 1080978823225868432) (lf 16846315707) (lf 15033401440))) (node (node (lf 11476770955) (lf 837768498751226002) (lf 1008927826794610844) (lf 131951059927056)) (node (lf 47830433718291) (lf 35738222026781) (lf 9150666052578913616040) (lf 105564793733166)) (node (lf 53330676293661) (lf 127008023060679) (lf 1099011914909499570) (lf 15033983072)) (node (lf 12684992683) (lf 7852466261) (lf 1007679) (lf 16643981418))) (node (node (lf 918828891648401546) (lf 4353710855362368127014) (lf 123709823844560) (lf 126454038577176)) (node (lf 119307280507029) (lf 864795044787683500) (lf 131957302001868) (lf 12885426230)) (node (lf 1482915) (lf 50033081294923) (lf 7986896999) (lf 827470)) (node (lf 97318524510351) (lf 119311441649815) (lf 8658034753) (lf 97318524510351)))) (node (node (node (lf 1335443) (lf 97318524526737) (lf 136903762043081) (lf 3342661)) (node (lf 114910844559503) (lf 136902151184537) (lf 65427989127207) (lf 133051376877596)) (node (lf 12550627475) (lf 12953551032) (lf 4722875450107926216784) (lf 12482986042)) (node (lf 1384489) (lf 62128917192783) (lf 136904768684216) (lf 15435874394))) (node (node (lf 13745036271623) (lf 8855301943827497320616) (lf 4501428942933745811482) (lf 95667175669776)) (node (lf 14161240211) (lf 103916399583387) (lf 66528037642313) (lf 1335386)) (node (lf 10403111055) (lf 1745097) (lf 4501537042520553046066) (lf 126456722931776)) (node (lf 58827026554891) (lf 50033618231379) (lf 4722929499901061333052) (lf 16108003440))) (node (node (lf 11476885643) (lf 7852204085) (lf 6510338139) (lf 85772107743256)) (node (lf 118207768879251) (lf 68723570860061) (lf 4501501009324950700074) (lf 117659421818926)) (node (lf 53330676293649) (lf 1035937878814244998) (lf 68727597867093) (lf 868419)) (node (lf 11879686285) (lf 14295916693) (lf 909407) (lf 16107143280))) (node (node (lf 43431850270727) (lf 1515577) (lf 123709823844560) (lf 136349643374616)) (node (lf 101715094446217) (lf 864795044384964764) (lf 7584211051) (lf 14362001462)) (node (lf 1482925) (lf 13624688778) (lf 7986798647) (lf 16107044942)) (node (lf 96218744414351) (lf 972895731106496662) (lf 3162371) (lf 96218744414351)))) (node (node (node (lf 4764852231) (lf 132503030849705) (lf 123709622493337) (lf 3162467)) (node (lf 936845489248256140) (lf 1116998273120764056) (lf 131407277777123) (lf 11678277678)) (node (lf 3394471143134332141580) (lf 614467) (lf 132507192074449) (lf 126456320278586)) (node (lf 12416524455) (lf 132506252353741) (lf 8389615707) (lf 16643981402))) (node (node (lf 92919001391241) (lf 32439284441139) (lf 53332555816989) (lf 13087408144)) (node (lf 86321931657363) (lf 138001260109979) (lf 132506789404873) (lf 1335402)) (node (lf 1261710) (lf 1876181) (lf 134706483716307) (lf 136352327729216)) (node (lf 96218878664843) (lf 133605092925651) (lf 1056891) (lf 1876092))) (node (node (lf 95117487743115) (lf 16443154611) (lf 6376087631) (lf 102264782405656)) (node (lf 14429642899) (lf 68723570745373) (lf 68727060930667) (lf 15369355310)) (node (lf 811043) (lf 15638012103) (lf 136905641320629) (lf 16241942642)) (node (lf 15906218125) (lf 16443482325) (lf 2056431) (lf 15906218125))) (node (node (lf 9731956871) (lf 31339772715033) (lf 106994141352965631956762658) (lf 10469425180)) (node (lf 972861642219094152) (lf 4228341815) (lf 7449960551) (lf 1876022)) (node (lf 1368103) (lf 14027432077) (lf 66528440393785) (lf 14362034262)) (node (lf 1071953480082866318) (lf 66526963769431) (lf 3178789) (lf 1071953480082866318))))) (node (node (node (node (lf 1138823) (lf 35737416622121) (lf 66526963769369) (lf 3326251)) (node (lf 783705509597364358) (lf 66524279021593) (lf 893029) (lf 117658213859356)) (node (lf 50031738724379) (lf 4722659250934311747632) (lf 7449731119) (lf 16643981366)) (node (lf 88859811084653856798556166) (lf 44535523139599) (lf 4722911483302723125304) (lf 14362165334))) (node (node (lf 10134610055) (lf 132504104607917) (lf 136903761928345) (lf 3342709)) (node (lf 10134659219) (lf 34638576115739) (lf 1071984270166999238) (lf 12886237248)) (node (lf 121508719730843) (lf 1728707) (lf 1085498367919587536) (lf 12483264570)) (node (lf 12416524425) (lf 132505178546321) (lf 8255266907) (lf 131956428636256))) (node (node (lf 5033385995) (lf 102816485367955) (lf 123709890928797) (lf 15369109520)) (node (lf 954862087250813074) (lf 1126003273486385306) (lf 136905372803241) (lf 1335420)) (node (lf 53328528777241) (lf 47834057990151) (lf 1126034063570518226) (lf 14362894422)) (node (lf 837765199679471754) (lf 1089987672217763986) (lf 1007735) (lf 15436054630))) (node (node (lf 112710479126669) (lf 16443220149) (lf 4722803383716721328160) (lf 10201284632)) (node (lf 3246879176145877778452) (lf 103916399599773) (lf 68727060930637) (lf 136351119769646)) (node (lf 10773348927599370633250) (lf 15638143177) (lf 8121147495) (lf 14362001486)) (node (lf 4058562945784431820814) (lf 4353854988144777674774) (lf 8658067521) (lf 4058562945784431820814)))) (node (node (node (lf 1204363) (lf 62125695672337) (lf 123709622509769) (lf 3195205)) (node (lf 114908697059469) (lf 136901614280857) (lf 1941733) (lf 126454307012636)) (node (lf 12550643867) (lf 106115557171377) (lf 131957436235950) (lf 13087752250)) (node (lf 783718705347707014) (lf 4058707078016750108686) (lf 136905574121688) (lf 14362312790))) (node (node (lf 13355901063) (lf 132503030800529) (lf 9150593986187708924056) (lf 83572547584016)) (node (lf 12013723795) (lf 4501284809600976371738) (lf 1071983720075411622) (lf 14362001443)) (node (lf 990895282651873428) (lf 1679555) (lf 1085497268139327664) (lf 12885639232)) (node (lf 58827026571307) (lf 1080987069898653840) (lf 16846307514) (lf 15436914790))) (node (node (lf 10403045515) (lf 1089973376486105250) (lf 123160135106716) (lf 133050571571216)) (node (lf 30238247673863) (lf 68723839311931) (lf 61030211084387) (lf 11677491246)) (node (lf 35736342700049) (lf 118210990497927) (lf 1126033512673722546) (lf 1876163)) (node (lf 11611234445) (lf 14564368595) (lf 974959) (lf 1015914))) (node (node (lf 918828892453707914) (lf 4353710855362368126998) (lf 15101296856) (lf 10201415704)) (node (lf 101715094462601) (lf 864795044787683484) (lf 131957302001836) (lf 548918)) (node (lf 1417385) (lf 58829979623499) (lf 7986896983) (lf 1876046)) (node (lf 131403519221931) (lf 118761685926086) (lf 8657969249) (lf 131403519221931)))) (node (node (node (lf 1597587) (lf 132503030849709) (lf 119311441666201) (lf 3211591)) (node (lf 114910844559501) (lf 136901614182553) (lf 4353927054535982596166) (lf 136349911810076)) (node (lf 12550627467) (lf 12953551024) (lf 4722875450107926216752) (lf 123157785346106)) (node (lf 7046766631) (lf 53331750412305) (lf 2056315) (lf 868442))) (node (node (lf 40133852274697) (lf 8855234388183685070992) (lf 4501428942383386017818) (lf 9664118800)) (node (lf 14161436819) (lf 138001394393259) (lf 66528037642281) (lf 15033720928)) (node (lf 10335993998) (lf 1876169) (lf 4501537042520552914994) (lf 12885770304)) (node (lf 58827831861259) (lf 63228026216531) (lf 4722929499901061201980) (lf 16242221170))) (node (node (lf 15944059559947) (lf 12416622771) (lf 6510338135) (lf 10939990040)) (node (lf 10268893319) (lf 68723839311925) (lf 4501501009324950503466) (lf 11677679662)) (node (lf 319523) (lf 7047159881) (lf 68727597867061) (lf 1597546)) (node (lf 15906250925) (lf 14832836821) (lf 909375) (lf 136355683172466))) (node (node (lf 43433863553039) (lf 31339772813337) (lf 1859683) (lf 10201563160)) (node (lf 119309428007061) (lf 4362592315) (lf 7584211047) (lf 737334)) (node (lf 1876141) (lf 1679437) (lf 7986667575) (lf 16241279054)) (node (lf 131403384971407) (lf 118761685827734) (lf 3187075) (lf 131403384971407)))) (node (node (node (lf 9597689991) (lf 106114751783057) (lf 136903762026649) (lf 3309923)) (node (lf 936845489248256136) (lf 1116994424494424216) (lf 128108608643271) (lf 442403)) (node (lf 86322065875085) (lf 680003) (lf 132507192074417) (lf 12483117114)) (node (lf 15637749927) (lf 123709085556881) (lf 8389615675) (lf 1015898))) (node (node (lf 900812294115631238) (lf 63225610018867) (lf 51133398294557) (lf 9664315408)) (node (lf 99516339626131) (lf 138001260044443) (lf 132506789404841) (lf 16107044899)) (node (lf 1228942) (lf 1026937276964864194) (lf 134706483716275) (lf 12885917760)) (node (lf 102815948431499) (lf 118211795902611) (lf 1056887) (lf 15435907174))) (node (node (lf 112709673787531) (lf 12685090997) (lf 6376054863) (lf 105563317338136)) (node (lf 14429642887) (lf 106115557187765) (lf 62129722712141) (lf 126455514972206)) (node (lf 1368227) (lf 13490512009) (lf 136905641074869) (lf 16643981379)) (node (lf 8707709976289488486540) (lf 14832803989) (lf 2048238) (lf 8707709976289488486540))) (node (node (lf 96216999387271) (lf 66524279136281) (lf 1035953273856082082) (lf 102265050841116)) (node (lf 972878684850667668) (lf 4228341807) (lf 7449960527) (lf 15435874358)) (node (lf 30239724216359) (lf 15906611405) (lf 66528440295513) (lf 123159664394326)) (node (lf 1071953480082833550) (lf 53332287348761) (lf 3195173) (lf 1071953480082833550))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f76322820d0db1 0x1f7e10682110d99 0x1f7c31a820b0c75 0x13e422c83888fbf) (w 0xd8419f47e1872a 0x1f961a083ee8fc7 0x1f9e3e084fb0dbd 0x1f9c27b85050dc5)) (q (w 0x1fa6104830c8fcf 0xb123f5c1830935 0x84418647ed820a 0xcfa3f8c2790fdf) (w 0x159c2c047f3882e 0xbe436445818966 0x16ac2ed47f585f6 0x1fe627b85da8fef))) (q (q (w 0xc323fdc18303c5 0x10f434947fd8416 0x35c09f47ff8f32 0xe6c0a884689003) (w 0x201617f86cc9007 0x1c52403c0db07ed 0x1baa404c5a70b52 0x1f02405c2f705f2)) (q (w 0x1b52406c4f509fa 0x1c1a407c6e70ad2 0x1bd2408c5690aee 0x204e408878d0ad6) (w 0x20562b3856b0dfd 0x205438385750f89 0x205e0d981e4902b 0x206617d82f70d95)))) (q (q (q (w 0x6240dc3fd08d1 0xc1a40ec1630496 0x98c2b1481f859e 0x208e10581e29043) (w 0x20961ac836107ed 0x159c2f084b30b0d 0x1fb616587ec904f 0xc22414c2570499)) (q (w 0xb8c393482b859e 0xa2c0bd482d8e7e 0x20c62118472905f 0x4ea419c0d9027d) (w 0x20de36a883581b2 0x20e609d80d90de9 0x20ee09d80d90ecd 0x20f63a386b10031))) (q (q (w 0x1a8441fc0830031 0x1ba2420c6c90de2 0x210e3638765107e 0xc62422c2f70615) (w 0xe8c2394847845a 0x1c542ce87269093 0x21362f387ac9097 0x1ad63a586b50031)) (q (w 0x213e36387650031 0x1a9e39486a70031 0x1ade35b874d0031 0x214638786a50031) (w 0xbca429c10b021a 0x215618a831903a6 0x180c19585fb0c29 0x215e0eb83168c2b))))) (q (q (q (q (w 0x1fca417c291105d 0x117c3be47f3881a 0x9d4138485988ba 0x1ae635c801890b7) (w 0x15ac379485d867e 0x15dc376485f8ef2 0x1a8400c48618e5a 0x6f40fe48638de2)) (q (w 0x219e109831690cb 0x1cb437a827b0f19 0x21ae2bb870890d3 0x1be437a83fd0e0d) (w 0x21be20c859290db 0x1be4398827b0f55 0xb7c10c817a90e3 0x1c4c3c186b10daa))) (q (q (w 0x1b1c417487383a6 0x84c0bd48758f7a 0x21de3de86c70dd2 0x1bf435082e1105d) (w 0x84c36548798dd6 0x1c6c375882f0602 0x16642db46a58d4a 0x21dc10c86e8905f)) (q (w 0x1e0c358817a90ef 0x21ee306832a8d63 0x1b1e3de86c702f5 0x21f6384830110ed) (w 0x21fe20984251025 0x17ee0b385fb0c05 0x1b34301c0830279 0x1bb43538301022e)))) (q (q (q (w 0x34c09d48818e16 0x2204442c1151107 0x12442a448818e16 0x221400c48878916) (w 0x1a8637586f10d42 0x1ad2444c0830da5 0x502445c117022a 0xfe2446c1170106)) (q (w 0x1b32447c323064e 0xbe437948918602 0xbe443148938e56 0x225608b81150d4e) (w 0x225e08b81150031 0x226639882f90df1 0x226e376856b0e79 0x227637c856b0f55))) (q (q (w 0x177a44fc2210625 0x37441f48a189e6 0x119a41fc13b027a 0x178439e48a388ae) (w 0x88437348a58bce 0x229e2f185e10fa6 0x22a62f485f10e79 0x22ae3c484bb0f09)) (q (w 0x22b62f285e10f55 0x19c2457c227062d 0x322458c6770bc6 0x22ce13283df0252) (w 0x202438f85ab0f2d 0x22ce05388b29013 0x22d616782cd0d31 0x16b439783b70e75)))))) (q (q (q (q (q (w 0x1a4416d87ce916f 0x1b34283872a9173 0xc8c19484ae9177 0x1a743688018917b) (w 0xf7c09180c88d3b 0x1ab400c48bf8152 0x12442a346ad8e86 0x13ac29348c18916)) (q (w 0x23161df83f29187 0xd8c26548c7881a 0x1f22464c52b0a52 0x1642465c4fd09ee) (w 0x14b2466c48d0922 0x1b8a467c36106ce 0x1b82468c7c90a02 0x234646884fb09ea))) (q (q (w 0x234e36a83fd0dcd 0x1b6446ac5010f49 0x1eb4220879091af 0x34413848d98d16) (w 0x23762a9858491b7 0xab246fc2db0611 0xa72470c2d50366 0xa7a14ec2a102e2)) (q (w 0xaaa150c16f02ea 0x14404c48e38486 0xde4278404d809a 0x13c2472c52d0a52) (w 0x6a4296852906f6 0x12cc28a48e782e6 0x5d414d48e989ba 0x2408c48eb82de)))) (q (q (q (w 0xc8c19383f091db 0x1bdc0c1879491df 0x23ce26e85b291e3 0x4ea47ac2430a69) (w 0x97c17948f78216 0x23ee24784f091f3 0x23a62ea85c311d1 0x23f612b825f0589)) (q (w 0x7a247fc2d50b71 0x24062ec85d50366 0x240e3b5845d0f21 0x17f4482c62b0be9) (w 0x6d4483c167000a 0x12c42c141af835e 0x14d62e585349213 0x322485c09101f5))) (q (q (w 0xda401f490d87b6 0x1f3413d8736921f 0x244e16a882e9223 0x17d62fb85f50009) (w 0xab22fbc4dd0b71 0x9c248ac5d90b96 0x9e446d491784fe 0x24660e581c491b7)) (q (w 0xc2a48dc8690611 0x170c415491d8406 0x8ec137491f8bb2 0x248e0be82709243) (w 0x249613c827b0ce9 0x249e39281b30dcd 0x240c22a84590ed1 0x24a60c182709207))))) (q (q (q (q (w 0xaba495c27f0b09 0x24b62ec85cb0486 0x16da497c18303d1 0x9fc333493185aa) (w 0x24d613d830c9267 0x1d8249bc24304d9 0x79249cc72904f6 0x60c0f3493b841a)) (q (w 0x24fe121826e927b 0x9c2480c1831201 0x6cc49649418196 0x7340e981fc9287) (w 0x251e0cd81fc928b 0x9ba4a4c2cb0615 0x154c3bd494b81a2 0x253e2588586929b))) (q (q (w 0x1fba4a8c3690141 0x14623f7c5d90b86 0x82432649538406 0x78410589558dc6) (w 0x25563ef895492af 0x1cba4acc27f0e79 0x14624adc72b08ba 0xb54340495d89ba)) (q (w 0x2586204846e92bf 0x258e016803107f1 0x20941f983d7067d 0x694265496586f2) (w 0x11ba4b3c5270a56 0x103c19f496987b2 0x174448b496b8812 0x108419f49178bb2)))) (q (q (q (w 0x25be2a9853292db 0xcfa480c0771201 0x98c2b0497187a2 0x16124b9c58f0b2a) (w 0x4ea4bac5d10b86 0x2cc09d4977816a 0x25ee03b81e492f3 0x245a4bec27504dd)) (q (w 0x6a426449178306 0x1652264c58f0b26 0x137428a497f834a 0x17642ea88169303) (w 0x215e0ed88569307 0x195e33086570031 0x261635a845d0d59 0x11743c9498781ba))) (q (q (w 0x205c3cb49898ede 0x17642ea8077041a 0x1e7a4c6c45d1317 0x14343ca879711d2) (w 0x190c3ce898d0dae 0xe4422e87990e2a 0x1dcc474877a931f 0x1de41c8850d0ee2)) (q (w 0x152c2a885849323 0x17742e885c3049a 0xc6412f83169327 0x5c40ba8237132b) (w 0x264e4c98778932f 0x265c4c9893f0eed 0x1de43ba827f1322 0x263c38886f30cc6))))))) (q (q (q (q (q (q (w 0x442ec85d1112e 0x24b43bb493f8026 0x1c4408381b31326 0x2484164492d8de6) (w 0x9fc3b9892d1323 0x1bcc33187790d0a 0x17642e887691112 0x222602880110bba)) (q (w 0x17742ec85d11321 0x199c3ce827f131e 0x4b4444845d0dee 0x20fc0288997018e) (w 0xe7449f837d027a 0x364065846b073e 0x10441fd801101ba 0x4c2048989067e))) (q (q (w 0x1e5a444c40f130e 0x1b5c286879511d2 0x24b622e8399131a 0x27411580410135) (w 0x24043ca493f80f2 0x142c28486d70f2e 0x240622e892d0f32 0xcac00289050c19)) (q (w 0x2e401b80350c1b 0xd607380e90176 0x222c09e80511321 0x9fc32189010e2a) (w 0x1bdc333879d0f3e 0x17742ec85d108ba 0xd60a180348177 0x18fc3bc868504fe)))) (q (q (q (w 0x1d043b686f30cc6 0xe0449f80bb0d56 0xddc44484710892 0x1044204840f067e) (w 0x4c06c80cb07f6 0x2ee4c38989008a 0x1b4c3bb89430e21 0x1c52074c6f30ee6)) (q (w 0x1e5c36b879b1286 0x225c074845d0dee 0x151c03c813d020a 0x142425183dd075a) (w 0xde41aa833f0a1a 0x11cc23783ef06b2 0x4c00885dd0176 0xc5205dc9871312))) (q (q (w 0x3a6414824d04b2 0x241a355c50d08fd 0x1b5a120c23d0482 0x3a42a486ab1316) (w 0x1db622e85dd0e2a 0x5ea444c2670ac5 0xc5415082630342 0x1db4480c889062e)) (q (w 0xbac095476d8af6 0x31c0bd810d00c2 0x16542ae829308a6 0x1e72030c0110b1e) (w 0x1522482c77908ba 0x8dc12b892d8d56 0xc540d082a1053e 0x24b24a1c5dd062e))))) (q (q (q (q (w 0x24b62ee899704b2 0x1aac44b80e90a91 0x114a41fc5dd107e 0x414156489785c6) (w 0x6cc4c18071027a 0x1b4c10687110ee6 0x17642e5863f0eea 0x190c3b687989307)) (q (w 0x20fc44b898308ba 0x241448089430596 0xe941b183a300c2 0xf441bc83c7067e) (w 0x2ec1f5847308de 0x261c00880131312 0x11ba030c0d901ba 0xcfc05dc3f307a2))) (q (q (w 0x623b6c88f12d6 0xa7c05a816982d2 0xc6418b83f904be 0x104c28681f306aa) (w 0xde41cf846f010e 0x223c41289890eda 0x154c489483f809e 0x1c543cf86891227)) (q (w 0x1c424c1c5c30f36 0x1ddc3bd86851226 0x24042a5898308ba 0x5405a81150166) (w 0x24143b68449130a 0x13c2ee85c31312 0x104c23883d70872 0x4ec41f8473081e)))) (q (q (q (w 0x26123b6c061027e 0x1db420883f3016a 0x18409f813b009e 0xc540d0829e80c3) (w 0xe8c19f476d862e 0x163c2488972907f 0x260e03c813c9227 0x1bca4c3c2eb0265)) (q (w 0x199a4c5c6f708ba 0x1e7a4c6c66308ba 0x1e64106879712ba 0x17542e186d70c86) (w 0x8344ae8772931f 0x18fc3ba86d30ef6 0xe441ce898f08ba 0x25ac2ea85c308e2))) (q (q (w 0x34042807d1312 0x37c09f802b07ee 0x17dc3b9499180c2 0x170c4c9c7750ef6) (w 0xe644c749998b96 0x266422e86430f32 0x250e4c489430596 0x263e15882490ed9)) (q (w 0x250c284847f0a92 0x10e44c485dd1202 0x25ac4c884490232 0x10442098989078e) (w 0xac1fc83f7079e 0x4fc09d808500fa 0x24005800d01be 0x11ba030c061000e)))))) (q (q (q (q (q (w 0x10b4480c47306f2 0x1d9a4a1c3330672 0x216642c876908b6 0x2b409f406180c2) (w 0x170c2c34991827a 0x59a4cdc5d11333 0x74c18a46158c2a 0xe6428c499d8632)) (q (w 0x26862a885b6933f 0x268e238836108dd 0x2696369845f0da9 0x1a1a4d3c36308e5) (w 0x1b4a4d4c77d020e 0x16e24d5c63f0412 0x122c23f49ad8882 0x17942f9873e88ff))) (q (q (w 0x26c61ad8352935f 0x113e227833908a1 0x151a228c7f3100d 0x169c370480787ba) (w 0x163c0d485929367 0x26de1cf8470936b 0x176a4dcc5650bb5 0x26f622a89bb8bca)) (q (w 0x26fe2d583b70865 0x27061b683730c19 0x270e1b183590959 0x237a4e2c41107e5) (w 0xdfc27848df8bce 0x271e2f885da89e3 0x272627c83950715 0x166c27a84dd09a5)))) (q (q (q (w 0x941af80409397 0x273e25d852c939b 0x18361dc83b50c19 0x2746211841d067d) (w 0x20fa4b6c41b12d9 0x75c278483f873a 0x13624e9c52d0a4e 0x13ac19f49d586e2)) (q (w 0xb0a4ebc8cf0a52 0x161a4ecc25d04ce 0x177a4edc4b3080e 0x7c02049dd8b5a) (w 0x10d24efc0a1013a 0x8024f0c59d0876 0x141c2ed4947928e 0x27960d3803e93c7))) (q (q (w 0x1b5a4f3c5670bb5 0xe5428a49e98b3a 0x27b606883e693d7 0xe2a4f7c079026d) (w 0xe441c449f1872e 0x27d621d846493e7 0xf9a4fbc39708d1 0x110c23249f9868a)) (q (w 0x27f62cf85da93f7 0x2622c0c5810dc5 0x54c18449ff81de 0x280e1c884669403) (w 0x118a291c5230b1d 0x16742ed4a058876 0x16062c086de940f 0xaaa504c3450711))))) (q (q (q (q (w 0xfca505c2d5020e 0x1192506c3ef005e 0x9d42c14a0f82a6 0x284e200892a9423) (w 0xc6250ac2750631 0xb3c2dc4a178352 0x286e22084349433 0x2876506835507dd)) (q (w 0x176a50fc3950a31 0x10442644a218ae6 0x2896208846c9447 0xf8a4f5c5ef13d5) (w 0x11542184a27868a 0x28ae1ca84629453 0xd4a516c5770d91 0x28be25384a90062))) (q (q (w 0x163a518c4bb0b1d 0x10ec5144a3387a6 0x28d608284329453 0x1ba2502c4551409) (w 0x41421a4a378bc6 0x28ee1c884709473 0x1b5a309c6130655 0x9742b14a3d8876)) (q (w 0x287251fc5470a9e 0x179c2ed4a418822 0x29161fd84649487 0x10d224bc345092d) (w 0x29262d58a47820e 0x2872525c2fd0d95 0xf5c2394a4d8812 0xb8c1624a4f88e2)))) (q (q (q (w 0x6a41894a51821e 0x295625d852694a7 0x4fa52bc5e30bb5 0xb2252cc13b009e) (w 0xd041c64a5b820a 0x297e13c830c94bb 0x11fa530c4f30bb5 0x57c0c7447f82ca)) (q (w 0x64e0af8192831f 0x15821e2c3270789 0x59424045618922 0xd4e19183528903) (w 0xf1a128c16304a1 0x5840e243c7864e 0x70e0b081c2838b 0x6421e1c3270785))) (q (q (w 0xc8c1aa419182be 0x93e0b1824e86ab 0x2082126c1630499 0x12442b148218922) (w 0x71e0b081c68ac7 0x1332192c32506e9 0x123c2764375891a 0x13b624784ee899b)) (q (w 0x20a2265c48d0995 0x229c45244ef82c6 0x229e18189549053 0x1aaa48cc1611231) (w 0xc8c4d846ab82ca 0x22261ee888892ab 0x12e21a5c31b0695 0x12242ac44b9890a)))))))) (q (q (q (q (q (q (q (w 0xeee18f83ba8ab3 0x61a0dcc1590371 0x57423e418782ae 0x5760ae847a88fb) (w 0x278223dc0d5118d 0x17bc40148c788aa 0x207e17b881e9007 0x2592074c16301d1)) (q (w 0x15c429a4965911e 0x23862cf88e08a6b 0x9ca4d8c59d1379 0x5640d749bd85fa) (w 0x270618e89c0835f 0x11924f0c59d0861 0x11544fa4a638be6 0x183618f860c88ab))) (q (q (w 0x276a4fac5ef0a29 0xffc4f649db8bd6 0x29962bb85da93db 0x12496c16d1259) (w 0x17f40b340058bf2 0x17f62ff81668bf3 0xcaa0b3c60102cd 0x184419545ff8c1e)) (q (w 0x15e631485788657 0x1812300c62b0c39 0x18b42fe46058c56 0x17fe31685fe8bfb) (w 0x12195c6250655 0x186c30940058c36 0x181e30586068c1f 0x620afc15f0031)))) (q (q (q (w 0x59400c416d82da 0x5860b0801882cb 0x620b1c1630031 0x1aec00c416b82d6) (w 0x184636180188c17 0x62309c6c10031 0x1b1400c461b8cf2 0x189635e80188c3b)) (q (w 0x5ea00cc6330031 0x440bd400b8016 0x5600a817a8023 0x11f20bdc6a902f5) (w 0xc840ae447d8642 0x11f6241847c82bb 0x1ae20aec48302b9 0xca423f44838e9e))) (q (q (w 0x120624584808c53 0x2222315c48b0d55 0xca40b2462d8922 0x5ee3a7817a82cb) (w 0x1842305c7530c15 0x1d6c30946118eba 0x186e341861a8c27 0x189230ec7610c39)) (q (w 0x18f400c46258eae 0x18ce2f3881e8033 0x272233cc2ff11c1 0x179422a46a988b2) (w 0x1aae22d89be88ab 0x27b235cc56713b5 0x99c49646bb8aee 0x1b061b88a088d7b))))) (q (q (q (q (w 0xf64361c3dd08dd 0x1b0627e86c08d8b 0x1b842d384fd0bb5 0x22261e7846e903f) (w 0x1b0436948e187a2 0xbf4364492d8722 0x26942b985db137f 0x169c36f84fd0daa)) (q (w 0x293436586e10dae 0x151c2d686dd067e 0x1b524e4c6d108fe 0x196405783f31296) (w 0xa5413a86c909de 0x1b9c366841b0b26 0x16fc2e285e10bce 0x16b411d86e91392))) (q (q (w 0xcfc23f85470a9a 0xcfc36286d10dba 0xcfc47086d10dba 0xd52362c6d10dba) (w 0x26fc36548e18056 0x151c4e4c5ad137f 0x27b6368847f13b7 0x462504c0b112ed)) (q (w 0xe742388449131e 0x296409d86cd0a1e 0x104c2a485df0fea 0x28241e2890107d6) (w 0x272419c86d108fe 0x58a4c7c6c513da 0xf124f6c0110016 0x263c20889db1412)))) (q (q (q (w 0xce4368847f1202 0x159c40f498f8d8a 0x282622e86d2903f 0x1b7c4c786d7103e) (w 0x299e50486d6903f 0x19ea534c5a70bb5 0x10e42248433020e 0x207e40f86e694d7)) (q (w 0x1b4c536c3710861 0x29c648086c494df 0x104436a89a51441 0x207c539ca711443) (w 0x1b5c2d386df09fa 0x14aa40fc98f0dc2 0x964179498f86fe 0x14ac2c68227062a))) (q (q (w 0xe741bf844913a6 0x1b341ce890108e2 0x17842f386e30dce 0x17742d686e90bc6) (w 0x29d636e85470a9a 0x11c253bc5e10dd1 0x178c371839d14d6 0x15242d686e90d96)) (q (w 0x29c420883c5016e 0x29d41d98a770dce 0x1b4423f881f0b86 0x1b5c2d386c50672) (w 0x24c433d481f8dc2 0x143a498c4390892 0x177c2388a75873a 0x29ee1ce858094f3)))))) (q (q (q (q (q (w 0x1b4423f86dd147d 0x160253ec6c50672 0x11c453d86dd13a6 0x158c0b884cb14f6) (w 0x29c41fd8a7d0bba 0x154436283390dce 0x9c0704581903e 0xac453dc13d0276)) (q (w 0x267418a82f30496 0x10942c586cd0892 0x24043fa8a790822 0x1b0436a4a798aba) (w 0xe443698a1d08ba 0x29e453946c188da 0x13f4368847f0a9e 0x1b5c2d386c50dbe))) (q (q (w 0x29ce40f85810dc2 0x1b7c36889310d81 0x1b8436b85a70d8a 0x1b2c40f86e90aa2) (w 0x176a360ca730b5a 0x1b544d28573137e 0x29cc2d686c10822 0x169c36f84fd0b02)) (q (w 0x70a2c0c6e10dae 0xb14161817500aa 0x11c44df862d0ac6 0xb140e681c28d83) (w 0x3c05a89318592 0x10441e289bf14e7 0x177c53a8a710d82 0x150429d86c50672)))) (q (q (q (w 0x10ca2c0c81f0b02 0xa9426b46c18fda 0x1fb61678844854b 0x1b9c2b38a0914d1) (w 0x1b8436b86df09fa 0x16045388a210b02 0x1b5c2d386df09fa 0x29dc37345818dc2)) (q (w 0x267411689ec908b 0x24042c4858b0a5e 0xe7436e86d106fe 0x16b42a7824b08e2) (w 0xe742ae86d108fe 0x13442dd4a218d8a 0xb542d382ad086a 0x10e4224867b020e))) (q (q (w 0x17142e185510dc2 0x288423886cb0dd2 0x179c37186cd073a 0x1b1442286e90bc6) (w 0xdc421c843089a3 0x29cc1e286d3144a 0x1b8436b85a70672 0x29aa2ddc39d0766)) (q (w 0xecc37086d70b4e 0xe742dd86cb08e2 0x211437485e30dc6 0x170c268853b0a82) (w 0x1b5c362881f0b02 0xe7451b86e289a3 0xb8c087812e8a83 0x16ee1e888068b03))))) (q (q (q (q (w 0x1b162a483d30a9d 0x201e03881050279 0xdc44e5481f886a 0x142436986e3108b) (w 0x13fc5344a218bbe 0x29c646885da94d7 0x176a539c5090bbd 0x128c2ef4a7589fe)) (q (w 0x28843704a7787de 0x16ec23b86e90dae 0x1b844e586e89443 0x177c2848a798dc6) (w 0x1b8436b837109a2 0x29fe40785da94fb 0x23ea53ec47714f9 0x2a06293852d03ae))) (q (q (w 0x1b4a541c2850611 0x25a42a34a7d94fa 0x1b7419f8a2114fa 0x288444484d10da2) (w 0x134436886dd067e 0x25a608782c49113 0x17ea510c4771395 0x291c33d42d985b2)) (q (w 0xdc43658439088e 0x26b616a89ac948f 0x28c253eca750dc1 0x1240964a858ab6) (w 0xc5a543c10d027a 0x27242ed4a8985d6 0x11bc204896d101e 0x1b8436984ff148e)))) (q (q (q (w 0x165c36886dd067e 0x282444486d70b5a 0x2226480880f8dae 0x28fa504c0b10789) (w 0x15444ed4a479442 0x13744e585b308ee 0xdc42d384310766 0x2a2e05b83c493b7)) (q (w 0x291a546c43913b5 0xce436e84310766 0x1b8a523c4110b4e 0x2a3637086d3151a) (w 0xf1451f847714f1 0xce436e842d110a 0x11dc2a74a79901e 0x1b844ed86e2951f))) (q (q (w 0x26fa4edc6d30882 0x9940634a7994f2 0x4ec0968131014e 0x2a4408789be9523) (w 0x2a4a54ac4251527 0xdf454a8a790826 0x2a344ed867b08e2 0xce437086d306e2)) (q (w 0x29fa4edc889101e 0x29e637088d10b4e 0x1b2253fc449136d 0x1440e14a8d94ca) (w 0xb1416482e11527 0x169c5464a95827a 0x276c46886d50dc2 0xdc43718441148e))))))) (q (q (q (q (q (q (w 0x291e40788890dc2 0xc624edc9db14f1 0xbac005829312a6 0x254e4cb80c70266) (w 0x1b343ef814f0fd9 0x42c365869d12a6 0x1964548810f021a 0x18d437186dd084a)) (q (w 0x4fc038838a92a7 0x434085869d01be 0x254c4ed84131522 0x28ec53f847106fa) (w 0xce4523867b0892 0x13744688889101e 0x1b4c37083710dc6 0x254e08281309113))) (q (q (w 0x176a4edca7309a1 0x2c34e4a3b8ad6 0x2222523c011002a 0xe74538488993b6) (w 0x1b224edc6e10b4e 0x29c61ce88d11476 0x29e611d83b3151d 0x1ba2546c105086d)) (q (w 0x27264e488899112 0x169c21a83710da5 0x112433d81070872 0x16b436586e1101e) (w 0x15ac3644a8f9112 0x29c44074a7d94fa 0x272437386e10b4e 0x276a4e4ca8f08e2)))) (q (q (q (w 0x240420886d5145a 0x203c2d689c9137e 0x12ec4e949db9112 0x1b8c26e89ac94e3) (w 0x11c4224867b14e2 0x1ba437085a70dba 0x12ec48e852c951f 0x27244ed8a8e923b)) (q (w 0x22242ee85ad0d96 0x299c36b880f09a2 0x222620d8a84901f 0x178c2f086e30dce) (w 0x1b4436e833f0dd2 0x1b9a4e4c4d1101e 0x1b8c2f0850914e2 0x134436e8a370dd2))) (q (q (w 0x11c440789c90a82 0x150640789c90a82 0x2782407c8f30dc1 0x11e424b49db86e2) (w 0xa341498a4693c3 0x80c50a4a378dba 0x2a3e26e86e0942b 0x1b541db85a314dd)) (q (w 0x1b842a086e50872 0xdc44f94a6f8dae 0xd04370847309fe 0xf5c53783ef0da6) (w 0x1b7419f86d707a2 0x10ca4f9ca670da2 0x13f424b4a6f820e 0x110416d85b6892f))))) (q (q (q (q (w 0x176a54bc5530b46 0x27cc2374a9989f2 0x2a7651786de9537 0x168c2a98441101d) (w 0x10dc1538536953f 0x2a7c33d85810d96 0x1b841b886e90aa6 0x1b8c2d185650da6)) (q (w 0x1b4436e833f07b6 0x27cc2a086e5076e 0x1b7419f84090daa 0xa40af42a78da2) (w 0x16062b2858487b7 0xa142c085530dd1 0x19641fd82a70d9a 0x1b4436e833f083a))) (q (q (w 0x177a153c5410dca 0x26e22c0c56514c2 0x168c2c04a618b46 0x1b9c15385410dca) (w 0xd0c4e042a79536 0x24b436f4581868e 0x11c42ef85090dc2 0xcfc54d84090daa)) (q (w 0xa9c4f986d10dba 0x24b65398a1c854f 0x4fa513c3b7144d 0xa9c36b4a9f80fa) (w 0x2a8626e85b4854f 0x2692551c1a5142d 0xa9c4d2c46f0812 0x27cc36886dd067e)))) (q (q (q (w 0x13fc1b88388854f 0x2704546813a954b 0xd1c1a180cb019a 0x1a6c36d83e307ca) (w 0x1b541db85970aca 0xfec37383c90da6 0x1024153841d0cb2 0x1b4436e833f1536)) (q (w 0x1852066c5410dca 0x8da153c4e909ce 0x139e18c831503a6 0x18562da82cb0629) (w 0xcfa066c0cd0dad 0x27cc36886dd134a 0xb8418b40cd819a 0xc624d2c2270d37))) (q (q (w 0x106c54d49f38a4a 0x1b4436e833f019a 0x28ce28e8a32819b 0x11ba546c4bb145d) (w 0x168c2184a9b8836 0x4ec076812c954f 0x4c405480c69553 0xac1fc4aab8266)) (q (w 0x291e36e8a46955b 0x1b8a557c3b314d9 0x741a54ab19456 0xd2e06c83f2803b) (w 0x4fa559c3b30861 0x238606c83f711c2 0xfba55ac5530b65 0x2ade21883410766)))))) (q (q (q (q (q (w 0x2c41e347e18fc2 0xd3455cc3f707de 0x142425e84a69577 0xecc2194abd869a) (w 0x2b061188316957f 0x291a561c34d094d 0x2941dd4ac58516 0x14ac1b18528814b)) (q (w 0x2b1e06c83f68777 0x29646380a50861 0x761c5801d0711 0x138c19586190149) (w 0xdc436786db0b66 0xcae118852c814b 0x42271ca7d0dcd 0xd341f7461985d2))) (q (q (w 0x231e16785b68db7 0x29f6257835d0951 0x158a564c39508d1 0x26cc36b4acb84ce) (w 0xd441fb44e389c6 0xb1c12c82509367 0xd3c19f4acd8592 0x2b3e40e82c8869f)) (q (w 0x11c2568c113058d 0xd9c5404ad3907e 0x2b5e1fd858695ab 0xc5408088b30205) (w 0x25864b08ad29167 0x2b6619a83591571 0x2a0255dc3351575 0x12f61998509097a)))) (q (q (q (w 0x189a56dc3710715 0x110c23346278bf6 0x2b7e08282aa95bb 0x2472570c2310631) (w 0x37c4d9491d9406 0x2b8e1ca84669407 0x12a42538031031d 0x29c62848a7095cb)) (q (w 0xcfa573c4c5067d 0x2b0a20ac4150816 0xd6c5174ac38982 0x107c19f4ae9894e) (w 0xa5418c4427884e 0x2bb61ee897295d7 0x1f8a577c4bb1462 0x25ca3f1c3d706f2))) (q (q (w 0x63a578c335098a 0xfdc255802d033a 0x94257ac59515e7 0x2bde16182c70166) (w 0x25ce19a836312e5 0x33257cc2670ac1 0x29d2066c3350672 0x1b5c37086e50b46)) (q (w 0x2bee1ca898094eb 0x1b9453a85710d91 0x2ac625d8ab094eb 0x4ea57ec56d144d) (w 0x171c2184aff820a 0x2ac655886de9603 0x27d61ca84dd13e9 0x1b22581cab30a8d))))) (q (q (q (q (w 0x10ec5588b058aea 0x1b32558c4e307f6 0x18d4284832b141e 0xe441ca83970dc6) (w 0x298a195c6df08c6 0x2c141954b0782a6 0x10ec27184190cb2 0x2472558cab107f6)) (q (w 0xd8425e4b09859e 0x28b651686d49617 0x2ac636c86e91562 0x177a580c3b31601) (w 0x1b4450e4b0d8a1e 0x12ec262843b1602 0x173c2718afb0dc6 0x2bee25886e106e2))) (q (q (w 0x2c0621d85c711e5 0x149c14b84eb148d 0xcac1c886591502 0x1ba421d84e308c6) (w 0x292195c6df0a12 0x29d429884050806 0x14f41a540a58876 0x29432c829715ca)) (q (w 0x171c36f85090656 0x1b8c2ca855d07c2 0x2bec2c785511602 0x138c53a86e10dd2) (w 0x1b645588a2d160a 0xcae0ea8132814b 0x152a052c0a50dad 0x29a2516c55d0492)))) (q (q (q (w 0x1b5c37084ff014a 0x151c5458548814b 0x150421089a694d3 0x2a2e53a80a509c6) (w 0x163c2a8880f0dd1 0x29d42a084211516 0x1ba44f484e3014a 0x27a62ba85da901f)) (q (w 0x108440788490dc5 0x138c0528a750a82 0x138c210846e901f 0x29d405285410872) (w 0x37446240a5901e 0x157e2af859289c7 0x4aa407c3d3067d 0xd8c2c748c580ca))) (q (q (w 0x2a2e0a5846694eb 0x20ba558c5991569 0xcd4226482f8aa6 0x118c28985b2889b) (w 0xa5418a45138aa6 0x15663138558956b 0xfca215c3cf0855 0x2bc27746278782)) (q (w 0x2c060d0852c95f7 0x2b12582c2590499 0x8ec2a44ac5844a 0x2c46048803e961f) (w 0x1652589c3cf078d 0x63a14bc4c3052e 0x11f426c4b158336 0x2c661e0824c962f))))))))) (q (q (q (q (q (q (q (q (w 0x196258dc3b707c9 0x1fcc5634ac5958a 0x2c760858138958f 0x24aa58fc81d0589) (w 0x114c238492b8aa6 0x29605286d29643 0xcfa591ca270dc9 0x10f421a4b2587ba)) (q (w 0x1b642f286e8964f 0x104457e86d49653 0x134437286df07f6 0x178437384c50976) (w 0x11cc05285e30dc6 0x29459486d30dae 0x12045138a9c89a3 0x10442ae86d50dca))) (q (q (w 0x16542c883fb0842 0x89c1168a37148e 0x16fc36884d10a5a 0x1b8c59486d30dae) (w 0x1b342f086e70bc6 0x134637480a50bce 0x1b5436581070d55 0xc6451b8a4105c2)) (q (w 0xf4433d86d1062e 0x12ec2378439088e 0x179c36686d70a4a 0x1b74368883f0836) (w 0x272437285e10dce 0x2ca426883a3073a 0x29437485e30dc6 0x106c361858e8d57)))) (q (q (q (w 0x2942f086e70d87 0x1b8c268883f0d56 0x1b7436886e90bc6 0x1b52268c0a51652) (w 0x108420885411646 0x178437385bf07f6 0x1b8c28486df08e6 0x2a9a355c0a50bc6)) (q (w 0x1aac37446df876e 0x1b4c0528b2909a2 0x147436146ab8dae 0x178437186e7107e) (w 0x29436e86d10bc6 0x2ca426886ab0dd2 0xdfc29340a5814a 0xa4c2ca44d1867e))) (q (q (w 0x1b0e1ee8af88d57 0x26fa4e4c593062a 0x6940e98a4705be 0x2942c68319062a) (w 0xd9c5518374944f 0x1582513ca27153b 0x2a9e2c88aa387b2 0x146257cc2670b21)) (q (w 0xe6c54785d70b8a 0x74c523822b0c6a 0xc5457c83190406 0x1b6437486e3014a) (w 0x200c31a4a27944e 0xb8432c8317044a 0x289c4df8a37052a 0xfec36c86e3014a))))) (q (q (q (q (w 0x2a3e17189be944f 0x110c2dc4b23814a 0x1b8426e8b230cf6 0xb2c05285cd0b8a) (w 0x1b82591c6d9062a 0x2c8c3714b298bee 0x10e407b81329647 0xe6c40184630cb2)) (q (w 0x291c11281d50c6a 0x174c2e288dc9657 0x2376052827507f6 0xbf436585ad14a1) (w 0x171459582570d92 0x29418b81a107f6 0x18d246ec8dd0dca 0x11940a58147158a))) (q (q (w 0x68446e867b0886 0xfec05285c5062e 0x2b162e2882e91bb 0x2a3c33d84431651) (w 0x17342e288dd0596 0x1b9c59186e3014a 0x237636c86e9144e 0x289e1b381a506e9)) (q (w 0x2a3e2ab8555054d 0x171425b82870b0d 0x2c8c37442878ba6 0x118c1ca86d29647) (w 0x28da594c0a50b8a 0x2ca2595c9bf05c2 0x119a594c6e3147a 0x18d41cd8b2d82a2)))) (q (q (q (w 0x28dc14a82250cb2 0x322597c0a50b8a 0x7c1f880fd07aa 0x43c08b869d0056) (w 0x36441b8885027e 0xa2c36482fd0d96 0x234c20383fd0cb2 0x28f459743f18dce)) (q (w 0x2ca41f88b2b062e 0x1ba459186e3014a 0x57a1f8c8dd0db2 0x1bda365c02d0162) (w 0x169c38048378b3a 0x1c0427f86f291a7 0x28f628386f291bb 0x218a591c43b14c5))) (q (q (w 0x2cbe0278b298216 0x298a598c41307ed 0x200c32d4b338886 0x2cde1428706966b) (w 0x58259cc0d90cb5 0x101c22a4b3b80aa 0x21b42038b38967b 0x1c22436c4610e0e)) (q (w 0x87c0ff4b3985b6 0x12d425b82a6967f 0x257627a895c9683 0x11a2594c10d1651) (w 0x17da5a1c3ff08ae 0x82c18545f78b36 0xc2412a85b6968b 0x111c19f425585ae)))))) (q (q (q (q (q (w 0x16b45394b478892 0x81410381669693 0x540088862840b 0x2ce433e42078dfa) (w 0x7c458a4b398892 0x2c1034b158052 0xf641e785469697 0x1fe03f81fe969b)) (q (w 0x1b225a7c22303f9 0x85c0fe4b5189f6 0x37c06e886296a7 0xf3c1e24b5587f2) (w 0x7fc48c820096af 0x2d66087813c9233 0xb0a504c3cf1411 0x11043844b5b8492))) (q (q (w 0x45c08a886296bb 0x2d2e37e8b4a96bf 0x8ac5b0c2910631 0xbac174820696c7) (w 0x2d961458314840f 0x8945444b6785d2 0x2dae17f85da96d3 0xc525b6c24b0589)) (q (w 0x68c4e64b6f85d2 0x2d2a4e6c09b013a 0x277a5b8c2eb05d2 0x6ae05081ab06d6) (w 0x15225b9c19f0321 0xfda5bac2490aba 0x70a5bbc13f0056 0x2a545bcc2c3022e)))) (q (q (q (w 0xc541168b4b04ae 0x2dee4d285dd062e 0x41437b83711435 0x1bcc2e685dd152a) (w 0xb8c33e87090e02 0x174c2c24a1b96f6 0x2df42a88b0296fb 0x94437b83710882)) (q (w 0x286c158813b015e 0x2d2c116831904ea 0x2dec17182df0cfa 0x1bcc380847f0e12) (w 0x17743788509134a 0x17dc380447f8b9a 0x1bac23f8a1b8e06 0x78417d82ff0dda))) (q (q (w 0x286a23fc7070bb2 0x11fe23f86c90a16 0x2d2a50dc18903f5 0xb0a581c2e105be) (w 0x2c6a5bdc2c70166 0x7640364b1b8ade 0x19e25bfc12d025e 0x29c42164b81820e)) (q (w 0x18da585c3d71616 0x2045c1c7030732 0x1bfc23984711616 0xe2c37a83450722) (w 0x117406e80d3071e 0x1bcc420837109fe 0x1b2437e8071004e 0xdc421a4b0b8e02))))) (q (q (q (q (w 0x2d2a5c3c6f3170b 0x19a25c4c28b0522 0x21c613c88710832 0x79a5c5c1b309a9) (w 0x2bb42c74b8d82fa 0xfbc36583f695db 0x2e4649184ac971f 0x58a5c9c923095d)) (q (w 0xc225cac0af004e 0x2c4c1fb4b9784f2 0x2e6e06f86b69733 0x9325cec0af02c5) (w 0x9762a7854704ba 0x2e7e10080551231 0xfcc1adc35b06a9 0x83c0b34ba187f2))) (q (q (w 0x2e8e10887ec841f 0x2e960b0815f0401 0x2e9e06f80dd0d69 0x129c257819f031d) (w 0x2eae0a986669753 0x1be25d6c0df027d 0x53c3f7487190e2 0x17442ec82708fdf)) (q (w 0x2ec606e813a975f 0x2ece33280dd0cad 0x270a5dac8690619 0x2e641fc4bb782fa) (w 0x165425885169773 0x2ef646687b89777 0xaa25dfc20b14bd 0xac1ad4bc18366)))) (q (q (q (w 0x12ba1adc3f907e6 0x12aa5e1c0290056 0xf5c1f94b8d971a 0x3c0704bc5877e) (w 0x60c3d14bc7800e 0x2f2e25d84a89793 0xbf411e82d10551 0x2f36016813e847b)) (q (w 0x2f3e3cd85530f3d 0x4fa0efc1df0021 0x43409e4bd1978e 0x15c02c890697a7) (w 0x1662f189fc80af 0x1bb2483c3990a35 0x1be2448c7f51122 0x17bc5644bc99792))) (q (q (w 0x2f56087813a9593 0x1df24f5c4f913d5 0x1f525ebc6f70aee 0x17345934bd98be2) (w 0x2c3084b278bb2 0x2a5edc7b70022 0x7125eec2190426 0x221438d4bdf839a)) (q (w 0x3cc57f4be1802a 0x225c220846f086a 0x173419d833d0d1a 0x10d25f1c2e30bb2) (w 0x7ec22085dd14b6 0x27b400581610c36 0x5ec2ec85cd0022 0x2f8c008800b02be))))))) (q (q (q (q (q (q (w 0x5ec18b887505c6 0x214252dc2910516 0x2f8e38d80110016 0x2f8c1808a5b148d) (w 0xa445a582fd17c2 0x2c35a4a5b8516 0x296c3c98be58022 0xa2c5a582fd17c2)) (q (w 0xbf44284a5b8522 0x35c041884117cf 0x2fa60f0813b027a 0x2fae06b8085027d) (w 0x1bda5f3cbe710c5 0x292a5f6c71505fa 0xbfc3644a4b8602 0x6425f7ca4b10f2))) (q (q (w 0x2fc60fe81f90a1a 0x2fce2ec85cd0869 0x2fcc5fac3710e01 0x1bcc220810717ef) (w 0xbac43c867d0e12 0xdc45f94bf9862e 0x1104082871f17f7 0x1c9c33f87110276)) (q (w 0x2fe45f382fd01a6 0x2fb45f58bf10106 0xb8417581cd17de 0x18925fec3170522) (w 0x2ffe3d88beb0022 0x2c0b0815f03f5 0x1dba600c17b0022 0x2ffc600879306e2)))) (q (q (q (w 0x7040418bf09807 0xb241b8888a980b 0x30140b081630d5a 0x2ffc5f58c0782f6) (w 0x2f845f18c030bba 0x296c18082fd148e 0xa441458bfd1696 0x222c6038b2694b7)) (q (w 0xb24312861b020a 0x300418b85dd05c6 0x58424181630d6e 0x22145f58c0502f6) (w 0x2ff621e86f697c3 0x7f40fd804f07b5 0xa2c34d8be087b7 0x291a34dca5b0522))) (q (q (w 0x2f8658182e10602 0xa44145869b062e 0x1a6c5f783168d37 0x2ffe4418be897df) (w 0x1a6c5c48bf917d9 0x18e41cb8a8a97f3 0x245f880810e22 0x2a2e22185d90b8a)) (q (w 0x2fac5f3804f17e1 0x73433f8bff1516 0x2f8a545c31705d6 0x1c9c5458bff802a) (w 0x2fe417e871b0e2e 0xa2c52d869b17de 0x84c364469b8522 0x296e17e82ff1712))))) (q (q (q (q (w 0x7b404181630581 0x22140bd8beb027a 0x18945fd86ac9517 0x414445861b0882) (w 0x2c9a5f7c10f022e 0x2fac5f74b2786e2 0x21d410988851516 0xc3c148828b0426)) (q (w 0x2a2e34d8a5b0d4a 0xb1c16085ad04a1 0x11045fd86d297df 0x1b5c33d88770dc2) (w 0x22145f78105021e 0x2fda5fcca470396 0x19f45ae86f30602 0x2fbc082810f0dee))) (q (q (w 0xc045c481cb110a 0x296c3528a8b17f2 0xa44145869b061e 0x1a965bd83da8d37) (w 0xb1a52dc0151801 0x2a2e0dd86a58d4a 0xf1a29bc3b70a6d 0xe644ae4b7b87a2)) (q (w 0xb6c22085f697ef 0x2fee2e285f697f3 0x2c00880150d4d 0x85c1ed4c018e66) (w 0x17145fb4c038a16 0x1524362882097ef 0x301e04286a6980b 0x23ea604c50b03f5)))) (q (q (q (w 0x14a42968c0b86f6 0xbf45f58880981b 0x1a6e34d88910dda 0x220606981150281) (w 0x5b2607c3710e5d 0x301a608c083010a 0x2140b04c078106 0x302428581ff037a)) (q (w 0x45c3534c13842e 0xe5c2334c15822a 0x175c1cb8ada982f 0x20143854c198bb2) (w 0xd4e53e8352900b 0x1bb253ecc190e5d 0x11045624c1b85fa 0x1cd41a2872c958b))) (q (q (w 0x307e12f82c2983b 0x684610c19d03f5 0x17642eb838e9847 0x1c460c8892984b) (w 0x306e60d870a984f 0x4f2614cc190c6d 0x4ec06b80d31082 0x30ae34d82f905f6)) (q (w 0x7e260fc257183d 0x2d7a616c1a1033a 0xbdc3fa86eb17d6 0x1a6e615869b05f2) (w 0x30ae1cb839b0ee9 0x30be21d843d0d31 0x1c4433f8b270e29 0x41408b8c318e3e)))))) (q (q (q (q (q (w 0x41408a8c309867 0x2144593888a9863 0x30c431286ad0c36 0x1ada618c1051866) (w 0x30ce38b8117022a 0x30d633d81470cb1 0x30de2ee862b0a91 0x30e62ec85cd0865)) (q (w 0x14b2402c8191009 0xe641c64819907e 0x17642e289f69877 0x27de4fb8710987b) (w 0x2f9a60dc80b1835 0x4fc61fc0850106 0x2f8c17e8b4a9883 0x2f9c06f8c4097c7))) (q (q (w 0x2f8c10981f9037a 0x306c1468293187e 0x2e862868ba09883 0x240a08919016a) (w 0x1be2621c0dd001e 0x30a638086f31852 0x84c622c1cd062d 0xbf438d4c479836)) (q (w 0xd6a624c0151696 0x311c0fd850d12ee 0x37462482131886 0x306c14682931882) (w 0xfcc1fd8c3c86b7 0x50c20886f9187b 0x2cbc05a867d07e6 0x20437986370276)))) (q (q (q (w 0xbf400480dd17e2 0x2f365e68bf0965f 0x196c1ad8b2f187e 0xbf45a582130d36) (w 0x311460d828d0526 0xa4c17e8b4b0426 0x30ca597cc1b051a 0x50c1f98c3d0822)) (q (w 0xbac09d867f016a 0x1c4431c80dd1892 0x2c540408c3f062e 0x2fc261ecc1b010a) (w 0x2f8c5f38213037a 0x30f409f80dd005a 0x1a6c1ad8b2f0cba 0xd6e60d828d0526))) (q (q (w 0x292c4df82ff0dd5 0xddc01a435b86b6 0x1bbc37e83fb12d6 0x32c34f86f10df6) (w 0x30f619a8452965f 0x24042398c41875a 0x18dc33e8b2f08de 0x1be42038802965f)) (q (w 0x1c0c38385d9165e 0x2fc4110821f0c6e 0x2f9c0228055185a 0x4f406e80df1652) (w 0x196c60d8275027e 0xbfc364835b0d36 0x29745aa4b2f85fa 0xc5c11087030732))))) (q (q (q (q (w 0x306c2ec85d704be 0x2d4379808300e2 0x21442080dd0276 0x1b2459780810c6e) (w 0x308252ec2fd05fe 0xa7c10c8ba1038a 0x37409d80b514ba 0x2cbc04288410106)) (q (w 0xd6c34d82a11836 0x297617e82ff0d92 0x7ec042819d0321 0x17144fb4b2f83fa) (w 0x1a6c32e84070bb2 0x27de52e835b0e4a 0x30fa067c0cf0069 0x4141f9813d01ba))) (q (q (w 0xdbc21884350766 0x17642e68bed0e3e 0x11bc21c86eb1496 0x1c6c387837712d6) (w 0x2574307820e86df 0x83e2e28287096a 0x239611088e512c1 0x1a8c38c870d041d)) (q (w 0x83e38f836f0722 0x185c1cc83710039 0x25ac1bb85ff0e22 0x12cc25a820f08e6) (w 0x2fb438f88e50e42 0x17642eb85570aaa 0x1c3438782a107c2 0x1a6c32e87190e36)))) (q (q (q (w 0x161460d86eb1496 0x9d42e985870962 0x17141ad8a5d0e4a 0x1c7a00eca5d0e4e) (w 0x97c18b820312ba 0x49c5d8420f8b8a 0xc5c0ff82f3187e 0x83c14f8219033a)) (q (w 0xa8423784730722 0x1bac525835b0d36 0x83e52e87271836 0x30fc1b7c10b1761) (w 0x67418b81ff05e6 0xd6c150829f0432 0x29743758a4b0d36 0x7438b45879836))) (q (q (w 0x310200eca5d13ee 0x37406f8851021a 0x1c822ffc13f027a 0x97c18b8221041e) (w 0xfec3758a4b0b0e 0x27dc38b8c1b003a 0xdf4099401d94ba 0x4aa107c44908e2)) (q (w 0x30fc03686178216 0x11bc23985ff0106 0xc5c110820f12d6 0x19fc2c3826104be) (w 0x740a881430e2e 0x1c3c1ad82a11836 0x292c34d865d0e36 0x760448a5d0dd6)))))))) (q (q (q (q (q (q (q (w 0x30b461b8263053d 0x214409e805516f6 0x37406f84ef187e 0xeb41ac882507de) (w 0x1a6c237890108e6 0x142c044870f06b6 0x29743758a4b003a 0x9d42e985c515ae)) (q (w 0x1c94286871d0966 0x74285872106b6 0x161e52e86eb1496 0x1c842c386b90e2d) (w 0x74286850b0e3a 0x1c9434d865d04ea 0x29743758a4b06b6 0xd6e6168bf0803b))) (q (q (w 0x37406f885100aa 0x87c040813f027a 0x1bac525801d0c72 0xc5a00ecc1b14ba) (w 0x87c1ad8587856a 0x2d7c00c82f9182a 0x4f406e80df022e 0x2ec22ffc01d027e)) (q (w 0x20c00c46b9822a 0x17fc472c0850102 0x1e822ffc01d0d72 0x177a4fbc68d164e) (w 0xbe43804a5d83ee 0x30a437b4ad78e6e 0xa34149800a964f 0x301c17c884096ab)))) (q (q (q (w 0x22525d0c1e1010a 0x2e8409f813d01be 0xadc2ef48958d72 0x22540fb81ed062e) (w 0x161c0f785de9763 0x22545d8813d057e 0xeb45904587803a 0x2c861968331065e)) (q (w 0x2e945ce85dd0585 0x30c459086b69763 0x2fc418782211762 0x30b406f8117021e) (w 0x224151813f027a 0x7435c85870bfe 0x2fcc220884e9643 0x186c3128bb186e2))) (q (q (w 0x1ab4082810f1116 0x1ae45908083010a 0xb840bd4be7803a 0xc5c50d815f04be) (w 0x30862ee8b2f03f6 0x80c1108bf70c25 0x17fc42786251842 0x20c04286ad0b0e)) (q (w 0x17fe00e86b91642 0xcc40bd8293147d 0xb845ce8251064e 0x17fc47e82c70592) (w 0x5942418be70276 0x161c59080850106 0x7444a801d0d72 0xb0412b8bee8b0f))))) (q (q (q (q (w 0x225617c86f68bff 0x28da590c5871121 0xa4c1468b4b0602 0x2c9e03b8b26946f) (w 0x1bca5f3c02b0281 0x2c9e1808637164e 0x143a5f3c0df17cd 0x177c16185450956)) (q (w 0xf3c2c683c70b5a 0x2c5401583f907ee 0x308635c80df027e 0x30845af83010d39) (w 0xc5c0e58bef022e 0xb8414689a50d72 0x2c8400e8587146e 0x1b5c18086f69843))) (q (q (w 0x1b8460c86d29853 0xc044314c2d8c6a 0xc0437c469d8d3a 0x16b45b646d98db2) (w 0x1a24221879e96db 0x25343bb4c2f985e 0x30c61fd8584929b 0x45c09e8051058d)) (q (w 0x1a6c60f876c9887 0x311600e8c211642 0xc5c623c1cb0385 0x1c5908587188a) (w 0x2ee62d68bb8988b 0x1502625c5090c51 0x11fa626c3f1081e 0x11fe33e87090882)))) (q (q (q (w 0x15246258c4d0602 0xf3c6148821078e 0x177c1fc83f707f6 0x313e16585d90b8a) (w 0x1ba43738ac50dc9 0xac46274c518cf6 0xac0878bb9188a 0x161c06f813f0276)) (q (w 0x7435c8c211642 0x311648084529773 0x30b436c4c4f88de 0x30b40668c4e985b) (w 0x2872616cc290b8a 0xf442dd83ef0946 0x2c9c2378c4f066a 0x1e40388013185a))) (q (q (w 0x177c09e8c4305c6 0x2c9e35c869d022e 0x11fe16585c508fd 0x31346258b4d147d) (w 0xfec1f5847f0602 0x177c0b98c29164e 0xb24171829f04a2 0x1a6c2ec8c4311fa)) (q (w 0x4f40288c211642 0x2ee434e81170276 0x11fe00e86b90b0e 0x1c1c3848ac50e09) (w 0x2b1662883010cfa 0x308459082cb05c6 0x7423f8c290b5a 0x95c160447f8b0e)))))) (q (q (q (q (q (w 0x14423f85fe9643 0x2ee434e8117027a 0x11fe00e85870d72 0x5d42ffc1c30581) (w 0x1714495469d84ae 0x1192495c4010ba6 0xc043714b27986a 0xc0436a4bb98e06)) (q (w 0x2f1c0e14c218dea 0x30d61db8c38985b 0x19f438487050882 0x1ba449586e4989b) (w 0x313418086590dce 0x30a461682c30b5a 0xa3434e8105021e 0x3084448817504ae))) (q (q (w 0x1a7623f869b178e 0x43c33d84411871 0xb02495c6e9020a 0x24ac616c13d172a) (w 0x6841db8a470396 0x1b442d683170dca 0x4f45ca82c4989b 0x15042108c4e972b)) (q (w 0x291c4d283f1019a 0x171418b81a1053e 0xfc6448869b0bb2 0xc5c0d081cb148d) (w 0x43c1f882510586 0x22446268b95015a 0x1a7423f8bc71842 0x291e61486d10d36)))) (q (q (q (w 0x31363808bf70de5 0x80c629c7090602 0xc045dc8891062e 0x2d2c4d282250c6e) (w 0x291c18083170342 0x2fba34ec8910d3a 0x1c0a523c2c1015e 0x17642eb82271876)) (q (w 0x175c1c9838c9877 0x18341f143938bb2 0xe4c5f9837306da 0x2d543838b5d0802) (w 0x17642e983451876 0x1a7c37e869b0cb6 0x1c0a1b6c01b0df6 0x80c3648a7318a6))) (q (q (w 0x22441b686ff0c6e 0x2d7c082847f1842 0x18dc37b810f0cfa 0x1bfc1a28c2486db) (w 0x120438084af06e2 0x1bcc1b685dd0b5a 0x1c4014802b00fa 0x224434e8317027e)) (q (w 0x2d7c378847f1842 0x15c08e436d8dee 0x1bbc0a18c390772 0x6e00d86fb0d3e) (w 0x26404f837d00dd 0x6c31b807d00af 0x1c1c2008b7d0aae 0x2d540ca81a70882))))) (q (q (q (q (w 0xc3c1708b030e12 0x19f437b836d0596 0x41408b8b5f021e 0x308413a88910b8a) (w 0x1bf434d865b08fe 0x4762d68a948037 0x1bc45ce82cb158a 0x4f401382e3178e)) (q (w 0x4ec34e82e1146e 0x11fc34d88910036 0xffc593401b9852 0x1a6c32c85d90b8a) (w 0xc04087847f1842 0x70c60f41958036 0x268c44b83f102ea 0x45c08785410666))) (q (q (w 0xc042e280cd1122 0x30d437240cd8036 0x41423f8c21019a 0x1b6400d8c290602) (w 0xedc49540cd832a 0xc0406685ad0dca 0x6c614847f1842 0x33422086e8819b)) (q (w 0xc040878c290cf6 0x47462840cd8036 0xb2c59582e3173a 0x4f45e3869d004e) (w 0x1b4423f88910276 0x33434d801b0602 0x6e00d83010dae 0x2f82066cc431729)))) (q (q (q (w 0x18da08ec89105be 0x8b41158bb9189a 0x80c16f887d023a 0x656448801b0632) (w 0x18d43698bf70dc1 0x8ac5dc81950602 0xc64101887d045a 0x47444882df0036)) (q (w 0x6e00d8891062a 0x3ea08ec0770c6d 0x35c01d8101121a 0xc5c15a81f88077) (w 0xad616f8314832b 0xdb62ef82bf0401 0x11043378b850cc5 0x41433386550cee))) (q (q (w 0x17642e6813d17d6 0x4f21b9c01b010a 0x20c350439396be 0xe4e151801b0726) (w 0x196a1f8c1a301f5 0x4f21c9c3730726 0x2fec312460d822e 0xb2c16f88770882)) (q (w 0xc54110861303c2 0x1a9c18c813d1116 0x183430d801b0c1a 0x189231ac69b1102) (w 0x884309884317ee 0x23940f0867b8406 0xc6434ec0830d5a 0x1ab433d83188d43))))))) (q (q (q (q (q (q (w 0x1a6c0f08ba111ca 0x18d4442801b0106 0xb7c12382c08c6b 0x7b41098219002a) (w 0x177415b8c228cf7 0x14a42fb86708da3 0x3064334894311f6 0x1c42e286670882)) (q (w 0x7dc33786770cc6 0x6a414986d10592 0xb2c12f82e1002a 0x19ec18c86b9062e) (w 0x204317866b022a 0x1b445ce813a8da3 0x6c0418657022a 0x18d432a86610cbe))) (q (q (w 0x1b461b9839305f2 0x195a369c1150279 0xe4c17c86350c1a 0x1b4436986d106e6) (w 0x195c33d831686e7 0xb8c09e80850106 0x19ac17c865f021e 0xe4e1b9801b0cb6)) (q (w 0xb8c1884635910a 0x21431a8ba10d3a 0xe4c34d83730036 0x4bc1c0806c8727) (w 0xe4c5ac46358256 0x2e8409e437386e6 0x1b46087801b0727 0x1a76042869d0621)))) (q (q (q (w 0x1a7423f80e10275 0x1b44171813d010a 0xdcc071801b021e 0x3842c386a08d3b) (w 0x38c00d80850276 0x2d2a1b9c13d06e6 0x1a022c3cc0105f2 0xe4a350c67d05f2)) (q (w 0x2e1a1b9c01b06e6 0x1bdc56b85d90b9a 0xe4e37b8b5d020a 0x1b461b8810517e5) (w 0x1cac36884410e7d 0x2b5c1c982f90e5e 0xe4e1b9869d0d42 0x2f7416f8c1f0629))) (q (q (w 0x21410081f90bba 0x7be0f781948da3 0xb436882bf0bbe 0x18943d88085027e) (w 0xe4c1b981170036 0x4fc016836c857f 0xdb600d808506e6 0x11c412888970585)) (q (w 0x1dbc1d68a6913ee 0x124419d833d0f26 0x87c3688179066e 0x37c016819503de) (w 0x1774285862b027e 0x6c006808506da 0xe4c1b981050d3a 0x2ec43564195857e))))) (q (q (q (q (w 0x186c08b86b5020a 0xdcc08b82bf032a 0x123451741958d3a 0x540c8848b066e) (w 0x2416f8319033a 0xbe439741ef802e 0x2fdc3b742bf8dee 0xdb632387b50f62)) (q (w 0xdce39f82f90e11 0xe4e31b82f90c75 0x225234ec6d30329 0xb22368ca7d184e) (w 0x1a740ca811514ba 0x1c436846d98036 0x2c2c37b46d19126 0x1cbc45b8a6c8dc3))) (q (q (w 0x226437082f90e5a 0x7842ec85cd0da2 0x2041c988930d72 0x4ec56b801b0d3a) (w 0x29f2368c195022a 0x11c444c843b112a 0x10e40968b7f06fa 0x4ec56b80a70da2)) (q (w 0x65408a800f0db2 0x2041c9889300e2 0x1b461b9801b0d3a 0x10c243ec3331879) (w 0x1b8417c872d116e 0xdc42208c191132 0x1b6409d8ad7057e 0x173436886a106e6)))) (q (q (q (w 0x1ae408a81e10bb2 0xe4c4498071032a 0xdce00d869d0102 0xdcc1c9c0af0275) (w 0xc5a1b9c195022a 0x30bc46c46a183da 0x1b6643e89a28da3 0x1b8600d8a5d0d39)) (q (w 0xb220f7c1ef03f5 0x65408a86e10726 0x21dc1b6867a8dc3 0x7bc0f082030442) (w 0x5c61682e105be 0x1a7404086b9001e 0x4ec2ee83730036 0x6560ca81150dc2))) (q (q (w 0x1b840ca82b70d41 0x6e00d869d06e6 0x152a0cac2930631 0x7be5b685ad016a) (w 0x12a215bc18d03fd 0xcfa1b6c5ad0902 0x7fa1b9c39f074a 0x146a33dc027005a)) (q (w 0xccc1d8469d89f6 0xce41d543af875e 0x7fc02881c48763 0x6840ce816f1846) (w 0xcb441f84bc8d43 0x142429444bd866a 0x16ac53746e18976 0x14bc28484ca9127)))))) (q (q (q (q (w 0x240c58348958a56 0x20fc236489988c2 0x23662f98a00916f 0x1642486c5f314bd) (w 0xe9c19f492b8526 0x11bc1ee8c4e93ef 0x2ae400483549403 0x178c4c04a37878e)) (q (w 0x11844818b229303 0x297e1b3837494bb 0x12a2537c58d0352 0x130419f4a7d8986) (w 0xbbc0ba82f0952b 0x1eb42f587da85df 0x213439842f1915a 0x54c486484d935e))) (q (q (w 0x243634d80fe915b 0x2b1639284010cb9 0x100638384010cb5 0xc5c16585b70e11) (w 0xa342a88b4b0426 0xd8c2ca858f0526 0x11bc21c85cd0b8a 0x14342644ad788e6)) (q (w 0xeb228ec58f0a3a 0x251425d8b0b8102 0xc5c0e6851d165e 0x164c1468b4b0426) (w 0xcfc1ee89b50b1e 0x2404239846f15ae 0x2d2a28ec6f10dfa 0xc6413381a503a6)))) (q (q (q (w 0x742c98595062a 0x147437c83ff0dea 0x1b2417b86ed07f6 0x147617e82a305fe) (w 0x88410f8b711881 0x11bc18a83190432 0x1be400e890108e6 0x1c1c20084070dea)) (q (w 0x1bb4364865b0a3a 0xbfc17b82a307f6 0xdc43c3401d85fa 0x1476480833e8803) (w 0x240423783631649 0xce41d64ad788e6 0xdc43e74b23866a 0xfbc1ae8a1c964b))) (q (q (w 0x1e941ff866e964f 0x2cbe0ed8a5a9657 0x21b25aec05103f5 0x994133890d0b26) (w 0xc541fd86f91696 0x1a6c18c82130432 0xbfc15186c91836 0xfa436c01d05fa)) (q (w 0x86410f890d86ca 0x11cc23783191166 0x2df634d8beb1836 0xa8c1fd886d0d92) (w 0x7600e82fd05fe 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14942159955973048975366),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(13,1531967),(14,5973205051),(26,136127569817955574348880391086603411529738),(29,55617229291333586676498567),(38,792727552393306248),(43,53199082445646305766228104),(44,37783285803525794504884283),(48,131406740594783),(63,8781442908838572466311),(82,95663820357678),(93,1013428677844312214),(102,9224245838549129314455),(103,1115157051948692065072375208819888735291260935),(116,106115355795602),(142,648561780674912271),(174,194620672491619),(175,873790146729820294),(176,873792345753075846),(177,873796743799586950),(178,124804368777350),(179,14905419600110310195234),(180,873791246241448070),(181,873793445264703622),(182,873797843311214726),(189,107214464712872),(195,10847144907794660253702),(199,95668787273862),(200,126455112851590),(201,126455515504774),(202,136902151110825),(213,8597119583838369095820),(215,2170465435547780508135207559380998),(220,10994520702001000833034),(225,95669055742090),(226,102266125508746),(227,102266259726474),(239,4787213223945863495938016134922379),(247,9003105586046356045971),(258,122105197422654854925770786),(259,7121294485150973870134),(263,1013422628717961364),(286,4612235490021211545642),(288,16616688732438838669006218255830958086),(294,102266662445202),(295,133053390684339),(296,133052988022930),(298,316950433490340228425023135776),(302,9224466535823135162514),(323,4464621020978344173593),(331,1121523315305160857),(334,136352328261784),(336,136351858401432),(338,302090619030650835145106874395),(339,20771479616325677961960456857401491490),(346,106115422945461),(347,8781690607368437612679),(351,12885639231),(364,1012672734756945604285477224482),(375,105565801365660),(376,16644833409),(402,1663114),(405,8117414166480538542228),(421,118761685926041),(423,68916704772860842610278535),(425,71939609680763666593792134),(426,126457260597382),(429,6826088037025628405894),(438,75868876875959186622996646),(439,14429692051),(441,8412728724089973784721),(442,1117024664621220008),(457,12013748371),(471,131956429430928),(472,1008923428546740368),(477,1085498367919333552),(481,133055269994707),(482,117661972979858),(483,133055135768722),(493,71938244396500788295458962),(504,6789199049178161004692),(512,963820353808359499),(522,9187505488733838868674),(531,9187505488733100589209),(533,8265118743802924302488),(550,1008927826257715356),(551,15034196124),(552,68916704736828746720551047),(554,563003285842886688),(573,118211795427475),(574,194621209362531),(575,14429921343),(576,16242204866),(577,125903880405126),(587,35667259750294327170621519),(604,13282196222757367775272),(606,1085494519091962057),(612,75264635363109006095352008),(613,1117020816129196200),(614,16108069068),(616,4888650044064862661540323073261762),(625,118761685950611),(627,8855306451275415355536),(630,16108069036),(631,102266997989522),(632,130307430523052),(649,174245343525708220499559552772610842132568),(654,8412728726289198416066),(657,9187577559523492823249),(666,4280162592940209135666),(667,36876591452328370083913778),(672,1094498417932353582),(684,2434178864865468816020628893401122),(687,1121515068766748853),(688,134706416484532),(689,136355885252788),(700,123314861355260900778098742),(704,2028466291749552967052931537059858),(707,864790096045735999),(733,1126033512673812693),(762,14351864145614343323654),(763,4722929494952654897212),(764,14315123789751604543522),(765,15089887040847405711394),(766,14499591230488700059682),(767,56826413405907541311045770),(768,3187043),(769,11745312907),(770,3186983),(771,3350827),(773,1035908187906162790),(774,12550520971),(775,14942313105852063088706),(776,1089951383434608754),(777,1080944184179867760),(778,58337459774754462762958956),(779,846763051541749900),(780,68915893012521213693763723),(781,702641815480746012),(782,1116972981198831736),(786,80273610948714),(787,1094493471136465043),(788,1884387),(789,131406874820783),(790,136355885326525),(793,562985691509096496),(794,56825859908998741122744458),(811,684627416971264024),(828,4612167936026263920666),(829,1071953480082710663),(845,12416393279),(846,4722875446807511826479),(848,1071958978312134825),(850,619041957887140688030858600618),(851,864771402066083904),(852,508960089509019662),(853,1121523865061171369),(854,80273610948686),(856,963869287847886934),(858,80273610948698),(859,1008886590141939808),(860,14429937811),(861,3579091736498079719449),(862,4929219817147943206627281653375120),(864,5071065444289310740003557114265661),(865,134706416558269),(866,1126033512673747122),(867,98967590600828),(869,950366185211486346),(872,15033663581),(873,12550561934),(876,15101141148),(877,1040450275608510665),(879,4243174525901812195402),(880,1121528814205984944),(950,1116998823077904536),(1006,8264925050529462878257),(1007,864786795631353905),(1008,35893516906349038996672578884435828810),(1009,1026942225639678146),(1010,118761685925959),(1011,131956831797359),(1012,38688024583651682209234961),(1013,35667370426252419142180911),(1014,4722929468561154244640),(1015,4169392038360845066257),(1016,316946804609817446646217383953),(1017,8412692696941886718105),(1018,11677474879),(1019,38689980154717171209453627),(1020,38690127764709004070862910),(1021,33249260347934903160397866),(1022,38689795484596856347287584),(1023,1080949679992873053),(1024,10268819591),(1025,4169401061505165893649),(1026,105565599940671),(1027,221199),(1028,1523835),(1029,12482781247),(1030,131956831281259),(1031,9039931532844889342146),(1032,16643973207),(1033,16644751479),(1034,16644882551),(1035,33249407921889691860066318),(1036,596759038582136557562832109744),(1037,38690090776634818042658848),(1038,8965991420966902775942),(1039,4501428942933745811471),(1040,136355885252793),(1041,34156212980577554080808998),(1042,118211527385238),(1043,4612231016111619637304),(1044,1116990023025008686),(1045,38690238206454625577926688),(1046,851266649557827642),(1047,4722929499351238279228),(1048,123709018415257),(1049,14429659278),(1050,14429667481),(1051,8389615670),(1052,84672663699510),(1053,84672663699534),(1054,963850593868234838),(1055,8892357587952331268290),(1056,657604169670508590),(1057,657604169671082030),(1058,4612194984015730270287),(1059,132504104665257),(1060,132506252411081),(1061,12483256378),(1062,15033958529),(1063,80273610948732),(1064,837749804301860922),(1065,837755852756664378),(1066,869296995013394588),(1067,15906381997),(1068,1753183),(1069,6825826766117115576342),(1070,64080595611984007657504902),(1071,16643973198),(1072,117660630048832),(1073,80273610948662),(1074,8781442908839042203787),(1075,106115489980589),(1076,1117010368217661497),(1077,8322474071),(1079,1121530462063755417),(1080,67707852753726703172853817),(1081,64684652643872754857623598),(1082,869296444452053116),(1083,869293696008290350),(1084,7121294494496553648182),(1085,14315123807345938333762),(1086,14832705692),(1087,123709622001783),(1088,102814606057614),(1089,10336018579),(1090,12550611091),(1091,137455262802098),(1092,9187573055923462873301),(1093,102814740168794),(1094,102816082477195),(1095,14430003350),(1096,12886327359),(1097,3468402267056396263453),(1098,74962293209714411527602344),(1099,8154415755863763951803),(1100,436899747295928345),(1101,136352327721024),(1102,136354475204704),(1103,1085473625686343855),(1104,2048111),(1105,4722803382616874156064),(1106,136352327803005),(1107,1080959577744744497),(1108,136352327802993),(1109,9187528005075795230806),(1110,3578961118363983937561),(1111,132504104698029),(1112,131951596937240),(1113,8154433764214355206280),(1114,85766269542459),(1115,72846193360509896266252482),(1116,85769021038653),(1117,105564794118208),(1118,130857387450534),(1119,121508115734677),(1120,137455262802130),(1121,8892402627796627202221),(1122,6936754980772325261457),(1123,38690238463189493366661179),(1124,614091106047893552814687125672),(1125,16107036775),(1126,16711983288),(1127,1085498366644265136),(1128,16107552879),(1129,8255135798),(1130,123152752181295),(1131,123156980162656),(1132,3578961118364319547417),(1133,35666521704868450446655513),(1134,909366),(1135,4611978786491785805853),(1136,1035946675981058201),(1137,36876480528639309231087642),(1138,96217066496016),(1139,8892402601955956195497),(1140,37783396483988588099002448),(1141,136352328261805),(1142,837755303000883335),(1143,118761685803158),(1144,126449877377063),(1145,38690238463189494776291420),(1146,36876591452328370553446455),(1147,10537320595),(1148,851282596570955932),(1149,15906472108),(1150,1126002723596443802),(1151,38690238463185095320100893),(1152,15101264077),(1153,1835103),(1154,16643981407),(1155,38689795687281930866655249),(1156,8596759265629327753272),(1157,55617118538808251510825103),(1158,941344690761965702),(1159,977373487780929670),(1160,1116998267818156087),(1161,1121529363693240532),(1162,427874953908797466),(1163,36573806500493921026777110),(1164,8781487944834846146698),(1165,5030567478075590503226951418216480),(1166,2776770848967992793961636349407734983503085600),(1167,4612113896130075885600),(1168,6604465837232668205078),(1169,6161743979463638966294),(1170,1116976274834137143),(1171,9150422825756194070571),(1172,35667111987164711735386134),(1173,1121530463204679849),(1174,75566756029453582529528002),(1175,33249260347934903093248014),(1176,9224214307853307166858),(1177,684613669854060599),(1178,38690090632502035633012768),(1179,35667554709024130099240998),(1180,1116999922856960055),(1181,34156212967058508525740046),(1182,33249260347934903160397838),(1183,515043509754826765136007618694),(1184,5571448169104933314598),(1185,1117016417008984216),(1186,1071960626908471438),(1187,1071952929991499918),(1188,6973445756352802979872),(1189,35666521691354353029759001),(1190,133049028091982),(1191,8596759265629327523896),(1192,8006823787225169404044),(1193,990895282651758619),(1194,119311374540934),(1195,1080943079768596527),(1196,9150449786876590481433),(1197,12885680192),(1198,4722929494952654798896),(1199,7084252354570109820987),(1200,8892357587952868188354),(1201,118211594215559),(1202,8412710711340798976150),(1203,614091106047893552814687387848),(1204,1126003273486450845),(1205,8412728726839155589314),(1206,9187505493132019597506),(1207,37783433413511580656353362),(1208,8412710709141372993730),(1209,9187568545176003158217),(1210,544999332962304056),(1211,14161199251),(1212,12013715603),(1213,33248374904215516744073233),(1214,6825826766117115674646),(1215,1121515066820534441),(1216,4612194985665601798224),(1217,10335953035),(1218,80273610948703),(1219,8117436682278578323596),(1220,1876063),(1221,778294),(1222,10201325592),(1223,8892402621749313249456),(1224,1204366),(1225,8855013683209272148028),(1226,12953493680),(1227,1080970025589129360),(1228,4464643547774721916984),(1229,544992735892537400),(1230,12953518253),(1231,38689795687284129889910801),(1232,9039481125597648486460),(1233,15101296841),(1234,132504104689837),(1235,128108205899977),(1236,963856087936098331),(1237,783705505234690097),(1238,38690238463185095252992029),(1239,12885958753),(1240,4612217503663067455550),(1241,1040450275608019079),(1242,136905573990569),(1243,123709823754385),(1244,38690127778220902934364222),(1245,37783433399996382519738430),(1246,4353697344013394558998),(1247,102266258841646),(1248,2028466290842674116885172300431366),(1249,1071983718934585510),(1250,1121520016703504534),(1251,36876591438814822623879230),(1252,9187568541327712329912),(1253,563012083009732682),(1254,7674741834561635860620),(1255,9187564047074940551344),(1256,8412728726838417309849),(1257,8892402627797969510608),(1258,36876296263881448235851818),(1259,4888650044064862643525923624059053),(1260,1126034609567867050),(1261,37782879889577884168896591),(1262,16309403835),(1263,62871522110316104501043340),(1264,292188609947429304022713688143),(1265,38690127764698557099524143),(1266,900821639964467334),(1267,38690127778218153685532734),(1268,38690127728674708889518135),(1269,508966138500882511),(1270,68915929865480813025755282),(1271,84672462856331),(1272,33249039131134402605752334),(1273,1085495617328259256),(1274,37783101322572609931190351),(1275,72846193301957052991029393),(1276,35667112131297494145032214),(1277,38690238350587407785787421),(1278,38690238445171796456489019),(1279,55919313100224310939861132),(1280,134705275666588),(1281,127008090284167),(1282,4722929486155488100432),(1283,38690238445171796456726590),(1284,119311374639255),(1285,37783433278372801751171101),(1286,118761685926023),(1287,38689205319407381657427993),(1288,6825871834553210798184),(1289,38690090871222504845139993),(1290,12952477745),(1291,128106058088617),(1292,38690238463185095320150075),(1293,8781690607368437842089),(1294,8486475169637500256450),(1295,38689795687284131098124336),(1296,1022385842474016842),(1297,616567892894588977933727752392),(1298,1121520017039089872),(1299,1117024664621359281),(1300,4612235510914348630090),(1301,38689795628729639025442895),(1302,9224493566766748229813),(1303,71939646596776410226426050),(1304,1121530463808970968),(1305,75264524678133266622603473),(1306,5719040153687721467986),(1307,73148498561854702704287944),(1308,5719040153687721467978),(1309,38690127778218153081290807),(1310,7449526319),(1311,75567014405474952301674706),(1312,75264118786712700272050370),(1313,37783433399996382318174270),(1314,8006463442074871758880),(1315,6936818043812565958807),(1316,3468402267055859392541),(1317,102266258841655),(1318,69521536631065378811347138),(1319,15101239504),(1320,1126006022265520285),(1321,1049444828667314345),(1322,9187564047075276284112),(1323,37783433399998032659595326),(1324,1228939),(1325,71939498793112749145948328),(1326,4612122917624928018464),(1327,1117024664621359272),(1328,38690090857708407898202174),(1329,3579091739248066830368),(1330,38690127728669760617431095),(1331,11677720622),(1332,9224471048769685340372),(1333,38689980141206372327481406),(1334,36876185524866912287866959),(1335,131957033476281),(1336,9187564043226448634064),(1337,16779190503),(1338,1121530462131069129),(1339,9224412493177765421266),(1340,1126033504149856307),(1341,117658080182418),(1342,9187550532427431878822),(1343,123708816728209),(1344,1085498367650955468),(1345,38690090632502035968426009),(1346,9187573055923462799573),(1347,120956816359563),(1348,106114684657821),(1349,619041957887140688030858600621),(1350,616566986126441793166385938626),(1351,20771641895413477735266988153133924386),(1352,8117522241875204046988),(1353,95669055742095),(1354,75264229494205887253414082),(1355,38690238458685343916367901),(1356,38690127764709003466760254),(1357,136904298954965),(1358,1117024664621359297),(1359,10067517575),(1360,38690238463189494776291388),(1361,134706416525492),(1362,3948026620171965292614),(1363,9187568547375093317812),(1364,8117544759873340907660),(1365,66498742345067553988214924),(1366,968389378673074311),(1367,63775338472162517446254671),(1368,4722929499351238410332),(1369,7785075489943191248970),(1370,136902151209113),(1371,534855081235517508008307933255),(1372,1089989871509602502),(1373,1089998117913944265),(1374,1085494518957662409),(1375,7785075489943191248922),(1376,132504104698001),(1377,9187550532427432255689),(1378,9150422813659485626426),(1379,8412683683694915371161),(1380,4169401061505166336032),(1381,136355885252797),(1382,9224462010780346433682),(1383,619043469044410693370374078598),(1384,9224218816400468451467),(1385,8892357587952868163778),(1386,8892402619550289985737),(1387,9039954060190284447938),(1388,1089989871509577929),(1389,33249408066022474269712398),(1390,38690238350587407248916509),(1391,5719040136093387677746),(1392,132504104665233),(1393,38689795628729639025369120),(1394,8781695141208057561256),(1395,75264524651118265860980930),(1396,71939646596776410427867330),(1397,136902151110809),(1398,9187568547375831818456),(1399,75264561580636860640370904),(1400,9187568552323634102473),(1401,574474002033400409435051335854),(1402,616564265785070719723181228206),(1403,9224462011331243311274),(1404,1121523863249158325),(1405,102266997989527),(1406,34760417766588171598618703),(1407,1228827),(1408,8892402627796627038377),(1409,869298644482064438),(1410,103916332540050),(1411,3579091739248066830361),(1412,22747306794745796968203050523316419566357688311840),(1413,8855378519866314449039),(1414,137455061483694),(1415,1126034063570518067),(1416,7379494858986439647366),(1417,133055471313042),(1418,11879637135),(1419,876498424257900584413914808362),(1420,8966086009753687195827),(1421,4243174525351855054870),(1422,86321730314382),(1423,619043469044415206315850285190),(1424,6936818046562083356826),(1425,131955691233424),(1426,68175828475979),(1427,8597218685024632193218),(1428,86322065752118),(1429,1008889886528970839),(1430,38689205319407381120229393),(1431,589331095967219754539572125864),(1432,1013428126947156118),(1433,37782510954694209209368605),(1434,45943350546417413804965905),(1435,1116928445541433369),(1436,8302030241391251529782),(1437,873792346357121158),(1438,4612231007314720849945),(1439,8781519470032237764750),(1440,20771641885508748347590385332159676450),(1441,4722803379867624931353),(1442,38689795484596856615723040),(1443,8412728729037172129949),(1444,133606837903547),(1445,98967590600758),(1446,1126033512673779925),(1447,8892402596457995182222),(1448,95665095827510),(1449,8892402596458196713614),(1450,9187505475537685807239),(1451,119311374639250),(1452,12550643854),(1453,9224466514930870689962),(1454,8781442908838572449931),(1455,102814740168758),(1456,106114684625049),(1457,106114214731921),(1458,106115490029721),(1459,106115020071065),(1460,106114483200145),(1461,38690127764707354199154735),(1462,1094478076094660755),(1463,106115221594269),(1464,869298643206905910),(1465,128108541042822),(1466,9224493566767821971637),(1467,118761685434503),(1468,75564800543957036742049947),(1469,133055739748498),(1470,8302007712955136942143),(1471,66498447057536491931697290),(1472,4612167953619255418909),(1473,1080943080842584118),(1474,36876185524866912287842330),(1476,869296444452053046),(1477,36876296268389996135145519),(1478,4706091024656951598352550139912206),(1479,7969961822627082592394),(1480,4827787959670097502203867470159894),(1481,4827785482278861656925031203528726),(1483,38688024583653881769361433),(1484,8929192521607073153170),(1485,8265109701964690702432),(1486,873796744135131270),(1487,8781487944834846253198),(1489,38690238422629056958955537),(1490,71938244391981243870298246),(1491,118207634554970),(1492,8781690634857772073094),(1493,684600475714592801),(1494,14429569159),(1495,427872754617073686),(1497,5608490317826732245016),(1498,5030567478075590503226951418118176),(1499,1071983718934585383),(1501,616559428347356908882406244400),(1502,15369437304),(1503,316946804609817446647224074265),(1504,36876185380734129878220847),(1505,1071983720074961031),(1506,995413729444282515),(1507,117657945956491),(1508,1035951066040360999),(1509,9187564047074940698790),(1510,6494042137350316023950),(1511,133049028091994),(1512,117657945882763),(1513,10537255051),(1514,12550643862),(1515,14362271834),(1516,131950053392449),(1517,8929034874177625145458),(1518,8412584591307564245127),(1519,103916332474506),(1521,6862999537922155364415),(1522,8412526040113757700186),(1523,118210855911559),(1524,6862977010027407228991),(1525,11745304711),(1526,12482986047),(1527,6936818043812565958802),(1528,6494042137350315819142),(1530,50033081278518),(1531,37783101309046415134425105),(1532,38690238422652148850892829),(1534,53332555513885),(1535,8412553066109837049914),(1536,864790096045736000),(1537,72844938756707061037490322),(1538,9224489063168194584754),(1539,864787345521631296),(1540,1085464278964977830),(1541,15906513068),(1542,1085498367650693292),(1543,864749957629435968),(1544,873797845257437327),(1545,8892204438074592379026),(1546,864793943195304000),(1547,38689205319407381053177873),(1549,12886425663),(1550,8486466149785069477952),(1551,1126002723596443818),(1552,117659421818943),(1556,11677679679),(1557,131947905556497),(1559,10469777501),(1560,8006463455270622101560),(1561,1008891537675518010),(1563,9003105614084372316335),(1567,837765747757408319),(1570,1013431426690482332),(1571,97318457401482),(1572,6862999537922155372607),(1573,16175194339),(1575,123709555376284)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577049,get4 s2577049 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577049 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2122436cb5d03fd 0x2e925aec33313a2 0x5343f64b8781ba 0x2e862638c0c972b) (w 0x18925d8c2110a31 0x1ec45aa8011002a 0x1cb25dcc293051a 0x177a5f0c6f505f2)) (q (w 0x89c5a54bf38a1a 0xe543794bfb845a 0x17bc34e4c198e06 0x8ac5a54c238df2) (w 0x25ac2394c25844a 0x20fc1b98236984f 0x30d628085da985b 0x218a40bc501102d))) (q (q (w 0x120261cc0d301ae 0xca431544818652 0x18603089028c57 0x2822365c3270d95) (w 0x2d45bd4a0987d6 0x13c624784f096f7 0x1fb252ac50914a9 0x178c4ae4c3b8bce)) (q (w 0x27b600a89ec92bb 0x8f25bac5ad16e9 0x1784417423d8b3e 0x17de2f185f6905f) (w 0x286a58dc45b1635 0x35c54f4a1b8a1a 0xdb62ee836c987b 0x282a5f1cc4917c5)))) (q (q (q (w 0xd8456c4a0b8b3a 0x2bf622e8afc95b3 0x21c2578c33715e1 0x17bc57148718606) (w 0x241e27c890695c7 0x11425c5c5a91715 0x230451f4451801a 0x1aee22b86ba947f)) (q (w 0x2e8a4d6c59f1359 0xbe45df4ba38be2 0x2b5e2468ad6977f 0x284a599c14d1665) (w 0x5c401d4a138aee 0x2e860b78ba08077 0x24fa35ec1790d79 0x17844dc493f800e))) (q (q (w 0x275e0bb89d69373 0x2a6254bc5e1152d 0x179c2db4a998bde 0xa9e24382a69883) (w 0x10da621c5eb1505 0x12145a04c4988b6 0x9562f382549683 0x792243c487151d)) (q (w 0xbdc4fe4a8f85f6 0x313628585de93fb 0x26025fcc5f117f1 0xbe4456498189ea) (w 0x314617d87fc915b 0x144a5b5c5ab16d5 0x17842ed45138baa 0x2eee2f18bba98a7))))) (q (q (q (q (w 0x2c225c9c56b1725 0x142448e4b0985ee 0x27b60bd89ec923b 0x7ba571c45915c5) (w 0x14045c541ef8496 0x27d627f89f49717 0x2efa564c4591591 0x2401d4bbf8be2)) (q (w 0x26e62cc89b88077 0x2a624eac4ff13a9 0x1174535445988b2 0x2a662f28adc94d7) (w 0x310a3f6c5f30fd9 0x179c4fe4add82a6 0x116e22d86de93fb 0x314236fc5f31729))) (q (q (w 0x17042894b958be2 0x2c262f98b088a27 0x27e248ec5f31239 0x143437f86f30ae6) (w 0x2ffe38d8bfe9887 0x314636285630a91 0x3102556c0271559 0x8641034c4185b6)) (q (w 0x19f434d8319062a 0x11a40a8814b0cb6 0x306c00e85d90b8a 0x1b240408637010a) (w 0x81e17e82a305fe 0x2f1c0168bdf03f1 0xc5c34d847f01c2 0x4fc09e80ad0632)))) (q (q (q (w 0x2a6262acc1b17bf 0x2dc433e87090296 0x18dc2ec869b062a 0xbfc3648219043e) (w 0x2cd41518c1b05fa 0x87c11086370e06 0x1b2460d801d0bb2 0x2cd617e82a305fe)) (q (w 0x2f7a5e6cbcd03f1 0xbfc3648c1b166a 0x1be410382fd0546 0x42c31a420785fa) (w 0x18d600782e9017e 0x2cd61c58bf50ded 0x1c417e85d90bae 0x13843804bdf9322))) (q (q (w 0x175c2e285f90a32 0x1c0c10186fb0d3e 0x8645f182530442 0xbfc3648c1b0426) (w 0xc52270c2a305fa 0x1c1c62bc28d15f2 0x171428d82870962 0x1c0c101801d0bae)) (q (w 0x84c10c8be30442 0x306c17e82ff0d92 0x17d427082878546 0x1cc03a869f0dde) (w 0xa8c60d821f0c6e 0x1ce17e82ff0d92 0x18242db84870511 0x13a415385fd088a)))))) (q (q (q (q (q (w 0x9d418a82cb0e12 0x1bbc17b85cd0b8a 0x88438186fb0d3e 0x84c10c8be304a6) (w 0x306c17e82ff0d92 0x50c01b80e70546 0xbfc364821f0c6e 0x741518c1b05fa)) (q (w 0x2e4143851901ca 0x175c2e2814300e6 0x87c31b8203003a 0x4fc06582210e06) (w 0x1b245ef8c3f1836 0xde15182fd05fe 0xb437a8c431231 0x1764594810d01be))) (q (q (w 0xbf417f86c9003a 0xa8c09f80cb027a 0x1d65e3811880e7 0x1cc33e80371669) (w 0x2f7c2eb85d9187e 0xa8c17f86c90cb6 0xde17e86f305fa 0x110437985810869)) (q (w 0x1bdc08283b50772 0x34c1f283e717d2 0x19f407d87090196 0xfc17482650dea) (w 0x2fac18a84130846 0x2f8c01b869b16fa 0x173410f82130432 0x306c00e85d90ba6)))) (q (q (q (w 0x1bec34f82ff0d92 0xde151820705fa 0x2fb4039c3b51381 0x742e980cb07ca) (w 0xd1c1a186fb0d3e 0xe341c58c3f0146 0x1bcc2eb85d900e2 0xc6423f86f518aa)) (q (w 0x1b241518c1b006e 0x224a00ec2fd05fe 0x1bdc4e08073087e 0x7409d810b0cfa) (w 0xe2c1a183470146 0x1bcc61f86f5071a 0xc6462a847f00e2 0x306c2ec85d7006e))) (q (q (w 0x1bec34f82ff0d92 0x23b200ec2fd0546 0xa841894037800e 0x87c1108b8280e7) (w 0x306c3798c550173 0xbf415182ff0d92 0x6a459740e5803a 0x2654285852b0a5a)) (q (w 0xe643818319062e 0x1bcc04080b90c6e 0x1bf400e839101ca 0xbfc1518c1b0d92) (w 0xe5c329401d85fa 0xe5c34240b98ef6 0xccc47d40e58c62 0x81e4b6847281cf))))) (q (q (q (q (w 0x14a2143c2d5105d 0x1f1a144c48d091e 0xfda153c77b068a 0x39c26542f786aa) (w 0xbf60a3868081cf 0x27e217fc05507b5 0x2f4a1a1c5d90ba6 0x20409f43478106)) (q (w 0xf441d6846c876b 0x25721dcc3350672 0x12ec2c8443f8406 0x19141cc876a89c3) (w 0x16061db8c4889d3 0x442e6c0151749 0x84c10c817b17ba 0x4400a861c8bfb))) (q (q (w 0x12ba304c7b90016 0x154c3c7435386a6 0x32c0a048ed8f16 0xb8416f8a5a9383) (w 0x3c05685fe93f3 0x2cbe220882e8bff 0x257259ac44912d5 0x540b24b7d8732)) (q (w 0x2e0e245800b0022 0x15825efc01502bd 0x11043ce456187a6 0x11042fb4be98d2e) (w 0x310e21d85f6987f 0x17da624c2db0bed 0x8445be4c558596 0x18ac1a884ac98b3)))) (q (q (q (w 0xd842ca4c5b8c52 0x39c6064c5d86c6 0x1644551859481cf 0x22ca62fc2930986) (w 0x318618c846f0346 0x1644495828d1705 0x7400d865c9257 0x3196208847298c7)) (q (w 0x319e1f080df1765 0x19ac00880150cad 0x1892634c66b0016 0x1ec400a80110016) (w 0x54005816098d7 0x4400586ac98db 0xab2637c76f002a 0x14043df42ad803a))) (q (q (w 0x26fc0524c718a0a 0x15b423c8496937f 0x205e00e881698e7 0x135a63ac01d1781) (w 0x31de2d481b30a02 0x31e63b583710f21 0x31ee00e83010dd5 0x652471c5a511c5)) (q (w 0x14245724c7d845a 0x2832640c4bb18ff 0x1dda4b8c00d12e2 0x168438f4c8380ee) (w 0x15d43e145a18b4a 0x60c2ba8498990b 0x1bac0d987008933 0x17ae2f585da990f))))))) (q (q (q (q (q (q (w 0x4400a800b0d6d 0x52c0a3862e9913 0x4bc025806c9917 0x7449b406d8266) (w 0x1c0456d86f2825f 0x2b6e0088018926f 0xe2a644c7a11911 0x2c3054c8d80ee)) (q (w 0x323e3d78011002a 0x2f6a648c183025d 0x14242544bdb802a 0x16600e80589927) (w 0x1e9464ac2cf0bed 0x326600e82aa992f 0x4ea64dc3d91041 0x65c25c4c9d804e))) (q (q (w 0x130c3554197892a 0x15c42bb878a892b 0x164c56b85948973 0xfa64fc42515af) (w 0x3f4049c3650126 0x34c09f813b0152 0x1244246858e9943 0x14402481de9947)) (q (w 0x255c3ef873883bf 0x18cc5ec83068fbf 0x141c2808772994b 0x8d60d08234994f) (w 0x32a62f885ed0fa5 0x28fa655c21f062d 0x32b619483270662 0x32be00e801b0e21)))) (q (q (q (w 0x2d3a658c0610bbd 0x89418b4b4f8102 0xd14281838c9967 0x32de2d58434996b) (w 0x7760ee81d70139 0x20f216bc2d705b1 0x32e65f582d9821a 0x4ea16cc2d90279)) (q (w 0x32ee08780cd819a 0x1a9265ec5a30ef9 0x15445874cbf83b6 0x33060408b58961f) (w 0x220a661c1111079 0x23b447a4cc58216 0x23d63c7859f0f16 0x1df2663c0810279))) (q (q (w 0x13d402c4cc98b3a 0x27ae25889ea9997 0xc22666c10d1305 0x171c2db457d8afa) (w 0xb8c65d457d8afa 0x33461018c3a999f 0x29f2669c4250b25 0x741844a7d8312)) (q (w 0x303266ac2cf0bce 0x14aa66bc6e103a2 0x85c3584cd98752 0x742ed4cdb843a) (w 0xdca66fc59f19bb 0x11cc670c46f088e 0x339653f89d119c7 0x20ea550c5511541))))) (q (q (q (q (w 0x167c00e82ab020a 0x20ee48e87888557 0x5243328cc50d0d 0x20c320883d029e) (w 0x20f2673c081010a 0x1b141e24ce980aa 0x2a843c343c58a9e 0x1d1c2858c370f12)) (q (w 0x179c2cf86c58bbe 0x2a86389872d059e 0x27f258ec0d31639 0x1c4c25c8ceb90b2) (w 0x3352676c72d0dea 0x2a846764cef84f6 0x21642ed4aa19142 0x1e1c27e8ced803a))) (q (q (w 0x33c637a87850aea 0x2b40fe867b19d1 0x179c2cf8cf08cf7 0x17dc41d4ce98e5a) (w 0x327c481877f0876 0x9d443482790cca 0x1bd400e874719aa 0x1e1c3be872d059e)) (q (w 0x32e4343483b99d2 0x2b40a781490cca 0x32e6673813f027a 0x9a441e810d05dd) (w 0x157433280ed17d6 0x9d443482791776 0x1ac427a84dd0c66 0x88c10a821b0f12)))) (q (q (q (w 0x19ec1018cb90c82 0x339c09f813d015a 0x1cb437a87871076 0x19ee55085dd0e26) (w 0x20ee3c285030555 0x24743c484f90555 0x743be843b1076 0x327c3bf8903059e)) (q (w 0x327c48189fd0e8e 0x9d443482790cca 0x12e4396874719aa 0xaae37a878b0486) (w 0x20ee6738adf0279 0x19ec3c582430556 0x1bd400e872d059e 0xc5a155c7130b3e))) (q (q (w 0x222441f467b8442 0x27f617586b0923b 0x2a863c2857519bd 0xc5c4ca819513f9) (w 0x27f617489fc9777 0x32e63b384ff0f0d 0x1e1a66ac4f50f0d 0x1a1c16a877d187e)) (q (w 0x8843c4871316ce 0xaac10c82130d62 0x26445e8811899cf 0x1d9a674c13d17a3) (w 0x178c3624907920e 0x1c4c2cf82210f12 0x12cc48346c58556 0xb2c18a828d0f1a)))))) (q (q (q (q (q (w 0x80c5f987850d8a 0x84c358821f0c82 0x8843c485e30432 0xa342c946c58556) (w 0xb448c49078aba 0x4fc08680e119e3 0x33ce31a8c11027a 0x1a1a67ac2d50bed)) (q (w 0x1e1c26e8cf3135a 0x339c36285dd0efa 0x1ac410f87130e8e 0x1e242f182190426) (w 0x1e22362c2ab0442 0x3356155822119aa 0x3262673c0cb1379 0x216402c4cf39352))) (q (q (w 0x12e415582210f12 0x335438986f50d8a 0x335616a8c988d8b 0x27a267bc59f19e5) (w 0x14343c487850bc6 0x742ef80610a16 0xaac389859f0dea 0x21645c24cb99972)) (q (w 0x1a1c4d484410ece 0x1df43c386a113fa 0xc642ee87130b3e 0xaac3628cb9062e) (w 0x1b1616a8c3e8557 0xcfa65cc37308e5 0x199267cc427150a 0x20c5ce4b97972e)))) (q (q (q (w 0x2b7c5f5813b027a 0x8ec2cf801d0e8e 0x1c4c39682cf0556 0x179c37a801d172e) (w 0x20ec389872d059e 0xaac11d859f003a 0x20ee389872d059e 0x1ac2521c59f1485)) (q (w 0xc5410c821304ae 0x2bc4bc4adf862e 0xaac56f82e9049a 0x8ec67b483b9076) (w 0x1c4c34382d50556 0x75409542ab9076 0xdac1b2852c9077 0xc2e2f9830a95bf))) (q (q (w 0x2dca5cbc5ed0bb5 0x13f43c34cf78052 0x743fb4cfb8f0a 0x33f61d484748fef) (w 0x1e3a67fca9b15a5 0x7447142ab8556 0x11c420e837291c7 0x90c64c4d0188de)) (q (w 0x341613a83149a07 0xc52683c4f90a31 0x82c61d4d09851a 0x78c13582a89a17) (w 0x16541ec89d69a1b 0x22ac2708509181a 0x275e3c287470f12 0x1b54687c5010f0d))))) (q (q (q (q (w 0x343600e8d0c9a23 0x31de26e837118ed 0x22ac44485091031 0x1e143a387830f12) (w 0x204c68885da9a27 0x179c2cf82ab003a 0x240c3c787130e5a 0x2a862f38aa09a2b)) (q (w 0x290e00e8a430f1d 0x3436167859f1a19 0x5d41d38cf90531 0x2e84606852d06f6) (w 0x22ac32085090dc2 0x82c10489d70f12 0x1e1c0d98d0d0406 0x2a842498a430972))) (q (q (w 0x1e0c4818d151a22 0x1b5437a87130e8e 0xe9e396878f0556 0x14ac467837f067d) (w 0x204c675878e919f 0x1c4c155872d1a22 0x9e464f866493af 0x14ba521c63304ea)) (q (w 0xdfc1c08aa18356 0x11cc238896d084a 0x8243c486410752 0x1d1c3c182030416) (w 0x1cb41d389d71486 0xaac36a86f50e8e 0x9b21d3c7130f1e 0x74154426d803a)))) (q (q (q (w 0xab2521c24313af 0x25743c34c9f8b3e 0x7468785da99d7 0x1c4c2cf82ab0daa) (w 0x1e3c3bf85e51206 0x34243584cf99026 0x8b411389fd1a2b 0x17dc3c489fd9776)) (q (w 0x1e1c3be89a90876 0xe6c21c8b2c9a2f 0x8943c481310c82 0x1994358822703aa) (w 0x1a1c14682950526 0xb2c16a8317062a 0xe9c38981051a2e 0x1e3c3bf85e51206))) (q (q (w 0x6cc3c34b2d99f2 0x33aa64fc6d5193e 0x8943c486410736 0xa3414986b1044e) (w 0xb2c18b83150406 0xaac3898b2d193e 0x33e43bf83a70f1e 0x327e00e8c34965b)) (q (w 0x2164675cd0f19bd 0x9c267cc78d0bc2 0x1c406581e7142a 0x216a50ac13d0276) (w 0x80c09f83190196 0x216e0f481e300e2 0xaac36a8cf90e25 0x216a67cc78f1026)))))))) (q (q (q (q (q (q (q (w 0x1e1c42dc1b3003a 0x24aa68bcd0f0306 0x29cc1138c930a72 0x178c3c48d131156) (w 0x343c42d817d19be 0x216468b87850f0e 0x8404c485b8f1e 0x83407081d90c82)) (q (w 0x344c09f899111f2 0x2eec18b8aeb0632 0x78c0f4820300e2 0x1e1c0d98d0f003a) (w 0x1bd467c885b0aea 0x1b543898b2d074e 0x74154826b0556 0x1e1c0d9878f0b3e))) (q (q (w 0xe9c37a8cf910b6 0xaac36a8713165a 0x11cc224896c84d7 0xe444ae42a988e2) (w 0x27f43c482a910b7 0xb5418b86870406 0x33e43c3826b0596 0x1c4c3c787470f06)) (q (w 0x3372135cb2d074e 0x339c09f4b2d8a0a 0x2cb642c8b2c99bf 0x33aa673c6f50972) (w 0x33ae3c785e10972 0x32642ea81051429 0x1e3c2cf801d19d6 0x28563c582430972)))) (q (q (q (w 0x14d2084c1090ef9 0x424002861f02ba 0x1abc3a289d70362 0x1e2c2cf88e30486) (w 0x90c2cf8c74800b 0x6040028cea8213 0x167c6738109142a 0x1e3c2f086f50f16)) (q (w 0x4ba002c78d11da 0x1e2c25c82cb1a0a 0x23d461a815c8213 0x178425c859f003a) (w 0x17ec31088590f1e 0x3414648810902fe 0x1416582d305a2 0x1e3c35787810f1a))) (q (q (w 0x1637a878b0972 0x4263c7859f1659 0x32644fe89a90e25 0x167c08485e30f12) (w 0x1e2c12184b90f1e 0x1b5413580050dea 0x42615583a70e26 0x79c1018bbb19e5)) (q (w 0x90c00e8cdf00e2 0x12e46888cec825f 0x1c4c3c7859f04d6 0x12a20aec2ab0dea) (w 0x1e2445585090902 0x4bc0be815d0bc6 0x1e3c2cf81090f0a 0x344437a84b90f16))))) (q (q (q (q (w 0x1c4c36a826b000a 0x295a084c2ab074e 0x1a1c4fe878910b2 0x14688810905aa) (w 0x167c1d3826b0972 0x1bd4389801d0f1e 0x1e22002c2ab0daa 0xea4238410994e6)) (q (w 0x5761eb88ce825f 0x12aa0d8c29519a5 0xdc465b41e78902 0x14b42758ae684d7) (w 0xe844fb42ab8a56 0x1ac2155c2ab05a3 0x272169c22f0452 0x12cc34e43a780ca))) (q (q (w 0xaa44b68ce08a6b 0x25b423745fb94fe 0x2a3a30fc471073e 0x20fc15446af80ee) (w 0xe944184745888e 0x233e0a486868f03 0x203640688cb0f7d 0x232e3e584ff0eed)) (q (w 0x23d62cd859d0f2d 0xff43bc83971145 0x16643cd48a388ca 0x1f6c21d879c9353) (w 0x27f60dd8c0c93ef 0x14da0e0c1c115a1 0x16742db45378aa6 0x16744d44a158876)))) (q (q (q (w 0x2a3e16d86849353 0x1b82568c3450fd5 0x1e7a573c1db03a6 0x1cba596c7d90b46) (w 0xff43284bbb8876 0x1dd2451c8a308ca 0x206a61ac4ff09ea 0x206a072c69701ca)) (q (w 0x39422187db0172 0x12ec38140e59146 0xe54326481b8dfe 0x2cb2451cc2b0c7e) (w 0x14143b849a99352 0x28bc28187ae965b 0xcdc246874f0ede 0x178c3d34c2b8916))) (q (q (w 0x15dc2b986fe98eb 0x176c4f18b2c9923 0x6ec10a81fc93c7 0x249459b865a965b) (w 0x24944ac865e966f 0x198c27f866e92b3 0x339e25d859499bf 0x31b60bd801118d9)) (q (w 0x27b249ec5051279 0x1ff2675c229045e 0x169c3d24ced84f6 0x2f6e3db8bda99e7) (w 0x1dca50fc20b143d 0x291267cc7690b4e 0x8243574d058872 0x344653587a48d5f)))))) (q (q (q (q (q (w 0x344e28384fb0ee9 0x345e329843b0c85 0x346634982db0fa9 0x1d5268dc35507e9) (w 0x1a1268ec74914d6 0x1a5a68fc769020e 0x129a690c67d0ad6 0xe9a691c3290646)) (q (w 0x44c66143a78452 0x34961fe84549987 0x1ff618487fd1a31 0x2b6e005801515b5) (w 0x349e34b82db0fb5 0x33b2493c9270f99 0x2d0434e4ced8bda 0x34a62d587909683))) (q (q (w 0x1ab2695ca3b0f55 0xbec2ed4d2d81ae 0x5340aa86309a5f 0x1f542cd87c89a63) (w 0x1e7c2d387ce9a67 0xf7c07e48f591ea 0x234c37b4d3587ae 0x2b462bb8ad091a7)) (q (w 0x1dd269bc2490589 0x4b269cc77309ba 0xb943584d3b8fc6 0x34fe13385929a7b) (w 0x3506379827b0ef1 0x350e5a5827b0c11 0x1bd2435c86b0f1d 0x324664887850aea)))) (q (q (q (w 0x186a6a2c43d15c5 0x351e008800b002a 0x184a4f7c10d13dd 0x3526008800b002a) (w 0x30326a5c14d0d09 0x1e5a6a6c52903b6 0x2b426a7c7cf0876 0x1cba568c50708f2)) (q (w 0x226c2ed4d518b4e 0x35562ae85909aa7 0x31b26abc1db0a51 0x15c43084d598396) (w 0x2d2c0058011002a 0x15c42b686fe9ab7 0x357464287049abb 0x357e65e878a990b))) (q (q (w 0x35864f680150789 0x2e0a6b1c8150bb5 0x15ac3044d65844e 0x359e14582911712) (w 0x35a63ce856b0ded 0x15226b5c9ed0789 0x2e043ce4d6d84ce 0x1c943e687db0d2e)) (q (w 0x17bc2f287d49adf 0x1bac2d487009ae3 0x1c242b587da9ae7 0x35de274895c9aeb) (w 0x18fa6bcc39512b9 0x26fa6bdc775041a 0x176a6bec01b18f6 0x35a42ed4d7f9012))))) (q (q (q (q (w 0x1bac2b587249b03 0x36162ce86429b07 0x194a6c3c59d0f29 0xb846594d859b0a) (w 0x19c40a987389b13 0x199c2d5865c9b17 0x1c0c2b587d29b1b 0x196c2ba866c9b1f)) (q (w 0x545c18d6a9b23 0x2f9600a8be49ad7 0x1de26a4c7b51a91 0x2e126c9c663080e) (w 0x1e4c5f24b858b4e 0x19940a8864097cb 0x2b6e3238ada9b2b 0x322c32a81510c61))) (q (q (w 0x31a40a38d469917 0x8941188d489b2f 0x366e6178ae29b33 0x31aa6cec22b0329) (w 0x1dc3214d9f92ba 0x34e43bd4da18ed2 0x36960a386849b47 0x10ec33b4da78cc6)) (q (w 0x36a668b81510cce 0x36ae33881470d25 0x365c63481470d19 0x2eee5dd873e9b2f) (w 0x4ac09883df018d 0x2ef65de89ec9b5b 0x36be17582e917c9 0x36c63e485a90e41)))) (q (q (q (w 0x25726d9c39b12b9 0x2b8a6dac39b041a 0xbac41d4db78876 0x89c6ab83129077) (w 0xde42254db98bba 0x1c742b387249b77 0x36fe33c86849b7b 0x37062b285670f85)) (q (w 0x1f5a30cc2eb0c31 0x6cc3e74dc38ada 0x370c3e24dc58e4e 0x2c5ef4dc19b82) (w 0x30325efc01102f6 0x5bc1168dc3897e 0xbc1f689549b8f 0x13ec5a08518805f))) (q (q (w 0x255625989808a33 0x1e625a0c68d1a8d 0x2cac3c34d478bee 0x19741ff87129657) (w 0x13341bd81dc9b93 0x8ec66a41dd89da 0xbac1958316899b 0x89c6ab83168657)) (q (w 0x355e027811899ab 0x26404e83650081 0x373666e88509b97 0x22ba449c3b31125) (w 0x43409d4dcf85d6 0x194403b87789ba3 0x320e641864e9ba7 0x1f7a049c01f0125))))))) (q (q (q (q (q (q (w 0x36463347df83c2 0x30ae2798c2a98cf 0x36626b3c2951acd 0x741574d998456) (w 0x282e00e8a0a855f 0x28b225ec3370979 0x142c5a74a2d8b5a 0x117e22f8cb4969f)) (q (w 0x2752552c45d1549 0x2bc2ff49d58b4e 0x18d60ba86348bff 0x317a5aec32d16b9) (w 0xa446304c5f82e2 0x1fa617d87e898c3 0x23fa5e0c5a91781 0xa2446448ff8b3e))) (q (q (w 0x25ce19b89729193 0x32921dcc3cf0771 0x246504ca5803a 0x327e2d48c9e9943) (w 0x287a65ac5cf1a19 0xc0449e4a1f8a0e 0x1abe28386ae927b 0x125a676c30119d9)) (q (w 0x141c0f244978ae6 0x375617d83069a1b 0x90249ac2f91269 0x5dc155424182b6) (w 0x15f62df857c8557 0x1462072c45701c9 0x166452b44578bc2 0x295e2ec8d7c8a33)))) (q (q (q (w 0x28525aec33716b9 0x11745c24a158bca 0x2f0600e8bc0970b 0x287a1b0c36112e5) (w 0x172428945f18be2 0x17262f689348a27 0xaaa0aec28902b9 0x174c2be42ab8452)) (q (w 0x24d62848b088afb 0x14ba1d8c3350761 0x13224b9c37f06f2 0x23418b4a1f9342) (w 0xac5cc408d9b5a 0x7446364b09955a 0x1c4403b89f083a3 0x228c23149f18c72))) (q (q (w 0x35f626e87a49733 0x18e26ebc20d16f9 0x16ac3214dd98b4a 0x1dc22f4ddb8c72) (w 0x377e19385469bbb 0x10b26f0cccd0d6d 0xeb46f1c473149e 0x33743904de59286)) (q (w 0x1c4e56287129bcf 0x1a62562c2d5165d 0x110433f4b2f820e 0x13c0434de98e2a) (w 0xb8416f86089bd7 0xb8416f8bda9bdb 0x37c64e884729bdf 0x1076237841d15a5))))) (q (q (q (q (w 0x37ae09f8deb0275 0x277a6f9c39908bd 0x35fa4a8c47312a2 0x41c3ca4d7f803a) (w 0x39c4644df58d1e 0x2b7e56f803e81cf 0x2436239890d0205 0x1e9a433c2eb10cd)) (q (w 0x8ec2a647dd8fba 0xbac10983129bef 0xdcc4b580ba9bf3 0x1e9205dc39f111e) (w 0x1b6c19f4d779aee 0x1f346eb86508db7 0x28fa373c6e70fa6 0x2e043c84dfb8b76))) (q (q (w 0x1dc26fec68b0f4a 0x86418c4dff89fe 0x34a669487169c03 0x3432701c1071709) (w 0x2da46444e0580ee 0x38266088bd29c0f 0x73e0fe81cf1b95 0x1832705c1510c75)) (q (w 0x554472460d8106 0x54c32e4e0d980e 0xb3c56e4e0f8e16 0x384e22a87149c23) (w 0x1cda70acccd0c25 0x43c30d4d519aa2 0x386608b8e17822a 0x1a7270dc5a90e6d)))) (q (q (q (w 0x387610585db0afe 0x1ad2705ce0b0cbd 0x1c2a70fc8510b56 0x243c07d4e1b9c36) (w 0x326c2a6490f81fe 0x45408b861c9937 0x388e10b8be49c43 0x389639a84fd0e6d)) (q (w 0x1caa1afc35f06a9 0x37fc3df4c1d983a 0x13f428187729bff 0x54c3174dff9bfe) (w 0x53470b4e2782aa 0x186a714cc15022e 0x52c31d4e2b829a 0xd3a716cd310d02))) (q (q (w 0x25ac50683f7077a 0x1dc21a7c00d1206 0x2c22506c79508ba 0x11743ba4b098012) (w 0x11743214e2f8f32 0x253422e8bce9c63 0x29ca5e7c585129b 0x52430d4e338a86)) (q (w 0x10245048a3e9c6b 0x21940084e378822 0x156c51145fd8bfa 0x38e6239890290cb) (w 0xfba71dc4111945 0xeb271ec3270646 0x123c2934e3f86c2 0x13c42954e41891a)))))) (q (q (q (q (q (w 0x1c4422e87149c87 0x1e7c22e877a9c8b 0x1a144d687109c8f 0x11c44814e498ed2) (w 0x38c6718863e9c97 0x2612724cd391c91 0x1a22726c0b5009e 0xcfa727c68508ba)) (q (w 0x104420787b90ec2 0x394e2088e3c9ca3 0x1b9e3bc86e70fb5 0x1bac72ac077102d) (w 0x1bcc38086370d92 0x4c00b89849caf 0x40674e59801a 0x33e0a4862e8003))) (q (q (w 0x2f3a54fc0df153d 0x2f3e1fd85d10b86 0x396e08680631521 0xd4409f80290959) (w 0x51446f4e5d81be 0x398613f8e5f8bb2 0x1374731c45d0f2d 0x2f3a69cce2f1a72)) (q (w 0x104c4c6890504fe 0x1d025e7c98b1206 0x17442ec85c31a3a 0x174413f89989a3b) (w 0x2406e8dea9333 0x149c25889989ccb 0x262c209898d07f6 0x262472c896b06fe)))) (q (q (q (w 0x2e42733c0611206 0x17662e885d90962 0xfb44cc84b3141a 0x13c09f89998196) (w 0x38bc030827f07f6 0x2e444cc813a9723 0x38bc030827f07f6 0x56c13686a29333)) (q (w 0xb742dc415b8ba2 0x61c0ad848702ce 0x122413f85cb0b86 0xc000415b8aae) (w 0x21ec307860502b6 0x122413f84b7096a 0x261473281e10aaa 0x12c42598a0d1cba))) (q (q (w 0xddc71889991336 0x240c4c48e5912d6 0x38bc68e80611c9e 0xe1fd827f12ea) (w 0x56e3cb86790e29 0x11743b986790e21 0xed40828a6702b6 0x2a7c4c280dd0276)) (q (w 0x16b47338003127e 0x104c4c68439179e 0x393c1c08e47120a 0x262472c896b0892) (w 0x32c4725898b1206 0x112472f8e4e82b7 0x391c0ad895b12d6 0x241413f89891cb2))))) (q (q (q (q (w 0x262c4818413131a 0x398c3b9415b9c96 0x56e0ad8e3882cf 0x38ba0c3c0d90769) (w 0x56c42c426d8bee 0x5140a7863082b7 0x117606e862685bb 0x11ca067c0cf0ca9)) (q (w 0x2164481815b081e 0xccc06f834e82b7 0x53c00c434f866e 0x18b44108314890f) (w 0x164c277854c8913 0x233225bc55b077a 0x15560bc81730532 0x155e33e86790dd5))) (q (q (w 0x1c9a302c4bb15d1 0x19fc38f87211892 0x18b60cd8ba08c4f 0x18c664084bb1926) (w 0x240c239841110b1 0x37dc4de415b82b6 0x3914100817d094a 0x20c08b80550b5e)) (q (w 0x262c2e88bf30c06 0x32c1f78a1d07ba 0xf444b280dd130a 0x21644b88e59067e) (w 0xde44c4890308d6 0x395468f46a382b6 0xc62410ce4f0cf2 0x80c4bac995053e)))) (q (q (q (w 0x247c4ad8dc71042 0x262c13f8e4702ce 0xea47188143120a 0x393c4c6815b1206) (w 0x247e2e58c409043 0x4457285251329 0x247c4ad89a51b8e 0x39144ee8481129a)) (q (w 0x393c72384391042 0x24141a58a1d168e 0xf444b280dd130a 0x21644b88e59067e) (w 0xde44c4890308d6 0x20863518a6702b6 0x41408b86791c89 0x59c41083ad1306))) (q (q (w 0x26145a38e4f1c8e 0xcfc1e8896501ba 0x11ac42c89711cb2 0x56c1bc89891206) (w 0x2eba351c6a314ce 0x32c48b8a0d176e 0x9fc0ad8859104a 0x2f4c36c48219316)) (q (w 0x26344108a670106 0xd3c22e8ac7130a 0x21643518ad906b2 0x240c2358e591312) (w 0xd3e482815b06f2 0xb6c50e850904d9 0xcfc7238e4f07a2 0x39644c48859168e))))))))) (q (q (q (q (q (q (q (q (w 0xde4481846b0872 0x9b6030895b02b6 0x38c456387ef1319 0xe8c1d283591c5e) (w 0x1844ad827b04da 0x26240b38859069e 0xde4481898b1cb2 0x1452136c90502b6)) (q (w 0x28c42588e2f1a72 0xf441ee8a410b1e 0x17542e1833f1c8e 0x11ac72c89890722) (w 0x9b40ad83791206 0x34e42d9434f90b2 0xd8c2c785511c8e 0x11ac136834f0746))) (q (q (w 0x240c2e585c30872 0x2584481426d82b6 0xd3e72c898910b2 0x261228ace611315) (w 0x14547278a9f199a 0x1fbc718885908ba 0xdcc204898b04fe 0x56c48187ef1c62)) (q (w 0x9fc72c898910b2 0x42fa45159316 0x28c0828915036e 0x21645d389850276) (w 0x1acc16a898b04fe 0x1762000c74910f6 0x21644c580cb07da 0x12d472e800114b2)))) (q (q (q (w 0x110422284850962 0x18408d80031336 0x28344b583771c8a 0xe440b383fb11d2) (w 0x38c4717898b04fe 0x9b4237840906e6 0x56c72c898910b2 0x2a7472e40019206)) (q (w 0x396c548810b130a 0xdf450680011c9e 0x11bc204896b11d2 0x14544ad806113ba) (w 0x56c1c8890301c6 0x241472c898910b2 0x59c136834f1c5e 0x2634209846e8003))) (q (q (w 0x391c42c89030002 0x11bc481400184da 0x17442e1827f1862 0x2c2472640039316) (w 0x3641a588330276 0x2534001898d0826 0x241442c89030002 0xef4520400184da)) (q (w 0x11ba001c411150a 0x240c00080618822 0x1532000c26d10b2 0x184a051c3d107ba) (w 0x2dda0adc115022e 0xd641f7416781be 0xc5c15088f8836f 0x1d6c19f426d8632))))) (q (q (q (q (w 0x5c12e434f8f6a 0x20aa222c329064e 0x45c4c1448584f2 0x14561e88a1c896b) (w 0x3f408082610191 0x1f6c61d87248193 0x3745e245c38b92 0x35222e5cc4f0232)) (q (w 0x213c1d182cf0bee 0x5a40b6816b0c4a 0x174606f885d10a2 0x4fc2eac02b10b9) (w 0x42c2e8882507ee 0xde421c85cb088e 0x22d441487268ba3 0x7841ed8305061a))) (q (q (w 0x202c0868055001e 0x17642e18e568bb3 0x9ac31c45c38752 0x82431f864b0c86) (w 0x410181fd014a 0x33e16e80ce84d7 0x10e41d4826b0b86 0x13c02a810d020a)) (q (w 0xc32135cb371016 0x170e65485ad1016 0x2941058d8f1bcd 0x202c10181fd11a2) (w 0xc1a2ecc0011952 0x51433f4307916a 0x15ac38045f58cba 0x170c18385f48d47)))) (q (q (q (w 0x2cdc1358ca90bb2 0x15402788331016 0x17742cb85d1021a 0xc52135c4730b5a) (w 0x5a40b686a7053e 0x170e09f883301be 0x4d441285d507ed 0x111c08581270b86)) (q (w 0x9a22e1c3790b96 0x1cfc14e82ef099a 0x884008870b0d02 0x41460183db128e) (w 0x13c02a810d001e 0x13362f08cdc853b 0x439f873d1136 0x176c2b58d6e8ba3))) (q (q (w 0x374c40b45d58002 0x451d45d98f9a 0x1c0472a86368d67 0x39543bd47ef8de6) (w 0x1acc2f087cf0ca6 0x176665385d90fde 0x17623f7c0010bb5 0x2e1438f45d98752)) (q (w 0x25d2410c7150e22 0x17642e882031b8e 0x7414e80a5194e 0x2564376429d8002) (w 0x20a62b584cc8ba3 0x1cdc39f8cf50e71 0x21661ed821f0d02 0x1f343ed86790d2d)))))) (q (q (q (q (q (w 0x1c0433c867c90f7 0x17843ea46798e12 0x2e143cf48e98bd2 0x1752481c7cf0ef6) (w 0x29443d867911d2 0xa741d6885911a2 0xf7c50e8821003a 0x2804419833d07a2)) (q (w 0x154027887d189e 0x9ac2e1800f021a 0x16b42ee85970872 0x42398379020a) (w 0x163c29d83ee80ab 0x12da135c36306b2 0x163c00783ef093e 0x172c1e8800310ca))) (q (q (w 0x9ac5a3833f1402 0x11cc1bc80551946 0x59405140558b5a 0x37406f829d973a) (w 0xf7e02a813b189e 0x9ac30589550c39 0x217441f89c31a92 0x5b40b58625109e)) (q (w 0x37c241816902be 0x11cc09d839101ba 0x17741ef84470892 0x2cbc3cf43df80aa) (w 0x1cdc701872a896f 0x170e385872f0d02 0x172e61a84f90f91 0x1c92182c8b50609)))) (q (q (q (w 0xc1618286eb0b92 0x1aca2eacd470f2d 0x18dc3298651114a 0x52432a482198f6) (w 0x31ec104830505ba 0xc161818821166e 0x1c422eccc7b0bb1 0x303410185d9071a)) (q (w 0x3a4051849f19aa 0x329c1a083050b86 0x15040018a1d07de 0xeb406c807107a2) (w 0x4f462786030722 0x21f423989010276 0x16b42ee85970872 0x1541ef8983001e))) (q (q (w 0x6cc68643058002 0x1ec438d82030bb3 0x208641f82890ede 0x31ec37388e91ac5) (w 0x9ac00089bf194e 0xd641f78543094e 0x31ec41083ad06c6 0x11cc3018071137e)) (q (w 0xc142238bd30892 0x165c02a83df1306 0x15600085ad0bba 0x9ae015802707ed) (w 0x1cfa182c4b71205 0x1a0439787370d8a 0x2cdc18443df8e72 0x17842f187d28d8b))))) (q (q (q (q (w 0x39242f187748dcf 0x21666ff8d629043 0x1dc243dc56b14d5 0x19ba482c7790ace) (w 0x1e9439b87cd1c22 0x15d439a4915803a 0x453649178dda 0x1e943f68736923f)) (q (w 0x25561358354929b 0xc224a6c91f1299 0x1cac0aa82cf1a82 0x213400e876b0c7e) (w 0x21ec30e495980aa 0x43459486250d6a 0x4fc09d83c104d6 0x10c24adc0d90696))) (q (q (w 0xe3a4b2c0010b2e 0x1f940008597103e 0x35a41b889650766 0x256c48a84ff0bb6) (w 0x165c21c89590fcb 0x154426801d089e 0x1b2c48c481f8002 0x8cc6088e09027e)) (q (w 0x238414c46cb82ea 0x164c1bf852b0d96 0xf041e8853b0896 0x29c426384c5164e) (w 0x15422785ad103e 0x1b2e2ee8e4113a6 0x198c6c9815108c9 0x207e000876b0c7e)))) (q (q (q (w 0x3a405184890a99 0xfcc593849f01ba 0x1f32244c5ad07de 0x238600087011476) (w 0x207c470891f1b01 0x207e0008ca7003a 0x207c5b3895b18dd 0x10e417884890766)) (q (w 0x7402a844f0b2e 0x23862ba8a6a8913 0x2f946478bfb0bca 0xa345dc8c6f1912) (w 0x29c4593853b0b26 0x8b411089bf0912 0x1b2c6e784f10a56 0x7402a844f0b5a))) (q (q (w 0x42ee8e4113a6 0x329c1da89be8913 0x15ac56e85db18ce 0x1cac3bc86f3059e) (w 0x400e85970ed6 0x742d685970fca 0x1b2e00082f1199a 0x1f966e782311c85)) (q (w 0x6cc48accb50bb5 0x743b9872b0de6 0x259248cc0011bfe 0x246431286b506e2) (w 0x14ac5a78203137e 0x112c155837f038a 0x2c9c1d983c107a2 0x1f9442686cb14e2))))))) (q (q (q (q (q (q (w 0x39044e98489199a 0x16b42ee85970872 0x40b38055089e 0xfcc06e829c8913) (w 0x112c1d883d1199a 0x113c0b3848906f2 0x2adc552429d80aa 0x122600083710b2e)) (q (w 0x1f3c3d684390172 0x213a295c79f0ef6 0x14ac666816708ba 0xa7602a844f053a) (w 0x742cb8d2b0df1 0x28c42e452b8002 0x441dd89ed06f2 0x1f9400a800b1706))) (q (q (w 0x26542788c0d0352 0x8c45b48ae10512 0xb3c4c943bb8bba 0x1f9642686cb8e56) (w 0x18fa4accba30c89 0x256e3b5872b02aa 0x25963988c970f4d 0x25c632181550e5d)) (q (w 0x12224bac1550c95 0x744154985872a 0x1e7c4c287d49057 0x26163d687cf0ef6) (w 0x228c4df8d7b12b9 0x1ab40868ccd0c06 0x43b587730eea 0x262e6eb89be9313)))) (q (q (q (w 0x43466686030c8a 0x43d387a50d6e 0xe5470a88a2931b 0x26342f284671333) (w 0x16b422e81671312 0xba4684499b8002 0x113c21c899a941b 0x11740b389889337)) (q (w 0x19c252cc5ad1483 0x4ec32680d902a2 0x299e309810d199a 0x3334301898b0c85) (w 0x59c24486b5021a 0x544337498b8002 0x333409d864b01b2 0x299c4c58625021a))) (q (q (w 0x11740b3898d1332 0x10e44cd8a590b5a 0x10e414e8985089e 0x59c428429d80aa) (w 0xe5c2444167999a 0x16b422e81668913 0x113c21c84890c72 0x1c5c38f87110e2a)) (q (w 0x1562d6829d00aa 0x198c0b3c2851055 0x104420985e70ef2 0xa163b5877b0e56) (w 0x13fc1c588071709 0x1f6a14ec00106e2 0x170c61d87090b92 0x39040ae8b470406))))) (q (q (q (q (w 0x10e42358411081e 0x122602a85ad0bba 0x1cc41bc8cd102b9 0x1774244844b0f5a) (w 0x2e12244c05507ae 0x37c30d4807820a 0x41c09d860301ba 0x229c5c28985820a)) (q (w 0x363c5b5498b9876 0x27404089bf0416 0xe0461d82031316 0x172c21c845307be) (w 0x28624c5c001114a 0x2d1c1a7873309ba 0x10e4452898b0892 0x104423583d70b2e))) (q (q (w 0x22d4541498b881e 0x1f6c33b8b471152 0x262c3de87d50e7e 0x103c2098411003a) (w 0x137447f86889153 0x1e7c3cc8b47114a 0x104421c88a90f26 0x22940b348a9881e)) (q (w 0x1f3c39b87cd0cde 0x16b420884131152 0x25943d6416780aa 0xa1421c81671153) (w 0x1a120b3c48900aa 0x103c5a38663028a 0x1dac3b7872b0826 0x35a47018d20850b)))) (q (q (q (w 0x165c45284898bb6 0x262e00084ff003a 0x262c3ed8d75172d 0x400e859709fe) (w 0x26660a286909317 0x2d1c2e1898b0cde 0x1044209840f1c82 0x16b42ee843908d6)) (q (w 0x213429545c380aa 0x1e8c4f486f88a57 0xde427f852b14e2 0x112c3d087a5109a) (w 0x741eb85970b86 0x402a8167050a 0x1c410588168a57 0x261409e8693137e))) (q (q (w 0x2e140008105020e 0x199c0a286888b87 0x17dc1a745c38b86 0x10e416785c30892) (w 0x170e207841307ae 0x19dc5a381450d31 0x103c20985c30f7a 0xf7c3998b468b87)) (q (w 0x19bc5a38998930b 0x103c4c285c30f62 0x10e429588a90826 0x1540b382850b5a) (w 0x1de441486f282cf 0x14ae0008ca70ef6 0x12222e1c0011491 0x1a5a244c001003a)))))) (q (q (q (q (q (w 0x12242f0879d1c06 0x1e7c25b8b848913 0x28ea454c4891053 0x1f3c3e687010bc2) (w 0x26fc653852b1152 0x39040ae8b470442 0x10e42358411081e 0x1542d685dd0b2e)) (q (w 0x10ba454c001003a 0x262e5b78b670b1a 0x274c0ae822d1912 0x1e846e7833306f2) (w 0x1774454844f0896 0x59e0b3805507ae 0x3602410c8210ef5 0x22a600086e7003a))) (q (q (w 0x41c3498d2100b1 0x42cb88a9170a 0x28ec38048299052 0x20a43e787cd0dce) (w 0x742cb88210b96 0x28ec37e48218002 0x1dbc3de85e309f2 0x11245a3834f1ca2)) (q (w 0x10e4208840f1042 0x400e83d70b2e 0x16600080589043 0x4ec06e80df1319) (w 0x1dac3d28b85020a 0x208422787ad0f22 0x1542d6843902ce 0x44d78d0482cf)))) (q (q (q (w 0x55461e864a9043 0x26fc40b87370c4a 0x1c4086810b1c1a 0x406c813f0276) (w 0x36440a989169053 0x26665d5872e931b 0x266e39b81530cdd 0x29c46ff898d0bb5)) (q (w 0x165c4108829085e 0x26bc199844f003a 0x118422583790676 0x2912410c00107ae) (w 0x80c4104a198002 0xde42d685dd02ba 0x1541eb84610896 0x1b2c3bd482182ce))) (q (q (w 0x42324a45935e 0x1cbc16785d49493 0x1ce461e88a694b3 0x42c3548a671c1a) (w 0x20a409f813b00e2 0x28ac6c54a6781b2 0x299e000837114ce 0x30f406c88f70c49)) (q (w 0x54c325866f199a 0x2964533873702aa 0x1f5250cc3fb1432 0x291450c8a679456) (w 0x16b42cb84391042 0x154230844f07f6 0x20860008167135e 0x440d98e050031))))) (q (q (q (q (w 0x31bc635800b002a 0x80c11089bf1316 0x274c0ae8dcf034a 0x742d685dd0776) (w 0x112c1bc833b0666 0x4230844f07ae 0x46b884648777 0x262461e88a2935f)) (q (w 0x36409d810b12ba 0x1dd43b98461085e 0x28346ce8c6e9313 0x198c0a8863f16d2) (w 0x49c18b4a198832 0x262406c82030276 0x1dec4d78a19085e 0x11841eb83fb0872))) (q (q (w 0x36645b08d489313 0x352250ccb6916ce 0x28642178a0d1b3a 0x11841ca88a316d2) (w 0x1a8e35187cc9433 0x35c44c48a1908c5 0xfec2d684390776 0x11842258333089e)) (q (w 0x208402a83d702ce 0xa945c241678002 0x172437542a586e2 0x1f8c2ee815d0406) (w 0x104c2fa84110e4a 0x16b438d840f168e 0x10e42078b470c4e 0x2e721ddc5ad0e36)))) (q (q (q (w 0x42c428482181be 0x18e409d89ef187a 0x1c2c707815501b2 0xeec227871708ca) (w 0x179c02a83fb0872 0x16b40b387270e16 0x31ec51d43bb8002 0x104439285e10dd6)) (q (w 0x42d687270b2e 0x26244c5844e9313 0x89c1108bff137e 0x274c0ae8367034a) (w 0x1c6c3f183d70bba 0x2b924c4c0010b5a 0x289c10f822b1442 0xa741cc863904da))) (q (q (w 0x1bac13f88270e3a 0x103c5a387250cba 0x177421c84110826 0x1c841b8871b07f6) (w 0xe5414e498b8e4e 0x2624390898b0e2e 0x1c7c27f87150872 0x59c38883bb0b5a)) (q (w 0x2e4a02ac5ad00aa 0x15ac6e6416784fe 0x394427f85e110c6 0x1d943ab8e3d0896) (w 0x4c00b832f0e86 0x16b402a800d0662 0x287202ac0010b2e 0x21245a3429d9126)))))))) (q (q (q (q (q (q (q (w 0x29cc28a84528777 0x145643e80551202 0x224e000801d140d 0x1332001c003189d) (w 0x1ef465187b90ace 0x145453983bb0f5e 0x31344df8809194e 0x133600082a300aa)) (q (w 0x1ab24c4c0550bbd 0x26ac666809d04d6 0x16ec22583790702 0x117422780551896) (w 0xcd4225498b8406 0x262c48c49ab8666 0x31344df85df0a12 0x2134151880900aa))) (q (q (w 0x2466000872b099a 0x192c31b88e10c91 0x253600e894d0412 0x2f0426c8a790861) (w 0x136600083710366 0x26fa50cc26b010d 0x253600082a3129a 0x6ac13580d905ed)) (q (w 0x80c297894d013a 0xbde2848c4d1876 0x33345d38b770d69 0x1e5c0d986af0c86) (w 0xde41bf838105ee 0x16ec50e844b0766 0x10e44c48c4b0a12 0x11744d5844f1012)))) (q (q (q (w 0x26fc48c84cd109a 0x41518055189a 0x1abe4ba87a485ef 0x33343378c3d0c49) (w 0x1e944a6c6af02a6 0x113c404843909b2 0x329c48c84cd08ba 0xa8c02a8c4d137e)) (q (w 0x246600082f7059e 0x400e82031229 0x2742848954922b 0xde41c089150bbe) (w 0xfdc1e886f70896 0x25c40d980d90696 0x24643c887971332 0x21344d5880905ee))) (q (q (w 0x31344df8ca7099a 0xbde00082a300aa 0x28c248ac001182d 0x744d849198aba) (w 0x177c284873492ab 0x1cc437689550aea 0x26fc65382f70e5e 0x13341518055189a)) (q (w 0x53c32242f78002 0x28624aace270cd2 0x36409d813f021a 0x286644d8a6a92eb) (w 0x26fc40482f1103d 0x245240fc0010546 0x322400c85e502a2 0x31bc005801118d2))))) (q (q (q (q (w 0x25d440f8a0d18fa 0x207e6268dcf08ba 0x14bc09388350355 0xe0440f8231062e) (w 0xecc225833b06f2 0x13c43148a1d0b76 0x10e417b8dcf14e6 0x13344d5844f00aa)) (q (w 0x2e4646865285ef 0x1f3a40fc0010ef6 0x1e7c5398a1d155e 0x15421c82f70ef6) (w 0x13344d582a31012 0x13fc39b42f78002 0x13fc3b444cd8e56 0x466e49758f2e))) (q (q (w 0x28ee1518d7e944f 0x37ea4c7c379131d 0x2a146dd4a4588ee 0x2b0431b4a7994e2) (w 0x8c44ca4a8396e2 0x2a0c2ba8649191e 0x322254ecc7d1b9e 0x2abe63e8dcf141a)) (q (w 0x2be00480af1a35 0x6aa55bc1b3125d 0xde4118852f15d6 0x1bda56ec38106fe) (w 0x2dae2ed8b2f8aea 0x26ee2ba80011375 0x152c2c980af09dd 0x1ce2057c3d107ba)))) (q (q (q (w 0x230436d405980b2 0x276e00089da8db7 0x2c3e64c8b0f0b6d 0x2dde61a85cb0ee5) (w 0x45bb86e71475 0x363c2fb86a29477 0x29061518a409723 0x1a8c152c4dd0549)) (q (w 0x28ec42f8b911b1e 0x2ddc15188090872 0x20245bb88a905ee 0x3142454c2f70546) (w 0x24f251dc1790916 0x2a542c74b91841a 0x2a5622384491946 0x2e5e17b8b771125))) (q (q (w 0x29d65118a750551 0x1a4a5d5cdbf0ee5 0x2b5a5d7c7c91c06 0x2ebc1058ca504ea) (w 0x1a4a56bc2cf1756 0x2b5c08386910bee 0x10e443e8985059e 0xd3429e8af4930b)) (q (w 0x2a545a386db0982 0x261456bc4470892 0xa8c02a8bf3137e 0x44548ca305ee) (w 0xa8c40486ca930b 0x1ce42fb87368d97 0x1ce4152873695eb 0x1892152c2cf0e56)))))) (q (q (q (q (q (w 0x25345714bab999a 0x25365c287c90f4a 0x30ec12a81990ab1 0x7452483cd1056) (w 0x6662dc85b709ca 0x1ecc0cc88351b15 0x14c42fb87a70d7e 0x26fc472813c8333)) (q (w 0x956000820b0422 0x1fb40a988290cdd 0x6643e487a504aa 0xa8c404894d020a) (w 0xa943658af508ba 0xa8c404857b0b9e 0xbdc21c8985089e 0x1bca0cccb971152))) (q (q (w 0x1c0212ac7710aea 0x29d21e6c7bf0aea 0x21f450f45599342 0xbdc15188090872) (w 0x15644548ca30332 0x328c17b88090872 0x156615181991152 0x156435fc2cf122d)) (q (w 0x26822acc199172e 0xa8c40484c90872 0x112c19d88a905ee 0x15644d58a1d07a2) (w 0x6645cb86bf0332 0x132665184c88333 0x15662f185e70e71 0x163a0ccc2f70332)))) (q (q (q (w 0x1afe1ee85bb093a 0xd3462e853d15e5 0xcfc36d8a950982 0x328c5f986bf08a6) (w 0x21f40578c4e8d97 0xdc41e640af80aa 0x10e42ed843104aa 0x177c2798829803a)) (q (w 0x20ea415c0010766 0x20ac1f7483b821a 0x1b2c0578b4706b2 0xa8c404890108e6) (w 0x15445485df1946 0x3a424e85488d97 0x2e14312482b8b1e 0x4140868a03122f))) (q (q (w 0xb2c18a82951b5a 0xe0441585510b6e 0x10e435f8a410896 0x177c22e82a31012) (w 0x1afe2278a0d00aa 0x287400083b31051 0x13cc36589ab0d7e 0xa8c40480550bbe)) (q (w 0x1afe454819905ee 0x1b2e2c7849f0a8d 0x163c43e83630551 0x1c0a414cca31446) (w 0x652415c7c10aea 0x18da4a6c29312fe 0x328c56b497f8aea 0x10e45d7898597e6))))) (q (q (q (q (w 0x1e9c3ba88a900aa 0xbdc35f85e50bc6 0x2be15180ae9343 0x37c18b883b0c25) (w 0x35241e080c705d6 0x2094149829507de 0x2d1c2398c5d06b2 0x20a41ee855d015e)) (q (w 0x17942f187a71342 0xbdc0cc8ca30d7e 0x1b2c1f740af9152 0x29620ccc3d107ba) (w 0x1afe05782f70872 0x26140cc887d0a39 0x22a4057879300aa 0x14745b587948a3b))) (q (q (w 0x13e41518809003a 0x2bc3cc85e30ed2 0x36b228ec00105ee 0x2f940ea8295021a) (w 0x283418b83150d6a 0x12546d7845d1406 0x147422788a90d7e 0x219c28746cb815e)) (q (w 0x113c2ef894d17ca 0xbdc264855d015e 0x22a435f89ab0d96 0xc12057c51d00aa) (w 0x29ac3e7451d8872 0x143456146bf9aea 0x1f82365c59515e6 0x1eb43e783710002)))) (q (q (q (w 0x21f414e86988fc3 0x1c2214ec79f0872 0x7400087c713d2 0x1f6c2f486be9053) (w 0x7402a851d130a 0x1dec17b87d50f3e 0x202421c87e1015e 0xbdc3ea879f0546)) (q (w 0xa7228ec0af0ef6 0x23a43ed429d8002 0x26fc0388b908fc3 0x213c086860317a6) (w 0x1f1c3ea80df0e12 0x111c1b98653104a 0x11cc1ac83ef0782 0xa7400087bd168e))) (q (q (w 0x147405782f70546 0x1eb46b88828853b 0xa8c404851d053a 0x1dec17b87d509f2) (w 0x276c3d840af815e 0xbde53587b0853b 0x147615188090a55 0x224c6908b810d45)) (q (w 0x2fcc4df8a730dce 0x1e5a295c0010546 0x329c28e852b0912 0x26fc20888090872) (w 0xa8c02a80af17e6 0x2c6451d44898002 0x203228ec1791182 0x224a295c4f312ce))))))) (q (q (q (q (q (w 0x1da43bc89050bc2 0x14ac00e8d629053 0x380c3e6483b8002 0x20a441d85e10d2e) (w 0x17844f348298a56 0x14ac414879d0f2a 0x2cd44b5848906fe 0x11ac208840f0a3a)) (q (w 0x202400e80550872 0x122600080af0546 0x29ca28ec2cf09b1 0x21346bf452b80aa) (w 0x20a600082a316ee 0x363c44d8c950d45 0x122421c852b1052 0x20ee6be87a69053))) (q (q (w 0x20ec58384590ce1 0x1e92454c0010b72 0x362a460c7a70bee 0x1f22474ca490bee) (w 0xa944b288e91456 0x29c45bb87e514b2 0x202421c88290832 0xde419d83fb0546)) (q (w 0x213405783d70896 0x4ea152c0010912 0xa8c4048001146a 0x1e403e81628fcb) (w 0x4142a881390a92 0x11944b88b0f0b6e 0x1f943978791059e 0x28fc1d98a090782)))) (q (q (q (w 0xfec15188090c52 0x224a3f2c001109a 0x10e43f24829909a 0x122405783d700aa) (w 0x283c33147e5854a 0x4426876b0e56 0x1cc428e87a49127 0x14bc0d5864a8a3b)) (q (w 0x54c61d82030412 0x147416784d90cde 0x20a42ba86ec8357 0x31344df81ab0e6a) (w 0xa8c40488931bfe 0x263453141ab8002 0x7421c82cf1152 0x1366000841907f6))) (q (q (w 0x136402c898d1491 0xdfc1bc81ab12ca 0x21341eb844b0702 0x106415288931bfe) (w 0x2bc1fd84890fca 0x10e402a82a31012 0x1cbc507879080b3 0xfec21c80590cce)) (q (w 0x1f9420c8489109a 0x4ea02cc001015e 0x6ae21780d9100e 0x80c1498e071aed) (w 0x23041658317062a 0x6ac5068aaf0f4e 0xf5c21c87a50ed6 0x6ae4d5844f0f22))))) (q (q (q (w 0x43568abf1559 0x18941d98aac854b 0xa940008b850866 0x42c4508d81054b) (w 0x36409d8105021a 0x176a26cc0011066 0x1364217451d90be 0x113c404801d0872)) (q (w 0x6ac2f283d71356 0xa8c02c80af0912 0x373c63744d980aa 0x31ba3f2ca0d18fa) (w 0x54431f8d9d16d2 0x283433187e5135e 0x201e03b80188fcb 0x2c0d98b4b125e))) (q (q (w 0x444df8c8f18d6 0x31f46268dcf002a 0xa8c00e8a7115ba 0x20a600083790676) (w 0x19346cc8d9d13bd 0x28343388a4902a2 0x20a400085e51456 0xde421c8a0d0fca)) (w 0x113c1fd88a10702 0x6ac1eb844b1356 0x122426c841900aa 0x2cc059015e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,95),(1,5050921703014441269886774054240412),(2,14362820694),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(13,1531967),(14,516155),(23,14564253847),(26,136127569817955574348880391086603411529738),(27,102265051635847),(29,828755250638954631),(38,792727552393306248),(42,138005018550487),(43,53199082445646305766228104),(44,8966113033551011094587),(48,136904298954967),(54,66498447197157976588845200),(57,9150454358653925695640),(58,64684394240824845022716050),(63,8781442908838572466311),(70,3914970573366998548740554527744143),(73,114910240563337),(81,1094498969097773234),(82,95663820357678),(87,8966113034102176759867),(92,79173159493713),(93,8412728725739240865937),(100,65289816381322892860866696),(102,1126006572088516762),(103,702645114417717281),(114,74959156848846727807688736),(115,74962293218733703799603368),(116,106115355795602),(132,1126026914797846614),(142,648561780674912271),(151,132506252443793),(173,1080966725309087856),(174,72846562277375322143342768),(175,873790146729820294),(176,873792345753075846),(177,873796743799586950),(178,124804368777350),(179,4827785482278861670435830018285590),(180,873791246241448070),(181,873793445264703622),(182,873797843311214726),(189,107214464712872),(195,118209245290641),(199,95668787273862),(200,126455112851590),(201,126455515504774),(202,136902151110825),(203,13282196230454150496295),(204,619045284241119220962984386773),(215,2170465435547780508135207559380998),(216,1121530462734917785),(219,972895731106586825),(220,10994520702001000833034),(224,9224218816400803995787),(225,95669055742090),(226,102266125508746),(227,102266259726474),(231,4827649293459813953034050209955974),(232,1067478468093370536),(238,131957301321870),(239,584376614251204040031361687691),(243,1089998668676251814),(247,1099011912359174291),(258,122105197422654854925770786),(259,9187505493131415617730),(263,1013422628717961364),(282,8855301948225745174700),(286,562982392705753130),(288,2028404386284037923462673126735878),(294,102266662445202),(295,133053390684339),(296,133052988022930),(298,15436013646),(302,9224466535823135162514),(309,118761685377159),(310,9150454357554413928600),(322,547235089522825930720517144609),(323,4612231017210392829981),(324,132507124932784),(331,1121523315305160857),(334,8449171786296038408271),(336,136351858401432),(338,532358347961519821077393137690),(339,126452159406151),(340,9187505493131415535773),(341,75264524673627466696597649),(342,549472143847800858),(343,549471593488007194),(346,106115422945461),(347,8781690607368437612679),(351,12885639231),(360,8892357580805304238225),(361,8892294512816187121750),(363,123617277192009961460531234),(364,7895913608963064643670),(366,702640711069343769),(375,105565801365660),(376,16644833409),(379,8449185311388571656254),(382,7084252339176946802713),(383,71938244396500787288752267),(386,85770229219387),(387,47152829624221472058179632),(389,3578961118364319481888),(402,1663114),(405,990898032504709268),(417,3800425643785434161174),(419,11745337483),(421,118761685926041),(423,1080980472493310064),(425,8781690634858845749382),(426,126457260597382),(429,6826088037025628405894),(431,126457192980614),(432,136905439715529),(438,9261310487122358526118),(439,14429692051),(441,8412728724089973784721),(442,1117024664621220008),(457,12013748371),(467,8892267487368790024334),(471,131956429430928),(472,123159598211216),(474,11745280145),(476,1080987619922960528),(477,72846193360510446021918877),(481,133055269994707),(482,9224466535823403532434),(483,133055135768722),(486,15436013674),(493,71938244396500788295458962),(495,1080969474154692667),(504,6789199049178161004692),(512,963820353808359499),(522,9187505488733838868674),(526,8892357587952868016281),(531,9187505488733100589209),(533,8265118743802924302488),(543,797205861105492048),(546,137455262523578),(550,1008927826257715356),(551,15034196124),(552,8412683683694915035271),(554,563003285842886688),(555,20771641885501191638727450233615540258),(556,4501537040870077489214),(557,517964540790104138),(558,133605160050835),(559,463918595744325646),(573,118211795427475),(574,194621209362531),(575,14429921343),(576,1982691),(577,125903880405126),(578,316950431387276292734308319257),(579,44131105699797613446176793),(586,1121523315305357481),(587,3948071662766516789327),(588,4058752127206894788655),(602,12550545547),(603,85770228949019),(604,133055269232695),(606,132506655137993),(612,9187577558973267247304),(613,1117020816129196200),(614,12885811264),(616,4888650044064862661540323073261762),(624,1121530463808970936),(625,118761685950611),(627,8855306451275415355536),(628,1008885488952279121),(630,16108069036),(631,102266997989522),(632,15906611372),(649,309521584070648515997811310680),(650,601711705175356842457383321756),(652,37783285812534644101070910),(654,74958123732089512464597054),(657,9187577559523492823249),(661,1094507216106135767),(666,38690090848697359412887599),(667,309521886523486868736377020466),(672,1094498417932353582),(682,136904567160984),(683,56220806559240034921603098),(684,131954281291901),(687,1121515068766748853),(688,134706416476340),(689,136355885252788),(700,123314861355260900778098742),(702,37783396511001936975593504),(704,4501523517975896342554),(707,864790096045735999),(720,12483256435),(733,1126033512673812693),(737,414381198463688733),(740,544971292731113504),(741,16107036751),(742,39549157744366023161490262293113553030),(744,1116998270905221177),(746,1080932636220407868),(748,32341680539510592244146190),(757,36876702141797263219605566),(760,4169450602749730758703),(762,6862891440529069260833),(763,563012083009683516),(764,14315123789751604543522),(765,9187505493130475708561),(766,589328374592813001318297878667),(767,6936818040514165268627),(768,3187043),(769,11745312907),(770,616566986126441793166587379906),(771,3350827),(772,1116991675178483832),(773,1035908187906162790),(774,12550791307),(775,14942313105852063088706),(776,1089951383434608754),(777,1080944184179867760),(778,58337459774754462762958956),(779,846763051541749900),(780,8412584596254762442891),(781,702641815480746012),(782,1116972981198831736),(783,9187505493132220842129),(786,80273610948714),(787,8855274910679357202490),(788,1884387),(789,16040878255),(790,1121528814339694759),(792,9187564047074940698798),(793,562985691509096496),(794,869294244422115472),(811,684627416971264024),(828,702593981087080474),(829,132504104698031),(845,12416393279),(846,4722875446807511826479),(848,1071958978312134825),(849,16643973226),(850,619041957887140688030858600618),(851,864771402066083904),(852,508960089509019662),(853,1121523865061171369),(854,80273610948686),(855,1008885488482263073),(856,963869287847886934),(857,4722915988552020377655),(858,80273610948698),(859,1008886590141939808),(860,14429937811),(861,436896997308817433),(862,601711403460289163027889430672),(863,9150161589488069500990),(864,5071065444289310740003557114265661),(865,134706416558269),(866,74959009202801907128041504),(867,98967590600828),(869,616564265785070719723181252806),(872,15033663581),(873,12550561934),(876,15101141148),(877,5071204109595446345375573373190338),(879,4612122903329330561053),(880,1121528814205984944),(883,136355549028477),(905,9150548933144977547322),(930,75264524628598619060584605),(950,1116998823077904536),(960,123708548259985),(1006,8855446057364291846193),(1007,1080969473349263407),(1008,136355549028476),(1009,1026942225639678146),(1011,131956831797359),(1012,4722659247634904252433),(1013,35667370426252419142180911),(1014,4612122903329330561056),(1015,576527830432464958),(1016,316946804609817446646217383953),(1017,8412692696941886718105),(1018,11677474879),(1019,4722897968105123438651),(1020,38690127764709004070862910),(1021,33249260347934903160397866),(1022,594258371686606753423436406816),(1023,1080949679992873053),(1024,10268819591),(1025,4169401061505165893649),(1026,105565599940671),(1027,44131105699797614385815567),(1028,1523835),(1029,12482781247),(1030,16108011631),(1031,9039931532844889342146),(1032,16643973207),(1033,16644751479),(1034,16644882551),(1035,481917598943272974),(1036,596759038582136557562832109744),(1037,1121524407836917814),(1038,8965991420966902775942),(1039,5313220800061794500655),(1040,968380584526274698),(1041,34156212980577554080808998),(1042,118211527385238),(1043,4612231016111619637304),(1044,340323744030915214911904957875761472725051),(1045,131956831346800),(1046,851266649557827642),(1047,563016481593065532),(1048,123709018415257),(1049,14429659278),(1050,14429667481),(1051,8389615670),(1052,84672663699510),(1053,1080987064260730976),(1054,963850593868234838),(1055,8892357587952331268290),(1056,657604169670508590),(1057,657604169671082030),(1058,4612194984015730270287),(1059,132504104665257),(1060,132506252411081),(1061,12483256378),(1062,15033958529),(1063,80273610948732),(1064,837749804301860922),(1065,837755852756664378),(1066,869296995013394588),(1067,15906381997),(1068,9150620958851165044798),(1069,941321049181347888),(1070,64080595611984007657504902),(1071,16643973198),(1072,117660630048832),(1073,80273610948662),(1074,5050921702712394336472547949453512),(1075,106114617548957),(1076,1117010368217661497),(1077,14362312823),(1078,1071953480082833547),(1079,1121530462063755417),(1080,8265118744344961491001),(1081,64684652643872754857623598),(1082,869296444452053116),(1083,869293696008290350),(1084,7121294494496553648182),(1085,38690090821669164511903799),(1086,14832705692),(1087,123709622001783),(1088,102814606057614),(1089,10336018579),(1090,12550611091),(1091,137455262802098),(1092,9187573055923462873301),(1093,102814740168794),(1094,102816082477195),(1095,14430003350),(1096,12886327359),(1098,74962293209714411527602344),(1099,8154415755863763951803),(1100,436899747295928345),(1101,136352327721024),(1102,136354475204704),(1103,1085473625686343855),(1104,2048111),(1105,131951059804241),(1106,136352327803005),(1107,1080959577744744497),(1109,9187528005075795230806),(1110,436884901674221593),(1111,132504104698029),(1112,131951596937240),(1113,8154433764214355206280),(1114,85766269542459),(1115,72846193360509896266252482),(1116,85769021038653),(1117,105564794118208),(1118,130857387450534),(1119,121508115734677),(1120,8855446030423035707452),(1121,8892402627796627202221),(1122,6936754980772325261457),(1123,38690238463189493366661179),(1124,74962293218737005958398120),(1125,16241279087),(1126,16711983288),(1127,7895909072372920229905),(1128,16107552879),(1129,1007670),(1130,123152752181295),(1131,123156980162656),(1132,3578961118364319547417),(1133,35666521704868450446655513),(1134,909366),(1135,4611978786491785805853),(1136,38689574294820702134976567),(1137,517946946456313882),(1138,96217066496016),(1139,8892402601955956195497),(1141,136352328261805),(1142,1089988765688963158),(1143,118761685803158),(1144,126449877377063),(1145,38690238463189494776291420),(1146,123),(1147,10537320595),(1148,851282596570955932),(1149,15906472108),(1150,1126002723596443802),(1151,4722929492202868924445),(1152,15101264077),(1153,8322252826),(1155,1121529912375124149),(1156,8596759265629327753272),(1157,55617118538808251510825103),(1158,557138306461838821665126088838),(1159,55616786497414924738887814),(1160,1116998267818156087),(1161,1121529363693240532),(1162,4722803382616336891921),(1163,44130884320831242423099418),(1164,9187573055923462799541),(1165,5030567478075590503226951418216480),(1166,616567590700032066023480500418),(1167,4501487489728901693519),(1168,6604465837232668205078),(1169,6161743979463638966294),(1170,1116976274834137143),(1171,1116994973847191595),(1172,35667111987164711735386134),(1173,9187577554575019221164),(1174,75566756029453582529528002),(1176,9224214307853307166858),(1177,684613669854060599),(1178,41377110001486067257503549450413891616),(1179,4058707084614222397454),(1180,1116999922856960055),(1181,34156212967058508525740046),(1182,463901001410535438),(1183,62871522186868501603516555),(1184,5571448169104933314598),(1185,1117016417008984216),(1186,1071960626908471438),(1187,1071952929991499918),(1188,6973445756352802979872),(1189,35666521691354353029759001),(1190,136903694753961),(1191,8596759265629327523896),(1192,68009751991583457846370444),(1193,990895282651758619),(1194,1008889889078911009),(1195,1080943079768596527),(1196,554640663541551467771298537504),(1197,1008911879311573025),(1198,563012083009585200),(1199,7084252354570109820987),(1200,8892357587952868188354),(1201,118211594215559),(1203,614091106047893552814687387848),(1204,1126003273486450845),(1205,8412728726839155589314),(1206,9187505493132019597506),(1207,37783433413511580656353362),(1208,864770299802632225),(1209,1085495068377850032),(1210,909402),(1211,14161199251),(1212,12013715603),(1213,33248374904215516744073233),(1214,6825826766117115674646),(1215,79172823998480),(1216,563012083009781840),(1217,10335953035),(1219,8117436682278578323596),(1220,133606636495063),(1221,330794508488575766288541922815604572037169),(1222,8486367048605719339041),(1223,1085498366912733360),(1224,1204366),(1225,8855013683209272148028),(1226,12953493680),(1227,1080970025589129360),(1228,864774697849143329),(1229,864774698453180449),(1230,12953518253),(1231,38689795687284129889910801),(1233,15101296841),(1234,132504104689837),(1235,128108205899977),(1236,1982587),(1237,15034196169),(1238,4722929492202801815581),(1240,4612217503663067455550),(1241,1040450275608019079),(1242,136905573990569),(1243,123709823754385),(1244,4612231017211601076286),(1245,37783433363963737209815095),(1246,4353697344013394558998),(1247,102266259095598),(1248,10335928343),(1249,1071983718934585510),(1250,1121520016703504534),(1251,36876591438814822623879230),(1252,9187568541327712329912),(1253,563012083009732682),(1254,7674741834561635860620),(1255,9187564047074940551344),(1256,8412728726838417309849),(1257,8892402627797969510608),(1258,481939042305957930),(1259,549472143847866410),(1260,1126034609567867050),(1261,4612167954171159003215),(1262,16309403835),(1264,292188609947429304022713688143),(1265,69517957543828079224799279),(1266,900821639964467334),(1268,38690127728674708889518135),(1269,1049400842832846927),(1270,1026919683100868776),(1271,86321730297995),(1272,460557220002388185974732963887),(1273,1085495617328259256),(1274,4612194984016132972623),(1275,136347495702621),(1276,589328374592853540312551121064),(1277,38690238350587407785787421),(1278,72846562326898423222362283),(1279,55919313100224310939861132),(1280,134705275666588),(1281,127008090284167),(1282,4722929486155488100432),(1283,38690238445171796456726590),(1284,14564352151),(1285,562999985160208413),(1286,136902151151773),(1287,38689205319407381657427993),(1288,6825871834553210798184),(1289,4722911482202070376473),(1290,563013731606028348),(1291,128106058088617),(1292,614076292647738536613206556734),(1293,1040428282691272873),(1294,8486475169637500256450),(1296,1022385842474016842),(1297,616567892894588977933727752392),(1298,1121520017039089872),(1299,576527830432464955),(1300,4612235510914348630090),(1302,1121529911972421813),(1303,71939646596776410226426050),(1304,1121530463808970968),(1305,75264524678133266622603473),(1306,5719040153687721467986),(1307,73148498561854702704287944),(1308,5719040153687721467978),(1310,7449526319),(1311,9224489063168194805970),(1313,4501523500931586908202),(1314,9224489063167859245155),(1315,6936818043812565958807),(1316,576514084792107040),(1317,102266258841655),(1318,69521536631065378811347138),(1319,15101239504),(1320,1126006022265520285),(1321,1049444828667314345),(1322,1121528814205984976),(1323,1425471),(1325,71939498793112749145948328),(1326,4612122917624928018464),(1327,1117024664621359272),(1328,38690090857708407898202174),(1330,38690127728669760617431095),(1331,594249909058439631212215205967),(1332,9224471048769685340372),(1333,4722897966455654572094),(1334,36876185524866912287866959),(1335,131957033476281),(1336,9187564043226448634064),(1337,16779190503),(1339,9224412493177765421266),(1340,616567590700032066023413489880),(1341,117658080182418),(1342,9187550532427431927977),(1343,123708816728209),(1344,1085498367650955468),(1345,8892199930625599651856),(1346,9187573055923462799573),(1347,120956816359563),(1348,106114684657821),(1349,619041957887140688030858600621),(1350,616566986126441793166385938626),(1351,702630266581557309),(1352,8117522241875204046988),(1353,95669055742095),(1354,616567892562525062759924121757),(1355,4612231017210325770269),(1356,4612122919273658318877),(1357,136904298954965),(1358,75264524637588221833699344),(1359,14429593735),(1360,72846488431829688402452620),(1361,134706416525492),(1362,481935193277063238),(1363,9187568547375093317812),(1364,8117544759873340907660),(1365,66498742345067553988214924),(1366,118211594018951),(1368,4722929499351238410332),(1369,7785075489943191248970),(1370,136902151209113),(1371,272379151208766886608579715086),(1372,1089989871509602502),(1373,1089998117913944265),(1374,1085494518957662409),(1376,132504104698001),(1377,9187550532427432255689),(1378,4612231017210325721117),(1379,8412683683694915371161),(1380,508960090113040416),(1381,136355885252797),(1382,9224462010780346433682),(1383,619043469044410693370374078598),(1384,34760565381070958293868591),(1385,8892357587952868163778),(1386,8892402619550289985737),(1388,133055337078985),(1389,810742502202146832),(1390,9187564037727346761873),(1391,72846562074686396581355654),(1392,132504104665233),(1393,508960090381475872),(1394,8781695141208057561256),(1395,1121528813870096557),(1396,71939646596776410427867330),(1397,136902151110809),(1398,9187568547375831818456),(1399,75264561580636860640370904),(1400,1121529364297220297),(1401,574474002033400409435051335854),(1403,9224462011331243311274),(1404,1121523863249158325),(1405,102266997989527),(1406,4243215057748501389391),(1407,1228827),(1408,8892402627796627038377),(1409,869298644482064438),(1410,103916332540050),(1412,1089989317391147143),(1413,8855378519866314449039),(1414,137455061483694),(1416,7379494858986439647366),(1417,133055471313042),(1418,11879637135),(1419,876498424257900584413914808362),(1421,517963990832963606),(1422,86321931640974),(1423,619043469044415206315850285190),(1424,6936818046562083356826),(1425,131955691233424),(1426,68175828475979),(1427,8597218685024632193218),(1428,86322065752118),(1429,1008923974476578905),(1430,8781492448434943303822),(1431,7986798682),(1432,1013428126947156118),(1433,4612122919274195460125),(1434,68917073748281861346967709),(1435,136349642924089),(1436,8302030241391251529782),(1437,873792346357121158),(1438,4612231007314720849945),(1439,8781519470032237764750),(1440,810742502202245148),(1441,4722803379867624931353),(1442,38689795484596856615723040),(1443,8412728729037172129949),(1444,133606837903547),(1445,98967590600758),(1446,1126033512673779925),(1447,132502896590993),(1448,95665095827510),(1449,8892402596458196713614),(1450,9187505475537685807239),(1451,119311374639250),(1452,12550643854),(1453,9224466514930870689962),(1454,132506252288153),(1455,102814740168758),(1456,106114684625049),(1457,106114214731921),(1458,106115490029721),(1459,106115020071065),(1460,106114483200145),(1461,38690127728674708889747518),(1462,1094478076094660755),(1463,106115221594269),(1464,869298643206905910),(1465,128108541042822),(1466,1121529913046163637),(1467,1966191),(1468,75564800543957036742049947),(1469,133055739748507),(1470,4612194984014454849553),(1471,66498447057536491931697290),(1473,124806650757288),(1474,481935743771074586),(1475,589324445620770210726877937798),(1476,869296444452053046),(1477,486447590205251631),(1478,4706091024656951598352550139912206),(1479,7969961822627082592394),(1481,4827785482278861670435830085640214),(1482,508942495779250208),(1484,72540862415685063759593560),(1485,8265109701964690702432),(1486,873796744135131270),(1487,8781487944834846253198),(1488,1121528814339752105),(1489,4612194960923368357905),(1490,71938244391981243870298246),(1491,118207634554970),(1492,8781690634857772073094),(1493,707145415577878634),(1494,14429569159),(1496,38689795687284129957158929),(1497,5608490317826732245016),(1498,5030567478075590503226951418118176),(1500,1121502422503882858),(1501,105559626588224),(1502,6789212565475876470904),(1503,4169256924873861890073),(1504,481918149437308975),(1505,1071983720074961031),(1507,117657945956491),(1508,1035951066040360999),(1509,9187564047074940698790),(1510,792729753094520974),(1512,7896044218850689089678),(1513,10537255051),(1514,12550643862),(1515,14362271834),(1516,131950053392449),(1517,1089970077414260850),(1518,8412584591307564245127),(1519,1026919682631073959),(1520,117660629778495),(1521,837768498281513023),(1522,98967590600794),(1523,118210855911559),(1524,1116978477884440669),(1525,11745304711),(1526,12482986047),(1527,6936818043812565958802),(1528,6494042137350315819142),(1529,16779108527),(1530,50033081278518),(1531,37783101309046415134425105),(1532,4612194984015260295197),(1533,1085473625149415478),(1534,53332555513885),(1535,837768498281513018),(1536,864790096045736000),(1538,9224489063168194584754),(1539,864787345521631296),(1540,1085464278964977830),(1541,15906513068),(1542,1085498367650693292),(1543,864749957629435968),(1544,873797845257437327),(1545,8892204438074592379026),(1546,864793943195304000),(1548,131947905556534),(1549,12886425663),(1550,1035945574924869696),(1551,1126002723596443818),(1552,117659421818943),(1553,67704015330998237478125615),(1554,869293696008462390),(1555,8412728725739174199490),(1556,11677679679),(1557,15369683055),(1558,4624946526731039330177480918401192),(1559,10469777501),(1561,1008891537675518010),(1563,9003105614084372316335),(1564,84122774093878),(1565,562985691509030944),(1566,10268844167),(1567,4612194984015260254237),(1569,4612194984015663161404),(1570,1013431426690482332),(1571,97318457401482),(1572,4612194984015327404061),(1573,16175194339),(1574,16779190447),(1575,123709555376284),(1576,9224489063168194543794),(1577,37783433413511580320776254),(1578,851249056633938012),(1579,136904768495797),(1580,4612194984014454988817),(1581,8560311685525890449543),(1582,136903225057464),(1583,1121529363625943209),(1584,1013428676367556761),(1585,10201063448),(1586,136904298914000),(1587,118207634554904),(1588,810742502202212376),(1589,98967590600810),(1590,1026919682631098536),(1591,98967590600782),(1592,15435948079),(1593,4243233079294843084879),(1594,1080987064529297504),(1595,37783101309053013278023727),(1596,123152483745867),(1597,12482764847),(1598,136905372475561),(1599,8892375605650314870952),(1600,9187564043226314031272),(1601,1089950282311655439),(1602,16242229367),(1603,102258205646891),(1604,1008905284121591904),(1605,702645114417979425),(1607,1035926881885814886),(1608,15436791927),(1613,74962366951659658565591218),(1614,10335936647),(1615,4722897966455855734831),(1616,972892429752672403),(1617,16711983320),(1619,909359),(1621,106115489980561),(1622,137455598461123),(1623,639039),(1625,106115489964177),(1626,309520977762821076142776508458),(1627,3468402267055859392538),(1628,8412728726289198366865),(1629,1126006572088516765),(1630,117655999504470),(1631,5071191732007630438134941798998186),(1632,102816082534545),(1633,7896048723000072126550),(1634,10537345171),(1635,11745312913),(1636,117656133787734),(1637,4612217505313006010427),(1638,10537279627),(1639,1126006572424061085),(1641,1121530462734844057),(1642,1085498367650832557),(1643,75264524673638464295927979),(1644,8892402629996791070865),(1645,8892294512816187367510),(1647,10201456664),(1648,68917073725759463754014865),(1649,8412728726287990104209),(1650,8412728714190879137937),(1651,1121528813870317752),(1652,963872585308897422),(1653,8892357563211104788625),(1654,4464621008333423632416),(1655,4612230989720387510304),(1656,71937949244078813296541831),(1657,123153557487707),(1659,128108541042831),(1660,1007694),(1661,126458199400534),(1662,1085491220020134033),(1663,9187564041576979857602),(1664,8412728728487013326993),(1665,4501523500931586908186),(1667,4722875449006535335984),(1668,136902151209141),(1669,4612194960923368480800),(1671,117655193960495),(1672,67704568796379642124165182),(1673,16107036719),(1674,75263528346772307533168726),(1675,79171347521552),(1676,1080949679992610877),(1681,130857454854339),(1682,4612231007314721300512),(1683,1116978477548445757),(1684,123157785567328),(1686,689133765914607694),(1687,38690127764707354199203887),(1688,702640713217089569),(1689,16107135088),(1690,995412625906122888),(1691,9224466514930870689946),(1693,564566249851460306447029665932),(1694,64684505060910222651138134),(1695,1121515067156136117),(1697,9150395803062139101241),(1698,4169401059855294529565),(1700,1080962878159519856),(1701,702614873418768417),(1702,1085498367650799792),(1703,7114334301),(1704,12885909568),(1705,614076292647806101053984211006),(1706,1121529913448792245),(1707,837755303000948879),(1708,1026919682966642856),(1709,8929251051358054056055),(1710,15436013683),(1711,133055269265494),(1712,619043470298964954959091957928),(1713,74961886894908745120989246),(1714,8892353066758370107560),(1715,869296444452053111),(1716,16643973210),(1717,75566829870472521126871208),(1718,9224466535821725835442),(1720,16107184225),(1721,12483256374),(1722,16644014199),(1724,4612194984015663063088),(1728,74958123732089512464695358),(1729,136351925067834),(1730,9664684048),(1731,126452226809958),(1732,106115422855313),(1733,8855301930079440609313),(1734,102264782938136),(1735,136355548946544),(1736,126454038716440),(1737,1116976276981882958),(1738,7895891089862395871265),(1739,54408008319310178454085665),(1740,869293696008462448),(1741,702623670786973728),(1742,136902151053457),(1743,54408008319293133406470192),(1744,79170877382671),(1745,16107020366),(1746,702614873418506265),(1747,702645111263707169),(1748,684626314707836961),(1749,8855139800492855271457),(1750,56826155056903920744022156),(1752,131953878589552),(1753,4612194984015662809105),(1754,4612194984015662800913),(1755,4612194978517702271008),(1756,9261351020068693541037),(1758,1117019163908300858),(1760,136355684073591),(1761,8892402627244723634345),(1762,102262903267371),(1763,1085498367583723689),(1764,7896044216647773003834),(1765,53198934853679317580349574),(1767,132504104575133),(1768,10537320587),(1769,1116971880478531599),(1770,4722659249834531618863),(1771,4612194984014454841361),(1772,837748703783444496),(1773,102264246067216),(1774,3800421136337515962385),(1775,1126034063570518211),(1776,8264848490437457002592),(1777,9150598488137800417432),(1778,74962256266689966742110352),(1780,837755300987248698),(1781,95667579125894),(1782,9150454359204419666040),(1783,8929093430319905046642),(1784,8412728721890614984857),(1785,4169428079254035374094),(1786,1035913683047768091),(1788,869295894897729693),(1789,9224489063168194879698),(1790,8264843975289668591663),(1791,1884271),(1792,106115221545129),(1793,3948017612972643278877),(1797,7084234350619175419937),(1798,7084337934513203847201),(1799,7084387477404552478753),(1801,6862751798705594515488),(1803,842258351731556380),(1804,102814740168732),(1805,105565599522880),(1806,174244845044907582999968627454990570995759),(1807,837749804301860987),(1808,1116995522328051832),(1809,8892141388779455053914),(1810,126456723005504),(1812,7084391982655930638369),(1813,47153494035810483368894497),(1814,864776900026572833),(1817,1094507216106184915),(1818,47153494035810481221148689),(1819,75566829861471371669463191),(1821,136904567431383),(1822,14497276099),(1823,9187568551772603121808),(1824,132507124932816),(1832,8302012232500166361208),(1833,136904298913987),(1834,3947959048583220944913)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577049 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc520d5c2911c01 0x2cbc3ca448984ae 0x10e459a830489b3 0xc1602c87bd015e) (w 0x36409d81051205 0xf5c4d58439085e 0x1f961828059015e 0x1f9420c8a0f0ced)) (q (w 0xfec21c873f109a 0x2bc18280590f5a 0x20a453348938002 0x1f3c27f8439141a) (w 0x26fa414c0010ef6 0x35c456e8c4d103e 0xdc427f82a31052 0x43bd879f0f9e))) (q (q (w 0x1c2240fc3fb00aa 0x207c3f248298aea 0x113c3d6844b1126 0x2bc1eb8059060a) (w 0x2be22e825c80b3 0x10ca182c83f08e5 0x29b435144338002 0x123457247e58fde)) (q (w 0x1e9240fc48b02e6 0x380c34548939336 0x363c571889c9153 0x241640a87ee91d3) (w 0x24be3b584ff0f49 0x11323fbc0010fed 0x22a43b5444d8666 0x1cc2454c7a50f22)))) (q (q (q (w 0x1be24b2c9551c16 0x6cc4ea49858aea 0x2254529852e9337 0x26be6b484589343) (w 0x198a4eacd4b0e55 0x1dba44cc72b1132 0x394c22542f785ee 0x277e1978331195a)) (q (w 0x154151844500b1 0x4448885880b3 0x1f6c2f6873e90b3 0x142c42c45ed914a) (w 0x22446b147db92ce 0x15453987da914b 0xcec47a85ed10fa 0x1f6e229837f06f2))) (q (q (w 0x1543ed83d11259 0x142c45247db90fa 0xdfc5398dff12ce 0xf5c23584530676) (w 0x113c43e80550fb6 0x1f6e00088f50bda 0x354a313c6270e15 0x1b1600085ed0d8a)) (q (w 0x346459c8ced1a4d 0x24b6627844e914b 0x1cdc1b88a390199 0x1b1416588a50e56) (w 0x45bb84391122 0x2fcc2a0845311ea 0x15421c80590c4e 0x1b1622787db10fa))))) (q (q (q (q (w 0x52432b84b50c5d 0x260c16e48a5828a 0x229432a861b022e 0x19dc4ed866e914b) (w 0x4fc1d9807d05ba 0x22941a880df07f2 0x17b46a949e78d72 0x279e4f38a0f8002)) (q (w 0x37c09f807d019d 0x279a452c6b9114a 0x1b141428b771122 0x113c2308bf3125a) (w 0x1643ed862711ea 0xa92142c43900aa 0x223409d813f020a 0xf0447a8c4f1c6e))) (q (q (w 0x177c152c50f147e 0x189c22782850c52 0x10e402a80590fb6 0x1b16547877a850b) (w 0x213c3128c491829 0x9ac08b815b1c2e 0x36444288330276 0x10e431382850826)) (q (w 0xa163ed844f00b2 0x1c7c39388450e41 0x128c4c446278e22 0x16ec20483ef143a) (w 0x21f402a828507a2 0xf445264285889e 0x24b617d8b44911b 0xb6c21c87db0ba9)))) (q (q (q (w 0xa14397879f0d12 0x29cc3148e36850b 0x2e1408285150276 0x1c7c38887150872) (w 0x145602a844f00b2 0xc6418a821f0d79 0x29ac525847f10aa 0x1bac2b585150bbe)) (q (w 0x1c7c39387250bc2 0x16402a87150e22 0x285c2974515850a 0x307c13446bd912a) (w 0x2c16f89d90492 0x8c409f8deb1526 0x282406286bd045a 0xf044d28c4f0826))) (q (q (w 0x28fc19d837906fe 0x29cc625888d08a6 0x14542ef887d189a 0x31602a844f050a) (w 0x9a61f784a31bf5 0x6c142c8f50fdd 0x9a23edc0551142 0x28fa4ecc3d10812)) (q (w 0x217c1b88ab31442 0x1f6c6ba86a31b1e 0x177c4ec88f50872 0x1f6e000844f00aa) (w 0x1f6c373c6e70fc1 0x18a444682a48fb7 0x21f421c80c50fb6 0x15422785150bbe)))))) (q (q (q (q (q (w 0x2fcc61485da854b 0x1e742f08d6911ea 0x209a28ac0010f3e 0x24041fd84131266) (w 0x1e5422980c50f32 0x1e7437b8515111a 0x15445082a50f3e 0xf32062c44f10fa)) (q (w 0x179c39742a594da 0x104400145158f3e 0xe062844f10fa 0x1044651819910c9) (w 0x13742f185b28333 0xc0cc8c4e8b67 0x314208887d00aa 0xcec5384003889e))) (q (q (w 0x26ac1eb842f0896 0x14240b78dc2818b 0x176e0e08b1e8333 0x26ca3edcca314f1) (w 0x364c44c47e181b6 0xd4401948278ed6 0x219602a8c4c8067 0x22863d2889d14d5)) (q (w 0x2d1a03fc18d00fd 0x245431d4933897a 0x8bc5ff49d98e56 0x207449849e78452) (w 0x112c1bc80c4943f 0x3163ed83d70832 0x1f6e5a4871b1265 0x219447a85ed10b1)))) (q (q (q (w 0x10441dd48598a56 0x15d43754a2b8e36 0x1c5c38e8dff1362 0x1645158727100a) (w 0x219442c852b0006 0x104465183ba900b 0x22b41fd898a9457 0x1cac37986631132)) (q (w 0xa1244cc4390ed6 0x21346ff88f5054a 0x1fa432242a58002 0x14bc675846510e2) (w 0x153c2a383fb0b12 0x2dd415283b3143a 0xa96000884d0c52 0x4f435c807d0d4d))) (q (q (w 0xa9439889d9199a 0x10e444880a51132 0xcec42689ab10ca 0x28ac225837f06f2) (w 0x20d429586290b76 0x20142ef8003021e 0xa96000805510b2 0xb245ce8ccd12c9)) (q (w 0x4ec17380df1526 0x20d4152813d019a 0x20145158865021e 0xa9602a800310b2) (w 0x1b5a218c0010861 0x1e742b38c4d1a5e 0x428a87950e5e 0x263c2638e2288cb))))) (q (q (q (q (w 0xdfc1bc850b0a4e 0x21660878834900b 0x439782fb13d1 0x112c40286d70dee) (w 0x14542328b751456 0x16ec15287150f2a 0x1542958dff0c52 0xa9647a800300b2)) (q (w 0x1bac63d856b1361 0x21944df87db0e2e 0x1c4438f84ff0006 0x119600080590e4e) (w 0x11946de8c7b14d5 0x1c9c4df87250bc2 0x219402c87110e3e 0x104c23944658002))) (q (q (w 0x301412b829f0a57 0xc5c18a822d0a42 0x333c23248058bbe 0x119600182a500aa) (w 0xc123edc7db0189 0x2b744f843058822 0xdc418287170896 0x1c4438f89bf09fe)) (q (w 0x1e8a438c0010e36 0x333c4384899930a 0x21943ed86290b76 0xc232805500b2) (w 0x368449e4465854a 0xdfc4d082030462 0x20144d5844b06f2 0x16ec62686d70dee)))) (q (q (q (w 0x15453986290f2a 0x164232871505c6 0x312152c003054a 0x30a45b540c59266) (w 0xc1462687910bca 0x31431487950b76 0x1e7c3cb84ff054a 0x15423287930ed2)) (q (w 0x31600088f50006 0x111c2248b350db5 0xecc5228844854b 0x1c7c393872113b6) (w 0x264a232c4390e22 0x15143f280010d82 0xecc2f68b770872 0x2ddc28e46c18002))) (q (q (w 0x1b0228ec0010bda 0x2fcc24582a51122 0x1b0659b8dd4854b 0xb2c0948103141e) (w 0x2bcc5c78113019a 0xd8c1b287df0956 0x17b45bb847306e6 0x111c5f98891014a)) (q (w 0x2cd45a3834d054a 0x147435f829d0002 0x2fcc2f684391122 0x111c1528a3f0766) (w 0xb24549813c8253 0x15144b4812705ce 0x11945f985df04d2 0x15402c8003018a))))))) (q (q (q (q (q (q (w 0x17b450c873684d3 0xa9642c842e853b 0x4a44d5826907ae 0xc47a80c508ca) (w 0x1fba134c05500b2 0x333432b442f91d2 0xa74217895502a6 0x216450188271142)) (q (w 0x1f2214ec5ed16ee 0x224414e442f872a 0x16ec51f83c1054a 0x4a44d58bf304d2) (w 0x16402a843908ca 0x4a606288f50006 0x2d1c260834d0d95 0x2a5436d8ca30a7a))) (q (q (w 0x9a622384490822 0x1eb43d288450f4d 0xd440c684ae853b 0x58416142a58a1a) (w 0x176c232c81d0222 0x143453e41c18382 0x147602a8bf28983 0x2efa2edc05514ed)) (q (w 0x1dd4379866302a6 0x36b235fc76b0e56 0x2db2365c1650226 0x10ba088c6cb0222) (w 0x41c7838d06e2 0x10645168110885f 0x44624584150702 0x4441a880df07f1)))) (q (q (q (w 0x4a423b86270bb6 0x44602c80c50006 0xb1400084391469 0x1b2e41d87ac8bb7) (w 0x4441d985450bb5 0x15423b862711ea 0x264a088c059018a 0xd0421745db909a)) (q (w 0x2a4c164854507de 0xa745bb813d00e2 0x189c2ed805508ee 0x10e423b88f500b2) (w 0x5946668b98885f 0x1afc14e80010d72 0x213421783fb0832 0x224405281270596))) (q (q (w 0x11dc313811105ce 0x31402a800304d2 0x1474094843900b2 0x2ab409e429d8002) (w 0xa7400389310a8a 0x11dc3138111024e 0x15400180c500b2 0x82c6bc41118a3a)) (q (w 0x1c8438b89bf053b 0x1c4438f87270e16 0x44c232442f8002 0x9a465d842e8227) (w 0x151646087ac88cb 0x1cfa233c00108cd 0x25546c588930bee 0x33342a288a308ce))))) (q (q (q (q (w 0x4f454982c9103a 0xb9c165884d10b2 0x2e3c26184aa8a8b 0x151400383510016) (w 0xcec232812705ce 0x10e4134842f16ea 0x1f7c2618b8c88cb 0x1c41f68ccd0022)) (q (w 0x2ddc09e813b143e 0x224400080a516ea 0x130c0c584aa8a8b 0xb9c2a283510016) (w 0x2dd42328cbb024e 0x16ec225833b085e 0x4a4134851d0222 0x314001805900aa))) (q (q (w 0x1fd40008d808223 0x145439788f517e6 0x6344f584ac8253 0x62e28681c106a2) (w 0x62c217c2cb0ba9 0x62e3cc879709ba 0x1e440c585f10dad 0x1e6426e812904d2)) (q (w 0x1e7c38a872f0f2e 0x15421c81110ed2 0x3145bb800300b2 0x1bac63d887a8223) (w 0x1c4438f8725137e 0xbda094c0010dce 0x6fc3b680111ace 0x44c50f82c711fa)))) (q (q (q (w 0xc5c18a81a10036 0xa84616411385c6 0x111c59a845108e6 0x1ee20c5c1a10892) (w 0x62c37e82f70ad6 0xc5c18a811306a2 0x2fcc09482e30036 0x1140dc41138dce)) (q (w 0x18841e0860710a2 0x7242dd8a3f054a 0x272c26b847708fa 0x1c841b884dd0bee) (w 0x10e4388871f0e4e 0x7842498b770a62 0xdd410c8a52808b 0x7041a8818d095a))) (q (q (w 0x116286804505c6 0x26ac0228ccf0251 0x16447a80c50226 0x116001811100aa) (w 0xc5c239820310b5 0x44e1718793166a 0x135410c81ad0d49 0xa9462d847706ea)) (q (w 0xb8c28681c1031a 0x4a461489ae8253 0x137408989ab0f22 0x1e7c38a87970f32) (w 0x16402a80450ed2 0x3145bb88f50006 0x10fc18b40458222 0x1c5c62a8711072a)))))) (q (q (q (q (q (w 0x333c38f87270e42 0x44402282690872 0x314001805900aa 0x1c7c4ed8726808b) (w 0x2412088c4390e22 0x4443738b770036 0x23d40628a3f0766 0x11431485bb00b2)) (q (w 0x10e4217411180aa 0x44438a879f1976 0x314001805900aa 0x1bac40588e08223) (w 0x1c4438f870b0bc6 0x2ffa089c7270e42 0x28346fc83190432 0x15d4535847f1496))) (q (q (w 0x1c7408985e30dd6 0x1c4438f87270e42 0x2140fb8ace8227 0x177c0878b590c06) (w 0x44402c8113161a 0x15400180c5008a 0x15645ec873e8227 0x62e2ba84588253)) (q (w 0xb8c0e08bdd062d 0x15444d3858e8373 0x10e42088b4711e6 0x1e642f1879711ea) (w 0x44c3c9879f018a 0x1bda0e0c0030222 0x7043c882bf0316 0x15447a80030372)))) (q (q (q (w 0x3143cc87690f26 0x44c38a8b750f2a 0x114314811100b2 0xc28789888007) (w 0x2872001c0c5008a 0x278a022c3d107ae 0xcf422540598002 0x31d43d640c58676)) (q (w 0xf7426441119ae2 0x62e00085ea8227 0x1e9a0dcc9d50ed5 0x1e420e0c693029a) (w 0x169c33341c99a22 0x265c3b641f78cde 0x42d38a6c84d3 0x1544ef8002857f))) (q (q (w 0x28740228a368007 0x15c43eb40558006 0x159438342f78ad6 0x1f32217c2f70e0a) (w 0x1f3a21fc77909fe 0x2aea228c77b09fe 0xf8a232cb47166a 0x423443e38002)) (q (w 0x11f6000880288d3 0x118a21ac0010869 0x41f344638002 0xf9600083e487cf) (w 0xe2a21bc001086d 0x41c6438b8002 0xe260008388871b 0x26e21c7c001071d))))) (q (q (q (q (w 0x453244ad8002 0x13560008c528993 0x24d228ec00114c1 0x454c45458002) (w 0x29600080a48ab3 0x24da2eac0011665 0x465b45db8002 0x181e0008a068bd7)) (q (w 0x327a310c0011995 0x428c46278002 0x1a9600089c68a33 0x27ea35fc0010ff1) (w 0x470e46db8002 0x1e562f287d88003 0xc542ef82df0b5d 0x89c2938bdb0b1a))) (q (q (w 0x25b40ae837f045a 0x1d743db847308e2 0x1f6e3ec85e70e76 0x1edc5a38a9b107d) (w 0x6423f2c3a30eba 0x251460487f58052 0x1fe60b78ae7039a 0x27e45ed88f90abd)) (q (w 0x131c35548038f6e 0x1f943fc88028d57 0x1f642f3873b0d56 0x1edc3ed883f0836) (w 0xa342af47e58eba 0x1e2c1a284988abf 0x12c4382846f111a 0x17043f286e50a52)))) (q (q (q (w 0x1f0c0ed83a30eee 0x1aac2af8bdb15ce 0x1edc3ed883f0836 0x1f642f3873b0eba) (w 0x1aac2af8bdb044e 0x1edc3ed883f0836 0x1f642f3873b0eba 0x157c4578bda8933)) (q (w 0x1edc41f841b0d56 0x179c39d84990eba 0x10224cc7db0fb2 0x11cc04f84210042) (w 0xea463e8aeb027e 0x1f6e0388c830462 0xb843828ab70e45 0x265463e831717b6))) (q (q (w 0x1f0c3e585c50b82 0x142c37287db0a12 0x2a9c35546e58932 0x1f0e0b884c70526) (w 0xa3418a86c30b21 0x147c113847117b6 0x12643e186e50a42 0x1cec2f387d88933)) (q (w 0xca46ef44998932 0x151c62585de8a3f 0x1e3c2f3872c8dcb 0xf9606883e48f97) (w 0x1f6e2df865f0dda 0x179c33b83e50e11 0x24ac3e585bf0fb6 0x18a452a84bb09d6)))))))) (q (q (q (q (q (q (q (w 0xfec245883f12da 0xecc28f84250822 0x252c37e43e58dca 0x16fc41f87830cd6) (w 0x179c376451f8b8a 0x179c33b46e58e12 0xb8412647db8cbe 0x1f961898259177a)) (q (w 0x1fe63e385e70e69 0x29a21f1c5bf07c5 0x25da1f2c41107ca 0x1534401cb571412) (w 0x11c2402c4110c52 0x9d427780170a3e 0x147e11d84250822 0x147c2c889f308e1))) (q (q (w 0x147e1f285ad100a 0x33545c1817b0c09 0x12ec2708dc7051a 0xf942ee84110a3e) (w 0x1ef42f3873287cb 0x1d942f387288a3f 0x170e22085c28e67 0x20162df80d107cd)) (q (w 0xf9428f873315a5 0x1b940c188da87cb 0x1504254873f0ff2 0x1b1c10e819b045a) (w 0x25b440c852709d6 0x1d943c78677107e 0x108420885c50b7e 0x395439544eb884a)))) (q (q (q (w 0x87411785410c76 0x80c39b870b1802 0x5ec569422f981a 0x8be606822f045a) (w 0x1ccc41f88c312d9 0x179c11785dd1b72 0x17742d6853909d6 0x16242ae84910842)) (q (w 0xc62117c3e50b16 0x13ae39984710a42 0x2b4a290c3710b85 0x162c24885df09d6) (w 0x3582117c22f07ca 0x11ba1f2ca690aba 0x179c395422f845e 0x2a6c11744eb8ef6))) (q (q (w 0x13144e9422f8932 0x170e2f387ce8a83 0xd141fd88050dc9 0x29543e587f909d6) (w 0x1c2c40b87368dcb 0x109437287da9017 0x1ccc239896d06fe 0x1b96632822f0a3e)) (q (w 0x4ec0ef80b30231 0x95c1778afb027e 0x18a42dd80a30b5a 0x26d42c985230a4a) (w 0x2d1c2ad88890b1e 0x1b941d1846b107e 0x147c399822f0932 0x684278852e83bf))))) (q (q (q (q (w 0x328c18242ef82de 0x1c72182c335065a 0x35aa291c68f05aa 0x1aac651887d1b9e) (w 0xc14262858f0aba 0xc1624c822f03be 0xe8c18285dd0a81 0x25e2182cca3045e)) (q (w 0x18a42a680e915f6 0x313c518859307a2 0x16b411781df1402 0x15060ef8dcf0932) (w 0x5ec0518b47189d 0x328c2a08b8313da 0x77c48383050d56 0x28e2ef8499045e))) (q (q (w 0xc1f28dcf1889 0x28c2ee8c4b0b76 0x8bc0ef8ca30d56 0x26746b040a38932) (w 0x29a4248855d0b16 0x77c2ef8c4b18fa 0x28c208841b0932 0x28240048dea860b)) (q (w 0x215412c854d16ae 0xba40bd43e5862a 0x89c11083e5168e 0x163418c83150462) (w 0x29c44e986290b12 0x17742d68e4118fa 0x104424c81df060a 0x8bc051846b0842)))) (q (q (q (w 0x8be2e0838a8147 0x296a182c3451009 0x7f21f2c293051a 0x79224ccc0919ee) (w 0x1b1a0f2c5c50b82 0xa342a0cd490bc6 0x37bc33d46e58526 0x177c24085af1902)) (q (w 0xbdc64287c30a12 0x20160138b088f87 0x404273809115d5 0xa5420c80d91066) (w 0x139e21d879a8123 0x4ec05a804f0c21 0x280c06c834b027e 0xbdc25c8419190a))) (q (q (w 0x1d743db8464904f 0x20ee131829888cb 0x1a52422c0dd027d 0x1844666879b1a8a) (w 0x216e09f80df01ba 0x1fc62e985bf0fe1 0x1e6c21e80610f51 0x18617b84b90872)) (q (w 0x17411280790131 0x157c06e8d5b0c22 0xcfc1d680bb0082 0x11cc501894d1576) (w 0x1d743db84111202 0xbdc25c8827190a 0x219457187a890cb 0x18603085110eee)))))) (q (q (q (q (q (w 0x21943d4843b1229 0x356c5b4864f0f36 0x16fc3db87d918be 0x28342888777190a) (w 0x18617b80610d2a 0x260c101804b1b95 0x130c308830d00f2 0x11bc05d8aed01ba)) (q (w 0x174c2df87b708e6 0x19cc030873b04f2 0xbdc2088a03104e 0x193a308c4b9190a) (w 0x18439d86110fe2 0x216a308c8270ce6 0x174c5df80a50102 0x18443d487f10c9e))) (q (q (w 0x19cc25c80610e76 0x11ba030c777104e 0x1ea434a841108ca 0x2192232c153028a) (w 0x184232873b0a22 0x12e464288270ce6 0x2da46ad461185ee 0x193c34a8a0d1b3a)) (q (w 0x18443d48151028e 0x1edc03084650e76 0x209c3398c8505ee 0x1f0c3e840618972) (w 0x2cb4606446580c2 0x245432782230102 0x151439184811902 0x14243bb85bf0876)))) (q (q (q (w 0xbdc03087d10976 0x119439d8153190a 0x1e6c3ec88270ce6 0x1424316836c8c23) (w 0x139c2a2462d8976 0x18443ec862d0e46 0x177c232873b02a6 0xbdc41386730eba)) (q (w 0x321403087d10a12 0x1044577896088cb 0x1843e884650f52 0x1edc17b84b9190a) (w 0xdc41c540618eba 0x11960ae847285ef 0x16542c984c5101d 0x18462858b5289cf))) (q (q (w 0x273a327c39108d1 0x16fc52446958a12 0x29540eb86948e77 0x1dde240860483af) (w 0x174c2df800108d1 0x1c12000c5c70b9e 0x13ec3f7406180c2 0x1e6e28387ee8e0b)) (q (w 0x1ede11889ff15c1 0x1f0e07e87e30141 0xc623f8c0970265 0x1c8a407c22d05de) (w 0x203a391c01d0036 0x1842407c3190352 0x22fc07e46118106 0x26a43f7482788de))))) (q (q (q (q (w 0x219627a87ee90b7 0x1fba17fc00f05fd 0x19447d48719a26 0xda41b380a10a5e) (w 0xea409783bb168e 0x434096436994fe 0xbec352487b80b6 0xe441c446a589f6)) (q (w 0xe361cc838c8713 0x1c2a446cc0f0715 0xe2a448c01d0036 0xffc56448a18732) (w 0x37c06e86a687ff 0x168e2d187ee917f 0x23060e981d90141 0x77c28a83b707c5))) (q (q (w 0x17b420887cb07f6 0x14521f1c84d0252 0xa9c1f148c395fa 0x21342f684110f96) (w 0x77c29887330eee 0x21342f684110252 0x142446187c687c7 0xfec09481df07c6)) (q (w 0x21342f684110f96 0x34437643e389d6 0x10943ed83fb1636 0x10443e583e30bce) (w 0x21342f6812903be 0x41415743e38a2a 0x170e2e18736855f 0x1f2c4e984b118e6)))) (q (q (q (w 0x11b457787f909d6 0x21340ef85310a3e 0x179e2f6812907c6 0x1736008800b0b99) (w 0x1fe23bbcaa50a29 0x16fc25884bb13c2 0x1f2c2f681df0b82 0x170c426812909d6)) (q (w 0xe443bb84ea8fb7 0x1fe23bbc5c30bce 0x1f6c3bb8345145e 0x1ccc2f383a30902) (w 0x17b409481df0a62 0x179e27587cb109a 0x11b428a83911549 0xf8c298851f15da))) (q (q (w 0x1fe43e584eb068a 0x77c2f385c30a12 0x145642685ed0252 0x11e428a84b1092d) (w 0x179c28487f90b86 0x4a40ef87cb09d6 0x11b224bc84d0bda 0x287402a88b71466)) (q (w 0x2bbc02244eb8a12 0x147c399883f12c2 0x77c298849715e2 0x4a42f683e3109a) (w 0x1161f1884d08e6 0x348a094cc1f15ed 0x17420efc4bb0a12 0xdcc23843e3966e))))))) (q (q (q (q (q (q (w 0x116e1b8845a892f 0xf0a28ace3d0e8d 0x348c51743c3946e 0x1fba2e1c4bb0a3f) (w 0x1143f745d18b2e 0x17b617d87ee8bcf 0x1cce28582171515 0x129a3bbcdff0fdd)) (q (w 0x1dea3e5ca2f06b2 0x178c3f747db8bc6 0x213627c88a08ff3 0x1cb2450c8130fdd) (w 0x230e16f82e5119e 0x50c3968b650cc9 0x1d1c65d48cf8292 0x23865b089f891b7))) (q (q (w 0x1dfc1d4880f025d 0x1a1c1488665028e 0x265418c82e30d62 0x141188d891582) (w 0x1dfc1b4868691d3 0x1e0c3a38153028a 0x20f21b4c8e90e5a 0x23ce61e8ccd110a)) (q (w 0x221461e84b51079 0xda447dc665000a 0x378c2ee8ad486d3 0x11cc1548a7f11b6) (w 0x1e0c3a383a919ca 0x141b482d305ca 0x54c479866485a7 0x1416983698efe)))) (q (q (q (w 0x23ea169c8e90e5a 0xb4c34388db828a 0x1df2169c8e90e5a 0x17a427d88e98c0e) (w 0xb4c3c4878f0f1a 0x265410f86d50036 0xb7c18a828d1026 0x344c47448f3800a)) (q (w 0x204c00d8cc70daa 0xb4c3c4878d0bd2 0x1ac411581950f1e 0x23ee0028d8911e6) (w 0x1bc41e807d0131 0x250c47d8117022a 0x1a1c33281470efe 0xc641718291034e))) (q (q (w 0x1ac41158195062e 0x1be0028d8911e6 0x69e03788db0e59 0x1b0636a82cb0d81) (w 0x29c36088c50bfd 0x1f44b6820b107a 0x2f5453f8ce30daa 0x33046728b591306)) (q (w 0xb4c3c487830e8e 0x1bc3968005008a 0x1408781a70d0e 0x1a1c1b481a70d0e) (w 0x1bc002872d034e 0x1a1c58e82d880df 0x1dfc6ca86410296 0xb8c5f740a780de))))) (q (q (q (q (w 0x13c0288005034f 0x33145b380a7107a 0x554396814b0d0e 0x1bc3bf8d950c82) (w 0x4ec0878004814f 0x1a1c05382d381ae 0x19043bf814b1b2a 0x1e6c3b340a780de)) (q (w 0xb642ce878e85b3 0x1ac411387890bd2 0x2d94148878d1026 0x6c18b8315156a) (w 0xa4401d4369800a 0xda446182e10d62 0x2fac36a80050efa 0xb4c34381490e5a))) (q (q (w 0x2d6201dc06f0c82 0x14169c10f193a 0xec33281430d0e 0x2a4201dc06f0c82) (w 0x291c09d43699646 0x50c343810f0bff 0xa5414686651ab2 0x1403786410f06)) (q (w 0x1b0618b83150342 0x221441e811717dd 0x1db46ac80050076 0xc5c18a81a10f06) (w 0x18d407046c18d82 0x233c3438cc30276 0x190418a86c10516 0xee002803b00de)))) (q (q (q (w 0xb663be859d05b1 0x8b4212887f0dce 0x19945b08c6110e6 0x1a1c358878f0286) (w 0xec17188c305c2 0x1904002801b0546 0x107201dc0a700de 0x2132360cb5d168e)) (q (w 0x1b043c4877d0802 0x1a1c5ac80710ece 0x1cb40a781490cca 0x1904053803b000a) (w 0xee3c1874700de 0x27c08f802701f9 0x34f2037c0390142 0x23c69d409f85ce))) (q (q (w 0x29e05e812c811f 0x47e3c385770e01 0x2be2200c2e3058d 0x127c2c7477d84be) (w 0x213626e878e907b 0x12e42d687470199 0x2522439c0050dea 0x230e2e985bf0076)) (q (w 0x1e2408f8bf910d5 0x1bd425c8c911692 0x21cc5eb810f0d0e 0x119a439c0051186) (w 0x213428b48c38736 0x2d5a462c4b11156 0xa346aa41ef83de 0x154426e8614919f)))))) (q (q (q (q (q (w 0x16fc149859110d6 0x204c5a487890b8e 0x1bd425c88730e5a 0x190230acc91000a) (w 0x1ac44268d89133e 0x2d243c487670c2a 0x32442e785bf119e 0x1437a84b91026)) (q (w 0x1ac230ac8730e5a 0x1852426c2df05c2 0x204c2e785bf118a 0x18563c386f50aea) (w 0x1e2410581950e59 0x16b42e980a514e6 0x80c00286f50972 0x2fcc64888130c2a))) (q (q (w 0x1bd425c85ad1922 0x20ec2ca4873800a 0x2040ff483b8b1e 0x16b45f98c90918b) (w 0x236e00286f50972 0x19041058d890e59 0x236c0528615041a 0x1ac408485d3000a)) (q (w 0x1bd425c85ad1922 0x422320c873000a 0xa3418941098b5a 0x82c396884d11e7) (w 0x236c05286410212 0x12e430a820310e6 0x142e98c911026 0x166c3f741098dea)))) (q (q (q (w 0x1e3c2cd87f88973 0x190608487ee8c2b 0x2f84022803b1769 0x2f843f747f98e5a) (w 0x1fd40fd48738212 0x362443a47f583fa 0x12040ce8ae490eb 0x190246dc5dd06da)) (q (w 0x6c00246419842 0x13d4084861491f7 0x1fba30ac8fb0f0e 0x33ec3f748fb89fe) (w 0x1d1c5748a3091fb 0x24163c684bb0a16 0x1d1c2c58af11519 0x339a499c78d0a16))) (q (q (w 0x1d1c482893315d2 0x1e243c684bb0a16 0x2ed439649058c2a 0x14a465f8c0c9267) (w 0x172439649358a16 0xec49bc2030442 0x25a630a87890dea 0x15ec08488690b05)) (q (w 0x284444f45838bc2 0x4242c18977909a 0x1e24002878f0bc2 0x1f2c29645838c2a) (w 0x1d1c50d85830962 0x24dc30a87890a16 0x18543c486f50076 0x1cb443488de8b07))))) (q (q (q (q (w 0x21ca3e5c57b0076 0x12c43b384ff12ee 0x6ec4b48199181a 0x178447687870b06) (w 0x142c0028109120a 0x357c3c786150f12 0x6ec4848c0c8b07 0x8843c785e10a16)) (q (w 0x12640b78c0c8ecf 0x23b6110850b0fea 0x39c13f8b610cc9 0x88447681bb0ece) (w 0x142c00281090dea 0x9fe2bd86150f12 0x1e3c2f08cfb10e5 0x160c6af827f0ecf))) (q (q (w 0x1145f088fc84ff 0x160c6af88738212 0xf944268312920b 0x142c3c181bb1742) (w 0x2414476c8ed0442 0x1e24002827f0f1a 0x1213fc5830c2a 0x21cc30a878911da)) (q (w 0x9fc3c785530f1a 0x12043c58d5f0b06 0x1b54687864104ff 0x9fe3c58cbd04fe) (w 0x34522c1c5010fdd 0x1e344d28c7d109a 0x1e3c320c0450bc2 0x18543c4800504fe)))) (q (q (q (w 0x1e2e5bc82c484ff 0x190401d84c71235 0x1430a87890f1e 0x166c2c148738e5a) (w 0x1e3c01d88de91db 0x241604f86870e5a 0xfec21286db0efd 0x21a413c85930cca)) (q (w 0x27c343890504ea 0x1bd401d872d10e6 0x18543c4878f0c82 0x285a36dc2cb000a) (w 0x213430a8789045a 0x23f236dc0050db6 0x1e243208109097e 0x1e3c2cd80050c2a))) (q (q (w 0x1400d86da8eff 0x308447686d48db7 0x27c3e5868690d3 0x22ac25f878d109a) (w 0x18543c480050f0a 0x42416c409f8f1e 0x1e2416cc78f0c82 0x1e1a343c0050c2a)) (q (w 0x12640dd86b10efe 0x1a1c052850b19b6 0x99c00286150f12 0x6c04f84930db6) (w 0x2fcc073409f800a 0x1ccc0d483e501cf 0x3084110889f0a16 0x1e243c1874717c2))))))))) (q (q (q (q (q (q (q (q (w 0x1413f85ad0c2a 0x1a1e34386db813e 0x294285873301cd 0x9fc2d687470d0e) (w 0x27c00286150f12 0x227c3b340e78db6 0x1e2425f878d013e 0x1d9e07381a90c2a)) (q (w 0x1e3c32085050fdd 0x1b6c00286150f12 0x1e143b386d50212 0x39c30a8789097e) (w 0x12073c78f1992 0x18a45ba42d985b2 0x29439986b10ecf 0x39c26384bb0d0e))) (q (q (w 0x16b430a87890e8e 0x1b6c04f800504fe 0x39e3b38cda813f 0x39c36a850511d1) (w 0x9fc08484bb1156 0x1b6c002878f0c82 0x1ac630a8789013e 0x24ca399c5050ff5)) (q (w 0x1ac434380a50442 0xec36d809f0406 0x18543c4878f0c82 0x17243c6409f800a) (w 0x15740f78a2c8b93 0x88410187f91232 0x9fc30a878919b6 0x190401d8949000a)))) (q (q (q (w 0x2f8400282030f1e 0x18543c482210e5a 0x7bc07385c883df 0x1bd401d82210e5a) (w 0x1413f86150f12 0x1e2432088690406 0x4243c780050c2a 0x35b43c540e78f0e)) (q (w 0x9240ba85ad1896 0x1bd418082d88213 0x24d20f7c6150f12 0x16b404f850b13fa) (w 0x18543c4874704fe 0x140f786d501ce 0xb9c1728a5a813f 0x7400d86ea81cf))) (q (q (w 0x9fe48a86f883df 0xc5c18a81a11ab1 0x8044a3819085b3 0xb964ae87088323) (w 0x4b2173c4411709 0x2e1438045c986fa 0x16f421a87988c2b 0x4143ba83870872)) (q (w 0x1c41c8813d08e2 0x16f41c28434870f 0x10443c4838587ce 0x32c08286e70f32) (w 0x16fc09f813d0eea 0x1b9a320c3fb0872 0x1a1e3da875b0552 0x1c0a358c4110dcd))))) (q (q (q (q (w 0x287c36146d581a2 0x7cc0d28591178e 0xb846a486e5032a 0x1143ad80cd05be) (w 0x4ec01386e70bba 0x41c1c2877483e7 0x4ec06581f30e42 0x1a4c1fd84390b7e)) (q (w 0x190435887890f32 0x1b9c21284710d0e 0x1f220f9c39108e6 0x10e41c2c775170a) (w 0x7cc08284710f32 0x11ca0f9c7a70722 0xdb42ef46418d62 0x1f04182877486db))) (q (q (w 0x2154381836d0d63 0xa4c0ca819b034a 0xfec3c480450eb6 0x1b0e4ce804486db) (w 0x1ac61fd86b10f11 0x1f2236dc5ad11b5 0x1ac436d8721102e 0x1d6c10182130dc6)) (q (w 0x1ac63818a6f008a 0x1c841c2c1070709 0x177c358831705c2 0x19041b68d490d86) (w 0x1a1c3498439008a 0x11cc21286710f32 0x10e41c2436d88e2 0xc5416f87210f32)))) (q (q (q (w 0x11c41b68045051a 0x7cc37386870d26 0x7ce3d383870722 0x1a421b6c3b30861) (w 0x13c21c2c7cf0882 0x15c4513438783b6 0x10de1d984368863 0x1fba278c3fd1491)) (q (w 0x28c3eb46419196 0x1a1e2f185e10fa2 0x1ac618a825705b1 0x572371c3fb1591) (w 0x1f9c3f7415d8fc6 0x19dc2cc86728deb 0x19ce2b780608b33 0x14245e5472d8fde))) (q (q (w 0x1dfe3688a488ecf 0x1143f782fb1121 0x1e36339885a8f0b 0x13a645184e90f4d) (w 0x176003805d1b95 0x1fba3e5c2210511 0x87c18c47d18aca 0x1dde40487768faf)) (q (w 0x1daa35fc5670d7d 0x22a438b41c98392 0x1d0c19f47e78da2 0x32e23fcc3a50ede) (w 0x107c14c47fb9946 0xaac2ad8a8509c2 0xaae0b781750a12 0x107e0bb891d03ad)))))) (q (q (q (q (q (w 0x1c0a426c1df0eb5 0x41421a48698bee 0x22a64b6859490e7 0x1dd2455c23b1781) (w 0x178436347db8fb6 0x1f62304c6091197 0x17843bc46878d0e 0x236e1138c6e8fb3)) (q (w 0x37b2474c2210631 0x117a465c2df1196 0x123c0e848fd8722 0x8ac148831083a3) (w 0x24266798790920b 0x21dc10c859b18d5 0x166c427491b83c2 0x1024728491d8c4a))) (q (q (w 0x42628581089267 0x371a3fcc39f0ff1 0x143403f49358a12 0xbfe00982fe80ff) (w 0x1842372c6e50089 0xc043994611837a 0x17be2f788c28e67 0xe3220fc1df083d)) (q (w 0xbec411438d89f2 0x576144815c9047 0x274a02ec16f00b9 0x39044b348c39c82) (w 0x251e71e8a1c926f 0x2c9a4a4cca315d9 0x2fdc65749679c7a 0xd0e1a18cae92d3)))) (q (q (q (w 0xbba24cc50b0931 0x742ec42ef8352 0x25de2b785a28bb3 0x62a0bdc17b0b99) (w 0xc9c273418b8ad2 0xf9e2b783e689cf 0xaaa2b4c5f31259 0x17a429a42ab83be)) (q (w 0x15671e80548a6b 0x1ff22e6c5ad143d 0x5bc0e742fb85f6 0xc1e00e8306839f) (w 0x18b2372c6e50dcd 0x13ec411462d83be 0x208e46580448ffb 0x2ac235fc5e90d7d))) (q (q (w 0x142431848cb8bc2 0x18160ef86048c63 0x283a0e7c215039d 0xaac60542159122) (w 0x1892155c6e10d2a 0x24b608a888b0b4e 0x16a63aa85a90e19 0x1d2e3a585a70ead)) (q (w 0x7a24c2c53d07dd 0x17843cf498980ee 0x1784328498b8f3a 0x251418b49938ca6) (w 0x76c55049458426 0x1b6435e499783b2 0x89c18b81db1b9e 0x1c942f08726933f))))) (q (q (q (q (w 0x12dc2f086969343 0x36b225bc98b020e 0x1dc32649af8092 0x1a642f186929373) (w 0x1f1c03b8df2937f 0x1e3e2f186530f1e 0x7cc3c48ddd0f81 0x28924e3c78f0c9a)) (q (w 0x1c5a4e7c41100aa 0x66c0cc49d39c1e 0x25fc324419b831e 0xf04125854e92ff) (w 0x14e029832493ab 0x1e7a4ecc1cd03f5 0x4440e449df964a 0x20a641487c68393))) (q (q (w 0x158a327c64f0705 0x15d438e43d987b2 0x10ec3bd49e18dd6 0x1bcc5df866293c7) (w 0x19fc16d872693d3 0x278c3b448b5916a 0x1e4c2d387b093c7 0x145c1ca8da293d7)) (q (w 0x22442f345178a36 0x179e0a884688a37 0x169638785a50eb9 0x13461eb87e309a1) (w 0x1a2c39881490c89 0xe54395475d9c5a 0xf5c08949f18e72 0x27ce1ca84628227)))) (q (q (q (w 0x27ee06b801f027d 0x11a24fec55b067d 0x96c09549ff89d2 0x26a43e8425b8582) (w 0x309c4b58ce08fa3 0x16242a64a0194fe 0x282e1218a0a940f 0x16ba461c5dd1185)) (q (w 0x13445774a0f8006 0x152268c4bb0a12 0x13d438f4a118822 0x41c21a4a178e42) (w 0x40413080fc9433 0x286e1b885ea8203 0x4b250ec39108e9 0xe645d84a1f8156))) (q (q (w 0xd240c2849a9457 0x19420c2c5c10b7e 0x2bc21a4c7ab02aa 0x92416c449b8a62) (w 0xb162d682c5058e 0x1a523d5c28d0569 0x65a516c6e106f6 0x10341f941978afe)) (q (w 0x22b4384457f877a 0x24d46b248ad8cee 0x6cc65a87ee945f 0x19a40a6865e9467) (w 0x5143454a358caa 0x1c7c23c871c946f 0x28e65a3847088f3 0x2d3c5f580d31675))))))) (q (q (q (q (q (q (w 0x1a9a51dc3b5198e 0x34da520c13b0216 0xb7c5ad4a4585be 0xade04282b69497) (w 0x4c20c5c59d0315 0x3c02d80c704ca 0x294e1cb85e6949b 0x1a3a52cc3cf01f9)) (q (w 0xbb2530c7c705b6 0x342c3d64a639182 0x2962532c7170f4e 0x17943e74a5987aa) (w 0x1c5b9886c94cf 0x1fd40e681c5181a 0x142c44f82211742 0x328c05d847290db))) (q (q (w 0x1cee1fd873a8177 0x17b228cc5650a31 0x13fc34240018002 0x29a641786988bdb) (w 0x1a5a536c4fb0959 0x13d434845198a32 0x187228cc51914df 0x11ba53ac0df01ba)) (q (w 0x286c3e64a778006 0x42c30e4a1b8e4a 0x286c3bc4a79821a 0x37c7108a7917d2) (w 0x35a409e813f020a 0x15dc04f8d750ad6 0x19441cc82f69437 0x2f0c7198aac94f3)))) (q (q (q (w 0x27c2b880611436 0x29f640a85090aee 0x2a2e2df89f71229 0x1d8454589611139) (w 0x1843bc80030f72 0x15ac2bb809f0ae2 0x2a3608288349517 0x27dc0a884350cea)) (q (w 0x171c5458961113a 0xdc400187b90ec2 0x27c2b880610ef2 0x35a42b587cd0aee) (w 0xfe41a0838e93ef 0x1e453a861d0782 0x29f44fb865114eb 0x1de41b880710b9e))) (q (q (w 0x27c2b880611436 0x35a42b587cd0aee 0x173c03e8a7493ef 0x286c3bc837100e2) (w 0x15dc04f857100c2 0x29d62b58d690f9a 0x1de44fb87d314f2 0x35a43e68a1b00e2)) (q (w 0x13a253cc56b0b9e 0x322253ec391144a 0x54400c4a8b90ce 0x2a3e06e80df18ce) (w 0x173c2888a7d0715 0x15dc04f800314f2 0x270a53ec57100c2 0x105419f8a030336))))) (q (q (q (q (w 0x207c0ef83b106f6 0x11dc4cd437b8a12 0x1cc45dd84628763 0x29541c886330b7e) (w 0x138413a84d309b6 0x173c62682210a72 0xfec2b880610b8e 0x80c2bb809f0822)) (q (w 0x292269c47706e2 0xec62e984d30762 0x129c58a802f027d 0x142425d83b10952) (w 0x194c05c85e68763 0x22b439f40b98b7e 0x19dc3d680b90462 0x106420883fb0762))) (q (q (w 0x27dc2bb809f0406 0x224c52e87368173 0x89c63543b18f4a 0x1f3c1d88935119e) (w 0x106420883fb0172 0x15c403089f70976 0x30ea05cc577013e 0xec6101872f1332)) (q (w 0x24d4467822717c9 0x2e43c8879f0762 0x27dc25d84190822 0x15dc04f857100c2) (w 0x24d446788da8173 0x54c52e43b18976 0x1da43bd83b10e56 0x10441fd876b0cc6)))) (q (q (q (w 0x28b420a43b18832 0x77c1d8876f09a7 0x2e414484d28763 0x1842bb809f0762) (w 0x27dc0ef85090ae2 0x2af429c8c4c8173 0x28b4168833f06f6 0xdee0ef86e10d2a)) (q (w 0xcfc1ac89851579 0x20ea1acc5091502 0x28c4517853d0696 0x339c0d084bb1232) (w 0x18c410b8bde8763 0x14240d083b10952 0x328c25d891919ce 0xec440c837a8763))) (q (q (w 0x2e45428a311946 0x27c4fb81df0976 0x14242b880610aee 0x2a141ac8a308173) (w 0x14241448a2d082a 0x1d9a1acc4bb03be 0x15321bdcbdf1706 0x27a1d8c59315f6)) (q (w 0x15c403085770006 0x156c1d883f28953 0x2c042ca44d3877a 0x23646c844c7898e) (w 0x1cd413a828f059e 0x323c2ae89070b26 0x28943d185d3098e 0x1843e38577013e)))))) (q (q (q (q (q (w 0x15d440a84a90ae2 0x10ec48f44c78172 0xf3405783b309b2 0x1f1c26385dd1896) (w 0xa8c2b880610b8e 0x27c51287a30ee2 0x2e440a84a90aee 0x2a744c640af8aea)) (q (w 0x1484524868f02a2 0x1dc42df84d90876 0x1f1c20c8d9107f6 0x15d440a8577013e) (w 0x1cea263c0b9079a 0x2bc3e384d90876 0x15dc04f8a250f46 0x15d405c88150952))) (q (q (w 0x51c54e868e8ab7 0x156c2f3c151131a 0x1e8c05784191b22 0x12a42bb809f144a) (w 0x2be2ba80b9102a 0x27c51284c70f45 0x2e440a84a90aee 0x179c6c844c78aea)) (q (w 0x2baa2adc8150aea 0x9ac30545e7844e 0x192434783a713de 0x179c39a8155029a) (w 0x15d422e855b01b2 0x15c40308577013e 0x28943d184c7102a 0x20542548577013e)))) (q (q (q (w 0xe9e05785750172 0x136421d8a8d0865 0x171c20c834b0766 0x15dc04f8a250f46) (w 0x15d440a84a90f8e 0x16fc24244c78172 0xe9c2ba87c70ba6 0xe9e05c84c71b22)) (q (w 0x1dc421d8b850799 0x15dc04f8a250f46 0x15d440a84a90f8e 0x2a246fa44858172) (w 0xe9c39a8227090a 0x2bc05c857509b2 0xe9e1de8946815f 0x1216208883f0746))) (q (q (w 0xe9e19a840b074d 0x323a0dbc1b7128d 0x1cd448386ab0bce 0x1842ba81550ab6) (w 0x10ec23388150ae2 0x1e8c1c885bf0f8e 0xe9c168897f090a 0x27c2b88061102a)) (q (w 0x1d4c3d780af0aee 0x11a2254c0b90aea 0x12a41fd84190ab6 0x12143d183910b7e) (w 0x15d43d78753015e 0x15c403080b9102a 0x2e426c8577013e 0x15dc53b809e815f))))) (q (q (q (q (w 0x4ca242c57100c2 0x323c14a81d5018e 0x12a618b894d062a 0x171c2df88c70e69) (w 0x154426c843b0aea 0x25341758c8e898f 0xe9c22e84c70952 0x15dc04f80030f8e)) (q (w 0x15742ba84850f46 0x131e40a857100c2 0x154426385230b6d 0x10ec15185c70b7e) (w 0x1f1c26c84850f46 0x17dc1e644c78aea 0x20ac15185750a46 0x148e26c843b015e))) (q (q (w 0x259c17583c10951 0x241c4da858f191e 0x30f430544a9874e 0x117406c864913de) (w 0x12a439a898d02aa 0x12143d184c70a46 0x15dc04f80030f8e 0x15d440a857100c2)) (q (w 0x12143d1843b15c6 0x1364057882b0f8e 0x1362242c5750ee2 0x20ac1ca83fb140a) (w 0x1e8c2df8771015e 0x27c40a84850822 0x121641485750aee 0x184a254c5bf08cd)))) (q (q (q (w 0x37406f86ad1592 0xe0c42b84ec898f 0x1e40248415075e 0x283c02984c70026) (w 0x2a1a263c41107f6 0x59406388550006 0x152c12e855d0b16 0x102c20c80e9098e)) (q (w 0x131e06e80df07d6 0x1dfa291cbd310a9 0x162c291455b8b7e 0x594467824d0a96) (w 0xfac2ef825d093a 0x121426380dd01be 0x18415180af14f2 0x9762bb809f0ae2))) (q (q (w 0xfec263c5bf13fd 0x27c53c8411015e 0x281c25345238aee 0x148c666877e8a97) (w 0x10441fd85bf02ca 0x27c53c80dd01be 0x87c4ff45238aee 0x152c261858d0fca)) (q (w 0x177429184a71752 0x2bc2b585bf04ba 0x121453c841107f6 0xfb41f5857100c2) (w 0x15dc04f80dd01be 0x1244126854c84bb 0x37412e81790916 0x1842bb809f07d6)))))))) (q (q (q (q (q (q (w 0x1ed212ec2a30ae2 0x57a253c76f1592 0xfa42ee84af1786 0x42c126854d0a92) (w 0x223c09d813f021a 0xf04059854c87d3 0x4ec09f804f0232 0x97415183e90987)) (q (w 0x27c2b88061090a 0x2541d743e98aee 0xbac09284ed0706 0x4fc18a831900a6) (w 0xfa42c5855b0276 0xc44784150822 0x97405783fb094e 0x1842bb809f14f2))) (q (q (w 0x283426140538ae2 0x29e415180530aba 0x27c2b8806104ba 0x150c2ef40538aee) (w 0xe0e24f849d07f2 0x21a1d7c3fb0ab5 0x2da409d813f021a 0x24ac1a883af10ce)) (q (w 0x10442a1853907f2 0x29e412e80530706 0x27c2b88061090a 0x1ac4c343e98aee) (w 0x14f4063892b0efe 0x177c25183f90782 0xc1c188cf07d2 0x223c029848b082a)))) (q (q (q (w 0x15c403085bf04ba 0x106420883fb090a 0x15dc04f8a790816 0x29e420883ae80a7) (w 0x131a035c577013e 0xfec4f780c7815e 0x27c53c806b0822 0x193a12ec5230aee)) (q (w 0x31c033807d03ba 0xfec05785bf02ca 0xc94001806b0822 0xca4245841504ba) (w 0x27c2b8806114f2 0x76c32741dd8aee 0x4b409880bf05da 0xa8c2df80c700ce))) (q (q (w 0xc029841107f6 0x1ac085825d064a 0x29e4194848b082a 0x1842bb809f03ba) (w 0x2044ff406b8ae2 0x504085855a817f 0x37453c841107f6 0x16fc05f8577013e)) (q (w 0x29e420883fb015e 0x310a05fc577013e 0x1ad4353884f059e 0x31c66686130c4a) (w 0x2bc15280bf0ab6 0x29e420883fb090a 0x1ac0298577013e 0x184c68586a6817f))))) (q (q (q (q (w 0xbc47b80c7909e 0xbe6668a9f1752 0xf040858a1f0a9d 0x155420a80c700ce) (w 0x17742228ccd153e 0x184001855b005e 0x121405782a30ae2 0x29e420c841107f6)) (q (w 0x1ac0298577013e 0x27fc2e980bf014a 0x10441fd80af0b7e 0xbe2bb809f14f2) (w 0x2943b58c770f59 0x1e9405787a70ba6 0x29e4208802f0f22 0x4fa029c577013e))) (q (q (w 0x1ae0408ccd170e 0x2e8c3988a0d1515 0x26b4345806b0c8a 0xa9426087ad0d96) (w 0x16fc3c880530a1a 0x1d3405787a7090a 0x15dc04f8a790822 0x28843d34053805e)) (q (w 0x14c3d28c79015e 0x27c53c84110f5a 0x2562017c02f0aee 0x1dac4ed86d100d6) (w 0x1e9439887910f4e 0x1cba029c50d0f5a 0xdc453e40bf9b6e 0x1ad40388081018f)))) (q (q (q (w 0x2f4c617412d974a 0x1454096808315c6 0x184017845d1406 0x15dc04f850d0ae2) (w 0x23fc3424131890a 0x2bc2df84e9199a 0x7744728ba483bb 0x4c44f184a90736)) (q (w 0x1174501851509ba 0x184242850d005e 0x11842bb809f0ae2 0x6f425082008263) (w 0x15742fe817b1076 0xfcc1f783b10696 0x20c65184c10a1a 0x6f648385fc82f7))) (q (q (w 0x1dd41b8836d02f5 0x4c43cc86130876 0x117450180af0b8e 0x27c2b880610546) (w 0x29e401784850aee 0x35145e986988263 0x1e7c42788430ef6 0x280c05781310faa)) (q (w 0xbc24281e108ba 0x15c40308577013e 0x353c57187728263 0x4c605781310f92) (w 0x20c0de890100a5 0xcfc26080af1406 0x2b0c65182a309a6 0xecc09885150a1a)))))) (q (q (q (q (q (w 0x15dc04f857100c2 0x14e0178a79090a 0x4b6312812d0d59 0x280c22e850d00a6) (w 0x184242802f0a2a 0x14e2bb809f0ae2 0x2bc02989010f4d 0x328c15184d3067e)) (q (w 0x121453c850d1586 0x15dc04f802f0a2a 0x14e098857100c2 0x14c0bd812d0c25) (w 0x1454501845d0a1a 0x12140578a79005e 0x27c2b880610546 0x20f41f740538aee))) (q (q (w 0x14c5f985430a72 0x184017848514f2 0x14e2bb809f0ae2 0x306a02ec07900b9) (w 0x21a4380412d8036 0x5ee2fb87208263 0x163a0dec86717fd 0x7762378c4f07ba)) (q (w 0x37a438f897302f5 0xc5c0ee896d0596 0xa345f188670426 0x1c6c0968a570526) (w 0x5ea100c01d0e1e 0x77420d820115a6 0x37a438f870f0e36 0xc5c165801d10ce)))) (q (q (q (w 0xa4c1468be30426 0x12620bdc12d14ae 0x25120eec1cd15ce 0x77458581130a1a) (w 0x2404239846f189e 0xc5c36c817b0b1a 0xa345f1821310ce 0x44e0968a570526)) (q (w 0x27d439081dd062d 0x84c38f8caf0962 0x295c149828d17c6 0x740898717025a) (w 0x8062858cd482f7 0x5ec10089f30e41 0x44c38b843b1b92 0x11fc34d828d17c6))) (q (q (w 0x7452b85c50526 0x2152089c12d195e 0x4b452b81751bf2 0x38045f1417b8226) (w 0x97662a83148403 0x7409681130e3e 0x5ec1008a0d1bd2 0x44c52b812d003a)) (q (w 0x142c6a6889e854b 0x7415287210442 0xa96089812d14ae 0x972192c4bb10d9) (w 0x5ec1008a0d1bd2 0x44c15283250e42 0x7438f8a57025a 0x5ee18c812c8227))))) (q (q (w 0x80c10f89690c71 0x295c096817b0403 0x1c820bdc01d0e3e 0x4b452b817b11d2) (w 0x253c606417b803a 0x97613a82210a16 0x14343508995053d 0x34438983430e3a)) (q (w 0x11fc04f86eb0cba 0x4b434d8a57003a 0x1c84100817b0226 0x1a6c150871304ba) (w 0x44c392817b08fe 0x174c2e2801d0e3e 0x6c089ca57025a 0x2f7)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,21270122686145945190439363693699784736),(1,16309264599),(2,14362820694),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(13,1531967),(14,516155),(23,977346544041123872),(25,69823398930376540992635015),(26,136127569817955574348880391086603411529738),(27,102265051635847),(29,14362001441),(34,1572993),(38,792727552393306248),(41,788195359691563040),(42,1035949424827359432),(43,53199082445646305766228104),(44,8486078801736825815087),(46,792728652374745227),(48,16241320050),(53,71939019240816676516798598),(54,66498447197157976588845200),(55,534852967607865303783185719431),(57,9150454358653925695640),(58,64684394240824845022716050),(63,1040428282691068039),(70,3914970573366998548740554527744143),(71,4624926718783162830414067023356047),(72,75264487676546081145290905),(73,114910240563337),(79,1753174),(81,1121528813466951794),(82,11677450286),(83,8117274542246364078220),(87,132499137585207),(92,1085494511775735863),(93,9187491977385200500881),(95,58033051536480717282738208),(98,15369765085),(99,356562701026769150240463708174),(100,65289816381322892860866696),(102,1126006572088516762),(103,702645114417717281),(114,74959156848846727807688736),(115,589328374445270574476238848157),(116,106115355795602),(128,972877035583225992),(132,1094507216642728117),(136,16107962497),(137,102262970736703),(142,648561780674912271),(143,14362271850),(148,9224462011331243352234),(150,1572927),(151,132506252443793),(152,1080932636220162102),(173,1080966725309087856),(174,8892402621749917139120),(175,873790146729820294),(176,873792345753075846),(177,873796743799586950),(178,124804368777350),(179,4827785482278861670435830018285590),(180,873791246241448070),(181,873793445264703622),(182,873797843311214726),(189,8389353535),(194,4759723895660592160775),(195,118209245290641),(197,37783396470472290853380158),(199,95668787273862),(200,8781686103218718883974),(201,126455515504774),(202,136902151110825),(203,13282191719156867989543),(204,132506654736553),(205,1085494515467608198),(211,58337570689430827004280978),(213,106114617516185),(215,2170465435547780508135207559380998),(216,1121530462734917785),(219,1035946675981140177),(220,1008911880116879393),(222,58337533795945429102469178),(224,8855446047466539458593),(225,95669055742090),(226,102266125508746),(227,102266259726474),(228,1080987063790862398),(231,71937543406702542388838534),(232,130304208887976),(235,1121528813870252205),(238,75264524651096822968082605),(239,136905372786883),(242,580990743364321294),(243,1089998668676251814),(247,516150),(249,1080934836585889873),(251,10201554968),(258,122105197422654854925770786),(259,9187505493131415617730),(263,1013422628717961364),(266,1116998268892332096),(279,581008337698111502),(282,8855301948225745174700),(286,562982392705753130),(288,2028404386284037923462673126735878),(294,102266662445202),(295,133053390684339),(296,133052988022930),(298,15436013646),(301,56826413419416140163268748),(308,74962256122560483270262928),(309,118761685377159),(310,9150454357554413928600),(319,67704568679276703480283153),(322,70376663924798),(323,4612231017210392829981),(324,132507124932784),(331,1121523315305160857),(334,37783101309056311812956207),(336,136351858401432),(339,126452159406151),(340,9187505493131415535773),(341,75264598474125005643186321),(342,549472143847800858),(343,698125016411553834),(346,106115422945461),(347,1071983716719779975),(351,481935743771099215),(354,8966144546653372637338),(360,8892357580805304238225),(361,12550643847),(363,123617277192009961460531234),(364,1026926830530494635),(366,702640711069343769),(370,508965587134103600),(371,4612167953620597448730),(375,1085489020191318185),(376,16644833409),(379,4058765631409378418702),(381,72541305137525238052282400),(382,7084252339176946802713),(383,1071953480082743435),(386,38991658108215576318369817),(387,5755960647487771312176),(389,3578961118364319481888),(405,990898032504709268),(419,11745337483),(420,9150593946049359388705),(421,118761685926041),(423,1080980472493310064),(425,8781690634858845749382),(426,126457260597382),(428,9187573055923462791344),(429,6826088037025628405894),(431,126457192980614),(432,136905439715529),(436,594277717488507509180875276428),(439,14429692051),(441,8412728724089973784721),(442,1117024664621220008),(445,75264524642111064458494120),(449,8966167085544847892630),(450,85769021268059),(451,15906611389),(452,941312800562167878),(453,495439944778072078),(454,508950193299922958),(455,495439394686681102),(457,12013748371),(467,1121529913314828501),(474,11745280145),(476,1080987619922960528),(477,72846193360510446021918877),(481,8929260078351202803912),(482,9224466535823403532434),(483,133055135768722),(486,15436013674),(492,136355885293748),(493,71938244396500788295458962),(495,1080969474154692667),(497,136352327991353),(498,616566079062971041391935086764),(499,517962341498273814),(504,6789199049178161004692),(511,4169401057656271274009),(512,9224241334398605303962),(522,9187505488733838868674),(526,8892357587952868016281),(527,9187573055923462873261),(531,9187505488733100589209),(533,8265118743802924302488),(535,16644980855),(536,4722915985253485469751),(537,549489738181656602),(538,549489738181591066),(539,950326597691981850),(543,16643981423),(546,137455262523578),(550,123160135016604),(551,15034196124),(552,1015919),(554,563003285842886688),(555,20771641885501191638727450233615540258),(556,4501537040870077489214),(557,4243233072696968011855),(558,133605160050835),(559,463918595744325646),(561,576514084792107088),(562,72846562295391919676080304),(563,576514084792041504),(564,576514084523606048),(572,1035930176594927674),(573,118211795427475),(574,508960090112598033),(576,1982691),(577,125903880405126),(578,126451823632439),(579,44131105699797613446176793),(580,106115490029747),(586,1121523315305357481),(587,8412728728488221622417),(588,8892380108696830992554),(589,1121528812863561843),(598,563016481593212990),(602,12550545547),(603,1116978478152376347),(604,4722929497701635416126),(606,132506655137993),(609,73753441132043928268406934),(612,4722915982503162921015),(613,1117020816129196200),(614,12885811264),(616,616567288468577162365918314690),(618,4612235524110300332094),(620,15436013658),(624,1121530463808970936),(625,118761685950611),(627,75264524628593670587252920),(628,131956428898385),(629,5050916750649931939555749536530626),(631,102266997989522),(632,4722911471757045719072),(649,309521584070648515997811310680),(650,14497112150),(651,72540272052327858140094512),(652,74959156763271189135605788),(653,864758206584176704),(654,4722911481653858361406),(655,8781695141208057888968),(656,4612167953620597694493),(661,123709488234649),(666,4464621029225822289967),(667,309521886523486868736377020466),(672,1080962878159519873),(674,5050916748228279694518374927654944),(682,136904567160984),(683,56220806559240034921603098),(684,563003285104230429),(687,1121515068766822581),(688,134706416476340),(689,136355885252788),(692,4169401045560368422944),(700,123314861355260900778098742),(702,37783396511001936975593504),(703,1094492921246458006),(704,4501523517975896342554),(705,4722915986902551609391),(707,864790096045735999),(716,133051108515864),(720,12483256435),(721,4722897970854976249918),(722,133053994713211),(724,12483256387),(729,4612235521361185693788),(733,1126033512673812693),(737,75264524673637914204881096),(740,8117508757464802345108),(741,16107036751),(742,73449401720558119835222150),(744,1130473883133919294),(746,563003285641371677),(748,3947959048583220944910),(749,495445992158969870),(757,414381198463688730),(758,85769356927004),(759,508960090381090833),(760,4169450602749730758703),(762,6862891440529069260833),(763,563012083009683516),(764,14315123789751604543522),(765,9187505493130475708561),(767,846779546363838618),(768,3187043),(769,11745312907),(770,75264524673637914204905686),(771,4722929497701635285054),(772,1116991675178483841),(773,1035908187906162790),(774,12550791307),(775,14942313105852063088706),(776,132502896615563),(777,1080944184179867760),(778,414381198799192090),(779,846763051541749900),(780,8412584596254762442891),(781,702641815480746012),(782,1116972981198831736),(783,9187505493132220842129),(784,563014832191529019),(786,80273610948714),(787,576525630670594095),(788,1884387),(789,16040878255),(790,9261387053816064991401),(792,1121528813870399662),(794,869294244422115472),(800,8928800659505855479870),(811,684627416971264024),(825,16241320023),(828,702593981087080474),(829,132504104698031),(835,133056007512178),(842,1121528813870252208),(846,4722875446807511826479),(848,1071958978312134825),(849,16643973226),(850,549504033309073455),(851,864771402066083904),(852,508960089509019662),(854,80273610948686),(855,1008885488482263073),(856,1026926830530486443),(857,4722915988552020377655),(858,80273610948698),(859,1008886590141939808),(860,14429937811),(861,436896997308817433),(862,74962293209714411527741616),(863,549505682576826430),(864,8892357587951122882713),(865,12349448321),(866,85767141990461),(867,98967590600828),(869,131956428611680),(872,15033663581),(873,12550561934),(874,1080925489058750487),(876,15101141148),(877,75868655510506361046114478),(879,4612122903329330561053),(880,1121528814205984944),(881,977343248056573984),(882,131953811882113),(883,16644964481),(890,72544035462848368971006014),(898,4722915986902954262575),(913,16241279039),(918,8928800659505318387774),(921,463901001410535466),(930,75264524628598619060584605),(933,1597563),(942,1008911880117420065),(947,1121528813870399654),(950,1116998823077904536),(955,1035930177467498558),(958,136904768463029),(960,123708548259985),(962,864758206584176687),(965,9224218816401005461676),(966,1089941485950525502),(967,69521130482893997658988591),(970,133049564938337),(973,4722915986900672561199),(981,136902151200949),(987,72844901764127625510502540),(993,37887480772766443021092091777892057224),(997,1085498367449505967),(1000,8928800658955898306622),(1003,106115221545105),(1004,136348099911758),(1005,16107184206),(1006,8855446057364291846193),(1007,1080969473349263407),(1008,1040450275608043655),(1009,1026942225639678146),(1011,123157785837664),(1012,4722659247634904252433),(1013,35667370426252419142180911),(1014,4612122903329330561056),(1015,576527830432464958),(1016,66498631664601462463430801),(1017,8412692696941886718105),(1018,8781686103768810471592),(1019,576525630872182843),(1020,1013426478417846350),(1021,9187491977384999534737),(1022,508942495175229478),(1023,1080949679992873053),(1024,10268819591),(1025,14564376787),(1026,133055336538247),(1027,44131105699797614385815567),(1028,1523835),(1029,7084387429022752432142),(1030,16108011631),(1031,8892326053407815499945),(1032,16643973207),(1033,16644751479),(1034,16644882551),(1035,481917598943272974),(1037,1121524407836917814),(1038,8965991420966902775942),(1040,968380584526274698),(1041,9150436343705391923329),(1042,118211527385238),(1043,68010047157495888950247560),(1044,15436054647),(1045,131956831346800),(1046,851266649557827642),(1047,563016481593065532),(1048,123709018415257),(1049,14429659278),(1050,14429667481),(1051,8389615670),(1052,84672663699510),(1055,8892357587952331268290),(1056,657604169670508590),(1057,657604169671082030),(1058,14429610126),(1059,132504104665257),(1060,132506252411081),(1061,12483256378),(1062,136904701403248),(1063,80273610948732),(1064,837749804301860922),(1065,837755852756664378),(1066,869296995013394588),(1068,118210050629785),(1069,1089941486487584830),(1070,64080595611984007657504902),(1071,16643973198),(1072,117660630048832),(1073,80273610948662),(1074,4722915986902954631230),(1075,106114617548957),(1077,14362312823),(1079,1121530462063755417),(1080,8855013683211016847407),(1081,698125018626482250),(1082,7121285487297299619964),(1083,869293696008290350),(1084,7121294494496553648182),(1085,990878239617589387),(1086,14832705692),(1087,123709622001783),(1088,102814606057614),(1089,10336018579),(1090,12550611091),(1091,137455262802098),(1092,9187573055923462873301),(1093,102814740168794),(1094,58032498107127562383130638),(1095,14430003350),(1096,12885426239),(1097,1008911879848673313),(1098,74962293209714411527602344),(1099,8154415755863763951803),(1100,126458870554720),(1101,136352327721024),(1102,136354475204704),(1104,9150548901257127247934),(1105,131951059804241),(1106,7932942210597533524001),(1107,1080959577744744497),(1108,75264192587205291147804856),(1109,806203161198420015),(1111,132504104698029),(1112,131951596937240),(1113,8154433764214355206280),(1114,102265050898493),(1115,72846193360509896266252482),(1116,85769021038653),(1117,105564794118208),(1118,130857387450534),(1119,968379483135492160),(1120,936852637952909448),(1121,1130536013192208592),(1122,1071953480082833553),(1124,74962293218737005958398120),(1125,563016481593196636),(1126,16711983288),(1127,1121529913448865973),(1128,16107552879),(1129,1007670),(1130,123152752181295),(1131,123156980162656),(1134,909366),(1135,4611978786491785805853),(1136,589328374592853540312551121049),(1137,517946946456313882),(1138,96217066496016),(1139,8892402601955956195497),(1140,132504104665263),(1141,136352328261805),(1142,4722929497701433720879),(1143,118761685803158),(1144,126449877377063),(1145,1121502422705283248),(1146,123),(1148,851282596570955932),(1149,4722915986902551748670),(1150,941308952808382478),(1152,15101264077),(1153,8322252826),(1154,869298093518168209),(1155,1121529912375124149),(1156,15033393248),(1157,55617118538808251510825103),(1158,557138306461838821665126088838),(1159,55616786497414924738887814),(1160,1116998267818156087),(1161,1121529363693240532),(1162,4722803382616336891921),(1163,44130884320831242423099418),(1164,9187573055923462799541),(1165,7121253957703338131579),(1166,80273610948731),(1168,6604465837232668205078),(1169,6161743979463638966294),(1170,1116976274834137143),(1171,1116994973847191595),(1172,35667111987164711735386134),(1174,842258351731556475),(1175,15033294944),(1176,9224214307853307166858),(1177,1013429227600052344),(1178,132506654875817),(1179,74962293218737005958660296),(1180,1116999922856960055),(1181,34156212967058508525740046),(1182,463901001410535438),(1183,62871522186868501603516555),(1184,5571448169104933314598),(1185,1117016417008984216),(1186,1071962825931726990),(1188,1121529363693281496),(1189,35666521691354353029759001),(1190,136903694753961),(1192,68009751991583457846370444),(1193,990895282651758619),(1194,1008889889078911009),(1195,1080943079768596527),(1197,1008911879311573025),(1198,563012083009585200),(1199,7084252354570109820987),(1200,8892357587952868188354),(1201,118211594215559),(1202,1008911879848984609),(1203,1049465171511795922),(1205,8412728726839155589314),(1206,9187505493132019597506),(1207,37783433413511580656353362),(1208,864770299802632225),(1210,909402),(1211,4722884457306039967806),(1212,12013715603),(1213,33248374904215516744073233),(1214,6825826766117115674646),(1215,126453501845520),(1216,563012083009781840),(1217,10335953035),(1220,33248374904214966652682257),(1221,16644055130),(1223,1085498366912733360),(1224,1204366),(1225,136349106577424),(1226,12953493680),(1227,72845455328593169156866193),(1230,12953518253),(1231,9150670551779152240813),(1232,136351925149754),(1233,15101296841),(1234,132504104689837),(1235,128108205899977),(1236,1982587),(1237,15034196169),(1238,4722929492202801815581),(1239,465519862226156918735029526667),(1240,4612217503663067455550),(1241,1040450275608019079),(1243,123709823754385),(1244,8855085735304879267855),(1245,37783433363963737209815095),(1246,4353697344013394558998),(1247,131951865372700),(1248,10335928343),(1250,1121520016703504534),(1251,594280739987465425948097765423),(1252,9187568541327712329912),(1253,563012083009732682),(1254,7674741834561635860620),(1255,9187514500331140153544),(1256,8412728726838417309849),(1257,8265006138415116664865),(1258,9224466535823470715027),(1259,549472143847866410),(1260,8781501456184088305830),(1262,16309403835),(1263,8322146379),(1264,126456320417850),(1266,900821639964467334),(1267,8892168412026620747834),(1268,5608319148050912501792),(1269,1876091),(1270,1026919683100868776),(1271,86321730297995),(1272,1080969470195408960),(1276,589328374592853540312551121064),(1277,10268778631),(1278,75264672270106851274195138),(1280,8412728725738234290321),(1281,127008090284167),(1284,14564352151),(1285,4612203982416274448413),(1286,136902151151773),(1288,9187514500331542864072),(1289,4722911482202070376473),(1290,563013731606028348),(1291,131953878491194),(1292,4501419935183594283037),(1293,136348972277815),(1294,123709823844433),(1297,616567892894588977933727752392),(1298,1121520017039089872),(1299,576527830432464955),(1300,4612235510914348630090),(1301,38689795687284129890050065),(1302,1121528813870227632),(1304,1121530463808970968),(1305,174245343525680983399072527048953515343919),(1306,8265006121922442043416),(1307,8264843959344669401113),(1308,8412728721890346549405),(1309,1085474174569488529),(1310,7449526319),(1311,9224489063168194805970),(1312,7084256871918599192640),(1313,4501523500931586908202),(1314,9224466517679649759386),(1315,6936818043812565958807),(1316,576514084792107040),(1317,9224466517679649759402),(1318,544757696146978173362172469387),(1319,15101239504),(1320,1126006022265520285),(1321,4722803380417313579025),(1322,1121528814205984976),(1323,1425471),(1324,959382729375531144),(1325,71939498793112749145948328),(1327,1117024664621359272),(1328,1035913683047817277),(1329,62871227020967617787732104),(1330,72543814155945083973001248),(1331,8657911905),(1332,5755929149780385038364),(1333,4722897966455654572094),(1334,4612231017211802140719),(1335,85769491177500),(1336,9187564043226448634064),(1337,16779190503),(1338,136349173604407),(1339,133605764038871),(1340,16643973175),(1341,117658080182418),(1342,43525720340166386731376654),(1343,123708816728209),(1345,8892199930625599651856),(1347,120956816359563),(1351,7932780074412939157537),(1352,8117522241875204046988),(1355,4612231017210325770269),(1359,14429593735),(1361,134706416525492),(1362,481935193277063238),(1364,8117544759873340907660),(1365,66498742345067553988214924),(1366,118211594018951),(1370,136902151209113),(1372,1089989871509602502),(1376,132504104698001),(1378,4612231017210325721117),(1379,8412683683694915371161),(1380,508960090113040416),(1381,136355885252797),(1382,9224462010780346433682),(1384,34760565381070958293868591),(1385,8892357587952868163778),(1388,133055337078985),(1389,810742502202146832),(1391,72846562074686396581355654),(1392,132504104665233),(1393,508960090381475872),(1395,1121528813870096557),(1397,136902151110809),(1399,75264561580636860640370904),(1400,1121529364297220297),(1405,102266997989527),(1406,4243215057748501389391),(1407,1228827),(1409,869298644482064438),(1410,103916332540050),(1416,7379494858986439647366),(1417,133055471313042),(1419,876498424257900584413914808362),(1421,517963990832963606),(1422,86321931640974),(1424,6936818046562083356826),(1425,131955691233424),(1428,86322065752118),(1429,1008923974476578905),(1432,1013428126947156118),(1434,68917073748281861346967709),(1438,4612231007314720849945),(1439,8781519470032237764750),(1440,810742502202245148),(1441,4722803379867624931353),(1443,8412728729037172129949),(1444,133606837903547),(1445,98967590600758),(1446,1126033512673779925),(1447,132502896590993),(1448,95665095827510),(1450,9187505475537685807239),(1452,12550643854),(1455,102814740168758),(1456,106114684625049),(1457,106114214731921),(1458,106115490029721),(1459,106115020071065),(1460,106114483200145),(1463,106115221594269),(1464,869298643206905910),(1466,1121529913046163637),(1467,1966191),(1469,133055739748507),(1470,4612194984014454849553),(1471,66498447057536491931697290),(1473,124806650757288),(1474,481935743771074586),(1476,869296444452053046),(1477,486447590205251631),(1481,4827785482278861670435830085640214),(1482,508942495779250208),(1485,8265109701964690702432),(1486,873796744135131270),(1487,8781487944834846253198),(1488,1121528814339752105),(1489,4612194960923368357905),(1490,71938244391981243870298246),(1491,118207634554970),(1492,8781690634857772073094),(1493,707145415577878634),(1494,14429569159),(1497,5608490317826732245016),(1500,1121502422503882858),(1503,4169256924873861890073),(1507,117657945956491),(1508,1035951066040360999),(1510,792729753094520974),(1512,7896044218850689089678),(1513,10537255051),(1514,12550643862),(1515,14362271834),(1518,8412584591307564245127),(1519,1026919682631073959),(1521,837768498281513023),(1522,98967590600794),(1523,118210855911559),(1525,11745304711),(1526,12482986047),(1527,6936818043812565958802),(1528,6494042137350315819142),(1529,16779108527),(1530,50033081278518),(1532,4612194984015260295197),(1533,1085473625149415478),(1534,53332555513885),(1535,837768498281513018),(1536,864790096045736000),(1538,9224489063168194584754),(1539,864787345521631296),(1540,1085464278964977830),(1542,1085498367650693292),(1544,873797845257437327),(1545,8892204438074592379026),(1546,864793943195304000),(1548,131947905556534),(1549,12886425663),(1550,1035945574924869696),(1551,1126002723596443818),(1553,67704015330998237478125615),(1554,869293696008462390),(1555,8412728725739174199490),(1557,15369683055),(1558,4624946526731039330177480918401192),(1561,1008891537675518010),(1563,9003105614084372316335),(1564,84122774093878),(1565,562985691509030944),(1566,10268844167),(1567,4612194984015260254237),(1569,4612194984015663161404),(1571,97318457401482),(1572,4612194984015327404061),(1574,16779190447),(1575,123709555376284),(1576,9224489063168194543794),(1579,136904768495797),(1580,4612194984014454988817),(1582,136903225057464),(1583,1121529363625943209),(1584,1013428676367556761),(1585,10201063448),(1586,136904298914000),(1587,118207634554904),(1588,810742502202212376),(1589,98967590600810),(1590,1026919682631098536),(1591,98967590600782),(1592,15435948079),(1595,37783101309053013278023727),(1598,136905372475561),(1599,8892375605650314870952),(1600,9187564043226314031272),(1603,102258205646891),(1604,1008905284121591904),(1605,702645114417979425),(1607,1035926881885814886),(1608,15436791927),(1613,74962366951659658565591218),(1616,972892429752672403),(1617,16711983320),(1619,909359),(1621,106115489980561),(1622,137455598461123),(1623,639039),(1625,106115489964177),(1634,10537345171),(1635,11745312913),(1638,10537279627),(1639,1126006572424061085),(1641,1121530462734844057),(1642,1085498367650832557),(1643,75264524673638464295927979),(1644,8892402629996791070865),(1647,10201456664),(1649,8412728726287990104209),(1651,1121528813870317752),(1652,963872585308897422),(1655,4612230989720387510304),(1656,71937949244078813296541831),(1660,1007694),(1662,1085491220020134033),(1663,9187564041576979857602),(1664,8412728728487013326993),(1665,4501523500931586908186),(1667,4722875449006535335984),(1668,136902151209141),(1673,16107036719),(1675,79171347521552),(1681,130857454854339),(1682,4612231007314721300512),(1684,123157785567328),(1686,689133765914607694),(1688,702640713217089569),(1689,16107135088),(1690,995412625906122888),(1695,1121515067156136117),(1697,9150395803062139101241),(1700,1080962878159519856),(1702,1085498367650799792),(1703,7114334301),(1704,12885909568),(1707,837755303000948879),(1708,1026919682966642856),(1709,8929251051358054056055),(1710,15436013683),(1715,869296444452053111),(1717,75566829870472521126871208),(1720,16107184225),(1721,12483256374),(1722,16644014199),(1729,136351925067834),(1730,9664684048),(1731,126452226809958),(1732,106115422855313),(1733,8855301930079440609313),(1734,102264782938136),(1735,136355548946544),(1736,126454038716440),(1739,54408008319310178454085665),(1740,869293696008462448),(1741,702623670786973728),(1742,136902151053457),(1743,54408008319293133406470192),(1744,79170877382671),(1746,702614873418506265),(1747,702645111263707169),(1748,684626314707836961),(1749,8855139800492855271457),(1752,131953878589552),(1753,4612194984015662809105),(1754,4612194984015662800913),(1755,4612194978517702271008),(1760,136355684073591),(1762,102262903267371),(1765,53198934853679317580349574),(1767,132504104575133),(1768,10537320587),(1769,1116971880478531599),(1771,4612194984014454841361),(1772,837748703783444496),(1773,102264246067216),(1774,3800421136337515962385),(1776,8264848490437457002592),(1778,74962256266689966742110352),(1781,95667579125894),(1784,8412728721890614984857),(1790,8264843975289668591663),(1791,1884271),(1798,7084337934513203847201),(1801,6862751798705594515488),(1804,102814740168732),(1805,105565599522880),(1807,837749804301860987),(1808,1116995522328051832),(1810,126456723005504),(1812,7084391982655930638369),(1813,47153494035810483368894497),(1818,47153494035810481221148689),(1821,136904567431383),(1822,14497276099),(1823,9187568551772603121808)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577049 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x80628589a51819 0x296a12ec8e1062d 0xc644ca89a50352 0x806100850b0512) (w 0xa3424c81dd05b1 0x142c14484bb07ca 0x6a46a641dd8632 0xc960bd87ee854b)) (q (w 0x1ea216ccd0905b1 0x31821a1c7950d0e 0x1194238436d884a 0x80611082008737) (w 0x297a1d7c4bb19ad 0xd0c32043b18822 0x1864d4872300c2 0x19da1a1c9af0279))) (q (q (w 0x15ac25c43e9895a 0x182205c5e909fe 0x102c32d44658fa2 0x177c28486710cee) (w 0x19bc33184110cea 0xfa4030440b98c6 0x104433a840b0b5a 0x318c331866f09fe)) (q (w 0x102e2208a1887d3 0x196a23fc5e111f5 0x363433b847f0ad6 0x19bc208867507d2) (w 0x19da1f4cc630cc6 0x19d4336856709aa 0xfa432e8d8d003a 0x1044337866309fe)))) (q (q (q (w 0x13fc00d87ee88ff 0xfa433685670cc6 0x1784337859b08fe 0xfa620886750cee) (w 0x8846a680731819 0x318c3f740738a16 0x166c33a85670bc2 0x19dc336866f09fa)) (q (w 0x22dc1de81b688ff 0xfa423743bd88da 0x1540018af08933 0x11fe23f83e90932) (w 0xfbc1e880031571 0x136c465449d88da 0x168a250c527093f 0x197c11086590a0e))) (q (q (w 0x15942f0817b152e 0x129c24f8894894f 0x2bbc33a84a1097e 0x1954333800300c2) (w 0x10e424e834d168e 0x142433b866b08da 0x19841f4847f0cc6 0xd04552866e88db)) (q (w 0x198c4b083d107de 0x198441f839107d2 0xfbe333846d0cd6 0x13d4236c5710fdd) (w 0x165c2d6866f00c2 0x318c1f7867117e6 0xa1223fc65b008a 0x19b46c884f7008a))))) (q (q (q (q (w 0x318c1f7867108fe 0x127653b806088ff 0xfa432d82850ae2 0x196427d804518c6) (w 0x11fe1f7867108fe 0x195416688e30939 0x196c09e8105021a 0xfa423f865d0cbe)) (q (w 0x11b62368060859b 0x196445385d90cdd 0x1c403c80830cc6 0x197432f83ef059a) (w 0x319c09d42cd88fe 0x2d41f9447f859a 0x319c09f449f8cae 0x9ac24f44a1859a))) (q (q (w 0xb34633847f0942 0x16cc33742cd87d2 0x19c403085990aa6 0x10e41f780030cee) (w 0x11fe1f4867508de 0x38fc1468d8918d1 0x24044a680031392 0xb341f783e908e6)) (q (w 0x11fe1f4846f08fe 0xeb224fc3e914ed 0x19da250c37915b2 0x280432a86671416) (w 0x127c03084990942 0x197432d86610cd6 0xfa423983ef08fe 0x1964280866e87df)))) (q (q (q (w 0x43c678865688ff 0x331c040813f015a 0x11fe279847f068e 0x1266086810b02c1) (w 0x195a24fc97700c1 0x129e6668a9f06de 0x1992254ca4d10f5 0x318c32d84a70992)) (q (w 0x28d40fb847f0be6 0x11fe4aa86690606 0x10f43318b850cdd 0x4f408286690cce) (w 0x12e654f865700f2 0x198c21a83710cdd 0x1ae432e8d8d020e 0x19a432a843d0972))) (q (q (w 0x9fc37944b98cce 0x1b54338427f8c6e 0x28c29889c8897f 0x1e942128045052a) (w 0x1e94212846f14ce 0x34404f44c194ce 0x1d1436c8a11137a 0x19bc3df818319fe)) (q (w 0x90c24084c10c62 0x7842df80a30a62 0x1e943d887570e02 0x3712260c7c914ce) (w 0x1c7c26089270bc2 0x2ee415a44c783c2 0x1f3463e89a518d6 0x1f2426387cf0bc2)))))) (q (q (q (q (q (w 0x178c3e744c7808a 0x17946e244c7898e 0x134e26381b30e2e 0x4f45e38027010d) (w 0x2b407044d58276 0x13b626a80371bd6 0x5cc27bc00312c1 0x16b45258609195a)) (q (w 0x148e02286e7134a 0x14e63b285e10ec1 0x150e0bc81730c11 0x37c4b18aad0065) (w 0x2dec48185e11c42 0x17741608937020a 0x10c18a8c1f04ae 0x8b411886091046))) (q (q (w 0x25841bf84390d7a 0x14e42a1896b107e 0x102437389a50a46 0x1142088413081e) (w 0xd9c4614033835a 0x2d9418a842d183e 0x11ac1eb804505be 0x1824116880e8087)) (q (w 0x11437389a50086 0x2c6c5f2404388d6 0x31f45fd8c6901a2 0x13521bfc0450146) (w 0x10b63ed837110e6 0x148e3cc81e10b7a 0x109421c84c70bc6 0x152e0d680330086)))) (q (q (q (w 0x156e3ea878f0fb5 0x8ac2a5842d0f3d 0xc64361837f0a82 0xfec26381e10b7a) (w 0x109421c8045013e 0x10b60d680330086 0x1a641bb80350ca5 0xaa44b68d8901a2)) (q (w 0x1d9438486c70cee 0xfec3dd87630f7a 0xa4c13a842508d6 0x2d24291454b808a) (w 0x21346cc86db0252 0x5640f0854b0bc6 0x10e404f84c7036a 0xcc021858d084a))) (q (q (w 0x114216830f035a 0x12fc01a89be8a97 0x1ecc3ac86710c9a 0xdfe4d2837e806b) (w 0x5641bb8449006a 0x27c1fd84c7036a 0x6b40198043084a 0x1146cc842d04ea)) (q (w 0xd41bf834e806b 0xf5c022809f07f6 0xcc0218421084a 0x36242ad4035835a) (w 0xd428885e30a82 0x11421682930a96 0xd60d680330086 0xb841c3852f0dc9))))) (q (q (q (q (w 0x10b42c68035062e 0xcc021846b008a 0x11402187ab035a 0x1f1201ac033035a) (w 0x10e3bc8dd308be 0x17843bd8ddd0f8d 0x264c36d80438086 0xe441d485250a72)) (q (w 0x11c41468c1f0dca 0x5d416f8995062a 0x264a0acc1e1008a 0x11c41c883a90086) (w 0x1b9c4d28609126a 0x323a021c045013e 0x2d2c31880d11252 0x16fc4d28b8318d2))) (q (q (w 0x10940f080450b8a 0xdfe49082c2836b 0x1c0c3ad84bf0db6 0xe1e13a85c50b7e) (w 0x19dc36d80d106fd 0xe1c2f187650e12 0xb846c487db138e 0x163414981b50a82)) (q (w 0x16fc13a8043084a 0x56423081e10b8a 0x114019809f006a 0xbdc3cf41b5835a) (w 0x178c32980770732 0xbdc3cc437f8b82 0x7cc32680770b82 0x150411587db06fe)))) (q (q (q (w 0x31ba1bfc04508c2 0x31a43188c8f060a 0xdfc63e8bfb1706 0xfec26381e1084a) (w 0xcc04f803502b2 0x6d418c86c3035a 0x8b43044305808a 0xc6436183050dce)) (q (w 0x27c01a8159036a 0xce0d680450066 0xafc01ac7d90ef5 0x262c2dd8061076e) (w 0x11cc237883f0872 0xc640d48c0d0bba 0x24d411685390c52 0x6d6022817318fa))) (q (q (w 0x16b44c5845b00c1 0x56418a8439183e 0x26943048823006a 0x2b446474159808a) (w 0xafe022828d1696 0x117a182c9c90089 0x323c03b8305143a 0xc5457082df15b6)) (q (w 0x14c402289a5057e 0x1eac637437f8146 0x14c4240863106fe 0x7840da81590146) (w 0x1144d284c7035a 0xc26841598066 0x6d628a8ca300aa 0x4a429286db036d))))))) (q (q (q (q (q (q (w 0x18244118995062a 0x4a629c8045134a 0xf44094893500a9 0x14e42a1883f0006) (w 0x11cc2378849036a 0x1144d28159013e 0x4a601981ad03c2 0x38fc4e48d890dc9)) (q (w 0x11cc480846f0006 0x5663738045013e 0xdfe32985e30c99 0x604122823f035d) (w 0x16fc138826f02fe 0x1d6425f823f8b8a 0x8fa1c3c5e30f66 0x1eec3b1867701a2))) (q (q (w 0x178c381423f870e 0xa5411f43878e12 0x18423789c904ea 0xe1c0ac86e7008a) (w 0x16fc4a58676847f 0x2ad41c381590b8a 0x1504361827505c2 0x1143738907129a)) (q (w 0x178c25f826e885b 0xb0c13a823b085a 0x150417086c3156a 0x8fc2d68907129a) (w 0x4a43738159070e 0x1142e285bf0066 0x6ba019c4c7035a 0x9dc13e8245030a)))) (q (q (q (w 0x16fc068827104e6 0x6cc38687190b8a 0x1dc47e41298306 0xc1431c871108ea) (w 0x197414a842515c2 0x28c29880450252 0x4a60d9871d1342 0x10444b088490369)) (q (w 0x18c423c8129013e 0x1c8405185310902 0x1c6c6e289a10bc6 0x7840198c870e1e) (w 0x1b1a019c4c70366 0x1eac094cc890bca 0x56602289a518fa 0xcc269811105e2))) (q (q (w 0x1d942f1875a8067 0x6be2d68060830b 0x8fe3d985e30f75 0x9163d185e50f8d) (w 0x4a2137cb4900c1 0x9de02282e105be 0x9f637c85e50e11 0x323a0f2c20303c9)) (q (w 0x182431883058e66 0x78412b8bfb1706 0x89c11682030066 0x1784383442d808a) (w 0x10b418a445b8e12 0xaf42ff442d808a 0x2bec4bc84ee857b 0x17044bd87da88bf))))) (q (q (q (q (w 0x1b94112837f0b8a 0xcc1018045062a 0xc5c022442d885a 0x1202216c42d08d7) (w 0x11e631884e10a7e 0x31745a385c9067d 0x10944a844bf8552 0x1f02263c7fb06e6)) (q (w 0x117a269c7c70bc6 0x65418c854105c2 0x117e3738259008a 0xce445444ef885a) (w 0x215405980ab097e 0x12fe12c8045160a 0x2534208842509a9 0xac437381e1008a))) (q (q (w 0x5cc11581a5097e 0x74c37381850a82 0x96402284ef061e 0xac41c944bf885a) (w 0x14c4127c24f04a2 0x12fc21682590146 0xb844eb89a08727 0xcc02285bd0c12)) (q (w 0x10b412c82cb0476 0x33f45bf44ef8726 0x28fc2dd8339169a 0x177415283188a4b) (w 0x2cc05b80ab0a4a 0x96458282f3001e 0x11449a862902de 0x9c27b80e08157)))) (q (q (q (w 0x92c5b0813b027a 0x14e421680ab0562 0x12fc02284ef02e6 0x10b412c824f0726) (w 0x182423c83048157 0xc3c0e9822d17f6 0x78402280ab0406 0x12fc21682590066)) (q (w 0x1c5c2f287268157 0x24d45738128816f 0x2da125c2f1008a 0xb2c11d85bd13ae) (w 0x2ac08882f102b2 0xbc2055c033085a 0x164a0acc04518fa 0x290a127c53b0856))) (q (q (w 0x250409d42598b7a 0xc6413a82ad020a 0x60c2e285bf0b7a 0xb2c0ac8277016e) (w 0xa96019827d008a 0x13141278a090985 0x1df448385490a9a 0x74c094826705d2)) (q (w 0x96403082a5061e 0x9f417880ab0066 0x124c31482cb008a 0x93e0ac8277016e) (w 0x241c2a6886f1005 0x964094806104ce 0x2dc12782950d86 0x124c314815904ee)))))) (q (q (q (q (q (w 0x9f417880ab0066 0x92a05bc2cb008a 0x2dc12284bb0efa 0x233c24040b785e2) (w 0x912125c4bb0c62 0x80c0f0824b0e66 0x2dc178828d0626 0x91613e8033008a)) (q (w 0x1140ac88af0251 0x301205bc245016e 0x232403081298bba 0x18244d081db04b2) (w 0xc64575899508b6 0x2ac019804516c2 0x56624986290596 0x6a403081291819))) (q (q (w 0x116c14f82a104b2 0x124c31480ab0066 0x4a629086f28157 0x1c245b8867d0dee) (w 0x28c14984c104b2 0x2dc28880330156 0x2ae12f80450596 0x33fc36c8a1109d9)) (q (w 0x1c6c1498bff05d6 0x97c05589a10e1e 0x124c05b81e1008a 0x566022831902b2) (w 0x60c0f4807718dd 0x17041498b0315b6 0xc6416f82e10b8a 0x566022803302b2)))) (q (q (q (w 0x264c0c189890069 0x17142e0815908b6 0x17843e241598066 0x208c49a82458f8e) (w 0x18c2125c04505c2 0x92c63e8c8f1706 0x92e02282e105be 0x18c438e8a430dfd)) (q (w 0x16f405185310902 0x56412582cb0066 0xab2127c1e1016e 0x9664d085bd096e) (w 0x96417482eb0c11 0x92c1278245126a 0xcc0f0804502b2 0x2ac3e341598596))) (q (q (w 0x20b4363893516c2 0xc644ca830305d6 0x25840214245808a 0x2dc0b782ef05e6) (w 0x10c4cf86088087 0x1b1a125c0b7008a 0x92c5758c7d132e 0x1d944ca8319048a)) (q (w 0x5641d480450f7a 0x319404f4245816e 0x1a5418c8c6f057e 0x1143048c6b0146) (w 0x112125c0b70752 0x2bac265424f932a 0x3364297836b0a12 0x92c0ed89971182))))) (q (q (q (q (w 0x56412783a9008a 0x14e4021424b816e 0xea4022831918fa 0x5cc05b8159049e) (w 0x2ac39240438496 0xc6463e8b610f8a 0x92c49a82450bc2 0x11ac022804305c6)) (q (w 0x1a3c29087708087 0x1efc38e831505d2 0x8b4647828d0f8e 0x12043188043044e) (w 0x11405b80a30a62 0xa3447882b503c2 0x18c4113822d191e 0x2dc05185310902))) (q (q (w 0x2ae022804303c2 0xba437581290cf9 0xa34478831505be 0x60c3808bfb0e12) (w 0x120431880430156 0x11405b80a30a62 0x17142e081e303c2 0x28e01980430406)) (q (w 0x17142e0897b0069 0xcc11882031326 0xd605180450086 0x792021c54f00c1) (w 0x46409e40a38066 0x2de051846a8157 0x4a63e785e30f91 0x16f426b83710f31)))) (q (q (q (w 0x1f6c09480330b82 0x10442914159806a 0xb8416f8d49092a 0x134c09486e7008a) (w 0x16c408883870306 0x2c5a0f1c0350faa 0x9041218601008e 0x8f415689d70bf2)) (q (w 0x56427281e30e42 0x17042de87590faa 0x8fc05b82cb0066 0x6040bf81570252) (w 0x24ec01a83870306 0xdfc01985c50b82 0x178c3cc4047806a 0x4a41b889df02af))) (q (q (w 0x25441c8838b0253 0xc640ca86e503b2 0x17043ed80470146 0x44437380b7008a) (w 0x27f44e44047806a 0x1142c9846f1202 0x11c0f440a3919a 0xce01985c50b82)) (q (w 0x10942ca89a70145 0x6140888033052a 0xce01a80450dce 0x1f6a023c0350dcd) (w 0xd4115837f00ee 0xa4c18c80450066 0x2f42051c047008a 0xb7c66985930822)))))))) (q (q (q (q (q (q (q (w 0x150418a8a0d04ce 0x28c022813d0dca 0x11c0198071006a 0x89402e81188147) (w 0x1dc1bf85fb1b12 0x267414a81850fb6 0xd40228991027a 0x5dc023803300e2)) (q (w 0xce01a81110146 0x5e40b981770a81 0x11e4c880aa806b 0x28e39085e30e4d) (w 0x272202ac05508dd 0x17142df846f12fa 0x1841c38243008a 0x2de0ab879e8157))) (q (q (w 0x1b0a0abc39903e5 0xe6a0acc609053e 0x606118817f8752 0x27a0f1c1770a85) (w 0x23a437341e59636 0x1142e28033014a 0x6a45b0807283d3 0xcc052822103d2)) (q (w 0x1ce37380450b8a 0x1b9c110899502b1 0x1142e28033014a 0x34c0af415980e6) (w 0x7343088d351812 0x18244c7845315be 0x10740bf86c117d6 0x1cc235899502b2)))) (q (q (q (w 0x14e40f182210a16 0xcc05282f10dce 0x2bac039c0450b8a 0x2fac4864159808a) (w 0x15042128ab504ca 0x864109821f0222 0x29414a81590442 0x1cc02285c50066)) (q (w 0x99c2c9807282b3 0x55a0bfc045062a 0x88410f837f1ae2 0x1142e28033014a) (w 0x55c094822e82af 0x29411080710fb6 0x33a402285c50066 0xc5416f817f0822))) (q (q (w 0x4442a086e516de 0x29411082190426 0x1cc02285c50066 0x6545e6412982b2) (w 0x1142e28033014a 0x16fc491415780e6 0xf9a0bfc5c5070e 0x1841a280ab07f6)) (q (w 0x1434315854f09a6 0x27c0bf81fb0bba 0x117c06580b101ba 0x28c03982750fb6) (w 0x20c0b5846b05c2 0xc643728157010a 0x171401980a50222 0x2bf2058c185008a))))) (q (q (q (q (w 0x134c03080ab07f6 0x1774286862b0a9e 0x27c068817f03f6 0x4ec05a80b7138a) (w 0x214041816b0162 0x1b9417080a302ae 0x117c18c87db04ea 0x614458838708d6)) (q (w 0x171401980a50222 0x4a40ac8073008a 0xf9457387f48147 0x11418c831718fa) (w 0x142c094828900e6 0x171401980a50146 0x86469f8d588147 0x171401980a50632))) (q (q (w 0x1b9401a8073008a 0xd416c80a3039a 0x2ae0518073008a 0xc6418b81cd07c9) (w 0x88414480a300e6 0xcc052850b008a 0x2ae05580b18b8a 0x11ac18c81cd0dc9)) (q (w 0x2c605180450162 0x11417482df19d1 0x1cc0558111084a 0x86463681ed062a) (w 0xd410986e50146 0x1cc05581110822 0xcc05280b10442 0x31aa019c0450b8a)))) (q (q (q (w 0x35242bb891b10ca 0x86400d82df1606 0x31ba01ac0330426 0x352456d8c6b16fa) (w 0x3792039c6c7008b 0xc54039828d0db2 0x864109821f006a 0xa1201ac09f0406)) (q (w 0x1ce01980a51a26 0x1ca051c0331141 0xb7c18a828d1026 0x1ce00d80e3006a) (w 0x356416185ad093d 0x68404f86fd0dee 0x1742055c033061e 0x15dc00d80a51a26))) (q (q (w 0xb0a058c033013e 0xc3c5e380b1188e 0x120c03e82368163 0xb0a05bc2d90396) (w 0x45c08a80b70ba2 0x15dc058813b027e 0x294689809f0156 0xa7c187801b006a)) (q (w 0x684071811b00e6 0xaec15e40ab8066 0x2de2bb894a8163 0x20dc2208bf50869) (w 0x44638486f30dee 0x2de0828275016e 0x4763798c250239 0x6c04f80b70bfd)))))) (q (q (q (q (q (w 0x1cc18780ab0476 0x1d3c06640b78236 0x2c405b82d90572 0x1cc14f830f0156) (w 0x2ae0d080e30236 0x38444b833b0029 0x25403e8471149e 0x135409d813d0456)) (q (w 0x15dc43840b185c2 0x44447a8033013e 0xc540588105014a 0x2ac071803500e6) (w 0x1fba01ac01b0236 0xcc19240738066 0x29e4535879c8157 0x1de400d87cd0e0e))) (q (q (w 0xc68040b18066 0x4460198606816f 0xa9a08dc0330f35 0x4a667c83451b0e) (w 0x195a0abc47f0cbd 0x1484375415982a2 0x47c5eb886b0cfa 0x44c393417f8aee)) (q (w 0xbda089c01d17da 0xcc264418589f2 0x7540e98aaa8397 0x78e565831483ab) (w 0x36820f4c0330861 0x21920f6cbe5044a 0x1ab20f9c0330b4e 0x2eb45e9884f18ee)))) (q (q (q (w 0x7cc2bb800506de 0xa8c03881e114ae 0x7ee40386ac83e7 0x37c3f78577013d) (w 0x45c0fd813f0066 0xc0403882c5022a 0xc0423688f5194e 0x7ee01988f5194e)) (q (w 0x414117c4410869 0x31ac1b88bef1c32 0x31bc00a800b0d8e 0x7b447a81fb1966) (w 0x2d020fdc11d1ab2 0x5dc082810f045e 0x4f41b887bd0b36 0x7ec3b787b103da))) (q (q (w 0x30fc5a041fb80e2 0x36640fd82cb05c6 0x7b411286c718d6 0x7cc5a041fb8456) (w 0x7b40fd8bff135a 0x366463584dd023a 0xcc112822b0d8e 0x31bc03b8adb03e7)) (q (w 0x344c30381ec83f7 0x47418081fb044e 0x26e43ba41ed8066 0x5bc0f6865283f7) (w 0x8be03b822502ea 0x5bc11781ed0ef5 0x240461341ed82ea 0x25741c884e90822))))) (q (q (q (q (w 0x1d0c3b9877b045f 0x27c0fd81770406 0x4740f68a1b0aee 0x89c112807102ea) (w 0x192c1178652847b 0x27c11e80770c7a 0x80c0f685771436 0x5d408e817700e2)) (q (w 0x7b6112822703f6 0x18fc3b5847d0cc5 0xfec208841903f6 0x89e24a822d0456) (w 0xec43ba85170ed5 0x233c48384e10962 0x89c637828d0aba 0x95442f8577013e))) (q (q (w 0x173c0f682030de6 0x173c28b42278066 0x8be01988cf0962 0x21bc3908dab005d) (w 0x15dc18a809f05be 0x80c1178703141a 0x8be483855d051a 0x8f611884bb12fd)) (q (w 0x89c03b88cf045e 0x8fe2ab8d74845f 0x4143518b2916be 0x29e431b813d153e) (w 0x1dc038822f1026 0x8fc351422f844e 0x41406f8a0116be 0x4f409f86f10c6e)))) (q (q (q (w 0x5e4409889d14f2 0xc5416f87e6847f 0x5c414683b1141a 0x1d2120c8cf120e) (w 0x264409f8cd305be 0x283437c8315027a 0x8f4120809f0aee 0x8fc146855d119e)) (q (w 0x89c03b8071045e 0x32242088a7680eb 0x1252117c1ed0456 0x2b6c4bf86450822) (w 0x29e403b81ed045e 0x4742bb809f044e 0x2574329422f80ea 0x8b445181fb0c96))) (q (q (w 0x1dc0f6820315b6 0x7cc1178075044e 0xe44611407580ea 0x12c41b3893f0762) (w 0x99c3be804b0b26 0x4fc18a80ad10c6 0x20cc381813d153e 0x5c414686370462)) (q (w 0x27c379811d00ee 0x18421786730ae2 0x1d6038820300ea 0x10442af85150ff5) (w 0xcc02c411d87c2 0x7b601986b280b3 0x1820f9c24900c1 0x151c03041fb8aba))))))) (q (q (q (q (q (q (w 0x8be2a68060844f 0x120211ec81d00c1 0x14f4030423f8a62 0x916019830c8483) (w 0xf1a124c53104a1 0xcc234424b8a62 0x9460198a48849f 0x18212cc0330b09)) (q (w 0xcc2dc42778782 0xa1601985b484fb 0x118a150c03308cd 0x14c42d742a58066) (w 0xad60198308854f 0x18215dc5311225 0x14c455c42bd93ba 0xb164448060857f))) (q (q (w 0x284a16cc03314d5 0xcc51342ef8066 0xbde01989ac85e3 0xd82181c0330a39) (w 0x14c456c43058a62 0xc365ba80608613 0x2dea189c5311291 0xcc34e43258a62)) (q (w 0xd8661b8060868b 0x1821b3cc5100c1 0x14c462f436b995a 0xe1e2988aa286ff) (w 0x1821c5c0330c4d 0xcc3fb4393878a 0xf0601987e88763 0x356a072c03301c9)))) (q (q (q (w 0x14c46e043c58a62 0xf9e29889a8878f 0x38fa215cc9b00c1 0x14c4402442d8a62) (w 0x10be298842e8863 0x18221ac0331229 0xcc18340038006 0x116e48c8060860f)) (q (w 0x182222c44500c1 0x1734030445d88ba 0x118e019897688bf 0x1820f3c53103cd) (w 0x14c41e144679ad6 0x11a648380608787 0x2d0a235c5310ac1 0xcc683446d8066))) (q (q (w 0x11f601985a288f3 0x182240c8cf00c1 0xcc47641098212 0x12de01984f0893f) (w 0x12fe29880330e59 0x182155c2ab00c1 0x14c4566441f883e 0x130e2988b128983)) (q (w 0xbea262c0330eed 0x221c03042fb8066 0x132e0198a2a8993 0x134e01985310f19) (w 0x145a26bc9d500c1 0x14c42d244e58066 0x134629884d089db 0x182277ca4500c1))))) (q (q (q (q (w 0xcc38244f19496 0x145e01986f489ef 0x228ec0330b05 0xe0c03040018066) (w 0x148e2bf80608707 0x28ca1acc35900c1 0xcc52945258066 0xe9e1d380608a5f)) (q (w 0x14e6019853110b5 0x1196298803308c9 0x12821dec3bd00c1 0xcc13f44a18a62) (w 0x18605b80608067 0x1c5a05bca650e61 0x15d43d180b904de 0xbdc1b7868a8173))) (q (q (w 0x1eb40d786cb0e2e 0x15d43d180b917e6 0x14c60428bac84ff 0x1ca1dcc3b90495) (w 0xbe4448453b89e6 0x239a29ec07305f3 0x2034039453f82de 0x24745bb81ec8a83)) (q (w 0x2c400d86b910c6 0x804298813d0106 0x11cc21680028a87 0x331c208890108de) (w 0x2fcc4dd860a885b 0x151e431801b035e 0x151c2a4c57100e5 0x218c48e884f0d6e)))) (q (q (q (w 0x14c400d86030d72 0x8042a1842d16ee 0x150e5bb8072885b 0x213c055c4ff0155) (w 0xb9c42745478ae2 0x386444586250d5a 0x10b40828115022e 0x10dc021442d8a62)) (q (w 0xdc44968105035e 0x594312888b0d5a 0x45408b853102c6 0x213c1e280aa886f) (w 0x24b435684831116 0x5ac0b4816d0c4a 0x10dc08a81170a62 0x10de09a888e878b))) (q (q (w 0x14c421b8bf30321 0x15d40394191878a 0x644286860b086f 0x1ab427f8b5f05f2) (w 0x454216892d0c4a 0x10a0c8c1170a62 0x24b40c882b90a92 0x59431286ad09fe)) (q (w 0x2d7c17c83c5064e 0x10b42988115022e 0x6442a381ae8323 0x1ab4496862516be) (w 0x14c408a81171116 0xae627f80728323 0x14c4356842d05f2 0xf1635c85310c4a)))))) (q (q (q (q (q (w 0x6bc35c8bf30c15 0x14c41e285750ae2 0xf1435c8862878b 0x64430188f50a62) (w 0xf1621a86f28323 0x1c2c2cf8c1b00e5 0x14c39f84cd0322 0x1ca216c1910e16)) (q (w 0x12142cf8c1b1c4a 0xb322a3c1910e16 0x1d741f981430826 0x18ec1b780b50d02) (w 0x4ec09f8081180e 0x18ec11183de8a97 0xbfc32f86810286 0x22fc06c83470c06))) (q (q (w 0x10b42a3850d0a96 0xf7e0c8873f0e16 0xc1a216c2cd1469 0x186c66382ff0406) (w 0x10b40a282dd04f2 0x36406e81910bea 0x2e4c499430781be 0x1ac191832f1c7a)) (q (w 0x53c0a980190d6e 0xd1c633816504f2 0x32c06e80df060e 0x1b0432b406b8a1a) (w 0xf6c0a786b70472 0x3834241816b02d2 0x2041b7849911ca 0x239211cc0850106)))) (q (q (q (w 0x104c1f980b51c6a 0x8e43ae82dd059a 0x4fc0408083010a 0x1434035888f0276) (w 0x13e4426876080d7 0x59e194874302ce 0x8e638884ff0e3d 0xeba16ec42f00e5)) (q (w 0x7ae2ee876703d6 0x292183c59700e5 0x1b5a1d7c5d70a02 0x5ee37480a502f6) (w 0x11fa216c0af00e5 0x2a7c6f0448382a6 0x152e46e80728a8f 0x2344039454d83de))) (q (q (w 0x333454f88628a9f 0x2a7c31b455786de 0x1be4226852f1652 0x156e0a38250889b) (w 0x103c20b844d0cb5 0x156c32d444d87f6 0x156e1fd84390832 0x156c2aec3030e0d)) (q (w 0x19f437b88dd0df2 0x1c1c25687088ab7 0x23740f784110abf 0x273429786368ac3) (w 0x106432d83f90862 0x156c59483030e0e 0xe0437b85610df2 0xfec37981ef067e))))) (q (q (q (q (w 0x1bf437887e311ba 0x113419283f307ae 0xc0e19286f307e6 0x27c1ebc4630ded) (w 0xc0e46e81ef0606 0x93a226c3fb04a1 0x2ff4128424f872e 0x104437c814707f6)) (q (w 0x118e33e84190cb6 0x14be0a189b70c6d 0x7bc46e847d0ded 0xf5a231c463085e) (w 0x118c04f81ef11ba 0x118e25f809e87af 0x1ca23ec87f00e5 0x21fc2a6455b83de))) (q (q (w 0xcfc1be8a908a9b 0x237420d855c8ac3 0x7922aec6f703de 0x79a0f2c0cb01be) (w 0x2bf41a286ff0962 0x2941068431013e 0x4fc04280290056 0x1c0c24b86370722)) (q (w 0x11c42ae86f315a6 0x1bc437b8b2903ca 0xfec1eb81ef0dfa 0x268c238855d0ac2) (w 0x15341eb86f10dfa 0x1f8c154855e8053 0x237437886fd0052 0xa61f383d703de)))) (q (q (q (w 0x1bb46ce8b71062d 0x86c46241e582a6 0x1ca0f3c1890a1a 0x333461c421b9ae6) (w 0xf5e61e8b28868b 0x196c43f88d300e5 0x7bc480852f11ba 0x44438444b18cfa)) (q (w 0x2d44381452f83de 0xc64570821f0a9b 0x20435e854c8abb 0x1a4659809d03b6) (w 0xa541458b89184a 0x204a034c3330aba 0x215457580f90696 0x5d41128cb31182))) (q (q (w 0x52c31b81470cb6 0x242c18c41db8cfa 0x2d405481db1712 0x218c09d813f110a) (w 0x51c32d8c3d1872 0x19f437c814b0c6e 0x30942b7846883b7 0x26c04f881301e2)) (q (w 0x17c419813f013a 0x1a429781db00f2 0x196c0a586370dee 0x19f425886f9028e) (w 0x27c5af817e81e3 0x30f404a8833027a 0x41c33c86c882ff 0xc5c4098879030e))))))))) (q (q (q (q (q (q (q (q (w 0x1bdc0bf8aeb0632 0x51c32d814b0c6e 0x1c0c27c80730cfa 0x167407882d10de6) (w 0x1be40a586370dee 0x1bc437e83390962 0x3c633e870903de 0x8945c4855d0a5d)) (q (w 0x13e4379417f8dee 0x2d3c51e86c883b7 0x73403981db0e06 0x5fc18c83171712) (w 0x1c2437b859d03de 0x1bac083867882ff 0x1b2418a8b0303b7 0x894115821f1712))) (q (q (w 0x462258c6f70cfa 0x1fcc22e883900f2 0x204c4088b031066 0x2bac5b08317085e) (w 0x1bc437e817f0962 0x44437b417f81e2 0x14be38481ef0963 0x1576409854d91ba)) (q (w 0x187c23784970812 0x51c37c86f10dfa 0x5fe33e817f0cb6 0x196c37c89d108dd) (w 0x5fc31b81430296 0x3c433e86f10dfa 0x204a0bfc44f01e3 0xd2c27c80730362)))) (q (q (q (w 0xea41e883dd0e06 0x7bc6f889d1067e 0x1bc437b859d0f02 0x6c637987090dfa) (w 0xc6407cc0f90141 0x2404034847c87bb 0x1bdc2ce81b106f2 0x5fc078870903de)) (q (w 0xd40ed86c880d3 0x1bdc32d8231043e 0x3c448080290006 0xd633e817f00d2) (w 0x250c01a8195098d 0xe0448080290006 0x3c437886fd0672 0x4c201ac06902fe))) (q (q (w 0x1bf410381318752 0x3c421c87090de2 0xc5c165803502fe 0x20bc00180a28363) (w 0xea438184f903b7 0x1bdc229859d149e 0x3c421c870903de 0xc5c165803502fe)) (q (w 0x6c637981b10e0e 0xf24527839108ad 0x1c24377869f08a6 0x80c01a817f01e2) (w 0x309412982310e06 0x1c1c0d8821f0d92 0x1eac04a8ce884a7 0x30941298207023a))))) (q (q (q (q (w 0x1bf403480350362 0x200201ac17f0de2 0x22cc1b2803f0126 0xdb4212829508e6) (w 0x1bcc0558700807f 0x20cc40988370dee 0x50c32d803f0e12 0x3c40bf80350c6e)) (q (w 0x21fc25840698cfa 0x1c240f7847311ba 0xd431b81430cb6 0x1bca08ec67d02fe) (w 0x34c06b88410236 0x7bc2ce8c4f1a6a 0x1a463080930e12 0x1bf4378811d0fc6))) (q (q (w 0x50c32d803f1026 0x3c40bf80350c6e 0x20e20d8c6f70cfa 0x6c41f080d9104e) (w 0x318404988b30516 0x196c034811d0fc6 0x1bf401a86370286 0x5fc33e80f10de2)) (q (w 0x1a646e847c806b 0x10e416d8131149d 0x1be437887091a02 0x52431b86fd029a) (w 0xd437681450cb6 0x1a462740f18cfa 0x1bdc2ce81ef01e2 0x51432d814d0df2)))) (q (q (q (w 0x1c2433e80350dda 0x1a661c80fa806b 0x3c601a83d70279 0x47603c807d10c5) (w 0x5fe0788131817a 0x4c4078807900d1 0x4ca098c03501e2 0xa446128b710f86)) (q (w 0xd437886fd0516 0x8d20d8c0f701e6 0x81e04c809b05a2 0xed4103836f0239) (w 0x1fcc03381b111d6 0x1bc437e840d0832 0x8d609880f3006a 0x4ac047825f14c5))) (q (q (w 0x3cc5ea810b0272 0xd437886fd01ee 0x74c3f8408f8262 0x26404d82070fc6) (w 0xce404783b5023a 0x3cc01a86f10dfa 0x86a047c13101ee 0x81e213881317aa)) (q (w 0x7bc37886fd011e 0x4c407988dd006a 0x19c103408f846a 0x7bc37886fd011e) (w 0x4c407988dd006a 0x1940d8408f846a 0x4c401a808f1712 0x3ce1a28034811f)))))) (q (q (q (q (q (w 0x23c079817f01f9 0x2ca4441408f806a 0x23c01c8035023a 0x68c034403981e2) (w 0xc545b88b61150e 0xcac5c44069806a 0x1c02034c03500d2 0xe44108808f92ba)) (q (w 0x1b04238870301e3 0x1a437681550df2 0xd438486f10dfa 0x11e2034c0390c6e) (w 0x4c638080f389ba 0x20c2047c391011d 0x1b045a3870301e2 0x1bf437681550df2))) (q (q (w 0x18dc01a87090de2 0x4c2078c0690072 0x2e2443386c9041a 0x1c0c1d683650206) (w 0x18dc07880350e12 0x1bc43f183910072 0x1bcc03483790dfa 0x40c6e78b8882ff)) (q (w 0x5fc36083ab06ca 0x1f8c0788039006a 0x1a41bc86fd0de2 0x5fe2248df08207) (w 0x1c0c0d8cdd70e01 0x2dc45b08207845a 0x2f4c36480490256 0x1bcc3848347021a)))) (q (q (q (w 0xe431b803501e2 0xc0c00184288423 0x3ec07e8d35052a 0x4ec09f801f1356) (w 0x33141088c3910c6 0x1a4078810302fe 0x1a601a86f10dfa 0x1bfc0c589b3013d)) (q (w 0x1c0c27485350df2 0x80c5fd870708de 0xc5418b829501ee 0x141c060803903de) (w 0x2f44318beb0d92 0x1a409181210de6 0x30e437b87090276 0x205c38040c1806a))) (q (q (w 0x1bac06086ed0412 0x1dc61c813b021e 0xe431b8beb0d92 0x1a405e88630de6) (w 0xe440984077806a 0x1be436084730e06 0x1bc437e81550412 0x1b2401c86370e12)) (q (w 0x1a409d80ed068e 0x2dc2060c035021a 0x1bb418a8319040e 0x1b2409d80eb0182) (w 0x1c2403b8347021a 0x1a401c8637006a 0x1bf451c40398de6 0x204c25840698de2))))) (q (q (q (q (w 0x1bc437e85fb1402 0x237401a870903de 0x1bf459a80a280ef 0x237401a81ef0de2) (w 0x2ca40388bac8183 0x204c20485610bb6 0x268c238839100e6 0xc5c5b881950182)) (q (w 0x53c37688dd03de 0x196c31b86f70b3a 0x1bf437880350072 0x22c40b40c18e12) (w 0x1bac364870105ca 0x1db45b882e30432 0x2fec3818203006a 0x18dc0a786ed0182))) (q (q (w 0x22e01c865b00ee 0x2d2c10c81b10d91 0x106c5a381d50de6 0x2fec381808b0842) (w 0x18dc0a786ed0182 0x1c2437886fd00ee 0x1de01c865b006a 0x11cc101808f0e11)) (q (w 0x1d14381408b80ee 0x1bc437e846f0116 0x1352045c077006a 0x49c41782190006) (w 0x1bb43b682cb16e2 0x1c1c31b8439029e 0x1bf40458ce308de 0x196c01a87090de2)))) (q (q (q (w 0x76a045c0770072 0x53c37683170596 0x1bcc31b859d09f2 0x10e45a383a50dee) (w 0x1bc437e846f08e6 0x196c01a870903de 0x22c03b87070072 0x1bf41dd846e811f)) (q (w 0x2dc2060c0350de2 0x53c3768317032a 0x1bc437e8ce30c6e 0x23c01c865b006a) (w 0x1dc04580c10e06 0x79c27b86c880ef 0x204c0f786bf0dfe 0x35cc5b887070aae))) (q (q (w 0x30940f2876d05c6 0x54c37681510c6e 0xe432d80770df2 0x204c2ad408b806a) (w 0x1db41718d730aae 0x54431b8c2503ca 0x1be40a986ed006a 0x23e01c865b00ee)) (q (w 0x1c0c04784f30a7d 0x1db45b883190116 0x54431b8c2503ca 0x1be40a986ed006a) (w 0x1de01c865b00ee 0x196c0a989950dd9 0x18da045c0770072 0x2654376814f19c6))))))) (q (q (q (q (q (q (w 0x1bf404586f90052 0xe432d80350de2 0xa4671408f80ee 0x53c0a986370df2) (w 0x196c01a86f10dfa 0x13e425640c18072 0x2d1c1d186f30e06 0x1bc437e846f08e6)) (q (w 0xa34383870903de 0x1bb401a82e9062a 0xa601480770182 0x87c3818a6d0d91) (w 0x1be40a886371506 0xc5414687070052 0x23c06086ed05d2 0x196c01a870903de))) (q (q (w 0xa603b81710072 0x27c38481ef0315 0x1dc50687070aae 0x87c36484fb006a) (w 0x54431b82310e06 0xe432d81530dda 0x22e37b86f90116 0x155c047c8130a95)) (q (w 0xd403b8a0d03de 0x2d64678813e8183 0xd841a38c1110c6 0x98c12b80290de2) (w 0xa603b803516de 0xa46168c27011d 0x30431a806d088e 0x28345b78261041e)))) (q (q (q (w 0x7bc37886fd05d2 0x1dc0ba8171006a 0x1c2437b859d0116 0x28042fd808e8053) (w 0x1b6376814f0c6e 0x7bc37886fd0052 0x22c01c865b006a 0xa638486f70b3a)) (q (w 0x7bc37886fd00d9 0x22c01c865b006a 0x265438486f70b3a 0x1572014c0770052) (w 0x1bf43788a010bf6 0x1a409a8560806b 0x4f201cc6f10dfa 0xe440980df1652))) (q (q (w 0x1bf43788b3507f2 0xe64098409081e 0x4fc1c880710bb5 0xe450486f700d2) (w 0xe6409840f11ba 0xe41a088dd071d 0x4e2036c6f306e2 0x1bda03bc0711652)) (q (w 0xfb403b870100da 0x204c40a803906a2 0x10bc00140398a9a 0x13e4039806d9026) (w 0x1bdc38186f30b3a 0x11cc3848447107e 0x7bc37886fd08de 0x2aa4087821a80ef))))) (q (q (q (q (w 0x108c224806906fa 0x237401c89d110fe 0x7bc37886fd00ee 0x2f745aa83188073) (w 0x1bb43648a0d10ce 0x1bac3808ba31bae 0xa437e8b29021e 0x1bcc38187091522)) (q (w 0x106c3f1839d06fa 0xd431b842512da 0x1bf437880390552 0x10e42d98700806b) (w 0x1c0c37b87090b3a 0xd8c2c785510e8a 0x1bc4154846f168e 0xd601c80350dfa))) (q (q (w 0x1ca01cc0af1b05 0xd2439e4069925e 0x34a40aa8dda80ef 0x53438b408b9c36) (w 0x42047c70b0cfe 0x1a9a060c28b0522 0x3ae1b78ccd153e 0x2eb409f8a8f0d6d)) (q (w 0x3c606e8b9a81db 0x1cc207bc153146d 0x3de0ab80f705fa 0x190c34481430ccd) (w 0x2b6c0a58b4081fb 0x19fc0a586388207 0x49e52b854e8247 0x4c636685070a35)))) (q (q (q (w 0x141c038888d0e6d 0x18ec1cc8c070d9a 0x1cba09cc72b00fa 0x35440988737018e) (w 0x4e435380790dda 0x31e038872b180e 0x345c21d81550e7d 0x383435b413192e2)) (q (w 0x72209cc083010a 0x18920bfc6f90aee 0x1ab4427818b8156 0x147a0d8c8811116) (w 0x27a0e4c337091a 0x1de20eacb7709a6 0x304a0edc77b1a4a 0x24006800b031a))) (q (q (w 0x7be71586a683cb 0x6435b81550d4d 0x72624581c8840f 0x83e49783fd087d) (w 0x339c518826306f5 0x150a108c21d042e 0xd4a10dc09f0ade 0xdc435642358a1a)) (q (w 0x45444585810c4a 0x86a129c3e7020a 0x86e1f3801b0442 0x382130c2530281) (w 0x7fc0c682610da6 0x386286860d013e 0xf9c07081b10279 0x14340ff818d0ade)))))) (q (q (q (q (q (w 0x38610d860d013e 0xa2433d893513f1 0x1ca0d8c50d0442 0x8fc11a421b8036) (w 0x1e4a11ac0850312 0x35241cc8c6b030a 0x8d452d8c6f15b6 0x6c404080710a1a)) (q (w 0x11443b418585be 0xb7c0c282030432 0x11607081b10102 0x14341a981f1062d) (w 0x3840228085047e 0x210c29b86b4808b 0x8fc1a940e187ce 0x3820c2c50d010a))) (q (q (w 0x94c160823b048e 0x316442640e18ade 0x301c356815f0c4a 0x2c4123884311ca) (w 0x21412980e10582 0x38604f81f50106 0x99c270812d03a9 0x11042f6415f84be)) (q (w 0x25d44178451070a 0x2c403982cb08a2 0x39c1f3812d02be 0x15bc0e48bdf01c2) (w 0x6140c481f1013e 0x12fa070c0450a1a 0x25d2073c3e7025a 0xf9c2b78533076e)))) (q (q (q (w 0x10fc2288553099e 0x11442a983e7050a 0x11bc107415f887e 0x154c2b7825907f6) (w 0x24444178439087e 0x10fc228815f0e02 0x118a073c09f01ce 0x1b12096c3e7025a)) (q (w 0x13345ac88b909fe 0x11407080e7025a 0x170c302849a81c3 0x38411f812d16ee) (w 0x1160bd80450a1a 0x38645a895f0e7d 0x5cc0bc801b17c5 0x13f403940e782ee))) (q (q (w 0x57e2cd8072825b 0x5dc0bc81730b0d 0x9d44668d42830b 0x15542128ca28363) (w 0x75627f87b08393 0xd2a0f8c8f500e5 0x6bc126420f8826 0x122c0bc822f044e)) (q (w 0x6140f842358922 0x7243dc856b048f 0x7543b741c98dfa 0x55412241c98392) (w 0x300410182230c8e 0x6140bb817902e6 0x142c14481c90f42 0x5e40b98c010362))))) (q (q (q (q (w 0x15b412341b182ee 0xebc3d841d5991e 0x91c2b886fc848b 0x323a123c1b1048a) (w 0x313463f8245086e 0x5e40b9848d0916 0x1bf44f5818502ee 0x1dba122c247035e)) (q (w 0x6140d880a50a0e 0x17ac4a9868c848f 0x1ec421d86df06e2 0x7243d08793018a) (w 0x5dc0b986c71802 0x22ac26440c582f2 0x25c062876e84a7 0x149c14482030466))) (q (q (w 0x1c6c176848f091a 0x5e40bb8173048a 0x5dc0ea40978362 0xb3c129817902e6) (w 0x5dc0bc81731802 0x1ec40c280a50e36 0x91c04b85dd0a12 0x5cc36382450362)) (q (w 0x155204bc17702f2 0x1e0c3dc8ca30832 0x31637e85770ad6 0x1e840c284590edd) (w 0x25c3da89eb0392 0x13d43d84097818a 0x17743e58096818b 0x6c64f58072830b)))) (q (q (q (w 0xa92062c7b5018a 0x328c1ca843b07f6 0x15ac3dc876f0f26 0x5dc0b986c70dfa) (w 0x39c06241c982f2 0xeaa062c7b50392 0xcdc29382890462 0x1184247848d0676)) (q (w 0x14ea0e4c097018a 0x15d436387b10b36 0x5cc0bb8509191e 0x142c36e830102f2) (w 0x31637e80c50392 0x2943b785070361 0x38ec3dc41c981ce 0x1bf42bb856b0f06))) (q (q (w 0x2fca0eac0c50f42 0x7540e480e7060e 0x15c17181c48467 0x5dc10f8cab03f2) (w 0x7e604b81d50392 0x940fc838d0c8d 0xd5400380310056 0x13fc11983370682)) (q (w 0x26043de40258ede 0xc63b786470732 0x217403d804d17e1 0x2cc406a80db01de) (w 0xc43eb821f053e 0xcec19b84b3004a 0x7540e4874f067a 0x1e8471d87b9012e)))))))) (q (q (q (q (q (q (w 0x13fc1198c8f018a 0x5e40b981770ede 0x7240c28c4c804b 0x943da403183aa) (w 0x20ca012c7b10062 0x8d2026c02500e2 0x1c6c08283eb11c6 0x64409e813f1322)) (q (w 0x1f5c16583ad08e6 0x5e4026829f0eda 0x1bf419d8173066e 0x38ec04b81d50392) (w 0x1c406287a10062 0x30ac0d84025804a 0x9607381d5004a 0xc607088b50e15))) (q (q (w 0x2782026c80900e5 0x156439f407b890a 0x1baa04bc6810e62 0x8ba062c6f70762) (w 0x9430c40d58c52 0x3860128a0081b7 0x296a073c291108d 0x3be012850b10ce)) (q (w 0x25aa0b9c025067d 0x9441f4177804a 0x6160128a2282f3 0x520d8c02514e1) (w 0x940084015804a 0x2e012800a8023 0x25820e4c0250829 0x9456941d5804a)))) (q (q (q (w 0x8ce01287e283f3 0x2b1a11ac025084d 0x944f64245804a 0x94e0128372848f) (w 0x31b212cc02514b5 0x9459a425f804a 0x98e0128b4684c3 0x119a142c02505a1)) (q (w 0x941f24289804a 0xaa60128ce2851b 0x139a168c02509d5 0x9436042e5804a) (w 0xbf60128c2685db 0x1342180c02517bd 0x9412e4303804a 0xc1e012837a84bb))) (q (q (w 0x187a195c0250d61 0x9467f4337804a 0xcf6012841c8677 0x18219fc0250779) (w 0x943a24061804a 0xd260128560868b 0x792060c0250181 0x9410841e5804a)) (q (w 0xccc13181f8804b 0x1a20fcc32f0672 0x1a637c80af003a 0x265418c86a104b1) (w 0xcce2858dcf0423 0x1c5a19cc0af05e1 0x1c5a034cd2900d2 0x24bc10d435385e2))))) (q (q (q (q (w 0x24bc48483531212 0x1adc1a3868a8437 0x1e443d6827f05ee 0x64438b85710a62) (w 0x1b2c37c8577013e 0x2e637c85710172 0x86a13fc20316f9 0x169c3a440b98172)) (q (w 0xc7c190896e8437 0x15ac13783e70ec6 0x8fc1008c8085ef 0xbdc3af893504de) (w 0x2bc15c874085ef 0xbdc38685a9003a 0x1c342d4842c8573 0x15c415e42f789fe))) (q (q (w 0x13fc15c853c863f 0x2bc18f870c8573 0x86c3a085090572 0x6ac5b380ee8573) (w 0xae43aa40ef8442 0x57e27e815e8357 0xbda15cc7eb0d9d 0x1d54100870d003a)) (q (w 0xbe410d812c803b 0x6ac3a88575003a 0x15d40f8401d8eaa 0x6ac3a8875509fa) (w 0x13f415c801d195e 0x6ac3a885750eaa 0x272a00ec3210636 0x743ac8321063a)))) (q (q (q (w 0x1ca00ec7550ec6 0xe24512412d8b56 0x7c610e81fe8357 0x7c200ec01d0ddd) (w 0x213a0f8c50d0312 0xb7210dc0df01ba 0x101c128421d87ce 0x1ca40aa863c8573)) (q (w 0x26dc0bb42f78e9a 0x1eb46c282f988de 0x1d9434c81470286 0x86c03c8d848637) (w 0x1cfc09d813d029e 0x165c3b28ccf021e 0xf9c001831b1012 0x6e00d81128637))) (q (q (w 0xc766ff811380e6 0x1ca088c01b0221 0x333c6d5431f9b1e 0x363c12884191b16) (w 0x6bc3ad89b10876 0x26cc3ea801b07f6 0xc862e5879901be 0xc843d38411063d)) (q (w 0x172c06f89b31a66 0x193218fc7750036 0x175421a8693199a 0x56c22f87d50876) (w 0xfec3ad87391b16 0xc863ba87990832 0x1ffc21a89830c99 0x56c667845f1b56)))))) (q (q (q (w 0xc841a9c1af0eb6 0xc863ba8419063e 0x1c0c28381ed0fa5 0xc8441543558036) (w 0x34cc05285070226 0x1e9c69983550036 0x1ce2052c01b014a 0xe441524321843e)) (q (w 0xbc22e878886ab 0x6c25f43618aee 0xd9600d854086c7 0x29e42b8841908b9) (w 0xdce5bb811286db 0x150a1bdc1cb0f11 0xdf600d8db10aee 0xdb400d8db10a85))) (q (w 0x240ad837d0f12 0x150a1bec7031106 0xe0600d87990b56 0x1e621b0c57106c1) (w 0x96c01b025a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2474753587291223978450729214271520),(1,14832820338),(2,14362820694),(5,98967590600839),(8,98967590600843),(10,98967590600851),(12,657604719695413264),(13,63),(14,67),(18,9187564043225642967215),(20,442401),(23,977346544041123872),(24,105565599793213),(25,1008885487542648864),(26,15100780598),(27,102265051635847),(28,1117025211222253623),(29,14362001441),(31,9187491980132503199888),(33,1126024165750882418),(34,8523359635189950996526),(35,102265051529354),(38,102262501130302),(41,788195359691563040),(42,1035951623850614984),(43,53199082445646305766228104),(44,1035894992423862319),(46,792728652374745227),(48,8302003213752079622258),(52,132506185056352),(53,571993284996987863299082608673),(54,16644808823),(55,534852967607865303783185719431),(57,67078129041470),(58,869292042847903759),(59,9150593972439249518625),(61,126456320417847),(63,1040428282691068039),(69,8265006138414580326433),(70,3914970573366998548740554527744143),(71,8265006138415385100321),(72,75264487676546081145290905),(73,114910240563337),(75,8265006121917610459168),(79,1753174),(81,1117010363520237630),(82,4868332967606159408424618432528463),(83,8117274542246364078220),(85,4612235522460294537295),(87,132499137585207),(88,16644530296),(91,72543814183016161840848928),(92,15033819232),(93,9187491977385200500881),(95,58033051536480717282738208),(96,869296444452053131),(98,102262501130294),(99,864771402401456192),(100,65289816381322892860866696),(102,1126006572088516762),(103,702645114417717281),(106,1099004767009914994),(109,869298643206905995),(112,1013428126678753425),(114,9150287701273154871328),(115,132504104542361),(116,106115355795602),(117,968379483538202688),(118,67707778655975648854622241),(119,1085473624813707417),(120,1008924524165546080),(121,4612194984014522212400),(123,1008911880117485601),(124,65591900392890994256912524),(126,702645114417922081),(128,972877035583225992),(129,54408008319310177917214753),(132,1085498914386649202),(136,68727396483163),(137,8188248174),(141,549504031027347503),(142,80274080784438),(143,14362271850),(145,6862891436133170233377),(147,131953073274998),(148,126452092297287),(150,1080928789272051771),(151,132506252443793),(152,864770299802656801),(156,8265006132367400755233),(171,1008911879848075288),(172,45944568216195854193926161),(173,1080966725309087856),(174,8892402621749917139120),(175,563014831788843070),(176,873792345753075846),(177,873796743799586950),(178,124804368777350),(179,4827785473816270207632987264327702),(180,873791246241448070),(181,873793445264703622),(182,873797843311214726),(185,116561924391106),(187,1013429227600052418),(188,1085491219483205826),(189,1425454),(191,1080987062314393662),(192,8892402623947396882577),(194,75264635363109005894017224),(195,118209245290641),(197,361520204356398173762781667407),(199,95668787273862),(200,14429937839),(201,126455515504774),(202,136902151110825),(203,13282191719156867989543),(204,132506654736553),(205,1085494515467608198),(211,58337570689430827004280978),(213,616562149759008426621370187846),(215,16845856882),(216,1121528813870358736),(218,75264524597068473464062038),(219,1035946675981140177),(220,1008911880116879393),(222,58337533795945429102469178),(224,8855446047466539458593),(225,95669055742090),(226,102266125508746),(227,102266259726474),(228,1121515618656944322),(229,549499633517707319),(231,71937543406702542388838534),(232,130304208887976),(234,1085491220020125890),(235,1121528813870252205),(237,9150021959757410713632),(238,9187564044323611082927),(239,136905372786883),(241,1117027411990945976),(242,8892371074009718390919),(243,127005338443921),(244,549502383840256055),(245,75869282744861207026852011),(246,549505682375163959),(247,58034195383254618657792033),(248,1085494515534733454),(249,102816485367922),(251,10201554968),(252,132506252320925),(253,136905640812658),(256,132504104689839),(258,122105197422654854925770786),(259,67706930105748257946779681),(263,123709488251033),(264,8781519476080223051948),(266,1116998268892332096),(269,118207634555004),(270,136347160264766),(275,1126034062429536370),(279,1099002567986659442),(281,121510599205058),(282,1121515617918664857),(284,12483158074),(286,7158178972145177116786),(287,1859699),(288,134705409843314),(290,968386083359834265),(291,98968060395688),(292,98968060182643),(293,116562393710707),(294,102266662445202),(295,436897547668422673),(296,53332488683552),(297,1013426478418247825),(298,15436013646),(300,8781460923787441963176),(301,56826413419416140163268748),(302,8781519476629978865817),(303,98967590625448),(304,8302030247998388715677),(305,1013431425616593053),(308,74962256122560483270262928),(309,118761685377159),(310,9150454357554413928600),(311,132506654826610),(315,118211661160562),(318,563017030879117372),(319,6530710414176190849041),(322,1085484072456175761),(323,4612231017210392829981),(324,9224335906142623694962),(326,75264413790486196592697516),(331,1121523315305160857),(334,37783101309056311812956207),(336,53332488618016),(338,53332488683600),(339,16845848691),(340,1013428676434567313),(341,75264524642091272980537458),(342,549472143847800858),(343,698125016411553834),(346,292768064666533920),(347,1071983716719779975),(348,544988887400054809),(349,1121523865061326963),(350,15973441650),(351,972895731240714355),(354,9187564043226247241842),(358,1013428126544494616),(360,616566986163308254218549788866),(361,12550643847),(363,123617277192009961460531234),(364,531483586009358398),(366,1116959785515597886),(370,9187564034978970435768),(371,4612167953620597448730),(374,1085491218274820249),(375,544999332425162777),(376,67078129041467),(379,1008913531800780833),(380,1013430876867412113),(381,8855139752660340957216),(382,1013428127618662594),(383,1071953480082743435),(384,98967590600871),(385,75264524642107217510154355),(386,136903225057395),(387,9187564043223227007144),(388,118211527385203),(389,3578961118364319481888),(390,1121520564580032626),(393,1121523865396904051),(397,968342097860239385),(398,15436038262),(399,72544072541016537577701488),(400,8855234388731628486720),(402,121510196109427),(405,106115490013355),(409,8892199940522480361629),(411,1121520017038917777),(412,1085434587788042295),(413,1121528813467697346),(414,1085491220019953817),(415,596756620472206877527929012338),(417,56826155056903920744022155),(418,9187564039927443767453),(419,11745337483),(420,544757698065646745701106008216),(421,118761685926041),(423,1080980472493310064),(425,39880754841643149533805236246731825231),(426,114905475416152),(428,9187564043225575850098),(429,6826088037025628405894),(431,126457192980614),(432,72540973055625353358663712),(433,67077927714903),(434,131956831371382),(435,9224489053819258683506),(436,594277717488507509180875276428),(437,137455598067826),(438,968358042390159415),(439,14429692051),(441,16107126902),(442,1117024664621220008),(445,72543444932842032743301175),(446,131951664193648),(447,1121523313761656947),(448,131949315096635),(449,8597223194671573024882),(451,134704738500723),(453,64878367170607),(457,9224389968030252286066),(461,8892402623948336414896),(467,1121522765482598514),(471,11677851755),(474,11745280145),(476,8855450581305018941555),(480,292764765259038737),(481,8486475167988299923571),(482,436899745013956625),(483,136354877857907),(486,15436013674),(492,136355885293748),(493,71938244396500788295458962),(494,65591900428919791275876492),(495,968379484745498679),(497,136352327991353),(499,1007731),(500,1013429227599626264),(503,123709487775768),(504,6789199049178161004692),(511,4169401057656271274009),(512,9224241334398605303962),(517,4612235507614672707613),(527,9187564043226246914162),(533,74961739721824905826025586),(536,118207097659507),(537,549489738181656602),(538,436899746691678225),(543,16643981423),(546,137452041224306),(550,119303521927200),(552,1015919),(554,563003285842886688),(556,4501537040870077489214),(557,9187564043225642999922),(558,118761685409906),(559,58639802117304089165480050),(562,66528171900990),(564,1121515067424546930),(565,134704335847539),(566,436896997979717657),(572,508966136890122288),(573,118211795427475),(575,1008889883777048600),(576,1121523863517569138),(577,1008889885924794401),(579,44131105699797613446176793),(580,106115490029747),(586,1121523315305357481),(588,873792346491412614),(590,123709555400818),(591,563014831788507183),(592,8855432569109760573555),(595,968360241749172248),(596,66498742205441671552966795),(598,563016481593212990),(602,12550545547),(603,544988887400505376),(604,8265109704713872482328),(606,132506655137993),(608,9224214303453918412915),(609,119311172780147),(610,126456320409662),(613,4169459615996299452433),(614,12885811264),(617,63229301284926),(619,9224389968580612087922),(620,15436013658),(625,118761685950611),(626,8854946122618597285936),(628,131956428898385),(630,107214866964595),(631,9224241334399343476850),(632,9224241334399343607922),(635,549504033309048879),(649,309521584070648515997811310680),(650,14497112150),(651,8855473078960579854398),(652,74959156763271189135605788),(654,549504032906395695),(656,4612167953620597694493),(657,968391028141899890),(658,20771662160490105824728043888191078447),(661,123709488234649),(663,7919747126),(664,14429839495),(668,64878904459326),(674,5050916748228279694518374927654944),(675,8265109705263225643104),(676,549502383840280631),(683,118208037265462),(689,136355885252788),(692,4169401045560368422944),(700,123314861355260900778098742),(702,37783396511001936975593504),(720,12483256435),(737,75264524673637914204881096),(741,16107036751),(748,3947959048583220944910),(758,85769356927004),(759,508960090381090833),(760,4169450602749730758703),(763,563012083009683516),(773,1035908187906162790),(775,14942313105852063088706),(776,132502896615563),(777,1080944184179867760),(778,414381198799192090),(779,846763051541749900),(781,702641815480746012),(782,1116972981198831736),(784,563014832191529019),(786,80273610948714),(788,1884387),(790,9261387053816064991401),(792,1121528813870399662),(849,16643973226),(850,549504033309073455),(851,864771402066083904),(852,508960089509019662),(854,80273610948686),(855,1008885488482263073),(858,80273610948698),(859,1008886590141939808),(860,14429937811),(861,436896997308817433),(867,98967590600828),(872,15033663581),(876,15101141148),(880,1121528814205984944),(881,977343248056573984),(933,1597563),(942,1008911880117420065),(947,1121528813870399654),(962,864758206584176687),(965,9224218816401005461676),(981,136902151200949),(987,72844901764127625510502540),(1003,106115221545105),(1006,8855446057364291846193),(1007,1080969473349263407),(1008,1040450275608043655),(1011,123157785837664),(1014,4612122903329330561056),(1018,8781686103768810471592),(1020,1013426478417846350),(1022,508942495175229478),(1024,10268819591),(1028,1523835),(1029,7084387429022752432142),(1030,16108011631),(1033,16644751479),(1034,16644882551),(1035,481917598943272974),(1037,1121524407836917814),(1040,968380584526274698),(1042,118211527385238),(1043,68010047157495888950247560),(1044,15436054647),(1045,131956831346800),(1047,563016481593065532),(1049,14429659278),(1050,14429667481),(1058,14429610126),(1061,12483256378),(1062,136904701403248),(1063,80273610948732),(1064,837749804301860922),(1065,837755852756664378),(1066,869296995013394588),(1068,118210050629785),(1072,117660630048832),(1073,80273610948662),(1075,106114617548957),(1077,14362312823),(1082,7121285487297299619964),(1086,14832705692),(1090,12550611091),(1093,102814740168794),(1095,14430003350),(1097,1008911879848673313),(1100,126458870554720),(1101,136352327721024),(1102,136354475204704),(1105,131951059804241),(1106,7932942210597533524001),(1117,105564794118208),(1118,130857387450534),(1119,968379483135492160),(1128,16107552879),(1130,123152752181295),(1131,123156980162656),(1134,909366),(1135,4611978786491785805853),(1140,132504104665263),(1143,118761685803158),(1145,1121502422705283248),(1146,123),(1148,851282596570955932),(1152,15101264077),(1154,869298093518168209),(1156,15033393248),(1157,55617118538808251510825103),(1159,55616786497414924738887814),(1163,44130884320831242423099418),(1166,80273610948731),(1170,1116976274834137143),(1175,15033294944),(1176,9224214307853307166858),(1177,1013429227600052344),(1178,132506654875817),(1180,1116999922856960055),(1182,463901001410535438),(1183,62871522186868501603516555),(1186,1071962825931726990),(1190,136903694753961),(1194,1008889889078911009),(1195,1080943079768596527),(1197,1008911879311573025),(1202,1008911879848984609),(1203,1049465171511795922),(1208,864770299802632225),(1210,909402),(1215,126453501845520),(1217,10335953035),(1226,12953493680),(1231,9150670551779152240813),(1233,15101296841),(1234,132504104689837),(1237,15034196169),(1240,4612217503663067455550),(1241,1040450275608019079),(1248,10335928343),(1250,1121520016703504534),(1255,9187514500331140153544),(1257,8265006138415116664865),(1260,8781501456184088305830),(1266,900821639964467334),(1267,8892168412026620747834),(1268,5608319148050912501792),(1271,86321730297995),(1272,1080969470195408960),(1277,10268778631),(1281,127008090284167),(1286,136902151151773),(1290,563013731606028348),(1291,131953878491194),(1298,1121520017039089872),(1300,4612235510914348630090),(1302,1121528813870227632),(1304,1121530463808970968),(1309,1085474174569488529),(1312,7084256871918599192640),(1315,6936818043812565958807),(1320,1126006022265520285),(1322,1121528814205984976),(1324,959382729375531144),(1328,1035913683047817277),(1332,5755929149780385038364),(1335,85769491177500),(1337,16779190503),(1338,136349173604407),(1340,16643973175),(1341,117658080182418),(1342,43525720340166386731376654),(1343,123708816728209),(1351,7932780074412939157537),(1352,8117522241875204046988),(1359,14429593735),(1366,118211594018951),(1376,132504104698001),(1378,4612231017210325721117),(1380,508960090113040416),(1389,810742502202146832),(1392,132504104665233),(1393,508960090381475872),(1395,1121528813870096557),(1397,136902151110809),(1407,1228827),(1416,7379494858986439647366),(1422,86321931640974),(1424,6936818046562083356826),(1425,131955691233424),(1429,1008923974476578905),(1438,4612231007314720849945),(1439,8781519470032237764750),(1440,810742502202245148),(1445,98967590600758),(1447,132502896590993),(1452,12550643854),(1455,102814740168758),(1456,106114684625049),(1457,106114214731921),(1458,106115490029721),(1459,106115020071065),(1460,106114483200145),(1467,1966191),(1477,486447590205251631),(1482,508942495779250208),(1486,873796744135131270),(1487,8781487944834846253198),(1488,1121528814339752105),(1490,71938244391981243870298246),(1491,118207634554970),(1492,8781690634857772073094),(1493,707145415577878634),(1497,5608490317826732245016),(1503,4169256924873861890073),(1507,117657945956491),(1508,1035951066040360999),(1513,10537255051),(1514,12550643862),(1522,98967590600794),(1523,118210855911559),(1525,11745304711),(1527,6936818043812565958802),(1529,16779108527),(1532,4612194984015260295197),(1535,837768498281513018),(1546,864793943195304000),(1548,131947905556534),(1550,1035945574924869696),(1561,1008891537675518010),(1565,562985691509030944),(1566,10268844167),(1567,4612194984015260254237),(1569,4612194984015663161404),(1572,4612194984015327404061),(1574,16779190447),(1575,123709555376284),(1579,136904768495797),(1586,136904298914000),(1587,118207634554904),(1588,810742502202212376),(1589,98967590600810),(1591,98967590600782),(1592,15435948079),(1598,136905372475561),(1600,9187564043226314031272),(1604,1008905284121591904),(1605,702645114417979425),(1608,15436791927),(1616,972892429752672403),(1619,909359),(1621,106115489980561),(1625,106115489964177),(1634,10537345171),(1635,11745312913),(1638,10537279627),(1642,1085498367650832557),(1647,10201456664),(1651,1121528813870317752),(1655,4612230989720387510304),(1660,1007694),(1665,4501523500931586908186),(1673,16107036719),(1675,79171347521552),(1681,130857454854339),(1686,689133765914607694),(1688,702640713217089569),(1689,16107135088),(1700,1080962878159519856),(1702,1085498367650799792),(1703,7114334301),(1707,837755303000948879),(1710,15436013683),(1715,869296444452053111),(1721,12483256374),(1722,16644014199),(1729,136351925067834),(1730,9664684048),(1732,106115422855313),(1733,8855301930079440609313),(1735,136355548946544),(1736,126454038716440),(1739,54408008319310178454085665),(1740,869293696008462448),(1741,702623670786973728),(1742,136902151053457),(1743,54408008319293133406470192),(1746,702614873418506265),(1747,702645111263707169),(1748,684626314707836961),(1749,8855139800492855271457),(1753,4612194984015662809105),(1754,4612194984015662800913),(1755,4612194978517702271008),(1762,102262903267371),(1765,53198934853679317580349574),(1767,132504104575133),(1768,10537320587),(1771,4612194984014454841361),(1772,837748703783444496),(1773,102264246067216),(1778,74962256266689966742110352),(1790,8264843975289668591663),(1791,1884271),(1801,6862751798705594515488),(1804,102814740168732),(1807,837749804301860987),(1808,1116995522328051832),(1810,126456723005504),(1812,7084391982655930638369),(1822,14497276099)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577049 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe042bb836f0f11 0x9dc4e243818e06 0x1cc38185711b1e 0x1e642d58b7701ba) (w 0x16ac5bb837b0036 0xdee00d87030f32 0x1e9c6d583610259 0xdf41c0870306f6)) (q (w 0x34cc039412d96ee 0x1c0a039c01b16ee 0x1c8435c87890aee 0x44a039c073025a) (w 0x6c0e5412d9a66 0xd8600d84d28397 0x1c0a1bdc01b0a2d 0x6c13843818396))) (q (q (w 0xad600d82b484e3 0x26c2139c01b04e5 0x6c46f43858036 0xe3600d84ac8713) (w 0xb621c7c01b08b1 0x7430742d98036 0xe6600d849e803b 0xc2a1d1c01b0989)) (q (w 0x6c0f6430b8036 0xeae00d84f683db 0x14621d8c01b0a39 0x6c29243b78036) (w 0xef600d85388777 0x119208dc01b0235 0x6c16e43c98036 0x1ae00d806a85bb)))) (q (q (q (w 0x5fa02cc01b00b1 0x6c2a4417f8036 0x28e00d80a287af 0x57a0b3c01b02cd) (w 0x6c10e415f8036 0x6e00d804c843b 0xdea026c4550fa9 0xd4c3d3437b9056)) (q (w 0x6bc3ad80cc86a7 0x23d408940cd82b6 0x644468812c87cb 0x1254208835287db) (w 0x1dd406682e11a92 0x3640c883ed1b1e 0x3360d7815b09de 0xd4e0c88d3306f5))) (q (q (w 0x3360ad813b019a 0x336066831f06a5 0x44a1a9c0df0275 0x34cc1bdcb771b1e) (w 0x6ac6c743ed8822 0xc5bb83710226 0x34cc3cc87c90eea 0x6ae1f683f70682)) (q (w 0x1ce40e088591b15 0x28a43ea41c18f4e 0x1f241b887a71a66 0x6ac1f983b30eea) (w 0xfec02643418f32 0x7043d387990682 0x20aa026c0cd0356 0x2ddc0d7812d17e6))))) (q (q (q (q (w 0x294208837a8357 0x2960d587751a66 0x6ac0bd85070259 0x333417d412d8eea) (w 0x1cc30984350c9a 0x10ec06c867104f2 0xc7c24e87a70382 0x2943ea812d1056)) (q (w 0x1ce438181ab02f6 0x1dd40268799019a 0x2960d784d6809b 0x13c2066c1af09dd) (w 0x1184241412d835e 0x7060d78bf28357 0x170a17dc4f90995 0xd1419d431f8a12))) (q (q (w 0x64e0cd81928683 0x3fa007c00f0685 0xf3c1ea8a5913ca 0xd0e1b1809e8337) (w 0x44a1a2cd5d0225 0x7431143638b42 0xf3e653811286f7 0x2944171832b058d)) (q (w 0x54433642c7821e 0x56400c432b8c92 0x14b40d4829e82b3 0x8842858319132a) (w 0xfb6040863e8353 0x8846e7899515b5 0x13e4195864d0312 0x2594645863f0a06)))) (q (q (q (w 0xcae0a880e308c2 0x1ca403f84990279 0x13cc0fe89951c4a 0x54c266407f8102) (w 0x62457087c083fb 0x373c2e54189833a 0x1fc0fe818904b2 0x140c195815309e6)) (q (w 0x88c190407f89f2 0x62403f86908313 0x54c0a384ff09f2 0x494560407f8656) (w 0xb44068099026e 0x87c040818d0046 0x674146829e8047 0x8c0e78319132a))) (q (q (w 0x1cac04084f3043e 0x38c195807f1b4a 0x13d4449402382a6 0x2040ff821f0312) (w 0x54431f402d89e6 0x11840a98023005a 0x13fc325407f81c6 0x1184011802d00fe)) (q (w 0x8e0a9815101c6 0xa7a016c293060d 0x2b844ca802d0332 0x234407182311b9e) (w 0x5ec28285070ee2 0x8c1d781470d22 0x8c1d780e31126 0x8c1d7864b08c2)))))) (q (q (q (q (q (w 0x2654634402382a2 0x19c40f882211b9e 0x140c27c817b0cda 0x4fa016c6630a0e) (w 0x5ec2838bd31a5a 0x3bc5bb407f963a 0x184a016c02d00fe 0x331403fc6ad09f2)) (q (w 0x20e0778083010a 0x373c5b380e718dd 0x20c0bd85071a26 0xb6011802d19be) (w 0xebc27f83ed1289 0x1a42041c4f30c96 0x40c041814b0bda 0xb464580e70516))) (q (q (w 0x1a140a5864a8107 0x23a40bd83af0a0e 0x192a041c02d0106 0x266041864d09ea) (w 0x2640a58a6f0d25 0x62016c02d0106 0x1d741a38beb198a 0x5ec283863e8107)) (q (w 0xb401181570106 0x2fac520408388c2 0x2663ae88bb068e 0x34c35383471175) (w 0x20c0aa809901ae 0x118401681570eba 0x15dc16c40838046 0x158c2c485150133)))) (q (q (q (w 0x5d412686ad045e 0x348c0e286250d6a 0x218c0b284450bba 0x35e0b08331064e) (w 0x5f413982af1381 0x38e1218571035a 0x38c2868323095d 0x35c0b084ed02ca)) (q (w 0x22f206bc85110c6 0x58428680d703ea 0x46c35640d7838e 0x63c1ba84aa81c7) (w 0x143428481c302de 0x6ec0cf830081df 0xc8c5d48d23095e 0x4de27f8742824b))) (q (q (w 0x6260d781f30085 0x1ab40c4857105b1 0xc9c0b281250c4a 0x1ad443180d702c2) (w 0x24741eb886281af 0x145404c86b4824b 0x12ac09282270b12 0x3bc0e1816f031e)) (q (w 0x13cc28686ad0c4a 0x59443180d70bba 0x5841918327065a 0x14143a581128133) (w 0x584431857502f6 0x58206bc0990c16 0x324408940ef8e86 0x6262ba86f0824b))))) (q (q (q (q (w 0x3bc28181130c16 0x5843a580990c16 0x28c2077c0170133 0x44a0c6ca2d0392) (w 0xa453c818f8046 0x213c21d86b48333 0xdbc68b8ccd153e 0x16741638688833b)) (q (w 0x6642cb831b1012 0x1eac6cb4199828e 0x67e6ce867f1b12 0x97c5ff810f034d) (w 0x67c506836f16d2 0x67e0cc8d9d028e 0x18920d3c5710779 0x44c0578d490bee))) (q (q (w 0x234165884f033a 0x2da41518809027a 0xdbc6668a0d1b3a 0x67448b408d953e) (w 0x4140d6c36f0d6a 0x2da46668c6f011a 0x5440118029141a 0x6640cf8d9d153e)) (q (w 0xa8c404818e8377 0x1c435441c5833e 0x17620e3c0dd027e 0x80c10f817b00ea) (w 0x1e409e804b1b96 0x1a441b881c70c36 0x1a240e280af0d26 0x36740cf81bb1b4e)))) (q (q (q (w 0x6640a38029153e 0x4fc5e98a8e80eb 0x373c1168306833f 0xdc453e864d06b2) (w 0x15c44bf86430c96 0x31f456d41bb941a 0x36141c741c59b9e 0x28340e2864d0c7e)) (q (w 0x18fc0cf80710376 0x5440cc80751916 0x12e464540758052 0x13c007415188c2) (w 0x9ac634815905d6 0x129c0cf836f129a 0x56603a8151141a 0x5641fd8da90549))) (q (q (w 0x129c3178663072e 0x44a0acc07502a2 0xb40ac8a7903ee 0xa403a8151094e) (w 0x5461f7866880eb 0x1e9a0acc36f0a8d 0x6663d280691bae 0x1eb20cfc8990225)) (q (w 0x3b4042817b0332 0xdbc087810d0d6e 0x1d43b581590c8a 0x5640cc864481db) (w 0x3c41a3817b0f5a 0x1d43b580ed0276 0xb8c12d8bee8377 0x3c402880490376))))))) (q (q (q (q (q (q (w 0xdbc076813b027a 0x260c35b40ed80ea 0x2a7c15186b91866 0x1eb46fe871681e3) (w 0x191405c817b01e2 0x544076868b0286 0x344c08940ed80ea 0x9b440482310377)) (q (w 0x4d405a89c514f2 0x24ca09ac0470232 0x7a4001846f03da 0x214c70f86ad0a0e) (w 0xa409a836f14fe 0xc6209aca9f01da 0xfac208842b012a 0xf5c001846f08e2))) (q (q (w 0x2a7c0b28e1f012b 0x1ab428380dd01d2 0x4d409d813d01ba 0x4d654f80ed0052) (w 0x1304627841106d5 0x9220e2c3310802 0x7140d782b30912 0x25409d86b91042)) (q (w 0x213c356859d0a0e 0x1ad40b2813b027a 0x2a7c35c81e101ae 0x6bc2b8818a812b) (w 0x16741eb418b8b3a 0xd9c1938336838b 0xb7c0e280030086 0x1ab4283818b0586)))) (q (q (q (w 0x35c35a8165109e 0x10e54f86b903c2 0xc541158257048d 0x25402182b1062e) (w 0x3b401481351b12 0x11bc1eb80028087 0xe7c6898177012b 0x202436c893f0752)) (q (w 0x33344c181170096 0x3b401480430026 0x18e40a1867e8087 0x18fc0a1868481af) (w 0x29e209ac10d0a0e 0x71e23781130822 0x44a0e7c3d70006 0x16ac0e741e994f2))) (q (q (w 0x43407e80d7026a 0x10c03a81510052 0x376c0e3413581da 0x50c07680290006) (w 0x71e03a81510086 0x50c0e38dd907ad 0x10c03a81510052 0x1a242d58372838f)) (q (w 0x10441a48a7901ae 0x268c23881d50812 0x1d40a8800308de 0x10c09a81c70026) (w 0x2a4209ac02901da 0xd8a0e3c40904c2 0xa409a81cf8ae2 0x50c3494135994e))))) (q (q (q (q (w 0xdc1a941f18c9a 0x10c0f08047010e 0x50c3414037826a 0xe343b240478c7a) (w 0x10ac0f1822e826b 0x38f42088933026a 0xca41938331065e 0x3a6076836f01d2)) (q (w 0x104409aca790035 0xc0bc84a083c7 0x78c2378473088e 0xa4653803701d2) (w 0x1a6201bc04301da 0x4420f1c6530286 0x3f427d80290ad6 0x9a417181e303e2))) (q (q (w 0x10c01b81e10af6 0xf3a088c07502a2 0x75400181f387ce 0x7d6014856b0026) (w 0x7f61a980870279 0x7fe0f08431010d 0x37c00c81431c31 0x7840fe81ff027e)) (q (w 0x11c0ea80030d72 0x4440fa81fd021e 0x10c0f0807502a2 0x1942088c0ed006e) (w 0xeb20fac6970286 0x2404239887d036a 0xf840fa841108de 0x3b4021807502a2)))) (q (q (q (w 0x2c8400741118222 0xb4c18a808700a2 0x4445ac810f05c6 0xde01b804303c2) (w 0xcbc1f089330a29 0x87c040835a8087 0x5c00680990fae 0x59c3a941118026)) (q (w 0x11c07484f30a06 0x1d0c44780cb0222 0x1d40a880290646 0x11e01b817b0322) (w 0x1b1c635827f0631 0x5b40b48019053e 0x7e429886130d5a 0xd1c1b7841102ee))) (q (q (w 0x1fc08940e990ce 0x5e41f385710a62 0x11bc2398003088e 0x3a61b7834701d2) (w 0xf8418281b50941 0x7c414383b68223 0x4440fa826d0442 0x3a406b800303c6)) (q (w 0x5ec0c88029008e 0x11cc03a8151006e 0x446076846f0872 0xc07e8ac5076d) (w 0x11c40d481e303e2 0x10440fa819101ae 0x1d40a8802901d2 0xdc0bd80470222)))))) (q (q (q (q (q (w 0x29e41b9407581da 0x3a6404837281af 0xa42088a790322 0x1d41ce803702f6) (w 0x3b4023811102ee 0x23e40e6835a80eb 0x32ac10f808101c2 0x11c03a8a9f0fae)) (q (w 0x3b401b817b0322 0x11e1f38058806f 0xc4203ac4130939 0x3b614880fb0346) (w 0xfc207ec1ed0051 0x2a400a8b610522 0x4140d681188223 0x2420a8ca9f0112))) (q (q (w 0x15d453c860b1902 0x5a45f2859d0226 0x13c0888165109e 0x329c4478a9f106a) (w 0x3641da817b1066 0x5ac1b6801a82cf 0x13c65381671b12 0x20cc54f888f106a)) (q (w 0x59e06c83b502f6 0x58e0b2816306cd 0x5ec0b2cca707c9 0x9ac20c8a79010a) (w 0x48448741a99066 0x359c08941ad862a 0xb4081859d035a 0x213c0b486b717ca)))) (q (q (q (w 0x20d4419804f0222 0x364447816700ea 0x6d601480370352 0x21c10989d9062d) (w 0x10ac06a84a50946 0x21541fc841907b2 0x331413b80b308ba 0x6a40da816b0d72)) (q (w 0x20cc027802902ce 0xdc06c888f106a 0x105c4fd8b1081ab 0xc5413280ff01f6) (w 0x5c406c8833132a 0x35407dc0370516 0x2a417980ec81ab 0x5bc0b486b9198a))) (q (q (w 0x20d4419804f01b2 0x388418380908153 0x110449e882f0c16 0xbcc0c8888b02f6) (w 0x213c16588350c36 0x6b4090890a81db 0x1c444780a901da 0x4441018833009e)) (q (w 0x36418a831903a6 0xa140dd40a9906a 0x3b60bd808707ba 0x61c68181231865) (w 0xb2c18781d901da 0x15c40828833009e 0xa4400a86b907ce 0xa406a80fb0152))))) (q (q (q (q (w 0x364447847b07e6 0x331441a80b5041e 0x84c04340ed806e 0x5407683171966) (w 0xa4441a8833009e 0xa406a80fb0152 0x62c3564015806e 0x1ad408c81910f16)) (q (w 0xbb41dc40ed8492 0x36444780e1041e 0x144c6cc802c8223 0xecc1f983fb071a) (w 0x44435b843b0866 0x41418b80ed0d6a 0xa5430e884f07ce 0xa406a80fb0152))) (q (q (w 0x20cc027801502d6 0xdc06c888f106a 0x83c50a86b6805b 0x5ec28386ac81db) (w 0x66c35b83b5070a 0xc94125846f066a 0x36435a80ed0986 0xb41658553009e)) (q (w 0xa5400a884f0c3a 0x20d4419804f0152 0xa406a8571006e 0x104c413401581f6) (w 0x542188832805b 0x1eb200ac03701aa 0xde39f865302aa 0xecc4b881310865)))) (q (q (q (w 0x82440b87a48153 0x2a438b86450e62 0x4ec0828071155a 0x37c0458beb02f6) (w 0x5403e875d10b2 0x5408d895a8153 0x54045817b14f2 0x1064135408b8052)) (q (w 0x1d7442c808a81ab 0x1f45f58015005a 0x37c09d80d5003e 0x40420980a8805b) (w 0x7e00f80df005a 0xb61fb84c307f1 0x1cd432481550f45 0x2a603d81128117))) (q (q (w 0x7e06f801f027d 0xd4406f80090059 0x229406381f081db 0xc08783ef03aa) (w 0x2a7c09f813b12ca 0x37c0068009002a 0x1c440540fb803e 0x176432541018fbe)) (q (w 0x4040a786390c7e 0xfbc0ea817b0fbe 0x25940018071010a 0x3400a8a9f027e) (w 0x1c607d801f01be 0xc9409d40ed81da 0x3ee06f83f508de 0xf1c042804702f5)))))))) (q (q (q (q (q (q (q (w 0x259401580fb0822 0x3b400a801f00fa 0x18ec0a18680803f 0x7c09f402b819e) (w 0xdca00fc07101be 0xdb4089404787ce 0x1adc1b682f080e3 0x5ec0dc8507003e)) (q (w 0x3dc06c875d076a 0x1c40f74085802a 0xa40dc8507010a 0xed40bd808f003e) (w 0x5407b80d90eba 0x1c403c813e80e3 0x5407b80d90eba 0x5ea042c15900e3))) (q (q (w 0x6ac45f408f879e 0x38a067c01501b2 0x5ec2b8834b077e 0x7c1da8523081a) (w 0x3aa071c0cf0052 0x5407180ed8356 0x1c4666808500e2 0x2740d18040810b)) (q (w 0x43425440418136 0x26ac1bc80408137 0x1e402d809b0896 0x16e00f80d9019e) (w 0x26e038801501d9 0x1892053c10b014d 0x213c16782ad0366 0x5ec00f80150d4e)))) (q (q (q (w 0x27bc03380a7076a 0x27bc03380a710a2 0x1892033caff003e 0xdbc2b888510716) (w 0xed40bd80670006 0x27bc014801f0136 0x19e038808500b6 0x9140b9834d0151)) (q (w 0xed40bd8507111e 0xdbc35386ad0356 0x27bc014801f002a 0x19c038808500b6) (w 0x81a02dc07102b2 0x374400a801f06de 0x16c00a896501b2 0xc24131405b80e2))) (q (q (w 0x19e0bb846f0006 0x223c107814f1765 0xc9c00987290c7a 0x1c600f801507c2) (w 0x83c41283d102e5 0xac1f7408581b2 0x5403380850137 0x216038817708de)) (q (w 0x104c0868063038d 0x18c24386a680c7 0xdbc23a841307d2 0x18e00f80150892) (w 0x54209802b07d1 0x26e00a809a8057 0xbf2015c02b08e5 0xae038802b00c6))))) (q (q (q (q (w 0x20d44198093104d 0x53c1668c670826 0x1a9c00c816d02d2 0xdbc038801f002a) (w 0x20d40ea836880c7 0x24c22480848127 0x18c0868bd30092 0x83a015c0710056)) (q (w 0x4ec0278119016a 0xac04d80d91066 0x5b414d402b80b6 0x29641df80ff007a) (w 0x54129834b07aa 0x104c47780bb003e 0xf6209847301b2 0x1fc031cb4f02f5))) (q (q (w 0x21635680990a0e 0x1cfa04cc00308e1 0x1c2c340873d050e 0x5145348696814f) (w 0x10e41308031014e 0x104400a801708e2 0x2141c6884e814f 0x104404c80a70c3a)) (q (w 0xf41f7801f08e6 0x5141548b408133 0x1a9c0b6816b02d2 0x29e422801f002a) (w 0x213c309820b1b3d 0x1a9c0b6816b02d2 0x29c040817b09c6 0xe4400f801504a6)))) (q (q (q (w 0x29e1f78e3d0752 0x1fe41a784f901f9 0xe9405384091266 0xf404c83a9073e) (w 0x15204cc02b00b6 0xa400a83df00d6 0x4c1cf8177074a 0x5dc04a802880ab)) (q (w 0xac04c8013073e 0x1540bd8d1300b6 0x16c01583a90132 0x5dc02f804080ab) (w 0x7c2958473081e 0x26402a80790026 0x5ea015c05b0056 0x23d401540418446))) (q (q (w 0x319400180928057 0x1240098a790ae2 0x260c06c809b027a 0xac08b813b0052) (w 0x6440bd8d1307ca 0x20cc63440498056 0x5b40b4816b029e 0x6440388019010e)) (q (w 0x5401586b90d4e 0x3844524055803e 0xac35c86a7007a 0x10a02dc01f002a) (w 0x218c02d804383da 0x16e015801f0d72 0x86c02d859d174d 0x15401e88a517aa)))))) (q (q (q (q (q (w 0x5468980490d4e 0x6440bd86b9003e 0xe3410d40498056 0x2294001861d17aa) (w 0xea401e812f18ca 0x1a9c35680550a0e 0x5ec35c801f002a 0xf6024802b0322)) (q (w 0x1560fc806705f9 0x260c09d80d90136 0x12401e8013022e 0x38a409d403d8056) (w 0x3dc3ae80d901e2 0xf4015801f002a 0x5640a980ea803f 0x7c42c815712ca))) (q (q (w 0x5600a802b007a 0x15d42b8826f0c15 0x167457181130c26 0x1ae400a86b5033a) (w 0x22404286ad10c6 0x2f5406f86b90436 0x58a00fc0f1199a 0x21400d402b82da)) (q (w 0xf66668a9f06de 0x22453a81510119 0x1ab4431808501b2 0x333454f836f10a2) (w 0x544356403d807a 0xdbc666803d0276 0x1fb4427403d953e 0x5405786130416)))) (q (q (q (w 0x5ec089885110c6 0x387c01e80eb010a 0x12654f836f199a 0x387c02480530225) (w 0x33344318851010a 0x5454f836f02b2 0x9e4138401f803e 0x16e653821c8093)) (q (w 0x17e388802f0de5 0x19e09d80d31755 0x19c086810b0c49 0x5343488067987a) (w 0x118439b88930d5e 0x1dcc1c787c880d7 0x31aa042c28500e3 0x1ac17482eb16c6))) (q (q (w 0x87c11881268113 0x194635828b0622 0x241400a811f11ea 0x1c2032c06b0112) (w 0x47c47a83110462 0x2360358089002a 0x1892049c23301f1 0xd5404e806f009e)) (q (w 0x4ac09984390126 0x1f341fe80650eae 0x89400a803b052a 0x2414046828b18d6) (w 0x282037c06b0112 0x1bc06180f5010a 0x2341458c6b044a 0x5408f88f50eae))))) (q (q (q (q (w 0x1940358089120a 0x1bc05e861680df 0x19ba032c08900ca 0x47c47a8065031e) (w 0x20c0894065802a 0x47c47a806500df 0x23d40384065802a 0x12c3db8015023e)) (q (w 0x1ac03c813d027e 0x51c337814b0c96 0x23a025c0650d22 0x12c31280d3076a) (w 0x5408f88f5187a 0x52c32581470cde 0x5ea025c0650d22 0x34c08c4065994e))) (q (q (w 0x87c1da825d05fe 0x1962798065198e 0x30f444284b50c49 0x19c03283e480d7) (w 0x1a8c4a6809080cb 0x19402980af023e 0x1c7c380804b07f6 0x1a4421e825100d6)) (q (w 0x196025879700ce 0x19e0258d4f04a1 0x31aa035c24f0ee5 0xc542c9894d04ce) (w 0x13c05a862480e3 0xc540e9807080f3 0x1e2038c29515d6 0x20cc1a5883504d6)))) (q (q (q (w 0x1c43e683fd0f0e 0x192c025806b07f6 0x7443fa406580ca 0x7741ac84690a52) (w 0x2e846268201054e 0x1ae3e6850b0442 0x101c03588f506e5 0xfec0328b2b0cde)) (q (w 0x1c7a032c46100ce 0xf3428682bd00a6 0x1c0402580650ae2 0x2bc137871e80cb) (w 0x19e1e687010ae2 0x1f241ca8d4f0541 0x19e3b9804b00ce 0x3e06d810d001d))) (q (q (w 0x329c47a80670225 0x5ea032c06502f6 0x307435d4067842e 0x1c60be827080d7) (w 0x44a03ccdb30c6d 0x12dc3bc4085942e 0x72c04f408995c6 0x23e0e5803a811b)) (q (w 0xb3c44e843b0af9 0x24e44d87071aea 0x1f4a000cd130001 0x5ea044c4b70112) (w 0x188439c40958a1a 0x26638587370e7e 0x5ea04dc50b02f5 0xa3c2c8409d989a))))))) (q (q (q (q (q (q (w 0x95408940a183f6 0x72423583f2814f 0x5ea054ca2d031a 0xb944b340bb97e6) (w 0x88c15540bd8b2a 0x33e05c817a8187 0x23a069cb3d0cc5 0x12c46b408f802a)) (q (w 0x12c3d240db875e 0x38e03287a48097 0x2cfa075c22104d9 0x88415b40ed8102) (w 0x3e60ed876881eb 0x12ec66a8c57060d 0x15c41b940fb98fa 0x15c418e40fd87ce))) (q (q (w 0x88410840ff87ce 0x114456289748203 0x10fc11083330d0a 0x69c11c84ff075e) (w 0x38c07f850901f6 0x202406b40fd81fa 0x3640d481ac81af 0x17207fc295106a)) (q (w 0x1ab46da863f044a 0x280c0bd8c6f0122 0x14c234894d08ba 0x1c443ba877b00be) (w 0x1762bb800500f6 0x17e20c894d01fd 0x86c427802f1365 0x15dc002807b0e4e)))) (q (q (q (w 0x42e6da863881ff 0xbc6eb8a030031 0x15dc002807b0216 0x5ec02981bc8033) (w 0x3e00780ff0032 0xbc0bd810b0e4d 0x3c0ca84950432 0xdbc01e8a0d00f6)) (q (w 0x10d2007c577000a 0x1f543cc864d0876 0x1401e805f001e 0x1484349400f8aee) (w 0x1c843ea80198f32 0x3a402e800f1b36 0x3e07180fd01ae 0x5fc3f381590009))) (q (q (w 0x1eb40bd81990c8a 0x3e00780b90ed6 0x20ca01ec07b0745 0x117202ec8351aae) (w 0xe0c05a80b30856 0x353441a80d900ba 0x34c1998319062e 0x10fc22889750442)) (q (w 0x13cc6ff84ff075e 0x3e202ec80903d2 0x174002811309fe 0x1a440480e314f2) (w 0x17628480fa800b 0x3f40078005007a 0x1c246db86f6800b 0x17e46e80c4801f))))) (q (q (q (q (w 0x1bcc37c800f0e05 0x17e002805e801f 0x19f2034c5570065 0x204c034c0690a42) (w 0x10ec07186f30dd6 0x324203dc6f90dee 0x10ec03d805d00d2 0x3c384805f0dee)) (q (w 0x1bac37c86f301c6 0xfc2374005800a 0x87c0bd400f884a 0x176208849c807f) (w 0x21a02fc50b0201 0x8840bd406983c2 0x21e0f081c280f7 0x143a040c08102f5))) (q (q (w 0x78411b40b383c2 0x2e65d2817a816b 0x5ea062c1e11751 0xf6c0bd40d397d6) (w 0x3e60f0863081af 0x117a07dc1e11261 0x18440bd40fd83c2 0x2460f0809081ff)) (q (w 0x5ea080c1c102f5 0x7840c9410b928a 0x14e029817a821b 0x5ea088ca3b02f5) (w 0x940bd4119868e 0x46e0f3817a804b 0x5ea090c1eb02f5 0x6440bd412383ca)))) (q (q (q (w 0x4ae09c817a824f 0x1f72097cb9f02f5 0x3ac0bd413183c2 0x36e0f080da81d7) (w 0x5ea076c0ed02f5 0x3d40bd40c38186 0x17e02f817a81eb 0x3be006801301dd)) (q (w 0xe8a01dc0150075 0x4ce002803b0aee 0x4e601d85770035 0x3b44ca810b0601) (w 0x25408d803f0102 0x15dc47a80cf00de 0xfe09980050076 0x1401f80db0271))) (q (q (w 0x1be00a8a7a807f 0x1601f80290009 0x5aa01fc00303a9 0x267c07f815d1942) (w 0x142407a805f00f6 0x3aa03dc005067a 0x23202fc05f1b9e 0x4d440483d700ba)) (q (w 0xc1a075c005019f 0x3b625d841f0902 0x17a07acb7701d5 0x37fc49a8ca700f6) (w 0xcea02fc0f501d6 0x24d4076807b8606 0x3d402f803d097a 0x4dc3ab405f800a)))))) (q (q (q (q (q (w 0x17e075805f01db 0x1bac16a8c3f0ded 0x1c0c38480350cfa 0x148437b40eb8e02) (w 0x1bac38086f30e12 0x1402f80350cfa 0x331409580b8800b 0x11fc08880d31a62)) (q (w 0x7c324405f82a6 0x3bc03182f68173 0x33143ae405f80be 0x34c08886b700c7) (w 0x52431f40d38e9a 0x7c31d40ef8d0a 0x42e21d854481eb 0x339c14b828f060d))) (q (q (w 0xd9208dc1df046a 0x2592099c5a10ae2 0x18e040812b00c6 0x20639c84f50e6d) (w 0x6ec09982a70175 0x21205dc5710b42 0x310c38a40859096 0x7c17d86388257)) (q (w 0x1c5c388812b0062 0x1c9c26e80050e16 0x15dc04f871f0e42 0x360c04f805d010a) (w 0xc605d80850aee 0x4ba042c3fb1c25 0x23a038c0cb00e2 0x1c409e412b96ee)))) (q (q (q (w 0x18e0028063027e 0xc402980050131 0x54430811280e3 0x20440480710133) (w 0x3d404b4071800a 0x218439589f11bae 0x1cdc39c88090226 0x14398873f0102)) (q (w 0x14040809900e2 0x14c07440719012 0x344c00d40538062 0xdec0cb408180a6) (w 0x137c1ab83cb0ffa 0x13942f88ac915c6 0x1f3c3dd8dc50ef6 0x14c038820b1a26))) (q (q (w 0xc41058c3b0102 0x6204bc05300e2 0x15dc04f8775003e 0x1f241dd89570f0a) (w 0xc400280970faa 0x14c68980711012 0x660028053016e 0x6600c88090255)) (q (w 0x15dc017849d013d 0x6401880bb0102 0x192c0a486908033 0x20240478018805f) (w 0x44403b401996ee 0x18c13d89251272 0xea4020839a8063 0x1401840418136))))) (q (q (q (q (w 0x6401c803d0a12 0x1419c870a8063 0x9201cc8090032 0x1c9c38b8359010a) (w 0x6c2bb80af013e 0x73c00c8135007a 0x46402f80d2804b 0x9406189550eba)) (q (w 0xf42848005039e 0x9601c81350032 0x684120834b0531 0xd646738a3108b6) (w 0x27c3938717010a 0x1400d8577015e 0x6401280f9047e 0xaaa029c135007a))) (q (q (w 0x554050863913ce 0x12ec002871713a6 0x9407c823f0072 0x14c09a803d0032) (w 0xe8408d815680c7 0x1eb401b81530452 0x295437082030776 0x12c0318b8b09b6)) (q (w 0x9407c847700a6 0xf44048019000a 0x960678039026a 0x8c04181110cbd) (w 0x36c01887290e62 0x1426680248047 0xde11c80248063 0x10fa01cc4510049)))) (q (q (q (w 0xc401b803919de 0x640118031804a 0x3ba011c005004a 0x19ba017c02f09fe) (w 0x198a01bc64b029e 0xdc27f863f029e 0x104266802f05da 0x8c07680050032)) (q (w 0x946538031004a 0x8e408589748047 0x1422884cd125e 0x6401e8023004a) (w 0x6e408c805e805f 0x12c27f84cd125e 0xf42848005005e 0x1e5a017c0250032))) (q (q (w 0x1cdc38f87cf0216 0xbc28088d501b6 0x640118025000a 0x6c42384025807a) (w 0x1444426807a805f 0x5e40174031897a 0x21340128031058a 0x64288803d0046)) (q (w 0x137421d827c8033 0x1bdc3808709059e 0x1bb437587030df2 0x8e4048019000a) (w 0x8e011801901d5 0x1cfa012c0930ded 0x2fc39f402f8732 0xde001833e8063))))))))) (q (q (q (q (q (q (q (w 0x237200ec01d0409 0x9400d80398032 0x6e00c80050dd6 0xbc403681d51025) (w 0x6437580391ae6 0x64014801b0046 0x7c21a86368037 0x44c085843b1922)) (q (w 0x6c01188090e12 0xa437580050dda 0x1bdc37c80390de6 0x41c30a40058032) (w 0x1433e86f7087a 0x6437986eb0df2 0x20242058708800b 0xdc41a0867d0dd6))) (q (q (w 0x6437986f70e02 0x16011801b000a 0x1600280190de1 0xb7c00240198546) (w 0x8e11e80048037 0x12012c1170009 0x4540024039821e 0x1061718004807b)) (q (w 0x12025c2c90009 0x6bc00240538582 0x18e170800480bf 0x12036c1bf0009) (w 0x222c0024071910a 0x1ee4d2800480ef 0x12040cb5f0009 0x9bc002408396b2)))) (q (q (q (w 0x23e1868004810b 0x1200cc0191865 0x291c0024093982a 0x2665f78004812f) (w 0x1204dc6b90009 0x386400240a19b12 0x2de0ad8004815f 0x1205dc8590009)) (q (w 0x3ec00240bf858e 0x33e07e80048187 0x12069c62d0009 0x42400240e990ea) (w 0x3b6080800481d7 0x12052c0a50009 0x4b400240cd819a 0x3d63d5800481df))) (q (q (w 0x12058c0b10009 0x11400240fb824e 0x1360268004808b 0x1e42002c0f10009) (w 0x17c04e40f185b2 0x1dc05586ac81fb 0xc72055c03d004a 0x40647a80fb1922)) (q (w 0x6da083c01b16c9 0x612084c3090786 0xc240db810907a6 0xd7415f41098822) (w 0x273c51283350626 0x1be2084c4110212 0x1c0c380870900f2 0x25c05680d68217))))) (q (q (q (q (w 0x19c182831f0152 0x25418381d715ce 0x3f411f812101a6 0x11a033c101013a) (w 0x3b407d809f0ade 0x1c466f40478202 0x2374228855305de 0x3ec058809f0792)) (q (w 0x3fc033812302d6 0x404022817502de 0x11c042804701f6 0xe1c2c840458202) (w 0x6e00d88f2808f 0x38a033c3cf0089 0x1cc30940958762 0x27606d811280e7))) (q (q (w 0x4f409d802700d1 0x2b61a8802c8153 0x3122058cd5d00b1 0x1c2438187010886) (w 0x15c437c86ed0cfa 0xd8404f801f077a 0x2e9c0e2886281a7 0x1a40a0821b01ba)) (q (w 0x15c408540d7808a 0x1141f387df0226 0x36dc35b40d381a6 0x1ad442786ad0c26) (w 0x31e063873881db 0x34e0228d1301a5 0xd1407cc0f90089 0x34e1f380d3047e)))) (q (q (q (w 0x872062c5090189 0x2f9c01640d381a6 0x2b2016c00901be 0xb72056c0df007a) (w 0x329c06940df81f2 0x6c12f40d3808a 0x47207cc37f016a 0x3e207ec13d07ae)) (q (w 0x18c00840f980da 0x3fe09d80f5012e 0x18e0ba80630131 0x18c05a801b0021) (w 0x35c16e837f01f2 0x11465383e701fa 0xf9c11f80df01a6 0x11a00dc045194e))) (q (q (w 0x6544a68293034a 0x4f407a805101fe 0xf9c00d8344808f 0x6e04d8045194e) (w 0x4f463e805101fd 0x329c00d83428133 0x4f200dc04507ce 0x3c43b540b580fa)) (q (w 0x1c05a80a881af 0x192003c0450036 0x5ac2b886c70156 0x64040816902da) (w 0xf9c01e802501a6 0x2b40584019800e 0x6400383e7008a 0x27c2b781f2800f)))))) (q (q (q (q (q (w 0x1e02280070033 0x5840b682f5012d 0x6e4c1813b02d6 0xc4c15d8b231449) (w 0x2fe440d40658822 0x19f437b87010e12 0x1941e785710dda 0x1c02281090926)) (q (w 0x1d9c1a2406587ce 0xf9c11f8065021a 0xb7400d8045194e 0x6e0228ca707ce) (w 0xf041d580e10c99 0x154063857104f2 0xb3400d8083006a 0xd0c02283e7000e))) (q (q (w 0x6e0228ca707ce 0xf9c00d809b0685 0x6e0168045194e 0x6600d80190089) (w 0x36404f856f079d 0x64022813b07ce 0x189461f861a8033 0x1cc06e8ba70436)) (q (w 0xb2c02081810686 0x21c06180530bba 0x260c0508ca7173a 0x4ec09e8027008a) (w 0x16a003c3e7000e 0x4ec0138069008e 0x1e0038045027a 0xec2b783e700cd)))) (q (q (q (w 0x202003c0070032 0x35742b8809f015a 0x2fe405b40198ade 0x2bc0498625109e) (w 0x6e01e802500ee 0x1c1f380190225 0x213a003c045194e 0xf401286250156)) (q (w 0xb65ca804c8033 0x132020c1650089 0xc40264047977e 0xc600a872b000e) (w 0x1cfc39a857502bd 0x1c39b8031010a 0x1cc2018c7310dda 0x33a029c65f08da))) (q (q (w 0xe44c1806f0012 0x1c02280f712ca 0x27c4042806a8013 0x1bb4003800900a6) (w 0x197c3988031013e 0xe443ef84788063 0x1cfc512898309ba 0x280c00180930d4e)) (q (w 0x1cac02287390166 0x117439b805f0bbe 0xcfa029c0070822 0xd0404282d110fa) (w 0x17c2ef841100a6 0xbc0224053800e 0x14c430802f8e6e 0x24c09e40318062))))) (q (q (q (q (w 0x226c0174053818e 0x2efc37c402f8062 0x5401640318cd2 0xf8c022802f000e) (w 0x15600a8b94805b 0x14bc2bc82d70ad1 0xa0c34f86fb0e12 0xf840228d1304f2)) (q (w 0x16e003804d002a 0x16c33b829d0cdd 0x1342bd804500aa 0x1140188493000e) (w 0xbc003804d002a 0x1c026801513d2 0x177a018c045005e 0x17c01880558166))) (q (q (w 0x72a018c007008a 0x16e1ff865b03ee 0x19637c89090395 0x16c3798cf90395) (w 0x34cc1c0405b80ca 0x344c004805b1a26 0x26018809f008a 0x204c1f2402d805a)) (q (w 0x1146898009005a 0xad405c8a608013 0x15d413c843b086a 0xf946c8882909b2) (w 0x541c4402d802a 0xddc00e830a8063 0xfec2018405017a 0x9d41408251002a)))) (q (q (q (w 0x7c33e82db0062 0x1bdc21d84350c6e 0x1a7c37d865b0e12 0x540228ca7005a) (w 0x67c0538007010a 0x2140228ca711ea 0x4a435d401d800e 0x19b200fcca70226)) (q (w 0x7c33b866f02be 0x114653852f008a 0xbc00e8c91013e 0x7e0048007010a) (w 0x1be45e480d10091 0x27c648801f0cd2 0x1c0228085003a 0x21200ec009005e))) (q (q (w 0xf92004c009000e 0x1146538009102a 0x204c0204009803a 0x11402382cc803b) (w 0x2340178009000e 0x7e0228ca711ea 0x7c01d857707c9 0x1c2200fc045194e)) (q (w 0x19f438186f717f2 0xbc00f8701006a 0x104401b401f8012 0x32440b2402d800e) (w 0x11400f8085005a 0x102004c009000e 0x1c0428009102a 0x8ec1394009803e))))))) (q (q (q (q (q (q (w 0x2d421a8648803f 0x1a3c3e3860b0886 0x3674144402d8ee2 0x440368062805f) (w 0x11424a8a03019e 0x113400380cd0136 0x1c02f80bf0da2 0x3b454f88a28023)) (q (w 0x44012803d0542 0x17c05f86d1010a 0x4c40794011800e 0x1eb43b5800509d2) (w 0x38c022804d0022 0x14040468007010a 0x23d4022800901c6 0x38c28083e4800b))) (q (q (w 0xb2008c0450012 0x29400885750132 0x177c05980bf0c52 0x14003805f0012) (w 0x10d44bf4011808a 0x9542ba860b153e 0x23d400880250226 0x29402280e30a02)) (q (w 0x2fc00286290da2 0x46003800900be 0x38c008889901ad 0x140928009000a) (w 0x24071850111ea 0x2540044005808a 0x23d40028a79008a 0x46003805c800b)))) (q (q (q (w 0x4f45e38027019d 0x9e00380450276 0x177c27980110119 0x19a008c00700be) (w 0x2ca016c01114f2 0x17c2ef8045007e 0x8ac02b4031800e 0x4fc07780210512)) (q (w 0x3794050807d010e 0x9c01280190db2 0x17c05f8045010a 0x12010c009000e) (w 0xa82002c8f5005a 0x1bdc21e80851832 0x17c05f867d0df2 0x36745a5402d800e))) (q (q (w 0xf1431b40378142 0x1bdc21e808f006e 0x17c05f867d0df2 0xae43834037800e) (w 0x10f40168629006e 0x2fc33e865b0dee 0x2437c800700be 0x3cc3844037800a)) (q (w 0x11c431b8391041a 0x1c0c022800305f2 0xdc3798701010a 0x1bda01ec005000e) (w 0x9c384810505ce 0x19f438086f3007a 0x1c02f80bf000a 0xc401b40098012))))) (q (q (q (q (w 0x141429740278012 0x324402280050dfe 0xba002c009004e 0x2607a805f0142) (w 0xec2bb809d0089 0x9e47a80050052 0x9c008802100b1 0xec014857711ea)) (q (w 0x160228005002a 0x18ec61e807100a5 0x1cdc39c873f1b6a 0x4600280450e62) (w 0x10643f0801b0275 0x11200ac00501b2 0x47409e401b8d4a 0x30f400d85770102))) (q (q (w 0x21aa010c00500e2 0x6c2bb811f00f2 0x5404f80650042 0x441058d1311ea) (w 0x260c3094011808a 0x561be8c3d016e 0x44381804d0119 0x23d400380451a26)) (q (w 0x344c47a82148023 0x200dc0450022 0x29e444e87071832 0x1c022804d0756) (w 0x6c051801111ea 0x1140088d1311ea 0x33a000c007010a 0x36c1f240119306)))) (q (q (q (w 0x401d80290aee 0x540024001808a 0xfdc1af80c8802b 0x36405d8419074e) (w 0x140388c3d000e 0x644c180228037 0x6c47a83931922 0x1c461e800700be)) (q (w 0x4200dc629000a 0x6c40a88f50032 0x30f40008007008a 0x10d412a4011800a) (w 0x23d4089889912fe 0x4400280bb0da2 0x66000804518e2 0x6400dcc9107c9))) (q (q (w 0x66000804518e2 0x32c028801f0095 0x60c09d80a9027a 0xec01485730072) (w 0x4400c808b0eba 0x1c02f80450002 0x14c06388008003 0x1c03a401180e2)) (q (w 0x8400a4019800a 0x313c2bb8034802b 0x23d400a8b230226 0x29cc0018011013e) (w 0x17c212846f08e6 0x11465380050002 0x644094003800e 0x402288f5079e)))))) (q (q (q (q (q (w 0x15402240038006 0x46001800700be 0xc008803f0035 0x40038045194e) (w 0x11468983e48003 0xe014803b0aee 0x24246c285ef1a65 0x11468986d10226)) (q (w 0x5a4048802a8023 0x1144198835009e 0x30f4038800700be 0x2200ac001000a) (w 0x2422004c001000e 0x2440981130112 0x1146898015013e 0x1c02f80bf0da2))) (q (q (w 0x23d40f440098002 0x1a406a8d13005a 0x240228835004a 0x5600280011066) (w 0x35400a88150021 0x20d4419802500d2 0x17c05f8005008a 0x460048001000e)) (q (w 0x23d408985770065 0x2fc36880451a26 0x27c004800700be 0xe00180010022) (w 0x38c47a80ab019d 0x2b8406080e91ace 0x1ec0038045187a 0x2600280010006)))) (q (q (q (w 0x94075800b00d1 0x11441a88330bbe 0x1ec073800700be 0xa22005c001000a) (w 0x4003805f01ea 0x44c07289088023 0x114653805f017e 0x1c0428c91013e)) (q (w 0x1ec004800b0022 0x4002800301ce 0x408380048017 0x440818c888023) (w 0x39c03d80090016 0x1c02f80bf0006 0xa22001c001000a 0x41c5b180a100c2))) (q (q (w 0x1c02f80050006 0x1d400e40098002 0xc004800f000e 0xca4000c001000a) (w 0x1600680008007 0x2003c3230001 0x5c00040098026 0x1d1c3718e3c8017)) (q (w 0x10c3a3400d8076 0x3e0e5800111ea 0x4309800d0e99 0x72c00580050012) (w 0x243a188f500fe 0x3c000800b000a 0x2c00288f500fe 0x2600086f10012))))) (q (q (w 0x1bc2005c1890001 0x3608980010aee 0x2400580c50ea5 0x40038003000a) (w 0x1d0c27f88f50226 0x1d1a001c0010eae 0x13fc00180fb001a 0x43a188f50eae)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h79 h80 h91 h95 h103 h109 h111 h117 h123 h126 h128 h136
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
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
  have u140 := (R Z3436 u212 212)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2577049 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z1181 u95 95),Z2233,Z3495⟩,⟨(R u79 Z334 79),Z1406,(R Z2539 u117 117),Z3946⟩,⟨(R Z616 u80 80),(R u63 Z1571 63),(R u63 Z2821 63),(R (R Z4045 u91 91) u117 117)⟩,⟨Z934,(R u98 Z1949 98),(R Z3092 u188 188),Z4116⟩⟩,⟨⟨(R u65 Z116 65),Z1217,Z2266,Z3774⟩,⟨(R Z405 u80 80),(R Z1445 u91 91),Z2630,(R Z3984 u91 91)⟩,⟨Z703,(R u34 (R u1 Z1669 1) 34),Z2895,Z4061⟩,⟨(R u82 Z1007 82),Z2053,(R u63 Z3135 63),Z4134⟩⟩,⟨⟨(R Z191 u66 66),Z1247,Z2339,Z3907⟩,⟨Z497,(R Z1494 u95 95),Z2681,Z4010⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1746,Z2948,(R Z4079 u103 103)⟩,⟨Z1063,Z2106,(R u63 Z3234 63),Z4154⟩⟩,⟨⟨Z281,(R u82 Z1328 82),Z2435,Z3927⟩,⟨(R Z562 u91 91),Z1528,Z2757,(R Z4029 u117 117)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1836 98),(R Z3016 u126 126),Z4100⟩,⟨Z1129,Z2170,(R u63 Z3265 63),Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1190,Z2250,Z3582⟩,⟨Z353,Z1416,(R u34 (R u18 Z2561 18) 34),(R Z3951 u109 109)⟩,⟨Z637,(R Z1629 u160 160),(R u127 Z2837 127),(R (R Z4049 u91 91) u126 126)⟩,⟨Z950,(R Z1979 u167 167),Z3111,Z4120⟩⟩,⟨⟨(R u65 Z126 65),Z1224,Z2270,Z3857⟩,⟨(R u65 Z437 65),(R Z1469 u157 157),(R Z2642 u123 123),Z3992⟩,⟨Z716,(R u98 (R u65 Z1695 65) 98),(R Z2907 u128 128),Z4066⟩,⟨(R u82 Z1011 82),Z2057,(R u63 Z3139 63),Z4138⟩⟩,⟨⟨(R u65 Z221 65),Z1268,Z2370,Z3912⟩,⟨(R Z510 u66 66),(R Z1499 u95 95),Z2696,(R Z4017 u91 91)⟩,⟨Z791,Z1766,(R Z2960 u123 123),(R Z4083 u109 109)⟩,⟨(R u18 Z1081 18),Z2117,(R u63 Z3238 63),(R Z4158 u117 117)⟩⟩,⟨⟨Z289,Z1337,(R Z2460 u176 176),Z3931⟩,⟨(R Z590 u140 140),Z1538,Z2768,(R Z4033 u126 126)⟩,⟨(R u82 Z901 82),(R u98 Z1840 98),(R u63 Z3024 63),(R (R Z4104 u103 103) u109 109)⟩,⟨(R Z1155 u151 151),Z2198,(R u63 Z3269 63),(R Z1155 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1202,Z2255,Z3637⟩,⟨Z385,Z1437,(R u98 (R u82 Z2587 82) 98),(R Z3956 u117 117)⟩,⟨Z650,(R (R Z1653 u80 80) u95 95),Z2859,(R Z4053 u103 103)⟩,⟨(R Z967 u91 91),Z2011,(R (R Z3119 u123 123) u128 128),(R Z4124 u109 109)⟩⟩,⟨⟨(R u65 Z130 65),Z1228,(R Z2297 u173 173),Z3896⟩,⟨(R u65 Z447 65),Z1479,Z2647,Z3996⟩,⟨(R Z721 u80 80),(R u98 Z1732 98),Z2912,Z4070⟩,⟨Z1037,(R Z2062 u103 103),Z3191,(R Z4144 u117 117)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1285 u91 91),(R (R Z2379 u109 109) u126 126),Z3916⟩,⟨Z522,Z1507,Z2710,Z4021⟩,⟨Z795,Z1792,Z2965,Z4091⟩,⟨(R u82 Z1109 82),(R u98 Z2148 98),(R u63 Z3242 63),Z4162⟩⟩,⟨⟨Z300,(R Z1366 u155 155),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3936⟩,⟨Z600,(R Z1550 u126 126),(R (R Z2804 u117 117) u126 126),(R Z4037 u91 91)⟩,⟨(R u82 Z907 82),Z1866,(R u63 Z3031 63),(R Z4108 u103 103)⟩,⟨Z1161,(R Z2218 u111 111),(R u63 Z3273 63),Z1161⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1213,Z2259,Z3703⟩,⟨(R Z400 u80 80),(R Z1441 u91 91),(R Z2619 u179 179),(R Z3960 u126 126)⟩,⟨(R Z669 u109 109),(R (R (R Z1657 u80 80) u95 95) u128 128),(R Z2883 u184 184),Z4057⟩,⟨(R u18 Z981 18),Z2021,(R u63 Z3125 63),(R Z4129 u109 109)⟩⟩,⟨⟨Z172,Z1234,Z2329,Z3902⟩,⟨Z460,Z1490,Z2671,Z4004⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u98 Z1739 98),Z2943,Z4075⟩,⟨Z1044,Z2077,(R Z3201 u190 190),Z4150⟩⟩,⟨⟨Z261,(R u82 Z1319 82),(R u63 Z2390 63),Z3922⟩,⟨(R u79 Z545 79),Z1515,(R Z2726 u181 181),Z4025⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1826 98),Z2989,Z4095⟩,⟨(R u82 Z1119 82),(R u98 Z2157 98),(R u63 Z3246 63),(R Z4166 u126 126)⟩⟩,⟨⟨(R u79 Z328 79),Z1400,Z2499,Z3942⟩,⟨Z611,(R u63 Z1560 63),(R u63 Z2814 63),(R Z4041 u91 91)⟩,⟨(R u82 Z914 82),(R u98 Z1942 98),Z3042,(R Z4112 u103 103)⟩,⟨(R Z1176 u95 95),(R (R Z2222 u111 111) u123 123),Z3325,(R Z1176 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1182,Z2236,Z3496⟩,⟨(R u79 Z340 79),Z1411,(R u34 (R u18 Z2551 18) 34),Z3948⟩,⟨(R Z617 u80 80),Z1606,(R u63 Z2823 63),(R Z4046 u91 91)⟩,⟨Z935,Z1955,(R Z3093 u188 188),Z4117⟩⟩,⟨⟨(R u65 Z117 65),Z1218,Z2267,Z3799⟩,⟨Z406,Z1447,Z2632,Z3985⟩,⟨Z704,(R u98 (R u65 Z1689 65) 98),Z2897,Z4062⟩,⟨(R u82 Z1008 82),Z2054,(R u63 Z3136 63),Z4135⟩⟩,⟨⟨(R Z193 u66 66),Z1248,Z2345,(R Z3908 u109 109)⟩,⟨Z498,(R Z1495 u95 95),Z2682,Z4012⟩,⟨Z788,Z1751,Z2955,(R Z4080 u103 103)⟩,⟨(R Z1072 u117 117),(R Z2111 u109 109),(R u63 Z3235 63),Z4155⟩⟩,⟨⟨Z282,(R u82 Z1329 82),(R Z2456 u176 176),(R Z3928 u103 103)⟩,⟨Z565,Z1529,Z2761,Z4030⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1837 98),(R Z3017 u126 126),(R Z4101 u126 126)⟩,⟨(R Z1151 u151 151),(R Z2191 u171 171),(R u63 Z3266 63),(R Z1151 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1191,Z2252,Z3613⟩,⟨Z362,Z1432,(R u98 (R u82 Z2577 82) 98),Z3952⟩,⟨(R u79 Z645 79),(R Z1630 u160 160),(R u127 Z2841 127),Z4050⟩,⟨Z953,(R Z1982 u167 167),Z3113,Z4121⟩⟩,⟨⟨(R u65 Z127 65),Z1225,Z2271,Z3866⟩,⟨(R u65 Z440 65),(R Z1470 u157 157),(R Z2644 u123 123),(R Z3993 u103 103)⟩,⟨(R Z718 u80 80),(R u34 (R Z1729 u2 2) 34),(R Z2909 u128 128),(R Z4067 u103 103)⟩,⟨(R u82 Z1012 82),(R Z2059 u103 103),(R u63 Z3140 63),Z4139⟩⟩,⟨⟨(R u65 Z225 65),Z1280,(R (R Z2376 u109 109) u126 126),(R Z3913 u117 117)⟩,⟨Z512,Z1500,Z2697,Z4018⟩,⟨Z792,Z1770,(R Z2961 u123 123),(R Z4084 u109 109)⟩,⟨(R u82 Z1103 82),(R u34 Z2128 34),(R u63 Z3239 63),(R Z4159 u117 117)⟩⟩,⟨⟨Z293,Z1356,Z2472,Z3933⟩,⟨Z594,Z1540,Z2795,(R Z4034 u91 91)⟩,⟨(R u82 Z902 82),(R u98 Z1841 98),(R u63 Z3025 63),(R Z4105 u103 103)⟩,⟨Z1156,Z2200,(R u63 Z3270 63),Z1156⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1210,Z2256,Z3639⟩,⟨Z386,Z1438,Z2594,Z3957⟩,⟨Z652,(R (R Z1654 u95 95) u128 128),Z2862,Z4054⟩,⟨(R Z969 u91 91),Z2018,(R (R Z3120 u123 123) u128 128),(R Z4126 u109 109)⟩⟩,⟨⟨Z139,Z1229,(R Z2299 u173 173),Z3899⟩,⟨(R u65 Z449 65),Z1480,Z2652,(R Z3997 u109 109)⟩,⟨(R Z723 u80 80),(R u98 Z1735 98),(R Z2933 u185 185),Z4072⟩,⟨Z1038,Z2064,(R Z3198 u190 190),Z4145⟩⟩,⟨⟨(R u65 Z233 65),Z1288,(R (R Z2380 u109 109) u126 126),(R Z3917 u126 126)⟩,⟨(R u79 Z539 79),Z1509,(R Z2721 u181 181),(R Z4022 u103 103)⟩,⟨Z796,(R Z1794 u103 103),Z2966,Z4092⟩,⟨(R u82 Z1113 82),(R u98 Z2151 98),(R u63 Z3243 63),Z4163⟩⟩,⟨⟨Z304,(R Z1367 u155 155),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3937⟩,⟨Z601,(R Z1551 u126 126),Z2806,(R (R Z4038 u91 91) u103 103)⟩,⟨(R u82 Z909 82),Z1867,(R u63 Z3035 63),(R (R Z4109 u103 103) u117 117)⟩,⟨Z1165,(R (R Z2219 u111 111) u123 123),(R u63 Z3274 63),Z1165⟩⟩⟩,⟨⟨⟨Z88,Z1214,Z2261,Z3756⟩,⟨(R Z401 u80 80),(R Z1442 u91 91),(R Z2620 u179 179),Z3981⟩,⟨Z671,(R u34 (R u1 Z1663 1) 34),(R Z2884 u184 184),Z4058⟩,⟨(R u82 Z997 82),Z2031,(R u63 Z3126 63),(R Z4130 u109 109)⟩⟩,⟨⟨Z175,Z1235,Z2332,Z3903⟩,⟨Z472,Z1491,Z2678,Z4006⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u98 Z1740 98),Z2944,Z4076⟩,⟨Z1051,Z2088,(R Z3202 u190 190),(R Z4151 u126 126)⟩⟩,⟨⟨Z275,(R u82 Z1322 82),(R u63 Z2394 63),(R Z3923 u91 91)⟩,⟨Z547,Z1516,Z2753,Z4026⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1827 98),Z2994,Z4096⟩,⟨(R u82 Z1120 82),(R u98 Z2158 98),(R (R u63 Z3247 63) u191 191),(R Z4167 u126 126)⟩⟩,⟨⟨Z329,Z1401,Z2511,Z3943⟩,⟨(R Z612 u80 80),(R u63 Z1562 63),(R u63 Z2815 63),(R Z4042 u91 91)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1943 98),Z3071,(R (R Z4113 u103 103) u126 126)⟩,⟨(R Z1177 u95 95),Z2223,Z3328,(R Z1177 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1184,Z2241,Z3498⟩,⟨(R u79 Z343 79),Z1413,(R u34 (R u18 Z2557 18) 34),(R Z3949 u103 103)⟩,⟨Z618,(R Z1627 u160 160),(R u63 Z2824 63),(R Z4047 u91 91)⟩,⟨Z937,Z1959,(R Z3094 u188 188),Z4118⟩⟩,⟨⟨(R u65 Z118 65),Z1222,Z2268,Z3823⟩,⟨(R u1 Z424 1),Z1455,Z2636,Z3986⟩,⟨Z705,(R u98 (R u65 Z1692 65) 98),Z2904,Z4063⟩,⟨(R u82 Z1009 82),Z2055,(R u63 Z3137 63),(R Z4136 u117 117)⟩⟩,⟨⟨Z194,Z1251,Z2348,Z3909⟩,⟨(R Z507 u66 66),(R Z1496 u95 95),Z2690,Z4014⟩,⟨Z789,Z1763,Z2958,Z4081⟩,⟨(R Z1074 u117 117),(R Z2112 u109 109),(R u63 Z3236 63),Z4156⟩⟩,⟨⟨Z287,(R u82 Z1331 82),(R Z2458 u176 176),Z3929⟩,⟨(R Z587 u140 140),Z1532,Z2762,Z4031⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1838 98),(R u63 Z3019 63),(R Z4102 u126 126)⟩,⟨(R Z1153 u151 151),(R Z2193 u171 171),(R u63 Z3267 63),(R Z1153 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1192,Z2253,Z3632⟩,⟨Z382,Z1433,(R u98 (R u82 Z2583 82) 98),Z3954⟩,⟨(R u79 Z646 79),(R Z1631 u160 160),(R u127 Z2850 127),Z4051⟩,⟨Z962,(R Z1983 u167 167),Z3117,Z4122⟩⟩,⟨⟨(R u65 Z128 65),Z1226,Z2273,Z3868⟩,⟨(R u65 Z443 65),(R Z1471 u157 157),(R Z2645 u123 123),(R Z3994 u103 103)⟩,⟨(R Z719 u80 80),(R u98 Z1730 98),(R Z2910 u128 128),Z4068⟩,⟨Z1023,(R Z2060 u103 103),(R u127 Z3163 127),(R Z4140 u126 126)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1282 u91 91),(R Z2377 u109 109),Z3914⟩,⟨Z516,Z1503,Z2699,Z4019⟩,⟨Z793,Z1780,(R Z2962 u123 123),Z4086⟩,⟨(R u82 Z1107 82),(R u34 Z2131 34),(R u63 Z3240 63),(R Z4160 u117 117)⟩⟩,⟨⟨(R Z296 u66 66),(R Z1363 u155 155),(R (R Z2482 u111 111) u128 128),Z3934⟩,⟨Z595,(R Z1548 u126 126),(R (R Z2800 u117 117) u126 126),(R Z4035 u91 91)⟩,⟨(R u82 Z903 82),Z1854,(R u63 Z3029 63),(R Z4106 u103 103)⟩,⟨Z1158,Z2205,(R u63 Z3271 63),Z1158⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1211,Z2257,Z3641⟩,⟨Z389,Z1439,Z2603,Z3958⟩,⟨(R u79 Z656 79),(R (R (R Z1655 u80 80) u95 95) u128 128),(R Z2880 u184 184),(R Z4055 u109 109)⟩,⟨Z970,Z2019,(R (R Z3122 u123 123) u128 128),(R Z4127 u109 109)⟩⟩,⟨⟨Z146,Z1230,(R Z2300 u173 173),Z3900⟩,⟨(R u65 Z450 65),Z1481,Z2664,(R Z3998 u109 109)⟩,⟨(R u79 Z761 79),(R u98 Z1736 98),(R Z2934 u185 185),Z4073⟩,⟨Z1039,Z2065,(R Z3199 u190 190),Z4146⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1303 18),(R u63 Z2385 63),Z3918⟩,⟨Z542,Z1510,(R Z2722 u181 181),Z4023⟩,⟨Z797,(R Z1795 u103 103),Z2977,(R Z4093 u117 117)⟩,⟨(R u82 Z1114 82),(R u98 Z2152 98),(R u63 Z3244 63),(R Z4164 u126 126)⟩⟩,⟨⟨Z307,Z1394,(R (R Z2487 u80 80) u128 128),Z3938⟩,⟨Z605,(R Z1552 u126 126),(R u63 Z2808 63),(R Z4039 u91 91)⟩,⟨(R u82 Z910 82),(R (R (R Z1904 u103 103) u109 109) u117 117),(R u63 Z3036 63),(R Z4110 u103 103)⟩,⟨Z1167,(R Z2220 u123 123),Z3317,Z1167⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1215,Z2262,Z3765⟩,⟨(R Z403 u80 80),(R Z1443 u91 91),Z2621,Z3982⟩,⟨(R Z695 u142 142),(R u34 (R u1 Z1666 1) 34),Z2891,Z4059⟩,⟨(R u82 Z998 82),Z2051,(R u63 Z3127 63),(R Z4131 u109 109)⟩⟩,⟨⟨Z184,Z1236,Z2333,Z3905⟩,⟨Z486,Z1492,Z2679,(R Z4008 u117 117)⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u98 Z1742 98),Z2946,Z4077⟩,⟨Z1052,Z2093,(R u63 Z3232 63),(R Z4152 u126 126)⟩⟩,⟨⟨Z276,(R u82 Z1323 82),(R u63 Z2396 63),Z3924⟩,⟨(R u79 Z551 79),Z1520,Z2755,Z4027⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1828 98),Z2995,Z4098⟩,⟨(R u82 Z1121 82),(R u98 Z2160 98),(R u127 Z3254 127),(R u82 Z1121 82)⟩⟩,⟨⟨(R u79 Z331 79),Z1402,Z2512,(R Z3944 u91 91)⟩,⟨(R Z613 u80 80),(R u63 Z1566 63),(R u63 Z2817 63),(R Z4043 u91 91)⟩,⟨Z917,(R u98 Z1944 98),Z3075,(R Z4114 u109 109)⟩,⟨(R Z1179 u95 95),Z2229,Z3488,(R Z1179 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1187,Z2242,Z3525⟩,⟨(R Z349 u103 103),Z1414,(R u34 (R u18 Z2560 18) 34),Z3950⟩,⟨Z628,(R Z1628 u160 160),(R u63 Z2826 63),(R Z4048 u91 91)⟩,⟨Z940,Z1962,(R Z3096 u188 188),(R Z4119 u117 117)⟩⟩,⟨⟨(R u65 Z125 65),Z1223,Z2269,Z3849⟩,⟨(R u65 Z434 65),Z1459,(R Z2641 u123 123),Z3988⟩,⟨Z707,(R u98 (R u65 Z1694 65) 98),(R Z2906 u128 128),(R Z4064 u126 126)⟩,⟨(R u82 Z1010 82),Z2056,(R u63 Z3138 63),Z4137⟩⟩,⟨⟨(R u1 Z212 1),Z1267,Z2368,Z3911⟩,⟨(R Z509 u66 66),(R Z1497 u95 95),Z2691,(R Z4016 u126 126)⟩,⟨Z790,Z1764,(R Z2959 u123 123),Z4082⟩,⟨(R Z1075 u117 117),(R Z2115 u109 109),(R u63 Z3237 63),(R Z4157 u126 126)⟩⟩,⟨⟨Z288,(R u82 Z1332 82),(R Z2459 u176 176),(R Z3930 u109 109)⟩,⟨(R Z588 u140 140),Z1534,Z2767,Z4032⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1839 98),(R u63 Z3023 63),(R Z4103 u103 103)⟩,⟨(R Z1154 u151 151),(R Z2195 u171 171),(R u63 Z3268 63),(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1198,Z2254,Z3633⟩,⟨Z383,Z1436,(R u98 (R u82 Z2586 82) 98),Z3955⟩,⟨(R u79 Z647 79),Z1643,(R (R Z2855 u103 103) u117 117),Z4052⟩,⟨(R Z964 u91 91),(R Z1984 u167 167),(R (R Z3118 u123 123) u128 128),(R Z4123 u126 126)⟩⟩,⟨⟨(R u65 Z129 65),Z1227,Z2275,Z3895⟩,⟨(R u65 Z446 65),(R Z1473 u157 157),(R Z2646 u123 123),Z3995⟩,⟨(R Z720 u80 80),(R u98 Z1731 98),(R Z2911 u128 128),(R Z4069 u109 109)⟩,⟨Z1027,(R Z2061 u103 103),(R (R (R Z3175 u109 109) u117 117) u126 126),Z4142⟩⟩,⟨⟨(R u65 Z231 65),(R Z1283 u91 91),(R (R Z2378 u109 109) u126 126),Z3915⟩,⟨Z520,Z1504,Z2701,Z4020⟩,⟨Z794,Z1781,(R Z2964 u123 123),Z4090⟩,⟨(R u82 Z1108 82),(R u98 Z2145 98),(R u63 Z3241 63),(R (R Z4161 u117 117) u126 126)⟩⟩,⟨⟨(R Z298 u66 66),(R Z1364 u155 155),(R (R (R Z2484 u80 80) u111 111) u128 128),(R Z3935 u117 117)⟩,⟨Z599,(R Z1549 u126 126),(R (R Z2801 u117 117) u126 126),(R Z4036 u91 91)⟩,⟨(R u82 Z906 82),Z1860,(R u63 Z3030 63),(R Z4107 u103 103)⟩,⟨Z1159,(R (R Z2217 u111 111) u123 123),(R u63 Z3272 63),Z1159⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1212,Z2258,Z3644⟩,⟨Z395,Z1440,(R Z2615 u179 179),Z3959⟩,⟨(R u79 Z658 79),(R (R (R Z1656 u80 80) u95 95) u128 128),(R Z2881 u184 184),Z4056⟩,⟨(R u18 Z974 18),Z2020,Z3124,(R (R Z4128 u109 109) u117 117)⟩⟩,⟨⟨Z159,Z1231,(R Z2302 u173 173),(R Z3901 u91 91)⟩,⟨(R u65 Z452 65),Z1482,Z2665,Z4000⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u98 Z1737 98),(R Z2935 u185 185),(R Z4074 u117 117)⟩,⟨Z1043,Z2076,(R Z3200 u190 190),Z4148⟩⟩,⟨⟨Z249,(R u82 Z1316 82),(R u63 Z2388 63),Z3921⟩,⟨(R u79 Z543 79),Z1513,(R Z2724 u181 181),(R Z4024 u109 109)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1813 34),Z2978,(R Z4094 u117 117)⟩,⟨(R u82 Z1115 82),(R u98 Z2154 98),(R u63 Z3245 63),Z4165⟩⟩,⟨⟨Z310,Z1397,Z2488,(R Z3939 u126 126)⟩,⟨Z607,(R u63 Z1557 63),(R u63 Z2811 63),(R (R Z4040 u91 91) u109 109)⟩,⟨(R u82 Z912 82),Z1905,(R u63 Z3037 63),(R Z4111 u103 103)⟩,⟨Z1171,(R (R Z2221 u111 111) u123 123),Z3318,Z1171⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1216,Z2265,Z3773⟩,⟨(R Z404 u80 80),(R Z1444 u91 91),Z2623,(R Z3983 u91 91)⟩,⟨Z702,(R u34 (R u1 Z1668 1) 34),Z2892,(R Z4060 u117 117)⟩,⟨(R u82 Z1000 82),Z2052,(R u63 Z3128 63),(R (R Z4132 u109 109) u126 126)⟩⟩,⟨⟨(R Z190 u66 66),Z1239,Z2336,(R Z3906 u103 103)⟩,⟨Z491,Z1493,Z2680,Z4009⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u98 (R Z1745 u66 66) 98),Z2947,(R Z4078 u126 126)⟩,⟨Z1057,Z2094,(R u63 Z3233 63),(R Z4153 u117 117)⟩⟩,⟨⟨Z277,(R u82 Z1325 82),(R u63 Z2399 63),Z3925⟩,⟨(R u79 Z556 79),Z1527,Z2756,Z4028⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1829 98),Z3007,Z4099⟩,⟨Z1126,(R u98 Z2161 98),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128),Z1126⟩⟩,⟨⟨Z332,Z1404,(R Z2537 u117 117),Z3945⟩,⟨(R Z614 u80 80),(R u63 Z1568 63),(R u63 Z2820 63),(R Z4044 u91 91)⟩,⟨Z922,(R u98 Z1948 98),Z3079,Z4115⟩,⟨(R Z1180 u95 95),Z2230,Z3489,(R Z1180 u95 95)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

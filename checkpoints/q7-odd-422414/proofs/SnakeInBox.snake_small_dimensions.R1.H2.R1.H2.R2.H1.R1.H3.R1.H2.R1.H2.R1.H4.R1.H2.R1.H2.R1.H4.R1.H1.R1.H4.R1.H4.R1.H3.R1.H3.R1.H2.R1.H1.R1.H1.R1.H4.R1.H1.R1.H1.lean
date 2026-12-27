import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 12953526433) (lf 974959) (lf 141838208024582)) (node (lf 10403111059) (lf 53331750412365) (lf 136352327729216) (lf 10403111059)) (node (lf 123705863938193) (lf 14161633435) (lf 123705863938193) (lf 123705863938193)) (node (lf 132503030800529) (lf 7584211047) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 7305658333200028598407) (lf 127008023109831) (lf 3342661) (lf 7305658333200028598407)) (node (lf 118207768879239) (lf 132506252353741) (lf 136354877866086) (lf 118207768879239)) (node (lf 127005338427527) (lf 1843360) (lf 127005338427527) (lf 127005338427527)) (node (lf 16443187381) (lf 1990771) (lf 16443187381) (lf 16443187381))) (node (node (lf 95118293082253) (lf 1486246156249423882) (lf 85772107743256) (lf 95118293082253)) (node (lf 10404224881745549475850) (lf 14295916691) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 129204361715851) (lf 127008761233574) (lf 129204361715851) (lf 129204361715851)) (node (lf 12685107379) (lf 136905641074869) (lf 12685107379) (lf 12685107379))) (node (node (lf 783705509597364358) (lf 15906513101) (lf 1572928) (lf 783705509597364358)) (node (lf 51679194169358) (lf 4353854988144777773126) (lf 51679194169358) (lf 51679194169358)) (node (lf 97318524477583) (lf 130307900137643) (lf 97318524477583) (lf 97318524477583)) (node (lf 106115557073053) (lf 16712106168) (lf 106115557073053) (lf 106115557073053)))) (node (node (node (lf 9799024774) (lf 178126521466952) (lf 8658034753) (lf 9799024774)) (node (lf 14161240211) (lf 62127843434513) (lf 131955220676686) (lf 14161240211)) (node (lf 123708011454617) (lf 14094516378) (lf 123708011454617) (lf 123708011454617)) (node (lf 8855234388183685070992) (lf 7449960527) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 1812045835) (lf 963883583378350214) (lf 3318163) (lf 1812045835)) (node (lf 117657878806662) (lf 123709085524113) (lf 136355683172466) (lf 117657878806662)) (node (lf 3825541159) (lf 133606435250403) (lf 3825541159) (lf 3825541159)) (node (lf 1515577) (lf 134156727894194) (lf 1515577) (lf 1515577))) (node (node (lf 918828892453707914) (lf 13758980235) (lf 117657945423896) (lf 918828892453707914)) (node (lf 12550627475) (lf 16309182611) (lf 12550627475) (lf 12550627475)) (node (lf 4094009387) (lf 132506789404841) (lf 4094009387) (lf 4094009387)) (node (lf 103916399583387) (lf 8121147495) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 97316510998665) (lf 44535523106831) (lf 1884262) (lf 97316510998665)) (node (lf 2214830097) (lf 118211661586583) (lf 2214830097) (lf 2214830097)) (node (lf 62126769446959) (lf 129207784521898) (lf 62126769446959) (lf 62126769446959)) (node (lf 7084401006900703232156) (lf 8255266875) (lf 7084401006900703232156) (lf 7084401006900703232156)))) (node (node (node (lf 11208302727) (lf 14228750536) (lf 3162371) (lf 11208302727)) (node (lf 117108525703317) (lf 132505178595533) (lf 136353804124246) (lf 117108525703317)) (node (lf 1008911880453062800) (lf 6376054863) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 102266662445202) (lf 7449731119) (lf 102266662445202) (lf 102266662445202))) (node (node (lf 10403029131) (lf 14027399367) (lf 3187075) (lf 10403029131)) (node (lf 828750302635278484) (lf 8265082710607389065360) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12416589993) (lf 1892455) (lf 12416589993) (lf 12416589993)) (node (lf 136901614280857) (lf 1675403390463148084) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 3154239499) (lf 15772246155) (lf 105563585773596) (lf 3154239499)) (node (lf 103914654638235) (lf 6241820755) (lf 103914654638235) (lf 103914654638235)) (node (lf 11879686285) (lf 136905372803273) (lf 11879686285) (lf 11879686285)) (node (lf 1548349) (lf 7986798679) (lf 1548349) (lf 1548349))) (node (node (lf 6493974569610265067656) (lf 4058707078016750108686) (lf 2031736) (lf 6493974569610265067656)) (node (lf 4362346521) (lf 118211594469526) (lf 4362346521) (lf 4362346521)) (node (lf 132503030849709) (lf 132507057873069) (lf 132503030849709) (lf 132503030849709)) (node (lf 12886425774) (lf 1999036) (lf 12886425774) (lf 12886425774)))) (node (node (node (lf 13355835527) (lf 127007486189767) (lf 3178789) (lf 13355835527)) (node (lf 1677910023) (lf 114912858284177) (lf 136354475212896) (lf 1677910023)) (node (lf 1482925) (lf 4722803383716721393696) (lf 1482925) (lf 1482925)) (node (lf 12416622771) (lf 132506990739664) (lf 12416622771) (lf 12416622771))) (node (node (lf 11476885643) (lf 14027399305) (lf 105562780467216) (lf 11476885643)) (node (lf 1269787) (lf 1522279351851835410) (lf 1269787) (lf 1269787)) (node (lf 1400875) (lf 127558852821190) (lf 1400875) (lf 1400875)) (node (lf 864792845361676440) (lf 16443662549) (lf 864792845361676440) (lf 864792845361676440))) (node (node (lf 113809185431691) (lf 6241755149) (lf 126455514972206) (lf 113809185431691)) (node (lf 846764701413228684) (lf 16443416725) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1433647) (lf 1117020816129196200) (lf 1433647) (lf 1433647)) (node (lf 12685107373) (lf 4722911483302723125304) (lf 12685107373) (lf 12685107373))) (node (node (lf 7674638256168252833928) (lf 114363102478478) (lf 136351925076026) (lf 7674638256168252833928)) (node (lf 6510092321) (lf 53332287348761) (lf 6510092321) (lf 6510092321)) (node (lf 132504104607917) (lf 16175177901) (lf 132504104607917) (lf 132504104607917)) (node (lf 576496490189815840) (lf 1056879) (lf 576496490189815840) (lf 576496490189815840))))) (node (node (node (node (lf 1138823) (lf 12953460897) (lf 576527830432464990) (lf 1138823)) (node (lf 12013723795) (lf 53331750412361) (lf 123159127523406) (lf 12013723795)) (node (lf 123708011454621) (lf 1720522) (lf 123708011454621) (lf 123708011454621)) (node (lf 132504104607889) (lf 7584211023) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 84122371432583) (lf 118211393151111) (lf 3342667) (lf 84122371432583)) (node (lf 83573018345606) (lf 123709085556881) (lf 131957099724906) (lf 83573018345606)) (node (lf 95668787273862) (lf 15101198496) (lf 95668787273862) (lf 95668787273862)) (node (lf 12685058197) (lf 134706483716307) (lf 12685058197) (lf 12685058197))) (node (node (lf 112710479126669) (lf 13893214411) (lf 1245208) (lf 112710479126669)) (node (lf 10537361555) (lf 16309215443) (lf 10537361555) (lf 10537361555)) (node (lf 837765199746654346) (lf 66528037642343) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12685107371) (lf 16443416757) (lf 12685107371) (lf 12685107371))) (node (node (lf 2951695242168969052172) (lf 14027432077) (lf 1687630) (lf 2951695242168969052172)) (node (lf 51678791516174) (lf 4353854988144777773078) (lf 51678791516174) (lf 51678791516174)) (node (lf 792729753094504590) (lf 129758144512202) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 12953559213) (lf 16712007864) (lf 12953559213) (lf 12953559213)))) (node (node (node (lf 1543626759) (lf 1679561) (lf 8657969249) (lf 1543626759)) (node (lf 14161436819) (lf 62128917192777) (lf 136353267253326) (lf 14161436819)) (node (lf 123708011454609) (lf 53332555767837) (lf 123708011454609) (lf 123708011454609)) (node (lf 8855301943827363070096) (lf 7449960495) (lf 8855301943827363070096) (lf 8855301943827363070096))) (node (node (lf 1812062219) (lf 1035941177416278150) (lf 3342691) (lf 1812062219)) (node (lf 101715094462613) (lf 132505178546321) (lf 101715094462613) (lf 101715094462613)) (node (lf 11879653543) (lf 15705358563) (lf 11879653543) (lf 11879653543)) (node (lf 66524816023577) (lf 134156727763122) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 1171471) (lf 15772278987) (lf 123155503644696) (lf 1171471)) (node (lf 12550627467) (lf 1089988771796639890) (lf 12550627467) (lf 12550627467)) (node (lf 12684992683) (lf 136904835915977) (lf 12684992683) (lf 12684992683)) (node (lf 12550824091) (lf 8121147479) (lf 12550824091) (lf 12550824091))) (node (node (lf 114910844559501) (lf 4058707078566841499718) (lf 1917034) (lf 114910844559501)) (node (lf 4362346525) (lf 14430126278) (lf 4362346525) (lf 4362346525)) (node (lf 62125695688721) (lf 1941613) (lf 62125695688721) (lf 62125695688721)) (node (lf 1581243) (lf 16443613373) (lf 1581243) (lf 1581243)))) (node (node (node (lf 13355786375) (lf 1630279) (lf 3227907) (lf 13355786375)) (node (lf 117110136348821) (lf 114912858316945) (lf 126458870415456) (lf 117110136348821)) (node (lf 160532187676712) (lf 778327) (lf 160532187676712) (lf 160532187676712)) (node (lf 133052988022930) (lf 132507057856721) (lf 133052988022930) (lf 133052988022930))) (node (node (lf 13624254603) (lf 15638012103) (lf 83572547584016) (lf 13624254603)) (node (lf 828746454143238280) (lf 8855378520966094717072) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 15637815465) (lf 128108608643271) (lf 15637815465) (lf 15637815465)) (node (lf 106115288604825) (lf 16712114419) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 5301723143) (lf 1053955576194228362) (lf 113260167282716) (lf 5301723143)) (node (lf 103914386186389) (lf 6241853525) (lf 103914386186389) (lf 103914386186389)) (node (lf 15906250925) (lf 136905372803241) (lf 15906250925) (lf 15906250925)) (node (lf 35738222026781) (lf 2039929) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 7674566190327676371080) (lf 114912858300615) (lf 113262180548666) (lf 7674566190327676371080)) (node (lf 6509830169) (lf 53332287348821) (lf 6509830169) (lf 6509830169)) (node (lf 132503030849705) (lf 15906726093) (lf 132503030849705) (lf 132503030849705)) (node (lf 1581121) (lf 1933500) (lf 1581121) (lf 1581121)))) (node (node (node (lf 11208417415) (lf 113812943986823) (lf 3350935) (lf 11208417415)) (node (lf 5838675991) (lf 132506252353743) (lf 128658296356966) (lf 5838675991)) (node (lf 12081004712) (lf 4722803383716721328160) (lf 12081004712) (lf 12081004712)) (node (lf 12685058227) (lf 132506990739632) (lf 12685058227) (lf 12685058227))) (node (node (lf 13624369291) (lf 15638012041) (lf 113259361976336) (lf 13624369291)) (node (lf 3959660571) (lf 14430150867) (lf 3959660571) (lf 3959660571)) (node (lf 58827831894059) (lf 127558852821158) (lf 58827831894059) (lf 58827831894059)) (node (lf 1116998273120764072) (lf 16443662517) (lf 1116998273120764072) (lf 1116998273120764072))) (node (node (lf 113809185431687) (lf 14027432139) (lf 128654538260526) (lf 113809185431687)) (node (lf 846764701413179532) (lf 134154714497172) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 495422350444281870) (lf 1117024664621220008) (lf 495422350444281870) (lf 495422350444281870)) (node (lf 12685107357) (lf 136905641238713) (lf 12685107357) (lf 12685107357))) (node (node (lf 1812127763) (lf 114363102445710) (lf 113262583201856) (lf 1812127763)) (node (lf 88521223381137) (lf 66526426882073) (lf 88521223381137) (lf 88521223381137)) (node (lf 132503030833297) (lf 15906480301) (lf 132503030833297) (lf 132503030833297)) (node (lf 12953559217) (lf 1007735) (lf 12953559217) (lf 12953559217))))) (node (node (node (node (lf 1204359) (lf 106115557171361) (lf 8658034801) (lf 1204359)) (node (lf 14161207443) (lf 62128917192783) (lf 126457662455886) (lf 14161207443)) (node (lf 106113677861009) (lf 1720474) (lf 106113677861009) (lf 106113677861009)) (node (lf 7084346957107568115856) (lf 7584210991) (lf 7084346957107568115856) (lf 7084346957107568115856))) (node (node (lf 900812294115631238) (lf 127007486173319) (lf 3162451) (lf 900812294115631238)) (node (lf 117657945956498) (lf 132505178579089) (lf 136355146301546) (lf 117657945956498)) (node (lf 126455515512999) (lf 15101198496) (lf 126455515512999) (lf 126455515512999)) (node (lf 16443220149) (lf 134706483585203) (lf 16443220149) (lf 16443220149))) (node (node (lf 112711552868493) (lf 129206509478091) (lf 105563317338136) (lf 112711552868493)) (node (lf 10537361547) (lf 14430134419) (lf 10537361547) (lf 10537361547)) (node (lf 1053937981860438154) (lf 136905372803303) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 12685107355) (lf 1117027414004367540) (lf 12685107355) (lf 12685107355))) (node (node (lf 2951695242168969052168) (lf 15906480269) (lf 1753174) (lf 2951695242168969052168)) (node (lf 1318945) (lf 4353854988144777674774) (lf 1318945) (lf 1318945)) (node (lf 1450033) (lf 129758144512170) (lf 1450033) (lf 1450033)) (node (lf 12953559197) (lf 8255332459) (lf 12953559197) (lf 12953559197)))) (node (node (node (lf 2617434119) (lf 1745097) (lf 8657969217) (lf 2617434119)) (node (lf 86321931657363) (lf 62128917192721) (lf 123159664394326) (lf 86321931657363)) (node (lf 864779649611399312) (lf 6510338127) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 133603213615283) (lf 7449927759) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 5033287691) (lf 1035945575462789254) (lf 3309941) (lf 5033287691)) (node (lf 101715631349911) (lf 132506252353681) (lf 101715631349911) (lf 101715631349911)) (node (lf 12416524455) (lf 16242229475) (lf 12416524455) (lf 12416524455)) (node (lf 106115288703129) (lf 1099011914909499570) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 3154255887) (lf 13893197963) (lf 136349643374616) (lf 3154255887)) (node (lf 837755303000948874) (lf 1744981) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 15906218155) (lf 136904835915945) (lf 15906218155) (lf 15906218155)) (node (lf 12550758555) (lf 7986896999) (lf 12550758555) (lf 12550758555))) (node (node (lf 114910844559497) (lf 4058707078566841499662) (lf 1966192) (lf 114910844559497)) (node (lf 6509830173) (lf 14430126230) (lf 6509830173) (lf 6509830173)) (node (lf 62126769446929) (lf 16175177963) (lf 62126769446929) (lf 62126769446929)) (node (lf 1581231) (lf 1999084) (lf 1581231) (lf 1581231)))) (node (node (node (lf 10134610055) (lf 56630687948871) (lf 3326211) (lf 10134610055)) (node (lf 1237015) (lf 123709085573321) (lf 128657893703776) (lf 1237015)) (node (lf 1417385) (lf 778319) (lf 1417385) (lf 1417385)) (node (lf 4094107701) (lf 132507057660081) (lf 4094107701) (lf 4094107701))) (node (node (lf 10403045515) (lf 13490512009) (lf 85771570872336) (lf 10403045515)) (node (lf 828750302635278472) (lf 8855446076609772716176) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 15637881001) (lf 128108608413863) (lf 15637881001) (lf 15637881001)) (node (lf 136902151184553) (lf 136905641320661) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 5301985295) (lf 6241755211) (lf 123155772080156) (lf 5301985295)) (node (lf 6936696433977169445004) (lf 16443416787) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15906349229) (lf 132506789159081) (lf 15906349229) (lf 15906349229)) (node (lf 12953559227) (lf 66528440164409) (lf 12953559227) (lf 12953559227))) (node (node (lf 7674638247921714299016) (lf 114363102478534) (lf 123157785346106) (lf 7674638247921714299016)) (node (lf 4362346513) (lf 53332287348809) (lf 4362346513) (lf 4362346513)) (node (lf 132503030849681) (lf 15906726061) (lf 132503030849681) (lf 132503030849681)) (node (lf 576496490458316832) (lf 1056891) (lf 576496490458316832) (lf 576496490458316832)))) (node (node (node (lf 13355901063) (lf 127008023060679) (lf 3178821) (lf 13355901063)) (node (lf 5838659603) (lf 123709085573265) (lf 131956831289446) (lf 5838659603)) (node (lf 127005338443943) (lf 4722803383716452892704) (lf 127005338443943) (lf 127005338443943)) (node (lf 16443154611) (lf 132506990543024) (lf 16443154611) (lf 16443154611))) (node (node (lf 13624500363) (lf 1044949476249747592) (lf 131951059927056) (lf 13624500363)) (node (lf 3959644179) (lf 133605092925651) (lf 3959644179) (lf 3959644179)) (node (lf 129204361732267) (lf 1044962122311188646) (lf 129204361732267) (lf 129204361732267)) (node (lf 1531963) (lf 16712114389) (lf 1531963) (lf 1531963))) (node (node (lf 113811198697611) (lf 15906480331) (lf 131953073193006) (lf 113811198697611)) (node (lf 51679194202134) (lf 1761367) (lf 51679194202134) (lf 51679194202134)) (node (lf 495422350444249102) (lf 1925227) (lf 495422350444249102) (lf 495422350444249102)) (node (lf 106115557138589) (lf 16712106216) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 5570224147) (lf 113813011087502) (lf 123158187999296) (lf 5570224147)) (node (lf 106113677893785) (lf 66526963769417) (lf 106113677893785) (lf 106113677893785)) (node (lf 106114751733905) (lf 1080994218401956012) (lf 106114751733905) (lf 106114751733905)) (node (lf 12953559201) (lf 1007727) (lf 12953559201) (lf 12953559201))))) (node (node (node (node (lf 1204363) (lf 869298094524989600) (lf 8658034785) (lf 1204363)) (node (lf 12013756563) (lf 53331750412305) (lf 128656685744206) (lf 12013756563)) (node (lf 123705863905425) (lf 1654938) (lf 123705863905425) (lf 123705863905425)) (node (lf 8855301943827497320616) (lf 7449960551) (lf 8855301943827497320616) (lf 8855301943827497320616))) (node (node (lf 900812294652502150) (lf 127008023044231) (lf 3342675) (lf 900812294652502150)) (node (lf 117657945956486) (lf 132506252353737) (lf 136355548954736) (lf 117657945956486)) (node (lf 126455112851590) (lf 194621209362531) (lf 126455112851590) (lf 126455112851590)) (node (lf 16443154581) (lf 134156727894226) (lf 16443154581) (lf 16443154581))) (node (node (lf 918828891648401546) (lf 15772262603) (lf 113259898847256) (lf 918828891648401546)) (node (lf 12550643867) (lf 133605092909203) (lf 12550643867) (lf 12550643867)) (node (lf 1053944578930204810) (lf 132506789404873) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 103916399648923) (lf 8121147507) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 97316511015053) (lf 1695823) (lf 1835104) (lf 97316511015053)) (node (lf 2214830105) (lf 4353854987594686316566) (lf 2214830105) (lf 2214830105)) (node (lf 35737416622097) (lf 129758144315562) (lf 35737416622097) (lf 35737416622097)) (node (lf 12684992669) (lf 8255332411) (lf 12684992669) (lf 12684992669)))) (node (node (node (lf 10134560903) (lf 1745101) (lf 8657838145) (lf 10134560903)) (node (lf 99516339658901) (lf 123709085573325) (lf 126458199326806) (lf 99516339658901)) (node (lf 1008911880453062808) (lf 794719) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 133603213598867) (lf 7449927727) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 2885902347) (lf 5973286921) (lf 3252619) (lf 2885902347)) (node (lf 101715094446217) (lf 8855446076609906966728) (lf 101715094446217) (lf 101715094446217)) (node (lf 15637749927) (lf 16242262243) (lf 15637749927) (lf 15637749927)) (node (lf 136902151184565) (lf 133605831098546) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 5301739535) (lf 129206509461643) (lf 1277980) (lf 5301739535)) (node (lf 33537051025421) (lf 5973385299) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685025453) (lf 128108608430249) (lf 12685025453) (lf 12685025453)) (node (lf 846779546229620890) (lf 7986896983) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 114910844690577) (lf 4058707078566841466894) (lf 1982578) (lf 114910844690577)) (node (lf 2214797329) (lf 14430027926) (lf 2214797329) (lf 2214797329)) (node (lf 97318524526737) (lf 132507057873101) (lf 97318524526737) (lf 97318524526737)) (node (lf 1532079) (lf 16376496316) (lf 1532079) (lf 1532079)))) (node (node (node (lf 11208351879) (lf 118211393167559) (lf 3244315) (lf 11208351879)) (node (lf 1677910035) (lf 132505178595529) (lf 131956428636256) (lf 1677910035)) (node (lf 1482921) (lf 1843297) (lf 1482921) (lf 1482921)) (node (lf 7852204085) (lf 132506789224625) (lf 7852204085) (lf 7852204085))) (node (node (lf 13624270987) (lf 15638077641) (lf 1179664) (lf 13624270987)) (node (lf 828750302635262088) (lf 1728595) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 15637749897) (lf 127008828350631) (lf 15637749897) (lf 15637749897)) (node (lf 136902151184537) (lf 136905641320629) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 96216999387275) (lf 6241787981) (lf 1425454) (lf 96216999387275)) (node (lf 846764701413228692) (lf 14295916693) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 8707709976289488486540) (lf 1080992019110232232) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12685107381) (lf 4722911483303528562776) (lf 12685107381) (lf 12685107381))) (node (node (lf 7674638256168252850312) (lf 936862535504150670) (lf 128655343566906) (lf 7674638256168252850312)) (node (lf 6509830161) (lf 66526963769431) (lf 6509830161) (lf 6509830161)) (node (lf 106114751766673) (lf 16175177933) (lf 106114751766673) (lf 106114751766673)) (node (lf 576496490458251296) (lf 1056887) (lf 576496490458251296) (lf 576496490458251296)))) (node (node (node (lf 13356032135) (lf 118210990497927) (lf 3293509) (lf 13356032135)) (node (lf 5838659591) (lf 132505178595473) (lf 133056342933606) (lf 5838659591)) (node (lf 127004935774343) (lf 1843408) (lf 127004935774343) (lf 127004935774343)) (node (lf 12685090997) (lf 132506722107568) (lf 12685090997) (lf 12685090997))) (node (node (lf 1155085) (lf 1663051) (lf 136349106503696) (lf 1155085)) (node (lf 3959644171) (lf 16309199059) (lf 3959644171) (lf 3959644171)) (node (lf 102815948431499) (lf 127558852591782) (lf 102815948431499) (lf 102815948431499)) (node (lf 549472143847800858) (lf 16712114357) (lf 549472143847800858) (lf 549472143847800858))) (node (node (lf 113811198697607) (lf 13758980237) (lf 1523770) (lf 113811198697607)) (node (lf 51679194202126) (lf 48934106488855) (lf 51679194202126) (lf 51679194202126)) (node (lf 11879702695) (lf 4501501009324950700074) (lf 11879702695) (lf 11879702695)) (node (lf 12953559221) (lf 136905574121656) (lf 12953559221) (lf 12953559221))) (node (node (lf 5570256915) (lf 1712209) (lf 131954281152576) (lf 5570256915)) (node (lf 123705863938201) (lf 66526963769369) (lf 123705863938201) (lf 123705863938201)) (node (lf 132504104607913) (lf 7584211051) (lf 132504104607913) (lf 132504104607913)) (node (lf 12953526449) (lf 1007711) (lf 12953526449) (lf 12953526449))))))
set_option maxRecDepth 65536 in
private def p2574519 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9aa255c2c305d5 0x12b61428383061a 0x12be1c083830909 0x12c613e823104f1) (w 0x116624e838508b1 0x11641c0838f08b9 0x12ce0b681f888b3 0xc7225ac3290671)) (q (w 0x12e607c84b7861e 0xd6a25dc24b0605 0x5413d44bd825e 0xa4c14c8210897f) (w 0x130e0b481f88983 0x123e1e483cb091d 0x13161bf83870939 0x123c25083d10921))) (q (q (w 0xf2e1e58470891f 0xf2423444c788ca 0x4ec0ad44c988e2 0x63e0c780088997) (w 0x642266c23105dd 0xdb41cc44cf8332 0x134e1d983aa89a3 0x9d226ac35107b9)) (q (w 0x90c18344d78442 0x136e147821089b3 0x119c23282f708e1 0x107620e820889bb) (w 0xf8226fc24d060d 0xecc1d444e18766 0x844150831e89c7 0xf841f183bd06a2)))) (q (q (q (w 0x139e1d983dc89cb 0x13a6202840d0901 0x1202275c3770739 0x1262240c47d080e) (w 0x1206240840f0812 0x13b6233840708e1 0x9ec13a803700c1 0x4ac097839e89df)) (q (w 0xe6c11b835889e3 0xe0425144f3873a 0xe2c22e44f5870e 0xdfc22d445d8946) (w 0xd9a22dc45d070a 0x9ea22ec14b02aa 0x4640dd44f7844a 0xaec10841bb822a))) (q (q (w 0x1064218841089f3 0x8b2089c1130002 0x7413d422d8462 0x9f411682788823) (w 0x10660b281f8845b 0x9f227dc2970421 0x8dc15844fd8496 0xd92158c39b073a)) (q (w 0x7441f844ff86da 0x140e1b683ec8a03 0x56a282c30f08cd 0xb14184416b82d6) (w 0x32418245078192 0xfcc0d283ec8a13 0x143616a82ca8a17 0xdf2287c29704f5))))) (q (q (q (q (w 0xd1c1cc4511872a 0x109621884248a27 0xc22218c29b063d 0x88413e45158496) (w 0x146601a82788a2f 0x9de00b801f04ed 0x62a28dc2430421 0x7a41f9418b8232)) (q (w 0xe7409983588a3b 0x53c0f443598732 0x9ce13982ea8a3f 0xf741f0813506ad) (w 0xa5614a84da8a43 0xc72153c2a70421 0xb0c17644db851a 0x149612383068a47))) (q (q (w 0xf82293c2bf0609 0x10da09ac3dd026a 0x14ae22b8529809a 0x3721ffc3ff01b9) (w 0xcb2296c3130136 0x8c419f4337866e 0xca41d3452f846e 0x14ce0aa83ec8a63)) (q (w 0xc14181803b04a5 0xc8408082b28a6b 0xace107820d063e 0x9a29bc17f0735) (w 0xe7a009c013046a 0x14ac0704027868a 0xa9e15082a6846b 0x37229cc04f01bd)))) (q (q (q (w 0x3a4220453b8176 0x5c27744338866 0xec28c44ef84f6 0x14f61e484028a33) (w 0x38229fc37306c5 0x3cc2964541809e 0xa0e141831c8a5b 0xc82210c4210411)) (q (w 0xe4c1ee41098212 0xbac00e82ec8a87 0x9e400c82748a8b 0x151411582ea8a8f) (w 0x15261b982108457 0xd3419d812d07c5 0xcec00f82288a97 0x8941a042298672))) (q (q (w 0xce425e83408a9b 0x153e1a283dc897b 0x8222a8c3b307d9 0x24416d4209883e) (w 0x107e1dc83ec8123 0xbaa2a9c0ed01b9 0xd141cc45558442 0x12e620784b88aaf)) (q (w 0x14e226dc40b09b5 0x10540004539862a 0x10bc2098000882b 0x82621482088003) (w 0x1442209c41b0829 0x3dc29c441584c2 0xd661bb83588837 0xeba214c0b90a71)))))) (q (q (q (q (q (w 0x642217c3a905aa 0x72c04383f10336 0xfc40aa837c8a23 0xed42a7455987da) (w 0x106620c839c8ab7 0x100a213c413084d 0xadc182455d87d2 0x6bc0da811a8abf)) (q (w 0x158e16a83f08ac3 0x222b2c09505dd 0x2040044567806e 0x15ae1f284028ad3) (w 0xc0428c85470011 0x15b61f384028603 0x15622b7c19f0235 0x2e41834571877a))) (q (q (w 0xfb22bac23f0ae7 0x6941f94577877a 0x15ee0d283c48af3 0xfca00cc01905e1) (w 0xfb2178c3ed0af6 0x7941f9457b86ee 0xee415e80908afb 0x6040bd811a8123)) (q (w 0x15fe1a3833882f7 0xe622c0c21d0671 0xe7a2c1c2330462 0x65c1d845858306) (w 0xaf41d3419787b2 0x65c1eb43b18772 0xf5e1dd83a8832f 0x9aa1a7c34f067d)))) (q (q (q (w 0x104a1ecc25704aa 0x9bc135802d0016 0xb9403e82b88017 0x974129407d85c2) (w 0xdbc123836284d7 0x7760ee811a8b0f 0x48a2c4c01b0245 0x944183458b8256)) (q (w 0x6422c7c0cb0b1b 0x8cc19d4591833a 0x7141f945938682 0x1656142831c838b) (w 0x5340a2c03d0289 0x166611382ee8b2f 0x65a2a9c0bb0aa5 0xea20cbc209085a))) (q (q (w 0xb2a104c3bb031a 0xc7a216c3070112 0xddc178459b854e 0x167e1a384d08b3b) (w 0xc6a2d0c1d90235 0x4c41f145a3850a 0xce400f81228b4b 0x160200fc54b0676)) (q (w 0xdbc1cc45818696 0x10b6216830286df 0x11761ba845d07e5 0xf8a2a4c54907e5) (w 0xd1400f45a7836e 0x14fe123853e803f 0x16a61ba81d907e5 0x16ae1df81d707e1))))) (q (q (q (q (w 0x16b61ba81e707e5 0xdb41a985a50735 0x134615384d08b4b 0xc0a1b7c2a706dd) (w 0x10403845af84ba 0x16ce1bc83ee8b63 0x16d610883770aa1 0x15441f881550add)) (q (w 0x16de1d9813507c2 0xce22dcc237063d 0x90c21645bb8442 0x91612282108b7b) (w 0xbba2dfc14d0285 0x1482111c223097e 0x2225fc20d077a 0x12ea290c05b00b2))) (q (q (w 0x15c410845c185aa 0x16f610785bc8ae3 0x9ea2e1c5770421 0x88426b82230ace) (w 0x88c04282ee8447 0xc02111c5550442 0x92c25d83070112 0x78c0ef811a8603)) (q (w 0xb2406483088acf 0xc2614884fa8193 0xfba27dc131073d 0x14da2e2c39d029e) (w 0x66c1f845378692 0xeb40e383048337 0x71e1dc82bf07e2 0x16221d6c22504f9)))) (q (q (q (w 0xd0419c82ef025e 0x83c2ce45898442 0x171e13082108b3b 0xc7a2e4c3a30979) (w 0x8041f145cb852a 0x173e1dd83f08b9b 0xa9c1de839307d9 0xa9e15383bd07ba)) (q (w 0x12f21c9c25f008d 0x21400444bd8652 0xe2423145d18036 0xd9c23545d388d6) (w 0x175e0d584708bab 0x7da2ecc32906d1 0x15406f45db82da 0x2fc20945dd88c6))) (q (q (w 0xa9427540bd817a 0x13ae1e6856c817f 0x5e00b81610b15 0x9f20b0c38d08c5) (w 0xe8419b456d80ba 0xc1c0448302866f 0x7760f081dc8b17 0x7860a7815307e5)) (q (w 0x222efc14f0739 0x46a2f0c0810a32 0x8420d9c1ad0366 0x179626c85e38432) (w 0xc0a030c06104f1 0x49c0b145e78576 0x49e0f48115029e 0x53e17585d105dd))))))) (q (q (q (q (q (q (w 0x16461d78591074d 0xeba2f4c2c3075d 0x17ae16183a7033a 0xeba089c1490225) (w 0x52616185eb0322 0xce41a0812f0245 0x17b611082ee8bd7 0xd8a2f7c23707c5)) (q (w 0xd022dfc3690b7e 0x87410842218442 0x17ce12583688be3 0x6e2119c23305dd) (w 0xf8409a819f040a 0x143e10d850e840b 0xc122fac5270421 0xd1419d45638ac6))) (q (q (w 0x17e61de83e08bef 0xfba2fdc3510731 0x66408d837503b2 0x22c1f08135099e) (w 0x22e1d983a9074e 0x66602a804d0875 0x3821d4c40b0b29 0x2ec229443b80aa)) (q (w 0xdc41b2445388e6 0x11ce02a847a86e3 0xd92267c3290681 0xe6a2cac13d06ea) (w 0x10ac19345fd86da 0x10ae1d983ee864f 0x28a2ffc21508c5 0x842051c2ed0a8a)))) (q (q (q (w 0xdc2154c2a30552 0x15e4281413d827a 0xd141cd437186da 0x18061bc83f28af3) (w 0xc0c182803b0199 0x18161df83dc8c07 0xf841df819f07e1 0xaac1084607877e)) (q (w 0x22e194808a8c13 0x1412305c34d0675 0x92c13c460d863e 0x11c417d84428c1f) (w 0x184e11b835a8c23 0xbee17b82fb0895 0xbec22682f90931 0x123417f844885f3))) (q (q (w 0x2da17cc2f90922 0x1b42f0406980d2 0x35405880b7001e 0x46a036c20700d2) (w 0x9e217dc17f02f2 0x14ac039846304be 0x112622b804b00aa 0x9ea226c0bb01bd)) (q (w 0x1124231817d0026 0x80c02580550a56 0x118a009c1ed08ae 0x122224c46d050a) (w 0xa4c23140338066 0xa4e22b80550a56 0x56c09c813b0ba9 0xa4c1c2825b04c2))))) (q (q (q (q (w 0x5dc15a429388ae 0x8441e083210236 0x8dc1cb846d0526 0x117c0f6820302ca) (w 0xf8c09983e103d6 0x1134227429383fe 0x14ac21b80db01ee 0xb6408d817702a2)) (q (w 0x36422743978782 0x37c226c0b90176 0x10dc0c480f702a2 0x13ac237448d8a56) (w 0x7ac22f811b076e 0x102c0f68457070a 0x1232248c46908da 0xd2c248848d82ee))) (q (q (w 0x7b40fd83970422 0x4cc1f081eb08be 0x119c28281ff07c6 0xe5e1018293064a) (w 0xbec1a883c10421 0x7fc1f183e1072e 0xf061df82fa872f 0x2e405d80d7089d)) (q (w 0x14ec227449181be 0x118c058806d012a 0x7ec24880550026 0x6240d3839708ae) (w 0x14141e081330232 0xf8c1018293064a 0x7ac22f81ff07c2 0x154071449983da)))) (q (q (q (w 0x35404a84630172 0x110c02180b100da 0x126407680f3089e 0x7ec08c81a70312) (w 0x119c1e08133072e 0x80c14983250a0a 0x115c0ff83e107c6 0x123408d406d83da)) (q (w 0x119c1e0806d01ab 0x4cc14983250a0a 0x7fc10183e107c6 0x7ac22f81ed03f6) (w 0x35617d80d480db 0x96411782d30841 0x136c18d800d017a 0x8d406f806300ca))) (q (q (w 0x14ac21b828d02ba 0xe140b280d502fa 0x19622b82fb08da 0x18c06f803f0899) (w 0x5dc0be811a807f 0x11b4202806481ab 0xc84233406585f6 0x7ec10180650267)) (q (w 0x1b423881eb08be 0x3dc099406583da 0x10dc101806502ef 0xc84282406581aa) (w 0x626007802482fb 0x119205bc08f016d 0x8be04a809b099a 0x110a11ac05508c5)))))) (q (q (q (q (q (w 0x8e404a822f016a 0x15413c8462845f 0x8e60f684570096 0x36c05880690311) (w 0x23e08b808f016e 0x1860f6854700c1 0xe4c06d80930a35 0x106c231851900c2)) (q (w 0xc8c2338119086e 0x4c06f40618172 0x2e407980930422 0x19419184670886) (w 0x104a009c20302fa 0x26406f842100a2 0x37412b828b012e 0xb340798319063a))) (q (q (w 0x4c06d80430422 0x2e4030818308da 0xbfc27681ed08ae 0x5f4032808f0886) (w 0xc8c23381ff03f6 0x4e03684710406 0x24c108825f060d 0x7ec00980d701b2)) (q (w 0x4e101817d00ca 0x1940fd81a707e1 0x1242028c20302fa 0xf0c108825d0472) (w 0x3b402883f307e2 0x117c0fd8013089e 0x119c0be806503d6 0xdf2009c2030646)))) (q (q (q (w 0x8e423181830496 0x115c06f80550a56 0x4c105811903da 0x119c1f980ed0176) (w 0x80c0be80650646 0x1860f5845f03f6 0x9ec10b852d08c9 0x1a422180f30bba)) (q (w 0x2e4018804700ce 0x18422780d701b6 0x7b422b81fb03fe 0x119c0be80650232) (w 0x4c10582030646 0xf0c108401380a2 0xfcc13083f10063 0x1134071822f00a3))) (q (q (w 0x117c0fd81ff00d6 0x80c0be806503d6 0x7b422b80550026 0x19e101817680c3) (w 0x1134131858d008d 0x11e21b85390172 0x19c02384cb08d5 0xe4402a8061086e)) (q (w 0x7b422b81fb02ca 0x19408c81eb08be 0x11e009820302fa 0xfa030c38b0995) (w 0x7ec0b2843700ce 0x80c0be81eb08be 0x14201fc01304fe 0x7ec01f80518532))))) (q (q (q (q (w 0x4c101817d00ca 0x14aa01fc04708c6 0x11c231803f00a2 0x7ec0be80650026) (w 0x1472009c20303da 0x105201fc2650086 0x7b422b404382a6 0x14614b85fa808f)) (q (w 0x168a032c30d0751 0xc4417040678816 0x1ae203831c80d3 0x106201fc045007d) (w 0x1405340458812 0xc34033406d814a 0x23e20684c280cf 0x62049c3cf0ad5))) (q (q (w 0x140664019802a 0x92c18340978006 0xf40a681468133 0x85403440a586c2) (w 0xcec2c9835a80d3 0xd8c01e8142814f 0x93c11640b786ca 0x17c1d640d78006)) (q (w 0x38e161854481b3 0xfc208cc0c7060d 0xfac1cd41438a66 0xddc1f9414787be) (w 0x8420a6c3bd0422 0x5341f783770bf2 0x126a0a6c3e306a2 0x5320bec38f0716)))) (q (q (q (w 0xd4c0a341838ace 0x51e0a6818302fe 0x6bc0a6c3790235 0x51a0bfc147036a) (w 0xf6c2d941838ac2 0x78c0bc81470736 0x11da0a3c17f0306 0x11aa0bcc3e707ca)) (q (w 0x119209dc45f0276 0xc1204dc4430136 0xc54138417f8586 0x6261df84808307) (w 0x121a0d3c34507c5 0x61a0d7c3910716 0x102425341878262 0x20c17641b5881a))) (q (q (w 0x8541c6826e83c7 0x7fe17e828283f7 0x1422101c1210a99 0x16c27b42178592) (w 0x8e6125858a845f 0x1742127c3090a8d 0x93413c4259849a 0x474305405980b2)) (q (w 0x996123836684c7 0x17f2138c1030641 0x3fc19042838692 0xa6620681f88527) (w 0xfc2169c3b30269 0x40c19242fb8766 0xbfe1bb821085fb 0xfca18ec3bd0611)))))))) (q (q (q (q (q (q (q (w 0xdb41ce432386da 0xda401c83068677 0xdf612585bf06b7 0xfba152c2a50c11) (w 0x144a1c9c1a1033e 0x41c19242ab8556 0xd561aa8210864b 0xc821cbc5ef063d)) (q (w 0x10406d4107820e 0x131427a849a81b7 0x420b80c08753 0x3061c580928003) (w 0xeb61c4837f0911 0x121211dc23b0049 0xcfa1e0c391071e 0xf4423443c3869a))) (q (q (w 0xfae032846c87bf 0xd8a1f7c5d70885 0xde41ce4245848a 0x104e0c0811a86c7) (w 0xf601e836104d5 0x12e2135c25106cd 0x67408d4361850e 0x55e0e88156882b)) (q (w 0xf8220bc349073d 0x119220cc1b1076e 0xdcc122441b87be 0x3b422842458422) (w 0x12361e68468889b 0x14e2248c501037d 0xfa423544998176 0x1112262c45f0987)))) (q (q (q (w 0x14da265c0f901e6 0x114c06e44eb86da 0xdb405b44538876 0xf1c1e4849e816f) (w 0x127e1e684a88793 0x184c2aa825909ad 0x1282053c0a70b76 0xfca12cc3c9093e)) (q (w 0xc440fd43c986ea 0xc3e187855283f7 0x10ea0ffc30d03fd 0x101c0ff430d862a) (w 0xc461dc855883ff 0x10d20dfc0b9037d 0x3be21980e701de 0x1222144c28903f5))) (q (q (w 0x101e257849d071a 0x29a219c2130ac9 0x16ec11085ed025e 0x10ee1618302814f) (w 0x1212030c05500c1 0xe0424944858712 0xe042504493892e 0x6ac047449d894e)) (q (w 0x100c1ea808e8357 0x127e15e83aa87ab 0x842226c0f90899 0x52c300435986b2) (w 0x66a05bc0b709fe 0x121424d419b833a 0x9d61848274833b 0x6741c3838d090d))))) (q (q (q (q (w 0x12160cf81e8833b 0x21e0438089075d 0xfc202cc29f00b1 0xfc2044c14303d2) (w 0xee424f43af81a2 0x9ce13983028937 0x127e12480cb060d 0x129e1268519060d)) (q (w 0xc0a254c2c50a11 0xaec14a44af84a2 0xc5618a846289af 0x1832189c31308c9) (w 0x183426b831504e6 0x9ce18983150a0a 0xa3e14783110529 0x13c40af80110245))) (q (q (w 0xd1c1cf833f047a 0x83c15f85348023 0x1dc0a880488247 0xfbc0fc407380e6) (w 0x57e2f884aa82a3 0x13f211ec23105d5 0x9cc2014311844a 0xeb41c184a28627)) (q (w 0x3d40758434862b 0x114407384448807 0x10d6078844081cf 0x153a18cc2730631) (w 0xc5424343b7876e 0x9cc18d4315875a 0xeb607584348637 0x10d623d84090915)))) (q (q (q (w 0x6d627481b508fd 0x113423e80eb08a9 0x37613980dc81d7 0x103c23f4441812a) (w 0xeb407344458816 0x78e0f180a281cf 0xf0a06fc27301bd 0x4841a0411d823a)) (q (w 0x47c19f4121844e 0x2e406f43ad844e 0x113607a85388787 0x150222ac05501bd) (w 0x3e4233447f84e6 0x128e29c8436890f 0x3821e3c3c708e1 0x9cc17040e184e6))) (q (q (w 0xb9613982e485c3 0xb8a173c27305cd 0x9cc13642e384e6 0x9be139826e84db) (w 0x14ea255c27309b5 0x9cc00544d784e6 0x1f6139807c8017 0x1aa1ecc27307b1)) (q (w 0x9cc049406b84e6 0x136e139855c8127 0x14f2060c2730181 0x9cc22944e984e6) (w 0x9ce13983d488a7 0x37a153c2a7063d 0x26c07043d58176 0xecc26a85b489eb)))))) (q (q (q (q (q (w 0x60e10a818289ab 0xb9227bc23f04d9 0x10cc1374501842a 0x14160f784568867) (w 0x6e2284c3bd0a9d 0x2e406e41a18342 0x144e02a826e8373 0x44a119c23306ad)) (q (w 0x1ec017800d0252 0x38406f815d02b6 0x360fc81f7032a 0x9a017c3790bbd) (w 0x12da013c55702a6 0x10041fb811384e6 0x154006412987f6 0x5761c2831282a7))) (q (q (w 0x5720cac0e50641 0xd241ac415d881a 0x82c10782a106de 0xa861aa84d084e7) (w 0xd4c0c481e10235 0xd2627283e307c2 0x46a1aac4310901 0xd441bc83dd0312)) (q (w 0xe4c08d418980a2 0x4c40c4821106ee 0x17141aa83490862 0x8441bb839907b6) (w 0xc2421881310312 0xbfa098c3550692 0x4c41cf839d06a2 0x11f2098c3550612)))) (q (q (q (w 0xbfe2228497081a 0x4c609883498b96 0xf84056820507e1 0x12fc1de83210bda) (w 0xfb2102c1b505fe 0x4d40cf811b06f2 0x8141aa83bd07c2 0xd541de83f10262)) (q (w 0x6d2098c131040a 0xd4c27d420586aa 0x119c207846086ab 0xf840a1856e86af) (w 0xdbe1de83f1026a 0xd440c4835507c5 0x135421682430422 0xd241b784310612))) (q (q (w 0x4c6098820506de 0x4c423d840f0905 0x8161f784608313 0x4c423d840d0911) (w 0x40608083208693 0x6d42d585a107e1 0xdbe214830686a3 0xfe41b7804f09ed)) (q (w 0x10f419080e504fe 0x103417f831f0552 0xd44242436f88c2 0xfc40a183e1026a) (w 0x4c41b782b3077a 0x10e20a1c2ff036a 0xf0a0dac43f0812 0xace240832101ca))))) (q (q (q (q (w 0xfe415984f7060d 0xace240831f04fe 0x13c0da82ad063d 0x6d60a184810566) (w 0x3c626580f108f9 0x6d40a182a706ad 0x152c2d2832e8287 0x166a0dac35309ce)) (q (w 0x4c421a81890aee 0xef42a181430692 0x4c421a831f0b36 0x4c60a183490312) (w 0xefc08d41438626 0xf8c1ee837906aa 0xd4c0a641898732 0xd4c08d42a78312))) (q (q (w 0x7841ce41898312 0x62630382a70312 0xb6a028c0510b85 0x68e0d180090582) (w 0x1420dcc1b90609 0x62418e82910a86 0x6261f3831280a3 0xce20f0c05108c5)) (q (w 0xc4a114c2290462 0x12c06f4231898e 0xf740d083e2854f 0xace14e83248343) (w 0x9e413d82430bc5 0x42c19042ff8982 0x60148000863b 0x5e19e801704f5)))) (q (q (q (w 0x4c2014c38b0625 0x514183432583d6 0x12642274145839e 0x42c0818339886e) (w 0xbd4210410381ca 0x7cc0a1433d85e6 0x75e0eb85a08287 0xd9218cc2f70631)) (q (w 0x2621a4c3f30296 0xcb405b43518172 0xd4e0e88322816f 0xd561908201072d) (w 0xd5e18485c10a05 0xd6a1b2c3710235 0xe0c136435b8496 0xe4e1f3845e86df))) (q (q (w 0xfd40a9439788de 0x134006415387fa 0xe661868456809b 0x176a03cc10500f1) (w 0xc4a07ac40d01ea 0x3c4225410588b2 0x157c17140f18996 0xce12f80328787)) (q (w 0x97e13e825b04f5 0x122a13dc09509ad 0x4fc0e741ab8356 0xef41f8413f83b2) (w 0x27c067800087b7 0x13c23f806300f6 0xaec18240018a72 0x1ee1f2846a80c7))))))) (q (q (q (q (q (q (w 0x16c28740cf88de 0xf960a9845680b7 0xfbe0e781ef0b2d 0xfde1dc82bf0755) (w 0xb82200c1670019 0xfdc067440d87f6 0xfcc1f78306881f 0x3aa1f7c1db018e)) (q (w 0x3a421c442983d6 0x10a2201c40308a2 0x131407283ef0642 0x10b61d983a68853) (w 0x12da21ac3910a25 0xf4428044398816 0x68e0d281a287a3 0x7da0d2c4090625))) (q (q (w 0x13120f9c1f30262 0x75c1f8440983d6 0x131406783b3026a 0x82c29a413588e2) (w 0xc142d781c48767 0x13141d583b90422 0x7bc1cc43ab819e 0x99c1d983aa8733)) (q (w 0x96c2b984a28757 0x1374308831f020e 0xece1e982e105ba 0x96c1f680450b91) (w 0x37c05c830704ba 0x11a40f7845700aa 0x8441d98213042a 0x102421483fb08c2)))) (q (q (q (w 0xadc09a83d3098a 0x11606783ab057e 0x75c2ac84f1069d 0x9fc2f581450746) (w 0x94c1368003027e 0x37c05c8307047e 0xff40f7845700aa 0x33c10582670852)) (q (w 0xb84109821508d2 0xeac15b84c507f6 0x1942334045808a 0x11b209fc46d00cb) (w 0x41c2cd84370966 0x118402284dd0c22 0x102416e842907ea 0xeac15f813507a6))) (q (q (w 0x40fb4045819e 0xc7c236827f02da 0x10dc16e84dd0b36 0x7bc1f2400187a6) (w 0x166c236414582da 0x41b08467028a 0x60de83f5086e 0x15ec05f83bb02f5)) (q (w 0x103410980110422 0x2fe15f82a5056e 0x2fc23482150819 0x41c23383eb056e) (w 0x10a426282bf0002 0x10241e98205019e 0x137409a80450756 0xb742148001020e))))) (q (q (q (q (w 0x33c1d582bf098a 0x4d402283d3040a 0x620484610812 0x116218828f063d) (w 0x137205fc40908c1 0x4d41e982dd008a 0x5160008463019e 0x22000c00108c5)) (q (w 0xa342538437045e 0x65a0dec4b904fe 0x12dc12b830b0516 0xfd423483430632) (w 0x10a406783a107f6 0x11b426283ef089e 0x51423681bd026a 0x33c2628001042e))) (q (q (w 0x241278135817e 0x85c2078243093e 0x51606784c50002 0x12c02f840108ad) (w 0x2402d850f086e 0xff41fa8309094e 0x85c05f8429026a 0x51410884c5019e)) (q (w 0x119a05fc001081e 0x33c00080bf008a 0xc0c12485688003 0xbb4195815f060a) (w 0x126c16185e901c6 0x6067800108ca 0x2fe25885c704f1 0x173a09ac05507a9)))) (q (q (q (w 0xdc183414583be 0x66c08d4037806a 0xbec0aa855082bf 0x12240d5844682ab) (w 0x2d608880b4832f 0x6ae245838d0941 0x94417685690609 0x6f621d82c30a8a)) (q (w 0x13820fbc2d3072d 0xbec0fb811b033e 0x11a20aac39702aa 0x118a0fbc2e10bfe) (w 0x107c150420b8946 0xb4c08d424986da 0x9460b98282849f 0x636067818d0001))) (q (q (w 0x21a129c3750691 0xbdc17140878652 0x39419080f084bb 0x4de09b823a8517) (w 0x13211dc2f700d5 0x6a414c404d82ce 0xa3e00a8410851b 0x7e40fa816502ad)) (q (w 0x39c15980ea82af 0x45c0c540eb8806 0x4a6094815c822f 0x46a0c5c23d0455) (w 0x8a20fcc3450c0a 0x182013c027068a 0xaf40c5406182d2 0x62e218831f0b36)))))) (q (q (q (q (q (w 0x136a111c29b0445 0x16dc237422b86fe 0xa6616a8558847b 0xa86027843308fd) (w 0x11ba159c4cf08dd 0x13c23142bd8bd2 0x102c233404f886e 0x51c09842e188da)) (q (w 0x11b4202847085c7 0xc96192813a8617 0x117a1a1c14709d9 0xd26098810303d6) (w 0x9e2193c32706bd 0x7ec232434f8536 0xd7e218846283f7 0xd7c1a1c3430261))) (q (q (w 0xd862b3813086bf 0xc8200bc017073d 0xd0e1a1835f0692 0xfe4236816b086d) (w 0x5642958343064a 0x4c41a182e1063a 0xc761aa821082d7 0x17e42e6834b0a91)) (q (w 0x5ac190820103fa 0x14fc18e41fd8262 0x8042fc85b7065a 0xc84098816b03fa) (w 0x5ac191830a83fb 0x77e0fe813103be 0x5ac0ef83c90235 0x13ac18541df86c2)))) (q (q (q (w 0x7f4098816b03be 0xc2e0fe830a8403 0xc8c12481d5016d 0x77c100830b04e6) (w 0x5ac0ac813103fa 0x2dc17182e0816f 0x756269846e82d7 0x11c05b816b09d9)) (q (w 0x4c611880b78262 0x33a0b5c0b70625 0x1c0028001031e 0x62605b8188819f) (w 0x11ba0efc2c308dd 0xe9c23741fd8776 0x8c6194846e8403 0x11ba161c3a10789))) (q (q (w 0xe84197418f831e 0x64e1d0819285c3 0x11ba171c0b7096d 0xafc237430b8772) (w 0xb2e1d082ca857f 0x11ba164c2c908dd 0xe9423742c7858e 0xc6e05b831a8627)) (q (w 0x7d218ec3b508dd 0xe8428641f5816e 0xc961d0832c8647 0x11ba194c52708dd) (w 0x107c237432d8aa2 0xbc61d082f0865f 0x11ba1a1c55b08dd 0x12d423743498762))))) (q (q (q (q (w 0x246048846e86ab 0x11ba1afc42f08dd 0x12f423740c98192 0x71e0e3846e86c3) (w 0x11ba0a4c14908dd 0x138c23743978bea 0x24e05b80928747 0x11ba071c0e308dd)) (q (w 0xf5c23743a58856 0xeae2c8846e874f 0x11ba0bfc17f08dd 0x82423743b18a46) (w 0xbee17d846e8413 0x11ba045c08b08dd 0x85c23743b38bb2 0x30605b80c0842f))) (q (q (w 0x9621dac0b709d1 0x14c423742598742 0xeee1d0859c8773 0x11ba0a8c0b702a1) (w 0x10ec23741238246 0xede1db846e878b 0x11ba006c0b70019 0x139c23743c9885a)) (q (w 0xc6605b831887a7 0x16f2022c04508dd 0xfdc23743a18742 0x93e127846e87af) (w 0x11ba0dec1bd08dd 0x51423742498492 0xa605b8028828b 0x132169c2d308dd)))) (q (q (q (w 0x21c237404d816e 0x41605b8104810f 0x55a089c0b70225 0x62c2374157816e) (w 0x2de05b822a8317 0x5aa115c41908dd 0x1ec0b543e5879a 0xfbe1e3816a87d7)) (q (w 0xfcc1f883770061 0xfd61c584568063 0xdfe235837f08d9 0x5aa1fbc3a902d5) (w 0x36c0d943f9879e 0x12340b540db83ca 0xff60f5846087f7 0x81a200c107086d))) (q (q (w 0x11840db84038026 0x101607980f90886 0xff2035c4dd00d5 0x6f429a40f981f2) (w 0x96e1e281df04b6 0x36c10880ab0999 0x3541f9820704c2 0x2460f281450122)) (q (w 0x6b406d82d90585 0x244202840307e2 0x113c221843703ca 0x3b407980f708c2) (w 0x3940ca8467090e 0x3a420084668123 0x24409840ab81da 0x148426281af00f2))))))))) (q (q (q (q (q (q (q (q (w 0x2342d680410b62 0x36c0d980d5015e 0x7b42018457035a 0x3e423081e5080a) (w 0x41c23380e5090e 0x104055844e8083 0x110c07981328083 0x5da020c0e50082)) (q (w 0x106020843701ca 0x26a03cc41b02d5 0x542046c0950bda 0x10c4230846d02da) (w 0x40421b804104e2 0x14ac1b784628123 0x4640f7823f0496 0x9fc0b5839300f6))) (q (q (w 0x11b41c08101063e 0x18a055c48d08d2 0x38404d85390172 0x10c42cd8463009e) (w 0x3fc08084370082 0x9b2055c3210156 0x10dc02785390aea 0x9fc08084630082)) (q (w 0x76c1c940af863e 0x3fc048816b07b6 0xc7c05782950642 0xf840b6828c815f) (w 0x88c2e582d508da 0x118a06ac0410aaa 0x9fc23080d50542 0x40418f843704e2)))) (q (q (q (w 0x2bc1e383cf08ca 0x7d2057c0ab0082 0x104284820506a6 0x2ac138859b08c2) (w 0x11b4149838908d6 0x35605784630706 0xd4406e40db8862 0x10419080ff011a)) (q (w 0x36c1bf80d50156 0x74407a40ab815e 0x40421b80ab05f6 0x2bc1388460815f) (w 0xa4c27a40af88da 0x40402780d58082 0x166c1a1818a81b7 0x10c405780ab01b6))) (q (q (w 0xa4c04840af815e 0x352057c0af0123 0x2bc080804f05ba 0x2bc12d831e809f) (w 0x13e02784650156 0x66c1f881c10321 0x3560aa816a815f 0x15fa06dc17d02d5)) (q (w 0x4dc05940e98b06 0x58c052827c8167 0x20c1d8405f80be 0x2960a48083857a) (w 0x38c00480810761 0x77c1e283050076 0x38e26b844e8077 0x10402781070671))))) (q (q (q (q (w 0x90412a806681db 0x9bc005802d0846 0xe0c1ae8041095a 0x4b408d402d850a) (w 0xedc2fb8027034e 0x1074212807c804f 0xb342cf821080cf 0xb8c12b827f00ce)) (q (w 0x1194020831903fe 0x1f611885870076 0xdb419780e90421 0x1f2074c2310b0e) (w 0x9c23884c709ba 0xc5c133803b0462 0x7fc1408066804f 0x10423884dd0476))) (q (q (w 0x19e18b803b08ca 0x19c18c82d100d1 0x1194020847109ba 0xcb2033c3170076) (w 0x11a420d806706da 0x274016846d004e 0x119a013c03b08ca 0x26c22f802701da)) (q (w 0x16e403240278076 0x104236808b06c2 0x854234835505be 0x9c109803b08ca) (w 0x1409e85ea805b 0xd7c1dc83ab082a 0x161c1a38211057e 0xacc1aa812f005a)))) (q (q (q (w 0x84c10a84690462 0x9e01d8465004e 0x118a016c5890919 0x11b2032c041027e) (w 0x137403240678706 0x5cc0b881f880cb 0x1f6060845680d3 0x842060c3830311)) (q (w 0x97c170852f057e 0x541a084fd051e 0xea414d828e81db 0x3ce00a801d09fa) (w 0xa3c14a83eb057d 0x131c00a801d09fa 0x3b404280a901e6 0x214054801d0036))) (q (q (w 0xb5405683e081e7 0x3cc18f82950642 0x14415a406d80da 0x1b414782cb041a) (w 0x2a400e801504be 0xa7c1fb40ad810a 0xa3c27e807b015a 0x2a400e80150836)) (q (w 0x1562056c23d010a 0xea40b580010626 0xa3c12f82bf0612 0x2a400a801d09fa) (w 0x17a079c41b010a 0xfb4021807d03de 0x6c23280f30646 0x5400e828f09fa)))))) (q (q (q (q (q (w 0x1252021c0850152 0x25402184a504ba 0x7427e8465056e 0x214054806d002a) (w 0x6c07680ad0836 0x10e04280a9003a 0x54004803709f9 0x10c174808509fa)) (q (w 0x21400a8008806f 0x5602182e904fa 0x15b422d802d02d5 0xaec1748275002a) (w 0x10c0ef82e100f6 0x8841fb4015806e 0x884246807b05c2 0xb8400a824d0ba2))) (q (q (w 0xb602181df006e 0xb4184828f0011 0x5412682bb010a 0x66c0c840158086) (w 0xe4c0b5402d8002 0x1fc21382b8806f 0x8541e882e7059e 0x38406e802b00a6)) (q (w 0x155400a85ec8057 0x14e0ef84ba8087 0x17e1d880b90881 0xdf2036c11f0565) (w 0xaa418f407d8462 0x216152839c80ff 0x332056c5990649 0x22066c3070b16)))) (q (q (q (w 0xbb427c82ef043e 0x1ec12383930952 0x1cc0f5810e81db 0x65a079c04b0332) (w 0x43c039405580aa 0xda40e6830680e7 0x2b41c9807b01da 0xe4c07685070012)) (q (w 0xb140408304815b 0x152076c0ad0012 0x1c411b818707c6 0x12c079810f055e) (w 0x39c23980490332 0xaa415d80a280ab 0x64a051c005063e 0x3c02a40e78336))) (q (q (w 0x115c025801d09fa 0x284063807b03de 0x104a079c0ad01da 0x43c03880f306e2) (w 0x115c0cc80a303d6 0x12c00e84fd03de 0x3b4056800f0142 0x16a4063804900f6)) (q (w 0xdcc132404980f6 0x1260e6804900f6 0x3c03982a500a9 0x7bc22b81990142) (w 0x12c056801d09fa 0x1ec024852500c6 0x7640ed81eb01da 0x7bc22b819900fe))))) (q (q (q (q (w 0x12c03d801d09fa 0x2b402480ed00c6 0xf407381ce801f 0x14183800f07e6) (w 0x1ec056801d09fa 0xe4c07680490096 0x142c78392800b 0x564082400580f6)) (q (w 0x6c11382b2801f 0xd341d6401b8b32 0xf60f181d4803b 0x7da024c38707c9) (w 0x10c232405587be 0x1ce12c816a80e3 0x2fc285812707e5 0x3140f783030576))) (q (q (w 0x93428b803903da 0x934183805d0006 0x28604d80dc80ff 0xdfc0b540a3816a) (w 0xb418182bf079e 0x9e4003834f052a 0x93402e807f08ca 0xe84196402d8196)) (q (w 0x12c4028857104c2 0x1fc126805d04f2 0x6ec01280a2815b 0x142c1f981e9022a) (w 0x9e425880bf0982 0x83c14c40258152 0x2c40504025804a 0xfc4044819f0143)))) (q (q (q (w 0xc2408882d505ae 0x9e4181802500b2 0x32c05c824d00ba 0x3ac00180070152) (w 0x2b401680c503da 0x1bc050402580fe 0x22416b819f022e 0x17041ca830307e2)) (q (w 0xecc19b80bf02c6 0x3ac012835b06ce 0x8b413c856d03da 0xe405c824d00ba) (w 0x1c05480cb018a 0x934183807f0006 0xb60be83ea804b 0xd6c06b83250789))) (q (q (w 0x16626f8035049a 0x9e411685e70611 0x137c01a824d0006 0x17629580de8007) (w 0x1be24680a50835 0x11ac23680b708bd 0xcac037800300ff 0xe26f80cb00b2)) (q (w 0x2e401282ff00b9 0x10426f80350006 0x16415f830280b3 0x124422f4059849a) (w 0x1c18183230276 0x145c05c802508ae 0x5e401a824d0006 0x1e26f80cb00b2))))))) (q (q (q (q (q (q (w 0x11c202cc29d00b9 0x164233823b07ba 0xd9c19980bf0b82 0x9fc020800706b6) (w 0x145c13e827908ca 0x2e401c80350006 0xe126802509be 0x1e00182390011)) (q (w 0x96070826905c9 0x115a01ac48f02d5 0xb4c119403980c2 0x8c41d5405987a6) (w 0x1861c6818280bb 0xc6a044c14104d5 0x286140826d04aa 0x32051c181082d))) (q (q (w 0xc540b540a982d2 0x2a61c280a8815b 0x2a058c0b90785 0x692005c09d05be) (w 0xb8a04ec4650796 0x5842344025804a 0x12841c384a4816b 0x2fe1c3846a816f)) (q (w 0x316236838108d1 0x118a063c1a902ad 0xa1c11d40cb804e 0x39e005833c81af) (w 0x662075c173082d 0xd4c0f940ed8202 0xeec1b682b102ca 0xbac035846681e7)))) (q (q (q (w 0x46c13f85950666 0x5d4128833b0bfa 0x11c4231845508ae 0xdc416a83050172) (w 0xdb415582110a06 0x11b2035c0f30776 0x1ac060c3c70182 0x92035c46308be)) (q (w 0x131c065847105ee 0x1ac11880a508ca 0xc02035c46308ce 0x3d603580f386ae) (w 0xe4c22b812908d9 0xc04003827f01b2 0x3d423884670496 0x21c28a40f580d6))) (q (q (w 0xdf410180090592 0x1ac00180f50462 0x3d61b682f080d7 0x2ca035c06b08c1) (w 0x25c1cd81bb0102 0x147c08681e90c06 0xb64156830501a2 0xdc41f9831f05aa)) (q (w 0xc841b680f50a06 0x19c231408180d6 0x117c060846280cf 0x21c02e40818102) (w 0x8a202ec329057e 0x14fc108831f046e 0x29402e80878462 0x17603580810462))))) (q (q (q (q (w 0xc1c06685c1075d 0xc12583210b96 0x2e4153827c80d7 0x92c0038307044a) (w 0xa5202ec04100ba 0x20625d8301057e 0x174c02e807b07dd 0xf1c0a1409780ba)) (q (w 0x5a052c05d00f6 0xc2410885e5068e 0x5e06183050582 0x113c00b82030011) (w 0xeec00182e103a6 0x8440d18030802f 0xe7c1bc83470236 0x8ec13f80eb073a))) (q (q (w 0x80c0f981650006 0x119c23583f5002e 0x29422f804308ca 0x174170809708e2) (w 0x174052837f0776 0x3200bc4610082 0x2541d8400d82ca 0x11c401d809c8063)) (q (w 0x174c02e84c5002e 0x2c406e409780ba 0xde40fe811a813b 0x131a052c3f307e2) (w 0xa5c00840b18076 0x15ec10840118432 0x57c08d83d703fa 0xbe07580a5005e)))) (q (q (q (w 0xe5c1eb830b0a21 0xbc1488309014b 0x5c04b81f10022 0xbc02e807e805f) (w 0x27200bc0170162 0x5c230402f85ee 0x3840768452802f 0x25e091859a80ff)) (q (w 0x2ce0728321002d 0x82c22f80bb089d 0x2ac00b831f055a 0x1ec1e380ad002e) (w 0x17404b40ab80ba 0x37204bc0ab002e 0x17c0bf40318062 0x5aa02fc0ab098e))) (q (q (w 0x25c18a80ab898a 0x10c402fc05f00ba 0xdfc0494097802e 0x29c23280ad88d6) (w 0x17402f82e1012e 0x17c00b805d008a 0x6fc18240178166 0x140c1f982d503a2)) (q (w 0x4e422f83e701ea 0x5c192836d09fe 0x1ec00b8072808b 0x17e05f846880bb) (w 0x116022801700ba 0x31400b8259006d 0x922022c045002e 0x5fc01a405d84e6)))))) (q (q (q (q (q (w 0xd602280170172 0x152039c4490475 0x92c235405585ee 0x13c233405580aa) (w 0x11942388055012f 0xc14183817f056e 0x117c1f480bb089e 0x11400b80b9006a)) (q (w 0x5c264816a806b 0xc2c287835880ab 0x372053c2010012 0xc02059c0450196) (w 0x119c05fc23b04fe 0xc423280b300d6 0x1314022803508e2 0x3cc0d5403180aa))) (q (q (w 0xc201ac49d016e 0x17a02ac017016a 0x5c018805501e6 0x1ac05f849280ab) (w 0x101c1d4805308ca 0x5c018803500aa 0x119200bc041008a 0x15e2018c15507f2)) (q (w 0x1a40d081b1029a 0xd61a281b5034e 0x5aa022c01703e2 0x11402ac32500de) (w 0x1212022c01702aa 0xb6c1ba83e101a6 0xef41ed80630576 0x46a02fc2110b86)))) (q (q (q (w 0x162c22e8009003a 0xdcc12380890a16 0x22200ec2e100be 0xefc0a7811b06ea) (w 0x8741ee833f023a 0xb840f8801d0696 0x14fc2c0805e803b 0xcd406383e280bf)) (q (w 0xb14004805702c6 0xc3c04a82ed05de 0xfcc0f3814b089e 0x46c01f816f06f6) (w 0x4842c085710c0e 0x17c150843704c6 0x11ac01c8017003a 0x11b4224801d00be))) (q (q (w 0x11422f801708c6 0x55402a80170062 0x5c11e801d802e 0xec20d80d48063) (w 0xfe03f80468073 0x118c22f81030641 0x13c09a844e808b 0x11a02ac46308be)) (q (w 0x161421b4057861a 0x9fc2248287068a 0xaec2f8405f88c6 0x46a031c2ed05de) (w 0xe4c1f74069823e 0x7b421a845680d7 0x17c23182ef0426 0x2c1ec842080ff))))) (q (q (q (q (w 0xb8c17982f505be 0x25403f84650636 0x119c035805f08c6 0x15c231400b808a) (w 0x2f4193400b8016 0xe7422a813b06d6 0x8ec13f80470026 0x27c262846b00ca)) (q (w 0x1142338331004e 0x11c4232845f08c6 0x1374012800b0076 0x118c0228467098e) (w 0x4e005803b08ca 0xb8c18680a101cd 0x17c0f68457046a 0x2c01d84650026))) (q (q (w 0x2e022846708c6 0x10c23283cf006d 0x3f420140138016 0x1f2012c1b703ba) (w 0x4c09884c503da 0x2c04a85ed0016 0x113c0178096804f 0x119426380dd0176)) (q (w 0x9c01d847108be 0xd342d340278026 0x117c1ea844f004a 0xc741f04025804e) (w 0x12c17f852a805f 0xbc0f68025006f 0x2c0098027036e 0x2c04a85ed0136)))) (q (q (q (w 0xdc05c8328804b 0x940f680e101ba 0xfd2005c00b0026 0x2c235801383da) (w 0x962388465017e 0x424048808d01c5 0x11da012c02508ce 0x332009c00b0026)) (q (w 0x92c05f847504e2 0x11e423280030026 0x118a009c043004a 0x2c02380258722) (w 0xe1423640138026 0x51c00581ed08ae 0x622005c0410026 0x1242344013891a))) (q (q (w 0x9e23584c30016 0xf241d182c70321 0x51401484c90836 0x11ac261800b0656) (w 0x9e0f68457004e 0xa600584590025 0x2c017c03b00f1 0x2c0f684590052)) (q (w 0x118c065830c8053 0x11c401d8465017e 0xa41f3815508ce 0x10401381ed08ae) (w 0x11a41c78012804f 0xe3c017402988ae 0x7b4014845708d2 0x15f422740298016)))))))) (q (q (q (q (q (q (w 0x32a017c0bb06da 0xbc06e80f307ce 0x10401380290986 0x13c066402788be) (w 0xa612580270006 0x101c009c01308bd 0xa4065800b0052 0xbc01f8026805f)) (q (w 0xa6c18040298052 0xa60138029008a 0xa40728321004d 0x1bc26283f68053) (w 0xbe00580290656 0x117c227852b07a9 0xc84085829b05fa 0x3bc013802f03da))) (q (q (w 0xa6c17e83210216 0x9e013802f0212 0x674195806f0155 0x2e0058029004e) (w 0x5aa013c3cf00e1 0x564092402980ce 0xde0ac8184805f 0x116a01fc15908b1)) (q (w 0x564277404582b2 0x7e0ac801e808f 0x115a024c1590bd5 0xd422b405781b2) (w 0x17e0628012806b 0x15e1258057000d 0x352032c00b002d 0x162035c065018a)))) (q (q (q (w 0xec20d4059802a 0x1ae02f806b00df 0x10c23280570159 0x15e032823d00d6) (w 0x15c13381e1002d 0x5540ae80178016 0xfc009405780ca 0x2c2304013802e)) (q (w 0x1ac02b846c80d7 0x192009c01300de 0x11b40ae8027047a 0x1940aa800b08c2) (w 0x192009c0170026 0xc2009c01300a2 0x2c230846700ce 0x41c04d40178026))) (q (q (w 0x106c05d802b0416 0x118c01d844f08ca 0x9e009845f009e 0xae234805f002e) (w 0x1940aa80130051 0x18c151831e8053 0x117c027844f04f6 0xac01483cf08ca)) (q (w 0x113421b823d002e 0x13c231844f0176 0x4c005846108be 0x5e020801700ca) (w 0x2c233801d0071 0x4c05a401d8026 0x76035801d0053 0x11a40b583cd004d))))) (q (q (q (q (w 0x19400e806502aa 0x2c01a401d8052 0xc42334017802e 0x1ac01280130016) (w 0x740328013002e 0x5c00980548017 0x104005801d00ca 0x2a009c1eb0017)) (q (w 0x14140054017831e 0x960e5800a803b 0x2a013c1cd0015 0x70c00540298382) (w 0xc60e4800a8057 0x2a01ac0c90015 0x71400540398b52 0x1560e3800a809f))) (q (q (w 0x2a02bc2090015 0x75c005405f842e 0x1960c6800a80c7 0x2a033c0cf0015) (w 0x3c00e400b8732 0x54c231406b891a 0x4c230406f8be6 0x1e604c807a80e3)) (q (w 0x4e403c823502b5 0x1ac0388169007e 0x1ec192806f003a 0x74035807102d2) (w 0xf0201fc04108da 0x7401f83fb01e6 0x1ac24680da80d7 0xac1f9406b803a)))) (q (q (q (w 0x1ac03d84ff06da 0x13fa015c325007e 0x740078325004e 0x11c2007c02b091a) (w 0xc41ed8467017e 0x11942f984c1053a 0x1411a85290c1e 0x7400780df0096)) (q (w 0xb401580b9064a 0x692002c48d003a 0x11c4230801d0716 0x1400f8013078e) (w 0x74235807b05c2 0x740548070801f 0x3c013c46d003f 0x10c0498464801f))) (q (q (w 0x11ac1c5800f046a 0x1a007c005003a 0xd92003c04b0622 0x9c01c800d0506) (w 0x7423182350722 0x14007801308c2 0x7c079846c801b 0x34003800d001e)) (q (w 0x10da002c005001e 0x1040024007809a 0x11b2006c23d000b 0x14074400f811e) (w 0x1540de8086803f 0x1182013c0050462 0x22a015c205001e 0x1401d402d800a)))))) (q (q (q (q (q (w 0x26c00584628063 0xc6078800b8062 0x2e01881950015 0xf4002804300b1) (w 0xac00e4031800a 0x122015c00b0062 0x91410c859300d2 0x8c41d3835f04a6)) (q (w 0x1b2018c005003a 0x94c00b811b044a 0x8c4018805706b6 0x8140074031800a) (w 0x3e00e8461001a 0x2a01ec00b01e6 0x6400b403f8086 0xc0ef82bd014e))) (q (q (w 0xd24041830900a2 0x14015803f0656 0x3a00cc03d0016 0x842015c00b00a2) (w 0x136201ec005014a 0xf601e8377009e 0x46005800f0022 0x106c04d809d08c9)) (q (w 0xac00c82f90022 0xa2c007800b0862 0x9fc11784368017 0x2e009800a801f) (w 0xaf400d84af002d 0x46002823103be 0xc4233807308e1 0xb400f801108ca)))) (q (q (q (w 0x18c1ba83a48023 0x1411582d3049e 0x11240fd40198016 0xec2318469046a) (w 0x44002801d08ce 0x7e00280528037 0x2421c827f0a8d 0x7c23384dd08da)) (q (w 0x6c1258003006a 0x10da00dc019000a 0x740b28167010a 0x7c0a9816a803f) (w 0x1400e836d065e 0x741e0846108c6 0x6c00c80110992 0x9a008c01b01e6))) (q (q (w 0xdc279401b8062 0x1400e836d00ba 0x7e00d800b020e 0x118a013c0050101) (w 0x11a421b846d0512 0x6c00f80270332 0x41c0de84650072 0x440058005003a)) (q (w 0x3a008c0410032 0x19c004823b0956 0x1194039800308da 0x3e23880050076) (w 0x10dc117805f0011 0x3c089804d04fe 0x119426e80730006 0x7402280050076))))) (q (q (q (q (w 0x11c423384610022 0xcfa004c46d001a 0xa94051400f808e 0x5ec1b1811a8033) (w 0x118a00cc019054a 0xd1c007401b81ae 0x6c01e83090bca 0xa42b18019086e)) (q (w 0x740008065004a 0x694002803b08ca 0x118400480050162 0xe2c006847108ce) (w 0x2600e801108d6 0x118c030857508a9 0x24234801d046a 0x3e002803b08ca))) (q (q (w 0x2e410d84d9072d 0x1400a83ff0042 0x1dc07d8032802b 0x9dc095811500ea) (w 0x2c011801d005e 0x5600a81b88033 0x6e0028313015d 0xc0c12180550421)) (q (w 0x254010821b0036 0x14840118019002a 0x10e4255827f086e 0x1374233832b0016) (w 0x400b80670076 0x1a00ac003000a 0x154184835900b6 0x400b801508da)))) (q (q (w 0x74004817d0656 0x1400684610022 0x11a41da800f0006 0x4400e817d08e2) (w 0x6020800d0012 0x11ac21b838b0099 0x41c008801d08c2 0x40ca80010016)) (w 0x26 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2574519 : (runProg 5 (evenMask 217) (s2574519,get4 s2574519 0) p2574519).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h27 h79 h91 h95 h97 h108 h109 h110 h114 h126 h184
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3964 u27 27) u79 79) u91 91)
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u95 Z1638 95),(R u63 Z3241 63),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z443 65),Z2013,Z4077,(R u65 Z443 65)⟩,⟨Z818,(R u109 Z2320 109),Z818,Z818⟩,⟨Z1227,(R u63 Z2811 63),Z1227,Z1227⟩⟩,⟨⟨Z139,Z1789,Z3641,Z139⟩,⟨Z547,Z2051,Z4156,Z547⟩,⟨Z962,(R (R (R (R Z2484 u108 108) u110 110) u111 111) u128 128),Z962,Z962⟩,⟨(R u82 Z1329 82),Z2912,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨Z287,(R (R Z1877 u33 33) u45 45),Z3918,Z287⟩,⟨(R Z643 u45 45),(R u109 Z2097 109),(R Z643 u45 45),(R Z643 u45 45)⟩,⟨Z1065,(R (R Z2646 u119 119) u123 123),Z1065,Z1065⟩,⟨(R u95 Z1474 95),Z3007,(R u95 Z1474 95),(R u95 Z1474 95)⟩⟩,⟨⟨(R Z347 u79 79),(R u98 Z1943 98),(R (R Z4035 u27 27) u91 91),(R Z347 u79 79)⟩,⟨(R (R (R u15 Z749 15) u31 31) u143 143),(R Z2191 u171 171),(R (R (R u15 Z749 15) u31 31) u143 143),(R (R (R u15 Z749 15) u31 31) u143 143)⟩,⟨Z1161,Z2736,Z1161,Z1161⟩,⟨Z1540,(R (R (R Z3120 u108 108) u123 123) u128 128),Z1540,Z1540⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z3271 63),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z450 65),Z2021,Z4110,(R u65 Z450 65)⟩,⟨Z822,(R (R (R u109 Z2328 109) u111 111) u125 125),Z822,Z822⟩,⟨Z1231,(R u63 Z2820 63),Z1231,Z1231⟩⟩,⟨⟨(R u1 Z199 1),(R Z1794 u97 97),Z3756,(R u1 Z199 1)⟩,⟨(R (R Z564 u79 79) u91 91),Z2055,Z4165,(R (R Z564 u79 79) u91 91)⟩,⟨(R u18 Z972 18),Z2525,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1394,(R (R Z2960 u123 123) u125 125),Z1394,Z1394⟩⟩,⟨⟨(R Z298 u66 66),(R u109 Z1887 109),Z3929,(R Z298 u66 66)⟩,⟨(R u109 Z663 109),(R u109 Z2109 109),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u18 Z1081 18),Z2680,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z1481,(R u63 Z3023 63),Z1481,Z1481⟩⟩,⟨⟨Z391,Z1965,(R (R Z4044 u27 27) u91 91),Z391⟩,⟨(R u15 Z779 15),Z2211,(R u15 Z779 15),(R u15 Z779 15)⟩,⟨Z1191,(R (R Z2752 u119 119) u125 125),Z1191,Z1191⟩,⟨Z1547,(R u63 Z3139 63),Z1547,Z1547⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3317,(R u65 Z117 65)⟩,⟨Z498,Z2040,Z4122,Z498⟩,⟨(R Z827 u79 79),(R u63 Z2399 63),(R Z827 u79 79),(R Z827 u79 79)⟩,⟨(R (R Z1282 u81 81) u91 91),(R u63 Z2826 63),(R (R Z1282 u81 81) u91 91),(R (R Z1282 u81 81) u91 91)⟩⟩,⟨⟨(R u65 Z225 65),(R u98 Z1826 98),Z3866,(R u65 Z225 65)⟩,⟨(R Z614 u108 108),Z2059,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u82 Z1007 82),Z2594,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1436,(R (R Z2990 u50 50) u62 62),Z1436,Z1436⟩⟩,⟨⟨(R u15 Z314 15),(R u109 Z1898 109),Z3946,(R u15 Z314 15)⟩,⟨Z700,(R u34 Z2122 34),Z700,Z700⟩,⟨(R u82 Z1114 82),Z2690,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z1500,(R u63 Z3035 63),Z1500,Z1500⟩⟩,⟨⟨Z400,(R Z1984 u167 167),(R (R Z4048 u27 27) u91 91),Z400⟩,⟨(R u15 Z783 15),(R (R Z2222 u111 111) u123 123),(R u15 Z783 15),(R u15 Z783 15)⟩,⟨Z1212,Z2783,Z1212,Z1212⟩,⟨(R u95 (R (R Z1600 u79 79) u91 91) 95),(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128),(R u95 (R (R Z1600 u79 79) u91 91) 95),(R u95 (R (R Z1600 u79 79) u91 91) 95)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1778,Z3488,(R u65 Z127 65)⟩,⟨(R u15 Z517 15),Z2044,Z4139,(R u15 Z517 15)⟩,⟨(R u82 Z910 82),(R Z2458 u176 176),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u82 Z1316 82),(R (R Z2906 u119 119) u128 128),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1838 98),Z3903,(R u65 Z237 65)⟩,⟨Z618,(R (R Z2089 u33 33) u45 45),Z618,Z618⟩,⟨Z1023,(R (R Z2641 u119 119) u123 123),Z1023,Z1023⟩,⟨(R Z1441 u91 91),(R u126 Z2997 126),(R Z1441 u91 91),(R Z1441 u91 91)⟩⟩,⟨⟨Z330,(R u34 Z1923 34),Z4028,Z330⟩,⟨(R Z721 u110 110),(R u98 Z2163 98),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1129,(R Z2697 u114 114),Z1129,Z1129⟩,⟨(R u126 Z1535 126),(R Z3096 u188 188),(R u126 Z1535 126),(R u126 Z1535 126)⟩⟩,⟨⟨Z405,(R (R Z2008 u111 111) u119 119),Z4063,Z405⟩,⟨(R u15 Z787 15),Z2230,(R u15 Z787 15),(R u15 Z787 15)⟩,⟨Z1223,(R u126 Z2794 126),Z1223,Z1223⟩,⟨(R (R Z1631 u31 31) u160 160),(R u63 Z3234 63),(R (R Z1631 u31 31) u160 160),(R (R Z1631 u31 31) u160 160)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u95 Z1640 95),(R (R u63 (R Z3247 u31 31) 63) u191 191),(R u65 Z24 65)⟩,⟨(R u65 Z446 65),Z2016,Z4105,(R u65 Z446 65)⟩,⟨Z819,(R (R (R (R u109 Z2323 109) u110 110) u111 111) u125 125),Z819,Z819⟩,⟨Z1228,(R u63 Z2814 63),Z1228,Z1228⟩⟩,⟨⟨Z172,Z1790,Z3670,Z172⟩,⟨(R (R Z559 u79 79) u91 91),Z2052,Z4158,(R (R Z559 u79 79) u91 91)⟩,⟨(R (R Z964 u81 81) u91 91),(R (R (R Z2485 u110 110) u111 111) u128 128),(R (R Z964 u81 81) u91 91),(R (R Z964 u81 81) u91 91)⟩,⟨(R u82 Z1331 82),Z2946,(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨Z288,(R u109 Z1880 109),(R (R Z3923 u27 27) u91 91),Z288⟩,⟨(R u109 Z651 109),(R u109 Z2102 109),(R u109 Z651 109),(R u109 Z651 109)⟩,⟨(R Z1070 u81 81),Z2652,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u95 Z1475 95),(R u126 Z3010 126),(R u95 Z1475 95),(R u95 Z1475 95)⟩⟩,⟨⟨(R Z377 u136 136),(R u98 Z1944 98),(R (R Z4038 u27 27) u91 91),(R Z377 u136 136)⟩,⟨(R (R (R u15 Z750 15) u31 31) u143 143),(R Z2193 u171 171),(R (R (R u15 Z750 15) u31 31) u143 143),(R (R (R u15 Z750 15) u31 31) u143 143)⟩,⟨(R Z1178 u119 119),(R (R Z2747 u119 119) u125 125),(R Z1178 u119 119),(R Z1178 u119 119)⟩,⟨(R u126 Z1541 126),(R (R (R Z3122 u108 108) u123 123) u128 128),(R u126 Z1541 126),(R u126 Z1541 126)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u98 Z1735 98),(R u63 Z3272 63),(R u1 Z99 1)⟩,⟨(R u65 Z452 65),Z2028,Z4112,(R u65 Z452 65)⟩,⟨Z823,Z2342,Z823,Z823⟩,⟨Z1234,(R u63 Z2821 63),Z1234,Z1234⟩⟩,⟨⟨(R u1 Z205 1),(R Z1795 u97 97),Z3774,(R u1 Z205 1)⟩,⟨Z594,Z2056,Z594,Z594⟩,⟨(R u82 Z997 82),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1413,(R (R Z2961 u123 123) u125 125),Z1413,Z1413⟩⟩,⟨⟨Z300,(R u109 Z1892 109),Z3931,Z300⟩,⟨(R u109 Z664 109),(R Z2114 u97 97),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u82 Z1107 82),Z2681,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u95 Z1485 95),(R u63 Z3024 63),(R u95 Z1485 95),(R u95 Z1485 95)⟩⟩,⟨⟨Z395,(R Z1979 u167 167),(R (R Z4045 u27 27) u91 91),Z395⟩,⟨(R u15 Z780 15),(R (R (R Z2217 u108 108) u111 111) u123 123),(R u15 Z780 15),(R u15 Z780 15)⟩,⟨Z1192,Z2753,Z1192,Z1192⟩,⟨(R u127 (R u95 Z1583 95) 127),(R u126 Z3221 126),(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1746,Z3321,(R u65 Z118 65)⟩,⟨Z504,Z2041,Z4135,Z504⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u63 (R u15 Z2401 15) 63),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1285 u81 81) u91 91),Z2897,(R (R Z1285 u81 81) u91 91),(R (R Z1285 u81 81) u91 91)⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z1828 98),Z3895,(R u65 Z227 65)⟩,⟨(R Z615 u108 108),Z2060,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u82 Z1009 82),Z2623,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1437,(R u126 Z2992 126),Z1437,Z1437⟩⟩,⟨⟨(R u15 Z318 15),(R Z1901 u97 97),Z3949,(R u15 Z318 15)⟩,⟨Z703,(R u34 Z2128 34),Z703,Z703⟩,⟨(R u82 Z1115 82),Z2691,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1503,Z3071,Z1503,Z1503⟩⟩,⟨⟨Z401,Z1985,Z4053,Z401⟩,⟨(R u15 Z784 15),Z2224,(R u15 Z784 15),(R u15 Z784 15)⟩,⟨Z1215,(R u126 Z2787 126),Z1215,Z1215⟩,⟨Z1606,(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128),Z1606,Z1606⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1779,Z3613,(R u65 Z128 65)⟩,⟨(R u15 Z519 15),Z2045,Z4153,(R u15 Z519 15)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z2459 u176 176),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1319 82),(R (R Z2907 u119 119) u128 128),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1841 98),Z3906,(R u65 Z238 65)⟩,⟨(R u15 Z621 15),(R u109 Z2091 109),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1038,(R (R Z2642 u119 119) u123 123),Z1038,Z1038⟩,⟨(R Z1442 u91 91),(R u126 Z2998 126),(R Z1442 u91 91),(R Z1442 u91 91)⟩⟩,⟨⟨Z333,(R u98 Z1932 98),Z4029,Z333⟩,⟨(R Z723 u110 110),(R (R Z2166 u108 108) u110 110),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R (R Z1153 u31 31) u151 151),(R Z2699 u114 114),(R (R Z1153 u31 31) u151 151),(R (R Z1153 u31 31) u151 151)⟩,⟨(R u126 Z1536 126),Z3112,(R u126 Z1536 126),(R u126 Z1536 126)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z2009 u111 111) u119 119),Z4067,(R u1 Z417 1)⟩,⟨Z814,Z2233,Z814,Z814⟩,⟨Z1224,(R u126 Z2799 126),Z1224,Z1224⟩,⟨(R u95 Z1634 95),(R u63 Z3237 63),(R u95 Z1634 95),(R u95 Z1634 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1644,(R u63 Z3269 63),(R u65 Z25 65)⟩,⟨(R u65 Z447 65),Z2019,Z4108,(R u65 Z447 65)⟩,⟨Z820,(R (R (R (R u109 Z2325 109) u110 110) u111 111) u125 125),Z820,Z820⟩,⟨Z1229,(R u63 Z2815 63),Z1229,Z1229⟩⟩,⟨⟨(R Z190 u66 66),Z1791,Z3697,(R Z190 u66 66)⟩,⟨(R (R Z561 u79 79) u91 91),Z2053,Z4160,(R (R Z561 u79 79) u91 91)⟩,⟨(R (R Z965 u81 81) u91 91),(R (R (R Z2486 u108 108) u111 111) u128 128),(R (R Z965 u81 81) u91 91),(R (R Z965 u81 81) u91 91)⟩,⟨(R u82 Z1332 82),Z2948,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨Z289,Z1881,Z3925,Z289⟩,⟨(R u109 Z653 109),(R u109 Z2103 109),(R u109 Z653 109),(R u109 Z653 109)⟩,⟨(R Z1072 u81 81),Z2678,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u95 Z1476 95),(R Z3015 u114 114),(R u95 Z1476 95),(R u95 Z1476 95)⟩⟩,⟨⟨(R Z378 u136 136),(R u98 Z1950 98),(R (R Z4039 u27 27) u91 91),(R Z378 u136 136)⟩,⟨Z777,(R Z2195 u171 171),Z777,Z777⟩,⟨Z1182,(R (R Z2748 u119 119) u125 125),Z1182,Z1182⟩,⟨(R u126 Z1542 126),(R u63 Z3135 63),(R u126 Z1542 126),(R u126 Z1542 126)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u98 Z1736 98),(R u63 Z3273 63),(R u1 Z102 1)⟩,⟨Z486,Z2031,Z4115,Z486⟩,⟨(R Z824 u79 79),(R u63 Z2390 63),(R Z824 u79 79),(R Z824 u79 79)⟩,⟨Z1268,(R u63 Z2823 63),Z1268,Z1268⟩⟩,⟨⟨(R u1 Z207 1),(R Z1796 u97 97),Z3848,(R u1 Z207 1)⟩,⟨Z597,Z2057,Z597,Z597⟩,⟨(R u82 Z998 82),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1432,(R Z2963 u125 125),Z1432,Z1432⟩⟩,⟨⟨(R u15 Z308 15),(R u109 Z1893 109),Z3938,(R u15 Z308 15)⟩,⟨(R Z665 u79 79),Z2117,(R Z665 u79 79),(R Z665 u79 79)⟩,⟨(R u82 Z1109 82),Z2682,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u95 Z1487 95),(R u63 Z3029 63),(R u95 Z1487 95),(R u95 Z1487 95)⟩⟩,⟨⟨Z398,(R Z1982 u167 167),(R (R Z4046 u27 27) u91 91),Z398⟩,⟨(R u15 Z781 15),(R (R (R Z2219 u108 108) u111 111) u123 123),(R u15 Z781 15),(R u15 Z781 15)⟩,⟨Z1202,(R u126 Z2781 126),Z1202,Z1202⟩,⟨(R u127 (R u95 Z1588 95) 127),(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128),(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1763,Z3327,(R u65 Z125 65)⟩,⟨Z512,Z2042,Z4136,Z512⟩,⟨(R u82 Z906 82),(R u63 (R u15 Z2402 15) 63),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u18 Z1299 18),Z2901,(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1829 98),Z3896,(R u65 Z231 65)⟩,⟨(R Z616 u108 108),Z2063,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u82 Z1011 82),Z2630,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1438,Z2994,Z1438,Z1438⟩⟩,⟨⟨(R u15 Z320 15),(R u34 Z1910 34),Z3952,(R u15 Z320 15)⟩,⟨Z718,(R u98 Z2151 98),Z718,Z718⟩,⟨(R u82 Z1120 82),Z2692,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u126 Z1530 126),Z3081,(R u126 Z1530 126),(R u126 Z1530 126)⟩⟩,⟨⟨Z402,(R (R Z2005 u111 111) u119 119),Z4056,Z402⟩,⟨(R u15 Z785 15),Z2228,(R u15 Z785 15),(R u15 Z785 15)⟩,⟨Z1218,(R u126 Z2788 126),Z1218,Z1218⟩,⟨(R (R Z1629 u31 31) u160 160),(R u63 Z3232 63),(R (R Z1629 u31 31) u160 160),(R (R Z1629 u31 31) u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1780,Z3632,(R u65 Z129 65)⟩,⟨(R u15 Z525 15),Z2046,Z4154,(R u15 Z525 15)⟩,⟨Z950,(R Z2460 u176 176),Z950,Z950⟩,⟨(R u82 Z1323 82),(R (R Z2909 u119 119) u128 128),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1850 u108 108),Z3914,(R u65 Z239 65)⟩,⟨(R u15 Z630 15),Z2093,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1053,(R Z2643 u119 119),Z1053,Z1053⟩,⟨Z1447,(R u126 Z3003 126),Z1447,Z1447⟩⟩,⟨⟨Z342,(R u98 Z1937 98),Z4030,Z342⟩,⟨(R (R (R u15 Z747 15) u31 31) u143 143),Z2170,(R (R (R u15 Z747 15) u31 31) u143 143),(R (R (R u15 Z747 15) u31 31) u143 143)⟩,⟨(R (R Z1154 u31 31) u151 151),Z2700,(R (R Z1154 u31 31) u151 151),(R (R Z1154 u31 31) u151 151)⟩,⟨Z1538,(R (R (R Z3118 u108 108) u123 123) u128 128),Z1538,Z1538⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z2010 u111 111) u119 119),Z4070,(R u1 Z421 1)⟩,⟨Z815,Z2240,Z815,Z815⟩,⟨Z1225,(R Z2802 u114 114),Z1225,Z1225⟩,⟨(R u95 Z1635 95),(R u63 Z3238 63),(R u95 Z1635 95),(R u95 Z1635 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1658 u128 128),(R u63 Z3270 63),(R u65 Z28 65)⟩,⟨(R u65 Z449 65),Z2020,Z4109,(R u65 Z449 65)⟩,⟨Z821,(R (R (R (R u109 Z2326 109) u110 110) u111 111) u125 125),Z821,Z821⟩,⟨Z1230,(R u63 Z2817 63),Z1230,Z1230⟩⟩,⟨⟨(R Z191 u66 66),Z1792,Z3706,(R Z191 u66 66)⟩,⟨(R (R Z563 u79 79) u91 91),Z2054,Z4163,(R (R Z563 u79 79) u91 91)⟩,⟨(R (R Z967 u81 81) u91 91),(R (R (R Z2512 u17 17) u33 33) u50 50),(R (R Z967 u81 81) u91 91),(R (R Z967 u81 81) u91 91)⟩,⟨(R u82 Z1334 82),(R (R Z2959 u123 123) u125 125),(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩,⟨⟨(R Z296 u66 66),(R u109 Z1886 109),Z3928,(R Z296 u66 66)⟩,⟨(R u109 Z654 109),Z2106,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨(R Z1074 u81 81),Z2679,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z1479,(R u63 Z3019 63),Z1479,Z1479⟩⟩,⟨⟨Z382,Z1958,(R (R Z4041 u27 27) u91 91),Z382⟩,⟨(R u15 Z778 15),(R Z2196 u171 171),(R u15 Z778 15),(R u15 Z778 15)⟩,⟨Z1190,(R (R Z2750 u119 119) u125 125),Z1190,Z1190⟩,⟨(R u126 Z1546 126),(R u63 Z3137 63),(R u126 Z1546 126),(R u126 Z1546 126)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u98 Z1739 98),(R u63 Z3274 63),(R u65 Z116 65)⟩,⟨Z497,Z2039,Z4118,Z497⟩,⟨(R Z826 u79 79),(R u63 (R u15 Z2392 15) 63),(R Z826 u79 79),(R Z826 u79 79)⟩,⟨Z1280,(R u63 Z2824 63),Z1280,Z1280⟩⟩,⟨⟨(R u1 Z211 1),(R u34 Z1814 34),Z3854,(R u1 Z211 1)⟩,⟨Z605,Z2058,Z605,Z605⟩,⟨(R u82 Z1000 82),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1433,(R (R Z2964 u123 123) u125 125),Z1433,Z1433⟩⟩,⟨⟨(R u15 Z309 15),Z1894,(R (R Z3944 u27 27) u91 91),(R u15 Z309 15)⟩,⟨Z679,(R u34 Z2119 34),Z679,Z679⟩,⟨(R u82 Z1113 82),Z2683,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R Z1498 u125 125),(R u63 Z3030 63),(R Z1498 u125 125),(R Z1498 u125 125)⟩⟩,⟨⟨Z399,(R Z1983 u167 167),(R (R Z4047 u27 27) u91 91),Z399⟩,⟨(R u15 Z782 15),(R (R (R Z2221 u108 108) u111 111) u123 123),(R u15 Z782 15),(R u15 Z782 15)⟩,⟨Z1211,Z2782,Z1211,Z1211⟩,⟨(R u127 (R u95 Z1594 95) 127),(R (R u126 (R Z3225 u125 125) 126) u128 128),(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1777,Z3445,(R u65 Z126 65)⟩,⟨(R u15 Z513 15),Z2043,Z4137,(R u15 Z513 15)⟩,⟨(R u82 Z907 82),Z2435,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u18 Z1303 18),Z2904,(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1837 98),(R (R Z3901 u27 27) u91 91),(R u65 Z233 65)⟩,⟨(R Z617 u108 108),Z2064,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u82 Z1012 82),Z2636,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1439,Z2995,Z1439,Z1439⟩⟩,⟨⟨Z329,(R u34 Z1916 34),(R (R Z4017 u27 27) u91 91),Z329⟩,⟨(R Z720 u110 110),(R u98 Z2152 98),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1126,(R Z2696 u114 114),Z1126,Z1126⟩,⟨(R u126 Z1533 126),(R Z3092 u188 188),(R u126 Z1533 126),(R u126 Z1533 126)⟩⟩,⟨⟨Z404,(R Z2006 u111 111),Z4060,Z404⟩,⟨(R u15 Z786 15),Z2229,(R u15 Z786 15),(R u15 Z786 15)⟩,⟨Z1222,(R u126 Z2793 126),Z1222,Z1222⟩,⟨(R (R Z1630 u31 31) u160 160),(R u63 Z3233 63),(R (R Z1630 u31 31) u160 160),(R (R Z1630 u31 31) u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1781,Z3639,(R u65 Z130 65)⟩,⟨(R u15 Z530 15),Z2047,Z4155,(R u15 Z530 15)⟩,⟨Z953,(R (R (R (R Z2482 u108 108) u110 110) u111 111) u128 128),Z953,Z953⟩,⟨(R u82 Z1325 82),(R (R Z2910 u119 119) u128 128),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨Z247,Z1852,Z3916,Z247⟩,⟨(R u15 Z632 15),(R u109 Z2096 109),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1057,(R (R Z2645 u119 119) u123 123),Z1057,Z1057⟩,⟨(R (R Z1471 u31 31) u157 157),(R u126 Z3004 126),(R (R Z1471 u31 31) u157 157),(R (R Z1471 u31 31) u157 157)⟩⟩,⟨⟨Z345,(R u98 Z1938 98),(R (R Z4034 u27 27) u91 91),Z345⟩,⟨(R (R (R u15 Z748 15) u31 31) u143 143),Z2179,(R (R (R u15 Z748 15) u31 31) u143 143),(R (R (R u15 Z748 15) u31 31) u143 143)⟩,⟨(R u95 Z1160 95),(R Z2722 u181 181),(R u95 Z1160 95),(R u95 Z1160 95)⟩,⟨(R u126 Z1539 126),(R (R Z3119 u123 123) u128 128),(R u126 Z1539 126),(R u126 Z1539 126)⟩⟩,⟨⟨(R u1 Z424 1),Z2011,Z4075,(R u1 Z424 1)⟩,⟨Z816,Z2242,Z816,Z816⟩,⟨Z1226,(R u63 Z2808 63),Z1226,Z1226⟩,⟨(R u95 Z1637 95),(R u63 Z3239 63),(R u95 Z1637 95),(R u95 Z1637 95)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2574519 ok2574519)
